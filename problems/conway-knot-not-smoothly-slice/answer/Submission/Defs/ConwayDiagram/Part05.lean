import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

open Classical in
def FC1SBLocalArrGlueSpec (K₁ : ZHCombMan3) (δ_mesh : ℝ)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) : Prop :=
  0 < δ_mesh ∧
  1 ≤ M_grid ∧
  6 < δ_mesh * (M_grid : ℝ) ∧
  (∀ α ∈ zhRefCoordFuncs K₁.n M_grid, α ∈ ℒ) ∧
  (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 →
    HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid)) ∧
  (∀ t ∈ K₁.tets, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
    arrSignLe (arrPtSign (zhRefTetPlanes M_grid ℒ t) u)
              (arrPtSign (zhRefTetPlanes M_grid ℒ t) u') ↔
    arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u))
              (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u'))) ∧
  (∀ t ∈ K₁.tets, ∀ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
    (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ stdTetSet3 ↔
      arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ ⊆ stdTetSet3) ∧
    (∀ r : Fin 4,
      fc1sbStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r = 0 ↔
        ∀ x ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ, fc1sbStdBary x r = 0)) ∧
  (∀ t_A ∈ K₁.tets, ∀ τ_A ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t_A) 2,
   ∀ t_B ∈ K₁.tets, ∀ τ_B ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t_B) 2,
    arrBary (zhRefTetPlanes M_grid ℒ t_A) 2 τ_A ∈ stdTetSet3 →
    arrBary (zhRefTetPlanes M_grid ℒ t_B) 2 τ_B ∈ stdTetSet3 →
    let w_A := zhStdTetEmbed K₁.n t_A (arrBary (zhRefTetPlanes M_grid ℒ t_A) 2 τ_A)
    let w_B := zhStdTetEmbed K₁.n t_B (arrBary (zhRefTetPlanes M_grid ℒ t_B) 2 τ_B)
    zhRefGlobSign ℒ w_A = zhRefGlobSign ℒ w_B → w_A = w_B) ∧
  (∀ w ∈ fc1sbCandPts K₁ M_grid ℒ,
    ∀ hω : zhRefGlobSign ℒ w ∈ fc1sbActiveOmega K₁ M_grid ℒ,
      fc1sbVertPt K₁ M_grid ℒ (fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w) hω) = w) ∧
  (∀ v : Fin K₁.n,
    fc1sbIotaRef K₁ M_grid ℒ (Pi.single (fc1sbMapOldVert K₁ M_grid ℒ v) 1) = Pi.single v 1) ∧
  Function.Injective (fc1sbVertPt K₁ M_grid ℒ) ∧
  (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
     (h0 : fc1sbBSlots K₁ t = []),
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    ch_t.Nonempty ∧
    (∀ τ ∈ ch_t,
      τ ∈ arrRealizable planes_t 2 ∧
      arrRank planes_t τ = 3 ∧
      arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
      arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
    (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 ∧
    Function.Injective (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0)) ∧
  (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (_ht : t ∈ K₁.tets) (r₀ : Fin 4),
    fc1sbBSlots K₁ t = [r₀] →
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let F₂ := {u ∈ stdTetSet3 | fc1sbStdBary u r₀ = 0}
    (fc1sbCh2 K₁ M_grid ℒ t).Nonempty ∧
    (⋃ τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t, arrClosedFace planes_t 2 τ₂) = F₂ ∧
    (∀ τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t,
      ∀ s : Fin 4, s ≠ r₀ → 0 < fc1sbStdBary (arrBary planes_t 2 τ₂) s) ∧
    (∀ fl ∈ fc1sbFlags3 K₁ M_grid ℒ t,
      let u₀ := arrBary planes_t 2 fl.1
      let u₁ := arrBary planes_t 2 fl.2.1
      let u₂ := arrBary planes_t 2 fl.2.2
      u₀ ∈ F₂ ∧ u₁ ∈ F₂ ∧ u₂ ∈ F₂ ∧
      det3Vec (u₀ - fc1sbStdCorner r₀) (u₁ - fc1sbStdCorner r₀) (u₂ - fc1sbStdCorner r₀) ≠ 0)) ∧
  (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (_ht : t ∈ K₁.tets) (r₀ r₁ : Fin 4),
    fc1sbBSlots K₁ t = [r₀, r₁] →
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let E₁ := {u ∈ stdTetSet3 | fc1sbStdBary u r₀ = 0 ∧ fc1sbStdBary u r₁ = 0}
    (fc1sbCh1 K₁ M_grid ℒ t).Nonempty ∧
    (⋃ τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t, arrClosedFace planes_t 2 τ₁) = E₁ ∧
    (∀ τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t,
      ∀ s : Fin 4, s ≠ r₀ → s ≠ r₁ → 0 < fc1sbStdBary (arrBary planes_t 2 τ₁) s) ∧
    (∀ fl ∈ fc1sbFlags2 K₁ M_grid ℒ t,
      let u₀ := arrBary planes_t 2 fl.1
      let u₁ := arrBary planes_t 2 fl.2
      u₀ ∈ E₁ ∧ u₁ ∈ E₁ ∧
      det3Vec (fc1sbStdCorner r₁ - fc1sbStdCorner r₀)
              (u₀ - fc1sbStdCorner r₀) (u₁ - fc1sbStdCorner r₀) ≠ 0)) ∧
  (∀ t ∈ K₁.tets,
   ∀ τ_a ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
   ∀ τ_b ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
    arrSignLe τ_a τ_b →
    arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_b ∈ stdTetSet3 →
    dist (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_a))
         (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_b)) < δ_mesh)

def wtIsRawPAWaistBand2D (e_rim : R3 → Torus3) (f_band : ℝ × ℝ → ℝ × ℝ)
    (m₁ m₂ : ℤ) : Prop :=
  Continuous f_band ∧
  Int.gcd m₁ m₂ = 1 ∧
  (∀ θ s : ℝ,
    f_band (θ + 1, s) = ((f_band (θ, s)).1 + (m₁ : ℝ), (f_band (θ, s)).2 + (m₂ : ℝ))) ∧
  Set.InjOn
    (fun p : ℝ × ℝ =>
      ((QuotientAddGroup.mk (f_band p).1, QuotientAddGroup.mk (f_band p).2) : wtTorus2))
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


noncomputable def wtPushBaryLin {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) :
    (Fin n₁ → ℝ) →ₗ[ℝ] (Fin n₂ → ℝ) where
  toFun := pushBary φ
  map_add' x y := by
    ext j
    simp only [pushBary, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r x := by
    ext j
    simp only [pushBary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

def ssbcComplexVerts {n : ℕ} (T : Finset (Finset (Fin n))) : Finset (Fin n) :=
  T.biUnion id


def ssbcComplexEdges {n : ℕ} (T : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  T.biUnion (fun s => s.powersetCard 2)


def ssbcComplexEuler {n : ℕ} (T : Finset (Finset (Fin n))) : ℤ :=
  ((ssbcComplexVerts T).card : ℤ) - ((ssbcComplexEdges T).card : ℤ) + (T.card : ℤ)


def ssbcComplexCarrier (n : ℕ) (T : Finset (Finset (Fin n))) : Set (Fin n → ℝ) :=
  ⋃ s ∈ T, zhSimplexCarrier n s

noncomputable def sbgStdTetVert4 (j : Fin 4) : R3 :=
  ![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
    BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j


def IsSBGBdryCellPlaneSpec {n_W : ℕ} (M₁ : ZHCombMan3)
    (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin n_W → ℝ))
    (T_minus T_plus : Set (Fin M₁.n → ℝ))
    (g'₁_slab : (Fin n_W → ℝ) → Torus3)
    (bdryCellPlanes : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → List (R3 × ℝ)) : Prop :=
  ∀ t_M ∈ M₁.tets, ∀ A_sub : R3 →ᵃ[ℝ] R3,
    Function.Injective A_sub →
    A_sub '' stdTetSet3 ⊆ stdTetSet3 →
    (∀ p ∈ bdryCellPlanes t_M,
      (∀ u ∈ stdTetSet3, inner ℝ p.1 (A_sub u) ≤ p.2) ∨
      (∀ u ∈ stdTetSet3, p.2 ≤ inner ℝ p.1 (A_sub u))) →
    ∀ a b c : Fin 4, a < b → b < c →
      let F_sub : Set R3 := convexHull ℝ {sbgStdTetVert4 a, sbgStdTetVert4 b, sbgStdTetVert4 c}
      (((∀ u ∈ F_sub, ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u)) ∈ ι₁ '' T_minus) →
        ∃ L_F : R3 →ᵃ[ℝ] (ℝ × ℝ),
          ∀ u ∈ F_sub,
            (QuotientAddGroup.mk (-(1 / 8 : ℝ)),
              (QuotientAddGroup.mk (L_F u).1, QuotientAddGroup.mk (L_F u).2)) =
              g'₁_slab (ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u)))) ∧
       ((∀ u ∈ F_sub, ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u)) ∈ ι₁ '' T_plus) →
        ∃ L_F : R3 →ᵃ[ℝ] (ℝ × ℝ),
          ∀ u ∈ F_sub,
            (QuotientAddGroup.mk (1 / 8 : ℝ),
              (QuotientAddGroup.mk (L_F u).1, QuotientAddGroup.mk (L_F u).2)) =
              g'₁_slab (ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u)))))


def IsSBGOuterMeshSpec (W₁₁ M₁ M₁_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_minus T_plus : Set (Fin M₁.n → ℝ))
    (T'_minus T'_plus S_mid₁ : Set (Fin M₁_ext.n → ℝ))
    (r₂ r_mid δ_target : ℝ)
    (bdryCellPlanes : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → List (R3 × ℝ)) : Prop :=
  M₁_ext.tets ≠ [] ∧
  (M₁_ext.tets.map zhTetFinset).Nodup ∧
  (∀ t ∈ M₁_ext.tets, (zhTetFinset t).card = 4) ∧
  Set.InjOn ι₁_ext M₁_ext.carrier ∧
  ι₁_ext '' M₁_ext.carrier =
    (ι₁ '' M₁.carrier) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) ∧
  IsClosed T'_minus ∧
  IsClosed T'_plus ∧
  IsClosed S_mid₁ ∧
  Disjoint T'_minus T'_plus ∧
  Disjoint T'_minus S_mid₁ ∧
  Disjoint T'_plus S_mid₁ ∧
  M₁_ext.bdryCarrier = T'_minus ∪ T'_plus ∪ S_mid₁ ∧
  ι₁_ext '' T'_minus = ι₁ '' T_minus ∧
  ι₁_ext '' T'_plus = ι₁ '' T_plus ∧
  (∀ t ∈ M₁_ext.tets,
    (ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t) ⊆
      zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) ∨
    ((∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3,
        ‖ι₁_ext (zhStdTetEmbed M₁_ext.n t u) - ι₁_ext (zhStdTetEmbed M₁_ext.n t v)‖ < δ_target) ∧
     ∃ (t_M : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) (A_sub : R3 →ᵃ[ℝ] R3),
       t_M ∈ M₁.tets ∧
       Function.Injective A_sub ∧
       A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
       (∀ u ∈ stdTetSet3,
         ι₁_ext (zhStdTetEmbed M₁_ext.n t u) = ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u))) ∧
       (∀ p ∈ bdryCellPlanes t_M,
         (∀ u ∈ stdTetSet3, inner ℝ p.1 (A_sub u) ≤ p.2) ∨
         (∀ u ∈ stdTetSet3, p.2 ≤ inner ℝ p.1 (A_sub u)))))

noncomputable def ssbccpUcaChiPlus (x : R3) : ℝ × ℝ :=
  let r := max (|x 0|) (|x 1|)
  if x 2 = 1 / 2 ∧ r ≤ 3 / 2 then (x 0, x 1)
  else ssbccpISym2D (x 2 + 1) (ssbccpRhoSym2D (x 0) (x 1))


noncomputable def ssbccpUcaChiPlusInv (u : ℝ × ℝ) : R3 :=
  let ru := max (|u.1|) (|u.2|)
  if ru ≤ 3 / 2 then BraidClosure.mkR3 u.1 u.2 (1 / 2)
  else
    let xy := ssbccpISym2D (3 / 2) (ssbccpRhoSym2D u.1 u.2)
    BraidClosure.mkR3 xy.1 xy.2 (ru - 1)


noncomputable def ssbccpUcaCupPlusFaceCells : List PolyCell3 :=
  [ [(BraidClosure.mkR3 1 0 0, 3 / 2), (BraidClosure.mkR3 (-1) 0 0, 3 / 2),
     (BraidClosure.mkR3 0 1 0, 3 / 2), (BraidClosure.mkR3 0 (-1) 0, 3 / 2),
     (BraidClosure.mkR3 0 0 1, 1 / 2), (BraidClosure.mkR3 0 0 (-1), -(1 / 2))],
    [(BraidClosure.mkR3 1 0 0, 3 / 2), (BraidClosure.mkR3 (-1) 0 0, -(3 / 2)),
     (BraidClosure.mkR3 0 1 0, 3 / 2), (BraidClosure.mkR3 0 (-1) 0, 3 / 2),
     (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), -(1 / 2))],
    [(BraidClosure.mkR3 1 0 0, -(3 / 2)), (BraidClosure.mkR3 (-1) 0 0, 3 / 2),
     (BraidClosure.mkR3 0 1 0, 3 / 2), (BraidClosure.mkR3 0 (-1) 0, 3 / 2),
     (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), -(1 / 2))],
    [(BraidClosure.mkR3 1 0 0, 3 / 2), (BraidClosure.mkR3 (-1) 0 0, 3 / 2),
     (BraidClosure.mkR3 0 1 0, 3 / 2), (BraidClosure.mkR3 0 (-1) 0, -(3 / 2)),
     (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), -(1 / 2))],
    [(BraidClosure.mkR3 1 0 0, 3 / 2), (BraidClosure.mkR3 (-1) 0 0, 3 / 2),
     (BraidClosure.mkR3 0 1 0, -(3 / 2)), (BraidClosure.mkR3 0 (-1) 0, 3 / 2),
     (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), -(1 / 2))] ]


noncomputable def ssbccpUcaBoxPlusCell : PolyCell3 :=
  [(BraidClosure.mkR3 1 0 0, 7 / 4), (BraidClosure.mkR3 (-1) 0 0, 7 / 4),
   (BraidClosure.mkR3 0 1 0, 7 / 4), (BraidClosure.mkR3 0 (-1) 0, 7 / 4),
   (BraidClosure.mkR3 0 0 1, 7 / 8), (BraidClosure.mkR3 0 0 (-1), -(3 / 8))]


def rrcsToVboxLin (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun q := (ρ_d * q.1 * d_k.1 - ρ_n * q.2 * d_k.2, ρ_d * q.1 * d_k.2 + ρ_n * q.2 * d_k.1)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r q := by ext <;> dsimp <;> ring


def rrcsToVboxAff (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun q := vboxPtDN c_k d_k (ρ_d * q.1) (ρ_n * q.2)
  linear := rrcsToVboxLin d_k ρ_d ρ_n
  map_vadd' p v := by ext <;> simp [vboxPtDN, rrcsToVboxLin] <;> ring


noncomputable def rrcsToUnitSqLin (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v := ((v.1 * d_k.1 + v.2 * d_k.2) / ρ_d, (v.1 * (-d_k.2) + v.2 * d_k.1) / ρ_n)
  map_add' u v := by ext <;> dsimp <;> ring
  map_smul' r v := by ext <;> dsimp <;> ring


noncomputable def rrcsToUnitSqAff (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun p :=
    (((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) / ρ_d,
     ((p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1) / ρ_n)
  linear := rrcsToUnitSqLin d_k ρ_d ρ_n
  map_vadd' p v := by ext <;> simp [rrcsToUnitSqLin] <;> ring


def rrcsUnitSqSegs (qL qR : ℝ × ℝ) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  [((-1, -1), (1, -1)), ((1, -1), qR), (qR, (1, 1)),
   ((1, 1), (-1, 1)), ((-1, 1), qL), (qL, (-1, -1))]


noncomputable def subdivSegChain2D (K : ℕ) (a b : ℝ × ℝ) : List (ℝ × ℝ) :=
  List.ofFn (fun j : Fin K =>
    let t : ℝ := (j.val : ℝ) / ((K - 1 : ℕ) : ℝ)
    (1 - t) • a + t • b)


def unitSqTopPoly (C : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  C ++ [(1, 1), (-1, 1)]


def unitSqBotPoly (C : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  C.reverse ++ [(-1, -1), (1, -1)]


def IsUnitSqSpanChain (C : List (ℝ × ℝ)) : Prop :=
  2 ≤ C.length ∧
  ∀ h0 : 0 < C.length, ∀ hL : C.length - 1 < C.length,
    let aL := C[0]'h0
    let aR := C[C.length - 1]'hL
    (aL.1 = -1 ∧ |aL.2| < 1) ∧
    (aR.1 = 1 ∧ |aR.2| < 1) ∧
    polyChainSet2D C \ {aL, aR} ⊆ {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1} ∧
    (∀ i j : Fin (C.length - 1),
      let s_i := segment ℝ (C[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (C[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
      let s_j := segment ℝ (C[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
        (C[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))
      C[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ≠
        C[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∧
      (i.val + 1 = j.val →
        s_i ∩ s_j = {C[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))}) ∧
      (i.val + 1 < j.val → Disjoint s_i s_j))

def SSBCRefRank2CoverSpec (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)) : Prop :=
  ∀ t ∈ N.tets,
    let planes_t := ssbcTetPlanes N Λ t
    let ch_t := ssbcTetChambers N Λ t
    ∀ τ₂ ∈ arrActiveVerts planes_t 2 ch_t,
      arrRank planes_t τ₂ = 2 →
      let b₂ := arrBary planes_t 2 τ₂
      let C_in := @Finset.filter _
        (fun τ₃ : ArrSign planes_t.length => arrSignLe τ₂ τ₃)
        (Classical.decPred _) ch_t
      (b₂ ∈ wtOpenTet3 →
        C_in.card = 2 ∧
        ∀ j : Fin N.n, 0 < zhStdTetEmbed N.n t b₂ j ↔ j ∈ zhTetFinset t) ∧
      (b₂ ∉ wtOpenTet3 →
        C_in.card = 1 ∧
        ∃ g : Finset (Fin N.n),
          g ⊆ zhTetFinset t ∧
          g.card = 3 ∧
          (∀ j : Fin N.n, 0 < zhStdTetEmbed N.n t b₂ j ↔ j ∈ g) ∧
          (∀ x ∈ arrClosedFace planes_t 2 τ₂,
            zhStdTetEmbed N.n t x ∈ zhSimplexCarrier N.n g))


def SSBCRefBdryFaceBridgeSpec (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)) : Prop :=
  let N' := ssbcRefMan3 N Λ
  (∀ f : Finset (Fin N'.n), N'.isBdryFace f →
    ∃ g : Finset (Fin N.n), N.isBdryFace g ∧
      ∀ u ∈ f, ssbcBaseVert N Λ u ∈ zhSimplexCarrier N.n g) ∧
  (∀ (t₀ : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht₀ : t₀ ∈ N.tets)
     (g : Finset (Fin N.n)),
    N.isBdryFace g →
    g ⊆ zhTetFinset t₀ →
    let planes₀ := ssbcTetPlanes N Λ t₀
    let ch₀ := ssbcTetChambers N Λ t₀
    let K₀ := ssbcTetComb N Λ t₀
    ∀ (f_loc : Finset (Fin K₀.n)),
      f_loc.card = 3 →
      (∃ τ₀ ∈ arrActiveVerts planes₀ 2 ch₀,
       ∃ τ₁ ∈ arrActiveVerts planes₀ 2 ch₀,
       ∃ τ₂ ∈ arrActiveVerts planes₀ 2 ch₀,
         arrRank planes₀ τ₀ = 0 ∧
         arrRank planes₀ τ₁ = 1 ∧
         arrRank planes₀ τ₂ = 2 ∧
         arrSignLe τ₀ τ₁ ∧
         arrSignLe τ₁ τ₂ ∧
         f_loc.image (arrVertOf planes₀ 2 ch₀) = {τ₀, τ₁, τ₂} ∧
         zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₂) ∈ zhSimplexCarrier N.n g) →
      N'.isBdryFace (f_loc.image (ssbcVertIdx N Λ t₀ ht₀)))

noncomputable def fc1sacfRimSign (c : ℝ) : ℝ :=
  if 1 / 2 ≤ c then 1 else if c ≤ -(1 / 2 : ℝ) then -1 else 0


noncomputable def fc1sacfUnfoldLin (q₀ : R3) : R3 →ₗ[ℝ] (ℝ × ℝ) where
  toFun u :=
    let ε_z : ℝ := if q₀ 2 = -(1 / 2 : ℝ) then 1 else -1
    let s₀ : ℝ := fc1sacfRimSign (q₀ 0)
    let s₁ : ℝ := fc1sacfRimSign (q₀ 1)
    (u 0 - ε_z * s₀ * u 2, u 1 - ε_z * s₁ * u 2)
  map_add' x y := by
    ext <;> dsimp <;> ring
  map_smul' r x := by
    ext <;> dsimp <;> ring


noncomputable def fc1sacfUnfoldAff (q₀ : R3) : R3 →ᵃ[ℝ] (ℝ × ℝ) :=
  (fc1sacfUnfoldLin q₀).toAffineMap +
    AffineMap.const ℝ R3 (-(fc1sacfUnfoldLin q₀ q₀))


def FC1SACFFlatLinkEngine : Prop :=
  ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N) (Ψ : (Fin N → ℝ) → ℝ × ℝ) (r : ℝ),
    tris.Nodup →
    (∀ f ∈ tris, f.card = 3) →
    v ∈ surf2Verts N tris →
    0 < r →
    Ψ (Pi.single v 1) = (0, 0) →
    Set.InjOn Ψ {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f} →
    (∀ f ∈ tris, v ∈ f → ∃ A : (Fin N → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ A (zhSimplexCarrier N f)) →
    {p : ℝ × ℝ | |p.1| < r ∧ |p.2| < r} ⊆
      Ψ '' {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f} →
    let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2


def FC1SACFClosedFaceSimplexSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (X₀₁ : Finset (Fin K₁.n))
    (E_safe : R3 → (Fin K₁.n → ℝ))
    (cells_E : List PolyCell3)
    (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (δ_surg : ℝ)
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
  let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀')) ∧
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
    Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t'))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
    ∀ v ∈ zhTetFinset t', ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty →
    ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ fc1SurfTris K' X₀_ref ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all)) ∧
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
  (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty → s' ⊆ X₀_ref →
    ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all) ∧
  (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty → s' ⊆ X₀' →
    (ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all \ A_open ∨
     ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg ∨
     ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos)) ∧
  (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
    (∃ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) ∧ ι_ref z ∈ S_all) →
    s' ⊆ X₀_ref ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all) ∧
  (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
    (∃ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) ∧ ι_ref z ∈ D_neg) →
    s' ⊆ X₀' ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg ∧
    ∃ H ∈ cells_E, ∀ z ∈ zhSimplexCarrier K'.n s',
      fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z) ∈ polyCellSet H ∧
      E_safe (fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z)) = ι_ref z) ∧
  (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
    (∃ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) ∧ ι_ref z ∈ D_pos) →
    s' ⊆ X₀' ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos ∧
    ∃ H ∈ cells_E, ∀ z ∈ zhSimplexCarrier K'.n s',
      fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z) ∈ polyCellSet H ∧
      E_safe (fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z)) = ι_ref z) ∧
  (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
    (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty →
    ι_ref '' zhSimplexCarrier K'.n s' ⊆ E_safe '' closedCube3 1 →
    ∃ H ∈ cells_E, ∀ z ∈ zhSimplexCarrier K'.n s',
      fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z) ∈ polyCellSet H ∧
      E_safe (fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z)) = ι_ref z)

def zhUdebhcIsEdgeWalk {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (DVerts : Finset (Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (e : Finset (Fin K₁.n)) (b : Bool)
    (ts : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (vs : List (Fin K₁.n)) : Prop :=
  1 ≤ ts.length ∧
  vs.length = ts.length + 1 ∧
  ts.Nodup ∧
  vs.Nodup ∧
  (∀ h0 : 0 < vs.length, vs[0]'h0 ∈ DVerts) ∧
  (∀ (h0v : 0 < vs.length) (h0t : 0 < ts.length),
    ∀ t ∈ K₁.tets, e ∪ {vs[0]'h0v} ⊆ tetFinset t → sideOfTet t = b → t = ts[0]'h0t) ∧
  (∀ (r : ℕ) (hr : r < ts.length) (hv0 : r < vs.length) (hv1 : r + 1 < vs.length),
    ts[r]'hr ∈ K₁.tets ∧
    sideOfTet (ts[r]'hr) = b ∧
    vs[r]'hv0 ∉ e ∧
    vs[r + 1]'hv1 ∉ e ∧
    vs[r]'hv0 ≠ vs[r + 1]'hv1 ∧
    tetFinset (ts[r]'hr) = e ∪ {vs[r]'hv0, vs[r + 1]'hv1}) ∧
  (∀ (r : ℕ) (hr : r + 1 < ts.length) (hv1 : r + 1 < vs.length),
    vs[r + 1]'hv1 ∉ DVerts ∧
    ¬ K₁.isBdryFace (e ∪ {vs[r + 1]'hv1}) ∧
    ts[r + 1]'hr ≠ ts[r]'(Nat.lt_of_succ_lt hr))


def zhUdebhcMkAltChain {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (DVerts e : Finset (Fin K₁.n))
    (ts : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (vs : List (Fin K₁.n)) : List (Finset (Fin K₁.n)) :=
  if hL : ts.length < vs.length then
    let N_ch := if vs[ts.length]'hL ∈ DVerts then 2 * ts.length - 1 else 2 * ts.length
    (List.range N_ch).map (fun m =>
      if m % 2 = 0 then
        if hm : m / 2 < ts.length then tetFinset (ts[m / 2]'hm) else ∅
      else
        if hm : m / 2 + 1 < vs.length then e ∪ {vs[m / 2 + 1]'hm} else ∅)
  else []

noncomputable def rcfb_orientFlagTri (K₁ : CombMan3) (u : Fin K₁.n)
    (b₁ b₂ b₃ : Fin K₁.n → ℝ) : (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) :=
  @ite _ (0 < det3Vec (K₁.geomMap b₁ - K₁.pos u)
                      (K₁.geomMap b₂ - K₁.pos u)
                      (K₁.geomMap b₃ - K₁.pos u))
    (Classical.propDecidable _) (b₁, b₂, b₃) (b₁, b₃, b₂)


noncomputable def rcfb_buildResFlags (K₁ : CombMan3)
    (DVerts : Finset (Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (u : Fin K₁.n) (b : Bool) : List (ResFlagItem K₁) :=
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
          (w, s₂, t₁, rcfb_orientFlagTri K₁ u b₁ b₂ b₃))))
  else []


def rcfb_buildBdryChain {n : ℕ} (u : Fin n) (vs : List (Fin n)) :
    List (Finset (Fin n) × Finset (Fin n)) :=
  (List.finRange (vs.length - 2)).flatMap (fun m =>
    let v₀ := vs[m.val]'(by omega)
    let v₁ := vs[m.val + 1]'(by omega)
    let v₂ := vs[m.val + 2]'(by omega)
    let F_lo : Finset (Fin n) := {u, v₀, v₁}
    let e_mid : Finset (Fin n) := {u, v₁}
    let F_hi : Finset (Fin n) := {u, v₁, v₂}
    [(F_lo, e_mid), (e_mid, F_hi)])


def RCFB_ValidBdryArcWalk (K₁ : CombMan3)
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

noncomputable def ssbccpUcaCollarBoxPlusCells : List PolyCell3 :=
  [ boxPolyCell (BraidClosure.mkR3 (-(7 / 4)) (-(7 / 4)) (3 / 8)) (BraidClosure.mkR3 (7 / 4) (7 / 4) (5 / 8)),
    boxPolyCell (BraidClosure.mkR3 (11 / 8) (-(7 / 4)) (3 / 8)) (BraidClosure.mkR3 (7 / 4) (7 / 4) (7 / 8)),
    boxPolyCell (BraidClosure.mkR3 (-(7 / 4)) (-(7 / 4)) (3 / 8)) (BraidClosure.mkR3 (-(11 / 8)) (7 / 4) (7 / 8)),
    boxPolyCell (BraidClosure.mkR3 (-(7 / 4)) (11 / 8) (3 / 8)) (BraidClosure.mkR3 (7 / 4) (7 / 4) (7 / 8)),
    boxPolyCell (BraidClosure.mkR3 (-(7 / 4)) (-(7 / 4)) (3 / 8)) (BraidClosure.mkR3 (7 / 4) (-(11 / 8)) (7 / 8)) ]


def SSBCCPUcaCollarCupEngineSpec : Prop :=
  (∀ (X : Set R3) (planes : List (R3 × ℝ)) (cells : List PolyCell3),
    IsPolyCellPartition X cells →
    let cells' := ocSplitPolyCellsMany planes cells
    IsPolyCellPartition X cells' ∧
    (∀ K ∈ cells', ∃ H ∈ cells, polyCellSet K ⊆ polyCellSet H) ∧
    (∀ K ∈ cells', ∀ p ∈ planes,
      (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
      (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x))) ∧
  (∀ (H_X : PolyCell3) (Y : Set R3) (n : ℕ) (G : R3 → R3) (E : R3 → (Fin n → ℝ)),
    let X := polyCellSet H_X
    (interior X).Nonempty →
    IsPiecewiseAffineMapOn X G →
    Set.MapsTo G X Y →
    IsZHChartPAOn Y E →
    IsZHChartPAOn X (E ∘ G)) ∧
  (∀ (n : ℕ) (C : Set (Fin n → ℝ)) (Qs : List (List ((Fin n → ℝ) →ᵃ[ℝ] ℝ))),
    Convex ℝ C →
    C.Nonempty →
    (∀ w ∈ C, ∃ I ∈ Qs, ∀ u ∈ I, u w ≤ 0) →
    (∀ I ∈ Qs, ∀ u ∈ I, (∀ w ∈ C, u w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ u w)) →
    ∃ I ∈ Qs, ∀ w ∈ C, ∀ u ∈ I, u w ≤ 0) ∧
  ContinuousOn ssbccpUcaChiPlus ssbccpCupPlusSet ∧
  ContinuousOn ssbccpUcaChiPlusInv {u : ℝ × ℝ | max (|u.1|) (|u.2|) ≤ 2} ∧
  Set.MapsTo ssbccpUcaChiPlus ssbccpCupPlusSet {u : ℝ × ℝ | max (|u.1|) (|u.2|) ≤ 2} ∧
  Set.MapsTo ssbccpUcaChiPlusInv {u : ℝ × ℝ | max (|u.1|) (|u.2|) ≤ 2} ssbccpCupPlusSet ∧
  (∀ x ∈ ssbccpCupPlusSet, ssbccpUcaChiPlusInv (ssbccpUcaChiPlus x) = x) ∧
  (∀ u : ℝ × ℝ, max (|u.1|) (|u.2|) ≤ 2 → ssbccpUcaChiPlus (ssbccpUcaChiPlusInv u) = u) ∧
  (∀ x ∈ ssbccpCupPlusSet, x 2 ≤ 13 / 16 →
    max (|(ssbccpUcaChiPlus x).1|) (|(ssbccpUcaChiPlus x).2|) ≤ 29 / 16) ∧
  (ssbccpCupPlusSet = {x : R3 | ∃ F ∈ ssbccpUcaCupPlusFaceCells, x ∈ polyCellSet F}) ∧
  (∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2, ssbccpCupPlusFwd x τ ∈ ssbcPlugBox) ∧
  (∀ F ∈ ssbccpUcaCupPlusFaceCells, ∀ x₀ ∈ polyCellSet F, ∀ x₁ ∈ polyCellSet F, ∀ x₂ ∈ polyCellSet F,
    IsPiecewiseAffineMapOn (pecsStdTriPrism3 (-2) 2)
      (fun x => ssbccpCupPlusFwd ((1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂) (x 2))) ∧
  (∀ y ∈ polyCellSet ssbccpUcaBoxPlusCell, (ssbccpCupPlusInv y).1 ∈ ssbccpCupPlusSet) ∧
  ({y ∈ polyCellSet ssbccpUcaBoxPlusCell | ssbcTauPlug y ≤ 2} =
    {y : R3 | ∃ B ∈ ssbccpUcaCollarBoxPlusCells, y ∈ polyCellSet B}) ∧
  (∀ B ∈ ssbccpUcaCollarBoxPlusCells,
    IsPiecewiseAffineMapOn (polyCellSet B)
      (fun y => BraidClosure.mkR3
        (ssbccpUcaChiPlus (ssbccpCupPlusInv y).1).1
        (ssbccpUcaChiPlus (ssbccpCupPlusInv y).1).2
        (ssbcTauPlug y)))

def rotBoxOnFace (c_k d_k : ℝ × ℝ) (ρ_d ρ_n z_a z_b : ℝ) (m : Fin 6) (x : R3) : Prop :=
  match m.val with
  | 0 => (x 0 - c_k.1) * d_k.1 + (x 1 - c_k.2) * d_k.2 = ρ_d
  | 1 => (x 0 - c_k.1) * d_k.1 + (x 1 - c_k.2) * d_k.2 = -ρ_d
  | 2 => (x 0 - c_k.1) * (-d_k.2) + (x 1 - c_k.2) * d_k.1 = ρ_n
  | 3 => (x 0 - c_k.1) * (-d_k.2) + (x 1 - c_k.2) * d_k.1 = -ρ_n
  | 4 => x 2 = z_b
  | _ => x 2 = z_a


noncomputable def rotBoxFaceVal (c_k d_k : ℝ × ℝ) (ρ_d ρ_n z_a z_b : ℝ)
    (q : R3) (m : Fin 6) (w : R3) : ℝ :=
  let uq := (q 0 - c_k.1) * d_k.1 + (q 1 - c_k.2) * d_k.2
  let vq := (q 0 - c_k.1) * (-d_k.2) + (q 1 - c_k.2) * d_k.1
  let u0 := w 0 * d_k.1 + w 1 * d_k.2
  let v0 := w 0 * (-d_k.2) + w 1 * d_k.1
  match m.val with
  | 0 => u0 / (ρ_d - uq)
  | 1 => (-u0) / (ρ_d + uq)
  | 2 => v0 / (ρ_n - vq)
  | 3 => (-v0) / (ρ_n + vq)
  | 4 => w 2 / (z_b - q 2)
  | _ => (-w 2) / (q 2 - z_a)


noncomputable def rotBoxGauge (c_k d_k : ℝ × ℝ) (ρ_d ρ_n z_a z_b : ℝ) (q w : R3) : ℝ :=
  let f := rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q
  max (max (max (f ⟨0, by decide⟩ w) (f ⟨1, by decide⟩ w))
           (max (f ⟨2, by decide⟩ w) (f ⟨3, by decide⟩ w)))
      (max (f ⟨4, by decide⟩ w) (f ⟨5, by decide⟩ w))


noncomputable def rotBoxConeMap (c_k d_k : ℝ × ℝ) (ρ_d ρ_n z_a z_b : ℝ)
    (q_src q_dst : R3) (g_bdry : R3 → R3) (x : R3) : R3 :=
  let r := rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q_src (x - q_src)
  q_dst + r • (g_bdry (q_src + r⁻¹ • (x - q_src)) - q_dst)


noncomputable def rotBoxWallTris12 (c_k d_k : ℝ × ℝ) (ρ_d ρ_n z_a z_b : ℝ)
    (aL_key aR_key aL_top aR_top : ℝ × ℝ) : List (R3 × R3 × R3) :=
  (List.finRange 6).flatMap (fun k =>
    let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_key aR_key)[k.val]'(by simp [vboxBdrySegs])
    let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_top aR_top)[k.val]'(by simp [vboxBdrySegs])
    let P₁ := liftPt2D z_a s_lo.1
    let Q₁ := liftPt2D z_a s_lo.2
    let P₂ := liftPt2D z_b s_hi.1
    let Q₂ := liftPt2D z_b s_hi.2
    if @decide (LexLt2D s_lo.1 s_lo.2) (Classical.propDecidable _) then
      [(P₁, Q₁, Q₂), (P₁, Q₂, P₂)]
    else
      [(Q₁, P₂, P₁), (Q₁, Q₂, P₂)])


noncomputable def rotBoxSingleBdryTris (c_k d_k : ℝ × ℝ) (ρ_d ρ_n z_a z_b : ℝ)
    (aL_key aR_key aL_top aR_top : ℝ × ℝ)
    (tris_bot tris_top : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : List (R3 × R3 × R3) :=
  (tris_bot.map (fun t => (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1))) ++
  (tris_top.map (fun t => (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2))) ++
  rotBoxWallTris12 c_k d_k ρ_d ρ_n z_a z_b aL_key aR_key aL_top aR_top

def fc1tpcTetCutRaw (k : ℕ) : List (Fin 16 × Fin 16 × Fin 16) :=
  ((List.finRange 4).filter (fun i₀ => decide (k ≤ i₀.val))).flatMap fun i₀ =>
    ((List.finRange 4).filter (fun i₁ => decide (i₁ ≠ i₀))).flatMap fun i₁ =>
      ((List.finRange 4).filter (fun i₂ => decide (i₂ ≠ i₀ ∧ i₂ ≠ i₁))).map fun i₂ =>
        (⟨(2 ^ i₀.val) % 16, Nat.mod_lt _ (by decide)⟩,
         ⟨(2 ^ i₀.val + 2 ^ i₁.val) % 16, Nat.mod_lt _ (by decide)⟩,
         ⟨(2 ^ i₀.val + 2 ^ i₁.val + 2 ^ i₂.val) % 16, Nat.mod_lt _ (by decide)⟩)


def fc1tpcFaceCutRaw (k : ℕ) : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0 : Fin 10), 1].flatMap fun apex =>
    ((List.finRange 3).filter (fun i₀ => decide (k ≤ i₀.val))).flatMap fun i₀ =>
      ((List.finRange 3).filter (fun i₁ => decide (i₁ ≠ i₀))).map fun i₁ =>
        (apex,
         ⟨(2 + 2 ^ i₀.val) % 10, Nat.mod_lt _ (by decide)⟩,
         ⟨(2 + 2 ^ i₀.val + 2 ^ i₁.val) % 10, Nat.mod_lt _ (by decide)⟩)


def fc1tpcMaskSet4 (m : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter (fun i : Fin 4 => m.val.testBit i.val)


def fc1tpcMaskSet3 (m : Fin 10) : Finset (Fin 3) :=
  Finset.univ.filter (fun i : Fin 3 => (m.val - 2).testBit i.val)


def fc1tpcTriHasVert {N : ℕ} (t : Fin N × Fin N × Fin N) (v : Fin N) : Bool :=
  v == t.1 || v == t.2.1 || v == t.2.2


def fc1tpcRawVerts (N : ℕ) (rawTris : List (Fin N × Fin N × Fin N)) : List (Fin N) :=
  (List.finRange N).filter (fun v => rawTris.any (fun t => fc1tpcTriHasVert t v))


def fc1tpcAllPairsLt (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun a =>
    ((List.finRange N).filter (fun b => decide (a < b))).map fun b => (a, b)


def fc1tpcTriHasPair {N : ℕ} (t : Fin N × Fin N × Fin N) (e : Fin N × Fin N) : Bool :=
  fc1tpcTriHasVert t e.1 && fc1tpcTriHasVert t e.2


def fc1tpcRawEdges (N : ℕ) (rawTris : List (Fin N × Fin N × Fin N)) : List (Fin N × Fin N) :=
  (fc1tpcAllPairsLt N).filter (fun e => rawTris.any (fun t => fc1tpcTriHasPair t e))


def fc1tpcSameSet3 {N : ℕ} (t₁ t₂ : Fin N × Fin N × Fin N) : Bool :=
  fc1tpcTriHasVert t₂ t₁.1 && fc1tpcTriHasVert t₂ t₁.2.1 && fc1tpcTriHasVert t₂ t₁.2.2 &&
  fc1tpcTriHasVert t₁ t₂.1 && fc1tpcTriHasVert t₁ t₂.2.1 && fc1tpcTriHasVert t₁ t₂.2.2


def fc1tpcNoDupSets3 {N : ℕ} : List (Fin N × Fin N × Fin N) → Bool
  | [] => true
  | t :: ts => !(ts.any (fun t' => fc1tpcSameSet3 t t')) && fc1tpcNoDupSets3 ts


def fc1tpcOppPair {N : ℕ} (t : Fin N × Fin N × Fin N) (v : Fin N) : Fin N × Fin N :=
  if v == t.1 then (t.2.1, t.2.2)
  else if v == t.2.1 then (t.1, t.2.2)
  else (t.1, t.2.1)


def fc1tpcReachStep {N : ℕ} (V : List (Fin N)) (E : List (Fin N × Fin N))
    (vis : List (Fin N)) : List (Fin N) :=
  V.filter (fun w => vis.any (fun x => x == w) ||
    E.any (fun e =>
      (vis.any (fun x => x == e.1) && e.2 == w) ||
      (vis.any (fun x => x == e.2) && e.1 == w)))


def fc1tpcReachIter {N : ℕ} (V : List (Fin N)) (E : List (Fin N × Fin N)) :
    ℕ → List (Fin N) → List (Fin N)
  | 0, vis => vis
  | m + 1, vis => fc1tpcReachIter V E m (fc1tpcReachStep V E vis)


def fc1tpcIsPairConn {N : ℕ} (V : List (Fin N)) (E : List (Fin N × Fin N)) : Bool :=
  match V with
  | [] => false
  | v₀ :: _ =>
    let vis := fc1tpcReachIter V E V.length [v₀]
    V.all (fun u => vis.any (fun x => x == u))


def fc1tpcCheckModelDisk (N : ℕ) (rawTris : List (Fin N × Fin N × Fin N)) : Bool :=
  let V := fc1tpcRawVerts N rawTris
  let E := fc1tpcRawEdges N rawTris
  let E_bdry := E.filter (fun e =>
    decide ((rawTris.filter (fun t => fc1tpcTriHasPair t e)).length = 1))
  let V_bdry := (List.finRange N).filter (fun v =>
    E_bdry.any (fun e => v == e.1 || v == e.2))
  (!rawTris.isEmpty) &&
  fc1tpcNoDupSets3 rawTris &&
  rawTris.all (fun t => decide (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)) &&
  E.all (fun e =>
    let cnt := (rawTris.filter (fun t => fc1tpcTriHasPair t e)).length
    decide (cnt = 1 ∨ cnt = 2)) &&
  V.all (fun v =>
    let lkRaw := (rawTris.filter (fun t => fc1tpcTriHasVert t v)).map
      (fun t => fc1tpcOppPair t v)
    let lkV := (List.finRange N).filter (fun u =>
      lkRaw.any (fun p => u == p.1 || u == p.2))
    fc1tpcIsPairConn lkV lkRaw &&
    if V_bdry.any (fun x => x == v) then
      decide ((lkV.filter (fun u =>
        decide ((lkRaw.filter (fun p => u == p.1 || u == p.2)).length = 1))).length = 2) &&
      lkV.all (fun u =>
        let d := (lkRaw.filter (fun p => u == p.1 || u == p.2)).length
        decide (d = 1 ∨ d = 2))
    else
      lkV.all (fun u =>
        decide ((lkRaw.filter (fun p => u == p.1 || u == p.2)).length = 2))) &&
  fc1tpcIsPairConn V E &&
  (!E_bdry.isEmpty) &&
  fc1tpcIsPairConn V_bdry E_bdry &&
  decide ((V.length : ℤ) - (E.length : ℤ) + (rawTris.length : ℤ) = 1)


def Fc1tpcDiskToolkitProp : Prop :=
  (∀ {N₀ N₁ : ℕ} (tris₀ : List (Finset (Fin N₀))) (tris₁ : List (Finset (Fin N₁)))
      (ι : Fin N₀ → Fin N₁),
    IsCombDisk2 N₀ tris₀ →
    Set.InjOn ι (surf2Verts N₀ tris₀ : Set (Fin N₀)) →
    tris₁.Perm (tris₀.map (fun f => f.image ι)) →
    IsCombDisk2 N₁ tris₁) ∧
  (∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) →
    IsCombDisk2 16 ((fc1tpcTetCutRaw k).map (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 16))))) ∧
  (∀ k : ℕ, (k = 1 ∨ k = 2) →
    IsCombDisk2 10 ((fc1tpcFaceCutRaw k).map (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 10))))) ∧
  (∀ {N : ℕ} (a₀ : Fin N) (G_V : Finset (Fin N)) (G_E tris : List (Finset (Fin N))),
    a₀ ∉ G_V →
    G_V.Nonempty →
    G_E.Nodup →
    (∀ g ∈ G_E, g.card = 2 ∧ g ⊆ G_V) →
    IsSimpleGraphConn G_V G_E →
    (∀ u ∈ G_V, (G_E.filter (fun g => decide (u ∈ g))).length = 2) →
    tris.Perm (G_E.map (fun g => insert a₀ g)) →
    IsCombDisk2 N tris)


abbrev Fc1tpcCutSub (K' : ZHCombMan3) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K'.n)) : Type :=
  {q : Fin K_sd.n // ∃ τ_sd ∈ K_sd.tets,
    (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap)) ∧
    q ∈ zhTetFinset τ_sd}


noncomputable def fc1tpcCutVerts (K' : ZHCombMan3) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K'.n)) : Finset (Fin K_sd.n) :=
  Finset.univ.filter (fun q => ∃ τ_sd ∈ K_sd.tets,
    (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap)) ∧
    q ∈ zhTetFinset τ_sd)


noncomputable def fc1tpcRCut (K' : ZHCombMan3) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K'.n)) :
    Fc1tpcCutSub K' vMap K_sd sOf ≃ Fin (fc1tpcCutVerts K' vMap K_sd sOf).card :=
  (Equiv.subtypeEquivRight (fun q => by
    dsimp [fc1tpcCutVerts]
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩,
           fun h => (Finset.mem_filter.mp h).2⟩)).trans
    (fc1tpcCutVerts K' vMap K_sd sOf).equivFin


def fc1tpcCutTetsRaw (K' : ZHCombMan3) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K'.n)) :
    List (Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n) :=
  K_sd.tets.filter (fun τ_sd =>
    decide (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap)))


noncomputable abbrev fc1tpcCutMan3 (K' : ZHCombMan3) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K'.n)) : ZHCombMan3 where
  n := (fc1tpcCutVerts K' vMap K_sd sOf).card
  tets :=
    let r := fc1tpcRCut K' vMap K_sd sOf
    (fc1tpcCutTetsRaw K' vMap K_sd sOf).attach.map fun ⟨τ_sd, hτ⟩ =>
      let h := List.mem_filter.mp hτ
      have h_mem : τ_sd ∈ K_sd.tets := h.1
      have h_cut : ∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap) :=
        of_decide_eq_true h.2
      (r ⟨τ_sd.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩,
       r ⟨τ_sd.2.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩,
       r ⟨τ_sd.2.2.1, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩,
       r ⟨τ_sd.2.2.2, τ_sd, h_mem, h_cut, by simp [zhTetFinset]⟩)


noncomputable def fc1tpcEmbedM (K' : ZHCombMan3) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K'.n)) :
    (Fin (fc1tpcCutMan3 K' vMap K_sd sOf).n → ℝ) →ₗ[ℝ] (Fin K_sd.n → ℝ) where
  toFun w i :=
    if h : ∃ τ_sd ∈ K_sd.tets,
        (∀ p ∈ zhTetFinset τ_sd, ¬ (sOf p ⊆ Finset.univ.image vMap)) ∧
        i ∈ zhTetFinset τ_sd
    then w (fc1tpcRCut K' vMap K_sd sOf ⟨i, h⟩)
    else 0
  map_add' u v := by
    ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c u := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp


noncomputable def fc1tpcIota1 {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
    (sOf : Fin K_sd.n → Finset (Fin K'.n)) :
    (Fin (fc1tpcCutMan3 K' vMap K_sd sOf).n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ) :=
  ι_K'.comp (ι_sd.comp (fc1tpcEmbedM K' vMap K_sd sOf))


def fc1tpcBIn1 (K' : ZHCombMan3) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K'.n)) :
    Set (Fin (fc1tpcCutMan3 K' vMap K_sd sOf).n → ℝ) :=
  let M₁ := fc1tpcCutMan3 K' vMap K_sd sOf
  let r := fc1tpcRCut K' vMap K_sd sOf
  {w | ∃ F₁ : Finset (Fin M₁.n),
    M₁.isBdryFace F₁ ∧
    K_sd.isBdryFace (F₁.image (fun j => (r.symm j).1)) ∧
    w ∈ zhSimplexCarrier M₁.n F₁}


def fc1tpcTLid (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K'.n))
    (posSide : Bool) :
    Set (Fin (fc1tpcCutMan3 K' vMap K_sd sOf).n → ℝ) :=
  let M₁ := fc1tpcCutMan3 K' vMap K_sd sOf
  let r := fc1tpcRCut K' vMap K_sd sOf
  let sgn : ℤ := if posSide then 1 else -1
  {w | ∃ F₁ : Finset (Fin M₁.n),
    M₁.isBdryFace F₁ ∧
    ¬ K_sd.isBdryFace (F₁.image (fun j => (r.symm j).1)) ∧
    (∀ j ∈ F₁, ∃ z ∈ sOf (r.symm j).1, σ'_side z = sgn) ∧
    w ∈ zhSimplexCarrier M₁.n F₁}


def Fc1tpcBdryAndChordSpec {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (K_sd : ZHCombMan3) (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
    (sOf : Fin K_sd.n → Finset (Fin K'.n)) : Prop :=
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let X₁ := fc1tDualBicollarSet K' ι_K' vMap
  let M₁ := fc1tpcCutMan3 K' vMap K_sd sOf
  let r := fc1tpcRCut K' vMap K_sd sOf
  let ι₁ := fc1tpcIota1 K' ι_K' vMap K_sd ι_sd sOf
  let T_minus := fc1tpcTLid K' σ'_side vMap K_sd sOf false
  let T_plus := fc1tpcTLid K' σ'_side vMap K_sd sOf true
  let B_in₁ := fc1tpcBIn1 K' vMap K_sd sOf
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
  (∀ f : Finset (Fin K'.n), K'.isBdryFace f →
    ∃ F₁ : Finset (Fin M₁.n),
      M₁.isBdryFace F₁ ∧
      zhSimplexCarrier M₁.n F₁ ⊆ B_in₁ ∧
      (∀ v ∈ f, ∃ q_v : Fc1tpcCutSub K' vMap K_sd sOf, sOf q_v.1 = {v} ∧ r q_v ∈ F₁) ∧
      F₁.card = 3 ∧
      ι₁ '' zhSimplexCarrier M₁.n F₁ = ι_K' '' zhSimplexCarrier K'.n f) ∧
  (∀ q : Fc1tpcCutSub K' vMap K_sd sOf,
    (sOf q.1 ∩ C'₁ = ∅ →
      ((∃ F₁ : Finset (Fin M₁.n), M₁.isBdryFace F₁ ∧ r q ∈ F₁) ↔
        ∃ F : Finset (Fin K_sd.n), K_sd.isBdryFace F ∧ q.1 ∈ F)) ∧
    ((sOf q.1 ∩ C'₁).Nonempty →
      ∃ F₁ : Finset (Fin M₁.n), M₁.isBdryFace F₁ ∧ r q ∈ F₁)) ∧
  (∀ v : Fin M₁.n, (∃ f : Finset (Fin M₁.n), M₁.isBdryFace f ∧ v ∈ f) →
    M₁.closedStar v ∩ M₁.bdryCarrier =
      {w : Fin M₁.n → ℝ | ∃ f : Finset (Fin M₁.n),
        M₁.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier M₁.n f})

def fc1clHemiTris (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) :
    List (Finset (Fin K'.n)) :=
  let sgn : ℤ := if b then 1 else -1
  (K'.tets.filter (fun t =>
    decide (vMap u ∈ zhTetFinset t ∧ ∃ w ∈ zhTetFinset t, σ'_side w = sgn))).map
    (fun t => zhTetFinset t \ {vMap u})


def IsFC1CLHemiLinkSpec (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool)
    (us : List (Fin N₂)) : Prop :=
  let sgn : ℤ := if b then 1 else -1
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
  let D_b : List (Finset (Fin K'.n)) := fc1clHemiTris K' σ'_side vMap u b
  let V_int : Finset (Fin K'.n) := (surf2Verts K'.n D_b) \ B_u
  D_b ≠ [] ∧
  D_b.Nodup ∧
  (∀ f ∈ D_b,
    f.card = 3 ∧ vMap u ∉ f ∧ ¬ (f ⊆ C'₁) ∧ ∀ z ∈ f \ C'₁, σ'_side z = sgn) ∧
  surf2Verts K'.n D_b ∩ C'₁ = B_u ∧
  B_u ⊆ surf2Verts K'.n D_b ∧
  B_u.card = us.length ∧
  (∀ w : Fin K'.n,
    w ∈ V_int ↔ (w ∉ C'₁ ∧ σ'_side w = sgn ∧ ∃ f ∈ D_b, w ∈ f)) ∧
  surf2BdryEdges K'.n D_b =
    ((List.finRange us.length).map (fun i =>
      ({vMap (us[i.val]'i.isLt),
        vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
        Finset (Fin K'.n)))).toFinset ∧
  (surf2BdryEdges K'.n D_b).card = us.length ∧
  (∀ e ∈ surf2Edges K'.n D_b,
    (e ⊆ B_u ↔ e ∈ surf2BdryEdges K'.n D_b) ∧
    (¬ (e ⊆ B_u) → (D_b.filter (fun f => decide (e ⊆ f))).length = 2)) ∧
  ((surf2Verts K'.n D_b).card : ℤ) - ((surf2Edges K'.n D_b).card : ℤ) +
    (D_b.length : ℤ) = 1 ∧
  V_int.Nonempty ∧
  (∀ w₁ ∈ V_int, ∀ w₂ ∈ V_int,
    Relation.ReflTransGen
      (fun a c => a ∈ V_int ∧ c ∈ V_int ∧ ∃ f ∈ D_b, a ∈ f ∧ c ∈ f) w₁ w₂)

noncomputable def fc1tqWrapCoord (x : ℝ) : ℝ × ℤ :=
  @ite _ (x = -(1 / 2 : ℝ)) (Classical.propDecidable _) (1 / 2, -1) (x, 0)


noncomputable def fc1tqWrapPt (p : ℝ × ℝ) : (ℝ × ℝ) × (ℤ × ℤ) :=
  (((fc1tqWrapCoord p.1).1, (fc1tqWrapCoord p.2).1),
   ((fc1tqWrapCoord p.1).2, (fc1tqWrapCoord p.2).2))


noncomputable def fc1tqShiftTri (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (n : ℤ × ℤ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (fc1tAddZ2 T.1 n, fc1tAddZ2 T.2.1 n, fc1tAddZ2 T.2.2 n)


noncomputable def fc1tqFundVerts
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Finset (ℝ × ℝ) :=
  @List.toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ))
    (mTris.flatMap (fun T =>
      [(fc1tqWrapPt T.1).1, (fc1tqWrapPt T.2.1).1, (fc1tqWrapPt T.2.2).1]))


noncomputable def fc1tqNumVerts
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : ℕ :=
  (fc1tqFundVerts mTris).card


noncomputable def fc1tqPFund
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (u : Fin (fc1tqNumVerts mTris)) : ℝ × ℝ :=
  ((fc1tqFundVerts mTris).equivFin.symm u).1


noncomputable def fc1tqTriOfMem
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris) :
    CombTri (fc1tqNumVerts mTris) :=
  let eV := (fc1tqFundVerts mTris).equivFin
  (eV ⟨(fc1tqWrapPt T.1).1,
      (@List.mem_toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _ _).mpr
        (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)⟩,
   eV ⟨(fc1tqWrapPt T.2.1).1,
      (@List.mem_toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _ _).mpr
        (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)⟩,
   eV ⟨(fc1tqWrapPt T.2.2).1,
      (@List.mem_toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _ _).mpr
        (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)⟩)


noncomputable def fc1tqTris2
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    List (CombTri (fc1tqNumVerts mTris)) :=
  mTris.attach.map (fun ⟨T, hT⟩ => fc1tqTriOfMem mTris T hT)


noncomputable def fc1tqSh1
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (τ : CombTri (fc1tqNumVerts mTris)) : ℤ × ℤ :=
  match mTris.attach.find? (fun x => decide (fc1tqTriOfMem mTris x.1 x.2 = τ)) with
  | some ⟨T, _⟩ =>
      let m0 := (fc1tqWrapPt T.1).2
      let m1 := (fc1tqWrapPt T.2.1).2
      (m1.1 - m0.1, m1.2 - m0.2)
  | none => (0, 0)


noncomputable def fc1tqSh2
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (τ : CombTri (fc1tqNumVerts mTris)) : ℤ × ℤ :=
  match mTris.attach.find? (fun x => decide (fc1tqTriOfMem mTris x.1 x.2 = τ)) with
  | some ⟨T, _⟩ =>
      let m0 := (fc1tqWrapPt T.1).2
      let m2 := (fc1tqWrapPt T.2.2).2
      (m2.1 - m0.1, m2.2 - m0.2)
  | none => (0, 0)


noncomputable def fc1tqIotaSurf {N₁ : ℕ}
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)) :
    (Fin (fc1tqNumVerts mTris) → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) where
  toFun w := ∑ u : Fin (fc1tqNumVerts mTris), w u • Ψ (fc1tqPFund mTris u)
  map_add' w₁ w₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def IsFC1TQLiftedMeshBase {N₁ : ℕ}
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)) : Prop :=
  let N₂ := fc1tqNumVerts mTris
  let tris₂ := fc1tqTris2 mTris
  let pFund := fc1tqPFund mTris
  let sh₁ := fc1tqSh1 mTris
  let sh₂ := fc1tqSh2 mTris
  (∀ p ∈ closedSquare2 (1 / 2),
    (fc1tqWrapPt p).1 ∈ fc1tpHalfFundSq ∧
    fc1tAddZ2 (fc1tqWrapPt p).1 (fc1tqWrapPt p).2 = p ∧
    Ψ (fc1tqWrapPt p).1 = Ψ p) ∧
  0 < N₂ ∧
  tris₂ ≠ [] ∧
  (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) ∧
  (tris₂.map dTriFinset).Nodup ∧
  Function.Injective pFund ∧
  (∀ u : Fin N₂, pFund u ∈ fc1tpHalfFundSq) ∧
  (∀ u₁ u₂ : Fin N₂, ∀ m₁ m₂ : ℤ × ℤ,
    fc1tAddZ2 (pFund u₁) m₁ = fc1tAddZ2 (pFund u₂) m₂ → u₁ = u₂ ∧ m₁ = m₂) ∧
  (∀ u : Fin N₂, ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, (fc1tqWrapPt q).1 = pFund u) ∧
  (∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
    let τ := fc1tqTriOfMem mTris T hT
    pFund τ.1 = (fc1tqWrapPt T.1).1 ∧
    pFund τ.2.1 = (fc1tqWrapPt T.2.1).1 ∧
    pFund τ.2.2 = (fc1tqWrapPt T.2.2).1) ∧
  (∀ r s : Fin mTris.length,
    fc1tqTriOfMem mTris (mTris[r.val]'r.isLt) (List.getElem_mem r.isLt) =
      fc1tqTriOfMem mTris (mTris[s.val]'s.isLt) (List.getElem_mem s.isLt) → r = s) ∧
  (∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris) (m : ℤ × ℤ),
    let τ := fc1tqTriOfMem mTris T hT
    let m₀ := (fc1tqWrapPt T.1).2
    fc1tLiftTri2D pFund sh₁ sh₂ τ m = fc1tqShiftTri T (m.1 - m₀.1, m.2 - m₀.2)) ∧
  (∀ τ ∈ tris₂,
    let T := fc1tLiftTri2D pFund sh₁ sh₂ τ (0, 0)
    |(T.2.1 - T.1).1| < 1 / 3 ∧ |(T.2.1 - T.1).2| < 1 / 3 ∧
    |(T.2.2 - T.1).1| < 1 / 3 ∧ |(T.2.2 - T.1).2| < 1 / 3 ∧
    |(T.2.2 - T.2.1).1| < 1 / 3 ∧ |(T.2.2 - T.2.1).2| < 1 / 3 ∧
    0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ q : ℝ × ℝ, ∃ τ ∈ tris₂, ∃ m : ℤ × ℤ,
    q ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ m))

open Classical in
def Cut2SHSplitAndRetractSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (r₃ c₁ : ℝ)
    (K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀ : Finset (Fin K.n))
    (ψ_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
    (K_sd : ZHCombMan3)
    (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (X₀_sd : Finset (Fin K_sd.n))
    (σ_sd : Fin K_sd.n → ℤ)
    (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
    (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card))) : Prop :=
  let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
  let π_split := fc1s1SplitPi K_sd X₀_sd
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let X_neg := X₀_sd.image emb_neg
  let X_pos := X₀_sd.image emb_pos
  let tris_neg := (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_neg)
  let tris_pos := (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_pos)
  let S_sd_all := surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)
  let S_neg_all := surf2Carrier M_split.n tris_neg
  let S_pos_all := surf2Carrier M_split.n tris_pos
  (∃ α_safe : ℝ,
    r₃ < α_safe ∧ α_safe < 1 / 2 ∧
    Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) ∧
    (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
      Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe)) ∧
    (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
      Disjoint (ι_K '' (π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd)))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe))) ∧
  IsFC1CombMan3 K_sd ∧
  Set.InjOn π_sd K_sd.carrier ∧
  π_sd '' K_sd.carrier = K.carrier ∧
  π_sd '' K_sd.bdryCarrier = K.bdryCarrier ∧
  (∀ t_sd ∈ K_sd.tets, ∃ t ∈ K.tets,
    π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
    ((zhTetFinset t_sd ∩ X₀_sd).Nonempty → (zhTetFinset t ∩ X₀).Nonempty)) ∧
  (∀ t_sd ∈ K_sd.tets, ¬ (zhTetFinset t_sd ⊆ X₀_sd)) ∧
  (∀ e : Finset (Fin K_sd.n), e.card = 2 → e ⊆ X₀_sd →
    (∃ t_sd ∈ K_sd.tets, e ⊆ zhTetFinset t_sd) →
      e ∈ surf2Edges K_sd.n (fc1SurfTris K_sd X₀_sd)) ∧
  (∀ f : Finset (Fin K_sd.n), f.card = 3 → f ⊆ X₀_sd →
    (∃ t_sd ∈ K_sd.tets, f ⊆ zhTetFinset t_sd) →
      f ∈ fc1SurfTris K_sd X₀_sd) ∧
  (∀ w_sd ∈ K_sd.carrier,
    fc1sMu K_sd X₀_sd w_sd ≤ 1 ∧
    (fc1sMu K_sd X₀_sd w_sd = 1 ↔ w_sd ∈ S_sd_all) ∧
    (w_sd ∈ S_sd_all ↔ π_sd w_sd ∈ surf2Carrier K.n (fc1SurfTris K X₀))) ∧
  (∀ C ∈ fc1SurfComps K X₀,
    C_sd_of C ∈ fc1SurfComps K_sd X₀_sd ∧
    C_sd_of C ⊆ X₀_sd ∧
    π_sd '' surf2Carrier K_sd.n ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C))) =
      surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C)))) ∧
  (∀ C_sd ∈ fc1SurfComps K_sd X₀_sd, ∃ C ∈ fc1SurfComps K X₀, C_sd = C_sd_of C) ∧
  (∃ h_K : Fin K.n → ℝ,
    (∀ v ∈ X₀, h_K v = c₁) ∧
    (∀ u ∈ X₀_sd, ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i = c₁) ∧
    (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
      (∀ v ∈ zhTetFinset t, |h_K v - c₁| < 1 / 8 ∧ (h_K v = c₁ ↔ v ∈ X₀)) ∧
      (∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
        ψ_K w = QuotientAddGroup.mk (∑ i : Fin K.n, w i * h_K i))) ∧
    (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
      ((∀ u ∈ zhTetFinset t_sd \ X₀_sd,
          σ_sd u = -1 ∧ ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i < c₁) ∨
       (∀ u ∈ zhTetFinset t_sd \ X₀_sd,
          σ_sd u = 1 ∧ c₁ < ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i)))) ∧
  IsFC1CombMan3 M_split ∧
  Function.Injective emb_neg ∧
  Function.Injective emb_pos ∧
  Disjoint X_neg X_pos ∧
  (∀ x ∈ X₀_sd,
    π_split (Pi.single (emb_neg x) 1) = Pi.single x 1 ∧
    π_split (Pi.single (emb_pos x) 1) = Pi.single x 1) ∧
  (∀ z : Fin M_split.n → ℝ,
    fc1sMu K_sd X₀_sd (π_split z) = (∑ x ∈ X₀_sd, z (emb_neg x)) + (∑ x ∈ X₀_sd, z (emb_pos x))) ∧
  π_split '' M_split.carrier = K_sd.carrier ∧
  π_split '' M_split.bdryCarrier = K_sd.bdryCarrier ∪ S_sd_all ∧
  π_split '' S_neg_all = S_sd_all ∧
  π_split '' S_pos_all = S_sd_all ∧
  Set.InjOn π_split S_neg_all ∧
  Set.InjOn π_split S_pos_all ∧
  Set.InjOn π_split (M_split.carrier \ (S_neg_all ∪ S_pos_all)) ∧
  π_split '' (M_split.carrier \ (S_neg_all ∪ S_pos_all)) = K_sd.carrier \ S_sd_all ∧
  (∀ t' ∈ M_split.tets, ∃ t_sd ∈ K_sd.tets,
    π_split '' zhSimplexCarrier M_split.n (zhTetFinset t') =
      zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ∧
    (zhTetFinset t' ∩ X_neg = ∅ ∨
     zhTetFinset t' ∩ X_neg = (zhTetFinset t_sd ∩ X₀_sd).image emb_neg) ∧
    (zhTetFinset t' ∩ X_pos = ∅ ∨
     zhTetFinset t' ∩ X_pos = (zhTetFinset t_sd ∩ X₀_sd).image emb_pos)) ∧
  (∀ f' : Finset (Fin M_split.n),
    (f' ∈ tris_neg ∨ f' ∈ tris_pos) → M_split.isBdryFace f') ∧
  (∀ f' : Finset (Fin M_split.n),
    M_split.isBdryFace f' →
      (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
       (∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧
         (f' = f_b.image emb_neg ∨ f' = f_b.image emb_pos)))) ∧
  (∀ z ∈ M_split.carrier,
    z ∈ M_split.bdryCarrier ↔ π_split z ∈ K_sd.bdryCarrier ∪ S_sd_all) ∧
  (∀ z ∈ M_split.carrier, π_split z ∉ S_sd_all → ∀ x ∈ X₀_sd,
    (0 < z (emb_neg x) → ∀ t_sd ∈ K_sd.tets, π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) →
      ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1) ∧
    (0 < z (emb_pos x) → ∀ t_sd ∈ K_sd.tets, π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) →
      ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1)) ∧
  V_bdry_split = Finset.univ.filter (fun u : Fin M_split.n =>
    ∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧ fc1s1ProjVert K_sd X₀_sd u ∈ f_b) ∧
  (∀ C ∈ fc1SurfComps K X₀, ∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
    let emb_side := if ε = 1 then emb_pos else emb_neg
    let S_C_side := surf2Carrier M_split.n
      (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C))).map
        (fun f => f.image emb_side))
    let O_B := {z : Fin M_split.n → ℝ |
      1 / 2 < (∑ u ∈ (C_sd_of C).image emb_side, z u) ∧ (∑ u ∈ V_bdry_split, z u) < 1 / 4}
    IsOpen O_B ∧
    O_B ∩ M_split.bdryCarrier = {z ∈ S_C_side | (∑ u ∈ V_bdry_split, z u) < 1 / 4} ∧
    ∃ R : ℝ × (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ),
      ContinuousOn R (Set.Icc (0 : ℝ) 1 ×ˢ S_C_side) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_C_side, R (τ, z) ∈ S_C_side) ∧
      (∀ z ∈ S_C_side, R (0, z) = z ∧ (∑ u ∈ V_bdry_split, R (1, z) u) < 1 / 4) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_C_side,
        (∑ u ∈ V_bdry_split, z u) < 1 / 4 → (∑ u ∈ V_bdry_split, R (τ, z) u) < 1 / 4))


open Classical in
def Cut2SHPushedCoreSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (r₃ : ℝ)
    (K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀ : Finset (Fin K.n))
    (K_sd : ZHCombMan3)
    (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (X₀_sd : Finset (Fin K_sd.n))
    (σ_sd : Fin K_sd.n → ℤ)
    (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
    (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
    (C_star : Finset (Fin K.n))
    (ε_star : ℤ)
    (α_mid α₂ η_col : ℝ)
    (E_plus : R3 → (Fin (K_sd.n + X₀_sd.card) → ℝ))
    (cells_core : List PolyCell3) : Prop :=
  let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
  let π_split := fc1s1SplitPi K_sd X₀_sd
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let emb_side := if ε_star = 1 then emb_pos else emb_neg
  let emb_opp := if ε_star = 1 then emb_neg else emb_pos
  let S_all := surf2Carrier K.n (fc1SurfTris K X₀)
  let S_Cstar := surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star)))
  let S_C_side := surf2Carrier M_split.n
    (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C_star))).map
      (fun f => f.image emb_side))
  let E_safe_K : R3 → (Fin K.n → ℝ) := fun x => π_sd (π_split (E_plus x))
  C_star ∈ fc1SurfComps K X₀ ∧
  0 < cut2CompWeight K X₀ C_star ∧
  (ε_star = -1 ∨ ε_star = 1) ∧
  r₃ < α_mid ∧ α_mid < α₂ ∧ α₂ < 1 / 2 ∧
  η_col ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
  Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) ∧
  (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
    Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid)) ∧
  ContinuousOn E_plus (closedCube3 1) ∧
  Set.InjOn E_plus (closedCube3 1) ∧
  E_plus '' closedCube3 1 ⊆ M_split.carrier ∧
  (∀ x ∈ closedCube3 1, E_plus x ∈ M_split.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
  (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
    E_plus x ∈ S_C_side ∧ (∑ u ∈ V_bdry_split, E_plus x u) < 1 / 4) ∧
  (∀ x ∈ closedCube3 1, (∑ a ∈ X₀_sd, E_plus x (emb_opp a)) ≤ 1 - 4 * η_col) ∧
  (∀ x ∈ closedCube3 1, 1 - 2 * η_col ≤ fc1sMu K_sd X₀_sd (π_split (E_plus x)) →
    0 < ∑ a ∈ X₀_sd, E_plus x (emb_side a)) ∧
  Set.InjOn E_safe_K (closedCube3 1) ∧
  E_safe_K '' closedCube3 1 ⊆ K.carrier \ K.bdryCarrier ∧
  Disjoint (ι_K '' (E_safe_K '' closedCube3 1))
    (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) ∧
  (∀ x ∈ closedCube3 1, E_safe_K x ∈ S_all ↔ max (|x 0|) (|x 1|) = 1) ∧
  (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_safe_K x ∈ S_Cstar) ∧
  ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe_K (zhSqRim s)) ∧
  IsPolyCellPartition (closedCube3 1) cells_core ∧
  (∀ H ∈ cells_core,
    (∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H)) ∧
    (∃ t'_H ∈ M_split.tets,
      E_plus '' polyCellSet H ⊆ zhSimplexCarrier M_split.n (zhTetFinset t'_H)))

open Classical in
noncomputable def cut2adCellInvAff {n : ℕ}
    (E_box : R3 → (Fin n → ℝ))
    (t_H : Fin n × Fin n × Fin n × Fin n)
    (H : PolyCell3) : (Fin n → ℝ) →ᵃ[ℝ] R3 :=
  let π_t : (Fin n → ℝ) →ₗ[ℝ] R3 :=
    { toFun := fun w => BraidClosure.mkR3 (w t_H.2.1) (w t_H.2.2.1) (w t_H.2.2.2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }
  if hEx : ∃ A_H : R3 →ᵃ[ℝ] (Fin n → ℝ),
      Set.EqOn E_box A_H (polyCellSet H) ∧ Function.Injective (π_t.comp A_H.linear) then
    let A_H := Classical.choose hEx
    let hSpec := Classical.choose_spec hEx
    let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo (π_t.comp A_H.linear) hSpec.2
    let C_H : R3 →ᵃ[ℝ] R3 :=
      eL.symm.toLinearMap.toAffineMap +
        AffineMap.const ℝ R3 (- eL.symm (π_t (A_H 0)))
    C_H.comp π_t.toAffineMap
  else
    AffineMap.const ℝ (Fin n → ℝ) 0


noncomputable def cut2adHandleFuncs {n : ℕ}
    (E_box : R3 → (Fin n → ℝ))
    (cells_E : List PolyCell3)
    (t_of_cell : PolyCell3 → (Fin n × Fin n × Fin n × Fin n)) :
    List (Fin n → ℝ) :=
  let coords1D : List ℝ :=
    [-1, -(31 / 32), -(15 / 16), -(7 / 8), -(3 / 4), 0,
     3 / 4, 7 / 8, 15 / 16, 31 / 32, 1]
  let axisVecs : List R3 :=
    [BraidClosure.mkR3 1 0 0, BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]
  let axisPlanes : List (R3 × ℝ) :=
    axisVecs.flatMap (fun v => coords1D.map (fun c => (v, c)))
  let diagPlanes : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 1 1 0, 0)]
  let slicePlanes : List (R3 × ℝ) := axisPlanes ++ diagPlanes
  cells_E.flatMap (fun H =>
    let B_H := cut2adCellInvAff E_box (t_of_cell H) H
    (H ++ slicePlanes).map (fun p => fun j : Fin n =>
      inner ℝ p.1 (B_H (Pi.single j 1)) - p.2))


noncomputable def cut2adLam (q : R3) : ℝ :=
  max 0 (min 1 (16 * (cubeNorm3 q - 7 / 8)))


noncomputable def cut2adUSurg (c₁ σ_attach : ℝ) (u_box : R3 → ℝ) (q : R3) : ℝ :=
  let u_new := c₁ + σ_attach * (1 / 32 : ℝ) *
    min (3 / 4 - max (|q 0|) (|q 1|)) (|q 2| - 3 / 4)
  (1 - cut2adLam q) * u_new + cut2adLam q * u_box q


open Classical in
noncomputable def cut2adVertU {n₁ n' : ℕ} (c₁ σ_attach : ℝ)
    (E_box₁ : R3 → (Fin n₁ → ℝ)) (u_box : R3 → ℝ)
    (ι_ref : (Fin n' → ℝ) →ₗ[ℝ] (Fin n₁ → ℝ)) (v' : Fin n') : ℝ :=
  if h : ∃ q ∈ closedCube3 1, E_box₁ q = ι_ref (Pi.single v' 1) then
    cut2adUSurg c₁ σ_attach u_box (Classical.choose h)
  else
    c₁


open Classical in
noncomputable def cut2adPsiPrime {n₁ n' : ℕ} (c₁ σ_attach : ℝ)
    (ψ_K₁ : (Fin n₁ → ℝ) → AddCircle (1 : ℝ))
    (E_box₁ : R3 → (Fin n₁ → ℝ)) (u_box : R3 → ℝ)
    (ι_ref : (Fin n' → ℝ) →ₗ[ℝ] (Fin n₁ → ℝ))
    (w : Fin n' → ℝ) : AddCircle (1 : ℝ) :=
  if ι_ref w ∈ E_box₁ '' closedCube3 (15 / 16) then
    QuotientAddGroup.mk (∑ v' : Fin n', w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v')
  else
    ψ_K₁ (ι_ref w)


open Classical in
noncomputable def cut2adX0Ref (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) :
    Finset (Fin K'.n) :=
  Finset.univ.filter (fun v' =>
    ι_ref (Pi.single v' 1) ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁))


open Classical in
noncomputable def cut2adX0Prime (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_box₁ : R3 → (Fin K₁.n → ℝ))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) :
    Finset (Fin K'.n) :=
  Finset.univ.filter (fun v' =>
    let z := ι_ref (Pi.single v' 1)
    (z ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) ∧
     z ∉ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}) ∨
    z ∈ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧
      (q 2 = -(3 / 4 : ℝ) ∨ q 2 = (3 / 4 : ℝ))})


def Cut2ADShellIsolated (K₁ : ZHCombMan3)
    (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n) : Prop :=
  let V_shell : Finset (Fin K₁.n) := Finset.univ.image v_r2_1 ∪ Finset.univ.image v_r3_1
  ∀ t ∈ K₁.tets, (zhTetFinset t ∩ V_shell).Nonempty →
    ∀ v ∈ zhTetFinset t,
      (∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ v ∈ f_b) →
      v ∈ Finset.univ.image v_r2_1


def Cut2ADIsolated2HandleSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (r₃ c₁ : ℝ)
    (K₁ : ZHCombMan3)
    (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (X₀₁ : Finset (Fin K₁.n))
    (ψ_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
    (C_star₁ : Finset (Fin K₁.n))
    (σ_attach α_mid : ℝ)
    (E_box₁ : R3 → (Fin K₁.n → ℝ))
    (u_box : R3 → ℝ)
    (cells_E₁ : List PolyCell3)
    (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)) : Prop :=
  let V_shell : Finset (Fin K₁.n) := Finset.univ.image v_r2_1 ∪ Finset.univ.image v_r3_1
  Cut2ADShellIsolated K₁ v_r2_1 v_r3_1 ∧
  (∀ t ∈ K₁.tets, (zhTetFinset t ∩ V_shell).Nonempty →
    Disjoint (zhTetFinset t) X₀₁ ∧
    Disjoint (zhSimplexCarrier K₁.n (zhTetFinset t)) (E_box₁ '' closedCube3 1)) ∧
  IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ X₀₁ ψ_K₁ C_star₁ σ_attach α_mid E_box₁ ∧
  IsPolyCellPartition (closedCube3 1) cells_E₁ ∧
  (∀ H ∈ cells_E₁,
    t_of_cell₁ H ∈ K₁.tets ∧
    Disjoint (zhTetFinset (t_of_cell₁ H)) V_shell ∧
    E_box₁ '' polyCellSet H ⊆ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell₁ H)) ∧
    ∃ A_H : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn E_box₁ A_H (polyCellSet H)) ∧
  ContinuousOn u_box (closedCube3 1) ∧
  (∀ q ∈ closedCube3 1, ψ_K₁ (E_box₁ q) = QuotientAddGroup.mk (u_box q)) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → u_box q = c₁) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 3 / 4 →
    0 < σ_attach * (u_box q - c₁) ∧ σ_attach * (u_box q - c₁) < 1) ∧
  (∀ q ∈ closedCube3 1, 3 / 4 < max (|q 0|) (|q 1|) →
    -(1 / 8 : ℝ) < σ_attach * (u_box q - c₁) ∧ σ_attach * (u_box q - c₁) < 0)


open Classical in
def Cut2ADShellPreservingArrSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
    (r₂ r₃ : ℝ)
    (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (δ_mesh : ℝ)
    (ℒ_extra : List (Fin K₁.n → ℝ))
    (M_grid : ℕ)
    (ℒ : List (Fin K₁.n → ℝ))
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
    (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let V_shell : Finset (Fin K₁.n) := Finset.univ.image v_r2_1 ∪ Finset.univ.image v_r3_1
  let T_free : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
    K₁.tets.filter (fun t => decide (Disjoint (zhTetFinset t) V_shell))
  IsFC1CombMan3 K' ∧
  IsPreconnected K'.carrier ∧
  Set.InjOn ι_K' K'.carrier ∧
  1 ≤ M_grid ∧
  (∀ α ∈ zhRefCoordFuncs K₁.n M_grid, α ∈ ℒ) ∧
  (∀ α ∈ ℒ_extra, α ∈ ℒ) ∧
  (∀ w : Fin K'.n → ℝ, ι_K' w = ι_K₁ (ι_ref w)) ∧
  Set.InjOn ι_ref K'.carrier ∧
  ι_ref '' K'.carrier = K₁.carrier ∧
  ι_ref '' K'.bdryCarrier = K₁.bdryCarrier ∧
  IsClosed T_K'_m ∧ IsClosed T_K'_p ∧ IsClosed S_mid_K' ∧
  Disjoint T_K'_m T_K'_p ∧ Disjoint T_K'_m S_mid_K' ∧ Disjoint T_K'_p S_mid_K' ∧
  K'.bdryCarrier = T_K'_m ∪ T_K'_p ∪ S_mid_K' ∧
  ι_ref '' T_K'_m = T_K₁_m ∧
  ι_ref '' T_K'_p = T_K₁_p ∧
  ι_ref '' S_mid_K' = S_mid_K₁ ∧
  wtHasOuterShell12 W₁₁ K' t₀ ι_K' S_mid_K' r₂ r₃ v_r2_K' v_r3_K' ∧
  (∀ f' : Finset (Fin K'.n),
    K'.isBdryFace f' ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_b)) ∧
  (∀ t' ∈ K'.tets,
    ∃ t ∈ K₁.tets,
      ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
  (∀ t ∈ T_free,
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
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
          dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) ∧
      (∀ t' ∈ K'.tets,
        (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
          zhStdTetEmbed K₁.n t '' wtOpenTet3).Nonempty →
        ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc)) ∧
  (∀ t' ∈ K'.tets,
    ((∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
        dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) ∧
     ∃ t ∈ T_free, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
       Function.Injective emb_t ∧
       (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
         ι_ref (Pi.single (emb_t v) 1) =
           zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
       ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) ∨
    (∃ t ∈ K₁.tets, (zhTetFinset t ∩ V_shell).Nonempty ∧
      ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t))) ∧
  (∀ (u_old v_old : Fin K₁.n),
    u_old ≠ v_old →
    (∃ t ∈ K₁.tets, ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) →
    ∃ ch : List (Fin K'.n),
      2 ≤ ch.length ∧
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
          ι_ref (Pi.single b 1) = (1 - θ₁) • Pi.single u_old 1 + θ₁ • Pi.single v_old 1) ∧
      (∀ w' : Fin K'.n,
        ι_ref (Pi.single w' 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old} ↔ w' ∈ ch) ∧
      (∀ e' : Finset (Fin K'.n), e'.card = 2 →
        (∃ t' ∈ K'.tets, e' ⊆ zhTetFinset t') →
        ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n {u_old, v_old} →
        ∃ m : ℕ, ∃ hm : m + 1 < ch.length,
          e' = {ch[m]'(Nat.lt_of_succ_lt hm), ch[m + 1]'hm}))


open Classical in
def Cut2ADSurgeryCoreSpec (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_box₁ : R3 → (Fin K₁.n → ℝ))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
  let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
  let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
  let tris_ref := fc1SurfTris K' X₀_ref
  surf2Verts K'.n tris_ref = X₀_ref ∧
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
    (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n tris_ref) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
    ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
      e ∈ surf2BdryEdges K'.n tris_ref)) ∧
  (∀ e ∈ surf2Edges K'.n tris_ref,
    (tris_ref.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (tris_ref.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ tris_ref ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all)) ∧
  ι_ref '' surf2Carrier K'.n tris_ref = S_all ∧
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
  (∀ f' ∈ tris_ref,
    ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0} ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0})


open Classical in
def Cut2ADPatchEulerDecomp (K₁ : ZHCombMan3) (X₀₁ C_star₁ : Finset (Fin K₁.n))
    (K' : ZHCombMan3) (X₀' : Finset (Fin K'.n)) : Prop :=
  ∃ (bystanders : Finset (Finset (Fin K'.n)))
    (C'_neg C'_pos : Finset (Fin K'.n))
    (tris_rem tris_D_neg tris_D_pos : List (Finset (Fin K'.n)))
    (γ_neg γ_pos : ℝ → (Fin K'.n → ℝ))
    (p_neg p_pos : Fin K'.n → ℝ)
    (r_neg r_pos : (Fin K'.n → ℝ) → (Fin K'.n → ℝ)),
    let postComps : Finset (Finset (Fin K'.n)) := {C'_neg, C'_pos}
    let compChi := fun (M : ZHCombMan3) (X C : Finset (Fin M.n)) =>
      let trisC := (fc1SurfTris M X).filter (fun f => decide (f ⊆ C))
      ((C.card : ℤ) - ((surf2Edges M.n trisC).card : ℤ) + (trisC.length : ℤ))
    let compHasBdry := fun (M : ZHCombMan3) (X C : Finset (Fin M.n)) =>
      (surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))).Nonempty
    C'_neg ∈ fc1SurfComps K' X₀' ∧
    C'_pos ∈ fc1SurfComps K' X₀' ∧
    Disjoint bystanders postComps ∧
    fc1SurfComps K' X₀' = bystanders ∪ postComps ∧
    (∑ C' ∈ bystanders, cut2CompWeight K' X₀' C') =
      ∑ C ∈ (fc1SurfComps K₁ X₀₁).erase C_star₁, cut2CompWeight K₁ X₀₁ C ∧
    (∑ C' ∈ postComps, compChi K' X₀' C') = compChi K₁ X₀₁ C_star₁ + 2 ∧
    (compHasBdry K₁ X₀₁ C_star₁ ↔ ∃ C' ∈ postComps, compHasBdry K' X₀' C') ∧
    (C'_neg ≠ C'_pos →
      let trisC_neg := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg))
      let trisC_pos := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos))
      (∀ f ∈ tris_D_neg, f ∈ trisC_neg) ∧
      (∀ f ∈ trisC_neg, f ∈ tris_rem ∨ f ∈ tris_D_neg) ∧
      (∀ f ∈ tris_D_pos, f ∈ trisC_pos) ∧
      (∀ f ∈ trisC_pos, f ∈ tris_rem ∨ f ∈ tris_D_pos)) ∧
    ContinuousOn γ_neg (Set.Icc (0 : ℝ) 1) ∧ γ_neg 0 = γ_neg 1 ∧
    Set.MapsTo γ_neg (Set.Icc (0 : ℝ) 1)
      (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
    ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_neg ∧
    p_neg ∈ surf2Carrier K'.n tris_D_neg \ surf2Carrier K'.n tris_rem ∧
    ContinuousOn r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg}) ∧
    Set.MapsTo r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg})
      (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
    (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg, r_neg w = w) ∧
    ContinuousOn γ_pos (Set.Icc (0 : ℝ) 1) ∧ γ_pos 0 = γ_pos 1 ∧
    Set.MapsTo γ_pos (Set.Icc (0 : ℝ) 1)
      (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
    ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_pos ∧
    p_pos ∈ surf2Carrier K'.n tris_D_pos \ surf2Carrier K'.n tris_rem ∧
    ContinuousOn r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos}) ∧
    Set.MapsTo r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos})
      (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
    (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos, r_pos w = w)

def walkEdgeLink (K₁ : CombMan3) (DVerts e : Finset (Fin K₁.n)) :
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
            tetFinset t_cur :: f_next :: walkEdgeLink K₁ DVerts e fuel f_next t_next


def edgeHalfChain (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (e dTriSet : Finset (Fin K₁.n)) (b : Bool) : List (Finset (Fin K₁.n)) :=
  match K₁.tets.filter (fun t => decide (dTriSet ⊆ tetFinset t) && (sideOfTet t == b)) with
  | [] => []
  | t_seed :: _ =>
      let raw := walkEdgeLink K₁ DVerts e K₁.tets.length dTriSet t_seed
      if raw.length % 2 = 1 then
        (raw.take ((raw.length + 1) / 2)).reverse
      else
        raw.reverse


def ValidEdgeHalfChainSpec (K₁ : CombMan3)
    (DVerts : Finset (Fin K₁.n))
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool) : Prop :=
  ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
    ∀ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ →
    ∀ b : Bool,
      let e : Finset (Fin K₁.n) := {u, v}
      let W := edgeHalfChain K₁ DVerts sideOfTet e (dTriFinset τ) b
      2 ≤ W.length ∧
      W.Nodup ∧
      (∀ hlast : W.length - 1 < W.length,
        ∃ t_s ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t_s ∧ sideOfTet t_s = b ∧
          W[W.length - 1]'hlast = tetFinset t_s ∧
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
          (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ W[j.val]'j.isLt = tetFinset t₁) ∧
          (j.val + 1 < W.length → W[j.val]'j.isLt ∩ DVerts = e))) ∧
      ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
        (∀ s ∈ W, ¬ K₁.isBdryFace s) ∧
        ∃ τ' ∈ dTris, dTriFinset τ' ≠ dTriFinset τ ∧ e ⊆ dTriFinset τ' ∧
          (∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' →
            dTriFinset τ'' = dTriFinset τ ∨ dTriFinset τ'' = dTriFinset τ') ∧
          let W' := edgeHalfChain K₁ DVerts sideOfTet e (dTriFinset τ') b
          2 ≤ W'.length ∧
          (∀ h0 : 0 < W.length, ∀ h0' : 0 < W'.length, W[0]'h0 = W'[0]'h0') ∧
          (∀ s ∈ W.drop 1, s ∉ W'.drop 1) ∧
          (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → e ⊆ tetFinset t₁ →
            ∀ w ∈ tetFinset t₁, w ∉ DVerts →
              (∃! k : Fin (W.length - 1),
                let s_a := W[k.val]'(by omega)
                let s_b := W[k.val + 1]'(by omega)
                ((s_a = {u, v, w} ∧ s_b = tetFinset t₁) ∨
                 (s_a = tetFinset t₁ ∧ s_b = {u, v, w})) ∧
                ∀ k' : Fin (W'.length - 1),
                  let s'_a := W'[k'.val]'(by omega)
                  let s'_b := W'[k'.val + 1]'(by omega)
                  ¬ ((s'_a = {u, v, w} ∧ s'_b = tetFinset t₁) ∨
                     (s'_a = tetFinset t₁ ∧ s'_b = {u, v, w}))) ∨
              (∃! k' : Fin (W'.length - 1),
                let s'_a := W'[k'.val]'(by omega)
                let s'_b := W'[k'.val + 1]'(by omega)
                ((s'_a = {u, v, w} ∧ s'_b = tetFinset t₁) ∨
                 (s'_a = tetFinset t₁ ∧ s'_b = {u, v, w})) ∧
                ∀ k : Fin (W.length - 1),
                  let s_a := W[k.val]'(by omega)
                  let s_b := W[k.val + 1]'(by omega)
                  ¬ ((s_a = {u, v, w} ∧ s_b = tetFinset t₁) ∨
                     (s_a = tetFinset t₁ ∧ s_b = {u, v, w}))))) ∧
      ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
        (∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' → dTriFinset τ'' = dTriFinset τ) ∧
        (∀ h0 : 0 < W.length, K₁.isBdryFace (W[0]'h0) ∧ e ⊆ W[0]'h0) ∧
        (∀ j : Fin W.length, 0 < j.val → ¬ K₁.isBdryFace (W[j.val]'j.isLt)) ∧
        (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → e ⊆ tetFinset t₁ →
          ∀ w ∈ tetFinset t₁, w ∉ DVerts →
            ∃! k : Fin (W.length - 1),
              let s_a := W[k.val]'(by omega)
              let s_b := W[k.val + 1]'(by omega)
              (s_a = {u, v, w} ∧ s_b = tetFinset t₁) ∨
              (s_a = tetFinset t₁ ∧ s_b = {u, v, w})))


noncomputable def finsetCentroid2D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (s : Finset (Fin n)) : ℝ × ℝ :=
  ((s.card : ℝ))⁻¹ • ∑ i ∈ s, qPos i


noncomputable def wallFanPt2D (m_e c_τ : ℝ × ℝ) (N k : ℕ) : ℝ × ℝ :=
  (1 - (k : ℝ) / (N : ℝ)) • m_e + ((k : ℝ) / (N : ℝ)) • c_τ


noncomputable def orientWallTri3D (O_u : R3) (F : R3 × R3 × R3) : R3 × R3 × R3 :=
  @ite _ (0 < tetDet (O_u, F.1, F.2.1, F.2.2)) (Classical.propDecidable _) F (F.1, F.2.2, F.2.1)


noncomputable def rectWallFanTris (O_u : R3) (m_e c_τ : ℝ × ℝ) (z_b : ℝ) (N : ℕ) :
    List (R3 × R3 × R3) :=
  let F₀ : R3 × R3 × R3 :=
    (BraidClosure.mkR3 m_e.1 m_e.2 0,
     BraidClosure.mkR3 c_τ.1 c_τ.2 0,
     BraidClosure.mkR3 c_τ.1 c_τ.2 z_b)
  let topFan := (List.range N).map (fun j =>
    let p_hi := wallFanPt2D m_e c_τ N (j + 1)
    let p_lo := wallFanPt2D m_e c_τ N j
    orientWallTri3D O_u
      (BraidClosure.mkR3 m_e.1 m_e.2 0,
       BraidClosure.mkR3 p_hi.1 p_hi.2 z_b,
       BraidClosure.mkR3 p_lo.1 p_lo.2 z_b))
  orientWallTri3D O_u F₀ :: topFan


noncomputable def segCoord2D (m_e c_τ p : ℝ × ℝ) : ℝ :=
  dot2D (p - m_e) (c_τ - m_e) / dot2D (c_τ - m_e) (c_τ - m_e)


noncomputable def rectWallFanEval (n : ℕ) (m_e c_τ : ℝ × ℝ) (z_b : ℝ)
    (e dTriSet : Finset (Fin n)) (W : List (Finset (Fin n))) (y : R3) : Fin n → ℝ :=
  let N : ℕ := W.length - 1
  let lam : ℝ := segCoord2D m_e c_τ (y 0, y 1)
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


open Classical in
noncomputable def wallSecTrisDef (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (dStarVerts : Fin K₁.n → List (Fin K₁.n))
    (u : Fin K₁.n) (b : Bool) (r : ℕ) : List (R3 × R3 × R3) :=
  let zs := dStarVerts u
  let z_b : ℝ := if b then 1 else -1
  let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
    let w₁ := zs[r]'hr.1
    let w₂ := zs[(r + 1) % zs.length]'hr.2
    let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
    let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
    let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
    let c_τ := (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂
    let N₁ := (edgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b).length - 1
    let N₂ := (edgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b).length - 1
    rectWallFanTris O_u m₁ c_τ z_b N₁ ++ rectWallFanTris O_u m₂ c_τ z_b N₂
  else []


open Classical in
noncomputable def rimSecSegsDef (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (dStarVerts : Fin K₁.n → List (Fin K₁.n))
    (u : Fin K₁.n) (b : Bool) (r : ℕ) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)) :=
  let zs := dStarVerts u
  if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
    let w₁ := zs[r]'hr.1
    let w₂ := zs[(r + 1) % zs.length]'hr.2
    let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
    let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
    let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
    let c_τ := (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂
    let W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
    let W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
    let N₁ := W₁.length - 1
    let N₂ := W₂.length - 1
    ((List.range N₁).map (fun k =>
      (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1),
       W₁.getD k ∅, W₁.getD (k + 1) ∅))) ++
    ((List.range N₂).reverse.map (fun k =>
      (wallFanPt2D m₂ c_τ N₂ (k + 1), wallFanPt2D m₂ c_τ N₂ k,
       W₂.getD (k + 1) ∅, W₂.getD k ∅)))
  else []


open Classical in
noncomputable def wallTrisDef (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (dStarVerts : Fin K₁.n → List (Fin K₁.n))
    (u : Fin K₁.n) (b : Bool) : List (R3 × R3 × R3) :=
  if u ∈ DVerts then
    let zs := dStarVerts u
    let num_sec := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1
    (List.range num_sec).flatMap (wallSecTrisDef K₁ DVerts qPos sideOfTet dStarVerts u b)
  else []


open Classical in
noncomputable def rimSegsDef (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (dStarVerts : Fin K₁.n → List (Fin K₁.n))
    (u : Fin K₁.n) (b : Bool) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)) :=
  if u ∈ DVerts then
    let zs := dStarVerts u
    let num_sec := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1
    (List.range num_sec).flatMap (rimSecSegsDef K₁ DVerts qPos sideOfTet dStarVerts u b)
  else []


open Classical in
noncomputable def wallPsiDef (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (u : Fin K₁.n) (b : Bool) (y : R3) : Fin K₁.n → ℝ :=
  if u ∈ DVerts then
    if h : ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ v ∈ dTriFinset τ \ {u},
        (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
          (dTriCentroid2D qPos τ) then
      let τ₀ := Classical.choose h
      let v₀ := Classical.choose (Classical.choose_spec h).2.2
      let z_b : ℝ := if b then 1 else -1
      rectWallFanEval K₁.n (finsetCentroid2D qPos {u, v₀})
        (finsetCentroid2D qPos (dTriFinset τ₀)) z_b {u, v₀} (dTriFinset τ₀)
        (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ₀) b) y
    else 0
  else 0

open Classical in
def FC1SASurgeredDecompPermSpec (K₁ : ZHCombMan3) (X₀₁ C_star : Finset (Fin K₁.n))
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
    (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) ∧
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
        List.Perm
          ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r)))
          ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_r)))) ∧
      (∃ f_post ∈ tris_D_neg,
        ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_post).Nonempty →
          Disjoint (zhTetFinset t')
            (X₀_ref ∪ surf2Verts K'.n tris_rem ∪ surf2Verts K'.n tris_D_pos)) ∧
      (∃ f_pre ∈ tris_A_left,
        ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_pre).Nonempty →
          Disjoint (zhTetFinset t')
            (X₀' ∪ (X₀_ref \ C_star_ref) ∪ surf2Verts K'.n tris_rem ∪
              surf2Verts K'.n tris_A_right) ∧
          (∀ v ∈ zhTetFinset t', ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → v ∉ f_b)) ∧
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

def SSBCCPUcaLccPolyToolkitSpec : Prop :=
  (∀ (X : Set R3) (n : ℕ) (F : R3 → (Fin n → ℝ)) (cells : List PolyCell3),
    IsPolyCellPartition X cells →
    Set.InjOn F X →
    (∀ K ∈ cells, ∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn F A (polyCellSet K)) →
    ∀ K ∈ cells,
      ∃ (A_inv : (Fin n → ℝ) →ᵃ[ℝ] R3) (I_K : List ((Fin n → ℝ) →ᵃ[ℝ] ℝ)),
        (∀ y ∈ polyCellSet K, A_inv (F y) = y) ∧
        (∀ w : Fin n → ℝ, (∀ u ∈ I_K, u w ≤ 0) ↔ w ∈ F '' polyCellSet K)) ∧
  (∀ (n : ℕ) (C : Set (Fin n → ℝ)) (w₀ : Fin n → ℝ)
     (Qs : List (List ((Fin n → ℝ) →ᵃ[ℝ] ℝ))),
    let Λ_Q : List (Fin n → ℝ) :=
      (Qs.flatMap id).map (fun (u : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (i : Fin n) => u (Pi.single i 1))
    Convex ℝ C →
    w₀ ∈ C →
    (∀ w ∈ C, ∑ i : Fin n, w i = 1) →
    (∀ ℓ ∈ Λ_Q, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
    (∀ w ∈ C, ∃ ε > 0, ∀ α ∈ Set.Icc (0 : ℝ) ε,
      ∃ I ∈ Qs, ∀ u ∈ I, u ((1 - α) • w₀ + α • w) ≤ 0) →
    ∃ I ∈ Qs, ∀ w ∈ C, ∀ u ∈ I, u w ≤ 0) ∧
  (∀ (K H : PolyCell3) (y_star : R3),
    y_star ∈ interior (polyCellSet K) →
    y_star ∈ polyCellSet H →
    (∀ p ∈ H,
      (∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2) ∨
      (∀ y ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 y)) →
    polyCellSet K ⊆ polyCellSet H)

def pnes_dot2D (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2


noncomputable def pnes_eucNorm2D (u : ℝ × ℝ) : ℝ :=
  Real.sqrt (u.1 ^ 2 + u.2 ^ 2)


noncomputable def pnes_outNormal (P : List (ℝ × ℝ)) (k : Fin P.length) : ℝ × ℝ :=
  let kn : Fin P.length := ⟨(k.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let u : ℝ × ℝ := P[kn.val]'kn.isLt - P[k.val]'k.isLt
  let r : ℝ := pnes_eucNorm2D u
  (u.2 / r, -u.1 / r)


noncomputable def pnes_bisector (P : List (ℝ × ℝ)) (k : Fin P.length) : ℝ × ℝ :=
  let kp : Fin P.length :=
    ⟨(k.val + P.length - 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  pnes_outNormal P kp + pnes_outNormal P k


noncomputable def pnes_extVerts (P : List (ℝ × ℝ)) (pinchRoot : Bool) (η : ℝ) :
    List (ℝ × ℝ) :=
  let raw : List (ℝ × ℝ) :=
    List.ofFn (fun k : Fin P.length => P[k.val]'k.isLt + η • pnes_bisector P k)
  if pinchRoot then raw.drop 1 else raw


noncomputable def pnes_ribTris (P : List (ℝ × ℝ)) (pinchRoot : Bool) (η : ℝ) :
    List (Fin (P ++ pnes_extVerts P pinchRoot η).length ×
          Fin (P ++ pnes_extVerts P pinchRoot η).length ×
          Fin (P ++ pnes_extVerts P pinchRoot η).length) :=
  let m := P.length
  let V_ext := pnes_extVerts P pinchRoot η
  let N := (P ++ V_ext).length
  if hm : 3 ≤ m then
    if hpr : pinchRoot = false then
      have hV : V_ext.length = m := by simp [V_ext, pnes_extVerts, hpr, m]
      have hN : N = m + m := by simp [N, List.length_append, hV, m]
      (List.finRange m).flatMap (fun (k : Fin m) =>
        have hk : k.val < m := k.isLt
        let kn : ℕ := (k.val + 1) % m
        have hkn : kn < m := Nat.mod_lt _ (by omega)
        let i_k : Fin N := ⟨k.val, by omega⟩
        let i_kn : Fin N := ⟨kn, by omega⟩
        let o_k : Fin N := ⟨m + k.val, by omega⟩
        let o_kn : Fin N := ⟨m + kn, by omega⟩
        [(i_k, o_k, i_kn), (i_kn, o_k, o_kn)])
    else
      have hpr_t : pinchRoot = true := by cases pinchRoot <;> simp_all
      have hV : V_ext.length = m - 1 := by simp [V_ext, pnes_extVerts, hpr_t, m]
      have hN : N = m + (m - 1) := by simp [N, List.length_append, hV, m]
      let startTri : Fin N × Fin N × Fin N :=
        (⟨0, by omega⟩, ⟨m, by omega⟩, ⟨1, by omega⟩)
      let midTris : List (Fin N × Fin N × Fin N) :=
        (List.finRange (m - 2)).flatMap (fun (r : Fin (m - 2)) =>
          have hr : r.val < m - 2 := r.isLt
          let i_k : Fin N := ⟨r.val + 1, by omega⟩
          let i_k1 : Fin N := ⟨r.val + 2, by omega⟩
          let o_k : Fin N := ⟨m + r.val, by omega⟩
          let o_k1 : Fin N := ⟨m + r.val + 1, by omega⟩
          [(i_k, o_k, i_k1), (i_k1, o_k, o_k1)])
      let endTri : Fin N × Fin N × Fin N :=
        (⟨m - 1, by omega⟩, ⟨m + (m - 2), by omega⟩, ⟨0, by omega⟩)
      [startTri] ++ midTris ++ [endTri]
  else []

noncomputable def fc1cwRimVerts2D (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ))
    (mOf : Fin Q.length → ℕ) : List (ℝ × ℝ) :=
  (List.finRange Q.length).flatMap (fun i =>
    let prev := (i.val + Q.length - 1) % Q.length
    let next := (i.val + 1) % Q.length
    let A := Q[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let B := Q[i.val]'i.isLt
    let C := Q[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
    let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
    let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let m := mOf i
    (List.finRange m).map (fun r =>
      let α : ℝ := (r.val : ℝ) / (m : ℝ)
      (1 - α) • c_R + α • m_B) ++
    (List.finRange m).map (fun r =>
      let α : ℝ := (r.val : ℝ) / (m : ℝ)
      (1 - α) • m_B + α • c_L))


noncomputable def fc1cwPolyLoop2D (P : List (ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  if h : P.length = 0 then (0, 0)
  else
    let M : ℕ := P.length
    let s : ℝ := (M : ℝ) * (t - (Int.floor t : ℝ))
    let k : ℕ := min (M - 1) (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    have hk0 : k < M := by omega
    have hk1 : (k + 1) % M < M := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
    (1 - α) • (P[k]'hk0) + α • (P[(k + 1) % M]'hk1)


abbrev FC1CWWallItem (n : ℕ) : Type :=
  (ℝ × ℝ) × (ℝ × ℝ) × Bool × Finset (Fin n) × Finset (Fin n) × List (Finset (Fin n))


noncomputable def fc1cwWallItems {n N₂ : ℕ} (v_u : Fin n) (p₀ : ℝ × ℝ)
    (vMap : Fin N₂ → Fin n) (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
    (tChainOf : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainOf : Fin N₂ → List (Fin n)) : List (FC1CWWallItem n) :=
  (List.finRange us.length).flatMap (fun i =>
    let k := us.length
    let prev := (i.val + k - 1) % k
    let next := (i.val + 1) % k
    let v := us[i.val]'i.isLt
    let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let A := Q.getD prev p₀
    let B := Q.getD i.val p₀
    let C := Q.getD next p₀
    let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
    let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
    let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let fullRim := fc1cEdgeRimSimps v_u (vMap v) (tChainOf v) (wChainOf v)
    let m_cnt := (wChainOf v).length
    let rim_R := (fullRim.take (m_cnt + 1)).reverse
    let rim_L := fullRim.drop m_cnt
    [(c_R, m_B, true, {v_u, vMap v}, {v_u, vMap v, vMap y_R}, rim_R),
     (m_B, c_L, false, {v_u, vMap v}, {v_u, vMap v, vMap y_L}, rim_L)])


noncomputable def fc1cwEvalItem {n : ℕ} (p₀ : ℝ × ℝ) (it : FC1CWWallItem n)
    (τ : ℝ) (q : ℝ × ℝ) : Fin n → ℝ :=
  let p₁ := it.1
  let p₂ := it.2.1
  let isRight := it.2.2.1
  let e_edge := it.2.2.2.1
  let f_tri := it.2.2.2.2.1
  let rimHalf := it.2.2.2.2.2
  let D := det2D (p₁ - p₀) (p₂ - p₀)
  let s := if isRight then det2D (q - p₀) (p₂ - p₀) / D
           else det2D (p₁ - p₀) (q - p₀) / D
  fc1cEvalWallHalf e_edge f_tri rimHalf τ s


noncomputable def fc1cwWallEvalAux {n : ℕ} (v_u : Fin n) (p₀ : ℝ × ℝ)
    (τ : ℝ) (q : ℝ × ℝ) : List (FC1CWWallItem n) → (Fin n → ℝ)
  | [] => simpBarycenter n {v_u}
  | [it] => fc1cwEvalItem p₀ it τ q
  | it :: rest =>
      letI := Classical.propDecidable
      if 0 ≤ det2D (q - p₀) (it.2.1 - p₀) ∧ 0 ≤ det2D (it.1 - p₀) (q - p₀) then
        fc1cwEvalItem p₀ it τ q
      else
        fc1cwWallEvalAux v_u p₀ τ q rest


noncomputable def fc1cwWallEval {n N₂ : ℕ} (v_u : Fin n) (p₀ : ℝ × ℝ)
    (vMap : Fin N₂ → Fin n) (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
    (tChainOf : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainOf : Fin N₂ → List (Fin n)) (τ : ℝ) (q : ℝ × ℝ) : Fin n → ℝ :=
  fc1cwWallEvalAux v_u p₀ τ q (fc1cwWallItems v_u p₀ vMap us Q tChainOf wChainOf)


noncomputable def fc1cwCupMap {n N₂ : ℕ} (v_u : Fin n) (p₀ : ℝ × ℝ)
    (vMap : Fin N₂ → Fin n) (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
    (tChainOf : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainOf : Fin N₂ → List (Fin n))
    (Ψ_lid : ℝ × ℝ → (Fin n → ℝ)) (x : R3) : Fin n → ℝ :=
  let t := x 0
  let q : ℝ × ℝ := (x 1, x 2)
  let r := fc1cDualGauge p₀ Q q
  let b_u := simpBarycenter n {v_u}
  letI := Classical.propDecidable
  if max t r ≤ 0 then b_u
  else if r ≤ t then
    (1 - t) • b_u + t • Ψ_lid (p₀ + t⁻¹ • (q - p₀))
  else
    (1 - r) • b_u + r • fc1cwWallEval v_u p₀ vMap us Q tChainOf wChainOf
      (t / r) (p₀ + r⁻¹ • (q - p₀))


noncomputable def fc1cwCupTets (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ))
    (mOf : Fin Q.length → ℕ)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : List Tet3 :=
  let O_u := fc1cMkSlabPt 0 p₀
  let lidCones := lidTris2D.map (fun d =>
    (O_u, fc1cMkSlabPt 1 d.1, fc1cMkSlabPt 1 d.2.1, fc1cMkSlabPt 1 d.2.2))
  let wallCones := (List.finRange Q.length).flatMap (fun i =>
    let prev := (i.val + Q.length - 1) % Q.length
    let next := (i.val + 1) % Q.length
    let A := Q[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let B := Q[i.val]'i.isLt
    let C := Q[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
    let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
    let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let M₀ := fc1cMkSlabPt 0 m_B
    let m := mOf i
    let tets_R :=
      (O_u, M₀, fc1cMkSlabPt 1 c_R, fc1cMkSlabPt 0 c_R) ::
      (List.finRange m).map (fun k =>
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        let R₀ := fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_R)
        let R₁ := fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_R)
        (O_u, M₀, R₀, R₁))
    let tets_L :=
      (O_u, M₀, fc1cMkSlabPt 0 c_L, fc1cMkSlabPt 1 c_L) ::
      (List.finRange m).map (fun k =>
        let s₀ : ℝ := (k.val : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
        let L₀ := fc1cMkSlabPt 1 ((1 - s₀) • m_B + s₀ • c_L)
        let L₁ := fc1cMkSlabPt 1 ((1 - s₁) • m_B + s₁ • c_L)
        (O_u, M₀, L₁, L₀))
    tets_R ++ tets_L)
  lidCones ++ wallCones

def wt2IsLocalDiskPAHomeo (P_out : List (ℝ × ℝ))
    (domTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (ψ_loc ψ_loc_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsSimplePoly2D P_out ∧
  (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P_out → wRay P_out x = 0 ∨ wRay P_out x = 1) ∧
  (∀ d ∈ domTris, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
  (⋃ d ∈ domTris, triHull2D d) = jordanDisk2D P_out ∧
  ContinuousOn ψ_loc (jordanDisk2D P_out) ∧
  ContinuousOn ψ_loc_inv (jordanDisk2D P_out) ∧
  Set.MapsTo ψ_loc (jordanDisk2D P_out) (jordanDisk2D P_out) ∧
  Set.MapsTo ψ_loc_inv (jordanDisk2D P_out) (jordanDisk2D P_out) ∧
  (∀ p ∈ jordanDisk2D P_out, ψ_loc_inv (ψ_loc p) = p) ∧
  (∀ q ∈ jordanDisk2D P_out, ψ_loc (ψ_loc_inv q) = q) ∧
  (∀ p ∈ polyEdgeSet2D P_out, ψ_loc p = p) ∧
  (∀ d ∈ domTris, ∀ α β γ : ℝ,
    0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      ψ_loc (α • d.1 + β • d.2.1 + γ • d.2.2) =
        α • ψ_loc d.1 + β • ψ_loc d.2.1 + γ • ψ_loc d.2.2)

noncomputable def collarZDep (Q : R3) (W_γ : List R3)
    (rk : Fin (W_γ.map projXY).length → ℕ) (δ : ℝ) (k : Fin W_γ.length) : ℝ :=
  let m : ℝ := (W_γ.length : ℝ)
  let kp : Fin (W_γ.map projXY).length := ⟨k.val, by rw [List.length_map]; exact k.isLt⟩
  if @decide (W_γ[0]? = some Q) (Classical.propDecidable _) then
    if k.val = 0 then Q 2
    else Q 2 - ((rk kp : ℝ) / m) * δ
  else
    Q 2 - (((rk kp + 1 : ℕ) : ℝ) / (2 * m)) * δ


noncomputable def collarZElev (Q : R3) (W_γ : List R3)
    (rk : Fin (W_γ.map projXY).length → ℕ) (δ : ℝ) (k : Fin W_γ.length) : ℝ :=
  2 * Q 2 - collarZDep Q W_γ rk δ k


noncomputable def nonSliceTris1 (K : List (R3 × R3 × R3)) (W_γ : List R3)
    (S₁_open : Set R3) : List (R3 × R3 × R3) :=
  (nonSliceTris K W_γ).filter (fun t =>
    @decide (((1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2) ∈ S₁_open)
      (Classical.propDecidable _))


noncomputable def nonSliceTris2 (K : List (R3 × R3 × R3)) (W_γ : List R3)
    (S₁_open : Set R3) : List (R3 × R3 × R3) :=
  (nonSliceTris K W_γ).filter (fun t =>
    !(@decide (((1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2) ∈ S₁_open)
      (Classical.propDecidable _)))


noncomputable def upperSliceTrisAt (Q : R3) (W_γ : List R3)
    (u_lo u_hi : Fin W_γ.length → R3) (z_cut : Fin W_γ.length → ℝ)
    (k : Fin W_γ.length) : List (R3 × R3 × R3) :=
  let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  if @decide (W_γ[k.val]'k.isLt = Q) (Classical.propDecidable _) then
    [(Q, wL kn (z_cut kn), u_hi kn)]
  else if @decide (W_γ[kn.val]'kn.isLt = Q) (Classical.propDecidable _) then
    [(Q, wL k (z_cut k), u_hi k)]
  else if @decide (u_lo k = u_lo kn) (Classical.propDecidable _) then
    [(wL k (z_cut k), u_hi k, u_hi kn), (wL k (z_cut k), u_hi kn, wL kn (z_cut kn))]
  else
    [(wL k (z_cut k), wL kn (z_cut kn), u_hi k)]


noncomputable def lowerSliceTrisAt (Q : R3) (W_γ : List R3)
    (u_lo u_hi : Fin W_γ.length → R3) (z_cut : Fin W_γ.length → ℝ)
    (k : Fin W_γ.length) : List (R3 × R3 × R3) :=
  let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  if @decide (W_γ[k.val]'k.isLt = Q) (Classical.propDecidable _) then
    [(Q, u_lo kn, wL kn (z_cut kn))]
  else if @decide (W_γ[kn.val]'kn.isLt = Q) (Classical.propDecidable _) then
    [(Q, u_lo k, wL k (z_cut k))]
  else if @decide (u_lo k = u_lo kn) (Classical.propDecidable _) then
    [(u_lo k, wL k (z_cut k), wL kn (z_cut kn))]
  else
    [(u_lo k, u_lo kn, wL kn (z_cut kn)), (u_lo k, wL kn (z_cut kn), wL k (z_cut k))]


noncomputable def stripSliceTrisAt (Q : R3) (W_γ : List R3)
    (u_lo u_hi : Fin W_γ.length → R3) (z_dep z_elev : Fin W_γ.length → ℝ)
    (k : Fin W_γ.length) : List (R3 × R3 × R3) :=
  let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  if @decide (W_γ[k.val]'k.isLt = Q) (Classical.propDecidable _) then
    [(Q, wL kn (z_dep kn), wL kn (z_elev kn))]
  else if @decide (W_γ[kn.val]'kn.isLt = Q) (Classical.propDecidable _) then
    [(Q, wL k (z_dep k), wL k (z_elev k))]
  else
    let i₀ := if k.val < kn.val then k else kn
    let i₁ := if k.val < kn.val then kn else k
    [(wL i₀ (z_dep i₀), wL i₁ (z_dep i₁), wL i₁ (z_elev i₁)),
     (wL i₀ (z_dep i₀), wL i₁ (z_elev i₁), wL i₀ (z_elev i₀))]


noncomputable def collarU1Trim (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3)
    (S₁_open : Set R3) (u_lo u_hi : Fin W_γ.length → R3)
    (z_elev : Fin W_γ.length → ℝ) : List (R3 × R3 × R3) :=
  nonSliceTris1 K W_γ S₁_open ++
    (List.finRange W_γ.length).flatMap (upperSliceTrisAt Q W_γ u_lo u_hi z_elev)


noncomputable def collarU2Trim (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3)
    (S₁_open : Set R3) (u_lo u_hi : Fin W_γ.length → R3)
    (z_dep : Fin W_γ.length → ℝ) : List (R3 × R3 × R3) :=
  nonSliceTris2 K W_γ S₁_open ++
    (List.finRange W_γ.length).flatMap (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep)


noncomputable def collarStripTris (Q : R3) (W_γ : List R3)
    (u_lo u_hi : Fin W_γ.length → R3)
    (z_dep z_elev : Fin W_γ.length → ℝ) : List (R3 × R3 × R3) :=
  (List.finRange W_γ.length).flatMap (stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev)


noncomputable def collarU1Plus (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3)
    (S₁_open : Set R3) (u_lo u_hi : Fin W_γ.length → R3)
    (z_dep z_elev : Fin W_γ.length → ℝ) : List (R3 × R3 × R3) :=
  collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev ++
    collarStripTris Q W_γ u_lo u_hi z_dep z_elev


noncomputable def collarU2Plus (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3)
    (S₁_open : Set R3) (u_lo u_hi : Fin W_γ.length → R3)
    (z_dep z_elev : Fin W_γ.length → ℝ) : List (R3 × R3 × R3) :=
  collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep ++
    collarStripTris Q W_γ u_lo u_hi z_dep z_elev

abbrev htcModelMan12 : ZHCombMan3 :=
  { n := 12, tets := spcbModelShell24 }


def htcOuterFace12 (i : Fin 4) : Finset (Fin 12) :=
  (Finset.univ.erase i).image spcbVertV


def htcOuterBdryCarrier12 : Set (Fin 12 → ℝ) :=
  ⋃ i : Fin 4, zhSimplexCarrier 12 (htcOuterFace12 i)


def htcPairFinset {n : ℕ} (p : Fin n × Fin n) : Finset (Fin n) :=
  {p.1, p.2}


def htcTripleFinset {n : ℕ} (q : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {q.1, q.2.1, q.2.2}


def htcNoDupList {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.any (· == x) && htcNoDupList xs


def htcNoSameTetPair : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) → Bool
  | [] => true
  | t :: ts => ts.all (fun τ => !spcbSameTetSet12 t τ) && htcNoSameTetPair ts


def htcOrdPairs12 : List (Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap (fun i =>
    ((List.finRange 12).filter (fun j => Nat.blt i.val j.val)).map (fun j => (i, j)))


def htcBdryTriples12 : List (Fin 12 × Fin 12 × Fin 12) :=
  [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2),
   (9, 10, 11), (8, 10, 11), (8, 9, 11), (8, 9, 10)]


def htcInTriple12 (q : Fin 12 × Fin 12 × Fin 12) (x : Fin 12) : Bool :=
  (x == q.1) || (x == q.2.1) || (x == q.2.2)


def htcTripleSubTet12 (q : Fin 12 × Fin 12 × Fin 12)
    (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) : Bool :=
  spcbInTet t q.1 && spcbInTet t q.2.1 && spcbInTet t q.2.2


def htcCheckTripleCount12 (q : Fin 12 × Fin 12 × Fin 12) : Bool :=
  match (spcbModelShell24.filter (fun t => htcTripleSubTet12 q t)).length with
  | 0 => !htcBdryTriples12.any (· == q)
  | 1 => htcBdryTriples12.any (· == q)
  | 2 => !htcBdryTriples12.any (· == q)
  | _ => false


def htcCheckFacesBool : Bool :=
  (List.finRange 12).all (fun i =>
    (List.finRange 12).all (fun j =>
      !Nat.blt i.val j.val ||
      (List.finRange 12).all (fun k =>
        !Nat.blt j.val k.val || htcCheckTripleCount12 (i, j, k)))) &&
  htcBdryTriples12.all (fun q => Nat.blt q.1.val q.2.1.val && Nat.blt q.2.1.val q.2.2.val)


def htcForceBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false


def htcForceMask12 {α : Type} (S : Fin 12 → Bool) (k : (Fin 12 → Bool) → α) : α :=
  htcForceBool (S 0) fun b0 =>
  htcForceBool (S 1) fun b1 =>
  htcForceBool (S 2) fun b2 =>
  htcForceBool (S 3) fun b3 =>
  htcForceBool (S 4) fun b4 =>
  htcForceBool (S 5) fun b5 =>
  htcForceBool (S 6) fun b6 =>
  htcForceBool (S 7) fun b7 =>
  htcForceBool (S 8) fun b8 =>
  htcForceBool (S 9) fun b9 =>
  htcForceBool (S 10) fun b10 =>
  htcForceBool (S 11) fun b11 =>
  k (fun i => match i.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
    | 8 => b8 | 9 => b9 | 10 => b10 | _ => b11)


def htcStepMask12 (masks : List (Fin 12 → Bool)) (S : Fin 12 → Bool) (y : Fin 12) : Bool :=
  S y || masks.any (fun m => m y && (List.finRange 12).any (fun x => S x && m x))


def htcIterMask12 (masks : List (Fin 12 → Bool)) :
    ℕ → (Fin 12 → Bool) → ((Fin 12 → Bool) → Bool) → Bool
  | 0, S, k => k S
  | n + 1, S, k =>
      htcForceMask12 (htcStepMask12 masks S) (fun S' => htcIterMask12 masks n S' k)


def htcConnMask12 (vMask : Fin 12 → Bool) (masks : List (Fin 12 → Bool)) : Bool :=
  (List.finRange 12).any vMask &&
  (List.finRange 12).all (fun u =>
    !vMask u ||
    htcIterMask12 masks 12 (fun z => z == u) (fun reach =>
      (List.finRange 12).all (fun v => !vMask v || reach v)))


def htcLkTets12 (v : Fin 12) : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  spcbModelShell24.filter (fun t => spcbInTet t v)


def htcInLkTri12 (v : Fin 12) (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) (x : Fin 12) : Bool :=
  spcbInTet t x && (x != v)


def htcLkVertMask12 (v : Fin 12) (x : Fin 12) : Bool :=
  (htcLkTets12 v).any (fun t => htcInLkTri12 v t x)


def htcLkEdgePairs12 (v : Fin 12) : List (Fin 12 × Fin 12) :=
  htcOrdPairs12.filter (fun p =>
    (htcLkTets12 v).any (fun t => htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2))


def htcLkBdryPairs12 (v : Fin 12) : List (Fin 12 × Fin 12) :=
  htcOrdPairs12.filter (fun p =>
    ((htcLkTets12 v).filter (fun t => htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2)).length == 1)


def htcTetOriTriples {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) :
    List (Fin n × Fin n × Fin n) :=
  [(t.2.1, t.2.2.1, t.2.2.2), (t.2.2.1, t.2.2.2, t.2.1), (t.2.2.2, t.2.1, t.2.2.1),
   (t.1, t.2.2.2, t.2.2.1), (t.2.2.2, t.2.2.1, t.1), (t.2.2.1, t.1, t.2.2.2),
   (t.1, t.2.1, t.2.2.2), (t.2.1, t.2.2.2, t.1), (t.2.2.2, t.1, t.2.1),
   (t.1, t.2.2.1, t.2.1), (t.2.2.1, t.2.1, t.1), (t.2.1, t.1, t.2.2.1)]


def htcEvenCycle3Fin12 (x y z a b c : Fin 12) : Bool :=
  ((a == x) && (b == y) && (c == z)) ||
  ((a == y) && (b == z) && (c == x)) ||
  ((a == z) && (b == x) && (c == y))


def htcHasOriFaceFin12 (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) (a b c : Fin 12) : Bool :=
  htcEvenCycle3Fin12 t.2.1 t.2.2.1 t.2.2.2 a b c ||
  htcEvenCycle3Fin12 t.1 t.2.2.2 t.2.2.1 a b c ||
  htcEvenCycle3Fin12 t.1 t.2.1 t.2.2.2 a b c ||
  htcEvenCycle3Fin12 t.1 t.2.2.1 t.2.1 a b c


def htcCheckOriCancelBool : Bool :=
  spcbModelShell24.all (fun t₁ =>
    spcbModelShell24.all (fun t₂ =>
      (t₁ == t₂) ||
      (htcTetOriTriples t₁).all (fun p => !htcHasOriFaceFin12 t₂ p.1 p.2.1 p.2.2)))


def htcCheckIntLinkBool (v : Fin 12) : Bool :=
  let tets_v := htcLkTets12 v
  let triMasks := tets_v.map (htcInLkTri12 v)
  let vMask := htcLkVertMask12 v
  let nV := ((List.finRange 12).filter vMask).length
  let edges := htcLkEdgePairs12 v
  !tets_v.isEmpty &&
  (edges.all (fun p =>
    (tets_v.filter (fun t => htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2)).length == 2)) &&
  ((List.finRange 12).all (fun w =>
    !vMask w ||
    let tets_vw := tets_v.filter (fun t => htcInLkTri12 v t w)
    let eMasks := tets_vw.map (fun t x => htcInLkTri12 v t x && (x != w))
    let lkVMask : Fin 12 → Bool := fun u => tets_vw.any (fun t => htcInLkTri12 v t u && (u != w))
    htcConnMask12 lkVMask eMasks &&
    (List.finRange 12).all (fun u =>
      !lkVMask u ||
      (tets_vw.filter (fun t => htcInLkTri12 v t u && (u != w))).length == 2))) &&
  htcConnMask12 vMask triMasks &&
  (nV + tets_v.length == edges.length + 2)


def htcCheckBdryLinkBool (v : Fin 12) : Bool :=
  let tets_v := htcLkTets12 v
  let triMasks := tets_v.map (htcInLkTri12 v)
  let vMask := htcLkVertMask12 v
  let nV := ((List.finRange 12).filter vMask).length
  let edges := htcLkEdgePairs12 v
  let bEdges := htcLkBdryPairs12 v
  let bMasks := bEdges.map (fun p x => (x == p.1) || (x == p.2))
  let bVMask : Fin 12 → Bool := fun x => bEdges.any (fun p => (x == p.1) || (x == p.2))
  !tets_v.isEmpty &&
  !bEdges.isEmpty &&
  (edges.all (fun p =>
    let c := (tets_v.filter (fun t => htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2)).length
    (c == 1) || (c == 2))) &&
  ((List.finRange 12).all (fun w =>
    !vMask w ||
    let tets_vw := tets_v.filter (fun t => htcInLkTri12 v t w)
    let eMasks := tets_vw.map (fun t x => htcInLkTri12 v t x && (x != w))
    let lkVMask : Fin 12 → Bool := fun u => tets_vw.any (fun t => htcInLkTri12 v t u && (u != w))
    let deg1Cnt := ((List.finRange 12).filter (fun u =>
      lkVMask u && ((tets_vw.filter (fun t => htcInLkTri12 v t u && (u != w))).length == 1))).length
    htcConnMask12 lkVMask eMasks &&
    (if bVMask w then
      (deg1Cnt == 2) &&
      (List.finRange 12).all (fun u =>
        !lkVMask u ||
        let d := (tets_vw.filter (fun t => htcInLkTri12 v t u && (u != w))).length
        (d == 1) || (d == 2))
     else
      (List.finRange 12).all (fun u =>
        !lkVMask u ||
        (tets_vw.filter (fun t => htcInLkTri12 v t u && (u != w))).length == 2)))) &&
  htcConnMask12 vMask triMasks &&
  htcConnMask12 bVMask bMasks &&
  (nV + tets_v.length == edges.length + 1) &&
  (htcOrdPairs12.all (fun p =>
    let inBdryE := bEdges.any (· == p)
    let rhs := (v != p.1) && (v != p.2) &&
      htcBdryTriples12.any (fun q =>
        htcInTriple12 q v && htcInTriple12 q p.1 && htcInTriple12 q p.2)
    inBdryE == rhs)) &&
  (tets_v.all (fun t =>
    htcBdryTriples12.all (fun qb =>
      !((List.finRange 12).any (fun u => spcbInTet t u && htcInTriple12 qb u)) ||
      htcBdryTriples12.any (fun q' =>
        htcInTriple12 q' v &&
        (List.finRange 12).all (fun x =>
          !(spcbInTet t x && htcInTriple12 qb x) || htcInTriple12 q' x)))))


def htcPatTet12 (pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) :
    Fin 12 × Fin 12 × Fin 12 × Fin 12 :=
  let u0 := if pat.2.2.2.2.1 then spcbVertM pat.1 else spcbVertV pat.1
  let u1 := if pat.2.2.2.2.2.1 then spcbVertM pat.2.1 else spcbVertV pat.2.1
  let u2 := if pat.2.2.2.2.2.2.1 then spcbVertM pat.2.2.1 else spcbVertV pat.2.2.1
  let u3 := if pat.2.2.2.2.2.2.2 then spcbVertM pat.2.2.2.1 else spcbVertV pat.2.2.2.1
  (u0, u1, u2, u3)


def htcCheckShellPatBool : Bool :=
  (wtShell12Pattern.all (fun pat => spcbModelShell24.any (· == htcPatTet12 pat))) &&
  (spcbModelShell24.all (fun t =>
    !((List.finRange 4).any (fun j => spcbInTet t (spcbVertV j))) ||
    wtShell12Pattern.any (fun pat => t == htcPatTet12 pat)))


def htcStairSupport (O I : Fin 4 → Fin 12) (j₀ m : Fin 4) : Finset (Fin 12) :=
  ((Finset.univ.filter (fun k : Fin 4 => k ≤ m ∧ k ≠ j₀)).image O) ∪
  ((Finset.univ.filter (fun k : Fin 4 => m ≤ k ∧ k ≠ j₀)).image I)


def htcClampAB (A B x : ℝ) : ℝ :=
  min B (max A x)


noncomputable def htcPos12 (r₂ : ℝ) (v : Fin 12) : R3 :=
  if h4 : v.val < 4 then
    wtHomTetVert r₂ ⟨v.val, h4⟩
  else if h8 : v.val < 8 then
    wtHomTetVert (5 / 16) ⟨v.val - 4, by omega⟩
  else
    wtInnerTetVert ⟨v.val - 8, by omega⟩


noncomputable def htcGeom12 (r₂ : ℝ) : (Fin 12 → ℝ) →ₗ[ℝ] R3 where
  toFun z := ∑ v : Fin 12, z v • htcPos12 r₂ v
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


noncomputable def htcPsi12 (r₂ : ℝ) (u : R3) (v : Fin 12) : ℝ :=
  let P := spcbPref u
  let r := P 4
  let C1 := max (0 : ℝ) (r₂ * (r - 5 / 16) / (r₂ - 5 / 16))
  let C2 := min r (max (0 : ℝ) (5 * r - 5 / 4))
  if h4 : v.val < 4 then
    let k : Fin 4 := ⟨v.val, h4⟩
    r₂⁻¹ * max (0 : ℝ) (min C1 (P k.succ) - max (0 : ℝ) (P k.castSucc))
  else if h8 : v.val < 8 then
    let k : Fin 4 := ⟨v.val - 4, by omega⟩
    (16 / 5 : ℝ) * max (0 : ℝ) (min C2 (P k.succ) - max C1 (P k.castSucc))
  else
    let k : Fin 4 := ⟨v.val - 8, by omega⟩
    4 * max (0 : ℝ) (min r (P k.succ) - max C2 (P k.castSucc))


noncomputable def htcEmbedCol (n : ℕ) (t₀ : Fin n × Fin n × Fin n × Fin n) (r₂ : ℝ) :
    (Fin 12 → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun z := ∑ v : Fin 12, z v • zhStdTetEmbed n t₀ (htcPos12 r₂ v)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

def oisgRemCol {n_col : ℕ} (w_r2 : Fin 4 → Fin n_col) : List (Fin n_col) :=
  (List.finRange n_col).filter (fun w => decide (∀ j : Fin 4, w ≠ w_r2 j))


def oisgFindR2 {n_col : ℕ} (w_r2 : Fin 4 → Fin n_col) (w : Fin n_col) : Option (Fin 4) :=
  if w = w_r2 0 then some 0
  else if w = w_r2 1 then some 1
  else if w = w_r2 2 then some 2
  else if w = w_r2 3 then some 3
  else none


def oisgNumVerts (n_out n_col : ℕ) (w_r2 : Fin 4 → Fin n_col) : ℕ :=
  n_out + (oisgRemCol w_r2).length


def oisgPhiOut (n_out n_col : ℕ) (w_r2 : Fin 4 → Fin n_col) (u : Fin n_out) :
    Fin (oisgNumVerts n_out n_col w_r2) :=
  Fin.castAdd (oisgRemCol w_r2).length u


def oisgPhiCol (n_out n_col : ℕ) (v_r2 : Fin 4 → Fin n_out) (w_r2 : Fin 4 → Fin n_col)
    (w : Fin n_col) : Fin (oisgNumVerts n_out n_col w_r2) :=
  match oisgFindR2 w_r2 w with
  | some j => oisgPhiOut n_out n_col w_r2 (v_r2 j)
  | none =>
      let idx := (oisgRemCol w_r2).idxOf w
      if h : idx < (oisgRemCol w_r2).length then
        Fin.natAdd n_out ⟨idx, h⟩
      else
        oisgPhiOut n_out n_col w_r2 (v_r2 0)


def oisgMapTet4 {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂)
    (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) :
    Fin m₂ × Fin m₂ × Fin m₂ × Fin m₂ :=
  (φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2)


def oisgMan3 (M_out M_col : ZHCombMan3)
    (v_r2 : Fin 4 → Fin M_out.n) (w_r2 : Fin 4 → Fin M_col.n) : ZHCombMan3 where
  n := oisgNumVerts M_out.n M_col.n w_r2
  tets :=
    M_out.tets.map (oisgMapTet4 (oisgPhiOut M_out.n M_col.n w_r2)) ++
    M_col.tets.map (oisgMapTet4 (oisgPhiCol M_out.n M_col.n v_r2 w_r2))


noncomputable def oisgVertImg {n_W : ℕ} (M_out M_col : ZHCombMan3)
    (ι_out : (Fin M_out.n → ℝ) →ₗ[ℝ] (Fin n_W → ℝ))
    (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin n_W → ℝ))
    (w_r2 : Fin 4 → Fin M_col.n)
    (v : Fin (oisgNumVerts M_out.n M_col.n w_r2)) : Fin n_W → ℝ :=
  if hv : v.val < M_out.n then
    ι_out (Pi.single ⟨v.val, hv⟩ 1)
  else
    have hrem : v.val - M_out.n < (oisgRemCol w_r2).length := by
      have hv_lt := v.isLt
      dsimp [oisgNumVerts] at hv_lt
      omega
    ι_col (Pi.single ((oisgRemCol w_r2)[v.val - M_out.n]'hrem) 1)


noncomputable def oisgIota {n_W : ℕ} (M_out M_col : ZHCombMan3)
    (ι_out : (Fin M_out.n → ℝ) →ₗ[ℝ] (Fin n_W → ℝ))
    (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin n_W → ℝ))
    (w_r2 : Fin 4 → Fin M_col.n) :
    (Fin (oisgNumVerts M_out.n M_col.n w_r2) → ℝ) →ₗ[ℝ] (Fin n_W → ℝ) :=
  Fintype.linearCombination ℝ (oisgVertImg M_out M_col ι_out ι_col w_r2)

def fc1spgSubstVert {n : ℕ} (target : Fin n) (w : Fin n) : Fin (n + 1) :=
  if w = target then Fin.last n else Fin.castSucc w


def fc1spgStellarTri (K : ZHCombMan3) (a b c : Fin K.n) : ZHCombMan3 where
  n := K.n + 1
  tets := K.tets.flatMap (fun t =>
    if ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t then
      [zhRefMapTet4 (fc1spgSubstVert a) t,
       zhRefMapTet4 (fc1spgSubstVert b) t,
       zhRefMapTet4 (fc1spgSubstVert c) t]
    else
      [zhRefMapTet4 Fin.castSucc t])


noncomputable def fc1spgPiStep {n : ℕ} (a b c : Fin n) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w :=
    (∑ v : Fin n, w (Fin.castSucc v) • Pi.single v (1 : ℝ)) +
    w (Fin.last n) • ((1 / 3 : ℝ) •
      (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ)))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum, smul_add]


noncomputable def fc1spgSigmaStep {n : ℕ} (a b c : Fin n)
    (z : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  let m : ℝ := min (z a) (min (z b) (z c))
  Fin.snoc (fun v : Fin n => if v = a ∨ v = b ∨ v = c then z v - m else z v) (3 * m)


def FC1SPGStellarShellSpec : Prop :=
  ∀ (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (f_minus_K : Finset (Fin K.n))
    (a b c : Fin K.n),
    IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
    a ≠ b → b ≠ c → c ≠ a →
    (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) →
    (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t →
      ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) →
    let K_plus := fc1spgStellarTri K a b c
    let π_step := fc1spgPiStep a b c
    let σ_step := fc1spgSigmaStep a b c
    let v_last := Fin.last K.n
    let f₁ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
    let f₂ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
    let f₃ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
    (∃ t₁ ∈ K.tets, ∃ t₂ ∈ K.tets, ∃ u₁ u₂ : Fin K.n,
      t₁ ≠ t₂ ∧ u₁ ≠ u₂ ∧
      u₁ ∉ ({a, b, c} : Finset (Fin K.n)) ∧ u₂ ∉ ({a, b, c} : Finset (Fin K.n)) ∧
      zhTetFinset t₁ = insert u₁ {a, b, c} ∧ zhTetFinset t₂ = insert u₂ {a, b, c} ∧
      (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ↔ t = t₁ ∨ t = t₂)) ∧
    (∀ s_plus : Finset (Fin (K.n + 1)),
      (∃ t_plus ∈ K_plus.tets, zhTetFinset t_plus = s_plus) ↔
        ((∃ t ∈ K.tets, ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
            s_plus = (zhTetFinset t).image Fin.castSucc) ∨
         (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧
            (s_plus = insert v_last ((zhTetFinset t \ {a}).image Fin.castSucc) ∨
             s_plus = insert v_last ((zhTetFinset t \ {b}).image Fin.castSucc) ∨
             s_plus = insert v_last ((zhTetFinset t \ {c}).image Fin.castSucc))))) ∧
    IsFC1iManifoldShell W₁₁ t₀ K_plus (ι_K.comp π_step) (f_minus_K.image Fin.castSucc) ∧
    (∀ f_plus : Finset (Fin (K.n + 1)),
      K_plus.isBdryFace f_plus ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = f.image Fin.castSucc) ∧
    (∀ e : Finset (Fin K.n), e.card ≤ 2 → (∃ t ∈ K.tets, e ⊆ zhTetFinset t) →
      ∃ t_plus ∈ K_plus.tets, e.image Fin.castSucc ⊆ zhTetFinset t_plus) ∧
    Continuous π_step ∧ Continuous σ_step ∧
    (∀ v : Fin K.n, π_step (Pi.single (Fin.castSucc v) 1) = Pi.single v 1) ∧
    π_step (Pi.single v_last 1) =
      (1 / 3 : ℝ) • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) ∧
    (∀ z : Fin K.n → ℝ, π_step (σ_step z) = z) ∧
    Set.MapsTo π_step K_plus.carrier K.carrier ∧
    Set.MapsTo σ_step K.carrier K_plus.carrier ∧
    (∀ w ∈ K_plus.carrier, σ_step (π_step w) = w) ∧
    (∀ t_plus ∈ K_plus.tets, ∃ t ∈ K.tets,
      ((({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧ v_last ∈ zhTetFinset t_plus) ∨
       (¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
        zhTetFinset t_plus = (zhTetFinset t).image Fin.castSucc)) ∧
      π_step '' zhSimplexCarrier (K.n + 1) (zhTetFinset t_plus) ⊆
        zhSimplexCarrier K.n (zhTetFinset t)) ∧
    (∀ f : Finset (Fin K.n), f.card = 3 → f ≠ {a, b, c} →
      σ_step '' zhSimplexCarrier K.n f = zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc) ∧
      ∀ w ∈ zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc), σ_step (π_step w) = w) ∧
    σ_step '' zhSimplexCarrier K.n {a, b, c} =
      zhSimplexCarrier (K.n + 1) f₁ ∪ zhSimplexCarrier (K.n + 1) f₂ ∪
        zhSimplexCarrier (K.n + 1) f₃ ∧
    (∀ w ∈ zhSimplexCarrier (K.n + 1) f₁ ∪ zhSimplexCarrier (K.n + 1) f₂ ∪
        zhSimplexCarrier (K.n + 1) f₃,
      σ_step (π_step w) = w)


open Classical in
def FC1SPGDecompWithWitness (K₁ : ZHCombMan3) (X₀₁ C_star : Finset (Fin K₁.n))
    (K' : ZHCombMan3) (X₀' : Finset (Fin K'.n))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (X₀_ref C_star_ref : Finset (Fin K'.n)) : Prop :=
  C_star ∈ fc1SurfComps K₁ X₀₁ ∧
  Set.InjOn ι_ref K'.carrier ∧
  ι_ref '' K'.carrier = K₁.carrier ∧
  C_star_ref ∈ fc1SurfComps K' X₀_ref ∧
  ∃ (tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos : List (Finset (Fin K'.n)))
    (R_neg R_pos I₁ I₂ : Finset (Finset (Fin K'.n)))
    (γ_neg γ_pos : ℝ → (Fin K'.n → ℝ)),
    IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀_ref) ∧
    surf2Verts K'.n (fc1SurfTris K' X₀_ref) = X₀_ref ∧
    (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) ∧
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
    ι_ref '' surf2Carrier K'.n
        ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))) =
      surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))) ∧
    (∀ C_r ∈ fc1SurfComps K' X₀_ref, C_r ≠ C_star_ref →
      C_r ∈ fc1SurfComps K' X₀' ∧
      List.Perm
        ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r)))
        ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_r)))) ∧
    (∃ f_post ∈ tris_D_neg,
      ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_post).Nonempty →
        Disjoint (zhTetFinset t')
          (X₀_ref ∪ surf2Verts K'.n tris_rem ∪ surf2Verts K'.n tris_D_pos)) ∧
    (∃ f_pre ∈ tris_A_left,
      ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_pre).Nonempty →
        Disjoint (zhTetFinset t')
          (X₀' ∪ (X₀_ref \ C_star_ref) ∪ surf2Verts K'.n tris_rem ∪
            surf2Verts K'.n tris_A_right) ∧
        (∀ v ∈ zhTetFinset t', ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → v ∉ f_b)) ∧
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

open Classical in
noncomputable def fc1sppermTrisRem (K₁ : ZHCombMan3) (X₀₁ C_star : Finset (Fin K₁.n))
    (E_safe : R3 → (Fin K₁.n → ℝ)) (K' : ZHCombMan3)
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (C_star_ref : Finset (Fin K'.n)) : List (Finset (Fin K'.n)) :=
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
  let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
  tris_pre.filter (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_Cstar \ A_open))


open Classical in
noncomputable def fc1sppermTrisALeft (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_safe : R3 → (Fin K₁.n → ℝ)) (K' : ZHCombMan3)
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (C_star_ref : Finset (Fin K'.n)) : List (Finset (Fin K'.n)) :=
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
  tris_pre.filter (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spALeftDomSet))


open Classical in
noncomputable def fc1sppermTrisARight (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_safe : R3 → (Fin K₁.n → ℝ)) (K' : ZHCombMan3)
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (C_star_ref : Finset (Fin K'.n)) : List (Finset (Fin K'.n)) :=
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
  tris_pre.filter (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spARightDomSet))


open Classical in
noncomputable def fc1sppermTrisDNeg (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_safe : R3 → (Fin K₁.n → ℝ)) (K' : ZHCombMan3)
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : List (Finset (Fin K'.n)) :=
  let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
  (fc1SurfTris K' X₀').filter (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg))


open Classical in
noncomputable def fc1sppermTrisDPos (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_safe : R3 → (Fin K₁.n → ℝ)) (K' : ZHCombMan3)
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : List (Finset (Fin K'.n)) :=
  let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  (fc1SurfTris K' X₀').filter (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos))

noncomputable def cmNorm2D (v : ℝ × ℝ) : ℝ :=
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)


noncomputable def cmUnit2D (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 / cmNorm2D v, v.2 / cmNorm2D v)


def cmRightNorm2D (e : ℝ × ℝ) : ℝ × ℝ :=
  (e.2, -e.1)


def cmCoreDom (A : List (ℝ × ℝ)) (E_in E_out : ℝ × ℝ) : List (ℝ × ℝ) :=
  [E_in] ++ A ++ [E_out]


noncomputable def cmCoreTgt (A : List (ℝ × ℝ)) (E_in E_out : ℝ × ℝ) : List (ℝ × ℝ) :=
  let p₀ := A.getD 0 (0, 0)
  let p_L := A.getD (A.length - 1) (0, 0)
  let M_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + p₀)
  let M_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + p_L)
  let K : ℕ := A.length - 1
  [E_in] ++ List.ofFn (fun j : Fin A.length =>
    (1 - (j.val : ℝ) / (K : ℝ)) • M_in + ((j.val : ℝ) / (K : ℝ)) • M_out) ++ [E_out]


noncomputable def cmMiterVec (C : List (ℝ × ℝ)) (m : ℕ) : ℝ × ℝ :=
  if m = 0 then (0, -1)
  else if m + 1 < C.length then
    let v_prev := C.getD (m - 1) (0, 0)
    let v_cur := C.getD m (0, 0)
    let v_next := C.getD (m + 1) (0, 0)
    cmRightNorm2D (cmUnit2D (v_cur - v_prev)) + cmRightNorm2D (cmUnit2D (v_next - v_cur))
  else (0, 1)


noncomputable def cmOuterPoly (C : List (ℝ × ℝ)) (ε : ℝ) : List (ℝ × ℝ) :=
  List.ofFn (fun m : Fin C.length => C[m.val]'m.isLt + ε • cmMiterVec C m.val)


noncomputable def cmOpenChainSet (C : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ m : Fin (C.length - 1),
    segment ℝ (C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)))
      (C[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt))

noncomputable def chsAfTriFace2 (planes : List (R3 × ℝ))
    (Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : ArrSign planes.length :=
  let q₁ := mkCubePt Δ.2.1 0
  let q₂ := mkCubePt Δ.2.2 0
  if @decide (arrRank planes (arrPtSign planes q₁) = 2) (Classical.propDecidable _) then
    arrPtSign planes q₁
  else
    arrPtSign planes q₂


noncomputable def chsAfLiftChamber (planes : List (R3 × ℝ)) (isPos : Bool)
    (τ₂ : ArrSign planes.length) : ArrSign planes.length :=
  let sgn : ℝ := if isPos then 1 else -1
  fun i : Fin planes.length =>
    if τ₂ i = 1 then
      if @decide (sgn * ((planes[i.val]'i.isLt).1 2) < 0) (Classical.propDecidable _) then 0 else 2
    else
      τ₂ i


noncomputable def chsAfMainApex (planes : List (R3 × ℝ)) (isPos : Bool)
    (Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : R3 :=
  arrBary planes 1 (chsAfLiftChamber planes isPos (chsAfTriFace2 planes Δ))


noncomputable def chsAfEdgePerp (planes : List (R3 × ℝ))
    (Δ_L : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u v : ℝ × ℝ) : R3 :=
  let p₀ := mkCubePt u 0
  let p₁ := mkCubePt v 0
  let d := p₁ - p₀
  let n_raw := BraidClosure.mkR3 (-d 1) (d 0) 0
  let τ₂_L := chsAfTriFace2 planes Δ_L
  if @decide (inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) < 0) (Classical.propDecidable _) then
    n_raw
  else
    -n_raw


noncomputable def chsAfSlopeSign (planes : List (R3 × ℝ)) (isPos : Bool)
    (τ₁ : ArrSign planes.length) (n_perp : R3) (s : ℝ) : ArrSign planes.length :=
  let sgn : ℝ := if isPos then 1 else -1
  let e_z : R3 := BraidClosure.mkR3 0 0 sgn
  let L : ℝ := inner ℝ n_perp n_perp
  fun i : Fin planes.length =>
    if τ₁ i = 1 then
      let n_i := (planes[i.val]'i.isLt).1
      let a_i := inner ℝ n_i n_perp / L
      let b_i := inner ℝ n_i e_z
      let val := a_i * s + b_i
      if @decide (val < 0) (Classical.propDecidable _) then 0
      else if @decide (val = 0) (Classical.propDecidable _) then 1
      else 2
    else
      τ₁ i


noncomputable def chsAfSlopeRoots (planes : List (R3 × ℝ)) (isPos : Bool)
    (τ₁ : ArrSign planes.length) (n_perp : R3) : Finset ℝ :=
  let sgn : ℝ := if isPos then 1 else -1
  let e_z : R3 := BraidClosure.mkR3 0 0 sgn
  let L : ℝ := inner ℝ n_perp n_perp
  let J₁ := @Finset.filter _ (fun i : Fin planes.length =>
    τ₁ i = 1 ∧ inner ℝ (planes[i.val]'i.isLt).1 n_perp / L ≠ 0)
    (Classical.decPred _) Finset.univ
  @Finset.image _ _ (Classical.decEq ℝ)
    (fun i : Fin planes.length =>
      -(inner ℝ (planes[i.val]'i.isLt).1 e_z) /
        (inner ℝ (planes[i.val]'i.isLt).1 n_perp / L)) J₁


noncomputable def chsAfEdgeFan (planes : List (R3 × ℝ)) (isPos : Bool)
    (Δ_L Δ_R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u v : ℝ × ℝ) : List R3 :=
  let τ₂_L := chsAfTriFace2 planes Δ_L
  let τ₂_R := chsAfTriFace2 planes Δ_R
  if @decide (τ₂_L = τ₂_R) (Classical.propDecidable _) then
    [chsAfMainApex planes isPos Δ_L]
  else
    let p₁ := mkCubePt v 0
    let τ₁ := arrPtSign planes p₁
    let n_perp := chsAfEdgePerp planes Δ_L u v
    let S_roots := chsAfSlopeRoots planes isPos τ₁ n_perp
    let k := S_roots.card
    let iso := S_roots.orderIsoOfFin (rfl : S_roots.card = k)
    let s_root : Fin k → ℝ := fun r => (iso r).1
    let t_sample : Fin (k + 1) → ℝ := fun m =>
      if hk : 0 < k then
        if m.val = 0 then s_root ⟨0, hk⟩ - 1
        else if hm : m.val < k then
          (s_root ⟨m.val - 1, by omega⟩ + s_root ⟨m.val, hm⟩) / 2
        else s_root ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1
      else 0
    List.ofFn (fun idx : Fin (2 * k + 1) =>
      if hmod : idx.val % 2 = 0 then
        arrBary planes 1
          (chsAfSlopeSign planes isPos τ₁ n_perp (t_sample ⟨idx.val / 2, by omega⟩))
      else
        arrBary planes 1
          (chsAfSlopeSign planes isPos τ₁ n_perp (s_root ⟨idx.val / 2, by omega⟩)))


def ChsAfBaseLiftSpec (planes : List (R3 × ℝ))
    (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ : ℝ) (isPos : Bool) : Prop :=
  let T₀ := chsBuildBaseT0 planes C₂ C₂_rim
  let chambers := chsHalfChambers planes C₂ C₂_rim ε₀ isPos
  let tets := chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos
  let sgn : ℝ := if isPos then 1 else -1
  (∀ τ₃ ∈ chambers,
    0 < sgn * ((arrBary planes 1 τ₃) 2) ∧
    ∀ y ∈ arrClosedFace planes 1 τ₃, 0 ≤ sgn * (y 2)) ∧
  (∀ T₁ ∈ tets, ∀ T₂ ∈ tets, tetVertSet3 T₁ = tetVertSet3 T₂ → T₁ = T₂) ∧
  (∀ F ∈ arrFlags planes 1 chambers,
    ∃ T ∈ tets,
      tetVertSet3 T =
        {arrBary planes 1 F.1, arrBary planes 1 F.2.1,
         arrBary planes 1 F.2.2.1, arrBary planes 1 F.2.2.2}) ∧
  (∀ T ∈ tets,
    ∃ F ∈ arrFlags planes 1 chambers,
      tetVertSet3 T =
        {arrBary planes 1 F.1, arrBary planes 1 F.2.1,
         arrBary planes 1 F.2.2.1, arrBary planes 1 F.2.2.2}) ∧
  (∀ Δ ∈ T₀,
    ∃ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
      Δ = chsMkTri2 planes f ∧
      chsAfTriFace2 planes Δ = f.2.2 ∧
      (arrBary planes 1 f.1) 2 = 0 ∧
      (arrBary planes 1 f.2.1) 2 = 0 ∧
      ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) =
        {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2}) ∧
  (∀ τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim,
    (∀ i : Fin planes.length, τ₂ i = 1 →
      (planes[i.val]'i.isLt).1 0 = 0 ∧
      (planes[i.val]'i.isLt).1 1 = 0 ∧
      sgn * ((planes[i.val]'i.isLt).1 2) ≠ 0) ∧
    chsAfLiftChamber planes isPos τ₂ ∈ chambers ∧
    arrSignLe τ₂ (chsAfLiftChamber planes isPos τ₂) ∧
    (∀ σ₃ ∈ chambers, arrSignLe τ₂ σ₃ → σ₃ = chsAfLiftChamber planes isPos τ₂)) ∧
  (∀ Δ ∈ T₀,
    0 < sgn * ((chsAfMainApex planes isPos Δ) 2) ∧
    ∃! T : Tet3, T ∈ tets ∧
      ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) ⊆ tetVertSet3 T ∧
      tetVertSet3 T =
        {mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0, chsAfMainApex planes isPos Δ})

def wt3IsValidPABreaks (a b : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ) : Prop :=
  2 ≤ ts.length ∧
  List.Pairwise (· < ·) ts ∧
  ts.head? = some a ∧
  ts.getLast? = some b ∧
  ∀ i : ℕ, ∀ hi : i + 1 < ts.length,
    let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
    let t₁ := ts[i + 1]'hi
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      γ ((1 - α) * t₀ + α * t₁) = (1 - α) • γ t₀ + α • γ t₁


def wt3AvoidsGrid (γ : ℝ → ℝ × ℝ) (ts : List ℝ) (c_v : ℝ) : Prop :=
  ∀ t ∈ ts, ∀ m : ℤ, (γ t).1 ≠ (m : ℝ) + c_v


noncomputable def wt3CrossCount (γ : ℝ → ℝ × ℝ) (ts : List ℝ) (c_v : ℝ) : ℕ :=
  ((List.range (ts.length - 1)).map (fun i =>
    if hi : i + 1 < ts.length then
      (Int.floor ((γ (ts[i + 1]'hi)).1 - c_v) -
        Int.floor ((γ (ts[i]'(Nat.lt_of_succ_lt hi))).1 - c_v)).natAbs
    else 0)).sum


def wt3IsExcursion (I_dom : Set ℝ) (γ : ℝ → ℝ × ℝ) (c_v t_in t_out : ℝ)
    (m₀ : ℤ) (σ_side : ℝ) : Prop :=
  t_in < t_out ∧
  Set.Icc t_in t_out ⊆ I_dom ∧
  (σ_side = 1 ∨ σ_side = -1) ∧
  (γ t_in).1 = (m₀ : ℝ) + c_v ∧
  (γ t_out).1 = (m₀ : ℝ) + c_v ∧
  ∀ t ∈ Set.Ioo t_in t_out,
    0 < σ_side * ((γ t).1 - ((m₀ : ℝ) + c_v)) ∧
    σ_side * ((γ t).1 - ((m₀ : ℝ) + c_v)) < 1

open Classical in
def FC1SPGEqSurf2PatchSpec : Prop :=
  (∀ (N : ℕ) (a b c : Fin N)
     (tris : List (Finset (Fin N)))
     (tris_plus : List (Finset (Fin (N + 1)))),
    a ≠ b → b ≠ c → c ≠ a →
    ({a, b, c} : Finset (Fin N)) ∉ tris →
    List.Perm tris_plus (tris.map (fun f => f.image Fin.castSucc)) →
    let π_step := fc1spgPiStep a b c
    let σ_step := fc1spgSigmaStep a b c
    surf2Verts (N + 1) tris_plus = (surf2Verts N tris).image Fin.castSucc ∧
    surf2Edges (N + 1) tris_plus =
      (surf2Edges N tris).image (fun e => e.image Fin.castSucc) ∧
    ((∀ f ∈ tris, f.card = 3) →
      σ_step '' surf2Carrier N tris = surf2Carrier (N + 1) tris_plus ∧
      ∀ w ∈ surf2Carrier (N + 1) tris_plus,
        π_step w ∈ surf2Carrier N tris ∧ σ_step (π_step w) = w) ∧
    (IsClosedCombSurf2 N tris → IsClosedCombSurf2 (N + 1) tris_plus) ∧
    (IsFC1SContractiblePatch N tris → IsFC1SContractiblePatch (N + 1) tris_plus)) ∧
  (∀ (N : ℕ) (a b c : Fin N)
     (tris : List (Finset (Fin N)))
     (tris_plus : List (Finset (Fin (N + 1)))),
    a ≠ b → b ≠ c → c ≠ a →
    let f₀ : Finset (Fin N) := {a, b, c}
    let v_last : Fin (N + 1) := Fin.last N
    let f₁ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
    let f₂ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
    let f₃ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
    let π_step := fc1spgPiStep a b c
    let σ_step := fc1spgSigmaStep a b c
    f₀ ∈ tris →
    tris.Nodup →
    List.Perm tris_plus
      (((tris.erase f₀).map (fun f => f.image Fin.castSucc)) ++ [f₁, f₂, f₃]) →
    surf2Verts (N + 1) tris_plus = insert v_last ((surf2Verts N tris).image Fin.castSucc) ∧
    surf2Edges (N + 1) tris_plus =
      (surf2Edges N tris).image (fun e => e.image Fin.castSucc) ∪
        {{v_last, Fin.castSucc a}, {v_last, Fin.castSucc b}, {v_last, Fin.castSucc c}} ∧
    ((∀ f ∈ tris, f.card = 3) →
      σ_step '' surf2Carrier N tris = surf2Carrier (N + 1) tris_plus ∧
      ∀ w ∈ surf2Carrier (N + 1) tris_plus,
        π_step w ∈ surf2Carrier N tris ∧ σ_step (π_step w) = w) ∧
    (IsClosedCombSurf2 N tris → IsClosedCombSurf2 (N + 1) tris_plus) ∧
    (IsFC1SContractiblePatch N tris → IsFC1SContractiblePatch (N + 1) tris_plus)) ∧
  (∀ (K : ZHCombMan3) (a b c : Fin K.n) (X₀ : Finset (Fin K.n)),
    let K_plus := fc1spgStellarTri K a b c
    let v_last : Fin (K.n + 1) := Fin.last K.n
    let f₀ : Finset (Fin K.n) := {a, b, c}
    let f₁ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
    let f₂ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
    let f₃ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
    (let X₀_plus := X₀.image Fin.castSucc
     List.Perm (fc1SurfTris K_plus X₀_plus)
       ((fc1SurfTris K X₀).map (fun f => f.image Fin.castSucc)) →
     fc1SurfComps K_plus X₀_plus =
       (fc1SurfComps K X₀).image (fun C => C.image Fin.castSucc) ∧
     ∀ C : Finset (Fin K.n),
       List.Perm
         ((fc1SurfTris K_plus X₀_plus).filter (fun f => decide (f ⊆ C.image Fin.castSucc)))
         (((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))).map
           (fun f => f.image Fin.castSucc))) ∧
    (let X₀_plus := insert v_last (X₀.image Fin.castSucc)
     let C₀ := fc1CompVerts K X₀ a
     let C₀_plus := insert v_last (C₀.image Fin.castSucc)
     a ≠ b → b ≠ c → c ≠ a →
     f₀ ∈ fc1SurfTris K X₀ →
     List.Perm (fc1SurfTris K_plus X₀_plus)
       ((((fc1SurfTris K X₀).erase f₀).map (fun f => f.image Fin.castSucc)) ++ [f₁, f₂, f₃]) →
     C₀ ∈ fc1SurfComps K X₀ ∧
     f₀ ⊆ C₀ ∧
     (∀ C ∈ fc1SurfComps K X₀, (f₀ ∩ C).Nonempty → C = C₀) ∧
     fc1SurfComps K_plus X₀_plus =
       insert C₀_plus (((fc1SurfComps K X₀).erase C₀).image (fun C => C.image Fin.castSucc)) ∧
     C₀_plus ∉ ((fc1SurfComps K X₀).erase C₀).image (fun C => C.image Fin.castSucc) ∧
     List.Perm
       ((fc1SurfTris K_plus X₀_plus).filter (fun f => decide (f ⊆ C₀_plus)))
       (((((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀))).erase f₀).map
         (fun f => f.image Fin.castSucc)) ++ [f₁, f₂, f₃]) ∧
     ∀ C ∈ (fc1SurfComps K X₀).erase C₀,
       List.Perm
         ((fc1SurfTris K_plus X₀_plus).filter (fun f => decide (f ⊆ C.image Fin.castSucc)))
         (((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))).map
           (fun f => f.image Fin.castSucc)))) ∧
  (∀ (N : ℕ) (a b c : Fin N)
     (S_rem S_D : Set (Fin N → ℝ))
     (S_rem_p S_D_p : Set (Fin (N + 1) → ℝ)),
    a ≠ b → b ≠ c → c ≠ a →
    let π_step := fc1spgPiStep a b c
    let σ_step := fc1spgSigmaStep a b c
    (σ_step '' S_rem = S_rem_p ∧
      ∀ w ∈ S_rem_p, π_step w ∈ S_rem ∧ σ_step (π_step w) = w) →
    (σ_step '' S_D = S_D_p ∧
      ∀ w ∈ S_D_p, π_step w ∈ S_D ∧ σ_step (π_step w) = w) →
    (∀ γ : ℝ → (Fin N → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (S_rem ∩ S_D) →
      ¬ IsZHNullhomotopicLoopIn S_rem γ →
      let γ_p := σ_step ∘ γ
      ContinuousOn γ_p (Set.Icc (0 : ℝ) 1) ∧
      γ_p 0 = γ_p 1 ∧
      Set.MapsTo γ_p (Set.Icc (0 : ℝ) 1) (S_rem_p ∩ S_D_p) ∧
      ¬ IsZHNullhomotopicLoopIn S_rem_p γ_p) ∧
    ((∃ p ∈ S_D \ S_rem,
        ∃ r : (Fin N → ℝ) → (Fin N → ℝ),
          ContinuousOn r (S_D \ {p}) ∧
          Set.MapsTo r (S_D \ {p}) (S_rem ∩ S_D) ∧
          (∀ z ∈ S_rem ∩ S_D, r z = z)) →
      ∃ p_p ∈ S_D_p \ S_rem_p,
        ∃ r_p : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ),
          ContinuousOn r_p (S_D_p \ {p_p}) ∧
          Set.MapsTo r_p (S_D_p \ {p_p}) (S_rem_p ∩ S_D_p) ∧
          (∀ w ∈ S_rem_p ∩ S_D_p, r_p w = w)))

def mheCapPyrSet : Set R3 :=
  {z : R3 | 0 ≤ z 2 ∧ z 2 ≤ 1 ∧ max (|z 0|) (|z 1|) ≤ 1 - z 2}


noncomputable def mheCapUnfold (σ : ℝ) (u : R3) : R3 :=
  let y := fc1HalfCubeToPyr (BraidClosure.mkR3 (u 0) (u 1) (2 * (1 - σ * u 2)))
  BraidClosure.mkR3 (y 0) (y 1) (1 - y 2)


noncomputable def mheCapUnfoldInv (σ : ℝ) (z : R3) : R3 :=
  let x := fc1PyrToHalfCube (BraidClosure.mkR3 (z 0) (z 1) (1 - z 2))
  BraidClosure.mkR3 (x 0) (x 1) (σ * (1 - x 2 / 2))


noncomputable def mheTetReadout {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) :
    (Fin n → ℝ) →ₗ[ℝ] R3 where
  toFun w := BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
  map_add' x y := by
    ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
  map_smul' r x := by
    ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]


noncomputable def mheTetFaceCoord (i : Fin 4) (u : R3) : ℝ :=
  ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] i


def IsMHEPreparedHandleData (W₁₁ M₂_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
    (r₂ r₃ α_gap d_buf : ℝ)
    (cells_E' : List PolyCell3) : Prop :=
  r₂ < α_gap ∧
  α_gap < r₃ ∧
  Disjoint (ι₂_ext '' (E_Δ '' closedCube3 1)) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) ∧
  zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet r₂) ⊆ ι₂_ext '' M₂_ext.carrier ∧
  IsClosed (M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2})) ∧
  0 < d_buf ∧
  (∀ w₁ ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8},
   ∀ w₂ ∈ M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 3 / 4}),
     d_buf ≤ ‖w₁ - w₂‖) ∧
  (∀ w₁ ∈ M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 5 / 8}),
   ∀ w₂ ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2},
     d_buf ≤ ‖w₁ - w₂‖) ∧
  (∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    Set.MapsTo (mheCapUnfold σ) {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2} mheCapPyrSet ∧
    Set.MapsTo (mheCapUnfoldInv σ) mheCapPyrSet {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2} ∧
    (∀ u : R3, u ∈ closedCube3 1 → 1 / 2 ≤ σ * u 2 →
      mheCapUnfoldInv σ (mheCapUnfold σ u) = u ∧
      ((mheCapUnfold σ u) 2 = 0 ↔ max (|u 0|) (|u 1|) = 1 ∨ σ * u 2 = 1 / 2)) ∧
    (∀ z ∈ mheCapPyrSet, mheCapUnfold σ (mheCapUnfoldInv σ z) = z) ∧
    (∀ u₀ : R3, u₀ ∈ closedCube3 1 → 1 / 2 ≤ σ * u₀ 2 → σ * u₀ 2 ≤ 5 / 8 →
      ∀ z : R3, ‖z - mheCapUnfold σ u₀‖ < 1 / 16 → 0 ≤ z 2 →
        z ∈ mheCapPyrSet ∧ σ * (mheCapUnfoldInv σ z) 2 ≤ 3 / 4)) ∧
  IsPolyCellPartition (closedCube3 1) cells_E' ∧
  (∀ H ∈ cells_E',
    (∀ c ∈ ([-(1 / 2 : ℝ), 1 / 2] : List ℝ), ∀ j : Fin 2,
      (∀ u ∈ polyCellSet H, u j.castSucc ≤ c) ∨ (∀ u ∈ polyCellSet H, c ≤ u j.castSucc)) ∧
    (∀ c ∈ ([-(3 / 4 : ℝ), -(5 / 8), -(1 / 2), 1 / 2, 5 / 8, 3 / 4] : List ℝ),
      (∀ u ∈ polyCellSet H, u 2 ≤ c) ∨ (∀ u ∈ polyCellSet H, c ≤ u 2)) ∧
    (∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∀ u ∈ polyCellSet H, 1 / 2 ≤ σ * u 2) →
      ∃ B_H : R3 →ᵃ[ℝ] R3, Set.EqOn (mheCapUnfold σ) B_H (polyCellSet H)) ∧
    ∃ (t_H : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
      (M_H M_H_inv : R3 →ᵃ[ℝ] R3),
      t_H ∈ M₂_ext.tets ∧
      (∀ x : R3, M_H_inv (M_H x) = x) ∧
      (∀ y : R3, M_H (M_H_inv y) = y) ∧
      M_H '' polyCellSet H ⊆ stdTetSet3 ∧
      (∀ u ∈ polyCellSet H, E_Δ u = zhStdTetEmbed M₂_ext.n t_H (M_H u)))


def IsMHEExcisedOuterData (W₁₁ M₂_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_mer : Set (Fin M₂_ext.n → ℝ))
    (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
    (r_mid α_gap : ℝ)
    (K_keep : ZHCombMan3)
    (ι_keep : (Fin K_keep.n → ℝ) →ₗ[ℝ] (Fin M₂_ext.n → ℝ))
    (V_mid : Finset (Fin K_keep.n))
    (topTris : Fin 4 → List (Fin K_keep.n × Fin K_keep.n × Fin K_keep.n))
    (L_keep : Fin K_keep.n → ((Fin K_keep.n → ℝ) →ₗ[ℝ] R3))
    (f_neg_keep f_pos_keep : Finset (Fin K_keep.n))
    (U_neg₀ U_neg₁ U_neg₂ U_pos₀ U_pos₁ U_pos₂ : R3)
    (A_fn_keep A_fp_keep : R3 →ᵃ[ℝ] (Fin K_keep.n → ℝ)) : Prop :=
  let O_band3 : Set (Fin M₂_ext.n → ℝ) :=
    E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}
  let R_exc : Set (Fin M₂_ext.n → ℝ) := M₂_ext.carrier \ O_band3
  let S_out_target : Set (Fin M₂_ext.n → ℝ) :=
    (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2})) ∪
      (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})
  let pos_keep : Fin K_keep.n → R3 :=
    fun v => mheTetReadout t₀ (ι₂_ext (ι_keep (Pi.single v 1)))
  K_keep.tets ≠ [] ∧
  (K_keep.tets.map zhTetFinset).Nodup ∧
  (∀ q ∈ K_keep.tets, (zhTetFinset q).card = 4) ∧
  (∀ v : Fin K_keep.n, ∃ q ∈ K_keep.tets, v ∈ zhTetFinset q) ∧
  (∀ q₁ ∈ K_keep.tets, ∀ q₂ ∈ K_keep.tets, q₁ ≠ q₂ → ∀ a b c : Fin K_keep.n,
    ¬ (zhTetHasOrientedFace q₁ a b c = true ∧ zhTetHasOrientedFace q₂ a b c = true)) ∧
  Set.InjOn ι_keep K_keep.carrier ∧
  ι_keep '' K_keep.carrier ⊆ R_exc ∧
  ι₂_ext '' (ι_keep '' K_keep.carrier) =
    (ι₂_ext '' R_exc) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid) ∧
  (∀ q ∈ K_keep.tets,
    ((ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q))) ∩
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid)).Nonempty →
    ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ⊆
      zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap ∧
    0 < det3Vec (pos_keep q.2.1 - pos_keep q.1)
          (pos_keep q.2.2.1 - pos_keep q.1) (pos_keep q.2.2.2 - pos_keep q.1)) ∧
  (∀ v : Fin K_keep.n,
    v ∈ V_mid ↔ ι₂_ext (ι_keep (Pi.single v 1)) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid) ∧
  (∀ w ∈ K_keep.carrier,
    ι₂_ext (ι_keep w) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid →
    ∀ v : Fin K_keep.n, 0 < w v → v ∈ V_mid) ∧
  Set.InjOn pos_keep (V_mid : Set (Fin K_keep.n)) ∧
  (∀ v ∈ V_mid,
    pos_keep v ∈ wtBdryHomTet r_mid ∧
    ι₂_ext (ι_keep (Pi.single v 1)) = zhStdTetEmbed W₁₁.n t₀ (pos_keep v)) ∧
  Set.InjOn (fun w : Fin K_keep.n → ℝ => ∑ u : Fin K_keep.n, w u • pos_keep u)
    (⋃ i : Fin 4, ⋃ τ ∈ topTris i, zhSimplexCarrier K_keep.n {τ.1, τ.2.1, τ.2.2}) ∧
  (∀ i : Fin 4,
    (∀ τ ∈ topTris i,
      ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)).card = 3 ∧
      ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)) ⊆ V_mid ∧
      ∃ q ∈ K_keep.tets, ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)) ⊆ zhTetFinset q) ∧
    (⋃ τ ∈ topTris i, convexHull ℝ {pos_keep τ.1, pos_keep τ.2.1, pos_keep τ.2.2}) =
      {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4}) ∧
  (∀ (i lo hi : Fin 4), lo ≠ i → hi ≠ i → lo < hi →
    let E_seg := segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi)
    let V_edge := @Finset.filter _ (fun v => pos_keep v ∈ E_seg) (Classical.decPred _) V_mid
    (∃ v_lo ∈ V_edge, pos_keep v_lo = wtHomTetVert r_mid lo) ∧
    (∃ v_hi ∈ V_edge, pos_keep v_hi = wtHomTetVert r_mid hi) ∧
    (∀ a ∈ V_edge, ∀ b ∈ V_edge,
      mheTetFaceCoord hi (pos_keep a) < mheTetFaceCoord hi (pos_keep b) →
      (∀ c ∈ V_edge,
        ¬ (mheTetFaceCoord hi (pos_keep a) < mheTetFaceCoord hi (pos_keep c) ∧
           mheTetFaceCoord hi (pos_keep c) < mheTetFaceCoord hi (pos_keep b))) →
      ∃ τ ∈ topTris i, ({a, b} : Finset (Fin K_keep.n)) ⊆ {τ.1, τ.2.1, τ.2.2})) ∧
  (∀ w ∈ K_keep.carrier, ι_keep w ∈ S_out_target →
    ∀ v : Fin K_keep.n, 0 < w v → ι_keep (Pi.single v 1) ∈ S_out_target) ∧
  (∀ v : Fin K_keep.n, v ∉ V_mid →
    L_keep v (Pi.single v 1) = 0 ∧
    Set.InjOn (L_keep v) (K_keep.closedStar v) ∧
    (ι_keep (Pi.single v 1) ∉ S_out_target →
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_keep v '' K_keep.closedStar v) ∧
    (ι_keep (Pi.single v 1) ∈ S_out_target →
      (∀ w ∈ K_keep.closedStar v,
        0 ≤ (L_keep v w) 2 ∧ ((L_keep v w) 2 = 0 ↔ ι_keep w ∈ S_out_target)) ∧
      ∃ r : ℝ, 0 < r ∧ {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_keep v '' K_keep.closedStar v)) ∧
  f_neg_keep.card = 3 ∧
  (∃ q ∈ K_keep.tets, f_neg_keep ⊆ zhTetFinset q) ∧
  (∀ k : Fin 3, let U := ![U_neg₀, U_neg₁, U_neg₂] k; |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = -(1 / 2 : ℝ)) ∧
  det2D (U_neg₁ 0 - U_neg₀ 0, U_neg₁ 1 - U_neg₀ 1)
    (U_neg₂ 0 - U_neg₀ 0, U_neg₂ 1 - U_neg₀ 1) ≠ 0 ∧
  ι_keep '' zhSimplexCarrier K_keep.n f_neg_keep =
    E_Δ '' convexHull ℝ {U_neg₀, U_neg₁, U_neg₂} ∧
  (∀ u ∈ convexHull ℝ {U_neg₀, U_neg₁, U_neg₂},
    A_fn_keep u ∈ zhSimplexCarrier K_keep.n f_neg_keep ∧ ι_keep (A_fn_keep u) = E_Δ u) ∧
  f_pos_keep.card = 3 ∧
  (∃ q ∈ K_keep.tets, f_pos_keep ⊆ zhTetFinset q) ∧
  (∀ k : Fin 3, let U := ![U_pos₀, U_pos₁, U_pos₂] k; |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = (1 / 2 : ℝ)) ∧
  det2D (U_pos₁ 0 - U_pos₀ 0, U_pos₁ 1 - U_pos₀ 1)
    (U_pos₂ 0 - U_pos₀ 0, U_pos₂ 1 - U_pos₀ 1) ≠ 0 ∧
  ι_keep '' zhSimplexCarrier K_keep.n f_pos_keep =
    E_Δ '' convexHull ℝ {U_pos₀, U_pos₁, U_pos₂} ∧
  (∀ u ∈ convexHull ℝ {U_pos₀, U_pos₁, U_pos₂},
    A_fp_keep u ∈ zhSimplexCarrier K_keep.n f_pos_keep ∧ ι_keep (A_fp_keep u) = E_Δ u)

def Cut2SHCoOrientAndBdrySpec (K : ZHCombMan3)
    (T_K_m _T_K_p : Set (Fin K.n → ℝ))
    (X₀ : Finset (Fin K.n))
    (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
    (c₁ : ℝ)
    (cyc_m cyc_p : List (Fin K.n))
    (oriTris : List (Fin K.n × Fin K.n × Fin K.n))
    (δ_y₂ : Fin K.n → Fin K.n → ℝ) : Prop :=
  let trisX := fc1SurfTris K X₀
  let B_m := surf2BdryCarrier K.n trisX ∩ T_K_m
  let E_m := (surf2BdryEdges K.n trisX).filter (fun e => e ⊆ cyc_m.toFinset)
  let E_p := (surf2BdryEdges K.n trisX).filter (fun e => e ⊆ cyc_p.toFinset)
  ContinuousOn ψ_K K.carrier ∧
  ContinuousOn y₂_K K.carrier ∧
  surf2Carrier K.n trisX ⊆ K.carrier ∧
  (∀ w ∈ surf2Carrier K.n trisX, ψ_K w = QuotientAddGroup.mk c₁) ∧
  (∀ γ : ℝ → (Fin K.n → ℝ),
    ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
    γ 0 = γ 1 →
    Set.MapsTo γ (Set.Icc (0 : ℝ) 1) K.carrier →
    IsZHNullhomotopicLoopIn Set.univ (fun t => (ψ_K (γ t), y₂_K (γ t))) →
    IsZHNullhomotopicLoopIn K.carrier γ) ∧
  IsCompact B_m ∧
  B_m = {w : Fin K.n → ℝ | ∃ e ∈ E_m, w ∈ simplexCarrier K.n e} ∧
  Set.BijOn y₂_K B_m Set.univ ∧
  3 ≤ cyc_m.length ∧ cyc_m.Nodup ∧
  3 ≤ cyc_p.length ∧ cyc_p.Nodup ∧
  Disjoint cyc_m.toFinset cyc_p.toFinset ∧
  surf2BdryEdges K.n trisX = E_m ∪ E_p ∧
  (∀ v : Fin K.n, v ∈ cyc_m ↔ ∃ e ∈ E_m, v ∈ e) ∧
  (∀ v : Fin K.n, v ∈ cyc_p ↔ ∃ e ∈ E_p, v ∈ e) ∧
  (∀ k : Fin cyc_m.length,
    ({cyc_m[k.val]'k.isLt,
      cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin K.n)) ∈ E_m) ∧
  (∀ k : Fin cyc_p.length,
    ({cyc_p[k.val]'k.isLt,
      cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin K.n)) ∈ E_p) ∧
  E_m.card = cyc_m.length ∧
  E_p.card = cyc_p.length ∧
  trisX.Nodup ∧
  oriTris.map pbtcTriFinset = trisX ∧
  (∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris, τ₁ ≠ τ₂ → ∀ a b : Fin K.n,
    ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true)) ∧
  (∀ e ∈ surf2Edges K.n trisX, e ∉ surf2BdryEdges K.n trisX →
    ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ a b = true) ∧
  ((∀ k : Fin cyc_m.length,
      ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ (cyc_m[k.val]'k.isLt)
        (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
   (∀ k : Fin cyc_m.length,
      ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
        (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        (cyc_m[k.val]'k.isLt) = true)) ∧
  ((∀ k : Fin cyc_p.length,
      ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ (cyc_p[k.val]'k.isLt)
        (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
   (∀ k : Fin cyc_p.length,
      ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
        (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        (cyc_p[k.val]'k.isLt) = true)) ∧
  (∀ u v : Fin K.n, δ_y₂ v u = - δ_y₂ u v) ∧
  (∀ τ ∈ oriTris, δ_y₂ τ.1 τ.2.1 + δ_y₂ τ.2.1 τ.2.2 + δ_y₂ τ.2.2 τ.1 = 0) ∧
  (∀ e ∈ surf2Edges K.n trisX, ∀ u ∈ e, ∀ v ∈ e, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    y₂_K ((1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ)) =
      y₂_K (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (s * δ_y₂ u v)) ∧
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
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
  (∀ C ∈ fc1SurfComps K X₀,
    let trisC := trisX.filter (fun f => decide (f ⊆ C))
    C.Nonempty ∧
    C ⊆ X₀ ∧
    trisC ≠ [] ∧
    surf2Verts K.n trisC = C ∧
    IsSimpleGraphConn C trisC ∧
    (∀ f ∈ trisX, (f ∩ C).Nonempty → f ⊆ C) ∧
    (surf2BdryEdges K.n trisC = ∅ ∨
     (surf2BdryEdges K.n trisC = E_m ∪ E_p ∧ cyc_m.toFinset ⊆ C ∧ cyc_p.toFinset ⊆ C)))

abbrev fc1spgrPermMan (K : ZHCombMan3) (π : Equiv.Perm (Fin K.n)) : ZHCombMan3 where
  n := K.n
  tets := K.tets.map (zhRefMapTet4 π)


def fc1spgrPullLin {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w v := w (π v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def fc1spgrPushLin {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun z u := z (π.symm u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def FC1SPGRSurfPermSpec : Prop :=
  (∀ (N : ℕ) (π : Equiv.Perm (Fin N)),
    let pull_π := fc1spgrPullLin π
    let push_π := fc1spgrPushLin π
    Continuous pull_π ∧ Continuous push_π ∧
    (∀ z : Fin N → ℝ, pull_π (push_π z) = z) ∧
    (∀ w : Fin N → ℝ, push_π (pull_π w) = w) ∧
    (∀ u : Fin N, pull_π (Pi.single u (1 : ℝ)) = Pi.single (π.symm u) (1 : ℝ)) ∧
    (∀ v : Fin N, push_π (Pi.single v (1 : ℝ)) = Pi.single (π v) (1 : ℝ)) ∧
    (∀ s : Finset (Fin N),
      simplexCarrier N (s.image π) = push_π '' simplexCarrier N s ∧
      zhSimplexCarrier N (s.image π) = push_π '' zhSimplexCarrier N s ∧
      pull_π '' zhSimplexCarrier N (s.image π) = zhSimplexCarrier N s) ∧
    (∀ (S : Set (Fin N → ℝ)) (γ : ℝ → (Fin N → ℝ)),
      IsZHNullhomotopicLoopIn (push_π '' S) (push_π ∘ γ) ↔ IsZHNullhomotopicLoopIn S γ) ∧
    (∀ (tris tris' : List (Finset (Fin N))),
      List.Perm tris' (tris.map (fun f => f.image π)) →
      surf2Verts N tris' = (surf2Verts N tris).image π ∧
      surf2Edges N tris' = (surf2Edges N tris).image (fun e => e.image π) ∧
      surf2BdryEdges N tris' = (surf2BdryEdges N tris).image (fun e => e.image π) ∧
      surf2Carrier N tris' = push_π '' surf2Carrier N tris ∧
      (∀ verts : Finset (Fin N),
        IsSimpleGraphConn (verts.image π) tris' ↔ IsSimpleGraphConn verts tris) ∧
      (IsClosedCombSurf2 N tris → IsClosedCombSurf2 N tris') ∧
      (IsCombDisk2 N tris → IsCombDisk2 N tris') ∧
      (IsFC1SContractiblePatch N tris → IsFC1SContractiblePatch N tris'))) ∧
  (∀ (K : ZHCombMan3) (π : Equiv.Perm (Fin K.n)) (X : Finset (Fin K.n)),
    let K'' := fc1spgrPermMan K π
    (∀ f'' : Finset (Fin K.n),
      f'' ∈ fc1SurfTris K'' (X.image π) ↔ f''.image π.symm ∈ fc1SurfTris K X) ∧
    List.Perm (fc1SurfTris K'' (X.image π)) ((fc1SurfTris K X).map (fun f => f.image π)) ∧
    fc1SurfComps K'' (X.image π) = (fc1SurfComps K X).image (fun C => C.image π))

def IsOMFGMan3Core (K : ZHCombMan3) : Prop :=
  K.tets ≠ [] ∧
  (K.tets.map zhTetFinset).Nodup ∧
  (∀ t ∈ K.tets, (zhTetFinset t).card = 4) ∧
  (∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ zhTetFinset t) ∧
  (∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, t₁ ≠ t₂ → ∀ a b c : Fin K.n,
    ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true))


def IsOMFGLinearStarSys (K : ZHCombMan3)
    (isBdryV : Fin K.n → Prop)
    (B_set : Set (Fin K.n → ℝ))
    (L_star : Fin K.n → ((Fin K.n → ℝ) →ₗ[ℝ] R3)) : Prop :=
  B_set ⊆ K.carrier ∧
  (∀ w ∈ B_set, ∀ i : Fin K.n, 0 < w i → isBdryV i) ∧
  (∀ v : Fin K.n,
    L_star v (Pi.single v 1) = 0 ∧
    Set.InjOn (L_star v) (K.closedStar v) ∧
    (¬ isBdryV v →
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_star v '' K.closedStar v) ∧
    (isBdryV v →
      (∀ w ∈ K.closedStar v, 0 ≤ (L_star v w) 2 ∧ ((L_star v w) 2 = 0 ↔ w ∈ B_set)) ∧
      ∃ r : ℝ, 0 < r ∧
        {x : R3 | x ∈ Metric.ball (0 : R3) r ∧ 0 ≤ x 2} ⊆ L_star v '' K.closedStar v))


def omfgHomFace (α : ℝ) (i : Fin 4) : Set R3 :=
  {u : R3 | (∀ m : Fin 4, (1 - α) / 4 ≤ fc1sbStdBary u m) ∧ fc1sbStdBary u i = (1 - α) / 4}


def IsOMFGRmidSeamSpec (r_mid : ℝ) (N_out : ℕ)
    (V_mid : Finset (Fin N_out))
    (pos_V : Fin N_out → R3)
    (topTris : Fin 4 → List (Fin N_out × Fin N_out × Fin N_out))
    (ridgeChain : Fin 4 → Fin 4 → List (Fin N_out)) : Prop :=
  Set.InjOn pos_V (V_mid : Set (Fin N_out)) ∧
  (∀ v ∈ V_mid, pos_V v ∈ wtBdryHomTet r_mid) ∧
  (∀ k : Fin 4, ∃ v ∈ V_mid, pos_V v = wtHomTetVert r_mid k) ∧
  (∀ i : Fin 4,
    topTris i ≠ [] ∧
    ((topTris i).map pbtcTriFinset).Nodup ∧
    (∀ τ ∈ topTris i,
      (pbtcTriFinset τ).card = 3 ∧
      pbtcTriFinset τ ⊆ V_mid ∧
      ∀ v ∈ pbtcTriFinset τ, pos_V v ∈ omfgHomFace r_mid i) ∧
    (⋃ τ ∈ topTris i,
      Fintype.linearCombination ℝ pos_V '' zhSimplexCarrier N_out (pbtcTriFinset τ)) =
      omfgHomFace r_mid i) ∧
  Set.InjOn (Fintype.linearCombination ℝ pos_V)
    {w : Fin N_out → ℝ | ∃ i : Fin 4, ∃ τ ∈ topTris i,
      w ∈ zhSimplexCarrier N_out (pbtcTriFinset τ)} ∧
  (∀ lo hi : Fin 4, lo < hi →
    let ch := ridgeChain lo hi
    2 ≤ ch.length ∧
    ch.Nodup ∧
    (∀ v : Fin N_out,
      v ∈ ch ↔ (v ∈ V_mid ∧ pos_V v ∈ segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi))) ∧
    (∀ h0 : 0 < ch.length, pos_V (ch[0]'h0) = wtHomTetVert r_mid lo) ∧
    (∀ hL : ch.length - 1 < ch.length, pos_V (ch[ch.length - 1]'hL) = wtHomTetVert r_mid hi) ∧
    (∀ (s : ℕ) (hs : s + 1 < ch.length),
      fc1sbStdBary (pos_V (ch[s]'(Nat.lt_of_succ_lt hs))) hi <
        fc1sbStdBary (pos_V (ch[s + 1]'hs)) hi) ∧
    (∀ i : Fin 4, i ≠ lo → i ≠ hi → ∀ (s : ℕ) (hs : s + 1 < ch.length),
      ∃ τ ∈ topTris i,
        ({ch[s]'(Nat.lt_of_succ_lt hs), ch[s + 1]'hs} : Finset (Fin N_out)) ⊆ pbtcTriFinset τ))


def omfgCentVert (N_out : ℕ) (i : Fin 4) : Fin (N_out + 12) :=
  ⟨N_out + i.val, by omega⟩


def omfgVr3Vert (N_out : ℕ) (j : Fin 4) : Fin (N_out + 12) :=
  ⟨N_out + 4 + j.val, by omega⟩


def omfgVr2Vert (N_out : ℕ) (j : Fin 4) : Fin (N_out + 12) :=
  ⟨N_out + 8 + j.val, by omega⟩


noncomputable def omfgFrustCent (r₃ r_mid : ℝ) (i : Fin 4) : R3 :=
  stpUnlam (fun m : Fin 4 =>
    if m = i then (2 - r₃ - r_mid) / 8 else (6 + r₃ + r_mid) / 24)


noncomputable def omfgGraftPos {N_out : ℕ} (r₂ r₃ r_mid : ℝ) (pos_V : Fin N_out → R3)
    (v : Fin (N_out + 12)) : R3 :=
  if h0 : v.val < N_out then
    pos_V ⟨v.val, h0⟩
  else if h4 : v.val < N_out + 4 then
    omfgFrustCent r₃ r_mid ⟨v.val - N_out, by omega⟩
  else if h8 : v.val < N_out + 8 then
    wtHomTetVert r₃ ⟨v.val - (N_out + 4), by omega⟩
  else
    wtHomTetVert r₂ ⟨v.val - (N_out + 8), by omega⟩


def omfgShellPatTet {n : ℕ} (v_r2 v_r3 : Fin 4 → Fin n)
    (pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) :
    Fin n × Fin n × Fin n × Fin n :=
  let u0 := if pat.2.2.2.2.1 then v_r2 pat.1 else v_r3 pat.1
  let u1 := if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_r3 pat.2.1
  let u2 := if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_r3 pat.2.2.1
  let u3 := if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_r3 pat.2.2.2.1
  (u0, u1, u2, u3)

noncomputable def cut2ad1RimSign (c : ℝ) : ℝ :=
  if 3 / 8 ≤ c then 1 else if c ≤ -(3 / 8 : ℝ) then -1 else 0


noncomputable def cut2ad1UnfoldLin (q₀ : R3) : R3 →ₗ[ℝ] (ℝ × ℝ) where
  toFun u :=
    let ε_z : ℝ := if q₀ 2 = -(3 / 4 : ℝ) then 1 else -1
    let s₀ : ℝ := cut2ad1RimSign (q₀ 0)
    let s₁ : ℝ := cut2ad1RimSign (q₀ 1)
    (u 0 - ε_z * s₀ * u 2, u 1 - ε_z * s₁ * u 2)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> dsimp <;> ring


noncomputable def cut2ad1UnfoldAff (q₀ : R3) : R3 →ᵃ[ℝ] (ℝ × ℝ) :=
  (cut2ad1UnfoldLin q₀).toAffineMap +
    AffineMap.const ℝ R3 (-(cut2ad1UnfoldLin q₀ q₀))


def Cut2AD1FlatHalfLinkEngine : Prop :=
  ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N) (b_quad : Bool)
    (Ψ : (Fin N → ℝ) → ℝ × ℝ) (r : ℝ),
    let starSet : Set (Fin N → ℝ) :=
      {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f}
    let coneSet : Set (ℝ × ℝ) :=
      if b_quad then {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} else {p : ℝ × ℝ | 0 ≤ p.2}
    let coneBdry : Set (ℝ × ℝ) :=
      if b_quad then {p : ℝ × ℝ | (p.1 = 0 ∧ 0 ≤ p.2) ∨ (p.2 = 0 ∧ 0 ≤ p.1)}
      else {p : ℝ × ℝ | p.2 = 0}
    tris.Nodup →
    (∀ f ∈ tris, f.card = 3) →
    v ∈ surf2Verts N tris →
    0 < r →
    Ψ (Pi.single v 1) = (0, 0) →
    Set.InjOn Ψ starSet →
    Set.MapsTo Ψ starSet coneSet →
    (∀ f ∈ tris, v ∈ f → ∃ A : (Fin N → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ A (zhSimplexCarrier N f)) →
    {p : ℝ × ℝ | p ∈ coneSet ∧ |p.1| < r ∧ |p.2| < r} ⊆ Ψ '' starSet →
    let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
    (∀ u ∈ lkVerts,
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    (∀ u ∈ lkVerts,
      ((lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ↔
        Ψ (Pi.single u 1) ∈ coneBdry))


def Cut2AD1ScaleAndCellSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (r₃ c₁ : ℝ)
    (K₁ : ZHCombMan3)
    (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀₁ : Finset (Fin K₁.n))
    (σ_attach α_mid : ℝ)
    (E_box₁ : R3 → (Fin K₁.n → ℝ))
    (u_box : R3 → ℝ)
    (cells_E₁ : List PolyCell3)
    (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (δ_surg : ℝ) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let coords1D : List ℝ :=
    [-1, -(31 / 32), -(15 / 16), -(7 / 8), -(3 / 4), 0, 3 / 4, 7 / 8, 15 / 16, 31 / 32, 1]
  let axisVecs : List R3 :=
    [BraidClosure.mkR3 1 0 0, BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]
  let slicePlanes : List (R3 × ℝ) :=
    axisVecs.flatMap (fun v => coords1D.map (fun c => (v, c))) ++
      [(BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 1 1 0, 0)]
  0 < δ_surg ∧
  (∀ H ∈ cells_E₁,
    let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
    (∀ q ∈ polyCellSet H, B_H (E_box₁ q) = q) ∧
    (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell₁ H)),
      B_H w ∈ polyCellSet H → E_box₁ (B_H w) = w) ∧
    (∀ p ∈ H ++ slicePlanes,
      ∃ α ∈ cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁,
        ∀ w : Fin K₁.n → ℝ, (∑ j : Fin K₁.n, w j = 1) →
          zhRefEvalLin α w = inner ℝ p.1 (B_H w) - p.2) ∧
    (∃ U_H : R3 →ᵃ[ℝ] ℝ, Set.EqOn u_box U_H (polyCellSet H))) ∧
  (∀ w ∈ K₁.carrier, w ∈ S_all ↔ ∀ j : Fin K₁.n, j ∉ X₀₁ → w j = 0) ∧
  (∀ w₀ ∈ A_open, ∃ r : ℝ, 0 < r ∧ ∀ w ∈ S_all, dist w w₀ < r → w ∈ A_open) ∧
  (∀ w₀ ∈ E_box₁ '' openCube3 (15 / 16),
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ K₁.carrier, dist w w₀ < r → w ∈ E_box₁ '' openCube3 (15 / 16)) ∧
  Disjoint (ι_K₁ '' (E_box₁ '' closedCube3 1))
    (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
  (∀ q ∈ closedCube3 1, ∀ w ∈ K₁.bdryCarrier, δ_surg ≤ dist (E_box₁ q) w) ∧
  (∀ w_act ∈ S_all ∪ (E_box₁ '' closedCube3 1),
    ∀ z_sh ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid,
      δ_surg ≤ dist (ι_K₁ w_act) z_sh) ∧
  (∀ q ∈ closedCube3 (15 / 16),
    ∀ w ∈ K₁.carrier \ (E_box₁ '' openCube3 (31 / 32)),
      δ_surg ≤ dist (E_box₁ q) w) ∧
  (∀ q ∈ closedCube3 1, 1 / 16 ≤ |u_box q - c₁| →
    ∀ w ∈ S_all, δ_surg ≤ dist (E_box₁ q) w) ∧
  (∀ q₁ ∈ closedCube3 1, ∀ q₂ ∈ closedCube3 1,
    dist (E_box₁ q₁) (E_box₁ q₂) < δ_surg →
    (∀ i : Fin 3, |q₁ i - q₂ i| < 1 / 16) ∧
    |cut2adUSurg c₁ σ_attach u_box q₁ - cut2adUSurg c₁ σ_attach u_box q₂| < 1 / 16)


open Classical in
def Cut2AD1ClosedFaceAndFullnessSpec (W₁₁ : ZHCombMan3)
    (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_box₁ : R3 → (Fin K₁.n → ℝ))
    (cells_E₁ : List PolyCell3)
    (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (δ_surg : ℝ)
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
  let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
  let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
  let tris_ref := fc1SurfTris K' X₀_ref
  let tris' := fc1SurfTris K' X₀'
  surf2Verts K'.n tris_ref = X₀_ref ∧
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
    (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n tris_ref) ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ tris_ref ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all)) ∧
  ι_ref '' surf2Carrier K'.n tris_ref = S_all ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ tris' ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos))) ∧
  (∀ e' ∈ surf2Edges K'.n tris',
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_neg ∨
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_pos) ∧
  (∀ f' ∈ tris_ref,
    ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0} ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0}) ∧
  surf2Verts K'.n tris' = X₀' ∧
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀')) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
    (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n tris') ∧
  ι_ref '' surf2Carrier K'.n tris' = (S_all \ A_open) ∪ D_neg ∪ D_pos ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty →
    ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg ∧
      dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_surg) ∧
  (∀ t' ∈ K'.tets,
    (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
      (E_box₁ '' closedCube3 (15 / 16))).Nonempty →
    (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
    ∃ H ∈ cells_E₁,
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        B_H (ι_ref z) ∈ polyCellSet H ∧ E_box₁ (B_H (ι_ref z)) = ι_ref z) ∧
      ((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
       (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 3 / 4 ≤ |B_H (ι_ref z) 2|))) ∧
  (∀ t' ∈ K'.tets,
    (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ E_box₁ '' closedCube3 (15 / 16) ∧
      ∃ H ∈ cells_E₁,
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          B_H (ι_ref z) ∈ polyCellSet H ∩ closedCube3 (15 / 16) ∧
          E_box₁ (B_H (ι_ref z)) = ι_ref z) ∧
        (((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
            3 / 4 ≤ max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|)) ∧
          ((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
           (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 3 / 4 ≤ |B_H (ι_ref z) 2|))) ∨
         (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
            max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) ≤ 3 / 4 ∧ |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
         (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
            max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) ≤ 3 / 4 ∧ 3 / 4 ≤ |B_H (ι_ref z) 2|))) ∨
    (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
      K₁.carrier \ (E_box₁ '' openCube3 (15 / 16)) ∧
      ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z ∈ E_box₁ '' closedCube3 (15 / 16) →
        ∃ s' ⊆ zhTetFinset t', z ∈ zhSimplexCarrier K'.n s' ∧
          ∃ H ∈ cells_E₁,
            let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
            ∀ w ∈ zhSimplexCarrier K'.n s',
              B_H (ι_ref w) ∈ polyCellSet H ∧
              cubeNorm3 (B_H (ι_ref w)) = 15 / 16 ∧
              E_box₁ (B_H (ι_ref w)) = ι_ref w)) ∧
  (∀ f' ∈ tris',
    ¬ K'.isBdryFace f' ∧
    (((ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨ ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos) ∧
      ∃ (t'_core t'_ext : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t'_core ∈ K'.tets ∧ f' ⊆ zhTetFinset t'_core ∧
        t'_ext ∈ K'.tets ∧ f' ⊆ zhTetFinset t'_ext ∧
        (∀ v' ∈ zhTetFinset t'_core \ f',
          ∃ q ∈ closedCube3 (15 / 16), E_box₁ q = ι_ref (Pi.single v' 1) ∧
            max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ |q 2| < 3 / 4) ∧
        (∀ v' ∈ zhTetFinset t'_ext \ f',
          ∃ q ∈ closedCube3 (15 / 16), E_box₁ q = ι_ref (Pi.single v' 1) ∧
            max (|q 0|) (|q 1|) < 3 / 4 ∧ 3 / 4 < |q 2|)) ∨
     (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∧
      ∃ f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old ∧
        ∀ t_old ∈ K₁.tets, f_old ⊆ zhTetFinset t_old →
          ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' ∧
            ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
              zhSimplexCarrier K₁.n (zhTetFinset t_old) ∧
            ∀ v' ∈ zhTetFinset t' \ f', v' ∉ X₀' ∧ ι_ref (Pi.single v' 1) ∉ S_all)))


open Classical in
def Cut2AD1LinksAndBdrySpec (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_box₁ : R3 → (Fin K₁.n → ℝ))
    (K' : ZHCombMan3) (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
  let tris_ref := fc1SurfTris K' X₀_ref
  let tris' := fc1SurfTris K' X₀'
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
    ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
      e ∈ surf2BdryEdges K'.n tris_ref)) ∧
  (∀ e ∈ surf2Edges K'.n tris_ref,
    (tris_ref.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (tris_ref.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (∀ v ∈ X₀',
    (∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ v ∈ f_b) ↔
      ∃ e ∈ surf2BdryEdges K'.n tris', v ∈ e) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
    ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
      e ∈ surf2BdryEdges K'.n tris')) ∧
  (∀ w ∈ surf2BdryCarrier K'.n tris', w ∈ T_K'_m ∪ T_K'_p) ∧
  ((∀ e ∈ surf2Edges K'.n tris',
    (tris'.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (tris'.filter (fun f => decide (e ⊆ f))).length = 2) ∧
   (∀ v ∈ X₀',
    let lkEdges := (tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((∃ e ∈ surf2BdryEdges K'.n tris', v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((¬ ∃ e ∈ surf2BdryEdges K'.n tris', v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)))

open Classical in
noncomputable def cut2shWeightedBary (n : ℕ) (X_opp : Finset (Fin n)) (ε_col : ℝ)
    (s : Finset (Fin n)) : Fin n → ℝ :=
  let s_in := s ∩ X_opp
  let s_out := s \ X_opp
  if s_out = ∅ then simpBarycenter n s_in
  else if s_in = ∅ then simpBarycenter n s_out
  else (1 - ε_col) • simpBarycenter n s_in + ε_col • simpBarycenter n s_out


open Classical in
noncomputable def cut2shLidFlagFinset (M : ZHCombMan3) (X_opp : Finset (Fin M.n))
    (u : Fin M.n) :
    Finset (Finset (Fin M.n) × Finset (Fin M.n) × Finset (Fin M.n)) :=
  let S := fc1cSdFinset M
  (S ×ˢ (S ×ˢ S)).filter (fun fl =>
    fl.1.card = 2 ∧ u ∈ fl.1 ∧ ¬ (fl.1 ⊆ X_opp) ∧
    fl.1 ⊂ fl.2.1 ∧ fl.2.1 ⊂ fl.2.2 ∧ (∃ t' ∈ M.tets, fl.2.2 = zhTetFinset t'))


open Classical in
noncomputable def cut2shLidTris (M : ZHCombMan3) (X_opp : Finset (Fin M.n))
    (u : Fin M.n) : List (Finset (Fin (fc1cSdCard M))) :=
  (cut2shLidFlagFinset M X_opp u).attach.toList.map (fun ⟨fl, hfl⟩ =>
    let hmem := (Finset.mem_filter.mp hfl).1
    let hs1 : fl.1 ∈ fc1cSdFinset M := (Finset.mem_product.mp hmem).1
    let hs23 := (Finset.mem_product.mp hmem).2
    let hs2 : fl.2.1 ∈ fc1cSdFinset M := (Finset.mem_product.mp hs23).1
    let hs3 : fl.2.2 ∈ fc1cSdFinset M := (Finset.mem_product.mp hs23).2
    {fc1cSdEquiv M ⟨fl.1, hs1⟩, fc1cSdEquiv M ⟨fl.2.1, hs2⟩, fc1cSdEquiv M ⟨fl.2.2, hs3⟩})


open Classical in
def Cut2SHIntOppLidAndRimSpec (K_sd : ZHCombMan3)
    (X₀_sd : Finset (Fin K_sd.n))
    (σ_sd : Fin K_sd.n → ℤ)
    (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
    (C_sd : Finset (Fin K_sd.n))
    (ε_star : ℤ)
    (rimHalfOf : Finset (Fin (K_sd.n + X₀_sd.card)) →
      Finset (Fin (K_sd.n + X₀_sd.card)) → List (Finset (Fin (K_sd.n + X₀_sd.card))))
    (cycLidOf : Fin (K_sd.n + X₀_sd.card) →
      List (Fin (fc1cSdCard (fc1s1BuildSplitMan K_sd X₀_sd σ_sd)))) : Prop :=
  let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let emb_side := if ε_star = 1 then emb_pos else emb_neg
  let emb_opp := if ε_star = 1 then emb_neg else emb_pos
  let X_opp := X₀_sd.image emb_opp
  let X_side := X₀_sd.image emb_side
  let C_opp := C_sd.image emb_opp
  let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
    (fun f => f.image emb_opp)
  let S_C_opp := surf2Carrier M_split.n tris_C_opp
  let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
  C_sd ⊆ X₀_sd ∧
  Function.Injective emb_opp ∧
  Disjoint X_opp X_side ∧
  tris_C_opp.Nodup ∧
  (M_split.tets.map zhTetFinset).Nodup ∧
  (∀ t' ∈ M_split.tets,
    (zhTetFinset t').card = 4 ∧
    ¬ (zhTetFinset t' ⊆ X_opp) ∧
    ((zhTetFinset t' ∩ X_opp).Nonempty → Disjoint (zhTetFinset t') X_side)) ∧
  (∀ f' ∈ tris_C_opp, f'.card = 3 ∧ f' ⊆ C_opp ∧
    ∃! t₀ : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n,
      t₀ ∈ M_split.tets ∧ f' ⊆ zhTetFinset t₀) ∧
  (∀ z_top ∈ S_C_opp, (∑ v ∈ V_bdry_split, z_top v) < 1 / 4 →
    ∃ u ∈ V_act, ∀ v ∈ C_opp, z_top v ≤ z_top u) ∧
  (∀ u ∈ V_act, ∀ z_top ∈ S_C_opp, (∀ v ∈ C_opp, z_top v ≤ z_top u) →
    ∃ u₁ u₂ : Fin M_split.n,
      u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
      ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp ∧
      z_top ∈ simplexCarrier M_split.n {u, u₁, u₂} ∧
      z_top u₂ ≤ z_top u₁ ∧ z_top u₁ ≤ z_top u) ∧
  (∀ u ∈ V_act,
    IsCombDisk2 (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) ∧
    IsBdryCycleWalk2 (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) (cycLidOf u)) ∧
  (∀ u ∈ V_act, ∀ s₁ s₂ s₃ : Finset (Fin M_split.n),
    (s₁, s₂, s₃) ∈ cut2shLidFlagFinset M_split X_opp u →
      s₁ ∩ X_opp = {u} ∧
      ((2 ≤ (s₂ ∩ X_opp).card) →
        ∃ (hs2 : s₂ ∈ fc1cSdFinset M_split) (hs3 : s₃ ∈ fc1cSdFinset M_split),
          ({fc1cSdEquiv M_split ⟨s₂, hs2⟩, fc1cSdEquiv M_split ⟨s₃, hs3⟩} :
            Finset (Fin (fc1cSdCard M_split))) ∈
              surf2BdryEdges (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u)) ∧
      ((2 ≤ (s₃ ∩ X_opp).card) →
        ∃ hs3 : s₃ ∈ fc1cSdFinset M_split,
          ∃ e_lid ∈ surf2BdryEdges (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u),
            fc1cSdEquiv M_split ⟨s₃, hs3⟩ ∈ e_lid)) ∧
  (∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_split.n,
    u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
    ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp →
    let e : Finset (Fin M_split.n) := {u, u₁}
    let f' : Finset (Fin M_split.n) := {u, u₁, u₂}
    let rh := rimHalfOf e f'
    let cyc := cycLidOf u
    2 ≤ rh.length ∧
    (∀ (hcyc_pos : 0 < cyc.length) (hs_mem : ∀ s ∈ rh, s ∈ fc1cSdFinset M_split),
      ∃ (k_start : ℕ) (b_fwd : Bool),
        k_start + (rh.length - 1) ≤ cyc.length ∧
        ∀ (r : ℕ) (hr : r < rh.length),
          let idx := if b_fwd then k_start + r else k_start + (rh.length - 1 - r)
          fc1cSdEquiv M_split ⟨rh[r]'hr, hs_mem (rh[r]'hr) (List.getElem_mem hr)⟩ =
            cyc[idx % cyc.length]'(Nat.mod_lt _ hcyc_pos)) ∧
    (∀ s ∈ rh, s ∈ fc1cSdFinset M_split ∧ e ⊆ s ∧ (s \ X_opp).Nonempty) ∧
    (∀ (r : ℕ) (hr : r + 1 < rh.length), (rh[r]'(Nat.lt_of_succ_lt hr)) ∩ X_opp = e) ∧
    (∀ hL : rh.length - 1 < rh.length,
      ∃ t₀ ∈ M_split.tets, f' ⊆ zhTetFinset t₀ ∧ rh[rh.length - 1]'hL = zhTetFinset t₀) ∧
    (∀ (k : ℕ) (hk : k + 1 < rh.length),
      ∃ t_k ∈ M_split.tets, ∃ w_k : Fin M_split.n,
        w_k ∉ X_opp ∧
        insert w_k e ⊂ zhTetFinset t_k ∧
        (({rh[k]'(Nat.lt_of_succ_lt hk), rh[k + 1]'hk} : Finset (Finset (Fin M_split.n))) =
          {insert w_k e, zhTetFinset t_k})) ∧
    (∀ u'₂ : Fin M_split.n, u'₂ ≠ u → u'₂ ≠ u₁ →
      ({u, u₁, u'₂} : Finset (Fin M_split.n)) ∈ tris_C_opp →
      ∀ (h0 : 0 < rh.length) (h0' : 0 < (rimHalfOf e {u, u₁, u'₂}).length),
        rh[0]'h0 = (rimHalfOf e {u, u₁, u'₂})[0]'h0')) ∧
  (∀ u ∈ V_act, ∀ e_lid ∈ surf2BdryEdges (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u),
    ∃ (u₁ u₂ : Fin M_split.n),
      u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
      ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp ∧
      let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
      ∃ (k : ℕ) (hk : k + 1 < rh.length)
        (hs0 : rh[k]'(Nat.lt_of_succ_lt hk) ∈ fc1cSdFinset M_split)
        (hs1 : rh[k + 1]'hk ∈ fc1cSdFinset M_split),
        e_lid = {fc1cSdEquiv M_split ⟨rh[k]'(Nat.lt_of_succ_lt hk), hs0⟩,
                 fc1cSdEquiv M_split ⟨rh[k + 1]'hk, hs1⟩})


open Classical in
def Cut2SHDualCupMapSpec (K_sd : ZHCombMan3)
    (X₀_sd : Finset (Fin K_sd.n))
    (σ_sd : Fin K_sd.n → ℤ)
    (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
    (C_sd : Finset (Fin K_sd.n))
    (ε_star : ℤ)
    (ε_col : ℝ)
    (B_cup : ((Fin (K_sd.n + X₀_sd.card) → ℝ) × ℝ) → (Fin (K_sd.n + X₀_sd.card) → ℝ)) : Prop :=
  let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let emb_side := if ε_star = 1 then emb_pos else emb_neg
  let emb_opp := if ε_star = 1 then emb_neg else emb_pos
  let C_opp := C_sd.image emb_opp
  let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
    (fun f => f.image emb_opp)
  let S_C_opp := surf2Carrier M_split.n tris_C_opp
  let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
  let D_dom := {z : Fin M_split.n → ℝ | z ∈ S_C_opp ∧ ∃ u ∈ V_act, ∀ v ∈ C_opp, z v ≤ z u}
  ({z ∈ S_C_opp | (∑ v ∈ V_bdry_split, z v) < 1 / 4} ⊆ D_dom) ∧
  ContinuousOn B_cup (D_dom ×ˢ Set.Icc (0 : ℝ) 1) ∧
  Set.InjOn B_cup (D_dom ×ˢ Set.Icc (0 : ℝ) 1) ∧
  (∀ z ∈ D_dom, B_cup (z, 0) = z) ∧
  (∀ z ∈ D_dom, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    B_cup (z, τ) ∈ M_split.carrier ∧
    (∑ a ∈ X₀_sd, B_cup (z, τ) (emb_opp a)) = 1 - ε_col * τ ∧
    (∑ a ∈ X₀_sd, B_cup (z, τ) (emb_side a)) = 0 ∧
    (∃ a ∈ C_sd, emb_opp a ∉ V_bdry_split ∧ 0 < B_cup (z, τ) (emb_opp a))) ∧
  (∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_split.n,
    u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
    ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp →
    ∃ cells_P : List PolyCell3,
      IsPolyCellPartition (pecsStdTriPrism3 0 1) cells_P ∧
      ∀ P ∈ cells_P,
        (∃ A_P : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ),
          ∀ x ∈ polyCellSet P,
            B_cup ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M_split.n → ℝ) +
                   x 0 • simpBarycenter M_split.n {u, u₁} +
                   x 1 • simpBarycenter M_split.n {u, u₁, u₂}, x 2) = A_P x) ∧
        (∃ t'_P ∈ M_split.tets,
          u ∈ zhTetFinset t'_P ∧
          (∀ x ∈ polyCellSet P,
            B_cup ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M_split.n → ℝ) +
                   x 0 • simpBarycenter M_split.n {u, u₁} +
                   x 1 • simpBarycenter M_split.n {u, u₁, u₂}, x 2) ∈
              zhSimplexCarrier M_split.n (zhTetFinset t'_P))))

def udebhcIsEdgeWalk (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (e : Finset (Fin K₁.n)) (b : Bool)
    (ts : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (vs : List (Fin K₁.n)) : Prop :=
  1 ≤ ts.length ∧
  vs.length = ts.length + 1 ∧
  ts.Nodup ∧
  (∀ h0 : 0 < vs.length, vs[0]'h0 ∈ DVerts) ∧
  (∀ (r : ℕ) (hr : r < ts.length) (hv0 : r < vs.length) (hv1 : r + 1 < vs.length),
    ts[r]'hr ∈ K₁.tets ∧
    sideOfTet (ts[r]'hr) = b ∧
    vs[r]'hv0 ∉ e ∧
    vs[r + 1]'hv1 ∉ e ∧
    vs[r]'hv0 ≠ vs[r + 1]'hv1 ∧
    tetFinset (ts[r]'hr) = e ∪ {vs[r]'hv0, vs[r + 1]'hv1}) ∧
  (∀ (r : ℕ) (hr : r + 1 < ts.length) (hv1 : r + 1 < vs.length),
    vs[r + 1]'hv1 ∉ DVerts ∧
    ¬ K₁.isBdryFace (e ∪ {vs[r + 1]'hv1}) ∧
    ts[r + 1]'hr ≠ ts[r]'(Nat.lt_of_succ_lt hr))


def udebhcMkAltChain (K₁ : CombMan3) (DVerts e : Finset (Fin K₁.n))
    (u_dflt : Fin K₁.n)
    (ts : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (vs : List (Fin K₁.n)) : List (Finset (Fin K₁.n)) :=
  let t_dflt := (u_dflt, u_dflt, u_dflt, u_dflt)
  let N_ch := if vs.getD ts.length u_dflt ∈ DVerts then 2 * ts.length - 1 else 2 * ts.length
  (List.range N_ch).map (fun m =>
    if m % 2 = 0 then
      tetFinset (ts.getD (m / 2) t_dflt)
    else
      e ∪ {vs.getD (m / 2 + 1) u_dflt})

open Classical in
noncomputable def c2aShellVerts (K₁ : ZHCombMan3)
    (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n) : Finset (Fin K₁.n) :=
  Finset.univ.image v_r2_1 ∪ Finset.univ.image v_r3_1


open Classical in
noncomputable def c2aFreeTets (K₁ : ZHCombMan3)
    (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n) :
    List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
  K₁.tets.filter (fun t => decide (Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1)))


noncomputable def c2aLipConst {n m : ℕ} (ι : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) : ℝ :=
  max 1 (1 + ∑ i : Fin n, ‖ι (Pi.single i 1)‖)


noncomputable def c2aGridM {n m : ℕ} (ι : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (δ_mesh : ℝ) : ℕ :=
  Nat.ceil ((6 * c2aLipConst ι) / δ_mesh) + 1


def c2aTetSlot {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (r : Fin 4) : Fin n :=
  match r.val with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | _ => t.2.2.2


noncomputable def c2aStdCorner (r : Fin 4) : R3 :=
  match r.val with
  | 0 => BraidClosure.mkR3 0 0 0
  | 1 => BraidClosure.mkR3 1 0 0
  | 2 => BraidClosure.mkR3 0 1 0
  | _ => BraidClosure.mkR3 0 0 1


noncomputable def c2aStdBary (u : R3) (r : Fin 4) : ℝ :=
  match r.val with
  | 0 => 1 - u 0 - u 1 - u 2
  | 1 => u 0
  | 2 => u 1
  | _ => u 2


noncomputable def c2aTetCoordProj {n : ℕ}
    (t : Fin n × Fin n × Fin n × Fin n) : (Fin n → ℝ) →ₗ[ℝ] R3 where
  toFun w := BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
  map_add' x y := by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]


open Classical in
noncomputable def c2aSSlots (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) : List (Fin 4) :=
  (List.finRange 4).filter (fun r => decide (c2aTetSlot t r ∈ c2aShellVerts K₁ v_r2_1 v_r3_1))


noncomputable def c2aInFreeFace (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) : Prop :=
  u ∈ stdTetSet3 ∧ ∀ r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t, c2aStdBary u r = 0


open Classical in
noncomputable def c2aCh2 (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  (arrRealizable planes_t 2).filter (fun τ₂ =>
    arrRank planes_t τ₂ = 2 ∧ c2aInFreeFace K₁ v_r2_1 v_r3_1 t (arrBary planes_t 2 τ₂))


open Classical in
noncomputable def c2aFlags3 (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  Finset.univ.filter (fun fl =>
    fl.1 ∈ arrRealizable planes_t 2 ∧
    fl.2.1 ∈ arrRealizable planes_t 2 ∧
    fl.2.2 ∈ c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t ∧
    arrRank planes_t fl.1 = 0 ∧
    arrRank planes_t fl.2.1 = 1 ∧
    arrSignLe fl.1 fl.2.1 ∧
    arrSignLe fl.2.1 fl.2.2)


open Classical in
noncomputable def c2aCh1 (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  (arrRealizable planes_t 2).filter (fun τ₁ =>
    arrRank planes_t τ₁ = 1 ∧ c2aInFreeFace K₁ v_r2_1 v_r3_1 t (arrBary planes_t 2 τ₁))


open Classical in
noncomputable def c2aFlags2 (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  Finset.univ.filter (fun fl =>
    fl.1 ∈ arrRealizable planes_t 2 ∧
    fl.2 ∈ c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t ∧
    arrRank planes_t fl.1 = 0 ∧
    arrSignLe fl.1 fl.2)


open Classical in
noncomputable def c2aCandPts (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) : List (Fin K₁.n → ℝ) :=
  (((List.finRange K₁.n).filter (fun v => decide (v ∉ c2aShellVerts K₁ v_r2_1 v_r3_1))).map
    (fun v => Pi.single v (1 : ℝ))) ++
  K₁.tets.flatMap (fun t =>
    let planes_t := zhRefTetPlanes M_grid ℒ t
    match c2aSSlots K₁ v_r2_1 v_r3_1 t with
    | [] =>
        let K_t := zhRefTetComb M_grid ℒ t
        (List.finRange K_t.n).map (fun u => zhStdTetEmbed K₁.n t (K_t.pos u))
    | [_] =>
        (c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t).toList.flatMap (fun fl =>
          [fl.1, fl.2.1, fl.2.2].map (fun τ =>
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ)))
    | [_, _] =>
        (c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t).toList.flatMap (fun fl =>
          [fl.1, fl.2].map (fun τ =>
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ)))
    | _ => [])


open Classical in
noncomputable def c2aActiveOmega (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) : Finset (ArrSign ℒ.length) :=
  ((c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ).map (zhRefGlobSign ℒ)).toFinset


noncomputable def c2aVertCard (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) : ℕ :=
  (c2aShellVerts K₁ v_r2_1 v_r3_1).card + (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card


open Classical in
noncomputable def c2aEmbShell (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (s : Fin K₁.n) (hs : s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1) :
    Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) :=
  Fin.castAdd (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card
    ((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin ⟨s, hs⟩)


open Classical in
noncomputable def c2aEmbOmega (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (ω : ArrSign ℒ.length) (hω : ω ∈ c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ) :
    Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) :=
  Fin.natAdd (c2aShellVerts K₁ v_r2_1 v_r3_1).card
    ((c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin ⟨ω, hω⟩)


open Classical in
noncomputable def c2aOmegaPt (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (idx : Fin (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card) : Fin K₁.n → ℝ :=
  let ω_sub := (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.symm idx
  have hex : ∃ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ, zhRefGlobSign ℒ w = ω_sub.1 :=
    List.mem_map.mp (List.mem_toFinset.mp ω_sub.2)
  Classical.choose hex


open Classical in
noncomputable def c2aVertPt (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) :
    Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) → (Fin K₁.n → ℝ) :=
  Fin.addCases
    (fun i => Pi.single (((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i).1) (1 : ℝ))
    (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ)

