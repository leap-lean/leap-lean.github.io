import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def Cut2SBWHalfSectorSpec : Prop :=
  ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
    (V_S : Finset (Fin M.n)) (u_hat v_hat y_prev y_next : Fin M.n) (b : Bool)
    (tChain : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (wChain : List (Fin M.n)),
    Cut2SBWHalfChainHyp M c₁ h_ext V_S u_hat v_hat y_prev y_next b tChain wChain →
    let m := wChain.length
    let rim := cut2epEdgeRimSimps u_hat v_hat tChain wChain
    let W_next := cut2sbEvalWallHalf M V_S u_hat v_hat y_next (rim.drop m)
    ContinuousOn (fun p : ℝ × ℝ => W_next p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ σ ∈ Set.Icc (0 : ℝ) 1,
      W_next σ 0 = (1 - σ) • simpBarycenter M.n {u_hat, v_hat} +
        σ • simpBarycenter M.n {u_hat, v_hat, y_next}) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ hm_idx : m < rim.length,
      W_next 0 s = (1 - s) • simpBarycenter M.n {u_hat, v_hat} +
        s • cut2epSplitBaryPt M V_S (rim[m]'hm_idx)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ h2m : 2 * m < rim.length,
      W_next 1 s = (1 - s) • simpBarycenter M.n {u_hat, v_hat, y_next} +
        s • cut2epSplitBaryPt M V_S (rim[2 * m]'h2m)) ∧
    (∀ hLen : rim.length = 2 * m + 1,
      (fun σ => W_next σ 1) '' Set.Icc (0 : ℝ) 1 =
        ⋃ j : Fin m,
          segment ℝ (cut2epSplitBaryPt M V_S (rim[m + j.val]'(by have := j.isLt; omega)))
                    (cut2epSplitBaryPt M V_S (rim[m + j.val + 1]'(by have := j.isLt; omega)))) ∧
    (∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let w := W_next σ s
      w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S u_hat b ∧
      (∑ z ∈ V_S, w z) = 1 - s / 2 ∧
      (∑ c : Fin m, w (wChain[c.val]'c.isLt)) = s / 2 ∧
      w u_hat = w v_hat ∧
      (∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → w z = 0) ∧
      cut2sbCupGamma V_S u_hat w = 1 ∧
      (3 * w y_next =
        letI := Classical.propDecidable
        if (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s then 0
        else if σ ≤ s then ((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2
        else σ - s / 2) ∧
      (w y_next = w u_hat ↔ σ = 1) ∧
      (((m : ℝ) - 1) * s ≤ (m : ℝ) * σ → ∀ htL : m < tChain.length,
        w ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'htL))) ∧
      (0 < s → (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s →
        4 * (∑ c : Fin m, (c.val : ℝ) * w (wChain[c.val]'c.isLt)) =
          s * ((m : ℝ) - 1) + (m : ℝ) * σ) ∧
      (0 < s → ∀ (j : Fin m) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
        ∀ hLen : rim.length = 2 * m + 1,
          W_next (s * (((j.val : ℝ) + β) / (m : ℝ))) s =
            (1 - s) • simpBarycenter M.n {u_hat, v_hat} +
            s • ((1 - β) • cut2epSplitBaryPt M V_S (rim[m + j.val]'(by have := j.isLt; omega)) +
                 β • cut2epSplitBaryPt M V_S (rim[m + j.val + 1]'(by have := j.isLt; omega)))))


def Cut2SBWFanRimSpec (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
    (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
    (usOf : Fin S.n → List (Fin S.n))
    (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n)) : Prop :=
  let V_S : Finset (Fin M.n) := Finset.univ.image ι_S
  ∀ (u : Fin S.n) (b : Bool) (k : Fin (usOf u).length),
    let d := (usOf u).length
    let v_prev := (usOf u)[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let v_cur := (usOf u)[k.val]'k.isLt
    let v_next := (usOf u)[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let tC := tChainOf u v_cur b
    let wC := wChainOf u v_cur b
    let m := wC.length
    let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC wC
    let rim_next := cut2epEdgeRimSimps (ι_S u) (ι_S v_next) (tChainOf u v_next b) (wChainOf u v_next b)
    (u ≠ v_cur ∧ u ≠ v_prev ∧ u ≠ v_next ∧
     v_cur ≠ v_prev ∧ v_cur ≠ v_next ∧ v_prev ≠ v_next) ∧
    IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v_cur b tC wC ∧
    Cut2SBWHalfChainHyp M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_prev) (ι_S v_next) b tC wC ∧
    Cut2SBWHalfChainHyp M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_next) (ι_S v_prev) b
      tC.reverse wC.reverse ∧
    (∀ (h2m : 2 * m < rim.length) (h0_next : 0 < rim_next.length),
      rim[2 * m]'h2m = rim_next[0]'h0_next) ∧
    (∀ t ∈ M.tets,
      ({ι_S u, ι_S v_cur, ι_S v_next} : Finset (Fin M.n)) ⊆ zhTetFinset t →
      (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
       else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) →
      ∀ htL : m < tC.length, t = tC[m]'htL)


def Cut2SBWBranchAndSeamSpec (S : PBTCCombSurf2) (M : ZHCombMan3) (c₁ : ℝ)
    (h_ext : Fin M.n → ℝ) (ι_S : Fin S.n → Fin M.n)
    (usOf : Fin S.n → List (Fin S.n))
    (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n)) : Prop :=
  let V_S : Finset (Fin M.n) := Finset.univ.image ι_S
  (∀ u : Fin S.n,
    let us := usOf u
    let d := us.length
    cut2sbDualBdry S u =
      ⋃ k : Fin d,
        (cut2sbwDualHalfSeg S u (us[k.val]'k.isLt)
            (us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∪
         cut2sbwDualHalfSeg S u (us[k.val]'k.isLt)
            (us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))) ∧
  (∀ (u : Fin S.n) (b : Bool) (k : Fin (usOf u).length) (s : ℝ),
    s ∈ Set.Icc (0 : ℝ) 1 →
    let d := (usOf u).length
    let v_prev := (usOf u)[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let v_cur := (usOf u)[k.val]'k.isLt
    let v_next := (usOf u)[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) (tChainOf u v_cur b) (wChainOf u v_cur b)
    let m_k := (wChainOf u v_cur b).length
    (∀ q ∈ cut2sbwDualHalfSeg S u v_cur v_prev,
      3 * q v_prev ∈ Set.Icc (0 : ℝ) 1 ∧
      q = (1 - 3 * q v_prev) • simpBarycenter S.n {u, v_cur} +
            (3 * q v_prev) • simpBarycenter S.n {u, v_cur, v_prev} ∧
      cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s =
        cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
          ((rim.take (m_k + 1)).reverse) (3 * q v_prev) s) ∧
    (∀ q ∈ cut2sbwDualHalfSeg S u v_cur v_next,
      3 * q v_next ∈ Set.Icc (0 : ℝ) 1 ∧
      q = (1 - 3 * q v_next) • simpBarycenter S.n {u, v_cur} +
            (3 * q v_next) • simpBarycenter S.n {u, v_cur, v_next} ∧
      cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s =
        cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_next)
          (rim.drop m_k) (3 * q v_next) s)) ∧
  (∀ u : Fin S.n, ∀ b : Bool,
    ContinuousOn
      (fun p : (Fin S.n → ℝ) × ℝ => cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b p.1 p.2)
      (cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ q ∈ cut2sbDualBdry S u,
      cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q 0 = pbtcPushLinear ι_S q) ∧
    (∀ q ∈ cut2sbDualBdry S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let w := cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s
      w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b ∧
      (∑ v ∈ V_S, w v) = 1 - s / 2 ∧
      cut2sbCupGamma V_S (ι_S u) w = 1 ∧
      (∀ u' : Fin S.n, w (ι_S u') = w (ι_S u) → q ∈ cut2sbDualStar S u'))) ∧
  (∀ u₁ u₂ : Fin S.n, u₁ ≠ u₂ → ∀ b : Bool,
    ∀ q ∈ cut2sbDualStar S u₁ ∩ cut2sbDualStar S u₂, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u₁ b q s =
        cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u₂ b q s)

def HasRelaxedTetSep {N : ℕ} (pos : Fin N → R3)
    (q₁ q₂ : Fin N × Fin N × Fin N × Fin N) : Prop :=
  ∃ (U_pos U_neg : Finset (Fin N)) (φ : R3 → ℝ),
    ((U_pos = tetFinset q₁ ∧ U_neg = tetFinset q₂) ∨
     (U_pos = tetFinset q₂ ∧ U_neg = tetFinset q₁)) ∧
    (∀ (x y : R3) (a b : ℝ), a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y) ∧
    (U_pos \ U_neg).Nonempty ∧
    (∀ v ∈ U_pos ∩ U_neg, φ (pos v) = 0) ∧
    (∀ v ∈ U_pos \ U_neg, 0 < φ (pos v)) ∧
    (∀ v ∈ U_neg, φ (pos v) ≤ 0)

noncomputable def cut2cMkColPt (τ : ℝ) (q : ℝ × ℝ) : R3 :=
  BraidClosure.mkR3 q.1 τ q.2


def cut2cProj02 (x : R3) : ℝ × ℝ := (x 0, x 2)


def cut2cBStd : Set R3 :=
  closedBox3 (BraidClosure.mkR3 (-1 / 8) 0 (-1 / 2)) (BraidClosure.mkR3 (1 / 8) 1 (1 / 2))


def cut2cBStdCol : Set R3 :=
  closedBox3 (BraidClosure.mkR3 (-1 / 8) (2 / 3) (-1 / 2)) (BraidClosure.mkR3 (1 / 8) 1 (1 / 2))


noncomputable def cut2cAffColPos : R3 →ᵃ[ℝ] R3 where
  toFun x := BraidClosure.mkR3 (x 0) ((4 - 8 * x 1) / 3) (x 2)
  linear := {
    toFun v := BraidClosure.mkR3 (v 0) (-(8 / 3 : ℝ) * v 1) (v 2)
    map_add' u v := by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    map_smul' r v := by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
  map_vadd' p v := by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring


noncomputable def cut2cAffColNeg : R3 →ᵃ[ℝ] R3 where
  toFun x := BraidClosure.mkR3 (x 0) ((4 + 8 * x 1) / 3) (x 2)
  linear := {
    toFun v := BraidClosure.mkR3 (v 0) ((8 / 3 : ℝ) * v 1) (v 2)
    map_add' u v := by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    map_smul' r v := by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
  map_vadd' p v := by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring


open Classical in
noncomputable def cut2cSigma1 (c₁ δ t : ℝ) : ℝ :=
  let k : ℤ := -Int.floor (t + 1 / 8)
  let t₀ : ℝ := t + (k : ℝ)
  if t₀ ≤ 1 / 8 then
    (c₁ - 1 / 2) + 4 * (1 - 2 * δ) * t₀ - (k : ℝ)
  else
    c₁ + (8 * δ / 3) * (t₀ - 1 / 2) - (k : ℝ)


noncomputable def cut2cCrossPt (n : ℕ) (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (u b : Fin n) : Fin n → ℝ :=
  let lam := δ / |h' b - c₁|
  (1 - lam) • Pi.single u (1 : ℝ) + lam • Pi.single b (1 : ℝ)


noncomputable def cut2cFlagPt (n : ℕ) (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (C'₂ : Finset (Fin n)) (s : Finset (Fin n)) : Fin n → ℝ :=
  let sA := s ∩ C'₂
  let sB := s \ C'₂
  if sB.card = 0 then simpBarycenter n s
  else
    ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ •
      ∑ u ∈ sA, ∑ b ∈ sB, cut2cCrossPt n h' c₁ δ u b


def cut2cSdFinset (K' : ZHCombMan3) : Finset (Finset (Fin K'.n)) :=
  (Finset.univ : Finset (Finset (Fin K'.n))).filter
    (fun s => s.Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t)


def cut2cSdCard (K' : ZHCombMan3) : ℕ :=
  (cut2cSdFinset K').card


noncomputable def cut2cSdEquiv (K' : ZHCombMan3) :
    ↥(cut2cSdFinset K') ≃ Fin (cut2cSdCard K') :=
  (cut2cSdFinset K').equivFin


noncomputable def cut2cSdWeightedIncl (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
    (C'₂ : Finset (Fin K'.n)) : (Fin (cut2cSdCard K') → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) where
  toFun w := ∑ j : Fin (cut2cSdCard K'),
    w j • cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm j).1
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def cut2cSidePred {n : ℕ} (h' : Fin n → ℝ) (c₁ : ℝ) (b : Bool) (w : Fin n) : Prop :=
  if b then c₁ < h' w else h' w < c₁


open Classical in
noncomputable def cut2cLidFlagFinset (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) :
    Finset (Finset (Fin K'.n) × Finset (Fin K'.n) × Finset (Fin K'.n)) :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let S := cut2cSdFinset K'
  (S ×ˢ (S ×ˢ S)).filter (fun fl =>
    fl.1.card = 2 ∧ vMap u ∈ fl.1 ∧ (∃ w ∈ fl.1 \ C'₂, cut2cSidePred h' c₁ b w) ∧
    fl.1 ⊂ fl.2.1 ∧ fl.2.1 ⊂ fl.2.2 ∧ (∃ t ∈ K'.tets, fl.2.2 = zhTetFinset t))


open Classical in
noncomputable def cut2cLidTris (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) :
    List (Finset (Fin (cut2cSdCard K'))) :=
  (cut2cLidFlagFinset K' h' c₁ vMap u b).attach.toList.map (fun ⟨fl, hfl⟩ =>
    let hmem := (Finset.mem_filter.mp hfl).1
    let hs1 : fl.1 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hmem).1
    let hs23 := (Finset.mem_product.mp hmem).2
    let hs2 : fl.2.1 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hs23).1
    let hs3 : fl.2.2 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hs23).2
    {cut2cSdEquiv K' ⟨fl.1, hs1⟩, cut2cSdEquiv K' ⟨fl.2.1, hs2⟩, cut2cSdEquiv K' ⟨fl.2.2, hs3⟩})


def cut2cLocalHalfCupSet (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) : Set (Fin K'.n → ℝ) :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  {z : Fin K'.n → ℝ | ∃ t ∈ K'.tets,
    vMap u ∈ zhTetFinset t ∧
    (∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) ∧
    z ∈ zhSimplexCarrier K'.n (zhTetFinset t) ∧
    |(∑ i : Fin K'.n, z i * h' i) - c₁| ≤ δ ∧
    ∀ u' : Fin N₂, z (vMap u') ≤ z (vMap u)}


def cut2cLocalLidSet (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) : Set (Fin K'.n → ℝ) :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let target : ℝ := if b then c₁ + δ else c₁ - δ
  {z : Fin K'.n → ℝ | ∃ t ∈ K'.tets,
    vMap u ∈ zhTetFinset t ∧
    (∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) ∧
    z ∈ zhSimplexCarrier K'.n (zhTetFinset t) ∧
    (∑ i : Fin K'.n, z i * h' i) = target ∧
    ∀ u' : Fin N₂, z (vMap u') ≤ z (vMap u)}


noncomputable def cut2cInterpChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (pts : List E) (u : ℝ) : E :=
  if h : pts.length ≤ 1 then pts.headD 0
  else
    let n : ℕ := pts.length - 1
    let s : ℝ := max 0 (min (n : ℝ) ((n : ℝ) * u))
    let k : ℕ := min (n - 1) (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    (1 - α) • (pts[k]'(by omega)) + α • (pts[k + 1]'(by omega))


open Classical in
noncomputable def cut2cEvalWallHalf {n : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (C'₂ : Finset (Fin n)) (e_edge f_tri : Finset (Fin n))
    (rimHalf : List (Finset (Fin n))) (τ s : ℝ) : Fin n → ℝ :=
  let b_e := simpBarycenter n e_edge
  let b_f := simpBarycenter n f_tri
  let b_last := cut2cFlagPt n h' c₁ δ C'₂ (rimHalf.getLastD f_tri)
  let rimVecs := rimHalf.map (cut2cFlagPt n h' c₁ δ C'₂)
  if max τ s ≤ 0 then b_e
  else if s ≤ τ then
    (1 - τ) • b_e + τ • cut2cInterpChain rimVecs (s / τ)
  else
    (1 - s) • b_e + (s - τ) • b_f + τ • b_last


def IsCut2CEdgeLinkChainInt (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
    (vMap : Fin N₂ → Fin K'.n) (u v : Fin N₂) (b : Bool)
    (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChain : List (Fin K'.n)) : Prop :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
  (u, v) ∈ combDirEdges tris₂ ∧ (u, v) ∉ bdryDir ∧ (v, u) ∉ bdryDir ∧
  2 ≤ tChain.length ∧
  wChain.length + 1 = tChain.length ∧
  (tChain.map zhTetFinset).Nodup ∧
  wChain.Nodup ∧
  (∀ w ∈ wChain, w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w) ∧
  (∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
    (t ∈ K'.tets ∧ ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
      ∃ z ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b z) ↔ t ∈ tChain) ∧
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


def IsCut2CEdgeLinkChainBdry (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (vMap : Fin N₂ → Fin K'.n) (u v : Fin N₂) (b : Bool)
    (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChain : List (Fin K'.n)) : Prop :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  1 ≤ tChain.length ∧
  wChain.length = tChain.length ∧
  (tChain.map zhTetFinset).Nodup ∧
  wChain.Nodup ∧
  (∀ w ∈ wChain, w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w) ∧
  (∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
    (t ∈ K'.tets ∧ ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
      ∃ z ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b z) ↔ t ∈ tChain) ∧
  (∀ hw0 : 0 < wChain.length, K'.isBdryFace {vMap u, vMap v, wChain[0]'hw0}) ∧
  (∀ r : ℕ, ∀ hr : r + 1 < wChain.length, ∀ htr : r < tChain.length,
    zhTetFinset (tChain[r]'htr) =
      {vMap u, vMap v, wChain[r]'(Nat.lt_of_succ_lt hr), wChain[r + 1]'hr}) ∧
  (∀ τ_in ∈ tris₂,
    ((u, v) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)] ∨
     (v, u) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)]) →
    ∀ hL : tChain.length - 1 < tChain.length, ∀ hwL : wChain.length - 1 < wChain.length,
      zhTetFinset (tChain[tChain.length - 1]'hL) =
        {vMap τ_in.1, vMap τ_in.2.1, vMap τ_in.2.2, wChain[wChain.length - 1]'hwL})


def IsCut2CBdryArcChain (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u u₀ u_k : Fin N₂) (b : Bool)
    (bChain : List (Fin K'.n)) : Prop :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  1 ≤ bChain.length ∧
  bChain.Nodup ∧
  (∀ w ∈ bChain, w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w) ∧
  (∀ h0 : 0 < bChain.length, K'.isBdryFace {vMap u, vMap u₀, bChain[0]'h0}) ∧
  (∀ hL : bChain.length - 1 < bChain.length,
    K'.isBdryFace {vMap u, vMap u_k, bChain[bChain.length - 1]'hL}) ∧
  (∀ r : ℕ, ∀ hr : r + 1 < bChain.length,
    K'.isBdryFace {vMap u, bChain[r]'(Nat.lt_of_succ_lt hr), bChain[r + 1]'hr}) ∧
  (∀ f_b : Finset (Fin K'.n),
    (K'.isBdryFace f_b ∧ vMap u ∈ f_b ∧ ∃ w ∈ f_b \ C'₂, cut2cSidePred h' c₁ b w) ↔
      ((∃ h0 : 0 < bChain.length, f_b = {vMap u, vMap u₀, bChain[0]'h0}) ∨
       (∃ hL : bChain.length - 1 < bChain.length,
         f_b = {vMap u, vMap u_k, bChain[bChain.length - 1]'hL}) ∨
       (∃ r : ℕ, ∃ hr : r + 1 < bChain.length,
         f_b = {vMap u, bChain[r]'(Nat.lt_of_succ_lt hr), bChain[r + 1]'hr})))


def cut2cIntEdgeRimSimps {n : ℕ} (v_u v_v : Fin n)
    (tChain : List (Fin n × Fin n × Fin n × Fin n))
    (wChain : List (Fin n)) : List (Finset (Fin n)) :=
  (List.finRange wChain.length).flatMap (fun r =>
    let t_r := tChain.getD r.val (v_u, v_u, v_u, v_u)
    [zhTetFinset t_r, ({v_u, v_v, wChain[r.val]'r.isLt} : Finset (Fin n))]) ++
  (match tChain.getLast? with
   | some tL => [zhTetFinset tL]
   | none => [])


def cut2cBdryEdgeRimSimps {n : ℕ} (v_u v_v : Fin n)
    (tChain : List (Fin n × Fin n × Fin n × Fin n))
    (wChain : List (Fin n)) : List (Finset (Fin n)) :=
  (List.finRange wChain.length).flatMap (fun r =>
    let t_r := tChain.getD r.val (v_u, v_u, v_u, v_u)
    [({v_u, v_v, wChain[r.val]'r.isLt} : Finset (Fin n)), zhTetFinset t_r])


def cut2cBdryArcRimSimps {n : ℕ} (v_u : Fin n) (bChain : List (Fin n)) :
    List (Finset (Fin n)) :=
  let rev := bChain.reverse
  (List.finRange rev.length).flatMap (fun r =>
    let w_r := rev[r.val]'r.isLt
    if hr : r.val + 1 < rev.length then
      [({v_u, w_r} : Finset (Fin n)), ({v_u, w_r, rev[r.val + 1]'hr} : Finset (Fin n))]
    else
      [({v_u, w_r} : Finset (Fin n))])


noncomputable def cut2cShiftZ (k : ℤ) (x : R3) : R3 :=
  BraidClosure.mkR3 (x 0) (x 1) (x 2 + (k : ℝ))


noncomputable def cut2cSlantedCupModelSet {N₂ : ℕ} (p₀ : ℝ × ℝ) (us : List (Fin N₂))
    (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ) (isInt : Bool) : Set R3 :=
  let O_0 := cut2cMkColPt 0 p₀
  let O_1 := cut2cMkColPt 1 p₀
  ⋃ i : Fin us.length,
    if hlen : Q.length = us.length ∧ (isInt = true ∨ i.val + 1 < us.length) then
      let v_B := us[i.val]'i.isLt
      let j_idx : Fin us.length :=
        ⟨(i.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let v_C := us[j_idx.val]'j_idx.isLt
      let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.1.symm)
      let C := Q[j_idx.val]'(Nat.lt_of_lt_of_eq j_idx.isLt hlen.1.symm)
      let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m_B0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B)
      let m_B1 := cut2cMkColPt 1 (((p₀.1 + B.1) / 2), mBotZOf v_B)
      let m_C0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C)
      let m_C1 := cut2cMkColPt 1 (((p₀.1 + C.1) / 2), mBotZOf v_C)
      let C_0 := cut2cMkColPt 0 c_T
      let C_1 := cut2cMkColPt 1 c_T
      convexHull ℝ ({O_0, O_1, m_B1, C_1} : Set R3) ∪
      convexHull ℝ ({O_0, m_B0, C_1, m_B1} : Set R3) ∪
      convexHull ℝ ({O_0, m_B0, C_0, C_1} : Set R3) ∪
      convexHull ℝ ({O_0, O_1, C_1, m_C1} : Set R3) ∪
      convexHull ℝ ({O_0, m_C0, C_1, m_C1} : Set R3) ∪
      convexHull ℝ ({O_0, m_C0, C_0, C_1} : Set R3)
    else ∅


noncomputable def cut2cDualWallSet {N₂ : ℕ} (p₀ : ℝ × ℝ) (us : List (Fin N₂))
    (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
    (isInt : Bool) (i : Fin us.length) (hlen : Q.length = us.length) : Set R3 :=
  let v := us[i.val]'i.isLt
  let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
  let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B)
  let m_1 := cut2cMkColPt 1 (((p₀.1 + B.1) / 2), mBotZOf v)
  let rightSet : Set R3 :=
    if isInt = true ∨ 0 < i.val then
      let prev := (i.val + us.length - 1) % us.length
      let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      convexHull ℝ ({m_0, cut2cMkColPt 0 c_R, cut2cMkColPt 1 c_R} : Set R3) ∪
      convexHull ℝ ({m_0, cut2cMkColPt 1 c_R, m_1} : Set R3)
    else ∅
  let leftSet : Set R3 :=
    if isInt = true ∨ i.val + 1 < us.length then
      let next := (i.val + 1) % us.length
      let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      convexHull ℝ ({m_0, cut2cMkColPt 0 c_L, cut2cMkColPt 1 c_L} : Set R3) ∪
      convexHull ℝ ({m_0, cut2cMkColPt 1 c_L, m_1} : Set R3)
    else ∅
  rightSet ∪ leftSet


def IsCut2CSlantedStarSys (K' : ZHCombMan3) (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (h' : Fin K'.n → ℝ) (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (c₁ δ s₂ : ℝ) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (vMap : Fin N₂ → Fin K'.n)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
    (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
    (pVertZ : Fin N₂ → Fin K'.n → ℝ)
    (qCtrOf : Fin N₂ → Bool → ℝ × ℝ) : Prop :=
  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  (∀ u₁ u₂ : Fin N₂, ∀ k₁ k₂ : ℤ,
    cut2eAddZ1 (pFund u₁) k₁ = cut2eAddZ1 (pFund u₂) k₂ → u₁ = u₂ ∧ k₁ = k₂) ∧
  (∀ u : Fin N₂,
    3 ≤ (usOf u).length ∧ (usOf u).Nodup ∧ u ∉ usOf u ∧
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange (usOf u).length).map fun i =>
        ((usOf u)[i.val]'i.isLt,
         (usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
     ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
      (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
        (usOf u)[i.val]'i.isLt ∉ cyc₂_m ∧ (usOf u)[i.val]'i.isLt ∉ cyc₂_p) ∧
      (∀ h0 : 0 < (usOf u).length,
        ((u, (usOf u)[0]'h0) ∈ bdryDir ∨ ((usOf u)[0]'h0, u) ∈ bdryDir)) ∧
      (∀ hL : (usOf u).length - 1 < (usOf u).length,
        ((u, (usOf u)[(usOf u).length - 1]'hL) ∈ bdryDir ∨
         ((usOf u)[(usOf u).length - 1]'hL, u) ∈ bdryDir)) ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange ((usOf u).length - 1)).map fun i =>
        ((usOf u)[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         (usOf u)[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))))) ∧
  (∀ u : Fin N₂, ∀ i : Fin (usOf u).length,
    let v := (usOf u)[i.val]'i.isLt
    let B := cut2eAddZ1 (pFund v) (shOf u i)
    |(B - pFund u).1| < 1 / 8 ∧ |(B - pFund u).2| < 1 / 3 ∧
    ∃ j : Fin (usOf v).length, (usOf v)[j.val]'j.isLt = u ∧ shOf v j = -(shOf u i)) ∧
  (∀ u : Fin N₂, ∀ i : Fin (usOf u).length,
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length) →
    let B := cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i)
    let j_idx : Fin (usOf u).length :=
      ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let C := cut2eAddZ1 (pFund ((usOf u)[j_idx.val]'j_idx.isLt)) (shOf u j_idx)
    0 < det2D (B - pFund u) (C - pFund u) ∧
    ∃ τ ∈ tris₂, ∃ k : ℤ,
      ((u, (usOf u)[i.val]'i.isLt, (usOf u)[j_idx.val]'j_idx.isLt) ∈
        [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) ∧
      tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) = {pFund u, B, C}) ∧
  (∀ u : Fin N₂, ∀ b : Bool,
    (u ∉ cyc₂_m ∧ u ∉ cyc₂_p → qCtrOf u b = pFund u) ∧
    (u ∈ cyc₂_m ∨ u ∈ cyc₂_p → |(qCtrOf u b).1| < 1 / 8 ∧ (qCtrOf u b).2 = (pFund u).2)) ∧
  (∀ u : Fin N₂, ∀ i : Fin (usOf u).length, ∀ b : Bool,
    let v := (usOf u)[i.val]'i.isLt
    let B := cut2eAddZ1 (pFund v) (shOf u i)
    (((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
      |mBotZ u v b - ((pFund u).2 + B.2) / 2| < (1 / 64) * |B.2 - (pFund u).2| ∧
      mBotZ v u b = mBotZ u v b - (shOf u i : ℝ) ∧
      ∀ f_end : Finset (Fin K'.n),
        K'.isBdryFace f_end →
        ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ f_end →
        (∀ w ∈ f_end \ C'₂, cut2cSidePred h' c₁ b w) →
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let w := α₀ • Pi.single (vMap u) 1 + α₁ • simpBarycenter K'.n {vMap u, vMap v} +
                   α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ f_end
          (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
          ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * α₂) ∧
          y₂' w = QuotientAddGroup.mk
            (s₂ * (α₀ * (pFund u).2 + α₁ * (((pFund u).2 + B.2) / 2) + α₂ * mBotZ u v b))) ∧
    (((u, v) ∉ bdryDir ∧ (v, u) ∉ bdryDir) → mBotZ u v b = ((pFund u).2 + B.2) / 2)) ∧
  (∀ u : Fin N₂, (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → ∀ b : Bool,
    ∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
    ∀ bChain : List (Fin K'.n),
      IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0) ((usOf u)[(usOf u).length - 1]'hL) b bChain →
      let sgn_x : ℝ := if u ∈ cyc₂_m then 1 else -1
      (∀ r : Fin bChain.length, |pVertZ u (bChain[r.val]'r.isLt) - (pFund u).2| < 1 / 8) ∧
      (∀ hw0 : 0 < bChain.length,
        0 < sgn_x * (pVertZ u (bChain[0]'hw0) - mBotZ u ((usOf u)[0]'h0) b)) ∧
      (∀ r : ℕ, ∀ hr : r + 1 < bChain.length,
        0 < sgn_x * (pVertZ u (bChain[r + 1]'hr) - pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) ∧
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let w := α₀ • Pi.single (vMap u) 1 +
                   α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r]'(Nat.lt_of_succ_lt hr)) +
                   α₂ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r + 1]'hr)
          (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
          ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * (α₁ + α₂)) ∧
          y₂' w = QuotientAddGroup.mk (s₂ * (α₀ * (pFund u).2 +
            α₁ * pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr)) +
            α₂ * pVertZ u (bChain[r + 1]'hr)))) ∧
      (∀ hwL : bChain.length - 1 < bChain.length,
        0 < sgn_x * (mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b -
          pVertZ u (bChain[bChain.length - 1]'hwL))) ∧
      (∀ w₀ : Fin K'.n, ∀ u_end ∈ ({(usOf u)[0]'h0, (usOf u)[(usOf u).length - 1]'hL} : Set (Fin N₂)),
        w₀ ∈ bChain → K'.isBdryFace {vMap u, vMap u_end, w₀} →
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let w := α₀ • Pi.single (vMap u) 1 + α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) w₀ +
                   α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap u_end, w₀}
          (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
          ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * (α₁ + α₂)) ∧
          y₂' w = QuotientAddGroup.mk
            (s₂ * (α₀ * (pFund u).2 + α₁ * pVertZ u w₀ + α₂ * mBotZ u u_end b))) ∧
      (∀ i : Fin ((usOf u).length - 1),
        let h_i : i.val < (usOf u).length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
        let h_i1 : i.val + 1 < (usOf u).length := Nat.add_lt_of_lt_sub i.isLt
        let B := cut2eAddZ1 (pFund ((usOf u)[i.val]'h_i)) (shOf u ⟨i.val, h_i⟩)
        let C := cut2eAddZ1 (pFund ((usOf u)[i.val + 1]'h_i1)) (shOf u ⟨i.val + 1, h_i1⟩)
        let c_T := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m_B := if i.val = 0 then ((pFund u).1, mBotZ u ((usOf u)[0]'h0) b)
          else (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
        let m_C := if i.val + 1 = (usOf u).length - 1 then
          ((pFund u).1, mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b)
          else (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C
        0 < det2D (m_B - qCtrOf u b) (c_T - qCtrOf u b) ∧
        0 < det2D (c_T - qCtrOf u b) (m_C - qCtrOf u b))) ∧
  (∀ b : Bool, ∀ x : R3, x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) → x 1 ∈ Set.Icc (0 : ℝ) 1 →
    ∃ u : Fin N₂, ∃ k : ℤ,
      let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
        cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      cut2cShiftZ (-k) x ∈
        cut2cSlantedCupModelSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt) ∧
  (∀ b : Bool, ∀ x ∈ cut2cBStd,
    ∃ u : Fin N₂, ∃ k ∈ ([(-1 : ℤ), 0, 1] : List ℤ),
      let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
        cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      cut2cShiftZ (-k) x ∈
        cut2cSlantedCupModelSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt) ∧
  (∀ b : Bool, ∀ (u₁ u₂ : Fin N₂) (k₁ k₂ : ℤ), (u₁, k₁) ≠ (u₂, k₂) →
    let Q₁ := List.ofFn (fun i : Fin (usOf u₁).length =>
      cut2eAddZ1 (pFund ((usOf u₁)[i.val]'i.isLt)) (shOf u₁ i))
    let Q₂ := List.ofFn (fun i : Fin (usOf u₂).length =>
      cut2eAddZ1 (pFund ((usOf u₂)[i.val]'i.isLt)) (shOf u₂ i))
    let M₁ := cut2cSlantedCupModelSet (pFund u₁) (usOf u₁) Q₁
      (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p))
    let M₂ := cut2cSlantedCupModelSet (pFund u₂) (usOf u₂) Q₂
      (fun v => mBotZ u₂ v b) (decide (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p))
    Disjoint (interior (cut2cShiftZ k₁ '' M₁)) (interior (cut2cShiftZ k₂ '' M₂)) ∧
    ∀ x : R3, cut2cShiftZ (-k₁) x ∈ M₁ → cut2cShiftZ (-k₂) x ∈ M₂ →
      ∀ hlen₁ : Q₁.length = (usOf u₁).length,
      ∃ i : Fin (usOf u₁).length,
        (usOf u₁)[i.val]'i.isLt = u₂ ∧
        k₂ = k₁ + shOf u₁ i ∧
        cut2cShiftZ (-k₁) x ∈ cut2cDualWallSet (pFund u₁) (usOf u₁) Q₁
          (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p)) i hlen₁)


open Classical in
def IsCut2CCupWitness (K' : ZHCombMan3) (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (h' : Fin K'.n → ℝ) (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (c₁ δ s₂ : ℝ) (N₂ : ℕ) (cyc₂_m cyc₂_p : List (Fin N₂))
    (vMap : Fin N₂ → Fin K'.n) (pFund : Fin N₂ → ℝ × ℝ)
    (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
    (mBotZOf : Fin N₂ → ℝ)
    (tChainInt : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → List (Fin K'.n))
    (tChainBdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → List (Fin K'.n))
    (u : Fin N₂) (b : Bool)
    (Ψ_cup : R3 → (Fin K'.n → ℝ)) (cupTets : List Tet3) : Prop :=
  let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let isInt : Bool := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
  Cyl_u = cut2cSlantedCupModelSet (pFund u) us Q mBotZOf isInt ∧
  (∀ T ∈ cupTets, 0 < tetDet T ∧ ∀ x ∈ polyCellSet (tetCell T),
    x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
    |x 2 - (pFund u).2| < 2 / 9 ∧ (u ∉ cyc₂_m ∧ u ∉ cyc₂_p → |x 0| < 1 / 8)) ∧
  (∀ i j : Fin cupTets.length, i ≠ j →
    Disjoint (interior (polyCellSet (tetCell (cupTets[i.val]'i.isLt))))
             (interior (polyCellSet (tetCell (cupTets[j.val]'j.isLt))))) ∧
  ContinuousOn Ψ_cup Cyl_u ∧
  Set.InjOn Ψ_cup Cyl_u ∧
  (∀ T ∈ cupTets, ∃ A : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
  Ψ_cup '' Cyl_u = cut2cLocalHalfCupSet K' h' c₁ δ vMap u b ∧
  Ψ_cup '' {x ∈ Cyl_u | x 1 = 1} = cut2cLocalLidSet K' h' c₁ δ vMap u b ∧
  (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
    ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % us.length < Q.length,
    ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      let q := α₀ • pFund u + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ)
      cut2cMkColPt 0 q ∈ Cyl_u →
      Ψ_cup (cut2cMkColPt 0 q) =
        α₀ • simpBarycenter K'.n {vMap u} +
        α₁ • simpBarycenter K'.n {vMap (us[i.val]'i.isLt)} +
        α₂ • simpBarycenter K'.n
          {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) ∧
  (∀ i : Fin us.length, ∀ hlen : Q.length = us.length,
    let prev := (i.val + us.length - 1) % us.length
    let next := (i.val + 1) % us.length
    let v := us[i.val]'i.isLt
    let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
    let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
    let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
    let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B)
    let m_1 := cut2cMkColPt 1 (((pFund u).1 + B.1) / 2, mBotZOf v)
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((isInt = true ∨ 0 < i.val) →
        let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let rim_R := if isInt = false ∧ i.val = us.length - 1 then
            cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
          else
            ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).take
              ((wChainInt v).length + 1)).reverse
        let pt_R := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_R
          else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_R + τ • cut2cMkColPt 1 c_R
        pt_R ∈ Cyl_u ∧
        Ψ_cup pt_R = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R τ s) ∧
      ((isInt = true ∨ i.val + 1 < us.length) →
        let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let rim_L := if isInt = false ∧ i.val = 0 then
            cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
          else
            (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).drop
              (wChainInt v).length
        let pt_L := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_L
          else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_L + τ • cut2cMkColPt 1 c_L
        pt_L ∈ Cyl_u ∧
        Ψ_cup pt_L = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L τ s)) ∧
  (∀ x ∈ Cyl_u,
    (u ∈ cyc₂_m → x 0 = -(1 / 8 : ℝ) →
      Ψ_cup x ∈ T_K'_m ∧
      ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
      y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2)) ∧
    (u ∈ cyc₂_p → x 0 = (1 / 8 : ℝ) →
      Ψ_cup x ∈ T_K'_p ∧
      ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
      y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2))) ∧
  (∀ x ∈ Cyl_u,
    let z := Ψ_cup x
    (∀ u' : Fin N₂, z (vMap u') ≤ z (vMap u)) ∧
    (x 1 = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₂ → z w = 0) ∧
    (0 < x 1 → (∃ w : Fin K'.n, w ∉ C'₂ ∧ 0 < z w) ∧
      (∀ w : Fin K'.n, w ∉ C'₂ → 0 < z w → cut2cSidePred h' c₁ b w)) ∧
    (∀ u' : Fin N₂, u' ≠ u → z (vMap u') = z (vMap u) →
      ∀ hlen : Q.length = us.length,
      ∃ i : Fin us.length,
        us[i.val]'i.isLt = u' ∧
        x ∈ cut2cDualWallSet (pFund u) us Q mBotZOf isInt i hlen))

def IsCut2EPZBEmitAndTetSpec (K₁ : ZHCombMan3) (C_ann : Finset (Fin K₁.n))
    (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)) : Prop :=
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let emit := cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
  let F₂_std := tris₂.map dTriFinset
  K'.tets ≠ [] ∧
  (K'.tets.map zhTetFinset).Nodup ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
  (∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ zhTetFinset t') ∧
  (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, ∀ t'₁ ∈ emit t₁, ∀ t'₂ ∈ emit t₂,
    zhTetFinset t'₁ = zhTetFinset t'₂ → t₁ = t₂) ∧
  (∀ a b : Fin C_ann.card, a ≠ b →
    (∃ t₁ ∈ K₁.tets, ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
    ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann)) ∧
  (∀ a b : Fin C_ann.card,
    ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    2 ≤ ch.length ∧
    ch.Nodup ∧
    (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
    (∀ hL : ch.length - 1 < ch.length,
      ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
    (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
      let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
      let u₁ := ch[k + 1]'hk
      ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
      ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
    (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ u ∈ ch) ∧
    (∀ e ∈ surf2Edges N₂ F₂_std,
      (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}) →
      ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
        e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})) ∧
  (∀ t₁ ∈ K₁.tets,
    (zhTetFinset t₁ ∩ C_ann).card ≤ 3 ∧
    ((zhTetFinset t₁ ∩ C_ann).card ≤ 1 →
      ∃ g : Fin K₁.n → Fin K'.n,
        Function.Injective g ∧
        (∀ (v : Fin K₁.n) (hv : v ∉ C_ann), g v = emb_out ⟨v, hv⟩) ∧
        (∀ a : Fin C_ann.card, ∃ u : Fin N₂,
          ι_surf (Pi.single u 1) = Pi.single a 1 ∧ g (vAnn a) = vMap u) ∧
        emit t₁ = [(g t₁.1, g t₁.2.1, g t₁.2.2.1, g t₁.2.2.2)]) ∧
    ((zhTetFinset t₁ ∩ C_ann).card = 2 →
      ∃ (a b : Fin C_ann.card) (x_a x_b : {w : Fin K₁.n // w ∉ C_ann}),
        a < b ∧
        x_a.1 < x_b.1 ∧
        zhTetFinset t₁ = {x_a.1, x_b.1, vAnn a, vAnn b} ∧
        let w₀ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b) then x_a else x_b
        let w₁ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b) then x_b else x_a
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        emit t₁ = (List.finRange (ch.length - 1)).map (fun k =>
          (emb_out w₀, emb_out w₁,
           vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
           vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))))) ∧
    ((zhTetFinset t₁ ∩ C_ann).card = 3 →
      ∃ (σ : CombTri C_ann.card) (w : {w : Fin K₁.n // w ∉ C_ann}),
        σ ∈ tris_ann ∧
        zhTetFinset t₁ = {w.1, vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} ∧
        let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
        emit t₁ = (cut2epPatchTris σ tris₂ ι_surf).map (fun τ =>
          if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1))))


def IsCut2EPZBLocalFaceFilterSpec (K₁ : ZHCombMan3) (C_ann : Finset (Fin K₁.n))
    (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)) : Prop :=
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let emit := cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
  (∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), (zhTetFinset t).card = 4 →
    (∀ a b c : Fin m, zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a) ∧
    (∀ a b c : Fin m, zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin m)).card = 3 ∧ ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t ∧
      zhTetHasOrientedFace t a c b = false) ∧
    (∀ d x y z : Fin m, zhTetFinset t = {d, x, y, z} →
      zhTetHasOrientedFace t x y z = zhTetHasOrientedFace t d y x)) ∧
  (∀ (w₀ w₁ w₂ : {w : Fin K₁.n // w ∉ C_ann}),
    w₀ ≠ w₁ → w₁ ≠ w₂ → w₀ ≠ w₂ →
    let f₁ : Finset (Fin K₁.n) := {w₀.1, w₁.1, w₂.1}
    let f' : Finset (Fin K'.n) := {emb_out w₀, emb_out w₁, emb_out w₂}
    ∀ t₁ ∈ K₁.tets,
      (¬ (f₁ ⊆ zhTetFinset t₁) →
        (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = []) ∧
      (f₁ ⊆ zhTetFinset t₁ →
        ∃ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
          (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [t'] ∧
          zhTetHasOrientedFace t' (emb_out w₀) (emb_out w₁) (emb_out w₂) =
            zhTetHasOrientedFace t₁ w₀.1 w₁.1 w₂.1 ∧
          zhTetHasOrientedFace t' (emb_out w₀) (emb_out w₂) (emb_out w₁) =
            zhTetHasOrientedFace t₁ w₀.1 w₂.1 w₁.1)) ∧
  (∀ (w₀ w₁ : {w : Fin K₁.n // w ∉ C_ann}) (a : Fin C_ann.card) (u : Fin N₂),
    w₀ ≠ w₁ →
    ι_surf (Pi.single u 1) = Pi.single a 1 →
    let f₁ : Finset (Fin K₁.n) := {w₀.1, w₁.1, vAnn a}
    let f' : Finset (Fin K'.n) := {emb_out w₀, emb_out w₁, vMap u}
    ∀ t₁ ∈ K₁.tets,
      (¬ (f₁ ⊆ zhTetFinset t₁) →
        (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = []) ∧
      (f₁ ⊆ zhTetFinset t₁ →
        ∃ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
          (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [t'] ∧
          zhTetHasOrientedFace t' (emb_out w₀) (emb_out w₁) (vMap u) =
            zhTetHasOrientedFace t₁ w₀.1 w₁.1 (vAnn a) ∧
          zhTetHasOrientedFace t' (emb_out w₁) (emb_out w₀) (vMap u) =
            zhTetHasOrientedFace t₁ w₁.1 w₀.1 (vAnn a))) ∧
  (∀ (w : {w : Fin K₁.n // w ∉ C_ann}) (a b : Fin C_ann.card),
    a < b →
    ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    ∀ (k : ℕ) (hk : k + 1 < ch.length),
      let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
      let u₁ := ch[k + 1]'hk
      let f₁ : Finset (Fin K₁.n) := {w.1, vAnn a, vAnn b}
      let f' : Finset (Fin K'.n) := {emb_out w, vMap u₀, vMap u₁}
      ∀ t₁ ∈ K₁.tets,
        (¬ (f₁ ⊆ zhTetFinset t₁) →
          (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = []) ∧
        (f₁ ⊆ zhTetFinset t₁ →
          ∃ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
            (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [t'] ∧
            zhTetHasOrientedFace t' (emb_out w) (vMap u₀) (vMap u₁) =
              zhTetHasOrientedFace t₁ w.1 (vAnn a) (vAnn b) ∧
            zhTetHasOrientedFace t' (emb_out w) (vMap u₁) (vMap u₀) =
              zhTetHasOrientedFace t₁ w.1 (vAnn b) (vAnn a)))


def IsCut2EPZBBdryFaceIffSpec (K₁ : ZHCombMan3) (C_ann : Finset (Fin K₁.n))
    (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)) : Prop :=
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  ∀ f' : Finset (Fin K'.n),
    K'.isBdryFace f' ↔
      (∃ (f₁ : Finset (Fin K₁.n)) (hf_disj : ∀ v ∈ f₁, v ∉ C_ann),
        K₁.isBdryFace f₁ ∧
        f' = f₁.attach.image (fun v => emb_out ⟨v.1, hf_disj v.1 v.2⟩)) ∨
      (∃ (w₀ w₁ : Fin K₁.n) (hw₀ : w₀ ∉ C_ann) (hw₁ : w₁ ∉ C_ann)
         (a : Fin C_ann.card) (u : Fin N₂),
        w₀ ≠ w₁ ∧
        K₁.isBdryFace {w₀, w₁, vAnn a} ∧
        ι_surf (Pi.single u 1) = Pi.single a 1 ∧
        f' = {emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩, vMap u}) ∨
      (∃ (w : Fin K₁.n) (hw : w ∉ C_ann) (a b : Fin C_ann.card)
         (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
        a < b ∧
        K₁.isBdryFace {w, vAnn a, vAnn b} ∧
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        f' = {emb_out ⟨w, hw⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)})

def IsTubeSurgeredSplit (W_core : Set R3) (h_tilde_inv : R3 → R3) (ℓ₃ : ℝ)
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
    (annBdryEdges K_surg ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) ∧
  Disjoint (annSurfCarrier D_pos) (annSurfCarrier D_neg) ∧
  annSurfCarrier D_pos ∩ annSurfCarrier K_rem = annBdryCarrier D_pos ∧
  annSurfCarrier D_neg ∩ annSurfCarrier K_rem = annBdryCarrier D_neg ∧
  (∀ v ∈ annSurfVerts D_pos, v ∈ annSurfVerts K_rem ↔ v ∈ P_pos) ∧
  (∀ v ∈ annSurfVerts D_neg, v ∈ annSurfVerts K_rem ↔ v ∈ P_neg) ∧
  (∀ v ∈ annSurfVerts D_pos, v ∉ annSurfVerts D_neg) ∧
  (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_rem →
    IsClosed C → IsClosed (annSurfCarrier K_rem \ C) →
    (C ∩ (annBdryCarrier D_pos ∪ annBdryCarrier D_neg)).Nonempty) ∧
  (∀ C : Set R3, C ⊆ annSurfCarrier K_rem →
    IsClosed C → IsClosed (annSurfCarrier K_rem \ C) →
    Disjoint C (annBdryCarrier K_pre) → C ⊆ annSurfCarrier S) ∧
  annSurfCarrier K_surg ⊆
    annSurfCarrier K_pre ∪ (annSurfCarrier D_pos ∪ annSurfCarrier D_neg) ∧
  annSurfCarrier D_pos ∪ annSurfCarrier D_neg ⊆ W_core ∧
  annBdryCarrier K_surg = annBdryCarrier K_pre ∧
  {z : R3 | z ∈ annSurfCarrier K_surg ∧ ℓ₃ ≤ |h_tilde_inv z 0|} =
    {z : R3 | z ∈ annSurfCarrier K_pre ∧ ℓ₃ ≤ |h_tilde_inv z 0|} ∧
  ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P_pos) ∧
  ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P_neg)

noncomputable def cut2eqq8SouthPt (M : ℕ) (zm0 zp0_sh : ℝ) (k : ℕ) : ℝ × ℝ :=
  let x₀ : ℝ := -(1 / 8 : ℝ) + (k : ℝ) / (32 * (M : ℝ))
  (x₀, cut2eaSeamLine zm0 zp0_sh x₀)


noncomputable def cut2eqq8NorthPt (M : ℕ) (zm0 zp0_sh : ℝ) (k : ℕ) : ℝ × ℝ :=
  cut2eAddZ1 (cut2eqq8SouthPt M zm0 zp0_sh k) 1


noncomputable def cut2eqq8EastPt {L_p : ℕ} (zp_sh : Fin (L_p + 1) → ℝ)
    (j : Fin L_p) (m : ℕ) : ℝ × ℝ :=
  ((1 / 8 : ℝ), (1 - (m : ℝ) / 8) * zp_sh j.castSucc + ((m : ℝ) / 8) * zp_sh j.succ)


noncomputable def cut2eqq8WestPt {L_m : ℕ} (z_m_sd : Fin (L_m + 1) → ℝ)
    (s : Fin L_m) (m : ℕ) : ℝ × ℝ :=
  (-(1 / 8 : ℝ), (1 - (m : ℝ) / 8) * z_m_sd s.castSucc + ((m : ℝ) / 8) * z_m_sd s.succ)


noncomputable def cut2eqq8SouthEdges (M : ℕ) (zm0 zp0_sh : ℝ) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (List.range (8 * M)).map (fun k : ℕ =>
    (cut2eqq8SouthPt M zm0 zp0_sh k, cut2eqq8SouthPt M zm0 zp0_sh (k + 1)))


noncomputable def cut2eqq8EastEdges {L_p : ℕ} (zp_sh : Fin (L_p + 1) → ℝ) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (List.finRange L_p).flatMap (fun j : Fin L_p =>
    (List.finRange 8).map (fun r : Fin 8 =>
      (cut2eqq8EastPt zp_sh j r.val, cut2eqq8EastPt zp_sh j (r.val + 1))))


noncomputable def cut2eqq8NorthEdges (M : ℕ) (zm0 zp0_sh : ℝ) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (List.range (8 * M)).map (fun q : ℕ =>
    (cut2eqq8NorthPt M zm0 zp0_sh (8 * M - q),
     cut2eqq8NorthPt M zm0 zp0_sh (8 * M - 1 - q)))


noncomputable def cut2eqq8WestEdges {L_m : ℕ} (z_m_sd : Fin (L_m + 1) → ℝ) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (List.finRange L_m).flatMap (fun t : Fin L_m =>
    let s : Fin L_m := ⟨L_m - 1 - t.val, by omega⟩
    (List.finRange 8).map (fun rp : Fin 8 =>
      (cut2eqq8WestPt z_m_sd s (8 - rp.val),
       cut2eqq8WestPt z_m_sd s (7 - rp.val))))

noncomputable def sqFlarePos (M Mp u : ℝ) : ℝ :=
  max ((1 / 2 : ℝ) * u) (min (2 * u) (u + Mp - M))


noncomputable def sqFlareCoord (M Mp t : ℝ) : ℝ :=
  sqFlarePos M Mp (max 0 t) - sqFlarePos M Mp (max 0 (-t))


noncomputable def sqCylToPlanarFrame (ℓ_trim c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) (x : R3) : R3 :=
  let s : ℝ := 1 + (x 0 - ℓ_trim) / (c₁ - ℓ_trim)
  let q₁ : ℝ := (x 1 - p.1) / r₀
  let q₂ : ℝ := (x 2 - p.2) / r₀
  BraidClosure.mkR3 (2 + sqFlareCoord 1 s q₁) 0 (sqFlareCoord 1 s q₂)


noncomputable def sqFlareCreasePlanes (ℓ_trim c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) : List (R3 × ℝ) :=
  let d : ℝ := c₁ - ℓ_trim
  [(BraidClosure.mkR3 0 1 0, p.1),
   (BraidClosure.mkR3 0 0 1, p.2),
   (BraidClosure.mkR3 (-r₀) d 0, d * p.1 - r₀ * ℓ_trim),
   (BraidClosure.mkR3 (-r₀) (-d) 0, -d * p.1 - r₀ * ℓ_trim),
   (BraidClosure.mkR3 (-r₀) 0 d, d * p.2 - r₀ * ℓ_trim),
   (BraidClosure.mkR3 (-r₀) 0 (-d), -d * p.2 - r₀ * ℓ_trim)]

def IsCut2CPSDBaseFan {N₂ : ℕ} (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ) : Prop :=
  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
  (∀ u₁ u₂ : Fin N₂, ∀ k₁ k₂ : ℤ,
    cut2eAddZ1 (pFund u₁) k₁ = cut2eAddZ1 (pFund u₂) k₂ → u₁ = u₂ ∧ k₁ = k₂) ∧
  (∀ u : Fin N₂,
    3 ≤ (usOf u).length ∧ (usOf u).Nodup ∧ u ∉ usOf u ∧
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange (usOf u).length).map fun i =>
        ((usOf u)[i.val]'i.isLt,
         (usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
     ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
      (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
        (usOf u)[i.val]'i.isLt ∉ cyc₂_m ∧ (usOf u)[i.val]'i.isLt ∉ cyc₂_p) ∧
      (∀ h0 : 0 < (usOf u).length,
        ((u, (usOf u)[0]'h0) ∈ bdryDir ∨ ((usOf u)[0]'h0, u) ∈ bdryDir)) ∧
      (∀ hL : (usOf u).length - 1 < (usOf u).length,
        ((u, (usOf u)[(usOf u).length - 1]'hL) ∈ bdryDir ∨
         ((usOf u)[(usOf u).length - 1]'hL, u) ∈ bdryDir)) ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange ((usOf u).length - 1)).map fun i =>
        ((usOf u)[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         (usOf u)[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))))) ∧
  (∀ u : Fin N₂, ∀ i : Fin (usOf u).length,
    let v := (usOf u)[i.val]'i.isLt
    let B := cut2eAddZ1 (pFund v) (shOf u i)
    |(B - pFund u).1| < 1 / 8 ∧ |(B - pFund u).2| < 1 / 3 ∧
    ∃ j : Fin (usOf v).length, (usOf v)[j.val]'j.isLt = u ∧ shOf v j = -(shOf u i)) ∧
  (∀ u : Fin N₂, ∀ i : Fin (usOf u).length,
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length) →
    let B := cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i)
    let j_idx : Fin (usOf u).length :=
      ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let C := cut2eAddZ1 (pFund ((usOf u)[j_idx.val]'j_idx.isLt)) (shOf u j_idx)
    0 < det2D (B - pFund u) (C - pFund u) ∧
    ∃ τ ∈ tris₂, ∃ k : ℤ,
      ((u, (usOf u)[i.val]'i.isLt, (usOf u)[j_idx.val]'j_idx.isLt) ∈
        [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) ∧
      tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) = {pFund u, B, C})

noncomputable def emdPl3Pos (a₁ a₂ a₃ t : ℝ) : ℝ :=
  min a₁ ((8 / 3 : ℝ) * a₁ * t) +
  min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (t - 3 / 8))) +
  max 0 (2 * (a₃ - a₂) * (t - 1 / 2))


noncomputable def emdPl3InvPos (a₁ a₂ a₃ y : ℝ) : ℝ :=
  min (3 / 8) ((3 / 8 : ℝ) * y / a₁) +
  min (1 / 8) (max 0 ((y - a₁) / (8 * (a₂ - a₁)))) +
  max 0 ((y - a₂) / (2 * (a₃ - a₂)))


noncomputable def emdPl3Odd (a₁ a₂ a₃ w : ℝ) : ℝ :=
  emdPl3Pos a₁ a₂ a₃ (max 0 w) - emdPl3Pos a₁ a₂ a₃ (max 0 (-w))


noncomputable def emdPl3InvOdd (a₁ a₂ a₃ u : ℝ) : ℝ :=
  emdPl3InvPos a₁ a₂ a₃ (max 0 u) - emdPl3InvPos a₁ a₂ a₃ (max 0 (-u))


noncomputable def emdTroughFwd (c₁ δ_x Rm cj : ℝ) (w : R3) : R3 :=
  BraidClosure.mkR3
    (emdPl3Odd (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ (w 0))
    (Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 (w 1))
    (cj + w 2)


noncomputable def emdTroughInv (c₁ δ_x Rm cj : ℝ) (x : R3) : R3 :=
  BraidClosure.mkR3
    (emdPl3InvOdd (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ (x 0))
    (emdPl3InvOdd (31 / 16) (63 / 32) 2 (x 1 - (Rm + 2)))
    (x 2 - cj)


def emdPeelDom (c₁ δ_x Rm : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c₁ + δ_x / 2 ∧
    Rm - 1 / 16 ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 4 + 1 / 16 ∧
    (c₁ - δ_x / 4 ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ Rm + 1 / 32 ∨
      Rm + 4 - 1 / 32 ≤ max (|x 1|) (|x 2|))}


def emdSliceSet (c₁ δ_x Rm : ℝ) (W_m : Set R3) (β_sh : R3 → R3)
    (Pi_m : R3 → ℝ × ℝ) (t_minus t_plus : ℝ) : Set R3 :=
  {z : R3 | z ∈ W_m \ (β_sh '' interior (emdPeelDom c₁ δ_x Rm)) ∧
    0 ≤ (Pi_m z).1 ∧ t_minus ≤ (Pi_m z).2 ∧ (Pi_m z).2 ≤ t_plus}


noncomputable def emdCoreStripLoop (c₁ δ_x Rm cj : ℝ) (β_sh : R3 → R3) (t : ℝ) : R3 :=
  let p := sqPerimParam 1 (8 * t)
  β_sh (emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 (p.1 / 2) (p.2 / 2) 0))

def IsAdaptedCoreTubeArrangement
    (h_tilde h_tilde_inv Φ_init : R3 → R3) (Y_m : Set R3)
    (c₁ δ_x : ℝ) (p : ℝ × ℝ) (r₀ δ_r : ℝ)
    (σ_pos σ_neg R_box : ℝ) (planes : List (R3 × ℝ))
    (sigs_amb sigs_int : List (List Bool)) : Prop :=
  let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
  let ρ_init : R3 → ℝ := fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)
  let W_amb : Set R3 := {z : R3 | z ∈ Y_m ∧
    |Φ_init z 0| ≤ c_slice + (1 / 8 : ℝ) * δ_x ∧
    |ρ_init z - r₀| ≤ (3 / 4 : ℝ) * δ_r}
  let ch := pullbackSignChamber R_box planes
  0 < R_box ∧
  W_amb ⊆ openCube3 R_box ∧
  (σ_pos = 1 ∨ σ_pos = -1) ∧
  (σ_neg = 1 ∨ σ_neg = -1) ∧
  (∀ q ∈ planes, q.1 ≠ 0) ∧
  sigs_amb.Nodup ∧
  sigs_int.Nodup ∧
  (∀ σ ∈ sigs_int, σ ∈ sigs_amb) ∧
  (∀ σ : List Bool, σ ∈ sigs_amb ↔
    σ.length = planes.length ∧
    (interior (polyCellSet (ch σ))).Nonempty ∧
    polyCellSet (ch σ) ⊆ W_amb) ∧
  (∀ z ∈ Y_m, |Φ_init z 0| ≤ c_slice → |ρ_init z - r₀| < (1 / 2 : ℝ) * δ_r →
    (∃ σ ∈ sigs_int, z ∈ polyCellSet (ch σ)) ∧
    (∃ ρ > 0, Metric.ball z ρ ⊆ {w : R3 | ∃ σ ∈ sigs_amb, w ∈ polyCellSet (ch σ)})) ∧
  (∀ z ∈ W_amb, c_slice - (1 / 4 : ℝ) * δ_x ≤ |Φ_init z 0| →
    Φ_init z = h_tilde_inv z ∧ h_tilde (h_tilde_inv z) = z) ∧
  (∀ x : R3, |x 0| ≤ c_slice + (1 / 8 : ℝ) * δ_x →
    |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ (3 / 4 : ℝ) * δ_r →
    c_slice - (1 / 4 : ℝ) * δ_x ≤ |x 0| →
    h_tilde x ∈ W_amb ∧ Φ_init (h_tilde x) = x) ∧
  (∀ σ ∈ sigs_amb,
    (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B (polyCellSet (ch σ)) ∧
      ((∀ z ∈ polyCellSet (ch σ), c_slice - (1 / 4 : ℝ) * δ_x ≤ Φ_init z 0) →
        0 < σ_pos * LinearMap.det B.linear) ∧
      ((∀ z ∈ polyCellSet (ch σ), Φ_init z 0 ≤ -(c_slice - (1 / 4 : ℝ) * δ_x)) →
        0 < σ_neg * LinearMap.det B.linear)) ∧
    (∃ r_aff : R3 →ᵃ[ℝ] ℝ, Set.EqOn ρ_init r_aff (polyCellSet (ch σ))) ∧
    ((∀ z ∈ polyCellSet (ch σ), Φ_init z 0 ≤ c_slice) ∨
     (∀ z ∈ polyCellSet (ch σ), c_slice ≤ Φ_init z 0)) ∧
    ((∀ z ∈ polyCellSet (ch σ), Φ_init z 0 ≤ -c_slice) ∨
     (∀ z ∈ polyCellSet (ch σ), -c_slice ≤ Φ_init z 0)) ∧
    ((∀ z ∈ polyCellSet (ch σ), Φ_init z 0 ≤ c_slice - (1 / 4 : ℝ) * δ_x) ∨
     (∀ z ∈ polyCellSet (ch σ), c_slice - (1 / 4 : ℝ) * δ_x ≤ Φ_init z 0)) ∧
    ((∀ z ∈ polyCellSet (ch σ), Φ_init z 0 ≤ -(c_slice - (1 / 4 : ℝ) * δ_x)) ∨
     (∀ z ∈ polyCellSet (ch σ), -(c_slice - (1 / 4 : ℝ) * δ_x) ≤ Φ_init z 0)) ∧
    ((∀ z ∈ polyCellSet (ch σ), ρ_init z ≤ r₀ - (1 / 2 : ℝ) * δ_r) ∨
     (∀ z ∈ polyCellSet (ch σ), r₀ - (1 / 2 : ℝ) * δ_r ≤ ρ_init z)) ∧
    ((∀ z ∈ polyCellSet (ch σ), ρ_init z ≤ r₀ + (1 / 2 : ℝ) * δ_r) ∨
     (∀ z ∈ polyCellSet (ch σ), r₀ + (1 / 2 : ℝ) * δ_r ≤ ρ_init z)) ∧
    ((∀ z ∈ polyCellSet (ch σ), Φ_init z 1 - p.1 ≤ Φ_init z 2 - p.2) ∨
     (∀ z ∈ polyCellSet (ch σ), Φ_init z 2 - p.2 ≤ Φ_init z 1 - p.1)) ∧
    ((∀ z ∈ polyCellSet (ch σ), Φ_init z 1 - p.1 ≤ -(Φ_init z 2 - p.2)) ∨
     (∀ z ∈ polyCellSet (ch σ), -(Φ_init z 2 - p.2) ≤ Φ_init z 1 - p.1)) ∧
    (σ ∈ sigs_int ↔
      ∀ z ∈ polyCellSet (ch σ), |Φ_init z 0| ≤ c_slice ∧ |ρ_init z - r₀| ≤ (1 / 2 : ℝ) * δ_r))

open Classical in
noncomputable def tbpGridPts (ts : List ℝ) (a b : ℝ) : List ℝ :=
  let G₂ : Finset ℝ :=
    ts.toFinset ∪ ts.toFinset.image (· + 1) ∪ ts.toFinset.image (· + 2)
  ((G₂.filter (fun t => a ≤ t ∧ t ≤ b)) ∪ ({a, b} : Finset ℝ)).sort (· ≤ ·)


noncomputable def chainCross (C : List (ℝ × ℝ)) (x : ℝ × ℝ) : ℤ :=
  ((List.finRange (C.length - 1)).map (fun i =>
    edgeCrossInt
      (C[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
      (C[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) x)).sum


noncomputable def cut2cwSubSegPts (A B : ℝ × ℝ) (S : ℕ) : List (ℝ × ℝ) :=
  (List.finRange S).map fun r =>
    let α : ℝ := (r.val : ℝ) / (S : ℝ)
    (1 - α) • A + α • B


noncomputable def cut2cwRimVerts2D {n N₂ : ℕ} (p₀ : ℝ × ℝ) (us : List (Fin N₂))
    (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ) (pVertZOf : Fin n → ℝ)
    (wChainInt : Fin N₂ → List (Fin n)) (wChainBdry : Fin N₂ → List (Fin n))
    (bChain : List (Fin n)) (isInt : Bool) : List (ℝ × ℝ) :=
  let k := us.length
  if isInt then
    (List.finRange k).flatMap (fun i =>
      let prev := (i.val + k - 1) % k
      let next := (i.val + 1) % k
      let v := us[i.val]'i.isLt
      let A := Q.getD prev p₀
      let B := Q.getD i.val p₀
      let C := Q.getD next p₀
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZOf v)
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m := (wChainInt v).length
      cut2cwSubSegPts c_R m_B m ++ cut2cwSubSegPts m_B c_L m)
  else
    if hk : 3 ≤ k then
      let u₀ := us[0]'(by omega)
      let u_last := us[k - 1]'(by omega)
      let B₀ := Q.getD 0 p₀
      let C₀ := Q.getD 1 p₀
      let m_lid₀ : ℝ × ℝ := (((p₀.1 + B₀.1) / 2), mBotZOf u₀)
      let c₀ := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀
      let S₀ := 2 * (wChainBdry u₀).length - 1
      let piece1 := cut2cwSubSegPts m_lid₀ c₀ S₀
      let piece2 := (List.finRange (k - 2)).flatMap (fun j =>
        let idx := j.val + 1
        let v := us[idx]'(by omega)
        let A := Q.getD (idx - 1) p₀
        let B := Q.getD idx p₀
        let C := Q.getD (idx + 1) p₀
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZOf v)
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m := (wChainInt v).length
        cut2cwSubSegPts c_R m_B m ++ cut2cwSubSegPts m_B c_L m)
      let A_last := Q.getD (k - 2) p₀
      let B_last := Q.getD (k - 1) p₀
      let c_last := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A_last + (1 / 3 : ℝ) • B_last
      let m_lid_last : ℝ × ℝ := (((p₀.1 + B_last.1) / 2), mBotZOf u_last)
      let S_last := 2 * (wChainBdry u_last).length - 1
      let piece3 := cut2cwSubSegPts c_last m_lid_last S_last ++ [m_lid_last]
      let rev := bChain.reverse
      let piece4 := (List.finRange rev.length).flatMap (fun r =>
        let w_r := rev[r.val]'r.isLt
        let P_r : ℝ × ℝ := (p₀.1, pVertZOf w_r)
        if hr : r.val + 1 < rev.length then
          let P_nxt : ℝ × ℝ := (p₀.1, pVertZOf (rev[r.val + 1]'hr))
          [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
        else
          [P_r])
      piece1 ++ piece2 ++ piece3 ++ piece4
    else []


noncomputable def cut2cwLidSectorsP0 {N₂ : ℕ} (p₀ : ℝ × ℝ) (us : List (Fin N₂))
    (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ) (isInt : Bool) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  let k := us.length
  (List.finRange k).flatMap (fun i =>
    if isInt = true ∨ i.val + 1 < k then
      let next := (i.val + 1) % k
      let v_B := us[i.val]'i.isLt
      let v_C := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let B := Q.getD i.val p₀
      let C := Q.getD next p₀
      let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m_B1 : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZOf v_B)
      let m_C1 : ℝ × ℝ := (((p₀.1 + C.1) / 2), mBotZOf v_C)
      [(p₀, m_B1, c_T), (p₀, c_T, m_C1)]
    else [])


def cut2cwLidSetP0 {N₂ : ℕ} (p₀ : ℝ × ℝ) (us : List (Fin N₂))
    (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ) (isInt : Bool) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ S ∈ cut2cwLidSectorsP0 p₀ us Q mBotZOf isInt, q ∈ triHull2D S}


noncomputable def cut2cwPolyLoop2D (P : List (ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  if h : P.length = 0 then (0, 0)
  else
    let M : ℕ := P.length
    let s : ℝ := (M : ℝ) * (t - (Int.floor t : ℝ))
    let k : ℕ := min (M - 1) (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    have hk0 : k < M := by omega
    have hk1 : (k + 1) % M < M := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
    (1 - α) • (P[k]'hk0) + α • (P[(k + 1) % M]'hk1)


def cut2cwStarSectors (q_ctr : ℝ × ℝ) (P_rim : List (ℝ × ℝ)) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  (List.finRange P_rim.length).map fun r =>
    (q_ctr, P_rim[r.val]'r.isLt,
     P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))


noncomputable def cut2cwStarGaugeAux (q_ctr : ℝ × ℝ) (q : ℝ × ℝ) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ
  | [] => 0
  | [S] =>
      let D := det2D (S.2.1 - q_ctr) (S.2.2 - q_ctr)
      (det2D (q - q_ctr) (S.2.2 - q_ctr) + det2D (S.2.1 - q_ctr) (q - q_ctr)) / D
  | S :: rest =>
      letI := Classical.propDecidable
      if 0 ≤ det2D (q - q_ctr) (S.2.2 - q_ctr) ∧ 0 ≤ det2D (S.2.1 - q_ctr) (q - q_ctr) then
        let D := det2D (S.2.1 - q_ctr) (S.2.2 - q_ctr)
        (det2D (q - q_ctr) (S.2.2 - q_ctr) + det2D (S.2.1 - q_ctr) (q - q_ctr)) / D
      else
        cut2cwStarGaugeAux q_ctr q rest


noncomputable def cut2cwStarGauge (q_ctr : ℝ × ℝ) (P_rim : List (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ :=
  cut2cwStarGaugeAux q_ctr q (cut2cwStarSectors q_ctr P_rim)


noncomputable def cut2cwTetBary (T : Tet3) (x : R3) : Fin 4 → ℝ :=
  ![tetDet (x, T.2.1, T.2.2.1, T.2.2.2) / tetDet T,
    tetDet (T.1, x, T.2.2.1, T.2.2.2) / tetDet T,
    tetDet (T.1, T.2.1, x, T.2.2.2) / tetDet T,
    tetDet (T.1, T.2.1, T.2.2.1, x) / tetDet T]


noncomputable def cut2cwTetAffEval {n : ℕ} (T : Tet3) (W : Fin 4 → (Fin n → ℝ)) (x : R3) :
    Fin n → ℝ :=
  ∑ j : Fin 4, cut2cwTetBary T x j • W j


abbrev Cut2CWTetRec (n : ℕ) : Type := Tet3 × (Fin 4 → (Fin n → ℝ))


noncomputable def cut2cwWallRecords {n N₂ : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (C'₂ : Finset (Fin n)) (v_u : Fin n) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin n)
    (us : List (Fin N₂)) (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
    (tChainInt : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainInt : Fin N₂ → List (Fin n))
    (tChainBdry : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainBdry : Fin N₂ → List (Fin n))
    (isInt : Bool) : List (Cut2CWTetRec n) :=
  let k := us.length
  let O₀ := cut2cMkColPt 0 p₀
  let b_u := simpBarycenter n {v_u}
  (List.finRange k).flatMap (fun i =>
    let prev := (i.val + k - 1) % k
    let next := (i.val + 1) % k
    let v := us[i.val]'i.isLt
    let B := Q.getD i.val p₀
    let m₀_2d := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
    let m₁_2d : ℝ × ℝ := (m₀_2d.1, mBotZOf v)
    let M₀ := cut2cMkColPt 0 m₀_2d
    let b_e := simpBarycenter n {v_u, vMap v}
    let recs_R : List (Cut2CWTetRec n) :=
      if isInt = true ∨ 0 < i.val then
        let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let A := Q.getD prev p₀
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let rim_R :=
          if isInt = false ∧ i.val = k - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
          else
            ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
              ((wChainInt v).length + 1)).reverse
        let b_fR := simpBarycenter n {v_u, vMap v, vMap y_R}
        let b_lastR := cut2cFlagPt n h' c₁ δ C'₂ (rim_R.getLastD {v_u, vMap v, vMap y_R})
        let S_R := rim_R.length - 1
        ((O₀, M₀, cut2cMkColPt 0 c_R, cut2cMkColPt 1 c_R), ![b_u, b_e, b_fR, b_lastR]) ::
        (List.finRange S_R).map (fun r =>
          let s₀ : ℝ := (r.val : ℝ) / (S_R : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_R : ℝ)
          let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_R)
          let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_R)
          let w₀ := cut2cFlagPt n h' c₁ δ C'₂ (rim_R[r.val]'(by have := r.isLt; omega))
          let w₁ := cut2cFlagPt n h' c₁ δ C'₂ (rim_R[r.val + 1]'(by have := r.isLt; omega))
          ((O₀, M₀, Q₁, Q₀), ![b_u, b_e, w₁, w₀]))
      else []
    let recs_L : List (Cut2CWTetRec n) :=
      if isInt = true ∨ i.val + 1 < k then
        let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let C := Q.getD next p₀
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let rim_L :=
          if isInt = false ∧ i.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
          else
            (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
              (wChainInt v).length
        let b_fL := simpBarycenter n {v_u, vMap v, vMap y_L}
        let b_lastL := cut2cFlagPt n h' c₁ δ C'₂ (rim_L.getLastD {v_u, vMap v, vMap y_L})
        let S_L := rim_L.length - 1
        ((O₀, M₀, cut2cMkColPt 1 c_L, cut2cMkColPt 0 c_L), ![b_u, b_e, b_lastL, b_fL]) ::
        (List.finRange S_L).map (fun r =>
          let s₀ : ℝ := (r.val : ℝ) / (S_L : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_L : ℝ)
          let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_L)
          let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_L)
          let w₀ := cut2cFlagPt n h' c₁ δ C'₂ (rim_L[r.val]'(by have := r.isLt; omega))
          let w₁ := cut2cFlagPt n h' c₁ δ C'₂ (rim_L[r.val + 1]'(by have := r.isLt; omega))
          ((O₀, M₀, Q₀, Q₁), ![b_u, b_e, w₀, w₁]))
      else []
    recs_R ++ recs_L)


def cut2cwLidConeSet (p₀ : ℝ × ℝ) (D_lid : Set (ℝ × ℝ)) : Set R3 :=
  {x : R3 | x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
    ((x 1 = 0 ∧ cut2cProj02 x = p₀) ∨
     (0 < x 1 ∧ p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀) ∈ D_lid))}


noncomputable def cut2cwLidEval {n : ℕ} (v_u : Fin n) (p₀ : ℝ × ℝ)
    (Ψ_lid : ℝ × ℝ → (Fin n → ℝ)) (x : R3) : Fin n → ℝ :=
  letI := Classical.propDecidable
  if x 1 ≤ 0 then simpBarycenter n {v_u}
  else
    (1 - x 1) • simpBarycenter n {v_u} +
      (x 1) • Ψ_lid (p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀))


noncomputable def cut2cwWallEvalAux {n : ℕ} (v_u : Fin n) (x : R3) :
    List (Cut2CWTetRec n) → (Fin n → ℝ)
  | [] => simpBarycenter n {v_u}
  | [rec] => cut2cwTetAffEval rec.1 rec.2 x
  | rec :: rest =>
      letI := Classical.propDecidable
      if x ∈ polyCellSet (tetCell rec.1) then cut2cwTetAffEval rec.1 rec.2 x
      else cut2cwWallEvalAux v_u x rest


noncomputable def cut2cwCupMap {n : ℕ} (v_u : Fin n) (p₀ : ℝ × ℝ)
    (D_lid : Set (ℝ × ℝ)) (Ψ_lid : ℝ × ℝ → (Fin n → ℝ))
    (wallRecs : List (Cut2CWTetRec n)) (x : R3) : Fin n → ℝ :=
  letI := Classical.propDecidable
  if x ∈ cut2cwLidConeSet p₀ D_lid then cut2cwLidEval v_u p₀ Ψ_lid x
  else cut2cwWallEvalAux v_u x wallRecs


noncomputable def cut2cwCupTets {n : ℕ} (p₀ : ℝ × ℝ)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (wallRecs : List (Cut2CWTetRec n)) : List Tet3 :=
  let O₀ := cut2cMkColPt 0 p₀
  lidTris2D.map (fun d =>
    (O₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1)) ++
  wallRecs.map Prod.fst


noncomputable def cut2cwTauExt {n : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (C'₂ : Finset (Fin n)) (z : Fin n → ℝ) : ℝ :=
  ∑ w ∈ Finset.univ \ C'₂, z w * (|h' w - c₁| / δ)

def IsLatticePA4Vec (F : R3 × ℝ → R3 × ℝ) : Prop :=
  (∀ i : Fin 3, IsLatticePA4 (fun q => (F q).1 i)) ∧
  IsLatticePA4 (fun q => (F q).2)


def annBlister4 (M T : Set R3) (Φ : R3 → ℝ) : Set (R3 × ℝ) :=
  (M ×ˢ {(0 : ℝ)}) ∪ {q : R3 × ℝ | q.1 ∈ T ∧ 0 ≤ q.2 ∧ q.2 ≤ Φ q.1}


def ValidAnnBdryChart4D (M O_sup T : Set R3) (ch : AnnBdryChart4D) : Prop :=
  0 < ch.ρ ∧
  let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - ch.y₀ i| ≤ ch.ρ}
  let V : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - ch.y₀ i| < ch.ρ}
  U ⊆ O_sup ∧
  IsPLHomeoOn (closedCube3 1) U ch.φ_ext ch.φ_inv_ext ∧
  ch.φ_ext 0 = ch.y₀ ∧
  ch.φ_ext '' openCube3 1 = V ∧
  U ∩ M = ch.φ_ext '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} ∧
  (∀ x ∈ openCube3 1, 0 < x 2 → ch.φ_ext x ∈ interior M) ∧
  (∀ x ∈ closedCube3 1, x 2 = 0 → ch.φ_ext x ∈ T) ∧
  (∀ i : Fin 3, IsLatticePA4 (fun q => ch.φ_ext q.1 i)) ∧
  (∀ i : Fin 3, IsLatticePA4 (fun q => ch.φ_inv_ext q.1 i)) ∧
  IsLatticePA4 (fun q => ch.hat q.1) ∧
  (∀ y : R3, 0 ≤ ch.hat y ∧ ch.hat y ≤ 1 / 2) ∧
  (∀ y : R3, y ∉ V → ch.hat y = 0) ∧
  (∀ b ∈ T, 0 < ch.hat b →
    b ∈ V ∧ max (|ch.φ_inv_ext b 0|) (|ch.φ_inv_ext b 1|) < 3 / 4 ∧ ch.φ_inv_ext b 2 = 0)

def IsLocalCombMan3 (M : Set R3) (K : CombMan3) : Prop :=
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
  Set.MapsTo K.geomMap K.carrier M ∧
  (∀ f ∈ K.oldBdry, K.isBdryFace f ∧ K.geomMap '' (simplexCarrier K.n f) ⊆ M \ interior M)


def combManSimps (M : CombMan3) : Finset (Finset (Fin M.n)) :=
  M.tets.toFinset.biUnion (fun t => (tetFinset t).powerset.erase ∅)


def IsCombFlag4 {n : ℕ} (F : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) : Prop :=
  F.1.card = 1 ∧ F.2.1.card = 2 ∧ F.2.2.1.card = 3 ∧ F.2.2.2.card = 4 ∧
  F.1 ⊆ F.2.1 ∧ F.2.1 ⊆ F.2.2.1 ∧ F.2.2.1 ⊆ F.2.2.2


noncomputable def combSd (M : CombMan3) : CombMan3 :=
  let S_all := combManSimps M
  let eV : ↥S_all ≃ Fin S_all.card := S_all.equivFin
  let pos : Fin S_all.card → R3 := fun v => M.geomMap (simpBarycenter M.n (eV.symm v).1)
  let flagsOfTet (s₄ : Finset (Fin M.n)) :
      Finset (Finset (Fin M.n) × Finset (Fin M.n) × Finset (Fin M.n) × Finset (Fin M.n)) :=
    @Finset.filter _ IsCombFlag4 (Classical.decPred _)
      (s₄.powerset ×ˢ (s₄.powerset ×ˢ (s₄.powerset ×ˢ {s₄})))
  let allFlags := M.tets.toFinset.biUnion (fun t => flagsOfTet (tetFinset t))
  let mkTet : {F // F ∈ allFlags} →
      Fin S_all.card × Fin S_all.card × Fin S_all.card × Fin S_all.card := fun ⟨F, hF⟩ =>
    have hMem : ∃ t ∈ M.tets, F ∈ flagsOfTet (tetFinset t) := by
      simpa only [allFlags, Finset.mem_biUnion, List.mem_toFinset] using hF
    have hSub : ∀ s : Finset (Fin M.n), s.Nonempty → s ⊆ F.2.2.2 → s ∈ S_all := by
      intro s hs hsub
      rcases hMem with ⟨t, ht, hFt⟩
      have hF4 : F.2.2.2 = tetFinset t := by
        simp only [flagsOfTet, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hFt
        exact hFt.1.2.2.2
      rw [hF4] at hsub
      exact Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hs, Finset.mem_powerset.mpr hsub⟩⟩
    have hIsF : IsCombFlag4 F := by
      rcases hMem with ⟨t, _, hFt⟩
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFt).2
    have hCard1 : F.1.card = 1 := hIsF.1
    have hCard2 : F.2.1.card = 2 := hIsF.2.1
    have hCard3 : F.2.2.1.card = 3 := hIsF.2.2.1
    have hCard4 : F.2.2.2.card = 4 := hIsF.2.2.2.1
    have h0 : F.1 ∈ S_all := hSub F.1 (Finset.card_pos.mp (by omega))
      (Finset.Subset.trans hIsF.2.2.2.2.1 (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2))
    have h1 : F.2.1 ∈ S_all := hSub F.2.1 (Finset.card_pos.mp (by omega))
      (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2)
    have h2 : F.2.2.1 ∈ S_all := hSub F.2.2.1 (Finset.card_pos.mp (by omega)) hIsF.2.2.2.2.2.2
    have h3 : F.2.2.2 ∈ S_all := hSub F.2.2.2 (Finset.card_pos.mp (by omega)) Finset.Subset.rfl
    let v₀ := eV ⟨F.1, h0⟩
    let v₁ := eV ⟨F.2.1, h1⟩
    let v₂ := eV ⟨F.2.2.1, h2⟩
    let v₃ := eV ⟨F.2.2.2, h3⟩
    if @decide (0 < det3Vec (pos v₁ - pos v₀) (pos v₂ - pos v₀) (pos v₃ - pos v₀))
        (Classical.propDecidable _) then
      (v₀, v₁, v₂, v₃)
    else
      (v₀, v₂, v₁, v₃)
  let tets := allFlags.attach.toList.map mkTet
  let rawK : CombMan3 := { n := S_all.card, pos := pos, tets := tets, oldBdry := [] }
  let oldBdry := ((Finset.univ : Finset (Finset (Fin S_all.card))).filter
    (fun f => @decide (rawK.isBdryFace f) (Classical.propDecidable _))).toList
  { rawK with oldBdry := oldBdry }


noncomputable def sdTiltTheta (Φ_step : R3 → R3) (ℓ_a ℓ_b : ℝ) (z : R3) : ℝ :=
  max (0 : ℝ) (min 1 ((ℓ_b - |Φ_step z 0|) / (ℓ_b - ℓ_a)))


noncomputable def sdTiltPsi (Φ_step : R3 → R3) (p : ℝ × ℝ)
    (r₀ ℓ_a ℓ_b η₀ f₂_val : ℝ) (z : R3) : ℝ :=
  let ρ := max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
  let f₁ := min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_val) (|ρ - r₀| / (2 * η₀))
  min 1 (max (f₁ - sdTiltTheta Φ_step ℓ_a ℓ_b z) f₂_val)


noncomputable def sdComparisonPlanes (a₀ a_θ a_r : R3 × ℝ) : List (R3 × ℝ) :=
  [((1 / 2 : ℝ) • a₀.1 - a_r.1, a_r.2 - ((3 / 4 : ℝ) + (1 / 2 : ℝ) * a₀.2)),
   ((-1 / 2 : ℝ) • a₀.1 - a_θ.1, -(3 / 4 : ℝ) + (1 / 2 : ℝ) * a₀.2 + a_θ.2),
   (a_r.1 - a_θ.1 - a₀.1, a₀.2 + a_θ.2 - a_r.2),
   ((1 / 2 : ℝ) • a₀.1 - a_θ.1, (1 / 4 : ℝ) - (1 / 2 : ℝ) * a₀.2 + a_θ.2),
   (a_r.1 - a_θ.1, 1 - a_r.2 + a_θ.2)]


noncomputable def sdSubCellsOfTet (T : Tet3) (a₀ a_θ a_r : R3 × ℝ) : List PolyCell3 :=
  let cPlanes := (sdComparisonPlanes a₀ a_θ a_r).filter
    (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))
  ((allBoolLists cPlanes.length).map (fun σ =>
    tetCell T ++ List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) cPlanes σ)).filter
      (fun H => @decide (interior (polyCellSet H)).Nonempty (Classical.propDecidable _))


def IsSd2CoreSlitBundle
    (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
    (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
    (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
    (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
    (cells_core cells_MK : List PolyCell3)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                    Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
    (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ) : Prop :=
  let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
  let U_win : Set R3 :=
    {z : R3 | z ∈ interior Y_m ∧ |Φ_step z 0| < ℓ₁' ∧ |ρ_step z - r₀| < δ_r - (11 / 8 : ℝ) * μ_r}
  let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
  let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
  let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}
  let K₁ : CombMan3 := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) :=
    Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  c_shell ∈ Set.Ioo (δ_r - (11 / 8 : ℝ) * μ_r) (δ_r - (10 / 8 : ℝ) * μ_r) ∧
  c_slit ∈ Set.Ioo (15 / 32 : ℝ) (17 / 32) ∧
  0 < η₀ ∧ 2 * c_slit * η₀ < δ_r - (15 / 8 : ℝ) * μ_r ∧
  0 < R_box ∧ Y_m ⊆ openCube3 R_box ∧
  (ε_top = 1 ∨ ε_top = -1) ∧ (ε_bot = 1 ∨ ε_bot = -1) ∧
  IsLocalCombMan3 W_core K₀ ∧
  Set.InjOn K₀.geomMap K₀.carrier ∧
  K₀.geomMap '' K₀.carrier = W_core ∧
  K₀.geomMap '' K₀.bdryCarrier = W_core \ interior W_core ∧
  (∀ f : Finset (Fin K₀.n), f ∈ K₀.oldBdry ↔ K₀.isBdryFace f) ∧
  (∀ s ∈ combManSimps K₀,
    (∃ f_b ∈ K₀.oldBdry, s ⊆ f_b) ↔ ∀ v ∈ s, K₀.pos v ∈ W_core \ interior W_core) ∧
  IsLocalCombMan3 W_core K₁ ∧
  Set.InjOn K₁.geomMap K₁.carrier ∧
  K₁.geomMap '' K₁.carrier = W_core ∧
  K₁.geomMap '' K₁.bdryCarrier = W_core \ interior W_core ∧
  (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) ∧
  (∀ v ∈ V_S₀, K₀.pos v ∈ W_core \ interior W_core ↔ |Φ_step (K₀.pos v) 0| = ℓ₂) ∧
  (∀ s ∈ combManSimps K₀, s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core) ∧
  IsOrientedTriSurf2 (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) ∧
  annSurfCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) = F_core ∧
  annNegTwoChi (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) = annNegTwoChi K ∧
  (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
    (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) ∧
  (∀ τ ∈ S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
    ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
      t₀ ∈ K₀.tets ∧ dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn ∧
      ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ ∧
        0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                          (K₀.pos τ.2.2 - K₀.pos τ.1)) ∧
  (∀ s ∈ combManSimps K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
    (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) ∧
  (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
    s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) ∧
  (∀ v ∈ V_S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
    let lkTris_sgn := (K₀.tets.filter (fun t =>
      @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
        (Classical.propDecidable _))).map (fun t => tetFinset t \ {v})
    IsSimpleGraphConn (surf2Verts K₀.n lkTris_sgn) lkTris_sgn) ∧
  (∀ u ∈ Finset.univ \ V_S₁,
    let z := K₁.pos u
    ℓ_a ≤ |Φ_step z 0| → 4 * η₀ ≤ |ρ_step z - r₀| ∧
      ((u ∈ Finset.univ.filter (fun w => ((eV₁.symm w).1 ∩ V_S₀).Nonempty) ∧ ℓ_a ≤ Φ_step z 0) →
        0 < sideOfSimp (eV₁.symm u).1 * ε_top * (ρ_step z - r₀)) ∧
      ((u ∈ Finset.univ.filter (fun w => ((eV₁.symm w).1 ∩ V_S₀).Nonempty) ∧ Φ_step z 0 ≤ -ℓ_a) →
        0 < sideOfSimp (eV₁.symm u).1 * ε_bot * (ρ_step z - r₀))) ∧
  ContinuousOn f₂_fn W_core ∧
  (∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) = ∑ u ∈ Finset.univ \ V_S₁, w u) ∧
  (∀ y ∈ W_core, Ψ_K y = sdTiltPsi Φ_step p r₀ ℓ_a ℓ_b η₀ (f₂_fn y) y) ∧
  ContinuousOn Ψ_K W_core ∧
  (∀ y ∈ W_core, 0 ≤ f₂_fn y ∧ f₂_fn y ≤ Ψ_K y ∧ Ψ_K y ≤ 1) ∧
  (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) ∧
  (∀ z ∈ W_core, δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀| → Ψ_K z = 1) ∧
  (∀ y ∈ W_core, ℓ_b ≤ |Φ_step y 0| → h_tilde (Φ_step y) = y) ∧
  (∀ y ∈ W_core, Ψ_K y = c_slit →
    y ∉ interior M_K ∧ (y ∈ W_core \ interior W_core ↔ |Φ_step y 0| = ℓ₂)) ∧
  (∀ x : R3, ℓ_b ≤ |x 0| → |x 0| ≤ ℓ₂ → |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
    h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x ∧
    (Ψ_K (h_tilde x) = min 1
      (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x))
           (|max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| / (2 * η₀))))) ∧
  ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} ∧
  (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) ∧
  (∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
    let y := K₁.geomMap w
    Ψ_K y ≤ 3 / 4 →
      ∀ u ∈ tetFinset t₁ \ V_S₁, 0 < w u → Φ_bic y = sideOfSimp (eV₁.symm u).1 * Ψ_K y) ∧
  cells_core = K₁.tets.flatMap cellsOfTet₁ ∧
  IsPolyCellPartition W_core cells_core ∧
  (∀ t₁ ∈ K₁.tets,
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    0 < tetDet T ∧
    ((∀ y ∈ polyCellSet (tetCell T), 0 ≤ ρ_step y - r₀) ∨
     (∀ y ∈ polyCellSet (tetCell T), ρ_step y - r₀ ≤ 0)) ∧
    ((∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ -ℓ_a) ∨
     (∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_a) ∨
     (∀ y ∈ polyCellSet (tetCell T), ℓ_a ≤ Φ_step y 0)) ∧
    IsPolyCellPartition (polyCellSet (tetCell T)) (cellsOfTet₁ t₁) ∧
    (∃ a₀ a_θ a_r : R3 × ℝ,
      cellsOfTet₁ t₁ = sdSubCellsOfTet T a₀ a_θ a_r ∧
      (∀ y ∈ polyCellSet (tetCell T),
        f₂_fn y = inner ℝ a₀.1 y + a₀.2 ∧
        sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ a_θ.1 y + a_θ.2 ∧
        |ρ_step y - r₀| / (2 * η₀) = inner ℝ a_r.1 y + a_r.2) ∧
      ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
        |sdTiltTheta Φ_step ℓ_a ℓ_b y₁ - sdTiltTheta Φ_step ℓ_a ℓ_b y₂| ≤ 1 / 5) ∧
    (∀ H ∈ cellsOfTet₁ t₁,
      (∃ y₀ ∈ polyCellSet H, Ψ_K y₀ < 1) →
      ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) →
      ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
      ∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁),
        (3 / 10 : ℝ) ≤ inner ℝ w (q₁ - q₀))) ∧
  (∀ H ∈ cells_core,
    polyCellSet H ⊆ closedCube3 R_box ∧
    (∀ q ∈ H, q.1 ≠ 0) ∧
    (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet H)) ∧
    ((∀ y ∈ polyCellSet H, |Φ_step y 0| ≤ ℓ_b) ∨
     ((∀ y ∈ polyCellSet H, ℓ_b ≤ |Φ_step y 0|) ∧
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' polyCellSet H))) ∧
    (∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
    (∀ q₁ ∈ H, ∀ q₂ ∈ H, ∀ q₃ ∈ H,
      det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 →
      pullbackSolve3 q₁ q₂ q₃ ∈ polyCellSet H →
      Ψ_K (pullbackSolve3 q₁ q₂ q₃) ≠ c_slit)) ∧
  IsCompact M_K ∧
  IsPolyCellPartition M_K cells_MK ∧
  IsGlobalPA G₁ ∧
  (∀ y ∈ W_core, G₁ y = -Ψ_K y) ∧
  HasCubeGridPlanes planes_1 R_box 1 ∧
  (∃ cells_G₁ : List PolyCell3, IsPolyCellPartition Set.univ cells_G₁ ∧
    (∀ H ∈ cells_G₁, (∃ w c, ∀ x ∈ polyCellSet H, G₁ x = inner ℝ w x + c) ∧
      ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_1)) ∧
  (∀ ν ∈ arrRealizable planes_1 R_box, arrRank planes_1 ν = 0 →
    G₁ (arrBary planes_1 R_box ν) ≠ -c_slit) ∧
  HasCubeGridPlanes planes_2 R_box 1 ∧
  (∃ cells_G₂ : List PolyCell3, IsPolyCellPartition Set.univ cells_G₂ ∧
    (∀ H ∈ cells_G₂, (∃ w c, ∀ x ∈ polyCellSet H, |ρ_step x - r₀| = inner ℝ w x + c) ∧
      ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_2)) ∧
  (∀ ν ∈ arrRealizable planes_2 R_box, arrRank planes_2 ν = 0 →
    |ρ_step (arrBary planes_2 R_box ν) - r₀| ≠ c_shell) ∧
  ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} ∧
  Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} F_core ∧
  (∀ q ∈ F_core, π₀ q = q) ∧
  (∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) < 1 →
    π₀ (K₁.geomMap w) =
      K₁.geomMap (fun u => if u ∈ V_S₁ then w u / (1 - f₂_fn (K₁.geomMap w)) else 0)) ∧
  ContinuousOn ρ_out (W_core \ F_core) ∧
  Set.MapsTo ρ_out (W_core \ F_core) M_K ∧
  (∀ y ∈ M_K, ρ_out y = y) ∧
  (∀ y ∈ U_win, Ψ_K y ≤ c_slit → 0 < Φ_bic y →
    ρ_out y ∈ U_win ∧ Ψ_K (ρ_out y) = c_slit ∧ Φ_bic (ρ_out y) = c_slit ∧ π₀ (ρ_out y) = π₀ y) ∧
  (∀ y ∈ U_win, Ψ_K y ≤ c_slit → Φ_bic y < 0 →
    ρ_out y ∈ U_win ∧ Ψ_K (ρ_out y) = c_slit ∧ Φ_bic (ρ_out y) = -c_slit ∧ π₀ (ρ_out y) = π₀ y)

def caps_IsConfSurf2 (S : List AnnTri3) : Prop :=
  S.Nodup ∧
  (annDirEdges S).Nodup ∧
  (∀ t ∈ S, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
  (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
    ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ≠ {t₂.1, t₂.2.1, t₂.2.2}) ∧
  (∀ t₁ ∈ S, ∀ t₂ ∈ S,
    annTriSet t₁ ∩ annTriSet t₂ =
      convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)))


noncomputable def caps_triPolyCell3 (t : AnnTri3) : PolyCell3 :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  let n := crossR3 (b - a) (c - a)
  let w₁ := crossR3 n (b - a)
  let w₂ := crossR3 n (c - b)
  let w₃ := crossR3 n (a - c)
  [(n, inner ℝ n a), (-n, -inner ℝ n a),
   (-w₁, -inner ℝ w₁ a), (-w₂, -inner ℝ w₂ b), (-w₃, -inner ℝ w₃ c)]


noncomputable def caps_boxCupTris (x_rim x_cap : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) : List AnnTri3 :=
  let A00 := BraidClosure.mkR3 x_rim (p.1 - r₀) (p.2 - r₀)
  let A10 := BraidClosure.mkR3 x_rim (p.1 + r₀) (p.2 - r₀)
  let A11 := BraidClosure.mkR3 x_rim (p.1 + r₀) (p.2 + r₀)
  let A01 := BraidClosure.mkR3 x_rim (p.1 - r₀) (p.2 + r₀)
  let B00 := BraidClosure.mkR3 x_cap (p.1 - r₀) (p.2 - r₀)
  let B10 := BraidClosure.mkR3 x_cap (p.1 + r₀) (p.2 - r₀)
  let B11 := BraidClosure.mkR3 x_cap (p.1 + r₀) (p.2 + r₀)
  let B01 := BraidClosure.mkR3 x_cap (p.1 - r₀) (p.2 + r₀)
  [(B00, B10, B11), (B00, B11, B01),
   (A00, A10, B10), (A00, B10, B00),
   (A10, A11, B11), (A10, B11, B10),
   (A11, A01, B01), (A11, B01, B11),
   (A01, A00, B00), (A01, B00, B01)]


def caps_tailDomSet (c₁ c_cap : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) : Set R3 :=
  {u : R3 | c₁ ≤ |u 0| ∧ |u 0| ≤ c_cap ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} ∪
  {u : R3 | |u 0| = c_cap ∧ max (|u 1 - p.1|) (|u 2 - p.2|) ≤ r₀}

def IsCut2CLCombExcisionCore (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (vMap : Fin N₂ → Fin K'.n) : Prop :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ ∧
  IsFC1CombMan3 K' ∧
  Function.Injective vMap ∧
  (∀ d ∈ cut2eCycleDirEdges cyc₂_m,
    ∃ f_neg f_pos : Finset (Fin K'.n),
      K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
      (∀ z ∈ f_neg \ C'₂, h' z < c₁) ∧ (∀ z ∈ f_pos \ C'₂, c₁ < h' z)) ∧
  (∀ d ∈ cut2eCycleDirEdges cyc₂_p,
    ∃ f_neg f_pos : Finset (Fin K'.n),
      K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
      (∀ z ∈ f_neg \ C'₂, h' z < c₁) ∧ (∀ z ∈ f_pos \ C'₂, c₁ < h' z)) ∧
  (∀ u : Fin N₂, u ∉ cyc₂_m → u ∉ cyc₂_p →
    ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → vMap u ∉ f_b) ∧
  (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₂)) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₂ →
    (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
    ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
  (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₂ →
    (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
    ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
  (∀ τ ∈ tris₂,
    let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
    (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧ ∀ z ∈ zhTetFinset t_neg \ f, h' z < c₁) ∧
    (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧ ∀ z ∈ zhTetFinset t_pos \ f, c₁ < h' z)) ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
    ((∀ z ∈ zhTetFinset t \ C'₂, h' z < c₁) ∨
     (∀ z ∈ zhTetFinset t \ C'₂, c₁ < h' z)))


open Classical in
noncomputable def cut2clHemiTris (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) :
    List (Finset (Fin K'.n)) :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  (K'.tets.filter (fun t =>
    decide (vMap u ∈ zhTetFinset t ∧ ∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w))).map
    (fun t => zhTetFinset t \ {vMap u})


open Classical in
def IsCut2CLHemiLinkSpec (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    {N₂ : ℕ} (cyc₂_m cyc₂_p : List (Fin N₂)) (vMap : Fin N₂ → Fin K'.n)
    (u : Fin N₂) (b : Bool) (us : List (Fin N₂)) : Prop :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
  let D_b : List (Finset (Fin K'.n)) := cut2clHemiTris K' h' c₁ vMap u b
  let V_int : Finset (Fin K'.n) := (surf2Verts K'.n D_b) \ B_u
  let E_α : Finset (Finset (Fin K'.n)) :=
    if u ∉ cyc₂_m ∧ u ∉ cyc₂_p then
      ((List.finRange us.length).map (fun i =>
        ({vMap (us[i.val]'i.isLt),
          vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
          Finset (Fin K'.n)))).toFinset
    else
      ((List.finRange (us.length - 1)).map (fun i =>
        ({vMap (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))),
          vMap (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))} :
          Finset (Fin K'.n)))).toFinset
  let E_bdryK : Finset (Finset (Fin K'.n)) :=
    (surf2Edges K'.n D_b).filter (fun e => ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e))
  D_b ≠ [] ∧
  D_b.Nodup ∧
  (∀ f ∈ D_b,
    f.card = 3 ∧ vMap u ∉ f ∧ ¬ (f ⊆ C'₂) ∧ ∀ z ∈ f \ C'₂, cut2cSidePred h' c₁ b z) ∧
  (∀ t ∈ K'.tets,
    (vMap u ∈ zhTetFinset t ∧ ∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) ↔
      (vMap u ∈ zhTetFinset t ∧ zhTetFinset t \ {vMap u} ∈ D_b)) ∧
  surf2Verts K'.n D_b ∩ C'₂ = B_u ∧
  B_u ⊆ surf2Verts K'.n D_b ∧
  B_u.card = us.length ∧
  (∀ w : Fin K'.n,
    w ∈ V_int ↔ (w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w ∧ ∃ f ∈ D_b, w ∈ f)) ∧
  E_α ⊆ surf2Edges K'.n D_b ∧
  (u ∉ cyc₂_m ∧ u ∉ cyc₂_p → E_α.card = us.length ∧ E_bdryK = ∅) ∧
  ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → E_α.card = us.length - 1) ∧
  (∀ e ∈ surf2Edges K'.n D_b, e ⊆ B_u ↔ e ∈ E_α) ∧
  surf2BdryEdges K'.n D_b = E_α ∪ E_bdryK ∧
  Disjoint E_α E_bdryK ∧
  (∀ e ∈ surf2Edges K'.n D_b,
    (e ∈ surf2BdryEdges K'.n D_b → (D_b.filter (fun f => decide (e ⊆ f))).length = 1) ∧
    (e ∉ surf2BdryEdges K'.n D_b → (D_b.filter (fun f => decide (e ⊆ f))).length = 2)) ∧
  ((surf2Verts K'.n D_b).card : ℤ) - ((surf2Edges K'.n D_b).card : ℤ) +
    (D_b.length : ℤ) = 1 ∧
  V_int.Nonempty ∧
  (∀ w₁ ∈ V_int, ∀ w₂ ∈ V_int,
    Relation.ReflTransGen
      (fun a c => a ∈ V_int ∧ c ∈ V_int ∧ ∃ f ∈ D_b, a ∈ f ∧ c ∈ f) w₁ w₂)

noncomputable def coreAffGrad (r_aff : R3 →ᵃ[ℝ] ℝ) : R3 :=
  BraidClosure.mkR3
    (r_aff.linear (BraidClosure.mkR3 1 0 0))
    (r_aff.linear (BraidClosure.mkR3 0 1 0))
    (r_aff.linear (BraidClosure.mkR3 0 0 1))


def IsActiveCoreTubeStarBundle
    (Φ_init : R3 → R3) (Y_m : Set R3)
    (c_slice : ℝ) (p : ℝ × ℝ) (c_rad R_box : ℝ)
    (planes : List (R3 × ℝ)) (sigs_int : List (List Bool))
    (stars : List (List Bool × R3 × List R3)) : Prop :=
  let ch := pullbackSignChamber R_box planes
  let ρ_init : R3 → ℝ := fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)
  let K_all := starsTriList stars
  (stars.map Prod.fst).Nodup ∧
  (∀ σ : List Bool, σ ∈ stars.map Prod.fst ↔
    σ ∈ sigs_int ∧ {z : R3 | z ∈ polyCellSet (ch σ) ∧ ρ_init z = c_rad}.Nonempty) ∧
  (∀ s ∈ stars,
    |Φ_init s.2.1 0| < c_slice ∧
    (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B (polyCellSet (ch s.1))) ∧
    ((∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 1 - p.1 = c_rad) ∨
     (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 1 - p.1 = -c_rad) ∨
     (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 2 - p.2 = c_rad) ∨
     (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 2 - p.2 = -c_rad)) ∧
    (∃ r_aff : R3 →ᵃ[ℝ] ℝ,
      Set.EqOn ρ_init r_aff (polyCellSet (ch s.1)) ∧
      IsSlicePolygonStar (ch s.1) (coreAffGrad r_aff) (c_rad - r_aff 0) 1 s.2.1 s.2.2)) ∧
  annSurfCarrier K_all =
    {z : R3 | z ∈ Y_m ∧ |Φ_init z 0| ≤ c_slice ∧ ρ_init z = c_rad} ∧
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
    ((q_b, q_a) ∈ annDirEdges K_all ↔ |Φ_init m 0| < c_slice))

noncomputable def ttbce_trapLine (z_L z_R a c z : ℝ) : ℝ :=
  let α := (z - z_L) / (z_R - z_L)
  (1 - α) * a + α * c


def ttbce_trapSetZT (z_L z_R u_lo u_hi v_lo v_hi : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | z_L ≤ q.1 ∧ q.1 ≤ z_R ∧
    ttbce_trapLine z_L z_R u_lo v_lo q.1 ≤ q.2 ∧
    q.2 ≤ ttbce_trapLine z_L z_R u_hi v_hi q.1}


def ttbce_prism3D (S : Set (ℝ × ℝ)) : Set R3 :=
  {x : R3 | (x 0, x 1) ∈ S ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}


noncomputable def ttbce_triPrismCell3 (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : PolyCell3 :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  let D := det2D (b - a) (c - a)
  let n₁ := BraidClosure.mkR3 (-(c.2 - a.2)) (c.1 - a.1) 0
  let r₁ := -(c.2 - a.2) * a.1 + (c.1 - a.1) * a.2
  let n₂ := BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0
  let r₂ := (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2
  let n₃ := -n₁ - n₂
  let r₃ := D - r₁ - r₂
  [(n₁, r₁), (n₂, r₂), (n₃, r₃),
   (BraidClosure.mkR3 0 0 (-1), 0),
   (BraidClosure.mkR3 0 0 1, 1)]

def sreCubeRimSet : Set R3 :=
  {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1}


def sreCubeCapSet (c₂ : ℝ) : Set R3 :=
  {x : R3 | x ∈ closedCube3 1 ∧ x 2 = c₂}


def sreCubeCapBdry (c₂ : ℝ) : Set R3 :=
  {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = c₂}


noncomputable def srePerimCoord (x : R3) : ℝ :=
  if x 0 = 1 ∧ x 1 < 1 then 1 + x 1
  else if x 1 = 1 ∧ -1 < x 0 then 3 - x 0
  else if x 0 = -1 ∧ -1 < x 1 then 5 - x 1
  else 7 + x 0


def sreRevCycle (L : List R3) : List R3 :=
  match L with
  | [] => []
  | x :: xs => x :: xs.reverse


def sreRevSurf (K : List AnnTri3) : List AnnTri3 :=
  K.map fun t => (t.1, t.2.2, t.2.1)


noncomputable def sreMidDoubledCycle (Q : List R3) : List R3 :=
  (List.finRange Q.length).flatMap fun i =>
    let a := Q[i.val]'i.isLt
    let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    [a, (1 / 2 : ℝ) • (a + b)]


noncomputable def sreBarySubdivTri (t : AnnTri3) : List AnnTri3 :=
  let p0 := t.1
  let p1 := t.2.1
  let p2 := t.2.2
  let c := triCentroid t
  let m01 := (1 / 2 : ℝ) • (p0 + p1)
  let m12 := (1 / 2 : ℝ) • (p1 + p2)
  let m20 := (1 / 2 : ℝ) • (p2 + p0)
  [(p0, m01, c), (m01, p1, c), (p1, m12, c), (m12, p2, c), (p2, m20, c), (m20, p0, c)]


noncomputable def sreBarySubdivSurf (K : List AnnTri3) : List AnnTri3 :=
  K.flatMap sreBarySubdivTri


def sreIsCapSeamEdges (E_Δ : R3 → R3) (c₂ : ℝ) (V_pin : List R3)
    (B_seam : List (R3 × R3)) : Prop :=
  B_seam.Nodup ∧
  (∀ e ∈ B_seam, ∃ u ∈ sreCubeCapBdry c₂, ∃ v ∈ sreCubeCapBdry c₂,
    u ≠ v ∧ segment ℝ u v ⊆ sreCubeCapBdry c₂ ∧
    e = (E_Δ u, E_Δ v) ∧ E_Δ '' segment ℝ u v = segment ℝ e.1 e.2) ∧
  {z : R3 | ∃ e ∈ B_seam, z ∈ segment ℝ e.1 e.2} = E_Δ '' sreCubeCapBdry c₂ ∧
  (∀ e₁ ∈ B_seam, ∀ e₂ ∈ B_seam, e₁ ≠ e₂ →
    ({e₁.1, e₁.2} : Set R3) ≠ {e₂.1, e₂.2} ∧
    segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 ⊆
      ({e₁.1, e₁.2} : Set R3) ∩ ({e₂.1, e₂.2} : Set R3)) ∧
  (∀ e₁ ∈ B_seam, ∀ e₂ ∈ B_seam,
    (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂)) ∧
  (∀ e ∈ B_seam, ∃ e' ∈ B_seam, e.2 = e'.1) ∧
  (∀ u ∈ V_pin, u ∈ sreCubeCapBdry c₂ → ∃ e ∈ B_seam, E_Δ u = e.1)

noncomputable def sleeveCornerRing (p : ℝ × ℝ) (x₀ r : ℝ) : Fin 4 → R3
  | ⟨0, _⟩ => BraidClosure.mkR3 x₀ (p.1 + r) (p.2 - r)
  | ⟨1, _⟩ => BraidClosure.mkR3 x₀ (p.1 + r) (p.2 + r)
  | ⟨2, _⟩ => BraidClosure.mkR3 x₀ (p.1 - r) (p.2 + r)
  | _      => BraidClosure.mkR3 x₀ (p.1 - r) (p.2 - r)


noncomputable def sleeveBandTris (R_lo R_hi : Fin 4 → R3) : List AnnTri3 :=
  (List.finRange 4).flatMap fun j =>
    let jn : Fin 4 := ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    [(R_lo j, R_lo jn, R_hi jn), (R_lo j, R_hi jn, R_hi j)]


noncomputable def buildSquareSleeve (p : ℝ × ℝ) (x_a r_a x_b r_b x_c r_c : ℝ) : List AnnTri3 :=
  sleeveBandTris (sleeveCornerRing p x_a r_a) (sleeveCornerRing p x_b r_b) ++
  sleeveBandTris (sleeveCornerRing p x_b r_b) (sleeveCornerRing p x_c r_c)


noncomputable def barySubdivTri (t : AnnTri3) : List AnnTri3 :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  let g : R3 := (1 / 3 : ℝ) • (a + b + c)
  let mab : R3 := (1 / 2 : ℝ) • (a + b)
  let mbc : R3 := (1 / 2 : ℝ) • (b + c)
  let mca : R3 := (1 / 2 : ℝ) • (c + a)
  [(g, a, mab), (g, mab, b), (g, b, mbc), (g, mbc, c), (g, c, mca), (g, mca, a)]


noncomputable def barySubdivSurf (K : List AnnTri3) : List AnnTri3 :=
  K.flatMap barySubdivTri


def IsBdrySeparatedSurf (K : List AnnTri3) : Prop :=
  K ≠ [] ∧
  IsOrientedTriSurf2 K ∧
  ∀ τ ∈ K,
    τ.1 ∉ annBdryCarrier K ∧
    annTriSet τ ∩ annBdryCarrier K =
      convexHull ℝ (({τ.2.1, τ.2.2} : Set R3) ∩ annBdryCarrier K) ∧
    ((τ.2.1, τ.2.2) ∈ annBdryEdges K ↔
      τ.2.1 ∈ annBdryCarrier K ∧ τ.2.2 ∈ annBdryCarrier K)


def HasSquareEdgeAffSide (h_tilde_inv : R3 → R3) (p : ℝ × ℝ) (r : ℝ) (e : R3 × R3) : Prop :=
  (∀ α ∈ Set.Icc (0 : ℝ) 1,
    h_tilde_inv ((1 - α) • e.1 + α • e.2) =
      (1 - α) • h_tilde_inv e.1 + α • h_tilde_inv e.2) ∧
  ((∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 1 - p.1 = r) ∨
   (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 1 - p.1 = -r) ∨
   (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 2 - p.2 = r) ∨
   (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 2 - p.2 = -r))

noncomputable def ccmVecLen2D (v : ℝ × ℝ) : ℝ :=
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)


noncomputable def ccmUnitVec2D (a b : ℝ × ℝ) : ℝ × ℝ :=
  let v := b - a
  let L := ccmVecLen2D v
  (v.1 / L, v.2 / L)


def ccmRightNorm2D (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.2, -v.1)


noncomputable def ccmBasePoly (c_star δ : ℝ) (A : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if h : 2 ≤ A.length then
    let A₀ := A[0]'(by omega)
    let A₁ := A[1]'(by omega)
    let AKm1 := A[A.length - 2]'(by omega)
    let AK := A[A.length - 1]'(by omega)
    let E_bot : ℝ × ℝ :=
      (c_star - 2 * δ, A₀.2 - 2 * δ * (A₁.2 - A₀.2) / (A₁.1 - c_star))
    let E_top : ℝ × ℝ :=
      (c_star - 2 * δ, AK.2 - 2 * δ * (AKm1.2 - AK.2) / (AKm1.1 - c_star))
    [E_bot] ++ (A.drop 1).dropLast ++ [E_top]
  else []


noncomputable def ccmTgtTrapSet (c_star δ : ℝ) (A : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  if h : 2 ≤ A.length then
    let A₀ := A[0]'(by omega)
    let A₁ := A[1]'(by omega)
    let AKm1 := A[A.length - 2]'(by omega)
    let AK := A[A.length - 1]'(by omega)
    let m_bot : ℝ := (A₁.2 - A₀.2) / (A₁.1 - c_star)
    let m_top : ℝ := (AKm1.2 - AK.2) / (AKm1.1 - c_star)
    {q : ℝ × ℝ | c_star - 2 * δ ≤ q.1 ∧ q.1 ≤ c_star - δ ∧
      A₀.2 + (q.1 - c_star) * m_bot ≤ q.2 ∧
      q.2 ≤ AK.2 + (q.1 - c_star) * m_top}
  else ∅


noncomputable def ccmMiterOuterArc (c_star δ : ℝ) (A : List (ℝ × ℝ)) (ε : ℝ) : List (ℝ × ℝ) :=
  let B := ccmBasePoly c_star δ A
  if h : 3 ≤ B.length then
    let M : ℕ := B.length - 1
    List.ofFn (fun j : Fin B.length =>
      let curr := B[j.val]'j.isLt
      if hj0 : j.val = 0 then
        let nxt := B[1]'(by omega)
        (curr.1, curr.2 - ε * ccmVecLen2D (nxt - curr) / (nxt.1 - curr.1))
      else if hjM : j.val = M then
        let prv := B[M - 1]'(by omega)
        (curr.1, curr.2 + ε * ccmVecLen2D (curr - prv) / (prv.1 - curr.1))
      else
        let prv := B[j.val - 1]'(by omega)
        let nxt := B[j.val + 1]'(by omega)
        let ein := ccmUnitVec2D prv curr
        let eout := ccmUnitVec2D curr nxt
        let uj := ccmRightNorm2D ein + ccmRightNorm2D eout
        curr + ε • uj)
  else []


noncomputable def ccmOuterPoly (c_star δ : ℝ) (A : List (ℝ × ℝ)) (ε : ℝ) : List (ℝ × ℝ) :=
  let B := ccmBasePoly c_star δ A
  if h : 3 ≤ B.length then
    ccmMiterOuterArc c_star δ A ε ++ [B[B.length - 1]'(by omega), B[0]'(by omega)]
  else []


def ccmPrism3D (S : Set (ℝ × ℝ)) : Set R3 :=
  {p : R3 | (p 0, p 1) ∈ S ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}


noncomputable def ccmTriPrismCell3 (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : PolyCell3 :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  let D := det2D (b - a) (c - a)
  let n₁ := BraidClosure.mkR3 (-(c.2 - a.2)) (c.1 - a.1) 0
  let r₁ := -(c.2 - a.2) * a.1 + (c.1 - a.1) * a.2
  let n₂ := BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0
  let r₂ := (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2
  let n₃ := -n₁ - n₂
  let r₃ := D - r₁ - r₂
  [(n₁, r₁), (n₂, r₂), (n₃, r₃),
   (BraidClosure.mkR3 0 0 (-1), 0),
   (BraidClosure.mkR3 0 0 1, 1)]

noncomputable def tgtTranslatePt (φ : ℝ × ℝ → ℝ × ℝ) (m : ℤ) (t : ℝ) : ℝ × ℝ :=
  ((stripMeridianPt φ t).1 + (m : ℝ), (stripMeridianPt φ t).2)


def tgtIsValidStripMeridian2D (φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn (stripMeridianPt φ) (Set.Icc (0 : ℝ) 1) ∧
  stripMeridianPt φ 0 = (0, -(3 / 16)) ∧
  stripMeridianPt φ 1 = (0, 3 / 16) ∧
  (∀ t ∈ Set.Ioo (0 : ℝ) 1, |(stripMeridianPt φ t).2| < 3 / 16) ∧
  (∀ (m₁ m₂ : ℤ) (t₁ t₂ : ℝ),
    t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
    tgtTranslatePt φ m₁ t₁ = tgtTranslatePt φ m₂ t₂ → m₁ = m₂ ∧ t₁ = t₂)


noncomputable def tgtSegCrossParam (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ)
    (i : ℕ) (x_tgt : ℝ) : ℝ :=
  if hi : i + 1 < ts.length then
    let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
    let t₁ := ts[i + 1]'hi
    let x₀ := (stripMeridianPt φ t₀).1
    let x₁ := (stripMeridianPt φ t₁).1
    t₀ + (x_tgt - x₀) / (x₁ - x₀) * (t₁ - t₀)
  else 0


noncomputable def tgtRawCapChain (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ)
    (c_star : ℝ) (i_in i_out : ℕ) : List (ℝ × ℝ) :=
  if h : i_in < i_out ∧ i_out + 1 < ts.length then
    let u₁ := tgtSegCrossParam φ ts i_in c_star
    let u₂ := tgtSegCrossParam φ ts i_out c_star
    let mids := (List.finRange (i_out - i_in)).map (fun d =>
      stripMeridianPt φ (ts[i_in + 1 + d.val]'(by have := d.isLt; omega)))
    [stripMeridianPt φ u₁] ++ mids ++ [stripMeridianPt φ u₂]
  else []


noncomputable def tgtOrientedCapChain (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ)
    (c_star : ℝ) (i_in i_out : ℕ) : List (ℝ × ℝ) :=
  let raw := tgtRawCapChain φ ts c_star i_in i_out
  let u₁ := tgtSegCrossParam φ ts i_in c_star
  let u₂ := tgtSegCrossParam φ ts i_out c_star
  if (stripMeridianPt φ u₁).2 ≤ (stripMeridianPt φ u₂).2 then raw else raw.reverse


def tgtIsIsolatedMinimalCap (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ) (c_star : ℝ)
    (i_in i_out : ℕ) (tris_A : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  let u₁ := tgtSegCrossParam φ ts i_in c_star
  let u₂ := tgtSegCrossParam φ ts i_out c_star
  let A := tgtOrientedCapChain φ ts c_star i_in i_out
  let B_star : Set (ℝ × ℝ) := ⋃ τ ∈ tris_A, triHull2D τ
  ∃ (hi_lt : i_in < i_out) (ho_lt : i_out + 1 < ts.length) (x_hi : ℝ),
    c_star < x_hi ∧ x_hi < c_star + 1 ∧
    (stripMeridianPt φ (ts[i_in]'(by omega))).1 < c_star ∧
    (stripMeridianPt φ (ts[i_out + 1]'ho_lt)).1 < c_star ∧
    (∀ (r : ℕ) (hr : r < ts.length), i_in + 1 ≤ r → r ≤ i_out →
      c_star < (stripMeridianPt φ (ts[r]'hr)).1 ∧
      (stripMeridianPt φ (ts[r]'hr)).1 ≤ x_hi) ∧
    (stripMeridianPt φ u₁).2 ≠ (stripMeridianPt φ u₂).2 ∧
    IsSimplePoly2D A ∧
    PolyTriangulationData A 1 tris_A ∧
    (∀ (m : ℤ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (m ≠ 0 ∨ t ∉ Set.Icc u₁ u₂) →
      tgtTranslatePt φ m t ∉ B_star)


noncomputable def tgtRefinedTrace (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ)
    (c_star δ : ℝ) (i_in i_out : ℕ) : List ℝ :=
  let u_in := tgtSegCrossParam φ ts i_in (c_star - 2 * δ)
  let u_W1 := tgtSegCrossParam φ ts i_in (c_star - δ)
  let u_W2 := tgtSegCrossParam φ ts i_out (c_star - δ)
  let u_out := tgtSegCrossParam φ ts i_out (c_star - 2 * δ)
  ts.take (i_in + 1) ++ [u_in, u_W1] ++
    (ts.drop (i_in + 1)).take (i_out - i_in) ++
    [u_W2, u_out] ++ ts.drop (i_out + 1)

def zcsRect2D (x_a x_b : ℝ) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | x_a ≤ u.1 ∧ u.1 ≤ x_b ∧ |u.2| ≤ 3 / 16}


def zcsRectBdry2D (x_a x_b : ℝ) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | u ∈ zcsRect2D x_a x_b ∧ (u.1 = x_a ∨ u.1 = x_b ∨ |u.2| = 3 / 16)}


def zcsPrism3D (S : Set (ℝ × ℝ)) : Set R3 :=
  {p : R3 | (p 0, p 1) ∈ S ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}


noncomputable def zcsLeftPoly2D (x_L : ℝ) (C : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  [(x_L, 3 / 16), (x_L, -(3 / 16))] ++ C


noncomputable def zcsRightPoly2D (x_R : ℝ) (C : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  [(x_R, -(3 / 16)), (x_R, 3 / 16)] ++ C.reverse


noncomputable def zcsTriPrismCell3 (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : PolyCell3 :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  let D := det2D (b - a) (c - a)
  let n₁ := BraidClosure.mkR3 (-(c.2 - a.2)) (c.1 - a.1) 0
  let r₁ := -(c.2 - a.2) * a.1 + (c.1 - a.1) * a.2
  let n₂ := BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0
  let r₂ := (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2
  let n₃ := -n₁ - n₂
  let r₃ := D - r₁ - r₂
  [(n₁, r₁), (n₂, r₂), (n₃, r₃),
   (BraidClosure.mkR3 0 0 (-1), 0),
   (BraidClosure.mkR3 0 0 1, 1)]


def IsRectSlabConePair (x_a x_b : ℝ) (g g_inv : ℝ × ℝ → ℝ × ℝ) (H_R H_R_inv : R3 → R3) : Prop :=
  IsPLHomeoOn (stripSlab3 x_a x_b) (stripSlab3 x_a x_b) H_R H_R_inv ∧
  (∀ p ∈ stripSlab3 x_a x_b, (H_R p) 2 = p 2 ∧ (H_R_inv p) 2 = p 2) ∧
  (∀ p ∈ stripSlab3 x_a x_b, (p 0, p 1) ∈ zcsRectBdry2D x_a x_b →
    H_R p = p ∧ H_R_inv p = p) ∧
  (∀ u ∈ zcsRect2D x_a x_b,
    H_R (BraidClosure.mkR3 u.1 u.2 0) = liftStrip2D g (BraidClosure.mkR3 u.1 u.2 0) ∧
    H_R_inv (BraidClosure.mkR3 u.1 u.2 0) = liftStrip2D g_inv (BraidClosure.mkR3 u.1 u.2 0) ∧
    H_R (BraidClosure.mkR3 u.1 u.2 1) = BraidClosure.mkR3 u.1 u.2 1 ∧
    H_R_inv (BraidClosure.mkR3 u.1 u.2 1) = BraidClosure.mkR3 u.1 u.2 1)

noncomputable def annTriDet02 (d : AnnTri3) : ℝ :=
  (d.2.1 0 - d.1 0) * (d.2.2 2 - d.1 2) - (d.2.1 2 - d.1 2) * (d.2.2 0 - d.1 0)


noncomputable def modelCoreCornerIn (j : Fin 4) : R3 :=
  let q := stdCorner2 j
  BraidClosure.mkR3 (2 + (39 / 128 : ℝ) * q.1) 0 ((39 / 128 : ℝ) * q.2)


noncomputable def modelCoreCornerOut (j : Fin 4) : R3 :=
  let q := stdCorner2 j
  BraidClosure.mkR3 (2 + (57 / 128 : ℝ) * q.1) 0 ((57 / 128 : ℝ) * q.2)


noncomputable def modelCoreStripMap (p : ℝ × ℝ) : R3 :=
  let m : ℤ := Int.floor p.1
  let s : ℝ := p.1 - (m : ℝ)
  let j : Fin 4 :=
    match (m % 4).toNat with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  let j1 : Fin 4 := nextCornerIdx j
  if p.2 ≤ s then
    (1 - s) • modelCoreCornerIn j + (s - p.2) • modelCoreCornerIn j1 +
      p.2 • modelCoreCornerOut j1
  else
    (1 - p.2) • modelCoreCornerIn j + s • modelCoreCornerOut j1 +
      (p.2 - s) • modelCoreCornerOut j


def combTriFinset {n : ℕ} (t : CombTri n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}


def combCarrier (n : ℕ) (tris : List (CombTri n)) : Set (Fin n → ℝ) :=
  {w : Fin n → ℝ | ∃ t ∈ tris, w ∈ simplexCarrier n (combTriFinset t)}


def combBdryEdges {n : ℕ} (tris : List (CombTri n)) : List (Fin n × Fin n) :=
  (combDirEdges tris).filter fun e => decide ((e.2, e.1) ∉ combDirEdges tris)


def IsValidCombFan {n : ℕ} (arrows : List (Fin n × Fin n)) (v : Fin n) : Prop :=
  ∃ us : List (Fin n), us.Nodup ∧ v ∉ us ∧
    ((3 ≤ us.length ∧
        arrows.Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
     (2 ≤ us.length ∧
        arrows.Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))))


def IsCombOrientedSurf2 (n : ℕ) (tris : List (CombTri n)) : Prop :=
  tris ≠ [] ∧
  tris.Nodup ∧
  (combDirEdges tris).Nodup ∧
  (∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) ∧
  (∀ v : Fin n, (∃ t ∈ tris, v ∈ combTriFinset t) ∧ IsValidCombFan (combLinkArrows tris v) v) ∧
  (∀ u v : Fin n,
    Relation.ReflTransGen (fun a b => ∃ t ∈ tris, a ∈ combTriFinset t ∧ b ∈ combTriFinset t) u v)


def cycEdgeList {α : Type*} (cyc : List α) : List (α × α) :=
  (List.finRange cyc.length).map fun i =>
    (cyc[i.val]'i.isLt,
     cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))


def IsCombBdryCycle {n : ℕ} (tris : List (CombTri n)) (cyc : List (Fin n)) : Prop :=
  3 ≤ cyc.length ∧ cyc.Nodup ∧ (combBdryEdges tris).Perm (cycEdgeList cyc)


def combNegTwoChi (n : ℕ) (tris : List (CombTri n)) : ℤ :=
  (tris.length : ℤ) + ((combBdryEdges tris).length : ℤ) - 2 * (n : ℤ)


noncomputable def combGeomEval {n : ℕ} (pos : Fin n → R3) (w : Fin n → ℝ) : R3 :=
  ∑ i : Fin n, (w i) • pos i


def cycGet {α : Type*} (L : List α) (hL : 0 < L.length) (m : ℤ) : α :=
  L[(m % (L.length : ℤ)).toNat]'(by
    have h0 : 0 ≤ m % (L.length : ℤ) := Int.emod_nonneg m (by omega)
    have h1 : m % (L.length : ℤ) < (L.length : ℤ) := Int.emod_lt_of_pos m (by omega)
    omega)


abbrev Tri2D : Type := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)


def IsPosConformingTri2D (X : Set (ℝ × ℝ)) (tris : List Tri2D) : Prop :=
  tris ≠ [] ∧
  tris.Nodup ∧
  (∀ T ∈ tris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  List.Pairwise (fun T₁ T₂ => Disjoint (triInt2D T₁) (triInt2D T₂)) tris ∧
  (∀ T₁ ∈ tris, ∀ T₂ ∈ tris,
    triHull2D T₁ ∩ triHull2D T₂ =
      convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set (ℝ × ℝ)) ∩ {T₂.1, T₂.2.1, T₂.2.2})) ∧
  X = {p : ℝ × ℝ | ∃ T ∈ tris, p ∈ triHull2D T}

def spcWideSlabDom {m : ℕ} (c₁ Rm : ℝ) (s : Fin 4) (j : Fin (2 * m)) : Set R3 :=
  rot90XY s.val '' eastMeridSlabDom c₁ Rm (-Rm + (4 * j.val : ℝ) + 2) (5 / 32)


def spcNarSlabDom {m : ℕ} (c₁ Rm : ℝ) (s : Fin 4) (j : Fin (2 * m)) : Set R3 :=
  rot90XY s.val '' eastMeridSlabDom c₁ Rm (-Rm + (4 * j.val : ℝ) + 2) (1 / 8)


def spcOpenNarSlabDom {m : ℕ} (c₁ Rm : ℝ) (s : Fin 4) (j : Fin (2 * m)) : Set R3 :=
  rot90XY s.val '' {x : R3 | |x 0| ≤ c₁ ∧ Rm ≤ x 1 ∧ x 1 ≤ Rm + 4 ∧
    |x 2 - (-Rm + (4 * j.val : ℝ) + 2)| < 1 / 8}


def spcSlabEnclDom {m : ℕ} (c₁ Rm : ℝ) (s : Fin 4) (j : Fin (2 * m)) : Set R3 :=
  rot90XY s.val '' {u : R3 | |u 0| ≤ c₁ ∧
    Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 17 / 4 ∧
    |u 2 - (-Rm + (4 * j.val : ℝ) + 2)| < 7 / 8}


def spcExtCollarDom (m : ℕ) (c₁ δ_x Rm : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c₁ + δ_x ∧
    Rm - 1 / 8 ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 33 / 8 ∧
    (c₁ ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ Rm ∨ Rm + 4 ≤ max (|x 1|) (|x 2|) ∨
      ∃ (s : Fin 4) (j : Fin (2 * m)), x ∈ spcNarSlabDom c₁ Rm s j)}


def spcShellOuterBdry (c₁ Rm : ℝ) : Set R3 :=
  {x : R3 | x ∈ oneHandleShellDom c₁ Rm (Rm + 4) ∧
    (|x 0| = c₁ ∨ max (|x 1|) (|x 2|) = Rm ∨ max (|x 1|) (|x 2|) = Rm + 4)}


noncomputable def spcBlockChartFwd (m : ℕ) (c₁ δ_x Rm : ℝ)
    (s : Fin 4) (k : Fin (2 * m)) (u : R3) : R3 :=
  let x₀ := sScaleCoord c₁ δ_x (u 0)
  if k.val + 1 < 2 * m then
    let ck := -Rm + (4 * k.val : ℝ) + 2
    rot90XY s.val (BraidClosure.mkR3 x₀ (Rm + lHexRadFwd (u 1))
      (ck + 2 + sScaleCoord (15 / 8) (1 / 32) (u 2)))
  else
    let p := lHexFwd2D Rm (u 1) (u 2)
    rot90XY s.val (BraidClosure.mkR3 x₀ p.1 p.2)


noncomputable def spcBlockChartInv (m : ℕ) (c₁ δ_x Rm : ℝ)
    (s : Fin 4) (k : Fin (2 * m)) (x : R3) : R3 :=
  let y := rot90XY (4 - s.val % 4) x
  let u₀ := sScaleCoordInv c₁ δ_x (y 0)
  if k.val + 1 < 2 * m then
    let ck := -Rm + (4 * k.val : ℝ) + 2
    BraidClosure.mkR3 u₀ (lHexRadInv (y 1 - Rm))
      (sScaleCoordInv (15 / 8) (1 / 32) (y 2 - (ck + 2)))
  else
    let q := lHexInv2D Rm (y 1) (y 2)
    BraidClosure.mkR3 u₀ q.1 q.2


def spcBlockEnclDom (m : ℕ) (c₁ Rm : ℝ) (s : Fin 4) (k : Fin (2 * m)) : Set R3 :=
  if k.val + 1 < 2 * m then
    let ck := -Rm + (4 * k.val : ℝ) + 2
    rot90XY s.val '' {w : R3 | |w 0| ≤ c₁ ∧
      Rm - 1 / 4 ≤ w 1 ∧ w 1 ≤ Rm + 17 / 4 ∧
      ck - 7 / 8 ≤ w 2 ∧ w 2 ≤ ck + 39 / 8}
  else
    rot90XY s.val '' {w : R3 | |w 0| ≤ c₁ ∧
      Rm - 23 / 8 ≤ w 1 ∧ Rm - 23 / 8 ≤ w 2 ∧
      Rm - 1 / 4 ≤ max (w 1) (w 2) ∧ max (w 1) (w 2) ≤ Rm + 17 / 4}


noncomputable def spcBlockStarCenter (m : ℕ) (Rm : ℝ) (s : Fin 4) (k : Fin (2 * m)) : R3 :=
  if k.val + 1 < 2 * m then
    let ck := -Rm + (4 * k.val : ℝ) + 2
    rot90XY s.val (BraidClosure.mkR3 0 (Rm + 2) (ck + 2))
  else
    rot90XY s.val (BraidClosure.mkR3 0 (Rm + 2) (Rm + 2))

def scddGlobalPALatticeSpec : Prop :=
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


noncomputable def scddAnnPos (r_cut c_in rho t : ℝ) : ℝ :=
  max 0 (min (2 * r_cut * t) (c_in * t + (2 * r_cut - c_in) * (1 - rho)))


noncomputable def scddAnnFwd (r_cut c_in : ℝ) (w : R3) : R3 :=
  let rho := max (|w 0|) (|w 1|)
  BraidClosure.mkR3
    (scddAnnPos r_cut c_in rho (max 0 (w 0)) - scddAnnPos r_cut c_in rho (max 0 (-w 0)))
    (scddAnnPos r_cut c_in rho (max 0 (w 1)) - scddAnnPos r_cut c_in rho (max 0 (-w 1)))
    (2 * w 2)


noncomputable def scddRimLoop (η : ℝ) (f : R3 → R3) (t : ℝ) : R3 :=
  let r_cut : ℝ := 1 - 7 * η / 8
  let p := sqPerimParam 1 (8 * t)
  f (BraidClosure.mkR3 (r_cut * p.1) (r_cut * p.2) 0)


noncomputable def scddAlphaRim (η : ℝ) (f_inv E_Δ : R3 → R3) (x : R3) : R3 :=
  let r_cut : ℝ := 1 - 7 * η / 8
  let u := f_inv (E_Δ x)
  BraidClosure.mkR3 (u 0 / r_cut) (u 1 / r_cut) (u 2 / 2)


def scddOpenRimStrip (η : ℝ) (f : R3 → R3) : Set R3 :=
  f '' {u : R3 | 1 - 29 * η / 32 < max (|u 0|) (|u 1|) ∧
    max (|u 0|) (|u 1|) < 1 - 13 * η / 16 ∧ |u 2| < 1 / 8}


def IsSCDDRegularSliceManifold (η : ℝ) (f f_inv : R3 → R3)
    (M : Set R3) (cells_M : List PolyCell3) : Prop :=
  let r_cut : ℝ := 1 - 7 * η / 8
  let c_in : ℝ := 1 - 13 * η / 16
  let c_fat : ℝ := 1 - 9 * η / 16
  let O_B : Set R3 := scddOpenRimStrip η f
  IsCompact M ∧
  IsPolyCellPartition M cells_M ∧
  IsPLManifoldWithBdry3 M ∧
  (∀ y ∈ M, f_inv y ∈ twoHandleOpen c_in (1 / 2)) ∧
  (∀ u : R3, max (|u 0|) (|u 1|) ≤ r_cut → u 2 = 0 → f u ∈ M) ∧
  (∀ u : R3, r_cut < max (|u 0|) (|u 1|) → max (|u 0|) (|u 1|) ≤ c_fat →
    |u 2| ≤ 1 / 2 → f u ∉ M) ∧
  O_B ∩ (M \ interior M) =
    f '' {u : R3 | max (|u 0|) (|u 1|) = r_cut ∧ |u 2| < 1 / 8}

open Classical in
noncomputable def sd2PosetVerts (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ)
    (σ : Finset (Fin K₀.n)) : Finset (Fin (combSd K₀).n) :=
  let eV₁ : ↥(combManSimps K₀) ≃ Fin (combSd K₀).n := (combManSimps K₀).equivFin
  Finset.univ.filter (fun u =>
    let η := (eV₁.symm u).1
    σ ⊂ η ∧ ¬ (η ⊆ V_S₀) ∧ sideOfSimp η = sgn)


open Classical in
noncomputable def sd2PosetSimps (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ)
    (σ : Finset (Fin K₀.n)) : Finset (Finset (Fin (combSd K₀).n)) :=
  let K₁ := combSd K₀
  (K₁.tets.toFinset.biUnion (fun t₁ => (tetFinset t₁).powerset.erase ∅)).filter
    (fun β => β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ)


noncomputable def sd2PosetChi (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ)
    (σ : Finset (Fin K₀.n)) : ℤ :=
  ∑ β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn σ, (-1 : ℤ) ^ (β.card - 1)


def IsSd2PosetLinkBundle (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ) : Prop :=
  let K₁ := combSd K₀
  (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ →
    sd2PosetChi K₀ V_S₀ sideOfSimp sgn σ = 1) ∧
  (∀ τ ∈ S₀, ∃! u_τ : Fin K₁.n,
    u_τ ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn (dTriFinset τ)) ∧
  (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
    ∃ W_e : List (Fin K₁.n),
      2 ≤ W_e.length ∧ W_e.Nodup ∧
      (∀ u : Fin K₁.n, u ∈ W_e ↔ u ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn e) ∧
      (∀ β : Finset (Fin K₁.n), β.card = 2 →
        (β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn e ↔
          ∃ (k : ℕ) (hk : k + 1 < W_e.length),
            β = {W_e[k]'(Nat.lt_of_succ_lt hk), W_e[k + 1]'hk}))) ∧
  (∀ v ∈ V_S₀,
    ∃ (tris_v : List (Finset (Fin K₁.n))) (cyc_v : List (Fin K₁.n)),
      IsCombDisk2 K₁.n tris_v ∧
      IsBdryCycleWalk2 K₁.n tris_v cyc_v ∧
      surf2Carrier K₁.n tris_v =
        {w₁ : Fin K₁.n → ℝ |
          ∃ β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn {v},
            w₁ ∈ simplexCarrier K₁.n β})


def IsSd2SignedSliceStarBundle (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                    Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
    (Ψ_K : R3 → ℝ) (c_slit sgn : ℝ)
    (S_raw : List AnnTri3) : Prop :=
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  IsOrientedTriSurf2 S_raw ∧
  ∃ stars : List ((Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) ×
                  PolyCell3 × R3 × List R3),
    (stars.map (fun s => (s.1, s.2.1))).Nodup ∧
    S_raw = stars.flatMap (fun s => pullbackStarTris s.2.2.1 s.2.2.2) ∧
    (∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n, ∀ H : PolyCell3,
      (t₁, H) ∈ stars.map (fun s => (s.1, s.2.1)) ↔
        t₁ ∈ K₁.tets ∧
        (tetFinset t₁ ∩ V_S₁).Nonempty ∧
        (tetFinset t₁ \ V_S₁).Nonempty ∧
        (∀ u ∈ tetFinset t₁ \ V_S₁, sideOfSimp (eV₁.symm u).1 = sgn) ∧
        H ∈ cellsOfTet₁ t₁ ∧
        {y : R3 | y ∈ polyCellSet H ∧ Ψ_K y = c_slit}.Nonempty) ∧
    (∀ s ∈ stars,
      ∃ (w_H : R3) (d_H : ℝ),
        (∀ y ∈ polyCellSet s.2.1, Ψ_K y = inner ℝ w_H y + d_H) ∧
        IsSlicePolygonStar s.2.1 w_H (c_slit - d_H) 1 s.2.2.1 s.2.2.2)

def sgrs_triDirEdges (t : AnnTri3) : List (R3 × R3) :=
  [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]


def sgrs_allVerts (K : List AnnTri3) : Set R3 :=
  {v : R3 | ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2}


def sgrs_edgeLine3D (e : R3 × R3) : Set R3 :=
  {x : R3 | ∃ μ : ℝ, x = e.1 + μ • (e.2 - e.1)}


def sgrs_sameLine3D (e₁ e₂ : R3 × R3) : Prop :=
  crossR3 (e₁.2 - e₁.1) (e₂.2 - e₂.1) = 0 ∧ crossR3 (e₁.2 - e₁.1) (e₂.1 - e₁.1) = 0


noncomputable def sgrs_rayVec (τ : ℝ) : R3 :=
  BraidClosure.mkR3 1 τ (τ ^ 2)


def sgrs_proj (τ : ℝ) (y : R3) : ℝ × ℝ :=
  (y 1 - τ * y 0, y 2 - τ ^ 2 * y 0)


noncomputable def sgrs_mkRayPt (τ : ℝ) (y₀ : ℝ) (q : ℝ × ℝ) : R3 :=
  BraidClosure.mkR3 y₀ (q.1 + τ * y₀) (q.2 + τ ^ 2 * y₀)


def sgrs_projTri (τ : ℝ) (t : AnnTri3) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (sgrs_proj τ t.1, sgrs_proj τ t.2.1, sgrs_proj τ t.2.2)


def sgrs_openSq2 (q₀ : ℝ × ℝ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |q.1 - q₀.1| < δ ∧ |q.2 - q₀.2| < δ}


noncomputable def sgrs_bary2D (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let Δ := det2D (T.2.1 - T.1) (T.2.2 - T.1)
  let l₁ := det2D (q - T.1) (T.2.2 - T.1) / Δ
  let l₂ := det2D (T.2.1 - T.1) (q - T.1) / Δ
  (1 - l₁ - l₂, l₁, l₂)


noncomputable def sgrs_triLift (τ : ℝ) (t : AnnTri3) (q : ℝ × ℝ) : R3 :=
  let b := sgrs_bary2D (sgrs_projTri τ t) q
  b.1 • t.1 + b.2.1 • t.2.1 + b.2.2 • t.2.2


noncomputable def sgrs_triHeight (τ : ℝ) (t : AnnTri3) (q : ℝ × ℝ) : ℝ :=
  (sgrs_triLift τ t q) 0


def sgrs_projEdgeShadow (τ : ℝ) (K : List AnnTri3) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ e ∈ annDirEdges K, q ∈ segment ℝ (sgrs_proj τ e.1) (sgrs_proj τ e.2)}


def sgrs_badPts2D (τ : ℝ) (K : List AnnTri3) : Set (ℝ × ℝ) :=
  (sgrs_proj τ '' sgrs_allVerts K) ∪
  {q : ℝ × ℝ | q ∈ sgrs_projEdgeShadow τ K ∧
    ∃ e₁ ∈ annDirEdges K, ∃ e₂ ∈ annDirEdges K,
      ¬ sgrs_sameLine3D e₁ e₂ ∧
      q ∈ sgrs_proj τ '' sgrs_edgeLine3D e₁ ∧
      q ∈ sgrs_proj τ '' sgrs_edgeLine3D e₂}


def sgrs_IsGenericTau (K : List AnnTri3) (τ : ℝ) : Prop :=
  let v₀ := sgrs_rayVec τ
  (∀ t ∈ K, inner ℝ (crossR3 (t.2.1 - t.1) (t.2.2 - t.1)) v₀ ≠ 0) ∧
  (∀ e₁ ∈ annDirEdges K, ∀ e₂ ∈ annDirEdges K,
    crossR3 (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 →
    inner ℝ (crossR3 (e₁.2 - e₁.1) (e₂.2 - e₂.1)) v₀ ≠ 0) ∧
  (∀ e₁ ∈ annDirEdges K, ∀ e₂ ∈ annDirEdges K,
    crossR3 (e₁.2 - e₁.1) (e₂.1 - e₁.1) ≠ 0 →
    inner ℝ (crossR3 (e₁.2 - e₁.1) (e₂.1 - e₁.1)) v₀ ≠ 0)


def sgrs_ReadySurfData (τ : ℝ) (K : List AnnTri3) : Prop :=
  K.Nodup ∧
  (∀ t ∈ K,
    det2D ((sgrs_projTri τ t).2.1 - (sgrs_projTri τ t).1)
          ((sgrs_projTri τ t).2.2 - (sgrs_projTri τ t).1) ≠ 0 ∧
    IsOpen (triInt2D (sgrs_projTri τ t)) ∧
    IsClosed (triHull2D (sgrs_projTri τ t)) ∧
    Continuous (sgrs_triLift τ t) ∧
    Continuous (sgrs_triHeight τ t) ∧
    (∀ q : ℝ × ℝ, sgrs_proj τ (sgrs_triLift τ t q) = q) ∧
    (∀ q : ℝ × ℝ, q ∈ triHull2D (sgrs_projTri τ t) → sgrs_triLift τ t q ∈ annTriSet t) ∧
    (∀ q : ℝ × ℝ, q ∈ triInt2D (sgrs_projTri τ t) → sgrs_triLift τ t q ∈ surfTriOpen t) ∧
    (∀ z ∈ annTriSet t,
      sgrs_triLift τ t (sgrs_proj τ z) = z ∧
      sgrs_triHeight τ t (sgrs_proj τ z) = z 0 ∧
      sgrs_proj τ z ∈ triHull2D (sgrs_projTri τ t) ∧
      (z ∈ surfTriEdges t ↔ sgrs_proj τ z ∈ triEdges2D (sgrs_projTri τ t)) ∧
      (z ∈ surfTriOpen t ↔ sgrs_proj τ z ∈ triInt2D (sgrs_projTri τ t)))) ∧
  (∀ e ∈ annDirEdges K,
    e.1 ≠ e.2 ∧
    sgrs_proj τ e.1 ≠ sgrs_proj τ e.2 ∧
    Set.InjOn (sgrs_proj τ) (sgrs_edgeLine3D e)) ∧
  (∀ e₁ ∈ annDirEdges K, ∀ e₂ ∈ annDirEdges K,
    (sgrs_sameLine3D e₁ e₂ → sgrs_edgeLine3D e₁ = sgrs_edgeLine3D e₂) ∧
    (¬ sgrs_sameLine3D e₁ e₂ →
      (sgrs_proj τ '' sgrs_edgeLine3D e₁ ∩ sgrs_proj τ '' sgrs_edgeLine3D e₂).Subsingleton)) ∧
  (∀ z ∈ annSurfCarrier K \ sgrs_allVerts K,
    (∃ t₀ ∈ K, z ∈ surfTriEdges t₀) →
    ∃ (t₁ t₂ : AnnTri3) (e₁ e₂ : R3 × R3) (κ : ℝ),
      t₁ ∈ K ∧ t₂ ∈ K ∧ t₁ ≠ t₂ ∧
      e₁ ∈ sgrs_triDirEdges t₁ ∧ e₂ ∈ sgrs_triDirEdges t₂ ∧ κ ≠ 0 ∧
      (∀ t ∈ K, z ∈ annTriSet t ↔ (t = t₁ ∨ t = t₂)) ∧
      z ∈ openSegment ℝ e₁.1 e₁.2 ∧
      z ∈ openSegment ℝ e₂.1 e₂.2 ∧
      e₂.2 - e₂.1 = κ • (e₁.2 - e₁.1))


noncomputable def sgrs_triHit2D (τ : ℝ) (t : AnnTri3) (y₀ : ℝ) (q : ℝ × ℝ) : ZMod 2 :=
  if @decide (q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q)
      (Classical.propDecidable _)
  then 1 else 0


noncomputable def sgrs_shadowParityZ2 (τ : ℝ) (K : List AnnTri3) (y₀ : ℝ) (q : ℝ × ℝ) : ZMod 2 :=
  letI : DecidableEq AnnTri3 := Classical.decEq AnnTri3
  (K.toFinset).sum (fun t => sgrs_triHit2D τ t y₀ q)


noncomputable def sgrs_rawParityZ2 (τ : ℝ) (K : List AnnTri3) (y : R3) : ZMod 2 :=
  sgrs_shadowParityZ2 τ K (y 0) (sgrs_proj τ y)


noncomputable def sgrs_omega2 (τ : ℝ) (K : List AnnTri3) (y : R3) : Bool :=
  @decide (∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball y r) (annSurfCarrier K) ∧
    ∀ y' ∈ Metric.ball y r, sgrs_proj τ y' ∉ sgrs_projEdgeShadow τ K →
      sgrs_rawParityZ2 τ K y' = 1)
    (Classical.propDecidable _)

noncomputable def sgInsertSeamPt (S : Set R3) (q : R3) (L : List AnnTri3) : List AnnTri3 :=
  L.flatMap fun τ =>
    if @decide (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2)
        (Classical.propDecidable _) then
      [(τ.1, τ.2.1, q), (τ.1, q, τ.2.2)]
    else
      [τ]


noncomputable def sgFanSeamByPts (S : Set R3) (pts : List R3) (L : List AnnTri3) : List AnnTri3 :=
  pts.foldl (fun acc q => sgInsertSeamPt S q acc) L


noncomputable def sgPerimCoord (p : ℝ × ℝ) (c_rad : ℝ) (x : R3) : ℝ :=
  let u₁ := x 1 - p.1
  let u₂ := x 2 - p.2
  if u₁ = c_rad ∧ u₂ < c_rad then u₂ + c_rad
  else if u₂ = c_rad ∧ -c_rad < u₁ then 3 * c_rad - u₁
  else if u₁ = -c_rad ∧ -c_rad < u₂ then 5 * c_rad - u₂
  else 7 * c_rad + u₁


noncomputable def sgOrderSeamVerts (h_tilde_inv : R3 → R3) (p : ℝ × ℝ) (c_rad : ℝ)
    (V_seam : List R3) : List R3 :=
  V_seam.mergeSort fun v₁ v₂ =>
    @decide (sgPerimCoord p c_rad (h_tilde_inv v₁) ≤
             sgPerimCoord p c_rad (h_tilde_inv v₂))
      (Classical.propDecidable _)


def sgCycleDirEdges (C : List R3) : List (R3 × R3) :=
  (List.finRange C.length).map fun i =>
    (C[i.val]'i.isLt,
     C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

def annPrismMax : Set R3 :=
  {u : R3 | BraidClosure.mkR3 (u 0) 0 (u 2) ∈ annModelMid ∧ 0 ≤ u 1 ∧ u 1 ≤ 1 / 2}


noncomputable def gTilde (s u₁ u₂ : ℝ) : ℝ :=
  min (s + u₂ - u₁) (max s (2 * s + u₂ - 2 * u₁))


noncomputable def gTildeInv (w u₁ u₂ : ℝ) : ℝ :=
  max (w - u₂ + u₁) (min w ((w - u₂ + 2 * u₁) / 2))


noncomputable def flipMidCoord (x : R3) : R3 :=
  BraidClosure.mkR3 (x 0) (-x 1) (x 2)


def chartSlice (S : Set R3) (a b : ℝ) : Set R3 :=
  {x : R3 | BraidClosure.mkR3 (x 0) 0 (x 2) ∈ S ∧ a ≤ x 1 ∧ x 1 ≤ b}


def chartOpenSlice (S : Set R3) (δ : ℝ) : Set R3 :=
  {x : R3 | BraidClosure.mkR3 (x 0) 0 (x 2) ∈ S ∧ |x 1| < δ}


noncomputable def flipCollarChart (C : AlignedCollarChart) : AlignedCollarChart :=
  { C with
    Ψ := fun x => C.Ψ (flipMidCoord x)
    Ψ_inv := fun y => flipMidCoord (C.Ψ_inv y) }


def IsAlignedCollarChartSystem
    (V_out O_sub : Set R3) (σ_ori c : ℝ) (β_out β_in Φ_col f_ann : R3 → R3)
    (domTris : List AnnTri3) (charts : List AlignedCollarChart) : Prop :=
  let W_mid := annSubShell V_out O_sub Φ_col
  let S_surf := f_ann '' annModelMid
  2 ≤ charts.length ∧
  (∀ u ∈ annModelMid, 19 / 64 < plTorusDist u → plTorusDist u < 29 / 64 →
    19 / 64 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 29 / 64) ∧
  (∀ C ∈ charts,
    (∀ x ∈ C.S_ext, x 1 = 0) ∧
    C.S_supp ⊆ C.S_midOpen ∧ C.S_supp ⊆ C.S_trim ∧
    C.S_midOpen ⊆ C.S_midAmb ∧ C.S_midAmb ⊆ C.S_fullOpen ∧
    C.S_fullOpen ⊆ C.S_ext ∧ C.S_trim ⊆ C.S_ext ∧
    IsCompact (chartSlice C.S_ext (-1) 1) ∧
    IsClosed C.S_trim ∧ IsClosed C.S_midAmb ∧
    IsPLHomeoOn (chartSlice C.S_ext (-1) 1) (C.Ψ '' chartSlice C.S_ext (-1) 1) C.Ψ C.Ψ_inv ∧
    C.Ψ '' chartSlice C.S_ext (-1) 1 ⊆ V_out \ O_sub ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      IsOpen (C.Ψ '' chartOpenSlice C.S_fullOpen δ) ∧
      IsOpen (C.Ψ '' chartOpenSlice C.S_midOpen δ) ∧
      chartSlice C.S_trim (-δ) δ ⊆ interior (chartSlice C.S_ext (-1) 1) ∧
      chartSlice C.S_midAmb (-δ) δ ⊆ interior (chartSlice C.S_ext (-1) 1) ∧
      (∃ cells_0p : List PolyCell3, IsPolyCellPartition (chartSlice C.S_trim 0 δ) cells_0p) ∧
      (∃ cells_m0 : List PolyCell3, IsPolyCellPartition (chartSlice C.S_trim (-δ) 0) cells_m0) ∧
      (∃ cells_mp : List PolyCell3, IsPolyCellPartition (chartSlice C.S_trim (-δ) δ) cells_mp) ∧
      (∃ cells_mid : List PolyCell3, IsPolyCellPartition (chartSlice C.S_midAmb (-δ) δ) cells_mid)) ∧
    C.Ψ '' chartSlice C.S_trim (-1) 1 ⊆ W_mid ∧
    (∀ x ∈ chartSlice C.S_midAmb (-1) 1, C.Ψ x ∈ W_mid →
      BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim) ∧
    (∀ x ∈ chartOpenSlice C.S_fullOpen 1, C.Ψ x ∈ W_mid →
      BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim) ∧
    (∀ x₀ ∈ C.S_midAmb \ C.S_midOpen,
      19 / 64 < plTorusDist (Φ_col (C.Ψ x₀)) →
      plTorusDist (Φ_col (C.Ψ x₀)) < 29 / 64 →
      ∀ r > 0, ∃ x' ∈ C.S_ext \ C.S_midAmb,
        ‖x' - x₀‖ < r ∧
        19 / 64 < plTorusDist (Φ_col (C.Ψ x')) ∧
        plTorusDist (Φ_col (C.Ψ x')) < 29 / 64) ∧
    (∀ x ∈ C.S_trim, C.Ψ x ∈ S_surf) ∧
    (∀ x ∈ C.S_ext,
      19 / 64 < plTorusDist (Φ_col (C.Ψ x)) →
      plTorusDist (Φ_col (C.Ψ x)) < 29 / 64 →
      C.Ψ x ∈ S_surf) ∧
    (∀ x ∈ chartSlice C.S_ext (-1) 1, C.Ψ x ∈ S_surf → x 1 = 0) ∧
    IsGlobalPA C.baseHat ∧
    (∀ x : R3, C.baseHat (BraidClosure.mkR3 (x 0) 0 (x 2)) = C.baseHat x ∧
      0 ≤ C.baseHat x ∧ C.baseHat x ≤ 1 / 2) ∧
    (∀ x ∈ C.S_ext, C.Ψ x ∈ W_mid → x ∉ C.S_midOpen → C.baseHat x = 0) ∧
    (∀ x₀ ∈ C.S_trim \ C.S_fullOpen, C.baseHat x₀ = 0) ∧
    (∀ x ∈ chartSlice C.S_trim (-1) 1,
      19 / 64 < plTorusDist (Φ_col (C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2)))) →
      plTorusDist (Φ_col (C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2)))) < 29 / 64 →
      19 / 64 < plTorusDist (Φ_col (C.Ψ x)) ∧ plTorusDist (Φ_col (C.Ψ x)) < 29 / 64) ∧
    (∀ d ∈ domTris, ∀ u_star ∈ surfTriOpen d,
      f_ann u_star ∈ C.Ψ '' interior (chartSlice C.S_ext (-1) 1) →
      ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
      let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
      let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
      let ν := σ_ori • crossR3 w₂ w₀
      ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
        f_ann u_star + s • ν ∈ C.Ψ '' {x : R3 | x ∈ interior (chartSlice C.S_ext (-1) 1) ∧ 0 < x 1} ∧
        f_ann u_star - s • ν ∈ C.Ψ '' {x : R3 | x ∈ interior (chartSlice C.S_ext (-1) 1) ∧ x 1 < 0})) ∧
  (∀ u ∈ annModelMid, ∃ C ∈ charts, f_ann u ∈ C.Ψ '' C.S_supp ∧ C.baseHat (C.Ψ_inv (f_ann u)) = 1 / 2) ∧
  (∀ k : Fin charts.length, 2 ≤ k.val →
    (charts[k.val]'k.isLt).Ψ '' chartSlice (charts[k.val]'k.isLt).S_ext (-1) 1 ⊆
      {y : R3 | y ∈ W_mid ∧ 305 / 1024 < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < 463 / 1024}) ∧
  (∀ (h0 : 0 < charts.length) (h1 : 1 < charts.length),
    let C_out := charts[0]'h0
    let C_in  := charts[1]'h1
    Disjoint (C_out.Ψ '' chartSlice C_out.S_ext (-1) 1) (C_in.Ψ '' chartSlice C_in.S_ext (-1) 1) ∧
    (∀ u₀ ∈ annModelMid, 231 / 512 ≤ plTorusDist u₀ →
      C_out.Ψ u₀ = f_ann u₀ ∧ C_out.Ψ_inv (f_ann u₀) = u₀ ∧
      u₀ ∈ C_out.S_supp ∧ C_out.baseHat u₀ = 1 / 2 ∧
      ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        C_out.Ψ (BraidClosure.mkR3 (u₀ 0) z (u₀ 2)) =
          β_out (BraidClosure.mkR3 (u₀ 0) (c + (1 / 64 : ℝ) * z) (u₀ 2))) ∧
    (∀ v₀ ∈ annModelMid, plTorusDist v₀ ≤ 153 / 512 →
      f_ann v₀ ∉ C_out.Ψ '' chartSlice C_out.S_ext (-1) 1 ∧
      C_in.Ψ v₀ = f_ann v₀ ∧ C_in.Ψ_inv (f_ann v₀) = v₀ ∧
      v₀ ∈ C_in.S_supp ∧ C_in.baseHat v₀ = 1 / 2 ∧
      ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        C_in.Ψ (BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) =
          β_in (BraidClosure.mkR3 (v₀ 0) (c + (1 / 64 : ℝ) * z) (v₀ 2))))


def IsOneSidedPushSystem
    (V_out O_sub : Set R3) (Φ_col f_ann : R3 → R3)
    (δ_sep : ℝ) (M_side : Set R3)
    (charts : List AlignedCollarChart) (Φ_hat : ℕ → R3 → ℝ) : Prop :=
  let W_mid := annSubShell V_out O_sub Φ_col
  let S_surf := f_ann '' annModelMid
  0 < δ_sep ∧ δ_sep ≤ 1 / 2 ∧
  2 ≤ charts.length ∧
  IsCompact M_side ∧
  closure (interior M_side) = M_side ∧
  (∃ cells_M : List PolyCell3, IsPolyCellPartition M_side cells_M) ∧
  M_side ⊆ W_mid ∧
  S_surf ⊆ M_side ∧
  (∀ u ∈ annModelMid, 19 / 64 < plTorusDist u → plTorusDist u < 29 / 64 →
    19 / 64 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 29 / 64) ∧
  (∀ y : R3, Φ_hat 0 y = 0) ∧
  (∀ j ≤ charts.length, IsPiecewiseAffineMapOn M_side (fun y => BraidClosure.mkR3 (Φ_hat j y) 0 0)) ∧
  (∀ j < charts.length, ∀ y ∈ M_side,
    0 ≤ Φ_hat j y ∧ Φ_hat j y ≤ Φ_hat (j + 1) y ∧ Φ_hat (j + 1) y ≤ 1 / 2) ∧
  (∀ y ∈ S_surf, Φ_hat charts.length y = 1 / 2) ∧
  (∀ k : Fin charts.length,
    let C := charts[k.val]'k.isLt
    let O_full := C.Ψ '' chartOpenSlice C.S_fullOpen δ_sep
    let O_mid  := C.Ψ '' chartOpenSlice C.S_midOpen δ_sep
    (∀ x ∈ C.S_ext, x 1 = 0) ∧
    C.S_trim ⊆ C.S_ext ∧ C.S_midOpen ⊆ C.S_fullOpen ∧ C.S_fullOpen ⊆ C.S_ext ∧
    IsCompact (chartSlice C.S_ext (-1) 1) ∧
    IsClosed C.S_trim ∧
    IsPLHomeoOn (chartSlice C.S_ext (-1) 1) (C.Ψ '' chartSlice C.S_ext (-1) 1) C.Ψ C.Ψ_inv ∧
    chartSlice C.S_trim 0 δ_sep ⊆ chartSlice C.S_ext (-1) 1 ∧
    (∃ cells_P : List PolyCell3, IsPolyCellPartition (chartSlice C.S_trim 0 δ_sep) cells_P) ∧
    (∃ cells_Pk : List PolyCell3, IsPolyCellPartition (C.Ψ '' chartSlice C.S_trim 0 δ_sep) cells_Pk) ∧
    C.Ψ '' chartSlice C.S_trim 0 δ_sep ⊆ M_side ∧
    IsOpen O_full ∧ O_full ∩ M_side ⊆ C.Ψ '' chartSlice C.S_trim 0 δ_sep ∧
    IsOpen O_mid ∧ O_mid ⊆ C.Ψ '' chartSlice C.S_ext (-1) 1 ∧
    (∃ (P_mid : Set R3) (cells_Pmid : List PolyCell3),
      IsPolyCellPartition P_mid cells_Pmid ∧
      O_mid ⊆ P_mid ∧
      P_mid ∩ S_surf ⊆ C.Ψ '' C.S_trim ∧
      ∀ U_2d : Set R3,
        (∀ u ∈ U_2d, u 1 = 0) →
        (∀ u ∈ U_2d, ∃ r > 0, ∀ v : R3, v 1 = 0 → ‖v - u‖ < r → v ∈ U_2d) →
        U_2d ⊆ {u : R3 | u ∈ annModelMid ∧ 19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64} →
        f_ann '' U_2d ⊆ P_mid →
        f_ann '' U_2d ⊆ O_mid) ∧
    (∀ x ∈ C.S_trim, C.Ψ x ∈ S_surf) ∧
    (∀ x ∈ chartSlice C.S_ext (-1) 1, C.Ψ x ∈ S_surf → x 1 = 0) ∧
    (∀ y ∈ S_surf \ O_mid, Φ_hat (k.val + 1) y = Φ_hat k.val y) ∧
    (∀ x₀ ∈ C.S_trim \ C.S_fullOpen, Φ_hat (k.val + 1) (C.Ψ x₀) = Φ_hat k.val (C.Ψ x₀)) ∧
    (∀ x ∈ chartSlice C.S_trim 0 δ_sep,
      19 / 64 < plTorusDist (Φ_col (C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2)))) →
      plTorusDist (Φ_col (C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2)))) < 29 / 64 →
      19 / 64 < plTorusDist (Φ_col (C.Ψ x)) ∧ plTorusDist (Φ_col (C.Ψ x)) < 29 / 64)) ∧
  (∀ (h0 : 0 < charts.length) (h1 : 1 < charts.length),
    let C_out := charts[0]'h0
    let C_in  := charts[1]'h1
    (∀ u₀ ∈ annModelMid, 231 / 512 ≤ plTorusDist u₀ →
      C_out.Ψ_inv (f_ann u₀) = u₀ ∧ f_ann u₀ ∈ C_out.Ψ '' chartOpenSlice C_out.S_midOpen δ_sep ∧
      Φ_hat 1 (f_ann u₀) = 1 / 2) ∧
    (∀ v₀ ∈ annModelMid, plTorusDist v₀ ≤ 153 / 512 →
      f_ann v₀ ∉ C_out.Ψ '' chartSlice C_out.S_ext (-1) 1 ∧
      C_in.Ψ_inv (f_ann v₀) = v₀ ∧ f_ann v₀ ∈ C_in.Ψ '' chartOpenSlice C_in.S_midOpen δ_sep ∧
      Φ_hat 1 (f_ann v₀) = 0 ∧ Φ_hat 2 (f_ann v₀) = 1 / 2 ∧
      ∀ z ∈ Set.Icc (0 : ℝ) δ_sep,
        C_in.Ψ (BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) ∉ C_out.Ψ '' chartSlice C_out.S_trim 0 δ_sep))

noncomputable def slitFanTri (S_seam : Set R3) (V_seam : List R3) (τ : AnnTri3) : List AnnTri3 :=
  if @decide (τ.2.1 ∈ S_seam ∧ τ.2.2 ∈ S_seam) (Classical.propDecidable _) then
    let pts := (V_seam.filter fun v =>
      @decide (v ∈ segment ℝ τ.2.1 τ.2.2) (Classical.propDecidable _)).mergeSort
        (fun a b => @decide (inner ℝ (a - τ.2.1) (τ.2.2 - τ.2.1) ≤
                            inner ℝ (b - τ.2.1) (τ.2.2 - τ.2.1)) (Classical.propDecidable _))
    (List.finRange (pts.length - 1)).map fun k =>
      (τ.1,
       pts[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
       pts[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))
  else
    [τ]


noncomputable def slitFanSeamSurf (S_seam : Set R3) (V_seam : List R3) (L : List AnnTri3) : List AnnTri3 :=
  L.flatMap (slitFanTri S_seam V_seam)

def pcfEndStratumDom (c₁ δ_x Rm : ℝ) : Set R3 :=
  {x : R3 | c₁ ≤ |x 0| ∧ |x 0| ≤ c₁ + δ_x ∧
    Rm - 1 / 8 ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 33 / 8}


def pcfInAnnStratumDom (c₁ Rm : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c₁ ∧
    Rm - 1 / 8 ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm}


def pcfOutAnnStratumDom (c₁ Rm : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c₁ ∧
    Rm + 4 ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 33 / 8}


def pcfWideExtCollarDom (m : ℕ) (c₁ δ_x Rm : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c₁ + δ_x ∧
    Rm - 1 / 8 ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 33 / 8 ∧
    (c₁ ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ Rm ∨ Rm + 4 ≤ max (|x 1|) (|x 2|) ∨
      ∃ (s : Fin 4) (j : Fin (2 * m)), x ∈ spcWideSlabDom c₁ Rm s j)}


def pcfFatSlabBox {m : ℕ} (c₁ δ_x Rm : ℝ) (s : Fin 4) (j : Fin (2 * m)) : Set R3 :=
  rot90XY s.val '' {u : R3 | |u 0| ≤ c₁ + δ_x ∧
    Rm - 1 / 8 ≤ u 1 ∧ u 1 ≤ Rm + 33 / 8 ∧
    |u 2 - (-Rm + (4 * j.val : ℝ) + 2)| ≤ 5 / 32}


def pcfNarExcBox {m : ℕ} (c₁ δ_x Rm : ℝ) (s : Fin 4) (j : Fin (2 * m)) : Set R3 :=
  rot90XY s.val '' {u : R3 | |u 0| ≤ c₁ + δ_x / 2 ∧
    Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 65 / 16 ∧
    |u 2 - (-Rm + (4 * j.val : ℝ) + 2)| ≤ 1 / 8}

def IsSd2CombPreDisk2 (N : ℕ) (tris : List (Finset (Fin N))) : Prop :=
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
  (surf2BdryEdges N tris).Nonempty

open Classical in
noncomputable def sd2BaryBase (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) :
    Set (Fin (combSd K₀).n → ℝ) :=
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  {w₀ : Fin K₁.n → ℝ | w₀ ∈ K₁.carrier ∧ ∀ u : Fin K₁.n, u ∉ V_S₁ → w₀ u = 0}


open Classical in
noncomputable def sd2BarySheet (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ) :
    Set (Fin (combSd K₀).n → ℝ) :=
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  let L_sgn : Finset (Fin K₁.n) := Finset.univ.filter (fun u =>
    ((eV₁.symm u).1 ∩ V_S₀).Nonempty ∧ ¬ ((eV₁.symm u).1 ⊆ V_S₀) ∧
    sideOfSimp (eV₁.symm u).1 = sgn)
  {x : Fin K₁.n → ℝ | x ∈ K₁.carrier ∧
    ∑ u ∈ V_S₁, x u = 1 / 2 ∧ ∑ u ∈ L_sgn, x u = 1 / 2}


open Classical in
noncomputable def sd2BaryProj (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (x : Fin (combSd K₀).n → ℝ) : Fin (combSd K₀).n → ℝ :=
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  fun u => if u ∈ V_S₁ then 2 * x u else 0


open Classical in
noncomputable def sd2BaryFiber (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (x : Fin (combSd K₀).n → ℝ) : Fin (combSd K₀).n → ℝ :=
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  fun u => if u ∈ V_S₁ then 0 else 2 * x u


def sd2PosetCarrier (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ)
    (σ : Finset (Fin K₀.n)) : Set (Fin (combSd K₀).n → ℝ) :=
  let K₁ := combSd K₀
  {w₁ : Fin K₁.n → ℝ |
    ∃ β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn σ,
      w₁ ∈ simplexCarrier K₁.n β}


open Classical in
noncomputable def sd2FlagSet (K₀ : CombMan3)
    (v : Fin K₀.n) (e f : Finset (Fin K₀.n)) : Finset (Fin (combSd K₀).n) :=
  let eV₁ : ↥(combManSimps K₀) ≃ Fin (combSd K₀).n := (combManSimps K₀).equivFin
  Finset.univ.filter (fun u =>
    let η := (eV₁.symm u).1
    η = {v} ∨ η = e ∨ η = f)


open Classical in
noncomputable def sd2SimpWeight (K₀ : CombMan3) (s : Finset (Fin K₀.n))
    (w : Fin (combSd K₀).n → ℝ) : ℝ :=
  let eV₁ : ↥(combManSimps K₀) ≃ Fin (combSd K₀).n := (combManSimps K₀).equivFin
  if hs : s ∈ combManSimps K₀ then w (eV₁ ⟨s, hs⟩) else 0


def IsSd2PosetParamAtlas (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ) : Prop :=
  let K₁ := combSd K₀
  IsClosed (sd2BaryBase K₀ V_S₀) ∧
  IsClosed (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
  Set.MapsTo (sd2BaryProj K₀ V_S₀)
    (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) (sd2BaryBase K₀ V_S₀) ∧
  (∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
    ∀ w₀' ∈ sd2BaryBase K₀ V_S₀,
    (∀ u : Fin K₁.n, 0 < w₀' u → 0 < sd2BaryProj K₀ V_S₀ x u) →
    ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) • ((1 - σ) • sd2BaryProj K₀ V_S₀ x + σ • w₀') +
        (1 / 2 : ℝ) • sd2BaryFiber K₀ V_S₀ x ∈
        sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
  ∃ (w_tri : Finset (Fin K₀.n) → (Fin K₁.n → ℝ))
    (α_edge : Finset (Fin K₀.n) → ℝ → (Fin K₁.n → ℝ))
    (α_edge_inv : Finset (Fin K₀.n) → (Fin K₁.n → ℝ) → ℝ)
    (Φ_vert : Fin K₀.n → ℝ × ℝ → (Fin K₁.n → ℝ))
    (Φ_vert_inv : Fin K₀.n → (Fin K₁.n → ℝ) → ℝ × ℝ),
    (∀ τ ∈ S₀, ∀ e : Finset (Fin K₀.n), ∀ v : Fin K₀.n,
      let f := dTriFinset τ
      e ⊆ f → e.card = 2 → v ∈ e →
        {v} ∈ combManSimps K₀ ∧ e ∈ combManSimps K₀ ∧ f ∈ combManSimps K₀ ∧
        f.card = 3 ∧ f ⊆ V_S₀ ∧
        w_tri f ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e ∧
        sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e ⊆
          sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} ∧
        ContinuousOn (α_edge e) (Set.Icc (0 : ℝ) 1) ∧
        ContinuousOn (α_edge_inv e) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
        Set.MapsTo (α_edge e) (Set.Icc (0 : ℝ) 1)
          (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
        Set.MapsTo (α_edge_inv e) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e)
          (Set.Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, α_edge_inv e (α_edge e s) = s) ∧
        (∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e,
          α_edge e (α_edge_inv e w₁) = w₁) ∧
        ContinuousOn (Φ_vert v) (closedSquare2 1) ∧
        ContinuousOn (Φ_vert_inv v) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
        Set.MapsTo (Φ_vert v) (closedSquare2 1)
          (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
        Set.MapsTo (Φ_vert_inv v) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v})
          (closedSquare2 1) ∧
        (∀ q ∈ closedSquare2 1, Φ_vert_inv v (Φ_vert v q) = q) ∧
        (∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v},
          Φ_vert v (Φ_vert_inv v w₁) = w₁) ∧
        (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e f),
          w₀ ∈ sd2BaryBase K₀ V_S₀ ∧
          (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w_tri f ∈
            sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
        (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e e),
          ∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e,
            (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈
              sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
        (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v {v} {v}),
          ∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v},
            (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈
              sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
        (∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
          let w₀ := sd2BaryProj K₀ V_S₀ x
          let w₁ := sd2BaryFiber K₀ V_S₀ x
          w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e f) →
            x = (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∧
            w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} ∧
            ((0 < sd2SimpWeight K₀ e w₀ ∨ 0 < sd2SimpWeight K₀ f w₀) →
              w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
            (0 < sd2SimpWeight K₀ f w₀ → w₁ = w_tri f)))

open Classical in
noncomputable def sd2AnnVertFinset (S : List AnnTri3) : Finset R3 :=
  (annSurfVerts S).toFinset


open Classical in
noncomputable def annUndirEdges (S : List AnnTri3) : Finset (Finset R3) :=
  (annDirEdges S).toFinset.image (fun e => ({e.1, e.2} : Finset R3))


open Classical in
noncomputable def sd2AnnTriFinset (S : List AnnTri3) : Finset AnnTri3 :=
  S.toFinset


open Classical in
noncomputable def sd2PlanarVerts (tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    Finset (ℝ × ℝ) :=
  tris₂.toFinset.biUnion (fun t => {t.1, t.2.1, t.2.2})


open Classical in
noncomputable def sd2PlanarUndirEdges (tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    Finset (Finset (ℝ × ℝ)) :=
  (tris₂.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])).toFinset.image
    (fun e => ({e.1, e.2} : Finset (ℝ × ℝ)))


open Classical in
noncomputable def sd2JoinSimps (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ) :
    Finset (Finset (Fin (combSd K₀).n)) :=
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  (combManSimps K₁).filter (fun F =>
    (F ∩ V_S₁).Nonempty ∧ (F \ V_S₁).Nonempty ∧
    ∀ u ∈ F \ V_S₁, sideOfSimp (eV₁.symm u).1 = sgn)

def IsSd2RawStarData (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                    Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
    (Ψ_K : R3 → ℝ) (c_slit sgn : ℝ)
    (stars : List ((Fin (combSd K₀).n × Fin (combSd K₀).n ×
                    Fin (combSd K₀).n × Fin (combSd K₀).n) ×
                   PolyCell3 × R3 × List R3))
    (S_raw : List AnnTri3) : Prop :=
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  (stars.map (fun s => (s.1, s.2.1))).Nodup ∧
  S_raw = stars.flatMap (fun s => pullbackStarTris s.2.2.1 s.2.2.2) ∧
  (∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n, ∀ H : PolyCell3,
    (t₁, H) ∈ stars.map (fun s => (s.1, s.2.1)) ↔
      t₁ ∈ K₁.tets ∧
      (tetFinset t₁ ∩ V_S₁).Nonempty ∧
      (tetFinset t₁ \ V_S₁).Nonempty ∧
      (∀ u ∈ tetFinset t₁ \ V_S₁, sideOfSimp (eV₁.symm u).1 = sgn) ∧
      H ∈ cellsOfTet₁ t₁ ∧
      {y : R3 | y ∈ polyCellSet H ∧ Ψ_K y = c_slit}.Nonempty) ∧
  (∀ s ∈ stars,
    ∃ (w_H : R3) (d_H : ℝ),
      (∀ y ∈ polyCellSet s.2.1, Ψ_K y = inner ℝ w_H y + d_H) ∧
      IsSlicePolygonStar s.2.1 w_H (c_slit - d_H) 1 s.2.2.1 s.2.2.2)

noncomputable def polyChain3D (verts : List R3) : Set R3 :=
  {y : R3 | ∃ i : Fin (verts.length - 1),
    y ∈ segment ℝ
      (verts[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
      (verts[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))}


def IsChordlessSpanningArc (K : List AnnTri3) (B_bot B_top : Set R3) (γ : List R3) : Prop :=
  2 ≤ γ.length ∧
  γ.Nodup ∧
  (∀ v ∈ γ, v ∈ annSurfVerts K) ∧
  (∀ i : Fin (γ.length - 1),
    let a := γ[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))
    let b := γ[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)
    (a, b) ∈ annDirEdges K ∧ (b, a) ∈ annDirEdges K) ∧
  (∀ i j : Fin γ.length, i.val + 2 ≤ j.val →
    (γ[i.val]'i.isLt, γ[j.val]'j.isLt) ∉ annDirEdges K ∧
    (γ[j.val]'j.isLt, γ[i.val]'i.isLt) ∉ annDirEdges K) ∧
  (∀ h0 : 0 < γ.length, γ[0]'h0 ∈ B_bot) ∧
  (∀ hL : γ.length - 1 < γ.length, γ[γ.length - 1]'hL ∈ B_top) ∧
  (∀ k : Fin γ.length, 0 < k.val → k.val + 1 < γ.length →
    γ[k.val]'k.isLt ∉ annBdryCarrier K)


noncomputable def sqTubePerimPt (x₀ : ℝ) (p : ℝ × ℝ) (r₀ s : ℝ) : R3 :=
  BraidClosure.mkR3 x₀ (p.1 + (sqPerimParam r₀ s).1) (p.2 + (sqPerimParam r₀ s).2)


def sqTubeStripDom (c : ℝ) (p : ℝ × ℝ) (r₀ s_lo s_hi : ℝ) : Set R3 :=
  {x : R3 | ∃ x₀ ∈ Set.Icc (-c) c, ∃ s ∈ Set.Icc s_lo s_hi, x = sqTubePerimPt x₀ p r₀ s}


def perimNeckAt (m : ℕ) (i : Fin (4 * (128 * m - 1))) : Fin 4 × Fin (128 * m - 1) :=
  let M : ℕ := 128 * m - 1
  if h0 : i.val < M then
    (⟨0, by decide⟩, ⟨i.val, h0⟩)
  else if h1 : i.val < 2 * M then
    (⟨1, by decide⟩, ⟨2 * M - 1 - i.val, by omega⟩)
  else if h2 : i.val < 3 * M then
    (⟨2, by decide⟩, ⟨3 * M - 1 - i.val, by omega⟩)
  else
    (⟨3, by decide⟩, ⟨i.val - 3 * M, by have := i.isLt; omega⟩)


noncomputable def neckCutPerimVal (Rm : ℝ) (side : Fin 4) (s_k r_t : ℝ) : ℝ :=
  if side.val = 0 then Rm + (s_k + r_t)
  else if side.val = 1 then 3 * Rm - (s_k + r_t)
  else if side.val = 2 then 5 * Rm - (s_k + r_t)
  else 7 * Rm + (s_k + r_t)


def CutSurfByPlanesProp : Prop :=
  ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
    IsOrientedTriSurf2 S →
    (let S' := cutSurfByPlanes planes S;
     (S ≠ [] → S' ≠ []) ∧
     IsOrientedTriSurf2 S' ∧
     annSurfCarrier S' = annSurfCarrier S ∧
     annBdryCarrier S' = annBdryCarrier S ∧
     annNegTwoChi S' = annNegTwoChi S ∧
     (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
     (∀ t' ∈ S', ∀ p ∈ planes,
       (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
       (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))


def OrientedSurfGenusParityProp : Prop :=
  ∀ (K : List AnnTri3) (A₁ A₂ : Set R3),
    K ≠ [] →
    IsOrientedTriSurf2 K →
    IsPreconnected (annSurfCarrier K) →
    IsClosed A₁ →
    IsClosed A₂ →
    A₁.Nonempty →
    A₂.Nonempty →
    IsPreconnected A₁ →
    IsPreconnected A₂ →
    Disjoint A₁ A₂ →
    annBdryCarrier K = A₁ ∪ A₂ →
    ∃ g : ℕ, annNegTwoChi K = 4 * (g : ℤ)

def tcpp_rotTri (t : AnnTri3) : AnnTri3 := (t.2.1, t.2.2, t.1)


noncomputable def tcpp_splitEdgeLocal (w : R3) (b : ℝ) (e : R3 × R3) : List (R3 × R3) :=
  if @decide ((inner ℝ w e.1 - b) * (inner ℝ w e.2 - b) < 0) (Classical.propDecidable _) then
    let M := edgeRoot w b e.1 e.2
    [(e.1, M), (M, e.2)]
  else
    [e]


def tcpp_CutTriSpec (w : R3) (b : ℝ) (t : AnnTri3) (L : List AnnTri3) : Prop :=
  L ≠ [] ∧
  L.Nodup ∧
  (∀ τ ∈ L, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) ∧
  (⋃ τ ∈ L, annTriSet τ) = annTriSet t ∧
  (∀ τ₁ ∈ L, ∀ τ₂ ∈ L, τ₁ ≠ τ₂ →
    ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ≠ {τ₂.1, τ₂.2.1, τ₂.2.2}) ∧
  (∀ τ₁ ∈ L, ∀ τ₂ ∈ L,
    annTriSet τ₁ ∩ annTriSet τ₂ =
      convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2})) ∧
  (∀ τ ∈ L,
    (∀ x ∈ annTriSet τ, inner ℝ w x ≤ b) ∨ (∀ x ∈ annTriSet τ, b ≤ inner ℝ w x)) ∧
  (∀ τ ∈ L, ∀ z ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3),
    z ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∨
    ∃ e ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)),
      (inner ℝ w e.1 - b) * (inner ℝ w e.2 - b) < 0 ∧ z = edgeRoot w b e.1 e.2) ∧
  (∃ chords : List (R3 × R3),
    (chords ++ chords.map Prod.swap).Nodup ∧
    (∀ c ∈ chords, c.1 ≠ c.2 ∧ openSegment ℝ c.1 c.2 ⊆ surfTriOpen t) ∧
    (annDirEdges L).Perm
      (([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)].flatMap (tcpp_splitEdgeLocal w b)) ++
        (chords ++ chords.map Prod.swap)))

def combLinFanArrows {α : Type*} (us : List α) : List (α × α) :=
  (List.finRange (us.length - 1)).map fun i =>
    (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
     us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))


def slitPi {n k : ℕ} (alpha : List (Fin n)) (hk_len : alpha.length = k + 1)
    (x : Fin (n + (k + 1))) : Fin n :=
  if hx : x.val < n then ⟨x.val, hx⟩
  else alpha[x.val - n]'(by have := x.isLt; omega)


def slitCorner {n k : ℕ} (alpha : List (Fin n)) (hk_len : alpha.length = k + 1)
    (minusVerts : Fin (k + 1) → List (Fin n))
    (v : Fin n) (arr : Fin n × Fin n) : Fin (n + (k + 1)) :=
  match (List.finRange (k + 1)).find? (fun i =>
    decide (alpha[i.val]'(by have := i.isLt; omega) = v ∧
      arr ∈ combLinFanArrows (minusVerts i))) with
  | some i => Fin.natAdd n i
  | none   => Fin.castAdd (k + 1) v


def slitTris {n k : ℕ} (tris : List (CombTri n))
    (alpha : List (Fin n)) (hk_len : alpha.length = k + 1)
    (minusVerts : Fin (k + 1) → List (Fin n)) : List (CombTri (n + (k + 1))) :=
  tris.map fun t =>
    (slitCorner alpha hk_len minusVerts t.1 (t.2.1, t.2.2),
     slitCorner alpha hk_len minusVerts t.2.1 (t.2.2, t.1),
     slitCorner alpha hk_len minusVerts t.2.2 (t.1, t.2.1))


def slitBdryCut {n k : ℕ} (cyc_in cyc_out : List (Fin n))
    (hIn : 0 < cyc_in.length) (hOut : 0 < cyc_out.length)
    (s_in s_out : ℕ) (alpha : List (Fin n)) (hk_len : alpha.length = k + 1) :
    List (Fin (n + (k + 1))) :=
  let hRev : 0 < cyc_out.reverse.length :=
    Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm
  [Fin.natAdd n ⟨0, Nat.zero_lt_succ k⟩] ++
  ((List.range (cyc_in.length - 1)).map fun r =>
    Fin.castAdd (k + 1) (cycGet cyc_in hIn ((s_in : ℤ) + ((r + 1 : ℕ) : ℤ)))) ++
  ((List.finRange k).map fun i =>
    Fin.castAdd (k + 1) (alpha[i.val]'(by have := i.isLt; omega))) ++
  [Fin.castAdd (k + 1) (alpha[k]'(by omega))] ++
  ((List.range (cyc_out.length - 1)).map fun r =>
    Fin.castAdd (k + 1) (cycGet cyc_out.reverse hRev
      ((s_out : ℤ) + ((cyc_out.length - 1 - r : ℕ) : ℤ)))) ++
  ((List.finRange k).map fun m =>
    Fin.natAdd n ⟨k - m.val, by have := m.isLt; omega⟩)


def IsValidAnnulusSlitData (n k s_in s_out : ℕ) (tris : List (CombTri n))
    (cyc_in cyc_out : List (Fin n)) (hIn : 0 < cyc_in.length) (hOut : 0 < cyc_out.length)
    (alpha : List (Fin n)) (hk_len : alpha.length = k + 1)
    (plusVerts minusVerts : Fin (k + 1) → List (Fin n)) : Prop :=
  let hRev : 0 < cyc_out.reverse.length :=
    Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm
  1 ≤ k ∧
  alpha.Nodup ∧
  s_in < cyc_in.length ∧
  cycGet cyc_in hIn (s_in : ℤ) = alpha[0]'(by omega) ∧
  s_out < cyc_out.length ∧
  cycGet cyc_out.reverse hRev (s_out : ℤ) = alpha[k]'(by omega) ∧
  (∀ i : Fin (k + 1), alpha[i.val]'(by have := i.isLt; omega) ∈ cyc_in ↔ i.val = 0) ∧
  (∀ i : Fin (k + 1), alpha[i.val]'(by have := i.isLt; omega) ∈ cyc_out ↔ i.val = k) ∧
  (∀ i : Fin k,
    (alpha[i.val]'(by have := i.isLt; omega),
     alpha[i.val + 1]'(by have := i.isLt; omega)) ∈ combDirEdges tris ∧
    (alpha[i.val + 1]'(by have := i.isLt; omega),
     alpha[i.val]'(by have := i.isLt; omega)) ∈ combDirEdges tris) ∧
  (∀ i j : Fin (k + 1), i.val + 2 ≤ j.val →
    ∀ t ∈ tris, ¬ (alpha[i.val]'(by have := i.isLt; omega) ∈ combTriFinset t ∧
                   alpha[j.val]'(by have := j.isLt; omega) ∈ combTriFinset t)) ∧
  (∀ i : Fin (k + 1),
    let v_i := alpha[i.val]'(by have := i.isLt; omega)
    let pv := plusVerts i
    let mv := minusVerts i
    2 ≤ pv.length ∧ pv.Nodup ∧ v_i ∉ pv ∧
    2 ≤ mv.length ∧ mv.Nodup ∧ v_i ∉ mv ∧
    (combLinkArrows tris v_i).Perm (combLinFanArrows pv ++ combLinFanArrows mv) ∧
    (∀ u : Fin n, u ∉ alpha → ¬ (u ∈ pv ∧ u ∈ mv)) ∧
    (∀ _h0 : i.val = 0, ∀ _hk1 : 1 ≤ k, ∀ hp : 0 < pv.length, ∀ hm : 0 < mv.length,
      pv[0]'hp = alpha[1]'(by omega) ∧
      pv[pv.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one) =
        cycGet cyc_in hIn ((s_in : ℤ) + ((cyc_in.length - 1 : ℕ) : ℤ)) ∧
      mv[0]'hm = cycGet cyc_in hIn ((s_in : ℤ) + 1) ∧
      mv[mv.length - 1]'(Nat.sub_lt hm Nat.zero_lt_one) = alpha[1]'(by omega)) ∧
    (∀ hmid : 0 < i.val ∧ i.val < k, ∀ hp : 0 < pv.length, ∀ hm : 0 < mv.length,
      pv[0]'hp = alpha[i.val + 1]'(by omega) ∧
      pv[pv.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one) = alpha[i.val - 1]'(by omega) ∧
      mv[0]'hm = alpha[i.val - 1]'(by omega) ∧
      mv[mv.length - 1]'(Nat.sub_lt hm Nat.zero_lt_one) = alpha[i.val + 1]'(by omega)) ∧
    (∀ _hk_eq : i.val = k, ∀ hp : 0 < pv.length, ∀ hm : 0 < mv.length,
      pv[0]'hp = cycGet cyc_out.reverse hRev
        ((s_out : ℤ) + ((cyc_out.length - 1 : ℕ) : ℤ)) ∧
      pv[pv.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one) = alpha[k - 1]'(by omega) ∧
      mv[0]'hm = alpha[k - 1]'(by omega) ∧
      mv[mv.length - 1]'(Nat.sub_lt hm Nat.zero_lt_one) =
        cycGet cyc_out.reverse hRev ((s_out : ℤ) + 1)))

noncomputable def lift02 (p : ℝ × ℝ) : R3 :=
  BraidClosure.mkR3 p.1 0 p.2


noncomputable def paraLeftPt (x_in0 x_out0 y : ℝ) : ℝ × ℝ :=
  ((1 - y) * x_in0 + y * x_out0, y)


def slantedPara3 (x_in0 x_out0 : ℝ) : Set R3 :=
  {u : R3 | u 1 = 0 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1 ∧
    (1 - u 2) * x_in0 + u 2 * x_out0 ≤ u 0 ∧
    u 0 ≤ (1 - u 2) * x_in0 + u 2 * x_out0 + 4}


def slantedParaBdry3 (x_in0 x_out0 : ℝ) : Set R3 :=
  {u : R3 | u ∈ slantedPara3 x_in0 x_out0 ∧
    (u 2 = 0 ∨ u 2 = 1 ∨
     u 0 = (1 - u 2) * x_in0 + u 2 * x_out0 ∨
     u 0 = (1 - u 2) * x_in0 + u 2 * x_out0 + 4)}

noncomputable def toE2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i.val = 0 then p.1 else p.2)


open Classical in
noncomputable def triLocalAngle2D (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  if x ∉ triHull2D t then 0
  else if x = t.1 then EuclideanGeometry.angle (toE2 t.2.1) (toE2 t.1) (toE2 t.2.2)
  else if x = t.2.1 then EuclideanGeometry.angle (toE2 t.2.2) (toE2 t.2.1) (toE2 t.1)
  else if x = t.2.2 then EuclideanGeometry.angle (toE2 t.1) (toE2 t.2.2) (toE2 t.2.1)
  else if x ∈ triInt2D t then 2 * Real.pi
  else Real.pi

def HasLocalJoinRayData (W_core S_car : Set R3)
    (stars_base : List (R3 × List R3)) : Prop :=
  ∀ q ∈ S_car,
    ∃ (d_q : R3) (ε_q : ℝ),
      d_q ≠ 0 ∧
      0 < ε_q ∧
      (∀ y₁ ∈ S_car ∩ Metric.ball q ε_q,
       ∀ y₂ ∈ S_car ∩ Metric.ball q ε_q,
       ∀ lam : ℝ, y₂ - y₁ = lam • d_q → lam = 0) ∧
      (∀ s ∈ stars_base, ∀ t ∈ pullbackStarTris s.1 s.2,
       q ∈ annTriSet t → 0 < det3Vec (t.2.1 - t.1) d_q (t.2.2 - t.1)) ∧
      (q ∈ interior W_core →
       ∀ r_q : ℝ, 0 < r_q → r_q < ε_q → Metric.closedBall q r_q ⊆ W_core →
         ∃ δ_lift : ℝ, 0 < δ_lift ∧
           ∀ z₀ : R3, ‖z₀ - q‖ < δ_lift →
             ∃ s_t : ℝ, z₀ + s_t • d_q ∈ S_car ∩ Metric.closedBall q r_q)

noncomputable def sd2TetOppHalfspace {n : ℕ} (pos : Fin n → R3)
    (t₁ : Fin n × Fin n × Fin n × Fin n) (u_opp : Fin n) : R3 × ℝ :=
  let T : Tet3 := (pos t₁.1, pos t₁.2.1, pos t₁.2.2.1, pos t₁.2.2.2)
  if u_opp = t₁.1 then
    (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T)
  else if u_opp = t₁.2.1 then
    (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1)
  else if u_opp = t₁.2.2.1 then
    (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1)
  else
    (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1)


noncomputable def sd2JoinDir (K₁ : CombMan3) (V_S₁ F : Finset (Fin K₁.n)) : R3 :=
  K₁.geomMap (simpBarycenter K₁.n (F \ V_S₁)) -
    K₁.geomMap (simpBarycenter K₁.n (F ∩ V_S₁))


def IsSd2JoinSupportSpec (K₁ : CombMan3) (V_S₁ : Finset (Fin K₁.n))
    (J_sgn : Finset (Finset (Fin K₁.n)))
    (cellsOfTet₁ : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3)
    (Ψ_K : R3 → ℝ) (c_slit : ℝ) (S_raw : List AnnTri3)
    (stars : List ((Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) ×
                    PolyCell3 × R3 × List R3))
    (minSimpV : R3 → Finset (Fin K₁.n))
    (minSimpE : Finset R3 → Finset (Fin K₁.n))
    (minSimpT : AnnTri3 → Finset (Fin K₁.n)) : Prop :=
  0 < c_slit ∧ c_slit < 1 ∧
  IsOrientedTriSurf2 S_raw ∧
  (K₁.tets.map tetFinset).Nodup ∧
  Set.InjOn K₁.geomMap K₁.carrier ∧
  ContinuousOn Ψ_K (K₁.geomMap '' K₁.carrier) ∧
  J_sgn ⊆ combManSimps K₁ ∧
  (∀ F ∈ J_sgn,
    (F ∩ V_S₁).Nonempty ∧ (F \ V_S₁).Nonempty ∧
    ∃ t₁ ∈ K₁.tets, F ⊆ tetFinset t₁ ∧ tetFinset t₁ ∈ J_sgn) ∧
  (∀ F ∈ J_sgn, ∀ F' : Finset (Fin K₁.n),
    F' ⊆ F → (F' ∩ V_S₁).Nonempty → (F' \ V_S₁).Nonempty → F' ∈ J_sgn) ∧
  (∀ t₁ ∈ K₁.tets, tetFinset t₁ ∈ J_sgn →
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    (tetFinset t₁).card = 4 ∧
    0 < tetDet T ∧
    polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ∧
    (∃ B : R3 → (Fin K₁.n → ℝ),
      Continuous B ∧ ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁), B (K₁.geomMap w) = w) ∧
    (∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      K₁.geomMap w ∈ interior (polyCellSet (tetCell T)) ↔ ∀ u ∈ tetFinset t₁, 0 < w u) ∧
    (∀ u_opp ∈ tetFinset t₁,
      let hp := sd2TetOppHalfspace K₁.pos t₁ u_opp
      hp ∈ tetCell T ∧ hp.1 ≠ 0 ∧
      ∀ y ∈ polyCellSet (tetCell T),
        (inner ℝ hp.1 y = hp.2 ↔
          y ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u_opp}))) ∧
    IsPolyCellPartition (polyCellSet (tetCell T)) (cellsOfTet₁ t₁) ∧
    (∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁), Ψ_K q₀ = 0) ∧
    (∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁), Ψ_K q₁ = 1) ∧
    (∀ H ∈ cellsOfTet₁ t₁,
      (∃ y₀ ∈ polyCellSet H, Ψ_K y₀ < 1) →
      ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) →
      ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
      ∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁),
        (3 / 10 : ℝ) ≤ inner ℝ w (q₁ - q₀)) ∧
    (∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
     ∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁),
     ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
     ∀ s : ℝ, 0 < s → y₂ - y₁ = s • (q₁ - q₀) → Ψ_K y₁ < 1 → Ψ_K y₁ < Ψ_K y₂)) ∧
  (stars.map (fun s => (s.1, s.2.1))).Nodup ∧
  S_raw = stars.flatMap (fun s => pullbackStarTris s.2.2.1 s.2.2.2) ∧
  (∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n, ∀ H : PolyCell3,
    (t₁, H) ∈ stars.map (fun s => (s.1, s.2.1)) ↔
      t₁ ∈ K₁.tets ∧ tetFinset t₁ ∈ J_sgn ∧ H ∈ cellsOfTet₁ t₁ ∧
      {y : R3 | y ∈ polyCellSet H ∧ Ψ_K y = c_slit}.Nonempty) ∧
  (∀ s ∈ stars,
    ∃ (w_H : R3) (d_H : ℝ),
      (∀ y ∈ polyCellSet s.2.1, Ψ_K y = inner ℝ w_H y + d_H) ∧
      IsSlicePolygonStar s.2.1 w_H (c_slit - d_H) 1 s.2.2.1 s.2.2.2) ∧
  (∀ v ∈ sd2AnnVertFinset S_raw,
    Ψ_K v = c_slit ∧ minSimpV v ∈ J_sgn ∧
    ∀ F ∈ combManSimps K₁, v ∈ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpV v ⊆ F) ∧
  (∀ e ∈ annUndirEdges S_raw,
    minSimpE e = e.biUnion minSimpV ∧ minSimpE e ∈ J_sgn ∧
    ∀ F ∈ combManSimps K₁, (e : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpE e ⊆ F) ∧
  (∀ t ∈ sd2AnnTriFinset S_raw,
    minSimpT t = minSimpV t.1 ∪ minSimpV t.2.1 ∪ minSimpV t.2.2 ∧
    (minSimpT t).card = 4 ∧ minSimpT t ∈ J_sgn ∧
    ∀ F ∈ combManSimps K₁,
      ({t.1, t.2.1, t.2.2} : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpT t ⊆ F) ∧
  (∀ s ∈ stars, ∀ t ∈ pullbackStarTris s.2.2.1 s.2.2.2,
    minSimpV s.2.2.1 = tetFinset s.1 ∧ minSimpT t = tetFinset s.1)

noncomputable def cut2cldSimpOf (K' : ZHCombMan3) (j : Fin (cut2cSdCard K')) :
    Finset (Fin K'.n) :=
  ((cut2cSdEquiv K').symm j).1


open Classical in
def IsCut2CLDLidBaseSpec (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
    {N₂ : ℕ} (cyc₂_m cyc₂_p : List (Fin N₂)) (vMap : Fin N₂ → Fin K'.n)
    (u : Fin N₂) (b : Bool) (us : List (Fin N₂)) : Prop :=
  let N := cut2cSdCard K'
  let L_lid := cut2cLidTris K' h' c₁ vMap u b
  let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
  let D_b : List (Finset (Fin K'.n)) := cut2clHemiTris K' h' c₁ vMap u b
  let V_int : Finset (Fin K'.n) := (surf2Verts K'.n D_b) \ B_u
  let E_D : Finset (Finset (Fin K'.n)) := surf2Edges K'.n D_b
  let E_α : Finset (Finset (Fin K'.n)) :=
    if u ∉ cyc₂_m ∧ u ∉ cyc₂_p then
      ((List.finRange us.length).map (fun i =>
        ({vMap (us[i.val]'i.isLt),
          vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
          Finset (Fin K'.n)))).toFinset
    else
      ((List.finRange (us.length - 1)).map (fun i =>
        ({vMap (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))),
          vMap (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))} :
          Finset (Fin K'.n)))).toFinset
  let E_bdryK : Finset (Finset (Fin K'.n)) :=
    E_D.filter (fun e => ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e))
  L_lid ≠ [] ∧
  L_lid.Nodup ∧
  (∀ τ ∈ L_lid, τ.card = 3) ∧
  Function.Injective (cut2cldSimpOf K') ∧
  (∀ s ∈ cut2cSdFinset K', ∃ j : Fin N, cut2cldSimpOf K' j = s) ∧
  (∀ τ : Finset (Fin N),
    τ ∈ L_lid ↔
      ∃ (j₁ j₂ j₃ : Fin N) (f : Finset (Fin K'.n)) (w x : Fin K'.n),
        f ∈ D_b ∧ w ∈ f ∩ V_int ∧ x ∈ f \ {w} ∧
        cut2cldSimpOf K' j₁ = {(vMap u), w} ∧
        cut2cldSimpOf K' j₂ = {(vMap u), w, x} ∧
        cut2cldSimpOf K' j₃ = insert (vMap u) f ∧
        τ = {j₁, j₂, j₃}) ∧
  (∀ j ∈ surf2Verts N L_lid,
    (vMap u) ∈ cut2cldSimpOf K' j ∧
    ((cut2cldSimpOf K' j).card = 2 ∨ (cut2cldSimpOf K' j).card = 3 ∨ (cut2cldSimpOf K' j).card = 4)) ∧
  (∀ s : Finset (Fin K'.n),
    (∃ j ∈ surf2Verts N L_lid, (cut2cldSimpOf K' j).card = 2 ∧ cut2cldSimpOf K' j = s) ↔
      ∃ w ∈ V_int, s = {(vMap u), w}) ∧
  (∀ s : Finset (Fin K'.n),
    (∃ j ∈ surf2Verts N L_lid, (cut2cldSimpOf K' j).card = 3 ∧ cut2cldSimpOf K' j = s) ↔
      ∃ e ∈ E_D \ E_α, s = insert (vMap u) e) ∧
  (∀ s : Finset (Fin K'.n),
    (∃ j ∈ surf2Verts N L_lid, (cut2cldSimpOf K' j).card = 4 ∧ cut2cldSimpOf K' j = s) ↔
      ∃ f ∈ D_b, s = insert (vMap u) f) ∧
  (∀ e_lid ∈ surf2Edges N L_lid,
    (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 1 ∨
    (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 2) ∧
  (∀ e_lid ∈ surf2Edges N L_lid,
    ∃ j_a j_b : Fin N,
      e_lid = {j_a, j_b} ∧
      cut2cldSimpOf K' j_a ⊂ cut2cldSimpOf K' j_b ∧
      (((cut2cldSimpOf K' j_a).card = 2 ∧ ((cut2cldSimpOf K' j_b).card = 3 ∨ (cut2cldSimpOf K' j_b).card = 4)) ∨
       ((cut2cldSimpOf K' j_a).card = 3 ∧ (cut2cldSimpOf K' j_b).card = 4))) ∧
  (∀ j_a j_b : Fin N,
    ({j_a, j_b} ∈ surf2Edges N L_lid ∧ (cut2cldSimpOf K' j_a).card = 2 ∧ (cut2cldSimpOf K' j_b).card = 3) →
    ((L_lid.filter (fun τ => decide ({j_a, j_b} ⊆ τ))).length = 1 ↔
      ∃ e ∈ E_bdryK, ∃ w ∈ e ∩ V_int,
        cut2cldSimpOf K' j_a = {(vMap u), w} ∧ cut2cldSimpOf K' j_b = insert (vMap u) e)) ∧
  (∀ e_lid ∈ surf2Edges N L_lid,
    ((∃ j_a ∈ e_lid, (cut2cldSimpOf K' j_a).card = 2) ∧ (∃ j_c ∈ e_lid, (cut2cldSimpOf K' j_c).card = 4)) →
    (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 2) ∧
  (∀ j_b j_c : Fin N,
    ({j_b, j_c} ∈ surf2Edges N L_lid ∧ (cut2cldSimpOf K' j_b).card = 3 ∧ (cut2cldSimpOf K' j_c).card = 4) ↔
      ∃ e ∈ E_D \ E_α, ∃ f ∈ D_b,
        e ⊆ f ∧ cut2cldSimpOf K' j_b = insert (vMap u) e ∧ cut2cldSimpOf K' j_c = insert (vMap u) f) ∧
  (∀ e_lid : Finset (Fin N),
    e_lid ∈ surf2BdryEdges N L_lid ↔
      (∃ (j₁ j₂ : Fin N) (e : Finset (Fin K'.n)) (w : Fin K'.n),
        e ∈ E_bdryK ∧ w ∈ e ∩ V_int ∧
        cut2cldSimpOf K' j₁ = {(vMap u), w} ∧ cut2cldSimpOf K' j₂ = insert (vMap u) e ∧ e_lid = {j₁, j₂}) ∨
      (∃ (j₂ j₃ : Fin N) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (y w : Fin K'.n),
        t ∈ K'.tets ∧ y ∈ B_u ∧ w ∈ V_int ∧
        ({(vMap u), y, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
        cut2cldSimpOf K' j₂ = {(vMap u), y, w} ∧ cut2cldSimpOf K' j₃ = zhTetFinset t ∧ e_lid = {j₂, j₃}))

open Classical in
noncomputable def sd2SimpBasis (K₀ : CombMan3) (s : Finset (Fin K₀.n)) :
    Fin (combSd K₀).n → ℝ :=
  let eV₁ : ↥(combManSimps K₀) ≃ Fin (combSd K₀).n := (combManSimps K₀).equivFin
  if hs : s ∈ combManSimps K₀ then Pi.single (eV₁ ⟨s, hs⟩) 1 else 0


open Classical in
noncomputable def sd2FlagBaseCrush (K₀ : CombMan3)
    (v : Fin K₀.n) (e f : Finset (Fin K₀.n))
    (w₀ : Fin (combSd K₀).n → ℝ) : Fin (combSd K₀).n → ℝ :=
  let lv := sd2SimpWeight K₀ {v} w₀
  let le := sd2SimpWeight K₀ e w₀
  let lf := sd2SimpWeight K₀ f w₀
  let vt := lv
  let et := max (0 : ℝ) (le - (1 / 3 : ℝ) * lv)
  let ft := max (0 : ℝ) ((4 / 3 : ℝ) * lf - 1 / 3)
  let S := max (1 / 2 : ℝ) (vt + et + ft)
  (vt / S) • sd2SimpBasis K₀ {v} +
    (et / S) • sd2SimpBasis K₀ e +
    (ft / S) • sd2SimpBasis K₀ f


noncomputable def sd2EdgeJoinPath (K₀ : CombMan3)
    (w_tri : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ))
    (α_edge : Finset (Fin K₀.n) → ℝ → (Fin (combSd K₀).n → ℝ))
    (α_edge_inv : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ) → ℝ)
    (e f : Finset (Fin K₀.n)) (u : ℝ) : Fin (combSd K₀).n → ℝ :=
  let s_ef := α_edge_inv e (w_tri f)
  α_edge e ((1 - u) * (1 / 2 : ℝ) + u * s_ef)


noncomputable def sd2EdgeLerp (K₀ : CombMan3)
    (α_edge : Finset (Fin K₀.n) → ℝ → (Fin (combSd K₀).n → ℝ))
    (α_edge_inv : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ) → ℝ)
    (e : Finset (Fin K₀.n)) (t : ℝ)
    (a b : Fin (combSd K₀).n → ℝ) : Fin (combSd K₀).n → ℝ :=
  let sa := α_edge_inv e a
  let sb := α_edge_inv e b
  α_edge e ((1 - t) * sa + t * sb)


open Classical in
noncomputable def sd2FlagFiberMap (K₀ : CombMan3)
    (w_tri : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ))
    (α_edge : Finset (Fin K₀.n) → ℝ → (Fin (combSd K₀).n → ℝ))
    (α_edge_inv : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ) → ℝ)
    (Φ_vert : Fin K₀.n → ℝ × ℝ → (Fin (combSd K₀).n → ℝ))
    (Φ_vert_inv : Fin K₀.n → (Fin (combSd K₀).n → ℝ) → ℝ × ℝ)
    (v : Fin K₀.n) (e f : Finset (Fin K₀.n))
    (w₀ : Fin (combSd K₀).n → ℝ) : Fin (combSd K₀).n → ℝ :=
  let le := sd2SimpWeight K₀ e w₀
  let lf := sd2SimpWeight K₀ f w₀
  let r₁ := max (0 : ℝ) (min 1 (4 * lf))
  let r₂ := max (0 : ℝ) (min 1 ((7 * le) / max (3 / 4 : ℝ) (1 - lf)))
  let p_vf := Φ_vert_inv v (w_tri f)
  let g_ef := Φ_vert_inv v (sd2EdgeJoinPath K₀ w_tri α_edge α_edge_inv e f r₁)
  let q : ℝ × ℝ :=
    ((1 - r₂) * (r₁ * p_vf.1) + r₂ * g_ef.1,
     (1 - r₂) * (r₁ * p_vf.2) + r₂ * g_ef.2)
  Φ_vert v q


open Classical in
noncomputable def sd2FlagSection (K₀ : CombMan3)
    (w_tri : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ))
    (α_edge : Finset (Fin K₀.n) → ℝ → (Fin (combSd K₀).n → ℝ))
    (α_edge_inv : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ) → ℝ)
    (Φ_vert : Fin K₀.n → ℝ × ℝ → (Fin (combSd K₀).n → ℝ))
    (Φ_vert_inv : Fin K₀.n → (Fin (combSd K₀).n → ℝ) → ℝ × ℝ)
    (v : Fin K₀.n) (e f : Finset (Fin K₀.n))
    (w₀ : Fin (combSd K₀).n → ℝ) : Fin (combSd K₀).n → ℝ :=
  (1 / 2 : ℝ) • sd2FlagBaseCrush K₀ v e f w₀ +
    (1 / 2 : ℝ) • sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f w₀


open Classical in
noncomputable def sd2FlagStage2Fiber (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (w_tri : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ))
    (α_edge : Finset (Fin K₀.n) → ℝ → (Fin (combSd K₀).n → ℝ))
    (α_edge_inv : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ) → ℝ)
    (Φ_vert : Fin K₀.n → ℝ × ℝ → (Fin (combSd K₀).n → ℝ))
    (Φ_vert_inv : Fin K₀.n → (Fin (combSd K₀).n → ℝ) → ℝ × ℝ)
    (v : Fin K₀.n) (e f : Finset (Fin K₀.n))
    (t : ℝ) (x : Fin (combSd K₀).n → ℝ) : Fin (combSd K₀).n → ℝ :=
  let w₀ := sd2BaryProj K₀ V_S₀ x
  let w₁ := sd2BaryFiber K₀ V_S₀ x
  let lv := sd2SimpWeight K₀ {v} w₀
  let le := sd2SimpWeight K₀ e w₀
  let lf := sd2SimpWeight K₀ f w₀
  let w₁p := sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f w₀
  let qa := Φ_vert_inv v w₁
  let qb := Φ_vert_inv v w₁p
  let q_hv : ℝ × ℝ := ((1 - t) * qa.1 + t * qb.1, (1 - t) * qa.2 + t * qb.2)
  if (1 / 4 : ℝ) ≤ lf then
    w_tri f
  else if (1 / 6 : ℝ) * lv ≤ le then
    let θ := max (0 : ℝ) (min 1 ((6 * le - lv) / max (1 / 4 : ℝ) (3 * le)))
    let q_he := Φ_vert_inv v (sd2EdgeLerp K₀ α_edge α_edge_inv e t w₁ w₁p)
    Φ_vert v (((1 - θ) * q_hv.1 + θ * q_he.1), ((1 - θ) * q_hv.2 + θ * q_he.2))
  else
    Φ_vert v q_hv


open Classical in
noncomputable def sd2FlagHomotopy (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (w_tri : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ))
    (α_edge : Finset (Fin K₀.n) → ℝ → (Fin (combSd K₀).n → ℝ))
    (α_edge_inv : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ) → ℝ)
    (Φ_vert : Fin K₀.n → ℝ × ℝ → (Fin (combSd K₀).n → ℝ))
    (Φ_vert_inv : Fin K₀.n → (Fin (combSd K₀).n → ℝ) → ℝ × ℝ)
    (v : Fin K₀.n) (e f : Finset (Fin K₀.n))
    (q : ℝ × (Fin (combSd K₀).n → ℝ)) : Fin (combSd K₀).n → ℝ :=
  let s := q.1
  let x := q.2
  let w₀ := sd2BaryProj K₀ V_S₀ x
  let w₁ := sd2BaryFiber K₀ V_S₀ x
  let w₀p := sd2FlagBaseCrush K₀ v e f w₀
  if s ≤ (1 / 2 : ℝ) then
    let σ := 2 * s
    (1 / 2 : ℝ) • ((1 - σ) • w₀ + σ • w₀p) + (1 / 2 : ℝ) • w₁
  else
    let t := 2 * s - 1
    let W₁ := sd2FlagStage2Fiber K₀ V_S₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f t x
    (1 / 2 : ℝ) • w₀p + (1 / 2 : ℝ) • W₁


def IsSd2SingleFlagSpec (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ)
    (w_tri : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ))
    (α_edge : Finset (Fin K₀.n) → ℝ → (Fin (combSd K₀).n → ℝ))
    (α_edge_inv : Finset (Fin K₀.n) → (Fin (combSd K₀).n → ℝ) → ℝ)
    (Φ_vert : Fin K₀.n → ℝ × ℝ → (Fin (combSd K₀).n → ℝ))
    (Φ_vert_inv : Fin K₀.n → (Fin (combSd K₀).n → ℝ) → ℝ × ℝ)
    (v : Fin K₀.n) (e f : Finset (Fin K₀.n)) : Prop :=
  let K₁ := combSd K₀
  IsClosed (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
  (∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
    ∀ w₀' ∈ sd2BaryBase K₀ V_S₀,
    (∀ u : Fin K₁.n, 0 < w₀' u → 0 < sd2BaryProj K₀ V_S₀ x u) →
    ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) • ((1 - σ) • sd2BaryProj K₀ V_S₀ x + σ • w₀') +
        (1 / 2 : ℝ) • sd2BaryFiber K₀ V_S₀ x ∈
        sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
  {v} ∈ combManSimps K₀ ∧ e ∈ combManSimps K₀ ∧ f ∈ combManSimps K₀ ∧
  e.card = 2 ∧ f.card = 3 ∧
  w_tri f ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e ∧
  sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e ⊆
    sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} ∧
  ContinuousOn (α_edge e) (Set.Icc (0 : ℝ) 1) ∧
  ContinuousOn (α_edge_inv e) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
  Set.MapsTo (α_edge e) (Set.Icc (0 : ℝ) 1)
    (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
  Set.MapsTo (α_edge_inv e) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e)
    (Set.Icc (0 : ℝ) 1) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, α_edge_inv e (α_edge e s) = s) ∧
  (∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e,
    α_edge e (α_edge_inv e w₁) = w₁) ∧
  ContinuousOn (Φ_vert v) (closedSquare2 1) ∧
  ContinuousOn (Φ_vert_inv v) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
  Set.MapsTo (Φ_vert v) (closedSquare2 1)
    (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
  Set.MapsTo (Φ_vert_inv v) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v})
    (closedSquare2 1) ∧
  (∀ q ∈ closedSquare2 1, Φ_vert_inv v (Φ_vert v q) = q) ∧
  (∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v},
    Φ_vert v (Φ_vert_inv v w₁) = w₁) ∧
  (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e f),
    w₀ ∈ sd2BaryBase K₀ V_S₀ ∧
    (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w_tri f ∈
      sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
  (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e e),
    ∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e,
      (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈
        sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
  (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v {v} {v}),
    ∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v},
      (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈
        sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
  (∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
    let w₀ := sd2BaryProj K₀ V_S₀ x
    let w₁ := sd2BaryFiber K₀ V_S₀ x
    w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e f) →
      x = (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∧
      w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} ∧
      ((0 < sd2SimpWeight K₀ e w₀ ∨ 0 < sd2SimpWeight K₀ f w₀) →
        w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
      (0 < sd2SimpWeight K₀ f w₀ → w₁ = w_tri f))


def HasSd2FlagBaseCrushProps (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (v : Fin K₀.n) (e f : Finset (Fin K₀.n)) : Prop :=
  let K₁ := combSd K₀
  Continuous (sd2BaryProj K₀ V_S₀) ∧
  Continuous (sd2BaryFiber K₀ V_S₀) ∧
  (∀ s : Finset (Fin K₀.n), Continuous (sd2SimpWeight K₀ s)) ∧
  IsClosed (simplexCarrier K₁.n (sd2FlagSet K₀ v e f)) ∧
  Continuous (sd2FlagBaseCrush K₀ v e f) ∧
  (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e f),
    let lv := sd2SimpWeight K₀ {v} w₀
    let le := sd2SimpWeight K₀ e w₀
    let lf := sd2SimpWeight K₀ f w₀
    let w₀' := sd2FlagBaseCrush K₀ v e f w₀
    0 ≤ lv ∧ 0 ≤ le ∧ 0 ≤ lf ∧ lv + le + lf = 1 ∧
    w₀' ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e f) ∧
    (∀ u : Fin K₁.n, 0 < w₀' u → 0 < w₀ u) ∧
    (lf ≤ (1 / 4 : ℝ) → w₀' ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e e)) ∧
    (lf ≤ (1 / 4 : ℝ) → le ≤ (1 / 3 : ℝ) * lv →
      w₀' ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v {v} {v})))

def csus_CubeConeChartProp : Prop :=
  ∀ (V_γ : List R3), SegmentSimple V_γ → plEdgeUnion V_γ ⊆ plCubeBdry 1 →
    ∃ α_hat α_hat_inv : R3 → R3,
      IsPLHomeoOn (closedCube3 1) (closedCube3 1) α_hat α_hat_inv ∧
      α_hat 0 = 0 ∧
      α_hat '' openCube3 1 = openCube3 1 ∧
      α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} =
        {z : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, z = s • q}


noncomputable def csus_rA (r₁' δ_col : ℝ) : ℝ :=
  (2 / 3 : ℝ) * r₁' + (1 / 3 : ℝ) * (39 / 128 + δ_col)


noncomputable def csus_rB (r₁' δ_col : ℝ) : ℝ :=
  (1 / 3 : ℝ) * r₁' + (2 / 3 : ℝ) * (39 / 128 + δ_col)


noncomputable def csus_rC (r₂' δ_col : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (57 / 128 - δ_col) + (1 / 3 : ℝ) * r₂'


noncomputable def csus_rD (r₂' δ_col : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (57 / 128 - δ_col) + (2 / 3 : ℝ) * r₂'


noncomputable def csus_theta (Φ_col : R3 → R3) (r₁' r₂' δ_col : ℝ) (y : R3) : ℝ :=
  let r := plTorusDist (Φ_col y)
  let r_a := csus_rA r₁' δ_col
  let r_b := csus_rB r₁' δ_col
  let r_c := csus_rC r₂' δ_col
  let r_d := csus_rD r₂' δ_col
  min 1 (min (max 0 ((r - r_a) / (r_b - r_a))) (max 0 ((r_d - r) / (r_d - r_c))))


open Classical in
noncomputable def csus_VS1 (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) :
    Finset (Fin (sdCombMan K₀).n) :=
  Finset.univ.filter (fun u => sdSimplexDef K₀ u ⊆ V_S₀)


noncomputable def csus_baryCoords (K₀ : CombMan3) (y : R3) : Fin (sdCombMan K₀).n → ℝ :=
  letI := Classical.propDecidable
  if h : ∃ w ∈ (sdCombMan K₀).carrier, (sdCombMan K₀).geomMap w = y then
    Classical.choose h
  else 0


open Classical in
noncomputable def csus_f2 (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (y : R3) : ℝ :=
  let w := csus_baryCoords K₀ y
  ∑ u ∈ Finset.univ \ csus_VS1 K₀ V_S₀, w u


def csus_inCollarZone (Φ_col : R3 → R3) (r₁' r₂' δ_col : ℝ) (y : R3) : Prop :=
  0 ≤ (Φ_col y) 0 ∧
    (plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y))


noncomputable def csus_psiFn (Φ_col : R3 → R3) (c r₁' r₂' δ_col η₀ : ℝ)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (y : R3) : ℝ :=
  letI := Classical.propDecidable
  let f₂ := csus_f2 K₀ V_S₀ y
  if csus_inCollarZone Φ_col r₁' r₂' δ_col y then
    let f₁ := min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂) (|(Φ_col y) 1 - c| / (2 * η₀))
    min 1 (max (f₁ - csus_theta Φ_col r₁' r₂' δ_col y) f₂)
  else f₂


noncomputable def csus_bicFn (Φ_col : R3 → R3) (c r₁' r₂' δ_col η₀ : ℝ)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (y : R3) : ℝ :=
  letI := Classical.propDecidable
  let w := csus_baryCoords K₀ y
  if h : ∃ u ∈ Finset.univ \ csus_VS1 K₀ V_S₀, 0 < w u then
    sideOfSimp (sdSimplexDef K₀ (Classical.choose h)) *
      csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ y
  else 0


open Classical in
noncomputable def csus_pi0Fn (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (y : R3) : R3 :=
  let w := csus_baryCoords K₀ y
  let f₂ := csus_f2 K₀ V_S₀ y
  (sdCombMan K₀).geomMap (fun u => if u ∈ csus_VS1 K₀ V_S₀ then w u / (1 - f₂) else 0)


noncomputable def csus_rhoOutFn (Φ_col : R3 → R3) (c r₁' r₂' δ_col η₀ : ℝ)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (y : R3) : R3 :=
  letI := Classical.propDecidable
  let ψ := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ y
  if 1 / 2 ≤ ψ then y
  else
    let p := csus_pi0Fn K₀ V_S₀ y
    let f₂ := csus_f2 K₀ V_S₀ y
    if csus_inCollarZone Φ_col r₁' r₂' δ_col y then
      let th_p := csus_theta Φ_col r₁' r₂' δ_col p
      let dth := csus_theta Φ_col r₁' r₂' δ_col y - th_p
      let g₁ := |(Φ_col y) 1 - c| / (2 * η₀)
      let sc := min (1 / (2 * f₂))
        (max ((th_p - 1 / 4) / ((1 / 2) * f₂ - dth)) ((1 / 2 + th_p) / (g₁ - dth)))
      p + sc • (y - p)
    else
      p + (1 / (2 * f₂)) • (y - p)


noncomputable def csus_blockVerts (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ) (σ : Finset (Fin K₀.n)) :
    Finset (Fin (sdCombMan K₀).n) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun u =>
    σ ⊆ sdSimplexDef K₀ u ∧
    (sdSimplexDef K₀ u ∩ V_S₀).Nonempty ∧
    ¬ (sdSimplexDef K₀ u ⊆ V_S₀) ∧
    sideOfSimp (sdSimplexDef K₀ u) = sgn)


def csus_blockCarrier (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ) (σ : Finset (Fin K₀.n)) : Set R3 :=
  let K₁ := sdCombMan K₀
  {y : R3 | ∃ w ∈ K₁.carrier,
    (∀ u : Fin K₁.n, 0 < w u → u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ) ∧
    K₁.geomMap w = y}


def csus_IsDerivedCoreBase (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ : ℝ) (K : List AnnTri3)
    (R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  0 < R_box ∧ W_core ⊆ openCube3 R_box ∧
  0 < η₀ ∧ η₀ ≤ 1 / 1024 ∧
  (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → c + sgn * η₀ ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64)) ∧
  IsPolyCellPartition (plTorusShell (1 / 4) (5 / 16)) cells_βin ∧
  (∀ H ∈ cells_βin, ∃ B : R3 →ᵃ[ℝ] R3,
    0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β_in B (polyCellSet H)) ∧
  IsPolyCellPartition (plTorusShell (7 / 16) (1 / 2)) cells_βout ∧
  (∀ H ∈ cells_βout, ∃ B : R3 →ᵃ[ℝ] R3,
    0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β_out B (polyCellSet H)) ∧
  IsPreconnected F_core ∧
  IsOrientedTriSurf2 K_fcore ∧
  annSurfCarrier K_fcore = F_core ∧
  annNegTwoChi K_fcore = annNegTwoChi K ∧
  K₀.tets ≠ [] ∧ (K₀.tets.map tetFinset).Nodup ∧
  (∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
    (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)) ∧
  Set.InjOn K₀.geomMap K₀.carrier ∧
  K₀.geomMap '' K₀.carrier = W_core ∧
  K₁.tets ≠ [] ∧ (K₁.tets.map tetFinset).Nodup ∧
  (∀ t₁ ∈ K₁.tets, 0 < det3Vec (K₁.pos t₁.2.1 - K₁.pos t₁.1)
    (K₁.pos t₁.2.2.1 - K₁.pos t₁.1) (K₁.pos t₁.2.2.2 - K₁.pos t₁.1)) ∧
  Set.InjOn K₁.geomMap K₁.carrier ∧
  K₁.geomMap '' K₁.carrier = W_core ∧
  (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) ∧
  (∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀) ∧
  (∀ u : Fin K₁.n, u ∈ V_S₁ ↔ K₁.pos u ∈ F_core) ∧
  (∀ w ∈ K₁.carrier, K₁.geomMap w ∈ F_core ↔ ∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁) ∧
  (∀ s ∈ sdVertFinset K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
    (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) ∧
  (∀ s₁ ∈ sdVertFinset K₀, ∀ s₂ ∈ sdVertFinset K₀,
    s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) ∧
  (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
    ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        t₀ ∈ K₀.tets ∧ f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn) ∧
  (∀ t₁ ∈ K₁.tets, (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ u ∈ tetFinset t₁ \ V_S₁, u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅) ∧
  (∀ u ∈ V_S₁,
    let z := K₁.pos u
    (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
    3 / 2 ≤ (Φ_col z) 0 ∧ (Φ_col z) 1 = c) ∧
  (∀ u ∈ Finset.univ \ V_S₁,
    let z := K₁.pos u
    0 ≤ (Φ_col z) 0 →
    (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
    4 * η₀ ≤ |(Φ_col z) 1 - c| ∧
      ((sdSimplexDef K₀ u ∩ V_S₀).Nonempty →
        0 < sideOfSimp (sdSimplexDef K₀ u) * ((Φ_col z) 1 - c))) ∧
  (∀ t₁ ∈ K₁.tets,
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (polyCellSet (tetCell T))) ∧
    (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (polyCellSet (tetCell T))) ∧
    (∃ g_th : R3 →ᵃ[ℝ] ℝ, Set.EqOn (csus_theta Φ_col r₁' r₂' δ_col) g_th (polyCellSet (tetCell T)) ∧
      ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
        |g_th y₁ - g_th y₂| ≤ 1 / 5) ∧
    ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 ≤ 0) ∨
     (∀ y ∈ polyCellSet (tetCell T), 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
     (∀ y ∈ polyCellSet (tetCell T), 1 ≤ (Φ_col y) 0)) ∧
    ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 1 ≤ c) ∨
     (∀ y ∈ polyCellSet (tetCell T), c ≤ (Φ_col y) 1)) ∧
    (∀ r_cut ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
                 csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ),
      (∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ r_cut) ∨
      (∀ y ∈ polyCellSet (tetCell T), r_cut ≤ plTorusDist (Φ_col y))) ∧
    ((∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col) →
      (((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
        (∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
       ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
        (∀ y ∈ polyCellSet (tetCell T), -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
       ∀ H ∈ cells_βin, ∀ h ∈ H,
        (∀ y ∈ polyCellSet (tetCell T), inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
        (∀ y ∈ polyCellSet (tetCell T), h.2 ≤ inner ℝ h.1 (Φ_col y)))) ∧
    ((∀ y ∈ polyCellSet (tetCell T), csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y)) →
      (((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
        (∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
       ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
        (∀ y ∈ polyCellSet (tetCell T), -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
       ∀ H ∈ cells_βout, ∀ h ∈ H,
        (∀ y ∈ polyCellSet (tetCell T), inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
        (∀ y ∈ polyCellSet (tetCell T), h.2 ≤ inner ℝ h.1 (Φ_col y))))) ∧
  (∀ y ∈ W_core,
    (plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col → β_in (Φ_col y) = y) ∧
    (csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) → β_out (Φ_col y) = y)) ∧
  (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
    let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
    ∃ (q₀ : R3) (H_B : ℝ × R3 → R3),
      q₀ ∈ B_set ∧
      ContinuousOn H_B (Set.Icc (0 : ℝ) 1 ×ˢ B_set) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ B_set, H_B (t, q) ∈ B_set) ∧
      (∀ q ∈ B_set, H_B (0, q) = q ∧ H_B (1, q) = q₀)) ∧
  (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
    letI := Classical.propDecidable
    let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
    let mix1 := ((Finset.univ : Finset (Finset (Fin K₁.n))).filter
      (fun e => e.card = 2 ∧ K₁.isSimplexOf e ∧ (e ∩ V_S₁).Nonempty ∧ (e ∩ L_sgn).Nonempty)).card
    let mix2 := ((Finset.univ : Finset (Finset (Fin K₁.n))).filter
      (fun f => f.card = 3 ∧ K₁.isSimplexOf f ∧ (f ∩ V_S₁).Nonempty ∧ (f ∩ L_sgn).Nonempty)).card
    let mix3 := (K₁.tets.filter
      (fun t => decide ((tetFinset t ∩ V_S₁).Nonempty ∧ (tetFinset t ∩ L_sgn).Nonempty))).length
    (-2 : ℤ) * ((mix1 : ℤ) - (mix2 : ℤ) + (mix3 : ℤ)) = annNegTwoChi K)


def csus_IsBlendProps (V_out O_sub : Set R3) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ η₀ : ℝ) (K : List AnnTri3)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (cells_core cells_MK : List PolyCell3) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let π₀ := csus_pi0Fn K₀ V_S₀
  let ρ_out := csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
  IsPolyCellPartition W_core cells_core ∧
  ContinuousOn (csus_f2 K₀ V_S₀) W_core ∧
  ContinuousOn Ψ_K W_core ∧
  (∀ y ∈ W_core, 0 ≤ csus_f2 K₀ V_S₀ y ∧ csus_f2 K₀ V_S₀ y ≤ Ψ_K y ∧ Ψ_K y ≤ 1) ∧
  (∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
  (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) ∧
  ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} ∧
  (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) ∧
  (∀ y ∈ W_core,
    (plTorusDist (Φ_col y) ≤ csus_rA r₁' δ_col ∨ csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y)) →
    ((1 / 2 ≤ Ψ_K y ↔ (Φ_col y) 0 ≤ 0 ∨ η₀ ≤ |(Φ_col y) 1 - c|) ∧
     (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
       (Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) ↔
         0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c + sgn * η₀)))) ∧
  IsCompact M_K ∧
  IsPolyCellPartition M_K cells_MK ∧
  ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2} ∧
  Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2} F_core ∧
  (∀ p ∈ F_core, π₀ p = p) ∧
  ContinuousOn ρ_out (W_core \ F_core) ∧
  Set.MapsTo ρ_out (W_core \ F_core) M_K ∧
  (∀ y ∈ M_K, ρ_out y = y) ∧
  (∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → 0 < Φ_bic y →
    Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = 1 / 2 ∧ π₀ (ρ_out y) = π₀ y) ∧
  (∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → Φ_bic y < 0 →
    Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = -(1 / 2) ∧ π₀ (ρ_out y) = π₀ y) ∧
  (∀ y ∈ W_core, r₁' < plTorusDist (Φ_col y) → plTorusDist (Φ_col y) < r₂' →
    0 < Ψ_K y → Ψ_K y ≤ 1 / 2 →
    r₁' < plTorusDist (Φ_col (ρ_out y)) ∧ plTorusDist (Φ_col (ρ_out y)) < r₂')


def csus_IsLevelSheetSpec (V_out O_sub : Set R3) (β_out β_in Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ η₀ sgn : ℝ)
    (cells_βin cells_βout : List PolyCell3)
    (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (S : List AnnTri3) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
  let c_s := c + sgn * η₀
  IsOrientedTriSurf2 S ∧
  annSurfCarrier S = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2)} ∧
  annSurfCarrier S ⊆ M_K \ interior M_K ∧
  annBdryCarrier S =
    (β_in '' {v : R3 | v ∈ plTorusBdry r₁ ∧ 0 ≤ v 0 ∧ v 1 = c_s}) ∪
    (β_out '' {u : R3 | u ∈ plTorusBdry r₂ ∧ 0 ≤ u 0 ∧ u 1 = c_s}) ∧
  (∀ y ∈ annBdryCarrier S, plTorusDist (Φ_col y) = r₁ ∨ plTorusDist (Φ_col y) = r₂) ∧
  annNegTwoChi S = annNegTwoChi K ∧
  (∀ t ∈ S, ∃ y ∈ annTriSet t, r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂) ∧
  (∀ t ∈ S,
    ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rA r₁' δ_col) ∨
     (∀ y ∈ annTriSet t, csus_rA r₁' δ_col ≤ plTorusDist (Φ_col y))) ∧
    ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rD r₂' δ_col) ∨
     (∀ y ∈ annTriSet t, csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y))) ∧
    (((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rA r₁' δ_col) ∨
      (∀ y ∈ annTriSet t, csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y))) →
      0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
          ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0))) ∧
  (∀ e ∈ annBdryEdges S,
    ((Φ_col e.1 ∈ planarFrameBdry c_s r₁ ∧ Φ_col e.2 ∈ planarFrameBdry c_s r₁ ∧
      (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
       ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
      (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
       (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
      ∀ H ∈ cells_βin, ∀ h ∈ H,
        (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 v ≤ h.2) ∨
        (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 v)) ∨
     (Φ_col e.1 ∈ planarFrameBdry c_s r₂ ∧ Φ_col e.2 ∈ planarFrameBdry c_s r₂ ∧
      (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
       ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
      (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
       (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
      ∀ H ∈ cells_βout, ∀ h ∈ H,
        (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 u ≤ h.2) ∨
        (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 u))))

def cecc_ann2DClosed (r₁ r₂ : ℝ) : Set R3 :=
  {x : R3 | r₁ ≤ max (|x 0 - 2|) (|x 2|) ∧ max (|x 0 - 2|) (|x 2|) ≤ r₂ ∧ x 1 = 0}


def cecc_ann2DOpen (r₁ r₂ : ℝ) : Set R3 :=
  {x : R3 | r₁ < max (|x 0 - 2|) (|x 2|) ∧ max (|x 0 - 2|) (|x 2|) < r₂ ∧ x 1 = 0}


def cecc_sq2DClosed (r : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ r ∧ |x 2| ≤ r ∧ x 1 = 0}


def cecc_sq2DOpen (r : ℝ) : Set R3 :=
  {x : R3 | |x 0| < r ∧ |x 2| < r ∧ x 1 = 0}


noncomputable def cecc_mkOuterCollarChart (c : ℝ) (β_out Φ_col : R3 → R3) : AlignedCollarChart where
  S_supp := cecc_ann2DClosed (115 / 256) (29 / 64)
  S_midOpen := cecc_ann2DOpen (459 / 1024) (235 / 512)
  S_midAmb := cecc_ann2DClosed (459 / 1024) (235 / 512)
  S_fullOpen := cecc_ann2DOpen (229 / 512) (15 / 32)
  S_trim := cecc_ann2DClosed (229 / 512) (29 / 64)
  S_ext := cecc_ann2DClosed (57 / 128) (15 / 32)
  Ψ := fun x => β_out (BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2))
  Ψ_inv := fun y => BraidClosure.mkR3 ((Φ_col y) 0) (64 * ((Φ_col y) 1 - c)) ((Φ_col y) 2)
  baseHat := fun x => max 0 (min (1 / 2) (256 * (max (|x 0 - 2|) (|x 2|) - 115 / 256)))


noncomputable def cecc_mkInnerCollarChart (c : ℝ) (β_in Φ_col : R3 → R3) : AlignedCollarChart where
  S_supp := cecc_ann2DClosed (19 / 64) (77 / 256)
  S_midOpen := cecc_ann2DOpen (37 / 128) (309 / 1024)
  S_midAmb := cecc_ann2DClosed (37 / 128) (309 / 1024)
  S_fullOpen := cecc_ann2DOpen (9 / 32) (155 / 512)
  S_trim := cecc_ann2DClosed (19 / 64) (155 / 512)
  S_ext := cecc_ann2DClosed (9 / 32) (39 / 128)
  Ψ := fun x => β_in (BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2))
  Ψ_inv := fun y => BraidClosure.mkR3 ((Φ_col y) 0) (64 * ((Φ_col y) 1 - c)) ((Φ_col y) 2)
  baseHat := fun x => max 0 (min (1 / 2) (256 * (77 / 256 - max (|x 0 - 2|) (|x 2|))))


noncomputable def cecc_mkCoreCubeChart (Ψ Ψ_inv : R3 → R3) : AlignedCollarChart where
  S_supp := cecc_sq2DClosed (3 / 4)
  S_midOpen := cecc_sq2DOpen (13 / 16)
  S_midAmb := cecc_sq2DClosed (13 / 16)
  S_fullOpen := cecc_sq2DOpen (7 / 8)
  S_trim := cecc_sq2DClosed (7 / 8)
  S_ext := cecc_sq2DClosed 1
  Ψ := Ψ
  Ψ_inv := Ψ_inv
  baseHat := fun x => max 0 (min (1 / 2) (2 * (3 / 4 - max (|x 0|) (|x 2|))))


def cecc_IsCollarChartGeomProps
    (V_out O_sub : Set R3) (Φ_col f_ann : R3 → R3) (C : AlignedCollarChart) : Prop :=
  let W_mid := annSubShell V_out O_sub Φ_col
  let S_surf := f_ann '' annModelMid
  (∀ x ∈ C.S_ext, x 1 = 0) ∧
  C.S_supp ⊆ C.S_midOpen ∧ C.S_supp ⊆ C.S_trim ∧
  C.S_midOpen ⊆ C.S_midAmb ∧ C.S_midAmb ⊆ C.S_fullOpen ∧
  C.S_fullOpen ⊆ C.S_ext ∧ C.S_trim ⊆ C.S_ext ∧
  IsCompact (chartSlice C.S_ext (-1) 1) ∧
  IsClosed C.S_trim ∧ IsClosed C.S_midAmb ∧
  IsPLHomeoOn (chartSlice C.S_ext (-1) 1) (C.Ψ '' chartSlice C.S_ext (-1) 1) C.Ψ C.Ψ_inv ∧
  C.Ψ '' chartSlice C.S_ext (-1) 1 ⊆ V_out \ O_sub ∧
  (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
    IsOpen (C.Ψ '' chartOpenSlice C.S_fullOpen δ) ∧
    IsOpen (C.Ψ '' chartOpenSlice C.S_midOpen δ) ∧
    chartSlice C.S_trim (-δ) δ ⊆ interior (chartSlice C.S_ext (-1) 1) ∧
    chartSlice C.S_midAmb (-δ) δ ⊆ interior (chartSlice C.S_ext (-1) 1) ∧
    (∃ cells_0p : List PolyCell3, IsPolyCellPartition (chartSlice C.S_trim 0 δ) cells_0p) ∧
    (∃ cells_m0 : List PolyCell3, IsPolyCellPartition (chartSlice C.S_trim (-δ) 0) cells_m0) ∧
    (∃ cells_mp : List PolyCell3, IsPolyCellPartition (chartSlice C.S_trim (-δ) δ) cells_mp) ∧
    (∃ cells_mid : List PolyCell3, IsPolyCellPartition (chartSlice C.S_midAmb (-δ) δ) cells_mid)) ∧
  C.Ψ '' chartSlice C.S_trim (-1) 1 ⊆ W_mid ∧
  (∀ x ∈ chartSlice C.S_midAmb (-1) 1, C.Ψ x ∈ W_mid →
    BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim) ∧
  (∀ x ∈ chartOpenSlice C.S_fullOpen 1, C.Ψ x ∈ W_mid →
    BraidClosure.mkR3 (x 0) 0 (x 2) ∈ C.S_trim) ∧
  (∀ x₀ ∈ C.S_midAmb \ C.S_midOpen,
    19 / 64 < plTorusDist (Φ_col (C.Ψ x₀)) →
    plTorusDist (Φ_col (C.Ψ x₀)) < 29 / 64 →
    ∀ r > 0, ∃ x' ∈ C.S_ext \ C.S_midAmb,
      ‖x' - x₀‖ < r ∧
      19 / 64 < plTorusDist (Φ_col (C.Ψ x')) ∧
      plTorusDist (Φ_col (C.Ψ x')) < 29 / 64) ∧
  (∀ x ∈ C.S_trim, C.Ψ x ∈ S_surf) ∧
  (∀ x ∈ C.S_ext,
    19 / 64 < plTorusDist (Φ_col (C.Ψ x)) →
    plTorusDist (Φ_col (C.Ψ x)) < 29 / 64 →
    C.Ψ x ∈ S_surf) ∧
  (∀ x ∈ chartSlice C.S_ext (-1) 1, C.Ψ x ∈ S_surf → x 1 = 0) ∧
  IsGlobalPA C.baseHat ∧
  (∀ x : R3, C.baseHat (BraidClosure.mkR3 (x 0) 0 (x 2)) = C.baseHat x ∧
    0 ≤ C.baseHat x ∧ C.baseHat x ≤ 1 / 2) ∧
  (∀ x ∈ C.S_ext, C.Ψ x ∈ W_mid → x ∉ C.S_midOpen → C.baseHat x = 0) ∧
  (∀ x₀ ∈ C.S_trim \ C.S_fullOpen, C.baseHat x₀ = 0) ∧
  (∀ x ∈ chartSlice C.S_trim (-1) 1,
    19 / 64 < plTorusDist (Φ_col (C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2)))) →
    plTorusDist (Φ_col (C.Ψ (BraidClosure.mkR3 (x 0) 0 (x 2)))) < 29 / 64 →
    19 / 64 < plTorusDist (Φ_col (C.Ψ x)) ∧ plTorusDist (Φ_col (C.Ψ x)) < 29 / 64)


def cecc_HasChartNormalSignAlign
    (σ_ori : ℝ) (f_ann : R3 → R3) (domTris : List AnnTri3) (C : AlignedCollarChart) : Prop :=
  ∀ d ∈ domTris, ∀ u_star ∈ surfTriOpen d,
    f_ann u_star ∈ C.Ψ '' interior (chartSlice C.S_ext (-1) 1) →
    ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
    let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
    let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
    let ν := σ_ori • crossR3 w₂ w₀
    ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
      f_ann u_star + s • ν ∈ C.Ψ '' {x : R3 | x ∈ interior (chartSlice C.S_ext (-1) 1) ∧ 0 < x 1} ∧
      f_ann u_star - s • ν ∈ C.Ψ '' {x : R3 | x ∈ interior (chartSlice C.S_ext (-1) 1) ∧ x 1 < 0}

def wfe_annEastBand (ρ₁ ρ₂ s_lo s_hi : ℝ) : Set R3 :=
  {u : R3 | ρ₁ ≤ plTorusDist u ∧ plTorusDist u ≤ ρ₂ ∧ 0 ≤ u 0 ∧ s_lo ≤ u 1 ∧ u 1 ≤ s_hi}


noncomputable def wfe_wideFlareCoord (c α₀ τ_r s : ℝ) : ℝ :=
  let w₀ : ℝ := c - (5 / 16) * α₀
  let w₁ : ℝ := c + (5 / 16) * α₀
  let z₀ : ℝ := -(5 / 16)
  let z₁ : ℝ := 5 / 16
  let τ_s : ℝ := (8 / 5) * (s + 5 / 16)
  min (w₀ + τ_r * (z₀ - w₀) + τ_s * (z₁ - z₀))
      (w₀ + τ_s * (w₁ - w₀) + τ_r * (z₁ - w₁))


noncomputable def wfe_wideAnnExtMap (c α₀ : ℝ) (b_out b_in β_out β_in G_mid : R3 → R3) (u : R3) : R3 :=
  let r : ℝ := max (|u 0 - 2|) (|u 2|)
  if 1 / 2 < r then b_out u
  else if 15 / 32 ≤ r then β_out u
  else if 29 / 64 < r then
    β_out (BraidClosure.mkR3 (u 0) (wfe_wideFlareCoord c α₀ (64 * r - 29) (u 1)) (u 2))
  else if 19 / 64 ≤ r then G_mid u
  else if 9 / 32 < r then
    β_in (BraidClosure.mkR3 (u 0) (wfe_wideFlareCoord c α₀ (19 - 64 * r) (u 1)) (u 2))
  else if 1 / 4 ≤ r then β_in u
  else b_in u


def wfe_ModelAnnBandAndCornerProp : Prop :=
  (∀ ρ₁ ρ₂ s_lo s_hi : ℝ,
    0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 3 / 4 →
    -(5 / 16 : ℝ) ≤ s_lo → s_lo < s_hi → s_hi ≤ 5 / 16 →
    (∀ u ∈ wfe_annEastBand ρ₁ ρ₂ s_lo s_hi,
      5 / 4 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
    IsClosed (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi) ∧
    IsCompact (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi) ∧
    interior (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi) =
      {u : R3 | ρ₁ < plTorusDist u ∧ plTorusDist u < ρ₂ ∧
        0 < u 0 ∧ s_lo < u 1 ∧ u 1 < s_hi} ∧
    IsPreconnected (interior (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi)) ∧
    (∃ cells : List PolyCell3, IsPolyCellPartition (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi) cells)) ∧
  (∀ u₀ ∈ shellPieceAnn, |u₀ 1| = 1 / 4 →
    ∃ (C : Set R3) (ψ ψ_inv : R3 → R3),
      C ⊆ interior (wfe_annEastBand (1 / 8) (3 / 4) (-(5 / 16)) (5 / 16)) ∧
      u₀ ∈ interior C ∧
      IsPLHomeoOn (closedCube3 1) C ψ ψ_inv ∧
      C ∩ {u : R3 | u ∈ plTorusShell (1 / 4) (1 / 2) ∧ 0 ≤ u 0 ∧ 1 / 4 ≤ |u 1|} =
        ψ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2})
