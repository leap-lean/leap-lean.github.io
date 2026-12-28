import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part116
import Submission.ConwayDiagram.ZeroHandle.Part117
import Submission.ConwayDiagram.ZeroHandle.Part118

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem c2a_intrinsic_star_charts_and_pullbacks : ∀ {N_W : ℕ} (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
      (φ_star : Fin K₁.n → (Fin K₁.n → ℝ) → R3)
      (cells_vt : Fin K₁.n → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3),
      (∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
        (K.tets.map zhTetFinset).Nodup →
        (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
        (∃ t ∈ K.tets, v ∈ zhTetFinset t) →
        0 < δ →
        L_v (Pi.single v 1) = 0 →
        Set.InjOn L_v (K.closedStar v) →
        (∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) →
        ((closedCube3 δ ⊆ L_v '' K.closedStar v →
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
         ((L_v '' K.closedStar v ⊆ {x : R3 | 0 ≤ x 2} ∧
           {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K.closedStar v ∧
           K.closedStar v ∩ K.bdryCarrier = {w ∈ K.closedStar v | (L_v w) 2 = 0}) →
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
              {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}))) →
      (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
        IsPolyCellPartition X cells →
        ∃ cells' : List PolyCell3,
          IsPolyCellPartition X cells' ∧
          (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
          (∀ Q ∈ cells', ∀ p ∈ planes,
            (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x))) →
      (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
        let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
        E_c.Nonempty →
        (∀ e ∈ E_c, e.card = 2) →
        (∀ u ∈ V_c, ∀ v ∈ V_c,
          Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
        (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
        ∃ cyc : List (Fin N),
          3 ≤ cyc.length ∧
          cyc.Nodup ∧
          (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
          (∀ k : Fin cyc.length,
            ({cyc[k.val]'k.isLt,
              cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin N)) ∈ E_c)) →
      ((∀ (T : Tet3), 0 < tetDet T →
        (∀ y : R3, y ∈ polyCellSet (tetCell T) ↔
          (∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q) ∧ ∑ q : Fin 4, pssTetBaryVec T y q = 1) ∧
        (∀ y : R3, y ∈ interior (polyCellSet (tetCell T)) ↔
          ∀ q : Fin 4, 0 < pssTetBaryVec T y q) ∧
        (∀ b : Fin 4 → ℝ, ∑ q : Fin 4, b q = 1 → pssTetBaryVec T (pssTetEval T b) = b) ∧
        (∀ y : R3, pssTetEval T (pssTetBaryVec T y) = y)) ∧
       (∀ (m : ℕ) (pos : Fin m → R3) (τ : Fin m × Fin m × Fin m × Fin m)
          (Y : Set R3) (F : R3 → R3),
         0 < tetDet (pos τ.1, pos τ.2.1, pos τ.2.2.1, pos τ.2.2.2) →
         Convex ℝ Y →
         pos τ.1 ∈ Y → pos τ.2.1 ∈ Y → pos τ.2.2.1 ∈ Y → pos τ.2.2.2 ∈ Y →
         IsPiecewiseAffineMapOn Y F →
         IsPiecewiseAffineMapOn stdTetSet3
           (F ∘ (Fintype.linearCombination ℝ pos) ∘ zhStdTetEmbed m τ))) →
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      IsFC1CombMan3 K₁ →
      IsZHOrientablePLMan3 K₁ →
      Cut2ADShellIsolated K₁ v_r2_1 v_r3_1 →
      C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ →
      (∀ v : Fin K₁.n,
        ((∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → v ∉ f) →
          ContinuousOn (φ_star v) (K₁.closedStar v) ∧
          Set.InjOn (φ_star v) (K₁.closedStar v) ∧
          Set.MapsTo (φ_star v) (K₁.closedStar v) (closedCube3 1) ∧
          (∃ ψ_v : R3 → (Fin K₁.n → ℝ),
            ContinuousOn ψ_v (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (K₁.closedStar v) ∧
            (∀ w ∈ K₁.closedStar v, ψ_v (φ_star v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_star v (ψ_v x) = x)) ∧
          φ_star v (Pi.single v 1) = 0 ∧
          φ_star v '' {w ∈ K₁.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn (φ_star v) (K₁.closedStar v) ∧
          Set.InjOn (φ_star v) (K₁.closedStar v) ∧
          Set.MapsTo (φ_star v) (K₁.closedStar v) H_plus ∧
          (∃ ψ_v : R3 → (Fin K₁.n → ℝ),
            ContinuousOn ψ_v H_plus ∧
            Set.MapsTo ψ_v H_plus (K₁.closedStar v) ∧
            (∀ w ∈ K₁.closedStar v, ψ_v (φ_star v w) = w) ∧
            (∀ x ∈ H_plus, φ_star v (ψ_v x) = x)) ∧
          φ_star v (Pi.single v 1) = 0 ∧
          φ_star v '' (K₁.closedStar v ∩ K₁.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_star v '' {w ∈ K₁.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) ∧
        (∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, v ∈ zhTetFinset t →
          IsPolyCellPartition stdTetSet3 (cells_vt v t) ∧
          ∀ H ∈ cells_vt v t, ∃ A : R3 →ᵃ[ℝ] R3,
            Set.EqOn (φ_star v ∘ zhStdTetEmbed K₁.n t) A (polyCellSet H))) →
      (∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, ∀ v ∈ zhTetFinset t, ∀ H ∈ cells_vt v t, ∀ p ∈ H,
        p.1 ≠ 0 → p ∈ zhRefTetPlanes M_grid ℒ t) →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_ref := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
      (K'.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) →
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      ι_ref '' K'.bdryCarrier = K₁.bdryCarrier →
      (∀ v' : Fin K'.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          ι_ref (Pi.single v' 1) ∈ K₁.bdryCarrier) →
      (∀ t' ∈ K'.tets,
        ∃ t ∈ K₁.tets,
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t)) →
      ∀ v' : Fin K'.n,
        ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v' ∉ f') →
          ∃ (φ_v : (Fin K'.n → ℝ) → R3) (ψ_v : R3 → (Fin K'.n → ℝ)),
            ContinuousOn φ_v (K'.closedStar v') ∧
            IsZHChartPAOn (closedCube3 1) ψ_v ∧
            (∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t')) ∧
            Set.MapsTo φ_v (K'.closedStar v') (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (K'.closedStar v') ∧
            (∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v' 1) = 0 ∧
            φ_v '' {w ∈ K'.closedStar v' | w v' = 0} = closedCube3 1 \ openCube3 1) ∧
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') →
          ∃ (φ_v : (Fin K'.n → ℝ) → R3) (ψ_v : R3 → (Fin K'.n → ℝ)),
            let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
            ContinuousOn φ_v (K'.closedStar v') ∧
            IsZHChartPAOn H_plus ψ_v ∧
            (∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t')) ∧
            Set.MapsTo φ_v (K'.closedStar v') H_plus ∧
            Set.MapsTo ψ_v H_plus (K'.closedStar v') ∧
            (∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w) ∧
            (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v' 1) = 0 ∧
            φ_v '' (K'.closedStar v' ∩ K'.bdryCarrier) =
              {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
            φ_v '' {w ∈ K'.closedStar v' | w v' = 0} =
              {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) :=
by
  classical
  intro N_W K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ φ_star cells_vt
    hStarChart hSplitCells hCycleWalk hTetPull hArr
    hFC1_K1 hMan_K1 hIso_K1 hLoc hPhiStar hCellPlanesIn
    K' ι_ref
    hNodup_K' hCard4_K' hHasTet_K' hInj_ref hImg_ref hBdry_ref hBdryVertIff hParentTet

  obtain ⟨_, _, hCard4_K1, hHasTet_K1, _, _, _⟩ := id hMan_K1
  obtain ⟨_, _, _, _, hLocGrid, _, _, _, hLocEmbOm, hLocOldV, _, hLocFree, hLocS1, hLocS2, _⟩ :=
    id hLoc

  have hCard3_le : ∀ {m : ℕ} (a b c : Fin m), ({a, b, c} : Finset (Fin m)).card ≤ 3 := by
    intro m a b c
    calc ({a, b, c} : Finset (Fin m)).card
        ≤ ({b, c} : Finset (Fin m)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin m)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hDistinct4 : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset τ).card = 4 →
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2.1 ∧ τ.1 ≠ τ.2.2.2 ∧
      τ.2.1 ≠ τ.2.2.1 ∧ τ.2.1 ≠ τ.2.2.2 ∧ τ.2.2.1 ≠ τ.2.2.2 := by
    intro m τ h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have hsub : zhTetFinset τ = {τ.2.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.2.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.2.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.2.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.2.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.2.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.1, τ.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.1 τ.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega

  have hBaryCombMem : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (lam : Fin 4 → ℝ),
      (∀ r : Fin 4, 0 ≤ lam r) → (∑ r : Fin 4, lam r = 1) →
      zhTetBaryComb m τ lam ∈ zhSimplexCarrier m (zhTetFinset τ) := by
    intro m τ lam hnonneg hsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : 0 ≤ (Pi.single τ.1 (1 : ℝ) : Fin m → ℝ) i := by
        by_cases h : i = τ.1 <;> simp [h]
      have h1 : 0 ≤ (Pi.single τ.2.1 (1 : ℝ) : Fin m → ℝ) i := by
        by_cases h : i = τ.2.1 <;> simp [h]
      have h2 : 0 ≤ (Pi.single τ.2.2.1 (1 : ℝ) : Fin m → ℝ) i := by
        by_cases h : i = τ.2.2.1 <;> simp [h]
      have h3 : 0 ≤ (Pi.single τ.2.2.2 (1 : ℝ) : Fin m → ℝ) i := by
        by_cases h : i = τ.2.2.2 <;> simp [h]
      nlinarith [hnonneg 0, hnonneg 1, hnonneg 2, hnonneg 3]
    · simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      rw [Fin.sum_univ_four] at hsum
      exact hsum
    · intro i hi
      have hi0 : i ≠ τ.1 := fun h => hi (by simp [zhTetFinset, h])
      have hi1 : i ≠ τ.2.1 := fun h => hi (by simp [zhTetFinset, h])
      have hi2 : i ≠ τ.2.2.1 := fun h => hi (by simp [zhTetFinset, h])
      have hi3 : i ≠ τ.2.2.2 := fun h => hi (by simp [zhTetFinset, h])
      simp [zhTetBaryComb, hi0, hi1, hi2, hi3]

  have hSingleCarr : ∀ (M : ZHCombMan3) (q : Fin M.n),
      (∃ t ∈ M.tets, q ∈ zhTetFinset t) → Pi.single q (1 : ℝ) ∈ M.carrier := by
    intro M q ⟨t, ht, hqt⟩
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · intro i; by_cases h : i = q <;> simp [h]
    · exact Fintype.sum_pi_single' q (1 : ℝ)
    · intro i hi
      have hne : i ≠ q := fun h => hi (h ▸ hqt)
      exact Pi.single_eq_of_ne hne 1

  
  have hUnivDet : ∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3),
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      Set.InjOn L_v (K.closedStar v) →
      ∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0 := by
    intro K v L_v hCard4 hInj t ht hvt hDet0
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 t (hCard4 t ht)
    let p₀ : R3 := L_v (Pi.single t.1 1)
    let p₁ : R3 := L_v (Pi.single t.2.1 1)
    let p₂ : R3 := L_v (Pi.single t.2.2.1 1)
    let p₃ : R3 := L_v (Pi.single t.2.2.2 1)
    let d₁ : R3 := p₁ - p₀
    let d₂ : R3 := p₂ - p₀
    let d₃ : R3 := p₃ - p₀
    have hDetEq : det3Vec d₁ d₂ d₃ = 0 := hDet0
    have hSqPos : ∀ u : R3, u ≠ 0 → 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      intro u hu
      by_contra hle
      push_neg at hle
      have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      apply hu
      ext i
      fin_cases i
      · exact hu0
      · exact hu1
      · exact hu2
    have hKer : ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧
        c₁ • d₁ + c₂ • d₂ + c₃ • d₃ = 0 := by
      let n : R3 := crossR3 d₂ d₃
      by_cases hn : n ≠ 0
      · let m₁ : R3 := crossR3 d₃ d₁
        let m₂ : R3 := crossR3 d₁ d₂
        let c₁ : ℝ := n 0 * n 0 + n 1 * n 1 + n 2 * n 2
        let c₂ : ℝ := n 0 * m₁ 0 + n 1 * m₁ 1 + n 2 * m₁ 2
        let c₃ : ℝ := n 0 * m₂ 0 + n 1 * m₂ 1 + n 2 * m₂ 2
        have hc₁_pos : 0 < c₁ := by
          have hsp := hSqPos n hn
          dsimp [c₁]
          linarith
        refine ⟨c₁, c₂, c₃, Or.inl (ne_of_gt hc₁_pos), ?_⟩
        ext i
        have hId : (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) i = det3Vec d₁ d₂ d₃ * n i := by
          fin_cases i <;>
            · dsimp only [c₁, c₂, c₃, n, m₁, m₂, det3Vec]
              simp [crossR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
        rw [hId, hDetEq, zero_mul]
        rfl
      · push_neg at hn
        by_cases hd₃ : d₃ ≠ 0
        · let c₁ : ℝ := 0
          let c₂ : ℝ := -(d₃ 0 ^ 2 + d₃ 1 ^ 2 + d₃ 2 ^ 2)
          let c₃ : ℝ := d₂ 0 * d₃ 0 + d₂ 1 * d₃ 1 + d₂ 2 * d₃ 2
          have hc₂_neg : c₂ < 0 := by
            have hsp := hSqPos d₃ hd₃
            dsimp [c₂]
            linarith
          refine ⟨c₁, c₂, c₃, Or.inr (Or.inl (ne_of_lt hc₂_neg)), ?_⟩
          have hCrossId : c₁ • d₁ + c₂ • d₂ + c₃ • d₃ = crossR3 n d₃ := by
            ext i
            fin_cases i <;>
              · dsimp only [c₁, c₂, c₃, n]
                simp [crossR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
          rw [hCrossId, hn]
          ext i
          fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
        · push_neg at hd₃
          refine ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
          simp [hd₃]
    obtain ⟨c₁, c₂, c₃, hc_ne, hc_comb⟩ := hKer
    let c₀ : ℝ := -(c₁ + c₂ + c₃)
    let M : ℝ := |c₀| + |c₁| + |c₂| + |c₃|
    have hM_pos : 0 < M := by
      have h0 : 0 ≤ |c₀| := abs_nonneg c₀
      have h1 : 0 ≤ |c₁| := abs_nonneg c₁
      have h2 : 0 ≤ |c₂| := abs_nonneg c₂
      have h3 : 0 ≤ |c₃| := abs_nonneg c₃
      rcases hc_ne with hc₁ | hc₂ | hc₃
      · have := abs_pos.mpr hc₁; dsimp [M]; linarith
      · have := abs_pos.mpr hc₂; dsimp [M]; linarith
      · have := abs_pos.mpr hc₃; dsimp [M]; linarith
    let η : ℝ := 1 / (8 * M)
    have hη_pos : 0 < η := div_pos one_pos (by linarith)
    let cv : Fin 4 → ℝ := ![c₀, c₁, c₂, c₃]
    have hcv_le : ∀ r : Fin 4, |cv r| ≤ M := by
      intro r
      have h0 : 0 ≤ |c₀| := abs_nonneg c₀
      have h1 : 0 ≤ |c₁| := abs_nonneg c₁
      have h2 : 0 ≤ |c₂| := abs_nonneg c₂
      have h3 : 0 ≤ |c₃| := abs_nonneg c₃
      fin_cases r <;> (dsimp [cv, M]; linarith)
    have hη_bound : ∀ r : Fin 4, |η * cv r| ≤ 1 / 8 := by
      intro r
      rw [abs_mul, abs_of_pos hη_pos]
      have hr := hcv_le r
      calc η * |cv r| ≤ η * M := mul_le_mul_of_nonneg_left hr (le_of_lt hη_pos)
        _ = 1 / 8 := by dsimp [η]; field_simp [ne_of_gt hM_pos]
    let lam_p : Fin 4 → ℝ := fun r => 1 / 4 + η * cv r
    let lam_m : Fin 4 → ℝ := fun r => 1 / 4 - η * cv r
    have hlam_p_nn : ∀ r : Fin 4, 0 ≤ lam_p r := by
      intro r; dsimp [lam_p]; linarith [(abs_le.mp (hη_bound r)).1]
    have hlam_m_nn : ∀ r : Fin 4, 0 ≤ lam_m r := by
      intro r; dsimp [lam_m]; linarith [(abs_le.mp (hη_bound r)).2]
    have hlam_p_sum : ∑ r : Fin 4, lam_p r = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [lam_p, cv, c₀]
      ring
    have hlam_m_sum : ∑ r : Fin 4, lam_m r = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [lam_m, cv, c₀]
      ring
    let w_p := zhTetBaryComb K.n t lam_p
    let w_m := zhTetBaryComb K.n t lam_m
    have hw_p : w_p ∈ K.closedStar v := ⟨t, ht, hvt, hBaryCombMem t lam_p hlam_p_nn hlam_p_sum⟩
    have hw_m : w_m ∈ K.closedStar v := ⟨t, ht, hvt, hBaryCombMem t lam_m hlam_m_nn hlam_m_sum⟩
    have hLv_bary : ∀ lam : Fin 4 → ℝ,
        L_v (zhTetBaryComb K.n t lam) =
          lam 0 • p₀ + lam 1 • p₁ + lam 2 • p₂ + lam 3 • p₃ := by
      intro lam
      dsimp [zhTetBaryComb, p₀, p₁, p₂, p₃]
      simp only [map_add, map_smul]
    have hLv_eq : L_v w_p = L_v w_m := by
      apply sub_eq_zero.mp
      rw [hLv_bary lam_p, hLv_bary lam_m]
      have hAlg : (lam_p 0 • p₀ + lam_p 1 • p₁ + lam_p 2 • p₂ + lam_p 3 • p₃) -
          (lam_m 0 • p₀ + lam_m 1 • p₁ + lam_m 2 • p₂ + lam_m 3 • p₃) =
          (2 * η) • (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) := by
        ext i
        dsimp [lam_p, lam_m, cv, c₀, d₁, d₂, d₃]
        ring
      rw [hAlg, hc_comb, smul_zero]
    have hw_eq : w_p = w_m := hInj hw_p hw_m hLv_eq
    have heval1 := congr_fun hw_eq t.2.1
    have heval2 := congr_fun hw_eq t.2.2.1
    have heval3 := congr_fun hw_eq t.2.2.2
    simp only [w_p, w_m, zhTetBaryComb, lam_p, lam_m, cv, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h01), Pi.single_eq_of_ne (Ne.symm h02),
      Pi.single_eq_of_ne (Ne.symm h03), Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13,
      Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_of_ne h23, Pi.single_eq_of_ne (Ne.symm h13),
      Pi.single_eq_of_ne (Ne.symm h23), mul_zero, mul_one, add_zero, zero_add] at heval1 heval2 heval3
    have hc₁0 : c₁ = 0 := by nlinarith [hη_pos, heval1]
    have hc₂0 : c₂ = 0 := by nlinarith [hη_pos, heval2]
    have hc₃0 : c₃ = 0 := by nlinarith [hη_pos, heval3]
    rcases hc_ne with h | h | h
    · exact h hc₁0
    · exact h hc₂0
    · exact h hc₃0

  
  have hStdEmbedMem : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      u ∈ stdTetSet3 → zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    refine hBaryCombMem t ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] ?_ ?_
    · intro r; fin_cases r <;> dsimp <;> linarith
    · rw [Fin.sum_univ_four]; dsimp; ring

  have hSlotMem : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (r : Fin 4),
      c2aTetSlot τ r ∈ zhTetFinset τ := by
    intro m τ r
    fin_cases r <;> simp [c2aTetSlot, zhTetFinset]

  have hMemSlotExists : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (s : Fin m),
      s ∈ zhTetFinset τ → ∃ r : Fin 4, s = c2aTetSlot τ r := by
    intro m τ s hs
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

  have hStdEmbedSlot : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t ∈ K₁.tets → ∀ (u : R3) (r : Fin 4),
        (zhStdTetEmbed K₁.n t u) (c2aTetSlot t r) = c2aStdBary u r := by
    intro t ht u r
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 t (hCard4_K1 t ht)
    fin_cases r <;>
      simp [zhStdTetEmbed, zhTetBaryComb, c2aTetSlot, c2aStdBary,
        h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03,
        Ne.symm h12, Ne.symm h13, Ne.symm h23]

  have hCoordProjEmbed : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t ∈ K₁.tets → ∀ u : R3, c2aTetCoordProj t (zhStdTetEmbed K₁.n t u) = u := by
    intro t ht u
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 t (hCard4_K1 t ht)
    ext i
    fin_cases i <;>
      simp [c2aTetCoordProj, zhStdTetEmbed, zhTetBaryComb, BraidClosure.mkR3,
        h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03,
        Ne.symm h12, Ne.symm h13, Ne.symm h23]

  have hCornerEmbed : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t ∈ K₁.tets → ∀ r : Fin 4,
        c2aStdCorner r ∈ stdTetSet3 ∧
        zhStdTetEmbed K₁.n t (c2aStdCorner r) = Pi.single (c2aTetSlot t r) (1 : ℝ) := by
    intro t ht r
    refine ⟨?_, ?_⟩
    · fin_cases r <;> (dsimp [c2aStdCorner, stdTetSet3]; simp [BraidClosure.mkR3])
    · ext j
      fin_cases r <;>
        · dsimp [zhStdTetEmbed, zhTetBaryComb, c2aStdCorner, c2aTetSlot]
          simp [BraidClosure.mkR3]

  have hR3SumCoord : ∀ {m : ℕ} (s : Finset (Fin m)) (w : Fin m → ℝ) (P : Fin m → R3) (i : Fin 3),
      (∑ q ∈ s, w q • P q) i = ∑ q ∈ s, w q * P q i := by
    intro m s w P i
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ih]

  have hConvStdEmbed : ∀ {m : ℕ} (s : Finset (Fin m)) (w : Fin m → ℝ) (P : Fin m → R3),
      (∀ q ∈ s, 0 ≤ w q) → (∑ q ∈ s, w q = 1) → (∀ q ∈ s, P q ∈ stdTetSet3) →
      (∑ q ∈ s, w q • P q) ∈ stdTetSet3 ∧
      ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        ∑ q ∈ s, w q • zhStdTetEmbed K₁.n t (P q) =
          zhStdTetEmbed K₁.n t (∑ q ∈ s, w q • P q) := by
    intro m s w P hw hsum hP
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hR3SumCoord]; exact Finset.sum_nonneg fun q hq => mul_nonneg (hw q hq) (hP q hq).1
      · rw [hR3SumCoord]; exact Finset.sum_nonneg fun q hq => mul_nonneg (hw q hq) (hP q hq).2.1
      · rw [hR3SumCoord]; exact Finset.sum_nonneg fun q hq => mul_nonneg (hw q hq) (hP q hq).2.2.1
      · rw [hR3SumCoord, hR3SumCoord, hR3SumCoord, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc ∑ q ∈ s, (w q * P q 0 + w q * P q 1 + w q * P q 2)
            = ∑ q ∈ s, w q * (P q 0 + P q 1 + P q 2) :=
              Finset.sum_congr rfl fun q _ => by ring
          _ ≤ ∑ q ∈ s, w q * 1 :=
              Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hP q hq).2.2.2 (hw q hq)
          _ = 1 := by simp [hsum]
    · intro t
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zhStdTetEmbed, zhTetBaryComb,
        Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hR3SumCoord s w P 0, hR3SumCoord s w P 1, hR3SumCoord s w P 2]
      have h1 : (1 - ∑ q ∈ s, w q * P q 0 - ∑ q ∈ s, w q * P q 1 - ∑ q ∈ s, w q * P q 2) =
          ∑ q ∈ s, w q * (1 - P q 0 - P q 1 - P q 2) := by
        calc 1 - ∑ q ∈ s, w q * P q 0 - ∑ q ∈ s, w q * P q 1 - ∑ q ∈ s, w q * P q 2
            = (∑ q ∈ s, w q) - ∑ q ∈ s, w q * P q 0 -
                ∑ q ∈ s, w q * P q 1 - ∑ q ∈ s, w q * P q 2 := by rw [hsum]
          _ = ∑ q ∈ s, w q * (1 - P q 0 - P q 1 - P q 2) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun q _ => by ring
      rw [h1, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring

  have hCandProps : ∀ z ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ,
      z ∈ K₁.carrier ∧ ∀ s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1, z s = 0 := by
    intro z hz
    rw [c2aCandPts, List.mem_append] at hz
    rcases hz with hz_left | hz_right
    · rcases List.mem_map.mp hz_left with ⟨v, hv_filt, rfl⟩
      have hv_not : v ∉ c2aShellVerts K₁ v_r2_1 v_r3_1 :=
        of_decide_eq_true (List.mem_filter.mp hv_filt).2
      refine ⟨hSingleCarr K₁ v (hHasTet_K1 v), fun s hs => ?_⟩
      have hne : s ≠ v := fun h => hv_not (h ▸ hs)
      exact Pi.single_eq_of_ne hne 1
    · rcases List.mem_flatMap.mp hz_right with ⟨t, ht, hz_t⟩
      dsimp only at hz_t
      split at hz_t
      · rename_i hS
        rcases List.mem_map.mp hz_t with ⟨u, _, rfl⟩
        let planes_t := zhRefTetPlanes M_grid ℒ t
        let ch_t := zhRefTetChambers M_grid ℒ t
        obtain ⟨hChNe, hChProps, _, _⟩ := hLocFree t ht hS
        obtain ⟨_, _, _, _, _, hArrSubIff, _, _, _, hArrBary, _, _, _, _, _, _, _, _, _, _, hArrComb⟩ :=
          hArr planes_t 2 (2 * M_grid) (hLocGrid t ht (hCard4_K1 t ht))
        have hChReal : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
          fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩
        obtain ⟨hActIff, _, _, hPosVertOf, _, _, _, _, _, _, _, _, _, _⟩ :=
          hArrComb ch_t hChNe hChReal
        obtain ⟨hAct_u, hPos_u⟩ := hPosVertOf u
        obtain ⟨hReal_u, τ₃, hτ₃_mem, hLe_u⟩ := (hActIff _).mp hAct_u
        have hu_std : (zhRefTetComb M_grid ℒ t).pos u ∈ stdTetSet3 := by
          change (arrBuildCombMan3 planes_t 2 ch_t).pos u ∈ stdTetSet3
          rw [hPos_u]
          have hInRel : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) ∈
              arrClosedFace planes_t 2 (arrVertOf planes_t 2 ch_t u) := by
            rw [(hArrBary _ hReal_u).2.2.2]
            exact subset_closure (hArrBary _ hReal_u).2.2.1
          have hSubFace : arrClosedFace planes_t 2 (arrVertOf planes_t 2 ch_t u) ⊆
              arrClosedFace planes_t 2 τ₃ :=
            (hArrSubIff _ hReal_u _ (hChProps τ₃ hτ₃_mem).1).mpr hLe_u
          exact (hChProps τ₃ hτ₃_mem).2.2.2 (hSubFace hInRel)
        have hz_mem := hStdEmbedMem t _ hu_std
        refine ⟨⟨t, ht, hz_mem⟩, fun s hs => ?_⟩
        by_cases hst : s ∈ zhTetFinset t
        · exfalso
          rcases hMemSlotExists t s hst with ⟨r, rfl⟩
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t :=
            List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hs⟩
          rw [hS] at hr_in
          exact List.not_mem_nil hr_in
        · exact hz_mem.2.2 s hst
      · rename_i r₀ hS
        rcases List.mem_flatMap.mp hz_t with ⟨fl, hfl_list, hz_fl⟩
        have hfl : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t := Finset.mem_toList.mp hfl_list
        obtain ⟨_, _, _, hFlProps⟩ := hLocS1 t ht r₀ hS
        obtain ⟨hu₀, hu₁, hu₂, _⟩ := hFlProps fl hfl
        rcases List.mem_map.mp hz_fl with ⟨τ, hτ_in, rfl⟩
        have hu_F2 : arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈
            {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl | rfl
          · exact hu₀
          · exact hu₁
          · exact hu₂
        have hz_mem := hStdEmbedMem t _ hu_F2.1
        refine ⟨⟨t, ht, hz_mem⟩, fun s hs => ?_⟩
        by_cases hst : s ∈ zhTetFinset t
        · rcases hMemSlotExists t s hst with ⟨r, rfl⟩
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t :=
            List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hs⟩
          rw [hS, List.mem_singleton] at hr_in
          subst hr_in
          rw [hStdEmbedSlot t ht _ r]
          exact hu_F2.2
        · exact hz_mem.2.2 s hst
      · rename_i r₀ r₁ hS
        rcases List.mem_flatMap.mp hz_t with ⟨fl, hfl_list, hz_fl⟩
        have hfl : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t := Finset.mem_toList.mp hfl_list
        obtain ⟨_, _, _, hFlProps⟩ := hLocS2 t ht r₀ r₁ hS
        obtain ⟨hu₀, hu₁, _⟩ := hFlProps fl hfl
        rcases List.mem_map.mp hz_fl with ⟨τ, hτ_in, rfl⟩
        have hu_E1 : arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈
            {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0 ∧ c2aStdBary u r₁ = 0} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl
          · exact hu₀
          · exact hu₁
        have hz_mem := hStdEmbedMem t _ hu_E1.1
        refine ⟨⟨t, ht, hz_mem⟩, fun s hs => ?_⟩
        by_cases hst : s ∈ zhTetFinset t
        · rcases hMemSlotExists t s hst with ⟨r, rfl⟩
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t :=
            List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hs⟩
          rw [hS] at hr_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_in
          rw [hStdEmbedSlot t ht _ r]
          rcases hr_in with rfl | rfl
          · exact hu_E1.2.1
          · exact hu_E1.2.2
        · exact hz_mem.2.2 s hst
      · exact False.elim (List.not_mem_nil hz_t)

  have hOmegaProps : ∀ idx : Fin (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card,
      c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx ∈ K₁.carrier ∧
      ∀ s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1,
        c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx s = 0 := by
    intro idx
    let ω_sub := (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.symm idx
    have hex : ∃ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ, zhRefGlobSign ℒ w = ω_sub.1 :=
      List.mem_map.mp (List.mem_toFinset.mp ω_sub.2)
    have hmem : c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx ∈
        c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := (Classical.choose_spec hex).1
    exact hCandProps _ hmem

  have hIotaSingle : ∀ q : Fin K'.n,
      ι_ref (Pi.single q 1) = c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q := by
    intro q
    change ∑ v : Fin K'.n, (Pi.single q (1 : ℝ) : Fin K'.n → ℝ) v •
      c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v = _
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · intro habs
      exact False.elim (habs (Finset.mem_univ q))

  have hVertCarr : ∀ q : Fin K'.n,
      c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q ∈ K₁.carrier := by
    intro q
    change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
      (q : Fin ((c2aShellVerts K₁ v_r2_1 v_r3_1).card +
        (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card)) ∈ K₁.carrier
    refine Fin.addCases (fun i => ?_) (fun idx => ?_) q
    · simp only [c2aVertPt, Fin.addCases_left]
      exact hSingleCarr K₁ _ (hHasTet_K1 _)
    · simp only [c2aVertPt, Fin.addCases_right]
      exact (hOmegaProps idx).1

  have hShellCoord : ∀ (s : Fin K₁.n) (hs : s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1),
      let v'_s := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ s hs
      ι_ref (Pi.single v'_s 1) = Pi.single s 1 ∧
      ∀ w : Fin K'.n → ℝ, (ι_ref w) s = w v'_s := by
    intro s hs
    dsimp only
    let i_s := (c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin ⟨s, hs⟩
    let v'_s : Fin K'.n := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ s hs
    have hv_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v'_s = Pi.single s 1 := by
      change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
        (Fin.castAdd (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card i_s) = Pi.single s 1
      simp only [c2aVertPt, Fin.addCases_left, i_s, Equiv.symm_apply_apply]
    refine ⟨(hIotaSingle v'_s).trans hv_pt, fun w => ?_⟩
    change (∑ q : Fin ((c2aShellVerts K₁ v_r2_1 v_r3_1).card +
      (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card),
      w q • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q) s = w v'_s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_add]
    have hRightZero : ∑ idx : Fin (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card,
        w (Fin.natAdd (c2aShellVerts K₁ v_r2_1 v_r3_1).card idx) *
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (Fin.natAdd (c2aShellVerts K₁ v_r2_1 v_r3_1).card idx) s = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      simp only [c2aVertPt, Fin.addCases_right, (hOmegaProps idx).2 s hs, mul_zero]
    rw [hRightZero, add_zero]
    rw [Finset.sum_eq_single i_s]
    · simp only [c2aVertPt, Fin.addCases_left, i_s, Equiv.symm_apply_apply,
        Pi.single_eq_same, mul_one]
      rfl
    · intro i _ hi_ne
      simp only [c2aVertPt, Fin.addCases_left]
      have hval_ne : s ≠ ((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i).1 := by
        intro hEq
        apply hi_ne
        apply (c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm.injective
        rw [Subtype.ext_iff, Equiv.symm_apply_apply]
        exact hEq.symm
      rw [Pi.single_eq_of_ne hval_ne, mul_zero]
    · intro habs
      exact False.elim (habs (Finset.mem_univ i_s))

  have hOrientDet : ∀ {m : ℕ} (p₀ p₁ p₂ p₃ : R3) (P : Fin m → R3)
      (q : Fin m × Fin m × Fin m × Fin m),
      P q.1 = p₀ → P q.2.1 = p₁ → P q.2.2.1 = p₂ → P q.2.2.2 = p₃ →
      det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ≠ 0 →
      let q' := c2aOrientInStd p₀ p₁ p₂ p₃ q
      0 < tetDet (P q'.1, P q'.2.1, P q'.2.2.1, P q'.2.2.2) ∧
      (∀ x : Fin m, x ∈ zhTetFinset q' →
        x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2) := by
    intro m p₀ p₁ p₂ p₃ P q hP0 hP1 hP2 hP3 hDetNe
    dsimp only [c2aOrientInStd]
    split_ifs with hPos
    · refine ⟨?_, ?_⟩
      · dsimp [tetDet]
        rwa [hP0, hP1, hP2, hP3]
      · intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx
    · refine ⟨?_, ?_⟩
      · dsimp [tetDet]
        rw [hP0, hP1, hP2, hP3]
        have hlt : det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hPos) hDetNe
        have hSwap : det3Vec (p₂ - p₀) (p₁ - p₀) (p₃ - p₀) =
            - det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
          dsimp [det3Vec]; ring
        linarith
      · intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
        tauto

  have hEmitGeom : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
      (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht →
      let pos_t : Fin K'.n → R3 :=
        fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)
      let T' : Tet3 := (pos_t t'.1, pos_t t'.2.1, pos_t t'.2.2.1, pos_t t'.2.2.2)
      0 < tetDet T' ∧
      pos_t t'.1 ∈ stdTetSet3 ∧ pos_t t'.2.1 ∈ stdTetSet3 ∧
      pos_t t'.2.2.1 ∈ stdTetSet3 ∧ pos_t t'.2.2.2 ∈ stdTetSet3 ∧
      (∀ q ∈ zhTetFinset t', ι_ref (Pi.single q 1) = zhStdTetEmbed K₁.n t (pos_t q)) ∧
      (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref w = zhStdTetEmbed K₁.n t (Fintype.linearCombination ℝ pos_t w) ∧
        ι_ref w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
      (t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 →
        ∃ τ₃ ∈ zhRefTetChambers M_grid ℒ t,
          ∀ q ∈ zhTetFinset t', pos_t q ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃) := by
    intro t ht t' ht'
    dsimp only
    let pos_t : Fin K'.n → R3 :=
      fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)
    have hCore : 0 < tetDet (pos_t t'.1, pos_t t'.2.1, pos_t t'.2.2.1, pos_t t'.2.2.2) ∧
        (∀ q ∈ zhTetFinset t',
          ∃ u_q ∈ stdTetSet3, c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q = zhStdTetEmbed K₁.n t u_q) ∧
        (t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 →
          ∃ τ₃ ∈ zhRefTetChambers M_grid ℒ t,
            ∀ q ∈ zhTetFinset t', pos_t q ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃) := by
      unfold c2aEmitTet at ht'
      dsimp only at ht'
      split at ht'
      · rename_i hS
        rcases List.mem_map.mp ht' with ⟨s_loc, hs_loc, rfl⟩
        let planes_t := zhRefTetPlanes M_grid ℒ t
        let ch_t := zhRefTetChambers M_grid ℒ t
        let emb := c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht hS
        obtain ⟨hChNe, hChProps, _, _⟩ := hLocFree t ht hS
        obtain ⟨hArrRefl, hArrTrans, _, _, _, hArrSubIff, _, _, _, hArrBary,
            _, _, _, _, _, _, _, _, _, _, hArrComb⟩ :=
          hArr planes_t 2 (2 * M_grid) (hLocGrid t ht (hCard4_K1 t ht))
        have hChReal : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
          fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩
        obtain ⟨hActIff, _, _, hPosVertOf, _, _, _, hPosDet, _, _, _, _, hTetsChar, _⟩ :=
          hArrComb ch_t hChNe hChReal
        have hEmbPt : ∀ u : Fin (zhRefTetComb M_grid ℒ t).n,
            c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (emb u) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos u) ∧
            pos_t (emb u) = (zhRefTetComb M_grid ℒ t).pos u := by
          intro u
          let w_u := zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos u)
          have hw_u : w_u ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
            simp only [hS]
            exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
          have hω_u : zhRefGlobSign ℒ w_u ∈ c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨w_u, hw_u, rfl⟩)
          have hpt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (emb u) = w_u :=
            hLocEmbOm w_u hw_u hω_u
          refine ⟨hpt, ?_⟩
          dsimp [pos_t]
          rw [hpt]
          exact hCoordProjEmbed t ht _
        have hDet_t' : 0 < tetDet
            (pos_t (zhRefMapTet4 emb s_loc).1, pos_t (zhRefMapTet4 emb s_loc).2.1,
             pos_t (zhRefMapTet4 emb s_loc).2.2.1, pos_t (zhRefMapTet4 emb s_loc).2.2.2) := by
          dsimp [zhRefMapTet4, tetDet]
          rw [(hEmbPt s_loc.1).2, (hEmbPt s_loc.2.1).2,
            (hEmbPt s_loc.2.2.1).2, (hEmbPt s_loc.2.2.2).2]
          exact hPosDet s_loc hs_loc
        have hs_mem_map : tetFinset s_loc ∈ (zhRefTetComb M_grid ℒ t).tets.map tetFinset :=
          List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩
        obtain ⟨_, F, hF_mem, hF_img⟩ := (hTetsChar (tetFinset s_loc)).mp hs_mem_map
        have hF_flag : IsArrFlag4 planes_t 2 ch_t F := (Finset.mem_filter.mp hF_mem).2
        obtain ⟨hF0_r, hF1_r, hF2_r, hF3_ch, _, _, _, _, hLe01, hLe12, hLe23⟩ := hF_flag
        have hF3_r : F.2.2.2 ∈ arrRealizable planes_t 2 := (hChProps F.2.2.2 hF3_ch).1
        have hAllInFace : ∀ u ∈ tetFinset s_loc,
            (zhRefTetComb M_grid ℒ t).pos u ∈ arrClosedFace planes_t 2 F.2.2.2 := by
          intro u hu
          have hσ_mem : arrVertOf planes_t 2 ch_t u ∈
              ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
            rw [← hF_img]
            exact Finset.mem_image_of_mem _ hu
          have hσ_props : arrVertOf planes_t 2 ch_t u ∈ arrRealizable planes_t 2 ∧
              arrSignLe (arrVertOf planes_t 2 ch_t u) F.2.2.2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_mem
            rcases hσ_mem with hEq | hEq | hEq | hEq <;> rw [hEq]
            · exact ⟨hF0_r, hArrTrans _ _ _ hLe01 (hArrTrans _ _ _ hLe12 hLe23)⟩
            · exact ⟨hF1_r, hArrTrans _ _ _ hLe12 hLe23⟩
            · exact ⟨hF2_r, hLe23⟩
            · exact ⟨hF3_r, hArrRefl _⟩
          change (arrBuildCombMan3 planes_t 2 ch_t).pos u ∈ arrClosedFace planes_t 2 F.2.2.2
          rw [(hPosVertOf u).2]
          have hInOwn : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) ∈
              arrClosedFace planes_t 2 (arrVertOf planes_t 2 ch_t u) := by
            rw [(hArrBary _ hσ_props.1).2.2.2]
            exact subset_closure (hArrBary _ hσ_props.1).2.2.1
          exact (hArrSubIff _ hσ_props.1 _ hF3_r).mpr hσ_props.2 hInOwn
        have hMemMap4 : ∀ q ∈ zhTetFinset (zhRefMapTet4 emb s_loc),
            ∃ u ∈ tetFinset s_loc, q = emb u := by
          intro q hq
          simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨s_loc.1, by simp [tetFinset], rfl⟩
          · exact ⟨s_loc.2.1, by simp [tetFinset], rfl⟩
          · exact ⟨s_loc.2.2.1, by simp [tetFinset], rfl⟩
          · exact ⟨s_loc.2.2.2, by simp [tetFinset], rfl⟩
        refine ⟨hDet_t', ?_, fun _ => ⟨F.2.2.2, hF3_ch, ?_⟩⟩
        · intro q hq
          rcases hMemMap4 q hq with ⟨u, hu, rfl⟩
          exact ⟨(zhRefTetComb M_grid ℒ t).pos u,
            (hChProps F.2.2.2 hF3_ch).2.2.2 (hAllInFace u hu), (hEmbPt u).1⟩
        · intro q hq
          rcases hMemMap4 q hq with ⟨u, hu, rfl⟩
          rw [(hEmbPt u).2]
          exact hAllInFace u hu
      · rename_i r₀ hS
        rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, rfl⟩
        let planes_t := zhRefTetPlanes M_grid ℒ t
        have hr₀ : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
          have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        let b₀ : Fin K'.n := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2.1
        let u₂ := arrBary planes_t 2 fl.2.2
        let w₀ := zhStdTetEmbed K₁.n t u₀
        let w₁ := zhStdTetEmbed K₁.n t u₁
        let w₂ := zhStdTetEmbed K₁.n t u₂
        have hw_mem : ∀ w ∈ [w₀, w₁, w₂], w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        let v₀ : Fin K'.n := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₀)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₀, hw_mem w₀ (by simp), rfl⟩))
        let v₁ : Fin K'.n := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₁)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₁, hw_mem w₁ (by simp), rfl⟩))
        let v₂ : Fin K'.n := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₂)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₂, hw_mem w₂ (by simp), rfl⟩))
        obtain ⟨_, _, _, hFlProps⟩ := hLocS1 t ht r₀ hS
        obtain ⟨hu₀, hu₁, hu₂, hDetNe⟩ := hFlProps fl hfl
        have hb₀_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀ =
            zhStdTetEmbed K₁.n t (c2aStdCorner r₀) := by
          rw [← hIotaSingle b₀, (hShellCoord (c2aTetSlot t r₀) hr₀).1,
            (hCornerEmbed t ht r₀).2]
        have hv₀_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₀ = w₀ :=
          hLocEmbOm w₀ (hw_mem w₀ (by simp)) _
        have hv₁_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₁ = w₁ :=
          hLocEmbOm w₁ (hw_mem w₁ (by simp)) _
        have hv₂_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₂ = w₂ :=
          hLocEmbOm w₂ (hw_mem w₂ (by simp)) _
        have hpb₀ : pos_t b₀ = c2aStdCorner r₀ := by
          dsimp [pos_t]; rw [hb₀_pt]; exact hCoordProjEmbed t ht _
        have hpv₀ : pos_t v₀ = u₀ := by
          dsimp [pos_t, w₀] at hv₀_pt ⊢; rw [hv₀_pt]; exact hCoordProjEmbed t ht _
        have hpv₁ : pos_t v₁ = u₁ := by
          dsimp [pos_t, w₁] at hv₁_pt ⊢; rw [hv₁_pt]; exact hCoordProjEmbed t ht _
        have hpv₂ : pos_t v₂ = u₂ := by
          dsimp [pos_t, w₂] at hv₂_pt ⊢; rw [hv₂_pt]; exact hCoordProjEmbed t ht _
        obtain ⟨hDetPos, hMemOrient⟩ :=
          hOrientDet (c2aStdCorner r₀) u₀ u₁ u₂ pos_t (b₀, v₀, v₁, v₂)
            hpb₀ hpv₀ hpv₁ hpv₂ hDetNe
        refine ⟨hDetPos, ?_, ?_⟩
        · intro q hq
          rcases hMemOrient q hq with rfl | rfl | rfl | rfl
          · exact ⟨c2aStdCorner r₀, (hCornerEmbed t ht r₀).1, hb₀_pt⟩
          · exact ⟨u₀, hu₀.1, hv₀_pt⟩
          · exact ⟨u₁, hu₁.1, hv₁_pt⟩
          · exact ⟨u₂, hu₂.1, hv₂_pt⟩
        · intro ht_free
          exfalso
          have hDisj : Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1) :=
            of_decide_eq_true (List.mem_filter.mp ht_free).2
          exact Finset.disjoint_left.mp hDisj (hSlotMem t r₀) hr₀
      · rename_i r₀ r₁ hS
        rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, rfl⟩
        let planes_t := zhRefTetPlanes M_grid ℒ t
        have hr₀ : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
          have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        have hr₁ : c2aTetSlot t r₁ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
          have hm : r₁ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        let b₀ : Fin K'.n := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀
        let b₁ : Fin K'.n := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2
        let w₀ := zhStdTetEmbed K₁.n t u₀
        let w₁ := zhStdTetEmbed K₁.n t u₁
        have hw_mem : ∀ w ∈ [w₀, w₁], w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        let v₀ : Fin K'.n := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₀)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₀, hw_mem w₀ (by simp), rfl⟩))
        let v₁ : Fin K'.n := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₁)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₁, hw_mem w₁ (by simp), rfl⟩))
        obtain ⟨_, _, _, hFlProps⟩ := hLocS2 t ht r₀ r₁ hS
        obtain ⟨hu₀, hu₁, hDetNe⟩ := hFlProps fl hfl
        have hb₀_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀ =
            zhStdTetEmbed K₁.n t (c2aStdCorner r₀) := by
          rw [← hIotaSingle b₀, (hShellCoord (c2aTetSlot t r₀) hr₀).1,
            (hCornerEmbed t ht r₀).2]
        have hb₁_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₁ =
            zhStdTetEmbed K₁.n t (c2aStdCorner r₁) := by
          rw [← hIotaSingle b₁, (hShellCoord (c2aTetSlot t r₁) hr₁).1,
            (hCornerEmbed t ht r₁).2]
        have hv₀_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₀ = w₀ :=
          hLocEmbOm w₀ (hw_mem w₀ (by simp)) _
        have hv₁_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₁ = w₁ :=
          hLocEmbOm w₁ (hw_mem w₁ (by simp)) _
        have hpb₀ : pos_t b₀ = c2aStdCorner r₀ := by
          dsimp [pos_t]; rw [hb₀_pt]; exact hCoordProjEmbed t ht _
        have hpb₁ : pos_t b₁ = c2aStdCorner r₁ := by
          dsimp [pos_t]; rw [hb₁_pt]; exact hCoordProjEmbed t ht _
        have hpv₀ : pos_t v₀ = u₀ := by
          dsimp [pos_t, w₀] at hv₀_pt ⊢; rw [hv₀_pt]; exact hCoordProjEmbed t ht _
        have hpv₁ : pos_t v₁ = u₁ := by
          dsimp [pos_t, w₁] at hv₁_pt ⊢; rw [hv₁_pt]; exact hCoordProjEmbed t ht _
        obtain ⟨hDetPos, hMemOrient⟩ :=
          hOrientDet (c2aStdCorner r₀) (c2aStdCorner r₁) u₀ u₁ pos_t (b₀, b₁, v₀, v₁)
            hpb₀ hpb₁ hpv₀ hpv₁ hDetNe
        refine ⟨hDetPos, ?_, ?_⟩
        · intro q hq
          rcases hMemOrient q hq with rfl | rfl | rfl | rfl
          · exact ⟨c2aStdCorner r₀, (hCornerEmbed t ht r₀).1, hb₀_pt⟩
          · exact ⟨c2aStdCorner r₁, (hCornerEmbed t ht r₁).1, hb₁_pt⟩
          · exact ⟨u₀, hu₀.1, hv₀_pt⟩
          · exact ⟨u₁, hu₁.1, hv₁_pt⟩
        · intro ht_free
          exfalso
          have hDisj : Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1) :=
            of_decide_eq_true (List.mem_filter.mp ht_free).2
          exact Finset.disjoint_left.mp hDisj (hSlotMem t r₀) hr₀
      · rename_i hne0 hne1 hne2
        let m_old : Fin K₁.n → Fin K'.n := c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ
        have ht'_eq : t' = zhRefMapTet4 m_old t :=
          List.mem_singleton.mp ht'
        clear ht'
        subst ht'_eq
        have hOldPt : ∀ r : Fin 4,
            c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (m_old (c2aTetSlot t r)) =
              zhStdTetEmbed K₁.n t (c2aStdCorner r) ∧
            pos_t (m_old (c2aTetSlot t r)) =
              c2aStdCorner r := by
          intro r
          have hpt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (m_old (c2aTetSlot t r)) =
              zhStdTetEmbed K₁.n t (c2aStdCorner r) :=
            (hIotaSingle (m_old (c2aTetSlot t r))).symm.trans
              ((hLocOldV (c2aTetSlot t r)).trans (hCornerEmbed t ht r).2.symm)
          refine ⟨hpt, ?_⟩
          dsimp [pos_t]
          rw [hpt]
          exact hCoordProjEmbed t ht _
        refine ⟨?_, ?_, ?_⟩
        · dsimp [zhRefMapTet4]
          change 0 < tetDet
            (pos_t (m_old (c2aTetSlot t 0)),
             pos_t (m_old (c2aTetSlot t 1)),
             pos_t (m_old (c2aTetSlot t 2)),
             pos_t (m_old (c2aTetSlot t 3)))
          rw [(hOldPt 0).2, (hOldPt 1).2, (hOldPt 2).2, (hOldPt 3).2]
          dsimp [tetDet, det3Vec, c2aStdCorner]
          simp [BraidClosure.mkR3]
        · intro q hq
          simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨c2aStdCorner 0, (hCornerEmbed t ht 0).1, (hOldPt 0).1⟩
          · exact ⟨c2aStdCorner 1, (hCornerEmbed t ht 1).1, (hOldPt 1).1⟩
          · exact ⟨c2aStdCorner 2, (hCornerEmbed t ht 2).1, (hOldPt 2).1⟩
          · exact ⟨c2aStdCorner 3, (hCornerEmbed t ht 3).1, (hOldPt 3).1⟩
        · intro ht_free
          exfalso
          have hDisj : Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1) :=
            of_decide_eq_true (List.mem_filter.mp ht_free).2
          cases hList : c2aSSlots K₁ v_r2_1 v_r3_1 t with
          | nil => exact hne0 hList
          | cons r₀ _ =>
            have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hList]; simp
            have hr₀ : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 :=
              of_decide_eq_true (List.mem_filter.mp hm).2
            exact Finset.disjoint_left.mp hDisj (hSlotMem t r₀) hr₀
    obtain ⟨hDet_t', hVerts_t', hFree_t'⟩ := hCore
    have hPosStd : ∀ q ∈ zhTetFinset t',
        pos_t q ∈ stdTetSet3 ∧
        c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q = zhStdTetEmbed K₁.n t (pos_t q) := by
      intro q hq
      obtain ⟨u_q, hu_q, hpt_q⟩ := hVerts_t' q hq
      have hp_eq : pos_t q = u_q := by
        dsimp [pos_t]; rw [hpt_q]; exact hCoordProjEmbed t ht u_q
      rw [← hp_eq] at hu_q hpt_q
      exact ⟨hu_q, hpt_q⟩
    refine ⟨hDet_t',
      (hPosStd t'.1 (by simp [zhTetFinset])).1,
      (hPosStd t'.2.1 (by simp [zhTetFinset])).1,
      (hPosStd t'.2.2.1 (by simp [zhTetFinset])).1,
      (hPosStd t'.2.2.2 (by simp [zhTetFinset])).1,
      fun q hq => (hIotaSingle q).trans (hPosStd q hq).2,
      fun w hw => ?_,
      hFree_t'⟩
    have hLinEq : Fintype.linearCombination ℝ pos_t w =
        ∑ q ∈ zhTetFinset t', w q • pos_t q := by
      rw [Fintype.linearCombination_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => ?_
      rw [hw.2.2 q hq_not, zero_smul]
    have hIotaEq : ι_ref w = ∑ q ∈ zhTetFinset t', w q • zhStdTetEmbed K₁.n t (pos_t q) := by
      change ∑ q : Fin K'.n, w q • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q = _
      have hSub : ∑ q : Fin K'.n, w q • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q =
          ∑ q ∈ zhTetFinset t', w q • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => ?_
        rw [hw.2.2 q hq_not, zero_smul]
      rw [hSub]
      exact Finset.sum_congr rfl fun q hq => by rw [(hPosStd q hq).2]
    have hw_sum : ∑ q ∈ zhTetFinset t', w q = 1 := by
      have hSub : ∑ q ∈ zhTetFinset t', w q = ∑ q : Fin K'.n, w q :=
        Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => hw.2.2 q hq_not
      rw [hSub, hw.2.1]
    obtain ⟨hu_mem, hSumEmbed⟩ :=
      hConvStdEmbed (zhTetFinset t') w pos_t (fun q _ => hw.1 q) hw_sum
        (fun q hq => (hPosStd q hq).1)
    rw [hLinEq, hIotaEq, hSumEmbed t]
    exact ⟨rfl, hStdEmbedMem t _ hu_mem⟩

  have hEmitRad := fun t ht t' ht' =>
    let h := hEmitGeom t ht t' ht'
    And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1
      (And.intro h.2.2.2.2.1 (And.intro h.2.2.2.2.2.1 h.2.2.2.2.2.2.1)))))

  have hEmitFree := fun t ht t' ht' =>
    let h := hEmitGeom t ht t' ht'
    And.intro h.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)

  
  intro v'
  by_cases hShell : ∃ t_col ∈ K₁.tets, t_col ∉ c2aFreeTets K₁ v_r2_1 v_r3_1 ∧
      ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t_col)
  · 
    obtain ⟨t_col, ht_col, ht_nfree, hp_tcol⟩ := hShell
    revert hp_tcol
    change ∀ hp_tcol : ι_ref (Pi.single
      (v' : Fin ((c2aShellVerts K₁ v_r2_1 v_r3_1).card +
        (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card)) 1) ∈
      zhSimplexCarrier K₁.n (zhTetFinset t_col), _
    refine Fin.addCases (fun i hp_tcol => ?_) (fun idx hp_tcol => ?_) v'
    · 
      let s_sub := (c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i
      let s : Fin K₁.n := s_sub.1
      have hs : s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := s_sub.2
      let v'_s : Fin K'.n :=
        Fin.castAdd (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card i
      have hv'_eq : v'_s = c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ s hs :=
        congrArg (Fin.castAdd (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card)
          ((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.apply_symm_apply i).symm
      obtain ⟨hp_eq, hCoord_s⟩ := hShellCoord s hs
      rw [← hv'_eq] at hp_eq hCoord_s
      obtain ⟨hRadInt, hRadBdry⟩ :=
        c2a_radial_single_vert_star_chart_pullback K₁ v_r2_1 v_r3_1 M_grid ℒ
          hSplitCells hTetPull hMan_K1 hVertCarr hEmitRad
          hCard4_K' hHasTet_K' hInj_ref hImg_ref hBdry_ref v'_s s hp_eq
      refine ⟨fun hInt => ?_, fun hBdry => ?_⟩
      · refine hRadInt (fun f_b hf_b hs_fb => ?_)
        have hs_bdry : Pi.single s (1 : ℝ) ∈ K₁.bdryCarrier := by
          refine ⟨f_b, hf_b, ?_, Fintype.sum_pi_single' s (1 : ℝ), ?_⟩
          · intro j; by_cases h : j = s <;> simp [h]
          · intro j hj
            have hne : j ≠ s := fun h => hj (h ▸ hs_fb)
            exact Pi.single_eq_of_ne hne 1
        rw [← hp_eq] at hs_bdry
        obtain ⟨f', hf', hv'_f'⟩ := (hBdryVertIff v'_s).mpr hs_bdry
        exact hInt f' hf' hv'_f'
      · have hs_bdry : Pi.single s (1 : ℝ) ∈ K₁.bdryCarrier := by
          rw [← hp_eq]
          exact (hBdryVertIff v'_s).mp hBdry
        rcases hs_bdry with ⟨f_b, hf_b, hs_simp⟩
        have hs_in_fb : s ∈ f_b := by
          by_contra hns
          have h0 := hs_simp.2.2 s hns
          simp at h0
        exact hRadBdry ⟨f_b, hf_b, hs_in_fb⟩ hCoord_s
    · 
      let v'_om : Fin K'.n :=
        Fin.natAdd (c2aShellVerts K₁ v_r2_1 v_r3_1).card idx
      let p_v : Fin K₁.n → ℝ := ι_ref (Pi.single v'_om 1)
      have hv_om : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v'_om =
          c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx := by
        change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
          (Fin.natAdd (c2aShellVerts K₁ v_r2_1 v_r3_1).card idx) = _
        simp only [c2aVertPt, Fin.addCases_right]
      have hp_om : p_v = c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx :=
        (hIotaSingle v'_om).trans hv_om
      have hp_zero_sh : ∀ s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1, p_v s = 0 := by
        rw [hp_om]
        exact (hOmegaProps idx).2
      have hNotDisj : ¬ Disjoint (zhTetFinset t_col) (c2aShellVerts K₁ v_r2_1 v_r3_1) := by
        intro hDisj
        exact ht_nfree (List.mem_filter.mpr ⟨ht_col, decide_eq_true hDisj⟩)
      obtain ⟨s_sh, hs_tet, hs_sh⟩ := Finset.not_disjoint_iff.mp hNotDisj
      let σ : Finset (Fin K₁.n) :=
        @Finset.filter _ (fun j : Fin K₁.n => 0 < p_v j) (Classical.decPred _) Finset.univ
      have hσ_sub : σ ⊆ (zhTetFinset t_col).erase s_sh := by
        intro u hu
        have hu_pos : 0 < p_v u := (Finset.mem_filter.mp hu).2
        have hu_tet : u ∈ zhTetFinset t_col := by
          by_contra hnu
          have h0 : p_v u = 0 := hp_tcol.2.2 u hnu
          linarith
        have hu_ne : u ≠ s_sh := by
          intro hEq
          rw [hEq, hp_zero_sh s_sh hs_sh] at hu_pos
          exact lt_irrefl 0 hu_pos
        exact Finset.mem_erase.mpr ⟨hu_ne, hu_tet⟩
      have hσ_le3 : σ.card ≤ 3 := by
        calc σ.card
            ≤ ((zhTetFinset t_col).erase s_sh).card := Finset.card_le_card hσ_sub
          _ = (zhTetFinset t_col).card - 1 := Finset.card_erase_of_mem hs_tet
          _ = 3 := by rw [hCard4_K1 t_col ht_col]
      have hσ_ne : σ.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hAllZero : ∀ j : Fin K₁.n, p_v j = 0 := by
          intro j
          have hj_not : j ∉ σ := by simp [hempty]
          have hle : p_v j ≤ 0 := by
            by_contra hgt
            push_neg at hgt
            exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
          exact le_antisymm hle (hp_tcol.1 j)
        have hsum : ∑ j : Fin K₁.n, p_v j = 1 := hp_tcol.2.1
        simp [hAllZero] at hsum
      have hσ_ge1 : 1 ≤ σ.card := Finset.card_pos.mpr hσ_ne
      have hInt_σ : ∀ u ∈ σ, ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → u ∉ f_b := by
        intro u hu f_b hf_b hu_fb
        have hu_pos : 0 < p_v u := (Finset.mem_filter.mp hu).2
        have hu_tet : u ∈ zhTetFinset t_col := Finset.mem_of_mem_erase (hσ_sub hu)
        have hMeet : (zhTetFinset t_col ∩
            (Finset.univ.image v_r2_1 ∪ Finset.univ.image v_r3_1)).Nonempty :=
          ⟨s_sh, Finset.mem_inter.mpr ⟨hs_tet, hs_sh⟩⟩
        have hu_r2 : u ∈ Finset.univ.image v_r2_1 :=
          hIso_K1 t_col ht_col hMeet u hu_tet ⟨f_b, hf_b, hu_fb⟩
        have hu_sh : u ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := Finset.mem_union_left _ hu_r2
        rw [hp_zero_sh u hu_sh] at hu_pos
        exact lt_irrefl 0 hu_pos
      refine ⟨fun _ => ?_, fun hBdry => ?_⟩
      · by_cases h1 : σ.card = 1
        · obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp h1
          have hs_mem : s ∈ σ := by rw [hs_eq]; exact Finset.mem_singleton_self s
          have hp_single : p_v = Pi.single s 1 := by
            have hOtherZero : ∀ j : Fin K₁.n, j ≠ s → p_v j = 0 := by
              intro j hj_ne
              have hj_not : j ∉ σ := by rw [hs_eq, Finset.mem_singleton]; exact hj_ne
              have hle : p_v j ≤ 0 := by
                by_contra hgt
                push_neg at hgt
                exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
              exact le_antisymm hle (hp_tcol.1 j)
            have hs_one : p_v s = 1 := by
              have hsum : ∑ j : Fin K₁.n, p_v j = 1 := hp_tcol.2.1
              rw [Finset.sum_eq_single s
                (fun j _ hj => hOtherZero j hj)
                (fun habs => False.elim (habs (Finset.mem_univ s)))] at hsum
              exact hsum
            ext j
            by_cases hj : j = s
            · subst hj; simp [hs_one]
            · rw [hOtherZero j hj, Pi.single_eq_of_ne hj]
          exact (c2a_radial_single_vert_star_chart_pullback K₁ v_r2_1 v_r3_1 M_grid ℒ
            hSplitCells hTetPull hMan_K1 hVertCarr hEmitRad
            hCard4_K' hHasTet_K' hInj_ref hImg_ref hBdry_ref v'_om s hp_single).1
            (hInt_σ s hs_mem)
        · have h23 : σ.card = 2 ∨ σ.card = 3 := by omega
          obtain ⟨L_v, δ, hδ, hLv0, hInjL, hCube⟩ :=
            c2a_collar_diamond_and_bipyramid_witnesses K₁ K' ι_ref hCycleWalk
              hFC1_K1 hInj_ref hImg_ref hParentTet v'_om (hHasTet_K' v'_om) h23 hInt_σ
          have hDetL := hUnivDet K' v'_om L_v hCard4_K' hInjL
          exact (hStarChart K' v'_om L_v δ hNodup_K' hCard4_K' (hHasTet_K' v'_om)
            hδ hLv0 hInjL hDetL).1 hCube
      · exfalso
        have hp_bdry : p_v ∈ K₁.bdryCarrier := (hBdryVertIff v'_om).mp hBdry
        rcases hp_bdry with ⟨f_b, hf_b, hp_fb⟩
        obtain ⟨u₀, hu₀⟩ := hσ_ne
        have hu₀_pos : 0 < p_v u₀ := (Finset.mem_filter.mp hu₀).2
        have hu₀_in : u₀ ∈ f_b := by
          by_contra hnu
          have h0 := hp_fb.2.2 u₀ hnu
          linarith
        exact hInt_σ u₀ hu₀ f_b hf_b hu₀_in
  · 
    obtain ⟨hFreeInt, hFreeBdry⟩ :=
      c2a_free_star_flat_linear_witnesses K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ φ_star cells_vt
        hArr hLoc hPhiStar hCellPlanesIn hEmitFree
        hHasTet_K' hInj_ref hImg_ref hBdry_ref hBdryVertIff v' hShell
    refine ⟨fun hInt => ?_, fun hBdry => ?_⟩
    · obtain ⟨L_v, δ, hδ, hLv0, hInjL, hCube⟩ := hFreeInt hInt
      have hDetL := hUnivDet K' v' L_v hCard4_K' hInjL
      exact (hStarChart K' v' L_v δ hNodup_K' hCard4_K' (hHasTet_K' v')
        hδ hLv0 hInjL hDetL).1 hCube
    · obtain ⟨L_v, δ, hδ, hLv0, hInjL, hSubH, hHalfCube, hBdryEq⟩ := hFreeBdry hBdry
      have hDetL := hUnivDet K' v' L_v hCard4_K' hInjL
      exact (hStarChart K' v' L_v δ hNodup_K' hCard4_K' (hHasTet_K' v')
        hδ hLv0 hInjL hDetL).2 ⟨hSubH, hHalfCube, hBdryEq⟩


theorem cut2ad_shell_preserving_arr_refinement_man3 : (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (r₂ r₃ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (δ_mesh : ℝ)
      (ℒ_extra : List (Fin K₁.n → ℝ)),
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsFC1CombMan3 K₁ →
      IsPreconnected K₁.carrier →
      Set.InjOn ι_K₁ K₁.carrier →
      IsClosed T_K₁_m →
      IsClosed T_K₁_p →
      IsClosed S_mid_K₁ →
      Disjoint T_K₁_m T_K₁_p →
      Disjoint T_K₁_m S_mid_K₁ →
      Disjoint T_K₁_p S_mid_K₁ →
      K₁.bdryCarrier = T_K₁_m ∪ T_K₁_p ∪ S_mid_K₁ →
      wtHasOuterShell12 W₁₁ K₁ t₀ ι_K₁ S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1 →
      Cut2ADShellIsolated K₁ v_r2_1 v_r3_1 →
      0 < δ_mesh →
      ∃ (M_grid : ℕ)
        (ℒ : List (Fin K₁.n → ℝ))
        (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
        (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
        (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
          r₂ r₃ v_r2_1 v_r3_1 δ_mesh ℒ_extra M_grid ℒ
          K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref :=
by
  classical
  intro hEquiv hArr W₁₁ K₁ t₀ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1 δ_mesh ℒ_extra
    _hr2_lo _hr2_r3 _hr3_hi _hMan_W11 _hBdry_W11 _ht0
    hFC1_K1 hPre_K1 hInj_K1
    hCl_m1 hCl_p1 hCl_s1 hDisj_mp1 hDisj_ms1 hDisj_ps1 hBdry_K1
    hShell_K1 hIso_K1 hδ_mesh

  have hMan_K1 : IsZHOrientablePLMan3 K₁ := (hEquiv K₁).mpr hFC1_K1
  obtain ⟨hTetsNe_K1, hNodup_K1, hCard4_K1, hHasTet_K1, _hFaceMult_K1, hCoherent_K1,
      hCharts_K1⟩ := id hMan_K1

  have hMemFreeTets : ∀ {t}, t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 →
      t ∈ K₁.tets ∧ Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1) := by
    intro t ht
    rw [c2aFreeTets, List.mem_filter] at ht
    exact ⟨ht.1, of_decide_eq_true ht.2⟩

  let φ_star : Fin K₁.n → (Fin K₁.n → ℝ) → R3 := fun v =>
    if hb : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f then
      Classical.choose ((hCharts_K1 v).2 hb)
    else
      Classical.choose ((hCharts_K1 v).1 (fun f hf hvf => hb ⟨f, hf, hvf⟩))

  have hCellsEx : ∀ (v : Fin K₁.n) (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 → v ∈ zhTetFinset t →
      ∃ cells : List PolyCell3,
        IsPolyCellPartition stdTetSet3 cells ∧
        ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3,
          Set.EqOn (φ_star v ∘ zhStdTetEmbed K₁.n t) A (polyCellSet H) := by
    intro v t ht_free hvt
    have ht : t ∈ K₁.tets := (hMemFreeTets ht_free).1
    by_cases hb : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f
    · have hφ_eq : φ_star v = Classical.choose ((hCharts_K1 v).2 hb) := dif_pos hb
      obtain ⟨_ψ_v, _, _, hPA_t, _⟩ := Classical.choose_spec ((hCharts_K1 v).2 hb)
      have hPA := hPA_t t ht hvt
      rw [← hφ_eq] at hPA
      exact hPA.2
    · have hφ_eq : φ_star v =
          Classical.choose ((hCharts_K1 v).1 (fun f hf hvf => hb ⟨f, hf, hvf⟩)) := dif_neg hb
      obtain ⟨_ψ_v, _, _, hPA_t, _⟩ :=
        Classical.choose_spec ((hCharts_K1 v).1 (fun f hf hvf => hb ⟨f, hf, hvf⟩))
      have hPA := hPA_t t ht hvt
      rw [← hφ_eq] at hPA
      exact hPA.2

  let cells_vt : Fin K₁.n → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3 :=
    fun v t =>
      if h : t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 ∧ v ∈ zhTetFinset t then
        Classical.choose (hCellsEx v t h.1 h.2)
      else
        []

  have hPhiStar : ∀ v : Fin K₁.n,
      ((∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → v ∉ f) →
        ContinuousOn (φ_star v) (K₁.closedStar v) ∧
        Set.InjOn (φ_star v) (K₁.closedStar v) ∧
        Set.MapsTo (φ_star v) (K₁.closedStar v) (closedCube3 1) ∧
        (∃ ψ_v : R3 → (Fin K₁.n → ℝ),
          ContinuousOn ψ_v (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (K₁.closedStar v) ∧
          (∀ w ∈ K₁.closedStar v, ψ_v (φ_star v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_star v (ψ_v x) = x)) ∧
        φ_star v (Pi.single v 1) = 0 ∧
        φ_star v '' {w ∈ K₁.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
      ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
        let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
        ContinuousOn (φ_star v) (K₁.closedStar v) ∧
        Set.InjOn (φ_star v) (K₁.closedStar v) ∧
        Set.MapsTo (φ_star v) (K₁.closedStar v) H_plus ∧
        (∃ ψ_v : R3 → (Fin K₁.n → ℝ),
          ContinuousOn ψ_v H_plus ∧
          Set.MapsTo ψ_v H_plus (K₁.closedStar v) ∧
          (∀ w ∈ K₁.closedStar v, ψ_v (φ_star v w) = w) ∧
          (∀ x ∈ H_plus, φ_star v (ψ_v x) = x)) ∧
        φ_star v (Pi.single v 1) = 0 ∧
        φ_star v '' (K₁.closedStar v ∩ K₁.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
        φ_star v '' {w ∈ K₁.closedStar v | w v = 0} =
          {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) ∧
      (∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, v ∈ zhTetFinset t →
        IsPolyCellPartition stdTetSet3 (cells_vt v t) ∧
        ∀ H ∈ cells_vt v t, ∃ A : R3 →ᵃ[ℝ] R3,
          Set.EqOn (φ_star v ∘ zhStdTetEmbed K₁.n t) A (polyCellSet H)) := by
    intro v
    refine ⟨?_, ?_, ?_⟩
    · intro hInt
      have hnb : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f :=
        fun ⟨f, hf, hvf⟩ => hInt f hf hvf
      have hφ_eq : φ_star v =
          Classical.choose ((hCharts_K1 v).1 (fun f hf hvf => hnb ⟨f, hf, hvf⟩)) := dif_neg hnb
      obtain ⟨ψ_v, hCont_φ, hPA_ψ, _hPA_t, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ, hZero_φ, hLink_φ⟩ :=
        Classical.choose_spec ((hCharts_K1 v).1 (fun f hf hvf => hnb ⟨f, hf, hvf⟩))
      refine ⟨?_, ?_, ?_, ⟨ψ_v, hPA_ψ.1, hMaps_ψ, ?_, ?_⟩, ?_, ?_⟩
      · rw [hφ_eq]; exact hCont_φ
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hL₁ : ψ_v (φ_star v w₁) = w₁ := by rw [hφ_eq]; exact hLeft_φ w₁ hw₁
        have hL₂ : ψ_v (φ_star v w₂) = w₂ := by rw [hφ_eq]; exact hLeft_φ w₂ hw₂
        calc w₁ = ψ_v (φ_star v w₁) := hL₁.symm
          _ = ψ_v (φ_star v w₂) := congrArg ψ_v hEq
          _ = w₂ := hL₂
      · rw [hφ_eq]; exact hMaps_φ
      · intro w hw; rw [hφ_eq]; exact hLeft_φ w hw
      · intro x hx; rw [hφ_eq]; exact hRight_φ x hx
      · rw [hφ_eq]; exact hZero_φ
      · rw [hφ_eq]; exact hLink_φ
    · intro hb
      dsimp only
      have hφ_eq : φ_star v = Classical.choose ((hCharts_K1 v).2 hb) := dif_pos hb
      obtain ⟨ψ_v, hCont_φ, hPA_ψ, _hPA_t, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ,
          hZero_φ, hBdry_φ, hLink_φ⟩ :=
        Classical.choose_spec ((hCharts_K1 v).2 hb)
      refine ⟨?_, ?_, ?_, ⟨ψ_v, hPA_ψ.1, hMaps_ψ, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hφ_eq]; exact hCont_φ
      · intro w₁ hw₁ w₂ hw₂ hEq
        rw [hφ_eq] at hEq
        calc w₁ = ψ_v (Classical.choose ((hCharts_K1 v).2 hb) w₁) := (hLeft_φ w₁ hw₁).symm
          _ = ψ_v (Classical.choose ((hCharts_K1 v).2 hb) w₂) := congrArg ψ_v hEq
          _ = w₂ := hLeft_φ w₂ hw₂
      · rw [hφ_eq]; exact hMaps_φ
      · intro w hw; rw [hφ_eq]; exact hLeft_φ w hw
      · intro x hx; rw [hφ_eq]; exact hRight_φ x hx
      · rw [hφ_eq]; exact hZero_φ
      · rw [hφ_eq]; exact hBdry_φ
      · rw [hφ_eq]; exact hLink_φ
    · intro t ht_free hvt
      have hcond : t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 ∧ v ∈ zhTetFinset t := ⟨ht_free, hvt⟩
      have hc_eq : cells_vt v t = Classical.choose (hCellsEx v t ht_free hvt) := dif_pos hcond
      rw [hc_eq]
      exact Classical.choose_spec (hCellsEx v t ht_free hvt)

  let M_grid : ℕ := c2aGridM ι_K₁ δ_mesh
  let ℒ : List (Fin K₁.n → ℝ) :=
    zhRefFuncList K₁.n M_grid (c2aFreeTets K₁ v_r2_1 v_r3_1) cells_vt ++ ℒ_extra

  have hM_ge1 : 1 ≤ M_grid := Nat.le_add_left 1 (Nat.ceil ((6 * c2aLipConst ι_K₁) / δ_mesh))

  have hMeshBound : 6 * c2aLipConst ι_K₁ < δ_mesh * (M_grid : ℝ) := by
    have hCeil : (6 * c2aLipConst ι_K₁) / δ_mesh ≤
        (Nat.ceil ((6 * c2aLipConst ι_K₁) / δ_mesh) : ℝ) :=
      Nat.le_ceil ((6 * c2aLipConst ι_K₁) / δ_mesh)
    have hLtM : (Nat.ceil ((6 * c2aLipConst ι_K₁) / δ_mesh) : ℝ) < (M_grid : ℝ) := by
      dsimp [M_grid, c2aGridM]
      push_cast
      linarith
    have hDivLt : (6 * c2aLipConst ι_K₁) / δ_mesh < (M_grid : ℝ) := lt_of_le_of_lt hCeil hLtM
    calc 6 * c2aLipConst ι_K₁
        = δ_mesh * ((6 * c2aLipConst ι_K₁) / δ_mesh) :=
          (mul_div_cancel₀ (6 * c2aLipConst ι_K₁) (ne_of_gt hδ_mesh)).symm
      _ < δ_mesh * (M_grid : ℝ) := mul_lt_mul_of_pos_left hDivLt hδ_mesh

  have hCoordSub : ∀ α ∈ zhRefCoordFuncs K₁.n M_grid, α ∈ ℒ := by
    intro α hα
    exact List.mem_append_left _ (List.mem_append_left _ hα)

  have hExtraSub : ∀ α ∈ ℒ_extra, α ∈ ℒ := by
    intro α hα
    exact List.mem_append_right _ hα

  have hCard3_le : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin K₁.n)).card
        ≤ ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin K₁.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hCellPlanesIn : ∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, ∀ v ∈ zhTetFinset t,
      ∀ H ∈ cells_vt v t, ∀ p ∈ H, p.1 ≠ 0 → p ∈ zhRefTetPlanes M_grid ℒ t := by
    intro t ht_free v hvt H hH p hp hp_ne
    have ht : t ∈ K₁.tets := (hMemFreeTets ht_free).1
    have hCard4 : (zhTetFinset t).card = 4 := hCard4_K1 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h13 : t.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h14 : t.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    let α_p : Fin K₁.n → ℝ := fun j =>
      (if j = t.2.1 then p.1 0 else 0) +
      (if j = t.2.2.1 then p.1 1 else 0) +
      (if j = t.2.2.2 then p.1 2 else 0) - p.2
    have hα_cell : α_p ∈ zhRefCellFuncs K₁.n (c2aFreeTets K₁ v_r2_1 v_r3_1) cells_vt := by
      refine List.mem_flatMap.mpr ⟨t, ht_free, ?_⟩
      refine List.mem_flatMap.mpr ⟨v, ?_, ?_⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hvt⟩
      · exact List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    have hα_mem : α_p ∈ ℒ :=
      List.mem_append_left _ (List.mem_append_right _ hα_cell)
    have hα1 : α_p t.1 = -p.2 := by
      dsimp [α_p]
      rw [if_neg h12, if_neg h13, if_neg h14]
      ring
    have hα2 : α_p t.2.1 = p.1 0 - p.2 := by
      dsimp [α_p]
      rw [if_pos rfl, if_neg h23, if_neg h24]
      ring
    have hα3 : α_p t.2.2.1 = p.1 1 - p.2 := by
      dsimp [α_p]
      rw [if_neg (Ne.symm h23), if_pos rfl, if_neg h34]
      ring
    have hα4 : α_p t.2.2.2 = p.1 2 - p.2 := by
      dsimp [α_p]
      rw [if_neg (Ne.symm h24), if_neg (Ne.symm h34), if_pos rfl]
      ring
    have hPull : zhRefPullPlane t α_p = p := by
      refine Prod.ext ?_ ?_
      · dsimp [zhRefPullPlane]
        rw [hα1, hα2, hα3, hα4]
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3]
      · dsimp [zhRefPullPlane]
        rw [hα1]
        ring
    exact List.mem_append_right _
      (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α_p, hα_mem, hPull⟩,
        @decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hp_ne⟩)

  have hLoc : C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ :=
    c2a_local_arr_faces_and_bary_glue K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ hArr
      hTetsNe_K1 hNodup_K1 hCard4_K1 hHasTet_K1 hδ_mesh hM_ge1 hMeshBound hCoordSub

  let K' : ZHCombMan3 := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
  let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
  let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K₁.comp ι_ref
  let v_r2_K' : Fin 4 → Fin K'.n := fun j => c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (v_r2_1 j)
  let v_r3_K' : Fin 4 → Fin K'.n := fun j => c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (v_r3_1 j)
  let S_mid_K' : Set (Fin K'.n → ℝ) :=
    ⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2_K')

  obtain ⟨hTetsNe_K', hNodup_K', hCard4_K', hHasTet_K', hFaceMult_K',
      hInj_ref, hImg_ref, hBdry_ref, hSmid_img, hSmid_sub, hShell_K',
      hBdryFaceIff, hBdryVertIff, hParentTet, hFreeTetEmb, hShellDichot, hEdgeChains⟩ :=
    c2a_rel_join_carrier_bij_facets_and_chains W₁₁ t₀ K₁ ι_K₁ S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1
      δ_mesh M_grid ℒ hArr hFC1_K1 hShell_K1 hIso_K1 hLoc

  have hCoherent_K' : ∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' → ∀ a b c : Fin K'.n,
      ¬ (zhTetHasOrientedFace t₁' a b c = true ∧ zhTetHasOrientedFace t₂' a b c = true) :=
    c2a_rel_join_coherent_orientation K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ hArr
      hTetsNe_K1 hNodup_K1 hCard4_K1 hCoherent_K1 hLoc

  have hTetPull :=
    (pss_pa_lattice_and_tet_pullback
      static_tet_and_pyramid_cone_star_charts.2.2
      poly_cell_partition_restriction_and_pullback).2.2

  have hCharts_K' :=
    c2a_intrinsic_star_charts_and_pullbacks K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ φ_star cells_vt
      star_shaped_simplicial_cone_cube_and_halfcube_charts
      static_tet_and_pyramid_cone_star_charts.2.2
      pecs_two_regular_graph_cycle_walk
      hTetPull
      hArr hFC1_K1 hMan_K1 hIso_K1 hLoc hPhiStar hCellPlanesIn
      hNodup_K' hCard4_K' hHasTet_K' hInj_ref hImg_ref hBdry_ref hBdryVertIff hParentTet

  have hMan_K' : IsZHOrientablePLMan3 K' :=
    ⟨hTetsNe_K', hNodup_K', hCard4_K', hHasTet_K', hFaceMult_K', hCoherent_K', hCharts_K'⟩
  have hFC1_K' : IsFC1CombMan3 K' := (hEquiv K').mp hMan_K'

  have hSimpCompact : ∀ s : Finset (Fin K'.n), IsCompact (zhSimplexCarrier K'.n s) := by
    intro s
    let Box : Set (Fin K'.n → ℝ) := Set.pi Set.univ (fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1)
    have hBoxCompact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (zhSimplexCarrier K'.n s) := by
      have hEq : zhSimplexCarrier K'.n s =
          (((⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | (0 : ℝ) ≤ w i}) ∩
            {w : Fin K'.n → ℝ | ∑ i : Fin K'.n, w i = (1 : ℝ)}) ∩
           (⋂ i : Fin K'.n, ⋂ (_ : i ∉ s), {w : Fin K'.n → ℝ | w i = (0 : ℝ)})) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i =>
          isClosed_le (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (0 : ℝ))
            (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (1 : ℝ)))).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i)
            (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (0 : ℝ)))
    have hSubBox : zhSimplexCarrier K'.n s ⊆ Box := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin K'.n, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    exact IsCompact.of_isClosed_subset hBoxCompact hClosedSimp hSubBox

  have hCompact_K' : IsCompact K'.carrier := by
    have hEq : K'.carrier =
        ⋃ t' ∈ K'.tets.toFinset, zhSimplexCarrier K'.n (zhTetFinset t') := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K'.tets.toFinset.finite_toSet.isCompact_biUnion
      (fun t' _ => hSimpCompact (zhTetFinset t'))

  have hCont_ref : Continuous ⇑ι_ref := ι_ref.continuous_of_finiteDimensional
  have hClosed_K' : IsClosed K'.carrier := hCompact_K'.isClosed

  have hPre_K' : IsPreconnected K'.carrier := by
    haveI : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp hCompact_K'
    let e_carr : ↥K'.carrier ≃ ↥K₁.carrier :=
      Equiv.ofBijective
        (fun x => ⟨ι_ref x.1, by rw [← hImg_ref]; exact ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (hInj_ref x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨y, hy⟩ => by
           rw [← hImg_ref] at hy
           rcases hy with ⟨x, hx, rfl⟩
           exact ⟨⟨x, hx⟩, rfl⟩⟩
    have hCont_ecarr : Continuous ⇑e_carr :=
      (hCont_ref.comp continuous_subtype_val).subtype_mk _
    have hCont_ecarr_symm : Continuous ⇑e_carr.symm :=
      hCont_ecarr.continuous_symm_of_equiv_compact_to_t2
    let g_inv : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun y =>
      if hy : y ∈ K₁.carrier then (e_carr.symm ⟨y, hy⟩).1 else 0
    have hContOn_ginv : ContinuousOn g_inv K₁.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : K₁.carrier.domRestrict g_inv = fun q : ↥K₁.carrier => (e_carr.symm q).1 := by
        funext ⟨q, hq⟩
        change (if hq' : q ∈ K₁.carrier then (e_carr.symm ⟨q, hq'⟩).1 else 0) =
          (e_carr.symm ⟨q, hq⟩).1
        exact dif_pos hq
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_ecarr_symm
    have hImg_ginv : g_inv '' K₁.carrier = K'.carrier := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        dsimp [g_inv]
        rw [dif_pos hy]
        exact (e_carr.symm ⟨y, hy⟩).2
      · intro hx
        have hy : ι_ref x ∈ K₁.carrier := by
          rw [← hImg_ref]
          exact ⟨x, hx, rfl⟩
        refine ⟨ι_ref x, hy, ?_⟩
        dsimp [g_inv]
        rw [dif_pos hy]
        exact congrArg Subtype.val (e_carr.symm_apply_apply ⟨x, hx⟩)
    rw [← hImg_ginv]
    exact hPre_K1.image g_inv hContOn_ginv

  have hInj_ιK' : Set.InjOn ι_K' K'.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hw₁_1 : ι_ref w₁ ∈ K₁.carrier := by rw [← hImg_ref]; exact ⟨w₁, hw₁, rfl⟩
    have hw₂_1 : ι_ref w₂ ∈ K₁.carrier := by rw [← hImg_ref]; exact ⟨w₂, hw₂, rfl⟩
    exact hInj_ref hw₁ hw₂ (hInj_K1 hw₁_1 hw₂_1 hEq)

  have hBdrySub : ∀ M : ZHCombMan3, M.bdryCarrier ⊆ M.carrier := by
    intro M w hw
    rcases hw with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hBdry_K'_pre : K'.bdryCarrier = K'.carrier ∩ ι_ref ⁻¹' K₁.bdryCarrier := by
    ext w
    constructor
    · intro hw
      refine ⟨hBdrySub K' hw, ?_⟩
      rw [Set.mem_preimage, ← hBdry_ref]
      exact ⟨w, hw, rfl⟩
    · rintro ⟨hw_carr, hw_pre⟩
      rw [Set.mem_preimage, ← hBdry_ref] at hw_pre
      rcases hw_pre with ⟨w', hw'_bdry, hEq⟩
      have hw'_eq : w = w' := hInj_ref hw_carr (hBdrySub K' hw'_bdry) hEq.symm
      rwa [hw'_eq]

  have hSmid_K'_pre : S_mid_K' = K'.carrier ∩ ι_ref ⁻¹' S_mid_K₁ := by
    ext w
    constructor
    · intro hw
      refine ⟨hSmid_sub hw, ?_⟩
      rw [Set.mem_preimage, ← hSmid_img]
      exact ⟨w, hw, rfl⟩
    · rintro ⟨hw_carr, hw_pre⟩
      rw [Set.mem_preimage, ← hSmid_img] at hw_pre
      rcases hw_pre with ⟨w', hw'_smid, hEq⟩
      have hw'_eq : w = w' := hInj_ref hw_carr (hSmid_sub hw'_smid) hEq.symm
      rwa [hw'_eq]

  let T_K'_m : Set (Fin K'.n → ℝ) := K'.carrier ∩ ι_ref ⁻¹' T_K₁_m
  let T_K'_p : Set (Fin K'.n → ℝ) := K'.carrier ∩ ι_ref ⁻¹' T_K₁_p

  have hCl_m' : IsClosed T_K'_m := hClosed_K'.inter (hCl_m1.preimage hCont_ref)
  have hCl_p' : IsClosed T_K'_p := hClosed_K'.inter (hCl_p1.preimage hCont_ref)
  have hCl_s' : IsClosed S_mid_K' := by
    rw [hSmid_K'_pre]
    exact hClosed_K'.inter (hCl_s1.preimage hCont_ref)

  have hDisj_mp' : Disjoint T_K'_m T_K'_p := by
    rw [Set.disjoint_left]
    intro w hwm hwp
    exact Set.disjoint_left.mp hDisj_mp1 hwm.2 hwp.2

  have hDisj_ms' : Disjoint T_K'_m S_mid_K' := by
    rw [hSmid_K'_pre, Set.disjoint_left]
    intro w hwm hws
    exact Set.disjoint_left.mp hDisj_ms1 hwm.2 hws.2

  have hDisj_ps' : Disjoint T_K'_p S_mid_K' := by
    rw [hSmid_K'_pre, Set.disjoint_left]
    intro w hwp hws
    exact Set.disjoint_left.mp hDisj_ps1 hwp.2 hws.2

  have hBdry_K'_eq : K'.bdryCarrier = T_K'_m ∪ T_K'_p ∪ S_mid_K' := by
    rw [hBdry_K'_pre, hBdry_K1, hSmid_K'_pre]
    ext w
    simp only [T_K'_m, T_K'_p, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union]
    tauto

  have hImg_m' : ι_ref '' T_K'_m = T_K₁_m := by
    ext y
    constructor
    · rintro ⟨w, ⟨_, hwm⟩, rfl⟩
      exact hwm
    · intro hy
      have hy_bdry : y ∈ K₁.bdryCarrier := by
        rw [hBdry_K1]
        exact Or.inl (Or.inl hy)
      have hy_carr : y ∈ ι_ref '' K'.carrier := by
        rw [hImg_ref]
        exact hBdrySub K₁ hy_bdry
      rcases hy_carr with ⟨w, hw_carr, rfl⟩
      exact ⟨w, ⟨hw_carr, hy⟩, rfl⟩

  have hImg_p' : ι_ref '' T_K'_p = T_K₁_p := by
    ext y
    constructor
    · rintro ⟨w, ⟨_, hwp⟩, rfl⟩
      exact hwp
    · intro hy
      have hy_bdry : y ∈ K₁.bdryCarrier := by
        rw [hBdry_K1]
        exact Or.inl (Or.inr hy)
      have hy_carr : y ∈ ι_ref '' K'.carrier := by
        rw [hImg_ref]
        exact hBdrySub K₁ hy_bdry
      rcases hy_carr with ⟨w, hw_carr, rfl⟩
      exact ⟨w, ⟨hw_carr, hy⟩, rfl⟩

  refine ⟨M_grid, ℒ, K', ι_K', T_K'_m, T_K'_p, S_mid_K', v_r2_K', v_r3_K', ι_ref, ?_⟩
  unfold Cut2ADShellPreservingArrSpec
  dsimp only
  exact ⟨hFC1_K', hPre_K', hInj_ιK', hM_ge1, hCoordSub, hExtraSub, (fun _ => rfl),
    hInj_ref, hImg_ref, hBdry_ref,
    hCl_m', hCl_p', hCl_s', hDisj_mp', hDisj_ms', hDisj_ps', hBdry_K'_eq,
    hImg_m', hImg_p', hSmid_img, hShell_K',
    hBdryFaceIff, hParentTet, hFreeTetEmb, hShellDichot, hEdgeChains⟩


theorem cut2ad_flat_half_star_link_path : Cut2AD1FlatHalfLinkEngine :=
by
  intro N tris v b_quad Ψ r starSet coneSet coneBdry
    hNodup_tris hCard3 hv_verts hr_pos hΨ_v hInj_star hMaps_star hAff_star hCover
    lkEdges lkVerts
  let e : Fin N → (Fin N → ℝ) := fun x => Pi.single x 1
  have he_same : ∀ x : Fin N, e x x = 1 := by intro x; simp [e]
  have he_ne : ∀ {x y : Fin N}, y ≠ x → e x y = 0 := by intro x y hne; simp [e, Pi.single_eq_of_ne hne]
  have he_mem_simp : ∀ (s : Finset (Fin N)) (x : Fin N), x ∈ s → e x ∈ zhSimplexCarrier N s := by
    intro s x hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [e]
      by_cases hi : i = x
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    · dsimp only [e]
      simp [Pi.single_apply]
    · intro i hi
      have hne : i ≠ x := fun h => hi (h ▸ hx)
      exact he_ne hne
  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin N)}, s₁ ⊆ s₂ →
      zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h => hi (hsub h))⟩
  have hSimp_conv : ∀ {s : Finset (Fin N)} {w₁ w₂ : Fin N → ℝ} {a b : ℝ},
      w₁ ∈ zhSimplexCarrier N s → w₂ ∈ zhSimplexCarrier N s →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      a • w₁ + b • w₂ ∈ zhSimplexCarrier N s := by
    intro s w₁ w₂ a b hw₁ hw₂ ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change 0 ≤ a * w₁ i + b * w₂ i
      exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
    · change (∑ i : Fin N, (a * w₁ i + b * w₂ i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
      linarith
    · intro i hi
      change a * w₁ i + b * w₂ i = 0
      rw [hw₁.2.2 i hi, hw₂.2.2 i hi]
      ring

  
  let L_star := tris.filter (fun f => decide (v ∈ f))
  have hlkEdges_eq : lkEdges = L_star.map (fun f => f \ {v}) := rfl
  obtain ⟨_, f₀, hf₀_tris, hv_f₀⟩ := Finset.mem_filter.mp hv_verts
  have hev_star : e v ∈ starSet := ⟨f₀, hf₀_tris, hv_f₀, he_mem_simp f₀ v hv_f₀⟩
  have hlkEdges_ne : lkEdges ≠ [] := by
    intro hEmpty
    have hf₀_L : f₀ ∈ L_star := List.mem_filter.mpr ⟨hf₀_tris, decide_eq_true hv_f₀⟩
    have hmem : f₀ \ {v} ∈ lkEdges := List.mem_map.mpr ⟨f₀, hf₀_L, rfl⟩
    rw [hEmpty] at hmem
    exact List.not_mem_nil hmem
  have hNodup_Lstar : L_star.Nodup := hNodup_tris.filter _
  have hlkEdges_nodup : lkEdges.Nodup := by
    rw [hlkEdges_eq]
    refine List.Nodup.map_on ?_ hNodup_Lstar
    intro f₁ hf₁ f₂ hf₂ hEq
    have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
    calc f₁ = insert v (f₁.erase v) := (Finset.insert_erase hv₁).symm
      _ = insert v (f₂.erase v) := by rw [hEq]
      _ = f₂ := Finset.insert_erase hv₂
  have hlkEdges_props : ∀ s ∈ lkEdges,
      s.card = 2 ∧ v ∉ s ∧ ∃ f ∈ tris, v ∈ f ∧ s = f \ {v} := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨f, hf_L, rfl⟩
    obtain ⟨hf_tris, hv_dec⟩ := List.mem_filter.mp hf_L
    have hv_f : v ∈ f := of_decide_eq_true hv_dec
    have hcard : (f \ {v}).card = 2 := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_f, hCard3 f hf_tris]
    exact ⟨hcard, fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self v),
      f, hf_tris, hv_f, rfl⟩
  let S_lk : Set (Fin N → ℝ) := {z : Fin N → ℝ | ∃ s ∈ lkEdges, z ∈ zhSimplexCarrier N s}
  have hSlk_star : ∀ z ∈ S_lk, z ∈ starSet ∧ z v = 0 := by
    rintro z ⟨s, hs, hz_s⟩
    obtain ⟨_, hv_not_s, f, hf_tris, hv_f, rfl⟩ := hlkEdges_props s hs
    exact ⟨⟨f, hf_tris, hv_f, hSimp_mono Finset.sdiff_subset hz_s⟩, hz_s.2.2 v hv_not_s⟩
  have hMaps_Slk : Set.MapsTo Ψ S_lk coneSet :=
    fun z hz => hMaps_star (hSlk_star z hz).1
  have hAff_combo : ∀ f ∈ tris, v ∈ f → ∀ z₁ ∈ zhSimplexCarrier N f, ∀ z₂ ∈ zhSimplexCarrier N f,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Ψ ((1 - t) • z₁ + t • z₂) = (1 - t) • Ψ z₁ + t • Ψ z₂ := by
    intro f hf hv_f z₁ hz₁ z₂ hz₂ t ht
    obtain ⟨A, hA⟩ := hAff_star f hf hv_f
    have hcomb_mem : (1 - t) • z₁ + t • z₂ ∈ zhSimplexCarrier N f :=
      hSimp_conv hz₁ hz₂ (by linarith [ht.2]) ht.1 (by ring)
    rw [hA hcomb_mem, hA hz₁, hA hz₂]
    exact Convex.combo_affine_apply (by ring)
  have hAff_ray : ∀ f ∈ tris, v ∈ f → ∀ z ∈ zhSimplexCarrier N f, ∀ c ∈ Set.Icc (0 : ℝ) 1,
      Ψ ((1 - c) • e v + c • z) = c • Ψ z := by
    intro f hf hv_f z hz c hc
    rw [hAff_combo f hf hv_f (e v) (he_mem_simp f v hv_f) z hz c hc]
    have h0 : Ψ (e v) = (0 : ℝ × ℝ) := hΨ_v
    rw [h0, smul_zero, zero_add]
  have hAff_seg : ∀ s ∈ lkEdges, ∀ u ∈ s, ∀ w ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Ψ ((1 - t) • e u + t • e w) = (1 - t) • Ψ (e u) + t • Ψ (e w) := by
    intro s hs u hu w hw t ht
    obtain ⟨_, _, f, hf_tris, hv_f, rfl⟩ := hlkEdges_props s hs
    exact hAff_combo f hf_tris hv_f (e u) (he_mem_simp f u (Finset.sdiff_subset hu))
      (e w) (he_mem_simp f w (Finset.sdiff_subset hw)) t ht

  
  have hSimp_closed_compact : ∀ s : Finset (Fin N),
      IsClosed (zhSimplexCarrier N s) ∧ IsCompact (zhSimplexCarrier N s) := by
    intro s
    have hCl : IsClosed (zhSimplexCarrier N s) := by
      have hEq : zhSimplexCarrier N s =
          (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          {w : Fin N → ℝ | (∑ i : Fin N, w i) = 1} ∩
          (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hU : {w : Fin N → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hU]; exact isClosed_univ
      · have hZ : {w : Fin N → ℝ | i ∉ s → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZ]; exact isClosed_eq (continuous_apply i) continuous_const
    have hBox : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    refine ⟨hCl, hBox.of_isClosed_subset hCl ?_⟩
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin N, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hListUnion_compact : ∀ (L : List (Finset (Fin N))),
      IsClosed {z : Fin N → ℝ | ∃ s ∈ L, z ∈ zhSimplexCarrier N s} ∧
      IsCompact {z : Fin N → ℝ | ∃ s ∈ L, z ∈ zhSimplexCarrier N s} ∧
      ((∀ s ∈ L, ContinuousOn Ψ (zhSimplexCarrier N s)) →
        ContinuousOn Ψ {z : Fin N → ℝ | ∃ s ∈ L, z ∈ zhSimplexCarrier N s}) := by
    intro L
    induction L with
    | nil =>
      have hE : {z : Fin N → ℝ | ∃ s ∈ ([] : List (Finset (Fin N))), z ∈ zhSimplexCarrier N s} = ∅ := by
        ext z; simp
      rw [hE]
      exact ⟨isClosed_empty, isCompact_empty, fun _ => continuousOn_empty Ψ⟩
    | cons s rest ih =>
      have hU : {z : Fin N → ℝ | ∃ s' ∈ s :: rest, z ∈ zhSimplexCarrier N s'} =
          zhSimplexCarrier N s ∪ {z : Fin N → ℝ | ∃ s' ∈ rest, z ∈ zhSimplexCarrier N s'} := by
        ext z; simp [List.mem_cons, or_and_right, exists_or]
      rw [hU]
      obtain ⟨hCl_s, hComp_s⟩ := hSimp_closed_compact s
      exact ⟨hCl_s.union ih.1, hComp_s.union ih.2.1, fun hC =>
        (hC s List.mem_cons_self).union_of_isClosed
          (ih.2.2 fun s' hs' => hC s' (List.mem_cons_of_mem s hs')) hCl_s ih.1⟩
  have hStar_eq_L : starSet = {z : Fin N → ℝ | ∃ f ∈ L_star, z ∈ zhSimplexCarrier N f} := by
    ext z
    simp only [starSet, L_star, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
    tauto
  have hCont_Ψ_star : ContinuousOn Ψ starSet := by
    rw [hStar_eq_L]
    refine (hListUnion_compact L_star).2.2 ?_
    intro f hf_L
    obtain ⟨hf_tris, hv_dec⟩ := List.mem_filter.mp hf_L
    obtain ⟨A, hA⟩ := hAff_star f hf_tris (of_decide_eq_true hv_dec)
    exact A.continuous_of_finiteDimensional.continuousOn.congr (fun z hz => hA hz)
  have hCont_Ψ_Slk : ContinuousOn Ψ S_lk :=
    hCont_Ψ_star.mono (fun z hz => (hSlk_star z hz).1)
  have hComp_Slk : IsCompact S_lk := (hListUnion_compact lkEdges).2.1

  let mu : ℝ × ℝ → ℝ := fun p => max (|p.1|) (|p.2|)
  let piSq : ℝ × ℝ → ℝ × ℝ := fun p => (mu p)⁻¹ • p
  let C_arc : Set (ℝ × ℝ) := {q : ℝ × ℝ | q ∈ coneSet ∧ mu q = 1}
  have hCont_mu : Continuous mu := (continuous_fst.abs).max (continuous_snd.abs)
  have hmu_nonneg : ∀ p : ℝ × ℝ, 0 ≤ mu p := fun p => le_trans (abs_nonneg p.1) (le_max_left _ _)
  have hmu_pos_iff : ∀ p : ℝ × ℝ, 0 < mu p ↔ p ≠ (0, 0) := by
    intro p
    constructor
    · rintro hpos rfl
      simp [mu] at hpos
    · intro hne
      rcases lt_or_eq_of_le (hmu_nonneg p) with hpos | hzero
      · exact hpos
      · exfalso
        have h1 : |p.1| ≤ 0 := le_trans (le_max_left _ _) (le_of_eq hzero.symm)
        have h2 : |p.2| ≤ 0 := le_trans (le_max_right _ _) (le_of_eq hzero.symm)
        have hp1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        have hp2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
        exact hne (Prod.ext hp1 hp2)
  have hmu_scale : ∀ (p : ℝ × ℝ) {c : ℝ}, 0 < c → mu (c • p) = c * mu p := by
    intro p c hc
    dsimp only [mu]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hc,
      ← mul_max_of_nonneg _ _ (le_of_lt hc)]
  have hpiSq_scale : ∀ (p : ℝ × ℝ) {c : ℝ}, 0 < c → 0 < mu p → piSq (c • p) = piSq p := by
    intro p c hc hp
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hp_ne : mu p ≠ 0 := ne_of_gt hp
    ext <;> dsimp only [piSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      rw [hmu_scale p hc] <;> field_simp [hc_ne, hp_ne]
  have hmu_piSq : ∀ {p : ℝ × ℝ}, 0 < mu p → mu (piSq p) = 1 := by
    intro p hp
    dsimp only [piSq]
    rw [hmu_scale p (inv_pos.mpr hp), inv_mul_cancel₀ (ne_of_gt hp)]
  have hCone_scale : ∀ (p : ℝ × ℝ) {c : ℝ}, 0 < c → (c • p ∈ coneSet ↔ p ∈ coneSet) := by
    intro p c hc
    cases hb : b_quad <;>
      simp [coneSet, hb, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_nonneg_iff_of_pos_left hc]
  have hConeBdry_scale : ∀ (p : ℝ × ℝ) {c : ℝ}, 0 < c → (c • p ∈ coneBdry ↔ p ∈ coneBdry) := by
    intro p c hc
    have hc_ne : c ≠ 0 := ne_of_gt hc
    cases hb : b_quad <;>
      simp [coneBdry, hb, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hc_ne,
        mul_nonneg_iff_of_pos_left hc]

  have hSlk_mu_pos : ∀ z ∈ S_lk, 0 < mu (Ψ z) := by
    intro z hz
    rw [hmu_pos_iff]
    intro hZero
    have hEqΨ : Ψ z = Ψ (e v) := hZero.trans hΨ_v.symm
    have hz_eq : z = e v := hInj_star (hSlk_star z hz).1 hev_star hEqΨ
    have hzv : z v = 0 := (hSlk_star z hz).2
    rw [hz_eq, he_same v] at hzv
    norm_num at hzv
  let θ : (Fin N → ℝ) → ℝ × ℝ := fun z => piSq (Ψ z)
  have hMaps_θ : Set.MapsTo θ S_lk C_arc := by
    intro z hz
    have hm := hSlk_mu_pos z hz
    exact ⟨(hCone_scale (Ψ z) (inv_pos.mpr hm)).mpr (hMaps_Slk hz), hmu_piSq hm⟩
  have hCont_θ : ContinuousOn θ S_lk :=
    ((hCont_mu.comp_continuousOn hCont_Ψ_Slk).inv₀
      (fun z hz => ne_of_gt (hSlk_mu_pos z hz))).smul hCont_Ψ_Slk
  have hInj_ray : ∀ {z₁ z₂ : Fin N → ℝ} {c : ℝ},
      z₁ ∈ S_lk → z₂ ∈ S_lk → 0 < c → c ≤ 1 → Ψ z₂ = c • Ψ z₁ → z₁ = z₂ := by
    intro z₁ z₂ c hz₁ hz₂ hc_pos hc_le hEq
    rcases hz₁ with ⟨s₁, hs₁, hz₁_s⟩
    obtain ⟨_, _, f₁, hf₁_tris, hv_f₁, rfl⟩ := hlkEdges_props s₁ hs₁
    have hz₁_f : z₁ ∈ zhSimplexCarrier N f₁ := hSimp_mono Finset.sdiff_subset hz₁_s
    let w₁ : Fin N → ℝ := (1 - c) • e v + c • z₁
    have hw₁_f : w₁ ∈ zhSimplexCarrier N f₁ :=
      hSimp_conv (he_mem_simp f₁ v hv_f₁) hz₁_f (by linarith) (le_of_lt hc_pos) (by ring)
    have hw₁_star : w₁ ∈ starSet := ⟨f₁, hf₁_tris, hv_f₁, hw₁_f⟩
    have hΨ_w₁ : Ψ w₁ = Ψ z₂ := by
      rw [hAff_ray f₁ hf₁_tris hv_f₁ z₁ hz₁_f c ⟨le_of_lt hc_pos, hc_le⟩, hEq]
    have hw₁_eq : w₁ = z₂ := hInj_star hw₁_star (hSlk_star z₂ hz₂).1 hΨ_w₁
    have hv_eval : w₁ v = z₂ v := congrArg (fun g => g v) hw₁_eq
    have hz₁_v : z₁ v = 0 := hz₁_s.2.2 v (fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self v))
    have hz₂_v : z₂ v = 0 := (hSlk_star z₂ hz₂).2
    change (1 - c) * e v v + c * z₁ v = z₂ v at hv_eval
    rw [he_same v, hz₁_v, hz₂_v] at hv_eval
    have hc1 : c = 1 := by linarith
    subst hc1
    simpa [w₁] using hw₁_eq
  have hInj_θ : Set.InjOn θ S_lk := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hm₁ := hSlk_mu_pos z₁ hz₁
    have hm₂ := hSlk_mu_pos z₂ hz₂
    rcases le_total (mu (Ψ z₂)) (mu (Ψ z₁)) with hle | hle
    · refine hInj_ray hz₁ hz₂ (div_pos hm₂ hm₁) ((div_le_one hm₁).mpr hle) ?_
      calc Ψ z₂ = mu (Ψ z₂) • (θ z₂) := by
            dsimp only [θ, piSq]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm₂), one_smul]
        _ = mu (Ψ z₂) • (θ z₁) := by rw [hEq]
        _ = (mu (Ψ z₂) / mu (Ψ z₁)) • Ψ z₁ := by
            dsimp only [θ, piSq]; rw [smul_smul, div_eq_mul_inv]
    · symm
      refine hInj_ray hz₂ hz₁ (div_pos hm₁ hm₂) ((div_le_one hm₂).mpr hle) ?_
      calc Ψ z₁ = mu (Ψ z₁) • (θ z₁) := by
            dsimp only [θ, piSq]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm₁), one_smul]
        _ = mu (Ψ z₁) • (θ z₂) := by rw [hEq]
        _ = (mu (Ψ z₁) / mu (Ψ z₂)) • Ψ z₂ := by
            dsimp only [θ, piSq]; rw [smul_smul, div_eq_mul_inv]
  have hSurj_θ : ∀ q ∈ C_arc, ∃ z ∈ S_lk, θ z = q := by
    rintro q ⟨hq_cone, hq_mu⟩
    let t : ℝ := r / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have htq_cone : t • q ∈ coneSet := (hCone_scale q ht_pos).mpr hq_cone
    have htq_1 : |(t • q).1| < r := by
      have hle : |q.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hq_mu)
      simp only [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
      dsimp [t]; nlinarith
    have htq_2 : |(t • q).2| < r := by
      have hle : |q.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hq_mu)
      simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
      dsimp [t]; nlinarith
    obtain ⟨w, ⟨f, hf_tris, hv_f, hw_f⟩, hΨ_w⟩ := hCover ⟨htq_cone, htq_1, htq_2⟩
    have hwv_le : w v ≤ 1 := by
      calc w v ≤ ∑ i : Fin N, w i := Finset.single_le_sum (fun i _ => hw_f.1 i) (Finset.mem_univ v)
        _ = 1 := hw_f.2.1
    have hwv_lt : w v < 1 := by
      rcases lt_or_eq_of_le hwv_le with hlt | heq
      · exact hlt
      · exfalso
        have hsum_er : ∑ i ∈ Finset.univ.erase v, w i = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
          rw [hw_f.2.1, heq] at hadd
          linarith
        have hall_er : ∀ i ∈ Finset.univ.erase v, w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw_f.1 i)).mp hsum_er
        have hw_ev : w = e v := by
          ext i
          by_cases hi : i = v
          · subst hi; rw [heq, he_same]
          · rw [hall_er i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), he_ne hi]
        rw [hw_ev, hΨ_v] at hΨ_w
        have hmu_tq : mu (t • q) = 0 := by rw [← hΨ_w]; simp [mu]
        rw [hmu_scale q ht_pos, hq_mu, mul_one] at hmu_tq
        linarith
    let s : ℝ := 1 - w v
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_le : s ≤ 1 := by dsimp [s]; linarith [hw_f.1 v]
    let z : Fin N → ℝ := fun i => if i = v then 0 else s⁻¹ * w i
    have hz_sdiff : z ∈ zhSimplexCarrier N (f \ {v}) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [z]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) (hw_f.1 i)
      · rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ v)]
        have hzv : z v = 0 := by simp [z]
        have hsum_z : ∑ i ∈ Finset.univ.erase v, z i =
            s⁻¹ * ∑ i ∈ Finset.univ.erase v, w i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ v := (Finset.mem_erase.mp hi).1
          simp [z, hne]
        have hsum_w : ∑ i ∈ Finset.univ.erase v, w i = s := by
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
          rw [hw_f.2.1] at hadd
          dsimp [s]; linarith
        rw [hzv, zero_add, hsum_z, hsum_w, inv_mul_cancel₀ (ne_of_gt hs_pos)]
      · intro i hi
        dsimp only [z]
        split_ifs with hiv
        · rfl
        · have hi_not_f : i ∉ f := fun hif =>
            hi (Finset.mem_sdiff.mpr ⟨hif, fun hm => hiv (Finset.mem_singleton.mp hm)⟩)
          rw [hw_f.2.2 i hi_not_f, mul_zero]
    have hz_Slk : z ∈ S_lk := by
      refine ⟨f \ {v}, ?_, hz_sdiff⟩
      exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_tris, decide_eq_true hv_f⟩, rfl⟩
    have hw_comb : (1 - s) • e v + s • z = w := by
      ext i
      change (1 - s) * e v i + s * z i = w i
      by_cases hi : i = v
      · subst hi
        simp only [he_same, z, ↓reduceIte, mul_one, mul_zero, add_zero]
        dsimp [s]; ring
      · simp only [he_ne hi, z, hi, ↓reduceIte, mul_zero, zero_add]
        exact mul_inv_cancel_left₀ (ne_of_gt hs_pos) (w i)
    have hz_f : z ∈ zhSimplexCarrier N f := hSimp_mono Finset.sdiff_subset hz_sdiff
    have hΨ_z : Ψ z = (t / s) • q := by
      have h1 : s • Ψ z = t • q := by
        rw [← hAff_ray f hf_tris hv_f z hz_f s ⟨le_of_lt hs_pos, hs_le⟩, hw_comb, hΨ_w]
      calc Ψ z = s⁻¹ • (s • Ψ z) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs_pos), one_smul]
        _ = s⁻¹ • (t • q) := by rw [h1]
        _ = (t / s) • q := by rw [smul_smul, div_eq_inv_mul]
    refine ⟨z, hz_Slk, ?_⟩
    dsimp only [θ]
    rw [hΨ_z, hpiSq_scale q (div_pos ht_pos hs_pos) (by linarith)]
    dsimp only [piSq]
    rw [hq_mu, inv_one, one_smul]

  have hExists_θinv : ∃ θ_inv : ℝ × ℝ → (Fin N → ℝ),
      ContinuousOn θ_inv C_arc ∧
      Set.MapsTo θ_inv C_arc S_lk ∧
      (∀ z ∈ S_lk, θ_inv (θ z) = z) ∧
      (∀ q ∈ C_arc, θ (θ_inv q) = q) := by
    classical
    have : CompactSpace ↥S_lk := isCompact_iff_compactSpace.mp hComp_Slk
    let e_lk : ↥S_lk ≃ ↥C_arc :=
      Equiv.ofBijective
        (fun z => ⟨θ z.1, hMaps_θ z.2⟩)
        ⟨fun z₁ z₂ h => Subtype.ext (hInj_θ z₁.2 z₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨q, hq⟩ => by
           obtain ⟨z, hz, hzq⟩ := hSurj_θ q hq
           exact ⟨⟨z, hz⟩, Subtype.ext hzq⟩⟩
    have hCont_elk : Continuous ⇑e_lk :=
      (continuousOn_iff_continuous_domRestrict.mp hCont_θ).subtype_mk (fun z => hMaps_θ z.2)
    have hCont_elk_symm : Continuous ⇑e_lk.symm :=
      hCont_elk.continuous_symm_of_equiv_compact_to_t2
    let θ_inv : ℝ × ℝ → (Fin N → ℝ) := fun q =>
      if hq : q ∈ C_arc then (e_lk.symm ⟨q, hq⟩).1 else 0
    refine ⟨θ_inv, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : C_arc.domRestrict θ_inv = fun q : ↥C_arc => (e_lk.symm q).1 := by
        funext ⟨q, hq⟩
        simp [θ_inv, hq]
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_elk_symm
    · intro q hq
      simp only [θ_inv, hq, ↓reduceDIte]
      exact (e_lk.symm ⟨q, hq⟩).2
    · intro z hz
      have hq : θ z ∈ C_arc := hMaps_θ hz
      simp only [θ_inv, hq, ↓reduceDIte]
      exact congrArg Subtype.val (e_lk.symm_apply_apply ⟨z, hz⟩)
    · intro q hq
      simp only [θ_inv, hq, ↓reduceDIte]
      exact Subtype.ext_iff.mp (e_lk.apply_symm_apply ⟨q, hq⟩)
  obtain ⟨θ_inv, hCont_θinv, hMaps_θinv, hLeft_θ, hRight_θ⟩ := hExists_θinv

  
  have he_mem_Slk : ∀ {u : Fin N}, u ∈ lkVerts → e u ∈ S_lk := by
    intro u hu
    obtain ⟨_, s, hs, hu_s⟩ := Finset.mem_filter.mp hu
    exact ⟨s, hs, he_mem_simp s u hu_s⟩
  have hConn : IsSimpleGraphConn lkVerts lkEdges := by
    obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil lkEdges hlkEdges_ne
    have hs₀_pos : 0 < s₀.card := by rw [(hlkEdges_props s₀ hs₀).1]; norm_num
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hs₀_pos
    have hNonempty_verts : lkVerts.Nonempty :=
      ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, s₀, hs₀, hu₀⟩⟩
    have hBoxPre : ∀ a₁ b₁ a₂ b₂ : ℝ,
        IsPreconnected {q : ℝ × ℝ | a₁ ≤ q.1 ∧ q.1 ≤ b₁ ∧ a₂ ≤ q.2 ∧ q.2 ≤ b₂} := by
      intro a₁ b₁ a₂ b₂
      refine Convex.isPreconnected ?_
      rintro x ⟨hx1a, hx1b, hx2a, hx2b⟩ y ⟨hy1a, hy1b, hy2a, hy2b⟩ α β hα hβ hαβ
      have hLo : ∀ {a c d : ℝ}, a ≤ c → a ≤ d → a ≤ α * c + β * d := by
        intro a c d hc hd
        calc a = (α + β) * a := by rw [hαβ, one_mul]
          _ = α * a + β * a := by ring
          _ ≤ α * c + β * d :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
      have hHi : ∀ {b c d : ℝ}, c ≤ b → d ≤ b → α * c + β * d ≤ b := by
        intro b c d hc hd
        calc α * c + β * d ≤ α * b + β * b :=
              add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
      exact ⟨hLo hx1a hy1a, hHi hx1b hy1b, hLo hx2a hy2a, hHi hx2b hy2b⟩
    have hPre_Carc : IsPreconnected C_arc := by
      let E_east : Set (ℝ × ℝ) := {q | 1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}
      let E_northQ : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 1}
      let E_northH : Set (ℝ × ℝ) := {q | -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 1}
      let E_west : Set (ℝ × ℝ) := {q | -1 ≤ q.1 ∧ q.1 ≤ -1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}
      cases hb : b_quad
      · have hEqC : C_arc = (E_east ∪ E_northH) ∪ E_west := by
          ext q
          simp only [C_arc, coneSet, hb, Bool.false_eq_true, ↓reduceIte, mu,
            E_east, E_northH, E_west, Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · rintro ⟨hq2, hmax⟩
            have hq2_abs : |q.2| = q.2 := abs_of_nonneg hq2
            rw [hq2_abs] at hmax
            have h1_le : |q.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
            have h2_le : q.2 ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
            rcases abs_le.mp h1_le with ⟨hq1_lo, hq1_hi⟩
            rcases max_choice (|q.1|) q.2 with hm1 | hm2
            · rw [hm1] at hmax
              rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hmax with hpos | hneg
              · exact Or.inl (Or.inl ⟨by linarith, by linarith, hq2, h2_le⟩)
              · exact Or.inr ⟨by linarith, by linarith, hq2, h2_le⟩
            · rw [hm2] at hmax
              exact Or.inl (Or.inr ⟨hq1_lo, hq1_hi, by linarith, by linarith⟩)
          · rintro ((⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩) | ⟨h1a, h1b, h2a, h2b⟩)
            · have hq1 : q.1 = 1 := le_antisymm h1b h1a
              exact ⟨h2a, by rw [hq1, abs_one, abs_of_nonneg h2a, max_eq_left h2b]⟩
            · have hq2 : q.2 = 1 := le_antisymm h2b h2a
              exact ⟨by linarith, by rw [hq2, abs_one, max_eq_right (abs_le.mpr ⟨h1a, h1b⟩)]⟩
            · have hq1 : q.1 = -1 := le_antisymm h1b h1a
              exact ⟨h2a, by rw [hq1, abs_neg, abs_one, abs_of_nonneg h2a, max_eq_left h2b]⟩
        rw [hEqC]
        have hEN : IsPreconnected (E_east ∪ E_northH) :=
          IsPreconnected.union (1, 1) (by simp [E_east]) (by simp [E_northH])
            (hBoxPre 1 1 0 1) (hBoxPre (-1) 1 1 1)
        exact IsPreconnected.union (-1, 1) (Or.inr (by simp [E_northH])) (by simp [E_west])
          hEN (hBoxPre (-1) (-1) 0 1)
      · have hEqC : C_arc = E_east ∪ E_northQ := by
          ext q
          simp only [C_arc, coneSet, hb, ↓reduceIte, mu, E_east, E_northQ,
            Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · rintro ⟨⟨hq1, hq2⟩, hmax⟩
            rw [abs_of_nonneg hq1, abs_of_nonneg hq2] at hmax
            have h1_le : q.1 ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
            have h2_le : q.2 ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
            rcases max_choice q.1 q.2 with hm1 | hm2
            · rw [hm1] at hmax
              exact Or.inl ⟨by linarith, by linarith, hq2, h2_le⟩
            · rw [hm2] at hmax
              exact Or.inr ⟨hq1, h1_le, by linarith, by linarith⟩
          · rintro (⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩)
            · have hq1 : q.1 = 1 := le_antisymm h1b h1a
              exact ⟨⟨by linarith, h2a⟩, by rw [hq1, abs_one, abs_of_nonneg h2a, max_eq_left h2b]⟩
            · have hq2 : q.2 = 1 := le_antisymm h2b h2a
              exact ⟨⟨h1a, by linarith⟩, by rw [hq2, abs_one, abs_of_nonneg h1a, max_eq_right h1b]⟩
        rw [hEqC]
        exact IsPreconnected.union (1, 1) (by simp [E_east]) (by simp [E_northQ])
          (hBoxPre 1 1 0 1) (hBoxPre 0 1 1 1)
    have hImg_Slk : θ_inv '' C_arc = S_lk := by
      apply Set.Subset.antisymm hMaps_θinv.image_subset
      intro z hz
      exact ⟨θ z, hMaps_θ hz, hLeft_θ z hz⟩
    have hPre_Slk : IsPreconnected S_lk := by
      rw [← hImg_Slk]
      exact hPre_Carc.image θ_inv hCont_θinv
    refine ⟨hNonempty_verts, fun u₁ hu₁ u₂ hu₂ => ?_⟩
    let adj : Fin N → Fin N → Prop := fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
    let C₀ : Set (Fin N) := {x | Relation.ReflTransGen adj u₁ x}
    let O₀ : Set (Fin N → ℝ) := ⋃ (x : Fin N) (_ : x ∈ C₀), {z : Fin N → ℝ | 0 < z x}
    let O₁ : Set (Fin N → ℝ) := ⋃ (x : Fin N) (_ : x ∉ C₀), {z : Fin N → ℝ | 0 < z x}
    have hOpen₀ : IsOpen O₀ :=
      isOpen_biUnion fun x _ => isOpen_lt continuous_const (continuous_apply x)
    have hOpen₁ : IsOpen O₁ :=
      isOpen_biUnion fun x _ => isOpen_lt continuous_const (continuous_apply x)
    have hSub_union : S_lk ⊆ O₀ ∪ O₁ := by
      rintro z ⟨s, hs, hz_s⟩
      have hex_pos : ∃ x : Fin N, 0 < z x := by
        by_contra hAll
        have hzero : ∀ x : Fin N, z x = 0 := fun x =>
          le_antisymm (not_lt.mp fun hx => hAll ⟨x, hx⟩) (hz_s.1 x)
        have hsum : (∑ x : Fin N, z x) = 0 := Finset.sum_eq_zero fun x _ => hzero x
        linarith [hz_s.2.1]
      obtain ⟨x, hx_pos⟩ := hex_pos
      by_cases hx : x ∈ C₀
      · exact Or.inl (Set.mem_biUnion hx hx_pos)
      · exact Or.inr (Set.mem_biUnion hx hx_pos)
    have hDisj_rel : S_lk ∩ (O₀ ∩ O₁) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨s, hs, hz_s⟩ hz₀ hz₁
      simp only [O₀, O₁, Set.mem_iUnion, Set.mem_ofPred_eq] at hz₀ hz₁
      obtain ⟨x₀, hx₀_C, hx₀_pos⟩ := hz₀
      obtain ⟨x₁, hx₁_nC, hx₁_pos⟩ := hz₁
      have hx₀_s : x₀ ∈ s := by
        by_contra hns; linarith [hz_s.2.2 x₀ hns]
      have hx₁_s : x₁ ∈ s := by
        by_contra hns; linarith [hz_s.2.2 x₁ hns]
      exact hx₁_nC (Relation.ReflTransGen.tail hx₀_C ⟨s, hs, hx₀_s, hx₁_s⟩)
    rcases (isPreconnected_iff_subset_of_disjoint.mp hPre_Slk O₀ O₁
        hOpen₀ hOpen₁ hSub_union hDisj_rel) with hSub₀ | hSub₁
    · have hu₂_O₀ : e u₂ ∈ O₀ := hSub₀ (he_mem_Slk hu₂)
      simp only [O₀, Set.mem_iUnion, Set.mem_ofPred_eq] at hu₂_O₀
      obtain ⟨x, hx_C, hx_pos⟩ := hu₂_O₀
      have hxu₂ : x = u₂ := by
        by_contra hne; linarith [he_ne hne]
      exact hxu₂ ▸ hx_C
    · exfalso
      have hu₁_O₁ : e u₁ ∈ O₁ := hSub₁ (he_mem_Slk hu₁)
      simp only [O₁, Set.mem_iUnion, Set.mem_ofPred_eq] at hu₁_O₁
      obtain ⟨x, hx_nC, hx_pos⟩ := hu₁_O₁
      have hxu₁ : x = u₁ := by
        by_contra hne; linarith [he_ne hne]
      exact hx_nC (hxu₁ ▸ Relation.ReflTransGen.refl)

  
  have hEdgePair : ∀ {s : Finset (Fin N)} {u : Fin N},
      s ∈ lkEdges → u ∈ s → ∃ w : Fin N, w ≠ u ∧ w ∈ lkVerts ∧ s = {u, w} := by
    intro s u hs hu
    have hcard_er : (s.erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu, (hlkEdges_props s hs).1]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hw_mem_er : w ∈ s.erase u := by rw [hw_eq]; exact Finset.mem_singleton_self w
    obtain ⟨hw_ne, hw_s⟩ := Finset.mem_erase.mp hw_mem_er
    have hw_lk : w ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs, hw_s⟩
    refine ⟨w, hw_ne, hw_lk, ?_⟩
    calc s = insert u (s.erase u) := (Finset.insert_erase hu).symm
      _ = {u, w} := by rw [hw_eq]
  have hEdgeBary : ∀ {u w : Fin N} {z : Fin N → ℝ},
      w ≠ u → z ∈ zhSimplexCarrier N ({u, w} : Finset (Fin N)) →
      z w ∈ Set.Icc (0 : ℝ) 1 ∧ z = (1 - z w) • e u + (z w) • e w := by
    intro u w z hw_ne hz
    have hzw_lo : 0 ≤ z w := hz.1 w
    have hzw_hi : z w ≤ 1 := by
      calc z w ≤ ∑ i : Fin N, z i := Finset.single_le_sum (fun i _ => hz.1 i) (Finset.mem_univ w)
        _ = 1 := hz.2.1
    have hsum_pair : z u + z w = 1 := by
      have hsub := Finset.sum_subset (Finset.subset_univ ({u, w} : Finset (Fin N)))
        (fun i _ hi => hz.2.2 i hi)
      rw [Finset.sum_pair hw_ne.symm, hz.2.1] at hsub
      exact hsub
    refine ⟨⟨hzw_lo, hzw_hi⟩, ?_⟩
    ext i
    change z i = (1 - z w) * e u i + z w * e w i
    by_cases hiu : i = u
    · subst hiu
      rw [he_same, he_ne hw_ne.symm]
      linarith
    · by_cases hiw : i = w
      · subst hiw
        rw [he_ne hiu, he_same]
        ring
      · have hi_not : i ∉ ({u, w} : Finset (Fin N)) := by
          simp [hiu, hiw]
        rw [hz.2.2 i hi_not, he_ne hiu, he_ne hiw]
        ring

  let P : Fin N → ℝ × ℝ := fun x => Ψ (e x)
  let D : Fin N → ℝ := fun u => (P u).1 ^ 2 + (P u).2 ^ 2
  let N_vec : Fin N → ℝ × ℝ := fun u => (-(P u).2, (P u).1)
  let alpha : Fin N → (ℝ × ℝ) → ℝ := fun u p => (P u).1 * p.1 + (P u).2 * p.2
  let beta : Fin N → (ℝ × ℝ) → ℝ := fun u p => -(P u).2 * p.1 + (P u).1 * p.2
  have hDu_pos : ∀ {u : Fin N}, u ∈ lkVerts → 0 < D u := by
    intro u hu
    have hm : 0 < mu (P u) := hSlk_mu_pos (e u) (he_mem_Slk hu)
    rcases lt_max_iff.mp hm with h1 | h2
    · have hsq : 0 < (P u).1 ^ 2 := by
        have hne : (P u).1 ≠ 0 := abs_pos.mp h1
        positivity
      dsimp [D]; linarith [sq_nonneg (P u).2]
    · have hsq : 0 < (P u).2 ^ 2 := by
        have hne : (P u).2 ≠ 0 := abs_pos.mp h2
        positivity
      dsimp [D]; linarith [sq_nonneg (P u).1]
  have hBasis_decomp : ∀ (u : Fin N) (p : ℝ × ℝ),
      alpha u p • P u + beta u p • N_vec u = D u • p := by
    intro u p
    ext <;> dsimp [alpha, beta, N_vec, D] <;> ring
  have hBasis_eq_smul : ∀ {u : Fin N} {p q : ℝ × ℝ} {c : ℝ},
      u ∈ lkVerts → alpha u p = c * alpha u q → beta u p = c * beta u q → p = c • q := by
    intro u p q c hu ha hb
    have hDu_ne : D u ≠ 0 := ne_of_gt (hDu_pos hu)
    apply smul_right_injective (ℝ × ℝ) hDu_ne
    dsimp only
    rw [← hBasis_decomp u p, ha, hb]
    calc (c * alpha u q) • P u + (c * beta u q) • N_vec u
        = c • (alpha u q • P u + beta u q • N_vec u) := by
          rw [smul_add, smul_smul, smul_smul]
      _ = c • (D u • q) := by rw [hBasis_decomp u q]
      _ = D u • (c • q) := by rw [smul_smul, mul_comm, ← smul_smul]

  
  have hFactA : ∀ {s : Finset (Fin N)} {u w : Fin N},
      s ∈ lkEdges → u ∈ s → w ∈ s → w ≠ u → beta u (P w) ≠ 0 := by
    intro s u w hs hu_s hw_s hw_ne hBeta0
    have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hu_s⟩
    have hw_lk : w ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs, hw_s⟩
    have hDu : 0 < D u := hDu_pos hu_lk
    let lam : ℝ := alpha u (P w) / D u
    have hPw_eq : P w = lam • P u := by
      refine hBasis_eq_smul hu_lk ?_ ?_
      · have ha_u : alpha u (P u) = D u := by dsimp [alpha, D]; ring
        rw [ha_u]
        dsimp [lam]
        exact (div_mul_cancel₀ _ (ne_of_gt hDu)).symm
      · have hb_u : beta u (P u) = 0 := by dsimp [beta]; ring
        rw [hBeta0, hb_u, mul_zero]
    rcases le_or_gt lam 0 with hlam_le | hlam_gt
    · have h1lam : 1 ≤ 1 - lam := by linarith
      have h1lam_pos : 0 < 1 - lam := by linarith
      let t : ℝ := (1 - lam)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr h1lam_pos
      have ht_mul : t * (1 - lam) = 1 := inv_mul_cancel₀ (ne_of_gt h1lam_pos)
      have ht_le : t ≤ 1 := by nlinarith
      let z_t : Fin N → ℝ := (1 - t) • e u + t • e w
      have hzt_Slk : z_t ∈ S_lk :=
        ⟨s, hs, hSimp_conv (he_mem_simp s u hu_s) (he_mem_simp s w hw_s)
          (by linarith) (le_of_lt ht_pos) (by ring)⟩
      have hΨ_zt : Ψ z_t = (0, 0) := by
        dsimp only [z_t]
        rw [hAff_seg s hs u hu_s w hw_s t ⟨le_of_lt ht_pos, ht_le⟩]
        change (1 - t) • P u + t • P w = (0, 0)
        rw [hPw_eq, smul_smul, ← add_smul,
          show 1 - t + t * lam = 1 - t * (1 - lam) by ring, ht_mul, sub_self, zero_smul]
        rfl
      have hm_pos : 0 < mu (Ψ z_t) := hSlk_mu_pos z_t hzt_Slk
      rw [hΨ_zt] at hm_pos
      simp [mu] at hm_pos
    · have hθ_eq : θ (e w) = θ (e u) := by
        dsimp only [θ]
        change piSq (P w) = piSq (P u)
        rw [hPw_eq]
        exact hpiSq_scale (P u) hlam_gt (hSlk_mu_pos (e u) (he_mem_Slk hu_lk))
      have he_eq : e w = e u := by
        calc e w = θ_inv (θ (e w)) := (hLeft_θ (e w) (he_mem_Slk hw_lk)).symm
          _ = θ_inv (θ (e u)) := by rw [hθ_eq]
          _ = e u := hLeft_θ (e u) (he_mem_Slk hu_lk)
      have heval : e w u = e u u := congrArg (fun g => g u) he_eq
      rw [he_ne hw_ne.symm, he_same] at heval
      norm_num at heval

  
  have hFactB : ∀ {u : Fin N} {ε : ℝ} {s₁ s₂ : Finset (Fin N)} {w₁ w₂ : Fin N},
      u ∈ lkVerts → (ε = 1 ∨ ε = -1) →
      s₁ ∈ lkEdges → w₁ ≠ u → s₁ = {u, w₁} →
      s₂ ∈ lkEdges → w₂ ≠ u → s₂ = {u, w₂} →
      0 < ε * beta u (P w₁) → 0 < ε * beta u (P w₂) → s₁ = s₂ := by
    intro u ε s₁ s₂ w₁ w₂ hu_lk hε hs₁ hw₁_ne hs₁_eq hs₂ hw₂_ne hs₂_eq hb₁ hb₂
    have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hDu : 0 < D u := hDu_pos hu_lk
    let b₁ : ℝ := ε * beta u (P w₁)
    let b₂ : ℝ := ε * beta u (P w₂)
    let a₁ : ℝ := alpha u (P w₁) - D u
    let a₂ : ℝ := alpha u (P w₂) - D u
    let denom_eta : ℝ := 4 * (|a₁| + |a₂| + D u + 1)
    have hdenom_pos : 0 < denom_eta := by
      dsimp [denom_eta]; linarith [abs_nonneg a₁, abs_nonneg a₂]
    let eta : ℝ := min b₁ b₂ / denom_eta
    have heta_pos : 0 < eta := div_pos (lt_min hb₁ hb₂) hdenom_pos
    have heta_mul : eta * denom_eta = min b₁ b₂ := div_mul_cancel₀ _ (ne_of_gt hdenom_pos)
    let R_eps : ℝ × ℝ := P u + (ε * eta) • N_vec u
    have halpha_R : alpha u R_eps = D u := by dsimp [R_eps, alpha, N_vec, D]; ring
    have hbeta_R : beta u R_eps = ε * eta * D u := by dsimp [R_eps, beta, N_vec, D]; ring
    have hmu_R_pos : 0 < mu R_eps := by
      rw [hmu_pos_iff]
      intro hR0
      have h0 : alpha u R_eps = 0 := by rw [hR0]; simp [alpha]
      linarith
    have hRayHit : ∀ {s : Finset (Fin N)} {w : Fin N},
        s ∈ lkEdges → w ≠ u → s = {u, w} →
        0 < ε * beta u (P w) →
        eta * (4 * (|alpha u (P w) - D u| + D u + 1)) ≤ ε * beta u (P w) →
        ∃ t : ℝ, 0 < t ∧ ((1 - t) • e u + t • e w) ∈ S_lk ∧
          θ ((1 - t) • e u + t • e w) = piSq R_eps := by
      intro s w hs hw_ne hs_eq hb hbound
      let a : ℝ := alpha u (P w) - D u
      let b : ℝ := ε * beta u (P w)
      have ha_le : eta * a ≤ eta * |a| :=
        mul_le_mul_of_nonneg_left (le_abs_self a) (le_of_lt heta_pos)
      have ha_ge : -eta * |a| ≤ eta * a := by
        have := mul_le_mul_of_nonneg_left (neg_le_abs a) (le_of_lt heta_pos)
        linarith
      have hea_nn : 0 ≤ eta * |a| := mul_nonneg (le_of_lt heta_pos) (abs_nonneg a)
      have hed_pos : 0 < eta * D u := mul_pos heta_pos hDu
      have hden_b : 0 < b - eta * a := by
        change eta * (4 * (|a| + D u + 1)) ≤ b at hbound
        linarith
      have hnum_lt : eta * D u < b - eta * a := by
        change eta * (4 * (|a| + D u + 1)) ≤ b at hbound
        linarith
      let t : ℝ := (eta * D u) / (b - eta * a)
      let c : ℝ := b / (b - eta * a)
      have ht_pos : 0 < t := div_pos hed_pos hden_b
      have ht_lt1 : t < 1 := (div_lt_one hden_b).mpr hnum_lt
      have hc_pos : 0 < c := div_pos hb hden_b
      have hu_s : u ∈ s := by rw [hs_eq]; simp
      have hw_s : w ∈ s := by rw [hs_eq]; simp
      let z : Fin N → ℝ := (1 - t) • e u + t • e w
      have hz_Slk : z ∈ S_lk :=
        ⟨s, hs, hSimp_conv (he_mem_simp s u hu_s) (he_mem_simp s w hw_s)
          (by linarith) (le_of_lt ht_pos) (by ring)⟩
      have hΨ_z : Ψ z = c • R_eps := by
        dsimp only [z]
        rw [hAff_seg s hs u hu_s w hw_s t ⟨le_of_lt ht_pos, le_of_lt ht_lt1⟩]
        change (1 - t) • P u + t • P w = c • R_eps
        refine hBasis_eq_smul hu_lk ?_ ?_
        · have ha_u : alpha u (P u) = D u := by dsimp [alpha, D]; ring
          have ha_w : alpha u (P w) = D u + a := by dsimp [a]; ring
          have hlin : alpha u ((1 - t) • P u + t • P w) = (1 - t) * alpha u (P u) + t * alpha u (P w) := by
            dsimp [alpha]; ring
          rw [hlin, ha_u, ha_w, halpha_R]
          dsimp only [t, c]
          field_simp [ne_of_gt hden_b]
          ring
        · have hb_u : beta u (P u) = 0 := by dsimp [beta]; ring
          have hb_w : beta u (P w) = ε * b := by
            dsimp [b]
            calc beta u (P w) = (ε * ε) * beta u (P w) := by rw [hε_sq, one_mul]
              _ = ε * (ε * beta u (P w)) := by ring
          have hlin : beta u ((1 - t) • P u + t • P w) = (1 - t) * beta u (P u) + t * beta u (P w) := by
            dsimp [beta]; ring
          rw [hlin, hb_u, hb_w, hbeta_R]
          dsimp only [t, c]
          field_simp [ne_of_gt hden_b]
          ring
      refine ⟨t, ht_pos, hz_Slk, ?_⟩
      dsimp only [θ, z] at hΨ_z ⊢
      rw [hΨ_z, hpiSq_scale R_eps hc_pos hmu_R_pos]
    have hb₁_bound : eta * (4 * (|a₁| + D u + 1)) ≤ b₁ := by
      calc eta * (4 * (|a₁| + D u + 1))
          ≤ eta * denom_eta := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt heta_pos)
            dsimp [denom_eta]; linarith [abs_nonneg a₂]
        _ = min b₁ b₂ := heta_mul
        _ ≤ b₁ := min_le_left _ _
    have hb₂_bound : eta * (4 * (|a₂| + D u + 1)) ≤ b₂ := by
      calc eta * (4 * (|a₂| + D u + 1))
          ≤ eta * denom_eta := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt heta_pos)
            dsimp [denom_eta]; linarith [abs_nonneg a₁]
        _ = min b₁ b₂ := heta_mul
        _ ≤ b₂ := min_le_right _ _
    obtain ⟨t₁, ht₁_pos, hz₁_Slk, hθ₁⟩ := hRayHit hs₁ hw₁_ne hs₁_eq hb₁ hb₁_bound
    obtain ⟨t₂, ht₂_pos, hz₂_Slk, hθ₂⟩ := hRayHit hs₂ hw₂_ne hs₂_eq hb₂ hb₂_bound
    have hz_eq : ((1 - t₁) • e u + t₁ • e w₁) = ((1 - t₂) • e u + t₂ • e w₂) := by
      calc ((1 - t₁) • e u + t₁ • e w₁)
          = θ_inv (θ ((1 - t₁) • e u + t₁ • e w₁)) := (hLeft_θ _ hz₁_Slk).symm
        _ = θ_inv (θ ((1 - t₂) • e u + t₂ • e w₂)) := by rw [hθ₁, hθ₂]
        _ = ((1 - t₂) • e u + t₂ • e w₂) := hLeft_θ _ hz₂_Slk
    have heval : ((1 - t₁) • e u + t₁ • e w₁) w₁ = ((1 - t₂) • e u + t₂ • e w₂) w₁ :=
      congrArg (fun g => g w₁) hz_eq
    change (1 - t₁) * e u w₁ + t₁ * e w₁ w₁ = (1 - t₂) * e u w₁ + t₂ * e w₂ w₁ at heval
    rw [he_ne hw₁_ne, he_same] at heval
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      rw [he_ne hne] at heval
      linarith
    rw [hs₁_eq, hs₂_eq, hw_eq]

  
  have hFactC : ∀ {u : Fin N}, u ∈ lkVerts → P u ∉ coneBdry →
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro u hu_lk hNotBdry
    have hPu_cone : P u ∈ coneSet := hMaps_Slk (he_mem_Slk hu_lk)
    have hDu : 0 < D u := hDu_pos hu_lk
    have hDelta_ex : ∃ δ_u : ℝ, 0 < δ_u ∧ ∀ s : ℝ, |s| ≤ δ_u →
        P u + s • N_vec u ∈ coneSet := by
      cases hb : b_quad
      · simp only [coneSet, coneBdry, hb, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
          at hPu_cone hNotBdry ⊢
        have hPu2_pos : 0 < (P u).2 := lt_of_le_of_ne hPu_cone (Ne.symm hNotBdry)
        let denom : ℝ := 2 * (|(N_vec u).2| + 1)
        have hden_pos : 0 < denom := by dsimp [denom]; linarith [abs_nonneg (N_vec u).2]
        let δ_u : ℝ := (P u).2 / denom
        refine ⟨δ_u, div_pos hPu2_pos hden_pos, fun s hs => ?_⟩
        have hmul : δ_u * denom = (P u).2 := div_mul_cancel₀ _ (ne_of_gt hden_pos)
        have hprod : |s * (N_vec u).2| ≤ (P u).2 / 2 := by
          rw [abs_mul]
          calc |s| * |(N_vec u).2|
              ≤ δ_u * |(N_vec u).2| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
            _ ≤ δ_u * (|(N_vec u).2| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (div_pos hPu2_pos hden_pos))
            _ = (P u).2 / 2 := by dsimp [denom] at hmul; linarith
        change 0 ≤ (P u).2 + s * (N_vec u).2
        linarith [(abs_le.mp hprod).1]
      · simp only [coneSet, coneBdry, hb, ↓reduceIte, Set.mem_ofPred_eq]
          at hPu_cone hNotBdry ⊢
        have hPu1_ne : (P u).1 ≠ 0 := fun h1 => hNotBdry (Or.inl ⟨h1, hPu_cone.2⟩)
        have hPu2_ne : (P u).2 ≠ 0 := fun h2 => hNotBdry (Or.inr ⟨h2, hPu_cone.1⟩)
        have hPu1_pos : 0 < (P u).1 := lt_of_le_of_ne hPu_cone.1 hPu1_ne.symm
        have hPu2_pos : 0 < (P u).2 := lt_of_le_of_ne hPu_cone.2 hPu2_ne.symm
        let denom : ℝ := 2 * (|(N_vec u).1| + |(N_vec u).2| + 1)
        have hden_pos : 0 < denom := by
          dsimp [denom]; linarith [abs_nonneg (N_vec u).1, abs_nonneg (N_vec u).2]
        let mP : ℝ := min (P u).1 (P u).2
        have hmP_pos : 0 < mP := lt_min hPu1_pos hPu2_pos
        let δ_u : ℝ := mP / denom
        have hδ_pos : 0 < δ_u := div_pos hmP_pos hden_pos
        have hmul : δ_u * denom = mP := div_mul_cancel₀ _ (ne_of_gt hden_pos)
        refine ⟨δ_u, hδ_pos, fun s hs => ?_⟩
        have hprod1 : |s * (N_vec u).1| ≤ (P u).1 / 2 := by
          rw [abs_mul]
          calc |s| * |(N_vec u).1|
              ≤ δ_u * |(N_vec u).1| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
            _ ≤ δ_u * (|(N_vec u).1| + |(N_vec u).2| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (N_vec u).2]) (le_of_lt hδ_pos)
            _ = mP / 2 := by dsimp [denom] at hmul; linarith
            _ ≤ (P u).1 / 2 := by linarith [min_le_left (P u).1 (P u).2]
        have hprod2 : |s * (N_vec u).2| ≤ (P u).2 / 2 := by
          rw [abs_mul]
          calc |s| * |(N_vec u).2|
              ≤ δ_u * |(N_vec u).2| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
            _ ≤ δ_u * (|(N_vec u).1| + |(N_vec u).2| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (N_vec u).1]) (le_of_lt hδ_pos)
            _ = mP / 2 := by dsimp [denom] at hmul; linarith
            _ ≤ (P u).2 / 2 := by linarith [min_le_right (P u).1 (P u).2]
        change 0 ≤ (P u).1 + s * (N_vec u).1 ∧ 0 ≤ (P u).2 + s * (N_vec u).2
        exact ⟨by linarith [(abs_le.mp hprod1).1], by linarith [(abs_le.mp hprod2).1]⟩
    obtain ⟨δ_u, hδ_pos, hδ_cone⟩ := hDelta_ex
    have hHalfExist : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        ∃ (s_ε : Finset (Fin N)) (w_ε : Fin N),
          s_ε ∈ lkEdges ∧ w_ε ≠ u ∧ s_ε = {u, w_ε} ∧ 0 < ε * beta u (P w_ε) := by
      intro ε hε
      have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      let clamp : ℝ → ℝ := fun t => max (-δ_u) (min δ_u t)
      have hCont_clamp : Continuous clamp :=
        continuous_const.max (continuous_const.min continuous_id)
      have hclamp_abs : ∀ t : ℝ, |clamp t| ≤ δ_u := fun t =>
        abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hclamp_zero : clamp 0 = 0 := by
        dsimp [clamp]
        rw [min_eq_right (le_of_lt hδ_pos), max_eq_right (by linarith)]
      let Q : ℝ → ℝ × ℝ := fun t => P u + (ε * clamp t) • N_vec u
      have hCont_Q : Continuous Q :=
        continuous_const.add ((continuous_const.mul hCont_clamp).smul continuous_const)
      have hQ_cone : ∀ t : ℝ, Q t ∈ coneSet := by
        intro t
        apply hδ_cone
        rw [abs_mul, hε_abs, one_mul]
        exact hclamp_abs t
      have hmu_Q_pos : ∀ t : ℝ, 0 < mu (Q t) := by
        intro t
        rw [hmu_pos_iff]
        intro hQ0
        have ha : alpha u (Q t) = D u := by dsimp [Q, alpha, N_vec, D]; ring
        rw [hQ0] at ha
        simp [alpha] at ha
        linarith
      let γ : ℝ → ℝ × ℝ := fun t => piSq (Q t)
      have hCont_γ : Continuous γ :=
        ((hCont_mu.comp hCont_Q).inv₀ (fun t => ne_of_gt (hmu_Q_pos t))).smul hCont_Q
      have hγ_mem : ∀ t : ℝ, γ t ∈ C_arc :=
        fun t => ⟨(hCone_scale (Q t) (inv_pos.mpr (hmu_Q_pos t))).mpr (hQ_cone t),
          hmu_piSq (hmu_Q_pos t)⟩
      let φ : ℝ → ℝ := fun t => θ_inv (γ t) u
      have hCont_φ : Continuous φ :=
        (continuous_apply u).comp (hCont_θinv.comp_continuous hCont_γ hγ_mem)
      have hφ0 : 0 < φ 0 := by
        have hQ0 : Q 0 = P u := by dsimp [Q]; rw [hclamp_zero, mul_zero, zero_smul, add_zero]
        have hγ0 : γ 0 = θ (e u) := by dsimp [γ, θ, P]; rw [hQ0]
        change 0 < θ_inv (γ 0) u
        rw [hγ0, hLeft_θ (e u) (he_mem_Slk hu_lk), he_same]
        norm_num
      obtain ⟨r₀, hr₀_pos, hBall⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const hCont_φ) 0 hφ0
      let η₀ : ℝ := min δ_u (r₀ / 2)
      have hη₀_pos : 0 < η₀ := lt_min hδ_pos (by linarith)
      have hη₀_le_δ : η₀ ≤ δ_u := min_le_left _ _
      have hη₀_le_r : η₀ ≤ r₀ / 2 := min_le_right _ _
      have hclamp_η₀ : clamp η₀ = η₀ := by
        dsimp [clamp]
        rw [min_eq_right hη₀_le_δ, max_eq_right (by linarith)]
      have hη₀_ball : η₀ ∈ Metric.ball (0 : ℝ) r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη₀_pos]
        linarith
      have hφ_η₀ : 0 < φ η₀ := hBall hη₀_ball
      let z : Fin N → ℝ := θ_inv (γ η₀)
      have hz_Slk : z ∈ S_lk := hMaps_θinv (hγ_mem η₀)
      have hzu_pos : 0 < z u := hφ_η₀
      obtain ⟨s_ε, hs_ε, hz_s⟩ := hz_Slk
      have hu_s : u ∈ s_ε := by
        by_contra hnu; linarith [hz_s.2.2 u hnu]
      obtain ⟨w_ε, hw_ne, _, hs_eq⟩ := hEdgePair hs_ε hu_s
      have hw_s : w_ε ∈ s_ε := by rw [hs_eq]; simp
      have hz_pair : z ∈ zhSimplexCarrier N ({u, w_ε} : Finset (Fin N)) := by rwa [← hs_eq]
      obtain ⟨hlam_Icc, hz_comb⟩ := hEdgeBary hw_ne hz_pair
      let lam : ℝ := z w_ε
      have hΨ_z_aff : Ψ z = (1 - lam) • P u + lam • P w_ε := by
        conv_lhs => rw [hz_comb]
        exact hAff_seg s_ε hs_ε u hu_s w_ε hw_s lam hlam_Icc
      have hθ_z : θ z = γ η₀ := hRight_θ (γ η₀) (hγ_mem η₀)
      let c₀ : ℝ := mu (Ψ z) / mu (Q η₀)
      have hc₀_pos : 0 < c₀ := div_pos (hSlk_mu_pos z ⟨s_ε, hs_ε, hz_s⟩) (hmu_Q_pos η₀)
      have hΨ_z_ray : Ψ z = c₀ • Q η₀ := by
        have hm_z := hSlk_mu_pos z ⟨s_ε, hs_ε, hz_s⟩
        calc Ψ z = mu (Ψ z) • (θ z) := by
              dsimp [θ, piSq]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm_z), one_smul]
          _ = mu (Ψ z) • (γ η₀) := by rw [hθ_z]
          _ = c₀ • Q η₀ := by
              dsimp [γ, piSq, c₀]; rw [smul_smul, div_eq_mul_inv]
      have hEq_Ψ : (1 - lam) • P u + lam • P w_ε = c₀ • (P u + (ε * η₀) • N_vec u) := by
        rw [← hΨ_z_aff, hΨ_z_ray]
        dsimp [Q]
        rw [hclamp_η₀]
      have hBeta_eq : beta u ((1 - lam) • P u + lam • P w_ε) =
          beta u (c₀ • (P u + (ε * η₀) • N_vec u)) := congrArg (beta u) hEq_Ψ
      have hBeta_lhs : beta u ((1 - lam) • P u + lam • P w_ε) = lam * beta u (P w_ε) := by
        dsimp [beta]; ring
      have hBeta_rhs : beta u (c₀ • (P u + (ε * η₀) • N_vec u)) = c₀ * ε * η₀ * D u := by
        dsimp [beta, N_vec, D]; ring
      rw [hBeta_lhs, hBeta_rhs] at hBeta_eq
      have hProd_pos : 0 < lam * (ε * beta u (P w_ε)) := by
        have hEq_mul : lam * (ε * beta u (P w_ε)) = c₀ * η₀ * D u := by
          calc lam * (ε * beta u (P w_ε))
              = ε * (lam * beta u (P w_ε)) := by ring
            _ = ε * (c₀ * ε * η₀ * D u) := by rw [hBeta_eq]
            _ = (ε * ε) * (c₀ * η₀ * D u) := by ring
            _ = c₀ * η₀ * D u := by rw [hε_sq, one_mul]
        rw [hEq_mul]
        exact mul_pos (mul_pos hc₀_pos hη₀_pos) hDu
      have hSign_pos : 0 < ε * beta u (P w_ε) := by
        by_contra hle
        have : lam * (ε * beta u (P w_ε)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlam_Icc.1 (not_lt.mp hle)
        linarith
      exact ⟨s_ε, w_ε, hs_ε, hw_ne, hs_eq, hSign_pos⟩
    obtain ⟨s_pos, w_pos, hs_pos_mem, hw_pos_ne, hs_pos_eq, hb_pos⟩ :=
      hHalfExist 1 (Or.inl rfl)
    obtain ⟨s_neg, w_neg, hs_neg_mem, hw_neg_ne, hs_neg_eq, hb_neg⟩ :=
      hHalfExist (-1) (Or.inr rfl)
    have hs_ne : s_pos ≠ s_neg := by
      intro hEq_s
      have hw_in : w_pos ∈ ({u, w_neg} : Finset (Fin N)) := by
        rw [← hs_neg_eq, ← hEq_s, hs_pos_eq]; simp
      rcases Finset.mem_insert.mp hw_in with rfl | hw_sng
      · exact hw_pos_ne rfl
      · have hw_eq : w_pos = w_neg := Finset.mem_singleton.mp hw_sng
        rw [hw_eq] at hb_pos
        linarith
    let M_u := lkEdges.filter (fun s => decide (u ∈ s))
    have hNodup_Mu : M_u.Nodup := hlkEdges_nodup.filter _
    have hToFinset_Mu : M_u.toFinset = {s_pos, s_neg} := by
      ext s
      simp only [M_u, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs_lk, hu_s⟩
        obtain ⟨w, hw_ne, _, hs_eq⟩ := hEdgePair hs_lk hu_s
        have hw_s : w ∈ s := by rw [hs_eq]; simp
        have hne0 : beta u (P w) ≠ 0 := hFactA hs_lk hu_s hw_s hw_ne
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · right
          exact hFactB hu_lk (Or.inr rfl) hs_lk hw_ne hs_eq
            hs_neg_mem hw_neg_ne hs_neg_eq (by linarith) hb_neg
        · left
          exact hFactB hu_lk (Or.inl rfl) hs_lk hw_ne hs_eq
            hs_pos_mem hw_pos_ne hs_pos_eq (by linarith) hb_pos
      · rintro (rfl | rfl)
        · exact ⟨hs_pos_mem, by rw [hs_pos_eq]; simp⟩
        · exact ⟨hs_neg_mem, by rw [hs_neg_eq]; simp⟩
    calc M_u.length = M_u.toFinset.card := (List.toFinset_card_of_nodup hNodup_Mu).symm
      _ = ({s_pos, s_neg} : Finset (Finset (Fin N))).card := by rw [hToFinset_Mu]
      _ = 2 := Finset.card_pair hs_ne

  
  have hFactD : ∀ {u : Fin N}, u ∈ lkVerts → P u ∈ coneBdry →
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
    intro u hu_lk hInBdry
    have hOneSide : ∃ ε₀ : ℝ, (ε₀ = 1 ∨ ε₀ = -1) ∧
        ∀ p ∈ coneSet, 0 ≤ ε₀ * beta u p := by
      cases hb : b_quad
      · simp only [coneSet, coneBdry, hb, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
          at hInBdry ⊢
        rcases le_or_gt 0 (P u).1 with h1_ge | h1_lt
        · refine ⟨1, Or.inl rfl, fun p hp => ?_⟩
          dsimp [beta]
          rw [hInBdry]
          nlinarith
        · refine ⟨-1, Or.inr rfl, fun p hp => ?_⟩
          dsimp [beta]
          rw [hInBdry]
          nlinarith
      · simp only [coneSet, coneBdry, hb, ↓reduceIte, Set.mem_ofPred_eq]
          at hInBdry ⊢
        rcases hInBdry with ⟨h1_eq, h2_ge⟩ | ⟨h2_eq, h1_ge⟩
        · refine ⟨-1, Or.inr rfl, fun p ⟨hp1, _⟩ => ?_⟩
          dsimp [beta]
          rw [h1_eq]
          nlinarith
        · refine ⟨1, Or.inl rfl, fun p ⟨_, hp2⟩ => ?_⟩
          dsimp [beta]
          rw [h2_eq]
          nlinarith
    obtain ⟨ε₀, hε₀, hSign_cone⟩ := hOneSide
    have hε₀_ne : ε₀ ≠ 0 := by rcases hε₀ with rfl | rfl <;> norm_num
    obtain ⟨_, s₀, hs₀_lk, hu_s₀⟩ := Finset.mem_filter.mp hu_lk
    obtain ⟨w₀, hw₀_ne, hw₀_lk, hs₀_eq⟩ := hEdgePair hs₀_lk hu_s₀
    have hw₀_s₀ : w₀ ∈ s₀ := by rw [hs₀_eq]; simp
    have hb₀_pos : 0 < ε₀ * beta u (P w₀) := by
      have hge : 0 ≤ ε₀ * beta u (P w₀) := hSign_cone (P w₀) (hMaps_Slk (he_mem_Slk hw₀_lk))
      have hne : ε₀ * beta u (P w₀) ≠ 0 :=
        mul_ne_zero hε₀_ne (hFactA hs₀_lk hu_s₀ hw₀_s₀ hw₀_ne)
      exact lt_of_le_of_ne hge hne.symm
    let M_u := lkEdges.filter (fun s => decide (u ∈ s))
    have hNodup_Mu : M_u.Nodup := hlkEdges_nodup.filter _
    have hToFinset_Mu : M_u.toFinset = {s₀} := by
      ext s
      simp only [M_u, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hs_lk, hu_s⟩
        obtain ⟨w, hw_ne, hw_lk, hs_eq⟩ := hEdgePair hs_lk hu_s
        have hw_s : w ∈ s := by rw [hs_eq]; simp
        have hge : 0 ≤ ε₀ * beta u (P w) := hSign_cone (P w) (hMaps_Slk (he_mem_Slk hw_lk))
        have hne : ε₀ * beta u (P w) ≠ 0 :=
          mul_ne_zero hε₀_ne (hFactA hs_lk hu_s hw_s hw_ne)
        exact hFactB hu_lk hε₀ hs_lk hw_ne hs_eq hs₀_lk hw₀_ne hs₀_eq
          (lt_of_le_of_ne hge hne.symm) hb₀_pos
      · rintro rfl
        exact ⟨hs₀_lk, hu_s₀⟩
    calc M_u.length = M_u.toFinset.card := (List.toFinset_card_of_nodup hNodup_Mu).symm
      _ = ({s₀} : Finset (Finset (Fin N))).card := by rw [hToFinset_Mu]
      _ = 1 := Finset.card_singleton s₀

  have hDeg12 : ∀ u ∈ lkVerts,
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro u hu
    by_cases hb : P u ∈ coneBdry
    · exact Or.inl (hFactD hu hb)
    · exact Or.inr (hFactC hu hb)
  have hDegIff : ∀ u ∈ lkVerts,
      ((lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ↔ P u ∈ coneBdry) := by
    intro u hu
    constructor
    · intro h1
      by_contra hnb
      have h2 := hFactC hu hnb
      omega
    · exact hFactD hu

  
  let q_lo : ℝ × ℝ := (1, 0)
  let q_hi : ℝ × ℝ := if b_quad then (0, 1) else (-1, 0)
  have hq_ne : q_lo ≠ q_hi := by
    dsimp [q_lo, q_hi]
    cases b_quad <;> intro h <;> have h1 := congrArg Prod.fst h <;> norm_num at h1
  have hCarc_inter_bdry : ∀ q : ℝ × ℝ,
      (q ∈ C_arc ∧ q ∈ coneBdry) ↔ (q = q_lo ∨ q = q_hi) := by
    intro q
    cases hb : b_quad
    · simp only [C_arc, coneSet, coneBdry, q_lo, q_hi, hb, Bool.false_eq_true, ↓reduceIte,
        mu, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, hmax⟩, hq2⟩
        rw [hq2, abs_zero, max_eq_left (abs_nonneg q.1)] at hmax
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hmax with h1 | h1
        · exact Or.inl (Prod.ext h1 hq2)
        · exact Or.inr (Prod.ext h1 hq2)
      · rintro (rfl | rfl) <;> norm_num
    · simp only [C_arc, coneSet, coneBdry, q_lo, q_hi, hb, ↓reduceIte,
        mu, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨hq1, hq2⟩, hmax⟩, (⟨h1z, _⟩ | ⟨h2z, _⟩)⟩
        · right
          rw [h1z, abs_zero, abs_of_nonneg hq2, max_eq_right hq2] at hmax
          exact Prod.ext h1z hmax
        · left
          rw [h2z, abs_zero, abs_of_nonneg hq1, max_eq_left hq1] at hmax
          exact Prod.ext hmax h2z
      · rintro (rfl | rfl) <;> norm_num
  have hCone_snd_nonneg : ∀ {p : ℝ × ℝ}, p ∈ coneSet → 0 ≤ p.2 := by
    intro p hp
    dsimp only [coneSet] at hp
    cases b_quad
    · exact hp
    · exact hp.2
  have hPureVert : ∀ {q : ℝ × ℝ}, q ∈ C_arc →
      (q.2 = 0 ∨ (b_quad = true ∧ q.1 = 0)) →
      ∃ u ∈ lkVerts, θ_inv q = e u := by
    intro q hq_arc hq_axis
    let z : Fin N → ℝ := θ_inv q
    have hz_Slk : z ∈ S_lk := hMaps_θinv hq_arc
    obtain ⟨s, hs_lk, hz_s⟩ := hz_Slk
    have hs_pos : 0 < s.card := by rw [(hlkEdges_props s hs_lk).1]; norm_num
    obtain ⟨u₁, hu₁_s⟩ := Finset.card_pos.mp hs_pos
    have hu₁_lk : u₁ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, s, hs_lk, hu₁_s⟩
    obtain ⟨u₂, hu₂_ne, hu₂_lk, hs_eq⟩ := hEdgePair hs_lk hu₁_s
    have hu₂_s : u₂ ∈ s := by rw [hs_eq]; simp
    have hz_pair : z ∈ zhSimplexCarrier N ({u₁, u₂} : Finset (Fin N)) := by rwa [← hs_eq]
    obtain ⟨hlam_Icc, hz_comb⟩ := hEdgeBary hu₂_ne hz_pair
    let lam : ℝ := z u₂
    rcases eq_or_lt_of_le hlam_Icc.1 with hlam0 | hlam_pos
    · refine ⟨u₁, hu₁_lk, ?_⟩
      change z = e u₁
      rw [hz_comb, ← hlam0]
      simp
    · rcases eq_or_lt_of_le hlam_Icc.2 with hlam1 | hlam_lt1
      · refine ⟨u₂, hu₂_lk, ?_⟩
        change z = e u₂
        rw [hz_comb, hlam1]
        simp
      · exfalso
        have h1lam_pos : 0 < 1 - lam := by linarith
        have hΨ_z_aff : Ψ z = (1 - lam) • P u₁ + lam • P u₂ := by
          conv_lhs => rw [hz_comb]
          exact hAff_seg s hs_lk u₁ hu₁_s u₂ hu₂_s lam hlam_Icc
        have hm_z : 0 < mu (Ψ z) := hSlk_mu_pos z ⟨s, hs_lk, hz_s⟩
        have hΨ_z_q : Ψ z = mu (Ψ z) • q := by
          have hθ_z : θ z = q := hRight_θ q hq_arc
          calc Ψ z = mu (Ψ z) • (θ z) := by
                dsimp [θ, piSq]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm_z), one_smul]
            _ = mu (Ψ z) • q := by rw [hθ_z]
        have hEq_P : (1 - lam) • P u₁ + lam • P u₂ = mu (Ψ z) • q :=
          hΨ_z_aff.symm.trans hΨ_z_q
        have hPu1_cone : P u₁ ∈ coneSet := hMaps_Slk (he_mem_Slk hu₁_lk)
        have hPu2_cone : P u₂ ∈ coneSet := hMaps_Slk (he_mem_Slk hu₂_lk)
        have hBeta_zero : beta u₁ (P u₂) = 0 := by
          rcases hq_axis with hq2_zero | ⟨hb_true, hq1_zero⟩
          · have h2_eq : (1 - lam) * (P u₁).2 + lam * (P u₂).2 = 0 := by
              have hc := congrArg Prod.snd hEq_P
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq2_zero, mul_zero] at hc
              exact hc
            have hP1_2 : 0 ≤ (P u₁).2 := hCone_snd_nonneg hPu1_cone
            have hP2_2 : 0 ≤ (P u₂).2 := hCone_snd_nonneg hPu2_cone
            have h1_z : (P u₁).2 = 0 := by nlinarith
            have h2_z : (P u₂).2 = 0 := by nlinarith
            dsimp [beta]; rw [h1_z, h2_z]; ring
          · have h1_eq : (1 - lam) * (P u₁).1 + lam * (P u₂).1 = 0 := by
              have hc := congrArg Prod.fst hEq_P
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hq1_zero, mul_zero] at hc
              exact hc
            dsimp only [coneSet] at hPu1_cone hPu2_cone
            rw [hb_true] at hPu1_cone hPu2_cone
            simp only [↓reduceIte, Set.mem_ofPred_eq] at hPu1_cone hPu2_cone
            have h1_z : (P u₁).1 = 0 := by nlinarith [hPu1_cone.1, hPu2_cone.1]
            have h2_z : (P u₂).1 = 0 := by nlinarith [hPu1_cone.1, hPu2_cone.1]
            dsimp [beta]; rw [h1_z, h2_z]; ring
        exact hFactA hs_lk hu₁_s hu₂_s hu₂_ne hBeta_zero
  have hq_lo_mem : q_lo ∈ C_arc ∧ q_lo ∈ coneBdry := (hCarc_inter_bdry q_lo).mpr (Or.inl rfl)
  have hq_hi_mem : q_hi ∈ C_arc ∧ q_hi ∈ coneBdry := (hCarc_inter_bdry q_hi).mpr (Or.inr rfl)
  obtain ⟨u_lo, hu_lo_lk, hθ_lo⟩ := hPureVert hq_lo_mem.1 (Or.inl rfl)
  have hq_hi_axis : q_hi.2 = 0 ∨ (b_quad = true ∧ q_hi.1 = 0) := by
    dsimp [q_hi]; cases b_quad <;> simp
  obtain ⟨u_hi, hu_hi_lk, hθ_hi⟩ := hPureVert hq_hi_mem.1 hq_hi_axis
  have hu_ne : u_lo ≠ u_hi := by
    intro hEq_u
    apply hq_ne
    calc q_lo = θ (θ_inv q_lo) := (hRight_θ q_lo hq_lo_mem.1).symm
      _ = θ (e u_lo) := by rw [hθ_lo]
      _ = θ (e u_hi) := by rw [hEq_u]
      _ = θ (θ_inv q_hi) := by rw [← hθ_hi]
      _ = q_hi := hRight_θ q_hi hq_hi_mem.1
  have hPu_lo_bdry : P u_lo ∈ coneBdry := by
    have hθ_eq : piSq (P u_lo) = q_lo := by
      calc piSq (P u_lo) = θ (e u_lo) := rfl
        _ = θ (θ_inv q_lo) := by rw [← hθ_lo]
        _ = q_lo := hRight_θ q_lo hq_lo_mem.1
    have hm_pos : 0 < mu (P u_lo) := hSlk_mu_pos (e u_lo) (he_mem_Slk hu_lo_lk)
    have hEqP : P u_lo = mu (P u_lo) • q_lo := by
      rw [← hθ_eq]; dsimp [piSq]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm_pos), one_smul]
    rw [hEqP]
    exact (hConeBdry_scale q_lo hm_pos).mpr hq_lo_mem.2
  have hPu_hi_bdry : P u_hi ∈ coneBdry := by
    have hθ_eq : piSq (P u_hi) = q_hi := by
      calc piSq (P u_hi) = θ (e u_hi) := rfl
        _ = θ (θ_inv q_hi) := by rw [← hθ_hi]
        _ = q_hi := hRight_θ q_hi hq_hi_mem.1
    have hm_pos : 0 < mu (P u_hi) := hSlk_mu_pos (e u_hi) (he_mem_Slk hu_hi_lk)
    have hEqP : P u_hi = mu (P u_hi) • q_hi := by
      rw [← hθ_eq]; dsimp [piSq]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm_pos), one_smul]
    rw [hEqP]
    exact (hConeBdry_scale q_hi hm_pos).mpr hq_hi_mem.2
  have hFilter_eq :
      lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
        {u_lo, u_hi} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hu_lk, hdeg1⟩
      have hPu_bdry : P u ∈ coneBdry := (hDegIff u hu_lk).mp hdeg1
      have hm_pos : 0 < mu (P u) := hSlk_mu_pos (e u) (he_mem_Slk hu_lk)
      have hθ_arc : θ (e u) ∈ C_arc := hMaps_θ (he_mem_Slk hu_lk)
      have hθ_bdry : θ (e u) ∈ coneBdry :=
        (hConeBdry_scale (P u) (inv_pos.mpr hm_pos)).mpr hPu_bdry
      rcases (hCarc_inter_bdry (θ (e u))).mp ⟨hθ_arc, hθ_bdry⟩ with hlo | hhi
      · left
        have he_eq : e u = e u_lo := by
          calc e u = θ_inv (θ (e u)) := (hLeft_θ (e u) (he_mem_Slk hu_lk)).symm
            _ = θ_inv q_lo := by rw [hlo]
            _ = e u_lo := hθ_lo
        have heval : e u u = e u_lo u := congrArg (fun g => g u) he_eq
        rw [he_same] at heval
        by_contra hne
        rw [he_ne hne] at heval
        norm_num at heval
      · right
        have he_eq : e u = e u_hi := by
          calc e u = θ_inv (θ (e u)) := (hLeft_θ (e u) (he_mem_Slk hu_lk)).symm
            _ = θ_inv q_hi := by rw [hhi]
            _ = e u_hi := hθ_hi
        have heval : e u u = e u_hi u := congrArg (fun g => g u) he_eq
        rw [he_same] at heval
        by_contra hne
        rw [he_ne hne] at heval
        norm_num at heval
    · rintro (rfl | rfl)
      · exact ⟨hu_lo_lk, (hDegIff u hu_lo_lk).mpr hPu_lo_bdry⟩
      · exact ⟨hu_hi_lk, (hDegIff u hu_hi_lk).mpr hPu_hi_bdry⟩
  have hCard2 :
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
    rw [hFilter_eq]
    exact Finset.card_pair hu_ne

  exact ⟨hConn, hCard2, hDeg12, hDegIff⟩


theorem cut2ad_cell_inv_ubox_affine_and_scale : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (σ_attach α_mid : ℝ)
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (u_box : R3 → ℝ)
      (cells_E₁ : List PolyCell3)
      (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ →
      Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
        C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
      ∃ δ_surg : ℝ,
        Cut2AD1ScaleAndCellSpec W₁₁ t₀ r₃ c₁ K₁ ι_K₁ X₀₁ σ_attach α_mid
          E_box₁ u_box cells_E₁ t_of_cell₁ δ_surg :=
by
  classical
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
    ψ_K₁ y₂_K₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁
    hSlice₁ hIso₁
  rcases hSlice₁ with ⟨hr2_lo, hr2_r3, _hr3_hi, _hc1_lo, _hc1_hi,
    hFC1, _hPre, _hInj_K1, _hImg_K1,
    hCl_m, hCl_p, hCl_s, _hDisj_mp, _hDisj_ms, _hDisj_ps, hBdry_K1,
    _hImg_m, _hImg_p, _hShell, _hTetSub, _hSafeEx,
    _hCont_ψ, _hCont_y2, _hy2_eq, _hGK, _hg_m, _hg_p, _hψ_r3,
    hAffLifts, _hRefl, hVerts, _hψ_c1, hNo4, hChord, _restSlice⟩
  have hCard4 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
  rcases hIso₁ with ⟨_hShellIso, _hShellDisj, hHandle, hPartE, hCellsE,
    hCont_u, hPsi_u, hRim_u, _restIso⟩
  rcases hHandle with ⟨_hCstar, _hWt, _hσ, hr3_α, _hα_hi, _hDisjX1,
    hSurfDisj, hContE, hInjE, hSubE, hDisjE, _hExCells,
    ⟨O_box, hOpen_Obox, hObox_eq⟩, hRimE, _restHandle⟩

  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open : Set (Fin K₁.n → ℝ) :=
    E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let coords1D : List ℝ :=
    [-1, -(31 / 32), -(15 / 16), -(7 / 8), -(3 / 4), 0, 3 / 4, 7 / 8, 15 / 16, 31 / 32, 1]
  let axisVecs : List R3 :=
    [BraidClosure.mkR3 1 0 0, BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]
  let slicePlanes : List (R3 × ℝ) :=
    axisVecs.flatMap (fun v => coords1D.map (fun c => (v, c))) ++
      [(BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 1 1 0, 0)]

  
  have hConj2 : ∀ H ∈ cells_E₁,
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      (∀ q ∈ polyCellSet H, B_H (E_box₁ q) = q) ∧
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell₁ H)),
        B_H w ∈ polyCellSet H → E_box₁ (B_H w) = w) ∧
      (∀ p ∈ H ++ slicePlanes,
        ∃ α ∈ cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁,
          ∀ w : Fin K₁.n → ℝ, (∑ j : Fin K₁.n, w j = 1) →
            zhRefEvalLin α w = inner ℝ p.1 (B_H w) - p.2) ∧
      (∃ U_H : R3 →ᵃ[ℝ] ℝ, Set.EqOn u_box U_H (polyCellSet H)) := by
    intro H hH
    let t_H := t_of_cell₁ H
    obtain ⟨ht_H, _hDisjShell, hMapsH, A_H, hEqA⟩ := hCellsE H hH
    have hCard_tH : (zhTetFinset t_H).card = 4 := hCard4 t_H ht_H
    have hc0 : ({t_H.2.2.2} : Finset (Fin K₁.n)).card = 1 := Finset.card_singleton _
    have hc1 : (insert t_H.2.2.1 ({t_H.2.2.2} : Finset (Fin K₁.n))).card ≤
        ({t_H.2.2.2} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have hc2 : (insert t_H.2.1 ({t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n))).card ≤
        ({t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have hc3 : (insert t_H.1 ({t_H.2.1, t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n))).card ≤
        ({t_H.2.1, t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have hCard_ins :
        (insert t_H.1 ({t_H.2.1, t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n))).card = 4 :=
      hCard_tH
    have ha_not : t_H.1 ∉ ({t_H.2.1, t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n)) := by
      intro hmem
      have hEq := Finset.card_insert_of_mem hmem
      omega
    have hb_not : t_H.2.1 ∉ ({t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n)) := by
      intro hmem
      have hEq := Finset.card_insert_of_mem hmem
      omega
    have hc_not : t_H.2.2.1 ∉ ({t_H.2.2.2} : Finset (Fin K₁.n)) := by
      intro hmem
      have hEq := Finset.card_insert_of_mem hmem
      omega
    have hab : t_H.1 ≠ t_H.2.1 := fun h => ha_not (by simp [h])
    have hac : t_H.1 ≠ t_H.2.2.1 := fun h => ha_not (by simp [h])
    have had : t_H.1 ≠ t_H.2.2.2 := fun h => ha_not (by simp [h])
    have hbc : t_H.2.1 ≠ t_H.2.2.1 := fun h => hb_not (by simp [h])
    have hbd : t_H.2.1 ≠ t_H.2.2.2 := fun h => hb_not (by simp [h])
    have hcd : t_H.2.2.1 ≠ t_H.2.2.2 := fun h => hc_not (by simp [h])
    have hSum_tet : ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H),
        w t_H.1 + w t_H.2.1 + w t_H.2.2.1 + w t_H.2.2.2 = 1 := by
      intro w hw
      have hsub : ∑ j ∈ zhTetFinset t_H, w j = ∑ j : Fin K₁.n, w j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw.2.2 j hj)
      rw [hw.2.1] at hsub
      unfold zhTetFinset at hsub
      rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
        Finset.sum_singleton] at hsub
      linarith
    let π_t : (Fin K₁.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => BraidClosure.mkR3 (w t_H.2.1) (w t_H.2.2.1) (w t_H.2.2.2)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }
    have hπ_std : ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H), π_t w ∈ stdTetSet3 := by
      intro w hw
      refine ⟨hw.1 t_H.2.1, hw.1 t_H.2.2.1, hw.1 t_H.2.2.2, ?_⟩
      change w t_H.2.1 + w t_H.2.2.1 + w t_H.2.2.2 ≤ 1
      linarith [hw.1 t_H.1, hSum_tet w hw]
    have hEmbed_π : ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H),
        zhStdTetEmbed K₁.n t_H (π_t w) = w := by
      intro w hw
      have hπ0 : (π_t w) 0 = w t_H.2.1 := rfl
      have hπ1 : (π_t w) 1 = w t_H.2.2.1 := rfl
      have hπ2 : (π_t w) 2 = w t_H.2.2.2 := rfl
      have hu0 : 1 - (π_t w) 0 - (π_t w) 1 - (π_t w) 2 = w t_H.1 := by
        rw [hπ0, hπ1, hπ2]
        linarith [hSum_tet w hw]
      change (1 - (π_t w) 0 - (π_t w) 1 - (π_t w) 2) • (Pi.single t_H.1 (1 : ℝ) : Fin K₁.n → ℝ) +
        (π_t w) 0 • Pi.single t_H.2.1 (1 : ℝ) +
        (π_t w) 1 • Pi.single t_H.2.2.1 (1 : ℝ) +
        (π_t w) 2 • Pi.single t_H.2.2.2 (1 : ℝ) = w
      rw [hu0, hπ0, hπ1, hπ2]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ zhTetFinset t_H
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;>
          simp [hab, hac, had, hab.symm, hbc, hbd,
            hac.symm, hbc.symm, hcd, had.symm, hbd.symm, hcd.symm]
      · have hj1 : j ≠ t_H.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj2 : j ≠ t_H.2.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj3 : j ≠ t_H.2.2.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj4 : j ≠ t_H.2.2.2 := fun h => hj (by simp [zhTetFinset, h])
        simp [hj1, hj2, hj3, hj4, hw.2.2 j hj]
    have hInj_π : Set.InjOn π_t (zhSimplexCarrier K₁.n (zhTetFinset t_H)) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = zhStdTetEmbed K₁.n t_H (π_t w₁) := (hEmbed_π w₁ hw₁).symm
        _ = zhStdTetEmbed K₁.n t_H (π_t w₂) := by rw [hEq]
        _ = w₂ := hEmbed_π w₂ hw₂
    have hSubCube : polyCellSet H ⊆ closedCube3 1 := by
      intro q hq
      rw [hPartE.2.2]
      exact ⟨H, hH, hq⟩
    obtain ⟨q₀, hq₀_int⟩ := hPartE.1 H hH
    obtain ⟨r₀, hr₀_pos, hBall_q₀⟩ := Metric.isOpen_iff.mp isOpen_interior q₀ hq₀_int
    have hq₀_cell : q₀ ∈ polyCellSet H := interior_subset hq₀_int
    have hInj_comp : Function.Injective (π_t.comp A_H.linear) := by
      intro u₁ u₂ hu_eq
      let v : R3 := u₁ - u₂
      have hv0 : π_t (A_H.linear v) = 0 := by
        dsimp only [v]
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr hu_eq
      let s : ℝ := r₀ / (2 * (‖v‖ + 1))
      have hden_pos : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
      have hs_pos : 0 < s := div_pos hr₀_pos hden_pos
      let q₁ : R3 := s • v + q₀
      have hq₁_ball : q₁ ∈ Metric.ball q₀ r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub_q : q₁ - q₀ = s • v := by dsimp only [q₁]; abel
        rw [hsub_q, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith [norm_nonneg v]
      have hq₁_cell : q₁ ∈ polyCellSet H := interior_subset (hBall_q₀ hq₁_ball)
      have hAq₁ : A_H q₁ = s • A_H.linear v + A_H q₀ := by
        have hvadd := AffineMap.map_vadd A_H q₀ (s • v)
        simpa only [q₁, vadd_eq_add, map_smul] using hvadd
      have hπ_eq : π_t (E_box₁ q₁) = π_t (E_box₁ q₀) := by
        rw [hEqA hq₁_cell, hEqA hq₀_cell, hAq₁, map_add, map_smul, hv0, smul_zero, zero_add]
      have hE_q₁_mem : E_box₁ q₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
        hMapsH ⟨q₁, hq₁_cell, rfl⟩
      have hE_q₀_mem : E_box₁ q₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
        hMapsH ⟨q₀, hq₀_cell, rfl⟩
      have hE_eq : E_box₁ q₁ = E_box₁ q₀ := hInj_π hE_q₁_mem hE_q₀_mem hπ_eq
      have hq_eq : q₁ = q₀ := hInjE (hSubCube hq₁_cell) (hSubCube hq₀_cell) hE_eq
      have hsv0 : s • v = 0 := by
        have h1 : s • v + q₀ = 0 + q₀ := by simpa only [q₁, zero_add] using hq_eq
        exact add_right_cancel h1
      have hv_zero : v = 0 := (smul_eq_zero.mp hsv0).resolve_left (ne_of_gt hs_pos)
      exact sub_eq_zero.mp hv_zero
    have hEx : ∃ A_cand : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ),
        Set.EqOn E_box₁ A_cand (polyCellSet H) ∧ Function.Injective (π_t.comp A_cand.linear) :=
      ⟨A_H, hEqA, hInj_comp⟩
    let A_star : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ) := Classical.choose hEx
    have hSpec : Set.EqOn E_box₁ A_star (polyCellSet H) ∧
        Function.Injective (π_t.comp A_star.linear) := Classical.choose_spec hEx
    let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo (π_t.comp A_star.linear) hSpec.2
    let B_H := cut2adCellInvAff E_box₁ t_H H
    have hBH_eval : ∀ w : Fin K₁.n → ℝ, B_H w = eL.symm (π_t w - π_t (A_star 0)) := by
      intro w
      have hBH_def : B_H =
          (eL.symm.toLinearMap.toAffineMap +
            AffineMap.const ℝ R3 (- eL.symm (π_t (A_star 0)))).comp π_t.toAffineMap := by
        dsimp only [B_H, cut2adCellInvAff]
        rw [dite_eq_left_of_eq_true (eq_true hEx)]
      rw [hBH_def]
      simp [AffineMap.comp_apply, sub_eq_add_neg]
    have hπ_Astar : ∀ q : R3, π_t (A_star q) = eL q + π_t (A_star 0) := by
      intro q
      have hv : A_star q = A_star.linear q + A_star 0 := by
        simpa using AffineMap.map_vadd A_star 0 q
      rw [hv, map_add]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      change B_H (E_box₁ q) = q
      rw [hSpec.1 hq, hBH_eval, hπ_Astar q, add_sub_cancel_right, eL.symm_apply_apply]
    · intro w hw hBw
      change E_box₁ (B_H w) = w
      have hEB_mem : E_box₁ (B_H w) ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
        hMapsH ⟨B_H w, hBw, rfl⟩
      apply hInj_π hEB_mem hw
      rw [hSpec.1 hBw, hπ_Astar (B_H w), hBH_eval w, eL.apply_symm_apply, sub_add_cancel]
    · intro p hp
      let α : Fin K₁.n → ℝ := fun j => inner ℝ p.1 (B_H (Pi.single j 1)) - p.2
      refine ⟨α, ?_, ?_⟩
      · unfold cut2adHandleFuncs
        exact List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
      · intro w hw1
        have hw_sum : w = ∑ j : Fin K₁.n, w j • Pi.single j (1 : ℝ) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        have hBH_aff : ∀ x : Fin K₁.n → ℝ, B_H x = B_H.linear x + B_H 0 := by
          intro x
          simpa using AffineMap.map_vadd B_H 0 x
        have hBH_w : B_H w = ∑ j : Fin K₁.n, w j • B_H (Pi.single j 1) := by
          calc B_H w
              = B_H.linear w + (1 : ℝ) • B_H 0 := by rw [hBH_aff w, one_smul]
            _ = B_H.linear (∑ j : Fin K₁.n, w j • Pi.single j (1 : ℝ)) +
                  (∑ j : Fin K₁.n, w j) • B_H 0 := by
                nth_rw 1 [hw_sum]
                rw [← hw1]
            _ = (∑ j : Fin K₁.n, w j • B_H.linear (Pi.single j 1)) +
                  (∑ j : Fin K₁.n, w j • B_H 0) := by
                rw [map_sum, Finset.sum_smul]
                congr 1
                exact Finset.sum_congr rfl (fun j _ => map_smul B_H.linear (w j) _)
            _ = ∑ j : Fin K₁.n, w j • (B_H.linear (Pi.single j 1) + B_H 0) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun j _ => (smul_add (w j) _ _).symm)
            _ = ∑ j : Fin K₁.n, w j • B_H (Pi.single j 1) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [← hBH_aff (Pi.single j 1)]
        have hp2 : p.2 = ∑ j : Fin K₁.n, p.2 * w j := by
          calc p.2 = p.2 * 1 := (mul_one p.2).symm
            _ = p.2 * (∑ j : Fin K₁.n, w j) := by rw [← hw1]
            _ = ∑ j : Fin K₁.n, p.2 * w j := Finset.mul_sum _ _ _
        unfold zhRefEvalLin
        rw [hBH_w, inner_sum]
        conv_rhs => rw [hp2]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [real_inner_smul_right]
        dsimp only [α]
        ring
    · obtain ⟨ℓ_H, _m_H, _hOsc_H, hLift_H⟩ := hAffLifts t_H ht_H
      let L_H : R3 →ᵃ[ℝ] ℝ := ℓ_H.comp (π_t.toAffineMap.comp A_H)
      have hIntDiff : ∀ q ∈ polyCellSet H, ∃ k : ℤ, u_box q - L_H q = (k : ℝ) := by
        intro q hq
        have hq_cube : q ∈ closedCube3 1 := hSubCube hq
        have hEq_Aq : A_H q = E_box₁ q := (hEqA hq).symm
        have hAq_mem : A_H q ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) := by
          rw [hEq_Aq]
          exact hMapsH ⟨q, hq, rfl⟩
        have hπ_in : π_t (A_H q) ∈ stdTetSet3 := hπ_std (A_H q) hAq_mem
        have hEmb_eq : zhStdTetEmbed K₁.n t_H (π_t (A_H q)) = E_box₁ q := by
          rw [hEmbed_π (A_H q) hAq_mem, hEq_Aq]
        have hQuot : (QuotientAddGroup.mk (u_box q) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk (L_H q) := by
          calc (QuotientAddGroup.mk (u_box q) : AddCircle (1 : ℝ))
              = ψ_K₁ (E_box₁ q) := (hPsi_u q hq_cube).symm
            _ = ψ_K₁ (zhStdTetEmbed K₁.n t_H (π_t (A_H q))) := by rw [hEmb_eq]
            _ = QuotientAddGroup.mk (ℓ_H (π_t (A_H q))) := (hLift_H (π_t (A_H q)) hπ_in).1
            _ = QuotientAddGroup.mk (L_H q) := rfl
        have hmem_z : u_box q - L_H q ∈ AddSubgroup.zmultiples (1 : ℝ) :=
          QuotientAddGroup.eq_iff_sub_mem.mp hQuot
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem_z
        refine ⟨k, ?_⟩
        rw [← hk, zsmul_eq_mul, mul_one]
      have hConvH : Convex ℝ (polyCellSet H) := by
        intro x hx y hy a b ha hb hab p hp
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
            ≤ a * p.2 + b * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
                (mul_le_mul_of_nonneg_left (hy p hp) hb)
          _ = (a + b) * p.2 := by ring
          _ = p.2 := by rw [hab, one_mul]
      obtain ⟨k₀, hk₀⟩ := hIntDiff q₀ hq₀_cell
      let U_H : R3 →ᵃ[ℝ] ℝ := L_H + AffineMap.const ℝ R3 (k₀ : ℝ)
      refine ⟨U_H, ?_⟩
      intro q₁ hq₁
      obtain ⟨k₁, hk₁⟩ := hIntDiff q₁ hq₁
      have hk_eq : k₁ = k₀ := by
        by_contra hne
        let γ : ℝ → R3 := fun t => (1 - t) • q₀ + t • q₁
        have hCont_γ : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hMaps_γ_cell : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (polyCellSet H) := by
          intro t ht
          exact hConvH hq₀_cell hq₁ (by linarith [ht.2]) ht.1 (by ring)
        have hMaps_γ_cube : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (closedCube3 1) :=
          fun t ht => hSubCube (hMaps_γ_cell ht)
        let φ : ℝ → ℝ := fun t => u_box (γ t) - L_H (γ t)
        have hCont_LH : Continuous L_H := L_H.continuous_of_finiteDimensional
        have hCont_φ : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
          (hCont_u.comp hCont_γ.continuousOn hMaps_γ_cube).sub
            (hCont_LH.comp hCont_γ).continuousOn
        have hγ0 : γ 0 = q₀ := by simp [γ]
        have hγ1 : γ 1 = q₁ := by simp [γ]
        have hφ0 : φ 0 = (k₀ : ℝ) := by dsimp [φ]; rw [hγ0]; exact hk₀
        have hφ1 : φ 1 = (k₁ : ℝ) := by dsimp [φ]; rw [hγ1]; exact hk₁
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk_le : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by
            exact_mod_cast (show k₁ + 1 ≤ k₀ by omega)
          have hmem_val : (k₁ : ℝ) + 1 / 2 ∈ Set.Icc (φ 1) (φ 0) := by
            rw [hφ1, hφ0]
            exact ⟨by linarith, by linarith⟩
          obtain ⟨t_s, ht_s, hφ_ts⟩ :=
            intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hCont_φ hmem_val
          obtain ⟨k_s, hk_s⟩ := hIntDiff (γ t_s) (hMaps_γ_cell ht_s)
          have heq_r : (k_s : ℝ) = (k₁ : ℝ) + 1 / 2 := by
            dsimp [φ] at hφ_ts
            linarith
          have heq_z : (2 * k_s : ℤ) = 2 * k₁ + 1 := by
            apply Int.cast_injective (α := ℝ)
            push_cast
            linarith
          omega
        · have hk_le : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by
            exact_mod_cast (show k₀ + 1 ≤ k₁ by omega)
          have hmem_val : (k₀ : ℝ) + 1 / 2 ∈ Set.Icc (φ 0) (φ 1) := by
            rw [hφ0, hφ1]
            exact ⟨by linarith, by linarith⟩
          obtain ⟨t_s, ht_s, hφ_ts⟩ :=
            intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hCont_φ hmem_val
          obtain ⟨k_s, hk_s⟩ := hIntDiff (γ t_s) (hMaps_γ_cell ht_s)
          have heq_r : (k_s : ℝ) = (k₀ : ℝ) + 1 / 2 := by
            dsimp [φ] at hφ_ts
            linarith
          have heq_z : (2 * k_s : ℤ) = 2 * k₀ + 1 := by
            apply Int.cast_injective (α := ℝ)
            push_cast
            linarith
          omega
      change u_box q₁ = L_H q₁ + (k₀ : ℝ)
      rw [hk_eq] at hk₁
      linarith

  
  have hTri_iff : ∀ f : Finset (Fin K₁.n),
      f ∈ fc1SurfTris K₁ X₀₁ ↔
        (f ⊆ X₀₁ ∧ f.card = 3) ∧ ∃ t ∈ K₁.tets, f ⊆ zhTetFinset t := by
    intro f
    simp [fc1SurfTris, List.mem_filter, Finset.mem_powersetCard]

  have hSall_sub : S_all ⊆ K₁.carrier := by
    rintro w ⟨f, hf_mem, hw_f⟩
    obtain ⟨_, t, ht, hf_t⟩ := (hTri_iff f).mp hf_mem
    exact ⟨t, ht, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_t hf))⟩

  have hConj3 : ∀ w ∈ K₁.carrier, w ∈ S_all ↔ ∀ j : Fin K₁.n, j ∉ X₀₁ → w j = 0 := by
    intro w hw_carr
    constructor
    · rintro ⟨f, hf_mem, hw_f⟩ j hj_not
      obtain ⟨⟨hf_X, _⟩, _⟩ := (hTri_iff f).mp hf_mem
      exact hw_f.2.2 j (fun hj_f => hj_not (hf_X hj_f))
    · intro hVan
      rcases hw_carr with ⟨t, ht, hw_t⟩
      let s : Finset (Fin K₁.n) := zhTetFinset t ∩ X₀₁
      have hw_s : w ∈ simplexCarrier K₁.n s := by
        refine ⟨hw_t.1, hw_t.2.1, fun i hi_not => ?_⟩
        by_cases hi_t : i ∈ zhTetFinset t
        · have hi_notX : i ∉ X₀₁ := fun hi_X => hi_not (Finset.mem_inter.mpr ⟨hi_t, hi_X⟩)
          exact hVan i hi_notX
        · exact hw_t.2.2 i hi_t
      have hs_pos : 1 ≤ s.card := by
        by_contra hs0
        have hcard0 : s.card = 0 := by omega
        have hs_emp : s = ∅ := Finset.card_eq_zero.mp hcard0
        have hsum0 : ∑ i : Fin K₁.n, w i = 0 := by
          refine Finset.sum_eq_zero (fun i _ => hw_s.2.2 i ?_)
          simp [hs_emp]
        linarith [hw_s.2.1]
      have hs_lt4 : s.card < 4 := by
        have hs_sub : s ⊆ zhTetFinset t := Finset.inter_subset_left
        have hs_ne : s ≠ zhTetFinset t := by
          intro hEq
          apply hNo4 t ht
          intro v hv
          have hv_s : v ∈ s := hEq ▸ hv
          exact (Finset.mem_inter.mp hv_s).2
        have hs_ssub : s ⊂ zhTetFinset t := Finset.ssubset_iff_subset_ne.mpr ⟨hs_sub, hs_ne⟩
        calc s.card < (zhTetFinset t).card := Finset.card_lt_card hs_ssub
          _ = 4 := hCard4 t ht
      have h_find_tri : ∃ f ∈ fc1SurfTris K₁ X₀₁, s ⊆ f := by
        have hs_cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
        rcases hs_cases with hs1 | hs2 | hs3
        · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hs1
          have hx_s : x ∈ s := by rw [hx_eq]; exact Finset.mem_singleton_self x
          have hx_X : x ∈ X₀₁ := (Finset.mem_inter.mp hx_s).2
          rw [← hVerts] at hx_X
          obtain ⟨_, f, hf_mem, hx_f⟩ := Finset.mem_filter.mp hx_X
          exact ⟨f, hf_mem, hx_eq ▸ Finset.singleton_subset_iff.mpr hx_f⟩
        · have hs_edge : s ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
            hChord s hs2 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
          obtain ⟨_, _, f, hf_mem, hs_sub_f⟩ := Finset.mem_filter.mp hs_edge
          exact ⟨f, hf_mem, hs_sub_f⟩
        · refine ⟨s, (hTri_iff s).mpr ⟨⟨Finset.inter_subset_right, hs3⟩,
            ⟨t, ht, Finset.inter_subset_left⟩⟩, Finset.Subset.rfl⟩
      obtain ⟨f, hf_mem, hs_sub_f⟩ := h_find_tri
      exact ⟨f, hf_mem, hw_s.1, hw_s.2.1, fun i hi => hw_s.2.2 i (fun hs => hi (hs_sub_f hs))⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hClosed_cube : ∀ R : ℝ, IsClosed (closedCube3 R) := by
    intro R
    have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hOpen_cube : ∀ R : ℝ, IsOpen (openCube3 R) := by
    intro R
    have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) (hClosed_cube 1) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
      intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  let K_z34 : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ 3 / 4 ≤ |q 2|}
  have hComp_Kz34 : IsCompact K_z34 :=
    IsCompact.of_isClosed_subset hComp_cube1
      ((hClosed_cube 1).inter (isClosed_le continuous_const (hCont_coord 2).abs))
      (fun _ hq => hq.1)
  have hClosed_Fz34 : IsClosed (E_box₁ '' K_z34) :=
    (hComp_Kz34.image_of_continuousOn (hContE.mono fun _ hq => hq.1)).isClosed
  let U_A : Set (Fin K₁.n → ℝ) := O_box \ (E_box₁ '' K_z34)
  have hOpen_UA : IsOpen U_A := hOpen_Obox.sdiff hClosed_Fz34
  have hUA_eq : U_A ∩ S_all = A_open := by
    ext w
    constructor
    · rintro ⟨⟨hw_O, hw_notF⟩, hw_S⟩
      have hw_OK : w ∈ O_box ∩ K₁.carrier := ⟨hw_O, hSall_sub hw_S⟩
      rw [hObox_eq] at hw_OK
      rcases hw_OK with ⟨q, hq_open31, rfl⟩
      have hq_cube1 : q ∈ closedCube3 1 := fun i => by linarith [hq_open31 i]
      have hq_rim : max (|q 0|) (|q 1|) = 3 / 4 := (hRimE q hq_cube1).mp hw_S
      have hq_z : |q 2| < 3 / 4 := by
        by_contra hge
        have hle : 3 / 4 ≤ |q 2| := le_of_not_gt hge
        exact hw_notF ⟨q, ⟨hq_cube1, hle⟩, rfl⟩
      exact ⟨q, ⟨hq_cube1, hq_rim, hq_z⟩, rfl⟩
    · rintro ⟨q, ⟨hq_cube1, hq_rim, hq_z⟩, rfl⟩
      have hq_open31 : q ∈ openCube3 (31 / 32) := by
        intro i
        fin_cases i
        · change |q 0| < 31 / 32
          linarith [le_max_left (|q 0|) (|q 1|)]
        · change |q 1| < 31 / 32
          linarith [le_max_right (|q 0|) (|q 1|)]
        · change |q 2| < 31 / 32
          linarith
      have hw_OK : E_box₁ q ∈ O_box ∩ K₁.carrier := by
        rw [hObox_eq]
        exact ⟨q, hq_open31, rfl⟩
      have hw_S : E_box₁ q ∈ S_all := (hRimE q hq_cube1).mpr hq_rim
      have hw_notF : E_box₁ q ∉ E_box₁ '' K_z34 := by
        rintro ⟨q', ⟨hq'_cube1, hq'_z⟩, hEq⟩
        have hqq' : q' = q := hInjE hq'_cube1 hq_cube1 hEq
        rw [hqq'] at hq'_z
        linarith
      exact ⟨⟨hw_OK.1, hw_notF⟩, hw_S⟩

  have hConj4 : ∀ w₀ ∈ A_open, ∃ r : ℝ, 0 < r ∧ ∀ w ∈ S_all, dist w w₀ < r → w ∈ A_open := by
    intro w₀ hw₀
    have hw₀_UA : w₀ ∈ U_A := by
      have hmem : w₀ ∈ U_A ∩ S_all := by rwa [hUA_eq]
      exact hmem.1
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hOpen_UA w₀ hw₀_UA
    refine ⟨r, hr_pos, ?_⟩
    intro w hw_S hdist
    have hw_UA : w ∈ U_A := hr_ball hdist
    rw [← hUA_eq]
    exact ⟨hw_UA, hw_S⟩

  let K_ann15 : Set R3 := closedCube3 1 \ openCube3 (15 / 16)
  have hComp_Kann15 : IsCompact K_ann15 := hComp_cube1.diff (hOpen_cube (15 / 16))
  have hClosed_F15 : IsClosed (E_box₁ '' K_ann15) :=
    (hComp_Kann15.image_of_continuousOn (hContE.mono Set.sdiff_subset)).isClosed
  let U_15 : Set (Fin K₁.n → ℝ) := O_box \ (E_box₁ '' K_ann15)
  have hOpen_U15 : IsOpen U_15 := hOpen_Obox.sdiff hClosed_F15
  have hU15_eq : U_15 ∩ K₁.carrier = E_box₁ '' openCube3 (15 / 16) := by
    ext w
    constructor
    · rintro ⟨⟨hw_O, hw_notF⟩, hw_K⟩
      have hw_OK : w ∈ O_box ∩ K₁.carrier := ⟨hw_O, hw_K⟩
      rw [hObox_eq] at hw_OK
      rcases hw_OK with ⟨q, hq_open31, rfl⟩
      have hq_cube1 : q ∈ closedCube3 1 := fun i => by linarith [hq_open31 i]
      have hq_open15 : q ∈ openCube3 (15 / 16) := by
        by_contra hnot
        exact hw_notF ⟨q, ⟨hq_cube1, hnot⟩, rfl⟩
      exact ⟨q, hq_open15, rfl⟩
    · rintro ⟨q, hq_open15, rfl⟩
      have hq_open31 : q ∈ openCube3 (31 / 32) := fun i => by linarith [hq_open15 i]
      have hq_cube1 : q ∈ closedCube3 1 := fun i => by linarith [hq_open15 i]
      have hw_OK : E_box₁ q ∈ O_box ∩ K₁.carrier := by
        rw [hObox_eq]
        exact ⟨q, hq_open31, rfl⟩
      have hw_notF : E_box₁ q ∉ E_box₁ '' K_ann15 := by
        rintro ⟨q', ⟨hq'_cube1, hq'_not15⟩, hEq⟩
        have hqq' : q' = q := hInjE hq'_cube1 hq_cube1 hEq
        exact hq'_not15 (hqq' ▸ hq_open15)
      exact ⟨⟨hw_OK.1, hw_notF⟩, hw_OK.2⟩

  have hConj5 : ∀ w₀ ∈ E_box₁ '' openCube3 (15 / 16),
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ K₁.carrier, dist w w₀ < r → w ∈ E_box₁ '' openCube3 (15 / 16) := by
    intro w₀ hw₀
    have hw₀_U15 : w₀ ∈ U_15 := by
      have hmem : w₀ ∈ U_15 ∩ K₁.carrier := by rwa [hU15_eq]
      exact hmem.1
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hOpen_U15 w₀ hw₀_U15
    refine ⟨r, hr_pos, ?_⟩
    intro w hw_K hdist
    have hw_U15 : w ∈ U_15 := hr_ball hdist
    rw [← hU15_eq]
    exact ⟨hw_U15, hw_K⟩

  
  have hHom_mono : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → 0 < β →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    rintro α β hα hαβ hβ u ⟨v, hv, rfl⟩
    let c_a : ℝ := (β - α) / β
    let c_b : ℝ := α / β
    have hc_a : 0 ≤ c_a := div_nonneg (by linarith) (le_of_lt hβ)
    have hc_b : 0 ≤ c_b := div_nonneg hα (le_of_lt hβ)
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hc_sum : c_a + c_b = 1 := by
      dsimp only [c_a, c_b]
      field_simp [hβ_ne]
      ring
    let v' : R3 := c_a • wtBary3 + c_b • v
    have hb0 : wtBary3 0 = 1 / 4 := rfl
    have hb1 : wtBary3 1 = 1 / 4 := rfl
    have hb2 : wtBary3 2 = 1 / 4 := rfl
    rcases hv with ⟨hv0, hv1, hv2, hv_sum⟩
    have hv' : v' ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0]; nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1]; nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb2]; nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, hb1, hb2]
        nlinarith
    refine ⟨v', hv', ?_⟩
    dsimp only [v']
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have hbc1 : β * c_a = β - α := mul_div_cancel₀ (β - α) hβ_ne
    have hbc2 : β * c_b = α := mul_div_cancel₀ α hβ_ne
    rw [hbc1, hbc2]
    have h1 : 1 - β + (β - α) = 1 - α := by ring
    rw [h1]

  have hSub_r3_α : wtClosedHomTet r₃ ⊆ wtClosedHomTet α_mid :=
    hHom_mono (by linarith) (le_of_lt hr3_α) (by linarith)

  have hConj6 : Disjoint (ι_K₁ '' (E_box₁ '' closedCube3 1))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) :=
    hDisjE.mono_right (Set.image_mono hSub_r3_α)

  have hSepPair : ∀ {M : Type} [MetricSpace M] (A B : Set M),
      IsCompact A → IsCompact B → Disjoint A B →
      ∃ d : ℝ, 0 < d ∧ ∀ a ∈ A, ∀ b ∈ B, d ≤ dist a b := by
    intro M _ A B hCA hCB hDisj
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hMin⟩ :=
          (hCA.prod hCB).exists_isMinOn (hA.prod hB) continuous_dist.continuousOn
        have hab_ne : a₀ ≠ b₀ := by
          rintro rfl
          exact Set.disjoint_left.mp hDisj ha₀ hb₀
        refine ⟨dist a₀ b₀, dist_pos.mpr hab_ne, ?_⟩
        intro a ha b hb
        exact isMinOn_iff.mp hMin (a, b) ⟨ha, hb⟩
      · refine ⟨1, by norm_num, fun _ _ b hb => absurd ⟨b, hb⟩ hB⟩
    · refine ⟨1, by norm_num, fun a ha _ _ => absurd ⟨a, ha⟩ hA⟩

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hCl : IsClosed stdTetSet3 := by
      have hEq : stdTetSet3 =
          {u : R3 | 0 ≤ u 0} ∩ ({u : R3 | 0 ≤ u 1} ∩
            ({u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 0 + u 1 + u 2 ≤ 1})) := by
        ext u; simp [stdTetSet3]
      rw [hEq]
      exact (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
              continuous_const)))
    refine IsCompact.of_isClosed_subset hComp_cube1 hCl ?_
    rintro u ⟨hu0, hu1, hu2, hus⟩ i
    fin_cases i <;> dsimp <;> rw [abs_le] <;> exact ⟨by linarith, by linarith⟩

  let H_α : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid
  have hComp_Hα : IsCompact H_α := by
    have hHom_eq : wtClosedHomTet α_mid =
        (fun v : R3 => (1 - α_mid) • wtBary3 + α_mid • v) '' stdTetSet3 := by
      ext u; simp [wtClosedHomTet, eq_comm]
    have hComp_hom : IsCompact (wtClosedHomTet α_mid) := by
      rw [hHom_eq]
      exact hComp_stdTet.image (continuous_const.add (continuous_const_smul α_mid))
    have hCont_embed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
      change Continuous (fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ))
      exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
        (hCont_coord 2)).smul continuous_const).add
        ((hCont_coord 0).smul continuous_const)).add
        ((hCont_coord 1).smul continuous_const)).add
        ((hCont_coord 2).smul continuous_const)
    exact hComp_hom.image hCont_embed

  have hComp_simp : ∀ (N : ℕ) (s : Finset (Fin N)), IsCompact (zhSimplexCarrier N s) := by
    intro N s
    let BoxN : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)
    have hComp_Box : IsCompact BoxN := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_simp : IsClosed (zhSimplexCarrier N s) := by
      have hEq : zhSimplexCarrier N s =
          (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          ({w : Fin N → ℝ | ∑ i : Fin N, w i = 1} ∩
           ⋂ i : Fin N, {w : Fin N → ℝ | (if i ∈ s then (0 : ℝ) else w i) = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun i => ?_⟩
          by_cases hi : i ∈ s
          · simp [hi]
          · simp [hi, h3 i hi]
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun i hi => ?_⟩
          have h3i := h3 i
          simpa [hi] using h3i
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
      refine (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const).inter ?_
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ s
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_Box hClosed_simp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hComp_list : ∀ (N : ℕ) (L : List (Finset (Fin N))),
      IsCompact {w : Fin N → ℝ | ∃ s ∈ L, w ∈ zhSimplexCarrier N s} := by
    intro N L
    induction L with
    | nil =>
      have hEq : {w : Fin N → ℝ | ∃ s ∈ ([] : List (Finset (Fin N))),
          w ∈ zhSimplexCarrier N s} = ∅ := by
        ext w; simp
      rw [hEq]
      exact isCompact_empty
    | cons hd tl ih =>
      have hEq : {w : Fin N → ℝ | ∃ s ∈ hd :: tl, w ∈ zhSimplexCarrier N s} =
          zhSimplexCarrier N hd ∪ {w : Fin N → ℝ | ∃ s ∈ tl, w ∈ zhSimplexCarrier N s} := by
        ext w; simp [List.mem_cons, exists_eq_or_imp]
      rw [hEq]
      exact (hComp_simp N hd).union ih

  have hComp_K1 : IsCompact K₁.carrier := by
    have hEq : K₁.carrier =
        {w : Fin K₁.n → ℝ | ∃ s ∈ K₁.tets.map zhTetFinset, w ∈ zhSimplexCarrier K₁.n s} := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact hComp_list K₁.n (K₁.tets.map zhTetFinset)

  have hComp_Sall : IsCompact S_all :=
    hComp_list K₁.n (fc1SurfTris K₁ X₀₁)

  have hBdry_sub_K1 : K₁.bdryCarrier ⊆ K₁.carrier := by
    intro w hw
    rcases hw with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hCl_bdry : IsClosed K₁.bdryCarrier := by
    rw [hBdry_K1]
    exact (hCl_m.union hCl_p).union hCl_s
  have hComp_bdry : IsCompact K₁.bdryCarrier :=
    IsCompact.of_isClosed_subset hComp_K1 hCl_bdry hBdry_sub_K1

  let Y_E : Set (Fin K₁.n → ℝ) := E_box₁ '' closedCube3 1
  have hComp_YE : IsCompact Y_E := hComp_cube1.image_of_continuousOn hContE

  
  have hDisj_YE_bdry : Disjoint Y_E K₁.bdryCarrier := by
    rw [Set.disjoint_left]
    intro w hwE hwB
    exact (hSubE hwE).2 hwB
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sep⟩ := hSepPair Y_E K₁.bdryCarrier hComp_YE hComp_bdry hDisj_YE_bdry

  
  let A_act : Set (Fin W₁₁.n → ℝ) := ι_K₁ '' (S_all ∪ Y_E)
  have hComp_Aact : IsCompact A_act :=
    (hComp_Sall.union hComp_YE).image ι_K₁.continuous_of_finiteDimensional
  have hDisj_act_Hα : Disjoint A_act H_α := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw_S | hw_E, rfl⟩ hz
    · rcases hw_S with ⟨f, hf_mem, hw_f⟩
      obtain ⟨⟨hf_X, hf_card⟩, t, ht, hf_t⟩ := (hTri_iff f).mp hf_mem
      obtain ⟨x₀, hx₀_f⟩ := Finset.card_pos.mp (show 0 < f.card by omega)
      have hNonemp_inter : (zhTetFinset t ∩ X₀₁).Nonempty :=
        ⟨x₀, Finset.mem_inter.mpr ⟨hf_t hx₀_f, hf_X hx₀_f⟩⟩
      have hw_t : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        ⟨hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_t hf))⟩
      exact Set.disjoint_left.mp (hSurfDisj t ht hNonemp_inter)
        (Set.mem_image_of_mem ι_K₁ hw_t) hz
    · exact Set.disjoint_left.mp hDisjE (Set.mem_image_of_mem ι_K₁ hw_E) hz
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sep⟩ := hSepPair A_act H_α hComp_Aact hComp_Hα hDisj_act_Hα

  
  have hSub_15_1 : closedCube3 (15 / 16) ⊆ closedCube3 1 := fun _ hq i => by linarith [hq i]
  have hComp_cube15 : IsCompact (closedCube3 (15 / 16)) :=
    IsCompact.of_isClosed_subset hComp_cube1 (hClosed_cube (15 / 16)) hSub_15_1
  let A_15 : Set (Fin K₁.n → ℝ) := E_box₁ '' closedCube3 (15 / 16)
  have hComp_A15 : IsCompact A_15 :=
    hComp_cube15.image_of_continuousOn (hContE.mono hSub_15_1)
  let B_col : Set (Fin K₁.n → ℝ) := K₁.carrier \ (E_box₁ '' openCube3 (31 / 32))
  have hBcol_eq : B_col = K₁.carrier \ O_box := by
    change K₁.carrier \ (E_box₁ '' openCube3 (31 / 32)) = K₁.carrier \ O_box
    rw [← hObox_eq]
    ext w
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hComp_Bcol : IsCompact B_col := by
    rw [hBcol_eq]
    exact hComp_K1.diff hOpen_Obox
  have hDisj_15_col : Disjoint A_15 B_col := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq15, rfl⟩ hwB
    have hq31 : q ∈ openCube3 (31 / 32) := fun i => by linarith [hq15 i]
    exact hwB.2 ⟨q, hq31, rfl⟩
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sep⟩ := hSepPair A_15 B_col hComp_A15 hComp_Bcol hDisj_15_col

  
  have : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp hComp_cube1
  let K_deep : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ 1 / 16 ≤ |u_box q - c₁|}
  have hComp_Kdeep : IsCompact K_deep := by
    let g_sub : ↥(closedCube3 1) → ℝ := fun q => |u_box q.1 - c₁|
    have hCont_gsub : Continuous g_sub :=
      ((hCont_u.comp_continuous continuous_subtype_val (fun q => q.2)).sub continuous_const).abs
    let S_sub : Set ↥(closedCube3 1) := {q : ↥(closedCube3 1) | 1 / 16 ≤ g_sub q}
    have hClosed_Ssub : IsClosed S_sub := isClosed_le continuous_const hCont_gsub
    have hEq_deep : Subtype.val '' S_sub = K_deep := by
      ext q
      constructor
      · rintro ⟨⟨x, hx⟩, hle, rfl⟩
        exact ⟨hx, hle⟩
      · rintro ⟨hq, hle⟩
        exact ⟨⟨q, hq⟩, hle, rfl⟩
    rw [← hEq_deep]
    exact hClosed_Ssub.isCompact.image continuous_subtype_val
  let A_deep : Set (Fin K₁.n → ℝ) := E_box₁ '' K_deep
  have hComp_Adeep : IsCompact A_deep :=
    hComp_Kdeep.image_of_continuousOn (hContE.mono fun _ hq => hq.1)
  have hDisj_deep_Sall : Disjoint A_deep S_all := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, ⟨hq_cube, hq_deep⟩, rfl⟩ hw_S
    have hq_rim : max (|q 0|) (|q 1|) = 3 / 4 := (hRimE q hq_cube).mp hw_S
    have hq_u : u_box q = c₁ := hRim_u q hq_cube hq_rim
    rw [hq_u, sub_self, abs_zero] at hq_deep
    linarith
  obtain ⟨δ₄, hδ₄_pos, hδ₄_sep⟩ :=
    hSepPair A_deep S_all hComp_Adeep hComp_Sall hDisj_deep_Sall

  
  have : CompactSpace ↥Y_E := isCompact_iff_compactSpace.mp hComp_YE
  let e_E : ↥(closedCube3 1) ≃ ↥Y_E :=
    Equiv.ofBijective
      (fun q => ⟨E_box₁ q.1, ⟨q.1, q.2, rfl⟩⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hInjE q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, q, hq, hEq⟩ => ⟨⟨q, hq⟩, Subtype.ext hEq⟩⟩
  have hCont_eE : Continuous ⇑e_E :=
    (hContE.comp_continuous continuous_subtype_val (fun q => q.2)).subtype_mk _
  have hCont_eE_symm : Continuous ⇑e_E.symm :=
    hCont_eE.continuous_symm_of_equiv_compact_to_t2
  have hCont_ginv : Continuous (fun y : ↥Y_E => (e_E.symm y).1) :=
    continuous_subtype_val.comp hCont_eE_symm
  have heE_left : ∀ (q : R3) (hq : q ∈ closedCube3 1),
      (e_E.symm ⟨E_box₁ q, ⟨q, hq, rfl⟩⟩).1 = q :=
    fun q hq => congrArg Subtype.val (e_E.symm_apply_apply ⟨q, hq⟩)

  have hUC_ginv : UniformContinuous (fun y : ↥Y_E => (e_E.symm y).1) :=
    CompactSpace.uniformContinuous_of_continuous hCont_ginv
  obtain ⟨δ₅, hδ₅_pos, hδ₅_mod⟩ :=
    Metric.uniformContinuous_iff.mp hUC_ginv (1 / 16) (by norm_num)

  have hCont_cNorm : Continuous cubeNorm3 := by
    unfold cubeNorm3
    exact (((hCont_coord 0).abs.max (hCont_coord 1).abs).max (hCont_coord 2).abs)
  have hCont_lam : Continuous cut2adLam := by
    unfold cut2adLam
    exact continuous_const.max
      (continuous_const.min (continuous_const.mul (hCont_cNorm.sub continuous_const)))
  have hCont_unew : Continuous (fun q : R3 =>
      c₁ + σ_attach * (1 / 32 : ℝ) * min (3 / 4 - max (|q 0|) (|q 1|)) (|q 2| - 3 / 4)) :=
    continuous_const.add (continuous_const.mul
      ((continuous_const.sub ((hCont_coord 0).abs.max (hCont_coord 1).abs)).min
        ((hCont_coord 2).abs.sub continuous_const)))
  have hCont_u_ginv : Continuous (fun y : ↥Y_E => u_box (e_E.symm y).1) :=
    hCont_u.comp_continuous hCont_ginv (fun y => (e_E.symm y).2)
  let f_usurg : ↥Y_E → ℝ := fun y => cut2adUSurg c₁ σ_attach u_box (e_E.symm y).1
  have hCont_fusurg : Continuous f_usurg := by
    change Continuous (fun y : ↥Y_E =>
      (1 - cut2adLam (e_E.symm y).1) *
        (c₁ + σ_attach * (1 / 32 : ℝ) *
          min (3 / 4 - max (|(e_E.symm y).1 0|) (|(e_E.symm y).1 1|))
              (|(e_E.symm y).1 2| - 3 / 4)) +
      cut2adLam (e_E.symm y).1 * u_box (e_E.symm y).1)
    exact ((continuous_const.sub (hCont_lam.comp hCont_ginv)).mul
      (hCont_unew.comp hCont_ginv)).add
      ((hCont_lam.comp hCont_ginv).mul hCont_u_ginv)
  have hUC_fusurg : UniformContinuous f_usurg :=
    CompactSpace.uniformContinuous_of_continuous hCont_fusurg
  obtain ⟨δ₆, hδ₆_pos, hδ₆_mod⟩ :=
    Metric.uniformContinuous_iff.mp hUC_fusurg (1 / 16) (by norm_num)

  
  let M_min : ℝ := min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ δ₆))))
  have hM_pos : 0 < M_min :=
    lt_min hδ₁_pos (lt_min hδ₂_pos (lt_min hδ₃_pos (lt_min hδ₄_pos (lt_min hδ₅_pos hδ₆_pos))))
  let δ_surg : ℝ := (1 / 2 : ℝ) * M_min
  have hδ_surg_pos : 0 < δ_surg := by dsimp only [δ_surg]; linarith
  have hδ_le_M : δ_surg ≤ M_min := by dsimp only [δ_surg]; linarith
  have hδ_le1 : δ_surg ≤ δ₁ := le_trans hδ_le_M (min_le_left _ _)
  have hδ_le2 : δ_surg ≤ δ₂ :=
    le_trans hδ_le_M (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_le3 : δ_surg ≤ δ₃ :=
    le_trans hδ_le_M (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ_le4 : δ_surg ≤ δ₄ :=
    le_trans hδ_le_M (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hδ_le5 : δ_surg ≤ δ₅ :=
    le_trans hδ_le_M (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hδ_le6 : δ_surg ≤ δ₆ :=
    le_trans hδ_le_M (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))

  have hConj7 : ∀ q ∈ closedCube3 1, ∀ w ∈ K₁.bdryCarrier, δ_surg ≤ dist (E_box₁ q) w :=
    fun q hq w hw => le_trans hδ_le1 (hδ₁_sep (E_box₁ q) ⟨q, hq, rfl⟩ w hw)

  have hConj8 : ∀ w_act ∈ S_all ∪ (E_box₁ '' closedCube3 1),
      ∀ z_sh ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid,
        δ_surg ≤ dist (ι_K₁ w_act) z_sh :=
    fun w_act hw_act z_sh hz_sh =>
      le_trans hδ_le2 (hδ₂_sep (ι_K₁ w_act) ⟨w_act, hw_act, rfl⟩ z_sh hz_sh)

  have hConj9 : ∀ q ∈ closedCube3 (15 / 16),
      ∀ w ∈ K₁.carrier \ (E_box₁ '' openCube3 (31 / 32)),
        δ_surg ≤ dist (E_box₁ q) w :=
    fun q hq w hw => le_trans hδ_le3 (hδ₃_sep (E_box₁ q) ⟨q, hq, rfl⟩ w hw)

  have hConj10 : ∀ q ∈ closedCube3 1, 1 / 16 ≤ |u_box q - c₁| →
      ∀ w ∈ S_all, δ_surg ≤ dist (E_box₁ q) w :=
    fun q hq hdeep w hw => le_trans hδ_le4 (hδ₄_sep (E_box₁ q) ⟨q, ⟨hq, hdeep⟩, rfl⟩ w hw)

  have hConj11 : ∀ q₁ ∈ closedCube3 1, ∀ q₂ ∈ closedCube3 1,
      dist (E_box₁ q₁) (E_box₁ q₂) < δ_surg →
      (∀ i : Fin 3, |q₁ i - q₂ i| < 1 / 16) ∧
      |cut2adUSurg c₁ σ_attach u_box q₁ - cut2adUSurg c₁ σ_attach u_box q₂| < 1 / 16 := by
    intro q₁ hq₁ q₂ hq₂ hdist
    let y₁ : ↥Y_E := ⟨E_box₁ q₁, ⟨q₁, hq₁, rfl⟩⟩
    let y₂ : ↥Y_E := ⟨E_box₁ q₂, ⟨q₂, hq₂, rfl⟩⟩
    have hy_dist5 : dist y₁ y₂ < δ₅ := by
      rw [Subtype.dist_eq]
      exact lt_of_lt_of_le hdist hδ_le5
    have hy_dist6 : dist y₁ y₂ < δ₆ := by
      rw [Subtype.dist_eq]
      exact lt_of_lt_of_le hdist hδ_le6
    refine ⟨?_, ?_⟩
    · intro i
      have hq_lt : dist q₁ q₂ < 1 / 16 := by
        have h1 := hδ₅_mod hy_dist5
        simpa only [y₁, y₂, heE_left q₁ hq₁, heE_left q₂ hq₂] using h1
      rw [dist_eq_norm] at hq_lt
      have hcoord : |q₁ i - q₂ i| ≤ ‖q₁ - q₂‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (q₁ - q₂) i
      exact lt_of_le_of_lt hcoord hq_lt
    · have hf_lt : dist (f_usurg y₁) (f_usurg y₂) < 1 / 16 := hδ₆_mod hy_dist6
      rw [Real.dist_eq] at hf_lt
      simpa only [f_usurg, y₁, y₂, heE_left q₁ hq₁, heE_left q₂ hq₂] using hf_lt

  exact ⟨δ_surg, hδ_surg_pos, hConj2, hConj3, hConj4, hConj5,
    hConj6, hConj7, hConj8, hConj9, hConj10, hConj11⟩


theorem cut2adcf_poset_trapping_and_seam_dichotomy : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (σ_attach α_mid δ_surg : ℝ)
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (u_box : R3 → ℝ)
      (cells_E₁ : List PolyCell3)
      (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
      (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ →
      Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
        C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
      Cut2AD1ScaleAndCellSpec W₁₁ t₀ r₃ c₁ K₁ ι_K₁ X₀₁ σ_attach α_mid
        E_box₁ u_box cells_E₁ t_of_cell₁ δ_surg →
      Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
        r₂ r₃ v_r2_1 v_r3_1 δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
        M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref →
      Cut2ADCFPosetAndSeamSpec W₁₁ K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁
        δ_surg K' ι_K' ι_ref :=
by
  classical
  intro hArr W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
    ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
    M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
    hSlice₁ hIso₁ hScale hArrSpec

  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open : Set (Fin K₁.n → ℝ) :=
    E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let D_neg : Set (Fin K₁.n → ℝ) :=
    E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
  let D_pos : Set (Fin K₁.n → ℝ) :=
    E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
  let X₀_ref : Finset (Fin K'.n) := cut2adX0Ref K₁ X₀₁ K' ι_ref
  let X₀' : Finset (Fin K'.n) := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
  let tris_ref : List (Finset (Fin K'.n)) := fc1SurfTris K' X₀_ref
  let tris' : List (Finset (Fin K'.n)) := fc1SurfTris K' X₀'

  obtain ⟨_, _, _, _, _, hFC1_K1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hNo4_1, _⟩ := id hSlice₁
  have hCard4_1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1_K1.2.2.1

  obtain ⟨_, hShellDisj₁, hHandle₁, hPart_E₁, hCells_t₁, _⟩ := id hIso₁
  obtain ⟨_, _, _, _, _, _, _, _, hInj_Ebox, _, _, _, _, hEbox_Sall, _⟩ := id hHandle₁
  have hCellSub1 : ∀ H ∈ cells_E₁, ∀ q ∈ polyCellSet H, q ∈ closedCube3 1 := by
    intro H hH q hq
    rw [hPart_E₁.2.2]
    exact ⟨H, hH, hq⟩

  obtain ⟨hδ_pos, hCellInv, hSall_full, hAopen_rel, _, _, _, _, hSC3, _, _⟩ := id hScale

  obtain ⟨hFC1_K', _, _, hM1, hCoord_in_L, hHandle_in_L, _, _, hImgRef_K', _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hTfree_spec, hTets_dichot, _⟩ := id hArrSpec
  have hCard4' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := hFC1_K'.2.2.1

  have hR3SumApply : ∀ {α : Type} (s : Finset α) (f : α → R3) (i : Fin 3),
      (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
    intro α s f i
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]

  have hSingleMem : ∀ (N : ℕ) (s : Finset (Fin N)) (v : Fin N),
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N s := by
    intro N s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
    · have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hSimplexMono : ∀ (N : ℕ) (s₁ s₂ : Finset (Fin N)),
      s₁ ⊆ s₂ → zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro N s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩

  have hBaryDecomp : ∀ (N : ℕ) (s : Finset (Fin N)) (z : Fin N → ℝ),
      z ∈ zhSimplexCarrier N s →
      (∑ v ∈ s, z v = 1) ∧ z = ∑ v ∈ s, z v • Pi.single v (1 : ℝ) := by
    intro N s z hz
    have hsum : ∑ v ∈ s, z v = 1 := by
      rw [← hz.2.1]
      exact Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => hz.2.2 v hv)
    refine ⟨hsum, ?_⟩
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single j]
      · simp
      · intro v _ hvj
        simp [Pi.single_eq_of_ne (Ne.symm hvj)]
      · intro hnj; exact False.elim (hnj hj)
    · have h0 : ∑ v ∈ s, z v * (Pi.single v (1 : ℝ) : Fin N → ℝ) j = 0 := by
        refine Finset.sum_eq_zero (fun v hv => ?_)
        have hjv : j ≠ v := fun h => hj (h ▸ hv)
        simp [Pi.single_eq_of_ne hjv]
      rw [h0, hz.2.2 j hj]

  have hEmbedUnfold : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) (j : Fin K₁.n),
      zhStdTetEmbed K₁.n t u j =
        (1 - u 0 - u 1 - u 2) * (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
        u 0 * (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
        u 1 * (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
        u 2 * (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ) j := by
    intro t u j
    simp only [zhStdTetEmbed, zhTetBaryComb, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]

  have hEmbedSum1 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j = 1 := by
    intro t u
    have hsum1 : ∀ v : Fin K₁.n, ∑ j : Fin K₁.n, (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j = 1 :=
      fun v => by simp
    simp only [hEmbedUnfold, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
    ring

  have hEmbedMemSimp : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      u ∈ stdTetSet3 → zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    have hu3 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    refine ⟨fun j => ?_, hEmbedSum1 t u, fun j hj => ?_⟩
    · have hsingle_nonneg : ∀ v : Fin K₁.n, 0 ≤ (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j := by
        intro v
        by_cases hv : j = v
        · subst hv; simp
        · simp [Pi.single_eq_of_ne hv]
      rw [hEmbedUnfold]
      have h0 := mul_nonneg hu3 (hsingle_nonneg t.1)
      have h1 := mul_nonneg hu0 (hsingle_nonneg t.2.1)
      have h2 := mul_nonneg hu1 (hsingle_nonneg t.2.2.1)
      have h3 := mul_nonneg hu2 (hsingle_nonneg t.2.2.2)
      linarith
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hEmbedUnfold]
      simp [Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2.1,
        Pi.single_eq_of_ne hj.2.2.1, Pi.single_eq_of_ne hj.2.2.2]

  have hEmbedCard4 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (zhTetFinset t).card = 4 →
      (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
       t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2) ∧
      (∀ u : R3,
        zhStdTetEmbed K₁.n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
        zhStdTetEmbed K₁.n t u t.2.1 = u 0 ∧
        zhStdTetEmbed K₁.n t u t.2.2.1 = u 1 ∧
        zhStdTetEmbed K₁.n t u t.2.2.2 = u 2) ∧
      Function.Injective (zhStdTetEmbed K₁.n t) := by
    intro t hcard
    have hc3_le : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
      intro a b c
      calc ({a, b, c} : Finset (Fin K₁.n)).card
          ≤ ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le a {b, c}
        _ ≤ ({c} : Finset (Fin K₁.n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
        _ = 3 := by simp
    have hne01 : t.1 ≠ t.2.1 := by
      intro heq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      have hle := hc3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hcard] at hle; omega
    have hne02 : t.1 ≠ t.2.2.1 := by
      intro heq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      have hle := hc3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hcard] at hle; omega
    have hne03 : t.1 ≠ t.2.2.2 := by
      intro heq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      have hle := hc3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hcard] at hle; omega
    have hne12 : t.2.1 ≠ t.2.2.1 := by
      intro heq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      have hle := hc3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hcard] at hle; omega
    have hne13 : t.2.1 ≠ t.2.2.2 := by
      intro heq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      have hle := hc3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hcard] at hle; omega
    have hne23 : t.2.2.1 ≠ t.2.2.2 := by
      intro heq
      have hsub : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      have hle := hc3_le t.1 t.2.1 t.2.2.2
      rw [← hsub, hcard] at hle; omega
    have hcoords : ∀ u : R3,
        zhStdTetEmbed K₁.n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
        zhStdTetEmbed K₁.n t u t.2.1 = u 0 ∧
        zhStdTetEmbed K₁.n t u t.2.2.1 = u 1 ∧
        zhStdTetEmbed K₁.n t u t.2.2.2 = u 2 := by
      intro u
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [zhStdTetEmbed, zhTetBaryComb]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne02,
          Pi.single_eq_of_ne hne03]
      · dsimp only [zhStdTetEmbed, zhTetBaryComb]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne01),
          Pi.single_eq_of_ne hne12, Pi.single_eq_of_ne hne13]
      · dsimp only [zhStdTetEmbed, zhTetBaryComb]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne02),
          Pi.single_eq_of_ne (Ne.symm hne12), Pi.single_eq_of_ne hne23]
      · dsimp only [zhStdTetEmbed, zhTetBaryComb]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne03),
          Pi.single_eq_of_ne (Ne.symm hne13), Pi.single_eq_of_ne (Ne.symm hne23)]
    refine ⟨⟨hne01, hne02, hne03, hne12, hne13, hne23⟩, hcoords, ?_⟩
    intro u₁ u₂ heq
    have hc1 := hcoords u₁
    have hc2 := hcoords u₂
    ext i
    fin_cases i
    · change u₁ 0 = u₂ 0; rw [← hc1.2.1, ← hc2.2.1, heq]
    · change u₁ 1 = u₂ 1; rw [← hc1.2.2.1, ← hc2.2.2.1, heq]
    · change u₁ 2 = u₂ 2; rw [← hc1.2.2.2, ← hc2.2.2.2, heq]

  have hX0Ref_iff : ∀ v' : Fin K'.n, v' ∈ X₀_ref ↔ ι_ref (Pi.single v' 1) ∈ S_all := by
    intro v'
    dsimp only [X₀_ref, S_all, cut2adX0Ref]
    rw [Finset.mem_filter]
    simp

  have hX0Prime_iff : ∀ v' : Fin K'.n,
      v' ∈ X₀' ↔
        (ι_ref (Pi.single v' 1) ∈ S_all \ A_open ∨
         ι_ref (Pi.single v' 1) ∈ D_neg ∨
         ι_ref (Pi.single v' 1) ∈ D_pos) := by
    intro v'
    dsimp only [X₀', S_all, A_open, D_neg, D_pos, cut2adX0Prime]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Set.mem_diff, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro (hrem | ⟨q, ⟨hq1, hqxy, hqz | hqz⟩, hEq⟩)
      · exact Or.inl hrem
      · exact Or.inr (Or.inl ⟨q, ⟨hq1, hqxy, hqz⟩, hEq⟩)
      · exact Or.inr (Or.inr ⟨q, ⟨hq1, hqxy, hqz⟩, hEq⟩)
    · rintro (hrem | ⟨q, ⟨hq1, hqxy, hqz⟩, hEq⟩ | ⟨q, ⟨hq1, hqxy, hqz⟩, hEq⟩)
      · exact Or.inl hrem
      · exact Or.inr ⟨q, ⟨hq1, hqxy, Or.inl hqz⟩, hEq⟩
      · exact Or.inr ⟨q, ⟨hq1, hqxy, Or.inr hqz⟩, hEq⟩

  have hDneg_sub_cube1 : D_neg ⊆ E_box₁ '' closedCube3 1 := by
    rintro w ⟨q, ⟨hq1, _, _⟩, rfl⟩
    exact ⟨q, hq1, rfl⟩

  have hDpos_sub_cube1 : D_pos ⊆ E_box₁ '' closedCube3 1 := by
    rintro w ⟨q, ⟨hq1, _, _⟩, rfl⟩
    exact ⟨q, hq1, rfl⟩

  have hX0_act : ∀ v' : Fin K'.n,
      v' ∈ X₀_ref ∪ X₀' → ι_ref (Pi.single v' 1) ∈ S_all ∪ (E_box₁ '' closedCube3 1) := by
    intro v' hv'
    rcases Finset.mem_union.mp hv' with href | hprime
    · exact Or.inl ((hX0Ref_iff v').mp href)
    · rcases (hX0Prime_iff v').mp hprime with hrem | hdn | hdp
      · exact Or.inl hrem.1
      · exact Or.inr (hDneg_sub_cube1 hdn)
      · exact Or.inr (hDpos_sub_cube1 hdp)

  
  have hActiveIso : ∀ t' ∈ K'.tets,
      (∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_box₁ '' closedCube3 1)) →
      (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg ∧
        dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_surg) ∧
      ∃ t ∈ K₁.tets,
        HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) ∧
        ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc := by
    intro t' ht' ⟨z₀, hz₀, hw₀_act⟩
    rcases hTets_dichot t' ht' with ⟨hDist, t, ht_free, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ |
        ⟨t, ht_K1, hShell_ne, hSub_t⟩
    · have ht_K1 : t ∈ K₁.tets := (List.mem_filter.mp ht_free).1
      have hGrid_t : HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) :=
        (hTfree_spec t ht_free).1
      exact ⟨hDist, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩
    · exfalso
      have hw₀_t : ι_ref z₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := hSub_t ⟨z₀, hz₀, rfl⟩
      have hw₀_carr : ι_ref z₀ ∈ K₁.carrier := ⟨t, ht_K1, hw₀_t⟩
      obtain ⟨hDisj_X01, hDisj_Ebox⟩ := hShellDisj₁ t ht_K1 hShell_ne
      rcases hw₀_act with hw₀_S | hw₀_E
      · have hzero_out : ∀ j : Fin K₁.n, j ∉ X₀₁ → ι_ref z₀ j = 0 :=
          (hSall_full (ι_ref z₀) hw₀_carr).mp hw₀_S
        have hzero_all : ∀ j : Fin K₁.n, ι_ref z₀ j = 0 := by
          intro j
          by_cases hj : j ∈ zhTetFinset t
          · exact hzero_out j (Finset.disjoint_left.mp hDisj_X01 hj)
          · exact hw₀_t.2.2 j hj
        have hsum0 : ∑ j : Fin K₁.n, ι_ref z₀ j = 0 :=
          Finset.sum_eq_zero (fun j _ => hzero_all j)
        linarith [hw₀_t.2.1]
      · exact Set.disjoint_left.mp hDisj_Ebox hw₀_t hw₀_E

  
  have hConvDist : ∀ (T : Finset (Fin K'.n)) (z : Fin K'.n → ℝ) (w_ref : Fin K₁.n → ℝ),
      z ∈ zhSimplexCarrier K'.n T →
      (∀ u ∈ T, ‖ι_ref (Pi.single u 1) - w_ref‖ < δ_surg) →
      ‖ι_ref z - w_ref‖ < δ_surg := by
    intro T z w_ref hz hbound
    obtain ⟨hsum_z, hz_eq⟩ := hBaryDecomp K'.n T z hz
    have hex_pos : ∃ u_star ∈ T, 0 < z u_star := by
      by_contra hall
      push_neg at hall
      have hzero : ∀ u ∈ T, z u = 0 := fun u hu => le_antisymm (hall u hu) (hz.1 u)
      have hs0 : ∑ u ∈ T, z u = 0 := Finset.sum_eq_zero hzero
      linarith
    have hdiff : ι_ref z - w_ref = ∑ u ∈ T, z u • (ι_ref (Pi.single u 1) - w_ref) := by
      have hmap : ι_ref z = ∑ u ∈ T, z u • ι_ref (Pi.single u 1) := by
        conv_lhs => rw [hz_eq]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun u _ => map_smul ι_ref (z u) (Pi.single u 1))
      have hw_sum : w_ref = ∑ u ∈ T, z u • w_ref := by
        rw [← Finset.sum_smul, hsum_z, one_smul]
      conv_lhs => rw [hmap, hw_sum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun u _ => (smul_sub (z u) _ _).symm)
    rw [hdiff]
    calc ‖∑ u ∈ T, z u • (ι_ref (Pi.single u 1) - w_ref)‖
        ≤ ∑ u ∈ T, ‖z u • (ι_ref (Pi.single u 1) - w_ref)‖ := norm_sum_le _ _
      _ = ∑ u ∈ T, z u * ‖ι_ref (Pi.single u 1) - w_ref‖ := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [norm_smul, Real.norm_of_nonneg (hz.1 u)]
      _ < ∑ u ∈ T, z u * δ_surg := by
          refine Finset.sum_lt_sum ?_ ?_
          · intro u hu
            exact mul_le_mul_of_nonneg_left (le_of_lt (hbound u hu)) (hz.1 u)
          · rcases hex_pos with ⟨u_star, hu_star, hpos_star⟩
            exact ⟨u_star, hu_star, mul_lt_mul_of_pos_left (hbound u_star hu_star) hpos_star⟩
      _ = δ_surg := by rw [← Finset.sum_mul, hsum_z, one_mul]

  have hBridge15 : ∀ t' ∈ K'.tets,
      (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
        (E_box₁ '' closedCube3 (15 / 16))).Nonempty →
      (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
      (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), ι_ref z ∈ E_box₁ '' closedCube3 1) := by
    intro t' ht' ⟨w₀, ⟨z₀, hz₀, hzw₀⟩, ⟨q₀, hq₀_15, hqw₀⟩⟩
    have hq₀_1 : q₀ ∈ closedCube3 1 := fun i => le_trans (hq₀_15 i) (by norm_num)
    have hex_act : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_box₁ '' closedCube3 1) :=
      ⟨z₀, hz₀, Or.inr ⟨q₀, hq₀_1, hqw₀.trans hzw₀.symm⟩⟩
    have hDistBoth := (hActiveIso t' ht' hex_act).1
    have hDistRef : ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg :=
      fun u hu v hv => (hDistBoth u hu v hv).1
    refine ⟨hDistRef, ?_⟩
    intro z hz
    have hv_to_z0 : ∀ v ∈ zhTetFinset t', ‖ι_ref (Pi.single v 1) - ι_ref z₀‖ < δ_surg := by
      intro v hv
      rw [norm_sub_rev]
      exact hConvDist (zhTetFinset t') z₀ (ι_ref (Pi.single v 1)) hz₀
        (fun u hu => by rw [← dist_eq_norm]; exact hDistRef u hu v hv)
    have hz_to_z0 : dist (E_box₁ q₀) (ι_ref z) < δ_surg := by
      rw [hqw₀, ← hzw₀, dist_comm, dist_eq_norm]
      exact hConvDist (zhTetFinset t') z (ι_ref z₀) hz hv_to_z0
    have hz_carr' : z ∈ K'.carrier := ⟨t', ht', hz⟩
    have hw_carr1 : ι_ref z ∈ K₁.carrier := by
      rw [← hImgRef_K']
      exact ⟨z, hz_carr', rfl⟩
    have hw_in31 : ι_ref z ∈ E_box₁ '' openCube3 (31 / 32) := by
      by_contra hnot
      have hge := hSC3 q₀ hq₀_15 (ι_ref z) ⟨hw_carr1, hnot⟩
      linarith
    rcases hw_in31 with ⟨q, hq31, hEq⟩
    exact ⟨q, fun i => le_trans (le_of_lt (hq31 i)) (by norm_num), hEq⟩

  
  have hPtSignIff : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      let p := planes[i.val]'i.isLt
      (arrPtSign planes x i = 0 ↔ inner ℝ p.1 x < p.2) ∧
      (arrPtSign planes x i = 1 ↔ inner ℝ p.1 x = p.2) ∧
      (arrPtSign planes x i = 2 ↔ p.2 < inner ℝ p.1 x) := by
    intro planes x i
    dsimp only [arrPtSign]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with hlt heq
      · simp [hlt]
      · exact ⟨fun h => absurd h (by decide), fun h => False.elim (hlt h)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => False.elim (hlt h)⟩
    · split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => False.elim (ne_of_lt hlt h)⟩
      · simp [heq]
      · exact ⟨fun h => absurd h (by decide), fun h => False.elim (heq h)⟩
    · split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => False.elim (lt_asymm hlt h)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => False.elim (ne_of_gt h heq)⟩
      · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), fun _ => rfl⟩

  
  have hEvalPull : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (α : Fin K₁.n → ℝ) (u : R3),
      zhRefEvalLin α (zhStdTetEmbed K₁.n t u) =
        inner ℝ (zhRefPullPlane t α).1 u - (zhRefPullPlane t α).2 := by
    intro t α u
    have hsingle_eval : ∀ v : Fin K₁.n,
        ∑ j : Fin K₁.n, α j * (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j = α v := by
      intro v
      rw [Finset.sum_eq_single v]
      · simp
      · intro j _ hjv; simp [Pi.single_eq_of_ne hjv]
      · intro hnv; exact False.elim (hnv (Finset.mem_univ v))
    have hL : zhRefEvalLin α (zhStdTetEmbed K₁.n t u) =
        (1 - u 0 - u 1 - u 2) * α t.1 + u 0 * α t.2.1 + u 1 * α t.2.2.1 + u 2 * α t.2.2.2 := by
      dsimp only [zhRefEvalLin]
      simp only [hEmbedUnfold, mul_add, Finset.sum_add_distrib]
      have hmul_comm : ∀ (c : ℝ) (v : Fin K₁.n),
          ∑ j : Fin K₁.n, α j * (c * (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j) = c * α v := by
        intro c v
        calc ∑ j : Fin K₁.n, α j * (c * (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j)
            = ∑ j : Fin K₁.n, c * (α j * (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j) :=
              Finset.sum_congr rfl (fun j _ => by ring)
          _ = c * ∑ j : Fin K₁.n, α j * (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j :=
              (Finset.mul_sum _ _ _).symm
          _ = c * α v := by rw [hsingle_eval v]
      rw [hmul_comm, hmul_comm, hmul_comm, hmul_comm]
    rw [hL]
    dsimp only [zhRefPullPlane]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  
  have hSignTrans : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (α : Fin K₁.n → ℝ), α ∈ ℒ →
      let planes_t := zhRefTetPlanes M_grid ℒ t
      ∀ τ : ArrSign planes_t.length,
        (∀ u₀ ∈ arrRelInt planes_t 2 τ, ∀ u₁ ∈ arrRelInt planes_t 2 τ,
          (zhRefEvalLin α (zhStdTetEmbed K₁.n t u₀) < 0 ↔
            zhRefEvalLin α (zhStdTetEmbed K₁.n t u₁) < 0) ∧
          (0 < zhRefEvalLin α (zhStdTetEmbed K₁.n t u₀) ↔
            0 < zhRefEvalLin α (zhStdTetEmbed K₁.n t u₁))) ∧
        (∀ u₀ ∈ arrRelInt planes_t 2 τ, ∀ u ∈ arrClosedFace planes_t 2 τ,
          (zhRefEvalLin α (zhStdTetEmbed K₁.n t u₀) ≤ 0 →
            zhRefEvalLin α (zhStdTetEmbed K₁.n t u) ≤ 0) ∧
          (0 ≤ zhRefEvalLin α (zhStdTetEmbed K₁.n t u₀) →
            0 ≤ zhRefEvalLin α (zhStdTetEmbed K₁.n t u))) := by
    intro t α hα planes_t τ
    let p := zhRefPullPlane t α
    by_cases hp0 : p.1 = 0
    · have hconst : ∀ u : R3, zhRefEvalLin α (zhStdTetEmbed K₁.n t u) = -p.2 := by
        intro u
        rw [hEvalPull t α u]
        change inner ℝ p.1 u - p.2 = -p.2
        rw [hp0, inner_zero_left, zero_sub]
      refine ⟨fun u₀ _ u₁ _ => ?_, fun u₀ _ u _ => ?_⟩
      · rw [hconst u₀, hconst u₁]; exact ⟨Iff.rfl, Iff.rfl⟩
      · rw [hconst u₀, hconst u]; exact ⟨id, id⟩
    · have hp_mem : p ∈ planes_t := by
        dsimp only [planes_t, zhRefTetPlanes]
        refine List.mem_append_right _ ?_
        rw [List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨α, hα, rfl⟩, by simp [hp0]⟩
      obtain ⟨idx, hidx, hp_idx⟩ := List.mem_iff_getElem.mp hp_mem
      let i : Fin planes_t.length := ⟨idx, hidx⟩
      have hi_eq : planes_t[i.val]'i.isLt = p := hp_idx
      refine ⟨fun u₀ hu₀ u₁ hu₁ => ?_, fun u₀ hu₀ u hu => ?_⟩
      · have hs0 : arrPtSign planes_t u₀ i = τ i := congrFun hu₀.2 i
        have hs1 : arrPtSign planes_t u₁ i = τ i := congrFun hu₁.2 i
        have hiff0 := hPtSignIff planes_t u₀ i
        have hiff1 := hPtSignIff planes_t u₁ i
        dsimp only at hiff0 hiff1
        rw [hi_eq] at hiff0 hiff1
        rw [hEvalPull t α u₀, hEvalPull t α u₁]
        change (inner ℝ p.1 u₀ - p.2 < 0 ↔ inner ℝ p.1 u₁ - p.2 < 0) ∧
               (0 < inner ℝ p.1 u₀ - p.2 ↔ 0 < inner ℝ p.1 u₁ - p.2)
        have hlt_iff : inner ℝ p.1 u₀ < p.2 ↔ inner ℝ p.1 u₁ < p.2 := by
          rw [← hiff0.1, hs0, ← hs1, hiff1.1]
        have hgt_iff : p.2 < inner ℝ p.1 u₀ ↔ p.2 < inner ℝ p.1 u₁ := by
          rw [← hiff0.2.2, hs0, ← hs1, hiff1.2.2]
        exact ⟨⟨fun h => by have := hlt_iff.mp (by linarith); linarith,
                fun h => by have := hlt_iff.mpr (by linarith); linarith⟩,
               ⟨fun h => by have := hgt_iff.mp (by linarith); linarith,
                fun h => by have := hgt_iff.mpr (by linarith); linarith⟩⟩
      · have hs0 : arrPtSign planes_t u₀ i = τ i := congrFun hu₀.2 i
        have hiff0 := hPtSignIff planes_t u₀ i
        dsimp only at hiff0
        rw [hi_eq] at hiff0
        have hcf := hu.2 i
        dsimp only at hcf
        rw [hi_eq] at hcf
        rw [hEvalPull t α u₀, hEvalPull t α u]
        change (inner ℝ p.1 u₀ - p.2 ≤ 0 → inner ℝ p.1 u - p.2 ≤ 0) ∧
               (0 ≤ inner ℝ p.1 u₀ - p.2 → 0 ≤ inner ℝ p.1 u - p.2)
        refine ⟨fun hle => ?_, fun hge => ?_⟩
        · have htau_ne2 : τ i ≠ 2 := by
            intro h2
            have hgt : p.2 < inner ℝ p.1 u₀ := hiff0.2.2.mp (hs0.trans h2)
            linarith
          linarith [hcf.1 htau_ne2]
        · have htau_ne0 : τ i ≠ 0 := by
            intro h0
            have hlt : inner ℝ p.1 u₀ < p.2 := hiff0.1.mp (hs0.trans h0)
            linarith
          linarith [hcf.2 htau_ne0]

  
  have hCoordTrans : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length)
      (u₀ : R3), u₀ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ →
      ∀ u ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ, ∀ j : Fin K₁.n,
        (0 ≤ zhStdTetEmbed K₁.n t u₀ j → 0 ≤ zhStdTetEmbed K₁.n t u j) ∧
        (zhStdTetEmbed K₁.n t u₀ j = 0 → zhStdTetEmbed K₁.n t u j = 0) := by
    intro t τ u₀ hu₀ u hu j
    have hM_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1)
    let α_j : Fin K₁.n → ℝ := fun m => (if m = j then (M_grid : ℝ) else 0) - ((0 : ℕ) : ℝ)
    have hα_j_mem : α_j ∈ ℒ := by
      apply hCoord_in_L
      dsimp only [zhRefCoordFuncs]
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, ?_⟩
      rw [List.mem_map]
      exact ⟨0, List.mem_range.mpr (Nat.zero_lt_succ M_grid), rfl⟩
    have hα_eval : ∀ w : Fin K₁.n → ℝ, zhRefEvalLin α_j w = (M_grid : ℝ) * w j := by
      intro w
      dsimp only [zhRefEvalLin, α_j]
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj; simp [hmj]
      · intro hnj; exact False.elim (hnj (Finset.mem_univ j))
    have htr := (hSignTrans t α_j hα_j_mem τ).2 u₀ hu₀ u hu
    rw [hα_eval, hα_eval] at htr
    refine ⟨fun hnonneg => ?_, fun hzero => ?_⟩
    · have h1 : 0 ≤ (M_grid : ℝ) * zhStdTetEmbed K₁.n t u j :=
        htr.2 (mul_nonneg (le_of_lt hM_pos) hnonneg)
      nlinarith
    · have hle : (M_grid : ℝ) * zhStdTetEmbed K₁.n t u j ≤ 0 := by
        apply htr.1; rw [hzero, mul_zero]
      have hge : 0 ≤ (M_grid : ℝ) * zhStdTetEmbed K₁.n t u j := by
        apply htr.2; rw [hzero, mul_zero]
      have heq0 : (M_grid : ℝ) * zhStdTetEmbed K₁.n t u j = 0 := le_antisymm hle hge
      rcases mul_eq_zero.mp heq0 with hM0 | hj0
      · exfalso; linarith
      · exact hj0

  
  have hFlagSub : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht_K1 : t ∈ K₁.tets)
      (hGrid_t : HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid))
      (emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n)
      (s_loc : Fin (zhRefTetComb M_grid ℒ t).n × Fin (zhRefTetComb M_grid ℒ t).n ×
               Fin (zhRefTetComb M_grid ℒ t).n × Fin (zhRefTetComb M_grid ℒ t).n),
      Function.Injective emb_t →
      (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
        ι_ref (Pi.single (emb_t v) 1) =
          zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) →
      s_loc ∈ (zhRefTetComb M_grid ℒ t).tets →
      ∀ s' : Finset (Fin K'.n),
        s' ⊆ zhTetFinset (zhRefMapTet4 emb_t s_loc) →
        s'.Nonempty →
        let planes_t := zhRefTetPlanes M_grid ℒ t
        let t' := zhRefMapTet4 emb_t s_loc
        ∃ v_max ∈ s', ∃ τ_max ∈ arrRealizable planes_t 2,
          arrBary planes_t 2 τ_max ∈ arrRelInt planes_t 2 τ_max ∧
          arrClosedFace planes_t 2 τ_max ⊆ stdTetSet3 ∧
          zhStdTetEmbed K₁.n t '' arrClosedFace planes_t 2 τ_max ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t) ∧
          ι_ref (Pi.single v_max 1) = zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_max) ∧
          ι_ref '' zhSimplexCarrier K'.n s' ⊆
            zhStdTetEmbed K₁.n t '' arrClosedFace planes_t 2 τ_max ∧
          (∀ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) →
            ∃ u_z ∈ arrRelInt planes_t 2 τ_max, ι_ref z = zhStdTetEmbed K₁.n t u_z) ∧
          (s' = zhTetFinset t' →
            arrRank planes_t τ_max = 3 ∧
            ∀ f' : Finset (Fin K'.n), f' ⊆ zhTetFinset t' → v_max ∈ f' →
              ∀ z_f ∈ zhSimplexCarrier K'.n f', (∀ v ∈ f', 0 < z_f v) →
                ∃ u_f ∈ arrRelInt planes_t 2 τ_max, ι_ref z_f = zhStdTetEmbed K₁.n t u_f) := by
    intro t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc s' hs'_sub hs'_ne planes_t t'
    dsimp only [zhRefTetComb] at emb_t s_loc hInj_emb hPos_emb hs_loc hs'_sub t'
    have hArr_t := hArr planes_t 2 (2 * M_grid) hGrid_t
    obtain ⟨hLe_refl, hLe_trans, _, _, _, hSubFace_iff, hFace_conv, _, _, hBary_clos,
      _, _, _, _, _, _, _, _, _, _, hCombMan_spec⟩ := id hArr_t

    
    have hHalfSeg : ∀ (τ : ArrSign planes_t.length) (x₁ x₂ : R3) (lam : ℝ),
        x₁ ∈ arrClosedFace planes_t 2 τ →
        x₂ ∈ arrRelInt planes_t 2 τ →
        0 < lam → lam ≤ 1 →
        (1 - lam) • x₁ + lam • x₂ ∈ arrRelInt planes_t 2 τ := by
      intro τ x₁ x₂ lam hx₁ hx₂ hlam_pos hlam_le
      have h1lam : 0 ≤ 1 - lam := by linarith
      refine ⟨fun j => ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |(1 - lam) * x₁ j + lam * x₂ j|
            ≤ |(1 - lam) * x₁ j| + |lam * x₂ j| := abs_add_le _ _
          _ = (1 - lam) * |x₁ j| + lam * |x₂ j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1lam, abs_of_nonneg (le_of_lt hlam_pos)]
          _ ≤ (1 - lam) * 2 + lam * 2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx₁.1 j) h1lam)
                (mul_le_mul_of_nonneg_left (hx₂.1 j) (le_of_lt hlam_pos))
          _ = 2 := by ring
      · funext i
        let p := planes_t[i.val]'i.isLt
        have hx₂_i : arrPtSign planes_t x₂ i = τ i := congrFun hx₂.2 i
        have hiff_x₂ := hPtSignIff planes_t x₂ i
        have hiff_y := hPtSignIff planes_t ((1 - lam) • x₁ + lam • x₂) i
        dsimp only at hiff_x₂ hiff_y
        have hcf_i := hx₁.2 i
        dsimp only at hcf_i
        have hinner_y : inner ℝ p.1 ((1 - lam) • x₁ + lam • x₂) =
            (1 - lam) * inner ℝ p.1 x₁ + lam * inner ℝ p.1 x₂ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        rcases lt_trichotomy (inner ℝ p.1 x₂) p.2 with hlt | heq | hgt
        · have htau0 : τ i = 0 := hx₂_i.symm.trans (hiff_x₂.1.mpr hlt)
          have hx₁_le : inner ℝ p.1 x₁ ≤ p.2 := hcf_i.1 (by rw [htau0]; decide)
          rw [htau0]
          exact hiff_y.1.mpr (by change inner ℝ p.1 _ < p.2; rw [hinner_y]; nlinarith)
        · have htau1 : τ i = 1 := hx₂_i.symm.trans (hiff_x₂.2.1.mpr heq)
          have hx₁_le : inner ℝ p.1 x₁ ≤ p.2 := hcf_i.1 (by rw [htau1]; decide)
          have hx₁_ge : p.2 ≤ inner ℝ p.1 x₁ := hcf_i.2 (by rw [htau1]; decide)
          have hx₁_eq : inner ℝ p.1 x₁ = p.2 := le_antisymm hx₁_le hx₁_ge
          rw [htau1]
          exact hiff_y.2.1.mpr (by change inner ℝ p.1 _ = p.2; rw [hinner_y, hx₁_eq, heq]; ring)
        · have htau2 : τ i = 2 := hx₂_i.symm.trans (hiff_x₂.2.2.mpr hgt)
          have hx₁_ge : p.2 ≤ inner ℝ p.1 x₁ := hcf_i.2 (by rw [htau2]; decide)
          rw [htau2]
          exact hiff_y.2.2.mpr (by change p.2 < inner ℝ p.1 _; rw [hinner_y]; nlinarith)

    
    let ch_t := zhRefTetChambers M_grid ℒ t
    let K_t := arrBuildCombMan3 planes_t 2 ch_t
    have hs_loc' : s_loc ∈ K_t.tets := hs_loc
    have hch_ne : ch_t.Nonempty := by
      have hm : s_loc ∈ (arrBuildCombMan3 planes_t 2 ch_t).tets := hs_loc
      dsimp only [arrBuildCombMan3] at hm
      rcases List.mem_map.mp hm with ⟨⟨F₀, hF₀⟩, _, _⟩
      unfold arrFlags at hF₀
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hF₀
      exact ⟨F₀.2.2.2, hF₀.2.2.2.2.1⟩
    have hch_mem : ∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ stdTetSet3 := by
      intro τ hτ
      dsimp only [ch_t, zhRefTetChambers] at hτ
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hτ
      exact ⟨hτ.1, hτ.2.1, hτ.2.2⟩
    have hComb := hCombMan_spec ch_t hch_ne (fun τ hτ => ⟨(hch_mem τ hτ).1, (hch_mem τ hτ).2.1⟩)
    obtain ⟨_, _, _, hPos_vertOf, _, _, _, _, _, _, _, _, hTet_iff, _⟩ := hComb
    have hmem_map : tetFinset s_loc ∈ K_t.tets.map tetFinset :=
      List.mem_map.mpr ⟨s_loc, hs_loc', rfl⟩
    obtain ⟨_, F, hF_mem, hImg_F⟩ := (hTet_iff (tetFinset s_loc)).mp hmem_map
    unfold arrFlags at hF_mem
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hF_mem
    obtain ⟨hF0_real, hF1_real, hF2_real, hF3_ch, hRk0, hRk1, hRk2, hRk3,
      hLe01, hLe12, hLe23⟩ := hF_mem.2
    obtain ⟨hF3_real, _, hF3_bary_tet⟩ := hch_mem F.2.2.2 hF3_ch

    
    obtain ⟨_, hCoords_t, _⟩ := hEmbedCard4 t (hCard4_1 t ht_K1)
    have hF3_sub_tet : arrClosedFace planes_t 2 F.2.2.2 ⊆ stdTetSet3 := by
      intro u hu
      have hb3_rel : arrBary planes_t 2 F.2.2.2 ∈ arrRelInt planes_t 2 F.2.2.2 :=
        (hBary_clos F.2.2.2 hF3_real).2.2.1
      rcases hF3_bary_tet with ⟨hb0, hb1, hb2, hbsum⟩
      have hc_b := hCoords_t (arrBary planes_t 2 F.2.2.2)
      have hc_u := hCoords_t u
      have ht1_nn : 0 ≤ zhStdTetEmbed K₁.n t u t.1 :=
        (hCoordTrans t F.2.2.2 _ hb3_rel u hu t.1).1 (by rw [hc_b.1]; linarith)
      have ht2_nn : 0 ≤ zhStdTetEmbed K₁.n t u t.2.1 :=
        (hCoordTrans t F.2.2.2 _ hb3_rel u hu t.2.1).1 (by rw [hc_b.2.1]; exact hb0)
      have ht3_nn : 0 ≤ zhStdTetEmbed K₁.n t u t.2.2.1 :=
        (hCoordTrans t F.2.2.2 _ hb3_rel u hu t.2.2.1).1 (by rw [hc_b.2.2.1]; exact hb1)
      have ht4_nn : 0 ≤ zhStdTetEmbed K₁.n t u t.2.2.2 :=
        (hCoordTrans t F.2.2.2 _ hb3_rel u hu t.2.2.2).1 (by rw [hc_b.2.2.2]; exact hb2)
      rw [hc_u.1] at ht1_nn
      rw [hc_u.2.1] at ht2_nn
      rw [hc_u.2.2.1] at ht3_nn
      rw [hc_u.2.2.2] at ht4_nn
      exact ⟨ht2_nn, ht3_nn, ht4_nn, by linarith⟩

    have hLe02 : arrSignLe F.1 F.2.2.1 := hLe_trans F.1 F.2.1 F.2.2.1 hLe01 hLe12
    have hLe03 : arrSignLe F.1 F.2.2.2 := hLe_trans F.1 F.2.2.1 F.2.2.2 hLe02 hLe23
    have hLe13 : arrSignLe F.2.1 F.2.2.2 := hLe_trans F.2.1 F.2.2.1 F.2.2.2 hLe12 hLe23

    have hFlagMemProps : ∀ u ∈ tetFinset s_loc,
        let σ := arrVertOf planes_t 2 ch_t u
        σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) ∧
        σ ∈ arrRealizable planes_t 2 ∧
        arrSignLe σ F.2.2.2 := by
      intro u hu
      have hmem_F : arrVertOf planes_t 2 ch_t u ∈
          ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
        rw [← hImg_F]
        exact Finset.mem_image_of_mem _ hu
      refine ⟨hmem_F, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_F
        rcases hmem_F with h0 | h1 | h2 | h3
        · rwa [h0]
        · rwa [h1]
        · rwa [h2]
        · rwa [h3]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_F
        rcases hmem_F with h0 | h1 | h2 | h3
        · rw [h0]; exact hLe03
        · rw [h1]; exact hLe13
        · rw [h2]; exact hLe23
        · rw [h3]; exact hLe_refl F.2.2.2

    have hRankImpLe : ∀ σ_a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)),
        ∀ σ_b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)),
        arrRank planes_t σ_a ≤ arrRank planes_t σ_b → arrSignLe σ_a σ_b := by
      intro σ_a ha σ_b hb hrk
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact hLe_refl _
      · exact hLe01
      · exact hLe02
      · exact hLe03
      · exfalso; rw [hRk1, hRk0] at hrk; omega
      · exact hLe_refl _
      · exact hLe12
      · exact hLe13
      · exfalso; rw [hRk2, hRk0] at hrk; omega
      · exfalso; rw [hRk2, hRk1] at hrk; omega
      · exact hLe_refl _
      · exact hLe23
      · exfalso; rw [hRk3, hRk0] at hrk; omega
      · exfalso; rw [hRk3, hRk1] at hrk; omega
      · exfalso; rw [hRk3, hRk2] at hrk; omega
      · exact hLe_refl _

    have ht'_finset : zhTetFinset t' = (tetFinset s_loc).image emb_t := by
      ext v
      simp [t', zhTetFinset, tetFinset, zhRefMapTet4]

    have hEmbBary : ∀ u : Fin K_t.n,
        ι_ref (Pi.single (emb_t u) 1) =
          zhStdTetEmbed K₁.n t (arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)) :=
      fun u => Eq.trans (hPos_emb u) (congrArg (zhStdTetEmbed K₁.n t) (hPos_vertOf u).2)

    
    have hSubLand : ∀ (S_loc : Finset (Fin K_t.n)) (u_star : Fin K_t.n),
        S_loc ⊆ tetFinset s_loc →
        u_star ∈ S_loc →
        (∀ u ∈ S_loc, arrSignLe (arrVertOf planes_t 2 ch_t u) (arrVertOf planes_t 2 ch_t u_star)) →
        let τ_star := arrVertOf planes_t 2 ch_t u_star
        let S' := S_loc.image emb_t
        ∀ z ∈ zhSimplexCarrier K'.n S',
          ∃ u_z ∈ arrClosedFace planes_t 2 τ_star,
            ι_ref z = zhStdTetEmbed K₁.n t u_z ∧
            ((∀ v ∈ S', 0 < z v) → u_z ∈ arrRelInt planes_t 2 τ_star) := by
      intro S_loc u_star hS_sub hu_star hAllLe τ_star S' z hz
      have hτ_star_real : τ_star ∈ arrRealizable planes_t 2 :=
        (hFlagMemProps u_star (hS_sub hu_star)).2.1
      have hConv_τ_star : Convex ℝ (arrClosedFace planes_t 2 τ_star) :=
        (hFace_conv τ_star hτ_star_real).2.2.1
      have hbary_in_face : ∀ u ∈ S_loc,
          arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) ∈ arrClosedFace planes_t 2 τ_star := by
        intro u hu
        have hσ_real : arrVertOf planes_t 2 ch_t u ∈ arrRealizable planes_t 2 :=
          (hFlagMemProps u (hS_sub hu)).2.1
        have hb_rel : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) ∈
            arrRelInt planes_t 2 (arrVertOf planes_t 2 ch_t u) :=
          (hBary_clos _ hσ_real).2.2.1
        have hb_cl : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) ∈
            arrClosedFace planes_t 2 (arrVertOf planes_t 2 ch_t u) := by
          rw [(hBary_clos _ hσ_real).2.2.2]
          exact subset_closure hb_rel
        exact (hSubFace_iff _ hσ_real _ hτ_star_real).mpr (hAllLe u hu) hb_cl
      obtain ⟨hsum_S', hz_eq⟩ := hBaryDecomp K'.n S' z hz
      have hsum_loc : ∑ u ∈ S_loc, z (emb_t u) = 1 := by
        rw [← Finset.sum_image (fun a _ b _ h => hInj_emb h)]
        exact hsum_S'
      let u_z : R3 := ∑ u ∈ S_loc, z (emb_t u) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)
      have hu_z_face : u_z ∈ arrClosedFace planes_t 2 τ_star :=
        hConv_τ_star.sum_mem (fun u _ => hz.1 (emb_t u)) hsum_loc hbary_in_face
      have hι_z : ι_ref z = zhStdTetEmbed K₁.n t u_z := by
        have hz_loc : z = ∑ u ∈ S_loc, z (emb_t u) • Pi.single (emb_t u) (1 : ℝ) := by
          conv_lhs => rw [hz_eq]
          exact Finset.sum_image (fun a _ b _ h => hInj_emb h)
        have hmap1 : ι_ref z =
            ∑ u ∈ S_loc, z (emb_t u) •
              zhStdTetEmbed K₁.n t (arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)) := by
          conv_lhs => rw [hz_loc]
          rw [map_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [map_smul, hEmbBary u]
        rw [hmap1]
        ext j
        rw [Finset.sum_apply, hEmbedUnfold]
        dsimp only [u_z]
        rw [hR3SumApply S_loc _ 0, hR3SumApply S_loc _ 1, hR3SumApply S_loc _ 2]
        simp only [hEmbedUnfold, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ u ∈ S_loc, z (emb_t u) *
              ((1 - arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 0 -
                arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 1 -
                arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 2) *
                  (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
               arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 0 *
                  (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
               arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 1 *
                  (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
               arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 2 *
                  (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ) j)
            = (∑ u ∈ S_loc, z (emb_t u)) * (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j -
              (∑ u ∈ S_loc, z (emb_t u) * arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 0) *
                (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j -
              (∑ u ∈ S_loc, z (emb_t u) * arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 1) *
                (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j -
              (∑ u ∈ S_loc, z (emb_t u) * arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 2) *
                (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
              (∑ u ∈ S_loc, z (emb_t u) * arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 0) *
                (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
              (∑ u ∈ S_loc, z (emb_t u) * arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 1) *
                (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
              (∑ u ∈ S_loc, z (emb_t u) * arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) 2) *
                (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ) j := by
              simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun u _ => by ring)
          _ = _ := by rw [hsum_loc]; ring
      refine ⟨u_z, hu_z_face, hι_z, ?_⟩
      intro hz_pos
      have hb_star_rel : arrBary planes_t 2 τ_star ∈ arrRelInt planes_t 2 τ_star :=
        (hBary_clos τ_star hτ_star_real).2.2.1
      let lam : ℝ := z (emb_t u_star)
      have hlam_pos : 0 < lam := hz_pos (emb_t u_star) (Finset.mem_image_of_mem _ hu_star)
      let R_loc := S_loc.erase u_star
      have hsplit_sum : ∑ u ∈ R_loc, z (emb_t u) + lam = 1 := by
        dsimp only [R_loc, lam]
        rw [Finset.sum_erase_add _ _ hu_star]
        exact hsum_loc
      have hsplit_uz : u_z =
          (∑ u ∈ R_loc, z (emb_t u) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)) +
          lam • arrBary planes_t 2 τ_star := by
        dsimp only [u_z, R_loc, lam, τ_star]
        exact (Finset.sum_erase_add _ _ hu_star).symm
      by_cases hR_ne : R_loc.Nonempty
      · have h1lam_pos : 0 < 1 - lam := by
          have hpos_sum : 0 < ∑ u ∈ R_loc, z (emb_t u) :=
            Finset.sum_pos (fun u hu => hz_pos (emb_t u)
              (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hu))) hR_ne
          linarith
        have hlam_le1 : lam ≤ 1 := by linarith
        let x₁ : R3 := ∑ u ∈ R_loc,
          (z (emb_t u) / (1 - lam)) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)
        have hx₁_face : x₁ ∈ arrClosedFace planes_t 2 τ_star := by
          refine hConv_τ_star.sum_mem (fun u _ => div_nonneg (hz.1 _) (le_of_lt h1lam_pos)) ?_
            (fun u hu => hbary_in_face u (Finset.mem_of_mem_erase hu))
          rw [← Finset.sum_div]
          have hr_eq : ∑ u ∈ R_loc, z (emb_t u) = 1 - lam := by linarith
          rw [hr_eq, div_self (ne_of_gt h1lam_pos)]
        have huz_comb : u_z = (1 - lam) • x₁ + lam • arrBary planes_t 2 τ_star := by
          rw [hsplit_uz]
          congr 1
          dsimp only [x₁]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt h1lam_pos)]
        rw [huz_comb]
        exact hHalfSeg τ_star x₁ (arrBary planes_t 2 τ_star) lam hx₁_face hb_star_rel hlam_pos hlam_le1
      · rw [Finset.not_nonempty_iff_eq_empty] at hR_ne
        have hlam_eq1 : lam = 1 := by
          rw [hR_ne, Finset.sum_empty, zero_add] at hsplit_sum
          exact hsplit_sum
        have huz_eq : u_z = arrBary planes_t 2 τ_star := by
          rw [hsplit_uz, hR_ne, Finset.sum_empty, zero_add, hlam_eq1, one_smul]
        rw [huz_eq]
        exact hb_star_rel

    
    let s_loc_sub : Finset (Fin K_t.n) := (tetFinset s_loc).filter (fun u => emb_t u ∈ s')
    have hs_loc_img : s_loc_sub.image emb_t = s' := by
      ext v
      simp only [s_loc_sub, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hv
        have hv_t' : v ∈ (tetFinset s_loc).image emb_t := by
          rw [← ht'_finset]; exact hs'_sub hv
        rcases Finset.mem_image.mp hv_t' with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨hu, hv⟩, rfl⟩
    have hs_loc_ne : s_loc_sub.Nonempty := by
      rcases hs'_ne with ⟨v, hv⟩
      rw [← hs_loc_img] at hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, _⟩
      exact ⟨u, hu⟩
    obtain ⟨u_max, hu_max_mem, hu_max_rk⟩ :=
      s_loc_sub.exists_max_image (fun u => arrRank planes_t (arrVertOf planes_t 2 ch_t u)) hs_loc_ne
    let v_max := emb_t u_max
    let τ_max := arrVertOf planes_t 2 ch_t u_max
    have hu_max_tet : u_max ∈ tetFinset s_loc := (Finset.mem_filter.mp hu_max_mem).1
    have hv_max_s' : v_max ∈ s' := (Finset.mem_filter.mp hu_max_mem).2
    obtain ⟨hτ_max_F, hτ_max_real, hτ_max_le3⟩ := hFlagMemProps u_max hu_max_tet
    have hAllLe_s : ∀ u ∈ s_loc_sub, arrSignLe (arrVertOf planes_t 2 ch_t u) τ_max := by
      intro u hu
      have hu_tet : u ∈ tetFinset s_loc := (Finset.mem_filter.mp hu).1
      exact hRankImpLe _ (hFlagMemProps u hu_tet).1 _ hτ_max_F (hu_max_rk u hu)
    have hFace_sub_tet : arrClosedFace planes_t 2 τ_max ⊆ stdTetSet3 :=
      Set.Subset.trans ((hSubFace_iff τ_max hτ_max_real F.2.2.2 hF3_real).mpr hτ_max_le3) hF3_sub_tet
    have hEmb_sub_simp : zhStdTetEmbed K₁.n t '' arrClosedFace planes_t 2 τ_max ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t) := by
      rintro w ⟨u, hu, rfl⟩
      exact hEmbedMemSimp t u (hFace_sub_tet hu)

    refine ⟨v_max, hv_max_s', τ_max, hτ_max_real,
      (hBary_clos τ_max hτ_max_real).2.2.1, hFace_sub_tet, hEmb_sub_simp,
      hEmbBary u_max, ?_, ?_, ?_⟩
    · rintro w ⟨z, hz, rfl⟩
      rw [← hs_loc_img] at hz
      obtain ⟨u_z, hu_z_face, hι_z, _⟩ :=
        hSubLand s_loc_sub u_max (Finset.filter_subset _ _) hu_max_mem hAllLe_s z hz
      exact ⟨u_z, hu_z_face, hι_z.symm⟩
    · intro z hz hz_pos
      rw [← hs_loc_img] at hz hz_pos
      obtain ⟨u_z, _, hι_z, hu_z_rel⟩ :=
        hSubLand s_loc_sub u_max (Finset.filter_subset _ _) hu_max_mem hAllLe_s z hz
      exact ⟨u_z, hu_z_rel hz_pos, hι_z⟩
    · intro hs'_full
      have hF3_in_img : F.2.2.2 ∈ (tetFinset s_loc).image (arrVertOf planes_t 2 ch_t) := by
        rw [hImg_F]; simp
      rcases Finset.mem_image.mp hF3_in_img with ⟨u₃, hu₃_tet, hu₃_eq⟩
      have hu₃_sub : u₃ ∈ s_loc_sub := by
        refine Finset.mem_filter.mpr ⟨hu₃_tet, ?_⟩
        rw [hs'_full, ht'_finset]
        exact Finset.mem_image_of_mem _ hu₃_tet
      have hrk_ge3 : 3 ≤ arrRank planes_t τ_max := by
        have hle := hu_max_rk u₃ hu₃_sub
        rwa [hu₃_eq, hRk3] at hle
      have hrk_le3 : arrRank planes_t τ_max ≤ 3 := (hFace_conv τ_max hτ_max_real).1
      have hrk_eq3 : arrRank planes_t τ_max = 3 := le_antisymm hrk_le3 hrk_ge3
      have hτ_max_eq_F3 : τ_max = F.2.2.2 := by
        have hm := hτ_max_F
        dsimp only [τ_max] at hrk_eq3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h0 | h1 | h2 | h3
        · exfalso; rw [h0, hRk0] at hrk_eq3; omega
        · exfalso; rw [h1, hRk1] at hrk_eq3; omega
        · exfalso; rw [h2, hRk2] at hrk_eq3; omega
        · exact h3
      refine ⟨hrk_eq3, ?_⟩
      intro f' hf'_sub hv_max_f' z_f hz_f hz_f_pos
      let f_loc_sub : Finset (Fin K_t.n) := (tetFinset s_loc).filter (fun u => emb_t u ∈ f')
      have hf_loc_img : f_loc_sub.image emb_t = f' := by
        ext v
        simp only [f_loc_sub, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨_, hv⟩, rfl⟩; exact hv
        · intro hv
          have hv_t' : v ∈ (tetFinset s_loc).image emb_t := by
            rw [← ht'_finset]; exact hf'_sub hv
          rcases Finset.mem_image.mp hv_t' with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨hu, hv⟩, rfl⟩
      have hu_max_f : u_max ∈ f_loc_sub := Finset.mem_filter.mpr ⟨hu_max_tet, hv_max_f'⟩
      have hAllLe_f : ∀ u ∈ f_loc_sub, arrSignLe (arrVertOf planes_t 2 ch_t u) τ_max := by
        intro u hu
        rw [hτ_max_eq_F3]
        exact (hFlagMemProps u (Finset.mem_filter.mp hu).1).2.2
      rw [← hf_loc_img] at hz_f hz_f_pos
      obtain ⟨u_f, _, hι_f, hu_f_rel⟩ :=
        hSubLand f_loc_sub u_max (Finset.filter_subset _ _) hu_max_f hAllLe_f z_f hz_f
      exact ⟨u_f, hu_f_rel hz_f_pos, hι_f⟩

  
  have hFaceTrap : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht_K1 : t ∈ K₁.tets)
      (hGrid_t : HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid))
      (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length),
      τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2 →
      arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ ⊆ stdTetSet3 →
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let F_τ := zhStdTetEmbed K₁.n t '' arrClosedFace planes_t 2 τ
      let b_τ := zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ)
      (∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ E_box₁ '' closedCube3 1 →
        ∃ H ∈ cells_E₁,
          let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
          (∀ w ∈ F_τ, B_H w ∈ polyCellSet H ∧ E_box₁ (B_H w) = w) ∧
          (∀ i : Fin 3, ∀ c ∈ ([-(15 / 16 : ℝ), -(3 / 4), 0, 3 / 4, 15 / 16] : List ℝ),
            (∀ u₁ ∈ arrRelInt planes_t 2 τ, ∀ u₂ ∈ arrRelInt planes_t 2 τ,
              (B_H (zhStdTetEmbed K₁.n t u₁) i < c ↔ B_H (zhStdTetEmbed K₁.n t u₂) i < c) ∧
              (c < B_H (zhStdTetEmbed K₁.n t u₁) i ↔ c < B_H (zhStdTetEmbed K₁.n t u₂) i)) ∧
            (∀ u₁ ∈ arrRelInt planes_t 2 τ, ∀ w ∈ F_τ,
              (B_H (zhStdTetEmbed K₁.n t u₁) i ≤ c → B_H w i ≤ c) ∧
              (c ≤ B_H (zhStdTetEmbed K₁.n t u₁) i → c ≤ B_H w i)))) ∧
      (∀ u₀ ∈ arrRelInt planes_t 2 τ,
        (zhStdTetEmbed K₁.n t u₀ ∈ S_all → F_τ ⊆ S_all) ∧
        (zhStdTetEmbed K₁.n t u₀ ∈ D_neg → F_τ ⊆ D_neg) ∧
        (zhStdTetEmbed K₁.n t u₀ ∈ D_pos → F_τ ⊆ D_pos)) ∧
      ((b_τ ∈ S_all \ A_open → F_τ ⊆ S_all \ A_open) ∧
       (b_τ ∈ A_open →
         F_τ ⊆ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
           |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0} ∨
         F_τ ⊆ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
           |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0})) ∧
      (arrRank planes_t τ = 3 → ¬ (F_τ ⊆ S_all) ∧ ¬ (F_τ ⊆ D_neg) ∧ ¬ (F_τ ⊆ D_pos)) := by
    intro t ht_K1 hGrid_t τ hτ_real hτ_sub_tet planes_t F_τ b_τ
    have hArr_t := hArr planes_t 2 (2 * M_grid) hGrid_t
    obtain ⟨_, _, _, _, _, _, _, _, _, hBary_clos, _, hRank3_open, _⟩ := id hArr_t
    have hb_rel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ := (hBary_clos τ hτ_real).2.2.1
    have hFace_eq_cl : arrClosedFace planes_t 2 τ = closure (arrRelInt planes_t 2 τ) :=
      (hBary_clos τ hτ_real).2.2.2
    have hRel_sub_face : arrRelInt planes_t 2 τ ⊆ arrClosedFace planes_t 2 τ := by
      rw [hFace_eq_cl]; exact subset_closure
    have hFτ_sub_simp : F_τ ⊆ zhSimplexCarrier K₁.n (zhTetFinset t) := by
      rintro w ⟨u, hu, rfl⟩
      exact hEmbedMemSimp t u (hτ_sub_tet hu)
    have hFτ_sub_carr : F_τ ⊆ K₁.carrier := fun w hw => ⟨t, ht_K1, hFτ_sub_simp hw⟩

    
    let L_t : R3 →ₗ[ℝ] (Fin K₁.n → ℝ) := {
      toFun := fun v =>
        (-v 0 - v 1 - v 2) • (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) +
        v 0 • (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
        v 1 • (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
        v 2 • (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ)
      map_add' := fun x y => by
        ext j
        simp only [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r x => by
        ext j
        simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    }
    let E_t : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ) := {
      toFun := zhStdTetEmbed K₁.n t
      linear := L_t
      map_vadd' := fun p v => by
        ext j
        simp only [vadd_eq_add, hEmbedUnfold, L_t, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    }
    have hEt_eq : ∀ u : R3, E_t u = zhStdTetEmbed K₁.n t u := fun _ => rfl

    
    have hConj1 : ∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ E_box₁ '' closedCube3 1 →
        ∃ H ∈ cells_E₁,
          let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
          (∀ w ∈ F_τ, B_H w ∈ polyCellSet H ∧ E_box₁ (B_H w) = w) ∧
          (∀ i : Fin 3, ∀ c ∈ ([-(15 / 16 : ℝ), -(3 / 4), 0, 3 / 4, 15 / 16] : List ℝ),
            (∀ u₁ ∈ arrRelInt planes_t 2 τ, ∀ u₂ ∈ arrRelInt planes_t 2 τ,
              (B_H (zhStdTetEmbed K₁.n t u₁) i < c ↔ B_H (zhStdTetEmbed K₁.n t u₂) i < c) ∧
              (c < B_H (zhStdTetEmbed K₁.n t u₁) i ↔ c < B_H (zhStdTetEmbed K₁.n t u₂) i)) ∧
            (∀ u₁ ∈ arrRelInt planes_t 2 τ, ∀ w ∈ F_τ,
              (B_H (zhStdTetEmbed K₁.n t u₁) i ≤ c → B_H w i ≤ c) ∧
              (c ≤ B_H (zhStdTetEmbed K₁.n t u₁) i → c ≤ B_H w i))) := by
      intro u₀ hu₀ ⟨q₀, hq₀_1, hEq₀⟩
      have hq₀_part : ∃ H ∈ cells_E₁, q₀ ∈ polyCellSet H := by
        have hm := hq₀_1
        rw [hPart_E₁.2.2] at hm
        exact hm
      rcases hq₀_part with ⟨H, hH, hq₀_H⟩
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      obtain ⟨hBH_left, hBH_right, hBH_funcs, _⟩ := hCellInv H hH
      have hw₀_tH : zhStdTetEmbed K₁.n t u₀ ∈
          zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell₁ H)) := by
        rw [← hEq₀]
        exact (hCells_t₁ H hH).2.2.1 ⟨q₀, hq₀_H, rfl⟩
      have hFτ_tH : F_τ ⊆ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell₁ H)) := by
        rintro w ⟨u, hu, rfl⟩
        have hw_simp : zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
          hEmbedMemSimp t u (hτ_sub_tet hu)
        refine ⟨hw_simp.1, hw_simp.2.1, fun j hj => ?_⟩
        exact (hCoordTrans t τ u₀ hu₀ u hu j).2 (hw₀_tH.2.2 j hj)
      have hBH_q₀ : B_H (zhStdTetEmbed K₁.n t u₀) = q₀ := by
        rw [← hEq₀]
        exact hBH_left q₀ hq₀_H
      have hBH_trap : ∀ w ∈ F_τ, B_H w ∈ polyCellSet H ∧ E_box₁ (B_H w) = w := by
        rintro w ⟨u, hu, rfl⟩
        have hin_H : B_H (zhStdTetEmbed K₁.n t u) ∈ polyCellSet H := by
          intro p hp
          obtain ⟨α_p, hα_p_mem, hα_p_eq⟩ := hBH_funcs p (List.mem_append_left _ hp)
          have hα_L : α_p ∈ ℒ := hHandle_in_L α_p hα_p_mem
          have heval0 : zhRefEvalLin α_p (zhStdTetEmbed K₁.n t u₀) ≤ 0 := by
            rw [hα_p_eq _ (hEmbedSum1 t u₀)]
            change inner ℝ p.1 (B_H (zhStdTetEmbed K₁.n t u₀)) - p.2 ≤ 0
            rw [hBH_q₀]
            linarith [hq₀_H p hp]
          have heval_u : zhRefEvalLin α_p (zhStdTetEmbed K₁.n t u) ≤ 0 :=
            ((hSignTrans t α_p hα_L τ).2 u₀ hu₀ u hu).1 heval0
          rw [hα_p_eq _ (hEmbedSum1 t u)] at heval_u
          change inner ℝ p.1 (B_H (zhStdTetEmbed K₁.n t u)) - p.2 ≤ 0 at heval_u
          linarith
        exact ⟨hin_H, hBH_right _ (hFτ_tH ⟨u, hu, rfl⟩) hin_H⟩
      refine ⟨H, hH, hBH_trap, ?_⟩
      intro i c hc
      have hp_slice : (arrAxisVec i, c) ∈
          ([BraidClosure.mkR3 1 0 0, BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1].flatMap
            (fun v => ([-1, -(31 / 32), -(15 / 16), -(7 / 8), -(3 / 4), 0,
              3 / 4, 7 / 8, 15 / 16, 31 / 32, 1] : List ℝ).map (fun c' => (v, c')))) ++
          [(BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 1 1 0, 0)] := by
        refine List.mem_append_left _ ?_
        rw [List.mem_flatMap]
        refine ⟨arrAxisVec i, ?_, ?_⟩
        · fin_cases i <;> simp [arrAxisVec]
        · rw [List.mem_map]
          refine ⟨c, ?_, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
      obtain ⟨α_ic, hα_ic_mem, hα_ic_eq⟩ :=
        hBH_funcs (arrAxisVec i, c) (List.mem_append_right _ hp_slice)
      have hα_ic_L : α_ic ∈ ℒ := hHandle_in_L α_ic hα_ic_mem
      have hinner_axis : ∀ q : R3, inner ℝ (arrAxisVec i) q = q i := by
        intro q
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases i <;> simp [arrAxisVec, BraidClosure.mkR3]
      have heval_ic : ∀ u : R3,
          zhRefEvalLin α_ic (zhStdTetEmbed K₁.n t u) = B_H (zhStdTetEmbed K₁.n t u) i - c := by
        intro u
        rw [hα_ic_eq _ (hEmbedSum1 t u)]
        change inner ℝ (arrAxisVec i) (B_H (zhStdTetEmbed K₁.n t u)) - c = _
        rw [hinner_axis]
      have htr := hSignTrans t α_ic hα_ic_L τ
      refine ⟨fun u₁ hu₁ u₂ hu₂ => ?_, ?_⟩
      · have h12 := htr.1 u₁ hu₁ u₂ hu₂
        rw [heval_ic u₁, heval_ic u₂] at h12
        exact ⟨⟨fun h => by have := h12.1.mp (by linarith); linarith,
                fun h => by have := h12.1.mpr (by linarith); linarith⟩,
               ⟨fun h => by have := h12.2.mp (by linarith); linarith,
                fun h => by have := h12.2.mpr (by linarith); linarith⟩⟩
      · rintro u₁ hu₁ _ ⟨u, hu, rfl⟩
        have h1u := htr.2 u₁ hu₁ u hu
        rw [heval_ic u₁, heval_ic u] at h1u
        exact ⟨fun h => by linarith [h1u.1 (by linarith)],
               fun h => by linarith [h1u.2 (by linarith)]⟩

    
    have hCapTrap : ∀ (z_cap : ℝ), (z_cap = -(3 / 4 : ℝ) ∨ z_cap = (3 / 4 : ℝ)) →
        ∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈
          E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = z_cap} →
        F_τ ⊆ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = z_cap} := by
      intro z_cap hz_cap u₀ hu₀ ⟨q₀, ⟨hq₀_1, hq₀_xy, hq₀_z⟩, hEq₀⟩
      obtain ⟨H, hH, hBH_trap, hBH_trans⟩ := hConj1 u₀ hu₀ ⟨q₀, hq₀_1, hEq₀⟩
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      have hw₀_F : zhStdTetEmbed K₁.n t u₀ ∈ F_τ := ⟨u₀, hRel_sub_face hu₀, rfl⟩
      have hBH_q₀ : B_H (zhStdTetEmbed K₁.n t u₀) = q₀ :=
        hInj_Ebox (hCellSub1 H hH _ (hBH_trap _ hw₀_F).1) hq₀_1
          ((hBH_trap _ hw₀_F).2.trans hEq₀.symm)
      intro w hw
      obtain ⟨hBH_w_H, hE_w⟩ := hBH_trap w hw
      have hq_1 : B_H w ∈ closedCube3 1 := hCellSub1 H hH _ hBH_w_H
      rcases abs_le.mp (le_trans (le_max_left _ _) hq₀_xy) with ⟨hq0_lo, hq0_hi⟩
      rcases abs_le.mp (le_trans (le_max_right _ _) hq₀_xy) with ⟨hq1_lo, hq1_hi⟩
      have hw0_lo : -(3 / 4 : ℝ) ≤ B_H w 0 :=
        ((hBH_trans 0 (-(3 / 4)) (by simp)).2 u₀ hu₀ w hw).2 (by rw [hBH_q₀]; exact hq0_lo)
      have hw0_hi : B_H w 0 ≤ 3 / 4 :=
        ((hBH_trans 0 (3 / 4) (by simp)).2 u₀ hu₀ w hw).1 (by rw [hBH_q₀]; exact hq0_hi)
      have hw1_lo : -(3 / 4 : ℝ) ≤ B_H w 1 :=
        ((hBH_trans 1 (-(3 / 4)) (by simp)).2 u₀ hu₀ w hw).2 (by rw [hBH_q₀]; exact hq1_lo)
      have hw1_hi : B_H w 1 ≤ 3 / 4 :=
        ((hBH_trans 1 (3 / 4) (by simp)).2 u₀ hu₀ w hw).1 (by rw [hBH_q₀]; exact hq1_hi)
      have hw_xy : max (|B_H w 0|) (|B_H w 1|) ≤ 3 / 4 :=
        max_le (abs_le.mpr ⟨hw0_lo, hw0_hi⟩) (abs_le.mpr ⟨hw1_lo, hw1_hi⟩)
      have hzc_mem : z_cap ∈ ([-(15 / 16 : ℝ), -(3 / 4), 0, 3 / 4, 15 / 16] : List ℝ) := by
        rcases hz_cap with rfl | rfl <;> simp
      have hw_z_le : B_H w 2 ≤ z_cap :=
        ((hBH_trans 2 z_cap hzc_mem).2 u₀ hu₀ w hw).1 (by rw [hBH_q₀, hq₀_z])
      have hw_z_ge : z_cap ≤ B_H w 2 :=
        ((hBH_trans 2 z_cap hzc_mem).2 u₀ hu₀ w hw).2 (by rw [hBH_q₀, hq₀_z])
      exact ⟨B_H w, ⟨hq_1, hw_xy, le_antisymm hw_z_le hw_z_ge⟩, hE_w⟩

    have hConj2 : ∀ u₀ ∈ arrRelInt planes_t 2 τ,
        (zhStdTetEmbed K₁.n t u₀ ∈ S_all → F_τ ⊆ S_all) ∧
        (zhStdTetEmbed K₁.n t u₀ ∈ D_neg → F_τ ⊆ D_neg) ∧
        (zhStdTetEmbed K₁.n t u₀ ∈ D_pos → F_τ ⊆ D_pos) := by
      intro u₀ hu₀
      refine ⟨fun hw₀_S => ?_, hCapTrap (-(3 / 4 : ℝ)) (Or.inl rfl) u₀ hu₀,
        hCapTrap (3 / 4 : ℝ) (Or.inr rfl) u₀ hu₀⟩
      rintro w ⟨u, hu, rfl⟩
      have hw₀_carr : zhStdTetEmbed K₁.n t u₀ ∈ K₁.carrier :=
        hFτ_sub_carr ⟨u₀, hRel_sub_face hu₀, rfl⟩
      have hw_carr : zhStdTetEmbed K₁.n t u ∈ K₁.carrier :=
        hFτ_sub_carr ⟨u, hu, rfl⟩
      have hz0 : ∀ j : Fin K₁.n, j ∉ X₀₁ → zhStdTetEmbed K₁.n t u₀ j = 0 :=
        (hSall_full _ hw₀_carr).mp hw₀_S
      exact (hSall_full _ hw_carr).mpr (fun j hj => (hCoordTrans t τ u₀ hu₀ u hu j).2 (hz0 j hj))

    
    have hConj3 :
        (b_τ ∈ S_all \ A_open → F_τ ⊆ S_all \ A_open) ∧
        (b_τ ∈ A_open →
          F_τ ⊆ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
            |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0} ∨
          F_τ ⊆ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
            |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0}) := by
      refine ⟨fun hb_rem => ?_, fun hb_A => ?_⟩
      · have hF_Sall : F_τ ⊆ S_all := (hConj2 _ hb_rel).1 hb_rem.1
        intro w_star hw_star
        refine ⟨hF_Sall hw_star, fun hw_star_A => ?_⟩
        rcases hw_star with ⟨u_star, hu_star, rfl⟩
        obtain ⟨r_A, hr_A_pos, hr_A_ball⟩ := hAopen_rel _ hw_star_A
        have hCont_Et : Continuous (zhStdTetEmbed K₁.n t) := by
          have hEq_fn : zhStdTetEmbed K₁.n t = ⇑E_t := funext (fun u => (hEt_eq u).symm)
          rw [hEq_fn]
          exact E_t.continuous_of_finiteDimensional
        obtain ⟨δ_u, hδ_u_pos, hδ_u_ball⟩ :=
          Metric.continuousAt_iff.mp (hCont_Et.continuousAt (x := u_star)) r_A hr_A_pos
        have hu_star_cl : u_star ∈ closure (arrRelInt planes_t 2 τ) := by rwa [← hFace_eq_cl]
        obtain ⟨u₁, hu₁_rel, hu₁_dist⟩ :=
          (Metric.mem_closure_iff.mp hu_star_cl) δ_u hδ_u_pos
        have hw₁_F : zhStdTetEmbed K₁.n t u₁ ∈ F_τ := ⟨u₁, hRel_sub_face hu₁_rel, rfl⟩
        have hw₁_A : zhStdTetEmbed K₁.n t u₁ ∈ A_open :=
          hr_A_ball _ (hF_Sall hw₁_F) (by rw [dist_comm] at hu₁_dist; exact hδ_u_ball hu₁_dist)
        rcases hw₁_A with ⟨q₁, ⟨hq₁_1, _, hq₁_z⟩, hEq₁⟩
        obtain ⟨H, hH, hBH_trap, hBH_trans⟩ := hConj1 u₁ hu₁_rel ⟨q₁, hq₁_1, hEq₁⟩
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        have hBH_q₁ : B_H (zhStdTetEmbed K₁.n t u₁) = q₁ :=
          hInj_Ebox (hCellSub1 H hH _ (hBH_trap _ hw₁_F).1) hq₁_1
            ((hBH_trap _ hw₁_F).2.trans hEq₁.symm)
        have hb_F : b_τ ∈ F_τ := ⟨arrBary planes_t 2 τ, hRel_sub_face hb_rel, rfl⟩
        obtain ⟨hBH_b_H, hE_b⟩ := hBH_trap b_τ hb_F
        have hqb_1 : B_H b_τ ∈ closedCube3 1 := hCellSub1 H hH _ hBH_b_H
        have hqb_xy : max (|B_H b_τ 0|) (|B_H b_τ 1|) = 3 / 4 :=
          (hEbox_Sall _ hqb_1).mp (by rw [hE_b]; exact hb_rem.1)
        rcases abs_lt.mp hq₁_z with ⟨hq₁_lo, hq₁_hi⟩
        have hqb_lo : -(3 / 4 : ℝ) < B_H b_τ 2 :=
          ((hBH_trans 2 (-(3 / 4)) (by simp)).1 u₁ hu₁_rel _ hb_rel).2.mp (by rw [hBH_q₁]; exact hq₁_lo)
        have hqb_hi : B_H b_τ 2 < 3 / 4 :=
          ((hBH_trans 2 (3 / 4) (by simp)).1 u₁ hu₁_rel _ hb_rel).1.mp (by rw [hBH_q₁]; exact hq₁_hi)
        exact hb_rem.2 ⟨B_H b_τ, ⟨hqb_1, hqb_xy, abs_lt.mpr ⟨hqb_lo, hqb_hi⟩⟩, hE_b⟩
      · rcases hb_A with ⟨q₀, ⟨hq₀_1, hq₀_xy, hq₀_z⟩, hEq₀⟩
        have hb_Sall : b_τ ∈ S_all := by
          rw [← hEq₀]; exact (hEbox_Sall q₀ hq₀_1).mpr hq₀_xy
        have hF_Sall : F_τ ⊆ S_all := (hConj2 _ hb_rel).1 hb_Sall
        obtain ⟨H, hH, hBH_trap, hBH_trans⟩ := hConj1 _ hb_rel ⟨q₀, hq₀_1, hEq₀⟩
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        have hb_F : b_τ ∈ F_τ := ⟨arrBary planes_t 2 τ, hRel_sub_face hb_rel, rfl⟩
        have hBH_q₀ : B_H b_τ = q₀ :=
          hInj_Ebox (hCellSub1 H hH _ (hBH_trap b_τ hb_F).1) hq₀_1
            ((hBH_trap b_τ hb_F).2.trans hEq₀.symm)
        rcases abs_lt.mp hq₀_z with ⟨hq₀_lo, hq₀_hi⟩
        have hw_common : ∀ w ∈ F_τ,
            B_H w ∈ closedCube3 1 ∧ max (|B_H w 0|) (|B_H w 1|) = 3 / 4 ∧
            |B_H w 2| ≤ 3 / 4 ∧ E_box₁ (B_H w) = w := by
          intro w hw
          obtain ⟨hw_H, hEw⟩ := hBH_trap w hw
          have hw_1 : B_H w ∈ closedCube3 1 := hCellSub1 H hH _ hw_H
          have hw_xy : max (|B_H w 0|) (|B_H w 1|) = 3 / 4 :=
            (hEbox_Sall _ hw_1).mp (by rw [hEw]; exact hF_Sall hw)
          have hw_zlo : -(3 / 4 : ℝ) ≤ B_H w 2 :=
            ((hBH_trans 2 (-(3 / 4)) (by simp)).2 _ hb_rel w hw).2
              (by change -(3 / 4 : ℝ) ≤ B_H b_τ 2; rw [hBH_q₀]; linarith)
          have hw_zhi : B_H w 2 ≤ 3 / 4 :=
            ((hBH_trans 2 (3 / 4) (by simp)).2 _ hb_rel w hw).1
              (by change B_H b_τ 2 ≤ 3 / 4; rw [hBH_q₀]; linarith)
          exact ⟨hw_1, hw_xy, abs_le.mpr ⟨hw_zlo, hw_zhi⟩, hEw⟩
        rcases le_total (q₀ 0) 0 with hq0_le | hq0_ge
        · left
          intro w hw
          obtain ⟨hw_1, hw_xy, hw_z, hEw⟩ := hw_common w hw
          have hw_x0 : B_H w 0 ≤ 0 :=
            ((hBH_trans 0 0 (by simp)).2 _ hb_rel w hw).1
              (by change B_H b_τ 0 ≤ 0; rw [hBH_q₀]; exact hq0_le)
          exact ⟨B_H w, ⟨hw_1, hw_xy, hw_z, hw_x0⟩, hEw⟩
        · right
          intro w hw
          obtain ⟨hw_1, hw_xy, hw_z, hEw⟩ := hw_common w hw
          have hw_x0 : 0 ≤ B_H w 0 :=
            ((hBH_trans 0 0 (by simp)).2 _ hb_rel w hw).2
              (by change 0 ≤ B_H b_τ 0; rw [hBH_q₀]; exact hq0_ge)
          exact ⟨B_H w, ⟨hw_1, hw_xy, hw_z, hw_x0⟩, hEw⟩

    
    have hConj4 : arrRank planes_t τ = 3 →
        ¬ (F_τ ⊆ S_all) ∧ ¬ (F_τ ⊆ D_neg) ∧ ¬ (F_τ ⊆ D_pos) := by
      intro hrk3
      have hOpen_rel : IsOpen (arrRelInt planes_t 2 τ) := (hRank3_open τ hτ_real hrk3).2.1
      let u_b := arrBary planes_t 2 τ
      obtain ⟨ρ, hρ_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_rel u_b hb_rel
      have hBallStep : ∀ v : R3, ∃ s : ℝ, 0 < s ∧ s • v + u_b ∈ arrClosedFace planes_t 2 τ := by
        intro v
        let D : ℝ := 2 * (‖v‖ + 1)
        have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg v]
        let s : ℝ := ρ / D
        have hs_pos : 0 < s := div_pos hρ_pos hD_pos
        have hdist : dist (s • v + u_b) u_b < ρ := by
          rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hsD : s * D = ρ := div_mul_cancel₀ ρ (ne_of_gt hD_pos)
          have hv_lt : ‖v‖ < D := by dsimp only [D]; linarith [norm_nonneg v]
          nlinarith
        exact ⟨s, hs_pos, hRel_sub_face (hBall_sub (Metric.mem_ball.mpr hdist))⟩
      obtain ⟨_, hCoords_t, hInj_Et_raw⟩ := hEmbedCard4 t (hCard4_1 t ht_K1)
      have hNotSall : ¬ (F_τ ⊆ S_all) := by
        intro hSubS
        obtain ⟨j₀, hj₀_t, hj₀_notX⟩ := Finset.not_subset.mp (hNo4_1 t ht_K1)
        have hzero_on_F : ∀ u ∈ arrClosedFace planes_t 2 τ, zhStdTetEmbed K₁.n t u j₀ = 0 := by
          intro u hu
          have hw_F : zhStdTetEmbed K₁.n t u ∈ F_τ := ⟨u, hu, rfl⟩
          exact (hSall_full _ (hFτ_sub_carr hw_F)).mp (hSubS hw_F) j₀ hj₀_notX
        have hub_0 : zhStdTetEmbed K₁.n t u_b j₀ = 0 := hzero_on_F u_b (hRel_sub_face hb_rel)
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj₀_t
        rcases hj₀_t with rfl | rfl | rfl | rfl
        · obtain ⟨s, hs_pos, hu'_face⟩ := hBallStep (BraidClosure.mkR3 1 0 0)
          have hu'_0 := hzero_on_F _ hu'_face
          rw [(hCoords_t u_b).1] at hub_0
          rw [(hCoords_t _).1] at hu'_0
          simp [BraidClosure.mkR3] at hu'_0
          linarith
        · obtain ⟨s, hs_pos, hu'_face⟩ := hBallStep (BraidClosure.mkR3 1 0 0)
          have hu'_0 := hzero_on_F _ hu'_face
          rw [(hCoords_t u_b).2.1] at hub_0
          rw [(hCoords_t _).2.1] at hu'_0
          simp [BraidClosure.mkR3] at hu'_0
          linarith
        · obtain ⟨s, hs_pos, hu'_face⟩ := hBallStep (BraidClosure.mkR3 0 1 0)
          have hu'_0 := hzero_on_F _ hu'_face
          rw [(hCoords_t u_b).2.2.1] at hub_0
          rw [(hCoords_t _).2.2.1] at hu'_0
          simp [BraidClosure.mkR3] at hu'_0
          linarith
        · obtain ⟨s, hs_pos, hu'_face⟩ := hBallStep (BraidClosure.mkR3 0 0 1)
          have hu'_0 := hzero_on_F _ hu'_face
          rw [(hCoords_t u_b).2.2.2] at hub_0
          rw [(hCoords_t _).2.2.2] at hu'_0
          simp [BraidClosure.mkR3] at hu'_0
          linarith
      have hNotCap : ∀ z_cap : ℝ,
          ¬ (F_τ ⊆ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = z_cap}) := by
        intro z_cap hSubCap
        have hb_F : b_τ ∈ F_τ := ⟨u_b, hRel_sub_face hb_rel, rfl⟩
        rcases hSubCap hb_F with ⟨q_b, ⟨hq_b1, _, _⟩, hEq_b⟩
        obtain ⟨H, hH, hBH_trap, _⟩ := hConj1 u_b hb_rel ⟨q_b, hq_b1, hEq_b⟩
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        let G : R3 →ᵃ[ℝ] R3 := B_H.comp E_t
        have hG_eval : ∀ u : R3, G u = B_H (zhStdTetEmbed K₁.n t u) := by
          intro u
          dsimp only [G]
          rw [AffineMap.comp_apply, hEt_eq u]
        have hG_zcap : ∀ u ∈ arrClosedFace planes_t 2 τ, G u 2 = z_cap := by
          intro u hu
          have hw_F : zhStdTetEmbed K₁.n t u ∈ F_τ := ⟨u, hu, rfl⟩
          rcases hSubCap hw_F with ⟨q_u, ⟨hq_u1, _, hqu_z⟩, hEq_u⟩
          obtain ⟨hBH_u_H, hE_u⟩ := hBH_trap _ hw_F
          have hGu_eq : G u = q_u := by
            rw [hG_eval u]
            exact hInj_Ebox (hCellSub1 H hH _ hBH_u_H) hq_u1 (hE_u.trans hEq_u.symm)
          rw [hGu_eq, hqu_z]
        have hInj_Glin : Function.Injective G.linear := by
          intro v₁ v₂ hv_eq
          have hv_sub : G.linear (v₁ - v₂) = 0 := by rw [map_sub, hv_eq, sub_self]
          obtain ⟨s, hs_pos, hu'_face⟩ := hBallStep (v₁ - v₂)
          have hG_shift : G (s • (v₁ - v₂) + u_b) = G u_b := by
            have hm : G (s • (v₁ - v₂) + u_b) = G.linear (s • (v₁ - v₂)) + G u_b := by
              simpa using G.map_vadd u_b (s • (v₁ - v₂))
            rw [hm, map_smul, hv_sub, smul_zero, zero_add]
          have hw'_F : zhStdTetEmbed K₁.n t (s • (v₁ - v₂) + u_b) ∈ F_τ := ⟨_, hu'_face, rfl⟩
          have hub_F : zhStdTetEmbed K₁.n t u_b ∈ F_τ := ⟨u_b, hRel_sub_face hb_rel, rfl⟩
          have hemb_eq : zhStdTetEmbed K₁.n t (s • (v₁ - v₂) + u_b) =
              zhStdTetEmbed K₁.n t u_b := by
            calc zhStdTetEmbed K₁.n t (s • (v₁ - v₂) + u_b)
                = E_box₁ (G (s • (v₁ - v₂) + u_b)) := by
                    rw [hG_eval]; exact ((hBH_trap _ hw'_F).2).symm
              _ = E_box₁ (G u_b) := by rw [hG_shift]
              _ = zhStdTetEmbed K₁.n t u_b := by
                    rw [hG_eval]; exact (hBH_trap _ hub_F).2
          have hpt_eq : s • (v₁ - v₂) + u_b = u_b := hInj_Et_raw hemb_eq
          have hsmul0 : s • (v₁ - v₂) = 0 := by
            have hsub := congrArg (fun x : R3 => x - u_b) hpt_eq
            rwa [add_sub_cancel_right, sub_self] at hsub
          rcases smul_eq_zero.mp hsmul0 with hs0 | hdiff0
          · exfalso; linarith
          · exact sub_eq_zero.mp hdiff0
        let eG := LinearEquiv.ofInjectiveEndo G.linear hInj_Glin
        let v_z : R3 := eG.symm (BraidClosure.mkR3 0 0 1)
        have hGlin_vz : G.linear v_z = BraidClosure.mkR3 0 0 1 := by
          change eG v_z = BraidClosure.mkR3 0 0 1
          exact eG.apply_symm_apply _
        obtain ⟨s₁, hs₁_pos, hu₁_face⟩ := hBallStep v_z
        have hz1 : G (s₁ • v_z + u_b) 2 = z_cap := hG_zcap _ hu₁_face
        have hz0 : G u_b 2 = z_cap := hG_zcap u_b (hRel_sub_face hb_rel)
        have hG_add : G (s₁ • v_z + u_b) = s₁ • BraidClosure.mkR3 0 0 1 + G u_b := by
          have hm : G (s₁ • v_z + u_b) = G.linear (s₁ • v_z) + G u_b := by
            simpa using G.map_vadd u_b (s₁ • v_z)
          rw [hm, map_smul, hGlin_vz]
        have hz1_calc : G (s₁ • v_z + u_b) 2 = s₁ + G u_b 2 := by
          rw [hG_add]
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3]
        linarith
      exact ⟨hNotSall, hNotCap (-(3 / 4 : ℝ)), hNotCap (3 / 4 : ℝ)⟩

    exact ⟨hConj1, hConj2, hConj3, hConj4⟩

  
  have hSeamEngine : ∀ t' ∈ K'.tets, ∀ H ∈ cells_E₁, ∀ q₃ : R3,
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        B_H (ι_ref z) ∈ polyCellSet H ∧ E_box₁ (B_H (ι_ref z)) = ι_ref z) →
      (∀ i : Fin 3, ∀ c ∈ ([-(15 / 16 : ℝ), -(3 / 4), 3 / 4, 15 / 16] : List ℝ),
        (q₃ i ≤ c → ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), B_H (ι_ref z) i ≤ c) ∧
        (c ≤ q₃ i → ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), c ≤ B_H (ι_ref z) i)) →
      ((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
       (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 3 / 4 ≤ |B_H (ι_ref z) 2|)) ∧
      ((ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ E_box₁ '' closedCube3 (15 / 16) ∧
        ∃ H' ∈ cells_E₁,
          let B_H' := cut2adCellInvAff E_box₁ (t_of_cell₁ H') H'
          (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
            B_H' (ι_ref z) ∈ polyCellSet H' ∩ closedCube3 (15 / 16) ∧
            E_box₁ (B_H' (ι_ref z)) = ι_ref z) ∧
          (((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
              3 / 4 ≤ max (|B_H' (ι_ref z) 0|) (|B_H' (ι_ref z) 1|)) ∧
            ((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), |B_H' (ι_ref z) 2| ≤ 3 / 4) ∨
             (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 3 / 4 ≤ |B_H' (ι_ref z) 2|))) ∨
           (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
              max (|B_H' (ι_ref z) 0|) (|B_H' (ι_ref z) 1|) ≤ 3 / 4 ∧ |B_H' (ι_ref z) 2| ≤ 3 / 4) ∨
           (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
              max (|B_H' (ι_ref z) 0|) (|B_H' (ι_ref z) 1|) ≤ 3 / 4 ∧ 3 / 4 ≤ |B_H' (ι_ref z) 2|))) ∨
       (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          K₁.carrier \ (E_box₁ '' openCube3 (15 / 16)) ∧
        ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          ι_ref z ∈ E_box₁ '' closedCube3 (15 / 16) →
          ∃ s' ⊆ zhTetFinset t', z ∈ zhSimplexCarrier K'.n s' ∧
            ∃ H' ∈ cells_E₁,
              let B_H' := cut2adCellInvAff E_box₁ (t_of_cell₁ H') H'
              ∀ w ∈ zhSimplexCarrier K'.n s',
                B_H' (ι_ref w) ∈ polyCellSet H' ∧
                cubeNorm3 (B_H' (ι_ref w)) = 15 / 16 ∧
                E_box₁ (B_H' (ι_ref w)) = ι_ref w)) := by
    intro t' ht' H hH q₃ B_H hBH_all hTrans15
    let T := zhTetFinset t'
    have hZDichot :
        (∀ z ∈ zhSimplexCarrier K'.n T, |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
        (∀ z ∈ zhSimplexCarrier K'.n T, 3 / 4 ≤ |B_H (ι_ref z) 2|) := by
      rcases le_total (|q₃ 2|) (3 / 4 : ℝ) with hz_le | hz_ge
      · left
        rcases abs_le.mp hz_le with ⟨hlo, hhi⟩
        intro z hz
        exact abs_le.mpr
          ⟨(hTrans15 2 (-(3 / 4)) (by simp)).2 hlo z hz,
           (hTrans15 2 (3 / 4) (by simp)).1 hhi z hz⟩
      · right
        rcases le_abs.mp hz_ge with hpos | hneg
        · intro z hz
          exact le_trans ((hTrans15 2 (3 / 4) (by simp)).2 hpos z hz) (le_abs_self _)
        · intro z hz
          have hle_neg : B_H (ι_ref z) 2 ≤ -(3 / 4 : ℝ) :=
            (hTrans15 2 (-(3 / 4)) (by simp)).1 (by linarith) z hz
          exact le_trans (by linarith : (3 / 4 : ℝ) ≤ -B_H (ι_ref z) 2) (neg_le_abs _)
    refine ⟨hZDichot, ?_⟩
    by_cases hIn15 : ∀ i : Fin 3, |q₃ i| ≤ 15 / 16
    · left
      have hAllIn15 : ∀ z ∈ zhSimplexCarrier K'.n T, B_H (ι_ref z) ∈ closedCube3 (15 / 16) := by
        intro z hz i
        rcases abs_le.mp (hIn15 i) with ⟨hlo, hhi⟩
        exact abs_le.mpr
          ⟨(hTrans15 i (-(15 / 16)) (by simp)).2 hlo z hz,
           (hTrans15 i (15 / 16) (by simp)).1 hhi z hz⟩
      have hImgIn15 : ι_ref '' zhSimplexCarrier K'.n T ⊆ E_box₁ '' closedCube3 (15 / 16) := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨B_H (ι_ref z), hAllIn15 z hz, (hBH_all z hz).2⟩
      refine ⟨hImgIn15, H, hH, fun z hz => ⟨⟨(hBH_all z hz).1, hAllIn15 z hz⟩, (hBH_all z hz).2⟩, ?_⟩
      rcases le_total (3 / 4 : ℝ) (max (|q₃ 0|) (|q₃ 1|)) with hxy_ge | hxy_le
      · left
        refine ⟨?_, hZDichot⟩
        rcases le_max_iff.mp hxy_ge with h0_ge | h1_ge
        · rcases le_abs.mp h0_ge with h0_pos | h0_neg
          · intro z hz
            exact le_trans (le_trans ((hTrans15 0 (3 / 4) (by simp)).2 h0_pos z hz)
              (le_abs_self _)) (le_max_left _ _)
          · intro z hz
            have hle : B_H (ι_ref z) 0 ≤ -(3 / 4 : ℝ) :=
              (hTrans15 0 (-(3 / 4)) (by simp)).1 (by linarith) z hz
            exact le_trans (le_trans (by linarith : (3 / 4 : ℝ) ≤ -B_H (ι_ref z) 0)
              (neg_le_abs _)) (le_max_left _ _)
        · rcases le_abs.mp h1_ge with h1_pos | h1_neg
          · intro z hz
            exact le_trans (le_trans ((hTrans15 1 (3 / 4) (by simp)).2 h1_pos z hz)
              (le_abs_self _)) (le_max_right _ _)
          · intro z hz
            have hle : B_H (ι_ref z) 1 ≤ -(3 / 4 : ℝ) :=
              (hTrans15 1 (-(3 / 4)) (by simp)).1 (by linarith) z hz
            exact le_trans (le_trans (by linarith : (3 / 4 : ℝ) ≤ -B_H (ι_ref z) 1)
              (neg_le_abs _)) (le_max_right _ _)
      · have hAllXY_le : ∀ z ∈ zhSimplexCarrier K'.n T,
            max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) ≤ 3 / 4 := by
          rcases abs_le.mp (le_trans (le_max_left _ _) hxy_le) with ⟨h0_lo, h0_hi⟩
          rcases abs_le.mp (le_trans (le_max_right _ _) hxy_le) with ⟨h1_lo, h1_hi⟩
          intro z hz
          exact max_le
            (abs_le.mpr ⟨(hTrans15 0 (-(3 / 4)) (by simp)).2 h0_lo z hz,
                         (hTrans15 0 (3 / 4) (by simp)).1 h0_hi z hz⟩)
            (abs_le.mpr ⟨(hTrans15 1 (-(3 / 4)) (by simp)).2 h1_lo z hz,
                         (hTrans15 1 (3 / 4) (by simp)).1 h1_hi z hz⟩)
        rcases hZDichot with hz_le | hz_ge
        · exact Or.inr (Or.inl (fun z hz => ⟨hAllXY_le z hz, hz_le z hz⟩))
        · exact Or.inr (Or.inr (fun z hz => ⟨hAllXY_le z hz, hz_ge z hz⟩))
    · right
      push_neg at hIn15
      rcases hIn15 with ⟨i₀, hi₀_gt⟩
      have hCoordOut : ∀ j : Fin 3, 15 / 16 < |q₃ j| →
          ∃ ε_j : ℝ, (ε_j = 1 ∨ ε_j = -1) ∧
            ∀ w ∈ zhSimplexCarrier K'.n T, 15 / 16 ≤ ε_j * B_H (ι_ref w) j := by
        intro j hj_gt
        rcases lt_abs.mp hj_gt with hj_pos | hj_neg
        · refine ⟨1, Or.inl rfl, fun w hw => ?_⟩
          rw [one_mul]
          exact (hTrans15 j (15 / 16) (by simp)).2 (le_of_lt hj_pos) w hw
        · refine ⟨-1, Or.inr rfl, fun w hw => ?_⟩
          have hle : B_H (ι_ref w) j ≤ -(15 / 16 : ℝ) :=
            (hTrans15 j (-(15 / 16)) (by simp)).1 (by linarith) w hw
          linarith
      obtain ⟨ε₀, hε₀_sgn, hε₀_ge⟩ := hCoordOut i₀ hi₀_gt
      have hAbsGe_i₀ : ∀ w ∈ zhSimplexCarrier K'.n T, 15 / 16 ≤ |B_H (ι_ref w) i₀| := by
        intro w hw
        have h1 := hε₀_ge w hw
        rcases hε₀_sgn with rfl | rfl
        · exact le_trans (by linarith) (le_abs_self _)
        · exact le_trans (by linarith) (neg_le_abs _)
      have hDisjOpen15 : ι_ref '' zhSimplexCarrier K'.n T ⊆
          K₁.carrier \ (E_box₁ '' openCube3 (15 / 16)) := by
        rintro _ ⟨z, hz, rfl⟩
        have hz_carr : ι_ref z ∈ K₁.carrier := by
          rw [← hImgRef_K']
          exact ⟨z, ⟨t', ht', hz⟩, rfl⟩
        refine ⟨hz_carr, ?_⟩
        rintro ⟨q', hq'_open, hEq'⟩
        have hq'_1 : q' ∈ closedCube3 1 := fun i => le_trans (le_of_lt (hq'_open i)) (by norm_num)
        have hBH_eq_q' : B_H (ι_ref z) = q' :=
          hInj_Ebox (hCellSub1 H hH _ (hBH_all z hz).1) hq'_1 ((hBH_all z hz).2.trans hEq'.symm)
        have hge := hAbsGe_i₀ z hz
        rw [hBH_eq_q'] at hge
        linarith [hq'_open i₀]
      refine ⟨hDisjOpen15, ?_⟩
      intro z hz ⟨q_z, hq_z15, hEq_z⟩
      have hq_z1 : q_z ∈ closedCube3 1 := fun i => le_trans (hq_z15 i) (by norm_num)
      have hQz_eq : B_H (ι_ref z) = q_z :=
        hInj_Ebox (hCellSub1 H hH _ (hBH_all z hz).1) hq_z1 ((hBH_all z hz).2.trans hEq_z.symm)
      let s' : Finset (Fin K'.n) := T.filter (fun v' => 0 < z v')
      have hs'_sub : s' ⊆ T := Finset.filter_subset _ _
      have hz_s' : z ∈ zhSimplexCarrier K'.n s' := by
        refine ⟨hz.1, hz.2.1, fun v' hv' => ?_⟩
        by_cases hvT : v' ∈ T
        · have hnot_pos : ¬ (0 < z v') := fun hp => hv' (Finset.mem_filter.mpr ⟨hvT, hp⟩)
          exact le_antisymm (not_lt.mp hnot_pos) (hz.1 v')
        · exact hz.2.2 v' hvT
      have hQ_comb : ∀ w ∈ zhSimplexCarrier K'.n s',
          B_H (ι_ref w) = ∑ v' ∈ s', w v' • B_H (ι_ref (Pi.single v' 1)) := by
        intro w hw
        obtain ⟨hsum_w, hw_eq⟩ := hBaryDecomp K'.n s' w hw
        have hBH_lin0 : ∀ y : Fin K₁.n → ℝ, B_H y = B_H.linear y + B_H 0 :=
          fun y => by simpa using B_H.map_vadd 0 y
        rw [hBH_lin0 (ι_ref w)]
        have hmap_w : B_H.linear (ι_ref w) =
            ∑ v' ∈ s', w v' • B_H.linear (ι_ref (Pi.single v' 1)) := by
          conv_lhs => rw [hw_eq]
          rw [map_sum, map_sum]
          exact Finset.sum_congr rfl (fun v' _ => by rw [map_smul, map_smul])
        have h0_sum : B_H 0 = ∑ v' ∈ s', w v' • B_H 0 := by
          rw [← Finset.sum_smul, hsum_w, one_smul]
        conv_lhs => rw [hmap_w, h0_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v' _ => by rw [← smul_add, ← hBH_lin0])
      have hSqueeze : ∀ j : Fin 3, 15 / 16 < |q₃ j| →
          ∀ w ∈ zhSimplexCarrier K'.n s', |B_H (ι_ref w) j| = 15 / 16 := by
        intro j hj_gt
        obtain ⟨ε_j, hε_j_sgn, hε_j_ge⟩ := hCoordOut j hj_gt
        have hv_eq : ∀ v' ∈ s', ε_j * B_H (ι_ref (Pi.single v' 1)) j = 15 / 16 := by
          intro v' hv'
          have hv'_T : v' ∈ T := hs'_sub hv'
          have hge_v' : 15 / 16 ≤ ε_j * B_H (ι_ref (Pi.single v' 1)) j :=
            hε_j_ge _ (hSingleMem K'.n T v' hv'_T)
          by_contra hne_v'
          have hgt_v' : 15 / 16 < ε_j * B_H (ι_ref (Pi.single v' 1)) j :=
            lt_of_le_of_ne hge_v' (Ne.symm hne_v')
          obtain ⟨hsum_z, _⟩ := hBaryDecomp K'.n s' z hz_s'
          have hsum_lt : (15 / 16 : ℝ) <
              ∑ u' ∈ s', z u' * (ε_j * B_H (ι_ref (Pi.single u' 1)) j) := by
            calc (15 / 16 : ℝ)
                = (∑ u' ∈ s', z u') * (15 / 16) := by rw [hsum_z, one_mul]
              _ = ∑ u' ∈ s', z u' * (15 / 16) := Finset.sum_mul _ _ _
              _ < ∑ u' ∈ s', z u' * (ε_j * B_H (ι_ref (Pi.single u' 1)) j) := by
                  refine Finset.sum_lt_sum ?_ ?_
                  · intro u' hu'
                    exact mul_le_mul_of_nonneg_left
                      (hε_j_ge _ (hSingleMem K'.n T u' (hs'_sub hu'))) (hz_s'.1 u')
                  · exact ⟨v', hv', mul_lt_mul_of_pos_left hgt_v' (Finset.mem_filter.mp hv').2⟩
          have hsum_eq : ∑ u' ∈ s', z u' * (ε_j * B_H (ι_ref (Pi.single u' 1)) j) =
              ε_j * q_z j := by
            have hzj := congrArg (fun x : R3 => x j) (hQ_comb z hz_s')
            dsimp only at hzj
            rw [hQz_eq, hR3SumApply] at hzj
            simp only [PiLp.smul_apply, smul_eq_mul] at hzj
            calc ∑ u' ∈ s', z u' * (ε_j * B_H (ι_ref (Pi.single u' 1)) j)
                = ε_j * ∑ u' ∈ s', z u' * B_H (ι_ref (Pi.single u' 1)) j := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun u' _ => by ring)
              _ = ε_j * q_z j := by rw [← hzj]
          rw [hsum_eq] at hsum_lt
          have hqz_bound : ε_j * q_z j ≤ 15 / 16 := by
            rcases hε_j_sgn with rfl | rfl
            · linarith [(abs_le.mp (hq_z15 j)).2]
            · linarith [(abs_le.mp (hq_z15 j)).1]
          linarith
        intro w hw
        obtain ⟨hsum_w, _⟩ := hBaryDecomp K'.n s' w hw
        have hwj := congrArg (fun x : R3 => x j) (hQ_comb w hw)
        dsimp only at hwj
        rw [hR3SumApply] at hwj
        simp only [PiLp.smul_apply, smul_eq_mul] at hwj
        have hε_wj : ε_j * B_H (ι_ref w) j = 15 / 16 := by
          rw [hwj, Finset.mul_sum]
          calc ∑ v' ∈ s', ε_j * (w v' * B_H (ι_ref (Pi.single v' 1)) j)
              = ∑ v' ∈ s', w v' * (ε_j * B_H (ι_ref (Pi.single v' 1)) j) :=
                Finset.sum_congr rfl (fun v' _ => by ring)
            _ = ∑ v' ∈ s', w v' * (15 / 16) :=
                Finset.sum_congr rfl (fun v' hv' => by rw [hv_eq v' hv'])
            _ = (∑ v' ∈ s', w v') * (15 / 16) := (Finset.sum_mul _ _ _).symm
            _ = 15 / 16 := by rw [hsum_w, one_mul]
        rcases hε_j_sgn with rfl | rfl
        · rw [one_mul] at hε_wj; rw [hε_wj]; norm_num
        · have hneg_wj : B_H (ι_ref w) j = -(15 / 16 : ℝ) := by linarith
          rw [hneg_wj]; norm_num
      refine ⟨s', hs'_sub, hz_s', H, hH, ?_⟩
      dsimp only
      intro w hw
      have hw_T : w ∈ zhSimplexCarrier K'.n T := hSimplexMono K'.n s' T hs'_sub hw
      refine ⟨(hBH_all w hw_T).1, ?_, (hBH_all w hw_T).2⟩
      have hcoord_le : ∀ j : Fin 3, |B_H (ι_ref w) j| ≤ 15 / 16 := by
        intro j
        by_cases hj : |q₃ j| ≤ 15 / 16
        · rcases abs_le.mp hj with ⟨hlo, hhi⟩
          exact abs_le.mpr
            ⟨(hTrans15 j (-(15 / 16)) (by simp)).2 hlo w hw_T,
             (hTrans15 j (15 / 16) (by simp)).1 hhi w hw_T⟩
        · rw [hSqueeze j (not_le.mp hj) w hw]
      have hnorm_le : cubeNorm3 (B_H (ι_ref w)) ≤ 15 / 16 :=
        max_le (max_le (hcoord_le 0) (hcoord_le 1)) (hcoord_le 2)
      have hnorm_ge : 15 / 16 ≤ cubeNorm3 (B_H (ι_ref w)) := by
        have hi₀_eq : |B_H (ι_ref w) i₀| = 15 / 16 := hSqueeze i₀ hi₀_gt w hw
        dsimp only [cubeNorm3]
        fin_cases i₀
        · exact le_trans (le_of_eq hi₀_eq.symm) (le_trans (le_max_left _ _) (le_max_left _ _))
        · exact le_trans (le_of_eq hi₀_eq.symm) (le_trans (le_max_right _ _) (le_max_left _ _))
        · exact le_trans (le_of_eq hi₀_eq.symm) (le_max_right _ _)
      exact le_antisymm hnorm_le hnorm_ge

  
  
  have hPS1 : ∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref) := by
    intro t' ht' hsub
    have ht1_mem : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
    have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_box₁ '' closedCube3 1) :=
      ⟨Pi.single t'.1 1, hSingleMem K'.n _ _ ht1_mem,
       Or.inl ((hX0Ref_iff t'.1).mp (hsub ht1_mem))⟩
    obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
      hActiveIso t' ht' hex
    subst ht'_eq
    obtain ⟨v_max, hv_max, τ_max, hτ_real, hb_rel, hτ_tet, _, hv_bary, _, _, hFull⟩ :=
      hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc
        (zhTetFinset (zhRefMapTet4 emb_t s_loc)) Finset.Subset.rfl ⟨_, ht1_mem⟩
    obtain ⟨_, hStrata, _, hExcl⟩ := hFaceTrap t ht_K1 hGrid_t τ_max hτ_real hτ_tet
    have hb_S : zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_max) ∈ S_all := by
      rw [← hv_bary]
      exact (hX0Ref_iff v_max).mp (hsub hv_max)
    exact (hExcl (hFull rfl).1).1 ((hStrata _ hb_rel).1 hb_S)

  
  have hPS2 : ∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀') := by
    intro t' ht' hsub
    have ht1_mem : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
    have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_box₁ '' closedCube3 1) :=
      ⟨Pi.single t'.1 1, hSingleMem K'.n _ _ ht1_mem,
       hX0_act t'.1 (Finset.mem_union_right _ (hsub ht1_mem))⟩
    obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
      hActiveIso t' ht' hex
    subst ht'_eq
    obtain ⟨v_max, hv_max, τ_max, hτ_real, hb_rel, hτ_tet, _, hv_bary, _, _, hFull⟩ :=
      hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc
        (zhTetFinset (zhRefMapTet4 emb_t s_loc)) Finset.Subset.rfl ⟨_, ht1_mem⟩
    obtain ⟨_, hStrata, _, hExcl⟩ := hFaceTrap t ht_K1 hGrid_t τ_max hτ_real hτ_tet
    obtain ⟨hNotS, hNotDn, hNotDp⟩ := hExcl (hFull rfl).1
    have hv_X0' := (hX0Prime_iff v_max).mp (hsub hv_max)
    rw [hv_bary] at hv_X0'
    rcases hv_X0' with hrem | hdn | hdp
    · exact hNotS ((hStrata _ hb_rel).1 hrem.1)
    · exact hNotDn ((hStrata _ hb_rel).2.1 hdn)
    · exact hNotDp ((hStrata _ hb_rel).2.2 hdp)

  
  have hPS10 : ∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
      (s' ⊆ X₀_ref → ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all) ∧
      (s' ⊆ X₀' →
        ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all \ A_open ∨
        ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg ∨
        ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos) := by
    intro t' ht' s' hs'_sub hs'_ne
    rcases hs'_ne with ⟨x', hx'⟩
    refine ⟨fun hs_ref => ?_, fun hs_prime => ?_⟩
    · have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          ι_ref z₀ ∈ S_all ∪ (E_box₁ '' closedCube3 1) :=
        ⟨Pi.single x' 1, hSingleMem K'.n _ _ (hs'_sub hx'),
         Or.inl ((hX0Ref_iff x').mp (hs_ref hx'))⟩
      obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
        hActiveIso t' ht' hex
      subst ht'_eq
      obtain ⟨v_max, hv_max, τ_max, hτ_real, hb_rel, hτ_tet, _, hv_bary, hs'_in_F, _, _⟩ :=
        hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc s' hs'_sub ⟨x', hx'⟩
      obtain ⟨_, hStrata, _, _⟩ := hFaceTrap t ht_K1 hGrid_t τ_max hτ_real hτ_tet
      have hb_S : zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_max) ∈ S_all := by
        rw [← hv_bary]
        exact (hX0Ref_iff v_max).mp (hs_ref hv_max)
      exact Set.Subset.trans hs'_in_F ((hStrata _ hb_rel).1 hb_S)
    · have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          ι_ref z₀ ∈ S_all ∪ (E_box₁ '' closedCube3 1) :=
        ⟨Pi.single x' 1, hSingleMem K'.n _ _ (hs'_sub hx'),
         hX0_act x' (Finset.mem_union_right _ (hs_prime hx'))⟩
      obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
        hActiveIso t' ht' hex
      subst ht'_eq
      obtain ⟨v_max, hv_max, τ_max, hτ_real, hb_rel, hτ_tet, _, hv_bary, hs'_in_F, _, _⟩ :=
        hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc s' hs'_sub ⟨x', hx'⟩
      obtain ⟨_, hStrata, hRemSplit, _⟩ := hFaceTrap t ht_K1 hGrid_t τ_max hτ_real hτ_tet
      have hv_X0' := (hX0Prime_iff v_max).mp (hs_prime hv_max)
      rw [hv_bary] at hv_X0'
      rcases hv_X0' with hrem | hdn | hdp
      · exact Or.inl (Set.Subset.trans hs'_in_F (hRemSplit.1 hrem))
      · exact Or.inr (Or.inl (Set.Subset.trans hs'_in_F ((hStrata _ hb_rel).2.1 hdn)))
      · exact Or.inr (Or.inr (Set.Subset.trans hs'_in_F ((hStrata _ hb_rel).2.2 hdp)))

  
  have hPS3 : ∀ f' : Finset (Fin K'.n),
      f' ∈ tris_ref ↔
        (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all) := by
    intro f'
    dsimp only [tris_ref, fc1SurfTris]
    simp only [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hf_sub_X, hf_card⟩, t', ht', hf_sub_t'⟩
      have hf_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨hf_card, ⟨t', ht', hf_sub_t'⟩, (hPS10 t' ht' f' hf_sub_t' hf_ne).1 hf_sub_X⟩
    · rintro ⟨hf_card, hex_t', hImg⟩
      refine ⟨⟨fun v' hv' => ?_, hf_card⟩, hex_t'⟩
      exact (hX0Ref_iff v').mpr (hImg ⟨Pi.single v' 1, hSingleMem K'.n f' v' hv', rfl⟩)

  
  have hPS4 : ∀ f' : Finset (Fin K'.n),
      f' ∈ tris' ↔
        (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
         (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
          ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
          ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos)) := by
    intro f'
    dsimp only [tris', fc1SurfTris]
    simp only [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hf_sub_X, hf_card⟩, t', ht', hf_sub_t'⟩
      have hf_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨hf_card, ⟨t', ht', hf_sub_t'⟩, (hPS10 t' ht' f' hf_sub_t' hf_ne).2 hf_sub_X⟩
    · rintro ⟨hf_card, hex_t', hImg3⟩
      refine ⟨⟨fun v' hv' => ?_, hf_card⟩, hex_t'⟩
      have hv_img : ι_ref (Pi.single v' 1) ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
        ⟨Pi.single v' 1, hSingleMem K'.n f' v' hv', rfl⟩
      rcases hImg3 with hrem | hdn | hdp
      · exact (hX0Prime_iff v').mpr (Or.inl (hrem hv_img))
      · exact (hX0Prime_iff v').mpr (Or.inr (Or.inl (hdn hv_img)))
      · exact (hX0Prime_iff v').mpr (Or.inr (Or.inr (hdp hv_img)))

  
  have hPS5 : ∀ e' ∈ surf2Edges K'.n tris',
      ι_ref '' zhSimplexCarrier K'.n e' ⊆ S_all \ A_open ∨
      ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_neg ∨
      ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_pos := by
    intro e' he'
    dsimp only [surf2Edges] at he'
    rw [Finset.mem_filter] at he'
    rcases he'.2.2 with ⟨f', hf'_mem, he'_sub⟩
    have hsub_img : ι_ref '' zhSimplexCarrier K'.n e' ⊆ ι_ref '' zhSimplexCarrier K'.n f' :=
      Set.image_mono (hSimplexMono K'.n e' f' he'_sub)
    rcases ((hPS4 f').mp hf'_mem).2.2 with hrem | hdn | hdp
    · exact Or.inl (Set.Subset.trans hsub_img hrem)
    · exact Or.inr (Or.inl (Set.Subset.trans hsub_img hdn))
    · exact Or.inr (Or.inr (Set.Subset.trans hsub_img hdp))

  
  have hPS6 : ∀ f' ∈ tris_ref,
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
      ι_ref '' zhSimplexCarrier K'.n f' ⊆
        E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
          |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0} ∨
      ι_ref '' zhSimplexCarrier K'.n f' ⊆
        E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
          |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0} := by
    intro f' hf'
    obtain ⟨hf_card, ⟨t', ht', hf_sub_t'⟩, hf_S⟩ := (hPS3 f').mp hf'
    rcases Finset.card_pos.mp (by omega : 0 < f'.card) with ⟨x', hx'⟩
    have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_box₁ '' closedCube3 1) :=
      ⟨Pi.single x' 1, hSingleMem K'.n _ _ (hf_sub_t' hx'),
       Or.inl (hf_S ⟨Pi.single x' 1, hSingleMem K'.n f' x' hx', rfl⟩)⟩
    obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
      hActiveIso t' ht' hex
    subst ht'_eq
    obtain ⟨v_max, hv_max, τ_max, hτ_real, _, hτ_tet, _, hv_bary, hf'_in_F, _, _⟩ :=
      hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc f' hf_sub_t' ⟨x', hx'⟩
    obtain ⟨_, _, hRemSplit, _⟩ := hFaceTrap t ht_K1 hGrid_t τ_max hτ_real hτ_tet
    let b_τ := zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_max)
    have hb_S : b_τ ∈ S_all := by
      dsimp only [b_τ]
      rw [← hv_bary]
      exact hf_S ⟨Pi.single v_max 1, hSingleMem K'.n f' v_max hv_max, rfl⟩
    by_cases hb_A : b_τ ∈ A_open
    · rcases hRemSplit.2 hb_A with hL | hR
      · exact Or.inr (Or.inl (Set.Subset.trans hf'_in_F hL))
      · exact Or.inr (Or.inr (Set.Subset.trans hf'_in_F hR))
    · exact Or.inl (Set.Subset.trans hf'_in_F (hRemSplit.1 ⟨hb_S, hb_A⟩))

  
  have hPS7 : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty →
      ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg ∧
        dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_surg := by
    intro t' ht' ⟨x', hx'⟩
    rcases Finset.mem_inter.mp hx' with ⟨hx'_t', hx'_X⟩
    exact (hActiveIso t' ht' ⟨Pi.single x' 1, hSingleMem K'.n _ _ hx'_t', hX0_act x' hx'_X⟩).1

  
  have hHit15Data : ∀ t' ∈ K'.tets,
      (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
        (E_box₁ '' closedCube3 (15 / 16))).Nonempty →
      (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
      ∃ H ∈ cells_E₁, ∃ q₃ : R3,
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          B_H (ι_ref z) ∈ polyCellSet H ∧ E_box₁ (B_H (ι_ref z)) = ι_ref z) ∧
        (∀ i : Fin 3, ∀ c ∈ ([-(15 / 16 : ℝ), -(3 / 4), 3 / 4, 15 / 16] : List ℝ),
          (q₃ i ≤ c → ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), B_H (ι_ref z) i ≤ c) ∧
          (c ≤ q₃ i → ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), c ≤ B_H (ι_ref z) i)) := by
    intro t' ht' hHit
    obtain ⟨hDistRef, hAllCube1⟩ := hBridge15 t' ht' hHit
    have ht1_mem : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
    have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_box₁ '' closedCube3 1) :=
      ⟨Pi.single t'.1 1, hSingleMem K'.n _ _ ht1_mem,
       Or.inr (hAllCube1 _ (hSingleMem K'.n _ _ ht1_mem))⟩
    obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
      hActiveIso t' ht' hex
    obtain ⟨v₃, hv₃_mem, τ₃, hτ₃_real, hb₃_rel, hτ₃_tet, _, hv₃_bary, ht'_in_F, _, _⟩ :=
      hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc
        (zhTetFinset (zhRefMapTet4 emb_t s_loc)) Finset.Subset.rfl
        ⟨_, by rw [← ht'_eq]; exact ht1_mem⟩
    obtain ⟨hPull, _, _, _⟩ := hFaceTrap t ht_K1 hGrid_t τ₃ hτ₃_real hτ₃_tet
    have hb₃_cube1 : zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ₃) ∈
        E_box₁ '' closedCube3 1 := by
      rw [← hv₃_bary]
      apply hAllCube1
      rw [ht'_eq]
      exact hSingleMem K'.n _ _ hv₃_mem
    obtain ⟨H, hH, hBH_F, hBH_trans⟩ := hPull _ hb₃_rel hb₃_cube1
    let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
    let q₃ : R3 := B_H (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ₃))
    have hz_in_F : ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z ∈ zhStdTetEmbed K₁.n t '' arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ := by
      intro z hz
      rw [ht'_eq] at hz
      exact ht'_in_F ⟨z, hz, rfl⟩
    refine ⟨hDistRef, H, hH, q₃, fun z hz => hBH_F _ (hz_in_F z hz), ?_⟩
    intro i c hc
    have hc5 : c ∈ ([-(15 / 16 : ℝ), -(3 / 4), 0, 3 / 4, 15 / 16] : List ℝ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with rfl | rfl | rfl | rfl <;> simp
    refine ⟨fun hle z hz => ((hBH_trans i c hc5).2 _ hb₃_rel _ (hz_in_F z hz)).1 hle,
            fun hge z hz => ((hBH_trans i c hc5).2 _ hb₃_rel _ (hz_in_F z hz)).2 hge⟩

  
  have hPS8 : ∀ t' ∈ K'.tets,
      (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
        (E_box₁ '' closedCube3 (15 / 16))).Nonempty →
      (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
      ∃ H ∈ cells_E₁,
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          B_H (ι_ref z) ∈ polyCellSet H ∧ E_box₁ (B_H (ι_ref z)) = ι_ref z) ∧
        ((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
         (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 3 / 4 ≤ |B_H (ι_ref z) 2|)) := by
    intro t' ht' hHit
    obtain ⟨hDistRef, H, hH, q₃, hBH_all, hTrans15⟩ := hHit15Data t' ht' hHit
    exact ⟨hDistRef, H, hH, hBH_all, (hSeamEngine t' ht' H hH q₃ hBH_all hTrans15).1⟩

  
  have hPS9 : ∀ t' ∈ K'.tets,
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
                E_box₁ (B_H (ι_ref w)) = ι_ref w) := by
    intro t' ht'
    by_cases hHit : (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
        (E_box₁ '' closedCube3 (15 / 16))).Nonempty
    · obtain ⟨_, H, hH, q₃, hBH_all, hTrans15⟩ := hHit15Data t' ht' hHit
      exact (hSeamEngine t' ht' H hH q₃ hBH_all hTrans15).2
    · right
      refine ⟨?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hz_carr : ι_ref z ∈ K₁.carrier := by
          rw [← hImgRef_K']
          exact ⟨z, ⟨t', ht', hz⟩, rfl⟩
        refine ⟨hz_carr, ?_⟩
        rintro ⟨q, hq_open, hEq⟩
        exact hHit ⟨ι_ref z, ⟨z, hz, rfl⟩, ⟨q, fun i => le_of_lt (hq_open i), hEq⟩⟩
      · intro z hz hw_in15
        exfalso
        exact hHit ⟨ι_ref z, ⟨z, hz, rfl⟩, hw_in15⟩

  
  have hPS11 : ∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
      (∀ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) →
        (ι_ref z ∈ S_all → s' ⊆ X₀_ref ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all) ∧
        (ι_ref z ∈ D_neg →
          s' ⊆ X₀' ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg ∧
          ∃ H ∈ cells_E₁, ∀ w ∈ zhSimplexCarrier K'.n s',
            cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w) ∈ polyCellSet H ∧
            E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w)) = ι_ref w) ∧
        (ι_ref z ∈ D_pos →
          s' ⊆ X₀' ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos ∧
          ∃ H ∈ cells_E₁, ∀ w ∈ zhSimplexCarrier K'.n s',
            cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w) ∈ polyCellSet H ∧
            E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w)) = ι_ref w)) := by
    intro t' ht' s' hs'_sub hs'_ne z hz hz_pos
    have hz_t' : z ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
      hSimplexMono K'.n s' (zhTetFinset t') hs'_sub hz
    refine ⟨fun hz_S => ?_, fun hz_Dn => ?_, fun hz_Dp => ?_⟩
    · obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
        hActiveIso t' ht' ⟨z, hz_t', Or.inl hz_S⟩
      subst ht'_eq
      obtain ⟨_, _, τ_max, hτ_real, _, hτ_tet, _, _, hs'_in_F, hPosLand, _⟩ :=
        hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc s' hs'_sub hs'_ne
      obtain ⟨u_z, hu_z_rel, hι_z⟩ := hPosLand z hz hz_pos
      obtain ⟨_, hStrata, _, _⟩ := hFaceTrap t ht_K1 hGrid_t τ_max hτ_real hτ_tet
      have hF_S : zhStdTetEmbed K₁.n t '' arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ_max ⊆ S_all :=
        (hStrata u_z hu_z_rel).1 (by rw [← hι_z]; exact hz_S)
      have hs'_S : ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all := Set.Subset.trans hs'_in_F hF_S
      exact ⟨fun v' hv' => (hX0Ref_iff v').mpr (hs'_S ⟨Pi.single v' 1, hSingleMem K'.n s' v' hv', rfl⟩), hs'_S⟩
    · obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
        hActiveIso t' ht' ⟨z, hz_t', Or.inr (hDneg_sub_cube1 hz_Dn)⟩
      subst ht'_eq
      obtain ⟨_, _, τ_max, hτ_real, _, hτ_tet, _, _, hs'_in_F, hPosLand, _⟩ :=
        hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc s' hs'_sub hs'_ne
      obtain ⟨u_z, hu_z_rel, hι_z⟩ := hPosLand z hz hz_pos
      obtain ⟨hPull, hStrata, _, _⟩ := hFaceTrap t ht_K1 hGrid_t τ_max hτ_real hτ_tet
      have hu_z_Dn : zhStdTetEmbed K₁.n t u_z ∈ D_neg := by rwa [← hι_z]
      have hs'_Dn : ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg :=
        Set.Subset.trans hs'_in_F ((hStrata u_z hu_z_rel).2.1 hu_z_Dn)
      obtain ⟨H, hH, hBH_F, _⟩ := hPull u_z hu_z_rel (hDneg_sub_cube1 hu_z_Dn)
      refine ⟨fun v' hv' => (hX0Prime_iff v').mpr (Or.inr (Or.inl
          (hs'_Dn ⟨Pi.single v' 1, hSingleMem K'.n s' v' hv', rfl⟩))),
        hs'_Dn, H, hH, fun w hw => hBH_F _ (hs'_in_F ⟨w, hw, rfl⟩)⟩
    · obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
        hActiveIso t' ht' ⟨z, hz_t', Or.inr (hDpos_sub_cube1 hz_Dp)⟩
      subst ht'_eq
      obtain ⟨_, _, τ_max, hτ_real, _, hτ_tet, _, _, hs'_in_F, hPosLand, _⟩ :=
        hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc s' hs'_sub hs'_ne
      obtain ⟨u_z, hu_z_rel, hι_z⟩ := hPosLand z hz hz_pos
      obtain ⟨hPull, hStrata, _, _⟩ := hFaceTrap t ht_K1 hGrid_t τ_max hτ_real hτ_tet
      have hu_z_Dp : zhStdTetEmbed K₁.n t u_z ∈ D_pos := by rwa [← hι_z]
      have hs'_Dp : ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos :=
        Set.Subset.trans hs'_in_F ((hStrata u_z hu_z_rel).2.2 hu_z_Dp)
      obtain ⟨H, hH, hBH_F, _⟩ := hPull u_z hu_z_rel (hDpos_sub_cube1 hu_z_Dp)
      refine ⟨fun v' hv' => (hX0Prime_iff v').mpr (Or.inr (Or.inr
          (hs'_Dp ⟨Pi.single v' 1, hSingleMem K'.n s' v' hv', rfl⟩))),
        hs'_Dp, H, hH, fun w hw => hBH_F _ (hs'_in_F ⟨w, hw, rfl⟩)⟩

  
  have hPS12 : ∀ t' ∈ K'.tets, ∀ f' ⊆ zhTetFinset t', f'.card = 3 →
      (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨ ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos) →
      ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        (∀ v ∈ zhTetFinset t', 0 < z v) →
        ∀ q_z ∈ openCube3 (15 / 16), E_box₁ q_z = ι_ref z →
          max (|q_z 0|) (|q_z 1|) < 3 / 4 →
          ((|q_z 2| < 3 / 4 →
            ∀ v' ∈ zhTetFinset t' \ f',
              ∃ q ∈ closedCube3 (15 / 16), E_box₁ q = ι_ref (Pi.single v' 1) ∧
                max (|q 0|) (|q 1|) < 3 / 4 ∧ |q 2| < 3 / 4) ∧
           (3 / 4 < |q_z 2| →
            ∀ v' ∈ zhTetFinset t' \ f',
              ∃ q ∈ closedCube3 (15 / 16), E_box₁ q = ι_ref (Pi.single v' 1) ∧
                max (|q 0|) (|q 1|) < 3 / 4 ∧ 3 / 4 < |q 2|)) := by
    intro t' ht' f' hf'_sub hf'_card hf'_cap z hz hz_pos q_z hq_z15 hEq_z hqz_xy
    have hq_z1 : q_z ∈ closedCube3 1 := fun i => le_trans (le_of_lt (hq_z15 i)) (by norm_num)
    have hcard_t' : (zhTetFinset t').card = 4 := hCard4' t' ht'
    have ht1_mem : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
    obtain ⟨_, t, ht_K1, hGrid_t, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, ht'_eq⟩ :=
      hActiveIso t' ht' ⟨z, hz, Or.inr ⟨q_z, hq_z1, hEq_z⟩⟩
    subst ht'_eq
    let T := zhTetFinset (zhRefMapTet4 emb_t s_loc)
    obtain ⟨v₃, hv₃_T, τ₃, hτ₃_real, hb₃_rel, hτ₃_tet, _, hv₃_bary, hT_in_F, hPosLand, hFull⟩ :=
      hFlagSub t ht_K1 hGrid_t emb_t s_loc hInj_emb hPos_emb hs_loc T Finset.Subset.rfl ⟨_, ht1_mem⟩
    obtain ⟨hrk3, hSubFaceRel⟩ := hFull rfl
    obtain ⟨u_z, hu_z_rel, hι_z⟩ := hPosLand z hz hz_pos
    obtain ⟨hPull, hStrata, _, hExcl⟩ := hFaceTrap t ht_K1 hGrid_t τ₃ hτ₃_real hτ₃_tet
    obtain ⟨_, hNotDn, hNotDp⟩ := hExcl hrk3

    
    have hv₃_not_f' : v₃ ∉ f' := by
      intro hv₃_f'
      let z_f : Fin K'.n → ℝ := fun v => if v ∈ f' then (1 / 3 : ℝ) else 0
      have hz_f_mem : z_f ∈ zhSimplexCarrier K'.n f' := by
        refine ⟨fun i => ?_, ?_, fun i hi => if_neg hi⟩
        · dsimp only [z_f]; split_ifs <;> norm_num
        · dsimp only [z_f]
          have hsub : ∑ i : Fin K'.n, (if i ∈ f' then (1 / 3 : ℝ) else 0) =
              ∑ _i ∈ f', (1 / 3 : ℝ) := by
            calc ∑ i : Fin K'.n, (if i ∈ f' then (1 / 3 : ℝ) else 0)
                = ∑ i ∈ f', (if i ∈ f' then (1 / 3 : ℝ) else 0) :=
                  (Finset.sum_subset (Finset.subset_univ f') (fun i _ hi => if_neg hi)).symm
              _ = ∑ _i ∈ f', (1 / 3 : ℝ) :=
                  Finset.sum_congr rfl (fun i hi => if_pos hi)
          rw [hsub, Finset.sum_const, hf'_card, nsmul_eq_mul]
          norm_num
      obtain ⟨u_f, hu_f_rel, hι_f⟩ :=
        hSubFaceRel f' hf'_sub hv₃_f' z_f hz_f_mem (fun v hv => by simp [z_f, hv])
      have hw_f_img : zhStdTetEmbed K₁.n t u_f ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
        ⟨z_f, hz_f_mem, hι_f⟩
      rcases hf'_cap with hDn | hDp
      · exact hNotDn ((hStrata u_f hu_f_rel).2.1 (hDn hw_f_img))
      · exact hNotDp ((hStrata u_f hu_f_rel).2.2 (hDp hw_f_img))

    have hins_eq : insert v₃ f' = T := by
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv₃_T, hf'_sub⟩) ?_
      rw [Finset.card_insert_of_notMem hv₃_not_f', hf'_card, hcard_t']

    have hv'_eq_v3 : ∀ v' ∈ T \ f', v' = v₃ := by
      intro v' hv'
      rcases Finset.mem_sdiff.mp hv' with ⟨hv'_T, hv'_nf⟩
      rw [← hins_eq] at hv'_T
      rcases Finset.mem_insert.mp hv'_T with rfl | hv'_in
      · rfl
      · exact False.elim (hv'_nf hv'_in)

    have huz_cube1 : zhStdTetEmbed K₁.n t u_z ∈ E_box₁ '' closedCube3 1 :=
      ⟨q_z, hq_z1, hEq_z.trans hι_z⟩
    obtain ⟨H, hH, hBH_F, hBH_trans⟩ := hPull u_z hu_z_rel huz_cube1
    let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
    have huz_F : zhStdTetEmbed K₁.n t u_z ∈
        zhStdTetEmbed K₁.n t '' arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ :=
      hT_in_F ⟨z, hz, hι_z⟩
    have hBH_uz_eq : B_H (zhStdTetEmbed K₁.n t u_z) = q_z :=
      hInj_Ebox (hCellSub1 H hH _ (hBH_F _ huz_F).1) hq_z1
        ((hBH_F _ huz_F).2.trans (hι_z.symm.trans hEq_z.symm))

    let q : R3 := B_H (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ₃))
    have hb₃_F : zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ₃) ∈
        zhStdTetEmbed K₁.n t '' arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ := by
      rw [← hv₃_bary]
      exact hT_in_F ⟨Pi.single v₃ 1, hSingleMem K'.n T v₃ hv₃_T, rfl⟩
    have hEq_q : E_box₁ q = ι_ref (Pi.single v₃ 1) :=
      (hBH_F _ hb₃_F).2.trans hv₃_bary.symm
    have hq_15 : q ∈ closedCube3 (15 / 16) := by
      intro i
      rcases abs_lt.mp (hq_z15 i) with ⟨hlo, hhi⟩
      have hq_lo : -(15 / 16 : ℝ) < q i :=
        ((hBH_trans i (-(15 / 16)) (by simp)).1 u_z hu_z_rel _ hb₃_rel).2.mp
          (by rw [hBH_uz_eq]; exact hlo)
      have hq_hi : q i < 15 / 16 :=
        ((hBH_trans i (15 / 16) (by simp)).1 u_z hu_z_rel _ hb₃_rel).1.mp
          (by rw [hBH_uz_eq]; exact hhi)
      exact abs_le.mpr ⟨le_of_lt hq_lo, le_of_lt hq_hi⟩
    have hq_xy : max (|q 0|) (|q 1|) < 3 / 4 := by
      rcases abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hqz_xy) with ⟨h0_lo, h0_hi⟩
      rcases abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hqz_xy) with ⟨h1_lo, h1_hi⟩
      have hq0_lo : -(3 / 4 : ℝ) < q 0 :=
        ((hBH_trans 0 (-(3 / 4)) (by simp)).1 u_z hu_z_rel _ hb₃_rel).2.mp
          (by rw [hBH_uz_eq]; exact h0_lo)
      have hq0_hi : q 0 < 3 / 4 :=
        ((hBH_trans 0 (3 / 4) (by simp)).1 u_z hu_z_rel _ hb₃_rel).1.mp
          (by rw [hBH_uz_eq]; exact h0_hi)
      have hq1_lo : -(3 / 4 : ℝ) < q 1 :=
        ((hBH_trans 1 (-(3 / 4)) (by simp)).1 u_z hu_z_rel _ hb₃_rel).2.mp
          (by rw [hBH_uz_eq]; exact h1_lo)
      have hq1_hi : q 1 < 3 / 4 :=
        ((hBH_trans 1 (3 / 4) (by simp)).1 u_z hu_z_rel _ hb₃_rel).1.mp
          (by rw [hBH_uz_eq]; exact h1_hi)
      exact max_lt (abs_lt.mpr ⟨hq0_lo, hq0_hi⟩) (abs_lt.mpr ⟨hq1_lo, hq1_hi⟩)
    refine ⟨fun hqz_lt v' hv' => ?_, fun hqz_gt v' hv' => ?_⟩
    · rw [hv'_eq_v3 v' hv']
      rcases abs_lt.mp hqz_lt with ⟨hz_lo, hz_hi⟩
      have hq2_lo : -(3 / 4 : ℝ) < q 2 :=
        ((hBH_trans 2 (-(3 / 4)) (by simp)).1 u_z hu_z_rel _ hb₃_rel).2.mp
          (by rw [hBH_uz_eq]; exact hz_lo)
      have hq2_hi : q 2 < 3 / 4 :=
        ((hBH_trans 2 (3 / 4) (by simp)).1 u_z hu_z_rel _ hb₃_rel).1.mp
          (by rw [hBH_uz_eq]; exact hz_hi)
      exact ⟨q, hq_15, hEq_q, hq_xy, abs_lt.mpr ⟨hq2_lo, hq2_hi⟩⟩
    · rw [hv'_eq_v3 v' hv']
      rcases lt_abs.mp hqz_gt with hz_pos' | hz_neg'
      · have hq2_gt : 3 / 4 < q 2 :=
          ((hBH_trans 2 (3 / 4) (by simp)).1 u_z hu_z_rel _ hb₃_rel).2.mp
            (by rw [hBH_uz_eq]; exact hz_pos')
        exact ⟨q, hq_15, hEq_q, hq_xy, lt_of_lt_of_le hq2_gt (le_abs_self _)⟩
      · have hq2_lt : q 2 < -(3 / 4 : ℝ) :=
          ((hBH_trans 2 (-(3 / 4)) (by simp)).1 u_z hu_z_rel _ hb₃_rel).1.mp
            (by rw [hBH_uz_eq]; linarith)
        exact ⟨q, hq_15, hEq_q, hq_xy, lt_of_lt_of_le (by linarith : (3 / 4 : ℝ) < -q 2) (neg_le_abs _)⟩

  exact ⟨hPS1, hPS2, hPS3, hPS4, hPS5, hPS6, hPS7, hPS8, hPS9, hPS10, hPS11, hPS12⟩

