import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part073
import Submission.ConwayDiagram.ZeroHandle.Part074

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1sa_signs_and_three_barriers : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SA1CellInvAndScaleSpec W₁₁ t₀ K₁ ι₁ X₀₁ η_col δ_sep
        E_safe cells_E t_of_cell δ_surg →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SA1SurfacesAndTrichotomySpec W₁₁ t₀ K₁ X₀₁ E_safe K' ι_K' ι_ref →
      (∀ v : Fin K'.n,
        fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 0 ↔
          v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref) ∧
      (∀ t' ∈ K'.tets,
        (zhTetFinset t' ∩ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref).Nonempty →
        ∀ v ∈ zhTetFinset t', v ∉ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref →
          (fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = -1 ∨
           fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 1)) ∧
      (∀ t' ∈ K'.tets,
        (zhTetFinset t' ∩ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref).Nonempty →
        ¬ ((∃ u ∈ zhTetFinset t',
              fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref u = -1) ∧
           (∃ w ∈ zhTetFinset t',
              fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref w = 1))) ∧
      (∀ f' ∈ fc1SurfTris K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref),
        (∃ t_neg ∈ K'.tets, f' ⊆ zhTetFinset t_neg ∧
          ∀ u ∈ zhTetFinset t_neg \ f',
            fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref u = -1) ∧
        (∃ t_pos ∈ K'.tets, f' ⊆ zhTetFinset t_pos ∧
          ∀ u ∈ zhTetFinset t_pos \ f',
            fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref u = 1)) ∧
      (∀ t' ∈ K'.tets, ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        let w_u := ι_ref (Pi.single u 1)
        let w_v := ι_ref (Pi.single v 1)
        (u ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref → 1 - η_col < fc1sMu K₁ X₀₁ w_v) ∧
        (w_u ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2} →
          w_v ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4} ∨
          w_v ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) ∨
          (w_v ∉ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) ∧
           1 - η_col < fc1sMu K₁ X₀₁ w_v ∧
           fc1saAmbSign K₁ X₀₁ σ₁ η_col w_v = -ε_star)) ∧
        (w_u ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 1 / 2} →
          w_v ∈ (E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}) ∪
            surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) →
          w_v ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}) ∧
        (w_u ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| ≤ 1 / 2} →
          w_v ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4})) :=
by
  classical
  have hInner_mkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hInner_axis : ∀ (j : Fin 3) (x : R3), inner ℝ (arrAxisVec j) x = x j := by
    intro j x
    unfold arrAxisVec
    rw [hInner_mkR3]
    fin_cases j <;> simp

  have hSimp_single : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => Pi.single_eq_of_ne (fun h : i = v => hi (h ▸ hv)) 1⟩
    · by_cases h : i = v <;> simp [h]
    · exact Fintype.sum_pi_single' v (1 : ℝ)

  have hSimp_sum : ∀ {n : ℕ} {s : Finset (Fin n)} {z : Fin n → ℝ},
      z ∈ zhSimplexCarrier n s → z = ∑ v ∈ s, z v • (Pi.single v (1 : ℝ) : Fin n → ℝ) := by
    intro n s z hz
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hEq : (∑ v ∈ s, z v * (Pi.single v (1 : ℝ) : Fin n → ℝ) i) =
        ∑ v ∈ s, Pi.single v (z v) i := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : i = v <;> simp [h]
    rw [hEq, Finset.sum_pi_single]
    split_ifs with his
    · rfl
    · exact hz.2.2 i his

  have hSimp_lineMap : ∀ {n : ℕ} {s : Finset (Fin n)} {x y : Fin n → ℝ} {θ : ℝ},
      x ∈ zhSimplexCarrier n s → y ∈ zhSimplexCarrier n s →
      0 ≤ θ → θ ≤ 1 → AffineMap.lineMap x y θ ∈ zhSimplexCarrier n s := by
    intro n s x y θ hx hy hθ0 hθ1
    rw [AffineMap.lineMap_apply_module]
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (hx.1 i)) (mul_nonneg hθ0 (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  have hSimp_closed : ∀ (n : ℕ) (s : Finset (Fin n)), IsClosed (zhSimplexCarrier n s) := by
    intro n s
    have hEq : zhSimplexCarrier n s =
        ((⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | ∑ i : Fin n, w i = 1}) ∩
        (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
      ext w; simp [zhSimplexCarrier, and_assoc]
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases his : i ∈ s
    · have hS : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [his]
      rw [hS]; exact isClosed_univ
    · have hS : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
        ext w; simp [his]
      rw [hS]; exact isClosed_eq (continuous_apply i) continuous_const

  have hSimp_compact : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (hSimp_closed n s) ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

  have hClosedCube_compact : ∀ (R : ℝ), 0 ≤ R → IsCompact (closedCube3 R) := by
    intro R hR
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hClosed : IsClosed (closedCube3 R) := by
      have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * R)) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ R ^ 2 := by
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

  have hNoAffInj1D : ∀ {n : ℕ} (f' : Finset (Fin n)) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ),
      f'.card = 3 → ¬ Set.InjOn g (zhSimplexCarrier n f') := by
    have hSorted : ∀ {n : ℕ} (f' : Finset (Fin n)) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (a b c : Fin n),
        a ∈ f' → b ∈ f' → c ∈ f' → a ≠ b → b ≠ c →
        g (Pi.single a 1) ≤ g (Pi.single b 1) →
        g (Pi.single b 1) ≤ g (Pi.single c 1) →
        ¬ Set.InjOn g (zhSimplexCarrier n f') := by
      intro n f' g a b c ha hb hc hab hbc hgab hgbc hInj
      have ha_m := hSimp_single ha
      have hb_m := hSimp_single hb
      have hc_m := hSimp_single hc
      have hab_ne : (Pi.single a (1 : ℝ) : Fin n → ℝ) ≠ Pi.single b 1 := by
        intro h; have := congrFun h a; simp [hab] at this
      have hbc_ne : (Pi.single b (1 : ℝ) : Fin n → ℝ) ≠ Pi.single c 1 := by
        intro h; have := congrFun h b; simp [hbc] at this
      have hlt1 : g (Pi.single a 1) < g (Pi.single b 1) :=
        lt_of_le_of_ne hgab (fun heq => hab_ne (hInj ha_m hb_m heq))
      have hlt2 : g (Pi.single b 1) < g (Pi.single c 1) :=
        lt_of_le_of_ne hgbc (fun heq => hbc_ne (hInj hb_m hc_m heq))
      have hden : 0 < g (Pi.single c 1) - g (Pi.single a 1) := by linarith
      let θ : ℝ := (g (Pi.single b 1) - g (Pi.single a 1)) /
        (g (Pi.single c 1) - g (Pi.single a 1))
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hden)
      have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
      let z_ac := AffineMap.lineMap (Pi.single a (1 : ℝ) : Fin n → ℝ) (Pi.single c 1) θ
      have hz_m : z_ac ∈ zhSimplexCarrier n f' := hSimp_lineMap ha_m hc_m hθ0 hθ1
      have hgz : g z_ac = g (Pi.single b 1) := by
        dsimp [z_ac]
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        simp only [smul_eq_mul]
        dsimp [θ]
        field_simp [ne_of_gt hden]
        ring
      have hz_eq : z_ac = Pi.single b 1 := hInj hz_m hb_m hgz
      have hb_eval := congrFun hz_eq b
      dsimp [z_ac] at hb_eval
      rw [AffineMap.lineMap_apply_module] at hb_eval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hbc, Pi.single_eq_same] at hb_eval
      linarith
    intro n f' g hcard
    rcases Finset.card_eq_three.mp hcard with ⟨v₀, v₁, v₂, h01, h02, h12, rfl⟩
    have hv₀ : v₀ ∈ ({v₀, v₁, v₂} : Finset (Fin n)) := by simp
    have hv₁ : v₁ ∈ ({v₀, v₁, v₂} : Finset (Fin n)) := by simp
    have hv₂ : v₂ ∈ ({v₀, v₁, v₂} : Finset (Fin n)) := by simp
    rcases le_total (g (Pi.single v₀ 1)) (g (Pi.single v₁ 1)) with h01_le | h10_le <;>
    rcases le_total (g (Pi.single v₁ 1)) (g (Pi.single v₂ 1)) with h12_le | h21_le <;>
    rcases le_total (g (Pi.single v₀ 1)) (g (Pi.single v₂ 1)) with h02_le | h20_le
    · exact hSorted _ g v₀ v₁ v₂ hv₀ hv₁ hv₂ h01 h12 h01_le h12_le
    · exact hSorted _ g v₀ v₁ v₂ hv₀ hv₁ hv₂ h01 h12 h01_le h12_le
    · exact hSorted _ g v₀ v₂ v₁ hv₀ hv₂ hv₁ h02 h12.symm h02_le h21_le
    · exact hSorted _ g v₂ v₀ v₁ hv₂ hv₀ hv₁ h02.symm h01 h20_le h01_le
    · exact hSorted _ g v₁ v₀ v₂ hv₁ hv₀ hv₂ h01.symm h02 h10_le h02_le
    · exact hSorted _ g v₁ v₂ v₀ hv₁ hv₂ hv₀ h12 h02.symm h12_le h20_le
    · exact hSorted _ g v₂ v₁ v₀ hv₂ hv₁ hv₀ h12.symm h01.symm h21_le h10_le
    · exact hSorted _ g v₂ v₁ v₀ hv₂ hv₁ hv₀ h12.symm h01.symm h21_le h10_le

  have hCubePlaneIntCentroid :
      ∀ {n : ℕ} (v₀ v₁ v₂ : Fin n) (Ψ : (Fin n → ℝ) →ᵃ[ℝ] R3) (z_const : ℝ),
        v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
        let f' : Finset (Fin n) := {v₀, v₁, v₂}
        let z_b : Fin n → ℝ := (1 / 3 : ℝ) • Pi.single v₀ 1 +
          (1 / 3 : ℝ) • Pi.single v₁ 1 + (1 / 3 : ℝ) • Pi.single v₂ 1
        Set.InjOn Ψ (zhSimplexCarrier n f') →
        (∀ y ∈ zhSimplexCarrier n f', Ψ y ∈ closedCube3 1) →
        (∀ y ∈ zhSimplexCarrier n f', (Ψ y) 2 = z_const) →
        max (|(Ψ z_b) 0|) (|(Ψ z_b) 1|) < 1 := by
    intro n v₀ v₁ v₂ Ψ z_const h01 h02 h12 f' z_b hInj hCube hZ2
    have hCard : f'.card = 3 := Finset.card_eq_three.mpr ⟨v₀, v₁, v₂, h01, h02, h12, rfl⟩
    have hv₀ : v₀ ∈ f' := by simp [f']
    have hv₁ : v₁ ∈ f' := by simp [f']
    have hv₂ : v₂ ∈ f' := by simp [f']
    let e₀ : Fin n → ℝ := Pi.single v₀ 1
    let e₁ : Fin n → ℝ := Pi.single v₁ 1
    let e₂ : Fin n → ℝ := Pi.single v₂ 1
    have he₀ : e₀ ∈ zhSimplexCarrier n f' := hSimp_single hv₀
    have he₁ : e₁ ∈ zhSimplexCarrier n f' := hSimp_single hv₁
    have he₂ : e₂ ∈ zhSimplexCarrier n f' := hSimp_single hv₂
    have hzb_mem : z_b ∈ zhSimplexCarrier n f' := by
      have hEq : z_b = AffineMap.lineMap e₀ (AffineMap.lineMap e₁ e₂ (1 / 2 : ℝ)) (2 / 3 : ℝ) := by
        ext i
        simp only [z_b, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hEq]
      exact hSimp_lineMap he₀ (hSimp_lineMap he₁ he₂ (by norm_num) (by norm_num))
        (by norm_num) (by norm_num)
    have hΨ_expand : ∀ y ∈ zhSimplexCarrier n f',
        Ψ y = Ψ e₀ + y v₁ • (Ψ e₁ - Ψ e₀) + y v₂ • (Ψ e₂ - Ψ e₀) := by
      intro y hy
      have hy_sum := hSimp_sum hy
      have hyv0 : y v₀ = 1 - y v₁ - y v₂ := by
        have h1 : ∑ v ∈ f', y v = 1 := by
          rw [← hy.2.1]
          exact Finset.sum_subset (Finset.subset_univ f') (fun j _ hj => hy.2.2 j hj)
        have h2 : ∑ v ∈ f', y v = y v₀ + y v₁ + y v₂ := by
          dsimp [f']
          rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
            Finset.sum_singleton]
          ring
        linarith
      have hy_diff : y - e₀ = y v₁ • (e₁ - e₀) + y v₂ • (e₂ - e₀) := by
        conv_lhs => rw [hy_sum]
        dsimp [f']
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton, hyv0]
        ext i
        simp only [e₀, e₁, e₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hmap : Ψ y = Ψ.linear (y - e₀) +ᵥ Ψ e₀ := by
        conv_lhs => rw [show y = (y - e₀) +ᵥ e₀ by simp [vadd_eq_add]]
        exact Ψ.map_vadd e₀ (y - e₀)
      have hlin1 : Ψ.linear e₁ - Ψ.linear e₀ = Ψ e₁ - Ψ e₀ := by
        simpa [vsub_eq_sub] using (Ψ.linear_apply_vsub e₁ e₀)
      have hlin2 : Ψ.linear e₂ - Ψ.linear e₀ = Ψ e₂ - Ψ e₀ := by
        simpa [vsub_eq_sub] using (Ψ.linear_apply_vsub e₂ e₀)
      rw [hmap, hy_diff, map_add, map_smul, map_smul, map_sub, map_sub, hlin1, hlin2, vadd_eq_add]
      abel
    have hzb_v1 : z_b v₁ = 1 / 3 := by
      simp [z_b, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12]
    have hzb_v2 : z_b v₂ = 1 / 3 := by
      simp [z_b, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm]
    have hΨ_zb : Ψ z_b = (1 / 3 : ℝ) • Ψ e₀ + (1 / 3 : ℝ) • Ψ e₁ + (1 / 3 : ℝ) • Ψ e₂ := by
      rw [hΨ_expand z_b hzb_mem, hzb_v1, hzb_v2]
      ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hCoordLt : ∀ i₀ : Fin 3, i₀ = 0 ∨ i₀ = 1 → |(Ψ z_b) i₀| < 1 := by
      intro i₀ hi₀
      have hle1 : |(Ψ z_b) i₀| ≤ 1 := hCube z_b hzb_mem i₀
      rcases lt_or_eq_of_le hle1 with hlt | heq
      · exact hlt
      · exfalso
        have hc0 := abs_le.mp (hCube e₀ he₀ i₀)
        have hc1 := abs_le.mp (hCube e₁ he₁ i₀)
        have hc2 := abs_le.mp (hCube e₂ he₂ i₀)
        have hzb_coord : (Ψ z_b) i₀ = (1 / 3 : ℝ) * ((Ψ e₀) i₀ + (Ψ e₁) i₀ + (Ψ e₂) i₀) := by
          rw [hΨ_zb]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hConst_i0 : (Ψ e₁) i₀ = (Ψ e₀) i₀ ∧ (Ψ e₂) i₀ = (Ψ e₀) i₀ := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with hp1 | hm1
          · constructor <;> linarith
          · constructor <;> linarith
        have hAll_i0 : ∀ y ∈ zhSimplexCarrier n f', (Ψ y) i₀ = (Ψ e₀) i₀ := by
          intro y hy
          rw [hΨ_expand y hy]
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            hConst_i0.1, hConst_i0.2, sub_self, mul_zero, add_zero]
        let i₁ : Fin 3 := if i₀ = 0 then 1 else 0
        let projLin : R3 →ₗ[ℝ] ℝ :=
          { toFun := fun q => q i₁
            map_add' := fun p q => by simp [PiLp.add_apply]
            map_smul' := fun r q => by simp [PiLp.smul_apply, smul_eq_mul] }
        let g : (Fin n → ℝ) →ᵃ[ℝ] ℝ := projLin.toAffineMap.comp Ψ
        refine hNoAffInj1D f' g hCard ?_
        intro y₁ hy₁ y₂ hy₂ hg_eq
        have hi₁_eq : (Ψ y₁) i₁ = (Ψ y₂) i₁ := hg_eq
        have hΨ_eq : Ψ y₁ = Ψ y₂ := by
          ext j
          rcases hi₀ with rfl | rfl
          · fin_cases j
            · exact (hAll_i0 y₁ hy₁).trans (hAll_i0 y₂ hy₂).symm
            · exact hi₁_eq
            · exact (hZ2 y₁ hy₁).trans (hZ2 y₂ hy₂).symm
          · fin_cases j
            · exact hi₁_eq
            · exact (hAll_i0 y₁ hy₁).trans (hAll_i0 y₂ hy₂).symm
            · exact (hZ2 y₁ hy₁).trans (hZ2 y₂ hy₂).symm
        exact hInj hy₁ hy₂ hΨ_eq
    exact max_lt (hCoordLt 0 (Or.inl rfl)) (hCoordLt 1 (Or.inr rfl))

  have hHomTet_sub : wtClosedHomTet (11 / 32) ⊆ wtClosedHomTet (3 / 8) := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
    refine ⟨(1 / 12 : ℝ) • wtBary3 + (11 / 12 : ℝ) • v, ?_, ?_⟩
    · have hb0 : wtBary3 0 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      have hb1 : wtBary3 1 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      have hb2 : wtBary3 2 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, hb1, hb2] <;>
        linarith
    · ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hR3_sum_apply : ∀ {α : Type} (s : Finset α) (f : α → R3) (j : Fin 3),
      (∑ x ∈ s, f x).ofLp j = ∑ x ∈ s, (f x).ofLp j := by
    intro α s f j
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]

  have hStdEmbed_aff : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n)
      {α : Type} (s : Finset α) (c : α → ℝ) (b : α → R3),
      (∑ k ∈ s, c k = 1) →
      zhStdTetEmbed n t (∑ k ∈ s, c k • b k) =
        ∑ k ∈ s, c k • zhStdTetEmbed n t (b k) := by
    intro n t α s c b hsum
    have hVec : ∀ x : R3,
        zhStdTetEmbed n t x =
          (1 - x 0 - x 1 - x 2) • Pi.single t.1 (1 : ℝ) +
          (x 0) • Pi.single t.2.1 (1 : ℝ) +
          (x 1) • Pi.single t.2.2.1 (1 : ℝ) +
          (x 2) • Pi.single t.2.2.2 (1 : ℝ) := fun _ => rfl
    ext j
    rw [hVec]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc0 : (∑ k ∈ s, c k • b k) 0 = ∑ k ∈ s, c k * (b k) 0 := by
      rw [hR3_sum_apply]; simp
    have hc1 : (∑ k ∈ s, c k • b k) 1 = ∑ k ∈ s, c k * (b k) 1 := by
      rw [hR3_sum_apply]; simp
    have hc2 : (∑ k ∈ s, c k • b k) 2 = ∑ k ∈ s, c k * (b k) 2 := by
      rw [hR3_sum_apply]; simp
    have h1_eq : 1 - (∑ k ∈ s, c k * b k 0) - (∑ k ∈ s, c k * b k 1) - (∑ k ∈ s, c k * b k 2) =
        ∑ k ∈ s, c k * (1 - b k 0 - b k 1 - b k 2) := by
      conv_lhs => rw [← hsum]
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hc0, hc1, hc2, h1_eq]
    have hExpand : ∀ k ∈ s,
        c k * (zhStdTetEmbed n t (b k) j) =
          c k * (1 - b k 0 - b k 1 - b k 2) * (Pi.single t.1 (1 : ℝ) : Fin n → ℝ) j +
          c k * (b k 0) * (Pi.single t.2.1 (1 : ℝ) : Fin n → ℝ) j +
          c k * (b k 1) * (Pi.single t.2.2.1 (1 : ℝ) : Fin n → ℝ) j +
          c k * (b k 2) * (Pi.single t.2.2.2 (1 : ℝ) : Fin n → ℝ) j := by
      intro k _
      rw [hVec (b k)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hExpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_mul]

  have hPull_eval : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (α : Fin n → ℝ) (x : R3),
      (∑ j : Fin n, zhStdTetEmbed n t x j = 1) ∧
      zhRefEvalLin α (zhStdTetEmbed n t x) =
        inner ℝ (zhRefPullPlane t α).1 x - (zhRefPullPlane t α).2 := by
    intro n t α x
    have hLinSingle : ∀ v : Fin n, zhRefEvalLin α (Pi.single v (1 : ℝ)) = α v := by
      intro v
      unfold zhRefEvalLin
      rw [Finset.sum_eq_single v]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have hLinComb : ∀ (c₀ c₁ c₂ c₃ : ℝ),
        zhRefEvalLin α (c₀ • Pi.single t.1 1 + c₁ • Pi.single t.2.1 1 +
          c₂ • Pi.single t.2.2.1 1 + c₃ • Pi.single t.2.2.2 1) =
        c₀ * α t.1 + c₁ * α t.2.1 + c₂ * α t.2.2.1 + c₃ * α t.2.2.2 := by
      intro c₀ c₁ c₂ c₃
      unfold zhRefEvalLin
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have hMul : ∀ (c : ℝ) (v : Fin n),
          (∑ x_1 : Fin n, α x_1 * (c * (Pi.single v (1 : ℝ) : Fin n → ℝ) x_1)) =
          c * zhRefEvalLin α (Pi.single v 1) := by
        intro c v; unfold zhRefEvalLin; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hMul, hMul, hMul, hMul, hLinSingle, hLinSingle, hLinSingle, hLinSingle]
    have hVec : (![1 - x 0 - x 1 - x 2, x 0, x 1, x 2] : Fin 4 → ℝ) 0 = 1 - x 0 - x 1 - x 2 ∧
        (![1 - x 0 - x 1 - x 2, x 0, x 1, x 2] : Fin 4 → ℝ) 1 = x 0 ∧
        (![1 - x 0 - x 1 - x 2, x 0, x 1, x 2] : Fin 4 → ℝ) 2 = x 1 ∧
        (![1 - x 0 - x 1 - x 2, x 0, x 1, x 2] : Fin 4 → ℝ) 3 = x 2 := ⟨rfl, rfl, rfl, rfl⟩
    constructor
    · unfold zhStdTetEmbed zhTetBaryComb
      rw [hVec.1, hVec.2.1, hVec.2.2.1, hVec.2.2.2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
      ring
    · unfold zhStdTetEmbed zhTetBaryComb zhRefPullPlane
      rw [hVec.1, hVec.2.1, hVec.2.2.1, hVec.2.2.2, hLinComb, hInner_mkR3]
      ring

  have hSignLe_refl : ∀ {L : ℕ} (τ : ArrSign L), arrSignLe τ τ :=
    fun _ _ => Or.inl rfl

  have hSignLe_trans : ∀ {L : ℕ} {τ₁ τ₂ τ₃ : ArrSign L},
      arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₃ → arrSignLe τ₁ τ₃ := by
    intro L τ₁ τ₂ τ₃ h12 h23 i
    rcases h12 i with h1 | h1
    · rcases h23 i with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
    · exact Or.inr h1

  have hPtSign_iff : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      let p := planes[i.val]'i.isLt
      (arrPtSign planes x i = 0 ↔ inner ℝ p.1 x < p.2) ∧
      (arrPtSign planes x i = 1 ↔ inner ℝ p.1 x = p.2) ∧
      (arrPtSign planes x i = 2 ↔ p.2 < inner ℝ p.1 x) := by
    intro planes x i p
    unfold arrPtSign
    rcases lt_trichotomy (inner ℝ p.1 x) p.2 with hlt | heq | hgt
    · simp [p, hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [p, heq]
    · have hnl : ¬ inner ℝ p.1 x < p.2 := not_lt.mpr (le_of_lt hgt)
      have hne : inner ℝ p.1 x ≠ p.2 := ne_of_gt hgt
      simp [p, hnl, hne, hgt]

  have hRelInt_sub_closed : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (τ : ArrSign planes.length),
      arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := by
    rintro planes R_box τ x ⟨hx_cube, rfl⟩
    refine ⟨hx_cube, fun i => ?_⟩
    obtain ⟨h0, _, h2⟩ := hPtSign_iff planes x i
    rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 x) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
    · exact ⟨fun _ => le_of_lt hlt, fun hne0 => absurd (h0.mpr hlt) hne0⟩
    · exact ⟨fun _ => le_of_eq heq, fun _ => le_of_eq heq.symm⟩
    · exact ⟨fun hne2 => absurd (h2.mpr hgt) hne2, fun _ => le_of_lt hgt⟩

  have hClosed_mono : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) {σ τ : ArrSign planes.length},
      arrSignLe σ τ → arrClosedFace planes R_box σ ⊆ arrClosedFace planes R_box τ := by
    intro planes R_box σ τ hle x ⟨hx_cube, hx_face⟩
    refine ⟨hx_cube, fun i => ?_⟩
    have hi := hx_face i
    rcases hle i with heq | h1
    · exact ⟨fun h2 => hi.1 (heq ▸ h2), fun h0 => hi.2 (heq ▸ h0)⟩
    · exact ⟨fun _ => hi.1 (by rw [h1]; decide), fun _ => hi.2 (by rw [h1]; decide)⟩

  have hClosed_conv : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (τ : ArrSign planes.length),
      Convex ℝ (arrClosedFace planes R_box τ) := by
    intro planes R_box τ x hx y hy a b ha hb hab
    refine ⟨fun j => ?_, fun i => ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x j + b * y j|
          ≤ |a * x j| + |b * y j| := abs_add_le _ _
        _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R_box + b * R_box :=
            add_le_add (mul_le_mul_of_nonneg_left (hx.1 j) ha) (mul_le_mul_of_nonneg_left (hy.1 j) hb)
        _ = R_box := by rw [← add_mul, hab, one_mul]
    · dsimp only
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hxi := hx.2 i
      have hyi := hy.2 i
      refine ⟨fun h2 => ?_, fun h0 => ?_⟩
      · calc a * inner ℝ (planes[i.val]'i.isLt).1 x + b * inner ℝ (planes[i.val]'i.isLt).1 y
            ≤ a * (planes[i.val]'i.isLt).2 + b * (planes[i.val]'i.isLt).2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hxi.1 h2) ha)
                (mul_le_mul_of_nonneg_left (hyi.1 h2) hb)
          _ = (planes[i.val]'i.isLt).2 := by rw [← add_mul, hab, one_mul]
      · calc (planes[i.val]'i.isLt).2
            = a * (planes[i.val]'i.isLt).2 + b * (planes[i.val]'i.isLt).2 := by
                rw [← add_mul, hab, one_mul]
          _ ≤ a * inner ℝ (planes[i.val]'i.isLt).1 x + b * inner ℝ (planes[i.val]'i.isLt).1 y :=
              add_le_add (mul_le_mul_of_nonneg_left (hxi.2 h0) ha)
                (mul_le_mul_of_nonneg_left (hyi.2 h0) hb)

  have hArrBundle : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      (∀ τ ∈ arrRealizable planes R_box, arrBary planes R_box τ ∈ arrRelInt planes R_box τ) ∧
      (∀ τ₃ : ArrSign planes.length, arrRank planes τ₃ = 3 → ∀ i : Fin planes.length, τ₃ i ≠ 1) := by
    intro planes R_box N_grid ⟨hR_pos, hN_ge1, hp_ne0, hGrid_sub⟩
    have hN_ne0 : (N_grid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hFin3_tri : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by
      intro u; fin_cases u <;> simp
    have hMemVerts0 : ∀ {ν τ : ArrSign planes.length},
        ν ∈ arrVerts0 planes R_box τ ↔
          ν ∈ arrRealizable planes R_box ∧ arrRank planes ν = 0 ∧ arrSignLe ν τ := by
      intro ν τ
      unfold arrVerts0
      exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hGridBounds : ∀ j : Fin 3,
        (∃ i_lo : Fin planes.length, planes[i_lo.val]'i_lo.isLt = (arrAxisVec j, -R_box)) ∧
        (∃ i_hi : Fin planes.length, planes[i_hi.val]'i_hi.isLt = (arrAxisVec j, R_box)) := by
      intro j
      have hlo_mem : (arrAxisVec j, -R_box) ∈ planes := by
        apply hGrid_sub
        unfold arrGridPlanes
        rw [List.mem_flatMap]
        refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]
        refine ⟨((0 : ℕ) : ℝ), ?_, by simp⟩
        change ((0 : ℕ) : ℝ) ∈ List.flatMap (fun a : ℕ => [(a : ℝ)]) (List.range (2 * N_grid + 1))
        rw [List.mem_flatMap]
        exact ⟨0, List.mem_range.mpr (by omega), List.mem_singleton_self _⟩
      have hhi_mem : (arrAxisVec j, R_box) ∈ planes := by
        apply hGrid_sub
        unfold arrGridPlanes
        rw [List.mem_flatMap]
        refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]
        refine ⟨((2 * N_grid : ℕ) : ℝ), ?_, ?_⟩
        · change ((2 * N_grid : ℕ) : ℝ) ∈
            List.flatMap (fun a : ℕ => [(a : ℝ)]) (List.range (2 * N_grid + 1))
          rw [List.mem_flatMap]
          exact ⟨2 * N_grid, List.mem_range.mpr (by omega), List.mem_singleton_self _⟩
        · ext1
          · rfl
          · dsimp only; push_cast; field_simp [hN_ne0]; ring
      obtain ⟨k_lo, hk_lo, h_eq_lo⟩ := List.mem_iff_getElem.mp hlo_mem
      obtain ⟨k_hi, hk_hi, h_eq_hi⟩ := List.mem_iff_getElem.mp hhi_mem
      exact ⟨⟨⟨k_lo, hk_lo⟩, h_eq_lo⟩, ⟨⟨k_hi, hk_hi⟩, h_eq_hi⟩⟩

    have hAutoCube : ∀ {σ : ArrSign planes.length},
        σ ∈ arrRealizable planes R_box →
        ∀ y : R3,
          (∀ i : Fin planes.length,
            let p := planes[i.val]'i.isLt
            (σ i ≠ 2 → inner ℝ p.1 y ≤ p.2) ∧ (σ i ≠ 0 → p.2 ≤ inner ℝ p.1 y)) →
          y ∈ arrClosedFace planes R_box σ := by
      intro σ hσ y hy
      rcases (Finset.mem_filter.mp hσ).2 with ⟨x_σ, hx_cube, rfl⟩
      refine ⟨fun j => ?_, hy⟩
      obtain ⟨⟨i_lo, hi_lo⟩, ⟨i_hi, hi_hi⟩⟩ := hGridBounds j
      have hx_j := abs_le.mp (hx_cube j)
      have hσ_lo : arrPtSign planes x_σ i_lo ≠ 0 := by
        intro h0
        have hlt := (hPtSign_iff planes x_σ i_lo).1.mp h0
        rw [hi_lo, hInner_axis] at hlt
        linarith
      have hσ_hi : arrPtSign planes x_σ i_hi ≠ 2 := by
        intro h2
        have hgt := (hPtSign_iff planes x_σ i_hi).2.2.mp h2
        rw [hi_hi, hInner_axis] at hgt
        linarith
      have hy_lo := (hy i_lo).2 hσ_lo
      have hy_hi := (hy i_hi).1 hσ_hi
      rw [hi_lo, hInner_axis] at hy_lo
      rw [hi_hi, hInner_axis] at hy_hi
      exact abs_le.mpr ⟨hy_lo, hy_hi⟩

    have hClosedPtSign : ∀ {σ : ArrSign planes.length} {y : R3},
        y ∈ arrClosedFace planes R_box σ →
        arrPtSign planes y ∈ arrRealizable planes R_box ∧ arrSignLe (arrPtSign planes y) σ := by
      intro σ y ⟨hy_cube, hy_ineq⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hy_cube, rfl⟩⟩, fun i => ?_⟩
      obtain ⟨h0, h1, h2⟩ := hPtSign_iff planes y i
      have hi := hy_ineq i
      rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 y) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
      · left
        rw [h0.mpr hlt]
        have hnot0 : ¬ σ i ≠ 0 := fun hne0 => by linarith [hi.2 hne0]
        push_neg at hnot0
        exact hnot0.symm
      · right; exact h1.mpr heq
      · left
        rw [h2.mpr hgt]
        have hnot2 : ¬ σ i ≠ 2 := fun hne2 => by linarith [hi.1 hne2]
        push_neg at hnot2
        exact hnot2.symm

    have hChordSplit : ∀ {σ : ArrSign planes.length},
        σ ∈ arrRealizable planes R_box →
        0 < arrRank planes σ →
        ∃ σ_lo ∈ arrRealizable planes R_box, ∃ σ_hi ∈ arrRealizable planes R_box,
          arrSignLe σ_lo σ ∧ arrSignLe σ_hi σ ∧
          arrRank planes σ_lo < arrRank planes σ ∧
          arrRank planes σ_hi < arrRank planes σ ∧
          ∀ i : Fin planes.length, σ i ≠ 1 → (σ_lo i = σ i ∨ σ_hi i = σ i) := by
      intro σ hσ hRank_pos
      rcases (Finset.mem_filter.mp hσ).2 with ⟨x, hx_cube, hx_sign⟩
      have hSub_ne_bot : arrDirSubmod planes σ ≠ ⊥ := by
        intro hbot
        unfold arrRank at hRank_pos
        rw [hbot, finrank_bot] at hRank_pos
        omega
      obtain ⟨v, hv_sub, hv_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSub_ne_bot
      have hex_j : ∃ j : Fin 3, v j ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hv_ne0
        ext j; exact hall j
      obtain ⟨j₀, hv_j0⟩ := hex_j
      obtain ⟨⟨i_lo, hi_lo⟩, ⟨i_hi, hi_hi⟩⟩ := hGridBounds j₀
      have hσ_ihi : σ i_hi = 0 := by
        have hne1 : σ i_hi ≠ 1 := by
          intro h1
          have := hv_sub i_hi h1
          rw [hi_hi, hInner_axis] at this
          exact hv_j0 this
        have hleR : inner ℝ (planes[i_hi.val]'i_hi.isLt).1 x ≤ (planes[i_hi.val]'i_hi.isLt).2 := by
          rw [hi_hi, hInner_axis]; exact (abs_le.mp (hx_cube j₀)).2
        rcases lt_or_eq_of_le hleR with hlt | heq
        · rw [← hx_sign]; exact (hPtSign_iff planes x i_hi).1.mpr hlt
        · exfalso; apply hne1; rw [← hx_sign]; exact (hPtSign_iff planes x i_hi).2.1.mpr heq
      have hσ_ilo : σ i_lo = 2 := by
        have hne1 : σ i_lo ≠ 1 := by
          intro h1
          have := hv_sub i_lo h1
          rw [hi_lo, hInner_axis] at this
          exact hv_j0 this
        have hgeR : (planes[i_lo.val]'i_lo.isLt).2 ≤ inner ℝ (planes[i_lo.val]'i_lo.isLt).1 x := by
          rw [hi_lo, hInner_axis]; exact (abs_le.mp (hx_cube j₀)).1
        rcases lt_or_eq_of_le hgeR with hgt | heq
        · rw [← hx_sign]; exact (hPtSign_iff planes x i_lo).2.2.mpr hgt
        · exfalso; apply hne1; rw [← hx_sign]; exact (hPtSign_iff planes x i_lo).2.1.mpr heq.symm

      let I_up : Finset (Fin planes.length) := Finset.univ.filter (fun i =>
        let p := planes[i.val]'i.isLt
        (σ i = 0 ∧ 0 < inner ℝ p.1 v) ∨ (σ i = 2 ∧ inner ℝ p.1 v < 0))
      let I_lo : Finset (Fin planes.length) := Finset.univ.filter (fun i =>
        let p := planes[i.val]'i.isLt
        (σ i = 0 ∧ inner ℝ p.1 v < 0) ∨ (σ i = 2 ∧ 0 < inner ℝ p.1 v))
      let t_root : Fin planes.length → ℝ := fun i =>
        let p := planes[i.val]'i.isLt
        (p.2 - inner ℝ p.1 x) / inner ℝ p.1 v

      have hI_up_ne : I_up.Nonempty := by
        rcases lt_or_gt_of_ne hv_j0 with hv_neg | hv_pos
        · refine ⟨i_lo, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hσ_ilo, ?_⟩⟩⟩
          rw [hi_lo, hInner_axis]; exact hv_neg
        · refine ⟨i_hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hσ_ihi, ?_⟩⟩⟩
          rw [hi_hi, hInner_axis]; exact hv_pos
      have hI_lo_ne : I_lo.Nonempty := by
        rcases lt_or_gt_of_ne hv_j0 with hv_neg | hv_pos
        · refine ⟨i_hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hσ_ihi, ?_⟩⟩⟩
          rw [hi_hi, hInner_axis]; exact hv_neg
        · refine ⟨i_lo, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hσ_ilo, ?_⟩⟩⟩
          rw [hi_lo, hInner_axis]; exact hv_pos

      have ht_up_pos : ∀ i ∈ I_up, 0 < t_root i := by
        intro i hi
        dsimp [t_root]
        rcases (Finset.mem_filter.mp hi).2 with ⟨h0, hvp⟩ | ⟨h2, hvn⟩
        · have hx_lt : inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 :=
            (hPtSign_iff planes x i).1.mp (by rw [hx_sign]; exact h0)
          exact div_pos (by linarith) hvp
        · have hx_gt : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x :=
            (hPtSign_iff planes x i).2.2.mp (by rw [hx_sign]; exact h2)
          exact div_pos_of_neg_of_neg (by linarith) hvn
      have ht_lo_neg : ∀ i ∈ I_lo, t_root i < 0 := by
        intro i hi
        dsimp [t_root]
        rcases (Finset.mem_filter.mp hi).2 with ⟨h0, hvn⟩ | ⟨h2, hvp⟩
        · have hx_lt : inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 :=
            (hPtSign_iff planes x i).1.mp (by rw [hx_sign]; exact h0)
          exact div_neg_of_pos_of_neg (by linarith) hvn
        · have hx_gt : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x :=
            (hPtSign_iff planes x i).2.2.mp (by rw [hx_sign]; exact h2)
          exact div_neg_of_neg_of_pos (by linarith) hvp

      let t_hi : ℝ := (I_up.image t_root).min' (hI_up_ne.image t_root)
      let t_lo : ℝ := (I_lo.image t_root).max' (hI_lo_ne.image t_root)
      obtain ⟨i_p, hi_p_mem, hi_p_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (I_up.image t_root) _)
      obtain ⟨i_m, hi_m_mem, hi_m_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (I_lo.image t_root) _)
      have ht_hi_pos : 0 < t_hi := by
        change 0 < (I_up.image t_root).min' _
        rw [← hi_p_eq]
        exact ht_up_pos i_p hi_p_mem
      have ht_lo_neg' : t_lo < 0 := by
        change (I_lo.image t_root).max' _ < 0
        rw [← hi_m_eq]
        exact ht_lo_neg i_m hi_m_mem

      have hInClosed : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi →
          x + t • v ∈ arrClosedFace planes R_box σ := by
        intro t ht_lo ht_hi
        refine hAutoCube hσ (x + t • v) (fun i => ?_)
        dsimp only
        rw [inner_add_right, inner_smul_right]
        set p := planes[i.val]'i.isLt
        rcases hFin3_tri (σ i) with h0 | h1 | h2
        · refine ⟨fun _ => ?_, fun hne0 => absurd h0 hne0⟩
          have hx_lt : inner ℝ p.1 x < p.2 :=
            (hPtSign_iff planes x i).1.mp (by rw [hx_sign]; exact h0)
          rcases lt_trichotomy (inner ℝ p.1 v) 0 with hvn | hv0 | hvp
          · have hi_in : i ∈ I_lo :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h0, hvn⟩⟩
            have hle : t_root i ≤ t :=
              le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem t_root hi_in)) ht_lo
            have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hvn)
            dsimp [t_root, p] at hmul
            rw [div_mul_cancel₀ _ (ne_of_lt hvn)] at hmul
            linarith
          · rw [hv0, mul_zero]; linarith
          · have hi_in : i ∈ I_up :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h0, hvp⟩⟩
            have hle : t ≤ t_root i :=
              le_trans ht_hi (Finset.min'_le _ _ (Finset.mem_image_of_mem t_root hi_in))
            have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hvp)
            dsimp [t_root, p] at hmul
            rw [div_mul_cancel₀ _ (ne_of_gt hvp)] at hmul
            linarith
        · have hv0 : inner ℝ p.1 v = 0 := hv_sub i h1
          have hx_eq : inner ℝ p.1 x = p.2 :=
            (hPtSign_iff planes x i).2.1.mp (by rw [hx_sign]; exact h1)
          rw [hv0, mul_zero, add_zero, hx_eq]
          exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
        · refine ⟨fun hne2 => absurd h2 hne2, fun _ => ?_⟩
          have hx_gt : p.2 < inner ℝ p.1 x :=
            (hPtSign_iff planes x i).2.2.mp (by rw [hx_sign]; exact h2)
          rcases lt_trichotomy (inner ℝ p.1 v) 0 with hvn | hv0 | hvp
          · have hi_in : i ∈ I_up :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h2, hvn⟩⟩
            have hle : t ≤ t_root i :=
              le_trans ht_hi (Finset.min'_le _ _ (Finset.mem_image_of_mem t_root hi_in))
            have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hvn)
            dsimp [t_root, p] at hmul
            rw [div_mul_cancel₀ _ (ne_of_lt hvn)] at hmul
            linarith
          · rw [hv0, mul_zero]; linarith
          · have hi_in : i ∈ I_lo :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h2, hvp⟩⟩
            have hle : t_root i ≤ t :=
              le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem t_root hi_in)) ht_lo
            have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hvp)
            dsimp [t_root, p] at hmul
            rw [div_mul_cancel₀ _ (ne_of_gt hvp)] at hmul
            linarith

      let y_lo := x + t_lo • v
      let y_hi := x + t_hi • v
      have hy_lo_cl : y_lo ∈ arrClosedFace planes R_box σ :=
        hInClosed t_lo le_rfl (by linarith [ht_lo_neg', ht_hi_pos])
      have hy_hi_cl : y_hi ∈ arrClosedFace planes R_box σ :=
        hInClosed t_hi (by linarith [ht_lo_neg', ht_hi_pos]) le_rfl
      obtain ⟨hσ_lo_real, hσ_lo_le⟩ := hClosedPtSign hy_lo_cl
      obtain ⟨hσ_hi_real, hσ_hi_le⟩ := hClosedPtSign hy_hi_cl
      let σ_lo := arrPtSign planes y_lo
      let σ_hi := arrPtSign planes y_hi

      have hRankLt : ∀ (τ' : ArrSign planes.length) (i_hit : Fin planes.length),
          arrSignLe τ' σ →
          inner ℝ (planes[i_hit.val]'i_hit.isLt).1 v ≠ 0 →
          τ' i_hit = 1 →
          arrRank planes τ' < arrRank planes σ := by
        intro τ' i_hit hle hv_nz hhit1
        apply Submodule.finrank_lt_finrank_of_lt
        rw [lt_iff_le_not_ge]
        refine ⟨fun w hw i hi1 => ?_, fun hge => ?_⟩
        · have hτ'1 : τ' i = 1 := by
            rcases hle i with heq | h1
            · exact heq.trans hi1
            · exact h1
          exact hw i hτ'1
        · exact hv_nz (hge hv_sub i_hit hhit1)

      have hvp_nz : inner ℝ (planes[i_p.val]'i_p.isLt).1 v ≠ 0 := by
        rcases (Finset.mem_filter.mp hi_p_mem).2 with ⟨_, h⟩ | ⟨_, h⟩
        · exact ne_of_gt h
        · exact ne_of_lt h
      have hvm_nz : inner ℝ (planes[i_m.val]'i_m.isLt).1 v ≠ 0 := by
        rcases (Finset.mem_filter.mp hi_m_mem).2 with ⟨_, h⟩ | ⟨_, h⟩
        · exact ne_of_lt h
        · exact ne_of_gt h

      have hσ_hi_hit : σ_hi i_p = 1 := by
        rw [(hPtSign_iff planes y_hi i_p).2.1]
        dsimp [y_hi, t_hi]
        rw [inner_add_right, inner_smul_right, ← hi_p_eq]
        dsimp [t_root]
        rw [div_mul_cancel₀ _ hvp_nz]
        ring
      have hσ_lo_hit : σ_lo i_m = 1 := by
        rw [(hPtSign_iff planes y_lo i_m).2.1]
        dsimp [y_lo, t_lo]
        rw [inner_add_right, inner_smul_right, ← hi_m_eq]
        dsimp [t_root]
        rw [div_mul_cancel₀ _ hvm_nz]
        ring

      refine ⟨σ_lo, hσ_lo_real, σ_hi, hσ_hi_real, hσ_lo_le, hσ_hi_le,
        hRankLt σ_lo i_m hσ_lo_le hvm_nz hσ_lo_hit,
        hRankLt σ_hi i_p hσ_hi_le hvp_nz hσ_hi_hit, fun i hi_ne1 => ?_⟩
      by_contra hboth
      push_neg at hboth
      have hlo1 : σ_lo i = 1 := by
        rcases hσ_lo_le i with heq | h1
        · exact absurd heq hboth.1
        · exact h1
      have hhi1 : σ_hi i = 1 := by
        rcases hσ_hi_le i with heq | h1
        · exact absurd heq hboth.2
        · exact h1
      have h_eq_lo : inner ℝ (planes[i.val]'i.isLt).1 y_lo = (planes[i.val]'i.isLt).2 :=
        (hPtSign_iff planes y_lo i).2.1.mp hlo1
      have h_eq_hi : inner ℝ (planes[i.val]'i.isLt).1 y_hi = (planes[i.val]'i.isLt).2 :=
        (hPtSign_iff planes y_hi i).2.1.mp hhi1
      let θ : ℝ := (-t_lo) / (t_hi - t_lo)
      have hden_pos : 0 < t_hi - t_lo := by linarith [ht_lo_neg', ht_hi_pos]
      have hx_comb : x = (1 - θ) • y_lo + θ • y_hi := by
        dsimp [y_lo, y_hi, θ]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hden_pos]
        ring
      have hx_eq : inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
        rw [hx_comb, inner_add_right, inner_smul_right, inner_smul_right, h_eq_lo, h_eq_hi]
        ring
      exact hi_ne1 (by rw [← hx_sign]; exact (hPtSign_iff planes x i).2.1.mpr hx_eq)

    have hVerts0Rich : ∀ (m : ℕ) (τ : ArrSign planes.length),
        τ ∈ arrRealizable planes R_box → arrRank planes τ = m →
        (arrVerts0 planes R_box τ).Nonempty ∧
        (∀ i : Fin planes.length, τ i ≠ 1 → ∃ ν ∈ arrVerts0 planes R_box τ, ν i = τ i) := by
      intro m
      refine Nat.strongRecOn m (fun m ih τ hτ hm => ?_)
      by_cases hm0 : m = 0
      · subst hm0
        have hself : τ ∈ arrVerts0 planes R_box τ :=
          hMemVerts0.mpr ⟨hτ, hm, hSignLe_refl τ⟩
        exact ⟨⟨τ, hself⟩, fun i _ => ⟨τ, hself, rfl⟩⟩
      · have hpos : 0 < arrRank planes τ := by omega
        obtain ⟨σ_lo, hlo_r, σ_hi, hhi_r, hlo_le, hhi_le, hlo_lt, hhi_lt, hcov⟩ :=
          hChordSplit hτ hpos
        obtain ⟨⟨ν₀, hν₀⟩, hlo_witness⟩ := ih (arrRank planes σ_lo) (hm ▸ hlo_lt) σ_lo hlo_r rfl
        obtain ⟨_, hhi_witness⟩ := ih (arrRank planes σ_hi) (hm ▸ hhi_lt) σ_hi hhi_r rfl
        have hSub_lo : arrVerts0 planes R_box σ_lo ⊆ arrVerts0 planes R_box τ := by
          intro ν hν
          rcases hMemVerts0.mp hν with ⟨hν_r, hν_rk, hν_le⟩
          exact hMemVerts0.mpr ⟨hν_r, hν_rk, hSignLe_trans hν_le hlo_le⟩
        have hSub_hi : arrVerts0 planes R_box σ_hi ⊆ arrVerts0 planes R_box τ := by
          intro ν hν
          rcases hMemVerts0.mp hν with ⟨hν_r, hν_rk, hν_le⟩
          exact hMemVerts0.mpr ⟨hν_r, hν_rk, hSignLe_trans hν_le hhi_le⟩
        refine ⟨⟨ν₀, hSub_lo hν₀⟩, fun i hi_ne1 => ?_⟩
        rcases hcov i hi_ne1 with h_eq_lo | h_eq_hi
        · obtain ⟨ν, hν, hνi⟩ := hlo_witness i (h_eq_lo.symm ▸ hi_ne1)
          exact ⟨ν, hSub_lo hν, hνi.trans h_eq_lo⟩
        · obtain ⟨ν, hν, hνi⟩ := hhi_witness i (h_eq_hi.symm ▸ hi_ne1)
          exact ⟨ν, hSub_hi hν, hνi.trans h_eq_hi⟩

    refine ⟨fun τ hτ => ?_, fun τ₃ hRank3 i => ?_⟩
    · obtain ⟨hV0_ne, hV0_wit⟩ := hVerts0Rich (arrRank planes τ) τ hτ rfl
      set V₀ := arrVerts0 planes R_box τ
      have hCard_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.mpr hV0_ne.card_pos
      have hCard_ne0 : (V₀.card : ℝ) ≠ 0 := ne_of_gt hCard_pos
      have hRep_mem : ∀ ν ∈ V₀, arrRepPt planes R_box ν ∈ arrRelInt planes R_box ν := by
        intro ν hν
        have hν_real : ν ∈ arrRealizable planes R_box := (hMemVerts0.mp hν).1
        have hne : (arrRelInt planes R_box ν).Nonempty := (Finset.mem_filter.mp hν_real).2
        unfold arrRepPt
        rw [dif_pos hne]
        exact Classical.choose_spec hne
      refine ⟨fun j => ?_, ?_⟩
      · change |(((V₀.card : ℝ)⁻¹) • ∑ ν ∈ V₀, arrRepPt planes R_box ν) j| ≤ R_box
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hCard_pos), hR3_sum_apply]
        calc (V₀.card : ℝ)⁻¹ * |∑ ν ∈ V₀, (arrRepPt planes R_box ν) j|
            ≤ (V₀.card : ℝ)⁻¹ * ∑ ν ∈ V₀, |(arrRepPt planes R_box ν) j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (le_of_lt (inv_pos.mpr hCard_pos))
          _ ≤ (V₀.card : ℝ)⁻¹ * ∑ _ν ∈ V₀, R_box :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun ν hν => (hRep_mem ν hν).1 j)
                (le_of_lt (inv_pos.mpr hCard_pos))
          _ = R_box := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hCard_ne0]
      · funext i
        have hBary_inner : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes R_box τ) =
            (V₀.card : ℝ)⁻¹ * ∑ ν ∈ V₀, inner ℝ (planes[i.val]'i.isLt).1 (arrRepPt planes R_box ν) := by
          unfold arrBary
          rw [inner_smul_right, inner_sum]
        rcases hFin3_tri (τ i) with h0 | h1 | h2
        · rw [h0, (hPtSign_iff planes (arrBary planes R_box τ) i).1, hBary_inner]
          obtain ⟨ν₀, hν₀_mem, hν₀_i⟩ := hV0_wit i (by rw [h0]; decide)
          have hsum_lt : (∑ ν ∈ V₀, inner ℝ (planes[i.val]'i.isLt).1 (arrRepPt planes R_box ν)) <
              ∑ _ν ∈ V₀, (planes[i.val]'i.isLt).2 := by
            refine Finset.sum_lt_sum (fun ν hν => ?_) ⟨ν₀, hν₀_mem, ?_⟩
            · have hclosed := hClosed_mono planes R_box (hMemVerts0.mp hν).2.2
                (hRelInt_sub_closed planes R_box ν (hRep_mem ν hν))
              exact (hclosed.2 i).1 (by rw [h0]; decide)
            · exact (hPtSign_iff planes (arrRepPt planes R_box ν₀) i).1.mp
                (by rw [(hRep_mem ν₀ hν₀_mem).2, hν₀_i, h0])
          rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
          calc (V₀.card : ℝ)⁻¹ * ∑ ν ∈ V₀, inner ℝ (planes[i.val]'i.isLt).1 (arrRepPt planes R_box ν)
              < (V₀.card : ℝ)⁻¹ * ((V₀.card : ℝ) * (planes[i.val]'i.isLt).2) :=
                mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hCard_pos)
            _ = (planes[i.val]'i.isLt).2 := inv_mul_cancel_left₀ hCard_ne0 _
        · rw [h1, (hPtSign_iff planes (arrBary planes R_box τ) i).2.1, hBary_inner]
          have hsum_eq : (∑ ν ∈ V₀, inner ℝ (planes[i.val]'i.isLt).1 (arrRepPt planes R_box ν)) =
              ∑ _ν ∈ V₀, (planes[i.val]'i.isLt).2 := by
            refine Finset.sum_congr rfl fun ν hν => ?_
            have hν1 : ν i = 1 := by
              rcases (hMemVerts0.mp hν).2.2 i with heq | h1'
              · exact heq.trans h1
              · exact h1'
            exact (hPtSign_iff planes (arrRepPt planes R_box ν) i).2.1.mp
              (by rw [(hRep_mem ν hν).2]; exact hν1)
          rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hCard_ne0]
        · rw [h2, (hPtSign_iff planes (arrBary planes R_box τ) i).2.2, hBary_inner]
          obtain ⟨ν₀, hν₀_mem, hν₀_i⟩ := hV0_wit i (by rw [h2]; decide)
          have hsum_gt : (∑ _ν ∈ V₀, (planes[i.val]'i.isLt).2) <
              ∑ ν ∈ V₀, inner ℝ (planes[i.val]'i.isLt).1 (arrRepPt planes R_box ν) := by
            refine Finset.sum_lt_sum (fun ν hν => ?_) ⟨ν₀, hν₀_mem, ?_⟩
            · have hclosed := hClosed_mono planes R_box (hMemVerts0.mp hν).2.2
                (hRelInt_sub_closed planes R_box ν (hRep_mem ν hν))
              exact (hclosed.2 i).2 (by rw [h2]; decide)
            · exact (hPtSign_iff planes (arrRepPt planes R_box ν₀) i).2.2.mp
                (by rw [(hRep_mem ν₀ hν₀_mem).2, hν₀_i, h2])
          rw [Finset.sum_const, nsmul_eq_mul] at hsum_gt
          calc (planes[i.val]'i.isLt).2
              = (V₀.card : ℝ)⁻¹ * ((V₀.card : ℝ) * (planes[i.val]'i.isLt).2) :=
                (inv_mul_cancel_left₀ hCard_ne0 _).symm
            _ < (V₀.card : ℝ)⁻¹ * ∑ ν ∈ V₀, inner ℝ (planes[i.val]'i.isLt).1 (arrRepPt planes R_box ν) :=
                mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hCard_pos)
    · intro hτ3_1
      have hTop : arrDirSubmod planes τ₃ = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_euclideanSpace_fin]
        exact hRank3
      have hMem : (planes[i.val]'i.isLt).1 ∈ arrDirSubmod planes τ₃ := by
        rw [hTop]; trivial
      have hZero : inner ℝ (planes[i.val]'i.isLt).1 (planes[i.val]'i.isLt).1 = 0 :=
        hMem i hτ3_1
      exact hp_ne0 (planes[i.val]'i.isLt) (List.getElem_mem _) (inner_self_eq_zero.mp hZero)

  have hFlagUnpack : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ)
      (ch : Finset (ArrSign planes.length))
      (s_loc : Fin (arrBuildCombMan3 planes R_box ch).n ×
               Fin (arrBuildCombMan3 planes R_box ch).n ×
               Fin (arrBuildCombMan3 planes R_box ch).n ×
               Fin (arrBuildCombMan3 planes R_box ch).n),
      s_loc ∈ (arrBuildCombMan3 planes R_box ch).tets →
      ∃ (a : Fin 4 → Fin (arrBuildCombMan3 planes R_box ch).n)
        (τ : Fin 4 → ArrSign planes.length),
        Function.Injective a ∧
        zhTetFinset s_loc = {a 0, a 1, a 2, a 3} ∧
        (∀ k : Fin 4, (arrBuildCombMan3 planes R_box ch).pos (a k) =
          arrBary planes R_box (τ k)) ∧
        (∀ k : Fin 4, arrRank planes (τ k) = k.val) ∧
        (∀ k : Fin 3, τ k.castSucc ∈ arrRealizable planes R_box) ∧
        τ 3 ∈ ch ∧
        (∀ j k : Fin 4, j ≤ k → arrSignLe (τ j) (τ k)) := by
    intro planes R_box ch s_loc hs_loc
    unfold arrBuildCombMan3 at hs_loc
    dsimp only at hs_loc
    rcases List.mem_map.mp hs_loc with ⟨⟨F, hF⟩, _, hs_eq⟩
    have hFlag : IsArrFlag4 planes R_box ch F := (Finset.mem_filter.mp hF).2
    rcases hFlag with ⟨hF0_r, hF1_r, hF2_r, hF3_ch, hrk0, hrk1, hrk2, hrk3, hle01, hle12, hle23⟩
    let V_act := arrActiveVerts planes R_box ch
    let eV : ↥V_act ≃ Fin V_act.card := V_act.equivFin
    have h0_act : F.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h1_act : F.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h2_act : F.2.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h3_act : F.2.2.2 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    let a : Fin 4 → Fin (arrBuildCombMan3 planes R_box ch).n :=
      ![eV ⟨F.1, h0_act⟩, eV ⟨F.2.1, h1_act⟩, eV ⟨F.2.2.1, h2_act⟩, eV ⟨F.2.2.2, h3_act⟩]
    let τ : Fin 4 → ArrSign planes.length := ![F.1, F.2.1, F.2.2.1, F.2.2.2]
    have hτ_rk : ∀ k : Fin 4, arrRank planes (τ k) = k.val := by
      intro k; fin_cases k <;> simp [τ, hrk0, hrk1, hrk2, hrk3]
    have ha_pos : ∀ k : Fin 4,
        (arrBuildCombMan3 planes R_box ch).pos (a k) = arrBary planes R_box (τ k) := by
      intro k
      change arrBary planes R_box (eV.symm (a k)).1 = arrBary planes R_box (τ k)
      fin_cases k <;> simp [a, τ]
    have ha_inj : Function.Injective a := by
      intro j k hjk
      have hsub_eq : eV.symm (a j) = eV.symm (a k) := congrArg eV.symm hjk
      have hτ_eq : τ j = τ k := by
        fin_cases j <;> fin_cases k <;> simp [a, τ] at hsub_eq ⊢ <;> exact hsub_eq
      have hrk_eq : j.val = k.val := by rw [← hτ_rk j, ← hτ_rk k, hτ_eq]
      exact Fin.ext hrk_eq
    have hSetEq : zhTetFinset s_loc = {a 0, a 1, a 2, a 3} := by
      rw [← hs_eq]
      dsimp only
      split_ifs
      · rfl
      · ext x
        change x ∈ ({a 0, a 2, a 1, a 3} : Finset _) ↔ x ∈ ({a 0, a 1, a 2, a 3} : Finset _)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    have hle02 : arrSignLe F.1 F.2.2.1 := hSignLe_trans hle01 hle12
    have hle13 : arrSignLe F.2.1 F.2.2.2 := hSignLe_trans hle12 hle23
    have hle03 : arrSignLe F.1 F.2.2.2 := hSignLe_trans hle02 hle23
    refine ⟨a, τ, ha_inj, hSetEq, ha_pos, hτ_rk, ?_, by simp [τ, hF3_ch], ?_⟩
    · intro k; fin_cases k <;> simp [τ, hF0_r, hF1_r, hF2_r]
    · intro j k hjk
      fin_cases j <;> fin_cases k <;> simp [τ] at hjk ⊢
      all_goals first | exact hSignLe_refl _ | assumption

  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
    hState₁ hSafe hScale hArrRef hSurf

  rcases hState₁ with ⟨⟨_, _, hCard_K₁, _⟩, _, _, _, _, _, _, _, _, _, _,
    hNoSub_K₁, _, _, hSig0_K₁, hSigPM_K₁, hNoMix_K₁, hTwoSided_K₁, _⟩
  rcases hSafe with ⟨_, hε_star, _, _, hη_col, _, hCont_E, hInj_E, hImg_E, _,
    hPart_E, hCell_E, hESurf_iff, _, _, hCollarSign_E, hSep_neck⟩
  rcases hScale with ⟨hCellInv, hSurf_supp, _, hδ_surg_pos, hδ_surg_lt_sep,
    hδ_surg_col, hAct_far, hCube_uc⟩
  rcases hArrRef with ⟨⟨⟨_, _, hCard_K', _⟩, _⟩, hM_grid, hCoord_in_ℒ, hExtra_in_ℒ,
    hι_comp, hInj_ref, hImg_ref, _, _, _, hTet_sub, hTint_spec, hActive_tet, _⟩
  rcases hSurf with ⟨_, _, _, _, _, _, _, _, _, _, hSurf_X0Prime_iff, _, _⟩

  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open : Set (Fin K₁.n → ℝ) :=
    E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let D_neg : Set (Fin K₁.n → ℝ) := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
  let D_pos : Set (Fin K₁.n → ℝ) := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  let K_neck : Set (Fin K₁.n → ℝ) := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}
  let N_flip : Set (Fin K₁.n → ℝ) := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 1 / 2}
  let U_34 : Set (Fin K₁.n → ℝ) := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}
  let U_outer : Set (Fin K₁.n → ℝ) :=
    E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ 1 / 2 < |q 2| ∧ |q 2| < 3 / 4}
  let X₀_ref : Finset (Fin K'.n) := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let X₀' : Finset (Fin K'.n) := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  let σ_side' : Fin K'.n → ℤ := fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref

  have hVert_in_K₁ : ∀ {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {v : Fin K'.n},
      t' ∈ K'.tets → v ∈ zhTetFinset t' → ι_ref (Pi.single v 1) ∈ K₁.carrier := by
    intro t' v ht' hv
    rw [← hImg_ref]
    exact ⟨Pi.single v 1, ⟨t', ht', hSimp_single hv⟩, rfl⟩

  
  have hSigPrime_off : ∀ v : Fin K'.n, v ∉ X₀' → σ_side' v = -1 ∨ σ_side' v = 1 := by
    intro v hv
    dsimp [σ_side', X₀'] at hv ⊢
    unfold fc1saSigmaPrime
    rw [if_neg hv]
    have hAmb : ∀ w, fc1saAmbSign K₁ X₀₁ σ₁ η_col w = -1 ∨ fc1saAmbSign K₁ X₀₁ σ₁ η_col w = 1 := by
      intro w; unfold fc1saAmbSign; split_ifs <;> simp
    split_ifs
    · rcases hε_star with rfl | rfl <;> simp
    · exact hε_star
    · exact hAmb _

  have hO6 : ∀ v : Fin K'.n, σ_side' v = 0 ↔ v ∈ X₀' := by
    intro v
    constructor
    · intro h0
      by_contra hv
      rcases hSigPrime_off v hv with hm1 | hp1 <;> omega
    · intro hv
      dsimp [σ_side', X₀'] at hv ⊢
      unfold fc1saSigmaPrime
      exact if_pos hv

  have hO7 : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
      ∀ v ∈ zhTetFinset t', v ∉ X₀' → (σ_side' v = -1 ∨ σ_side' v = 1) :=
    fun _ _ _ v _ hv => hSigPrime_off v hv

  
  have hUnpackActive : ∀ t' ∈ K'.tets,
      (∃ x ∈ zhTetFinset t', ι_ref (Pi.single x 1) ∈ S_all ∪ (E_safe '' closedCube3 1)) →
      (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
      ∃ t ∈ K₁.tets.filter (fun t => decide (Disjoint (zhTetFinset t)
          (Finset.univ.filter (fun v => ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f)))),
        ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc := by
    intro t' ht' ⟨x, hx_mem, hw_act⟩
    apply hActive_tet t' ht'
    intro hSub
    have hx_simp : (Pi.single x (1 : ℝ) : Fin K'.n → ℝ) ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
      hSimp_single hx_mem
    have hIn1132 : ι_K' (Pi.single x 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32) :=
      hSub ⟨Pi.single x 1, hx_simp, rfl⟩
    have hIn38 : ι₁ (ι_ref (Pi.single x 1)) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8) := by
      rw [← hι_comp]
      exact Set.image_mono hHomTet_sub hIn1132
    have hwx_carr : ι_ref (Pi.single x 1) ∈ K₁.carrier := hVert_in_K₁ ht' hx_mem
    have hdist0 : dist (ι_ref (Pi.single x 1)) (ι_ref (Pi.single x 1)) < δ_surg := by
      rw [dist_self]; exact hδ_surg_pos
    exact (hAct_far _ hw_act _ hwx_carr hdist0).1 hIn38

  have hCollarBound : ∀ t' ∈ K'.tets, ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      u ∈ X₀_ref → 1 - η_col < fc1sMu K₁ X₀₁ (ι_ref (Pi.single v 1)) := by
    intro t' ht' u hu v hv hu_ref
    have hwu_surf : ι_ref (Pi.single u 1) ∈ S_all := (Finset.mem_filter.mp hu_ref).2
    have hdist : dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg :=
      (hUnpackActive t' ht' ⟨u, hu, Or.inl hwu_surf⟩).1 u hu v hv
    set w_u := ι_ref (Pi.single u 1)
    set w_v := ι_ref (Pi.single v 1)
    have hwu_carr : w_u ∈ K₁.carrier := hVert_in_K₁ ht' hu
    rcases hwu_carr with ⟨t₁, _, hwu_simp⟩
    have hwu_zero : ∀ j : Fin K₁.n, j ∉ X₀₁ → w_u j = 0 :=
      (hSurf_supp w_u ⟨t₁, ‹_›, hwu_simp⟩).mp hwu_surf
    have hmu_u : fc1sMu K₁ X₀₁ w_u = 1 := by
      unfold fc1sMu
      rw [Finset.sum_subset (Finset.subset_univ X₀₁) (fun j _ hj => hwu_zero j hj)]
      exact hwu_simp.2.1
    have hdiff_le : 1 - fc1sMu K₁ X₀₁ w_v ≤ (K₁.n : ℝ) * dist w_u w_v := by
      rw [← hmu_u]
      unfold fc1sMu
      rw [← Finset.sum_sub_distrib]
      calc ∑ x ∈ X₀₁, (w_u x - w_v x)
          ≤ ∑ _x ∈ X₀₁, dist w_u w_v := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [dist_eq_norm]
            exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (w_u - w_v) j)
        _ ≤ ∑ _x : Fin K₁.n, dist w_u w_v :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => dist_nonneg)
        _ = (K₁.n : ℝ) * dist w_u w_v := by simp [nsmul_eq_mul]
    have hmul_le : (K₁.n : ℝ) * dist w_u w_v ≤ (K₁.n : ℝ) * δ_surg :=
      mul_le_mul_of_nonneg_left (le_of_lt hdist) (Nat.cast_nonneg _)
    linarith [hδ_surg_col]

  have hPlaneSignTransfer : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length} {x₁ x₂ : R3} {α : Fin K₁.n → ℝ},
      τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2 →
      x₁ ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ →
      x₂ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ →
      α ∈ ℒ →
      let w₁ := zhStdTetEmbed K₁.n t x₁
      let w₂ := zhStdTetEmbed K₁.n t x₂
      (zhRefEvalLin α w₂ ≤ 0 → zhRefEvalLin α w₁ ≤ 0) ∧
      (0 ≤ zhRefEvalLin α w₂ → 0 ≤ zhRefEvalLin α w₁) ∧
      (x₁ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ →
        (zhRefEvalLin α w₁ < 0 ↔ zhRefEvalLin α w₂ < 0) ∧
        (0 < zhRefEvalLin α w₁ ↔ 0 < zhRefEvalLin α w₂)) := by
    intro t τ x₁ x₂ α _ hx₁_cl hx₂_rel hα w₁ w₂
    have hp1 := (hPull_eval t α x₁).2
    have hp2 := (hPull_eval t α x₂).2
    set p := zhRefPullPlane t α
    by_cases hp0 : p.1 = 0
    · have heq : zhRefEvalLin α w₁ = zhRefEvalLin α w₂ := by
        dsimp [w₁, w₂]; rw [hp1, hp2]; simp [hp0]
      rw [heq]
      exact ⟨id, id, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    · have hp_mem : p ∈ zhRefTetPlanes M_grid ℒ t := by
        unfold zhRefTetPlanes
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hα, ?_⟩)
        exact @decide_eq_true _ (Classical.propDecidable _) hp0
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_mem
      let i_p : Fin (zhRefTetPlanes M_grid ℒ t).length := ⟨idx, hidx_lt⟩
      have hi_eq : (zhRefTetPlanes M_grid ℒ t)[i_p.val]'i_p.isLt = p := hidx_eq
      have hx₂_sign := hx₂_rel.2
      obtain ⟨hPt0_2, _, hPt2_2⟩ := hPtSign_iff (zhRefTetPlanes M_grid ℒ t) x₂ i_p
      have hx₁_ineq := hx₁_cl.2 i_p
      dsimp only at hPt0_2 hPt2_2 hx₁_ineq
      rw [hi_eq] at hPt0_2 hPt2_2 hx₁_ineq
      refine ⟨fun hle2 => ?_, fun hge2 => ?_, fun hx₁_rel => ?_⟩
      · have hin2 : inner ℝ p.1 x₂ ≤ p.2 := by dsimp [w₂] at hle2; linarith [hp2]
        have hne2 : τ i_p ≠ 2 := by
          intro h2; rw [← hx₂_sign, hPt2_2] at h2; linarith
        have hin1 := hx₁_ineq.1 hne2
        dsimp [w₁]; linarith [hp1]
      · have hin2 : p.2 ≤ inner ℝ p.1 x₂ := by dsimp [w₂] at hge2; linarith [hp2]
        have hne0 : τ i_p ≠ 0 := by
          intro h0; rw [← hx₂_sign, hPt0_2] at h0; linarith
        have hin1 := hx₁_ineq.2 hne0
        dsimp [w₁]; linarith [hp1]
      · obtain ⟨hPt0_1, _, hPt2_1⟩ := hPtSign_iff (zhRefTetPlanes M_grid ℒ t) x₁ i_p
        rw [hi_eq] at hPt0_1 hPt2_1
        have hSameSign : arrPtSign (zhRefTetPlanes M_grid ℒ t) x₁ i_p =
            arrPtSign (zhRefTetPlanes M_grid ℒ t) x₂ i_p := by
          rw [hx₁_rel.2, hx₂_rel.2]
        constructor
        · constructor <;> intro hlt
          · have hin1 : inner ℝ p.1 x₁ < p.2 := by dsimp [w₁] at hlt; linarith [hp1]
            have hin2 : inner ℝ p.1 x₂ < p.2 := hPt0_2.mp (hSameSign ▸ hPt0_1.mpr hin1)
            dsimp [w₂]; linarith [hp2]
          · have hin2 : inner ℝ p.1 x₂ < p.2 := by dsimp [w₂] at hlt; linarith [hp2]
            have hin1 : inner ℝ p.1 x₁ < p.2 := hPt0_1.mp (hSameSign.symm ▸ hPt0_2.mpr hin2)
            dsimp [w₁]; linarith [hp1]
        · constructor <;> intro hgt
          · have hin1 : p.2 < inner ℝ p.1 x₁ := by dsimp [w₁] at hgt; linarith [hp1]
            have hin2 : p.2 < inner ℝ p.1 x₂ := hPt2_2.mp (hSameSign ▸ hPt2_1.mpr hin1)
            dsimp [w₂]; linarith [hp2]
          · have hin2 : p.2 < inner ℝ p.1 x₂ := by dsimp [w₂] at hgt; linarith [hp2]
            have hin1 : p.2 < inner ℝ p.1 x₁ := hPt2_1.mp (hSameSign.symm ▸ hPt2_2.mpr hin2)
            dsimp [w₁]; linarith [hp1]

  have hCoord_transfer : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length} {x₁ x₂ : R3} (j₀ : Fin K₁.n),
      τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2 →
      x₁ ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ →
      x₂ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ →
      let w₁ := zhStdTetEmbed K₁.n t x₁
      let w₂ := zhStdTetEmbed K₁.n t x₂
      (w₂ j₀ ≤ 0 → w₁ j₀ ≤ 0) ∧
      (0 ≤ w₂ j₀ → 0 ≤ w₁ j₀) ∧
      (x₁ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ → (0 < w₁ j₀ ↔ 0 < w₂ j₀)) := by
    intro t τ x₁ x₂ j₀ hτ hx₁ hx₂ w₁ w₂
    let α₀ : Fin K₁.n → ℝ := fun j => (if j = j₀ then (M_grid : ℝ) else 0) - (0 : ℝ)
    have hα₀_mem : α₀ ∈ ℒ := by
      apply hCoord_in_ℒ
      unfold zhRefCoordFuncs
      rw [List.mem_flatMap]
      refine ⟨j₀, List.mem_finRange j₀, ?_⟩
      rw [List.mem_map]
      exact ⟨(0 : ℕ), List.mem_range.mpr (by omega), by ext j; simp [α₀]⟩
    have hEval : ∀ w : Fin K₁.n → ℝ, zhRefEvalLin α₀ w = (M_grid : ℝ) * w j₀ := by
      intro w
      unfold zhRefEvalLin
      rw [Finset.sum_eq_single j₀]
      · simp [α₀]
      · intro j _ hj; simp [α₀, hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hM_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hLe, hGe, hStrict⟩ := hPlaneSignTransfer hτ hx₁ hx₂ hα₀_mem
    rw [hEval w₁, hEval w₂] at hLe hGe hStrict
    refine ⟨fun h => nonpos_of_mul_nonpos_right (hLe (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hM_pos) h)) hM_pos,
      fun h => nonneg_of_mul_nonneg_right (hGe (mul_nonneg (le_of_lt hM_pos) h)) hM_pos,
      fun hx₁_rel => ?_⟩
    rw [mul_pos_iff_of_pos_left hM_pos, mul_pos_iff_of_pos_left hM_pos] at hStrict
    exact (hStrict hx₁_rel).2

  let slicePlanes : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 0 0, -1), (BraidClosure.mkR3 1 0 0, 0), (BraidClosure.mkR3 1 0 0, 1),
     (BraidClosure.mkR3 0 1 0, -1), (BraidClosure.mkR3 0 1 0, 0), (BraidClosure.mkR3 0 1 0, 1),
     (BraidClosure.mkR3 0 0 1, -1), (BraidClosure.mkR3 0 0 1, -(3 / 4)),
     (BraidClosure.mkR3 0 0 1, -(1 / 2)), (BraidClosure.mkR3 0 0 1, 0),
     (BraidClosure.mkR3 0 0 1, 1 / 2), (BraidClosure.mkR3 0 0 1, 3 / 4),
     (BraidClosure.mkR3 0 0 1, 1)]

  have hEsafeCellTransfer : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length} {x₂ q₂ : R3},
      τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2 →
      x₂ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ →
      q₂ ∈ closedCube3 1 →
      E_safe q₂ = zhStdTetEmbed K₁.n t x₂ →
      ∃ H ∈ cells_E,
        let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
        q₂ ∈ polyCellSet H ∧
        ∀ x₁ ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ,
          let w₁ := zhStdTetEmbed K₁.n t x₁
          B_H w₁ ∈ polyCellSet H ∧
          B_H w₁ ∈ closedCube3 1 ∧
          E_safe (B_H w₁) = w₁ ∧
          (∀ p ∈ slicePlanes,
            (inner ℝ p.1 q₂ ≤ p.2 → inner ℝ p.1 (B_H w₁) ≤ p.2) ∧
            (p.2 ≤ inner ℝ p.1 q₂ → p.2 ≤ inner ℝ p.1 (B_H w₁)) ∧
            (x₁ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ →
              (inner ℝ p.1 (B_H w₁) < p.2 ↔ inner ℝ p.1 q₂ < p.2) ∧
              (p.2 < inner ℝ p.1 (B_H w₁) ↔ p.2 < inner ℝ p.1 q₂))) := by
    intro t τ x₂ q₂ hτ hx₂_rel hq₂_cube hEq₂
    have hq₂_ex : ∃ H ∈ cells_E, q₂ ∈ polyCellSet H := by
      have hmem := hq₂_cube
      rw [hPart_E.2.2] at hmem
      exact hmem
    obtain ⟨H, hH_mem, hq₂_cell⟩ := hq₂_ex
    let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
    obtain ⟨hBH_left, hBH_right, hBH_planes⟩ := hCellInv H hH_mem
    have hBH_w2 : B_H (zhStdTetEmbed K₁.n t x₂) = q₂ := by
      rw [← hEq₂]; exact hBH_left q₂ hq₂_cell
    have hw₂_simp : zhStdTetEmbed K₁.n t x₂ ∈ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell H)) := by
      rw [← hEq₂]
      exact (hCell_E H hH_mem).2.2.1 ⟨q₂, hq₂_cell, rfl⟩
    refine ⟨H, hH_mem, hq₂_cell, fun x₁ hx₁_cl => ?_⟩
    set w₁ := zhStdTetEmbed K₁.n t x₁
    set w₂ := zhStdTetEmbed K₁.n t x₂
    have hw₁_sum : ∑ j : Fin K₁.n, w₁ j = 1 := (hPull_eval t 0 x₁).1
    have hw₂_sum : ∑ j : Fin K₁.n, w₂ j = 1 := (hPull_eval t 0 x₂).1
    have hw₁_simp : w₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell H)) := by
      refine ⟨fun j => (hCoord_transfer j hτ hx₁_cl hx₂_rel).2.1 (hw₂_simp.1 j), hw₁_sum, fun j hj => ?_⟩
      have hz2 : w₂ j = 0 := hw₂_simp.2.2 j hj
      exact le_antisymm
        ((hCoord_transfer j hτ hx₁_cl hx₂_rel).1 (le_of_eq hz2))
        ((hCoord_transfer j hτ hx₁_cl hx₂_rel).2.1 (le_of_eq hz2.symm))
    have hTransP : ∀ p ∈ H ++ slicePlanes,
        (inner ℝ p.1 q₂ ≤ p.2 → inner ℝ p.1 (B_H w₁) ≤ p.2) ∧
        (p.2 ≤ inner ℝ p.1 q₂ → p.2 ≤ inner ℝ p.1 (B_H w₁)) ∧
        (x₁ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ →
          (inner ℝ p.1 (B_H w₁) < p.2 ↔ inner ℝ p.1 q₂ < p.2) ∧
          (p.2 < inner ℝ p.1 (B_H w₁) ↔ p.2 < inner ℝ p.1 q₂)) := by
      intro p hp
      obtain ⟨α_p, hα_extra, hα_eq⟩ := hBH_planes p hp
      have hα_L : α_p ∈ ℒ := hExtra_in_ℒ α_p hα_extra
      have he1 := hα_eq w₁ hw₁_sum
      have he2 := hα_eq w₂ hw₂_sum
      rw [hBH_w2] at he2
      obtain ⟨hLe, hGe, hStr⟩ := hPlaneSignTransfer hτ hx₁_cl hx₂_rel hα_L
      refine ⟨fun h1 => ?_, fun h2 => ?_, fun hx₁_rel => ?_⟩
      · have := hLe (by linarith); linarith
      · have := hGe (by linarith); linarith
      · obtain ⟨hs1, hs2⟩ := hStr hx₁_rel
        exact ⟨⟨fun h => by have := hs1.mp (by linarith); linarith,
                fun h => by have := hs1.mpr (by linarith); linarith⟩,
               ⟨fun h => by have := hs2.mp (by linarith); linarith,
                fun h => by have := hs2.mpr (by linarith); linarith⟩⟩
    have hBH_in_H : B_H w₁ ∈ polyCellSet H :=
      fun p hp => (hTransP p (List.mem_append_left _ hp)).1 (hq₂_cell p hp)
    have hBH_cube : B_H w₁ ∈ closedCube3 1 := by
      rw [hPart_E.2.2]; exact ⟨H, hH_mem, hBH_in_H⟩
    exact ⟨hBH_in_H, hBH_cube, hBH_right w₁ hw₁_simp hBH_in_H,
      fun p hp => hTransP p (List.mem_append_right _ hp)⟩

  have hSlice_z2_le : ∀ {B_w q : R3} {c : ℝ},
      (∀ p ∈ slicePlanes,
        (inner ℝ p.1 q ≤ p.2 → inner ℝ p.1 B_w ≤ p.2) ∧
        (p.2 ≤ inner ℝ p.1 q → p.2 ≤ inner ℝ p.1 B_w)) →
      (c = -(1 / 2 : ℝ) ∨ c = (1 / 2 : ℝ)) →
      ((q 2 ≤ c → B_w 2 ≤ c) ∧ (c ≤ q 2 → c ≤ B_w 2)) := by
    intro B_w q c hSP hc
    have hp_mem : (BraidClosure.mkR3 0 0 1, c) ∈ slicePlanes := by
      rcases hc with rfl | rfl <;> simp [slicePlanes]
    obtain ⟨h1, h2⟩ := hSP _ hp_mem
    rw [hInner_mkR3, hInner_mkR3] at h1 h2
    simp only [zero_mul, one_mul, zero_add] at h1 h2
    exact ⟨h1, h2⟩

  have hFin4_univ : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

  have hTetCombUnpack : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (s_loc : Fin (zhRefTetComb M_grid ℒ t).n ×
               Fin (zhRefTetComb M_grid ℒ t).n ×
               Fin (zhRefTetComb M_grid ℒ t).n ×
               Fin (zhRefTetComb M_grid ℒ t).n),
      s_loc ∈ (zhRefTetComb M_grid ℒ t).tets →
      ∃ (a : Fin 4 → Fin (zhRefTetComb M_grid ℒ t).n)
        (τ : Fin 4 → ArrSign (zhRefTetPlanes M_grid ℒ t).length),
        Function.Injective a ∧
        zhTetFinset s_loc = {a 0, a 1, a 2, a 3} ∧
        (∀ k : Fin 4, (zhRefTetComb M_grid ℒ t).pos (a k) =
          arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ k)) ∧
        (∀ k : Fin 4, arrRank (zhRefTetPlanes M_grid ℒ t) (τ k) = k.val) ∧
        (∀ k : Fin 3, τ k.castSucc ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2) ∧
        τ 3 ∈ zhRefTetChambers M_grid ℒ t ∧
        (∀ j k : Fin 4, j ≤ k → arrSignLe (τ j) (τ k)) := by
    intro t s_loc hs_loc
    unfold zhRefTetComb at s_loc hs_loc ⊢
    exact hFlagUnpack (zhRefTetPlanes M_grid ℒ t) 2 (zhRefTetChambers M_grid ℒ t) s_loc hs_loc

  
  have hFlagZ2 : ∀ t' ∈ K'.tets, ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      ι_ref (Pi.single u 1) ∈ N_flip →
      ι_ref (Pi.single v 1) ∈ E_safe '' closedCube3 1 →
      ι_ref (Pi.single v 1) ∈ K_neck := by
    rintro t' ht' u hu v hv ⟨q_u, ⟨hq_u_cube, hq_u_z⟩, hEq_u⟩ ⟨q_v, hq_v_cube, hEq_v⟩
    have hAct : ∃ x ∈ zhTetFinset t', ι_ref (Pi.single x 1) ∈ S_all ∪ (E_safe '' closedCube3 1) :=
      ⟨v, hv, Or.inr ⟨q_v, hq_v_cube, hEq_v⟩⟩
    obtain ⟨_, t, ht_int, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, rfl⟩ := hUnpackActive t' ht' hAct
    have hGrid_t := (hTint_spec t ht_int).1
    obtain ⟨hBaryRel, _⟩ := hArrBundle (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) hGrid_t
    obtain ⟨a_fl, τ_fl, _, hSet_s, hPos_s, _, hReal_012, hCh_3, hLe_fl⟩ :=
      hTetCombUnpack t s_loc hs_loc
    have hτ_real : ∀ k : Fin 4, τ_fl k ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2 := by
      intro k
      fin_cases k
      · exact hReal_012 0
      · exact hReal_012 1
      · exact hReal_012 2
      · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hCh_3 |>.1
    have hMemMap : ∀ w ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
        ∃ k : Fin 4, w = emb_t (a_fl k) := by
      intro w hw
      have hIm : zhTetFinset (zhRefMapTet4 emb_t s_loc) = (zhTetFinset s_loc).image emb_t := by
        ext z; simp [zhTetFinset, zhRefMapTet4]
      rw [hIm, hSet_s] at hw
      rcases Finset.mem_image.mp hw with ⟨x_loc, hx_loc, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_loc
      rcases hx_loc with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨k_u, rfl⟩ := hMemMap u hu
    obtain ⟨k_v, rfl⟩ := hMemMap v hv
    have hw_u_bary : ι_ref (Pi.single (emb_t (a_fl k_u)) 1) =
        zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_u)) := by
      rw [hPos_emb, hPos_s]
    have hw_v_bary : ι_ref (Pi.single (emb_t (a_fl k_v)) 1) =
        zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_v)) := by
      rw [hPos_emb, hPos_s]
    rcases le_total k_v k_u with hvu | huv
    · have hCl_v : arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_v) ∈
          arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_u) :=
        hClosed_mono _ _ (hLe_fl k_v k_u hvu)
          (hRelInt_sub_closed _ _ _ (hBaryRel _ (hτ_real k_v)))
      obtain ⟨H, _, _, hTrans⟩ := hEsafeCellTransfer (hτ_real k_u) (hBaryRel _ (hτ_real k_u))
        hq_u_cube (hEq_u.trans hw_u_bary)
      obtain ⟨_, hBv_cube, hEv_eq, hSP⟩ := hTrans _ hCl_v
      have hSP' : ∀ p ∈ slicePlanes,
          (inner ℝ p.1 q_u ≤ p.2 → inner ℝ p.1 (fc1saCellInvAff E_safe (t_of_cell H) H _) ≤ p.2) ∧
          (p.2 ≤ inner ℝ p.1 q_u → p.2 ≤ inner ℝ p.1 (fc1saCellInvAff E_safe (t_of_cell H) H _)) :=
        fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.1⟩
      have hqu_abs := abs_lt.mp hq_u_z
      have hlo := (hSlice_z2_le hSP' (Or.inl rfl)).2 (le_of_lt hqu_abs.1)
      have hhi := (hSlice_z2_le hSP' (Or.inr rfl)).1 (le_of_lt hqu_abs.2)
      refine ⟨_, ⟨hBv_cube, abs_le.mpr ⟨hlo, hhi⟩⟩, ?_⟩
      exact hEv_eq.trans hw_v_bary.symm
    · refine ⟨q_v, ⟨hq_v_cube, ?_⟩, hEq_v⟩
      by_contra hnot_le
      have hCl_u : arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_u) ∈
          arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_v) :=
        hClosed_mono _ _ (hLe_fl k_u k_v huv)
          (hRelInt_sub_closed _ _ _ (hBaryRel _ (hτ_real k_u)))
      obtain ⟨H, _, _, hTrans⟩ := hEsafeCellTransfer (hτ_real k_v) (hBaryRel _ (hτ_real k_v))
        hq_v_cube (hEq_v.trans hw_v_bary)
      obtain ⟨_, hBu_cube, hEu_eq, hSP⟩ := hTrans _ hCl_u
      have hSP' : ∀ p ∈ slicePlanes,
          (inner ℝ p.1 q_v ≤ p.2 → inner ℝ p.1 (fc1saCellInvAff E_safe (t_of_cell H) H _) ≤ p.2) ∧
          (p.2 ≤ inner ℝ p.1 q_v → p.2 ≤ inner ℝ p.1 (fc1saCellInvAff E_safe (t_of_cell H) H _)) :=
        fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.1⟩
      have hBu_eq_qu : fc1saCellInvAff E_safe (t_of_cell H) H
          (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_u))) = q_u :=
        hInj_E hBu_cube hq_u_cube (hEu_eq.trans (hw_u_bary.symm.trans hEq_u.symm))
      have hqu_abs := abs_lt.mp hq_u_z
      rcases lt_or_gt_of_ne (fun heq : |q_v 2| = 1 / 2 => hnot_le (le_of_eq heq)) with hlt | hgt
      · exact hnot_le (le_of_lt hlt)
      · rcases lt_abs.mp hgt with hp_gt | hm_gt
        · have hge := (hSlice_z2_le hSP' (Or.inr rfl)).2 (le_of_lt hp_gt)
          rw [hBu_eq_qu] at hge; linarith
        · have hle := (hSlice_z2_le hSP' (Or.inl rfl)).1 (le_of_lt (by linarith))
          rw [hBu_eq_qu] at hle; linarith

  
  have hBarrier1 : ∀ t' ∈ K'.tets, ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      let w_u := ι_ref (Pi.single u 1)
      let w_v := ι_ref (Pi.single v 1)
      w_u ∈ K_neck →
      w_v ∈ U_34 ∨ w_v ∈ S_all ∨
      (w_v ∉ S_all ∧ 1 - η_col < fc1sMu K₁ X₀₁ w_v ∧
        fc1saAmbSign K₁ X₀₁ σ₁ η_col w_v = -ε_star) := by
    intro t' ht' u hu v hv w_u w_v hwu_neck
    have hwu_cube : w_u ∈ E_safe '' closedCube3 1 := by
      rcases hwu_neck with ⟨q, ⟨hq, _⟩, heq⟩; exact ⟨q, hq, heq⟩
    have hdist : dist w_v w_u < δ_sep := by
      rw [dist_comm]
      exact lt_trans ((hUnpackActive t' ht' ⟨u, hu, Or.inr hwu_cube⟩).1 u hu v hv) hδ_surg_lt_sep
    have hwv_carr : w_v ∈ K₁.carrier := hVert_in_K₁ ht' hv
    rcases hSep_neck w_u hwu_neck w_v hwv_carr hdist with hU34 | ⟨hNotS, hMu, hSignAll⟩
    · exact Or.inl hU34
    · refine Or.inr (Or.inr ⟨hNotS, hMu, ?_⟩)
      have hMu2 : 1 - 2 * η_col < fc1sMu K₁ X₀₁ w_v := by linarith [hη_col.1]
      unfold fc1saAmbSign
      rcases hε_star with rfl | rfl
      · have hNotCond : ¬ (1 - 2 * η_col < fc1sMu K₁ X₀₁ w_v ∧
            ∃ t ∈ K₁.tets, w_v ∈ zhSimplexCarrier K₁.n (zhTetFinset t) ∧
              ∀ u ∈ zhTetFinset t \ X₀₁, σ₁ u = -1) := by
          rintro ⟨_, t₂, ht₂, hwv_t₂, hAllM1⟩
          obtain ⟨z₀, hz₀_t₂, hz₀_notX⟩ := Finset.not_subset.mp (hNoSub_K₁ t₂ ht₂)
          have hz₀_sdiff : z₀ ∈ zhTetFinset t₂ \ X₀₁ := Finset.mem_sdiff.mpr ⟨hz₀_t₂, hz₀_notX⟩
          have h1 := hAllM1 z₀ hz₀_sdiff
          have h2 := hSignAll t₂ ht₂ hwv_t₂ z₀ hz₀_sdiff
          omega
        rw [if_neg hNotCond]
        norm_num
      · rcases hwv_carr with ⟨t₁, ht₁, hwv_t₁⟩
        have hCond : 1 - 2 * η_col < fc1sMu K₁ X₀₁ w_v ∧
            ∃ t ∈ K₁.tets, w_v ∈ zhSimplexCarrier K₁.n (zhTetFinset t) ∧
              ∀ u ∈ zhTetFinset t \ X₀₁, σ₁ u = -1 :=
          ⟨hMu2, t₁, ht₁, hwv_t₁, fun z hz => by simpa using hSignAll t₁ ht₁ hwv_t₁ z hz⟩
        rw [if_pos hCond]

  have hBarrier2 : ∀ t' ∈ K'.tets, ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      let w_u := ι_ref (Pi.single u 1)
      let w_v := ι_ref (Pi.single v 1)
      w_u ∈ N_flip → w_v ∈ U_34 ∪ S_all → w_v ∈ K_neck := by
    intro t' ht' u hu v hv w_u w_v hwu_flip hwv_union
    have hwu_neck : w_u ∈ K_neck := by
      rcases hwu_flip with ⟨q, ⟨hq, hz⟩, heq⟩; exact ⟨q, ⟨hq, le_of_lt hz⟩, heq⟩
    have hwv_cube : w_v ∈ E_safe '' closedCube3 1 := by
      rcases hwv_union with ⟨q, ⟨hq, _⟩, heq⟩ | hwv_S
      · exact ⟨q, hq, heq⟩
      · rcases hBarrier1 t' ht' u hu v hv hwu_neck with ⟨q, ⟨hq, _⟩, heq⟩ | _ | ⟨hNotS, _⟩
        · exact ⟨q, hq, heq⟩
        · have hwu_cube : w_u ∈ E_safe '' closedCube3 1 := by
            rcases hwu_neck with ⟨q, ⟨hq, _⟩, heq⟩; exact ⟨q, hq, heq⟩
          have hdist : dist w_v w_u < δ_sep := by
            rw [dist_comm]
            exact lt_trans ((hUnpackActive t' ht' ⟨u, hu, Or.inr hwu_cube⟩).1 u hu v hv) hδ_surg_lt_sep
          rcases hSep_neck w_u hwu_neck w_v (hVert_in_K₁ ht' hv) hdist with ⟨q, ⟨hq, _⟩, heq⟩ | ⟨hNotS, _⟩
          · exact ⟨q, hq, heq⟩
          · exact absurd hwv_S hNotS
        · exact absurd hwv_S hNotS
    exact hFlagZ2 t' ht' u hu v hv hwu_flip hwv_cube

  have hTubeSegSep : ∀ t' ∈ K'.tets, ∀ x' ∈ zhTetFinset t', ∀ a ∈ zhTetFinset t', ∀ b ∈ zhTetFinset t',
      ι_ref (Pi.single x' 1) ∈ K_neck →
      ι_ref (Pi.single a 1) ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| < 3 / 4} →
      ι_ref (Pi.single b 1) ∈ U_34 := by
    rintro t' ht' x' hx' a ha b hb ⟨q_x, ⟨hq_x_cube, hq_x_z⟩, hEq_x⟩
      ⟨q_a, ⟨hq_a_cube, hq_a_max, _⟩, hEq_a⟩
    set w_x := ι_ref (Pi.single x' 1)
    set w_a := ι_ref (Pi.single a 1)
    set w_b := ι_ref (Pi.single b 1)
    have hUnp := (hUnpackActive t' ht' ⟨x', hx', Or.inr ⟨q_x, hq_x_cube, hEq_x⟩⟩).1
    have hdist_ax : dist w_a w_x < δ_surg := hUnp a ha x' hx'
    have hdist_bx : dist w_b w_x < δ_surg := hUnp b hb x' hx'
    obtain ⟨t_amb, ht_amb, hSub_amb⟩ := hTet_sub t' ht'
    have hwa_amb : w_a ∈ zhSimplexCarrier K₁.n (zhTetFinset t_amb) :=
      hSub_amb ⟨Pi.single a 1, hSimp_single ha, rfl⟩
    have hwb_amb : w_b ∈ zhSimplexCarrier K₁.n (zhTetFinset t_amb) :=
      hSub_amb ⟨Pi.single b 1, hSimp_single hb, rfl⟩
    have hwa_notS : w_a ∉ S_all := by
      rw [← hEq_a, hESurf_iff q_a hq_a_cube]
      exact ne_of_lt hq_a_max
    have hex_j0 : ∃ j₀ : Fin K₁.n, j₀ ∉ X₀₁ ∧ 0 < w_a j₀ := by
      have hnot_all : ¬ (∀ j : Fin K₁.n, j ∉ X₀₁ → w_a j = 0) :=
        fun hall => hwa_notS ((hSurf_supp w_a ⟨t_amb, ht_amb, hwa_amb⟩).mpr hall)
      push_neg at hnot_all
      obtain ⟨j₀, hj₀_not, hj₀_ne⟩ := hnot_all
      exact ⟨j₀, hj₀_not, lt_of_le_of_ne (hwa_amb.1 j₀) hj₀_ne.symm⟩
    obtain ⟨j₀, hj₀_notX, hj₀_pos⟩ := hex_j0

    let γ : ℝ → (Fin K₁.n → ℝ) := fun θ => (1 - θ) • w_a + θ • w_b
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_amb : ∀ θ ∈ Set.Icc (0 : ℝ) 1, γ θ ∈ zhSimplexCarrier K₁.n (zhTetFinset t_amb) := by
      intro θ ⟨hθ0, hθ1⟩
      refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hwa_amb.1 i)) (mul_nonneg hθ0 (hwb_amb.1 i)),
        ?_, fun i hi => by simp [γ, hwa_amb.2.2 i hi, hwb_amb.2.2 i hi]⟩
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hwa_amb.2.1, hwb_amb.2.1]
      ring
    have hγ_dist : ∀ θ ∈ Set.Icc (0 : ℝ) 1, dist (γ θ) w_x < δ_sep := by
      intro θ ⟨hθ0, hθ1⟩
      let M := max (dist w_a w_x) (dist w_b w_x)
      have hM_lt : M < δ_surg := max_lt hdist_ax hdist_bx
      have hdiff : γ θ - w_x = (1 - θ) • (w_a - w_x) + θ • (w_b - w_x) := by
        dsimp [γ]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [dist_eq_norm, hdiff]
      calc ‖(1 - θ) • (w_a - w_x) + θ • (w_b - w_x)‖
          ≤ ‖(1 - θ) • (w_a - w_x)‖ + ‖θ • (w_b - w_x)‖ := norm_add_le _ _
        _ = (1 - θ) * dist w_a w_x + θ * dist w_b w_x := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0,
              ← dist_eq_norm, ← dist_eq_norm]
        _ ≤ (1 - θ) * M + θ * M :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
        _ = M := by ring
        _ < δ_sep := lt_trans hM_lt hδ_surg_lt_sep
    have hγ_notS : ∀ θ ∈ Set.Ico (0 : ℝ) 1, γ θ ∉ S_all := by
      intro θ ⟨hθ0, hθ1⟩ hInS
      have hpos : 0 < (γ θ) j₀ := by
        dsimp [γ]
        have h1 : 0 < (1 - θ) * w_a j₀ := mul_pos (by linarith) hj₀_pos
        have h2 : 0 ≤ θ * w_b j₀ := mul_nonneg hθ0 (hwb_amb.1 j₀)
        linarith
      have hzero := (hSurf_supp (γ θ) ⟨t_amb, ht_amb, hγ_amb θ ⟨hθ0, le_of_lt hθ1⟩⟩).mp hInS j₀ hj₀_notX
      linarith

    let C₁ : Set (Fin K₁.n → ℝ) := E_safe '' closedCube3 1
    let T_opp : Finset (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
      K₁.tets.toFinset.filter (fun t₁ =>
        (zhTetFinset t₁ ∩ X₀₁).Nonempty ∧ ∀ y ∈ zhTetFinset t₁ \ X₀₁, σ₁ y = -ε_star)
    let C_opp : Set (Fin K₁.n → ℝ) :=
      {z : Fin K₁.n → ℝ | 1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ z} ∩
      (⋃ t₁ ∈ T_opp, zhSimplexCarrier K₁.n (zhTetFinset t₁))

    have hCl_C₁ : IsClosed C₁ :=
      ((hClosedCube_compact 1 (by norm_num)).image_of_continuousOn hCont_E).isClosed
    have hCl_Copp : IsClosed C_opp :=
      (isClosed_le continuous_const
        (continuous_finsetSum X₀₁ fun j _ => continuous_apply j)).inter
        (isClosed_biUnion_finset fun t₁ _ => hSimp_closed K₁.n (zhTetFinset t₁))

    let F₁ : Set ℝ := γ ⁻¹' C₁
    let F₂ : Set ℝ := γ ⁻¹' C_opp
    have hCl_F₁ : IsClosed F₁ := hCl_C₁.preimage hCont_γ
    have hCl_F₂ : IsClosed F₂ := hCl_Copp.preimage hCont_γ

    have hCover_Ico : Set.Ico (0 : ℝ) 1 ⊆ F₁ ∪ F₂ := by
      intro θ hθ
      have hθ_cc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1, le_of_lt hθ.2⟩
      have hwx_neck : w_x ∈ K_neck := ⟨q_x, ⟨hq_x_cube, hq_x_z⟩, hEq_x⟩
      rcases hSep_neck w_x hwx_neck (γ θ) ⟨t_amb, ht_amb, hγ_amb θ hθ_cc⟩ (hγ_dist θ hθ_cc) with
        ⟨q, ⟨hq, _⟩, heq⟩ | ⟨_, hMu, hSignAll⟩
      · exact Or.inl ⟨q, hq, heq⟩
      · right
        have hη_pos : 0 < η_col := hη_col.1
        have hMu_ge : 1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ (γ θ) := by linarith
        refine ⟨hMu_ge, Set.mem_iUnion₂.mpr ⟨t_amb, ?_, hγ_amb θ hθ_cc⟩⟩
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_amb, ⟨?_, hSignAll t_amb ht_amb (hγ_amb θ hθ_cc)⟩⟩
        have hMu_pos : 0 < fc1sMu K₁ X₀₁ (γ θ) := by linarith [hη_col.2]
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        have hSum0 : fc1sMu K₁ X₀₁ (γ θ) = 0 := by
          unfold fc1sMu
          refine Finset.sum_eq_zero fun x hx => ?_
          refine (hγ_amb θ hθ_cc).2.2 x (fun hx_t => ?_)
          have : x ∈ zhTetFinset t_amb ∩ X₀₁ := Finset.mem_inter.mpr ⟨hx_t, hx⟩
          rw [hEmp] at this; exact Finset.notMem_empty x this
        linarith

    have hDisj_Ico : Set.Ico (0 : ℝ) 1 ∩ (F₁ ∩ F₂) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro θ ⟨hθ, ⟨q, hq_cube, hEq_q⟩, hMu_ge, hInU⟩
      rcases Set.mem_iUnion₂.mp hInU with ⟨t₁, ht₁_opp, hγ_t₁⟩
      obtain ⟨ht₁_toF, ht₁_inter, ht₁_all_neg⟩ := Finset.mem_filter.mp ht₁_opp
      have ht₁_mem : t₁ ∈ K₁.tets := List.mem_toFinset.mp ht₁_toF
      have hmax_lt : max (|q 0|) (|q 1|) < 1 := by
        have hle : max (|q 0|) (|q 1|) ≤ 1 := max_le (hq_cube 0) (hq_cube 1)
        refine lt_of_le_of_ne hle (fun heq => hγ_notS θ hθ ?_)
        rw [← hEq_q]
        exact (hESurf_iff q hq_cube).mpr heq
      rw [← hEq_q] at hMu_ge hγ_t₁
      have hAllPos := hCollarSign_E q hq_cube hmax_lt hMu_ge t₁ ht₁_mem ht₁_inter hγ_t₁
      obtain ⟨y₀, hy₀_t₁, hy₀_notX⟩ := Finset.not_subset.mp (hNoSub_K₁ t₁ ht₁_mem)
      have hy₀_sd : y₀ ∈ zhTetFinset t₁ \ X₀₁ := Finset.mem_sdiff.mpr ⟨hy₀_t₁, hy₀_notX⟩
      have h1 := hAllPos y₀ hy₀_sd
      have h2 := ht₁_all_neg y₀ hy₀_sd
      rcases hε_star with rfl | rfl <;> omega

    have hSub_Ico : Set.Ico (0 : ℝ) 1 ⊆ F₁ := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        (convex_Ico (0 : ℝ) 1).isPreconnected F₁ F₂ hCl_F₁ hCl_F₂ hCover_Ico hDisj_Ico with h1 | h2
      · exact h1
      · have h0_in : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
        have h0_F1 : (0 : ℝ) ∈ F₁ := by
          change γ 0 ∈ C₁
          have hγ0 : γ 0 = w_a := by dsimp [γ]; simp
          rw [hγ0]; exact ⟨q_a, hq_a_cube, hEq_a⟩
        have h0_F2 : (0 : ℝ) ∈ F₂ := h2 h0_in
        exfalso
        have hmem_emp : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∩ (F₁ ∩ F₂) := ⟨h0_in, h0_F1, h0_F2⟩
        rw [hDisj_Ico] at hmem_emp
        exact hmem_emp

    have h1_in_F1 : (1 : ℝ) ∈ F₁ := by
      by_contra h1_not
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hCl_F₁.isOpen_compl 1 h1_not
      let θ_star : ℝ := max (1 / 2 : ℝ) (1 - r / 2)
      have hθ_ico : θ_star ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
      have hθ_ball : θ_star ∈ Metric.ball (1 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hθ_ico.2])]
        have : 1 - r / 2 ≤ θ_star := le_max_right _ _
        linarith
      exact hr_ball hθ_ball (hSub_Ico hθ_ico)

    have hwb_C1 : w_b ∈ C₁ := by
      have hγ1 : γ 1 = w_b := by dsimp [γ]; simp
      rw [← hγ1]; exact h1_in_F1
    rcases hwb_C1 with ⟨q_b, hq_b_cube, hEq_b⟩
    have hdist_E : dist (E_safe q_b) (E_safe q_x) < δ_surg := by
      rw [hEq_b, hEq_x]; exact hdist_bx
    have hq_diff : |q_b 2 - q_x 2| < 1 / 4 := hCube_uc q_b hq_b_cube q_x hq_x_cube hdist_E 2
    have hqb_z : |q_b 2| < 3 / 4 := by
      have := abs_sub_abs_le_abs_sub (q_b 2) (q_x 2)
      linarith [abs_lt.mp hq_diff, hq_x_z]
    exact ⟨q_b, ⟨hq_b_cube, hqb_z⟩, hEq_b⟩

  have hO18 : ∀ t' ∈ K'.tets, ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      let w_u := ι_ref (Pi.single u 1)
      let w_v := ι_ref (Pi.single v 1)
      (u ∈ X₀_ref → 1 - η_col < fc1sMu K₁ X₀₁ w_v) ∧
      (w_u ∈ K_neck →
        w_v ∈ U_34 ∨ w_v ∈ S_all ∨
        (w_v ∉ S_all ∧ 1 - η_col < fc1sMu K₁ X₀₁ w_v ∧
          fc1saAmbSign K₁ X₀₁ σ₁ η_col w_v = -ε_star)) ∧
      (w_u ∈ N_flip → w_v ∈ U_34 ∪ S_all → w_v ∈ K_neck) ∧
      (w_u ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| ≤ 1 / 2} →
        w_v ∈ U_34) := by
    intro t' ht' u hu v hv
    refine ⟨hCollarBound t' ht' u hu v hv,
            hBarrier1 t' ht' u hu v hv,
            hBarrier2 t' ht' u hu v hv, ?_⟩
    rintro ⟨q_u, ⟨hq_u, hmax_u, hz_u⟩, hEq_u⟩
    exact hTubeSegSep t' ht' u hu u hu v hv
      ⟨q_u, ⟨hq_u, hz_u⟩, hEq_u⟩
      ⟨q_u, ⟨hq_u, hmax_u, by linarith⟩, hEq_u⟩

  
  have hO8 : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
      ¬ ((∃ u ∈ zhTetFinset t', σ_side' u = -1) ∧
         (∃ w ∈ zhTetFinset t', σ_side' w = 1)) := by
    rintro t' ht' ⟨x', hx'_inter⟩ ⟨⟨u_m, hu_m, hσ_m⟩, ⟨u_p, hu_p, hσ_p⟩⟩
    obtain ⟨hx'_t, hx'_X0⟩ := Finset.mem_inter.mp hx'_inter
    have hex_pair : ∃ y_pos ∈ zhTetFinset t', ∃ y_neg ∈ zhTetFinset t',
        σ_side' y_pos = ε_star ∧ σ_side' y_neg = -ε_star := by
      rcases hε_star with rfl | rfl
      · exact ⟨u_m, hu_m, u_p, hu_p, hσ_m, by simpa using hσ_p⟩
      · exact ⟨u_p, hu_p, u_m, hu_m, hσ_p, by simpa using hσ_m⟩
    obtain ⟨y_pos, hy_pos, y_neg, hy_neg, hσ_pos, hσ_neg⟩ := hex_pair
    have hy_pos_notX : y_pos ∉ X₀' := by
      intro hIn; have := (hO6 y_pos).mpr hIn; rcases hε_star with rfl | rfl <;> omega
    have hy_neg_notX : y_neg ∉ X₀' := by
      intro hIn; have := (hO6 y_neg).mpr hIn; rcases hε_star with rfl | rfl <;> omega

    have hNotX0_props : ∀ {y : Fin K'.n} {q : R3},
        y ∉ X₀' → q ∈ closedCube3 1 → E_safe q = ι_ref (Pi.single y 1) →
        |q 2| ≠ 1 / 2 ∧ (1 / 2 < |q 2| → max (|q 0|) (|q 1|) < 1) := by
      intro y q hy_not hq_cube hEq
      refine ⟨fun habs => hy_not ?_, fun hgt => ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inr ⟨q, ⟨hq_cube, ?_⟩, hEq⟩⟩
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs with hp | hm
        · exact Or.inr hp
        · exact Or.inl hm
      · have hle : max (|q 0|) (|q 1|) ≤ 1 := max_le (hq_cube 0) (hq_cube 1)
        refine lt_of_le_of_ne hle (fun heq => hy_not ?_)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inl ⟨?_, ?_⟩⟩
        · rw [← hEq]; exact (hESurf_iff q hq_cube).mpr heq
        · rintro ⟨q', ⟨hq'_c, _, hz'⟩, hEq'⟩
          have hqq' := hInj_E hq'_c hq_cube (hEq'.trans hEq.symm)
          rw [hqq'] at hz'; linarith

    by_cases hwx_neck : ι_ref (Pi.single x' 1) ∈ K_neck
    · have hw_pos_out : ι_ref (Pi.single y_pos 1) ∈ U_outer := by
        by_cases hInOut : ι_ref (Pi.single y_pos 1) ∈ U_outer
        · exact hInOut
        · exfalso
          rcases hBarrier1 t' ht' x' hx'_t y_pos hy_pos hwx_neck with
            ⟨q_p, ⟨hq_p_cube, hq_p_z34⟩, hEq_p⟩ | hS | ⟨_, _, hAmbNeg⟩
          · obtain ⟨hne12, hgt_imp⟩ := hNotX0_props hy_pos_notX hq_p_cube hEq_p
            have hle12 : |q_p 2| ≤ 1 / 2 := by
              by_contra hgt
              push_neg at hgt
              exact hInOut ⟨q_p, ⟨hq_p_cube, hgt_imp hgt, hgt, hq_p_z34⟩, hEq_p⟩
            have hInFlip : ι_ref (Pi.single y_pos 1) ∈ N_flip :=
              ⟨q_p, ⟨hq_p_cube, lt_of_le_of_ne hle12 hne12⟩, hEq_p⟩
            have hVal : σ_side' y_pos = -ε_star := by
              dsimp [σ_side']; unfold fc1saSigmaPrime
              rw [if_neg hy_pos_notX, if_pos hInFlip]
            rcases hε_star with rfl | rfl <;> omega
          · have hInA : ι_ref (Pi.single y_pos 1) ∈ A_open := by
              by_contra hNotA
              exact hy_pos_notX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hS, hNotA⟩⟩)
            have hInFlip : ι_ref (Pi.single y_pos 1) ∈ N_flip := by
              rcases hInA with ⟨q, ⟨hq, _, hz⟩, heq⟩; exact ⟨q, ⟨hq, hz⟩, heq⟩
            have hVal : σ_side' y_pos = -ε_star := by
              dsimp [σ_side']; unfold fc1saSigmaPrime
              rw [if_neg hy_pos_notX, if_pos hInFlip]
            rcases hε_star with rfl | rfl <;> omega
          · have hVal : σ_side' y_pos = -ε_star := by
              dsimp [σ_side']; unfold fc1saSigmaPrime
              rw [if_neg hy_pos_notX]
              by_cases hFlip : ι_ref (Pi.single y_pos 1) ∈ N_flip
              · rw [if_pos hFlip]
              · rw [if_neg hFlip, if_neg hInOut]; exact hAmbNeg
            rcases hε_star with rfl | rfl <;> omega
      rcases hw_pos_out with ⟨q_p, ⟨hq_p_cube, hq_p_max, hq_p_gt12, hq_p_lt34⟩, hEq_p⟩
      have hw_neg_U34 : ι_ref (Pi.single y_neg 1) ∈ U_34 :=
        hTubeSegSep t' ht' x' hx'_t y_pos hy_pos y_neg hy_neg hwx_neck
          ⟨q_p, ⟨hq_p_cube, hq_p_max, hq_p_lt34⟩, hEq_p⟩
      rcases hw_neg_U34 with ⟨q_n, ⟨hq_n_cube, hq_n_lt34⟩, hEq_n⟩
      have hNegNotFlip : ι_ref (Pi.single y_neg 1) ∉ N_flip := by
        intro hNegFlip
        have hPosNeck : ι_ref (Pi.single y_pos 1) ∈ K_neck :=
          hBarrier2 t' ht' y_neg hy_neg y_pos hy_pos hNegFlip
            (Or.inl ⟨q_p, ⟨hq_p_cube, hq_p_lt34⟩, hEq_p⟩)
        rcases hPosNeck with ⟨q', ⟨hq'_cube, hq'_le12⟩, hEq'⟩
        have hqq' := hInj_E hq'_cube hq_p_cube (hEq'.trans hEq_p.symm)
        rw [hqq'] at hq'_le12
        linarith
      obtain ⟨hne12_n, hgt_imp_n⟩ := hNotX0_props hy_neg_notX hq_n_cube hEq_n
      have hgt12_n : 1 / 2 < |q_n 2| := by
        have hge : 1 / 2 ≤ |q_n 2| := by
          by_contra hlt; push_neg at hlt
          exact hNegNotFlip ⟨q_n, ⟨hq_n_cube, hlt⟩, hEq_n⟩
        exact lt_of_le_of_ne hge hne12_n.symm
      have hw_neg_out : ι_ref (Pi.single y_neg 1) ∈ U_outer :=
        ⟨q_n, ⟨hq_n_cube, hgt_imp_n hgt12_n, hgt12_n, hq_n_lt34⟩, hEq_n⟩
      have hVal_n : σ_side' y_neg = ε_star := by
        dsimp [σ_side']; unfold fc1saSigmaPrime
        rw [if_neg hy_neg_notX, if_neg hNegNotFlip, if_pos hw_neg_out]
      rcases hε_star with rfl | rfl <;> omega
    · have hwx_S : ι_ref (Pi.single x' 1) ∈ S_all := by
        rcases (Finset.mem_filter.mp hx'_X0).2 with ⟨hS, _⟩ | ⟨q, ⟨hq_c, hq_eq⟩, hEq⟩
        · exact hS
        · exfalso; apply hwx_neck
          refine ⟨q, ⟨hq_c, ?_⟩, hEq⟩
          rcases hq_eq with h1 | h2 <;> [rw [h1]; rw [h2]] <;> norm_num
      have hx'_ref : x' ∈ X₀_ref := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx_S⟩
      obtain ⟨t_amb, ht_amb, hSub_amb⟩ := hTet_sub t' ht'
      have hwx_amb : ι_ref (Pi.single x' 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t_amb) :=
        hSub_amb ⟨Pi.single x' 1, hSimp_single hx'_t, rfl⟩
      have hwx_zero : ∀ j : Fin K₁.n, j ∉ X₀₁ → ι_ref (Pi.single x' 1) j = 0 :=
        (hSurf_supp _ ⟨t_amb, ht_amb, hwx_amb⟩).mp hwx_S
      have hInter_amb : (zhTetFinset t_amb ∩ X₀₁).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        have hSum0 : ∑ j : Fin K₁.n, ι_ref (Pi.single x' 1) j = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ X₀₁
          · refine hwx_amb.2.2 j (fun hjt => ?_)
            have hmem : j ∈ zhTetFinset t_amb ∩ X₀₁ := Finset.mem_inter.mpr ⟨hjt, hj⟩
            rw [hEmp] at hmem; exact Finset.notMem_empty j hmem
          · exact hwx_zero j hj
        linarith [hwx_amb.2.1]
      obtain ⟨z₀, hz₀_t, hz₀_notX⟩ := Finset.not_subset.mp (hNoSub_K₁ t_amb ht_amb)
      let ε_t : ℤ := σ₁ z₀
      have hε_t_pm : ε_t = -1 ∨ ε_t = 1 := hSigPM_K₁ t_amb ht_amb hInter_amb z₀ hz₀_t hz₀_notX
      have hAll_amb : ∀ z ∈ zhTetFinset t_amb \ X₀₁, σ₁ z = ε_t := by
        intro z hz
        obtain ⟨hz_t, hz_notX⟩ := Finset.mem_sdiff.mp hz
        rcases hSigPM_K₁ t_amb ht_amb hInter_amb z hz_t hz_notX with hm | hp <;>
        rcases hε_t_pm with hm0 | hp0
        · exact hm.trans hm0.symm
        · exfalso; exact hNoMix_K₁ t_amb ht_amb hInter_amb ⟨⟨z, hz_t, hm⟩, ⟨z₀, hz₀_t, hp0⟩⟩
        · exfalso; exact hNoMix_K₁ t_amb ht_amb hInter_amb ⟨⟨z₀, hz₀_t, hm0⟩, ⟨z, hz_t, hp⟩⟩
        · exact hp.trans hp0.symm
      have hConst_off : ∀ y ∈ zhTetFinset t', y ∉ X₀' → σ_side' y = ε_t := by
        intro y hy hy_notX
        set w_y := ι_ref (Pi.single y 1)
        have hw_not_flip : w_y ∉ N_flip := fun hFl =>
          hwx_neck (hBarrier2 t' ht' y hy x' hx'_t hFl (Or.inr hwx_S))
        have hw_not_S : w_y ∉ S_all := by
          intro hS
          have hInA : w_y ∈ A_open := by
            by_contra hNotA
            exact hy_notX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hS, hNotA⟩⟩)
          rcases hInA with ⟨q, ⟨hq, _, hz⟩, heq⟩
          exact hw_not_flip ⟨q, ⟨hq, hz⟩, heq⟩
        have hwy_amb : w_y ∈ zhSimplexCarrier K₁.n (zhTetFinset t_amb) :=
          hSub_amb ⟨Pi.single y 1, hSimp_single hy, rfl⟩
        have hex_jy : ∃ j_y : Fin K₁.n, j_y ∉ X₀₁ ∧ 0 < w_y j_y := by
          have hnot_all : ¬ (∀ j : Fin K₁.n, j ∉ X₀₁ → w_y j = 0) :=
            fun hall => hw_not_S ((hSurf_supp w_y ⟨t_amb, ht_amb, hwy_amb⟩).mpr hall)
          push_neg at hnot_all
          obtain ⟨j_y, hjy_not, hjy_ne⟩ := hnot_all
          exact ⟨j_y, hjy_not, lt_of_le_of_ne (hwy_amb.1 j_y) hjy_ne.symm⟩
        obtain ⟨j_y, hjy_notX, hjy_pos⟩ := hex_jy
        have hjy_t : j_y ∈ zhTetFinset t_amb := by
          by_contra hnot; linarith [hwy_amb.2.2 j_y hnot]
        have hjy_sig : σ₁ j_y = ε_t := hAll_amb j_y (Finset.mem_sdiff.mpr ⟨hjy_t, hjy_notX⟩)
        have hMu1 : 1 - η_col < fc1sMu K₁ X₀₁ w_y := hCollarBound t' ht' x' hx'_t y hy hx'_ref
        have hMu2 : 1 - 2 * η_col < fc1sMu K₁ X₀₁ w_y := by linarith [hη_col.1]
        dsimp [σ_side']; unfold fc1saSigmaPrime
        rw [if_neg hy_notX, if_neg hw_not_flip]
        by_cases hw_out : w_y ∈ U_outer
        · rw [if_pos hw_out]
          rcases hw_out with ⟨q_y, ⟨hq_y_cube, hq_y_max, _, _⟩, hEq_y⟩
          have hMu_le : 1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ (E_safe q_y) := by rw [hEq_y]; linarith
          have hwy_amb' : E_safe q_y ∈ zhSimplexCarrier K₁.n (zhTetFinset t_amb) := by
            rw [hEq_y]; exact hwy_amb
          have hCol := hCollarSign_E q_y hq_y_cube hq_y_max hMu_le t_amb ht_amb hInter_amb hwy_amb'
          have hz₀_col := hCol z₀ (Finset.mem_sdiff.mpr ⟨hz₀_t, hz₀_notX⟩)
          exact hz₀_col.symm
        · rw [if_neg hw_out]
          unfold fc1saAmbSign
          rcases hε_t_pm with hm0 | hp0
          · rw [hm0, if_pos]
            exact ⟨hMu2, t_amb, ht_amb, hwy_amb, fun u hu => (hAll_amb u hu).trans hm0⟩
          · rw [hp0, if_neg]
            rintro ⟨_, t₂, _, hwy_t₂, hAllM1⟩
            have hjy_t₂ : j_y ∈ zhTetFinset t₂ := by
              by_contra hnot; linarith [hwy_t₂.2.2 j_y hnot]
            have h1 := hAllM1 j_y (Finset.mem_sdiff.mpr ⟨hjy_t₂, hjy_notX⟩)
            omega
      have h1 := hConst_off y_pos hy_pos hy_pos_notX
      have h2 := hConst_off y_neg hy_neg hy_neg_notX
      rcases hε_star with rfl | rfl <;> omega

  
  have hTopTransfer : ∀ t' ∈ K'.tets,
      (∃ x ∈ zhTetFinset t', ι_ref (Pi.single x 1) ∈ S_all ∪ (E_safe '' closedCube3 1)) →
      ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        (∀ v ∈ zhTetFinset t', 0 < z v) →
        ∃ u_top ∈ zhTetFinset t',
          let w_top := ι_ref (Pi.single u_top 1)
          (∀ j : Fin K₁.n, 0 < (ι_ref z) j ↔ 0 < w_top j) ∧
          (∀ q_top ∈ closedCube3 1, E_safe q_top = w_top →
            ∃ H ∈ cells_E,
              let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
              ∀ y ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
                B_H (ι_ref y) ∈ closedCube3 1 ∧
                E_safe (B_H (ι_ref y)) = ι_ref y ∧
                (∀ c : ℝ, (c = -(1 / 2 : ℝ) ∨ c = (1 / 2 : ℝ)) →
                  (q_top 2 ≤ c → (B_H (ι_ref y)) 2 ≤ c) ∧
                  (c ≤ q_top 2 → c ≤ (B_H (ι_ref y)) 2))) ∧
          (∀ q_z ∈ closedCube3 1, E_safe q_z = ι_ref z →
            ∃ q_top ∈ closedCube3 1,
              E_safe q_top = w_top ∧
              (max (|q_z 0|) (|q_z 1|) < 1 → max (|q_top 0|) (|q_top 1|) < 1) ∧
              (|q_z 2| < 1 / 2 → |q_top 2| < 1 / 2) ∧
              (1 / 2 < |q_z 2| → 1 / 2 < |q_top 2|) ∧
              (|q_z 2| < 3 / 4 → |q_top 2| < 3 / 4)) := by
    intro t' ht' hAct z hz hz_pos
    obtain ⟨_, t, ht_int, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, rfl⟩ := hUnpackActive t' ht' hAct
    have hGrid_t := (hTint_spec t ht_int).1
    obtain ⟨hBaryRel, hRk3_ne1⟩ := hArrBundle (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) hGrid_t
    obtain ⟨a_fl, τ_fl, ha_inj, hSet_s, hPos_s, hRk_fl, hReal_012, hCh_3, hLe_fl⟩ :=
      hTetCombUnpack t s_loc hs_loc
    have hτ_real : ∀ k : Fin 4, τ_fl k ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2 := by
      intro k; fin_cases k
      · exact hReal_012 0
      · exact hReal_012 1
      · exact hReal_012 2
      · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hCh_3 |>.1
    have hInj_fl : Function.Injective (fun k : Fin 4 => emb_t (a_fl k)) := hInj_emb.comp ha_inj
    have hSet_t' : zhTetFinset (zhRefMapTet4 emb_t s_loc) =
        Finset.univ.image (fun k : Fin 4 => emb_t (a_fl k)) := by
      have h1 : zhTetFinset (zhRefMapTet4 emb_t s_loc) = (zhTetFinset s_loc).image emb_t := by
        ext w; simp [zhTetFinset, zhRefMapTet4]
      have h2 : zhTetFinset s_loc = Finset.univ.image a_fl := by
        rw [hSet_s, hFin4_univ]; simp
      rw [h1, h2, Finset.image_image]; rfl
    have hy_sum4 : ∀ y ∈ zhSimplexCarrier K'.n (zhTetFinset (zhRefMapTet4 emb_t s_loc)),
        ∑ k : Fin 4, y (emb_t (a_fl k)) = 1 := by
      intro y hy
      rw [← Finset.sum_image (fun j _ k _ hjk => hInj_fl hjk), ← hSet_t', ← hy.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hy.2.2 v hv)
    let x_of : (Fin K'.n → ℝ) → R3 := fun y =>
      ∑ k : Fin 4, y (emb_t (a_fl k)) • arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k)
    have hy_embed : ∀ y ∈ zhSimplexCarrier K'.n (zhTetFinset (zhRefMapTet4 emb_t s_loc)),
        ι_ref y = zhStdTetEmbed K₁.n t (x_of y) := by
      intro y hy
      conv_lhs => rw [hSimp_sum hy, hSet_t']
      rw [Finset.sum_image (fun j _ k _ hjk => hInj_fl hjk), map_sum,
        hStdEmbed_aff t Finset.univ _ _ (hy_sum4 y hy)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hPos_emb, hPos_s]
    have hy_cl : ∀ y ∈ zhSimplexCarrier K'.n (zhTetFinset (zhRefMapTet4 emb_t s_loc)),
        x_of y ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl 3) := by
      intro y hy
      refine (hClosed_conv _ _ (τ_fl 3)).sum_mem (fun k _ => hy.1 _) (hy_sum4 y hy) (fun k _ => ?_)
      exact hClosed_mono _ _ (hLe_fl k 3 (by omega))
        (hRelInt_sub_closed _ _ _ (hBaryRel _ (hτ_real k)))
    let u_top : Fin K'.n := emb_t (a_fl 3)
    have hu_top_mem : u_top ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc) := by
      rw [hSet_t']; exact Finset.mem_image_of_mem _ (Finset.mem_univ 3)
    have hw_top_bary : ι_ref (Pi.single u_top 1) =
        zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl 3)) := by
      dsimp [u_top]; rw [hPos_emb, hPos_s]
    have hBary3_rel := hBaryRel _ (hτ_real 3)
    have hx_z_rel : x_of z ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl 3) := by
      refine ⟨(hy_cl z hz).1, funext fun i => ?_⟩
      have hNe1 : τ_fl 3 i ≠ 1 := hRk3_ne1 (τ_fl 3) (hRk_fl 3) i
      have h02 : τ_fl 3 i = 0 ∨ τ_fl 3 i = 2 := by
        generalize τ_fl 3 i = u at hNe1 ⊢; fin_cases u <;> simp at hNe1 ⊢
      set p := (zhRefTetPlanes M_grid ℒ t)[i.val]'i.isLt
      have hInner_xz : inner ℝ p.1 (x_of z) =
          ∑ k : Fin 4, z (emb_t (a_fl k)) *
            inner ℝ p.1 (arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k)) := by
        dsimp [x_of]; rw [inner_sum]; exact Finset.sum_congr rfl fun k _ => inner_smul_right _ _ _
      have hSum_p2 : (∑ k : Fin 4, z (emb_t (a_fl k)) * p.2) = p.2 := by
        rw [← Finset.sum_mul, hy_sum4 z hz, one_mul]
      have hz3_pos : 0 < z (emb_t (a_fl 3)) := hz_pos u_top hu_top_mem
      rcases h02 with h0 | h2
      · rw [h0, (hPtSign_iff (zhRefTetPlanes M_grid ℒ t) (x_of z) i).1]
        change inner ℝ p.1 (x_of z) < p.2
        rw [hInner_xz, ← hSum_p2]
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨3, Finset.mem_univ 3, ?_⟩
        · have hcl_k := hClosed_mono _ _ (hLe_fl k 3 (by omega))
            (hRelInt_sub_closed _ _ _ (hBaryRel _ (hτ_real k)))
          exact mul_le_mul_of_nonneg_left ((hcl_k.2 i).1 (by rw [h0]; decide)) (hz.1 _)
        · have hlt3 := (hPtSign_iff (zhRefTetPlanes M_grid ℒ t) _ i).1.mp
            (by rw [hBary3_rel.2, h0])
          exact mul_lt_mul_of_pos_left hlt3 hz3_pos
      · rw [h2, (hPtSign_iff (zhRefTetPlanes M_grid ℒ t) (x_of z) i).2.2]
        change p.2 < inner ℝ p.1 (x_of z)
        rw [hInner_xz, ← hSum_p2]
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨3, Finset.mem_univ 3, ?_⟩
        · have hcl_k := hClosed_mono _ _ (hLe_fl k 3 (by omega))
            (hRelInt_sub_closed _ _ _ (hBaryRel _ (hτ_real k)))
          exact mul_le_mul_of_nonneg_left ((hcl_k.2 i).2 (by rw [h2]; decide)) (hz.1 _)
        · have hgt3 := (hPtSign_iff (zhRefTetPlanes M_grid ℒ t) _ i).2.2.mp
            (by rw [hBary3_rel.2, h2])
          exact mul_lt_mul_of_pos_left hgt3 hz3_pos
    refine ⟨u_top, hu_top_mem, fun j => ?_, fun q_top hq_top hEq_top => ?_, fun q_z hq_z hEq_z => ?_⟩
    · rw [hy_embed z hz, hw_top_bary]
      exact (hCoord_transfer j (hτ_real 3) (hy_cl z hz) hBary3_rel).2.2 hx_z_rel
    · obtain ⟨H, hH_mem, _, hTrans⟩ := hEsafeCellTransfer (hτ_real 3) hBary3_rel hq_top
        (hEq_top.trans hw_top_bary)
      refine ⟨H, hH_mem, fun y hy => ?_⟩
      obtain ⟨_, hBy_cube, hEy_eq, hSP⟩ := hTrans (x_of y) (hy_cl y hy)
      rw [← hy_embed y hy] at hBy_cube hEy_eq hSP
      have hSP' : ∀ p ∈ slicePlanes,
          (inner ℝ p.1 q_top ≤ p.2 → inner ℝ p.1 (fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref y)) ≤ p.2) ∧
          (p.2 ≤ inner ℝ p.1 q_top → p.2 ≤ inner ℝ p.1 (fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref y))) :=
        fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.1⟩
      exact ⟨hBy_cube, hEy_eq, fun c hc => hSlice_z2_le hSP' hc⟩
    · obtain ⟨H, _, _, hTrans⟩ := hEsafeCellTransfer (hτ_real 3) hx_z_rel hq_z
        (hEq_z.trans (hy_embed z hz))
      obtain ⟨_, hBtop_cube, hEtop_eq, hSP⟩ := hTrans _ (hRelInt_sub_closed _ _ _ hBary3_rel)
      rw [← hw_top_bary] at hBtop_cube hEtop_eq hSP
      set q_top := fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref (Pi.single u_top 1))
      have hStr := fun p hp => (hSP p hp).2.2 hBary3_rel
      have hCoordIff : ∀ (a b c d : ℝ), (BraidClosure.mkR3 a b c, d) ∈ slicePlanes →
          (a * q_top 0 + b * q_top 1 + c * q_top 2 < d ↔ a * q_z 0 + b * q_z 1 + c * q_z 2 < d) ∧
          (d < a * q_top 0 + b * q_top 1 + c * q_top 2 ↔ d < a * q_z 0 + b * q_z 1 + c * q_z 2) := by
        intro a b c d hp
        obtain ⟨h1, h2⟩ := hStr _ hp
        rw [hInner_mkR3, hInner_mkR3] at h1 h2
        exact ⟨h1, h2⟩
      refine ⟨q_top, hBtop_cube, hEtop_eq, ?_, ?_, ?_, ?_⟩
      · intro hmax
        obtain ⟨hx0, hx1⟩ := max_lt_iff.mp hmax
        obtain ⟨hx0_lo, hx0_hi⟩ := abs_lt.mp hx0
        obtain ⟨hx1_lo, hx1_hi⟩ := abs_lt.mp hx1
        have h0_lo := (hCoordIff 1 0 0 (-1) (by simp [slicePlanes])).2.mpr (by linarith)
        have h0_hi := (hCoordIff 1 0 0 1 (by simp [slicePlanes])).1.mpr (by linarith)
        have h1_lo := (hCoordIff 0 1 0 (-1) (by simp [slicePlanes])).2.mpr (by linarith)
        have h1_hi := (hCoordIff 0 1 0 1 (by simp [slicePlanes])).1.mpr (by linarith)
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · intro hz12
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hz12
        have h_lo := (hCoordIff 0 0 1 (-(1 / 2)) (by simp [slicePlanes])).2.mpr (by linarith)
        have h_hi := (hCoordIff 0 0 1 (1 / 2) (by simp [slicePlanes])).1.mpr (by linarith)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · intro hz_gt
        rcases lt_abs.mp hz_gt with hp | hm
        · have h_gt := (hCoordIff 0 0 1 (1 / 2) (by simp [slicePlanes])).2.mpr (by linarith)
          exact lt_abs.mpr (Or.inl (by linarith))
        · have h_lt := (hCoordIff 0 0 1 (-(1 / 2)) (by simp [slicePlanes])).1.mpr (by linarith)
          exact lt_abs.mpr (Or.inr (by linarith))
      · intro hz34
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hz34
        have h_lo := (hCoordIff 0 0 1 (-(3 / 4)) (by simp [slicePlanes])).2.mpr (by linarith)
        have h_hi := (hCoordIff 0 0 1 (3 / 4) (by simp [slicePlanes])).1.mpr (by linarith)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

  have hFaceZ0Cell : ∀ (t'_0 : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (f' : Finset (Fin K'.n)) (z₀ : ℝ),
      t'_0 ∈ K'.tets →
      f' ⊆ zhTetFinset t'_0 →
      f'.Nonempty →
      (z₀ = -(1 / 2 : ℝ) ∨ z₀ = (1 / 2 : ℝ)) →
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = z₀} →
      ∃ H₀ ∈ cells_E,
        let B₀ := fc1saCellInvAff E_safe (t_of_cell H₀) H₀
        ∀ y ∈ zhSimplexCarrier K'.n f',
          B₀ (ι_ref y) ∈ closedCube3 1 ∧
          E_safe (B₀ (ι_ref y)) = ι_ref y ∧
          (B₀ (ι_ref y)) 2 = z₀ := by
    intro t'_0 f' z₀ ht'_0 hf'_sub hf'_ne hz₀ hf'_cap
    obtain ⟨v_wit, hv_wit⟩ := hf'_ne
    have hw_wit_cap : ι_ref (Pi.single v_wit 1) ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = z₀} :=
      hf'_cap ⟨Pi.single v_wit 1, hSimp_single hv_wit, rfl⟩
    have hAct : ∃ x ∈ zhTetFinset t'_0, ι_ref (Pi.single x 1) ∈ S_all ∪ (E_safe '' closedCube3 1) := by
      rcases hw_wit_cap with ⟨q, ⟨hq, _⟩, heq⟩
      exact ⟨v_wit, hf'_sub hv_wit, Or.inr ⟨q, hq, heq⟩⟩
    obtain ⟨_, t, ht_int, emb_t, hInj_emb, hPos_emb, s_loc, hs_loc, rfl⟩ := hUnpackActive t'_0 ht'_0 hAct
    have hGrid_t := (hTint_spec t ht_int).1
    obtain ⟨hBaryRel, _⟩ := hArrBundle (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) hGrid_t
    obtain ⟨a_fl, τ_fl, ha_inj, hSet_s, hPos_s, _, hReal_012, hCh_3, hLe_fl⟩ :=
      hTetCombUnpack t s_loc hs_loc
    have hτ_real : ∀ k : Fin 4, τ_fl k ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2 := by
      intro k; fin_cases k
      · exact hReal_012 0
      · exact hReal_012 1
      · exact hReal_012 2
      · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hCh_3 |>.1
    have hInj_fl : Function.Injective (fun k : Fin 4 => emb_t (a_fl k)) := hInj_emb.comp ha_inj
    have hSet_t' : zhTetFinset (zhRefMapTet4 emb_t s_loc) =
        Finset.univ.image (fun k : Fin 4 => emb_t (a_fl k)) := by
      have h1 : zhTetFinset (zhRefMapTet4 emb_t s_loc) = (zhTetFinset s_loc).image emb_t := by
        ext w; simp [zhTetFinset, zhRefMapTet4]
      have h2 : zhTetFinset s_loc = Finset.univ.image a_fl := by
        rw [hSet_s, hFin4_univ]; simp
      rw [h1, h2, Finset.image_image]; rfl
    let K_idx : Finset (Fin 4) := Finset.univ.filter (fun k : Fin 4 => emb_t (a_fl k) ∈ f')
    have hIm_K : K_idx.image (fun k : Fin 4 => emb_t (a_fl k)) = f' := by
      ext v; simp only [K_idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hk, heq⟩ => heq ▸ hk, fun hv => ?_⟩
      have hv_t : v ∈ Finset.univ.image (fun k : Fin 4 => emb_t (a_fl k)) := hSet_t' ▸ hf'_sub hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv_t
      exact ⟨k, hv, rfl⟩
    have hK_ne : K_idx.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      rw [hEmp, Finset.image_empty] at hIm_K
      rw [← hIm_K] at hv_wit
      exact Finset.notMem_empty v_wit hv_wit
    let k_max : Fin 4 := K_idx.max' hK_ne
    have hk_max_in_f : emb_t (a_fl k_max) ∈ f' :=
      (Finset.mem_filter.mp (Finset.max'_mem K_idx hK_ne)).2
    rcases hf'_cap ⟨Pi.single (emb_t (a_fl k_max)) 1, hSimp_single hk_max_in_f, rfl⟩ with
      ⟨q_max, ⟨hq_max_cube, hq_max_z⟩, hEq_max⟩
    have hw_max_bary : ι_ref (Pi.single (emb_t (a_fl k_max)) 1) =
        zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_max)) := by
      rw [hPos_emb, hPos_s]
    obtain ⟨H₀, hH₀_mem, _, hTrans⟩ := hEsafeCellTransfer (hτ_real k_max)
      (hBaryRel _ (hτ_real k_max)) hq_max_cube (hEq_max.trans hw_max_bary)
    refine ⟨H₀, hH₀_mem, fun y hy => ?_⟩
    have hy_sumK : ∑ k ∈ K_idx, y (emb_t (a_fl k)) = 1 := by
      rw [← Finset.sum_image (fun j _ k _ hjk => hInj_fl hjk), hIm_K, ← hy.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hy.2.2 v hv)
    let x_y : R3 := ∑ k ∈ K_idx, y (emb_t (a_fl k)) • arrBary (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k)
    have hy_embed : ι_ref y = zhStdTetEmbed K₁.n t x_y := by
      conv_lhs => rw [hSimp_sum hy, ← hIm_K]
      rw [Finset.sum_image (fun j _ k _ hjk => hInj_fl hjk), map_sum,
        hStdEmbed_aff t K_idx _ _ hy_sumK]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hPos_emb, hPos_s]
    have hx_y_cl : x_y ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 (τ_fl k_max) := by
      refine (hClosed_conv _ _ (τ_fl k_max)).sum_mem (fun k _ => hy.1 _) hy_sumK (fun k hk => ?_)
      exact hClosed_mono _ _ (hLe_fl k k_max (Finset.le_max' K_idx k hk))
        (hRelInt_sub_closed _ _ _ (hBaryRel _ (hτ_real k)))
    obtain ⟨_, hBy_cube, hEy_eq, hSP⟩ := hTrans x_y hx_y_cl
    rw [← hy_embed] at hBy_cube hEy_eq hSP
    have hSP' : ∀ p ∈ slicePlanes,
        (inner ℝ p.1 q_max ≤ p.2 → inner ℝ p.1 (fc1saCellInvAff E_safe (t_of_cell H₀) H₀ (ι_ref y)) ≤ p.2) ∧
        (p.2 ≤ inner ℝ p.1 q_max → p.2 ≤ inner ℝ p.1 (fc1saCellInvAff E_safe (t_of_cell H₀) H₀ (ι_ref y))) :=
      fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.1⟩
    have hle := (hSlice_z2_le hSP' hz₀).1 (le_of_eq hq_max_z)
    have hge := (hSlice_z2_le hSP' hz₀).2 (le_of_eq hq_max_z.symm)
    exact ⟨hBy_cube, hEy_eq, le_antisymm hle hge⟩

  have hCont_ref : Continuous ⇑ι_ref := by
    have hEq : (⇑ι_ref : (Fin K'.n → ℝ) → (Fin K₁.n → ℝ)) =
        fun z j => ∑ i : Fin K'.n, z i * ι_ref (Pi.single i 1) j := by
      ext z j
      have hz_sum : z = ∑ i : Fin K'.n, z i • Pi.single i (1 : ℝ) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : (∑ i : Fin K'.n, z i * (Pi.single i (1 : ℝ) : Fin K'.n → ℝ) k) =
            ∑ i : Fin K'.n, Pi.single i (z i) k :=
          Finset.sum_congr rfl fun i _ => by by_cases h : k = i <;> simp [h]
        rw [h1, Finset.sum_pi_single]
        simp
      conv_lhs => rw [hz_sum]
      simp [map_sum, map_smul, Finset.sum_apply]
    rw [hEq]
    exact continuous_pi fun j => continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).mul continuous_const

  have hCompact_K' : IsCompact K'.carrier := by
    have hEq : K'.carrier = ⋃ t ∈ K'.tets.toFinset, zhSimplexCarrier K'.n (zhTetFinset t) := by
      ext z; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K'.tets.toFinset.isCompact_biUnion fun t _ => hSimp_compact K'.n (zhTetFinset t)

  haveI : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp hCompact_K'
  let e_ref : ↥K'.carrier ≃ ↥K₁.carrier :=
    Equiv.ofBijective
      (fun z => ⟨ι_ref z.1, hImg_ref ▸ ⟨z.1, z.2, rfl⟩⟩)
      ⟨fun z₁ z₂ h => Subtype.ext (hInj_ref z₁.2 z₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨w, hw⟩ => by
         rw [← hImg_ref] at hw
         rcases hw with ⟨z, hz, rfl⟩
         exact ⟨⟨z, hz⟩, rfl⟩⟩
  have hCont_eref : Continuous ⇑e_ref :=
    (hCont_ref.comp continuous_subtype_val).subtype_mk _
  have hCont_eref_symm : Continuous ⇑e_ref.symm :=
    hCont_eref.continuous_symm_of_equiv_compact_to_t2
  let s_inv : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun w =>
    if hw : w ∈ K₁.carrier then (e_ref.symm ⟨w, hw⟩).1 else 0
  have hContOn_sinv : ContinuousOn s_inv K₁.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : K₁.carrier.domRestrict s_inv = fun w : ↥K₁.carrier => (e_ref.symm w).1 := by
      funext ⟨w, hw⟩
      change (if hw' : w ∈ K₁.carrier then (e_ref.symm ⟨w, hw'⟩).1 else 0) = (e_ref.symm ⟨w, hw⟩).1
      exact dif_pos hw
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eref_symm
  have hs_inv_mem : ∀ w ∈ K₁.carrier, s_inv w ∈ K'.carrier := by
    intro w hw; dsimp [s_inv]; rw [dif_pos hw]; exact (e_ref.symm ⟨w, hw⟩).2
  have hs_inv_right : ∀ w ∈ K₁.carrier, ι_ref (s_inv w) = w := by
    intro w hw; dsimp [s_inv]; rw [dif_pos hw]
    exact Subtype.ext_iff.mp (e_ref.apply_symm_apply ⟨w, hw⟩)
  have hs_inv_left : ∀ z ∈ K'.carrier, s_inv (ι_ref z) = z := by
    intro z hz
    have hw : ι_ref z ∈ K₁.carrier := hImg_ref ▸ ⟨z, hz, rfl⟩
    dsimp [s_inv]; rw [dif_pos hw]
    exact congrArg Subtype.val (e_ref.symm_apply_apply ⟨z, hz⟩)

  have hSdiffCard1 : ∀ {n : ℕ} {A B : Finset (Fin n)},
      B ⊆ A → A.card = 4 → B.card = 3 →
      ∃ u : Fin n, A \ B = {u} ∧ u ∈ A ∧ u ∉ B ∧ A = insert u B := by
    intro n A B hBA hA4 hB3
    have hU : (A \ B) ∪ B = A := Finset.sdiff_union_of_subset hBA
    have hDisj : Disjoint (A \ B) B :=
      Finset.disjoint_left.mpr fun x hx hB => (Finset.mem_sdiff.mp hx).2 hB
    have hCardU := Finset.card_union_of_disjoint hDisj
    rw [hU, hA4, hB3] at hCardU
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (show (A \ B).card = 1 by omega)
    have hu_mem : u ∈ A \ B := hu_eq ▸ Finset.mem_singleton_self u
    obtain ⟨hu_A, hu_notB⟩ := Finset.mem_sdiff.mp hu_mem
    refine ⟨u, hu_eq, hu_A, hu_notB, ?_⟩
    rw [← hU, hu_eq, Finset.singleton_union]

  have hCentroid_mem : ∀ (v₀ v₁ v₂ : Fin K'.n),
      ((1 / 3 : ℝ) • (Pi.single v₀ (1 : ℝ) : Fin K'.n → ℝ) +
       (1 / 3 : ℝ) • (Pi.single v₁ (1 : ℝ) : Fin K'.n → ℝ) +
       (1 / 3 : ℝ) • (Pi.single v₂ (1 : ℝ) : Fin K'.n → ℝ)) ∈
      zhSimplexCarrier K'.n {v₀, v₁, v₂} := by
    intro v₀ v₁ v₂
    let e₀ : Fin K'.n → ℝ := Pi.single v₀ 1
    let e₁ : Fin K'.n → ℝ := Pi.single v₁ 1
    let e₂ : Fin K'.n → ℝ := Pi.single v₂ 1
    have hEq : (1 / 3 : ℝ) • e₀ + (1 / 3 : ℝ) • e₁ + (1 / 3 : ℝ) • e₂ =
        AffineMap.lineMap e₀ (AffineMap.lineMap e₁ e₂ (1 / 2 : ℝ)) (2 / 3 : ℝ) := by
      ext i; simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hEq]
    exact hSimp_lineMap (hSimp_single (by simp))
      (hSimp_lineMap (hSimp_single (by simp)) (hSimp_single (by simp)) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

  have hPullRay : ∀ (v₀ v₁ v₂ : Fin K'.n)
      (t'_0 : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (I_dom : Set ℝ) (w_path : ℝ → (Fin K₁.n → ℝ)),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      let f' : Finset (Fin K'.n) := {v₀, v₁, v₂}
      let z_b : Fin K'.n → ℝ := (1 / 3 : ℝ) • Pi.single v₀ 1 +
        (1 / 3 : ℝ) • Pi.single v₁ 1 + (1 / 3 : ℝ) • Pi.single v₂ 1
      t'_0 ∈ K'.tets →
      f' ⊆ zhTetFinset t'_0 →
      (0 : ℝ) ∈ I_dom →
      ContinuousOn w_path I_dom →
      Set.MapsTo w_path I_dom K₁.carrier →
      w_path 0 = ι_ref z_b →
      ∃ r > 0, ∀ s ∈ I_dom, |s| < r →
        w_path s ∉ ι_ref '' zhSimplexCarrier K'.n f' →
        ∃ (t'_s : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
          (u_s : Fin K'.n) (z_s : Fin K'.n → ℝ),
          t'_s ∈ K'.tets ∧
          f' ⊆ zhTetFinset t'_s ∧
          zhTetFinset t'_s \ f' = {u_s} ∧
          u_s ∈ zhTetFinset t'_s ∧
          u_s ∉ f' ∧
          z_s ∈ zhSimplexCarrier K'.n (zhTetFinset t'_s) ∧
          (∀ v ∈ zhTetFinset t'_s, 0 < z_s v) ∧
          ι_ref z_s = w_path s := by
    intro v₀ v₁ v₂ t'_0 I_dom w_path h01 h02 h12 f' z_b ht'_0 hf'_sub0 h0_dom hw_cont hw_maps hw_0
    have hCard_f' : f'.card = 3 := Finset.card_eq_three.mpr ⟨v₀, v₁, v₂, h01, h02, h12, rfl⟩
    have hzb_f' : z_b ∈ zhSimplexCarrier K'.n f' := hCentroid_mem v₀ v₁ v₂
    have hzb_t0 : z_b ∈ zhSimplexCarrier K'.n (zhTetFinset t'_0) :=
      ⟨hzb_f'.1, hzb_f'.2.1, fun i hi => hzb_f'.2.2 i (fun hif => hi (hf'_sub0 hif))⟩
    have hzb_carr : z_b ∈ K'.carrier := ⟨t'_0, ht'_0, hzb_t0⟩
    let γ : ℝ → (Fin K'.n → ℝ) := s_inv ∘ w_path
    have hCont_γ : ContinuousOn γ I_dom := hContOn_sinv.comp hw_cont hw_maps
    have hγ0 : γ 0 = z_b := by
      dsimp [γ]; rw [hw_0]; exact hs_inv_left z_b hzb_carr
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hCont_γ 0 h0_dom) (1 / 6 : ℝ) (by norm_num)
    refine ⟨r, hr_pos, fun s hs_dom hs_lt hw_not_img => ?_⟩
    have hdist_zb : dist (γ s) z_b < 1 / 6 := by
      rw [← hγ0]; exact hr_ball hs_dom (by simpa [Real.dist_eq] using hs_lt)
    have hzb_coords : z_b v₀ = 1 / 3 ∧ z_b v₁ = 1 / 3 ∧ z_b v₂ = 1 / 3 := by
      refine ⟨?_, ?_, ?_⟩
      · simp [z_b, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
      · simp [z_b, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12]
      · simp [z_b, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm]
    have hCoord_gt : ∀ v : Fin K'.n, z_b v = 1 / 3 → 0 < (γ s) v := by
      intro v hzv
      have hle : |γ s v - z_b v| ≤ dist (γ s) z_b := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (γ s - z_b) v
      have habs := abs_lt.mp (lt_of_le_of_lt hle hdist_zb)
      linarith
    have hγ_carr : γ s ∈ K'.carrier := hs_inv_mem (w_path s) (hw_maps hs_dom)
    have hι_γ : ι_ref (γ s) = w_path s := hs_inv_right (w_path s) (hw_maps hs_dom)
    rcases hγ_carr with ⟨t'_s, ht'_s, hγ_simp⟩
    have hf'_sub_ts : f' ⊆ zhTetFinset t'_s := by
      intro v hv
      simp only [f', Finset.mem_insert, Finset.mem_singleton] at hv
      have hv_pos : 0 < (γ s) v := by
        rcases hv with h | h | h <;> rw [h]
        · exact hCoord_gt v₀ hzb_coords.1
        · exact hCoord_gt v₁ hzb_coords.2.1
        · exact hCoord_gt v₂ hzb_coords.2.2
      by_contra hnot
      linarith [hγ_simp.2.2 v hnot]
    obtain ⟨u_s, hus_eq, hus_in, hus_not, hts_ins⟩ :=
      hSdiffCard1 hf'_sub_ts (hCard_K' t'_s ht'_s) hCard_f'
    have hus_pos : 0 < (γ s) u_s := by
      refine lt_of_le_of_ne (hγ_simp.1 u_s) (fun hzero => hw_not_img ⟨γ s, ?_, hι_γ⟩)
      refine ⟨hγ_simp.1, hγ_simp.2.1, fun i hi => ?_⟩
      by_cases hiu : i = u_s
      · rw [hiu]; exact hzero.symm
      · refine hγ_simp.2.2 i (fun hits => ?_)
        rw [hts_ins, Finset.mem_insert] at hits
        exact absurd hits (by push_neg; exact ⟨hiu, hi⟩)
    refine ⟨t'_s, u_s, γ s, ht'_s, hf'_sub_ts, hus_eq, hus_in, hus_not, hγ_simp, ?_, hι_γ⟩
    intro v hv
    rw [hts_ins, Finset.mem_insert] at hv
    rcases hv with h | hvf
    · rw [h]; exact hus_pos
    · simp only [f', Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with h | h | h <;> rw [h]
      · exact hCoord_gt v₀ hzb_coords.1
      · exact hCoord_gt v₁ hzb_coords.2.1
      · exact hCoord_gt v₂ hzb_coords.2.2

  have hTwoSidedRem : ∀ (v₀ v₁ v₂ : Fin K'.n)
      (t'_0 : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      let f' : Finset (Fin K'.n) := {v₀, v₁, v₂}
      t'_0 ∈ K'.tets →
      f' ⊆ zhTetFinset t'_0 →
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open →
      (∃ t_neg ∈ K'.tets, f' ⊆ zhTetFinset t_neg ∧
        ∀ u ∈ zhTetFinset t_neg \ f', σ_side' u = -1) ∧
      (∃ t_pos ∈ K'.tets, f' ⊆ zhTetFinset t_pos ∧
        ∀ u ∈ zhTetFinset t_pos \ f', σ_side' u = 1) := by
    intro v₀ v₁ v₂ t'_0 h01 h02 h12 f' ht'_0 hf'_sub0 hf'_rem
    have hCard_f' : f'.card = 3 := Finset.card_eq_three.mpr ⟨v₀, v₁, v₂, h01, h02, h12, rfl⟩
    let z_b : Fin K'.n → ℝ := (1 / 3 : ℝ) • Pi.single v₀ 1 +
      (1 / 3 : ℝ) • Pi.single v₁ 1 + (1 / 3 : ℝ) • Pi.single v₂ 1
    have hzb_f' : z_b ∈ zhSimplexCarrier K'.n f' := hCentroid_mem v₀ v₁ v₂
    let b_f := ι_ref z_b
    obtain ⟨t_0, ht_0, hSub_t0⟩ := hTet_sub t'_0 ht'_0
    have hy_in_t0 : ∀ y ∈ zhSimplexCarrier K'.n f',
        ι_ref y ∈ zhSimplexCarrier K₁.n (zhTetFinset t_0) := fun y hy =>
      hSub_t0 ⟨y, ⟨hy.1, hy.2.1, fun i hi => hy.2.2 i (fun hif => hi (hf'_sub0 hif))⟩, rfl⟩
    have hy_in_K' : ∀ y ∈ zhSimplexCarrier K'.n f', y ∈ K'.carrier := fun y hy =>
      ⟨t'_0, ht'_0, ⟨hy.1, hy.2.1, fun i hi => hy.2.2 i (fun hif => hi (hf'_sub0 hif))⟩⟩
    let f_old : Finset (Fin K₁.n) := X₀₁.filter (fun j => 0 < b_f j)
    have hf_old_sub_t0 : f_old ⊆ zhTetFinset t_0 := by
      intro j hj
      have hpos : 0 < b_f j := (Finset.mem_filter.mp hj).2
      by_contra hnot
      linarith [(hy_in_t0 z_b hzb_f').2.2 j hnot]
    have hy_in_fold : ∀ y ∈ zhSimplexCarrier K'.n f',
        ι_ref y ∈ zhSimplexCarrier K₁.n f_old := by
      intro y hy
      have ht0_y := hy_in_t0 y hy
      refine ⟨ht0_y.1, ht0_y.2.1, fun j hj_not => ?_⟩
      by_cases hjX : j ∈ X₀₁
      · have hnot_pos : ¬ (0 < b_f j) := fun hp =>
          hj_not (Finset.mem_filter.mpr ⟨hjX, hp⟩)
        have hbf0 : b_f j = 0 := le_antisymm (not_lt.mp hnot_pos) ((hy_in_t0 z_b hzb_f').1 j)
        have hbf_exp : b_f j = (1 / 3 : ℝ) * (ι_ref (Pi.single v₀ 1)) j +
            (1 / 3 : ℝ) * (ι_ref (Pi.single v₁ 1)) j +
            (1 / 3 : ℝ) * (ι_ref (Pi.single v₂ 1)) j := by
          simp [b_f, z_b, map_add, map_smul]
        have hv0_nn := (hy_in_t0 _ (hSimp_single (by simp [f'] : v₀ ∈ f'))).1 j
        have hv1_nn := (hy_in_t0 _ (hSimp_single (by simp [f'] : v₁ ∈ f'))).1 j
        have hv2_nn := (hy_in_t0 _ (hSimp_single (by simp [f'] : v₂ ∈ f'))).1 j
        have hv0_0 : (ι_ref (Pi.single v₀ 1)) j = 0 := by linarith
        have hv1_0 : (ι_ref (Pi.single v₁ 1)) j = 0 := by linarith
        have hv2_0 : (ι_ref (Pi.single v₂ 1)) j = 0 := by linarith
        conv_lhs => rw [hSimp_sum hy]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun v hv => ?_
        simp only [f', Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> [rw [hv0_0]; rw [hv1_0]; rw [hv2_0]] <;> ring
      · exact (hSurf_supp (ι_ref y) ⟨t_0, ht_0, ht0_y⟩).mp (hf'_rem ⟨y, hy, rfl⟩).1 j hjX
    have hf_old_card : f_old.card = 3 := by
      have hle4 : f_old.card ≤ 4 :=
        (Finset.card_le_card hf_old_sub_t0).trans_eq (hCard_K₁ t_0 ht_0)
      have hne4 : f_old.card ≠ 4 := by
        intro h4
        have hEq : f_old = zhTetFinset t_0 :=
          Finset.eq_of_subset_of_card_le hf_old_sub_t0 (by rw [hCard_K₁ t_0 ht_0, h4])
        exact hNoSub_K₁ t_0 ht_0 (hEq ▸ Finset.filter_subset _ _)
      have hne0 : f_old.card ≠ 0 := by
        intro h0
        have hemp := Finset.card_eq_zero.mp h0
        have hsum1 := (hy_in_fold z_b hzb_f').2.1
        have hsum0 : ∑ j : Fin K₁.n, b_f j = 0 :=
          Finset.sum_eq_zero fun j _ => (hy_in_fold z_b hzb_f').2.2 j (by simp [hemp])
        linarith
      have hne1 : f_old.card ≠ 1 := by
        intro h1
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
        have hConst : ∀ y ∈ zhSimplexCarrier K'.n f', ι_ref y = Pi.single a 1 := by
          intro y hy
          have hiy := hy_in_fold y hy
          ext j
          by_cases hja : j = a
          · subst hja
            have h1' := hiy.2.1
            rw [Finset.sum_eq_single j (fun k _ hk => hiy.2.2 k (by simp [ha_eq, hk]))
              (fun h => absurd (Finset.mem_univ j) h)] at h1'
            simp [h1']
          · rw [Pi.single_eq_of_ne hja]
            exact hiy.2.2 j (by simp [ha_eq, hja])
        have heq01 := (hConst _ (hSimp_single (by simp [f'] : v₀ ∈ f'))).trans
          (hConst _ (hSimp_single (by simp [f'] : v₁ ∈ f'))).symm
        have hp_eq := hInj_ref (hy_in_K' _ (hSimp_single (by simp [f'])))
          (hy_in_K' _ (hSimp_single (by simp [f']))) heq01
        have := congrFun hp_eq v₀
        simp [h01] at this
      have hne2 : f_old.card ≠ 2 := by
        intro h2
        obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
        let g : (Fin K'.n → ℝ) →ᵃ[ℝ] ℝ := ((LinearMap.proj a).comp ι_ref).toAffineMap
        refine hNoAffInj1D f' g hCard_f' (fun y₁ hy₁ y₂ hy₂ hg_eq => ?_)
        have ha_eq_y : (ι_ref y₁) a = (ι_ref y₂) a := hg_eq
        have hSumAB : ∀ y ∈ zhSimplexCarrier K'.n f', (ι_ref y) a + (ι_ref y) b = 1 := by
          intro y hy
          have hiy := hy_in_fold y hy
          rw [← Finset.sum_pair hab, ← hab_eq, ← hiy.2.1]
          exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hiy.2.2 j hj)
        have hsum1 := hSumAB y₁ hy₁
        have hsum2 := hSumAB y₂ hy₂
        have hb_eq_y : (ι_ref y₁) b = (ι_ref y₂) b := by linarith
        have hι_eq : ι_ref y₁ = ι_ref y₂ := by
          ext j
          by_cases hja : j = a
          · exact hja ▸ ha_eq_y
          · by_cases hjb : j = b
            · exact hjb ▸ hb_eq_y
            · have hnot : j ∉ f_old := by simp [hab_eq, hja, hjb]
              rw [(hy_in_fold y₁ hy₁).2.2 j hnot, (hy_in_fold y₂ hy₂).2.2 j hnot]
        exact hInj_ref (hy_in_K' y₁ hy₁) (hy_in_K' y₂ hy₂) hι_eq
      omega
    have hf_old_mem : f_old ∈ fc1SurfTris K₁ X₀₁ := by
      unfold fc1SurfTris
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
      exact ⟨⟨Finset.filter_subset _ _, hf_old_card⟩, decide_eq_true ⟨t_0, ht_0, hf_old_sub_t0⟩⟩
    have hSideRem : ∀ (sgn_r : ℤ), (sgn_r = -1 ∨ sgn_r = 1) →
        ∀ t_r ∈ K₁.tets, f_old ⊆ zhTetFinset t_r →
          (∀ u ∈ zhTetFinset t_r \ f_old, σ₁ u = sgn_r) →
          ∃ t'_r ∈ K'.tets, f' ⊆ zhTetFinset t'_r ∧
            ∀ u ∈ zhTetFinset t'_r \ f', σ_side' u = sgn_r := by
      intro sgn_r hsgn t_r ht_r hsub_r hσ_r
      obtain ⟨v_r, hvr_eq, hvr_in, hvr_not, htr_ins⟩ :=
        hSdiffCard1 hsub_r (hCard_K₁ t_r ht_r) hf_old_card
      have hvr_sig : σ₁ v_r = sgn_r := hσ_r v_r (hvr_eq ▸ Finset.mem_singleton_self v_r)
      have hvr_notX : v_r ∉ X₀₁ := by
        intro hIn; have := (hSig0_K₁ v_r).mpr hIn; rcases hsgn with rfl | rfl <;> omega
      let w_ray : ℝ → (Fin K₁.n → ℝ) := fun s => (1 - s) • b_f + s • Pi.single v_r 1
      have hCont_ray : Continuous w_ray :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hbf_tr : b_f ∈ zhSimplexCarrier K₁.n (zhTetFinset t_r) :=
        ⟨(hy_in_fold z_b hzb_f').1, (hy_in_fold z_b hzb_f').2.1,
          fun j hj => (hy_in_fold z_b hzb_f').2.2 j (fun hjf => hj (hsub_r hjf))⟩
      have hray_tr : ∀ s ∈ Set.Icc (0 : ℝ) 1, w_ray s ∈ zhSimplexCarrier K₁.n (zhTetFinset t_r) := by
        intro s ⟨hs0, hs1⟩
        have hEq : w_ray s = AffineMap.lineMap b_f (Pi.single v_r 1) s := by
          ext j; simp [w_ray, AffineMap.lineMap_apply_module]
        rw [hEq]
        exact hSimp_lineMap hbf_tr (hSimp_single hvr_in) hs0 hs1
      have hMaps_ray : Set.MapsTo w_ray (Set.Icc (0 : ℝ) 1) K₁.carrier :=
        fun s hs => ⟨t_r, ht_r, hray_tr s hs⟩
      obtain ⟨r, hr_pos, hPull⟩ := hPullRay v₀ v₁ v₂ t'_0 (Set.Icc (0 : ℝ) 1) w_ray
        h01 h02 h12 ht'_0 hf'_sub0 ⟨le_rfl, zero_le_one⟩ hCont_ray.continuousOn hMaps_ray
        (by dsimp [w_ray, b_f]; rw [sub_zero, one_smul, zero_smul, add_zero])
      let δ_r : ℝ := min (r / 2) (1 / 4)
      have hδ_pos : 0 < δ_r := lt_min (by linarith) (by norm_num)
      have hδ_lt1 : δ_r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hδ_lt_r : |δ_r| < r := by
        rw [abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hray_vr : (w_ray δ_r) v_r = δ_r := by
        dsimp [w_ray, b_f]
        rw [(hy_in_fold z_b hzb_f').2.2 v_r hvr_not]
        simp
      have hray_not_img : w_ray δ_r ∉ ι_ref '' zhSimplexCarrier K'.n f' := by
        rintro ⟨y, hy, hEq_y⟩
        have hy_vr : (ι_ref y) v_r = 0 := (hy_in_fold y hy).2.2 v_r hvr_not
        rw [hEq_y, hray_vr] at hy_vr
        linarith
      obtain ⟨t'_r, u_r, z_r, ht'_r, hf'_sub_tr, hur_eq, hur_in, hur_not, hzr_simp, hzr_pos, hι_zr⟩ :=
        hPull δ_r ⟨le_of_lt hδ_pos, le_of_lt hδ_lt1⟩ hδ_lt_r hray_not_img
      have hv0_in_tr : v₀ ∈ zhTetFinset t'_r := hf'_sub_tr (by simp)
      have hwv0_S : ι_ref (Pi.single v₀ 1) ∈ S_all :=
        (hf'_rem ⟨Pi.single v₀ 1, hSimp_single (by simp [f']), rfl⟩).1
      obtain ⟨u_top, hutop_in, hTopCoord, hTopFwd, _⟩ :=
        hTopTransfer t'_r ht'_r ⟨v₀, hv0_in_tr, Or.inl hwv0_S⟩ z_r hzr_simp hzr_pos
      have hwtop_vr_pos : 0 < (ι_ref (Pi.single u_top 1)) v_r :=
        (hTopCoord v_r).mp (by rw [hι_zr, hray_vr]; exact hδ_pos)
      have hutop_not_f : u_top ∉ f' := by
        intro hIn
        have := (hy_in_fold _ (hSimp_single hIn)).2.2 v_r hvr_not
        linarith
      have hutop_eq_ur : u_top = u_r := by
        have hmem : u_top ∈ zhTetFinset t'_r \ f' := Finset.mem_sdiff.mpr ⟨hutop_in, hutop_not_f⟩
        rw [hur_eq, Finset.mem_singleton] at hmem
        exact hmem
      subst hutop_eq_ur
      set w_ur := ι_ref (Pi.single u_top 1)
      have hwur_tr : w_ur ∈ zhSimplexCarrier K₁.n (zhTetFinset t_r) := by
        rcases hVert_in_K₁ ht'_r hutop_in with ⟨_, _, hwur_s⟩
        refine ⟨hwur_s.1, hwur_s.2.1, fun j hj_not => ?_⟩
        have hz_ray0 : (ι_ref z_r) j = 0 := by
          rw [hι_zr]; exact (hray_tr δ_r ⟨le_of_lt hδ_pos, le_of_lt hδ_lt1⟩).2.2 j hj_not
        have hnot_pos : ¬ (0 < w_ur j) := fun hp => by
          have := (hTopCoord j).mpr hp; linarith
        exact le_antisymm (not_lt.mp hnot_pos) (hwur_s.1 j)
      have hwur_not_neck : w_ur ∉ K_neck := by
        rintro ⟨q_top, ⟨hq_top_cube, hq_top_z⟩, hEq_top⟩
        obtain ⟨H, hH_mem, hCellY⟩ := hTopFwd q_top hq_top_cube hEq_top
        let Ψ_H : (Fin K'.n → ℝ) →ᵃ[ℝ] R3 :=
          (fc1saCellInvAff E_safe (t_of_cell H) H).comp ι_ref.toAffineMap
        have hΨ_spec : ∀ y ∈ zhSimplexCarrier K'.n f',
            Ψ_H y ∈ closedCube3 1 ∧ E_safe (Ψ_H y) = ι_ref y ∧
            max (|(Ψ_H y) 0|) (|(Ψ_H y) 1|) = 1 ∧
            ((Ψ_H y) 2 = -(1 / 2 : ℝ) ∨ (Ψ_H y) 2 = (1 / 2 : ℝ)) := by
          intro y hy
          have hy_tr : y ∈ zhSimplexCarrier K'.n (zhTetFinset t'_r) :=
            ⟨hy.1, hy.2.1, fun i hi => hy.2.2 i (fun hif => hi (hf'_sub_tr hif))⟩
          obtain ⟨hBy_c, hEy, hBy_z⟩ := hCellY y hy_tr
          obtain ⟨hy_S, hy_notA⟩ := hf'_rem ⟨y, hy, rfl⟩
          have hmax1 : max (|(Ψ_H y) 0|) (|(Ψ_H y) 1|) = 1 :=
            (hESurf_iff (Ψ_H y) hBy_c).mp (by dsimp [Ψ_H]; rw [hEy]; exact hy_S)
          have hqtop_abs := abs_le.mp hq_top_z
          have hlo := (hBy_z (-(1 / 2)) (Or.inl rfl)).2 hqtop_abs.1
          have hhi := (hBy_z (1 / 2) (Or.inr rfl)).1 hqtop_abs.2
          have habs_le : |(Ψ_H y) 2| ≤ 1 / 2 := abs_le.mpr ⟨hlo, hhi⟩
          have habs_not_lt : ¬ (|(Ψ_H y) 2| < 1 / 2) := fun hlt =>
            hy_notA ⟨Ψ_H y, ⟨hBy_c, hmax1, hlt⟩, hEy⟩
          have habs_eq : |(Ψ_H y) 2| = 1 / 2 :=
            le_antisymm habs_le (not_lt.mp habs_not_lt)
          refine ⟨hBy_c, hEy, hmax1, ?_⟩
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs_eq with hp | hm
          · exact Or.inr hp
          · exact Or.inl hm
        have hInj_Ψ : Set.InjOn Ψ_H (zhSimplexCarrier K'.n f') := by
          intro y₁ hy₁ y₂ hy₂ hEqΨ
          have hι_eq : ι_ref y₁ = ι_ref y₂ := by
            rw [← (hΨ_spec y₁ hy₁).2.1, ← (hΨ_spec y₂ hy₂).2.1, hEqΨ]
          exact hInj_ref (hy_in_K' y₁ hy₁) (hy_in_K' y₂ hy₂) hι_eq
        have hZ_const : ∀ y ∈ zhSimplexCarrier K'.n f', (Ψ_H y) 2 = (Ψ_H z_b) 2 := by
          intro y hy
          let y_m := AffineMap.lineMap z_b y (1 / 2 : ℝ)
          have hym_f : y_m ∈ zhSimplexCarrier K'.n f' :=
            hSimp_lineMap hzb_f' hy (by norm_num) (by norm_num)
          have hmid_z : (Ψ_H y_m) 2 = (1 / 2 : ℝ) * (Ψ_H z_b) 2 + (1 / 2 : ℝ) * (Ψ_H y) 2 := by
            dsimp [y_m]
            rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rcases (hΨ_spec z_b hzb_f').2.2.2 with hzb_z | hzb_z <;>
          rcases (hΨ_spec y hy).2.2.2 with hy_z | hy_z <;>
          rcases (hΨ_spec y_m hym_f).2.2.2 with hym_z | hym_z <;> linarith
        have hmax_lt := hCubePlaneIntCentroid v₀ v₁ v₂ Ψ_H ((Ψ_H z_b) 2) h01 h02 h12
          hInj_Ψ (fun y hy => (hΨ_spec y hy).1) hZ_const
        have hmax_eq := (hΨ_spec z_b hzb_f').2.2.1
        linarith
      have hwur_not_S : w_ur ∉ S_all := fun hInS => by
        have h0 := (hSurf_supp w_ur ⟨t_r, ht_r, hwur_tr⟩).mp hInS v_r hvr_notX
        linarith
      have hutop_notX : u_top ∉ X₀' := by
        intro hIn
        rcases (Finset.mem_filter.mp hIn).2 with ⟨hS, _⟩ | ⟨q, ⟨hq_c, hq_eq⟩, hEq⟩
        · exact hwur_not_S hS
        · apply hwur_not_neck
          refine ⟨q, ⟨hq_c, ?_⟩, hEq⟩
          rcases hq_eq with h1 | h2 <;> [rw [h1]; rw [h2]] <;> norm_num
      have hwur_notFlip : w_ur ∉ N_flip := fun ⟨q, ⟨hq_c, hq_lt⟩, hEq⟩ =>
        hwur_not_neck ⟨q, ⟨hq_c, le_of_lt hq_lt⟩, hEq⟩
      have hv0_ref : v₀ ∈ X₀_ref := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv0_S⟩
      have hMu1 : 1 - η_col < fc1sMu K₁ X₀₁ w_ur :=
        hCollarBound t'_r ht'_r v₀ hv0_in_tr u_top hutop_in hv0_ref
      have hMu2 : 1 - 2 * η_col < fc1sMu K₁ X₀₁ w_ur := by linarith [hη_col.1]
      have hInter_tr : (zhTetFinset t_r ∩ X₀₁).Nonempty := by
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < f_old.card by omega)
        exact ⟨x₀, Finset.mem_inter.mpr ⟨hsub_r hx₀, (Finset.mem_filter.mp hx₀).1⟩⟩
      have hAll_tr : ∀ u ∈ zhTetFinset t_r \ X₀₁, σ₁ u = sgn_r := by
        intro u hu
        obtain ⟨hu_t, hu_notX⟩ := Finset.mem_sdiff.mp hu
        exact hσ_r u (Finset.mem_sdiff.mpr ⟨hu_t, fun huf => hu_notX (Finset.mem_filter.mp huf).1⟩)
      have hσ_utop : σ_side' u_top = sgn_r := by
        dsimp [σ_side']; unfold fc1saSigmaPrime
        rw [if_neg hutop_notX, if_neg hwur_notFlip]
        by_cases hw_out : w_ur ∈ U_outer
        · rw [if_pos hw_out]
          rcases hw_out with ⟨q_u, ⟨hq_u_c, hq_u_max, _, _⟩, hEq_u⟩
          have hMu_le : 1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ (E_safe q_u) := by rw [hEq_u]; linarith
          have hw_tr' : E_safe q_u ∈ zhSimplexCarrier K₁.n (zhTetFinset t_r) := by
            rw [hEq_u]; exact hwur_tr
          have hCol := hCollarSign_E q_u hq_u_c hq_u_max hMu_le t_r ht_r hInter_tr hw_tr'
          exact (hCol v_r (Finset.mem_sdiff.mpr ⟨hvr_in, hvr_notX⟩)).symm.trans hvr_sig
        · rw [if_neg hw_out]
          unfold fc1saAmbSign
          rcases hsgn with rfl | rfl
          · rw [if_pos ⟨hMu2, t_r, ht_r, hwur_tr, hAll_tr⟩]
          · rw [if_neg]
            rintro ⟨_, t₂, _, hw_t₂, hAllM1⟩
            have hvr_t₂ : v_r ∈ zhTetFinset t₂ := by
              by_contra hnot; linarith [hw_t₂.2.2 v_r hnot]
            have h1 := hAllM1 v_r (Finset.mem_sdiff.mpr ⟨hvr_t₂, hvr_notX⟩)
            omega
      refine ⟨t'_r, ht'_r, hf'_sub_tr, fun u hu => ?_⟩
      rw [hur_eq, Finset.mem_singleton] at hu
      rw [hu]; exact hσ_utop
    obtain ⟨⟨t_neg1, ht_n1, hsub_n1, hσ_n1⟩, ⟨t_pos1, ht_p1, hsub_p1, hσ_p1⟩⟩ :=
      hTwoSided_K₁ f_old hf_old_mem
    exact ⟨hSideRem (-1) (Or.inl rfl) t_neg1 ht_n1 hsub_n1 hσ_n1,
           hSideRem 1 (Or.inr rfl) t_pos1 ht_p1 hsub_p1 hσ_p1⟩

  have hTwoSidedCap : ∀ (v₀ v₁ v₂ : Fin K'.n)
      (t'_0 : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (z₀ : ℝ),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      let f' : Finset (Fin K'.n) := {v₀, v₁, v₂}
      t'_0 ∈ K'.tets →
      f' ⊆ zhTetFinset t'_0 →
      (z₀ = -(1 / 2 : ℝ) ∨ z₀ = (1 / 2 : ℝ)) →
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = z₀} →
      (∃ t_neg ∈ K'.tets, f' ⊆ zhTetFinset t_neg ∧
        ∀ u ∈ zhTetFinset t_neg \ f', σ_side' u = -1) ∧
      (∃ t_pos ∈ K'.tets, f' ⊆ zhTetFinset t_pos ∧
        ∀ u ∈ zhTetFinset t_pos \ f', σ_side' u = 1) := by
    intro v₀ v₁ v₂ t'_0 z₀ h01 h02 h12 f' ht'_0 hf'_sub0 hz₀ hf'_cap
    let z_b : Fin K'.n → ℝ := (1 / 3 : ℝ) • Pi.single v₀ 1 +
      (1 / 3 : ℝ) • Pi.single v₁ 1 + (1 / 3 : ℝ) • Pi.single v₂ 1
    have hzb_f' : z_b ∈ zhSimplexCarrier K'.n f' := hCentroid_mem v₀ v₁ v₂
    have hy_in_K' : ∀ y ∈ zhSimplexCarrier K'.n f', y ∈ K'.carrier := fun y hy =>
      ⟨t'_0, ht'_0, ⟨hy.1, hy.2.1, fun i hi => hy.2.2 i (fun hif => hi (hf'_sub0 hif))⟩⟩
    obtain ⟨H₀, _, hB₀_spec⟩ := hFaceZ0Cell t'_0 f' z₀ ht'_0 hf'_sub0 ⟨v₀, by simp [f']⟩ hz₀ hf'_cap
    let Ψ_f : (Fin K'.n → ℝ) →ᵃ[ℝ] R3 :=
      (fc1saCellInvAff E_safe (t_of_cell H₀) H₀).comp ι_ref.toAffineMap
    have hInj_Ψf : Set.InjOn Ψ_f (zhSimplexCarrier K'.n f') := by
      intro y₁ hy₁ y₂ hy₂ hEqΨ
      have hι_eq : ι_ref y₁ = ι_ref y₂ := by
        rw [← (hB₀_spec y₁ hy₁).2.1, ← (hB₀_spec y₂ hy₂).2.1]
        exact congrArg E_safe hEqΨ
      exact hInj_ref (hy_in_K' y₁ hy₁) (hy_in_K' y₂ hy₂) hι_eq
    have hqb_max : max (|(Ψ_f z_b) 0|) (|(Ψ_f z_b) 1|) < 1 :=
      hCubePlaneIntCentroid v₀ v₁ v₂ Ψ_f z₀ h01 h02 h12 hInj_Ψf
        (fun y hy => (hB₀_spec y hy).1) (fun y hy => (hB₀_spec y hy).2.2)
    let q_b : R3 := Ψ_f z_b
    obtain ⟨hqb_cube, hqb_eq, hqb_z⟩ := hB₀_spec z_b hzb_f'
    have hqb_z' : q_b 2 = z₀ := hqb_z
    have hqb_eq' : E_safe q_b = ι_ref z_b := hqb_eq
    let q_vert : ℝ → R3 := fun s => q_b + s • BraidClosure.mkR3 0 0 1
    let w_vert : ℝ → (Fin K₁.n → ℝ) := fun s => E_safe (q_vert s)
    have hqv_0 : ∀ s : ℝ, (q_vert s) 0 = q_b 0 := fun s => by simp [q_vert, BraidClosure.mkR3]
    have hqv_1 : ∀ s : ℝ, (q_vert s) 1 = q_b 1 := fun s => by simp [q_vert, BraidClosure.mkR3]
    have hqv_2 : ∀ s : ℝ, (q_vert s) 2 = z₀ + s := fun s => by
      simp [q_vert, BraidClosure.mkR3]; linarith [hqb_z']
    have hqv_cube : ∀ s ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8), q_vert s ∈ closedCube3 1 := by
      intro s hs i
      fin_cases i
      · change |(q_vert s) 0| ≤ 1; rw [hqv_0]; exact hqb_cube 0
      · change |(q_vert s) 1| ≤ 1; rw [hqv_1]; exact hqb_cube 1
      · change |(q_vert s) 2| ≤ 1
        rw [hqv_2]
        rcases hz₀ with rfl | rfl <;> exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hCont_qv : Continuous q_vert :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hCont_wv : ContinuousOn w_vert (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) :=
      hCont_E.comp hCont_qv.continuousOn hqv_cube
    have hMaps_wv : Set.MapsTo w_vert (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) K₁.carrier :=
      fun s hs => (hImg_E ⟨q_vert s, hqv_cube s hs, rfl⟩).1
    have hwv_0 : w_vert 0 = ι_ref z_b := by
      dsimp [w_vert, q_vert]; rw [zero_smul, add_zero]; exact hqb_eq'
    obtain ⟨r, hr_pos, hPull⟩ := hPullRay v₀ v₁ v₂ t'_0 (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) w_vert
      h01 h02 h12 ht'_0 hf'_sub0 ⟨by norm_num, by norm_num⟩ hCont_wv hMaps_wv hwv_0
    let δ₀ : ℝ := min (r / 2) (1 / 16)
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
    have hδ₀_le : δ₀ ≤ 1 / 16 := min_le_right _ _
    have hδ₀_lt_r : δ₀ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)

    have hStepCap : ∀ (s : ℝ), s ≠ 0 → |s| = δ₀ →
        ∃ t'_s ∈ K'.tets, ∃ u_s : Fin K'.n,
          f' ⊆ zhTetFinset t'_s ∧
          zhTetFinset t'_s \ f' = {u_s} ∧
          ∃ q_s ∈ closedCube3 1,
            E_safe q_s = ι_ref (Pi.single u_s 1) ∧
            max (|q_s 0|) (|q_s 1|) < 1 ∧
            (|(q_vert s) 2| < 1 / 2 → |q_s 2| < 1 / 2) ∧
            (1 / 2 < |(q_vert s) 2| → 1 / 2 < |q_s 2|) ∧
            (|(q_vert s) 2| < 3 / 4 → |q_s 2| < 3 / 4) := by
      intro s hs_ne0 hs_abs
      have hs_le18 : |s| ≤ 1 / 8 := by linarith
      have hs_dom : s ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := abs_le.mp hs_le18
      have hs_lt_r : |s| < r := by rw [hs_abs]; exact hδ₀_lt_r
      have hw_not_img : w_vert s ∉ ι_ref '' zhSimplexCarrier K'.n f' := by
        rintro ⟨y, hy, hEq_y⟩
        rcases hf'_cap ⟨y, hy, rfl⟩ with ⟨q_y, ⟨hq_y_c, hq_y_z⟩, hEq_qy⟩
        have hq_eq := hInj_E (hqv_cube s hs_dom) hq_y_c (hEq_y.symm.trans hEq_qy.symm)
        have hz_eq : (q_vert s) 2 = q_y 2 := congrArg (fun q : R3 => q 2) hq_eq
        rw [hqv_2, hq_y_z] at hz_eq
        exact hs_ne0 (by linarith)
      obtain ⟨t'_s, u_s, z_s, ht'_s, hf'_sub_ts, hus_eq, _, _, hzs_simp, hzs_pos, hι_zs⟩ :=
        hPull s hs_dom hs_lt_r hw_not_img
      have hv0_ts : v₀ ∈ zhTetFinset t'_s := hf'_sub_ts (by simp)
      have hv0_cube : ι_ref (Pi.single v₀ 1) ∈ E_safe '' closedCube3 1 :=
        ⟨Ψ_f (Pi.single v₀ 1), (hB₀_spec _ (hSimp_single (by simp [f']))).1,
          (hB₀_spec _ (hSimp_single (by simp [f']))).2.1⟩
      obtain ⟨u_top, hutop_in, _, hTopFwd, hTopRev⟩ :=
        hTopTransfer t'_s ht'_s ⟨v₀, hv0_ts, Or.inr hv0_cube⟩ z_s hzs_simp hzs_pos
      have hutop_not_f : u_top ∉ f' := by
        intro hIn
        rcases hf'_cap ⟨Pi.single u_top 1, hSimp_single hIn, rfl⟩ with
          ⟨q_top, ⟨hq_top_c, hq_top_z⟩, hEq_top⟩
        obtain ⟨H, _, hCellY⟩ := hTopFwd q_top hq_top_c hEq_top
        obtain ⟨hBz_c, hEz, hBz_z⟩ := hCellY z_s hzs_simp
        have hle := (hBz_z z₀ hz₀).1 (le_of_eq hq_top_z)
        have hge := (hBz_z z₀ hz₀).2 (le_of_eq hq_top_z.symm)
        have hBz_eq_qv := hInj_E hBz_c (hqv_cube s hs_dom) (hEz.trans hι_zs)
        have hz_eq : (fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z_s)) 2 = (q_vert s) 2 :=
          congrArg (fun q : R3 => q 2) hBz_eq_qv
        rw [hqv_2] at hz_eq
        exact hs_ne0 (by linarith)
      have hutop_eq_us : u_top = u_s := by
        have hmem : u_top ∈ zhTetFinset t'_s \ f' := Finset.mem_sdiff.mpr ⟨hutop_in, hutop_not_f⟩
        rw [hus_eq, Finset.mem_singleton] at hmem
        exact hmem
      subst hutop_eq_us
      obtain ⟨q_s, hqs_c, hEq_s, hMax_imp, hLt12, hGt12, hLt34⟩ :=
        hTopRev (q_vert s) (hqv_cube s hs_dom) hι_zs.symm
      have hqv_max : max (|(q_vert s) 0|) (|(q_vert s) 1|) < 1 := by
        rw [hqv_0, hqv_1]; exact hqb_max
      exact ⟨t'_s, ht'_s, u_top, hf'_sub_ts, hus_eq, q_s, hqs_c, hEq_s, hMax_imp hqv_max,
        hLt12, hGt12, hLt34⟩

    let s_in : ℝ := if z₀ = -(1 / 2 : ℝ) then δ₀ else -δ₀
    let s_out : ℝ := if z₀ = -(1 / 2 : ℝ) then -δ₀ else δ₀
    have hsin_ne0 : s_in ≠ 0 := by dsimp [s_in]; split_ifs <;> linarith
    have hsout_ne0 : s_out ≠ 0 := by dsimp [s_out]; split_ifs <;> linarith
    have hsin_abs : |s_in| = δ₀ := by
      dsimp [s_in]; split_ifs
      · exact abs_of_pos hδ₀_pos
      · rw [abs_neg]; exact abs_of_pos hδ₀_pos
    have hsout_abs : |s_out| = δ₀ := by
      dsimp [s_out]; split_ifs
      · rw [abs_neg]; exact abs_of_pos hδ₀_pos
      · exact abs_of_pos hδ₀_pos
    have hqv_in_z : |(q_vert s_in) 2| < 1 / 2 := by
      rw [hqv_2]; dsimp [s_in]
      rcases hz₀ with rfl | rfl
      · rw [if_pos rfl]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · rw [if_neg (by norm_num)]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hqv_out_z : 1 / 2 < |(q_vert s_out) 2| ∧ |(q_vert s_out) 2| < 3 / 4 := by
      rw [hqv_2]; dsimp [s_out]
      rcases hz₀ with rfl | rfl
      · rw [if_pos rfl]
        exact ⟨lt_abs.mpr (Or.inr (by linarith)), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · rw [if_neg (by norm_num)]
        exact ⟨lt_abs.mpr (Or.inl (by linarith)), abs_lt.mpr ⟨by linarith, by linarith⟩⟩

    obtain ⟨t'_in, ht'_in, u_in, hsub_in, hus_in_eq, q_in, hqin_c, hEq_in, hmax_in, hlt12_in, _, _⟩ :=
      hStepCap s_in hsin_ne0 hsin_abs
    obtain ⟨t'_out, ht'_out, u_out, hsub_out, hus_out_eq, q_out, hqout_c, hEq_out, hmax_out, _, hgt12_out, hlt34_out⟩ :=
      hStepCap s_out hsout_ne0 hsout_abs
    have hqin_z := hlt12_in hqv_in_z
    have hqout_gt := hgt12_out hqv_out_z.1
    have hqout_lt := hlt34_out hqv_out_z.2

    have huin_notX : u_in ∉ X₀' := by
      intro hIn
      rcases (Finset.mem_filter.mp hIn).2 with ⟨hS, _⟩ | ⟨q', ⟨hq'_c, hq'_eq⟩, hEq'⟩
      · have := (hESurf_iff q_in hqin_c).mp (hEq_in.symm ▸ hS)
        linarith
      · have hqq' := hInj_E hq'_c hqin_c (hEq'.trans hEq_in.symm)
        rw [hqq'] at hq'_eq
        rcases hq'_eq with h1 | h2 <;> [rw [h1] at hqin_z; rw [h2] at hqin_z] <;> norm_num at hqin_z
    have huout_notX : u_out ∉ X₀' := by
      intro hIn
      rcases (Finset.mem_filter.mp hIn).2 with ⟨hS, _⟩ | ⟨q', ⟨hq'_c, hq'_eq⟩, hEq'⟩
      · have := (hESurf_iff q_out hqout_c).mp (hEq_out.symm ▸ hS)
        linarith
      · have hqq' := hInj_E hq'_c hqout_c (hEq'.trans hEq_out.symm)
        rw [hqq'] at hq'_eq
        rcases hq'_eq with h1 | h2 <;> [rw [h1] at hqout_gt; rw [h2] at hqout_gt] <;> norm_num at hqout_gt
    have hwout_notFlip : ι_ref (Pi.single u_out 1) ∉ N_flip := by
      rintro ⟨q', ⟨hq'_c, hq'_lt⟩, hEq'⟩
      have hqq' := hInj_E hq'_c hqout_c (hEq'.trans hEq_out.symm)
      rw [hqq'] at hq'_lt
      linarith
    have hσ_in : σ_side' u_in = -ε_star := by
      dsimp [σ_side']; unfold fc1saSigmaPrime
      rw [if_neg huin_notX, if_pos ⟨q_in, ⟨hqin_c, hqin_z⟩, hEq_in⟩]
    have hσ_out : σ_side' u_out = ε_star := by
      dsimp [σ_side']; unfold fc1saSigmaPrime
      rw [if_neg huout_notX, if_neg hwout_notFlip,
        if_pos ⟨q_out, ⟨hqout_c, hmax_out, hqout_gt, hqout_lt⟩, hEq_out⟩]
    rcases hε_star with rfl | rfl
    · refine ⟨⟨t'_out, ht'_out, hsub_out, fun u hu => ?_⟩,
              ⟨t'_in, ht'_in, hsub_in, fun u hu => ?_⟩⟩
      · rw [hus_out_eq, Finset.mem_singleton] at hu; rw [hu]; exact hσ_out
      · rw [hus_in_eq, Finset.mem_singleton] at hu; rw [hu]; simpa using hσ_in
    · refine ⟨⟨t'_in, ht'_in, hsub_in, fun u hu => ?_⟩,
              ⟨t'_out, ht'_out, hsub_out, fun u hu => ?_⟩⟩
      · rw [hus_in_eq, Finset.mem_singleton] at hu; rw [hu]; simpa using hσ_in
      · rw [hus_out_eq, Finset.mem_singleton] at hu; rw [hu]; exact hσ_out

  have hO9 : ∀ f' ∈ fc1SurfTris K' X₀',
      (∃ t_neg ∈ K'.tets, f' ⊆ zhTetFinset t_neg ∧
        ∀ u ∈ zhTetFinset t_neg \ f', σ_side' u = -1) ∧
      (∃ t_pos ∈ K'.tets, f' ⊆ zhTetFinset t_pos ∧
        ∀ u ∈ zhTetFinset t_pos \ f', σ_side' u = 1) := by
    intro f' hf'
    obtain ⟨hcard3, ⟨t'_0, ht'_0, hf'_sub0⟩, hTri⟩ := (hSurf_X0Prime_iff f').mp hf'
    obtain ⟨v₀, v₁, v₂, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hcard3
    rcases hTri with hRem | hNeg | hPos
    · exact hTwoSidedRem v₀ v₁ v₂ t'_0 h01 h02 h12 ht'_0 hf'_sub0 hRem
    · exact hTwoSidedCap v₀ v₁ v₂ t'_0 (-(1 / 2 : ℝ)) h01 h02 h12 ht'_0 hf'_sub0 (Or.inl rfl) hNeg
    · exact hTwoSidedCap v₀ v₁ v₂ t'_0 (1 / 2 : ℝ) h01 h02 h12 ht'_0 hf'_sub0 (Or.inr rfl) hPos

  exact ⟨hO6, hO7, hO8, hO9, hO18⟩


theorem fc1sa_one_sided_surgery_surface_and_signs : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      ∃ δ_surg : ℝ,
        0 < δ_surg ∧
        ∀ (M_grid : ℕ)
          (ℒ : List (Fin K₁.n → ℝ))
          (K' : ZHCombMan3)
          (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (f_minus_K' : Finset (Fin K'.n))
          (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
          FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
            (fc1saHandleFuncs E_safe cells_E t_of_cell)
            M_grid ℒ K' ι_K' f_minus_K' ι_ref →
          FC1SASurgeryCoreSpec W₁₁ t₀ K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_K' ι_ref :=
by
  intro hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell _hMan _hBdry _ht0 hState₁ _hIso₁ hSafe
  obtain ⟨δ_surg, hδ_surg, hScale⟩ :=
    fc1sa_cell_inv_and_surg_scale W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star
      α₁ η_col δ_sep E_safe cells_E t_of_cell hState₁ hSafe
  refine ⟨δ_surg, hδ_surg, fun M_grid ℒ K' ι_K' f_minus_K' ι_ref hArrRef => ?_⟩
  have hSurf : FC1SA1SurfacesAndTrichotomySpec W₁₁ t₀ K₁ X₀₁ E_safe K' ι_K' ι_ref :=
    fc1sa_closed_face_containment_and_surfaces fc1sa_flat_star_link_cycle hArr
      W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
      E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
      hState₁ hSafe hScale hArrRef
  obtain ⟨hO6, hO7, hO8, hO9, hO18⟩ :=
    fc1sa_signs_and_three_barriers W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star
      α₁ η_col δ_sep E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
      hState₁ hSafe hScale hArrRef hSurf
  obtain ⟨hO1, hO2, hO3, hO4, hO5, hO10, hO11, hO12, hO13, hO14, hO15, hO16, hO17⟩ := hSurf
  exact ⟨hO1, hO2, hO3, hO4, hO5, hO6, hO7, hO8, hO9,
    hO10, hO11, hO12, hO13, hO14, hO15, hO16, hO17, hO18⟩


theorem fc1sa_zmod2_cocycle_and_walk_rerouting : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SASurgeryCoreSpec W₁₁ t₀ K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_K' ι_ref →
      ∃ W_loop' : List (Fin K'.n),
        3 ≤ W_loop'.length ∧
        (∀ k : Fin W_loop'.length,
          let u := W_loop'[k.val]'k.isLt
          let v := W_loop'[(k.val + 1) % W_loop'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          (∃ t' ∈ K'.tets, ({u, v} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
          ¬ (u ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref ∧
             v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)) ∧
        fc1WalkCrossMod2 (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)
          (fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref) W_loop' = 1 :=
by
  classical
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell
    δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref hState₁ hSafe hArrRef hCore
  obtain ⟨hFC1_K1, _, _, _, _, _, _, _, _, _, hSurfVerts1, _, _, _, hSigZero1, hSigUnit1,
      hNoMix1, _, hLenW1, hStepsW1, hCrossW1⟩ := hState₁
  have hVertK1 : ∀ v : Fin K₁.n, ∃ t ∈ K₁.tets, v ∈ zhTetFinset t := hFC1_K1.2.2.2.1
  obtain ⟨_, hEps, _, _, hEta, _, _, hInjE, _, _, _, _, hRimE, _, _, hSafeCollarSign, _⟩ := hSafe
  obtain ⟨hShellK', _, _, _, _, hInjRef, _, _, _, _, _, _, _, hChain⟩ := hArrRef
  have hCard4K' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := hShellK'.1.2.2.1
  have hVertK' : ∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t' := hShellK'.1.2.2.2.1
  obtain ⟨hSurfPrime, _, _, hNoChordsPrime, _, hSigZeroPrime, hSigUnitPrime, _, hTetSidesPrime,
      _, _, _, _, _, _, _, _, hBarriers⟩ := hCore
  have hSurfTriCard' : ∀ f' ∈ fc1SurfTris K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref), f'.card = 3 :=
    hSurfPrime.2.2.1
  have hTetPosPrime : ∀ f' ∈ fc1SurfTris K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref),
      ∃ t_pos ∈ K'.tets, f' ⊆ zhTetFinset t_pos ∧
        ∀ u ∈ zhTetFinset t_pos \ f',
          fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref u = 1 :=
    fun f' hf' => (hTetSidesPrime f' hf').2

  
  have hTelescope : ∀ {n : ℕ} (W : List (Fin n)) (β : Fin n → ZMod 2),
      (∑ k : Fin W.length,
        (β (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
         β (W[k.val]'k.isLt))) = 0 := by
    intro n W β
    let L := W.length
    rcases Nat.eq_zero_or_pos L with hL0 | hL
    · have hEmpty : IsEmpty (Fin W.length) := by rw [show W.length = 0 from hL0]; infer_instance
      exact Finset.sum_of_isEmpty _
    · rw [Finset.sum_sub_distrib, sub_eq_zero]
      refine Finset.sum_bij (fun k _ => ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro k₁ _ k₂ _ hEq
        have hVal : (k₁.val + 1) % L = (k₂.val + 1) % L := congrArg Fin.val hEq
        have hk₁ : k₁.val < L := k₁.isLt
        have hk₂ : k₂.val < L := k₂.isLt
        ext
        by_cases h1 : k₁.val + 1 = L
        · rw [h1, Nat.mod_self] at hVal
          by_cases h2 : k₂.val + 1 = L
          · omega
          · have h2lt : k₂.val + 1 < L := by omega
            rw [Nat.mod_eq_of_lt h2lt] at hVal
            omega
        · have h1lt : k₁.val + 1 < L := by omega
          rw [Nat.mod_eq_of_lt h1lt] at hVal
          by_cases h2 : k₂.val + 1 = L
          · rw [h2, Nat.mod_self] at hVal
            omega
          · have h2lt : k₂.val + 1 < L := by omega
            rw [Nat.mod_eq_of_lt h2lt] at hVal
            omega
      · intro b _
        refine ⟨⟨(b.val + L - 1) % L, Nat.mod_lt _ hL⟩, Finset.mem_univ _, ?_⟩
        ext
        dsimp
        have hb : b.val < L := b.isLt
        calc ((b.val + L - 1) % L + 1) % L
            = (b.val + L - 1 + 1) % L := Nat.mod_add_mod _ _ _
          _ = (b.val + L) % L := by congr 1; omega
          _ = b.val % L := Nat.add_mod_right _ _
          _ = b.val := Nat.mod_eq_of_lt hb

  have hCrossEqCyc : ∀ {n : ℕ} (X₀ : Finset (Fin n)) (σ_side : Fin n → ℤ) (W : List (Fin n)),
      (∀ x ∈ X₀, σ_side x = 0) →
      (∀ k : Fin W.length,
        let u := W[k.val]'k.isLt
        let v := W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (u ∈ X₀ → σ_side v = -1 ∨ σ_side v = 1) ∧
        (v ∈ X₀ → σ_side u = -1 ∨ σ_side u = 1)) →
      fc1WalkCrossMod2 X₀ σ_side W = fc1sawCycSum X₀ σ_side W := by
    intro n X₀ σ_side W hZero hStep
    let L := W.length
    have hFilterLen : ∀ {α : Type} (l : List α) (p : α → Bool),
        ((l.filter p).length : ZMod 2) =
          (l.map (fun x => if p x then (1 : ZMod 2) else 0)).sum := by
      intro α l p
      induction l with
      | nil => simp
      | cons hd tl ih =>
        cases hp : p hd <;> simp [List.filter, hp, ih, Nat.cast_add, add_comm]
    unfold fc1WalkCrossMod2 fc1sawCycSum
    dsimp only
    rw [hFilterLen, ← Fin.sum_univ_def]
    rcases Nat.eq_zero_or_pos L with hL0 | hL
    · have hEmpty : IsEmpty (Fin W.length) := by rw [show W.length = 0 from hL0]; infer_instance
      simp
    · have hSplit : ∀ u v : Fin n,
          fc1sWalkCocycle X₀ σ_side u v =
            (if u ∈ X₀ ∧ σ_side v = 1 then (1 : ZMod 2) else 0) +
            (if σ_side u = 1 ∧ v ∈ X₀ then (1 : ZMod 2) else 0) := by
        intro u v
        unfold fc1sWalkCocycle
        by_cases hA : u ∈ X₀ ∧ σ_side v = 1
        · have hNotB : ¬ (σ_side u = 1 ∧ v ∈ X₀) := by
            rintro ⟨hu1, _⟩
            have hu0 := hZero u hA.1
            omega
          simp [hA, hNotB]
        · by_cases hB : σ_side u = 1 ∧ v ∈ X₀ <;> simp [hA, hB]
      simp_rw [hSplit]
      rw [Finset.sum_add_distrib]
      have hShift :
          (∑ j : Fin W.length,
            if σ_side (W[j.val]'j.isLt) = 1 ∧
               W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) ∈ X₀
            then (1 : ZMod 2) else 0) =
          (∑ k : Fin W.length,
            if σ_side (W[(k.val + L - 1) % L]'(Nat.mod_lt _ hL)) = 1 ∧
               W[k.val]'k.isLt ∈ X₀
            then (1 : ZMod 2) else 0) := by
        symm
        refine Finset.sum_bij (fun k _ => ⟨(k.val + L - 1) % L, Nat.mod_lt _ hL⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro k₁ _ k₂ _ hEq
          have hVal : (k₁.val + L - 1) % L = (k₂.val + L - 1) % L := congrArg Fin.val hEq
          have hk₁ : k₁.val < L := k₁.isLt
          have hk₂ : k₂.val < L := k₂.isLt
          have h1 : ((k₁.val + L - 1) % L + 1) % L = k₁.val := by
            calc ((k₁.val + L - 1) % L + 1) % L
                = (k₁.val + L - 1 + 1) % L := Nat.mod_add_mod _ _ _
              _ = (k₁.val + L) % L := by congr 1; omega
              _ = k₁.val % L := Nat.add_mod_right _ _
              _ = k₁.val := Nat.mod_eq_of_lt hk₁
          have h2 : ((k₂.val + L - 1) % L + 1) % L = k₂.val := by
            calc ((k₂.val + L - 1) % L + 1) % L
                = (k₂.val + L - 1 + 1) % L := Nat.mod_add_mod _ _ _
              _ = (k₂.val + L) % L := by congr 1; omega
              _ = k₂.val % L := Nat.add_mod_right _ _
              _ = k₂.val := Nat.mod_eq_of_lt hk₂
          ext
          rw [← h1, hVal, h2]
        · intro j _
          refine ⟨⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩, Finset.mem_univ _, ?_⟩
          ext
          dsimp
          have hj : j.val < L := j.isLt
          by_cases hj1 : j.val + 1 = L
          · rw [hj1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
            omega
          · have hjlt : j.val + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hjlt]
            calc (j.val + 1 + L - 1) % L
                = (j.val + L) % L := by congr 1; omega
              _ = j.val % L := Nat.add_mod_right _ _
              _ = j.val := Nat.mod_eq_of_lt hj
        · intro k _
          dsimp
          have hk : k.val < L := k.isLt
          have hMod : ((k.val + L - 1) % L + 1) % L = k.val := by
            calc ((k.val + L - 1) % L + 1) % L
                = (k.val + L - 1 + 1) % L := Nat.mod_add_mod _ _ _
              _ = (k.val + L) % L := by congr 1; omega
              _ = k.val % L := Nat.add_mod_right _ _
              _ = k.val := Nat.mod_eq_of_lt hk
          simp only [show W.length = L from rfl, hMod]
      rw [hShift, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hk : k.val < L := k.isLt
      let jPrev : Fin W.length := ⟨(k.val + L - 1) % L, Nat.mod_lt _ hL⟩
      have hjNext : (jPrev.val + 1) % W.length = k.val := by
        dsimp [jPrev]
        calc ((k.val + L - 1) % L + 1) % L
            = (k.val + L - 1 + 1) % L := Nat.mod_add_mod _ _ _
          _ = (k.val + L) % L := by congr 1; omega
          _ = k.val % L := Nat.add_mod_right _ _
          _ = k.val := Nat.mod_eq_of_lt hk
      by_cases hCur : W[k.val]'k.isLt ∈ X₀
      · have hNextSgn : σ_side (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = -1 ∨
            σ_side (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = 1 :=
          (hStep k).1 hCur
        have hCurJ : W[(jPrev.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jPrev.isLt)) ∈ X₀ := by
          simpa [hjNext] using hCur
        have hPrevSgn : σ_side (W[(k.val + L - 1) % L]'(Nat.mod_lt _ hL)) = -1 ∨
            σ_side (W[(k.val + L - 1) % L]'(Nat.mod_lt _ hL)) = 1 :=
          (hStep jPrev).2 hCurJ
        simp only [show W.length = L from rfl] at hNextSgn ⊢
        rcases hPrevSgn with hp | hp <;> rcases hNextSgn with hn | hn
        · simp [hCur, hp, hn]
        · simp [hCur, hp, hn]
        · simp [hCur, hp, hn]
        · simp [hCur, hp, hn]
          exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
      · simp [hCur]

  
  have hStepIdx : ∀ {α : Type} (R : α → α → Prop) (L : List α),
      fc1sawOpenStep R L ↔
        ∀ (m : ℕ) (hm : m + 1 < L.length), R (L[m]'(Nat.lt_of_succ_lt hm)) (L[m + 1]'hm) := by
    intro α R L
    induction L with
    | nil => simp [fc1sawOpenStep]
    | cons a tl ih =>
      cases tl with
      | nil => simp [fc1sawOpenStep]
      | cons b rest =>
        simp only [fc1sawOpenStep, ih]
        constructor
        · rintro ⟨hab, hrest⟩ m hm
          cases m with
          | zero => exact hab
          | succ m' => exact hrest m' (by simpa using hm)
        · intro hall
          exact ⟨hall 0 (by simp), fun m' hm' => hall (m' + 1) (by simpa using hm')⟩

  have hSumIdx : ∀ {n : ℕ} (X₀ : Finset (Fin n)) (σ : Fin n → ℤ) (L : List (Fin n)),
      fc1sawOpenSum X₀ σ L =
        ∑ m : Fin (L.length - 1),
          fc1sWalkCocycle X₀ σ
            (L[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)))
            (L[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)) := by
    intro n X₀ σ L
    induction L with
    | nil => simp [fc1sawOpenSum]
    | cons a tl ih =>
      cases tl with
      | nil => simp [fc1sawOpenSum]
      | cons b rest =>
        simp only [fc1sawOpenSum, ih]
        have hlen : (a :: b :: rest).length - 1 = ((b :: rest).length - 1) + 1 := by simp
        let f : Fin ((a :: b :: rest).length - 1) → ZMod 2 := fun m =>
          fc1sWalkCocycle X₀ σ
            ((a :: b :: rest)[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)))
            ((a :: b :: rest)[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt))
        change fc1sWalkCocycle X₀ σ a b + _ = ∑ m : Fin ((a :: b :: rest).length - 1), f m
        have hCast : ∑ m : Fin ((a :: b :: rest).length - 1), f m =
            ∑ m : Fin (((b :: rest).length - 1) + 1), f (m.cast hlen.symm) :=
          Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ (fun _ => rfl)
        rw [hCast, Fin.sum_univ_succ]
        congr 1

  have hBridge : ∀ {n : ℕ} (R : Fin n → Fin n → Prop) (X₀ : Finset (Fin n)) (σ : Fin n → ℤ)
      (W : List (Fin n)) (hW : 0 < W.length),
      (fc1sawOpenStep R (W ++ [W[0]'hW]) ↔
        ∀ k : Fin W.length,
          R (W[k.val]'k.isLt)
            (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
      fc1sawOpenSum X₀ σ (W ++ [W[0]'hW]) = fc1sawCycSum X₀ σ W := by
    intro n R X₀ σ W hW
    have h1lt : ∀ k : Fin W.length, k.val < (W ++ [W[0]'hW]).length := fun k => by
      rw [List.length_append, List.length_singleton]; omega
    have h2lt : ∀ k : Fin W.length, k.val + 1 < (W ++ [W[0]'hW]).length := fun k => by
      rw [List.length_append, List.length_singleton]; omega
    have hPairEq : ∀ k : Fin W.length,
        (W ++ [W[0]'hW])[k.val]'(h1lt k) = W[k.val]'k.isLt ∧
        (W ++ [W[0]'hW])[k.val + 1]'(h2lt k) = W[(k.val + 1) % W.length]'(Nat.mod_lt _ hW) := by
      intro k
      refine ⟨List.getElem_append_left k.isLt, ?_⟩
      by_cases hlt : k.val + 1 < W.length
      · rw [List.getElem_append_left hlt]
        congr 1
        exact (Nat.mod_eq_of_lt hlt).symm
      · have heq : k.val + 1 = W.length := by omega
        have hge : W.length ≤ k.val + 1 := by omega
        rw [List.getElem_append_right hge]
        simp [heq]
    constructor
    · rw [hStepIdx]
      constructor
      · intro hOpen k
        have hAt := hOpen k.val (h2lt k)
        obtain ⟨h1, h2⟩ := hPairEq k
        rwa [← h1, ← h2]
      · intro hCyc m hm
        have hmW : m < W.length := by
          rw [List.length_append, List.length_singleton] at hm; omega
        let k : Fin W.length := ⟨m, hmW⟩
        obtain ⟨h1, h2⟩ := hPairEq k
        have h1' : (W ++ [W[0]'hW])[m]'(Nat.lt_of_succ_lt hm) = W[k.val]'k.isLt := h1
        have h2' : (W ++ [W[0]'hW])[m + 1]'hm = W[(k.val + 1) % W.length]'(Nat.mod_lt _ hW) := h2
        rw [h1', h2']
        exact hCyc k
    · rw [hSumIdx]
      unfold fc1sawCycSum
      have hLenP : (W ++ [W[0]'hW]).length - 1 = W.length := by simp
      refine Fintype.sum_equiv (Fin.castOrderIso hLenP).toEquiv _ _ (fun m => ?_)
      let k : Fin W.length := m.cast hLenP
      obtain ⟨h1, h2⟩ := hPairEq k
      have h1' : (W ++ [W[0]'hW])[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) =
          W[k.val]'k.isLt := h1
      have h2' : (W ++ [W[0]'hW])[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) =
          W[(k.val + 1) % W.length]'(Nat.mod_lt _ hW) := h2
      rw [h1', h2']
      rfl

  have hAppendDrop : ∀ {n : ℕ} (R : Fin n → Fin n → Prop) (X₀ : Finset (Fin n)) (σ : Fin n → ℤ)
      (L₁ L₂ : List (Fin n)),
      2 ≤ L₁.length → 2 ≤ L₂.length →
      L₁.getLast? = L₂.head? →
      2 ≤ (L₁.dropLast ++ L₂).length ∧
      (L₁.dropLast ++ L₂).head? = L₁.head? ∧
      (L₁.dropLast ++ L₂).getLast? = L₂.getLast? ∧
      (fc1sawOpenStep R L₁ → fc1sawOpenStep R L₂ → fc1sawOpenStep R (L₁.dropLast ++ L₂)) ∧
      fc1sawOpenSum X₀ σ (L₁.dropLast ++ L₂) = fc1sawOpenSum X₀ σ L₁ + fc1sawOpenSum X₀ σ L₂ := by
    intro n R X₀ σ L₁
    induction L₁ with
    | nil => intro _ h1; simp at h1
    | cons a tl ih =>
      cases tl with
      | nil => intro _ h1; simp at h1
      | cons b rest =>
        intro L₂ _ h2 hMatch
        cases rest with
        | nil =>
          have hL2ne : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
          rcases List.exists_cons_of_ne_nil hL2ne with ⟨y, ys, rfl⟩
          simp only [List.getLast?_singleton, List.getLast?_cons_cons, List.head?_cons,
            Option.some.injEq] at hMatch
          subst y
          cases ys with
          | nil => simp at h2
          | cons z zs =>
            refine ⟨by simp, rfl, rfl, fun hS1 hS2 => ⟨hS1.1, hS2⟩, ?_⟩
            simp [fc1sawOpenSum]
        | cons c rest' =>
          have hSub1 : 2 ≤ (b :: c :: rest').length := by simp
          have hMatch' : (b :: c :: rest').getLast? = L₂.head? := by
            simpa using hMatch
          obtain ⟨hM_len, hM_head, hM_last, hM_step, hM_sum⟩ := ih L₂ hSub1 h2 hMatch'
          have hM'ne : (b :: c :: rest').dropLast ++ L₂ ≠ [] :=
            List.ne_nil_of_length_pos (by omega)
          have hSubDrop : (a :: b :: c :: rest').dropLast ++ L₂ =
              a :: ((b :: c :: rest').dropLast ++ L₂) := rfl
          obtain ⟨m0, mrest, hM'eq⟩ := List.exists_cons_of_ne_nil hM'ne
          have hm0 : m0 = b := by
            rw [hM'eq] at hM_head
            exact Option.some.inj hM_head
          subst m0
          refine ⟨by rw [hSubDrop, List.length_cons]; omega, rfl, ?_, ?_, ?_⟩
          · rw [hSubDrop, hM'eq, List.getLast?_cons_cons, ← hM'eq]
            exact hM_last
          · intro hS1 hS2
            have hStepM' : fc1sawOpenStep R ((b :: c :: rest').dropLast ++ L₂) :=
              hM_step hS1.2 hS2
            rw [hSubDrop, hM'eq]
            rw [hM'eq] at hStepM'
            exact ⟨hS1.1, hStepM'⟩
          · rw [hSubDrop, hM'eq]
            simp only [fc1sawOpenSum]
            rw [← hM'eq, hM_sum]
            simp [fc1sawOpenSum, add_assoc]

  
  have hSingleVal : ∀ {m : ℕ} (x i : Fin m),
      (Pi.single x (1 : ℝ) : Fin m → ℝ) i = if i = x then 1 else 0 := by
    intro m x i
    by_cases h : i = x
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; simp [h]
  have hPiSingleSum : ∀ {m : ℕ} (x : Fin m), ∑ i : Fin m, (Pi.single x (1 : ℝ) : Fin m → ℝ) i = 1 := by
    intro m x
    simp_rw [hSingleVal x]
    simp
  have hPiSingleCarrier : ∀ {m : ℕ} (s : Finset (Fin m)) (x : Fin m),
      x ∈ s → (Pi.single x (1 : ℝ) : Fin m → ℝ) ∈ zhSimplexCarrier m s := by
    intro m s x hx
    refine ⟨fun i => ?_, hPiSingleSum x, fun i hi => ?_⟩
    · rw [hSingleVal]; split_ifs <;> norm_num
    · rw [hSingleVal]; exact if_neg (fun (h : i = x) => hi (h ▸ hx))
  have hVertInCarr' : ∀ v' : Fin K'.n, (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier := by
    intro v'
    obtain ⟨t', ht', hv'⟩ := hVertK' v'
    exact ⟨t', ht', hPiSingleCarrier (zhTetFinset t') v' hv'⟩
  have hSingleInj : ∀ {m : ℕ} (a b : Fin m),
      (Pi.single a (1 : ℝ) : Fin m → ℝ) = Pi.single b (1 : ℝ) → a = b := by
    intro m a b hEq
    have hVal : (Pi.single a (1 : ℝ) : Fin m → ℝ) a = (Pi.single b (1 : ℝ) : Fin m → ℝ) a :=
      congrFun hEq a
    rw [hSingleVal, hSingleVal, if_pos rfl] at hVal
    by_cases hab : a = b
    · exact hab
    · rw [if_neg hab] at hVal; norm_num at hVal
  have hInjVert' : ∀ u' v' : Fin K'.n,
      ι_ref (Pi.single u' 1) = ι_ref (Pi.single v' 1) → u' = v' := by
    intro u' v' hEq
    exact hSingleInj u' v' (hInjRef (hVertInCarr' u') (hVertInCarr' v') hEq)
  have hSelfEdge1 : ∀ u_old : Fin K₁.n,
      ∃ t ∈ K₁.tets, ({u_old, u_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t := by
    intro u_old
    obtain ⟨t, ht, hu⟩ := hVertK1 u_old
    refine ⟨t, ht, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hz
    exact hz ▸ hu
  let liftV : Fin K₁.n → Fin K'.n := fun u_old =>
    let ch := Classical.choose (hChain u_old u_old (hSelfEdge1 u_old))
    have hSpec := Classical.choose_spec (hChain u_old u_old (hSelfEdge1 u_old))
    ch[0]'(Nat.zero_lt_of_lt hSpec.1)
  have hLiftV_img : ∀ u_old : Fin K₁.n,
      ι_ref (Pi.single (liftV u_old) 1) = Pi.single u_old 1 := by
    intro u_old
    have hSpec := Classical.choose_spec (hChain u_old u_old (hSelfEdge1 u_old))
    exact hSpec.2.2.1 (Nat.zero_lt_of_lt hSpec.1)
  have hLiftV_uniq : ∀ (v' : Fin K'.n) (u_old : Fin K₁.n),
      ι_ref (Pi.single v' 1) = Pi.single u_old 1 → v' = liftV u_old := by
    intro v' u_old hEq
    exact hInjVert' v' (liftV u_old) (hEq.trans (hLiftV_img u_old).symm)
  have hMuSingle : ∀ u_old : Fin K₁.n,
      fc1sMu K₁ X₀₁ (Pi.single u_old 1) = if u_old ∈ X₀₁ then 1 else 0 := by
    intro u_old
    unfold fc1sMu
    simp_rw [hSingleVal u_old]
    simp
  have hMuComb : ∀ (a b : Fin K₁.n) (θ : ℝ),
      fc1sMu K₁ X₀₁ ((1 - θ) • Pi.single a (1 : ℝ) + θ • Pi.single b (1 : ℝ)) =
        (1 - θ) * (if a ∈ X₀₁ then 1 else 0) + θ * (if b ∈ X₀₁ then 1 else 0) := by
    intro a b θ
    unfold fc1sMu
    have hEqSum :
        (∑ x ∈ X₀₁, ((1 - θ) • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
          θ • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ)) x) =
        (1 - θ) * (∑ x ∈ X₀₁, (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) x) +
        θ * (∑ x ∈ X₀₁, (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) x) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hEqSum]
    change (1 - θ) * fc1sMu K₁ X₀₁ (Pi.single a 1) + θ * fc1sMu K₁ X₀₁ (Pi.single b 1) = _
    rw [hMuSingle a, hMuSingle b]
  have hSallMu : ∀ w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁), fc1sMu K₁ X₀₁ w = 1 := by
    rintro w ⟨f, hf_mem, hw_f⟩
    have hf_sub : f ⊆ X₀₁ := by
      unfold fc1SurfTris at hf_mem
      have hf_p := (List.mem_filter.mp hf_mem).1
      rw [Finset.mem_toList, Finset.mem_powersetCard] at hf_p
      exact hf_p.1
    unfold fc1sMu
    have hEqSum : ∑ x ∈ X₀₁, w x = ∑ x : Fin K₁.n, w x := by
      refine Finset.sum_subset (Finset.subset_univ X₀₁) (fun i _ hi => ?_)
      exact hw_f.2.2 i (fun hif => hi (hf_sub hif))
    rw [hEqSum, hw_f.2.1]
  have hSingleInSall : ∀ x : Fin K₁.n,
      x ∈ X₀₁ ↔ (Pi.single x (1 : ℝ) : Fin K₁.n → ℝ) ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := by
    intro x
    constructor
    · intro hx
      rw [← hSurfVerts1] at hx
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨f, hf, hxf⟩ := hx
      have hc := hPiSingleCarrier f x hxf
      exact ⟨f, hf, hc.1, hc.2.1, hc.2.2⟩
    · intro hxS
      have h1 := hSallMu _ hxS
      rw [hMuSingle x] at h1
      by_cases hx : x ∈ X₀₁
      · exact hx
      · simp [hx] at h1
  have hX0RefLift : ∀ u_old : Fin K₁.n,
      liftV u_old ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref ↔ u_old ∈ X₀₁ := by
    intro u_old
    unfold fc1saX0Ref
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hLiftV_img]
    exact (hSingleInSall u_old).symm
  have hInteriorSign : ∀ (c : Fin K'.n) (x y : Fin K₁.n)
      (t_edge : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (τ : ℝ),
      x ∈ X₀₁ → y ∉ X₀₁ → t_edge ∈ K₁.tets →
      ({x, y} : Finset (Fin K₁.n)) ⊆ zhTetFinset t_edge →
      0 < τ → 1 - η_col < 1 - τ →
      ι_ref (Pi.single c 1) = (1 - τ) • Pi.single x 1 + τ • Pi.single y 1 →
      c ∉ fc1saX0Ref K₁ X₀₁ K' ι_ref ∧
      fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref c = σ₁ y := by
    intro c x y t_edge τ hx hy htedge hxy_sub hτ_pos hτ_col hw_eq
    set w := ι_ref (Pi.single c 1)
    have hxy_ne : x ≠ y := fun h => hy (h ▸ hx)
    have h1mτ_pos : 0 < 1 - τ := by linarith [hEta.1, hEta.2]
    have hMu_w : fc1sMu K₁ X₀₁ w = 1 - τ := by
      rw [hw_eq, hMuComb x y τ, if_pos hx, if_neg hy]
      ring
    have hw_not_Sall : w ∉ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := by
      intro hwS
      have h1 := hSallMu w hwS
      linarith
    have hc_not_ref : c ∉ fc1saX0Ref K₁ X₀₁ K' ι_ref := by
      unfold fc1saX0Ref
      rw [Finset.mem_filter]
      exact fun h => hw_not_Sall h.2
    have hx_t : x ∈ zhTetFinset t_edge := hxy_sub (by simp)
    have hy_t : y ∈ zhTetFinset t_edge := hxy_sub (by simp)
    have hw_in_tedge : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t_edge) := by
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleVal]
        have hpx : (0 : ℝ) ≤ if i = x then 1 else 0 := by split_ifs <;> norm_num
        have hpy : (0 : ℝ) ≤ if i = y then 1 else 0 := by split_ifs <;> norm_num
        nlinarith
      · rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hPiSingleSum]
        ring
      · have hix : i ≠ x := fun h => hi (h ▸ hx_t)
        have hiy : i ≠ y := fun h => hi (h ▸ hy_t)
        rw [hw_eq]
        simp [Pi.add_apply, Pi.smul_apply, hix, hiy]
    have hwy_pos : w y = τ := by
      rw [hw_eq]
      simp [Pi.add_apply, Pi.smul_apply, hxy_ne.symm]
    have ht_nonempty : (zhTetFinset t_edge ∩ X₀₁).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx⟩⟩
    have h2eta : 1 - 2 * η_col < fc1sMu K₁ X₀₁ w := by linarith [hEta.1]
    refine ⟨hc_not_ref, ?_⟩
    unfold fc1saSigmaRef
    change (if w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) then 0
      else if w ∈ E_safe '' _ then ε_star else fc1saAmbSign K₁ X₀₁ σ₁ η_col w) = σ₁ y
    rw [if_neg hw_not_Sall]
    by_cases hw_in_E : w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| < 3 / 4}
    · rw [if_pos hw_in_E]
      rcases hw_in_E with ⟨q, ⟨hq_cube, hq_max, _⟩, hEq_q⟩
      have hMu_q : 1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ (E_safe q) := by
        rw [hEq_q]; exact le_of_lt h2eta
      have hEq_carrier : E_safe q ∈ zhSimplexCarrier K₁.n (zhTetFinset t_edge) := by
        rwa [hEq_q]
      exact (hSafeCollarSign q hq_cube hq_max hMu_q t_edge htedge ht_nonempty hEq_carrier
        y (Finset.mem_sdiff.mpr ⟨hy_t, hy⟩)).symm
    · rw [if_neg hw_in_E]
      unfold fc1saAmbSign
      rcases hSigUnit1 t_edge htedge ht_nonempty y hy_t hy with hy_neg | hy_pos
      · rw [hy_neg, if_pos]
        refine ⟨h2eta, t_edge, htedge, hw_in_tedge, fun u hu => ?_⟩
        obtain ⟨hu_t, hu_not⟩ := Finset.mem_sdiff.mp hu
        rcases hSigUnit1 t_edge htedge ht_nonempty u hu_t hu_not with hu_neg | hu_pos
        · exact hu_neg
        · exfalso
          exact hNoMix1 t_edge htedge ht_nonempty ⟨⟨y, hy_t, hy_neg⟩, ⟨u, hu_t, hu_pos⟩⟩
      · rw [hy_pos, if_neg]
        rintro ⟨_, t_any, ht_any, hw_any, hall_neg⟩
        have hy_any : y ∈ zhTetFinset t_any := by
          by_contra hy_not_any
          have h0 := hw_any.2.2 y hy_not_any
          linarith [hwy_pos]
        have hy_neg := hall_neg y (Finset.mem_sdiff.mpr ⟨hy_any, hy⟩)
        omega

  let seg : Fin K₁.n → Fin K₁.n → List (Fin K'.n) := fun a b =>
    if a = b then [liftV a, liftV a]
    else if hEx : ∃ t ∈ K₁.tets, ({a, b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t then
      Classical.choose (hChain a b hEx)
    else [liftV a, liftV b]

  have hSegSpec : ∀ a b : Fin K₁.n,
      ((∃ t ∈ K₁.tets, ({a, b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) ∧ ¬ (a ∈ X₀₁ ∧ b ∈ X₀₁)) →
      let ch := seg a b
      2 ≤ ch.length ∧
      ch.head? = some (liftV a) ∧
      ch.getLast? = some (liftV b) ∧
      fc1sawOpenStep (fun x y => ∃ t' ∈ K'.tets, ({x, y} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ch ∧
      fc1sawOpenSum (fc1saX0Ref K₁ X₀₁ K' ι_ref)
        (fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref) ch =
        fc1sWalkCocycle X₀₁ σ₁ a b := by
    intro a b hab
    obtain ⟨hEx_ab, hNoGraze_ab⟩ := hab
    by_cases heq : a = b
    · subst b
      have ha_not : a ∉ X₀₁ := fun ha => hNoGraze_ab ⟨ha, ha⟩
      have ha_ref_not : liftV a ∉ fc1saX0Ref K₁ X₀₁ K' ι_ref := mt (hX0RefLift a).mp ha_not
      dsimp [seg]
      simp only [↓reduceIte]
      obtain ⟨t', ht', hv'⟩ := hVertK' (liftV a)
      have hAdjSelf : ∃ t' ∈ K'.tets, ({liftV a, liftV a} : Finset (Fin K'.n)) ⊆ zhTetFinset t' :=
        ⟨t', ht', fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hz
          exact hz ▸ hv'⟩
      refine ⟨by simp, rfl, rfl, ⟨hAdjSelf, trivial⟩, ?_⟩
      simp [fc1sawOpenSum, fc1sWalkCocycle, ha_not, ha_ref_not]
    · dsimp [seg]
      simp only [heq, ↓reduceIte, hEx_ab, ↓reduceDIte]
      set ch := Classical.choose (hChain a b hEx_ab) with hch_def
      have hSpec := Classical.choose_spec (hChain a b hEx_ab)
      rw [← hch_def] at hSpec
      obtain ⟨hLen1, _hNodup, hCh0, hChLast, hChSteps⟩ := hSpec
      have h0lt : 0 < ch.length := hLen1
      have hLastLt : ch.length - 1 < ch.length := Nat.sub_lt h0lt Nat.zero_lt_one
      have hHeadEq : ch[0]'h0lt = liftV a := hLiftV_uniq _ a (hCh0 h0lt)
      have hLastEq : ch[ch.length - 1]'hLastLt = liftV b := hLiftV_uniq _ b (hChLast hLastLt)
      have hLen2 : 2 ≤ ch.length := by
        by_contra hlt2
        have hIdxEq : ch[0]'h0lt = ch[ch.length - 1]'hLastLt := by congr 1; omega
        rw [hHeadEq, hLastEq] at hIdxEq
        have hSingleEq : (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) = Pi.single b 1 := by
          rw [← hLiftV_img a, hIdxEq, hLiftV_img b]
        exact heq (hSingleInj a b hSingleEq)
      have hne_ch : ch ≠ [] := List.ne_nil_of_length_pos h0lt
      refine ⟨hLen2, ?_, ?_, (hStepIdx _ ch).mpr (fun m hm => (hChSteps m hm).1), ?_⟩
      · rw [List.head?_eq_some_head hne_ch, List.head_eq_getElem hne_ch, hHeadEq]
      · rw [List.getLast?_eq_some_getLast hne_ch, List.getLast_eq_getElem hne_ch, hLastEq]
      · rw [hSumIdx _ _ ch]
        obtain ⟨t_edge, ht_edge, hab_sub⟩ := hEx_ab
        by_cases ha_in : a ∈ X₀₁
        · have hb_not : b ∉ X₀₁ := fun hb => hNoGraze_ab ⟨ha_in, hb⟩
          have h0_lt_sub : 0 < ch.length - 1 := by omega
          let m0 : Fin (ch.length - 1) := ⟨0, h0_lt_sub⟩
          rw [Finset.sum_eq_single m0]
          · have hm0 : (0 : ℕ) + 1 < ch.length := by omega
            obtain ⟨⟨t', ht', hsub'⟩, θ₀, θ₁, _hθ0_nn, hθ01, _hθ1_le, hwa, hwb⟩ := hChSteps 0 hm0
            have hc0_eq : ch[0]'(Nat.lt_of_succ_lt hm0) = liftV a := hHeadEq
            have hc0_ref : ch[0]'(Nat.lt_of_succ_lt hm0) ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref := by
              rw [hc0_eq]; exact (hX0RefLift a).mpr ha_in
            have hθ0_zero : θ₀ = 0 := by
              have hEq0 : (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) =
                  (1 - θ₀) • Pi.single a 1 + θ₀ • Pi.single b 1 :=
                (hCh0 h0lt).symm.trans hwa
              have hVal := congrFun hEq0 b
              simp [Pi.add_apply, Pi.smul_apply, Ne.symm heq] at hVal
              exact hVal.symm
            have hθ1_pos : 0 < θ₁ := by linarith
            have hCol1 : 1 - η_col < 1 - θ₁ := by
              have hBar := (hBarriers t' ht' (ch[0]'(Nat.lt_of_succ_lt hm0)) (hsub' (by simp))
                (ch[1]'hm0) (hsub' (by simp))).1 hc0_ref
              rw [hwb, hMuComb a b θ₁, if_pos ha_in, if_neg hb_not] at hBar
              linarith
            obtain ⟨hc1_not_ref, hc1_sig⟩ :=
              hInteriorSign (ch[1]'hm0) a b t_edge θ₁ ha_in hb_not ht_edge hab_sub hθ1_pos hCol1 hwb
            have hc0_sig0 : fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref
                (ch[0]'(Nat.lt_of_succ_lt hm0)) = 0 := by
              unfold fc1saSigmaRef
              have hw0_S : ι_ref (Pi.single (ch[0]'(Nat.lt_of_succ_lt hm0)) 1) ∈
                  surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := by
                rw [hc0_eq, hLiftV_img]; exact (hSingleInSall a).mp ha_in
              exact if_pos hw0_S
            have ha_sig0 : σ₁ a = 0 := (hSigZero1 a).mpr ha_in
            dsimp [m0]
            unfold fc1sWalkCocycle
            simp [hc0_ref, hc1_not_ref, hc0_sig0, hc1_sig, ha_in, hb_not, ha_sig0]
          · intro m _ hm_ne
            have hm_pos : 0 < m.val := by
              have hne0 : m.val ≠ 0 := fun h => hm_ne (Fin.ext h)
              omega
            have hm1 : m.val + 1 < ch.length := Nat.add_lt_of_lt_sub m.isLt
            have hm_prev : (m.val - 1) + 1 < ch.length := by omega
            obtain ⟨_, θ₀p, θ₁p, hp0, hp01, _, _, hwb_p⟩ := hChSteps (m.val - 1) hm_prev
            obtain ⟨_, θ₀c, θ₁c, hc0, hc01, _, _, hwb_c⟩ := hChSteps m.val hm1
            have hcm_not : ch[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) ∉
                fc1saX0Ref K₁ X₀₁ K' ι_ref := by
              intro hmem
              unfold fc1saX0Ref at hmem
              have hMu1 := hSallMu _ (Finset.mem_filter.mp hmem).2
              have hEqVert : ch[(m.val - 1) + 1]'hm_prev =
                  ch[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) := by
                congr 1; omega
              rw [← hEqVert, hwb_p, hMuComb a b θ₁p, if_pos ha_in, if_neg hb_not] at hMu1
              linarith
            have hcm1_not : ch[m.val + 1]'hm1 ∉ fc1saX0Ref K₁ X₀₁ K' ι_ref := by
              intro hmem
              unfold fc1saX0Ref at hmem
              have hMu1 := hSallMu _ (Finset.mem_filter.mp hmem).2
              rw [hwb_c, hMuComb a b θ₁c, if_pos ha_in, if_neg hb_not] at hMu1
              linarith
            unfold fc1sWalkCocycle
            simp [hcm_not, hcm1_not]
          · intro hm0; exact absurd (Finset.mem_univ m0) hm0
        · by_cases hb_in : b ∈ X₀₁
          · have hm_last_lt : ch.length - 2 < ch.length - 1 := by omega
            let mL : Fin (ch.length - 1) := ⟨ch.length - 2, hm_last_lt⟩
            rw [Finset.sum_eq_single mL]
            · have hmL1 : (ch.length - 2) + 1 < ch.length := by omega
              obtain ⟨⟨t', ht', hsub'⟩, θ₀, θ₁, _hθ0_nn, hθ01, hθ1_le, hwa, _hwb⟩ :=
                hChSteps (ch.length - 2) hmL1
              have hcL_eq : ch[(ch.length - 2) + 1]'hmL1 = liftV b := by
                have hEqV : ch[(ch.length - 2) + 1]'hmL1 = ch[ch.length - 1]'hLastLt := by
                  congr 1; omega
                exact hEqV.trans hLastEq
              have hcL_ref : ch[(ch.length - 2) + 1]'hmL1 ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref := by
                rw [hcL_eq]; exact (hX0RefLift b).mpr hb_in
              have hColL : 1 - η_col < 1 - (1 - θ₀) := by
                have hBar := (hBarriers t' ht' (ch[(ch.length - 2) + 1]'hmL1) (hsub' (by simp))
                  (ch[ch.length - 2]'(Nat.lt_of_succ_lt hmL1)) (hsub' (by simp))).1 hcL_ref
                rw [hwa, hMuComb a b θ₀, if_neg ha_in, if_pos hb_in] at hBar
                linarith
              have hτ_pos : 0 < 1 - θ₀ := by linarith
              have hwa_swap :
                  ι_ref (Pi.single (ch[ch.length - 2]'(Nat.lt_of_succ_lt hmL1)) 1) =
                    (1 - (1 - θ₀)) • Pi.single b 1 + (1 - θ₀) • Pi.single a 1 := by
                rw [hwa]
                ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              have hba_sub : ({b, a} : Finset (Fin K₁.n)) ⊆ zhTetFinset t_edge := by
                rwa [Finset.pair_comm]
              obtain ⟨hcm_not_ref, hcm_sig⟩ :=
                hInteriorSign (ch[ch.length - 2]'(Nat.lt_of_succ_lt hmL1)) b a t_edge (1 - θ₀)
                  hb_in ha_in ht_edge hba_sub hτ_pos hColL hwa_swap
              have hcL_sig0 : fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref
                  (ch[(ch.length - 2) + 1]'hmL1) = 0 := by
                unfold fc1saSigmaRef
                have hwL_S : ι_ref (Pi.single (ch[(ch.length - 2) + 1]'hmL1) 1) ∈
                    surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := by
                  rw [hcL_eq, hLiftV_img]; exact (hSingleInSall b).mp hb_in
                exact if_pos hwL_S
              have hb_sig0 : σ₁ b = 0 := (hSigZero1 b).mpr hb_in
              dsimp [mL]
              unfold fc1sWalkCocycle
              simp [hcm_not_ref, hcL_ref, hcm_sig, hcL_sig0, ha_in, hb_in, hb_sig0]
            · intro m _ hm_ne
              have hm_lt : m.val < ch.length - 2 := by
                have := m.isLt
                have hne_val : m.val ≠ ch.length - 2 := fun h => hm_ne (Fin.ext h)
                omega
              have hm1 : m.val + 1 < ch.length := by omega
              have hm2 : (m.val + 1) + 1 < ch.length := by omega
              obtain ⟨_, θ₀c, θ₁c, _, hc01, hc1, hwa_c, _⟩ := hChSteps m.val hm1
              obtain ⟨_, θ₀n, θ₁n, _, hn01, hn1, hwa_n, _⟩ := hChSteps (m.val + 1) hm2
              have hcm_not : ch[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) ∉
                  fc1saX0Ref K₁ X₀₁ K' ι_ref := by
                intro hmem
                unfold fc1saX0Ref at hmem
                have hMu1 := hSallMu _ (Finset.mem_filter.mp hmem).2
                rw [hwa_c, hMuComb a b θ₀c, if_neg ha_in, if_pos hb_in] at hMu1
                linarith
              have hcm1_not : ch[m.val + 1]'hm1 ∉ fc1saX0Ref K₁ X₀₁ K' ι_ref := by
                intro hmem
                unfold fc1saX0Ref at hmem
                have hMu1 := hSallMu _ (Finset.mem_filter.mp hmem).2
                rw [hwa_n, hMuComb a b θ₀n, if_neg ha_in, if_pos hb_in] at hMu1
                linarith
              unfold fc1sWalkCocycle
              simp [hcm_not, hcm1_not]
            · intro hmL; exact absurd (Finset.mem_univ mL) hmL
          · rw [Finset.sum_eq_zero]
            · unfold fc1sWalkCocycle; simp [ha_in, hb_in]
            · intro m _
              have hm1 : m.val + 1 < ch.length := Nat.add_lt_of_lt_sub m.isLt
              obtain ⟨_, θ₀, θ₁, _, _, _, hwa, hwb⟩ := hChSteps m.val hm1
              have hcm_not : ch[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) ∉
                  fc1saX0Ref K₁ X₀₁ K' ι_ref := by
                intro hmem
                unfold fc1saX0Ref at hmem
                have hMu1 := hSallMu _ (Finset.mem_filter.mp hmem).2
                rw [hwa, hMuComb a b θ₀, if_neg ha_in, if_neg hb_in] at hMu1
                norm_num at hMu1
              have hcm1_not : ch[m.val + 1]'hm1 ∉ fc1saX0Ref K₁ X₀₁ K' ι_ref := by
                intro hmem
                unfold fc1saX0Ref at hmem
                have hMu1 := hSallMu _ (Finset.mem_filter.mp hmem).2
                rw [hwb, hMuComb a b θ₁, if_neg ha_in, if_neg hb_in] at hMu1
                norm_num at hMu1
              unfold fc1sWalkCocycle
              simp [hcm_not, hcm1_not]

  have hSubdivSpec : ∀ (P₁ : List (Fin K₁.n)),
      2 ≤ P₁.length →
      fc1sawOpenStep (fun a b =>
        (∃ t ∈ K₁.tets, ({a, b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) ∧ ¬ (a ∈ X₀₁ ∧ b ∈ X₀₁)) P₁ →
      let C := fc1sawSubdivOpen seg P₁
      2 ≤ C.length ∧
      C.head? = P₁.head?.map liftV ∧
      C.getLast? = P₁.getLast?.map liftV ∧
      fc1sawOpenStep (fun x y => ∃ t' ∈ K'.tets, ({x, y} : Finset (Fin K'.n)) ⊆ zhTetFinset t') C ∧
      fc1sawOpenSum (fc1saX0Ref K₁ X₀₁ K' ι_ref)
        (fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref) C =
        fc1sawOpenSum X₀₁ σ₁ P₁ := by
    intro P₁
    induction P₁ with
    | nil => intro h; simp at h
    | cons a tl ih =>
      cases tl with
      | nil => intro h; simp at h
      | cons b rest =>
        cases rest with
        | nil =>
          intro _ hStep
          simp only [fc1sawSubdivOpen]
          obtain ⟨hs_len, hs_head, hs_last, hs_step, hs_sum⟩ := hSegSpec a b hStep.1
          exact ⟨hs_len, hs_head, hs_last, hs_step, by simpa [fc1sawOpenSum] using hs_sum⟩
        | cons c rest' =>
          intro _ hStep
          simp only [fc1sawSubdivOpen]
          obtain ⟨hs1_len, hs1_head, hs1_last, hs1_step, hs1_sum⟩ := hSegSpec a b hStep.1
          obtain ⟨hs2_len, hs2_head, hs2_last, hs2_step, hs2_sum⟩ := ih (by simp) hStep.2
          have hMatch : (seg a b).getLast? = (fc1sawSubdivOpen seg (b :: c :: rest')).head? := by
            rw [hs1_last, hs2_head]; rfl
          obtain ⟨hM_len, hM_head, hM_last, hM_step, hM_sum⟩ :=
            hAppendDrop _ (fc1saX0Ref K₁ X₀₁ K' ι_ref)
              (fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref)
              (seg a b) (fc1sawSubdivOpen seg (b :: c :: rest'))
              hs1_len hs2_len hMatch
          refine ⟨hM_len, hM_head.trans hs1_head, ?_, hM_step hs1_step hs2_step, ?_⟩
          · rw [hM_last, hs2_last]; rfl
          · rw [hM_sum, hs1_sum, hs2_sum]
            rfl

  
  have hCoboundary : ∀ t' ∈ K'.tets, ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      fc1sWalkCocycle (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)
        (fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref) u v -
      fc1sWalkCocycle (fc1saX0Ref K₁ X₀₁ K' ι_ref)
        (fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref) u v =
      fc1saBeta ε_star E_safe K' ι_ref v - fc1saBeta ε_star E_safe K' ι_ref u := by
    have hTabValid : ∀ (bPos : Bool) (ru rv : Fin 9),
        fc1sawStepOkTab ru rv = true →
        fc1sawStepOkTab rv ru = true →
        fc1sawCocycleTab fc1sawX0PrimeTab (fc1sawSigPrimeTab bPos) ru rv -
          fc1sawCocycleTab fc1sawX0RefTab (fc1sawSigRefTab bPos) ru rv =
          fc1sawBetaTab bPos rv - fc1sawBetaTab bPos ru := by
      decide
    have hPre_iff : ∀ {q : R3} (hq : q ∈ closedCube3 1) (P : R3 → Prop),
        E_safe q ∈ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ P x} ↔ P q := by
      intro q hq P
      constructor
      · rintro ⟨x, ⟨hx, hPx⟩, hEq⟩
        have hxq := hInjE hx hq hEq
        exact hxq ▸ hPx
      · intro hPq
        exact ⟨q, ⟨hq, hPq⟩, rfl⟩
    have hAbsHalf : ∀ z : ℝ, |z| = 1 / 2 ↔ (z = -(1 / 2 : ℝ) ∨ z = (1 / 2 : ℝ)) := by
      intro z
      constructor
      · intro hz
        rcases abs_choice z with h1 | h2
        · exact Or.inr (h1 ▸ hz)
        · exact Or.inl (by linarith)
      · rintro (rfl | rfl) <;> norm_num
    let bPos : Bool := decide (ε_star = 1)
    have hbPos_eps : (if bPos then (1 : ℤ) else -1) = ε_star := by
      dsimp [bPos]
      rcases hEps with rfl | rfl <;> simp
    have hAmbAlt : ∀ w : Fin K₁.n → ℝ,
        fc1saAmbSign K₁ X₀₁ σ₁ η_col w ≠ -ε_star →
        fc1saAmbSign K₁ X₀₁ σ₁ η_col w = ε_star := by
      intro w hne
      unfold fc1saAmbSign at hne ⊢
      split_ifs at hne ⊢ <;> rcases hEps with rfl | rfl <;> omega
    have hSubU34 : ∀ (P : R3 → Prop),
        (∀ x : R3, P x → |x 2| < 3 / 4) →
        ∀ w : Fin K₁.n → ℝ,
          w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4} →
          w ∉ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ P x} := by
      intro P hP w hw hmem
      rcases hmem with ⟨x, ⟨hx, hPx⟩, rfl⟩
      exact hw ⟨x, ⟨hx, hP x hPx⟩, rfl⟩
    have hRegEx : ∀ v : Fin K'.n, ∃ r : Fin 9,
        let w := ι_ref (Pi.single v 1)
        decide (v ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref) = fc1sawX0RefTab r ∧
        fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = fc1sawSigRefTab bPos r ∧
        decide (v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref) = fc1sawX0PrimeTab r ∧
        fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = fc1sawSigPrimeTab bPos r ∧
        fc1saBeta ε_star E_safe K' ι_ref v = fc1sawBetaTab bPos r ∧
        ((r.val == 0 || r.val == 1 || r.val == 3 || r.val == 4) = true ↔
          w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}) ∧
        ((r.val == 0 || r.val == 3) = true →
          w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 1 / 2}) ∧
        ((r.val == 0 || r.val == 1) = true →
          w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| ≤ 1 / 2}) ∧
        ((r.val < 6) ↔ w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}) ∧
        ((r.val == 3 || r.val == 4 || r.val == 5 || r.val == 6) = true ↔
          w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)) ∧
        (r.val == 8 → fc1saAmbSign K₁ X₀₁ σ₁ η_col w ≠ -ε_star) := by
      intro v
      set w := ι_ref (Pi.single v 1)
      by_cases hwU : w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}
      · rcases hwU with ⟨q, ⟨hq_cube, hq_34⟩, hEq_q⟩
        have hEq_symm : w = E_safe q := hEq_q.symm
        have hwU_true : w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4} :=
          ⟨q, ⟨hq_cube, hq_34⟩, hEq_q⟩
        have hMaxLe1 : max (|q 0|) (|q 1|) ≤ 1 := max_le (hq_cube 0) (hq_cube 1)
        have hSall_iff : w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) ↔ max (|q 0|) (|q 1|) = 1 := by
          rw [hEq_symm]; exact hRimE q hq_cube
        have hX0Ref_iff : v ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref ↔ max (|q 0|) (|q 1|) = 1 := by
          unfold fc1saX0Ref; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
          exact hSall_iff
        have hX0Prime_iff : v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref ↔
            ((max (|q 0|) (|q 1|) = 1 ∧ ¬ (max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2)) ∨
             |q 2| = 1 / 2) := by
          unfold fc1saX0Prime; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
          change ((w ∈ _ ∧ w ∉ E_safe '' _) ∨ w ∈ E_safe '' _) ↔ _
          rw [hSall_iff, hEq_symm, hPre_iff hq_cube, hPre_iff hq_cube, ← hAbsHalf]
        have hKneck_iff : w ∈ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ |x 2| ≤ 1 / 2} ↔ |q 2| ≤ 1 / 2 := by
          rw [hEq_symm]; exact hPre_iff hq_cube _
        have hNflip_iff : w ∈ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ |x 2| < 1 / 2} ↔ |q 2| < 1 / 2 := by
          rw [hEq_symm]; exact hPre_iff hq_cube _
        have hKneckInt_iff : w ∈ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) < 1 ∧ |x 2| ≤ 1 / 2} ↔
            max (|q 0|) (|q 1|) < 1 ∧ |q 2| ≤ 1 / 2 := by
          rw [hEq_symm]; exact hPre_iff hq_cube _
        rcases lt_or_eq_of_le hMaxLe1 with hMaxLt | hMaxEq
        · have hMaxNe : max (|q 0|) (|q 1|) ≠ 1 := ne_of_lt hMaxLt
          have hv_not_ref : v ∉ fc1saX0Ref K₁ X₀₁ K' ι_ref := mt hX0Ref_iff.mp hMaxNe
          have hw_not_S : w ∉ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := mt hSall_iff.mp hMaxNe
          have hSigRef_eq : fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = ε_star := by
            unfold fc1saSigmaRef
            change (if w ∈ _ then 0 else if w ∈ E_safe '' _ then ε_star else _) = ε_star
            rw [if_neg hw_not_S, if_pos]
            rw [hEq_symm, hPre_iff hq_cube]
            exact ⟨hMaxLt, hq_34⟩
          rcases lt_trichotomy (|q 2|) (1 / 2) with hq_lt | hq_eq | hq_gt
          · refine ⟨⟨0, by decide⟩, ?_⟩
            have hv_not_p : v ∉ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref := by
              rw [hX0Prime_iff]; rintro (⟨h1, _⟩ | h2); exact hMaxNe h1; linarith
            have hSigP : fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = -ε_star := by
              unfold fc1saSigmaPrime
              change (if v ∈ _ then 0 else if w ∈ _ then -ε_star else _) = -ε_star
              rw [if_neg hv_not_p, if_pos (hNflip_iff.mpr hq_lt)]
            have hBeta : fc1saBeta ε_star E_safe K' ι_ref v = 1 := by
              unfold fc1saBeta
              change (if ε_star = 1 then if w ∈ _ then (1 : ZMod 2) else 0 else if w ∈ _ then 1 else 0) = 1
              by_cases he1 : ε_star = 1
              · rw [if_pos he1, if_pos (hKneckInt_iff.mpr ⟨hMaxLt, le_of_lt hq_lt⟩)]
              · rw [if_neg he1, if_pos (hNflip_iff.mpr hq_lt)]
            refine ⟨decide_eq_false hv_not_ref, ?_, decide_eq_false hv_not_p, ?_, hBeta,
              ?_, fun _ => hNflip_iff.mpr hq_lt, fun _ => hKneckInt_iff.mpr ⟨hMaxLt, le_of_lt hq_lt⟩,
              ⟨fun _ => hwU_true, fun _ => by decide⟩,
              ⟨fun h => by simp at h, fun h => absurd h hw_not_S⟩,
              fun h => by simp at h⟩
            · simp [fc1sawSigRefTab, hbPos_eps, hSigRef_eq]
            · simp [fc1sawSigPrimeTab, hbPos_eps, hSigP]
            · exact ⟨fun _ => hKneck_iff.mpr (le_of_lt hq_lt), fun _ => rfl⟩
          · refine ⟨⟨1, by decide⟩, ?_⟩
            have hv_in_p : v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref := hX0Prime_iff.mpr (Or.inr hq_eq)
            have hSigP : fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 0 :=
              (hSigZeroPrime v).mpr hv_in_p
            have hBeta : fc1saBeta ε_star E_safe K' ι_ref v = if bPos then 1 else 0 := by
              unfold fc1saBeta
              change (if ε_star = 1 then if w ∈ _ then (1 : ZMod 2) else 0 else if w ∈ _ then 1 else 0) =
                if decide (ε_star = 1) then 1 else 0
              by_cases he1 : ε_star = 1
              · rw [if_pos he1, if_pos (hKneckInt_iff.mpr ⟨hMaxLt, le_of_eq hq_eq⟩)]; simp [he1]
              · rw [if_neg he1, if_neg (by rw [hNflip_iff]; linarith)]; simp [he1]
            refine ⟨decide_eq_false hv_not_ref, ?_, decide_eq_true hv_in_p, hSigP, hBeta,
              ⟨fun _ => hKneck_iff.mpr (le_of_eq hq_eq), fun _ => rfl⟩,
              fun h => by simp at h,
              fun _ => hKneckInt_iff.mpr ⟨hMaxLt, le_of_eq hq_eq⟩,
              ⟨fun _ => hwU_true, fun _ => by decide⟩,
              ⟨fun h => by simp at h, fun h => absurd h hw_not_S⟩,
              fun h => by simp at h⟩
            · simp [fc1sawSigRefTab, hbPos_eps, hSigRef_eq]
          · refine ⟨⟨2, by decide⟩, ?_⟩
            have hv_not_p : v ∉ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref := by
              rw [hX0Prime_iff]; rintro (⟨h1, _⟩ | h2); exact hMaxNe h1; linarith
            have hSigP : fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = ε_star := by
              unfold fc1saSigmaPrime
              change (if v ∈ _ then 0 else if w ∈ _ then -ε_star else if w ∈ E_safe '' _ then ε_star else _) = ε_star
              rw [if_neg hv_not_p, if_neg (by rw [hNflip_iff]; linarith), if_pos]
              rw [hEq_symm, hPre_iff hq_cube]
              exact ⟨hMaxLt, hq_gt, hq_34⟩
            have hn1 : w ∉ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) < 1 ∧ |x 2| ≤ 1 / 2} := by
              rw [hKneckInt_iff]; intro h; linarith [h.2]
            have hn2 : w ∉ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ |x 2| < 1 / 2} := by
              rw [hNflip_iff]; linarith
            have hnK : w ∉ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ |x 2| ≤ 1 / 2} := by
              rw [hKneck_iff]; linarith
            have hBeta : fc1saBeta ε_star E_safe K' ι_ref v = 0 := by
              unfold fc1saBeta
              change (if ε_star = 1 then if w ∈ _ then (1 : ZMod 2) else 0 else if w ∈ _ then 1 else 0) = 0
              by_cases he1 : ε_star = 1
              · rw [if_pos he1, if_neg hn1]
              · rw [if_neg he1, if_neg hn2]
            refine ⟨decide_eq_false hv_not_ref, ?_, decide_eq_false hv_not_p, ?_, hBeta,
              ⟨fun h => by simp at h, fun h => absurd h hnK⟩,
              fun h => by simp at h,
              fun h => by simp at h,
              ⟨fun _ => hwU_true, fun _ => by decide⟩,
              ⟨fun h => by simp at h, fun h => absurd h hw_not_S⟩,
              fun h => by simp at h⟩
            · simp [fc1sawSigRefTab, hbPos_eps, hSigRef_eq]
            · simp [fc1sawSigPrimeTab, hbPos_eps, hSigP]
        · have hNotMaxLt : ¬ (max (|q 0|) (|q 1|) < 1) := by linarith
          have hv_in_ref : v ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref := hX0Ref_iff.mpr hMaxEq
          have hw_in_S : w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := hSall_iff.mpr hMaxEq
          have hSigRef_eq : fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 0 := by
            unfold fc1saSigmaRef; exact if_pos hw_in_S
          have hn1_all : w ∉ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) < 1 ∧ |x 2| ≤ 1 / 2} := by
            rw [hKneckInt_iff]; exact fun h => hNotMaxLt h.1
          rcases lt_trichotomy (|q 2|) (1 / 2) with hq_lt | hq_eq | hq_gt
          · refine ⟨⟨3, by decide⟩, ?_⟩
            have hv_not_p : v ∉ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref := by
              rw [hX0Prime_iff]; rintro (⟨_, hnot⟩ | h2); exact hnot ⟨hMaxEq, hq_lt⟩; linarith
            have hSigP : fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = -ε_star := by
              unfold fc1saSigmaPrime
              change (if v ∈ _ then 0 else if w ∈ _ then -ε_star else _) = -ε_star
              rw [if_neg hv_not_p, if_pos (hNflip_iff.mpr hq_lt)]
            have hBeta : fc1saBeta ε_star E_safe K' ι_ref v = if bPos then 0 else 1 := by
              unfold fc1saBeta
              change (if ε_star = 1 then if w ∈ _ then (1 : ZMod 2) else 0 else if w ∈ _ then 1 else 0) =
                if decide (ε_star = 1) then 0 else 1
              by_cases he1 : ε_star = 1
              · rw [if_pos he1, if_neg hn1_all]; simp [he1]
              · rw [if_neg he1, if_pos (hNflip_iff.mpr hq_lt)]; simp [he1]
            refine ⟨decide_eq_true hv_in_ref, hSigRef_eq, decide_eq_false hv_not_p, ?_, hBeta,
              ⟨fun _ => hKneck_iff.mpr (le_of_lt hq_lt), fun _ => rfl⟩,
              fun _ => hNflip_iff.mpr hq_lt,
              fun h => by simp at h,
              ⟨fun _ => hwU_true, fun _ => by decide⟩,
              ⟨fun _ => hw_in_S, fun _ => rfl⟩,
              fun h => by simp at h⟩
            · simp [fc1sawSigPrimeTab, hbPos_eps, hSigP]
          · refine ⟨⟨4, by decide⟩, ?_⟩
            have hv_in_p : v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref := hX0Prime_iff.mpr (Or.inr hq_eq)
            have hSigP : fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 0 :=
              (hSigZeroPrime v).mpr hv_in_p
            have hBeta : fc1saBeta ε_star E_safe K' ι_ref v = 0 := by
              unfold fc1saBeta
              change (if ε_star = 1 then if w ∈ _ then (1 : ZMod 2) else 0 else if w ∈ _ then 1 else 0) = 0
              by_cases he1 : ε_star = 1
              · rw [if_pos he1, if_neg hn1_all]
              · rw [if_neg he1, if_neg (by rw [hNflip_iff]; linarith)]
            exact ⟨decide_eq_true hv_in_ref, hSigRef_eq, decide_eq_true hv_in_p, hSigP, hBeta,
              ⟨fun _ => hKneck_iff.mpr (le_of_eq hq_eq), fun _ => rfl⟩,
              fun h => by simp at h,
              fun h => by simp at h,
              ⟨fun _ => hwU_true, fun _ => by decide⟩,
              ⟨fun _ => hw_in_S, fun _ => rfl⟩,
              fun h => by simp at h⟩
          · refine ⟨⟨5, by decide⟩, ?_⟩
            have hv_in_p : v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref :=
              hX0Prime_iff.mpr (Or.inl ⟨hMaxEq, fun h => by linarith [h.2]⟩)
            have hSigP : fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 0 :=
              (hSigZeroPrime v).mpr hv_in_p
            have hnK : w ∉ E_safe '' {x : R3 | x ∈ closedCube3 1 ∧ |x 2| ≤ 1 / 2} := by
              rw [hKneck_iff]; linarith
            have hBeta : fc1saBeta ε_star E_safe K' ι_ref v = 0 := by
              unfold fc1saBeta
              change (if ε_star = 1 then if w ∈ _ then (1 : ZMod 2) else 0 else if w ∈ _ then 1 else 0) = 0
              by_cases he1 : ε_star = 1
              · rw [if_pos he1, if_neg hn1_all]
              · rw [if_neg he1, if_neg (by rw [hNflip_iff]; linarith)]
            exact ⟨decide_eq_true hv_in_ref, hSigRef_eq, decide_eq_true hv_in_p, hSigP, hBeta,
              ⟨fun h => by simp at h, fun h => absurd h hnK⟩,
              fun h => by simp at h,
              fun h => by simp at h,
              ⟨fun _ => hwU_true, fun _ => by decide⟩,
              ⟨fun _ => hw_in_S, fun _ => rfl⟩,
              fun h => by simp at h⟩
      · have hnKneck : w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2} :=
          hSubU34 _ (fun x hx => by linarith) w hwU
        have hnNflip : w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 1 / 2} :=
          hSubU34 _ (fun x hx => by linarith) w hwU
        have hnKneckInt : w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| ≤ 1 / 2} :=
          hSubU34 _ (fun x hx => by linarith [hx.2]) w hwU
        have hnAopen : w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2} :=
          hSubU34 _ (fun x hx => by linarith [hx.2]) w hwU
        have hnCaps : w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ (q 2 = -(1 / 2 : ℝ) ∨ q 2 = (1 / 2 : ℝ))} :=
          hSubU34 _ (fun x hx => by rcases hx with h | h <;> [rw [h]; rw [h]] <;> norm_num) w hwU
        have hnUref : w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| < 3 / 4} :=
          hSubU34 _ (fun x hx => hx.2) w hwU
        have hnUout : w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ 1 / 2 < |q 2| ∧ |q 2| < 3 / 4} :=
          hSubU34 _ (fun x hx => hx.2.2) w hwU
        have hBeta0 : fc1saBeta ε_star E_safe K' ι_ref v = 0 := by
          unfold fc1saBeta
          change (if ε_star = 1 then if w ∈ _ then (1 : ZMod 2) else 0 else if w ∈ _ then 1 else 0) = 0
          by_cases he1 : ε_star = 1
          · rw [if_pos he1, if_neg hnKneckInt]
          · rw [if_neg he1, if_neg hnNflip]
        by_cases hwS : w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
        · refine ⟨⟨6, by decide⟩, ?_⟩
          have hv_ref : v ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref := by
            unfold fc1saX0Ref; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hwS⟩
          have hv_p : v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref := by
            unfold fc1saX0Prime; rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Or.inl ⟨hwS, hnAopen⟩⟩
          have hSigR : fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 0 := by
            unfold fc1saSigmaRef; exact if_pos hwS
          have hSigP : fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 0 :=
            (hSigZeroPrime v).mpr hv_p
          exact ⟨decide_eq_true hv_ref, hSigR, decide_eq_true hv_p, hSigP, hBeta0,
            ⟨fun h => by simp at h, fun h => absurd h hnKneck⟩,
            fun h => by simp at h,
            fun h => by simp at h,
            ⟨fun h => by simp at h, fun h => absurd h hwU⟩,
            ⟨fun _ => hwS, fun _ => rfl⟩,
            fun h => by simp at h⟩
        · have hv_not_ref : v ∉ fc1saX0Ref K₁ X₀₁ K' ι_ref := by
            unfold fc1saX0Ref; rw [Finset.mem_filter]; exact fun h => hwS h.2
          have hv_not_p : v ∉ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref := by
            unfold fc1saX0Prime; rw [Finset.mem_filter]
            rintro ⟨_, ⟨h1, _⟩ | h2⟩
            · exact hwS h1
            · exact hnCaps h2
          have hSigR : fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v =
              fc1saAmbSign K₁ X₀₁ σ₁ η_col w := by
            unfold fc1saSigmaRef
            change (if w ∈ _ then 0 else if w ∈ E_safe '' _ then ε_star else _) = _
            rw [if_neg hwS, if_neg hnUref]
          have hSigP : fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v =
              fc1saAmbSign K₁ X₀₁ σ₁ η_col w := by
            unfold fc1saSigmaPrime
            change (if v ∈ _ then 0 else if w ∈ _ then -ε_star else if w ∈ E_safe '' _ then ε_star else _) = _
            rw [if_neg hv_not_p, if_neg hnNflip, if_neg hnUout]
          by_cases hAmbNeg : fc1saAmbSign K₁ X₀₁ σ₁ η_col w = -ε_star
          · refine ⟨⟨7, by decide⟩, ?_⟩
            refine ⟨decide_eq_false hv_not_ref, ?_, decide_eq_false hv_not_p, ?_, hBeta0,
              ⟨fun h => by simp at h, fun h => absurd h hnKneck⟩,
              fun h => by simp at h,
              fun h => by simp at h,
              ⟨fun h => by simp at h, fun h => absurd h hwU⟩,
              ⟨fun h => by simp at h, fun h => absurd h hwS⟩,
              fun h => by simp at h⟩
            · rw [hSigR, hAmbNeg]; simp [fc1sawSigRefTab, hbPos_eps]
            · rw [hSigP, hAmbNeg]; simp [fc1sawSigPrimeTab, hbPos_eps]
          · refine ⟨⟨8, by decide⟩, ?_⟩
            have hAmbPos : fc1saAmbSign K₁ X₀₁ σ₁ η_col w = ε_star := hAmbAlt w hAmbNeg
            refine ⟨decide_eq_false hv_not_ref, ?_, decide_eq_false hv_not_p, ?_, hBeta0,
              ⟨fun h => by simp at h, fun h => absurd h hnKneck⟩,
              fun h => by simp at h,
              fun h => by simp at h,
              ⟨fun h => by simp at h, fun h => absurd h hwU⟩,
              ⟨fun h => by simp at h, fun h => absurd h hwS⟩,
              fun _ => hAmbNeg⟩
            · rw [hSigR, hAmbPos]; simp [fc1sawSigRefTab, hbPos_eps]
            · rw [hSigP, hAmbPos]; simp [fc1sawSigPrimeTab, hbPos_eps]
    intro t' ht' u hu v hv
    obtain ⟨ru, hu_x0r, hu_sr, hu_x0p, hu_sp, hu_beta, hu_Kn, hu_Nf, hu_Ki, hu_U, hu_S, hu_A⟩ := hRegEx u
    obtain ⟨rv, hv_x0r, hv_sr, hv_x0p, hv_sp, hv_beta, hv_Kn, hv_Nf, hv_Ki, hv_U, hv_S, hv_A⟩ := hRegEx v
    have hCheckStep : ∀ (a b : Fin K'.n) (ra rb : Fin 9),
        a ∈ zhTetFinset t' → b ∈ zhTetFinset t' →
        ((ra.val == 0 || ra.val == 1 || ra.val == 3 || ra.val == 4) = true ↔
          ι_ref (Pi.single a 1) ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}) →
        ((ra.val == 0 || ra.val == 3) = true →
          ι_ref (Pi.single a 1) ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 1 / 2}) →
        ((ra.val == 0 || ra.val == 1) = true →
          ι_ref (Pi.single a 1) ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| ≤ 1 / 2}) →
        ((rb.val == 0 || rb.val == 1 || rb.val == 3 || rb.val == 4) = true ↔
          ι_ref (Pi.single b 1) ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}) →
        ((rb.val < 6) ↔
          ι_ref (Pi.single b 1) ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}) →
        ((rb.val == 3 || rb.val == 4 || rb.val == 5 || rb.val == 6) = true ↔
          ι_ref (Pi.single b 1) ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)) →
        (rb.val == 8 → fc1saAmbSign K₁ X₀₁ σ₁ η_col (ι_ref (Pi.single b 1)) ≠ -ε_star) →
        fc1sawStepOkTab ra rb = true := by
      intro a b ra rb ha hb ha_Kn ha_Nf ha_Ki hb_Kn hb_U hb_S hb_A
      obtain ⟨_, hB1, hB2, hB3⟩ := hBarriers t' ht' a ha b hb
      unfold fc1sawStepOkTab
      rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Bool.not_eq_true', Bool.and_eq_false_iff]
        by_cases h1 : (ra.val == 0 || ra.val == 1 || ra.val == 3 || ra.val == 4) = true
        · right
          by_cases h8 : (rb.val == 8) = true
          · exfalso
            have hwK := ha_Kn.mp h1
            have hrb8 : rb.val = 8 := of_decide_eq_true h8
            have hnU : ι_ref (Pi.single b 1) ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4} := by
              rw [← hb_U]; omega
            have hnS : ι_ref (Pi.single b 1) ∉ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := by
              rw [← hb_S]; simp [hrb8]
            have hnA := hb_A h8
            rcases hB1 hwK with hU | hS | ⟨_, _, hA⟩
            · exact hnU hU
            · exact hnS hS
            · exact hnA hA
          · exact Bool.eq_false_iff.mpr h8
        · exact Or.inl (Bool.eq_false_iff.mpr h1)
      · rw [Bool.not_eq_true']
        by_cases h1 : ((ra.val == 0 || ra.val == 3) &&
            (decide (rb.val < 6) || (rb.val == 3 || rb.val == 4 || rb.val == 5 || rb.val == 6)) &&
            !(rb.val == 0 || rb.val == 1 || rb.val == 3 || rb.val == 4)) = true
        · exfalso
          rw [Bool.and_eq_true, Bool.and_eq_true] at h1
          obtain ⟨⟨hNf_b, hUS_b⟩, hnKn_b⟩ := h1
          have hwNf := ha_Nf hNf_b
          have hwUS : ι_ref (Pi.single b 1) ∈
              (E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}) ∪
              surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := by
            rcases Bool.or_eq_true_iff.mp hUS_b with hU | hS
            · exact Or.inl (hb_U.mp (of_decide_eq_true hU))
            · exact Or.inr (hb_S.mp hS)
          have hwKn := hB2 hwNf hwUS
          have hKn_true := hb_Kn.mpr hwKn
          rw [hKn_true] at hnKn_b
          contradiction
        · exact Bool.eq_false_iff.mpr h1
      · rw [Bool.not_eq_true']
        by_cases h1 : ((ra.val == 0 || ra.val == 1) && !decide (rb.val < 6)) = true
        · exfalso
          rw [Bool.and_eq_true] at h1
          have hwKi := ha_Ki h1.1
          have hwU := hB3 hwKi
          have hlt6 := hb_U.mpr hwU
          simp [hlt6] at h1
        · exact Bool.eq_false_iff.mpr h1
    have hOk1 := hCheckStep u v ru rv hu hv hu_Kn hu_Nf hu_Ki hv_Kn hv_U hv_S hv_A
    have hOk2 := hCheckStep v u rv ru hv hu hv_Kn hv_Nf hv_Ki hu_Kn hu_U hu_S hu_A
    have hCocEqP : fc1sWalkCocycle (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)
        (fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref) u v =
        fc1sawCocycleTab fc1sawX0PrimeTab (fc1sawSigPrimeTab bPos) ru rv := by
      unfold fc1sWalkCocycle fc1sawCocycleTab
      rw [← hu_sp, ← hv_sp, ← hu_x0p, ← hv_x0p]
      by_cases hp : (u ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref ∧
          fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 1) ∨
        (fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref u = 1 ∧
          v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref) <;> simp [hp]
    have hCocEqR : fc1sWalkCocycle (fc1saX0Ref K₁ X₀₁ K' ι_ref)
        (fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref) u v =
        fc1sawCocycleTab fc1sawX0RefTab (fc1sawSigRefTab bPos) ru rv := by
      unfold fc1sWalkCocycle fc1sawCocycleTab
      rw [← hu_sr, ← hv_sr, ← hu_x0r, ← hv_x0r]
      by_cases hr : (u ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref ∧
          fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref v = 1) ∨
        (fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref u = 1 ∧
          v ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref) <;> simp [hr]
    rw [hCocEqP, hCocEqR, hu_beta, hv_beta]
    exact hTabValid bPos ru rv hOk1 hOk2

  
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let σ_ref := fc1saSigmaRef K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref
  let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  let σ_side' := fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref
  let AdjK' := fun x y : Fin K'.n => ∃ t' ∈ K'.tets, ({x, y} : Finset (Fin K'.n)) ⊆ zhTetFinset t'

  have hApexEx : ∀ a b : Fin K'.n,
      (a ∈ X₀' ∧ b ∈ X₀' ∧ a ≠ b ∧ AdjK' a b) →
      ∃ w : Fin K'.n, w ∉ X₀' ∧ σ_side' w = 1 ∧ AdjK' a w ∧ AdjK' w b := by
    rintro a b ⟨ha, hb, hab_ne, hAdj⟩
    have hCard2 : ({a, b} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hab_ne
    have hSubX : ({a, b} : Finset (Fin K'.n)) ⊆ X₀' := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ha
      · exact Finset.mem_singleton.mp hz' ▸ hb
    have hMemEdges := hNoChordsPrime {a, b} hCard2 hSubX hAdj
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hMemEdges
    obtain ⟨_, f', hf'_mem, hab_f'⟩ := hMemEdges
    obtain ⟨t_pos, ht_pos, hf'_sub, ht_pos_sig⟩ := hTetPosPrime f' hf'_mem
    have hCardF : f'.card = 3 := hSurfTriCard' f' hf'_mem
    have hCardT : (zhTetFinset t_pos).card = 4 := hCard4K' t_pos ht_pos
    have hCardDiff : (zhTetFinset t_pos \ f').card = 1 := by
      rw [Finset.card_sdiff_of_subset hf'_sub, hCardT, hCardF]
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_pos \ f').card)
    have hw_sig : σ_side' w = 1 := ht_pos_sig w hw_mem
    have hw_not_X : w ∉ X₀' := by
      intro hwX
      have h0 : σ_side' w = 0 := (hSigZeroPrime w).mpr hwX
      omega
    have hw_in_t : w ∈ zhTetFinset t_pos := (Finset.mem_sdiff.mp hw_mem).1
    have ha_in_t : a ∈ zhTetFinset t_pos := hf'_sub (hab_f' (by simp))
    have hb_in_t : b ∈ zhTetFinset t_pos := hf'_sub (hab_f' (by simp))
    refine ⟨w, hw_not_X, hw_sig, ⟨t_pos, ht_pos, ?_⟩, ⟨t_pos, ht_pos, ?_⟩⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ha_in_t
      · exact Finset.mem_singleton.mp hz' ▸ hw_in_t
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hw_in_t
      · exact Finset.mem_singleton.mp hz' ▸ hb_in_t

  let apex : Fin K'.n → Fin K'.n → Fin K'.n := fun a b =>
    if h : a ∈ X₀' ∧ b ∈ X₀' ∧ a ≠ b ∧ AdjK' a b then
      Classical.choose (hApexEx a b h)
    else a

  have hApex : ∀ a b : Fin K'.n, a ∈ X₀' → b ∈ X₀' → a ≠ b → AdjK' a b →
      apex a b ∉ X₀' ∧ σ_side' (apex a b) = 1 ∧ AdjK' a (apex a b) ∧ AdjK' (apex a b) b := by
    intro a b ha hb hne hadj
    have h : a ∈ X₀' ∧ b ∈ X₀' ∧ a ≠ b ∧ AdjK' a b := ⟨ha, hb, hne, hadj⟩
    dsimp [apex]
    rw [dif_pos h]
    exact Classical.choose_spec (hApexEx a b h)

  
  have hSumW1 : fc1sawCycSum X₀₁ σ₁ W₁ = 1 := by
    have hEq := hCrossEqCyc X₀₁ σ₁ W₁ (fun x hx => (hSigZero1 x).mpr hx) ?_
    · exact hEq.symm.trans hCrossW1
    · intro k
      obtain ⟨⟨t, ht, huv_sub⟩, hNoGraze⟩ := hStepsW1 k
      have hu_t : W₁[k.val]'k.isLt ∈ zhTetFinset t := huv_sub (by simp)
      have hv_t : W₁[(k.val + 1) % W₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈
          zhTetFinset t := huv_sub (by simp)
      constructor
      · intro hu
        exact hSigUnit1 t ht ⟨_, Finset.mem_inter.mpr ⟨hu_t, hu⟩⟩ _ hv_t
          (fun hv => hNoGraze ⟨hu, hv⟩)
      · intro hv
        exact hSigUnit1 t ht ⟨_, Finset.mem_inter.mpr ⟨hv_t, hv⟩⟩ _ hu_t
          (fun hu => hNoGraze ⟨hu, hv⟩)

  
  have hW1_pos : 0 < W₁.length := by omega
  let w₁_0 := W₁[0]'hW1_pos
  let P₁ := W₁ ++ [w₁_0]
  have hW1_ne : W₁ ≠ [] := List.ne_nil_of_length_pos hW1_pos
  have hP1_len2 : 2 ≤ P₁.length := by
    dsimp [P₁]; rw [List.length_append, List.length_singleton]; omega
  have hP1_head : P₁.head? = some w₁_0 := by
    dsimp [P₁]
    rw [List.head?_append_of_ne_nil _ hW1_ne, List.head?_eq_some_head hW1_ne,
        List.head_eq_getElem hW1_ne]
  have hP1_last : P₁.getLast? = some w₁_0 := List.getLast?_concat
  have hBr1 := hBridge
    (fun a b => (∃ t ∈ K₁.tets, ({a, b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) ∧ ¬ (a ∈ X₀₁ ∧ b ∈ X₀₁))
    X₀₁ σ₁ W₁ hW1_pos
  have hP1_step := hBr1.1.mpr hStepsW1
  have hP1_sum : fc1sawOpenSum X₀₁ σ₁ P₁ = 1 := by
    dsimp [P₁, w₁_0]; rw [hBr1.2, hSumW1]

  let C_raw := fc1sawSubdivOpen seg P₁
  obtain ⟨hCraw_len2, hCraw_head, hCraw_last, hCraw_step, hCraw_sumEq⟩ :=
    hSubdivSpec P₁ hP1_len2 hP1_step
  have hCraw_len2' : 2 ≤ C_raw.length := hCraw_len2
  have hCraw_ne : C_raw ≠ [] := List.ne_nil_of_length_pos (by omega)
  let W_raw := C_raw.dropLast
  have hWraw_pos : 0 < W_raw.length := by
    dsimp [W_raw]; rw [List.length_dropLast]; omega
  have hWraw_ne : W_raw ≠ [] := List.ne_nil_of_length_pos hWraw_pos
  have hDropRaw : W_raw ++ [C_raw.getLast hCraw_ne] = C_raw :=
    List.dropLast_append_getLast hCraw_ne
  have hLastRaw : C_raw.getLast hCraw_ne = liftV w₁_0 := by
    have hOpt : C_raw.getLast? = some (liftV w₁_0) := by
      dsimp [C_raw] at hCraw_last ⊢
      rw [hCraw_last, hP1_last]; rfl
    rw [List.getLast?_eq_some_getLast hCraw_ne] at hOpt
    exact Option.some.inj hOpt
  have hHeadRaw : W_raw[0]'hWraw_pos = liftV w₁_0 := by
    have hOpt : C_raw.head? = some (liftV w₁_0) := by
      dsimp [C_raw] at hCraw_head ⊢
      rw [hCraw_head, hP1_head]; rfl
    rw [← hDropRaw, List.head?_append_of_ne_nil _ hWraw_ne,
        List.head?_eq_some_head hWraw_ne, Option.some.injEq] at hOpt
    rw [← List.head_eq_getElem hWraw_ne]
    exact hOpt
  have hCraw_as_P : W_raw ++ [W_raw[0]'hWraw_pos] = C_raw := by
    rw [hHeadRaw, ← hLastRaw, hDropRaw]
  have hBrRawRef := hBridge AdjK' X₀_ref σ_ref W_raw hWraw_pos
  have hAdj_raw : ∀ k : Fin W_raw.length,
      AdjK' (W_raw[k.val]'k.isLt)
        (W_raw[(k.val + 1) % W_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    apply hBrRawRef.1.mp
    rwa [hCraw_as_P]
  have hSum_raw_ref : fc1sawCycSum X₀_ref σ_ref W_raw = 1 := by
    rw [← hBrRawRef.2, hCraw_as_P]
    dsimp [C_raw]
    rw [hCraw_sumEq, hP1_sum]

  
  have hSum_raw_prime : fc1sawCycSum X₀' σ_side' W_raw = 1 := by
    have hDiffEq : ∀ k : Fin W_raw.length,
        let u := W_raw[k.val]'k.isLt
        let v := W_raw[(k.val + 1) % W_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        fc1sWalkCocycle X₀' σ_side' u v =
          fc1sWalkCocycle X₀_ref σ_ref u v +
            (fc1saBeta ε_star E_safe K' ι_ref v - fc1saBeta ε_star E_safe K' ι_ref u) := by
      intro k
      obtain ⟨t', ht', hsub⟩ := hAdj_raw k
      have hCob := hCoboundary t' ht'
        (W_raw[k.val]'k.isLt) (hsub (by simp))
        (W_raw[(k.val + 1) % W_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) (hsub (by simp))
      exact eq_add_of_sub_eq' hCob
    calc fc1sawCycSum X₀' σ_side' W_raw
        = ∑ k : Fin W_raw.length,
            (fc1sWalkCocycle X₀_ref σ_ref (W_raw[k.val]'k.isLt)
               (W_raw[(k.val + 1) % W_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) +
             (fc1saBeta ε_star E_safe K' ι_ref
                (W_raw[(k.val + 1) % W_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
              fc1saBeta ε_star E_safe K' ι_ref (W_raw[k.val]'k.isLt))) := by
            unfold fc1sawCycSum
            exact Finset.sum_congr rfl (fun k _ => hDiffEq k)
      _ = fc1sawCycSum X₀_ref σ_ref W_raw +
            ∑ k : Fin W_raw.length,
              (fc1saBeta ε_star E_safe K' ι_ref
                 (W_raw[(k.val + 1) % W_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
               fc1saBeta ε_star E_safe K' ι_ref (W_raw[k.val]'k.isLt)) := by
            rw [Finset.sum_add_distrib]; rfl
      _ = 1 := by
            rw [hTelescope W_raw _, add_zero, hSum_raw_ref]

  
  have hSig0' : ∀ x ∈ X₀', σ_side' x = 0 := fun x hx => (hSigZeroPrime x).mpr hx
  have hCocSelf : ∀ a : Fin K'.n, fc1sWalkCocycle X₀' σ_side' a a = 0 := by
    intro a
    unfold fc1sWalkCocycle
    by_cases ha : a ∈ X₀'
    · have h0 := hSig0' a ha
      simp [ha, h0]
    · simp [ha]
  have hCocSymm : ∀ a b : Fin K'.n,
      fc1sWalkCocycle X₀' σ_side' a b = fc1sWalkCocycle X₀' σ_side' b a := by
    intro a b
    unfold fc1sWalkCocycle
    by_cases h1 : (a ∈ X₀' ∧ σ_side' b = 1) ∨ (σ_side' a = 1 ∧ b ∈ X₀')
    · have h2 : (b ∈ X₀' ∧ σ_side' a = 1) ∨ (σ_side' b = 1 ∧ a ∈ X₀') := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((b ∈ X₀' ∧ σ_side' a = 1) ∨ (σ_side' b = 1 ∧ a ∈ X₀')) := by tauto
      simp [h1, h2]

  have hDedupSpec : ∀ L : List (Fin K'.n),
      (L ≠ [] → fc1sawDedupAdj L ≠ []) ∧
      (fc1sawDedupAdj L).head? = L.head? ∧
      (fc1sawDedupAdj L).getLast? = L.getLast? ∧
      (fc1sawOpenStep AdjK' L →
        fc1sawOpenStep (fun a b => a ≠ b ∧ AdjK' a b) (fc1sawDedupAdj L)) ∧
      fc1sawOpenSum X₀' σ_side' (fc1sawDedupAdj L) = fc1sawOpenSum X₀' σ_side' L := by
    intro L
    induction L with
    | nil => simp [fc1sawDedupAdj, fc1sawOpenStep, fc1sawOpenSum]
    | cons a tl ih =>
      cases tl with
      | nil => simp [fc1sawDedupAdj, fc1sawOpenStep, fc1sawOpenSum]
      | cons b rest =>
        obtain ⟨ih_ne, ih_head, ih_last, ih_step, ih_sum⟩ := ih
        have hD_ne : fc1sawDedupAdj (b :: rest) ≠ [] := ih_ne (by simp)
        by_cases hab : a = b
        · subst b
          simp only [fc1sawDedupAdj, ↓reduceIte]
          refine ⟨fun _ => hD_ne, ih_head, ih_last, fun hS => ih_step hS.2, ?_⟩
          rw [ih_sum]
          simp [fc1sawOpenSum, hCocSelf]
        · simp only [fc1sawDedupAdj, hab, ↓reduceIte]
          obtain ⟨d0, drest, hdEq⟩ := List.exists_cons_of_ne_nil hD_ne
          have hd0 : d0 = b := by
            rw [hdEq] at ih_head
            exact Option.some.inj ih_head
          subst d0
          refine ⟨by simp, rfl, ?_, ?_, ?_⟩
          · rw [hdEq, List.getLast?_cons_cons, ← hdEq, ih_last]; rfl
          · intro hS
            have hSub := ih_step hS.2
            rw [hdEq] at hSub ⊢
            exact ⟨⟨hab, hS.1⟩, hSub⟩
          · rw [hdEq]
            rw [hdEq] at ih_sum
            simp [fc1sawOpenSum, ih_sum]

  have hDetourSpec : ∀ Q : List (Fin K'.n),
      fc1sawOpenStep (fun a b => a ≠ b ∧ AdjK' a b) Q →
      Q.length ≤ (fc1sawDetourOpen X₀' apex Q).length ∧
      (fc1sawDetourOpen X₀' apex Q).head? = Q.head? ∧
      (fc1sawDetourOpen X₀' apex Q).getLast? = Q.getLast? ∧
      fc1sawOpenStep (fun u v => AdjK' u v ∧ ¬ (u ∈ X₀' ∧ v ∈ X₀'))
        (fc1sawDetourOpen X₀' apex Q) ∧
      fc1sawOpenSum X₀' σ_side' (fc1sawDetourOpen X₀' apex Q) = fc1sawOpenSum X₀' σ_side' Q := by
    intro Q
    induction Q with
    | nil => intro _; simp [fc1sawDetourOpen, fc1sawOpenStep, fc1sawOpenSum]
    | cons a tl ih =>
      cases tl with
      | nil => intro _; simp [fc1sawDetourOpen, fc1sawOpenStep, fc1sawOpenSum]
      | cons b rest =>
        intro hS
        obtain ⟨⟨hab_ne, hab_adj⟩, hS_rest⟩ := hS
        obtain ⟨hLen_sub, hHead_sub, hLast_sub, hStep_sub, hSum_sub⟩ := ih hS_rest
        have hSub_pos : 0 < (fc1sawDetourOpen X₀' apex (b :: rest)).length := by
          have hb_len : 1 ≤ (b :: rest).length := by simp
          exact lt_of_lt_of_le Nat.zero_lt_one (le_trans hb_len hLen_sub)
        have hSub_ne : fc1sawDetourOpen X₀' apex (b :: rest) ≠ [] :=
          List.ne_nil_of_length_pos hSub_pos
        obtain ⟨c0, crest, hcEq⟩ := List.exists_cons_of_ne_nil hSub_ne
        have hc0 : c0 = b := by
          rw [hcEq] at hHead_sub
          exact Option.some.inj hHead_sub
        subst c0
        by_cases hGraze : a ∈ X₀' ∧ b ∈ X₀'
        · simp only [fc1sawDetourOpen, hGraze, and_self, ↓reduceIte]
          obtain ⟨hw_not, hw_sig, haw, hwb⟩ := hApex a b hGraze.1 hGraze.2 hab_ne hab_adj
          refine ⟨by simp at hLen_sub ⊢; omega, rfl, ?_, ?_, ?_⟩
          · rw [hcEq, List.getLast?_cons_cons, List.getLast?_cons_cons, ← hcEq, hLast_sub]; rfl
          · rw [hcEq] at hStep_sub ⊢
            exact ⟨⟨haw, fun h => hw_not h.2⟩, ⟨hwb, fun h => hw_not h.1⟩, hStep_sub⟩
          · have hCocAW : fc1sWalkCocycle X₀' σ_side' a (apex a b) = 1 := by
              unfold fc1sWalkCocycle
              have h : (a ∈ X₀' ∧ σ_side' (apex a b) = 1) ∨ (σ_side' a = 1 ∧ apex a b ∈ X₀') :=
                Or.inl ⟨hGraze.1, hw_sig⟩
              simp [h]
            have hCocWB : fc1sWalkCocycle X₀' σ_side' (apex a b) b = 1 := by
              unfold fc1sWalkCocycle
              have h : (apex a b ∈ X₀' ∧ σ_side' b = 1) ∨ (σ_side' (apex a b) = 1 ∧ b ∈ X₀') :=
                Or.inr ⟨hw_sig, hGraze.2⟩
              simp [h]
            have hCocAB : fc1sWalkCocycle X₀' σ_side' a b = 0 := by
              unfold fc1sWalkCocycle
              have ha0 := hSig0' a hGraze.1
              have hb0 := hSig0' b hGraze.2
              simp [ha0, hb0]
            rw [hcEq]
            simp only [fc1sawOpenSum]
            rw [← hcEq, hSum_sub, hCocAW, hCocWB, hCocAB, ← add_assoc,
                CharTwo.add_self_eq_zero, zero_add]
        · simp only [fc1sawDetourOpen, hGraze, ↓reduceIte]
          refine ⟨by simp at hLen_sub ⊢; omega, rfl, ?_, ?_, ?_⟩
          · rw [hcEq, List.getLast?_cons_cons, ← hcEq, hLast_sub]; rfl
          · rw [hcEq] at hStep_sub ⊢
            exact ⟨⟨hab_adj, hGraze⟩, hStep_sub⟩
          · rw [hcEq]
            simp only [fc1sawOpenSum]
            rw [← hcEq, hSum_sub]

  let z₀ := W_raw[0]'hWraw_pos
  let P_raw := W_raw ++ [z₀]
  have hP_head : P_raw.head? = some z₀ := by
    dsimp [P_raw]
    rw [List.head?_append_of_ne_nil _ hWraw_ne, List.head?_eq_some_head hWraw_ne,
        List.head_eq_getElem hWraw_ne]
  have hP_last : P_raw.getLast? = some z₀ := List.getLast?_concat
  have hBr_raw := hBridge AdjK' X₀' σ_side' W_raw hWraw_pos
  have hP_step : fc1sawOpenStep AdjK' P_raw := hBr_raw.1.mpr hAdj_raw
  have hP_sum : fc1sawOpenSum X₀' σ_side' P_raw = 1 := by
    dsimp [P_raw, z₀]; rw [hBr_raw.2, hSum_raw_prime]
  let Q := fc1sawDedupAdj P_raw
  obtain ⟨_, hQ_head, hQ_last, hQ_step_fn, hQ_sum_eq⟩ := hDedupSpec P_raw
  have hQ_step : fc1sawOpenStep (fun a b => a ≠ b ∧ AdjK' a b) Q := hQ_step_fn hP_step
  have hQ_sum : fc1sawOpenSum X₀' σ_side' Q = 1 := by dsimp [Q]; rw [hQ_sum_eq, hP_sum]
  have hQ_len2 : 2 ≤ Q.length := by
    rcases hQ_eq : Q with _ | ⟨q0, _ | ⟨q1, qtl⟩⟩
    · rw [hQ_eq] at hQ_sum; simp [fc1sawOpenSum] at hQ_sum
    · rw [hQ_eq] at hQ_sum; simp [fc1sawOpenSum] at hQ_sum
    · simp
  let C' := fc1sawDetourOpen X₀' apex Q
  obtain ⟨hC'_lenQ, hC'_head, hC'_last, hC'_step, hC'_sumQ⟩ := hDetourSpec Q hQ_step
  have hC'_len2 : 2 ≤ C'.length := le_trans hQ_len2 hC'_lenQ
  have hC'_ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC'_sum : fc1sawOpenSum X₀' σ_side' C' = 1 := by dsimp [C']; rw [hC'_sumQ, hQ_sum]
  let W_loop' := C'.dropLast
  have hW'_len1 : 0 < W_loop'.length := by
    dsimp [W_loop']
    rw [List.length_dropLast]
    omega
  have hW'_ne : W_loop' ≠ [] := List.ne_nil_of_length_pos hW'_len1
  have hDropEq : W_loop' ++ [C'.getLast hC'_ne] = C' := List.dropLast_append_getLast hC'_ne
  have hLastZ0 : C'.getLast hC'_ne = z₀ := by
    have hOpt : C'.getLast? = some z₀ := by
      dsimp [C', Q] at hC'_last hQ_last ⊢
      rw [hC'_last, hQ_last, hP_last]
    rw [List.getLast?_eq_some_getLast hC'_ne] at hOpt
    exact Option.some.inj hOpt
  have hW'0_z0 : W_loop'[0]'hW'_len1 = z₀ := by
    have hOptC : C'.head? = some z₀ := by
      dsimp [C', Q] at hC'_head hQ_head ⊢
      rw [hC'_head, hQ_head, hP_head]
    rw [← hDropEq, List.head?_append_of_ne_nil _ hW'_ne,
        List.head?_eq_some_head hW'_ne, Option.some.injEq] at hOptC
    rw [← List.head_eq_getElem hW'_ne]
    exact hOptC
  have hC'_as_P : W_loop' ++ [W_loop'[0]'hW'_len1] = C' := by
    rw [hW'0_z0, ← hLastZ0, hDropEq]
  have hBr_out := hBridge (fun u v => AdjK' u v ∧ ¬ (u ∈ X₀' ∧ v ∈ X₀')) X₀' σ_side' W_loop' hW'_len1
  have hOutSteps : ∀ k : Fin W_loop'.length,
      let u := W_loop'[k.val]'k.isLt
      let v := W_loop'[(k.val + 1) % W_loop'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      AdjK' u v ∧ ¬ (u ∈ X₀' ∧ v ∈ X₀') := by
    apply hBr_out.1.mp
    rwa [hC'_as_P]
  have hOutSum : fc1sawCycSum X₀' σ_side' W_loop' = 1 := by
    rw [← hBr_out.2, hC'_as_P]
    exact hC'_sum
  have hLen3 : 3 ≤ W_loop'.length := by
    by_contra hlt3
    have hcases : W_loop'.length = 1 ∨ W_loop'.length = 2 := by omega
    rcases hcases with h1 | h2
    · rcases hW' : W_loop' with _ | ⟨u0, _ | _⟩
      · simp [hW'] at h1
      · have hSum1 : fc1sawCycSum X₀' σ_side' [u0] = 1 := hW' ▸ hOutSum
        unfold fc1sawCycSum at hSum1
        change ∑ k : Fin 1, fc1sWalkCocycle X₀' σ_side' ([u0][k.val]'k.isLt)
          ([u0][(k.val + 1) % 1]'(Nat.mod_lt _ Nat.zero_lt_one)) = 1 at hSum1
        rw [Fin.sum_univ_one] at hSum1
        change fc1sWalkCocycle X₀' σ_side' u0 u0 = 1 at hSum1
        rw [hCocSelf u0] at hSum1
        exact zero_ne_one hSum1
      · simp [hW'] at h1
    · rcases hW' : W_loop' with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
      · simp [hW'] at h2
      · simp [hW'] at h2
      · have hSum2 : fc1sawCycSum X₀' σ_side' [u0, u1] = 1 := hW' ▸ hOutSum
        unfold fc1sawCycSum at hSum2
        change ∑ k : Fin 2, fc1sWalkCocycle X₀' σ_side' ([u0, u1][k.val]'k.isLt)
          ([u0, u1][(k.val + 1) % 2]'(Nat.mod_lt _ (by decide))) = 1 at hSum2
        rw [Fin.sum_univ_two] at hSum2
        change fc1sWalkCocycle X₀' σ_side' u0 u1 + fc1sWalkCocycle X₀' σ_side' u1 u0 = 1 at hSum2
        rw [hCocSymm u1 u0, CharTwo.add_self_eq_zero] at hSum2
        exact zero_ne_one hSum2
      · simp [hW'] at h2

  
  have hFinalCross : fc1WalkCrossMod2 X₀' σ_side' W_loop' = 1 := by
    have hEq := hCrossEqCyc X₀' σ_side' W_loop' hSig0' ?_
    · exact hEq.trans hOutSum
    · intro k
      obtain ⟨⟨t', ht', huv_sub⟩, hNoGraze⟩ := hOutSteps k
      have hu_t : W_loop'[k.val]'k.isLt ∈ zhTetFinset t' := huv_sub (by simp)
      have hv_t : W_loop'[(k.val + 1) % W_loop'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈
          zhTetFinset t' := huv_sub (by simp)
      constructor
      · intro hu
        exact hSigUnitPrime t' ht' ⟨_, Finset.mem_inter.mpr ⟨hu_t, hu⟩⟩ _ hv_t
          (fun hv => hNoGraze ⟨hu, hv⟩)
      · intro hv
        exact hSigUnitPrime t' ht' ⟨_, Finset.mem_inter.mpr ⟨hv_t, hv⟩⟩ _ hu_t
          (fun hu => hNoGraze ⟨hu, hv⟩)

  exact ⟨W_loop', hLen3, hOutSteps, hFinalCross⟩

