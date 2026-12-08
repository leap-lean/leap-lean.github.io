import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_sector_prism_pa_partition_and_tets : (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells →
      let cells' := ocSplitPolyCellsMany planes cells
      IsPolyCellPartition X cells' ∧
      (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ H' ∈ cells', ∀ p ∈ planes,
        (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
        (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q))) →
    ∀ (M : ZHCombMan3) (X_opp : Finset (Fin M.n)) (ε_col : ℝ)
      (u u₁ u₂ : Fin M.n) (rh : List (Finset (Fin M.n)))
      (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin (fc1cSdCard M) → ℝ))
      (w_arc : ℝ → ℝ × ℝ),
      ε_col ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      u ∈ X_opp → u₁ ∈ X_opp → u₂ ∈ X_opp →
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      2 ≤ rh.length →
      (∀ s ∈ rh, s ∈ fc1cSdFinset M ∧ ({u, u₁} : Finset (Fin M.n)) ⊆ s ∧ (s \ X_opp).Nonempty) →
      (∀ hL : rh.length - 1 < rh.length,
        ∃ t₀ ∈ M.tets, ({u, u₁, u₂} : Finset (Fin M.n)) ⊆ zhTetFinset t₀ ∧
          rh[rh.length - 1]'hL = zhTetFinset t₀) →
      (∀ (k : ℕ) (hk : k + 1 < rh.length),
        ∃ t_k ∈ M.tets, ∃ w_k : Fin M.n,
          w_k ∉ X_opp ∧
          insert w_k ({u, u₁} : Finset (Fin M.n)) ⊂ zhTetFinset t_k ∧
          (({rh[k]'(Nat.lt_of_succ_lt hk), rh[k + 1]'hk} : Finset (Finset (Fin M.n))) =
            {insert w_k ({u, u₁} : Finset (Fin M.n)), zhTetFinset t_k})) →
      IsSquareTri2 sqTris →
      (∀ T ∈ sqTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin (fc1cSdCard M) → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
        (∃ f_lid ∈ cut2shLidTris M X_opp u,
          Φ '' (triHull2D T) ⊆ simplexCarrier (fc1cSdCard M) f_lid)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        w_arc s ∈ closedSquare2 1 ∧ max (|(w_arc s).1|) (|(w_arc s).2|) = 1) →
      (∀ (hs_mem : ∀ s ∈ rh, s ∈ fc1cSdFinset M), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Φ (w_arc s) =
          fc1cInterpChain
            (List.ofFn (fun r : Fin rh.length =>
              (Pi.single (fc1cSdEquiv M ⟨rh[r.val]'r.isLt, hs_mem _ (List.getElem_mem r.isLt)⟩)
                (1 : ℝ) : Fin (fc1cSdCard M) → ℝ)))
            s) →
      (∃ pts : List ℝ,
        2 ≤ pts.length ∧
        (∀ h0 : 0 < pts.length, pts[0]'h0 = 0) ∧
        (∀ hL : pts.length - 1 < pts.length, pts[pts.length - 1]'hL = 1) ∧
        (∀ (j : ℕ) (hj : j + 1 < pts.length), pts[j]'(Nat.lt_of_succ_lt hj) < pts[j + 1]'hj) ∧
        (∀ (j : ℕ) (hj : j + 1 < pts.length),
          ∃ A_j B_j : ℝ × ℝ,
            ∀ s ∈ Set.Icc (pts[j]'(Nat.lt_of_succ_lt hj)) (pts[j + 1]'hj),
              w_arc s = A_j + s • B_j)) →
      let Ψ_lid : ℝ × ℝ → (Fin M.n → ℝ) := fun p => cut2shWeightedBaryMap M X_opp ε_col (Φ p)
      let F := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh Ψ_lid w_arc
      ContinuousOn F (pecsStdTriPrism3 0 1) ∧
      ∃ cells_P : List PolyCell3,
        IsPolyCellPartition (pecsStdTriPrism3 0 1) cells_P ∧
        ∀ P ∈ cells_P,
          (∃ A_P : R3 →ᵃ[ℝ] (Fin M.n → ℝ), Set.EqOn F A_P (polyCellSet P)) ∧
          (∃ t'_P ∈ M.tets,
            u ∈ zhTetFinset t'_P ∧
            (∀ x ∈ polyCellSet P, F x ∈ zhSimplexCarrier M.n (zhTetFinset t'_P))) :=
by
  intro hOcSplit
    M X_opp ε_col u u₁ u₂ rh sqTris Φ w_arc
    hε_col hu_X hu1_X hu2_X hu1_ne hu2_ne hu12_ne
    hrh_len hrh_s hrh_last hrh_adj
    hSqTri hΦ_tris hw_sq hw_eval hw_pa
    Ψ_lid F

  have hGetEq : ∀ {α : Type} (L : List α) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro _ _ i _ hi hj rfl
    rfl

  
  have hInnerMk : ∀ (a b c : ℝ) (q : R3),
      inner ℝ (BraidClosure.mkR3 a b c) q = a * q 0 + b * q 1 + c * q 2 := by
    intro a b c q
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  let rieszVec : (R3 →ₗ[ℝ] ℝ) → R3 := fun φ =>
    BraidClosure.mkR3
      (φ (BraidClosure.mkR3 1 0 0))
      (φ (BraidClosure.mkR3 0 1 0))
      (φ (BraidClosure.mkR3 0 0 1))

  have hInnerRiesz : ∀ (φ : R3 →ₗ[ℝ] ℝ) (q : R3), inner ℝ (rieszVec φ) q = φ q := by
    intro φ q
    have hq_decomp : q = q 0 • BraidClosure.mkR3 1 0 0 +
        q 1 • BraidClosure.mkR3 0 1 0 + q 2 • BraidClosure.mkR3 0 0 1 := by
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
    dsimp only [rieszVec]
    rw [hInnerMk]
    conv_rhs => rw [hq_decomp]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring

  have hCellAppend : ∀ (H₁ H₂ : PolyCell3) (q : R3),
      q ∈ polyCellSet (H₁ ++ H₂) ↔ q ∈ polyCellSet H₁ ∧ q ∈ polyCellSet H₂ := by
    intro H₁ H₂ q
    simp only [polyCellSet, Set.mem_setOf_eq, List.mem_append, or_imp, forall_and]

  let prismCell : PolyCell3 :=
    [(BraidClosure.mkR3 (-1) 0 0, 0),
     (BraidClosure.mkR3 0 (-1) 0, 0),
     (BraidClosure.mkR3 1 1 0, 1),
     (BraidClosure.mkR3 0 0 (-1), 0),
     (BraidClosure.mkR3 0 0 1, 1)]

  have hPrismCellEq : polyCellSet prismCell = pecsStdTriPrism3 0 1 := by
    ext q
    constructor
    · intro hq
      have h0 := hq (BraidClosure.mkR3 (-1) 0 0, 0) (by simp [prismCell])
      have h1 := hq (BraidClosure.mkR3 0 (-1) 0, 0) (by simp [prismCell])
      have h2 := hq (BraidClosure.mkR3 1 1 0, 1) (by simp [prismCell])
      have h3 := hq (BraidClosure.mkR3 0 0 (-1), 0) (by simp [prismCell])
      have h4 := hq (BraidClosure.mkR3 0 0 1, 1) (by simp [prismCell])
      dsimp only at h0 h1 h2 h3 h4
      rw [hInnerMk] at h0 h1 h2 h3 h4
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hq0, hq1, hq01, hq2a, hq2b⟩ p hp
      simp only [prismCell, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [hInnerMk]; linarith)

  
  have hConvSimp : ∀ S : Finset (Fin M.n), Convex ℝ (zhSimplexCarrier M.n S) := by
    intro S w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
      linarith
    · intro i hi
      simp [hw₁.2.2 i hi, hw₂.2.2 i hi]

  have hComb4Simp : ∀ (S : Finset (Fin M.n)) (v₀ v₁ v₂ v₃ : Fin M.n → ℝ) (c₀ c₁ c₂ c₃ : ℝ),
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
      v₀ ∈ zhSimplexCarrier M.n S → v₁ ∈ zhSimplexCarrier M.n S →
      v₂ ∈ zhSimplexCarrier M.n S → v₃ ∈ zhSimplexCarrier M.n S →
      c₀ • v₀ + c₁ • v₁ + c₂ • v₂ + c₃ • v₃ ∈ zhSimplexCarrier M.n S := by
    intro S v₀ v₁ v₂ v₃ c₀ c₁ c₂ c₃ hc₀ hc₁ hc₂ hc₃ hcsum hv₀ hv₁ hv₂ hv₃
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hv₀.1 i, hv₁.1 i, hv₂.1 i, hv₃.1 i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hv₀.2.1, hv₁.2.1, hv₂.2.1, hv₃.2.1]
      linarith
    · simp [hv₀.2.2 i hi, hv₁.2.2 i hi, hv₂.2.2 i hi, hv₃.2.2 i hi]

  have hSingleSimp : ∀ (S : Finset (Fin M.n)) (v : Fin M.n),
      v ∈ S → (Pi.single v (1 : ℝ) : Fin M.n → ℝ) ∈ zhSimplexCarrier M.n S := by
    intro S v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp [Pi.single_apply]
    · have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
      simp [Pi.single_apply, hne]

  have hBarySimp : ∀ (S s : Finset (Fin M.n)),
      s.Nonempty → s ⊆ S → simpBarycenter M.n s ∈ zhSimplexCarrier M.n S := by
    intro S s hs hsub
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one hcard_pos.le
      · exact le_rfl
    · simp only [simpBarycenter]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel hcard_pos.ne'
    · have his : i ∉ s := fun h_in => hi (hsub h_in)
      simp [simpBarycenter, his]

  have hWBarySimp : ∀ (S s : Finset (Fin M.n)),
      s.Nonempty → s ⊆ S → cut2shWeightedBary M.n X_opp ε_col s ∈ zhSimplexCarrier M.n S := by
    intro S s hs hsub
    have hε0 : 0 ≤ ε_col := le_of_lt hε_col.1
    have hε1 : 0 ≤ 1 - ε_col := by linarith [hε_col.2]
    have hsub_in : s ∩ X_opp ⊆ S := Finset.inter_subset_left.trans hsub
    have hsub_out : s \ X_opp ⊆ S := Finset.sdiff_subset.trans hsub
    unfold cut2shWeightedBary
    dsimp only
    split_ifs with hout hin
    · have hin_ne : (s ∩ X_opp).Nonempty := by
        rcases hs with ⟨a, ha⟩
        refine ⟨a, Finset.mem_inter.mpr ⟨ha, ?_⟩⟩
        by_contra ha_not
        have ha_out : a ∈ s \ X_opp := Finset.mem_sdiff.mpr ⟨ha, ha_not⟩
        simp [hout] at ha_out
      exact hBarySimp S (s ∩ X_opp) hin_ne hsub_in
    · exact hBarySimp S (s \ X_opp) (Finset.nonempty_iff_ne_empty.mpr hout) hsub_out
    · exact hConvSimp S
        (hBarySimp S (s ∩ X_opp) (Finset.nonempty_iff_ne_empty.mpr hin) hsub_in)
        (hBarySimp S (s \ X_opp) (Finset.nonempty_iff_ne_empty.mpr hout) hsub_out)
        hε1 hε0 (by ring)

  
  have hInterpSeg : ∀ (V : List (Fin M.n → ℝ)) (hV2 : 2 ≤ V.length)
      (k : ℕ) (hk : k < V.length - 1) (u_val : ℝ),
      (k : ℝ) ≤ ((V.length - 1 : ℕ) : ℝ) * u_val →
      ((V.length - 1 : ℕ) : ℝ) * u_val ≤ ((k + 1 : ℕ) : ℝ) →
      fc1cInterpChain V u_val =
        (((k + 1 : ℕ) : ℝ) - ((V.length - 1 : ℕ) : ℝ) * u_val) • (V[k]'(by omega)) +
        (((V.length - 1 : ℕ) : ℝ) * u_val - (k : ℝ)) • (V[k + 1]'(by omega)) := by
    intro V hV2 k hk u_val hu_lo hu_hi
    have h_not_le1 : ¬ (V.length ≤ 1) := by omega
    unfold fc1cInterpChain
    rw [dif_neg h_not_le1]
    let m : ℕ := V.length - 1
    let s_val : ℝ := max 0 (min (m : ℝ) ((m : ℝ) * u_val))
    let k_idx : ℕ := min (m - 1) (Int.floor s_val).toNat
    have hk_idx_lt : k_idx < V.length := by dsimp only [k_idx, m]; omega
    have hk_idx1_lt : k_idx + 1 < V.length := by dsimp only [k_idx, m]; omega
    change (1 - (s_val - (k_idx : ℝ))) • (V[k_idx]'hk_idx_lt) +
        (s_val - (k_idx : ℝ)) • (V[k_idx + 1]'hk_idx1_lt) =
      (((k + 1 : ℕ) : ℝ) - (m : ℝ) * u_val) • (V[k]'(by omega)) +
        ((m : ℝ) * u_val - (k : ℝ)) • (V[k + 1]'(by omega))
    have hk_le_m : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs_eq : s_val = (m : ℝ) * u_val := by
      dsimp only [s_val]
      rw [min_eq_right (le_trans hu_hi hk_le_m)]
      exact max_eq_right (le_trans hk_nonneg hu_lo)
    rcases lt_or_eq_of_le (hs_eq.symm ▸ hu_hi : s_val ≤ ((k + 1 : ℕ) : ℝ)) with hs_lt | hs_eq_k1
    · have hfl : Int.floor s_val = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · exact_mod_cast (hs_eq.symm ▸ hu_lo : (k : ℝ) ≤ s_val)
        · push_cast at hs_lt ⊢
          linarith
      have htoNat : (Int.floor s_val).toNat = k := by
        rw [hfl]
        rfl
      have hk_idx : k_idx = k := by
        dsimp only [k_idx, m] at *
        rw [htoNat]
        omega
      rw [hGetEq V k_idx k hk_idx_lt (by omega) hk_idx,
          hGetEq V (k_idx + 1) (k + 1) hk_idx1_lt (by omega) (by rw [hk_idx]),
          hk_idx, hs_eq]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · have hfl : Int.floor s_val = ((k + 1 : ℕ) : ℤ) := by
        rw [hs_eq_k1]
        exact_mod_cast Int.floor_intCast ((k + 1 : ℕ) : ℤ)
      have htoNat : (Int.floor s_val).toNat = k + 1 := by
        rw [hfl]
        rfl
      have hm_u : (m : ℝ) * u_val = ((k + 1 : ℕ) : ℝ) := hs_eq.symm.trans hs_eq_k1
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk : k + 1 ≤ m) with hk1_lt | hk1_eq
      · have hk_idx : k_idx = k + 1 := by
          dsimp only [k_idx, m] at *
          rw [htoNat]
          omega
        have hk_idx_r : (k_idx : ℝ) = ((k + 1 : ℕ) : ℝ) :=
          congrArg (Nat.cast (R := ℝ)) hk_idx
        rw [hGetEq V k_idx (k + 1) hk_idx_lt (by omega) hk_idx,
            hk_idx_r, hs_eq_k1, hm_u]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      · have hk_idx : k_idx = k := by
          dsimp only [k_idx, m] at *
          rw [htoNat]
          omega
        rw [hGetEq V k_idx k hk_idx_lt (by omega) hk_idx,
            hGetEq V (k_idx + 1) (k + 1) hk_idx1_lt (by omega) (by rw [hk_idx]),
            hk_idx, hs_eq_k1, hm_u]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring

  let L_bary := cut2shWeightedBaryMap M X_opp ε_col

  have hInterpMap : ∀ (U : List (Fin (fc1cSdCard M) → ℝ)) (s : ℝ),
      L_bary (fc1cInterpChain U s) = fc1cInterpChain (U.map L_bary) s := by
    intro U s
    by_cases hU1 : U.length ≤ 1
    · have hMap1 : (U.map L_bary).length ≤ 1 := by simp [hU1]
      unfold fc1cInterpChain
      rw [dif_pos hU1, dif_pos hMap1]
      cases U with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b tl2 => simp at hU1
    · have hMap1 : ¬ ((U.map L_bary).length ≤ 1) := by simp [hU1]
      unfold fc1cInterpChain
      rw [dif_neg hU1, dif_neg hMap1]
      dsimp only
      rw [map_add, map_smul, map_smul]
      have hlen_sub : (U.map L_bary).length - 1 = U.length - 1 := by simp
      set k1 : ℕ := min (U.length - 1 - 1)
        (Int.floor (max 0 (min ((U.length - 1 : ℕ) : ℝ) (((U.length - 1 : ℕ) : ℝ) * s)))).toNat
      set k2 : ℕ := min ((U.map L_bary).length - 1 - 1)
        (Int.floor (max 0 (min (((U.map L_bary).length - 1 : ℕ) : ℝ)
          ((((U.map L_bary).length - 1 : ℕ) : ℝ) * s)))).toNat
      have hk12 : k2 = k1 := by
        dsimp only [k1, k2]
        rw [hlen_sub]
      have h1 : (U.map L_bary)[k2]'(by omega) = L_bary (U[k1]'(by omega)) := by
        rw [List.getElem_map]
        exact congrArg L_bary (hGetEq U k2 k1 _ _ hk12)
      have h2 : (U.map L_bary)[k2 + 1]'(by omega) = L_bary (U[k1 + 1]'(by omega)) := by
        rw [List.getElem_map]
        exact congrArg L_bary (hGetEq U (k2 + 1) (k1 + 1) _ _ (by omega))
      rw [h1, h2]
      have hα_eq :
          max 0 (min (((U.map L_bary).length - 1 : ℕ) : ℝ)
            ((((U.map L_bary).length - 1 : ℕ) : ℝ) * s)) - (k2 : ℝ) =
          max 0 (min ((U.length - 1 : ℕ) : ℝ) (((U.length - 1 : ℕ) : ℝ) * s)) - (k1 : ℝ) := by
        rw [hlen_sub, hk12]
      rw [hα_eq]

  
  let e_u : Fin M.n → ℝ := Pi.single u (1 : ℝ)
  let b_e : Fin M.n → ℝ := simpBarycenter M.n {u, u₁}
  let b_f : Fin M.n → ℝ := simpBarycenter M.n {u, u₁, u₂}
  let b_last : Fin M.n → ℝ := cut2shWeightedBary M.n X_opp ε_col (rh.getLastD {u, u₁, u₂})
  let rimBarys : List (Fin M.n → ℝ) := rh.map (cut2shWeightedBary M.n X_opp ε_col)
  let m_len : ℕ := rh.length - 1
  have hm_pos : 1 ≤ m_len := by omega
  have hL_rh : rh.length - 1 < rh.length := by omega

  have hGetLastRh : rh.getLastD {u, u₁, u₂} = rh[rh.length - 1]'hL_rh := by
    have hne : rh ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne,
      List.getLast_eq_getElem]
    rfl

  have hRimBarysLast : cut2shWeightedBary M.n X_opp ε_col (rh[rh.length - 1]'hL_rh) = b_last := by
    dsimp only [b_last]
    rw [hGetLastRh]

  have hInterpRimOne : fc1cInterpChain rimBarys 1 = b_last := by
    have hlen_rb : 2 ≤ rimBarys.length := by simp [rimBarys, hrh_len]
    have hsub_rb : rimBarys.length - 1 = m_len := by simp [rimBarys, m_len]
    have hk_last : m_len - 1 < rimBarys.length - 1 := by omega
    have h1 := hInterpSeg rimBarys hlen_rb (m_len - 1) hk_last 1
      (by rw [hsub_rb]; exact_mod_cast (by omega : m_len - 1 ≤ m_len * 1))
      (by rw [hsub_rb]; exact_mod_cast (by omega : m_len * 1 ≤ m_len - 1 + 1))
    have hk1_eq : m_len - 1 + 1 = rh.length - 1 := by omega
    have hrb_end : rimBarys[m_len - 1 + 1]'(by omega) = b_last := by
      rw [List.getElem_map]
      have h_idx : rh[m_len - 1 + 1]'(by omega) = rh[rh.length - 1]'hL_rh :=
        hGetEq rh (m_len - 1 + 1) (rh.length - 1) _ hL_rh hk1_eq
      rw [h_idx, hRimBarysLast]
    rw [h1, hsub_rb, hrb_end]
    have hm1_cast : (m_len : ℝ) = ((m_len - 1 : ℕ) : ℝ) + 1 := by
      have hm1_nat : m_len = (m_len - 1) + 1 := by omega
      simpa using congrArg (Nat.cast (R := ℝ)) hm1_nat
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hm1_cast]
    push_cast
    ring

  let t₀ := Classical.choose (hrh_last hL_rh)
  have ht₀_spec := Classical.choose_spec (hrh_last hL_rh)
  have ht₀_mem : t₀ ∈ M.tets := ht₀_spec.1
  have ht₀_sub : ({u, u₁, u₂} : Finset (Fin M.n)) ⊆ zhTetFinset t₀ := ht₀_spec.2.1
  have hrh_last_t₀ : rh[rh.length - 1]'hL_rh = zhTetFinset t₀ := ht₀_spec.2.2
  have hu_t₀ : u ∈ zhTetFinset t₀ := ht₀_sub (by simp)

  let R_B : PolyCell3 := prismCell ++ [(BraidClosure.mkR3 0 (-1) 1, 0)]
  let A_B : R3 →ᵃ[ℝ] (Fin M.n → ℝ) :=
    { toFun := fun x => (1 - x 0 - x 1) • e_u + x 0 • b_e + (x 1 - x 2) • b_f + x 2 • b_last
      linear :=
        { toFun := fun v => (-v 0 - v 1) • e_u + v 0 • b_e + (v 1 - v 2) • b_f + v 2 • b_last
          map_add' := fun x y => by
            ext i
            simp only [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          map_smul' := fun r x => by
            ext i
            simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      map_vadd' := fun p v => by
        ext i
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring }

  have hSpec_B :
      polyCellSet R_B ⊆ pecsStdTriPrism3 0 1 ∧
      t₀ ∈ M.tets ∧
      u ∈ zhTetFinset t₀ ∧
      Set.EqOn F A_B (polyCellSet R_B) ∧
      (∀ x ∈ polyCellSet R_B, A_B x ∈ zhSimplexCarrier M.n (zhTetFinset t₀)) := by
    have hSub_B : polyCellSet R_B ⊆ pecsStdTriPrism3 0 1 := by
      intro x hx
      rw [← hPrismCellEq]
      exact ((hCellAppend _ _ x).mp hx).1
    refine ⟨hSub_B, ht₀_mem, hu_t₀, ?_, ?_⟩
    · intro x hx
      have hx_cut := ((hCellAppend _ _ x).mp hx).2 (BraidClosure.mkR3 0 (-1) 1, 0) (by simp)
      dsimp only at hx_cut
      rw [hInnerMk] at hx_cut
      have hx_21 : x 2 ≤ x 1 := by linarith
      change cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh Ψ_lid w_arc x = A_B x
      unfold cut2shSectorPrismEval
      dsimp only
      rw [if_pos hx_21]
      rfl
    · intro x hx
      obtain ⟨hx0, hx1, hx01, hx2a, _⟩ := hSub_B hx
      have hx_cut := ((hCellAppend _ _ x).mp hx).2 (BraidClosure.mkR3 0 (-1) 1, 0) (by simp)
      dsimp only at hx_cut
      rw [hInnerMk] at hx_cut
      have hx_21 : x 2 ≤ x 1 := by linarith
      have heu_t₀ : e_u ∈ zhSimplexCarrier M.n (zhTetFinset t₀) := hSingleSimp _ u hu_t₀
      have hbe_t₀ : b_e ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
        hBarySimp _ {u, u₁} ⟨u, by simp⟩ (Finset.Subset.trans (by intro z hz; simp at hz ⊢; tauto) ht₀_sub)
      have hbf_t₀ : b_f ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
        hBarySimp _ {u, u₁, u₂} ⟨u, by simp⟩ ht₀_sub
      have hblast_t₀ : b_last ∈ zhSimplexCarrier M.n (zhTetFinset t₀) := by
        rw [← hRimBarysLast, hrh_last_t₀]
        exact hWBarySimp _ (zhTetFinset t₀) ⟨u, hu_t₀⟩ Finset.Subset.rfl
      exact hComb4Simp (zhTetFinset t₀) e_u b_e b_f b_last
        (1 - x 0 - x 1) (x 0) (x 1 - x 2) (x 2)
        (by linarith) hx0 (by linarith) hx2a (by ring)
        heu_t₀ hbe_t₀ hbf_t₀ hblast_t₀

  let tk_of : Fin m_len → Fin M.n × Fin M.n × Fin M.n × Fin M.n := fun k =>
    Classical.choose (hrh_adj k.val (by omega))

  let R_Ak : Fin m_len → PolyCell3 := fun k =>
    prismCell ++
      [(BraidClosure.mkR3 0 1 (-1), 0),
       (BraidClosure.mkR3 (-1) (-1) 1, 0),
       (BraidClosure.mkR3 0 (-(m_len : ℝ)) (k.val : ℝ), 0),
       (BraidClosure.mkR3 0 (m_len : ℝ) (-(((k.val + 1 : ℕ) : ℝ))), 0)]

  let A_Ak : Fin m_len → R3 →ᵃ[ℝ] (Fin M.n → ℝ) := fun k =>
    let bk0 := cut2shWeightedBary M.n X_opp ε_col (rh[k.val]'(by omega))
    let bk1 := cut2shWeightedBary M.n X_opp ε_col (rh[k.val + 1]'(by omega))
    { toFun := fun x =>
        (1 - x 0 - x 1) • e_u +
        (x 0 + x 1 - x 2) • b_e +
        ((((k.val + 1 : ℕ) : ℝ) * x 2 - (m_len : ℝ) * x 1)) • bk0 +
        (((m_len : ℝ) * x 1 - (k.val : ℝ) * x 2)) • bk1
      linear :=
        { toFun := fun v =>
            (-v 0 - v 1) • e_u +
            (v 0 + v 1 - v 2) • b_e +
            ((((k.val + 1 : ℕ) : ℝ) * v 2 - (m_len : ℝ) * v 1)) • bk0 +
            (((m_len : ℝ) * v 1 - (k.val : ℝ) * v 2)) • bk1
          map_add' := fun x y => by
            ext i
            simp only [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          map_smul' := fun r x => by
            ext i
            simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      map_vadd' := fun p v => by
        ext i
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring }

  have hSpec_Ak : ∀ k : Fin m_len,
      polyCellSet (R_Ak k) ⊆ pecsStdTriPrism3 0 1 ∧
      tk_of k ∈ M.tets ∧
      u ∈ zhTetFinset (tk_of k) ∧
      Set.EqOn F (A_Ak k) (polyCellSet (R_Ak k)) ∧
      (∀ x ∈ polyCellSet (R_Ak k), A_Ak k x ∈ zhSimplexCarrier M.n (zhTetFinset (tk_of k))) := by
    intro k
    have hk_lt : k.val + 1 < rh.length := by omega
    have htk_spec := Classical.choose_spec (hrh_adj k.val hk_lt)
    have htk_mem : tk_of k ∈ M.tets := htk_spec.1
    obtain ⟨w_k, _, hw_ssub, hpair_eq⟩ := htk_spec.2
    have he_sub_tk : ({u, u₁} : Finset (Fin M.n)) ⊆ zhTetFinset (tk_of k) :=
      Finset.Subset.trans (Finset.subset_insert w_k {u, u₁}) hw_ssub.1
    have hu_tk : u ∈ zhTetFinset (tk_of k) := he_sub_tk (by simp)
    have hrhk0_sub : rh[k.val]'(Nat.lt_of_succ_lt hk_lt) ⊆ zhTetFinset (tk_of k) := by
      have hm : rh[k.val]'(Nat.lt_of_succ_lt hk_lt) ∈
          ({insert w_k ({u, u₁} : Finset (Fin M.n)), zhTetFinset (tk_of k)} : Finset _) := by
        rw [← hpair_eq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hEq | hEq
      · rw [hEq]; exact hw_ssub.1
      · rw [hEq]
    have hrhk1_sub : rh[k.val + 1]'hk_lt ⊆ zhTetFinset (tk_of k) := by
      have hm : rh[k.val + 1]'hk_lt ∈
          ({insert w_k ({u, u₁} : Finset (Fin M.n)), zhTetFinset (tk_of k)} : Finset _) := by
        rw [← hpair_eq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hEq | hEq
      · rw [hEq]; exact hw_ssub.1
      · rw [hEq]
    have hSub_Ak : polyCellSet (R_Ak k) ⊆ pecsStdTriPrism3 0 1 := by
      intro x hx
      rw [← hPrismCellEq]
      exact ((hCellAppend _ _ x).mp hx).1
    have hIneqs_Ak : ∀ x ∈ polyCellSet (R_Ak k),
        x 1 ≤ x 2 ∧
        x 2 ≤ x 0 + x 1 ∧
        (k.val : ℝ) * x 2 ≤ (m_len : ℝ) * x 1 ∧
        (m_len : ℝ) * x 1 ≤ ((k.val + 1 : ℕ) : ℝ) * x 2 := by
      intro x hx
      have hxR := ((hCellAppend _ _ x).mp hx).2
      have c1 := hxR (BraidClosure.mkR3 0 1 (-1), 0) (by simp)
      have c2 := hxR (BraidClosure.mkR3 (-1) (-1) 1, 0) (by simp)
      have c3 := hxR (BraidClosure.mkR3 0 (-(m_len : ℝ)) (k.val : ℝ), 0) (by simp)
      have c4 := hxR (BraidClosure.mkR3 0 (m_len : ℝ) (-(((k.val + 1 : ℕ) : ℝ))), 0) (by simp)
      dsimp only at c1 c2 c3 c4
      rw [hInnerMk] at c1 c2 c3 c4
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨hSub_Ak, htk_mem, hu_tk, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx0, hx1, hx01, hx2a, _⟩ := hSub_Ak hx
      obtain ⟨hx12, hx2_sum, hkx, hmx⟩ := hIneqs_Ak x hx
      change cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh Ψ_lid w_arc x = A_Ak k x
      unfold cut2shSectorPrismEval
      dsimp only
      rcases lt_or_eq_of_le hx12 with hlt12 | heq12
      · have hnot21 : ¬ (x 2 ≤ x 1) := not_le.mpr hlt12
        have hx2_pos : 0 < x 2 := lt_of_le_of_lt hx1 hlt12
        rw [if_neg hnot21, if_pos hx2_sum]
        have hu_lo : (k.val : ℝ) ≤ ((rimBarys.length - 1 : ℕ) : ℝ) * (x 1 / x 2) := by
          have hsub : rimBarys.length - 1 = m_len := by simp [rimBarys, m_len]
          rw [hsub]
          have hmul : (k.val : ℝ) * x 2 ≤ ((m_len : ℝ) * (x 1 / x 2)) * x 2 := by
            have hcancel : ((m_len : ℝ) * (x 1 / x 2)) * x 2 = (m_len : ℝ) * x 1 := by
              field_simp [hx2_pos.ne']
            rw [hcancel]
            exact hkx
          exact le_of_mul_le_mul_right hmul hx2_pos
        have hu_hi : ((rimBarys.length - 1 : ℕ) : ℝ) * (x 1 / x 2) ≤ ((k.val + 1 : ℕ) : ℝ) := by
          have hsub : rimBarys.length - 1 = m_len := by simp [rimBarys, m_len]
          rw [hsub]
          have hmul : ((m_len : ℝ) * (x 1 / x 2)) * x 2 ≤ ((k.val + 1 : ℕ) : ℝ) * x 2 := by
            have hcancel : ((m_len : ℝ) * (x 1 / x 2)) * x 2 = (m_len : ℝ) * x 1 := by
              field_simp [hx2_pos.ne']
            rw [hcancel]
            exact hmx
          exact le_of_mul_le_mul_right hmul hx2_pos
        have hlen_rb : 2 ≤ rimBarys.length := by simp [rimBarys, hrh_len]
        have hk_rb : k.val < rimBarys.length - 1 := by
          simpa [rimBarys, m_len] using k.isLt
        have hSeg := hInterpSeg rimBarys hlen_rb k.val hk_rb (x 1 / x 2) hu_lo hu_hi
        have hsub_rb : rimBarys.length - 1 = m_len := by simp [rimBarys, m_len]
        have hrb0 : rimBarys[k.val]'(by omega) =
            cut2shWeightedBary M.n X_opp ε_col (rh[k.val]'(by omega)) := by
          simp [rimBarys]
        have hrb1 : rimBarys[k.val + 1]'(by omega) =
            cut2shWeightedBary M.n X_opp ε_col (rh[k.val + 1]'(by omega)) := by
          simp [rimBarys]
        change (1 - x 0 - x 1) • e_u + (x 0 + x 1 - x 2) • b_e +
          x 2 • fc1cInterpChain rimBarys (x 1 / x 2) = A_Ak k x
        rw [hSeg, hsub_rb, hrb0, hrb1]
        have hxc : x 2 * ((m_len : ℝ) * (x 1 / x 2)) = (m_len : ℝ) * x 1 := by
          field_simp [hx2_pos.ne']
        have hxc1 : x 2 * (((k.val + 1 : ℕ) : ℝ) - (m_len : ℝ) * (x 1 / x 2)) =
            ((k.val + 1 : ℕ) : ℝ) * x 2 - (m_len : ℝ) * x 1 := by
          rw [mul_sub, hxc]; ring
        have hxc2 : x 2 * ((m_len : ℝ) * (x 1 / x 2) - (k.val : ℝ)) =
            (m_len : ℝ) * x 1 - (k.val : ℝ) * x 2 := by
          rw [mul_sub, hxc]; ring
        rw [smul_add, smul_smul, smul_smul, hxc1, hxc2]
        dsimp only [A_Ak, AffineMap.coe_mk]
        abel
      · have h21 : x 2 ≤ x 1 := by linarith
        rw [if_pos h21]
        change (1 - x 0 - x 1) • e_u + x 0 • b_e + (x 1 - x 2) • b_f + x 2 • b_last = A_Ak k x
        dsimp only [A_Ak, AffineMap.coe_mk]
        rcases lt_or_eq_of_le hx2a with hx2_pos | hx2_zero
        · have hm_le : (m_len : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) :=
            le_of_mul_le_mul_right (by rwa [heq12] at hmx) hx2_pos
          have hm_nat : m_len ≤ k.val + 1 := Nat.cast_le.mp hm_le
          have hk1_eq_m : k.val + 1 = m_len := by omega
          have hm_real : (m_len : ℝ) = ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast hk1_eq_m.symm
          have hbk1_eq : cut2shWeightedBary M.n X_opp ε_col (rh[k.val + 1]'(by omega)) = b_last := by
            have hidx : rh[k.val + 1]'(by omega) = rh[rh.length - 1]'hL_rh :=
              hGetEq rh (k.val + 1) (rh.length - 1) _ hL_rh hk1_eq_m
            rw [hidx, hRimBarysLast]
          rw [hbk1_eq, hm_real, heq12]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        · have hx2z : x 2 = 0 := hx2_zero.symm
          have hx1z : x 1 = 0 := heq12.trans hx2z
          rw [hx1z, hx2z]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
    · intro x hx
      obtain ⟨hx0, hx1, hx01, _, _⟩ := hSub_Ak hx
      obtain ⟨_, hx2_sum, hkx, hmx⟩ := hIneqs_Ak x hx
      have heu_tk : e_u ∈ zhSimplexCarrier M.n (zhTetFinset (tk_of k)) :=
        hSingleSimp _ u hu_tk
      have hbe_tk : b_e ∈ zhSimplexCarrier M.n (zhTetFinset (tk_of k)) :=
        hBarySimp _ {u, u₁} ⟨u, by simp⟩ he_sub_tk
      have hne0 : (rh[k.val]'(Nat.lt_of_succ_lt hk_lt)).Nonempty :=
        ⟨u, (hrh_s _ (List.getElem_mem _)).2.1 (by simp)⟩
      have hne1 : (rh[k.val + 1]'hk_lt).Nonempty :=
        ⟨u, (hrh_s _ (List.getElem_mem _)).2.1 (by simp)⟩
      have hbk0_tk := hWBarySimp _ _ hne0 hrhk0_sub
      have hbk1_tk := hWBarySimp _ _ hne1 hrhk1_sub
      exact hComb4Simp (zhTetFinset (tk_of k))
        e_u b_e
        (cut2shWeightedBary M.n X_opp ε_col (rh[k.val]'(by omega)))
        (cut2shWeightedBary M.n X_opp ε_col (rh[k.val + 1]'(by omega)))
        (1 - x 0 - x 1) (x 0 + x 1 - x 2)
        (((k.val + 1 : ℕ) : ℝ) * x 2 - (m_len : ℝ) * x 1)
        ((m_len : ℝ) * x 1 - (k.val : ℝ) * x 2)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by push_cast; ring)
        heu_tk hbe_tk hbk0_tk hbk1_tk

  let pieces_outer : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin M.n → ℝ)) ×
      (Fin M.n × Fin M.n × Fin M.n × Fin M.n)) :=
    (R_B, A_B, t₀) :: (List.finRange m_len).map (fun k => (R_Ak k, A_Ak k, tk_of k))

  have hOuter_spec : ∀ pc ∈ pieces_outer,
      polyCellSet pc.1 ⊆ pecsStdTriPrism3 0 1 ∧
      pc.2.2 ∈ M.tets ∧
      u ∈ zhTetFinset pc.2.2 ∧
      Set.EqOn F pc.2.1 (polyCellSet pc.1) ∧
      (∀ x ∈ polyCellSet pc.1, pc.2.1 x ∈ zhSimplexCarrier M.n (zhTetFinset pc.2.2)) := by
    intro pc hpc
    simp only [pieces_outer, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hpc
    rcases hpc with rfl | ⟨k, rfl⟩
    · exact hSpec_B
    · exact hSpec_Ak k

  have hOuter_cov : ∀ x ∈ pecsStdTriPrism3 0 1, x 2 ≤ x 0 + x 1 →
      ∃ pc ∈ pieces_outer, x ∈ polyCellSet pc.1 := by
    intro x hx hx2_sum
    have hx_prism : x ∈ polyCellSet prismCell := by rwa [hPrismCellEq]
    by_cases hx21 : x 2 ≤ x 1
    · refine ⟨(R_B, A_B, t₀), List.mem_cons_self, (hCellAppend _ _ x).mpr ⟨hx_prism, ?_⟩⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      dsimp only
      rw [hInnerMk]
      linarith
    · have hlt12 : x 1 < x 2 := not_le.mp hx21
      have hx2_pos : 0 < x 2 := lt_of_le_of_lt hx.2.1 hlt12
      let s_val : ℝ := (m_len : ℝ) * (x 1 / x 2)
      have hm_rpos : (0 : ℝ) < (m_len : ℝ) := Nat.cast_pos.mpr hm_pos
      have hs_nonneg : 0 ≤ s_val := mul_nonneg hm_rpos.le (div_nonneg hx.2.1 hx2_pos.le)
      have hs_lt_m : s_val < (m_len : ℝ) := by
        have hdiv_lt : x 1 / x 2 < 1 := (div_lt_one hx2_pos).mpr hlt12
        dsimp only [s_val]
        nlinarith
      let k_nat : ℕ := (Int.floor s_val).toNat
      have hfl_nonneg : 0 ≤ Int.floor s_val := Int.floor_nonneg.mpr hs_nonneg
      have hk_int : (k_nat : ℤ) = Int.floor s_val := Int.toNat_of_nonneg hfl_nonneg
      have hk_real : (k_nat : ℝ) = (Int.floor s_val : ℝ) := by exact_mod_cast hk_int
      have hk_le_s : (k_nat : ℝ) ≤ s_val := by
        rw [hk_real]
        exact Int.floor_le s_val
      have hs_lt_k1 : s_val < ((k_nat + 1 : ℕ) : ℝ) := by
        push_cast
        rw [hk_real]
        exact Int.lt_floor_add_one s_val
      have hk_lt_m : k_nat < m_len := by
        have hkr_lt : (k_nat : ℝ) < (m_len : ℝ) := lt_of_le_of_lt hk_le_s hs_lt_m
        exact Nat.cast_lt.mp hkr_lt
      let k_fin : Fin m_len := ⟨k_nat, hk_lt_m⟩
      have hkx : (k_fin.val : ℝ) * x 2 ≤ (m_len : ℝ) * x 1 := by
        have hmul := mul_le_mul_of_nonneg_right hk_le_s hx2_pos.le
        have hc : s_val * x 2 = (m_len : ℝ) * x 1 := by
          dsimp only [s_val]
          field_simp [hx2_pos.ne']
        rw [hc] at hmul
        exact hmul
      have hmx : (m_len : ℝ) * x 1 ≤ ((k_fin.val + 1 : ℕ) : ℝ) * x 2 := by
        have hmul := mul_le_mul_of_nonneg_right hs_lt_k1.le hx2_pos.le
        have hc : s_val * x 2 = (m_len : ℝ) * x 1 := by
          dsimp only [s_val]
          field_simp [hx2_pos.ne']
        rw [hc] at hmul
        exact hmul
      refine ⟨(R_Ak k_fin, A_Ak k_fin, tk_of k_fin), ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k_fin, List.mem_finRange k_fin, rfl⟩)
      · refine (hCellAppend _ _ x).mpr ⟨hx_prism, fun p hp => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> (dsimp only; rw [hInnerMk]; linarith)

  
  let lam1 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ → ℝ :=
    fun T w τ => det2D (w - τ • T.1) (T.2.2 - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)
  let lam2 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ → ℝ :=
    fun T w τ => det2D (T.2.1 - T.1) (w - τ • T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)
  let lam0 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ → ℝ :=
    fun T w τ => τ - lam1 T w τ - lam2 T w τ

  have hCramerRecon : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ (w : ℝ × ℝ) (τ : ℝ),
        lam0 T w τ • T.1 + lam1 T w τ • T.2.1 + lam2 T w τ • T.2.2 = w := by
    intro T hD w τ
    have hD_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := hD.ne'
    ext <;>
    · dsimp only [lam0, lam1, lam2]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hD_ne]
      dsimp only [det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

  have hCramerDir1 : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ p ∈ triHull2D T, ∀ τ : ℝ, 0 ≤ τ →
        0 ≤ lam0 T (τ • p) τ ∧ 0 ≤ lam1 T (τ • p) τ ∧ 0 ≤ lam2 T (τ • p) τ := by
    intro T hD p hp τ hτ
    have hD_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := hD.ne'
    let S_T : Set (ℝ × ℝ) := {q | 0 ≤ lam0 T q 1 ∧ 0 ≤ lam1 T q 1 ∧ 0 ≤ lam2 T q 1}
    have hConv_ST : Convex ℝ S_T := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      have h1 : lam1 T (a • q₁ + b • q₂) 1 = a * lam1 T q₁ 1 + b * lam1 T q₂ 1 := by
        dsimp only [lam1]
        field_simp [hD_ne]
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc
          ((a * q₁.1 + b * q₂.1 - 1 * T.1.1) * (T.2.2.2 - T.1.2) -
              (a * q₁.2 + b * q₂.2 - 1 * T.1.2) * (T.2.2.1 - T.1.1))
            = ((a * q₁.1 + b * q₂.1 - (a + b) * T.1.1) * (T.2.2.2 - T.1.2) -
                (a * q₁.2 + b * q₂.2 - (a + b) * T.1.2) * (T.2.2.1 - T.1.1)) := by rw [hab]
          _ = a * ((q₁.1 - 1 * T.1.1) * (T.2.2.2 - T.1.2) - (q₁.2 - 1 * T.1.2) * (T.2.2.1 - T.1.1)) +
              b * ((q₂.1 - 1 * T.1.1) * (T.2.2.2 - T.1.2) - (q₂.2 - 1 * T.1.2) * (T.2.2.1 - T.1.1)) := by
                ring
      have h2 : lam2 T (a • q₁ + b • q₂) 1 = a * lam2 T q₁ 1 + b * lam2 T q₂ 1 := by
        dsimp only [lam2]
        field_simp [hD_ne]
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc
          ((T.2.1.1 - T.1.1) * (a * q₁.2 + b * q₂.2 - 1 * T.1.2) -
              (T.2.1.2 - T.1.2) * (a * q₁.1 + b * q₂.1 - 1 * T.1.1))
            = ((T.2.1.1 - T.1.1) * (a * q₁.2 + b * q₂.2 - (a + b) * T.1.2) -
                (T.2.1.2 - T.1.2) * (a * q₁.1 + b * q₂.1 - (a + b) * T.1.1)) := by rw [hab]
          _ = a * ((T.2.1.1 - T.1.1) * (q₁.2 - 1 * T.1.2) - (T.2.1.2 - T.1.2) * (q₁.1 - 1 * T.1.1)) +
              b * ((T.2.1.1 - T.1.1) * (q₂.2 - 1 * T.1.2) - (T.2.1.2 - T.1.2) * (q₂.1 - 1 * T.1.1)) := by
                ring
      have h0 : lam0 T (a • q₁ + b • q₂) 1 = a * lam0 T q₁ 1 + b * lam0 T q₂ 1 := by
        dsimp only [lam0]
        rw [h1, h2]
        calc
          1 - (a * lam1 T q₁ 1 + b * lam1 T q₂ 1) - (a * lam2 T q₁ 1 + b * lam2 T q₂ 1)
            = (a + b) - (a * lam1 T q₁ 1 + b * lam1 T q₂ 1) - (a * lam2 T q₁ 1 + b * lam2 T q₂ 1) := by
                rw [hab]
          _ = a * (1 - lam1 T q₁ 1 - lam2 T q₁ 1) + b * (1 - lam1 T q₂ 1 - lam2 T q₂ 1) := by ring
      exact ⟨h0 ▸ add_nonneg (mul_nonneg ha hq₁.1) (mul_nonneg hb hq₂.1),
             h1 ▸ add_nonneg (mul_nonneg ha hq₁.2.1) (mul_nonneg hb hq₂.2.1),
             h2 ▸ add_nonneg (mul_nonneg ha hq₁.2.2) (mul_nonneg hb hq₂.2.2)⟩
    have hVerts_ST : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S_T := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [lam0, lam1, lam2, det2D]; simp; try norm_num)
      · have h1_eq : lam1 T T.2.1 1 = 1 := by
          dsimp only [lam1]
          rw [one_smul]
          exact div_self hD_ne
        have h2_eq : lam2 T T.2.1 1 = 0 := by
          have hdet0 : det2D (T.2.1 - T.1) (T.2.1 - T.1) = 0 := by
            dsimp only [det2D]; ring
          dsimp only [lam2]
          rw [one_smul, hdet0, zero_div]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [lam0]; rw [h1_eq, h2_eq]; norm_num
        · rw [h1_eq]; norm_num
        · rw [h2_eq]
      · have h1_eq : lam1 T T.2.2 1 = 0 := by
          have hdet0 : det2D (T.2.2 - T.1) (T.2.2 - T.1) = 0 := by
            dsimp only [det2D]; ring
          dsimp only [lam1]
          rw [one_smul, hdet0, zero_div]
        have h2_eq : lam2 T T.2.2 1 = 1 := by
          dsimp only [lam2]
          rw [one_smul]
          exact div_self hD_ne
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [lam0]; rw [h1_eq, h2_eq]; norm_num
        · rw [h1_eq]
        · rw [h2_eq]; norm_num
    have hp_ST : p ∈ S_T := convexHull_min hVerts_ST hConv_ST hp
    have hHom1 : lam1 T (τ • p) τ = τ * lam1 T p 1 := by
      dsimp only [lam1]
      field_simp [hD_ne]
      dsimp only [det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hHom2 : lam2 T (τ • p) τ = τ * lam2 T p 1 := by
      dsimp only [lam2]
      field_simp [hD_ne]
      dsimp only [det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hHom0 : lam0 T (τ • p) τ = τ * lam0 T p 1 := by
      dsimp only [lam0]
      rw [hHom1, hHom2]
      ring
    exact ⟨hHom0 ▸ mul_nonneg hτ hp_ST.1,
           hHom1 ▸ mul_nonneg hτ hp_ST.2.1,
           hHom2 ▸ mul_nonneg hτ hp_ST.2.2⟩

  have hCramerDir2 : ∀ T ∈ sqTris, ∀ (w : ℝ × ℝ) (τ : ℝ),
      0 < τ → 0 ≤ lam0 T w τ → 0 ≤ lam1 T w τ → 0 ≤ lam2 T w τ →
      (1 / τ) • w ∈ triHull2D T ∧
      τ • Ψ_lid ((1 / τ) • w) =
        lam0 T w τ • Ψ_lid T.1 + lam1 T w τ • Ψ_lid T.2.1 + lam2 T w τ • Ψ_lid T.2.2 := by
    intro T hT w τ hτ hl0 hl1 hl2
    have hD : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSqTri.1 T hT
    let c₀ : ℝ := lam0 T w τ / τ
    let c₁ : ℝ := lam1 T w τ / τ
    let c₂ : ℝ := lam2 T w τ / τ
    have hc₀ : 0 ≤ c₀ := div_nonneg hl0 hτ.le
    have hc₁ : 0 ≤ c₁ := div_nonneg hl1 hτ.le
    have hc₂ : 0 ≤ c₂ := div_nonneg hl2 hτ.le
    have hcsum : c₀ + c₁ + c₂ = 1 := by
      dsimp only [c₀, c₁, c₂, lam0]
      field_simp [hτ.ne']
      ring
    have hcomb_p : c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2 = (1 / τ) • w := by
      rw [← hCramerRecon T hD w τ]
      ext <;>
      · dsimp only [c₀, c₁, c₂]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hτ.ne']
    have hP0 : T.1 ∈ triHull2D T := subset_convexHull ℝ {T.1, T.2.1, T.2.2} (by simp)
    have hP1 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ {T.1, T.2.1, T.2.2} (by simp)
    have hP2 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ {T.1, T.2.1, T.2.2} (by simp)
    have hp_mem : (1 / τ) • w ∈ triHull2D T := by
      rw [← hcomb_p]
      have hmem_sum := (convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))).sum_mem
        (t := (Finset.univ : Finset (Fin 3)))
        (w := ![c₀, c₁, c₂]) (z := ![T.1, T.2.1, T.2.2])
        (fun r _ => by fin_cases r <;> assumption)
        (by rw [Fin.sum_univ_three]; exact hcsum)
        (fun r _ => by fin_cases r <;> assumption)
      have h0_v : (![c₀, c₁, c₂] : Fin 3 → ℝ) 0 = c₀ := rfl
      have h1_v : (![c₀, c₁, c₂] : Fin 3 → ℝ) 1 = c₁ := rfl
      have h2_v : (![c₀, c₁, c₂] : Fin 3 → ℝ) 2 = c₂ := rfl
      have h0_z : (![T.1, T.2.1, T.2.2] : Fin 3 → ℝ × ℝ) 0 = T.1 := rfl
      have h1_z : (![T.1, T.2.1, T.2.2] : Fin 3 → ℝ × ℝ) 1 = T.2.1 := rfl
      have h2_z : (![T.1, T.2.1, T.2.2] : Fin 3 → ℝ × ℝ) 2 = T.2.2 := rfl
      rw [Fin.sum_univ_three, h0_v, h1_v, h2_v, h0_z, h1_z, h2_z] at hmem_sum
      exact hmem_sum
    refine ⟨hp_mem, ?_⟩
    obtain ⟨⟨A_T, hEq_AT⟩, _⟩ := hΦ_tris T hT
    let B_T : (ℝ × ℝ) →ᵃ[ℝ] (Fin M.n → ℝ) := L_bary.toAffineMap.comp A_T
    have hEq_BT : ∀ q ∈ triHull2D T, Ψ_lid q = B_T q := by
      intro q hq
      change L_bary (Φ q) = L_bary (A_T q)
      rw [hEq_AT hq]
    have hvadd : ∀ q : ℝ × ℝ, B_T q = B_T.linear q + B_T 0 := by
      intro q
      simpa [vadd_eq_add] using B_T.map_vadd 0 q
    rw [hEq_BT _ hp_mem, hEq_BT _ hP0, hEq_BT _ hP1, hEq_BT _ hP2, ← hcomb_p]
    rw [hvadd, hvadd T.1, hvadd T.2.1, hvadd T.2.2,
        map_add, map_add, map_smul, map_smul, map_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc_mul : τ * c₀ = lam0 T w τ ∧ τ * c₁ = lam1 T w τ ∧ τ * c₂ = lam2 T w τ := by
      dsimp only [c₀, c₁, c₂]
      exact ⟨mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hτ.ne'⟩
    calc τ * (c₀ * B_T.linear T.1 i + c₁ * B_T.linear T.2.1 i + c₂ * B_T.linear T.2.2 i + B_T 0 i)
        = τ * (c₀ * B_T.linear T.1 i + c₁ * B_T.linear T.2.1 i + c₂ * B_T.linear T.2.2 i +
            1 * B_T 0 i) := by ring
      _ = τ * (c₀ * B_T.linear T.1 i + c₁ * B_T.linear T.2.1 i + c₂ * B_T.linear T.2.2 i +
            (c₀ + c₁ + c₂) * B_T 0 i) := by rw [← hcsum]
      _ = (τ * c₀) * (B_T.linear T.1 i + B_T 0 i) +
          (τ * c₁) * (B_T.linear T.2.1 i + B_T 0 i) +
          (τ * c₂) * (B_T.linear T.2.2 i + B_T 0 i) := by ring
      _ = lam0 T w τ * (B_T.linear T.1 i + B_T 0 i) +
          lam1 T w τ * (B_T.linear T.2.1 i + B_T 0 i) +
          lam2 T w τ * (B_T.linear T.2.2 i + B_T 0 i) := by
        rw [hc_mul.1, hc_mul.2.1, hc_mul.2.2]

  
  have hPsiArc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Ψ_lid (w_arc s) = fc1cInterpChain rimBarys s := by
    intro s hs
    have hs_mem : ∀ r_s ∈ rh, r_s ∈ fc1cSdFinset M := fun r_s hr_s => (hrh_s r_s hr_s).1
    change L_bary (Φ (w_arc s)) = fc1cInterpChain rimBarys s
    rw [hw_eval hs_mem s hs, hInterpMap]
    congr 1
    refine List.ext_getElem (by simp [rimBarys]) (fun i hi₁ hi₂ => ?_)
    rw [List.getElem_map, List.getElem_ofFn]
    have hi_rh : i < rh.length := by simpa [rimBarys] using hi₂
    set j₀ : Fin (fc1cSdCard M) := fc1cSdEquiv M ⟨rh[i]'hi_rh, hs_mem _ (List.getElem_mem hi_rh)⟩
    change (∑ j : Fin (fc1cSdCard M),
      (Pi.single j₀ (1 : ℝ) : Fin (fc1cSdCard M) → ℝ) j •
        cut2shWeightedBary M.n X_opp ε_col ((fc1cSdEquiv M).symm j).1) =
      rimBarys[i]'hi₂
    rw [Finset.sum_eq_single j₀]
    · simp only [Pi.single_eq_same, one_smul, j₀, Equiv.symm_apply_apply]
      simp [rimBarys]
    · intro b _ hb
      have hb0 : (Pi.single j₀ (1 : ℝ) : Fin (fc1cSdCard M) → ℝ) b = 0 := by
        simp [Pi.single_apply, hb]
      rw [hb0, zero_smul]
    · intro hj₀
      exact absurd (Finset.mem_univ j₀) hj₀

  
  have hTetOfTri : ∀ T ∈ sqTris,
      ∃ t'_T ∈ M.tets,
        u ∈ zhTetFinset t'_T ∧
        ∀ p ∈ triHull2D T, Ψ_lid p ∈ zhSimplexCarrier M.n (zhTetFinset t'_T) := by
    intro T hT
    obtain ⟨_, ⟨f_lid, hf_lid, hΦ_sub⟩⟩ := hΦ_tris T hT
    rcases List.mem_map.mp hf_lid with ⟨⟨fl, hfl⟩, _, hf_eq⟩
    obtain ⟨hfl_prod, ⟨_, hu_fl1, _, hfl12, hfl23, ⟨t'_T, ht'_T, hfl3_eq⟩⟩⟩ :=
      Finset.mem_filter.mp hfl
    have hu_fl2 : u ∈ fl.2.1 := hfl12.1 hu_fl1
    have hu_fl3 : u ∈ fl.2.2 := hfl23.1 hu_fl2
    have hu_t'T : u ∈ zhTetFinset t'_T := hfl3_eq ▸ hu_fl3
    have hVertIn : ∀ j ∈ f_lid,
        cut2shWeightedBary M.n X_opp ε_col ((fc1cSdEquiv M).symm j).1 ∈
          zhSimplexCarrier M.n (zhTetFinset t'_T) := by
      intro j hj
      rw [← hf_eq] at hj
      dsimp only at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rw [Equiv.symm_apply_apply]
        exact hWBarySimp _ fl.1 ⟨u, hu_fl1⟩
          (hfl3_eq ▸ Finset.Subset.trans hfl12.1 hfl23.1)
      · rw [Equiv.symm_apply_apply]
        exact hWBarySimp _ fl.2.1 ⟨u, hu_fl2⟩ (hfl3_eq ▸ hfl23.1)
      · rw [Equiv.symm_apply_apply]
        exact hWBarySimp _ fl.2.2 ⟨u, hu_fl3⟩ (hfl3_eq ▸ Finset.Subset.rfl)
    refine ⟨t'_T, ht'_T, hu_t'T, fun p hp => ?_⟩
    have hy : Φ p ∈ simplexCarrier (fc1cSdCard M) f_lid := hΦ_sub (Set.mem_image_of_mem Φ hp)
    have hsum_flid : ∑ j ∈ f_lid, Φ p j = 1 := by
      have h_eq := Finset.sum_subset (Finset.subset_univ f_lid) (fun j _ hj => hy.2.2 j hj)
      rwa [hy.2.1] at h_eq
    have hmap_eq : Ψ_lid p =
        ∑ j ∈ f_lid, Φ p j • cut2shWeightedBary M.n X_opp ε_col ((fc1cSdEquiv M).symm j).1 := by
      change (∑ j : Fin (fc1cSdCard M),
        Φ p j • cut2shWeightedBary M.n X_opp ε_col ((fc1cSdEquiv M).symm j).1) = _
      exact (Finset.sum_subset (Finset.subset_univ f_lid)
        (fun j _ hj => by simp [hy.2.2 j hj])).symm
    rw [hmap_eq]
    exact (hConvSimp (zhTetFinset t'_T)).sum_mem
      (fun j _ => hy.1 j) hsum_flid (fun j hj => hVertIn j hj)

  
  obtain ⟨pts, hpts_len, hpts0, hptsL, hpts_lt, hAB⟩ := hw_pa
  let n_pts : ℕ := pts.length - 1
  have hn_pts_pos : 1 ≤ n_pts := by omega

  have hpts_mono : ∀ (i j : ℕ) (hj : j < pts.length) (hi : i ≤ j),
      pts[i]'(Nat.lt_of_le_of_lt hi hj) ≤ pts[j]'hj := by
    intro i j
    induction j with
    | zero =>
      intro hj hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact le_rfl
    | succ j ih =>
      intro hj hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.lt_of_succ_lt hj) (Nat.lt_succ_iff.mp hlt))
          (le_of_lt (hpts_lt j hj))

  have hpts_in_Icc : ∀ j : Fin n_pts,
      0 ≤ pts[j.val]'(by omega) ∧ pts[j.val + 1]'(by omega) ≤ 1 := by
    intro j
    have h0 : 0 < pts.length := by omega
    have hL : pts.length - 1 < pts.length := by omega
    refine ⟨?_, ?_⟩
    · rw [← hpts0 h0]
      exact hpts_mono 0 j.val (by omega) (Nat.zero_le _)
    · rw [← hptsL hL]
      exact hpts_mono (j.val + 1) (pts.length - 1) hL (by omega)

  have hpts_cov : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ j : Fin n_pts,
        s ∈ Set.Icc (pts[j.val]'(by omega)) (pts[j.val + 1]'(by omega)) := by
    have hAux : ∀ (K : ℕ) (hK : K < pts.length), 1 ≤ K →
        ∀ s : ℝ, 0 ≤ s → s ≤ pts[K]'hK →
        ∃ (j : ℕ) (hj : j < K),
          s ∈ Set.Icc (pts[j]'(by omega)) (pts[j + 1]'(by omega)) := by
      intro K
      induction K with
      | zero =>
        intro _ h1
        omega
      | succ K ih =>
        intro hK1 _ s hs0 hsK1
        cases K with
        | zero =>
          refine ⟨0, Nat.zero_lt_one, ?_, hsK1⟩
          rw [hpts0 (by omega)]
          exact hs0
        | succ K' =>
          rcases le_total s (pts[K' + 1]'(by omega)) with hle | hge
          · obtain ⟨j, hj, hmem⟩ := ih (Nat.lt_of_succ_lt hK1) (by omega) s hs0 hle
            exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
          · exact ⟨K' + 1, Nat.lt_succ_self _, hge, hsK1⟩
    intro s hs
    have hL : n_pts < pts.length := by omega
    have hsL : s ≤ pts[n_pts]'hL := by
      have h1 : pts[n_pts]'hL = 1 := hptsL hL
      rw [h1]
      exact hs.2
    obtain ⟨j, hj, hmem⟩ := hAux n_pts hL hn_pts_pos s hs.1 hsL
    exact ⟨⟨j, hj⟩, hmem⟩

  let Aj_of : Fin n_pts → ℝ × ℝ := fun j =>
    Classical.choose (hAB j.val (by omega))
  let Bj_of : Fin n_pts → ℝ × ℝ := fun j =>
    Classical.choose (Classical.choose_spec (hAB j.val (by omega)))

  have hAB_spec : ∀ j : Fin n_pts,
      ∀ s ∈ Set.Icc (pts[j.val]'(by omega)) (pts[j.val + 1]'(by omega)),
        w_arc s = Aj_of j + s • Bj_of j :=
    fun j => Classical.choose_spec (Classical.choose_spec (hAB j.val (by omega)))

  let W_lin : Fin n_pts → R3 → ℝ × ℝ := fun j x =>
    (x 0 + x 1) • Aj_of j + x 1 • Bj_of j

  let negLamLin0 : Fin n_pts → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3 →ₗ[ℝ] ℝ :=
    fun j T =>
      { toFun := fun x => -lam0 T (W_lin j x) (x 2)
        map_add' := fun x y => by
          dsimp only [lam0, lam1, lam2, W_lin, det2D]
          simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        map_smul' := fun r x => by
          dsimp only [lam0, lam1, lam2, W_lin, det2D]
          simp only [PiLp.smul_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring }

  let negLamLin1 : Fin n_pts → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3 →ₗ[ℝ] ℝ :=
    fun j T =>
      { toFun := fun x => -lam1 T (W_lin j x) (x 2)
        map_add' := fun x y => by
          dsimp only [lam1, W_lin, det2D]
          simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        map_smul' := fun r x => by
          dsimp only [lam1, W_lin, det2D]
          simp only [PiLp.smul_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring }

  let negLamLin2 : Fin n_pts → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3 →ₗ[ℝ] ℝ :=
    fun j T =>
      { toFun := fun x => -lam2 T (W_lin j x) (x 2)
        map_add' := fun x y => by
          dsimp only [lam2, W_lin, det2D]
          simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        map_smul' := fun r x => by
          dsimp only [lam2, W_lin, det2D]
          simp only [PiLp.smul_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring }

  let R_IC : Fin n_pts → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → PolyCell3 :=
    fun j T =>
      let pj := pts[j.val]'(by omega)
      let pj1 := pts[j.val + 1]'(by omega)
      prismCell ++
        [(BraidClosure.mkR3 1 1 (-1), 0),
         (BraidClosure.mkR3 pj (pj - 1) 0, 0),
         (BraidClosure.mkR3 (-pj1) (1 - pj1) 0, 0),
         (rieszVec (negLamLin0 j T), 0),
         (rieszVec (negLamLin1 j T), 0),
         (rieszVec (negLamLin2 j T), 0)]

  let A_IC : Fin n_pts → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3 →ᵃ[ℝ] (Fin M.n → ℝ) :=
    fun j T =>
      { toFun := fun x =>
          (1 - x 2) • e_u +
          lam0 T (W_lin j x) (x 2) • Ψ_lid T.1 +
          lam1 T (W_lin j x) (x 2) • Ψ_lid T.2.1 +
          lam2 T (W_lin j x) (x 2) • Ψ_lid T.2.2
        linear :=
          { toFun := fun v =>
              (-v 2) • e_u +
              lam0 T (W_lin j v) (v 2) • Ψ_lid T.1 +
              lam1 T (W_lin j v) (v 2) • Ψ_lid T.2.1 +
              lam2 T (W_lin j v) (v 2) • Ψ_lid T.2.2
            map_add' := fun x y => by
              ext i
              dsimp only [lam0, lam1, lam2, W_lin, det2D]
              simp only [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd]
              ring
            map_smul' := fun r x => by
              ext i
              dsimp only [lam0, lam1, lam2, W_lin, det2D]
              simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd]
              ring }
        map_vadd' := fun p v => by
          ext i
          dsimp only [lam0, lam1, lam2, W_lin, det2D]
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk,
            PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd]
          ring }

  have hSpec_IC : ∀ (j : Fin n_pts) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ sqTris),
      let t'_T := Classical.choose (hTetOfTri T hT)
      polyCellSet (R_IC j T) ⊆ pecsStdTriPrism3 0 1 ∧
      t'_T ∈ M.tets ∧
      u ∈ zhTetFinset t'_T ∧
      Set.EqOn F (A_IC j T) (polyCellSet (R_IC j T)) ∧
      (∀ x ∈ polyCellSet (R_IC j T),
        A_IC j T x ∈ zhSimplexCarrier M.n (zhTetFinset t'_T)) := by
    intro j T hT
    set t'_T := Classical.choose (hTetOfTri T hT)
    obtain ⟨ht'_T, hu_t'T, hPsi_t'T⟩ := Classical.choose_spec (hTetOfTri T hT)
    have hSub_IC : polyCellSet (R_IC j T) ⊆ pecsStdTriPrism3 0 1 := by
      intro x hx
      rw [← hPrismCellEq]
      exact ((hCellAppend _ _ x).mp hx).1
    have hIneqs_IC : ∀ x ∈ polyCellSet (R_IC j T),
        x 0 + x 1 ≤ x 2 ∧
        (pts[j.val]'(by omega)) * (x 0 + x 1) ≤ x 1 ∧
        x 1 ≤ (pts[j.val + 1]'(by omega)) * (x 0 + x 1) ∧
        0 ≤ lam0 T (W_lin j x) (x 2) ∧
        0 ≤ lam1 T (W_lin j x) (x 2) ∧
        0 ≤ lam2 T (W_lin j x) (x 2) := by
      intro x hx
      have hxR := ((hCellAppend _ _ x).mp hx).2
      let pj := pts[j.val]'(by omega)
      let pj1 := pts[j.val + 1]'(by omega)
      have c1 := hxR (BraidClosure.mkR3 1 1 (-1), 0) (by simp [R_IC])
      have c2 := hxR (BraidClosure.mkR3 pj (pj - 1) 0, 0) (by simp [R_IC, pj])
      have c3 := hxR (BraidClosure.mkR3 (-pj1) (1 - pj1) 0, 0) (by simp [R_IC, pj1])
      have c4 := hxR (rieszVec (negLamLin0 j T), 0) (by simp [R_IC])
      have c5 := hxR (rieszVec (negLamLin1 j T), 0) (by simp [R_IC])
      have c6 := hxR (rieszVec (negLamLin2 j T), 0) (by simp [R_IC])
      dsimp only at c1 c2 c3 c4 c5 c6
      rw [hInnerMk] at c1 c2 c3
      rw [hInnerRiesz] at c4 c5 c6
      change -lam0 T (W_lin j x) (x 2) ≤ 0 at c4
      change -lam1 T (W_lin j x) (x 2) ≤ 0 at c5
      change -lam2 T (W_lin j x) (x 2) ≤ 0 at c6
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨hSub_IC, ht'_T, hu_t'T, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx0, hx1, _, hx2a, hx2b⟩ := hSub_IC hx
      obtain ⟨hg_le_τ, hpj_lo, hpj_hi, hl0, hl1, hl2⟩ := hIneqs_IC x hx
      set g : ℝ := x 0 + x 1
      set τ : ℝ := x 2
      have hg0 : 0 ≤ g := add_nonneg hx0 hx1
      change cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh Ψ_lid w_arc x = A_IC j T x
      rcases lt_or_eq_of_le hx2a with hτ_pos | hτ_zero
      · rcases lt_or_eq_of_le hg0 with hg_pos | hg_zero
        · have hs_pj : x 1 / g ∈ Set.Icc (pts[j.val]'(by omega)) (pts[j.val + 1]'(by omega)) := by
            refine ⟨?_, ?_⟩
            · have hm : (pts[j.val]'(by omega)) * g ≤ (x 1 / g) * g := by
                have hc : (x 1 / g) * g = x 1 := div_mul_cancel₀ _ hg_pos.ne'
                rw [hc]
                exact hpj_lo
              exact le_of_mul_le_mul_right hm hg_pos
            · have hm : (x 1 / g) * g ≤ (pts[j.val + 1]'(by omega)) * g := by
                have hc : (x 1 / g) * g = x 1 := div_mul_cancel₀ _ hg_pos.ne'
                rw [hc]
                exact hpj_hi
              exact le_of_mul_le_mul_right hm hg_pos
          have hs_01 : x 1 / g ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans (hpts_in_Icc j).1 hs_pj.1, le_trans hs_pj.2 (hpts_in_Icc j).2⟩
          have hw_eq : g • w_arc (x 1 / g) = W_lin j x := by
            rw [hAB_spec j (x 1 / g) hs_pj, smul_add, smul_smul,
                mul_div_cancel₀ _ hg_pos.ne']
          have hDir2 := (hCramerDir2 T hT (W_lin j x) τ hτ_pos hl0 hl1 hl2).2
          have hAIC_val : A_IC j T x = (1 - τ) • e_u + τ • Ψ_lid ((1 / τ) • W_lin j x) := by
            dsimp only [A_IC, AffineMap.coe_mk]
            calc
              (1 - x 2) • e_u + lam0 T (W_lin j x) (x 2) • Ψ_lid T.1 +
                  lam1 T (W_lin j x) (x 2) • Ψ_lid T.2.1 +
                  lam2 T (W_lin j x) (x 2) • Ψ_lid T.2.2
                = (1 - τ) • e_u +
                    (lam0 T (W_lin j x) τ • Ψ_lid T.1 +
                     lam1 T (W_lin j x) τ • Ψ_lid T.2.1 +
                     lam2 T (W_lin j x) τ • Ψ_lid T.2.2) := by abel
              _ = (1 - τ) • e_u + τ • Ψ_lid ((1 / τ) • W_lin j x) := by rw [← hDir2]
          rcases lt_or_eq_of_le hg_le_τ with hg_lt_τ | hg_eq_τ
          · have hx1_lt_τ : x 1 < τ := lt_of_le_of_lt (by linarith : x 1 ≤ g) hg_lt_τ
            unfold cut2shSectorPrismEval
            dsimp only
            rw [if_neg (not_le.mpr hx1_lt_τ), if_neg (not_le.mpr hg_lt_τ),
                if_neg (not_le.mpr hg_pos)]
            change (1 - τ) • e_u + τ • Ψ_lid ((1 / τ) • (g • w_arc (x 1 / g))) = A_IC j T x
            rw [hw_eq, hAIC_val]
          · have hW_div : (1 / τ) • W_lin j x = w_arc (x 1 / τ) := by
              rw [← hw_eq, hg_eq_τ, smul_smul, one_div_mul_cancel hτ_pos.ne', one_smul]
            have hs_τ01 : x 1 / τ ∈ Set.Icc (0 : ℝ) 1 := hg_eq_τ ▸ hs_01
            have hAIC_rim : A_IC j T x =
                (1 - τ) • e_u + τ • fc1cInterpChain rimBarys (x 1 / τ) := by
              rw [hAIC_val, hW_div, hPsiArc (x 1 / τ) hs_τ01]
            rcases lt_or_eq_of_le hx0 with hx0_pos | hx0_zero
            · have hx1_lt_τ : x 1 < τ := by linarith [hg_eq_τ]
              have hτ_le_sum : τ ≤ x 0 + x 1 := ge_of_eq hg_eq_τ
              unfold cut2shSectorPrismEval
              dsimp only
              rw [if_neg (not_le.mpr hx1_lt_τ), if_pos hτ_le_sum, hAIC_rim]
              change (1 - x 0 - x 1) • e_u + (x 0 + x 1 - τ) • b_e +
                τ • fc1cInterpChain rimBarys (x 1 / τ) =
                (1 - τ) • e_u + τ • fc1cInterpChain rimBarys (x 1 / τ)
              have h1 : 1 - x 0 - x 1 = 1 - τ := by linarith [hg_eq_τ]
              have h2 : x 0 + x 1 - τ = 0 := by linarith [hg_eq_τ]
              rw [h1, h2, zero_smul, add_zero]
            · have hx0z : x 0 = 0 := hx0_zero.symm
              have hx1_eq_τ : x 1 = τ := by linarith [hg_eq_τ]
              have hτ_le_x1 : τ ≤ x 1 := ge_of_eq hx1_eq_τ
              unfold cut2shSectorPrismEval
              dsimp only
              rw [if_pos hτ_le_x1, hAIC_rim, hx0z, hx1_eq_τ, div_self hτ_pos.ne', hInterpRimOne]
              change (1 - 0 - τ) • e_u + 0 • b_e + (τ - τ) • b_f + τ • b_last =
                (1 - τ) • e_u + τ • b_last
              ext i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
        · have hx0z : x 0 = 0 := by linarith
          have hx1z : x 1 = 0 := by linarith
          have hnot1 : ¬ (τ ≤ x 1) := by linarith
          have hnot2 : ¬ (τ ≤ x 0 + x 1) := by linarith
          have hg_le0 : x 0 + x 1 ≤ 0 := by linarith
          have hW0 : W_lin j x = (0, 0) := by
            ext <;> simp [W_lin, hx0z, hx1z]
          have hDir2 := (hCramerDir2 T hT (W_lin j x) τ hτ_pos hl0 hl1 hl2).2
          unfold cut2shSectorPrismEval
          dsimp only
          rw [if_neg hnot1, if_neg hnot2, if_pos hg_le0]
          change (1 - τ) • e_u + τ • Ψ_lid ((1 / τ) • ((0, 0) : ℝ × ℝ)) = A_IC j T x
          dsimp only [A_IC, AffineMap.coe_mk]
          calc
            (1 - τ) • e_u + τ • Ψ_lid ((1 / τ) • ((0, 0) : ℝ × ℝ))
              = (1 - τ) • e_u + τ • Ψ_lid ((1 / τ) • W_lin j x) := by rw [hW0]
            _ = (1 - τ) • e_u +
                  (lam0 T (W_lin j x) τ • Ψ_lid T.1 +
                   lam1 T (W_lin j x) τ • Ψ_lid T.2.1 +
                   lam2 T (W_lin j x) τ • Ψ_lid T.2.2) := by rw [hDir2]
            _ = (1 - x 2) • e_u + lam0 T (W_lin j x) (x 2) • Ψ_lid T.1 +
                  lam1 T (W_lin j x) (x 2) • Ψ_lid T.2.1 +
                  lam2 T (W_lin j x) (x 2) • Ψ_lid T.2.2 := by abel
      · have hx2z : x 2 = 0 := hτ_zero.symm
        have hx0z : x 0 = 0 := by linarith
        have hx1z : x 1 = 0 := by linarith
        have hW0 : W_lin j x = (0, 0) := by
          ext <;> simp [W_lin, hx0z, hx1z]
        have hl1z : lam1 T (0, 0) 0 = 0 := by
          dsimp only [lam1, det2D]
          simp
        have hl2z : lam2 T (0, 0) 0 = 0 := by
          dsimp only [lam2, det2D]
          simp
        have hl0z : lam0 T (0, 0) 0 = 0 := by
          dsimp only [lam0]
          rw [hl1z, hl2z]
          norm_num
        unfold cut2shSectorPrismEval
        dsimp only
        rw [if_pos (by linarith : x 2 ≤ x 1)]
        change (1 - x 0 - x 1) • e_u + x 0 • b_e + (x 1 - x 2) • b_f + x 2 • b_last = A_IC j T x
        dsimp only [A_IC, AffineMap.coe_mk]
        rw [hW0, hx0z, hx1z, hx2z, hl0z, hl1z, hl2z]
        simp
    · intro x hx
      obtain ⟨_, _, _, _, hx2b⟩ := hSub_IC hx
      obtain ⟨_, _, _, hl0, hl1, hl2⟩ := hIneqs_IC x hx
      have heu_t'T : e_u ∈ zhSimplexCarrier M.n (zhTetFinset t'_T) := hSingleSimp _ u hu_t'T
      have hP0_mem : T.1 ∈ triHull2D T := subset_convexHull ℝ {T.1, T.2.1, T.2.2} (by simp)
      have hP1_mem : T.2.1 ∈ triHull2D T := subset_convexHull ℝ {T.1, T.2.1, T.2.2} (by simp)
      have hP2_mem : T.2.2 ∈ triHull2D T := subset_convexHull ℝ {T.1, T.2.1, T.2.2} (by simp)
      exact hComb4Simp (zhTetFinset t'_T)
        e_u (Ψ_lid T.1) (Ψ_lid T.2.1) (Ψ_lid T.2.2)
        (1 - x 2) (lam0 T (W_lin j x) (x 2))
        (lam1 T (W_lin j x) (x 2)) (lam2 T (W_lin j x) (x 2))
        (by linarith) hl0 hl1 hl2
        (by dsimp only [lam0]; ring)
        heu_t'T (hPsi_t'T T.1 hP0_mem) (hPsi_t'T T.2.1 hP1_mem) (hPsi_t'T T.2.2 hP2_mem)

  let pieces_inner : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin M.n → ℝ)) ×
      (Fin M.n × Fin M.n × Fin M.n × Fin M.n)) :=
    (List.finRange n_pts).flatMap (fun j =>
      sqTris.attach.map (fun ⟨T, hT⟩ =>
        (R_IC j T, A_IC j T, Classical.choose (hTetOfTri T hT))))

  have hInner_spec : ∀ pc ∈ pieces_inner,
      polyCellSet pc.1 ⊆ pecsStdTriPrism3 0 1 ∧
      pc.2.2 ∈ M.tets ∧
      u ∈ zhTetFinset pc.2.2 ∧
      Set.EqOn F pc.2.1 (polyCellSet pc.1) ∧
      (∀ x ∈ polyCellSet pc.1, pc.2.1 x ∈ zhSimplexCarrier M.n (zhTetFinset pc.2.2)) := by
    intro pc hpc
    rcases List.mem_flatMap.mp hpc with ⟨j, _, hpc_map⟩
    rcases List.mem_map.mp hpc_map with ⟨⟨T, hT⟩, _, rfl⟩
    exact hSpec_IC j T hT

  have hInner_cov : ∀ x ∈ pecsStdTriPrism3 0 1, x 0 + x 1 ≤ x 2 →
      ∃ pc ∈ pieces_inner, x ∈ polyCellSet pc.1 := by
    intro x hx hg_le_τ
    have hx_prism : x ∈ polyCellSet prismCell := by rwa [hPrismCellEq]
    obtain ⟨hx0, hx1, _, hx2a, _⟩ := hx
    set g : ℝ := x 0 + x 1
    set τ : ℝ := x 2
    have hg0 : 0 ≤ g := add_nonneg hx0 hx1
    rcases lt_or_eq_of_le hg0 with hg_pos | hg_zero
    · have hτ_pos : 0 < τ := lt_of_lt_of_le hg_pos hg_le_τ
      let s_val : ℝ := x 1 / g
      have hs_01 : s_val ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg hx1 hg0, ?_⟩
        exact (div_le_one hg_pos).mpr (by linarith : x 1 ≤ g)
      obtain ⟨j, hs_pj⟩ := hpts_cov s_val hs_01
      have hpj_lo : (pts[j.val]'(by omega)) * g ≤ x 1 := by
        have hm := mul_le_mul_of_nonneg_right hs_pj.1 hg_pos.le
        have hc : s_val * g = x 1 := div_mul_cancel₀ _ hg_pos.ne'
        rwa [hc] at hm
      have hpj_hi : x 1 ≤ (pts[j.val + 1]'(by omega)) * g := by
        have hm := mul_le_mul_of_nonneg_right hs_pj.2 hg_pos.le
        have hc : s_val * g = x 1 := div_mul_cancel₀ _ hg_pos.ne'
        rwa [hc] at hm
      let p_pt : ℝ × ℝ := (g / τ) • w_arc s_val
      have hgt_nonneg : 0 ≤ g / τ := div_nonneg hg0 hτ_pos.le
      have hgt_le1 : g / τ ≤ 1 := (div_le_one hτ_pos).mpr hg_le_τ
      have hw_sq_s : w_arc s_val ∈ closedSquare2 1 := (hw_sq s_val hs_01).1
      have hp_sq : p_pt ∈ closedSquare2 1 := by
        refine ⟨?_, ?_⟩
        · dsimp only [p_pt]
          simp only [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_nonneg hgt_nonneg]
          nlinarith [hw_sq_s.1, abs_nonneg (w_arc s_val).1]
        · dsimp only [p_pt]
          simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hgt_nonneg]
          nlinarith [hw_sq_s.2, abs_nonneg (w_arc s_val).2]
      have hp_in_union : p_pt ∈ {p : ℝ × ℝ | ∃ T ∈ sqTris, p ∈ triHull2D T} := by
        rw [← hSqTri.2.2]
        exact hp_sq
      rcases hp_in_union with ⟨T, hT, hp_T⟩
      have hτp_eq : τ • p_pt = W_lin j x := by
        dsimp only [p_pt, s_val]
        rw [smul_smul, mul_div_cancel₀ _ hτ_pos.ne', hAB_spec j (x 1 / g) hs_pj,
            smul_add, smul_smul, mul_div_cancel₀ _ hg_pos.ne']
      obtain ⟨hl0, hl1, hl2⟩ := hCramerDir1 T (hSqTri.1 T hT) p_pt hp_T τ hx2a
      rw [hτp_eq] at hl0 hl1 hl2
      refine ⟨(R_IC j T, A_IC j T, Classical.choose (hTetOfTri T hT)), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩⟩
      · refine (hCellAppend _ _ x).mpr ⟨hx_prism, fun p hp => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; rw [hInnerMk]; linarith
        · dsimp only; rw [hInnerMk]; linarith
        · dsimp only; rw [hInnerMk]; linarith
        · dsimp only; rw [hInnerRiesz]; change -lam0 T (W_lin j x) (x 2) ≤ 0; linarith
        · dsimp only; rw [hInnerRiesz]; change -lam1 T (W_lin j x) (x 2) ≤ 0; linarith
        · dsimp only; rw [hInnerRiesz]; change -lam2 T (W_lin j x) (x 2) ≤ 0; linarith
    · have hx0z : x 0 = 0 := by linarith
      have hx1z : x 1 = 0 := by linarith
      let j₀ : Fin n_pts := ⟨0, hn_pts_pos⟩
      have h00_sq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by
        simp [closedSquare2]
      have h00_union : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | ∃ T ∈ sqTris, p ∈ triHull2D T} := by
        rw [← hSqTri.2.2]
        exact h00_sq
      rcases h00_union with ⟨T₀, hT₀, h00_T₀⟩
      have hW0 : τ • ((0 : ℝ), (0 : ℝ)) = W_lin j₀ x := by
        dsimp only [W_lin]
        rw [hx0z, hx1z]
        simp
      obtain ⟨hl0, hl1, hl2⟩ := hCramerDir1 T₀ (hSqTri.1 T₀ hT₀) (0, 0) h00_T₀ τ hx2a
      rw [hW0] at hl0 hl1 hl2
      refine ⟨(R_IC j₀ T₀, A_IC j₀ T₀, Classical.choose (hTetOfTri T₀ hT₀)), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨j₀, List.mem_finRange j₀,
          List.mem_map.mpr ⟨⟨T₀, hT₀⟩, List.mem_attach _ _, rfl⟩⟩
      · refine (hCellAppend _ _ x).mpr ⟨hx_prism, fun p hp => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; rw [hInnerMk]; linarith
        · dsimp only; rw [hInnerMk, hx0z, hx1z]; linarith
        · dsimp only; rw [hInnerMk, hx0z, hx1z]; linarith
        · dsimp only; rw [hInnerRiesz]; change -lam0 T₀ (W_lin j₀ x) (x 2) ≤ 0; linarith
        · dsimp only; rw [hInnerRiesz]; change -lam1 T₀ (W_lin j₀ x) (x 2) ≤ 0; linarith
        · dsimp only; rw [hInnerRiesz]; change -lam2 T₀ (W_lin j₀ x) (x 2) ≤ 0; linarith

  
  let pieces := pieces_outer ++ pieces_inner

  have hPieces_spec : ∀ pc ∈ pieces,
      polyCellSet pc.1 ⊆ pecsStdTriPrism3 0 1 ∧
      pc.2.2 ∈ M.tets ∧
      u ∈ zhTetFinset pc.2.2 ∧
      Set.EqOn F pc.2.1 (polyCellSet pc.1) ∧
      (∀ x ∈ polyCellSet pc.1, pc.2.1 x ∈ zhSimplexCarrier M.n (zhTetFinset pc.2.2)) := by
    intro pc hpc
    rcases List.mem_append.mp hpc with h_out | h_in
    · exact hOuter_spec pc h_out
    · exact hInner_spec pc h_in

  have hPieces_cov : ∀ x ∈ pecsStdTriPrism3 0 1, ∃ pc ∈ pieces, x ∈ polyCellSet pc.1 := by
    intro x hx
    rcases le_total (x 2) (x 0 + x 1) with hle | hge
    · obtain ⟨pc, hpc, hx_pc⟩ := hOuter_cov x hx hle
      exact ⟨pc, List.mem_append_left _ hpc, hx_pc⟩
    · obtain ⟨pc, hpc, hx_pc⟩ := hInner_cov x hx hge
      exact ⟨pc, List.mem_append_right _ hpc, hx_pc⟩

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p rest ih =>
      have hEq : polyCellSet (p :: rest) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hContUnion : ∀ L : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin M.n → ℝ)) ×
      (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
      (∀ pc ∈ L, Set.EqOn F pc.2.1 (polyCellSet pc.1)) →
      let U_L := L.foldr (fun pc acc => polyCellSet pc.1 ∪ acc) ∅
      IsClosed U_L ∧ ContinuousOn F U_L ∧ (∀ x, x ∈ U_L ↔ ∃ pc ∈ L, x ∈ polyCellSet pc.1) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨isClosed_empty, continuousOn_empty F, ?_⟩
      intro x
      simp
    | cons pc rest ih =>
      intro hEqL
      obtain ⟨hCl_rest, hCont_rest, hMem_rest⟩ :=
        ih (fun q hq => hEqL q (List.mem_cons_of_mem _ hq))
      have hCont_head : ContinuousOn F (polyCellSet pc.1) :=
        pc.2.1.continuous_of_finiteDimensional.continuousOn.congr (hEqL pc List.mem_cons_self)
      refine ⟨(hClosedCell pc.1).union hCl_rest,
        ContinuousOn.union_of_isClosed hCont_head hCont_rest (hClosedCell pc.1) hCl_rest,
        fun x => ?_⟩
      simp [hMem_rest x]

  have hContF : ContinuousOn F (pecsStdTriPrism3 0 1) := by
    obtain ⟨_, hCont_U, hMem_U⟩ :=
      hContUnion pieces (fun pc hpc => (hPieces_spec pc hpc).2.2.2.1)
    have hEqDom : pecsStdTriPrism3 0 1 =
        pieces.foldr (fun pc acc => polyCellSet pc.1 ∪ acc) ∅ := by
      ext x
      rw [hMem_U x]
      constructor
      · exact fun hx => hPieces_cov x hx
      · rintro ⟨pc, hpc, hx_pc⟩
        exact (hPieces_spec pc hpc).1 hx_pc
    rwa [hEqDom]

  have hInitPart : IsPolyCellPartition (pecsStdTriPrism3 0 1) [prismCell] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      subst hH
      let O_prism : Set R3 :=
        {x : R3 | 0 < x 0} ∩ {x : R3 | 0 < x 1} ∩ {x : R3 | x 0 + x 1 < 1} ∩
        {x : R3 | 0 < x 2} ∩ {x : R3 | x 2 < 1}
      have hc0 : Continuous (fun x : R3 => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
      have hc1 : Continuous (fun x : R3 => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      have hc2 : Continuous (fun x : R3 => x 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
      have hOpen_O : IsOpen O_prism :=
        ((((isOpen_lt (f := fun _ : R3 => (0 : ℝ)) (g := fun x : R3 => x 0) continuous_const hc0).inter
          (isOpen_lt (f := fun _ : R3 => (0 : ℝ)) (g := fun x : R3 => x 1) continuous_const hc1)).inter
          (isOpen_lt (f := fun x : R3 => x 0 + x 1) (g := fun _ : R3 => (1 : ℝ)) (hc0.add hc1) continuous_const)).inter
          (isOpen_lt (f := fun _ : R3 => (0 : ℝ)) (g := fun x : R3 => x 2) continuous_const hc2)).inter
          (isOpen_lt (f := fun x : R3 => x 2) (g := fun _ : R3 => (1 : ℝ)) hc2 continuous_const)
      have hSub_O : O_prism ⊆ polyCellSet prismCell := by
        rw [hPrismCellEq]
        rintro x ⟨⟨⟨⟨hx0, hx1⟩, hx01⟩, hx2a⟩, hx2b⟩
        exact ⟨hx0.le, hx1.le, hx01.le, hx2a.le, hx2b.le⟩
      refine ⟨BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 2), hOpen_O.subset_interior_iff.mpr hSub_O ?_⟩
      simp only [O_prism, Set.mem_inter_iff, Set.mem_setOf_eq, BraidClosure.mkR3]
      norm_num
    · intro i j hij
      have hi_lt : i.val < 1 := i.isLt
      have hj_lt : j.val < 1 := j.isLt
      have hi0 : i.val = 0 := by omega
      have hj0 : j.val = 0 := by omega
      exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
    · ext x
      simp [hPrismCellEq]

  let planes_all : List (R3 × ℝ) := pieces.flatMap Prod.fst
  let cells_P : List PolyCell3 := ocSplitPolyCellsMany planes_all [prismCell]
  obtain ⟨hPartP, hSubInit, hSignP⟩ := hOcSplit (pecsStdTriPrism3 0 1) [prismCell] planes_all hInitPart

  refine ⟨hContF, cells_P, hPartP, fun P hP => ?_⟩
  have hP_sub_prism : polyCellSet P ⊆ pecsStdTriPrism3 0 1 := by
    rcases hSubInit P hP with ⟨H, hH, hsub⟩
    simp only [List.mem_singleton] at hH
    subst hH
    rwa [hPrismCellEq] at hsub

  obtain ⟨q₀, hq₀_int⟩ := hPartP.1 P hP
  have hq₀_P : q₀ ∈ polyCellSet P := interior_subset hq₀_int
  obtain ⟨pc₀, hpc₀_mem, _⟩ := hPieces_cov q₀ (hP_sub_prism hq₀_P)
  have hPieces_pos : 0 < pieces.length := List.length_pos_of_mem hpc₀_mem

  have hExistsPc : ∃ pc ∈ pieces, polyCellSet P ⊆ polyCellSet pc.1 := by
    by_contra hNo
    have hBad : ∀ i : Fin pieces.length,
        ∃ x ∈ polyCellSet P, ∃ p ∈ (pieces[i.val]'i.isLt).1, p.2 < inner ℝ p.1 x := by
      intro i
      have hNotSub : ¬ (polyCellSet P ⊆ polyCellSet (pieces[i.val]'i.isLt).1) :=
        fun hSub => hNo ⟨pieces[i.val]'i.isLt, List.getElem_mem i.isLt, hSub⟩
      by_contra hAllLe
      push_neg at hAllLe
      exact hNotSub (fun x hx p hp => hAllLe x hx p hp)
    let x_bad : Fin pieces.length → R3 := fun i => Classical.choose (hBad i)
    have hx_bad_mem : ∀ i : Fin pieces.length, x_bad i ∈ polyCellSet P :=
      fun i => (Classical.choose_spec (hBad i)).1
    let p_bad : Fin pieces.length → R3 × ℝ := fun i =>
      Classical.choose (Classical.choose_spec (hBad i)).2
    have hp_bad_spec : ∀ i : Fin pieces.length,
        p_bad i ∈ (pieces[i.val]'i.isLt).1 ∧ (p_bad i).2 < inner ℝ (p_bad i).1 (x_bad i) :=
      fun i => Classical.choose_spec (Classical.choose_spec (hBad i)).2
    have hSignGe : ∀ i : Fin pieces.length, ∀ q ∈ polyCellSet P,
        (p_bad i).2 ≤ inner ℝ (p_bad i).1 q := by
      intro i
      have hp_in_all : p_bad i ∈ planes_all :=
        List.mem_flatMap.mpr ⟨pieces[i.val]'i.isLt, List.getElem_mem i.isLt, (hp_bad_spec i).1⟩
      rcases hSignP P hP (p_bad i) hp_in_all with hLeAll | hGeAll
      · exfalso
        have h1 := hLeAll (x_bad i) (hx_bad_mem i)
        have h2 := (hp_bad_spec i).2
        linarith
      · exact hGeAll
    let m_r : ℝ := (pieces.length : ℝ)
    have hm_r_pos : 0 < m_r := Nat.cast_pos.mpr hPieces_pos
    have hm_inv_pos : 0 < m_r⁻¹ := inv_pos.mpr hm_r_pos
    have hm_sum_one : (∑ _ : Fin pieces.length, m_r⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hm_r_pos.ne'
    let x_star : R3 := ∑ i : Fin pieces.length, m_r⁻¹ • x_bad i
    have hx_star_P : x_star ∈ polyCellSet P :=
      (hConvCell P).sum_mem (fun _ _ => hm_inv_pos.le) hm_sum_one (fun i _ => hx_bad_mem i)
    obtain ⟨pc_star, hpc_star_mem, hx_star_pc⟩ := hPieces_cov x_star (hP_sub_prism hx_star_P)
    rcases List.mem_iff_getElem.mp hpc_star_mem with ⟨idx, hidx, hpc_eq⟩
    let j : Fin pieces.length := ⟨idx, hidx⟩
    have hx_star_j : x_star ∈ polyCellSet (pieces[j.val]'j.isLt).1 := by
      change x_star ∈ polyCellSet (pieces[idx]'hidx).1
      rwa [hpc_eq]
    have hLe_star : inner ℝ (p_bad j).1 x_star ≤ (p_bad j).2 :=
      hx_star_j (p_bad j) (hp_bad_spec j).1
    have hInner_star : inner ℝ (p_bad j).1 x_star =
        ∑ i : Fin pieces.length, m_r⁻¹ * inner ℝ (p_bad j).1 (x_bad i) := by
      dsimp only [x_star]
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [real_inner_smul_right]
    have hSum_lt :
        (∑ _ : Fin pieces.length, m_r⁻¹ * (p_bad j).2) <
          (∑ i : Fin pieces.length, m_r⁻¹ * inner ℝ (p_bad j).1 (x_bad i)) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · exact mul_le_mul_of_nonneg_left (hSignGe j (x_bad i) (hx_bad_mem i)) hm_inv_pos.le
      · exact mul_lt_mul_of_pos_left (hp_bad_spec j).2 hm_inv_pos
    have hSum_lhs : (∑ _ : Fin pieces.length, m_r⁻¹ * (p_bad j).2) = (p_bad j).2 := by
      rw [← Finset.sum_mul, hm_sum_one, one_mul]
    rw [hSum_lhs, ← hInner_star] at hSum_lt
    linarith

  obtain ⟨pc, hpc_mem, hSub_pc⟩ := hExistsPc
  obtain ⟨_, ht_pc, hu_pc, hEq_pc, hSimp_pc⟩ := hPieces_spec pc hpc_mem
  refine ⟨⟨pc.2.1, hEq_pc.mono hSub_pc⟩, ⟨pc.2.2, ht_pc, hu_pc, fun x hx => ?_⟩⟩
  rw [hEq_pc (hSub_pc hx)]
  exact hSimp_pc x (hSub_pc hx)


theorem cut2sh_weighted_bary_lid_inj_and_sep : ∀ (M : ZHCombMan3) (X_opp X_side : Finset (Fin M.n)) (ε_col : ℝ) (u : Fin M.n),
      (∀ t' ∈ M.tets,
        (zhTetFinset t').card = 4 ∧
        ¬ (zhTetFinset t' ⊆ X_opp) ∧
        ((zhTetFinset t' ∩ X_opp).Nonempty → Disjoint (zhTetFinset t') X_side)) →
      ε_col ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      u ∈ X_opp →
      (∀ s₁ s₂ s₃ : Finset (Fin M.n),
        (s₁, s₂, s₃) ∈ cut2shLidFlagFinset M X_opp u →
          s₁ ∩ X_opp = {u} ∧
          ((2 ≤ (s₂ ∩ X_opp).card) →
            ∃ (hs2 : s₂ ∈ fc1cSdFinset M) (hs3 : s₃ ∈ fc1cSdFinset M),
              ({fc1cSdEquiv M ⟨s₂, hs2⟩, fc1cSdEquiv M ⟨s₃, hs3⟩} :
                Finset (Fin (fc1cSdCard M))) ∈
                  surf2BdryEdges (fc1cSdCard M) (cut2shLidTris M X_opp u)) ∧
          ((2 ≤ (s₃ ∩ X_opp).card) →
            ∃ hs3 : s₃ ∈ fc1cSdFinset M,
              ∃ e_lid ∈ surf2BdryEdges (fc1cSdCard M) (cut2shLidTris M X_opp u),
                fc1cSdEquiv M ⟨s₃, hs3⟩ ∈ e_lid)) →
      let L_bary := cut2shWeightedBaryMap M X_opp ε_col
      let Lid := cut2shLidTris M X_opp u
      Set.InjOn L_bary (surf2Carrier (fc1cSdCard M) Lid) ∧
      (∀ y ∈ surf2Carrier (fc1cSdCard M) Lid,
        (∑ v ∈ X_opp, (L_bary y) v) = 1 - ε_col ∧
        (∑ v ∈ X_side, (L_bary y) v) = 0 ∧
        7 / 24 ≤ (L_bary y) u ∧
        (∀ j : Fin M.n, (L_bary y) j ≤ (L_bary y) u)) ∧
      (∀ y ∈ surf2Carrier (fc1cSdCard M) Lid,
        y ∉ surf2BdryCarrier (fc1cSdCard M) Lid →
        (∀ v ∈ X_opp, v ≠ u → (L_bary y) v < (L_bary y) u) ∧
        (∀ v₁ ∈ X_opp, ∀ v₂ ∈ X_opp, v₁ ≠ u → v₂ ≠ u → v₁ ≠ v₂ →
          2 * (L_bary y) v₁ + (L_bary y) v₂ < 1 - ε_col)) ∧
      (∀ (u₁ u₂ : Fin M.n) (rh : List (Finset (Fin M.n)))
         (Φ : ℝ × ℝ → (Fin (fc1cSdCard M) → ℝ)) (w_arc : ℝ → ℝ × ℝ),
        u₁ ∈ X_opp → u₂ ∈ X_opp → u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
        2 ≤ rh.length →
        (∀ s ∈ rh, s ∈ fc1cSdFinset M ∧ ({u, u₁} : Finset (Fin M.n)) ⊆ s ∧ (s \ X_opp).Nonempty) →
        (∀ hL : rh.length - 1 < rh.length,
          ∃ t₀ ∈ M.tets, ({u, u₁, u₂} : Finset (Fin M.n)) ⊆ zhTetFinset t₀ ∧
            rh[rh.length - 1]'hL = zhTetFinset t₀) →
        Set.MapsTo Φ (closedSquare2 1) (surf2Carrier (fc1cSdCard M) Lid) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, w_arc s ∈ closedSquare2 1) →
        ∀ x ∈ pecsStdTriPrism3 0 1,
          let z := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh (fun p => L_bary (Φ p)) w_arc x
          (∑ v ∈ X_opp, z v) = 1 - ε_col * x 2 ∧
          (∑ v ∈ X_side, z v) = 0 ∧
          7 / 24 ≤ z u ∧
          (∀ j : Fin M.n, z j ≤ z u)) :=
by
  intro M X_opp X_side ε_col u hTets hε hu hLidFlags
  dsimp only
  have hε0 : 0 < ε_col := hε.1
  have hε_le : ε_col ≤ 1 / 8 := hε.2
  have h1mε_pos : 0 < 1 - ε_col := by linarith
  obtain ⟨b_ε, hb_def⟩ : ∃ b, b = cut2shWeightedBary M.n X_opp ε_col := ⟨_, rfl⟩
  obtain ⟨L_bary, hL_def⟩ : ∃ L, L = cut2shWeightedBaryMap M X_opp ε_col := ⟨_, rfl⟩
  obtain ⟨Lid, hLid_def⟩ : ∃ T, T = cut2shLidTris M X_opp u := ⟨_, rfl⟩

  
  have hb_eq : ∀ s : Finset (Fin M.n),
      b_ε s =
        if s \ X_opp = ∅ then simpBarycenter M.n (s ∩ X_opp)
        else if s ∩ X_opp = ∅ then simpBarycenter M.n (s \ X_opp)
        else (1 - ε_col) • simpBarycenter M.n (s ∩ X_opp) +
             ε_col • simpBarycenter M.n (s \ X_opp) := by
    intro s
    rw [hb_def]
    rfl

  have hSimp_sum : ∀ (A : Finset (Fin M.n)), A.Nonempty →
      (∑ v ∈ A, simpBarycenter M.n A v) = 1 := by
    intro A hA
    have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hcongr : ∀ v ∈ A, simpBarycenter M.n A v = (1 : ℝ) / (A.card : ℝ) := by
      intro v hv; simp [simpBarycenter, hv]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hpos)]

  have hb_out_zero : ∀ (s : Finset (Fin M.n)) (j : Fin M.n), j ∉ s → b_ε s j = 0 := by
    intro s j hj
    rw [hb_eq s]
    have h_in : j ∉ s ∩ X_opp := fun h => hj (Finset.mem_inter.mp h).1
    have h_out : j ∉ s \ X_opp := fun h => hj (Finset.mem_sdiff.mp h).1
    split_ifs <;> simp [simpBarycenter, h_in, h_out]

  have hb_in_pos : ∀ (s : Finset (Fin M.n)) (j : Fin M.n), j ∈ s → 0 < b_ε s j := by
    intro s j hj
    rw [hb_eq s]
    split_ifs with h_out_emp h_in_emp
    · have hj_X : j ∈ X_opp := by
        by_contra hnot
        have : j ∈ s \ X_opp := Finset.mem_sdiff.mpr ⟨hj, hnot⟩
        rw [h_out_emp] at this
        exact Finset.notMem_empty j this
      have hj_in : j ∈ s ∩ X_opp := Finset.mem_inter.mpr ⟨hj, hj_X⟩
      have hpos : (0 : ℝ) < ((s ∩ X_opp).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj_in⟩)
      simp only [simpBarycenter, hj_in, ↓reduceIte]
      exact div_pos one_pos hpos
    · have hj_notX : j ∉ X_opp := by
        intro hX
        have : j ∈ s ∩ X_opp := Finset.mem_inter.mpr ⟨hj, hX⟩
        rw [h_in_emp] at this
        exact Finset.notMem_empty j this
      have hj_out : j ∈ s \ X_opp := Finset.mem_sdiff.mpr ⟨hj, hj_notX⟩
      have hpos : (0 : ℝ) < ((s \ X_opp).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj_out⟩)
      simp only [simpBarycenter, hj_out, ↓reduceIte]
      exact div_pos one_pos hpos
    · by_cases hjX : j ∈ X_opp
      · have hj_in : j ∈ s ∩ X_opp := Finset.mem_inter.mpr ⟨hj, hjX⟩
        have hj_nout : j ∉ s \ X_opp := fun h => (Finset.mem_sdiff.mp h).2 hjX
        have hpos : (0 : ℝ) < ((s ∩ X_opp).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj_in⟩)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hj_in, hj_nout,
          ↓reduceIte, mul_zero, add_zero]
        exact mul_pos h1mε_pos (div_pos one_pos hpos)
      · have hj_nin : j ∉ s ∩ X_opp := fun h => hjX (Finset.mem_inter.mp h).2
        have hj_out : j ∈ s \ X_opp := Finset.mem_sdiff.mpr ⟨hj, hjX⟩
        have hpos : (0 : ℝ) < ((s \ X_opp).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj_out⟩)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hj_nin, hj_out,
          ↓reduceIte, mul_zero, zero_add]
        exact mul_pos hε0 (div_pos one_pos hpos)

  have hb_nonneg : ∀ (s : Finset (Fin M.n)) (j : Fin M.n), 0 ≤ b_ε s j := by
    intro s j
    by_cases hj : j ∈ s
    · exact le_of_lt (hb_in_pos s j hj)
    · rw [hb_out_zero s j hj]

  have hb_symm : ∀ (s : Finset (Fin M.n)) (i j : Fin M.n),
      i ∈ s → j ∈ s → (i ∈ X_opp ↔ j ∈ X_opp) → b_ε s i = b_ε s j := by
    intro s i j hi hj hiff
    rw [hb_eq s]
    have h_in : (i ∈ s ∩ X_opp) ↔ (j ∈ s ∩ X_opp) := by
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨hj, hiff.mp h.2⟩, fun h => ⟨hi, hiff.mpr h.2⟩⟩
    have h_out : (i ∈ s \ X_opp) ↔ (j ∈ s \ X_opp) := by
      simp only [Finset.mem_sdiff]
      exact ⟨fun h => ⟨hj, fun hjX => h.2 (hiff.mpr hjX)⟩,
             fun h => ⟨hi, fun hiX => h.2 (hiff.mp hiX)⟩⟩
    have hs1 : simpBarycenter M.n (s ∩ X_opp) i = simpBarycenter M.n (s ∩ X_opp) j := by
      simp only [simpBarycenter, h_in]
    have hs2 : simpBarycenter M.n (s \ X_opp) i = simpBarycenter M.n (s \ X_opp) j := by
      simp only [simpBarycenter, h_out]
    split_ifs <;> simp [hs1, hs2]

  have hb_mixed_eval : ∀ (s : Finset (Fin M.n)),
      (s ∩ X_opp).Nonempty → (s \ X_opp).Nonempty →
      b_ε s = (1 - ε_col) • simpBarycenter M.n (s ∩ X_opp) +
              ε_col • simpBarycenter M.n (s \ X_opp) := by
    intro s hin hout
    simp only [hb_eq s, hout.ne_empty, hin.ne_empty, ↓reduceIte]

  have hb_pair_out : ∀ (w : Fin M.n), w ∉ X_opp →
      b_ε ({u, w} : Finset (Fin M.n)) w = ε_col := by
    intro w hw
    have hin : (({u, w} : Finset (Fin M.n)) ∩ X_opp).Nonempty :=
      ⟨u, Finset.mem_inter.mpr ⟨by simp, hu⟩⟩
    have hout_eq : ({u, w} : Finset (Fin M.n)) \ X_opp = {w} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxX⟩ => hx.resolve_left (fun h => hxX (h ▸ hu)),
             fun hx => ⟨Or.inr hx, hx ▸ hw⟩⟩
    have hout : (({u, w} : Finset (Fin M.n)) \ X_opp).Nonempty := by rw [hout_eq]; simp
    have hw_nin : w ∉ ({u, w} : Finset (Fin M.n)) ∩ X_opp := fun h => hw (Finset.mem_inter.mp h).2
    rw [hb_mixed_eval {u, w} hin hout]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hw_nin, ↓reduceIte,
      mul_zero, zero_add, hout_eq, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one,
      div_one, mul_one]

  
  have hb_mixed_bounds : ∀ (s : Finset (Fin M.n)),
      u ∈ s → (s \ X_opp).Nonempty → (s ∩ X_opp).card ≤ 3 → Disjoint s X_side →
      (∑ v ∈ X_opp, b_ε s v) = 1 - ε_col ∧
      (∑ v ∈ X_side, b_ε s v) = 0 ∧
      7 / 24 ≤ b_ε s u ∧
      (∀ j : Fin M.n, b_ε s j ≤ b_ε s u) ∧
      (s ∩ X_opp = {u} → ∀ v ∈ X_opp, v ≠ u → b_ε s v < b_ε s u) ∧
      (∀ v₁ ∈ X_opp, ∀ v₂ ∈ X_opp, v₁ ≠ u → v₂ ≠ u → v₁ ≠ v₂ →
        2 * b_ε s v₁ + b_ε s v₂ ≤ 1 - ε_col ∧
        (s ∩ X_opp = {u} → 2 * b_ε s v₁ + b_ε s v₂ < 1 - ε_col)) := by
    intro s hu_s hs_out hs_in_le hDisj_side
    have hu_in : u ∈ s ∩ X_opp := Finset.mem_inter.mpr ⟨hu_s, hu⟩
    have hs_in : (s ∩ X_opp).Nonempty := ⟨u, hu_in⟩
    have h_eval := hb_mixed_eval s hs_in hs_out
    have hcard_in_pos : (0 : ℝ) < ((s ∩ X_opp).card : ℝ) := Nat.cast_pos.mpr hs_in.card_pos
    have hcard_in_le : ((s ∩ X_opp).card : ℝ) ≤ 3 := by exact_mod_cast hs_in_le
    have hcard_out_pos : (0 : ℝ) < ((s \ X_opp).card : ℝ) := Nat.cast_pos.mpr hs_out.card_pos
    have hcard_out_ge : (1 : ℝ) ≤ ((s \ X_opp).card : ℝ) := by exact_mod_cast hs_out.card_pos
    have hu_nout : u ∉ s \ X_opp := fun h => (Finset.mem_sdiff.mp h).2 hu
    have hbu_eq : b_ε s u = (1 - ε_col) / ((s ∩ X_opp).card : ℝ) := by
      rw [h_eval]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hu_in, hu_nout,
        ↓reduceIte, mul_zero, add_zero, mul_one_div]
    have hbu_ge : 7 / 24 ≤ b_ε s u := by
      rw [hbu_eq, le_div_iff₀ hcard_in_pos]
      linarith
    refine ⟨?_, ?_, hbu_ge, ?_, ?_, ?_⟩
    · rw [h_eval]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsub_in : s ∩ X_opp ⊆ X_opp := Finset.inter_subset_right
      have hzero_in : ∀ v ∈ X_opp, v ∉ s ∩ X_opp → simpBarycenter M.n (s ∩ X_opp) v = 0 := by
        intro v _ hv; simp [simpBarycenter, hv]
      have hsum1 : (∑ v ∈ X_opp, simpBarycenter M.n (s ∩ X_opp) v) = 1 := by
        rw [← Finset.sum_subset hsub_in hzero_in]
        exact hSimp_sum (s ∩ X_opp) hs_in
      have hsum2 : (∑ v ∈ X_opp, simpBarycenter M.n (s \ X_opp) v) = 0 :=
        Finset.sum_eq_zero (fun v hv => by
          have hnot : v ∉ s \ X_opp := fun h => (Finset.mem_sdiff.mp h).2 hv
          simp [simpBarycenter, hnot])
      rw [hsum1, hsum2]; ring
    · exact Finset.sum_eq_zero (fun v hv =>
        hb_out_zero s v (Finset.disjoint_right.mp hDisj_side hv))
    · intro j
      by_cases hj_s : j ∈ s
      · by_cases hj_X : j ∈ X_opp
        · have hj_in : j ∈ s ∩ X_opp := Finset.mem_inter.mpr ⟨hj_s, hj_X⟩
          have hj_nout : j ∉ s \ X_opp := fun h => (Finset.mem_sdiff.mp h).2 hj_X
          have hbj : b_ε s j = (1 - ε_col) / ((s ∩ X_opp).card : ℝ) := by
            rw [h_eval]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hj_in, hj_nout,
              ↓reduceIte, mul_zero, add_zero, mul_one_div]
          linarith
        · have hj_nin : j ∉ s ∩ X_opp := fun h => hj_X (Finset.mem_inter.mp h).2
          have hj_out : j ∈ s \ X_opp := Finset.mem_sdiff.mpr ⟨hj_s, hj_X⟩
          have hbj : b_ε s j = ε_col / ((s \ X_opp).card : ℝ) := by
            rw [h_eval]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hj_nin, hj_out,
              ↓reduceIte, mul_zero, zero_add, mul_one_div]
          have hbj_le : ε_col / ((s \ X_opp).card : ℝ) ≤ ε_col := by
            rw [div_le_iff₀ hcard_out_pos]
            linarith [mul_le_mul_of_nonneg_left hcard_out_ge (le_of_lt hε0)]
          linarith
      · rw [hb_out_zero s j hj_s]; linarith
    · intro hs_u v hvX hvu
      have hv_not_s : v ∉ s := by
        intro hvs
        have hv_in : v ∈ s ∩ X_opp := Finset.mem_inter.mpr ⟨hvs, hvX⟩
        rw [hs_u, Finset.mem_singleton] at hv_in
        exact hvu hv_in
      rw [hb_out_zero s v hv_not_s]
      linarith
    · intro v₁ hv₁X v₂ hv₂X hv₁u hv₂u hv₁₂
      have hv_val : ∀ v ∈ X_opp,
          b_ε s v = if v ∈ s ∩ X_opp then (1 - ε_col) / ((s ∩ X_opp).card : ℝ) else 0 := by
        intro v hvX
        have hv_nout : v ∉ s \ X_opp := fun h => (Finset.mem_sdiff.mp h).2 hvX
        rw [h_eval]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hv_nout,
          ↓reduceIte, mul_zero, add_zero]
        split_ifs <;> ring
      rw [hv_val v₁ hv₁X, hv_val v₂ hv₂X]
      constructor
      · have hcard_cases : (s ∩ X_opp).card = 1 ∨ (s ∩ X_opp).card = 2 ∨ (s ∩ X_opp).card = 3 := by
          have := hs_in.card_pos; omega
        rcases hcard_cases with hc1 | hc2 | hc3
        · have hnot1 : v₁ ∉ s ∩ X_opp := by
            intro h1
            have hsub : ({u, v₁} : Finset (Fin M.n)) ⊆ s ∩ X_opp := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hu_in
              · rw [Finset.mem_singleton.mp hx']; exact h1
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hv₁u.symm, hc1] at hle; omega
          have hnot2 : v₂ ∉ s ∩ X_opp := by
            intro h2
            have hsub : ({u, v₂} : Finset (Fin M.n)) ⊆ s ∩ X_opp := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hu_in
              · rw [Finset.mem_singleton.mp hx']; exact h2
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hv₂u.symm, hc1] at hle; omega
          simp only [hnot1, hnot2, ↓reduceIte]; linarith
        · have hnot_both : ¬ (v₁ ∈ s ∩ X_opp ∧ v₂ ∈ s ∩ X_opp) := by
            rintro ⟨h1, h2⟩
            have hsub : ({u, v₁, v₂} : Finset (Fin M.n)) ⊆ s ∩ X_opp := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hu_in
              · exact h1
              · exact h2
            have hcard3 : ({u, v₁, v₂} : Finset (Fin M.n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hv₁u.symm, hv₂u.symm]),
                  Finset.card_pair hv₁₂]
            have hle := Finset.card_le_card hsub
            rw [hcard3, hc2] at hle; omega
          rw [hc2]; push_cast
          by_cases h1 : v₁ ∈ s ∩ X_opp
          · have h2 : v₂ ∉ s ∩ X_opp := fun h2 => hnot_both ⟨h1, h2⟩
            simp only [h1, h2, ↓reduceIte]; linarith
          · by_cases h2 : v₂ ∈ s ∩ X_opp <;> simp only [h1, h2, ↓reduceIte] <;> linarith
        · rw [hc3]; push_cast
          by_cases h1 : v₁ ∈ s ∩ X_opp <;> by_cases h2 : v₂ ∈ s ∩ X_opp <;>
            simp only [h1, h2, ↓reduceIte] <;> linarith
      · intro hs_u
        rw [hs_u]
        simp only [Finset.mem_singleton, hv₁u, hv₂u, ↓reduceIte]
        linarith

  
  have hL_single : ∀ (s : Finset (Fin M.n)) (hs : s ∈ fc1cSdFinset M),
      L_bary (Pi.single (fc1cSdEquiv M ⟨s, hs⟩) (1 : ℝ)) = b_ε s := by
    intro s hs
    rw [hL_def, hb_def]
    change (∑ j : Fin (fc1cSdCard M),
      ((Pi.single (fc1cSdEquiv M ⟨s, hs⟩) (1 : ℝ) : Fin (fc1cSdCard M) → ℝ) j) •
        cut2shWeightedBary M.n X_opp ε_col (((fc1cSdEquiv M).symm j).1)) =
      cut2shWeightedBary M.n X_opp ε_col s
    rw [Fintype.sum_eq_single (fc1cSdEquiv M ⟨s, hs⟩) (fun j hj => by simp [hj])]
    simp

  have hUnpack : ∀ y ∈ surf2Carrier (fc1cSdCard M) Lid,
      ∃ (s₁ s₂ s₃ : Finset (Fin M.n)) (w₁ : Fin M.n)
        (hs1 : s₁ ∈ fc1cSdFinset M) (hs2 : s₂ ∈ fc1cSdFinset M) (hs3 : s₃ ∈ fc1cSdFinset M)
        (v₁ v₂ v₃ : Fin (fc1cSdCard M)),
        v₁ = fc1cSdEquiv M ⟨s₁, hs1⟩ ∧
        v₂ = fc1cSdEquiv M ⟨s₂, hs2⟩ ∧
        v₃ = fc1cSdEquiv M ⟨s₃, hs3⟩ ∧
        (s₁, s₂, s₃) ∈ cut2shLidFlagFinset M X_opp u ∧
        w₁ ∉ X_opp ∧ u ≠ w₁ ∧ s₁ = {u, w₁} ∧
        s₁.card = 2 ∧ s₂.card = 3 ∧ s₃.card = 4 ∧
        s₁ ⊂ s₂ ∧ s₂ ⊂ s₃ ∧
        (s₃ ∩ X_opp).card ≤ 3 ∧ Disjoint s₃ X_side ∧
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        0 ≤ y v₁ ∧ 0 ≤ y v₂ ∧ 0 ≤ y v₃ ∧
        y v₁ + y v₂ + y v₃ = 1 ∧
        (∀ i : Fin (fc1cSdCard M), i ∉ ({v₁, v₂, v₃} : Finset (Fin (fc1cSdCard M))) → y i = 0) ∧
        y = (y v₁) • Pi.single v₁ (1 : ℝ) + (y v₂) • Pi.single v₂ (1 : ℝ) +
            (y v₃) • Pi.single v₃ (1 : ℝ) ∧
        L_bary y = (y v₁) • b_ε s₁ + (y v₂) • b_ε s₂ + (y v₃) • b_ε s₃ := by
    rintro y ⟨f, hf_Lid, hy_simp⟩
    rw [hLid_def] at hf_Lid
    dsimp only [cut2shLidTris] at hf_Lid
    rcases List.mem_map.mp hf_Lid with ⟨⟨⟨s₁, s₂, s₃⟩, hfl⟩, _, hf_eq⟩
    have hfl_filt := Finset.mem_filter.mp hfl
    have hmem_prod := hfl_filt.1
    have hs1 : s₁ ∈ fc1cSdFinset M := (Finset.mem_product.mp hmem_prod).1
    have hs23 := (Finset.mem_product.mp hmem_prod).2
    have hs2 : s₂ ∈ fc1cSdFinset M := (Finset.mem_product.mp hs23).1
    have hs3 : s₃ ∈ fc1cSdFinset M := (Finset.mem_product.mp hs23).2
    rcases hfl_filt.2 with ⟨hs1_card, hu_s1, hnot_sub1, h12, h23, ⟨t', ht'_mem, hs3_eq⟩⟩
    dsimp only at hs1_card hu_s1 hnot_sub1 h12 h23 hs3_eq hf_eq
    have ht'_spec := hTets t' ht'_mem
    have hs3_card : s₃.card = 4 := hs3_eq ▸ ht'_spec.1
    have hlt12 : s₁.card < s₂.card := Finset.card_lt_card h12
    have hlt23 : s₂.card < s₃.card := Finset.card_lt_card h23
    have hs2_card : s₂.card = 3 := by omega
    obtain ⟨w₁, hw₁_s1, hw₁_nX⟩ := Finset.not_subset.mp hnot_sub1
    have huw₁ : u ≠ w₁ := fun h => hw₁_nX (h ▸ hu)
    have hs1_pair : s₁ = {u, w₁} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hs1_card, Finset.card_pair huw₁])
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu_s1
      · rw [Finset.mem_singleton.mp hx']; exact hw₁_s1
    have hs3_in_le : (s₃ ∩ X_opp).card ≤ 3 := by
      have hle4 : (s₃ ∩ X_opp).card ≤ 4 := by
        rw [← hs3_card]; exact Finset.card_le_card Finset.inter_subset_left
      by_contra hgt
      have heq4 : (s₃ ∩ X_opp).card = 4 := by omega
      have heq_set : s₃ ∩ X_opp = s₃ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hs3_card, heq4])
      have hsub : zhTetFinset t' ⊆ X_opp := by
        rw [← hs3_eq, ← heq_set]; exact Finset.inter_subset_right
      exact ht'_spec.2.1 hsub
    have hu_s3 : u ∈ s₃ := h23.1 (h12.1 hu_s1)
    have hDisj3 : Disjoint s₃ X_side := by
      rw [hs3_eq]
      exact ht'_spec.2.2 ⟨u, Finset.mem_inter.mpr ⟨hs3_eq ▸ hu_s3, hu⟩⟩
    obtain ⟨v₁, hv1_def⟩ : ∃ v, v = fc1cSdEquiv M ⟨s₁, hs1⟩ := ⟨_, rfl⟩
    obtain ⟨v₂, hv2_def⟩ : ∃ v, v = fc1cSdEquiv M ⟨s₂, hs2⟩ := ⟨_, rfl⟩
    obtain ⟨v₃, hv3_def⟩ : ∃ v, v = fc1cSdEquiv M ⟨s₃, hs3⟩ := ⟨_, rfl⟩
    have hf_v : ({v₁, v₂, v₃} : Finset (Fin (fc1cSdCard M))) = f := by
      rw [hv1_def, hv2_def, hv3_def]; exact hf_eq
    rw [← hf_v] at hy_simp
    have hv12 : v₁ ≠ v₂ := by
      intro h
      rw [hv1_def, hv2_def] at h
      have hs_eq : s₁ = s₂ := congrArg Subtype.val ((fc1cSdEquiv M).injective h)
      rw [hs_eq] at hs1_card; omega
    have hv13 : v₁ ≠ v₃ := by
      intro h
      rw [hv1_def, hv3_def] at h
      have hs_eq : s₁ = s₃ := congrArg Subtype.val ((fc1cSdEquiv M).injective h)
      rw [hs_eq] at hs1_card; omega
    have hv23 : v₂ ≠ v₃ := by
      intro h
      rw [hv2_def, hv3_def] at h
      have hs_eq : s₂ = s₃ := congrArg Subtype.val ((fc1cSdEquiv M).injective h)
      rw [hs_eq] at hs2_card; omega
    rcases hy_simp with ⟨hy_nonneg, hy_sum, hy_supp⟩
    have hsum3 : y v₁ + y v₂ + y v₃ = 1 := by
      have hsub_sum : ∑ i ∈ ({v₁, v₂, v₃} : Finset (Fin (fc1cSdCard M))), y i =
          ∑ i : Fin (fc1cSdCard M), y i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hy_supp i hi)
      rw [Finset.sum_insert (by simp [hv12, hv13]),
          Finset.sum_insert (by simp [hv23]),
          Finset.sum_singleton, hy_sum] at hsub_sum
      linarith
    have hy_decomp : y = (y v₁) • Pi.single v₁ (1 : ℝ) + (y v₂) • Pi.single v₂ (1 : ℝ) +
        (y v₃) • Pi.single v₃ (1 : ℝ) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi1 : i = v₁
      · subst hi1; simp [hv12, hv13]
      · by_cases hi2 : i = v₂
        · subst hi2; simp [hi1, hv23]
        · by_cases hi3 : i = v₃
          · subst hi3; simp [hi1, hi2]
          · have hnot : i ∉ ({v₁, v₂, v₃} : Finset (Fin (fc1cSdCard M))) := by
              simp [hi1, hi2, hi3]
            rw [hy_supp i hnot]; simp [hi1, hi2, hi3]
    have hLy : L_bary y = (y v₁) • b_ε s₁ + (y v₂) • b_ε s₂ + (y v₃) • b_ε s₃ := by
      conv_lhs => rw [hy_decomp]
      rw [map_add, map_add, map_smul, map_smul, map_smul,
          hv1_def, hv2_def, hv3_def,
          hL_single s₁ hs1, hL_single s₂ hs2, hL_single s₃ hs3]
    exact ⟨s₁, s₂, s₃, w₁, hs1, hs2, hs3, v₁, v₂, v₃,
      hv1_def, hv2_def, hv3_def, hfl, hw₁_nX, huw₁, hs1_pair,
      hs1_card, hs2_card, hs3_card, h12, h23, hs3_in_le, hDisj3,
      hv12, hv13, hv23, hy_nonneg v₁, hy_nonneg v₂, hy_nonneg v₃,
      hsum3, hy_supp, hy_decomp, hLy⟩

  
  have hFlagInj : ∀ (s₁ s₂ s₃ s'₁ s'₂ s'₃ : Finset (Fin M.n)) (w₁ w'₁ : Fin M.n)
      (μ₁ μ₂ μ₃ μ'₁ μ'₂ μ'₃ : ℝ) (q : Fin M.n → ℝ),
      w₁ ∉ X_opp → u ≠ w₁ → s₁ = {u, w₁} →
      s₁.card = 2 → s₂.card = 3 → s₃.card = 4 → s₁ ⊂ s₂ → s₂ ⊂ s₃ →
      w'₁ ∉ X_opp → u ≠ w'₁ → s'₁ = {u, w'₁} →
      s'₁.card = 2 → s'₂.card = 3 → s'₃.card = 4 → s'₁ ⊂ s'₂ → s'₂ ⊂ s'₃ →
      0 ≤ μ₁ → 0 ≤ μ₂ → 0 ≤ μ₃ → μ₁ + μ₂ + μ₃ = 1 →
      0 ≤ μ'₁ → 0 ≤ μ'₂ → 0 ≤ μ'₃ → μ'₁ + μ'₂ + μ'₃ = 1 →
      q = μ₁ • b_ε s₁ + μ₂ • b_ε s₂ + μ₃ • b_ε s₃ →
      q = μ'₁ • b_ε s'₁ + μ'₂ • b_ε s'₂ + μ'₃ • b_ε s'₃ →
      (μ₁ ≠ 0 → s₁ = s'₁) ∧ (μ₂ ≠ 0 → s₂ = s'₂) ∧ (μ₃ ≠ 0 → s₃ = s'₃) ∧
      μ₁ = μ'₁ ∧ μ₂ = μ'₂ ∧ μ₃ = μ'₃ := by
    intro s₁ s₂ s₃ s'₁ s'₂ s'₃ w₁ w'₁ μ₁ μ₂ μ₃ μ'₁ μ'₂ μ'₃ q
      hw₁_nX huw₁ hs1_pair hs1_card hs2_card hs3_card h12 h23
      hw'₁_nX huw'₁ hs'1_pair hs'1_card hs'2_card hs'3_card h'12 h'23
      hμ1 hμ2 hμ3 hμ_sum hμ'1 hμ'2 hμ'3 hμ'_sum hq_y hq_y'

    
    have hCommonChain : ∀ (t₁ t₂ t₃ : Finset (Fin M.n)),
        t₁.Nonempty → t₁ ⊂ t₂ → t₂ ⊂ t₃ →
        (μ₁ ≠ 0 → s₁ = t₁) → (μ₂ ≠ 0 → s₂ = t₂) → (μ₃ ≠ 0 → s₃ = t₃) →
        (μ'₁ ≠ 0 → s'₁ = t₁) → (μ'₂ ≠ 0 → s'₂ = t₂) → (μ'₃ ≠ 0 → s'₃ = t₃) →
        (μ₁ ≠ 0 → s₁ = s'₁) ∧ (μ₂ ≠ 0 → s₂ = s'₂) ∧ (μ₃ ≠ 0 → s₃ = s'₃) ∧
        μ₁ = μ'₁ ∧ μ₂ = μ'₂ ∧ μ₃ = μ'₃ := by
      intro t₁ t₂ t₃ ht1_ne ht12 ht23 hc1 hc2 hc3 hc'1 hc'2 hc'3
      have hterm : ∀ (μ : ℝ) (s t : Finset (Fin M.n)), (μ ≠ 0 → s = t) → μ • b_ε s = μ • b_ε t := by
        intro μ s t h
        rcases eq_or_ne μ 0 with rfl | h0
        · simp
        · rw [h h0]
      have hq1 : q = μ₁ • b_ε t₁ + μ₂ • b_ε t₂ + μ₃ • b_ε t₃ := by
        rw [hq_y, hterm μ₁ s₁ t₁ hc1, hterm μ₂ s₂ t₂ hc2, hterm μ₃ s₃ t₃ hc3]
      have hq2 : q = μ'₁ • b_ε t₁ + μ'₂ • b_ε t₂ + μ'₃ • b_ε t₃ := by
        rw [hq_y', hterm μ'₁ s'₁ t₁ hc'1, hterm μ'₂ s'₂ t₂ hc'2, hterm μ'₃ s'₃ t₃ hc'3]
      have hdiff : ∀ j : Fin M.n,
          (μ₁ - μ'₁) * b_ε t₁ j + (μ₂ - μ'₂) * b_ε t₂ j + (μ₃ - μ'₃) * b_ε t₃ j = 0 := by
        intro j
        have heqj := congrFun (hq1.symm.trans hq2) j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heqj
        linarith
      obtain ⟨x₃, hx₃_in, hx₃_not⟩ := Finset.exists_of_ssubset ht23
      have hx₃_not1 : x₃ ∉ t₁ := fun h => hx₃_not (ht12.1 h)
      have hd3 := hdiff x₃
      rw [hb_out_zero t₁ x₃ hx₃_not1, hb_out_zero t₂ x₃ hx₃_not] at hd3
      have hd3' : (μ₃ - μ'₃) * b_ε t₃ x₃ = 0 := by linarith
      have hμ3_eq : μ₃ = μ'₃ := by
        have := (mul_eq_zero.mp hd3').resolve_right (ne_of_gt (hb_in_pos t₃ x₃ hx₃_in))
        linarith
      obtain ⟨x₂, hx₂_in, hx₂_not1⟩ := Finset.exists_of_ssubset ht12
      have hd2 := hdiff x₂
      rw [hμ3_eq, hb_out_zero t₁ x₂ hx₂_not1] at hd2
      have hd2' : (μ₂ - μ'₂) * b_ε t₂ x₂ = 0 := by linarith
      have hμ2_eq : μ₂ = μ'₂ := by
        have := (mul_eq_zero.mp hd2').resolve_right (ne_of_gt (hb_in_pos t₂ x₂ hx₂_in))
        linarith
      obtain ⟨x₁, hx₁_in⟩ := ht1_ne
      have hd1 := hdiff x₁
      rw [hμ3_eq, hμ2_eq] at hd1
      have hd1' : (μ₁ - μ'₁) * b_ε t₁ x₁ = 0 := by linarith
      have hμ1_eq : μ₁ = μ'₁ := by
        have := (mul_eq_zero.mp hd1').resolve_right (ne_of_gt (hb_in_pos t₁ x₁ hx₁_in))
        linarith
      exact ⟨fun h => (hc1 h).trans (hc'1 (hμ1_eq ▸ h)).symm,
             fun h => (hc2 h).trans (hc'2 (hμ2_eq ▸ h)).symm,
             fun h => (hc3 h).trans (hc'3 (hμ3_eq ▸ h)).symm,
             hμ1_eq, hμ2_eq, hμ3_eq⟩

    
    obtain ⟨S_max, hmem_Smax⟩ : ∃ S : Finset (Fin M.n), ∀ j : Fin M.n, j ∈ S ↔ 0 < q j :=
      ⟨@Finset.filter _ (fun j : Fin M.n => 0 < q j) (Classical.decPred _) Finset.univ,
       fun j => by simp⟩

    have hSupp_stratum : ∀ (a₁ a₂ a₃ : Finset (Fin M.n)) (c₁ c₂ c₃ : ℝ),
        a₁ ⊂ a₂ → a₂ ⊂ a₃ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
        q = c₁ • b_ε a₁ + c₂ • b_ε a₂ + c₃ • b_ε a₃ →
        (0 < c₃ ∧ S_max = a₃) ∨
        (c₃ = 0 ∧ 0 < c₂ ∧ S_max = a₂) ∨
        (c₃ = 0 ∧ c₂ = 0 ∧ S_max = a₁) := by
      intro a₁ a₂ a₃ c₁ c₂ c₃ ha12 ha23 hc1 hc2 hc3 hcsum hq_eq
      have hpos_iff : ∀ j : Fin M.n,
          j ∈ S_max ↔ (0 < c₁ ∧ j ∈ a₁) ∨ (0 < c₂ ∧ j ∈ a₂) ∨ (0 < c₃ ∧ j ∈ a₃) := by
        intro j
        rw [hmem_Smax j]
        have hqj : q j = c₁ * b_ε a₁ j + c₂ * b_ε a₂ j + c₃ * b_ε a₃ j := by
          rw [hq_eq]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hqj]
        have hn1 := mul_nonneg hc1 (hb_nonneg a₁ j)
        have hn2 := mul_nonneg hc2 (hb_nonneg a₂ j)
        have hn3 := mul_nonneg hc3 (hb_nonneg a₃ j)
        constructor
        · intro hpos
          by_contra hall
          have hz1 : c₁ * b_ε a₁ j = 0 := by
            rcases lt_or_eq_of_le hc1 with hc1' | rfl
            · have hj1 : j ∉ a₁ := fun hj => hall (Or.inl ⟨hc1', hj⟩)
              rw [hb_out_zero a₁ j hj1, mul_zero]
            · ring
          have hz2 : c₂ * b_ε a₂ j = 0 := by
            rcases lt_or_eq_of_le hc2 with hc2' | rfl
            · have hj2 : j ∉ a₂ := fun hj => hall (Or.inr (Or.inl ⟨hc2', hj⟩))
              rw [hb_out_zero a₂ j hj2, mul_zero]
            · ring
          have hz3 : c₃ * b_ε a₃ j = 0 := by
            rcases lt_or_eq_of_le hc3 with hc3' | rfl
            · have hj3 : j ∉ a₃ := fun hj => hall (Or.inr (Or.inr ⟨hc3', hj⟩))
              rw [hb_out_zero a₃ j hj3, mul_zero]
            · ring
          linarith
        · rintro (⟨hc1', hj1⟩ | ⟨hc2', hj2⟩ | ⟨hc3', hj3⟩)
          · linarith [mul_pos hc1' (hb_in_pos a₁ j hj1)]
          · linarith [mul_pos hc2' (hb_in_pos a₂ j hj2)]
          · linarith [mul_pos hc3' (hb_in_pos a₃ j hj3)]
      rcases lt_or_eq_of_le hc3 with hc3_pos | hc3_zero
      · left
        refine ⟨hc3_pos, Finset.ext fun j => ?_⟩
        rw [hpos_iff j]
        exact ⟨fun h => by
          rcases h with ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨_, hj⟩
          · exact ha23.1 (ha12.1 hj)
          · exact ha23.1 hj
          · exact hj,
          fun hj => Or.inr (Or.inr ⟨hc3_pos, hj⟩)⟩
      · have hc3_z : c₃ = 0 := hc3_zero.symm
        rcases lt_or_eq_of_le hc2 with hc2_pos | hc2_zero
        · right; left
          refine ⟨hc3_z, hc2_pos, Finset.ext fun j => ?_⟩
          rw [hpos_iff j]
          exact ⟨fun h => by
            rcases h with ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨hc3', _⟩
            · exact ha12.1 hj
            · exact hj
            · linarith,
            fun hj => Or.inr (Or.inl ⟨hc2_pos, hj⟩)⟩
        · right; right
          have hc2_z : c₂ = 0 := hc2_zero.symm
          have hc1_pos : 0 < c₁ := by linarith
          refine ⟨hc3_z, hc2_z, Finset.ext fun j => ?_⟩
          rw [hpos_iff j]
          exact ⟨fun h => by
            rcases h with ⟨_, hj⟩ | ⟨hc2', _⟩ | ⟨hc3', _⟩
            · exact hj
            · linarith
            · linarith,
            fun hj => Or.inl ⟨hc1_pos, hj⟩⟩

    have hSt_y := hSupp_stratum s₁ s₂ s₃ μ₁ μ₂ μ₃ h12 h23 hμ1 hμ2 hμ3 hμ_sum hq_y
    have hSt_y' := hSupp_stratum s'₁ s'₂ s'₃ μ'₁ μ'₂ μ'₃ h'12 h'23 hμ'1 hμ'2 hμ'3 hμ'_sum hq_y'
    have hs1_ne : s₁.Nonempty := ⟨u, by rw [hs1_pair]; simp⟩

    rcases hSt_y with ⟨_, hS3⟩ | ⟨hμ3_0, _, hS2⟩ | ⟨hμ3_0, hμ2_0, hS1⟩
    · 
      have hS_card : S_max.card = 4 := by rw [hS3]; exact hs3_card
      have hS'3 : S_max = s'₃ := by
        rcases hSt_y' with ⟨_, hS'3⟩ | ⟨_, _, hS'2⟩ | ⟨_, _, hS'1⟩
        · exact hS'3
        · exfalso; rw [hS'2] at hS_card; omega
        · exfalso; rw [hS'1] at hS_card; omega
      by_cases hs1_eq : s₁ = s'₁
      · by_cases hs2_eq : s₂ = s'₂
        · 
          exact hCommonChain s₁ s₂ S_max hs1_ne h12 (by rw [hS3]; exact h23)
            (fun _ => rfl) (fun _ => rfl) (fun _ => hS3.symm)
            (fun _ => hs1_eq.symm) (fun _ => hs2_eq.symm) (fun _ => hS'3.symm)
        · 
          have hcard_sd : (s₂ \ s₁).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card h12.1
            omega
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_sd
          have ha_mem_sd : a ∈ s₂ \ s₁ := by rw [ha_eq]; simp
          have ha_s2 : a ∈ s₂ := (Finset.mem_sdiff.mp ha_mem_sd).1
          have ha_ns1 : a ∉ s₁ := (Finset.mem_sdiff.mp ha_mem_sd).2
          have hs2_ins : s₂ = insert a s₁ := by
            calc s₂ = (s₂ \ s₁) ∪ s₁ := (Finset.sdiff_union_of_subset h12.1).symm
              _ = {a} ∪ s₁ := by rw [ha_eq]
              _ = insert a s₁ := Finset.singleton_union a s₁
          have h'12_s1 : s₁ ⊂ s'₂ := by rw [hs1_eq]; exact h'12
          have hcard_sd' : (s'₂ \ s₁).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card h'12_s1.1
            omega
          obtain ⟨b, hb_eq_sd⟩ := Finset.card_eq_one.mp hcard_sd'
          have hb_mem_sd : b ∈ s'₂ \ s₁ := by rw [hb_eq_sd]; simp
          have hb_s'2 : b ∈ s'₂ := (Finset.mem_sdiff.mp hb_mem_sd).1
          have hb_ns1 : b ∉ s₁ := (Finset.mem_sdiff.mp hb_mem_sd).2
          have hs'2_ins : s'₂ = insert b s₁ := by
            calc s'₂ = (s'₂ \ s₁) ∪ s₁ := (Finset.sdiff_union_of_subset h'12_s1.1).symm
              _ = {b} ∪ s₁ := by rw [hb_eq_sd]
              _ = insert b s₁ := Finset.singleton_union b s₁
          have hab : a ≠ b := fun h => hs2_eq (by rw [hs2_ins, hs'2_ins, h])
          have ha_S : a ∈ S_max := by rw [hS3]; exact h23.1 ha_s2
          have hb_S : b ∈ S_max := by rw [hS'3]; exact h'23.1 hb_s'2
          have hu_S : u ∈ S_max := by rw [hS3]; exact h23.1 (h12.1 (by rw [hs1_pair]; simp))
          have hw₁_S : w₁ ∈ S_max := by rw [hS3]; exact h23.1 (h12.1 (by rw [hs1_pair]; simp))
          have ha_u : a ≠ u := fun h => ha_ns1 (by rw [hs1_pair]; simp [h])
          have ha_w₁ : a ≠ w₁ := fun h => ha_ns1 (by rw [hs1_pair]; simp [h])
          have hb_u : b ≠ u := fun h => hb_ns1 (by rw [hs1_pair]; simp [h])
          have hb_w₁ : b ≠ w₁ := fun h => hb_ns1 (by rw [hs1_pair]; simp [h])
          have hS_quad : S_max = {b, a, u, w₁} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact hb_S
              · exact ha_S
              · exact hu_S
              · exact hw₁_S
            · rw [hS_card,
                  Finset.card_insert_of_notMem (by simp [hab.symm, hb_u, hb_w₁]),
                  Finset.card_insert_of_notMem (by simp [ha_u, ha_w₁]),
                  Finset.card_pair huw₁]
          by_cases h_iff : (a ∈ X_opp ↔ b ∈ X_opp)
          · 
            have hb_S_ab : b_ε S_max a = b_ε S_max b := hb_symm S_max a b ha_S hb_S h_iff
            have hb_s1_a : b_ε s₁ a = 0 := hb_out_zero s₁ a ha_ns1
            have hb_s1_b : b_ε s₁ b = 0 := hb_out_zero s₁ b hb_ns1
            have hb_s2_b : b_ε s₂ b = 0 :=
              hb_out_zero s₂ b (by rw [hs2_ins]; simp [hab.symm, hb_ns1])
            have hb_s'2_a : b_ε s'₂ a = 0 :=
              hb_out_zero s'₂ a (by rw [hs'2_ins]; simp [hab, ha_ns1])
            have hb_s2_a_pos : 0 < b_ε s₂ a := hb_in_pos s₂ a ha_s2
            have hb_s'2_b_pos : 0 < b_ε s'₂ b := hb_in_pos s'₂ b hb_s'2
            have hqa_y : q a - q b = μ₂ * b_ε s₂ a := by
              have h1 := congrFun hq_y a; have h2 := congrFun hq_y b
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
              rw [← hS3, hb_s1_a, hb_S_ab] at h1
              rw [← hS3, hb_s1_b, hb_s2_b] at h2
              linarith
            have hqa_y' : q a - q b = - (μ'₂ * b_ε s'₂ b) := by
              have h1 := congrFun hq_y' a; have h2 := congrFun hq_y' b
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
              rw [← hs1_eq, ← hS'3, hb_s1_a, hb_s'2_a, hb_S_ab] at h1
              rw [← hs1_eq, ← hS'3, hb_s1_b] at h2
              linarith
            have hn_a : 0 ≤ μ₂ * b_ε s₂ a := mul_nonneg hμ2 (le_of_lt hb_s2_a_pos)
            have hn_b : 0 ≤ μ'₂ * b_ε s'₂ b := mul_nonneg hμ'2 (le_of_lt hb_s'2_b_pos)
            have hz_a : μ₂ * b_ε s₂ a = 0 := by linarith
            have hz_b : μ'₂ * b_ε s'₂ b = 0 := by linarith
            have hμ2_0 : μ₂ = 0 := (mul_eq_zero.mp hz_a).resolve_right (ne_of_gt hb_s2_a_pos)
            have hμ'2_0 : μ'₂ = 0 := (mul_eq_zero.mp hz_b).resolve_right (ne_of_gt hb_s'2_b_pos)
            exact hCommonChain s₁ s₂ S_max hs1_ne h12 (by rw [hS3]; exact h23)
              (fun _ => rfl) (fun _ => rfl) (fun _ => hS3.symm)
              (fun _ => hs1_eq.symm) (fun h => absurd hμ'2_0 h) (fun _ => hS'3.symm)
          · 
            have hQ1_calc : ∀ (u₁_el w₂_el : Fin M.n),
                u₁_el ∉ s₁ → w₂_el ∉ s₁ → u₁_el ∈ X_opp → w₂_el ∉ X_opp →
                (ε_col * b_ε s₁ u₁_el - (1 - ε_col) * b_ε s₁ w₂_el = 0) ∧
                (ε_col * b_ε ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) u₁_el -
                  (1 - ε_col) * b_ε ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) w₂_el = 0) ∧
                (ε_col * b_ε (insert u₁_el s₁) u₁_el -
                  (1 - ε_col) * b_ε (insert u₁_el s₁) w₂_el = ε_col * (1 - ε_col) / 2) ∧
                (ε_col * b_ε (insert w₂_el s₁) u₁_el -
                  (1 - ε_col) * b_ε (insert w₂_el s₁) w₂_el = -(ε_col * (1 - ε_col) / 2)) := by
              intro u₁_el w₂_el hu₁_ns1 hw₂_ns1 hu₁_X hw₂_nX
              have hu₁_ne_w₂ : u₁_el ≠ w₂_el := fun h => hw₂_nX (h ▸ hu₁_X)
              have hu₁_ne_u : u₁_el ≠ u := fun h => hu₁_ns1 (by rw [hs1_pair]; simp [h])
              have hw₂_ne_w₁ : w₂_el ≠ w₁ := fun h => hw₂_ns1 (by rw [hs1_pair]; simp [h])
              have hQ_s1 : ε_col * b_ε s₁ u₁_el - (1 - ε_col) * b_ε s₁ w₂_el = 0 := by
                rw [hb_out_zero s₁ u₁_el hu₁_ns1, hb_out_zero s₁ w₂_el hw₂_ns1]; ring
              have hT4_in : ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) ∩ X_opp = {u₁_el, u} := by
                ext x
                simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hx, hxX⟩ => by
                  rcases hx with rfl | rfl | rfl | rfl
                  · left; rfl
                  · exact absurd hxX hw₂_nX
                  · right; rfl
                  · exact absurd hxX hw₁_nX,
                  fun hx => by
                  rcases hx with rfl | rfl
                  · exact ⟨Or.inl rfl, hu₁_X⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu⟩⟩
              have hT4_out : ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) \ X_opp = {w₂_el, w₁} := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hx, hxnX⟩ => by
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact absurd hu₁_X hxnX
                  · left; rfl
                  · exact absurd hu hxnX
                  · right; rfl,
                  fun hx => by
                  rcases hx with rfl | rfl
                  · exact ⟨Or.inr (Or.inl rfl), hw₂_nX⟩
                  · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw₁_nX⟩⟩
              have hQ_T4 : ε_col * b_ε ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) u₁_el -
                  (1 - ε_col) * b_ε ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) w₂_el = 0 := by
                have hin : (({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) ∩ X_opp).Nonempty := by
                  rw [hT4_in]; simp
                have hout : (({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) \ X_opp).Nonempty := by
                  rw [hT4_out]; simp
                have h_ev := hb_mixed_eval {u₁_el, w₂_el, u, w₁} hin hout
                have hcard_in : (({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) ∩ X_opp).card = 2 := by
                  rw [hT4_in, Finset.card_pair hu₁_ne_u]
                have hcard_out : (({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) \ X_opp).card = 2 := by
                  rw [hT4_out, Finset.card_pair hw₂_ne_w₁]
                have hu₁_in : u₁_el ∈ ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) ∩ X_opp := by
                  rw [hT4_in]; simp
                have hu₁_nout : u₁_el ∉ ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) \ X_opp :=
                  fun h => (Finset.mem_sdiff.mp h).2 hu₁_X
                have hw₂_nin : w₂_el ∉ ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) ∩ X_opp :=
                  fun h => hw₂_nX (Finset.mem_inter.mp h).2
                have hw₂_out : w₂_el ∈ ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) \ X_opp := by
                  rw [hT4_out]; simp
                have hv1 : b_ε ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) u₁_el = (1 - ε_col) / 2 := by
                  rw [h_ev]
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
                    hu₁_in, hu₁_nout, ↓reduceIte, hcard_in, Nat.cast_ofNat]; ring
                have hv2 : b_ε ({u₁_el, w₂_el, u, w₁} : Finset (Fin M.n)) w₂_el = ε_col / 2 := by
                  rw [h_ev]
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
                    hw₂_nin, hw₂_out, ↓reduceIte, hcard_out, Nat.cast_ofNat]; ring
                rw [hv1, hv2]; ring
              have hInsU_in : insert u₁_el s₁ ∩ X_opp = {u₁_el, u} := by
                ext x
                simp only [hs1_pair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hx, hxX⟩ => by
                  rcases hx with rfl | rfl | rfl
                  · left; rfl
                  · right; rfl
                  · exact absurd hxX hw₁_nX,
                  fun hx => by
                  rcases hx with rfl | rfl
                  · exact ⟨Or.inl rfl, hu₁_X⟩
                  · exact ⟨Or.inr (Or.inl rfl), hu⟩⟩
              have hInsU_out : insert u₁_el s₁ \ X_opp = {w₁} := by
                ext x
                simp only [hs1_pair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hx, hxnX⟩ => by
                  rcases hx with rfl | rfl | rfl
                  · exact absurd hu₁_X hxnX
                  · exact absurd hu hxnX
                  · rfl,
                  fun hx => ⟨Or.inr (Or.inr hx), hx ▸ hw₁_nX⟩⟩
              have hQ_insU : ε_col * b_ε (insert u₁_el s₁) u₁_el -
                  (1 - ε_col) * b_ε (insert u₁_el s₁) w₂_el = ε_col * (1 - ε_col) / 2 := by
                have hin : (insert u₁_el s₁ ∩ X_opp).Nonempty := by rw [hInsU_in]; simp
                have hout : (insert u₁_el s₁ \ X_opp).Nonempty := by rw [hInsU_out]; simp
                have h_ev := hb_mixed_eval (insert u₁_el s₁) hin hout
                have hcard_in : (insert u₁_el s₁ ∩ X_opp).card = 2 := by
                  rw [hInsU_in, Finset.card_pair hu₁_ne_u]
                have hu₁_in : u₁_el ∈ insert u₁_el s₁ ∩ X_opp := by rw [hInsU_in]; simp
                have hu₁_nout : u₁_el ∉ insert u₁_el s₁ \ X_opp :=
                  fun h => (Finset.mem_sdiff.mp h).2 hu₁_X
                have hv1 : b_ε (insert u₁_el s₁) u₁_el = (1 - ε_col) / 2 := by
                  rw [h_ev]
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
                    hu₁_in, hu₁_nout, ↓reduceIte, hcard_in, Nat.cast_ofNat]; ring
                have hv2 : b_ε (insert u₁_el s₁) w₂_el = 0 :=
                  hb_out_zero (insert u₁_el s₁) w₂_el (by simp [hu₁_ne_w₂.symm, hw₂_ns1])
                rw [hv1, hv2]; ring
              have hInsW_in : insert w₂_el s₁ ∩ X_opp = {u} := by
                ext x
                simp only [hs1_pair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hx, hxX⟩ => by
                  rcases hx with rfl | rfl | rfl
                  · exact absurd hxX hw₂_nX
                  · rfl
                  · exact absurd hxX hw₁_nX,
                  fun hx => ⟨Or.inr (Or.inl hx), hx ▸ hu⟩⟩
              have hInsW_out : insert w₂_el s₁ \ X_opp = {w₂_el, w₁} := by
                ext x
                simp only [hs1_pair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hx, hxnX⟩ => by
                  rcases hx with rfl | rfl | rfl
                  · left; rfl
                  · exact absurd hu hxnX
                  · right; rfl,
                  fun hx => by
                  rcases hx with rfl | rfl
                  · exact ⟨Or.inl rfl, hw₂_nX⟩
                  · exact ⟨Or.inr (Or.inr rfl), hw₁_nX⟩⟩
              have hQ_insW : ε_col * b_ε (insert w₂_el s₁) u₁_el -
                  (1 - ε_col) * b_ε (insert w₂_el s₁) w₂_el = -(ε_col * (1 - ε_col) / 2) := by
                have hin : (insert w₂_el s₁ ∩ X_opp).Nonempty := by rw [hInsW_in]; simp
                have hout : (insert w₂_el s₁ \ X_opp).Nonempty := by rw [hInsW_out]; simp
                have h_ev := hb_mixed_eval (insert w₂_el s₁) hin hout
                have hcard_out : (insert w₂_el s₁ \ X_opp).card = 2 := by
                  rw [hInsW_out, Finset.card_pair hw₂_ne_w₁]
                have hw₂_nin : w₂_el ∉ insert w₂_el s₁ ∩ X_opp :=
                  fun h => hw₂_nX (Finset.mem_inter.mp h).2
                have hw₂_out : w₂_el ∈ insert w₂_el s₁ \ X_opp := by rw [hInsW_out]; simp
                have hv1 : b_ε (insert w₂_el s₁) u₁_el = 0 :=
                  hb_out_zero (insert w₂_el s₁) u₁_el (by simp [hu₁_ne_w₂, hu₁_ns1])
                have hv2 : b_ε (insert w₂_el s₁) w₂_el = ε_col / 2 := by
                  rw [h_ev]
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
                    hw₂_nin, hw₂_out, ↓reduceIte, hcard_out, Nat.cast_ofNat]; ring
                rw [hv1, hv2]; ring
              exact ⟨hQ_s1, hQ_T4, hQ_insU, hQ_insW⟩

            have hprod_pos : 0 < ε_col * (1 - ε_col) / 2 :=
              div_pos (mul_pos hε0 h1mε_pos) (by norm_num)
            have hQ_lin : ∀ (u₁_el w₂_el : Fin M.n) (V₁ V₂ V₃ : Fin M.n → ℝ) (c₁ c₂ c₃ : ℝ),
                ε_col * (c₁ • V₁ + c₂ • V₂ + c₃ • V₃) u₁_el -
                  (1 - ε_col) * (c₁ • V₁ + c₂ • V₂ + c₃ • V₃) w₂_el =
                c₁ * (ε_col * V₁ u₁_el - (1 - ε_col) * V₁ w₂_el) +
                c₂ * (ε_col * V₂ u₁_el - (1 - ε_col) * V₂ w₂_el) +
                c₃ * (ε_col * V₃ u₁_el - (1 - ε_col) * V₃ w₂_el) := by
              intro u₁_el w₂_el V₁ V₂ V₃ c₁ c₂ c₃
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            have hμ2_both : μ₂ = 0 ∧ μ'₂ = 0 := by
              by_cases haX : a ∈ X_opp
              · have hbX : b ∉ X_opp := fun hbX => h_iff ⟨fun _ => hbX, fun _ => haX⟩
                obtain ⟨hQs1, hQT4, hQinsA, hQinsB⟩ := hQ1_calc a b ha_ns1 hb_ns1 haX hbX
                have hS_eq_T4 : S_max = {a, b, u, w₁} := by
                  rw [hS_quad]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun hx => by
                    rcases hx with rfl | rfl | rfl | rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · exact Or.inr (Or.inr (Or.inr rfl)),
                    fun hx => by
                    rcases hx with rfl | rfl | rfl | rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · exact Or.inr (Or.inr (Or.inr rfl))⟩
                have hQy := hQ_lin a b (b_ε s₁) (b_ε s₂) (b_ε s₃) μ₁ μ₂ μ₃
                have hQy' := hQ_lin a b (b_ε s'₁) (b_ε s'₂) (b_ε s'₃) μ'₁ μ'₂ μ'₃
                rw [← hq_y, hs2_ins, ← hS3, hS_eq_T4, hQs1, hQinsA, hQT4] at hQy
                rw [← hq_y', ← hs1_eq, hs'2_ins, ← hS'3, hS_eq_T4, hQs1, hQinsB, hQT4] at hQy'
                have hsum_z : (μ₂ + μ'₂) * (ε_col * (1 - ε_col) / 2) = 0 := by linarith
                have hsum_0 : μ₂ + μ'₂ = 0 :=
                  (mul_eq_zero.mp hsum_z).resolve_right (ne_of_gt hprod_pos)
                exact ⟨by linarith, by linarith⟩
              · have hbX : b ∈ X_opp := by
                  by_contra hbX; exact h_iff ⟨fun h => absurd h haX, fun h => absurd h hbX⟩
                obtain ⟨hQs1, hQT4, hQinsB, hQinsA⟩ := hQ1_calc b a hb_ns1 ha_ns1 hbX haX
                have hQy := hQ_lin b a (b_ε s₁) (b_ε s₂) (b_ε s₃) μ₁ μ₂ μ₃
                have hQy' := hQ_lin b a (b_ε s'₁) (b_ε s'₂) (b_ε s'₃) μ'₁ μ'₂ μ'₃
                rw [← hq_y, hs2_ins, ← hS3, hS_quad, hQs1, hQinsA, hQT4] at hQy
                rw [← hq_y', ← hs1_eq, hs'2_ins, ← hS'3, hS_quad, hQs1, hQinsB, hQT4] at hQy'
                have hsum_z : (μ₂ + μ'₂) * (ε_col * (1 - ε_col) / 2) = 0 := by linarith
                have hsum_0 : μ₂ + μ'₂ = 0 :=
                  (mul_eq_zero.mp hsum_z).resolve_right (ne_of_gt hprod_pos)
                exact ⟨by linarith, by linarith⟩
            exact hCommonChain s₁ s₂ S_max hs1_ne h12 (by rw [hS3]; exact h23)
              (fun _ => rfl) (fun h => absurd hμ2_both.1 h) (fun _ => hS3.symm)
              (fun _ => hs1_eq.symm) (fun h => absurd hμ2_both.2 h) (fun _ => hS'3.symm)
      · 
        have hw_ne : w₁ ≠ w'₁ := fun h => hs1_eq (by rw [hs1_pair, hs'1_pair, h])
        have hw₁_S : w₁ ∈ S_max := by rw [hS3]; exact h23.1 (h12.1 (by rw [hs1_pair]; simp))
        have hw'₁_S : w'₁ ∈ S_max := by rw [hS'3]; exact h'23.1 (h'12.1 (by rw [hs'1_pair]; simp))
        have hb_S_ww : b_ε S_max w₁ = b_ε S_max w'₁ :=
          hb_symm S_max w₁ w'₁ hw₁_S hw'₁_S
            ⟨fun h => absurd h hw₁_nX, fun h => absurd h hw'₁_nX⟩
        have hb_s1_w1 : b_ε s₁ w₁ = ε_col := by rw [hs1_pair]; exact hb_pair_out w₁ hw₁_nX
        have hb_s1_w'1 : b_ε s₁ w'₁ = 0 :=
          hb_out_zero s₁ w'₁ (by rw [hs1_pair]; simp [huw'₁.symm, hw_ne.symm])
        have hb_s'1_w'1 : b_ε s'₁ w'₁ = ε_col := by rw [hs'1_pair]; exact hb_pair_out w'₁ hw'₁_nX
        have hb_s'1_w1 : b_ε s'₁ w₁ = 0 :=
          hb_out_zero s'₁ w₁ (by rw [hs'1_pair]; simp [huw₁.symm, hw_ne])
        have hs2_diff : 0 ≤ b_ε s₂ w₁ - b_ε s₂ w'₁ ∧
            (b_ε s₂ w₁ - b_ε s₂ w'₁ = 0 → s₂ = {u, w₁, w'₁}) := by
          have hw₁_s2 : w₁ ∈ s₂ := h12.1 (by rw [hs1_pair]; simp)
          have hu_s2 : u ∈ s₂ := h12.1 (by rw [hs1_pair]; simp)
          by_cases hw'₁_s2 : w'₁ ∈ s₂
          · have heq_b : b_ε s₂ w₁ = b_ε s₂ w'₁ :=
              hb_symm s₂ w₁ w'₁ hw₁_s2 hw'₁_s2
                ⟨fun h => absurd h hw₁_nX, fun h => absurd h hw'₁_nX⟩
            refine ⟨by linarith, fun _ => ?_⟩
            symm
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hu_s2
              · exact hw₁_s2
              · exact hw'₁_s2
            · rw [hs2_card,
                  Finset.card_insert_of_notMem (by simp [huw₁, huw'₁]),
                  Finset.card_pair hw_ne]
          · have hz : b_ε s₂ w'₁ = 0 := hb_out_zero s₂ w'₁ hw'₁_s2
            have hpos : 0 < b_ε s₂ w₁ := hb_in_pos s₂ w₁ hw₁_s2
            exact ⟨by linarith, fun h0 => by linarith⟩
        have hs'2_diff : 0 ≤ b_ε s'₂ w'₁ - b_ε s'₂ w₁ ∧
            (b_ε s'₂ w'₁ - b_ε s'₂ w₁ = 0 → s'₂ = {u, w₁, w'₁}) := by
          have hw'₁_s'2 : w'₁ ∈ s'₂ := h'12.1 (by rw [hs'1_pair]; simp)
          have hu_s'2 : u ∈ s'₂ := h'12.1 (by rw [hs'1_pair]; simp)
          by_cases hw₁_s'2 : w₁ ∈ s'₂
          · have heq_b : b_ε s'₂ w'₁ = b_ε s'₂ w₁ :=
              hb_symm s'₂ w'₁ w₁ hw'₁_s'2 hw₁_s'2
                ⟨fun h => absurd h hw'₁_nX, fun h => absurd h hw₁_nX⟩
            refine ⟨by linarith, fun _ => ?_⟩
            symm
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hu_s'2
              · exact hw₁_s'2
              · exact hw'₁_s'2
            · rw [hs'2_card,
                  Finset.card_insert_of_notMem (by simp [huw₁, huw'₁]),
                  Finset.card_pair hw_ne]
          · have hz : b_ε s'₂ w₁ = 0 := hb_out_zero s'₂ w₁ hw₁_s'2
            have hpos : 0 < b_ε s'₂ w'₁ := hb_in_pos s'₂ w'₁ hw'₁_s'2
            exact ⟨by linarith, fun h0 => by linarith⟩
        have hqw_y : q w₁ - q w'₁ = μ₁ * ε_col + μ₂ * (b_ε s₂ w₁ - b_ε s₂ w'₁) := by
          have h1 := congrFun hq_y w₁; have h2 := congrFun hq_y w'₁
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
          rw [← hS3, hb_s1_w1, hb_S_ww] at h1
          rw [← hS3, hb_s1_w'1] at h2
          linarith
        have hqw_y' : q w'₁ - q w₁ = μ'₁ * ε_col + μ'₂ * (b_ε s'₂ w'₁ - b_ε s'₂ w₁) := by
          have h1 := congrFun hq_y' w₁; have h2 := congrFun hq_y' w'₁
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
          rw [← hS'3, hb_s'1_w1, hb_S_ww] at h1
          rw [← hS'3, hb_s'1_w'1] at h2
          linarith
        have hn1 : 0 ≤ μ₁ * ε_col := mul_nonneg hμ1 (le_of_lt hε0)
        have hn2 : 0 ≤ μ₂ * (b_ε s₂ w₁ - b_ε s₂ w'₁) := mul_nonneg hμ2 hs2_diff.1
        have hn'1 : 0 ≤ μ'₁ * ε_col := mul_nonneg hμ'1 (le_of_lt hε0)
        have hn'2 : 0 ≤ μ'₂ * (b_ε s'₂ w'₁ - b_ε s'₂ w₁) := mul_nonneg hμ'2 hs'2_diff.1
        have hz_1 : μ₁ * ε_col = 0 := by linarith
        have hz_'1 : μ'₁ * ε_col = 0 := by linarith
        have hμ1_0 : μ₁ = 0 := (mul_eq_zero.mp hz_1).resolve_right (ne_of_gt hε0)
        have hμ'1_0 : μ'₁ = 0 := (mul_eq_zero.mp hz_'1).resolve_right (ne_of_gt hε0)
        have hs2_zero : μ₂ * (b_ε s₂ w₁ - b_ε s₂ w'₁) = 0 := by linarith
        have hs'2_zero : μ'₂ * (b_ε s'₂ w'₁ - b_ε s'₂ w₁) = 0 := by linarith
        have ht2_card : ({u, w₁, w'₁} : Finset (Fin M.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huw₁, huw'₁]), Finset.card_pair hw_ne]
        have ht12_mid : s₁ ⊂ ({u, w₁, w'₁} : Finset (Fin M.n)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => by rw [heq, ht2_card] at hs1_card; omega⟩
          rw [hs1_pair] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp
          · rw [Finset.mem_singleton.mp hx']; simp
        have ht23_mid : ({u, w₁, w'₁} : Finset (Fin M.n)) ⊂ S_max := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => by rw [← heq, ht2_card] at hS_card; omega⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · rw [hS3]; exact h23.1 (h12.1 (by rw [hs1_pair]; simp))
          · exact hw₁_S
          · exact hw'₁_S
        exact hCommonChain s₁ {u, w₁, w'₁} S_max hs1_ne ht12_mid ht23_mid
          (fun h => absurd hμ1_0 h)
          (fun h => hs2_diff.2 ((mul_eq_zero.mp hs2_zero).resolve_left h))
          (fun _ => hS3.symm)
          (fun h => absurd hμ'1_0 h)
          (fun h => hs'2_diff.2 ((mul_eq_zero.mp hs'2_zero).resolve_left h))
          (fun _ => hS'3.symm)

    · 
      have hS_card : S_max.card = 3 := by rw [hS2]; exact hs2_card
      have hSt'B : μ'₃ = 0 ∧ S_max = s'₂ := by
        rcases hSt_y' with ⟨_, hS'3⟩ | ⟨hμ'3_0, _, hS'2⟩ | ⟨_, _, hS'1⟩
        · exfalso; rw [hS'3] at hS_card; omega
        · exact ⟨hμ'3_0, hS'2⟩
        · exfalso; rw [hS'1] at hS_card; omega
      by_cases hs1_eq : s₁ = s'₁
      · exact hCommonChain s₁ S_max s₃ hs1_ne
          (by rw [hS2]; exact h12) (by rw [hS2]; exact h23)
          (fun _ => rfl) (fun _ => hS2.symm) (fun h => absurd hμ3_0 h)
          (fun _ => hs1_eq.symm) (fun _ => hSt'B.2.symm) (fun h => absurd hSt'B.1 h)
      · have hw_ne : w₁ ≠ w'₁ := fun h => hs1_eq (by rw [hs1_pair, hs'1_pair, h])
        have hw₁_S : w₁ ∈ S_max := by rw [hS2]; exact h12.1 (by rw [hs1_pair]; simp)
        have hw'₁_S : w'₁ ∈ S_max := by rw [hSt'B.2]; exact h'12.1 (by rw [hs'1_pair]; simp)
        have hb_S_ww : b_ε S_max w₁ = b_ε S_max w'₁ :=
          hb_symm S_max w₁ w'₁ hw₁_S hw'₁_S
            ⟨fun h => absurd h hw₁_nX, fun h => absurd h hw'₁_nX⟩
        have hb_s1_w1 : b_ε s₁ w₁ = ε_col := by rw [hs1_pair]; exact hb_pair_out w₁ hw₁_nX
        have hb_s1_w'1 : b_ε s₁ w'₁ = 0 :=
          hb_out_zero s₁ w'₁ (by rw [hs1_pair]; simp [huw'₁.symm, hw_ne.symm])
        have hb_s'1_w'1 : b_ε s'₁ w'₁ = ε_col := by rw [hs'1_pair]; exact hb_pair_out w'₁ hw'₁_nX
        have hb_s'1_w1 : b_ε s'₁ w₁ = 0 :=
          hb_out_zero s'₁ w₁ (by rw [hs'1_pair]; simp [huw₁.symm, hw_ne])
        have hqw_y : q w₁ - q w'₁ = μ₁ * ε_col := by
          have h1 := congrFun hq_y w₁; have h2 := congrFun hq_y w'₁
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
          rw [hμ3_0, ← hS2, hb_s1_w1, hb_S_ww] at h1
          rw [hμ3_0, ← hS2, hb_s1_w'1] at h2
          linarith
        have hqw_y' : q w₁ - q w'₁ = -(μ'₁ * ε_col) := by
          have h1 := congrFun hq_y' w₁; have h2 := congrFun hq_y' w'₁
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
          rw [hSt'B.1, ← hSt'B.2, hb_s'1_w1, hb_S_ww] at h1
          rw [hSt'B.1, ← hSt'B.2, hb_s'1_w'1] at h2
          linarith
        have hsum_z : (μ₁ + μ'₁) * ε_col = 0 := by linarith
        have hsum_0 : μ₁ + μ'₁ = 0 := (mul_eq_zero.mp hsum_z).resolve_right (ne_of_gt hε0)
        have hμ1_0 : μ₁ = 0 := by linarith
        have hμ'1_0 : μ'₁ = 0 := by linarith
        exact hCommonChain s₁ S_max s₃ hs1_ne
          (by rw [hS2]; exact h12) (by rw [hS2]; exact h23)
          (fun h => absurd hμ1_0 h) (fun _ => hS2.symm) (fun h => absurd hμ3_0 h)
          (fun h => absurd hμ'1_0 h) (fun _ => hSt'B.2.symm) (fun h => absurd hSt'B.1 h)

    · 
      have hS_card : S_max.card = 2 := by rw [hS1]; exact hs1_card
      have hSt'A : μ'₃ = 0 ∧ μ'₂ = 0 ∧ S_max = s'₁ := by
        rcases hSt_y' with ⟨_, hS'3⟩ | ⟨_, _, hS'2⟩ | ⟨hμ'3_0, hμ'2_0, hS'1⟩
        · exfalso; rw [hS'3] at hS_card; omega
        · exfalso; rw [hS'2] at hS_card; omega
        · exact ⟨hμ'3_0, hμ'2_0, hS'1⟩
      exact hCommonChain S_max s₂ s₃
        (by rw [hS1]; exact hs1_ne) (by rw [hS1]; exact h12) h23
        (fun _ => hS1.symm) (fun h => absurd hμ2_0 h) (fun h => absurd hμ3_0 h)
        (fun _ => hSt'A.2.2.symm) (fun h => absurd hSt'A.2.1 h) (fun h => absurd hSt'A.1 h)

  have hConj1 : Set.InjOn L_bary (surf2Carrier (fc1cSdCard M) Lid) := by
    intro y hy y' hy' hEq
    obtain ⟨s₁, s₂, s₃, w₁, hs1, hs2, hs3, v₁, v₂, v₃,
      hv1_def, hv2_def, hv3_def, _, hw₁_nX, huw₁, hs1_pair,
      hs1_card, hs2_card, hs3_card, h12, h23, _, _,
      _, _, _, hμ1, hμ2, hμ3, hμ_sum, _, hy_decomp, hLy⟩ := hUnpack y hy
    obtain ⟨s'₁, s'₂, s'₃, w'₁, hs'1, hs'2, hs'3, v'₁, v'₂, v'₃,
      hv'1_def, hv'2_def, hv'3_def, _, hw'₁_nX, huw'₁, hs'1_pair,
      hs'1_card, hs'2_card, hs'3_card, h'12, h'23, _, _,
      _, _, _, hμ'1, hμ'2, hμ'3, hμ'_sum, _, hy'_decomp, hLy'⟩ := hUnpack y' hy'
    obtain ⟨hs1_eq, hs2_eq, hs3_eq, hμ1_eq, hμ2_eq, hμ3_eq⟩ :=
      hFlagInj s₁ s₂ s₃ s'₁ s'₂ s'₃ w₁ w'₁
        (y v₁) (y v₂) (y v₃) (y' v'₁) (y' v'₂) (y' v'₃) (L_bary y)
        hw₁_nX huw₁ hs1_pair hs1_card hs2_card hs3_card h12 h23
        hw'₁_nX huw'₁ hs'1_pair hs'1_card hs'2_card hs'3_card h'12 h'23
        hμ1 hμ2 hμ3 hμ_sum hμ'1 hμ'2 hμ'3 hμ'_sum hLy (hEq.trans hLy')
    have hv_term : ∀ (μ μ' : ℝ) (v v' : Fin (fc1cSdCard M)) (s s' : Finset (Fin M.n))
        (hs : s ∈ fc1cSdFinset M) (hs' : s' ∈ fc1cSdFinset M),
        v = fc1cSdEquiv M ⟨s, hs⟩ → v' = fc1cSdEquiv M ⟨s', hs'⟩ →
        μ = μ' → (μ ≠ 0 → s = s') →
        μ • Pi.single v (1 : ℝ) = μ' • Pi.single v' (1 : ℝ) := by
      intro μ μ' v v' s s' hs hs' hv hv' hμμ' hss'
      rcases eq_or_ne μ 0 with rfl | h0
      · rw [← hμμ', zero_smul, zero_smul]
      · have heq_sub : (⟨s, hs⟩ : ↥(fc1cSdFinset M)) = ⟨s', hs'⟩ := Subtype.ext (hss' h0)
        rw [hμμ', hv, hv', heq_sub]
    rw [hy_decomp, hy'_decomp,
        hv_term (y v₁) (y' v'₁) v₁ v'₁ s₁ s'₁ hs1 hs'1 hv1_def hv'1_def hμ1_eq hs1_eq,
        hv_term (y v₂) (y' v'₂) v₂ v'₂ s₂ s'₂ hs2 hs'2 hv2_def hv'2_def hμ2_eq hs2_eq,
        hv_term (y v₃) (y' v'₃) v₃ v'₃ s₃ s'₃ hs3 hs'3 hv3_def hv'3_def hμ3_eq hs3_eq]

  
  have hConj2 : ∀ y ∈ surf2Carrier (fc1cSdCard M) Lid,
      (∑ v ∈ X_opp, (L_bary y) v) = 1 - ε_col ∧
      (∑ v ∈ X_side, (L_bary y) v) = 0 ∧
      7 / 24 ≤ (L_bary y) u ∧
      (∀ j : Fin M.n, (L_bary y) j ≤ (L_bary y) u) := by
    intro y hy
    obtain ⟨s₁, s₂, s₃, w₁, _, _, _, v₁, v₂, v₃,
      _, _, _, _, hw₁_nX, _, hs1_pair,
      _, _, _, h12, h23, hs3_in_le, hDisj3,
      _, _, _, hμ1, hμ2, hμ3, hμ_sum, _, _, hLy⟩ := hUnpack y hy
    have hu_s1 : u ∈ s₁ := by rw [hs1_pair]; simp
    have hw₁_s1 : w₁ ∈ s₁ \ X_opp := Finset.mem_sdiff.mpr ⟨by rw [hs1_pair]; simp, hw₁_nX⟩
    have hsub13_in : s₁ ∩ X_opp ⊆ s₃ ∩ X_opp := fun x hx =>
      Finset.mem_inter.mpr ⟨h23.1 (h12.1 (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
    have hsub23_in : s₂ ∩ X_opp ⊆ s₃ ∩ X_opp := fun x hx =>
      Finset.mem_inter.mpr ⟨h23.1 (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    have hs1_bds := hb_mixed_bounds s₁ hu_s1 ⟨w₁, hw₁_s1⟩
      (le_trans (Finset.card_le_card hsub13_in) hs3_in_le)
      (Disjoint.mono_left (h12.1.trans h23.1) hDisj3)
    have hs2_bds := hb_mixed_bounds s₂ (h12.1 hu_s1)
      ⟨w₁, Finset.mem_sdiff.mpr ⟨h12.1 (by rw [hs1_pair]; simp), hw₁_nX⟩⟩
      (le_trans (Finset.card_le_card hsub23_in) hs3_in_le)
      (Disjoint.mono_left h23.1 hDisj3)
    have hs3_bds := hb_mixed_bounds s₃ (h23.1 (h12.1 hu_s1))
      ⟨w₁, Finset.mem_sdiff.mpr ⟨h23.1 (h12.1 (by rw [hs1_pair]; simp)), hw₁_nX⟩⟩
      hs3_in_le hDisj3
    rw [hLy]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs1_bds.1, hs2_bds.1, hs3_bds.1]
      calc y v₁ * (1 - ε_col) + y v₂ * (1 - ε_col) + y v₃ * (1 - ε_col)
          = (y v₁ + y v₂ + y v₃) * (1 - ε_col) := by ring
        _ = 1 * (1 - ε_col) := by rw [hμ_sum]
        _ = 1 - ε_col := one_mul _
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs1_bds.2.1, hs2_bds.2.1, hs3_bds.2.1]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have l1 := mul_le_mul_of_nonneg_left hs1_bds.2.2.1 hμ1
      have l2 := mul_le_mul_of_nonneg_left hs2_bds.2.2.1 hμ2
      have l3 := mul_le_mul_of_nonneg_left hs3_bds.2.2.1 hμ3
      linarith
    · intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hs1_bds.2.2.2.1 j) hμ1
      have h2 := mul_le_mul_of_nonneg_left (hs2_bds.2.2.2.1 j) hμ2
      have h3 := mul_le_mul_of_nonneg_left (hs3_bds.2.2.2.1 j) hμ3
      linarith

  have hConj3 : ∀ y ∈ surf2Carrier (fc1cSdCard M) Lid,
      y ∉ surf2BdryCarrier (fc1cSdCard M) Lid →
      (∀ v ∈ X_opp, v ≠ u → (L_bary y) v < (L_bary y) u) ∧
      (∀ v₁ ∈ X_opp, ∀ v₂ ∈ X_opp, v₁ ≠ u → v₂ ≠ u → v₁ ≠ v₂ →
        2 * (L_bary y) v₁ + (L_bary y) v₂ < 1 - ε_col) := by
    intro y hy hy_nb
    obtain ⟨s₁, s₂, s₃, w₁, _, _, _, v₁, v₂, v₃,
      _, hv2_def, hv3_def, hfl, hw₁_nX, _, hs1_pair,
      _, _, _, h12, h23, hs3_in_le, hDisj3,
      _, _, _, hμ1, hμ2, hμ3, hμ_sum, hy_supp, _, hLy⟩ := hUnpack y hy
    rcases hy with ⟨_, _, hy_nonneg, hy_sum1, _⟩
    have hu_s1 : u ∈ s₁ := by rw [hs1_pair]; simp
    have hu_s2 : u ∈ s₂ := h12.1 hu_s1
    have hu_s3 : u ∈ s₃ := h23.1 hu_s2
    have hsub13_in : s₁ ∩ X_opp ⊆ s₃ ∩ X_opp := fun x hx =>
      Finset.mem_inter.mpr ⟨h23.1 (h12.1 (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
    have hsub23_in : s₂ ∩ X_opp ⊆ s₃ ∩ X_opp := fun x hx =>
      Finset.mem_inter.mpr ⟨h23.1 (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    have hs1_bds := hb_mixed_bounds s₁ hu_s1
      ⟨w₁, Finset.mem_sdiff.mpr ⟨by rw [hs1_pair]; simp, hw₁_nX⟩⟩
      (le_trans (Finset.card_le_card hsub13_in) hs3_in_le)
      (Disjoint.mono_left (h12.1.trans h23.1) hDisj3)
    have hs2_bds := hb_mixed_bounds s₂ hu_s2
      ⟨w₁, Finset.mem_sdiff.mpr ⟨h12.1 (by rw [hs1_pair]; simp), hw₁_nX⟩⟩
      (le_trans (Finset.card_le_card hsub23_in) hs3_in_le)
      (Disjoint.mono_left h23.1 hDisj3)
    have hs3_bds := hb_mixed_bounds s₃ hu_s3
      ⟨w₁, Finset.mem_sdiff.mpr ⟨h23.1 (h12.1 (by rw [hs1_pair]; simp)), hw₁_nX⟩⟩
      hs3_in_le hDisj3
    obtain ⟨hfl1, hfl2, hfl3⟩ := hLidFlags s₁ s₂ s₃ hfl
    
    have hWitness :
        (0 < y v₁ ∧ s₁ ∩ X_opp = {u}) ∨
        (0 < y v₂ ∧ s₂ ∩ X_opp = {u}) ∨
        (0 < y v₃ ∧ s₃ ∩ X_opp = {u}) := by
      rcases lt_or_eq_of_le hμ1 with hμ1_pos | hμ1_z
      · exact Or.inl ⟨hμ1_pos, hfl1⟩
      · have hμ1_0 : y v₁ = 0 := hμ1_z.symm
        rcases lt_or_eq_of_le hμ2 with hμ2_pos | hμ2_z
        · right; left
          refine ⟨hμ2_pos, ?_⟩
          have hlt2 : (s₂ ∩ X_opp).card < 2 := by
            by_contra hge2
            obtain ⟨hs2', hs3', he_bdry⟩ := hfl2 (by omega)
            have hv2_eq : fc1cSdEquiv M ⟨s₂, hs2'⟩ = v₂ := hv2_def.symm
            have hv3_eq : fc1cSdEquiv M ⟨s₃, hs3'⟩ = v₃ := hv3_def.symm
            rw [hv2_eq, hv3_eq, ← hLid_def] at he_bdry
            apply hy_nb
            refine ⟨{v₂, v₃}, he_bdry, hy_nonneg, hy_sum1, fun i hi => ?_⟩
            by_cases hi1 : i = v₁
            · rw [hi1]; exact hμ1_0
            · exact hy_supp i (by
                intro hmem
                rcases Finset.mem_insert.mp hmem with rfl | hmem'
                · exact hi1 rfl
                · exact hi hmem')
          have hu_in2 : u ∈ s₂ ∩ X_opp := Finset.mem_inter.mpr ⟨hu_s2, hu⟩
          have hpos2 : 1 ≤ (s₂ ∩ X_opp).card := Finset.card_pos.mpr ⟨u, hu_in2⟩
          symm
          exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu_in2)
            (by rw [Finset.card_singleton]; omega)
        · right; right
          have hμ2_0 : y v₂ = 0 := hμ2_z.symm
          have hμ3_pos : 0 < y v₃ := by linarith
          refine ⟨hμ3_pos, ?_⟩
          have hlt3 : (s₃ ∩ X_opp).card < 2 := by
            by_contra hge2
            obtain ⟨hs3', e_lid, he_bdry, hv3_e⟩ := hfl3 (by omega)
            have hv3_eq : fc1cSdEquiv M ⟨s₃, hs3'⟩ = v₃ := hv3_def.symm
            rw [hv3_eq] at hv3_e
            rw [← hLid_def] at he_bdry
            apply hy_nb
            refine ⟨e_lid, he_bdry, hy_nonneg, hy_sum1, fun i hi => ?_⟩
            have hi3 : i ≠ v₃ := fun h => hi (h ▸ hv3_e)
            by_cases hi1 : i = v₁
            · rw [hi1]; exact hμ1_0
            · by_cases hi2 : i = v₂
              · rw [hi2]; exact hμ2_0
              · exact hy_supp i (by simp [hi1, hi2, hi3])
          have hu_in3 : u ∈ s₃ ∩ X_opp := Finset.mem_inter.mpr ⟨hu_s3, hu⟩
          have hpos3 : 1 ≤ (s₃ ∩ X_opp).card := Finset.card_pos.mpr ⟨u, hu_in3⟩
          symm
          exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu_in3)
            (by rw [Finset.card_singleton]; omega)

    rw [hLy]
    refine ⟨?_, ?_⟩
    · intro v hvX hvu
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hle1 := mul_le_mul_of_nonneg_left (hs1_bds.2.2.2.1 v) hμ1
      have hle2 := mul_le_mul_of_nonneg_left (hs2_bds.2.2.2.1 v) hμ2
      have hle3 := mul_le_mul_of_nonneg_left (hs3_bds.2.2.2.1 v) hμ3
      rcases hWitness with ⟨hp, hu1⟩ | ⟨hp, hu2⟩ | ⟨hp, hu3⟩
      · linarith [mul_lt_mul_of_pos_left (hs1_bds.2.2.2.2.1 hu1 v hvX hvu) hp]
      · linarith [mul_lt_mul_of_pos_left (hs2_bds.2.2.2.2.1 hu2 v hvX hvu) hp]
      · linarith [mul_lt_mul_of_pos_left (hs3_bds.2.2.2.2.1 hu3 v hvX hvu) hp]
    · intro v₁_o hv₁X v₂_o hv₂X hv₁u hv₂u hv₁₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hf1 := hs1_bds.2.2.2.2.2 v₁_o hv₁X v₂_o hv₂X hv₁u hv₂u hv₁₂
      have hf2 := hs2_bds.2.2.2.2.2 v₁_o hv₁X v₂_o hv₂X hv₁u hv₂u hv₁₂
      have hf3 := hs3_bds.2.2.2.2.2 v₁_o hv₁X v₂_o hv₂X hv₁u hv₂u hv₁₂
      have hle1 := mul_le_mul_of_nonneg_left hf1.1 hμ1
      have hle2 := mul_le_mul_of_nonneg_left hf2.1 hμ2
      have hle3 := mul_le_mul_of_nonneg_left hf3.1 hμ3
      have hsum_rhs : y v₁ * (1 - ε_col) + y v₂ * (1 - ε_col) + y v₃ * (1 - ε_col) =
          1 - ε_col := by
        calc y v₁ * (1 - ε_col) + y v₂ * (1 - ε_col) + y v₃ * (1 - ε_col)
            = (y v₁ + y v₂ + y v₃) * (1 - ε_col) := by ring
          _ = 1 * (1 - ε_col) := by rw [hμ_sum]
          _ = 1 - ε_col := one_mul _
      rcases hWitness with ⟨hp, hu1⟩ | ⟨hp, hu2⟩ | ⟨hp, hu3⟩
      · linarith [mul_lt_mul_of_pos_left (hf1.2 hu1) hp]
      · linarith [mul_lt_mul_of_pos_left (hf2.2 hu2) hp]
      · linarith [mul_lt_mul_of_pos_left (hf3.2 hu3) hp]

  
  have hConj4 : ∀ (u₁ u₂ : Fin M.n) (rh : List (Finset (Fin M.n)))
      (Φ : ℝ × ℝ → (Fin (fc1cSdCard M) → ℝ)) (w_arc : ℝ → ℝ × ℝ),
      u₁ ∈ X_opp → u₂ ∈ X_opp → u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      2 ≤ rh.length →
      (∀ s ∈ rh, s ∈ fc1cSdFinset M ∧ ({u, u₁} : Finset (Fin M.n)) ⊆ s ∧ (s \ X_opp).Nonempty) →
      (∀ hL : rh.length - 1 < rh.length,
        ∃ t₀ ∈ M.tets, ({u, u₁, u₂} : Finset (Fin M.n)) ⊆ zhTetFinset t₀ ∧
          rh[rh.length - 1]'hL = zhTetFinset t₀) →
      Set.MapsTo Φ (closedSquare2 1) (surf2Carrier (fc1cSdCard M) Lid) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, w_arc s ∈ closedSquare2 1) →
      ∀ x ∈ pecsStdTriPrism3 0 1,
        let z := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh (fun p => L_bary (Φ p)) w_arc x
        (∑ v ∈ X_opp, z v) = 1 - ε_col * x 2 ∧
        (∑ v ∈ X_side, z v) = 0 ∧
        7 / 24 ≤ z u ∧
        (∀ j : Fin M.n, z j ≤ z u) := by
    intro u₁ u₂ rh Φ w_arc hu₁ hu₂ hu₁u hu₂u hu₁₂ hrh_len hrh_s hrh_last hΦ hw x hx
    let Pure : (Fin M.n → ℝ) → Prop := fun V =>
      (∑ v ∈ X_opp, V v) = 1 ∧ (∑ v ∈ X_side, V v) = 0 ∧
      7 / 24 ≤ V u ∧ (∀ j : Fin M.n, V j ≤ V u)
    let Mixed : (Fin M.n → ℝ) → Prop := fun V =>
      (∑ v ∈ X_opp, V v) = 1 - ε_col ∧ (∑ v ∈ X_side, V v) = 0 ∧
      7 / 24 ≤ V u ∧ (∀ j : Fin M.n, V j ≤ V u)

    have hComb4 : ∀ (c₁ c₂ c₃ τ : ℝ) (P₁ P₂ P₃ Q : Fin M.n → ℝ),
        0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → 0 ≤ τ → c₁ + c₂ + c₃ = 1 - τ →
        Pure P₁ → Pure P₂ → Pure P₃ → Mixed Q →
        (∑ v ∈ X_opp, (c₁ • P₁ + c₂ • P₂ + c₃ • P₃ + τ • Q) v) = 1 - ε_col * τ ∧
        (∑ v ∈ X_side, (c₁ • P₁ + c₂ • P₂ + c₃ • P₃ + τ • Q) v) = 0 ∧
        7 / 24 ≤ (c₁ • P₁ + c₂ • P₂ + c₃ • P₃ + τ • Q) u ∧
        (∀ j : Fin M.n,
          (c₁ • P₁ + c₂ • P₂ + c₃ • P₃ + τ • Q) j ≤
          (c₁ • P₁ + c₂ • P₂ + c₃ • P₃ + τ • Q) u) := by
      intro c₁ c₂ c₃ τ P₁ P₂ P₃ Q hc1 hc2 hc3 hτ hcsum hP1 hP2 hP3 hQ
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hP1.1, hP2.1, hP3.1, hQ.1]
        calc c₁ * 1 + c₂ * 1 + c₃ * 1 + τ * (1 - ε_col)
            = (c₁ + c₂ + c₃) + τ * (1 - ε_col) := by ring
          _ = (1 - τ) + τ * (1 - ε_col) := by rw [hcsum]
          _ = 1 - ε_col * τ := by ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hP1.2.1, hP2.2.1, hP3.2.1, hQ.2.1]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have l1 := mul_le_mul_of_nonneg_left hP1.2.2.1 hc1
        have l2 := mul_le_mul_of_nonneg_left hP2.2.2.1 hc2
        have l3 := mul_le_mul_of_nonneg_left hP3.2.2.1 hc3
        have l4 := mul_le_mul_of_nonneg_left hQ.2.2.1 hτ
        linarith
      · intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have l1 := mul_le_mul_of_nonneg_left (hP1.2.2.2 j) hc1
        have l2 := mul_le_mul_of_nonneg_left (hP2.2.2.2 j) hc2
        have l3 := mul_le_mul_of_nonneg_left (hP3.2.2.2 j) hc3
        have l4 := mul_le_mul_of_nonneg_left (hQ.2.2.2 j) hτ
        linarith

    have hMixed_conv : ∀ (α : ℝ) (Q₁ Q₂ : Fin M.n → ℝ),
        0 ≤ α → α ≤ 1 → Mixed Q₁ → Mixed Q₂ → Mixed ((1 - α) • Q₁ + α • Q₂) := by
      intro α Q₁ Q₂ hα0 hα1 hQ1 hQ2
      have h1α : 0 ≤ 1 - α := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hQ1.1, hQ2.1]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hQ1.2.1, hQ2.2.1]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hQ1.2.2.1 h1α,
                  mul_le_mul_of_nonneg_left hQ2.2.2.1 hα0]
      · intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left (hQ1.2.2.2 j) h1α,
                  mul_le_mul_of_nonneg_left (hQ2.2.2.2 j) hα0]

    
    obtain ⟨t₀, ht₀_mem, hf_sub_t0, _⟩ := hrh_last (by omega)
    have hDisj_t0 : Disjoint (zhTetFinset t₀) X_side :=
      (hTets t₀ ht₀_mem).2.2
        ⟨u, Finset.mem_inter.mpr ⟨hf_sub_t0 (by simp), hu⟩⟩
    have hDisj_f : Disjoint ({u, u₁, u₂} : Finset (Fin M.n)) X_side :=
      Disjoint.mono_left hf_sub_t0 hDisj_t0
    have hf_sub_Xopp : ({u, u₁, u₂} : Finset (Fin M.n)) ⊆ X_opp := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hu
      · exact hu₁
      · exact hu₂
    have hf_card_le : ({u, u₁, u₂} : Finset (Fin M.n)).card ≤ 3 := by
      have c1 := Finset.card_insert_le u ({u₁, u₂} : Finset (Fin M.n))
      have c2 := Finset.card_insert_le u₁ ({u₂} : Finset (Fin M.n))
      rw [Finset.card_singleton] at c2
      omega
    have hPure_bary : ∀ A : Finset (Fin M.n),
        u ∈ A → A ⊆ ({u, u₁, u₂} : Finset (Fin M.n)) → Pure (simpBarycenter M.n A) := by
      intro A huA hA_sub
      have hA_Xopp : A ⊆ X_opp := hA_sub.trans hf_sub_Xopp
      have hA_disj : Disjoint A X_side := Disjoint.mono_left hA_sub hDisj_f
      have hA_ne : A.Nonempty := ⟨u, huA⟩
      have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
      have hcard_le : (A.card : ℝ) ≤ 3 := by
        exact_mod_cast le_trans (Finset.card_le_card hA_sub) hf_card_le
      have hu_val : simpBarycenter M.n A u = (1 : ℝ) / (A.card : ℝ) := by
        simp [simpBarycenter, huA]
      have hu_ge : 7 / 24 ≤ simpBarycenter M.n A u := by
        rw [hu_val, le_div_iff₀ hcard_pos]; linarith
      refine ⟨?_, ?_, hu_ge, ?_⟩
      · have hzero_A : ∀ v ∈ X_opp, v ∉ A → simpBarycenter M.n A v = 0 := by
          intro v _ hv; simp [simpBarycenter, hv]
        rw [← Finset.sum_subset hA_Xopp hzero_A]
        exact hSimp_sum A hA_ne
      · exact Finset.sum_eq_zero (fun v hv => by
          have hnot : v ∉ A := Finset.disjoint_right.mp hA_disj hv
          simp [simpBarycenter, hnot])
      · intro j
        rw [hu_val]
        simp only [simpBarycenter]
        split_ifs
        · exact le_rfl
        · exact le_of_lt (div_pos one_pos hcard_pos)

    have he_u_eq : (Pi.single u (1 : ℝ) : Fin M.n → ℝ) = simpBarycenter M.n {u} := by
      ext j
      simp only [simpBarycenter, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]
      by_cases hju : j = u
      · subst hju; simp
      · simp [hju]
    have hPure_eu : Pure (Pi.single u (1 : ℝ)) := by
      rw [he_u_eq]
      exact hPure_bary {u} (by simp) (fun v hv => by
        rw [Finset.mem_singleton.mp hv]; simp)
    have hPure_be : Pure (simpBarycenter M.n {u, u₁}) :=
      hPure_bary {u, u₁} (by simp) (fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp
        · rw [Finset.mem_singleton.mp hv']; simp)
    have hPure_bf : Pure (simpBarycenter M.n {u, u₁, u₂}) :=
      hPure_bary {u, u₁, u₂} (by simp) Finset.Subset.rfl

    
    have hMixed_rh : ∀ s ∈ rh, Mixed (b_ε s) := by
      intro s hs
      obtain ⟨hs_sd, he_sub, hs_out⟩ := hrh_s s hs
      obtain ⟨_, ⟨t', ht'_mem, hs_sub_t'⟩⟩ := (Finset.mem_filter.mp hs_sd).2
      have ht'_spec := hTets t' ht'_mem
      have hu_s : u ∈ s := he_sub (by simp)
      have hs_in_le : (s ∩ X_opp).card ≤ 3 := by
        have ht'_card : (zhTetFinset t').card = 4 := ht'_spec.1
        have ht'_in_le : (zhTetFinset t' ∩ X_opp).card ≤ 3 := by
          have hle4 : (zhTetFinset t' ∩ X_opp).card ≤ 4 := by
            rw [← ht'_card]; exact Finset.card_le_card Finset.inter_subset_left
          by_contra hgt
          have heq_set : zhTetFinset t' ∩ X_opp = zhTetFinset t' :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [ht'_card]; omega)
          exact ht'_spec.2.1 (by rw [← heq_set]; exact Finset.inter_subset_right)
        have hsub_in : s ∩ X_opp ⊆ zhTetFinset t' ∩ X_opp := fun x hx =>
          Finset.mem_inter.mpr ⟨hs_sub_t' (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
        exact le_trans (Finset.card_le_card hsub_in) ht'_in_le
      have hDisj_s : Disjoint s X_side :=
        Disjoint.mono_left hs_sub_t'
          (ht'_spec.2.2 ⟨u, Finset.mem_inter.mpr ⟨hs_sub_t' hu_s, hu⟩⟩)
      have hbds := hb_mixed_bounds s hu_s hs_out hs_in_le hDisj_s
      exact ⟨hbds.1, hbds.2.1, hbds.2.2.1, hbds.2.2.2.1⟩

    have hgetLastD_mem : ∀ (l : List (Finset (Fin M.n))) (d : Finset (Fin M.n)),
        l ≠ [] → l.getLastD d ∈ l := by
      intro l d hne
      induction l with
      | nil => exact absurd rfl hne
      | cons a tl ih =>
        cases tl with
        | nil => simp
        | cons b tl' =>
          rw [List.getLastD_cons]
          exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b tl'))

    have hrh_ne : rh ≠ [] := by
      intro h; rw [h] at hrh_len; simp at hrh_len
    have hMixed_blast : Mixed (b_ε (rh.getLastD {u, u₁, u₂})) :=
      hMixed_rh (rh.getLastD {u, u₁, u₂}) (hgetLastD_mem rh {u, u₁, u₂} hrh_ne)

    have hMixed_interp : ∀ u_param : ℝ, Mixed (fc1cInterpChain (rh.map b_ε) u_param) := by
      intro u_param
      have hlen_rim : 2 ≤ (rh.map b_ε).length := by simp; omega
      dsimp only [fc1cInterpChain]
      split_ifs with hle1
      · omega
      · let n_seg : ℕ := (rh.map b_ε).length - 1
        have hn_pos : 1 ≤ n_seg := by omega
        let s_val : ℝ := max 0 (min (n_seg : ℝ) ((n_seg : ℝ) * u_param))
        have hs0 : 0 ≤ s_val := le_max_left 0 _
        have hsn : s_val ≤ (n_seg : ℝ) := max_le (Nat.cast_nonneg n_seg) (min_le_left _ _)
        let k : ℕ := min (n_seg - 1) (Int.floor s_val).toNat
        have hk_le_toNat : k ≤ (Int.floor s_val).toNat := min_le_right _ _
        have hfloor_nn : 0 ≤ Int.floor s_val := Int.floor_nonneg.mpr hs0
        have hk_le_s : (k : ℝ) ≤ s_val := by
          have hk_int : (k : ℤ) ≤ Int.floor s_val := by
            calc (k : ℤ) ≤ ((Int.floor s_val).toNat : ℤ) := by exact_mod_cast hk_le_toNat
              _ = Int.floor s_val := Int.toNat_of_nonneg hfloor_nn
          have hk_real : (k : ℝ) ≤ (Int.floor s_val : ℝ) := by exact_mod_cast hk_int
          exact le_trans hk_real (Int.floor_le s_val)
        have hs_le_k1 : s_val ≤ (k : ℝ) + 1 := by
          rcases le_total (n_seg - 1) (Int.floor s_val).toNat with hle | hle
          · have hk_eq : k = n_seg - 1 := min_eq_left hle
            have hk1_nat : k + 1 = n_seg := by omega
            have hk1_real : (k : ℝ) + 1 = (n_seg : ℝ) := by exact_mod_cast hk1_nat
            linarith
          · have hk_eq : k = (Int.floor s_val).toNat := min_eq_right hle
            have hk_int : (k : ℤ) = Int.floor s_val := by
              rw [hk_eq]; exact Int.toNat_of_nonneg hfloor_nn
            have hk_real : (k : ℝ) = (Int.floor s_val : ℝ) := by exact_mod_cast hk_int
            linarith [Int.lt_floor_add_one s_val]
        have hmem0 : (rh.map b_ε)[k]'(by omega) ∈ rh.map b_ε := List.getElem_mem _
        have hmem1 : (rh.map b_ε)[k + 1]'(by omega) ∈ rh.map b_ε := List.getElem_mem _
        rcases List.mem_map.mp hmem0 with ⟨s₀, hs₀_rh, hs₀_eq⟩
        rcases List.mem_map.mp hmem1 with ⟨s₁_r, hs₁_rh, hs₁_eq⟩
        have hM0 : Mixed ((rh.map b_ε)[k]'(by omega)) := by rw [← hs₀_eq]; exact hMixed_rh s₀ hs₀_rh
        have hM1 : Mixed ((rh.map b_ε)[k + 1]'(by omega)) := by
          rw [← hs₁_eq]; exact hMixed_rh s₁_r hs₁_rh
        exact hMixed_conv (s_val - (k : ℝ)) _ _ (by linarith) (by linarith) hM0 hM1

    
    have hEval_eq : cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh (fun p => L_bary (Φ p)) w_arc x =
        if x 2 ≤ x 1 then
          (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (x 0) • simpBarycenter M.n {u, u₁} +
          (x 1 - x 2) • simpBarycenter M.n {u, u₁, u₂} +
          (x 2) • b_ε (rh.getLastD {u, u₁, u₂})
        else if x 2 ≤ x 0 + x 1 then
          (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter M.n {u, u₁} +
          (x 2) • fc1cInterpChain (rh.map b_ε) (x 1 / x 2)
        else
          let g := x 0 + x 1
          let w : ℝ × ℝ := if g ≤ 0 then (0, 0) else g • w_arc (x 1 / g)
          (1 - x 2) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (x 2) • L_bary (Φ ((1 / x 2) • w)) := by
      dsimp only [cut2shSectorPrismEval]
      rw [← hb_def]

    
    rcases hx with ⟨hx0, hx1, hx01, hx2_0, hx2_1⟩
    dsimp only
    rw [hEval_eq]
    split_ifs with hbr1 hbr2
    · 
      exact hComb4 (1 - x 0 - x 1) (x 0) (x 1 - x 2) (x 2)
        (Pi.single u 1) (simpBarycenter M.n {u, u₁}) (simpBarycenter M.n {u, u₁, u₂})
        (b_ε (rh.getLastD {u, u₁, u₂}))
        (by linarith) hx0 (by linarith) hx2_0 (by ring)
        hPure_eu hPure_be hPure_bf hMixed_blast
    · 
      have hz_eq :
          (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter M.n {u, u₁} +
          (x 2) • fc1cInterpChain (rh.map b_ε) (x 1 / x 2) =
          (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter M.n {u, u₁} +
          (0 : ℝ) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (x 2) • fc1cInterpChain (rh.map b_ε) (x 1 / x 2) := by simp
      rw [hz_eq]
      exact hComb4 (1 - x 0 - x 1) (x 0 + x 1 - x 2) 0 (x 2)
        (Pi.single u 1) (simpBarycenter M.n {u, u₁}) (Pi.single u 1)
        (fc1cInterpChain (rh.map b_ε) (x 1 / x 2))
        (by linarith) (by linarith) le_rfl hx2_0 (by ring)
        hPure_eu hPure_be hPure_eu (hMixed_interp (x 1 / x 2))
    · 
      have hτ_pos : 0 < x 2 := by linarith
      obtain ⟨w, hw_def⟩ : ∃ w_pt : ℝ × ℝ,
          w_pt = (if x 0 + x 1 ≤ 0 then (0, 0) else (x 0 + x 1) • w_arc (x 1 / (x 0 + x 1))) :=
        ⟨_, rfl⟩
      have hw_in_sq : ((1 / x 2) • w) ∈ closedSquare2 1 := by
        rw [hw_def]
        split_ifs with hg0
        · simp [closedSquare2]
        · have hg_pos : 0 < x 0 + x 1 := lt_of_not_ge hg0
          have hx1_div_mem : x 1 / (x 0 + x 1) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hx1 (le_of_lt hg_pos),
             (div_le_one hg_pos).mpr (by linarith)⟩
          have hq := hw (x 1 / (x 0 + x 1)) hx1_div_mem
          have hgt_nn : 0 ≤ (x 0 + x 1) / x 2 := div_nonneg (le_of_lt hg_pos) (le_of_lt hτ_pos)
          have hgt_le1 : (x 0 + x 1) / x 2 ≤ 1 :=
            le_of_lt ((div_lt_one hτ_pos).mpr (by linarith))
          refine ⟨?_, ?_⟩
          · simp only [Prod.smul_fst, smul_eq_mul]
            rw [show (1 / x 2) * ((x 0 + x 1) * (w_arc (x 1 / (x 0 + x 1))).1) =
                  ((x 0 + x 1) / x 2) * (w_arc (x 1 / (x 0 + x 1))).1 by ring,
                abs_mul, abs_of_nonneg hgt_nn]
            calc ((x 0 + x 1) / x 2) * |(w_arc (x 1 / (x 0 + x 1))).1|
                ≤ ((x 0 + x 1) / x 2) * 1 := mul_le_mul_of_nonneg_left hq.1 hgt_nn
              _ ≤ 1 := by linarith
          · simp only [Prod.smul_snd, smul_eq_mul]
            rw [show (1 / x 2) * ((x 0 + x 1) * (w_arc (x 1 / (x 0 + x 1))).2) =
                  ((x 0 + x 1) / x 2) * (w_arc (x 1 / (x 0 + x 1))).2 by ring,
                abs_mul, abs_of_nonneg hgt_nn]
            calc ((x 0 + x 1) / x 2) * |(w_arc (x 1 / (x 0 + x 1))).2|
                ≤ ((x 0 + x 1) / x 2) * 1 := mul_le_mul_of_nonneg_left hq.2 hgt_nn
              _ ≤ 1 := by linarith
      have hMixed_lid : Mixed (L_bary (Φ ((1 / x 2) • w))) :=
        hConj2 (Φ ((1 / x 2) • w)) (hΦ hw_in_sq)
      dsimp only
      rw [← hw_def]
      have hz_eq :
          (1 - x 2) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (x 2) • L_bary (Φ ((1 / x 2) • w)) =
          (1 - x 2) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (0 : ℝ) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (0 : ℝ) • (Pi.single u (1 : ℝ) : Fin M.n → ℝ) +
          (x 2) • L_bary (Φ ((1 / x 2) • w)) := by simp
      rw [hz_eq]
      exact hComb4 (1 - x 2) 0 0 (x 2)
        (Pi.single u 1) (Pi.single u 1) (Pi.single u 1)
        (L_bary (Φ ((1 / x 2) • w)))
        (by linarith) le_rfl le_rfl hx2_0 (by ring)
        hPure_eu hPure_eu hPure_eu hMixed_lid

  subst hL_def hLid_def
  exact ⟨hConj1, hConj2, hConj3, hConj4⟩


theorem cut2sh_sector_seam_agreement_and_cont : ∀ (K_sd : ZHCombMan3) (X₀_sd : Finset (Fin K_sd.n)) (σ_sd : Fin K_sd.n → ℤ)
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
      (C_sd : Finset (Fin K_sd.n)) (ε_star : ℤ) (ε_col : ℝ)
      (rimHalfOf : Finset (Fin (K_sd.n + X₀_sd.card)) →
        Finset (Fin (K_sd.n + X₀_sd.card)) → List (Finset (Fin (K_sd.n + X₀_sd.card))))
      (cycLidOf : Fin (K_sd.n + X₀_sd.card) →
        List (Fin (fc1cSdCard (fc1s1BuildSplitMan K_sd X₀_sd σ_sd))))
      (Φ_of : Fin (K_sd.n + X₀_sd.card) → ℝ × ℝ →
        (Fin (fc1cSdCard (fc1s1BuildSplitMan K_sd X₀_sd σ_sd)) → ℝ))
      (w_arc_of : Fin (K_sd.n + X₀_sd.card) → Fin (K_sd.n + X₀_sd.card) →
        Fin (K_sd.n + X₀_sd.card) → ℝ → ℝ × ℝ),
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let emb_opp := if ε_star = 1 then fc1s1EmbNeg K_sd X₀_sd else fc1s1EmbPos K_sd X₀_sd
      let X_opp := X₀_sd.image emb_opp
      let C_opp := C_sd.image emb_opp
      let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
        (fun f => f.image emb_opp)
      let S_C_opp := surf2Carrier M_split.n tris_C_opp
      let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
      let D_dom := {z : Fin M_split.n → ℝ | z ∈ S_C_opp ∧ ∃ u ∈ V_act, ∀ v ∈ C_opp, z v ≤ z u}
      let Ψ_lid_of : Fin M_split.n → ℝ × ℝ → (Fin M_split.n → ℝ) :=
        fun u p => cut2shWeightedBaryMap M_split X_opp ε_col (Φ_of u p)
      let B_cup := cut2shBuildCupMap K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col
        rimHalfOf Ψ_lid_of w_arc_of
      Cut2SHIntOppLidAndRimSpec K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star rimHalfOf cycLidOf →
      (∀ u ∈ V_act, Set.InjOn (Φ_of u) (closedSquare2 1)) →
      (∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_split.n,
        u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
        ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp →
        let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
        (∀ s ∈ Set.Icc (0 : ℝ) 1, w_arc_of u u₁ u₂ s ∈ closedSquare2 1) ∧
        (∀ (hs_mem : ∀ s ∈ rh, s ∈ fc1cSdFinset M_split), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Φ_of u (w_arc_of u u₁ u₂ s) =
            fc1cInterpChain
              (List.ofFn (fun r : Fin rh.length =>
                (Pi.single (fc1cSdEquiv M_split ⟨rh[r.val]'r.isLt, hs_mem _ (List.getElem_mem r.isLt)⟩)
                  (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)))
              s) ∧
        ContinuousOn (cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh (Ψ_lid_of u) (w_arc_of u u₁ u₂))
          (pecsStdTriPrism3 0 1)) →
      ContinuousOn B_cup (D_dom ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ z ∈ D_dom, B_cup (z, 0) = z) ∧
      (∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_split.n,
        u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
        ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp →
        ∀ x ∈ pecsStdTriPrism3 0 1,
          B_cup ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M_split.n → ℝ) +
                 x 0 • simpBarycenter M_split.n {u, u₁} +
                 x 1 • simpBarycenter M_split.n {u, u₁, u₂}, x 2) =
            cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
              (Ψ_lid_of u) (w_arc_of u u₁ u₂) x) :=
by
  classical
  intro K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col rimHalfOf cycLidOf Φ_of w_arc_of
  intro M_split emb_opp X_opp C_opp tris_C_opp S_C_opp V_act D_dom Ψ_lid_of B_cup
  intro hLidRim hInj_Φ hSec_hyp
  let M_n : ℕ := K_sd.n + X₀_sd.card
  obtain ⟨_hC_sub, _hInj_opp, _hDisj_opp_side, _hNodup_tris, _hNodup_tets,
      _hTets_spec, hTris_spec, _hDom_sub, hSector_ex, _hLid_disk, _hLid_flags,
      hRim_walk, _hBdry_cov⟩ := id hLidRim

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  have hInterp0 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (pts : List E) (h2 : 2 ≤ pts.length),
      fc1cInterpChain pts 0 = pts[0]'(by omega) := by
    intro E _ _ pts h2
    have hGet : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length),
        i = j → pts[i]'hi = pts[j]'hj := by
      rintro i _ hi _ rfl; rfl
    unfold fc1cInterpChain
    rw [dif_neg (by omega)]
    dsimp only
    have hs : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)) = 0 := by
      rw [mul_zero, min_eq_right (Nat.cast_nonneg _), max_self]
    have hk : min (pts.length - 1 - 1) (Int.floor
        (max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)))).toNat = 0 := by
      rw [hs, Int.floor_zero]
      simp
    have hα : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)) -
        ((min (pts.length - 1 - 1) (Int.floor
          (max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)))).toNat : ℕ) : ℝ) = 0 := by
      rw [hk, hs]
      norm_num
    rw [hα]
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact hGet _ 0 _ _ hk

  have hInterp1 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (pts : List E) (h2 : 2 ≤ pts.length),
      fc1cInterpChain pts 1 = pts[pts.length - 1]'(by omega) := by
    intro E _ _ pts h2
    have hGet : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length),
        i = j → pts[i]'hi = pts[j]'hj := by
      rintro i _ hi _ rfl; rfl
    unfold fc1cInterpChain
    rw [dif_neg (by omega)]
    dsimp only
    have hn1 : 1 ≤ pts.length - 1 := by omega
    have hs : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 1)) =
        ((pts.length - 1 : ℕ) : ℝ) := by
      rw [mul_one, min_self, max_eq_right (Nat.cast_nonneg _)]
    have hk : min (pts.length - 1 - 1) (Int.floor
        (max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 1)))).toNat =
        pts.length - 1 - 1 := by
      rw [hs, Int.floor_natCast, Int.toNat_natCast]
      exact min_eq_left (by omega)
    have hα : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 1)) -
        ((min (pts.length - 1 - 1) (Int.floor
          (max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 1)))).toNat : ℕ) : ℝ) = 1 := by
      rw [hk, hs, Nat.cast_sub hn1]
      push_cast
      ring
    rw [hα]
    simp only [sub_self, zero_smul, one_smul, zero_add]
    exact hGet _ (pts.length - 1) _ _ (by rw [hk]; omega)

  have hOfFnZero : ∀ {E : Type} {m : ℕ} (g : Fin m → E) (h0 : 0 < m),
      (List.ofFn g)[0]'(by simp [List.length_ofFn]; exact h0) = g ⟨0, h0⟩ := by
    intro E m g h0
    rw [List.getElem_ofFn]

  have hOfFnLast : ∀ {E : Type} {m : ℕ} (g : Fin m → E) (hm : 2 ≤ m)
      (hL : m - 1 < m),
      (List.ofFn g)[(List.ofFn g).length - 1]'(by simp [List.length_ofFn]; omega) =
        g ⟨m - 1, hL⟩ := by
    intro E m g hm hL
    rw [List.getElem_ofFn]
    exact congrArg g (Fin.ext (by simp [List.length_ofFn]))

  have hLastD : ∀ {α : Type} (l : List α) (d : α) (hL : l.length - 1 < l.length),
      l.getLastD d = l[l.length - 1]'hL := by
    intro α l d hL
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hL]
    rfl

  let IsValidSector (σ : Fin M_n × Fin M_n × Fin M_n) : Prop :=
    σ.1 ∈ V_act ∧ σ.2.1 ≠ σ.1 ∧ σ.2.2 ≠ σ.1 ∧ σ.2.1 ≠ σ.2.2 ∧
    ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n)) ∈ tris_C_opp

  let InSector (σ : Fin M_n × Fin M_n × Fin M_n) (z : Fin M_n → ℝ) : Prop :=
    σ.1 ∈ V_act ∧ σ.2.1 ≠ σ.1 ∧ σ.2.2 ≠ σ.1 ∧ σ.2.1 ≠ σ.2.2 ∧
    ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n)) ∈ tris_C_opp ∧
    z ∈ simplexCarrier M_n {σ.1, σ.2.1, σ.2.2} ∧
    z σ.2.2 ≤ z σ.2.1 ∧ z σ.2.1 ≤ z σ.1

  have hInSector_iff : ∀ σ z, InSector σ z ↔
      IsValidSector σ ∧ z ∈ simplexCarrier M_n {σ.1, σ.2.1, σ.2.2} ∧
      z σ.2.2 ≤ z σ.2.1 ∧ z σ.2.1 ≤ z σ.1 := by
    intro σ z
    dsimp only [InSector, IsValidSector]
    tauto

  have hLastTetEq : ∀ (σ σ' : Fin M_n × Fin M_n × Fin M_n),
      IsValidSector σ → IsValidSector σ' →
      ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n)) = {σ'.1, σ'.2.1, σ'.2.2} →
      let rh := rimHalfOf {σ.1, σ.2.1} {σ.1, σ.2.1, σ.2.2}
      let rh' := rimHalfOf {σ'.1, σ'.2.1} {σ'.1, σ'.2.1, σ'.2.2}
      (∀ (hL : rh.length - 1 < rh.length) (hL' : rh'.length - 1 < rh'.length),
        rh[rh.length - 1]'hL = rh'[rh'.length - 1]'hL') ∧
      rh.getLastD {σ.1, σ.2.1, σ.2.2} = rh'.getLastD {σ'.1, σ'.2.1, σ'.2.2} := by
    rintro ⟨u, u₁, u₂⟩ ⟨u', u'₁, u'₂⟩ ⟨hu, hu₁, hu₂, hu₁₂, hf⟩ ⟨hu', hu'₁, hu'₂, hu'₁₂, _hf'⟩ hf_eq
    dsimp only
    obtain ⟨hrh_len, _, _, _, hrh_last, _, _⟩ := hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf
    obtain ⟨hrh'_len, _, _, _, hrh'_last, _, _⟩ := hRim_walk u' hu' u'₁ u'₂ hu'₁ hu'₂ hu'₁₂ (hf_eq ▸ hf)
    have hL₀ : (rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 <
        (rimHalfOf {u, u₁} {u, u₁, u₂}).length :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hrh_len) Nat.zero_lt_one
    have hL'₀ : (rimHalfOf {u', u'₁} {u', u'₁, u'₂}).length - 1 <
        (rimHalfOf {u', u'₁} {u', u'₁, u'₂}).length :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hrh'_len) Nat.zero_lt_one
    have hEqIdx : ∀ (hL : (rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 <
          (rimHalfOf {u, u₁} {u, u₁, u₂}).length)
        (hL' : (rimHalfOf {u', u'₁} {u', u'₁, u'₂}).length - 1 <
          (rimHalfOf {u', u'₁} {u', u'₁, u'₂}).length),
        (rimHalfOf {u, u₁} {u, u₁, u₂})[(rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1]'hL =
          (rimHalfOf {u', u'₁} {u', u'₁, u'₂})[(rimHalfOf {u', u'₁} {u', u'₁, u'₂}).length - 1]'hL' := by
      intro hL hL'
      obtain ⟨t_a, ht_a, hsub_a, heq_a⟩ := hrh_last hL
      obtain ⟨t_b, ht_b, hsub_b, heq_b⟩ := hrh'_last hL'
      have hsub_b' : ({u, u₁, u₂} : Finset (Fin M_split.n)) ⊆ zhTetFinset t_b :=
        fun v hv => hsub_b (hf_eq ▸ hv)
      obtain ⟨t₀, _, huniq⟩ := (hTris_spec {u, u₁, u₂} hf).2.2
      have hta0 : t_a = t₀ := huniq t_a ⟨ht_a, hsub_a⟩
      have htb0 : t_b = t₀ := huniq t_b ⟨ht_b, hsub_b'⟩
      exact heq_a.trans ((congrArg zhTetFinset (hta0.trans htb0.symm)).trans heq_b.symm)
    refine ⟨hEqIdx, ?_⟩
    rw [hLastD _ _ hL₀, hLastD _ _ hL'₀]
    exact hEqIdx hL₀ hL'₀

  have hWArc0Eq : ∀ u u₁ u₂ u'₂ : Fin M_n,
      IsValidSector (u, u₁, u₂) → IsValidSector (u, u₁, u'₂) →
      w_arc_of u u₁ u₂ 0 = w_arc_of u u₁ u'₂ 0 := by
    intro u u₁ u₂ u'₂ hV hV'
    rcases hV with ⟨hu, hu₁, hu₂, hu₁₂, hf⟩
    rcases hV' with ⟨_, _, hu'₂, hu₁'₂, hf'⟩
    dsimp only at hu hu₁ hu₂ hu₁₂ hf hu'₂ hu₁'₂ hf'
    obtain ⟨hrh_len, _, hrh_s, _, _, _, hrh_zero⟩ := hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf
    obtain ⟨hrh'_len, _, hrh'_s, _, _, _, _⟩ := hRim_walk u hu u₁ u'₂ hu₁ hu'₂ hu₁'₂ hf'
    have h0 : 0 < (rimHalfOf {u, u₁} {u, u₁, u₂}).length :=
      Nat.lt_of_lt_of_le (by decide : 0 < 2) hrh_len
    have h0' : 0 < (rimHalfOf {u, u₁} {u, u₁, u'₂}).length :=
      Nat.lt_of_lt_of_le (by decide : 0 < 2) hrh'_len
    have hs_mem : ∀ s ∈ rimHalfOf {u, u₁} {u, u₁, u₂}, s ∈ fc1cSdFinset M_split :=
      fun s hs => (hrh_s s hs).1
    have hs'_mem : ∀ s ∈ rimHalfOf {u, u₁} {u, u₁, u'₂}, s ∈ fc1cSdFinset M_split :=
      fun s hs => (hrh'_s s hs).1
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨hw_sq, hw_eval, _⟩ := hSec_hyp u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf
    obtain ⟨hw'_sq, hw'_eval, _⟩ := hSec_hyp u hu u₁ u'₂ hu₁ hu'₂ hu₁'₂ hf'
    let f1 : Fin (rimHalfOf {u, u₁} {u, u₁, u₂}).length →
        (Fin (fc1cSdCard M_split) → ℝ) :=
      fun r => Pi.single (fc1cSdEquiv M_split
        ⟨(rimHalfOf {u, u₁} {u, u₁, u₂})[r.val]'r.isLt, hs_mem _ (List.getElem_mem r.isLt)⟩) 1
    let f2 : Fin (rimHalfOf {u, u₁} {u, u₁, u'₂}).length →
        (Fin (fc1cSdCard M_split) → ℝ) :=
      fun r => Pi.single (fc1cSdEquiv M_split
        ⟨(rimHalfOf {u, u₁} {u, u₁, u'₂})[r.val]'r.isLt, hs'_mem _ (List.getElem_mem r.isLt)⟩) 1
    have hlen1 : 2 ≤ (List.ofFn f1).length := by rw [List.length_ofFn]; exact hrh_len
    have hlen2 : 2 ≤ (List.ofFn f2).length := by rw [List.length_ofFn]; exact hrh'_len
    have he1 : Φ_of u (w_arc_of u u₁ u₂ 0) = f1 ⟨0, h0⟩ :=
      (hw_eval hs_mem 0 h0_mem).trans ((hInterp0 (List.ofFn f1) hlen1).trans (hOfFnZero f1 h0))
    have he2 : Φ_of u (w_arc_of u u₁ u'₂ 0) = f2 ⟨0, h0'⟩ :=
      (hw'_eval hs'_mem 0 h0_mem).trans ((hInterp0 (List.ofFn f2) hlen2).trans (hOfFnZero f2 h0'))
    have hΦ_eq : Φ_of u (w_arc_of u u₁ u₂ 0) = Φ_of u (w_arc_of u u₁ u'₂ 0) := by
      rw [he1, he2]
      dsimp only [f1, f2]
      congr 2
      exact Subtype.ext (hrh_zero u'₂ hu'₂ hu₁'₂.symm hf' h0 h0')
    exact hInj_Φ u hu (hw_sq 0 h0_mem) (hw'_sq 0 h0_mem) hΦ_eq

  have hWArc1Eq : ∀ u u₁ u₂ : Fin M_n,
      IsValidSector (u, u₁, u₂) →
      w_arc_of u u₁ u₂ 1 = w_arc_of u u₂ u₁ 1 := by
    intro u u₁ u₂ hV
    have hf_eq : ({u, u₁, u₂} : Finset (Fin M_n)) = {u, u₂, u₁} :=
      congrArg (insert u) (Finset.pair_comm u₁ u₂)
    have hV' : IsValidSector (u, u₂, u₁) :=
      ⟨hV.1, hV.2.2.1, hV.2.1, hV.2.2.2.1.symm, hf_eq ▸ hV.2.2.2.2⟩
    have hLast_idx := (hLastTetEq (u, u₁, u₂) (u, u₂, u₁) hV hV' hf_eq).1
    dsimp only at hLast_idx
    rcases hV with ⟨hu, hu₁, hu₂, hu₁₂, hf⟩
    rcases hV' with ⟨_, _, _, hu₂₁, hf'⟩
    dsimp only at hu hu₁ hu₂ hu₁₂ hf hu₂₁ hf'
    obtain ⟨hrh_len, _, hrh_s, _, _, _, _⟩ := hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf
    obtain ⟨hrh'_len, _, hrh'_s, _, _, _, _⟩ := hRim_walk u hu u₂ u₁ hu₂ hu₁ hu₂₁ hf'
    have hL : (rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 <
        (rimHalfOf {u, u₁} {u, u₁, u₂}).length :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hrh_len) Nat.zero_lt_one
    have hL' : (rimHalfOf {u, u₂} {u, u₂, u₁}).length - 1 <
        (rimHalfOf {u, u₂} {u, u₂, u₁}).length :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hrh'_len) Nat.zero_lt_one
    have hs_mem : ∀ s ∈ rimHalfOf {u, u₁} {u, u₁, u₂}, s ∈ fc1cSdFinset M_split :=
      fun s hs => (hrh_s s hs).1
    have hs'_mem : ∀ s ∈ rimHalfOf {u, u₂} {u, u₂, u₁}, s ∈ fc1cSdFinset M_split :=
      fun s hs => (hrh'_s s hs).1
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    obtain ⟨hw_sq, hw_eval, _⟩ := hSec_hyp u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf
    obtain ⟨hw'_sq, hw'_eval, _⟩ := hSec_hyp u hu u₂ u₁ hu₂ hu₁ hu₂₁ hf'
    let f1 : Fin (rimHalfOf {u, u₁} {u, u₁, u₂}).length →
        (Fin (fc1cSdCard M_split) → ℝ) :=
      fun r => Pi.single (fc1cSdEquiv M_split
        ⟨(rimHalfOf {u, u₁} {u, u₁, u₂})[r.val]'r.isLt, hs_mem _ (List.getElem_mem r.isLt)⟩) 1
    let f2 : Fin (rimHalfOf {u, u₂} {u, u₂, u₁}).length →
        (Fin (fc1cSdCard M_split) → ℝ) :=
      fun r => Pi.single (fc1cSdEquiv M_split
        ⟨(rimHalfOf {u, u₂} {u, u₂, u₁})[r.val]'r.isLt, hs'_mem _ (List.getElem_mem r.isLt)⟩) 1
    have hlen1 : 2 ≤ (List.ofFn f1).length := by rw [List.length_ofFn]; exact hrh_len
    have hlen2 : 2 ≤ (List.ofFn f2).length := by rw [List.length_ofFn]; exact hrh'_len
    have he1 : Φ_of u (w_arc_of u u₁ u₂ 1) =
        f1 ⟨(rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1, hL⟩ :=
      (hw_eval hs_mem 1 h1_mem).trans
        ((hInterp1 (List.ofFn f1) hlen1).trans (hOfFnLast f1 hrh_len hL))
    have he2 : Φ_of u (w_arc_of u u₂ u₁ 1) =
        f2 ⟨(rimHalfOf {u, u₂} {u, u₂, u₁}).length - 1, hL'⟩ :=
      (hw'_eval hs'_mem 1 h1_mem).trans
        ((hInterp1 (List.ofFn f2) hlen2).trans (hOfFnLast f2 hrh'_len hL'))
    have hΦ_eq : Φ_of u (w_arc_of u u₁ u₂ 1) = Φ_of u (w_arc_of u u₂ u₁ 1) := by
      rw [he1, he2]
      dsimp only [f1, f2]
      congr 2
      exact Subtype.ext (hLast_idx hL hL')
    exact hInj_Φ u hu (hw_sq 1 h1_mem) (hw'_sq 1 h1_mem) hΦ_eq

  let ι_σ (u u₁ u₂ : Fin M_n) (α₁ α₂ : ℝ) : Fin M_n → ℝ :=
    (1 - α₁ - α₂) • (Pi.single u (1 : ℝ) : Fin M_n → ℝ) +
    α₁ • simpBarycenter M_n {u, u₁} +
    α₂ • simpBarycenter M_n {u, u₁, u₂}

  let π_σ (u₁ u₂ : Fin M_n) (p : (Fin M_n → ℝ) × ℝ) : R3 :=
    BraidClosure.mkR3 (2 * (p.1 u₁ - p.1 u₂)) (3 * p.1 u₂) p.2

  have hSectorProps : ∀ (σ : Fin M_n × Fin M_n × Fin M_n) (z : Fin M_n → ℝ),
      InSector σ z →
      z σ.1 + z σ.2.1 + z σ.2.2 = 1 ∧
      (∀ j : Fin M_n, z j ≤ z σ.1) ∧
      1 / 3 ≤ z σ.1 := by
    rintro ⟨u, u₁, u₂⟩ z hIn
    rcases (hInSector_iff (u, u₁, u₂) z).mp hIn with
      ⟨⟨_, hu₁, hu₂, hu₁₂, _⟩, ⟨hz_nonneg, hz_sum, hz_supp⟩, hz21, hz10⟩
    dsimp only at hu₁ hu₂ hu₁₂ hz21 hz10 ⊢
    have hu_not : u ∉ ({u₁, u₂} : Finset (Fin M_n)) := by simp [hu₁.symm, hu₂.symm]
    have hu1_not : u₁ ∉ ({u₂} : Finset (Fin M_n)) := by simp [hu₁₂]
    have hz_sum3 : z u + z u₁ + z u₂ = 1 := by
      have h_eq : ∑ i ∈ ({u, u₁, u₂} : Finset (Fin M_n)), z i = ∑ i : Fin M_n, z i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_supp i hi)
      rw [Finset.sum_insert hu_not, Finset.sum_insert hu1_not, Finset.sum_singleton, hz_sum] at h_eq
      linarith
    refine ⟨hz_sum3, ?_, by linarith⟩
    intro j
    by_cases hju : j = u
    · rw [hju]
    · by_cases hju1 : j = u₁
      · rw [hju1]; exact hz10
      · by_cases hju2 : j = u₂
        · rw [hju2]; exact le_trans hz21 hz10
        · rw [hz_supp j (by simp [hju, hju1, hju2])]
          exact hz_nonneg u

  have hFwd : ∀ (u u₁ u₂ : Fin M_n),
      IsValidSector (u, u₁, u₂) →
      ∀ x ∈ pecsStdTriPrism3 0 1,
        let z := ι_σ u u₁ u₂ (x 0) (x 1)
        InSector (u, u₁, u₂) z ∧ π_σ u₁ u₂ (z, x 2) = x := by
    intro u u₁ u₂ hV x ⟨hx0, hx1, hx01, _hx2a, _hx2b⟩
    rcases hV with ⟨hu, hu₁, hu₂, hu₁₂, hf⟩
    dsimp only at hu hu₁ hu₂ hu₁₂ hf ⊢
    have hcard2 : ({u, u₁} : Finset (Fin M_n)).card = 2 := Finset.card_pair hu₁.symm
    have hcard3 : ({u, u₁, u₂} : Finset (Fin M_n)).card = 3 := by
      simp [hu₁.symm, hu₂.symm, hu₁₂]
    have hu_not : u ∉ ({u₁, u₂} : Finset (Fin M_n)) := by simp [hu₁.symm, hu₂.symm]
    have hu1_not : u₁ ∉ ({u₂} : Finset (Fin M_n)) := by simp [hu₁₂]
    set z := ι_σ u u₁ u₂ (x 0) (x 1)
    have hzu : z u = (1 - x 0 - x 1) + x 0 / 2 + x 1 / 3 := by
      dsimp only [z, ι_σ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard2, hcard3]
      simp
      ring
    have hzu1 : z u₁ = x 0 / 2 + x 1 / 3 := by
      dsimp only [z, ι_σ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard2, hcard3]
      simp [hu₁]
      ring
    have hzu2 : z u₂ = x 1 / 3 := by
      dsimp only [z, ι_σ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard2, hcard3]
      simp [hu₂, hu₁₂.symm]
      ring
    have hz_out : ∀ j : Fin M_n, j ∉ ({u, u₁, u₂} : Finset (Fin M_n)) → z j = 0 := by
      intro j hj
      have hju : j ≠ u := fun h => hj (by simp [h])
      have hju1 : j ≠ u₁ := fun h => hj (by simp [h])
      have hju2 : j ≠ u₂ := fun h => hj (by simp [h])
      dsimp only [z, ι_σ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter]
      simp [hju, hju1, hju2]
    have hz_simp : z ∈ simplexCarrier M_n {u, u₁, u₂} := by
      refine ⟨?_, ?_, hz_out⟩
      · intro j
        by_cases hju : j = u
        · rw [hju, hzu]; linarith
        · by_cases hju1 : j = u₁
          · rw [hju1, hzu1]; linarith
          · by_cases hju2 : j = u₂
            · rw [hju2, hzu2]; linarith
            · rw [hz_out j (by simp [hju, hju1, hju2])]
      · have hsum_eq : (∑ j ∈ ({u, u₁, u₂} : Finset (Fin M_n)), z j) = ∑ j : Fin M_n, z j :=
          Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hz_out j hj)
        rw [← hsum_eq, Finset.sum_insert hu_not, Finset.sum_insert hu1_not, Finset.sum_singleton,
          hzu, hzu1, hzu2]
        ring
    refine ⟨⟨hu, hu₁, hu₂, hu₁₂, hf, hz_simp,
      by rw [hzu1, hzu2]; linarith, by rw [hzu, hzu1]; linarith⟩, ?_⟩
    ext i
    fin_cases i
    · change (π_σ u₁ u₂ (z, x 2)) 0 = x 0
      dsimp only [π_σ]
      rw [hmk0, hzu1, hzu2]
      ring
    · change (π_σ u₁ u₂ (z, x 2)) 1 = x 1
      dsimp only [π_σ]
      rw [hmk1, hzu2]
      ring
    · change (π_σ u₁ u₂ (z, x 2)) 2 = x 2
      dsimp only [π_σ]
      rw [hmk2]

  have hRev : ∀ (u u₁ u₂ : Fin M_n) (z : Fin M_n → ℝ),
      InSector (u, u₁, u₂) z →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        let x := π_σ u₁ u₂ (z, τ)
        x ∈ pecsStdTriPrism3 0 1 ∧ ι_σ u u₁ u₂ (x 0) (x 1) = z := by
    intro u u₁ u₂ z hIn τ ⟨hτ0, hτ1⟩
    have hz_sum3 := (hSectorProps (u, u₁, u₂) z hIn).1
    rcases (hInSector_iff (u, u₁, u₂) z).mp hIn with
      ⟨⟨_, hu₁, hu₂, hu₁₂, _⟩, ⟨hz_nonneg, _, hz_supp⟩, hz21, hz10⟩
    dsimp only at hz_sum3 hu₁ hu₂ hu₁₂ hz21 hz10 ⊢
    have hcard2 : ({u, u₁} : Finset (Fin M_n)).card = 2 := Finset.card_pair hu₁.symm
    have hcard3 : ({u, u₁, u₂} : Finset (Fin M_n)).card = 3 := by
      simp [hu₁.symm, hu₂.symm, hu₁₂]
    set x := π_σ u₁ u₂ (z, τ)
    have hx0 : x 0 = 2 * (z u₁ - z u₂) := hmk0 _ _ _
    have hx1 : x 1 = 3 * z u₂ := hmk1 _ _ _
    have hx2 : x 2 = τ := hmk2 _ _ _
    refine ⟨⟨by rw [hx0]; linarith, by rw [hx1]; linarith [hz_nonneg u₂],
      by rw [hx0, hx1]; linarith, by rw [hx2]; exact hτ0, by rw [hx2]; exact hτ1⟩, ?_⟩
    ext j
    dsimp only [ι_σ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard2, hcard3, hx0, hx1]
    by_cases hju : j = u
    · subst hju; simp; linarith
    · by_cases hju1 : j = u₁
      · subst hju1; simp [hju]; ring
      · by_cases hju2 : j = u₂
        · subst hju2; simp [hju, hju1]; ring
        · rw [hz_supp j (by simp [hju, hju1, hju2])]
          simp [hju, hju1, hju2]

  obtain ⟨Ψ_lid_n, hΨ_eq⟩ :
      ∃ g : Fin M_n → ℝ × ℝ → (Fin M_n → ℝ), g = Ψ_lid_of := ⟨Ψ_lid_of, rfl⟩
  obtain ⟨D_dom_n, hD_eq⟩ :
      ∃ S : Set (Fin M_n → ℝ), S = D_dom := ⟨D_dom, rfl⟩

  have hDdom_iff : ∀ z : Fin M_n → ℝ, z ∈ D_dom_n ↔ ∃ σ, InSector σ z := by
    intro z
    rw [hD_eq]
    constructor
    · rintro ⟨hz_S, u, hu, hz_max⟩
      obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, hf, hz_simp, hz21, hz10⟩ :=
        hSector_ex u hu z hz_S hz_max
      exact ⟨(u, u₁, u₂), hu, hu₁, hu₂, hu₁₂, hf, hz_simp, hz21, hz10⟩
    · rintro ⟨⟨u, u₁, u₂⟩, hIn⟩
      have hz_le := (hSectorProps (u, u₁, u₂) z hIn).2.1
      rcases (hInSector_iff (u, u₁, u₂) z).mp hIn with ⟨⟨hu, _, _, _, hf⟩, hz_simp, _, _⟩
      exact ⟨⟨{u, u₁, u₂}, hf, hz_simp⟩, u, hu, fun v _ => hz_le v⟩

  let eval_of (σ : Fin M_n × Fin M_n × Fin M_n) (z : Fin M_n → ℝ) (τ : ℝ) : Fin M_n → ℝ :=
    cut2shSectorPrismEval X_opp ε_col σ.1 σ.2.1 σ.2.2
      (rimHalfOf {σ.1, σ.2.1} {σ.1, σ.2.1, σ.2.2})
      (Ψ_lid_n σ.1) (w_arc_of σ.1 σ.2.1 σ.2.2) (π_σ σ.2.1 σ.2.2 (z, τ))

  have hMove_apex : ∀ (u u₁ u₂ u'₁ u'₂ : Fin M_n) (z : Fin M_n → ℝ) (τ : ℝ),
      τ ∈ Set.Icc (0 : ℝ) 1 →
      z u₁ = 0 → z u₂ = 0 → z u'₁ = 0 → z u'₂ = 0 →
      eval_of (u, u₁, u₂) z τ = eval_of (u, u'₁, u'₂) z τ := by
    intro u u₁ u₂ u'₁ u'₂ z τ hτ hz1 hz2 hz'1 hz'2
    have hx_eq : π_σ u₁ u₂ (z, τ) = BraidClosure.mkR3 0 0 τ := by
      dsimp only [π_σ]; rw [hz1, hz2, sub_self, mul_zero, mul_zero]
    have hx'_eq : π_σ u'₁ u'₂ (z, τ) = BraidClosure.mkR3 0 0 τ := by
      dsimp only [π_σ]; rw [hz'1, hz'2, sub_self, mul_zero, mul_zero]
    dsimp only [eval_of]
    rw [hx_eq, hx'_eq]
    unfold cut2shSectorPrismEval
    dsimp only
    rw [hmk0, hmk1, hmk2]
    by_cases h1 : τ ≤ 0
    · have hτ0 : τ = 0 := le_antisymm h1 hτ.1
      subst hτ0
      simp
    · simp [h1]

  have hMove_edge : ∀ (u u₁ u₂ u'₂ : Fin M_n) (z : Fin M_n → ℝ) (τ : ℝ),
      τ ∈ Set.Icc (0 : ℝ) 1 →
      IsValidSector (u, u₁, u₂) → IsValidSector (u, u₁, u'₂) →
      z u₂ = 0 → z u'₂ = 0 → 0 < z u₁ →
      eval_of (u, u₁, u₂) z τ = eval_of (u, u₁, u'₂) z τ := by
    intro u u₁ u₂ u'₂ z τ hτ hV hV' hz2 hz'2 _hzu1_pos
    have hx_eq : π_σ u₁ u₂ (z, τ) = BraidClosure.mkR3 (2 * z u₁) 0 τ := by
      dsimp only [π_σ]; rw [hz2, sub_zero, mul_zero]
    have hx'_eq : π_σ u₁ u'₂ (z, τ) = BraidClosure.mkR3 (2 * z u₁) 0 τ := by
      dsimp only [π_σ]; rw [hz'2, sub_zero, mul_zero]
    dsimp only [eval_of]
    rw [hx_eq, hx'_eq]
    unfold cut2shSectorPrismEval
    dsimp only
    rw [hmk0, hmk1, hmk2]
    by_cases h1 : τ ≤ 0
    · have hτ0 : τ = 0 := le_antisymm h1 hτ.1
      subst hτ0
      simp
    · rw [if_neg h1, if_neg h1, add_zero]
      by_cases h2 : τ ≤ 2 * z u₁
      · rw [if_pos h2, if_pos h2, zero_div]
        congr 2
        rcases hV with ⟨hu, hu₁, hu₂, hu₁₂, hf⟩
        rcases hV' with ⟨_, _, hu'₂, hu₁'₂, hf'⟩
        dsimp only at hu hu₁ hu₂ hu₁₂ hf hu'₂ hu₁'₂ hf'
        obtain ⟨hrh_len, _, _, _, _, _, hrh_zero⟩ := hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf
        obtain ⟨hrh'_len, _, _, _, _, _, _⟩ := hRim_walk u hu u₁ u'₂ hu₁ hu'₂ hu₁'₂ hf'
        have h0 : 0 < (rimHalfOf {u, u₁} {u, u₁, u₂}).length :=
          Nat.lt_of_lt_of_le (by decide : 0 < 2) hrh_len
        have h0' : 0 < (rimHalfOf {u, u₁} {u, u₁, u'₂}).length :=
          Nat.lt_of_lt_of_le (by decide : 0 < 2) hrh'_len
        let b_ε := cut2shWeightedBary M_n X_opp ε_col
        have hml1 : 2 ≤ ((rimHalfOf {u, u₁} {u, u₁, u₂}).map b_ε).length := by
          rw [List.length_map]; exact hrh_len
        have hml2 : 2 ≤ ((rimHalfOf {u, u₁} {u, u₁, u'₂}).map b_ε).length := by
          rw [List.length_map]; exact hrh'_len
        have hi1 : fc1cInterpChain ((rimHalfOf {u, u₁} {u, u₁, u₂}).map b_ε) 0 =
            b_ε ((rimHalfOf {u, u₁} {u, u₁, u₂})[0]'h0) :=
          (hInterp0 _ hml1).trans (List.getElem_map _)
        have hi2 : fc1cInterpChain ((rimHalfOf {u, u₁} {u, u₁, u'₂}).map b_ε) 0 =
            b_ε ((rimHalfOf {u, u₁} {u, u₁, u'₂})[0]'h0') :=
          (hInterp0 _ hml2).trans (List.getElem_map _)
        exact hi1.trans ((congrArg b_ε (hrh_zero u'₂ hu'₂ hu₁'₂.symm hf' h0 h0')).trans hi2.symm)
      · rw [if_neg h2, if_neg h2, zero_div, hWArc0Eq u u₁ u₂ u'₂ hV hV']

  have hMove_median : ∀ (u u₁ u₂ : Fin M_n) (z : Fin M_n → ℝ) (τ : ℝ),
      τ ∈ Set.Icc (0 : ℝ) 1 →
      IsValidSector (u, u₁, u₂) →
      0 < z u₂ → z u₁ = z u₂ →
      eval_of (u, u₁, u₂) z τ = eval_of (u, u₂, u₁) z τ := by
    intro u u₁ u₂ z τ _hτ hV hzu2_pos hz12
    have hf_eq : ({u, u₁, u₂} : Finset (Fin M_n)) = {u, u₂, u₁} :=
      congrArg (insert u) (Finset.pair_comm u₁ u₂)
    have hV' : IsValidSector (u, u₂, u₁) :=
      ⟨hV.1, hV.2.2.1, hV.2.1, hV.2.2.2.1.symm, hf_eq ▸ hV.2.2.2.2⟩
    have hlast_eq := (hLastTetEq (u, u₁, u₂) (u, u₂, u₁) hV hV' hf_eq).2
    dsimp only at hlast_eq
    have hx_eq : π_σ u₁ u₂ (z, τ) = BraidClosure.mkR3 0 (3 * z u₂) τ := by
      dsimp only [π_σ]; rw [hz12, sub_self, mul_zero]
    have hx'_eq : π_σ u₂ u₁ (z, τ) = BraidClosure.mkR3 0 (3 * z u₂) τ := by
      dsimp only [π_σ]; rw [hz12, sub_self, mul_zero]
    have hα₂ : 0 < 3 * z u₂ := by linarith
    dsimp only [eval_of]
    rw [hx_eq, hx'_eq]
    unfold cut2shSectorPrismEval
    dsimp only
    rw [hmk0, hmk1, hmk2]
    by_cases h1 : τ ≤ 3 * z u₂
    · rw [if_pos h1, if_pos h1, zero_smul, zero_smul, hlast_eq, hf_eq]
    · rw [if_neg h1, if_neg h1, zero_add, if_neg h1, if_neg h1,
        div_self (ne_of_gt hα₂), hWArc1Eq u u₁ u₂ hV]

  have hMove_tie_top : ∀ (u u₁ w : Fin M_n) (z : Fin M_n → ℝ) (τ : ℝ),
      τ ∈ Set.Icc (0 : ℝ) 1 →
      InSector (u, u₁, w) z → InSector (u₁, u, w) z →
      z u = z u₁ →
      eval_of (u, u₁, w) z τ = eval_of (u₁, u, w) z τ := by
    intro u u₁ w z τ hτ hIn _hIn' hzu_eq
    have hz_sum3 := (hSectorProps (u, u₁, w) z hIn).1
    dsimp only at hz_sum3
    have hsum1 : 2 * (z u₁ - z w) + 3 * z w = 1 := by linarith
    have hsub0 : 1 - 2 * (z u₁ - z w) - 3 * z w = 0 := by linarith
    have he_comm : ({u₁, u} : Finset (Fin M_n)) = {u, u₁} := Finset.pair_comm u₁ u
    have hf_comm : ({u₁, u, w} : Finset (Fin M_n)) = {u, u₁, w} := Finset.insert_comm u₁ u {w}
    have hx'_eq : π_σ u w (z, τ) = π_σ u₁ w (z, τ) := by
      dsimp only [π_σ]; rw [hzu_eq]
    dsimp only [eval_of]
    rw [hx'_eq]
    unfold cut2shSectorPrismEval
    dsimp only [π_σ]
    rw [hmk0, hmk1, hmk2, hsub0, hsum1, he_comm, hf_comm]
    by_cases h1 : τ ≤ 3 * z w
    · rw [if_pos h1, if_pos h1, zero_smul, zero_smul]
    · rw [if_neg h1, if_neg h1, if_pos hτ.2, if_pos hτ.2, zero_smul, zero_smul]

  have hMove_centroid : ∀ (σ σ' : Fin M_n × Fin M_n × Fin M_n) (z : Fin M_n → ℝ) (τ : ℝ),
      τ ∈ Set.Icc (0 : ℝ) 1 →
      InSector σ z → InSector σ' z →
      ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n)) = {σ'.1, σ'.2.1, σ'.2.2} →
      z σ.1 = z σ.2.1 → z σ.2.1 = z σ.2.2 →
      eval_of σ z τ = eval_of σ' z τ := by
    rintro ⟨u, u₁, u₂⟩ ⟨u', u'₁, u'₂⟩ z τ hτ hIn hIn' hf_eq hz01 hz12
    dsimp only at hf_eq hz01 hz12
    have hz_sum3 := (hSectorProps (u, u₁, u₂) z hIn).1
    dsimp only at hz_sum3
    have hzu : z u = 1 / 3 := by linarith
    have hzu1 : z u₁ = 1 / 3 := by linarith
    have hzu2 : z u₂ = 1 / 3 := by linarith
    have hmem_val : ∀ v ∈ ({u, u₁, u₂} : Finset (Fin M_n)), z v = 1 / 3 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hzu'1 : z u'₁ = 1 / 3 := hmem_val u'₁ (by rw [hf_eq]; simp)
    have hzu'2 : z u'₂ = 1 / 3 := hmem_val u'₂ (by rw [hf_eq]; simp)
    have hV := ((hInSector_iff (u, u₁, u₂) z).mp hIn).1
    have hV' := ((hInSector_iff (u', u'₁, u'₂) z).mp hIn').1
    have hlast_eq := (hLastTetEq (u, u₁, u₂) (u', u'₁, u'₂) hV hV' hf_eq).2
    dsimp only at hlast_eq
    have hx_eq : π_σ u₁ u₂ (z, τ) = BraidClosure.mkR3 0 1 τ := by
      ext i; fin_cases i
      · change (π_σ u₁ u₂ (z, τ)) 0 = (BraidClosure.mkR3 0 1 τ) 0
        dsimp only [π_σ]; rw [hmk0, hmk0, hzu1, hzu2]; norm_num
      · change (π_σ u₁ u₂ (z, τ)) 1 = (BraidClosure.mkR3 0 1 τ) 1
        dsimp only [π_σ]; rw [hmk1, hmk1, hzu2]; norm_num
      · change (π_σ u₁ u₂ (z, τ)) 2 = (BraidClosure.mkR3 0 1 τ) 2
        dsimp only [π_σ]; rw [hmk2, hmk2]
    have hx'_eq : π_σ u'₁ u'₂ (z, τ) = BraidClosure.mkR3 0 1 τ := by
      ext i; fin_cases i
      · change (π_σ u'₁ u'₂ (z, τ)) 0 = (BraidClosure.mkR3 0 1 τ) 0
        dsimp only [π_σ]; rw [hmk0, hmk0, hzu'1, hzu'2]; norm_num
      · change (π_σ u'₁ u'₂ (z, τ)) 1 = (BraidClosure.mkR3 0 1 τ) 1
        dsimp only [π_σ]; rw [hmk1, hmk1, hzu'2]; norm_num
      · change (π_σ u'₁ u'₂ (z, τ)) 2 = (BraidClosure.mkR3 0 1 τ) 2
        dsimp only [π_σ]; rw [hmk2, hmk2]
    dsimp only [eval_of]
    rw [hx_eq, hx'_eq]
    unfold cut2shSectorPrismEval
    dsimp only
    rw [hmk0, hmk1, hmk2, if_pos hτ.2, if_pos hτ.2, hlast_eq, hf_eq]
    have h0 : (1 : ℝ) - 0 - 1 = 0 := by norm_num
    simp only [h0, zero_smul, zero_add]

  have hPos3_eq : ∀ (ρ ρ' : Fin M_n × Fin M_n × Fin M_n) (z : Fin M_n → ℝ),
      InSector ρ z → InSector ρ' z → 0 < z ρ.2.2 →
      ({ρ.1, ρ.2.1, ρ.2.2} : Finset (Fin M_n)) = {ρ'.1, ρ'.2.1, ρ'.2.2} := by
    rintro ⟨a, a₁, a₂⟩ ⟨b, b₁, b₂⟩ z hInA hInB hza2_pos
    rcases (hInSector_iff (a, a₁, a₂) z).mp hInA with ⟨⟨_, ha₁, ha₂, ha₁₂, _⟩, _, hza21, hza10⟩
    rcases (hInSector_iff (b, b₁, b₂) z).mp hInB with ⟨⟨_, hb₁, hb₂, hb₁₂, _⟩, ⟨_, _, hzb_supp⟩, _, _⟩
    dsimp only at ha₁ ha₂ ha₁₂ hb₁ hb₂ hb₁₂ hza2_pos hza21 hza10 hzb_supp ⊢
    have hcardA : ({a, a₁, a₂} : Finset (Fin M_n)).card = 3 := by
      simp [ha₁.symm, ha₂.symm, ha₁₂]
    have hcardB : ({b, b₁, b₂} : Finset (Fin M_n)).card = 3 := by
      simp [hb₁.symm, hb₂.symm, hb₁₂]
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcardA, hcardB])
    intro v hv
    have hzv_pos : 0 < z v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> linarith
    by_contra hnot
    linarith [hzb_supp v hnot]

  have hSeam_all : ∀ (σ σ' : Fin M_n × Fin M_n × Fin M_n) (z : Fin M_n → ℝ) (τ : ℝ),
      τ ∈ Set.Icc (0 : ℝ) 1 →
      InSector σ z → InSector σ' z →
      eval_of σ z τ = eval_of σ' z τ := by
    rintro ⟨u, u₁, u₂⟩ ⟨u', u'₁, u'₂⟩ z τ hτ hIn hIn'
    obtain ⟨hz_sum3, hz_max, hzu_ge⟩ := hSectorProps (u, u₁, u₂) z hIn
    obtain ⟨hz'_sum3, hz'_max, hzu'_ge⟩ := hSectorProps (u', u'₁, u'₂) z hIn'
    dsimp only at hz_sum3 hz_max hzu_ge hz'_sum3 hz'_max hzu'_ge
    have hzu_eq_u' : z u = z u' := le_antisymm (hz'_max u) (hz_max u')
    rcases (hInSector_iff (u, u₁, u₂) z).mp hIn with
      ⟨hV, ⟨hz_nonneg, _, hz_supp⟩, hz21, hz10⟩
    rcases (hInSector_iff (u', u'₁, u'₂) z).mp hIn' with
      ⟨hV', ⟨hz'_nonneg, _, hz'_supp⟩, hz'21, hz'10⟩
    dsimp only at hz_supp hz21 hz10 hz'_supp hz'21 hz'10
    rcases lt_or_eq_of_le (hz_nonneg u₂) with hzu2_pos | hzu2_zero
    · have hf_eq : ({u, u₁, u₂} : Finset (Fin M_n)) = {u', u'₁, u'₂} :=
        hPos3_eq (u, u₁, u₂) (u', u'₁, u'₂) z hIn hIn' hzu2_pos
      have hu'_mem : u' ∈ ({u, u₁, u₂} : Finset (Fin M_n)) := by rw [hf_eq]; simp
      have hu'1_mem : u'₁ ∈ ({u, u₁, u₂} : Finset (Fin M_n)) := by rw [hf_eq]; simp
      have hu'2_mem : u'₂ ∈ ({u, u₁, u₂} : Finset (Fin M_n)) := by rw [hf_eq]; simp
      rcases hV' with ⟨hu'_act, hu'1_ne, hu'2_ne, hu'12_ne, hf'⟩
      dsimp only at hu'_act hu'1_ne hu'2_ne hu'12_ne hf'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_mem hu'1_mem hu'2_mem
      rcases hu'_mem with hu'_eq | hu'_eq | hu'_eq
      · subst u'
        rcases hu'1_mem with h1 | hu'1_eq | hu'1_eq
        · exact False.elim (hu'1_ne h1)
        · subst u'₁
          rcases hu'2_mem with h2 | h2 | hu'2_eq
          · exact False.elim (hu'2_ne h2)
          · exact False.elim (hu'12_ne h2.symm)
          · subst u'₂; rfl
        · subst u'₁
          rcases hu'2_mem with h2 | hu'2_eq | h2
          · exact False.elim (hu'2_ne h2)
          · subst u'₂
            exact hMove_median u u₁ u₂ z τ hτ hV hzu2_pos (le_antisymm hz'21 hz21)
          · exact False.elim (hu'12_ne h2.symm)
      · subst u'
        rcases hu'2_mem with hu'2_eq | h2 | hu'2_eq
        · subst u'₂
          rcases hu'1_mem with h1 | h1 | hu'1_eq
          · exact False.elim (hu'12_ne h1)
          · exact False.elim (hu'1_ne h1)
          · subst u'₁
            exact hMove_centroid (u, u₁, u₂) (u₁, u₂, u) z τ hτ hIn hIn' hf_eq
              (by dsimp only; exact hzu_eq_u') (by dsimp only; linarith)
        · exact False.elim (hu'2_ne h2)
        · subst u'₂
          rcases hu'1_mem with hu'1_eq | h1 | h1
          · subst u'₁
            exact hMove_tie_top u u₁ u₂ z τ hτ hIn hIn' hzu_eq_u'
          · exact False.elim (hu'1_ne h1)
          · exact False.elim (hu'12_ne h1)
      · subst u'
        exact hMove_centroid (u, u₁, u₂) (u₂, u'₁, u'₂) z τ hτ hIn hIn' hf_eq
          (by dsimp only; linarith) (by dsimp only; linarith)
    · have hzu2 : z u₂ = 0 := hzu2_zero.symm
      have hzu'2 : z u'₂ = 0 := by
        rcases lt_or_eq_of_le (hz'_nonneg u'₂) with hpos' | hzero'
        · exfalso
          have hf_eq' : ({u', u'₁, u'₂} : Finset (Fin M_n)) = {u, u₁, u₂} :=
            hPos3_eq (u', u'₁, u'₂) (u, u₁, u₂) z hIn' hIn hpos'
          have hu2_mem : u₂ ∈ ({u', u'₁, u'₂} : Finset (Fin M_n)) := by rw [hf_eq']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_mem
          rcases hu2_mem with h_eq | h_eq | h_eq <;> [rw [h_eq] at hzu2; rw [h_eq] at hzu2; rw [h_eq] at hzu2] <;> linarith
        · exact hzero'.symm
      rcases lt_or_eq_of_le (hz_nonneg u₁) with hzu1_pos | hzu1_zero
      · have hz_supp2 : ∀ j : Fin M_n, j ∉ ({u, u₁} : Finset (Fin M_n)) → z j = 0 := by
          intro j hj
          by_cases hju2 : j = u₂
          · rw [hju2, hzu2]
          · exact hz_supp j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto)
        have hzu'1_pos : 0 < z u'₁ := by
          rcases lt_or_eq_of_le (hz'_nonneg u'₁) with hpos1 | hzero1
          · exact hpos1
          · exfalso
            have hz'_only : ∀ j : Fin M_n, j ≠ u' → z j = 0 := by
              intro j hju'
              by_cases hj1 : j = u'₁
              · rw [hj1, ← hzero1]
              · by_cases hj2 : j = u'₂
                · rw [hj2, hzu'2]
                · exact hz'_supp j (by simp [hju', hj1, hj2])
            by_cases hu_eq : u = u'
            · have hu1_ne_u' : u₁ ≠ u' := by rw [← hu_eq]; exact hV.2.1
              linarith [hz'_only u₁ hu1_ne_u']
            · linarith [hz'_only u hu_eq]
        have hu'_mem2 : u' ∈ ({u, u₁} : Finset (Fin M_n)) := by
          by_contra hnot
          linarith [hz_supp2 u' hnot]
        have hu'1_mem2 : u'₁ ∈ ({u, u₁} : Finset (Fin M_n)) := by
          by_contra hnot
          linarith [hz_supp2 u'₁ hnot]
        rcases hV' with ⟨hu'_act, hu'1_ne, hu'2_ne, hu'12_ne, hf'⟩
        dsimp only at hu'_act hu'1_ne hu'2_ne hu'12_ne hf'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_mem2 hu'1_mem2
        rcases hu'_mem2 with hu'_eq | hu'_eq
        · subst u'
          rcases hu'1_mem2 with h1 | hu'1_eq
          · exact False.elim (hu'1_ne h1)
          · subst u'₁
            exact hMove_edge u u₁ u₂ u'₂ z τ hτ hV ⟨hu'_act, hu'1_ne, hu'2_ne, hu'12_ne, hf'⟩
              hzu2 hzu'2 hzu1_pos
        · subst u'
          rcases hu'1_mem2 with hu'1_eq | h1
          · subst u'₁
            have hf_mid : ({u, u₁, u'₂} : Finset (Fin M_n)) = {u₁, u, u'₂} :=
              Finset.insert_comm u u₁ {u'₂}
            have hV_mid : IsValidSector (u, u₁, u'₂) :=
              ⟨hV.1, hV.2.1, hu'12_ne.symm, hu'2_ne.symm, hf_mid.symm ▸ hf'⟩
            have hIn_mid : InSector (u, u₁, u'₂) z := by
              rw [hInSector_iff]
              refine ⟨hV_mid, ?_, by dsimp only; rw [hzu'2]; exact hz_nonneg u₁, hz10⟩
              dsimp only
              rw [hf_mid]
              exact ⟨hz'_nonneg, (by
                have h_eq : ∑ i ∈ ({u, u₁} : Finset (Fin M_n)), z i = ∑ i : Fin M_n, z i :=
                  Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_supp2 i hi)
                rw [Finset.sum_pair hV.2.1.symm] at h_eq
                linarith), hz'_supp⟩
            exact (hMove_edge u u₁ u₂ u'₂ z τ hτ hV hV_mid hzu2 hzu'2 hzu1_pos).trans
              (hMove_tie_top u u₁ u'₂ z τ hτ hIn_mid hIn' hzu_eq_u')
          · exact False.elim (hu'1_ne h1)
      · have hzu1 : z u₁ = 0 := hzu1_zero.symm
        have hz_only : ∀ j : Fin M_n, j ≠ u → z j = 0 := by
          intro j hju
          by_cases hj1 : j = u₁
          · rw [hj1, hzu1]
          · by_cases hj2 : j = u₂
            · rw [hj2, hzu2]
            · exact hz_supp j (by simp [hju, hj1, hj2])
        have hu'_eq_u : u' = u := by
          by_contra hne
          linarith [hz_only u' hne]
        subst u'
        have hzu'1 : z u'₁ = 0 := hz_only u'₁ hV'.2.1
        exact hMove_apex u u₁ u₂ u'₁ u'₂ z τ hτ hzu1 hzu2 hzu'1 hzu'2

  have hBcup_eq : ∀ (σ : Fin M_n × Fin M_n × Fin M_n) (z : Fin M_n → ℝ) (τ : ℝ),
      InSector σ z → τ ∈ Set.Icc (0 : ℝ) 1 →
      B_cup (z, τ) = eval_of σ z τ := by
    intro σ z τ hIn hτ
    have hB_def : B_cup (z, τ) =
        cut2shBuildCupMap K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col
          rimHalfOf Ψ_lid_n w_arc_of (z, τ) :=
      congrArg (fun g => cut2shBuildCupMap K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col
        rimHalfOf g w_arc_of (z, τ)) hΨ_eq.symm
    have hex : ∃ σ₀ : Fin M_n × Fin M_n × Fin M_n, InSector σ₀ z := ⟨σ, hIn⟩
    rw [hB_def]
    unfold cut2shBuildCupMap
    exact Eq.trans (dif_pos hex) (hSeam_all (Classical.choose hex) σ z τ hτ (Classical.choose_spec hex) hIn)

  have hEval_all : ∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_split.n,
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp →
      ∀ x ∈ pecsStdTriPrism3 0 1,
        B_cup ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M_split.n → ℝ) +
               x 0 • simpBarycenter M_split.n {u, u₁} +
               x 1 • simpBarycenter M_split.n {u, u₁, u₂}, x 2) =
          cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
            (Ψ_lid_of u) (w_arc_of u u₁ u₂) x := by
    intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf x hx
    change Fin M_n at u₁ u₂
    have hV : IsValidSector (u, u₁, u₂) := ⟨hu, hu₁, hu₂, hu₁₂, hf⟩
    obtain ⟨hIn_z, hπ_x⟩ := hFwd u u₁ u₂ hV x hx
    have hx2_mem : x 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.2.2.2.1, hx.2.2.2.2⟩
    have hEq := hBcup_eq (u, u₁, u₂) (ι_σ u u₁ u₂ (x 0) (x 1)) (x 2) hIn_z hx2_mem
    dsimp only [eval_of] at hEq
    rw [hπ_x] at hEq
    exact hEq.trans (congrArg (fun g =>
      cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
        (g u) (w_arc_of u u₁ u₂) x) hΨ_eq)

  have hZero_all : ∀ z ∈ D_dom, B_cup (z, 0) = z := by
    intro z hz_dom
    change Fin M_n → ℝ at z
    have hz_n : z ∈ D_dom_n := hD_eq.symm ▸ hz_dom
    obtain ⟨⟨u, u₁, u₂⟩, hIn⟩ := (hDdom_iff z).mp hz_n
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨hx_prism, hι_eq⟩ := hRev u u₁ u₂ z hIn 0 h0_mem
    rw [hBcup_eq (u, u₁, u₂) z 0 hIn h0_mem]
    dsimp only [eval_of]
    set x := π_σ u₁ u₂ (z, 0)
    have hx2 : x 2 = 0 := hmk2 _ _ _
    unfold cut2shSectorPrismEval
    dsimp only
    rw [hx2, if_pos hx_prism.2.1, sub_zero, zero_smul, add_zero]
    exact hι_eq

  let SectorSet (σ : Fin M_n × Fin M_n × Fin M_n) : Set (Fin M_n → ℝ) :=
    {z | z ∈ simplexCarrier M_n {σ.1, σ.2.1, σ.2.2} ∧ z σ.2.2 ≤ z σ.2.1 ∧ z σ.2.1 ≤ z σ.1}
  let Dom (σ : Fin M_n × Fin M_n × Fin M_n) : Set ((Fin M_n → ℝ) × ℝ) :=
    SectorSet σ ×ˢ Set.Icc (0 : ℝ) 1

  have hClosed_Dom : ∀ σ : Fin M_n × Fin M_n × Fin M_n, IsClosed (Dom σ) := by
    intro σ
    refine IsClosed.prod ?_ isClosed_Icc
    have hEq_set : SectorSet σ =
        (((⋂ i : Fin M_n, {z : Fin M_n → ℝ | 0 ≤ z i}) ∩
          {z : Fin M_n → ℝ | (∑ i : Fin M_n, z i) = 1} ∩
          (⋂ i : Fin M_n, {z : Fin M_n → ℝ | i ∉ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n)) → z i = 0})) ∩
         {z : Fin M_n → ℝ | z σ.2.2 ≤ z σ.2.1}) ∩
        {z : Fin M_n → ℝ | z σ.2.1 ≤ z σ.1} := by
      ext z
      simp only [SectorSet, simplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [hEq_set]
    refine ((((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun i => ?_)).inter
      (isClosed_le (continuous_apply σ.2.2) (continuous_apply σ.2.1))).inter
      (isClosed_le (continuous_apply σ.2.1) (continuous_apply σ.1))
    by_cases hi : i ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n))
    · have h_univ : {z : Fin M_n → ℝ | i ∉ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n)) → z i = 0} =
          Set.univ := by
        ext z; simp [hi]
      rw [h_univ]
      exact isClosed_univ
    · have h_zero : {z : Fin M_n → ℝ | i ∉ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n)) → z i = 0} =
          {z : Fin M_n → ℝ | z i = 0} := by
        ext z; simp [hi]
      rw [h_zero]
      exact isClosed_eq (continuous_apply i) continuous_const

  have hCont_π : ∀ u₁ u₂ : Fin M_n, Continuous (π_σ u₁ u₂) := by
    intro u₁ u₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp
      exact continuous_const.mul
        (((continuous_apply u₁).comp continuous_fst).sub
          ((continuous_apply u₂).comp continuous_fst))
    · dsimp
      exact continuous_const.mul ((continuous_apply u₂).comp continuous_fst)
    · dsimp
      exact continuous_snd

  have hCont_Dom : ∀ σ : Fin M_n × Fin M_n × Fin M_n,
      IsValidSector σ → ContinuousOn B_cup (Dom σ) := by
    rintro ⟨u, u₁, u₂⟩ hV
    rcases hV with ⟨hu, hu₁, hu₂, hu₁₂, hf⟩
    dsimp only at hu hu₁ hu₂ hu₁₂ hf
    have hV' : IsValidSector (u, u₁, u₂) := ⟨hu, hu₁, hu₂, hu₁₂, hf⟩
    have hCont_F := (hSec_hyp u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf).2.2
    have hMaps : Set.MapsTo (π_σ u₁ u₂) (Dom (u, u₁, u₂)) (pecsStdTriPrism3 0 1) := by
      rintro ⟨z, τ⟩ ⟨⟨hz_simp, hz21, hz10⟩, hτ⟩
      have hIn : InSector (u, u₁, u₂) z := (hInSector_iff (u, u₁, u₂) z).mpr ⟨hV', hz_simp, hz21, hz10⟩
      exact (hRev u u₁ u₂ z hIn τ hτ).1
    refine (hCont_F.comp (hCont_π u₁ u₂).continuousOn hMaps).congr ?_
    rintro ⟨z, τ⟩ ⟨⟨hz_simp, hz21, hz10⟩, hτ⟩
    have hIn : InSector (u, u₁, u₂) z := (hInSector_iff (u, u₁, u₂) z).mpr ⟨hV', hz_simp, hz21, hz10⟩
    exact (hBcup_eq (u, u₁, u₂) z τ hIn hτ).trans (congrArg (fun g =>
      cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
        (g u) (w_arc_of u u₁ u₂) (π_σ u₁ u₂ (z, τ))) hΨ_eq)

  let Sectors : Finset (Fin M_n × Fin M_n × Fin M_n) :=
    Finset.univ.filter (fun σ => IsValidSector σ)

  have hUnion_eq : D_dom_n ×ˢ Set.Icc (0 : ℝ) 1 = ⋃ σ ∈ Sectors, Dom σ := by
    ext ⟨z, τ⟩
    simp only [Set.mem_prod, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Sectors, Dom, SectorSet]
    rw [hDdom_iff z]
    constructor
    · rintro ⟨⟨σ, hIn⟩, hτ⟩
      rcases (hInSector_iff σ z).mp hIn with ⟨hV, hz_simp, hz21, hz10⟩
      exact ⟨σ, hV, ⟨hz_simp, hz21, hz10⟩, hτ⟩
    · rintro ⟨σ, hV, ⟨hz_simp, hz21, hz10⟩, hτ⟩
      exact ⟨⟨σ, (hInSector_iff σ z).mpr ⟨hV, hz_simp, hz21, hz10⟩⟩, hτ⟩

  have hPasting : ∀ S : Finset (Fin M_n × Fin M_n × Fin M_n),
      (∀ σ ∈ S, IsValidSector σ) → ContinuousOn B_cup (⋃ σ ∈ S, Dom σ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact continuousOn_empty B_cup
    | @insert σ₀ s _hnot ih =>
      intro hS
      rw [Finset.set_biUnion_insert]
      exact ContinuousOn.union_of_isClosed
        (hCont_Dom σ₀ (hS σ₀ (Finset.mem_insert_self σ₀ s)))
        (ih (fun σ hσ => hS σ (Finset.mem_insert_of_mem hσ)))
        (hClosed_Dom σ₀)
        (isClosed_biUnion_finset (fun σ _ => hClosed_Dom σ))

  have hCont_Dn : ContinuousOn B_cup (D_dom_n ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [hUnion_eq]
    exact hPasting Sectors (fun σ hσ => (Finset.mem_filter.mp hσ).2)

  have hCont_all : ContinuousOn B_cup (D_dom ×ˢ Set.Icc (0 : ℝ) 1) :=
    hCont_Dn.mono (fun ⟨_z, _τ⟩ ⟨hz, hτ⟩ => ⟨hD_eq.symm ▸ hz, hτ⟩)

  exact ⟨hCont_all, hZero_all, hEval_all⟩


theorem cut2sh_dual_cup_global_inj : ∀ (K_sd : ZHCombMan3) (X₀_sd : Finset (Fin K_sd.n)) (σ_sd : Fin K_sd.n → ℤ)
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
      (C_sd : Finset (Fin K_sd.n)) (ε_star : ℤ) (ε_col : ℝ)
      (rimHalfOf : Finset (Fin (K_sd.n + X₀_sd.card)) →
        Finset (Fin (K_sd.n + X₀_sd.card)) → List (Finset (Fin (K_sd.n + X₀_sd.card))))
      (cycLidOf : Fin (K_sd.n + X₀_sd.card) →
        List (Fin (fc1cSdCard (fc1s1BuildSplitMan K_sd X₀_sd σ_sd))))
      (Φ_of : Fin (K_sd.n + X₀_sd.card) → ℝ × ℝ →
        (Fin (fc1cSdCard (fc1s1BuildSplitMan K_sd X₀_sd σ_sd)) → ℝ))
      (w_arc_of : Fin (K_sd.n + X₀_sd.card) → Fin (K_sd.n + X₀_sd.card) →
        Fin (K_sd.n + X₀_sd.card) → ℝ → ℝ × ℝ)
      (B_cup : ((Fin (K_sd.n + X₀_sd.card) → ℝ) × ℝ) → (Fin (K_sd.n + X₀_sd.card) → ℝ)),
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let emb_opp := if ε_star = 1 then fc1s1EmbNeg K_sd X₀_sd else fc1s1EmbPos K_sd X₀_sd
      let X_opp := X₀_sd.image emb_opp
      let C_opp := C_sd.image emb_opp
      let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
        (fun f => f.image emb_opp)
      let S_C_opp := surf2Carrier M_split.n tris_C_opp
      let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
      let D_dom := {z : Fin M_split.n → ℝ | z ∈ S_C_opp ∧ ∃ u ∈ V_act, ∀ v ∈ C_opp, z v ≤ z u}
      let L_bary := cut2shWeightedBaryMap M_split X_opp ε_col
      ε_col ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      Cut2SHIntOppLidAndRimSpec K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star rimHalfOf cycLidOf →
      (∀ u ∈ V_act,
        let Lid := cut2shLidTris M_split X_opp u
        Set.InjOn (Φ_of u) (closedSquare2 1) ∧
        Set.MapsTo (Φ_of u) (closedSquare2 1) (surf2Carrier (fc1cSdCard M_split) Lid) ∧
        (∀ p ∈ closedSquare2 1,
          Φ_of u p ∈ surf2BdryCarrier (fc1cSdCard M_split) Lid ↔ max (|p.1|) (|p.2|) = 1) ∧
        Set.InjOn L_bary (surf2Carrier (fc1cSdCard M_split) Lid) ∧
        (∀ y ∈ surf2Carrier (fc1cSdCard M_split) Lid,
          y ∉ surf2BdryCarrier (fc1cSdCard M_split) Lid →
          (∀ v ∈ X_opp, v ≠ u → (L_bary y) v < (L_bary y) u) ∧
          (∀ v₁ ∈ X_opp, ∀ v₂ ∈ X_opp, v₁ ≠ u → v₂ ≠ u → v₁ ≠ v₂ →
            2 * (L_bary y) v₁ + (L_bary y) v₂ < 1 - ε_col))) →
      (∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_split.n,
        u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
        ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp →
        let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
        Set.InjOn (w_arc_of u u₁ u₂) (Set.Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          w_arc_of u u₁ u₂ s ∈ closedSquare2 1 ∧
          max (|(w_arc_of u u₁ u₂ s).1|) (|(w_arc_of u u₁ u₂ s).2|) = 1) ∧
        (∀ (hs_mem : ∀ s ∈ rh, s ∈ fc1cSdFinset M_split), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Φ_of u (w_arc_of u u₁ u₂ s) =
            fc1cInterpChain
              (List.ofFn (fun r : Fin rh.length =>
                (Pi.single (fc1cSdEquiv M_split ⟨rh[r.val]'r.isLt, hs_mem _ (List.getElem_mem r.isLt)⟩)
                  (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)))
              s) ∧
        (∀ x ∈ pecsStdTriPrism3 0 1,
          let z_sec := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh
            (fun p => L_bary (Φ_of u p)) (w_arc_of u u₁ u₂) x
          B_cup ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M_split.n → ℝ) +
                 x 0 • simpBarycenter M_split.n {u, u₁} +
                 x 1 • simpBarycenter M_split.n {u, u₁, u₂}, x 2) = z_sec ∧
          (∑ v ∈ X_opp, z_sec v) = 1 - ε_col * x 2 ∧
          (∀ j : Fin M_split.n, z_sec j ≤ z_sec u))) →
      Set.InjOn B_cup (D_dom ×ˢ Set.Icc (0 : ℝ) 1) :=
by
  classical
  intro K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col rimHalfOf cycLidOf Φ_of w_arc_of B_cup
    M_split emb_opp X_opp C_opp tris_C_opp S_C_opp V_act D_dom L_bary
    hε_col hLidRim hLidProp hSecProp

  obtain ⟨hC_sub, _hInj_opp, _hDisj_opp_side, _hNodup_tris, _hNodup_tets,
      hTets_spec, hTris_spec, _hDom_sub, hSector_ex, hLid_disk, _hLid_flags,
      hRim_walk, _hBdry_cov⟩ := id hLidRim

  have hε_pos : 0 < ε_col := hε_col.1
  have hε_le : ε_col ≤ 1 / 8 := hε_col.2

  have hCopp_sub_Xopp : C_opp ⊆ X_opp := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact Finset.mem_image_of_mem _ (hC_sub ha)

  have hVact_in_Copp : ∀ u ∈ V_act, u ∈ C_opp :=
    fun u hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1

  have hVact_in_Xopp : ∀ u ∈ V_act, u ∈ X_opp :=
    fun u hu => hCopp_sub_Xopp (hVact_in_Copp u hu)

  
  
  
  have hS1 : ∀ (N : ℕ) (cyc L₁ L₂ : List (Fin N)),
      3 ≤ cyc.length → cyc.Nodup → 2 ≤ L₁.length → 2 ≤ L₂.length →
      (∀ h0 : 0 < cyc.length, ∃ (k₁ : ℕ) (b₁ : Bool),
        k₁ + (L₁.length - 1) ≤ cyc.length ∧
        ∀ (r : ℕ) (hr : r < L₁.length),
          L₁[r]'hr = cyc[(if b₁ then k₁ + r else k₁ + (L₁.length - 1 - r)) % cyc.length]'(Nat.mod_lt _ h0)) →
      (∀ h0 : 0 < cyc.length, ∃ (k₂ : ℕ) (b₂ : Bool),
        k₂ + (L₂.length - 1) ≤ cyc.length ∧
        ∀ (r' : ℕ) (hr' : r' < L₂.length),
          L₂[r']'hr' = cyc[(if b₂ then k₂ + r' else k₂ + (L₂.length - 1 - r')) % cyc.length]'(Nat.mod_lt _ h0)) →
      (∀ (r : ℕ) (hr : r + 1 < L₁.length) (hL₁ : L₁.length - 1 < L₁.length) (hL₂ : L₂.length - 1 < L₂.length),
        L₁[r]'(Nat.lt_of_succ_lt hr) ≠ L₁[L₁.length - 1]'hL₁ ∧
        L₁[r]'(Nat.lt_of_succ_lt hr) ≠ L₂[L₂.length - 1]'hL₂) →
      (∀ (r' : ℕ) (hr' : r' + 1 < L₂.length) (hL₁ : L₁.length - 1 < L₁.length) (hL₂ : L₂.length - 1 < L₂.length),
        L₂[r']'(Nat.lt_of_succ_lt hr') ≠ L₁[L₁.length - 1]'hL₁ ∧
        L₂[r']'(Nat.lt_of_succ_lt hr') ≠ L₂[L₂.length - 1]'hL₂) →
      ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      fc1cInterpChain (List.ofFn (fun r : Fin L₁.length => (Pi.single (L₁[r.val]'r.isLt) (1 : ℝ) : Fin N → ℝ))) s₁ =
      fc1cInterpChain (List.ofFn (fun r' : Fin L₂.length => (Pi.single (L₂[r'.val]'r'.isLt) (1 : ℝ) : Fin N → ℝ))) s₂ →
      ((s₁ = 1 → s₂ = 1 ∧ ∀ (hL₁ : L₁.length - 1 < L₁.length) (hL₂ : L₂.length - 1 < L₂.length),
          L₁[L₁.length - 1]'hL₁ = L₂[L₂.length - 1]'hL₂) ∧
       (s₁ < 1 → ∃ (r : ℕ) (hr : r + 1 < L₁.length) (r' : ℕ) (hr' : r' + 1 < L₂.length),
          L₁[r]'(Nat.lt_of_succ_lt hr) = L₂[r']'(Nat.lt_of_succ_lt hr')) ∧
       ((∀ (h0₁ : 0 < L₁.length) (h0₂ : 0 < L₂.length), L₁[0]'h0₁ = L₂[0]'h0₂) →
        (∀ (hL₁ : L₁.length - 1 < L₁.length) (hL₂ : L₂.length - 1 < L₂.length),
          L₁[L₁.length - 1]'hL₁ ≠ L₂[L₂.length - 1]'hL₂) →
        s₁ = 0 ∧ s₂ = 0)) := by
    intro N cyc L₁ L₂ hM3 hNodup_cyc hLen₁ hLen₂ hEx₁ hEx₂ hAv₁ hAv₂ s₁ hs₁ s₂ hs₂ hInterpEq
    let M := cyc.length
    have hM_pos : 0 < M := by dsimp [M]; omega
    have hMod : ∀ x : ℕ, x ≤ M → (x < M ∧ x % M = x) ∨ (x = M ∧ x % M = 0) := by
      intro x hx
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
      · exact Or.inr ⟨rfl, Nat.mod_self M⟩
    have hMod_eq : ∀ {x y : ℕ}, x ≤ M → y ≤ M → x % M = y % M →
        (x = y) ∨ (x = M ∧ y = 0) ∨ (x = 0 ∧ y = M) := by
      intro x y hx hy hxy
      rcases hMod x hx with ⟨_, hmx⟩ | ⟨rfl, hmx⟩ <;>
      rcases hMod y hy with ⟨_, hmy⟩ | ⟨rfl, hmy⟩ <;>
      simp only [hmx, hmy] at hxy <;> omega
    have hMod_of : ∀ {x y : ℕ}, x ≤ M → y ≤ M →
        (x = y ∨ (x = M ∧ y = 0) ∨ (x = 0 ∧ y = M)) → x % M = y % M := by
      intro x y hx hy h
      rcases hMod x hx with ⟨_, hmx⟩ | ⟨rfl, hmx⟩ <;>
      rcases hMod y hy with ⟨_, hmy⟩ | ⟨rfl, hmy⟩ <;>
      simp only [hmx, hmy] <;> omega
    obtain ⟨k₁, b₁, hk₁_le, hEq₁⟩ := hEx₁ hM_pos
    obtain ⟨k₂, b₂, hk₂_le, hEq₂⟩ := hEx₂ hM_pos
    let n₁ := L₁.length - 1
    let n₂ := L₂.length - 1
    have hn₁_pos : 1 ≤ n₁ := by dsimp [n₁]; omega
    have hn₂_pos : 1 ≤ n₂ := by dsimp [n₂]; omega
    have hL₁_lt : n₁ < L₁.length := by dsimp [n₁]; omega
    have hL₂_lt : n₂ < L₂.length := by dsimp [n₂]; omega
    have h0₁ : 0 < L₁.length := by omega
    have h0₂ : 0 < L₂.length := by omega

    have hCyc_inj : ∀ {i j : ℕ} (hi : i < M) (hj : j < M),
        cyc[i]'hi = cyc[j]'hj → i = j :=
      fun hi hj h => (List.Nodup.getElem_inj_iff hNodup_cyc).mp h

    have hn₁_lt_M : n₁ < M := by
      by_contra h_ge
      have h0_ne_end : L₁[0]'h0₁ ≠ L₁[n₁]'hL₁_lt := (hAv₁ 0 (by omega) hL₁_lt hL₂_lt).1
      have h0_eq := hEq₁ 0 h0₁
      have hL_eq := hEq₁ n₁ hL₁_lt
      have hidx_eq :
          (if b₁ then k₁ + 0 else k₁ + (n₁ - 0)) % M =
          (if b₁ then k₁ + n₁ else k₁ + (n₁ - n₁)) % M := by
        have hm0 := hMod (if b₁ then k₁ + 0 else k₁ + (n₁ - 0)) (by cases b₁ <;> dsimp [M, n₁] at * <;> omega)
        have hmL := hMod (if b₁ then k₁ + n₁ else k₁ + (n₁ - n₁)) (by cases b₁ <;> dsimp [M, n₁] at * <;> omega)
        cases b₁ <;> dsimp [M, n₁] at * <;> omega
      have hcyc_eq :
          cyc[(if b₁ then k₁ + 0 else k₁ + (n₁ - 0)) % M]'(Nat.mod_lt _ hM_pos) =
          cyc[(if b₁ then k₁ + n₁ else k₁ + (n₁ - n₁)) % M]'(Nat.mod_lt _ hM_pos) := by
        congr 1
      exact h0_ne_end (h0_eq.trans (hcyc_eq.trans hL_eq.symm))

    have hn₂_lt_M : n₂ < M := by
      by_contra h_ge
      have h0_ne_end : L₂[0]'h0₂ ≠ L₂[n₂]'hL₂_lt := (hAv₂ 0 (by omega) hL₁_lt hL₂_lt).2
      have h0_eq := hEq₂ 0 h0₂
      have hL_eq := hEq₂ n₂ hL₂_lt
      have hidx_eq :
          (if b₂ then k₂ + 0 else k₂ + (n₂ - 0)) % M =
          (if b₂ then k₂ + n₂ else k₂ + (n₂ - n₂)) % M := by
        have hm0 := hMod (if b₂ then k₂ + 0 else k₂ + (n₂ - 0)) (by cases b₂ <;> dsimp [M, n₂] at * <;> omega)
        have hmL := hMod (if b₂ then k₂ + n₂ else k₂ + (n₂ - n₂)) (by cases b₂ <;> dsimp [M, n₂] at * <;> omega)
        cases b₂ <;> dsimp [M, n₂] at * <;> omega
      have hcyc_eq :
          cyc[(if b₂ then k₂ + 0 else k₂ + (n₂ - 0)) % M]'(Nat.mod_lt _ hM_pos) =
          cyc[(if b₂ then k₂ + n₂ else k₂ + (n₂ - n₂)) % M]'(Nat.mod_lt _ hM_pos) := by
        congr 1
      exact h0_ne_end (h0_eq.trans (hcyc_eq.trans hL_eq.symm))

    have hInj_L₁ : ∀ {i j : ℕ} (hi : i < L₁.length) (hj : j < L₁.length),
        L₁[i]'hi = L₁[j]'hj → i = j := by
      intro i j hi hj h_eq
      have hcyc_ij := (hEq₁ i hi).symm.trans (h_eq.trans (hEq₁ j hj))
      have hmod_ij := hCyc_inj (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hcyc_ij
      have hmi := hMod (if b₁ then k₁ + i else k₁ + (n₁ - i)) (by cases b₁ <;> dsimp [M, n₁] at * <;> omega)
      have hmj := hMod (if b₁ then k₁ + j else k₁ + (n₁ - j)) (by cases b₁ <;> dsimp [M, n₁] at * <;> omega)
      cases b₁ <;> dsimp [M, n₁] at * <;> omega

    have hInj_L₂ : ∀ {i j : ℕ} (hi : i < L₂.length) (hj : j < L₂.length),
        L₂[i]'hi = L₂[j]'hj → i = j := by
      intro i j hi hj h_eq
      have hcyc_ij := (hEq₂ i hi).symm.trans (h_eq.trans (hEq₂ j hj))
      have hmod_ij := hCyc_inj (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hcyc_ij
      have hmi := hMod (if b₂ then k₂ + i else k₂ + (n₂ - i)) (by cases b₂ <;> dsimp [M, n₂] at * <;> omega)
      have hmj := hMod (if b₂ then k₂ + j else k₂ + (n₂ - j)) (by cases b₂ <;> dsimp [M, n₂] at * <;> omega)
      cases b₂ <;> dsimp [M, n₂] at * <;> omega

    have hInterp_ofFn : ∀ (L : List (Fin N)) (hL : 2 ≤ L.length) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
        ∃ (q : ℕ) (hq : q + 1 < L.length) (α : ℝ),
          0 ≤ α ∧ α ≤ 1 ∧
          ((L.length - 1 : ℕ) : ℝ) * s = (q : ℝ) + α ∧
          (s = 1 → q + 1 = L.length - 1 ∧ α = 1) ∧
          (s < 1 → α < 1) ∧
          fc1cInterpChain (List.ofFn (fun r : Fin L.length =>
            (Pi.single (L[r.val]'r.isLt) (1 : ℝ) : Fin N → ℝ))) s =
            (1 - α) • Pi.single (L[q]'(Nat.lt_of_succ_lt hq)) (1 : ℝ) +
            α • Pi.single (L[q + 1]'hq) (1 : ℝ) := by
      intro L hL s hs
      let E := List.ofFn (fun r : Fin L.length => (Pi.single (L[r.val]'r.isLt) (1 : ℝ) : Fin N → ℝ))
      have hE_len : E.length = L.length := List.length_ofFn
      have hE_not_le : ¬ (E.length ≤ 1) := by omega
      let n : ℕ := L.length - 1
      have hn1 : 1 ≤ n := by dsimp [n]; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_pos
      let t : ℝ := (n : ℝ) * s
      have ht_nonneg : 0 ≤ t := mul_nonneg hn_nonneg hs.1
      have ht_le : t ≤ (n : ℝ) := by
        calc t = (n : ℝ) * s := rfl
          _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hs.2 hn_nonneg
          _ = (n : ℝ) := mul_one _
      have hs_clamp : max 0 (min (n : ℝ) ((n : ℝ) * s)) = t := by
        rw [min_eq_right ht_le, max_eq_right ht_nonneg]
      let q : ℕ := min (n - 1) (Int.floor t).toNat
      have hq_le : q ≤ n - 1 := min_le_left _ _
      have hq1_lt : q + 1 < L.length := by dsimp [n] at hq_le; omega
      let α : ℝ := t - (q : ℝ)
      have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht_nonneg
      have htoNat_z : ((Int.floor t).toNat : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl_nonneg
      have htoNat_r : ((Int.floor t).toNat : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast htoNat_z
      have hq_le_fl : (q : ℝ) ≤ (Int.floor t : ℝ) := by
        have hq_nat : q ≤ (Int.floor t).toNat := min_le_right _ _
        have hq_r : (q : ℝ) ≤ ((Int.floor t).toNat : ℝ) := Nat.cast_le.mpr hq_nat
        linarith
      have hα_nonneg : 0 ≤ α := by
        dsimp [α]
        linarith [Int.floor_le t]
      have h_props : α ≤ 1 ∧ (s = 1 → q + 1 = L.length - 1 ∧ α = 1) ∧ (s < 1 → α < 1) := by
        rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
        · have ht_lt : t < ((n : ℤ) : ℝ) := by
            dsimp [t]
            calc (n : ℝ) * s < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hs_lt hn_pos
              _ = ((n : ℤ) : ℝ) := by norm_num
          have hfl_lt : Int.floor t < (n : ℤ) := Int.floor_lt.mpr ht_lt
          have htoNat_lt : (Int.floor t).toNat < n := by omega
          have hq_eq : q = (Int.floor t).toNat := min_eq_right (by omega)
          have hq_r : (q : ℝ) = (Int.floor t : ℝ) := by rw [hq_eq, htoNat_r]
          have hα_lt : α < 1 := by
            dsimp [α]
            rw [hq_r]
            linarith [Int.lt_floor_add_one t]
          exact ⟨le_of_lt hα_lt, fun h => absurd h (ne_of_lt hs_lt), fun _ => hα_lt⟩
        · have ht_eq : t = ((n : ℤ) : ℝ) := by simp [t]
          have hfl_eq : Int.floor t = (n : ℤ) := by rw [ht_eq, Int.floor_intCast]
          have htoNat_eq : (Int.floor t).toNat = n := by omega
          have hq_eq : q = n - 1 := by
            dsimp [q]; rw [htoNat_eq]; exact min_eq_left (by omega)
          have hq1_eq : q + 1 = L.length - 1 := by dsimp [n] at hq_eq ⊢; omega
          have hq_r : (q : ℝ) = (n : ℝ) - 1 := by
            rw [hq_eq, Nat.cast_sub hn1]; norm_num
          have hα_eq : α = 1 := by
            dsimp [α, t]; rw [hq_r]; ring
          exact ⟨by linarith, fun _ => ⟨hq1_eq, hα_eq⟩, fun h => absurd rfl (ne_of_lt h)⟩
      refine ⟨q, hq1_lt, α, hα_nonneg, h_props.1, by dsimp [α, t, n]; ring, h_props.2.1, h_props.2.2, ?_⟩
      change fc1cInterpChain E s = _
      rw [fc1cInterpChain, dif_neg hE_not_le]
      dsimp only
      have hEn : E.length - 1 = n := by rw [hE_len]
      simp only [hEn, hs_clamp]
      have hEq_k : E[q]'(by omega) = Pi.single (L[q]'(Nat.lt_of_succ_lt hq1_lt)) (1 : ℝ) := by
        simp [E]
      have hEq_k1 : E[q + 1]'(by omega) = Pi.single (L[q + 1]'hq1_lt) (1 : ℝ) := by
        simp [E]
      rw [hEq_k, hEq_k1]

    obtain ⟨q₁, hq₁, α₁, hα₁0, hα₁1, ht₁_eq, hs₁_one, hs₁_lt, hEval₁⟩ :=
      hInterp_ofFn L₁ hLen₁ s₁ hs₁
    obtain ⟨q₂, hq₂, α₂, hα₂0, hα₂1, ht₂_eq, hs₂_one, hs₂_lt, hEval₂⟩ :=
      hInterp_ofFn L₂ hLen₂ s₂ hs₂
    have hCombEq :
        (1 - α₁) • (Pi.single (L₁[q₁]'(Nat.lt_of_succ_lt hq₁)) (1 : ℝ) : Fin N → ℝ) +
          α₁ • Pi.single (L₁[q₁ + 1]'hq₁) (1 : ℝ) =
        (1 - α₂) • (Pi.single (L₂[q₂]'(Nat.lt_of_succ_lt hq₂)) (1 : ℝ) : Fin N → ℝ) +
          α₂ • Pi.single (L₂[q₂ + 1]'hq₂) (1 : ℝ) :=
      hEval₁.symm.trans (hInterpEq.trans hEval₂)

    have hq₁_ne : L₁[q₁]'(Nat.lt_of_succ_lt hq₁) ≠ L₁[q₁ + 1]'hq₁ :=
      fun h => by have := hInj_L₁ (Nat.lt_of_succ_lt hq₁) hq₁ h; omega
    have hq₂_ne : L₂[q₂]'(Nat.lt_of_succ_lt hq₂) ≠ L₂[q₂ + 1]'hq₂ :=
      fun h => by have := hInj_L₂ (Nat.lt_of_succ_lt hq₂) hq₂ h; omega

    refine ⟨?_, ?_, ?_⟩
    · 
      intro hs₁_eq1
      obtain ⟨hq₁_end, hα₁_eq1⟩ := hs₁_one hs₁_eq1
      have hL₁_end : L₁[q₁ + 1]'hq₁ = L₁[n₁]'hL₁_lt := by
        congr 1
      have hq₂_ne_end1 : L₂[q₂]'(Nat.lt_of_succ_lt hq₂) ≠ L₁[n₁]'hL₁_lt :=
        (hAv₂ q₂ hq₂ hL₁_lt hL₂_lt).1
      have hAt_q2 := congrFun hCombEq (L₂[q₂]'(Nat.lt_of_succ_lt hq₂))
      simp only [hα₁_eq1, sub_self, zero_smul, zero_add, one_smul,
        Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hL₁_end, ↓reduceIte] at hAt_q2
      rw [if_neg hq₂_ne_end1, if_neg hq₂_ne] at hAt_q2
      have hα₂_eq1 : α₂ = 1 := by linarith
      have hAt_end1 := congrFun hCombEq (L₁[n₁]'hL₁_lt)
      simp only [hα₁_eq1, hα₂_eq1, sub_self, zero_smul, zero_add, one_smul,
        Pi.add_apply, Pi.zero_apply, Pi.single_apply, hL₁_end, ↓reduceIte] at hAt_end1
      have hEnd_eq_q21 : L₁[n₁]'hL₁_lt = L₂[q₂ + 1]'hq₂ := by
        by_contra hne
        rw [if_neg hne] at hAt_end1
        linarith
      have hq₂1_eq_n2 : q₂ + 1 = n₂ := by
        by_contra hne
        have hlt2 : (q₂ + 1) + 1 < L₂.length := by dsimp [n₂] at hne; omega
        exact (hAv₂ (q₂ + 1) hlt2 hL₁_lt hL₂_lt).1 hEnd_eq_q21.symm
      have hq₂_r : (q₂ : ℝ) + 1 = (n₂ : ℝ) := by exact_mod_cast hq₂1_eq_n2
      have hn₂_r_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs₂_eq1 : s₂ = 1 := by
        have hmul : (n₂ : ℝ) * s₂ = (n₂ : ℝ) * 1 := by
          dsimp [n₂] at hq₂_r ⊢
          linarith [ht₂_eq, hα₂_eq1]
        exact mul_left_cancel₀ (ne_of_gt hn₂_r_pos) hmul
      refine ⟨hs₂_eq1, fun hL₁' hL₂' => ?_⟩
      have h2_eq : L₂[q₂ + 1]'hq₂ = L₂[L₂.length - 1]'hL₂' := by
        congr 1
      exact hEnd_eq_q21.trans h2_eq
    · 
      intro hs₁_lt1
      have hα₁_lt1 : α₁ < 1 := hs₁_lt hs₁_lt1
      have hAt_q1 := congrFun hCombEq (L₁[q₁]'(Nat.lt_of_succ_lt hq₁))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        ↓reduceIte, if_neg hq₁_ne] at hAt_q1
      by_cases h_m0 : L₁[q₁]'(Nat.lt_of_succ_lt hq₁) = L₂[q₂]'(Nat.lt_of_succ_lt hq₂)
      · exact ⟨q₁, hq₁, q₂, hq₂, h_m0⟩
      · by_cases h_m1 : L₁[q₁]'(Nat.lt_of_succ_lt hq₁) = L₂[q₂ + 1]'hq₂
        · have hq₂1_lt : (q₂ + 1) + 1 < L₂.length := by
            by_contra h_not
            have hq₂1_eq : q₂ + 1 = n₂ := by dsimp [n₂]; omega
            have hL₂_eq : L₂[q₂ + 1]'hq₂ = L₂[n₂]'hL₂_lt := by congr 1
            exact (hAv₁ q₁ hq₁ hL₁_lt hL₂_lt).2 (h_m1.trans hL₂_eq)
          exact ⟨q₁, hq₁, q₂ + 1, hq₂1_lt, h_m1⟩
        · rw [if_neg h_m0, if_neg h_m1] at hAt_q1
          linarith
    · 
      intro h0_same hEnd_diff
      have h0_eq_val : L₁[0]'h0₁ = L₂[0]'h0₂ := h0_same h0₁ h0₂
      have hEnd_ne_val : L₁[n₁]'hL₁_lt ≠ L₂[n₂]'hL₂_lt := hEnd_diff hL₁_lt hL₂_lt
      have hmod0 :
          (if b₁ then k₁ + 0 else k₁ + (n₁ - 0)) % M =
          (if b₂ then k₂ + 0 else k₂ + (n₂ - 0)) % M :=
        hCyc_inj (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos)
          ((hEq₁ 0 h0₁).symm.trans (h0_eq_val.trans (hEq₂ 0 h0₂)))
      have hm0_cases := hMod_eq
        (by cases b₁ <;> dsimp [M, n₁] at * <;> omega)
        (by cases b₂ <;> dsimp [M, n₂] at * <;> omega)
        hmod0

      have hb_opp : b₁ ≠ b₂ := by
        intro hb_eq
        subst hb_eq
        let m := min n₁ n₂
        have hm_lt1 : m < L₁.length := by dsimp [m, n₁]; omega
        have hm_lt2 : m < L₂.length := by dsimp [m, n₂]; omega
        have hraw_m :
            (if b₁ then k₁ + m else k₁ + (n₁ - m)) =
            (if b₁ then k₂ + m else k₂ + (n₂ - m)) := by
          cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm0_cases ⊢ <;>
            dsimp only [M, n₁, n₂, m] at * <;> omega
        have hLm_eq : L₁[m]'hm_lt1 = L₂[m]'hm_lt2 := by
          rw [hEq₁ m hm_lt1, hEq₂ m hm_lt2]
          congr 2
        rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
        · have hm_eq : m = n₁ := min_eq_left (le_of_lt hlt)
          have hm2 : m + 1 < L₂.length := by dsimp [m, n₂] at *; omega
          have hL1m : L₁[m]'hm_lt1 = L₁[n₁]'hL₁_lt := by congr 1
          exact (hAv₂ m hm2 hL₁_lt hL₂_lt).1 (hLm_eq.symm.trans hL1m)
        · have hm1 : m = n₁ := min_eq_left (le_of_eq heq)
          have hm2 : m = n₂ := hm1.trans heq
          have hL1m : L₁[m]'hm_lt1 = L₁[n₁]'hL₁_lt := by congr 1
          have hL2m : L₂[m]'hm_lt2 = L₂[n₂]'hL₂_lt := by congr 1
          exact hEnd_ne_val (hL1m.symm.trans (hLm_eq.trans hL2m))
        · have hm_eq : m = n₂ := min_eq_right (le_of_lt hgt)
          have hm1 : m + 1 < L₁.length := by dsimp [m, n₁] at *; omega
          have hL2m : L₂[m]'hm_lt2 = L₂[n₂]'hL₂_lt := by congr 1
          exact (hAv₁ m hm1 hL₁_lt hL₂_lt).2 (hLm_eq.trans hL2m)

      have hSum_lt : n₁ + n₂ < M := by
        by_contra h_ge
        let r_s := M - n₂
        have hrs_lt1 : r_s < L₁.length := by dsimp [r_s, M, n₁] at *; omega
        have hidx_rs :
            (if b₁ then k₁ + r_s else k₁ + (n₁ - r_s)) % M =
            (if b₂ then k₂ + n₂ else k₂ + (n₂ - n₂)) % M := by
          apply hMod_of
            (by cases b₁ <;> dsimp [M, n₁, n₂, r_s] at * <;> omega)
            (by cases b₂ <;> dsimp [M, n₂] at * <;> omega)
          cases b₁ <;> cases b₂
          · exact absurd rfl hb_opp
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm0_cases ⊢
            dsimp only [M, n₁, n₂, r_s] at *; omega
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm0_cases ⊢
            dsimp only [M, n₁, n₂, r_s] at *; omega
          · exact absurd rfl hb_opp
        have hL_rs_eq : L₁[r_s]'hrs_lt1 = L₂[n₂]'hL₂_lt := by
          rw [hEq₁ r_s hrs_lt1, hEq₂ n₂ hL₂_lt]
          congr 1
        rcases lt_or_eq_of_le (show r_s ≤ n₁ by dsimp [r_s, M, n₁] at *; omega) with hrs_lt | hrs_eq
        · have hrs1 : r_s + 1 < L₁.length := by dsimp [n₁] at hrs_lt; omega
          exact (hAv₁ r_s hrs1 hL₁_lt hL₂_lt).2 hL_rs_eq
        · have hL1_rs : L₁[r_s]'hrs_lt1 = L₁[n₁]'hL₁_lt := by congr 1
          exact hEnd_ne_val (hL1_rs.symm.trans hL_rs_eq)

      have hOnly0 : ∀ {r r' : ℕ} (hr : r < L₁.length) (hr' : r' < L₂.length),
          L₁[r]'hr = L₂[r']'hr' → r = 0 ∧ r' = 0 := by
        intro r r' hr hr' h_eq
        have hcyc_rr := (hEq₁ r hr).symm.trans (h_eq.trans (hEq₂ r' hr'))
        have hmod_rr := hCyc_inj (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hcyc_rr
        have hmr_cases := hMod_eq
          (by cases b₁ <;> dsimp [M, n₁] at * <;> omega)
          (by cases b₂ <;> dsimp [M, n₂] at * <;> omega)
          hmod_rr
        cases b₁ <;> cases b₂
        · exact absurd rfl hb_opp
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm0_cases hmr_cases
          dsimp only [M, n₁, n₂] at *; omega
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm0_cases hmr_cases
          dsimp only [M, n₁, n₂] at *; omega
        · exact absurd rfl hb_opp

      have hα₁_zero : α₁ = 0 := by
        have hAt := congrFun hCombEq (L₁[q₁ + 1]'hq₁)
        have hne_20 : L₁[q₁ + 1]'hq₁ ≠ L₂[q₂]'(Nat.lt_of_succ_lt hq₂) :=
          fun h => by have := (hOnly0 hq₁ (Nat.lt_of_succ_lt hq₂) h).1; omega
        have hne_21 : L₁[q₁ + 1]'hq₁ ≠ L₂[q₂ + 1]'hq₂ :=
          fun h => by have := (hOnly0 hq₁ hq₂ h).1; omega
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          if_neg hq₁_ne.symm, ↓reduceIte, if_neg hne_20, if_neg hne_21] at hAt
        linarith
      have hq₁_zero : q₁ = 0 := by
        have hAt := congrFun hCombEq (L₁[q₁]'(Nat.lt_of_succ_lt hq₁))
        simp only [hα₁_zero, sub_zero, one_smul, zero_smul, add_zero,
          Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte] at hAt
        by_cases hm0 : L₁[q₁]'(Nat.lt_of_succ_lt hq₁) = L₂[q₂]'(Nat.lt_of_succ_lt hq₂)
        · exact (hOnly0 (Nat.lt_of_succ_lt hq₁) (Nat.lt_of_succ_lt hq₂) hm0).1
        · by_cases hm1 : L₁[q₁]'(Nat.lt_of_succ_lt hq₁) = L₂[q₂ + 1]'hq₂
          · exact (hOnly0 (Nat.lt_of_succ_lt hq₁) hq₂ hm1).1
          · rw [if_neg hm0, if_neg hm1] at hAt; linarith
      have hα₂_zero : α₂ = 0 := by
        have hAt := congrFun hCombEq (L₂[q₂ + 1]'hq₂)
        have hne_10 : L₂[q₂ + 1]'hq₂ ≠ L₁[q₁]'(Nat.lt_of_succ_lt hq₁) :=
          fun h => by have := (hOnly0 (Nat.lt_of_succ_lt hq₁) hq₂ h.symm).2; omega
        have hne_11 : L₂[q₂ + 1]'hq₂ ≠ L₁[q₁ + 1]'hq₁ :=
          fun h => by have := (hOnly0 hq₁ hq₂ h.symm).2; omega
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          if_neg hq₂_ne.symm, ↓reduceIte, if_neg hne_10, if_neg hne_11] at hAt
        linarith
      have hq₂_zero : q₂ = 0 := by
        have hAt := congrFun hCombEq (L₂[q₂]'(Nat.lt_of_succ_lt hq₂))
        simp only [hα₂_zero, sub_zero, one_smul, zero_smul, add_zero,
          Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte] at hAt
        by_cases hm0 : L₂[q₂]'(Nat.lt_of_succ_lt hq₂) = L₁[q₁]'(Nat.lt_of_succ_lt hq₁)
        · exact (hOnly0 (Nat.lt_of_succ_lt hq₁) (Nat.lt_of_succ_lt hq₂) hm0.symm).2
        · by_cases hm1 : L₂[q₂]'(Nat.lt_of_succ_lt hq₂) = L₁[q₁ + 1]'hq₁
          · exact (hOnly0 hq₁ (Nat.lt_of_succ_lt hq₂) hm1.symm).2
          · rw [if_neg hm0, if_neg hm1] at hAt; linarith
      have hn₁_r_ne : ((L₁.length - 1 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by omega)
      have hn₂_r_ne : ((L₂.length - 1 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by omega)
      have hs₁_z : s₁ = 0 := by
        have hmul : ((L₁.length - 1 : ℕ) : ℝ) * s₁ = 0 := by
          rw [ht₁_eq, hq₁_zero, hα₁_zero]; norm_num
        exact (mul_eq_zero.mp hmul).resolve_left hn₁_r_ne
      have hs₂_z : s₂ = 0 := by
        have hmul : ((L₂.length - 1 : ℕ) : ℝ) * s₂ = 0 := by
          rw [ht₂_eq, hq₂_zero, hα₂_zero]; norm_num
        exact (mul_eq_zero.mp hmul).resolve_left hn₂_r_ne
      exact ⟨hs₁_z, hs₂_z⟩

  
  
  
  have hRim_end_inter : ∀ (u : Fin (K_sd.n + X₀_sd.card)), u ∈ V_act →
      ∀ u₁ u₂ : Fin (K_sd.n + X₀_sd.card),
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ∈ tris_C_opp →
      let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
      (∀ hL : rh.length - 1 < rh.length,
        (rh[rh.length - 1]'hL) ∩ X_opp = {u, u₁, u₂}) ∧
      (∀ hL : rh.length - 1 < rh.length,
        rh.getLastD {u, u₁, u₂} = rh[rh.length - 1]'hL) := by
    intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    obtain ⟨hrh_len, _, _, _, hrh_last, _, _⟩ := hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    have hf'_sub_Xopp : ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ⊆ X_opp :=
      Finset.Subset.trans (hTris_spec _ hf').2.1 hCopp_sub_Xopp
    have hf'_card : ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 3 :=
      (hTris_spec _ hf').1
    refine ⟨fun hL => ?_, fun hL => ?_⟩
    · have hlast_ex : ∃ t₀ ∈ M_split.tets,
          ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ⊆ zhTetFinset t₀ ∧
          (rimHalfOf {u, u₁} {u, u₁, u₂})[(rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1]'hL =
            zhTetFinset t₀ := hrh_last hL
      obtain ⟨t₀, ht₀_mem, hf'_sub_t₀, hrh_eq_t₀⟩ := hlast_ex
      rw [hrh_eq_t₀]
      have h_sub_inter : ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ⊆ zhTetFinset t₀ ∩ X_opp :=
        Finset.subset_inter hf'_sub_t₀ hf'_sub_Xopp
      have h_card_le3 : (zhTetFinset t₀ ∩ X_opp).card ≤ 3 := by
        by_contra h_gt3
        have h_ge4 : (zhTetFinset t₀).card ≤ (zhTetFinset t₀ ∩ X_opp).card := by
          have ht4 : (zhTetFinset t₀).card = 4 := (hTets_spec t₀ ht₀_mem).1
          omega
        have h_eq_t₀ : zhTetFinset t₀ ∩ X_opp = zhTetFinset t₀ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left h_ge4
        have h_t₀_sub : zhTetFinset t₀ ⊆ X_opp := by
          rw [← h_eq_t₀]
          exact Finset.inter_subset_right
        exact (hTets_spec t₀ ht₀_mem).2.1 h_t₀_sub
      exact (Finset.eq_of_subset_of_card_le h_sub_inter (by rw [hf'_card]; exact h_card_le3)).symm
    · have hne : (rimHalfOf {u, u₁} {u, u₁, u₂}) ≠ [] := by
        intro hnil
        have h2 : 2 ≤ (rimHalfOf {u, u₁} {u, u₁, u₂}).length := hrh_len
        rw [hnil] at h2
        simp at h2
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne,
        Option.getD_some, List.getLast_eq_getElem]

  have hLbary_interp : ∀ (rh : List (Finset (Fin M_split.n)))
      (hs_mem : ∀ s ∈ rh, s ∈ fc1cSdFinset M_split) (u_p : ℝ),
      2 ≤ rh.length →
      fc1cInterpChain (rh.map (cut2shWeightedBary M_split.n X_opp ε_col)) u_p =
        L_bary (fc1cInterpChain
          (List.ofFn (fun r : Fin rh.length =>
            (Pi.single (fc1cSdEquiv M_split ⟨rh[r.val]'r.isLt, hs_mem _ (List.getElem_mem r.isLt)⟩)
              (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)))
          u_p) := by
    intro rh hs_mem u_p hrh2
    let rimBarys := rh.map (cut2shWeightedBary M_split.n X_opp ε_col)
    let E_rh := List.ofFn (fun r : Fin rh.length =>
      (Pi.single (fc1cSdEquiv M_split ⟨rh[r.val]'r.isLt, hs_mem _ (List.getElem_mem r.isLt)⟩)
        (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ))
    have hL1 : rimBarys.length = rh.length := List.length_map _
    have hL2 : E_rh.length = rh.length := List.length_ofFn
    have hn1 : ¬ (rimBarys.length ≤ 1) := by omega
    have hn2 : ¬ (E_rh.length ≤ 1) := by omega
    have hVert : ∀ (r : ℕ) (hr : r < rh.length),
        L_bary (E_rh[r]'(by omega)) = rimBarys[r]'(by omega) := by
      intro r hr
      let j₀ := fc1cSdEquiv M_split ⟨rh[r]'hr, hs_mem _ (List.getElem_mem hr)⟩
      have hEr : E_rh[r]'(by omega) = Pi.single j₀ (1 : ℝ) := by
        simp [E_rh, j₀]
      have hBr : rimBarys[r]'(by omega) = cut2shWeightedBary M_split.n X_opp ε_col (rh[r]'hr) := by
        simp [rimBarys]
      rw [hEr, hBr]
      dsimp only [L_bary, cut2shWeightedBaryMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j₀]
      · have hp1 : (Pi.single j₀ (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ) j₀ = 1 := by simp
        have hsymm : ((fc1cSdEquiv M_split).symm j₀).val = rh[r]'hr := by
          simp only [j₀, Equiv.symm_apply_apply]
        exact (congrArg (· • cut2shWeightedBary M_split.n X_opp ε_col ((fc1cSdEquiv M_split).symm j₀).val) hp1).trans
          ((one_smul ℝ _).trans (congrArg (cut2shWeightedBary M_split.n X_opp ε_col) hsymm))
      · intro j _ hj
        have hp0 : (Pi.single j₀ (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ) j = 0 := by simp [hj]
        exact (congrArg (· • cut2shWeightedBary M_split.n X_opp ε_col ((fc1cSdEquiv M_split).symm j).val) hp0).trans
          (zero_smul ℝ _)
      · intro hj₀
        exact absurd (Finset.mem_univ j₀) hj₀
    change fc1cInterpChain rimBarys u_p = L_bary (fc1cInterpChain E_rh u_p)
    rw [fc1cInterpChain, dif_neg hn1, fc1cInterpChain, dif_neg hn2]
    dsimp only
    simp only [hL1, hL2, map_add, map_smul]
    let n := rh.length - 1
    let s := max 0 (min (n : ℝ) ((n : ℝ) * u_p))
    let k := min (n - 1) (Int.floor s).toNat
    have hk0 : k < rh.length := by dsimp [k, n]; omega
    have hk1 : k + 1 < rh.length := by dsimp [k, n]; omega
    rw [hVert k hk0, hVert (k + 1) hk1]

  have hWB_xopp : ∀ (s : Finset (Fin (K_sd.n + X₀_sd.card))),
      (s ∩ X_opp).Nonempty → (s \ X_opp).Nonempty →
      ∀ v ∈ X_opp,
        cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col s v =
          (1 - ε_col) * simpBarycenter (K_sd.n + X₀_sd.card) (s ∩ X_opp) v := by
    intro s h_in h_out v hv
    have h_in_ne : s ∩ X_opp ≠ ∅ := h_in.ne_empty
    have h_out_ne : s \ X_opp ≠ ∅ := h_out.ne_empty
    have hv_not_out : v ∉ s \ X_opp := fun hm => (Finset.mem_sdiff.mp hm).2 hv
    dsimp only [cut2shWeightedBary]
    rw [if_neg h_out_ne, if_neg h_in_ne]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, if_neg hv_not_out,
      mul_zero, add_zero]

  have hOuterAnatomy : ∀ (u : Fin (K_sd.n + X₀_sd.card)), u ∈ V_act →
      ∀ u₁ u₂ : Fin (K_sd.n + X₀_sd.card),
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ∈ tris_C_opp →
      ∀ x ∈ pecsStdTriPrism3 0 1,
        0 < x 2 → x 2 ≤ x 0 + x 1 →
        let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
        let z := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh
          (fun p => L_bary (Φ_of u p)) (w_arc_of u u₁ u₂) x
        let z_top := (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          x 0 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} +
          x 1 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁, u₂}
        (z u - z u₁ = 1 - x 0 - x 1) ∧
        (2 * z u₁ + z u₂ = x 0 + x 1 - ε_col * x 2) ∧
        ((1 - ε_col) * x 2 ≤ 2 * z u₁ + z u₂) ∧
        (∀ v ∈ X_opp, v ≠ u → v ≠ u₁ → v ≠ u₂ → z v = 0) ∧
        (x 2 ≤ x 1 →
          z u₁ - z u₂ = x 0 / 2 ∧
          z u₂ = (x 1 - ε_col * x 2) / 3 ∧
          (1 - ε_col) * x 2 / 3 ≤ z u₂) ∧
        (x 1 < x 2 →
          (1 - ε_col) * x 2 / 3 ≤ z u₁ ∧
          0 ≤ z u₂ ∧
          z u₂ < (1 - ε_col) * x 2 / 3) ∧
        (∀ u' ∈ X_opp, z u' = z u → z_top u' = z_top u) := by
    intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx hτ_pos hτ_le_sum
    rcases hx with ⟨hx0, hx1, hx01, _, hx2_le1⟩
    obtain ⟨hrh_len, _, hrh_s, hrh_int, _, _, _⟩ := hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    obtain ⟨hrh_end_int, hrh_lastD⟩ := hRim_end_inter u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    have hf'_sub_Xopp : ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ⊆ X_opp :=
      Finset.Subset.trans (hTris_spec _ hf').2.1 hCopp_sub_Xopp
    have hu_X : u ∈ X_opp := hf'_sub_Xopp (by simp)
    have hu1_X : u₁ ∈ X_opp := hf'_sub_Xopp (by simp)
    have hu2_X : u₂ ∈ X_opp := hf'_sub_Xopp (by simp)
    have hcard2 : ({u, u₁} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 2 := Finset.card_pair hu₁.symm
    have hcard3 : ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 3 := (hTris_spec _ hf').1
    let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
    have hrh_ge2 : 2 ≤ rh.length := hrh_len
    have hL_rh : rh.length - 1 < rh.length := by omega

    
    have hV_law : ∀ (r : ℕ) (hr : r < rh.length),
        let V := cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[r]'hr)
        V u = (1 - ε_col - V u₂) / 2 ∧
        V u₁ = (1 - ε_col - V u₂) / 2 ∧
        0 ≤ V u₂ ∧
        V u₂ ≤ (1 - ε_col) / 3 ∧
        (r + 1 < rh.length → V u₂ = 0) ∧
        (r = rh.length - 1 → V u₂ = (1 - ε_col) / 3) ∧
        (∀ v ∈ X_opp, v ≠ u → v ≠ u₁ → v ≠ u₂ → V v = 0) := by
      intro r hr
      have hs_props := hrh_s (rh[r]'hr) (List.getElem_mem hr)
      have hs_in_ne : ((rh[r]'hr) ∩ X_opp).Nonempty :=
        ⟨u, Finset.mem_inter.mpr ⟨hs_props.2.1 (Finset.mem_insert_self u {u₁}), hu_X⟩⟩
      have hWB := hWB_xopp (rh[r]'hr) hs_in_ne hs_props.2.2
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hr) with hr_lt | hr_eq
      · have hr1 : r + 1 < rh.length := by omega
        have hint : (rh[r]'hr) ∩ X_opp = ({u, u₁} : Finset (Fin (K_sd.n + X₀_sd.card))) := hrh_int r hr1
        have hVu : cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[r]'hr) u = (1 - ε_col) / 2 := by
          rw [hWB u hu_X, hint]; simp [simpBarycenter, hcard2]; ring
        have hVu1 : cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[r]'hr) u₁ = (1 - ε_col) / 2 := by
          rw [hWB u₁ hu1_X, hint]; simp [simpBarycenter, hcard2]; ring
        have hVu2 : cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[r]'hr) u₂ = 0 := by
          rw [hWB u₂ hu2_X, hint]; simp [simpBarycenter, hu₂, hu₁₂.symm]
        refine ⟨by linarith, by linarith, by linarith, by linarith, fun _ => hVu2,
          fun h => absurd h (by omega), fun v hv hvu hvu1 _ => ?_⟩
        show cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[r]'hr) v = 0
        rw [hWB v hv, hint]; simp [simpBarycenter, hvu, hvu1]
      · subst hr_eq
        have hint : (rh[rh.length - 1]'hr) ∩ X_opp = ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) :=
          hrh_end_int hr
        have hVu : cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[rh.length - 1]'hr) u =
            (1 - ε_col) / 3 := by
          rw [hWB u hu_X, hint]; simp [simpBarycenter, hcard3]; ring
        have hVu1 : cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[rh.length - 1]'hr) u₁ =
            (1 - ε_col) / 3 := by
          rw [hWB u₁ hu1_X, hint]; simp [simpBarycenter, hcard3]; ring
        have hVu2 : cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[rh.length - 1]'hr) u₂ =
            (1 - ε_col) / 3 := by
          rw [hWB u₂ hu2_X, hint]; simp [simpBarycenter, hcard3]; ring
        refine ⟨by linarith, by linarith, by linarith, by linarith,
          fun h => absurd h (by omega), fun _ => hVu2, fun v hv hvu hvu1 hvu2 => ?_⟩
        show cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[rh.length - 1]'hr) v = 0
        rw [hWB v hv, hint]; simp [simpBarycenter, hvu, hvu1, hvu2]

    let z := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh
      (fun p => L_bary (Φ_of u p)) (w_arc_of u u₁ u₂) x
    let z_top := (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
      x 0 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} +
      x 1 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁, u₂}

    have hz_top_u : z_top u = (1 - x 0 - x 1) + x 0 / 2 + x 1 / 3 := by
      simp [z_top, simpBarycenter, hcard2, hcard3]; ring
    have hz_top_u1 : z_top u₁ = x 0 / 2 + x 1 / 3 := by
      simp [z_top, simpBarycenter, hcard2, hcard3, hu₁]; ring
    have hz_top_u2 : z_top u₂ = x 1 / 3 := by
      simp [z_top, simpBarycenter, hcard3, hu₂, hu₁₂.symm]; ring

    by_cases hB1 : x 2 ≤ x 1
    · 
      have hlast_eq : rh.getLastD {u, u₁, u₂} = rh[rh.length - 1]'hL_rh := hrh_lastD hL_rh
      have hz_eq : z =
          (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          x 0 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} +
          (x 1 - x 2) • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁, u₂} +
          x 2 • cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[rh.length - 1]'hL_rh) := by
        dsimp only [z, cut2shSectorPrismEval]
        rw [if_pos hB1, hlast_eq]
      obtain ⟨hV_u, hV_u1, _, _, _, hV_u2_eq, hV_other⟩ := hV_law (rh.length - 1) hL_rh
      have hVu2_val := hV_u2_eq rfl
      have hzu : z u = (1 - x 0 - x 1) + x 0 / 2 + (x 1 - x 2) / 3 + x 2 * ((1 - ε_col) / 3) := by
        rw [hz_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          simpBarycenter, hcard2, hcard3]
        rw [hV_u, hVu2_val]
        simp; ring
      have hzu1 : z u₁ = x 0 / 2 + (x 1 - x 2) / 3 + x 2 * ((1 - ε_col) / 3) := by
        rw [hz_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hu₁,
          simpBarycenter, hcard2, hcard3]
        rw [hV_u1, hVu2_val]
        simp; ring
      have hzu2 : z u₂ = (x 1 - ε_col * x 2) / 3 := by
        rw [hz_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hu₂,
          simpBarycenter, hcard2, hcard3]
        rw [hVu2_val]
        simp [hu₂, hu₁₂.symm]; ring
      have hz_other : ∀ v ∈ X_opp, v ≠ u → v ≠ u₁ → v ≠ u₂ → z v = 0 := by
        intro v hv hvu hvu1 hvu2
        rw [hz_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hvu,
          simpBarycenter, hvu, hvu1, hvu2, Finset.mem_insert, Finset.mem_singleton, or_self,
          ↓reduceIte, mul_zero, add_zero]
        rw [hV_other v hv hvu hvu1 hvu2, mul_zero, add_zero]
      have hzu2_lb : (1 - ε_col) * x 2 / 3 ≤ z u₂ := by
        rw [hzu2]; linarith
      have hzu2_pos : 0 < z u₂ := by
        have h1 : 0 < (1 - ε_col) * x 2 / 3 := by nlinarith
        linarith
      refine ⟨by linarith, by linarith, by linarith, hz_other,
        fun _ => ⟨by linarith, hzu2, hzu2_lb⟩,
        fun hlt => absurd hlt (not_lt.mpr hB1), ?_⟩
      intro u' hu'_X h_tie
      have h_tie' : z u' = z u := h_tie
      show z_top u' = z_top u
      by_cases hu'_u : u' = u
      · exact congrArg z_top hu'_u
      · by_cases hu'_u1 : u' = u₁
        · have h1 : z_top u' = z_top u₁ := congrArg z_top hu'_u1
          have h2 : z u' = z u₁ := congrArg z hu'_u1
          linarith [h1, h2, h_tie', hz_top_u1, hz_top_u, hzu, hzu1]
        · by_cases hu'_u2 : u' = u₂
          · have h1 : z_top u' = z_top u₂ := congrArg z_top hu'_u2
            have h2 : z u' = z u₂ := congrArg z hu'_u2
            linarith [h1, h2, h_tie', hz_top_u2, hz_top_u, hzu, hzu1, hzu2]
          · have hz_zero := hz_other u' hu'_X hu'_u hu'_u1 hu'_u2
            linarith [hz_zero, h_tie', hzu, hzu1, hzu2, hzu2_pos]
    · 
      have hB2_lt : x 1 < x 2 := lt_of_not_ge hB1
      let rimBarys := rh.map (cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col)
      have hz_eq : z =
          (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} +
          x 2 • fc1cInterpChain rimBarys (x 1 / x 2) := by
        dsimp only [z, cut2shSectorPrismEval]
        rw [if_neg hB1, if_pos hτ_le_sum]
      
      have hup_0 : 0 ≤ x 1 / x 2 := div_nonneg hx1 (le_of_lt hτ_pos)
      have hup_lt1 : x 1 / x 2 < 1 := (div_lt_one hτ_pos).mpr hB2_lt
      have hLen_rb : rimBarys.length = rh.length := List.length_map _
      have hn_rb : ¬ (rimBarys.length ≤ 1) := by omega
      let n := rh.length - 1
      have hn1_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by dsimp only [n]; omega)
      let t := (n : ℝ) * (x 1 / x 2)
      have ht0 : 0 ≤ t := mul_nonneg (le_of_lt hn1_pos) hup_0
      have ht_lt : t < ((n : ℤ) : ℝ) := by
        dsimp [t]
        calc (n : ℝ) * (x 1 / x 2) < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hup_lt1 hn1_pos
          _ = ((n : ℤ) : ℝ) := by norm_num
      have hs_clamp : max 0 (min (n : ℝ) ((n : ℝ) * (x 1 / x 2))) = t := by
        rw [min_eq_right (by norm_num at ht_lt; exact le_of_lt ht_lt), max_eq_right ht0]
      have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
      have hfl_lt : Int.floor t < (n : ℤ) := Int.floor_lt.mpr ht_lt
      have htoNat_lt : (Int.floor t).toNat < n := by
        have hz_eq := Int.toNat_of_nonneg hfl0
        omega
      let k := min (n - 1) (Int.floor t).toNat
      have hk_eq : k = (Int.floor t).toNat := min_eq_right (by omega)
      have hk1_lt : k + 1 < rh.length := by dsimp [k, n]; omega
      have hk0_lt : k < rh.length := Nat.lt_of_succ_lt hk1_lt
      let α := t - (k : ℝ)
      have hk_r : (k : ℝ) = (Int.floor t : ℝ) := by
        rw [hk_eq]
        have hz_eq := Int.toNat_of_nonneg hfl0
        exact_mod_cast hz_eq
      have hα0 : 0 ≤ α := by dsimp [α]; rw [hk_r]; linarith [Int.floor_le t]
      have hα_lt1 : α < 1 := by dsimp [α]; rw [hk_r]; linarith [Int.lt_floor_add_one t]
      have hW_eq : fc1cInterpChain rimBarys (x 1 / x 2) =
          (1 - α) • cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[k]'hk0_lt) +
          α • cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[k + 1]'hk1_lt) := by
        rw [fc1cInterpChain, dif_neg hn_rb]
        dsimp only
        have hEn : rimBarys.length - 1 = n := by rw [hLen_rb]
        simp only [hEn, hs_clamp]
        have hrb0 : rimBarys[k]'(by omega) =
            cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[k]'hk0_lt) := by simp [rimBarys]
        have hrb1 : rimBarys[k + 1]'(by omega) =
            cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[k + 1]'hk1_lt) := by simp [rimBarys]
        rw [hrb0, hrb1]

      obtain ⟨hVk_u, hVk_u1, _, _, hVk_u2_z, _, hVk_other⟩ := hV_law k hk0_lt
      obtain ⟨hVk1_u, hVk1_u1, hVk1_u2_0, hVk1_u2_le, _, _, hVk1_other⟩ := hV_law (k + 1) hk1_lt
      have hVk_u2 : cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[k]'hk0_lt) u₂ = 0 :=
        hVk_u2_z hk1_lt

      let W := fc1cInterpChain rimBarys (x 1 / x 2)
      let γ₂ := W u₂
      have hγ₂_eq : γ₂ = α * cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[k + 1]'hk1_lt) u₂ := by
        dsimp only [γ₂, W]
        rw [hW_eq]
        simp [hVk_u2]
      have hγ₂_0 : 0 ≤ γ₂ := by
        rw [hγ₂_eq]
        exact mul_nonneg hα0 hVk1_u2_0
      have hγ₂_lt : γ₂ < (1 - ε_col) / 3 := by
        rw [hγ₂_eq]
        calc α * cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col (rh[k + 1]'hk1_lt) u₂
            ≤ α * ((1 - ε_col) / 3) := mul_le_mul_of_nonneg_left hVk1_u2_le hα0
          _ < 1 * ((1 - ε_col) / 3) := mul_lt_mul_of_pos_right hα_lt1 (by linarith)
          _ = (1 - ε_col) / 3 := one_mul _
      have hWu : W u = (1 - ε_col - γ₂) / 2 := by
        dsimp only [γ₂, W]
        rw [hW_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVk_u, hVk1_u]
        ring
      have hWu1 : W u₁ = (1 - ε_col - γ₂) / 2 := by
        dsimp only [γ₂, W]
        rw [hW_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVk_u1, hVk1_u1]
        ring
      have hW_other : ∀ v ∈ X_opp, v ≠ u → v ≠ u₁ → v ≠ u₂ → W v = 0 := by
        intro v hv hvu hvu1 hvu2
        dsimp only [W]
        rw [hW_eq]
        simp [hVk_other v hv hvu hvu1 hvu2, hVk1_other v hv hvu hvu1 hvu2]

      have hzu : z u = (1 - x 0 - x 1) + (x 0 + x 1 - x 2) / 2 + x 2 * ((1 - ε_col - γ₂) / 2) := by
        rw [hz_eq]
        change ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} + x 2 • W) u = _
        simp [simpBarycenter, hcard2, hWu]
        ring
      have hzu1 : z u₁ = (x 0 + x 1 - x 2) / 2 + x 2 * ((1 - ε_col - γ₂) / 2) := by
        rw [hz_eq]
        change ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} + x 2 • W) u₁ = _
        simp [simpBarycenter, hcard2, hu₁, hWu1]
        ring
      have hzu2 : z u₂ = x 2 * γ₂ := by
        rw [hz_eq]
        change ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} + x 2 • W) u₂ = _
        simp [simpBarycenter, hu₂, hu₁₂.symm, γ₂]
      have hz_other : ∀ v ∈ X_opp, v ≠ u → v ≠ u₁ → v ≠ u₂ → z v = 0 := by
        intro v hv hvu hvu1 hvu2
        rw [hz_eq]
        change ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} + x 2 • W) v = _
        simp [simpBarycenter, hvu, hvu1, hW_other v hv hvu hvu1 hvu2]
      have hzu1_lb : (1 - ε_col) * x 2 / 3 ≤ z u₁ := by
        rw [hzu1]
        nlinarith
      have hzu2_0 : 0 ≤ z u₂ := by
        rw [hzu2]
        exact mul_nonneg (le_of_lt hτ_pos) hγ₂_0
      have hzu2_ub : z u₂ < (1 - ε_col) * x 2 / 3 := by
        rw [hzu2]
        nlinarith
      refine ⟨by linarith, by linarith, by linarith, hz_other,
        fun hle => absurd hle hB1,
        fun _ => ⟨hzu1_lb, hzu2_0, hzu2_ub⟩, ?_⟩
      intro u' hu'_X h_tie
      have h_tie' : z u' = z u := h_tie
      show z_top u' = z_top u
      by_cases hu'_u : u' = u
      · exact congrArg z_top hu'_u
      · by_cases hu'_u1 : u' = u₁
        · have h1 : z_top u' = z_top u₁ := congrArg z_top hu'_u1
          have h2 : z u' = z u₁ := congrArg z hu'_u1
          linarith [h1, h2, h_tie', hz_top_u1, hz_top_u, hzu, hzu1]
        · by_cases hu'_u2 : u' = u₂
          · have h2 : z u' = z u₂ := congrArg z hu'_u2
            linarith [h2, h_tie', hzu, hzu1, hzu1_lb, hzu2_ub]
          · have hz_zero := hz_other u' hu'_X hu'_u hu'_u1 hu'_u2
            have hpos_lb : 0 < (1 - ε_col) * x 2 / 3 := by nlinarith
            linarith [hz_zero, h_tie', hzu, hzu1, hzu1_lb, hpos_lb]

  
  
  
  have hMulMax : ∀ {c a b : ℝ}, 0 ≤ c → max (c * a) (c * b) = c * max a b := by
    intro c a b hc
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_left hab hc)]
    · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_left hba hc)]

  have hInnerCone : ∀ (u : Fin (K_sd.n + X₀_sd.card)), u ∈ V_act →
      ∀ u₁ u₂ : Fin (K_sd.n + X₀_sd.card),
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ∈ tris_C_opp →
      ∀ x ∈ pecsStdTriPrism3 0 1,
        x 0 + x 1 < x 2 →
        let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
        let z := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh
          (fun p => L_bary (Φ_of u p)) (w_arc_of u u₁ u₂) x
        let g := x 0 + x 1
        let w : ℝ × ℝ := if g ≤ 0 then (0, 0) else g • w_arc_of u u₁ u₂ (x 1 / g)
        let p : ℝ × ℝ := (1 / x 2) • w
        0 < x 2 ∧
        max (|w.1|) (|w.2|) = g ∧
        p ∈ closedSquare2 1 ∧
        z = (1 - x 2) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          x 2 • (fun i : Fin (K_sd.n + X₀_sd.card) => L_bary (Φ_of u p) i) ∧
        (∀ v ∈ X_opp, v ≠ u → z v < z u) ∧
        (∀ v₁ ∈ X_opp, ∀ v₂ ∈ X_opp, v₁ ≠ u → v₂ ≠ u → v₁ ≠ v₂ →
          2 * z v₁ + z v₂ < (1 - ε_col) * x 2) := by
    intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx h_lt
    rcases hx with ⟨hx0, hx1, _, _, hx2_le1⟩
    let g := x 0 + x 1
    have hg0 : 0 ≤ g := by dsimp [g]; linarith
    have hτ_pos : 0 < x 2 := lt_of_le_of_lt hg0 h_lt
    have hnot_b1 : ¬ (x 2 ≤ x 1) := by linarith
    have hnot_b2 : ¬ (x 2 ≤ x 0 + x 1) := not_le.mpr h_lt
    let w : ℝ × ℝ := if g ≤ 0 then (0, 0) else g • w_arc_of u u₁ u₂ (x 1 / g)
    let p : ℝ × ℝ := (1 / x 2) • w
    obtain ⟨_, hw_sq, _, _⟩ := hSecProp u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    obtain ⟨_, hMaps_Φ, hBdry_Φ, _, hSep_L⟩ := hLidProp u hu

    have hw_norm : max (|w.1|) (|w.2|) = g := by
      dsimp only [w]
      split_ifs with hg_le0
      · have hg_eq : g = 0 := le_antisymm hg_le0 hg0
        simp [hg_eq]
      · have hg_pos : 0 < g := lt_of_not_ge hg_le0
        have hs_mem : x 1 / g ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hx1 (le_of_lt hg_pos),
           (div_le_one hg_pos).mpr (by dsimp [g]; linarith)⟩
        have hwa_norm : max (|(w_arc_of u u₁ u₂ (x 1 / g)).1|)
            (|(w_arc_of u u₁ u₂ (x 1 / g)).2|) = 1 :=
          (hw_sq (x 1 / g) hs_mem).2
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hg_pos]
        rw [hMulMax (le_of_lt hg_pos), hwa_norm, mul_one]

    have hinv_pos : 0 < 1 / x 2 := div_pos one_pos hτ_pos
    have hp_norm : max (|p.1|) (|p.2|) = g / x 2 := by
      dsimp only [p]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hinv_pos]
      rw [hMulMax (le_of_lt hinv_pos), hw_norm, one_div_mul_eq_div]
    have hp_lt1 : max (|p.1|) (|p.2|) < 1 := by
      rw [hp_norm]
      exact (div_lt_one hτ_pos).mpr h_lt
    have hp_sq : p ∈ closedSquare2 1 :=
      ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hp_lt1),
       le_of_lt (lt_of_le_of_lt (le_max_right _ _) hp_lt1)⟩
    have hy_carr : Φ_of u p ∈ surf2Carrier (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) :=
      hMaps_Φ hp_sq
    have hy_not_bdry :
        Φ_of u p ∉ surf2BdryCarrier (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) := by
      rw [hBdry_Φ p hp_sq]
      exact ne_of_lt hp_lt1
    obtain ⟨hDom_y, hSep_y⟩ := hSep_L (Φ_of u p) hy_carr hy_not_bdry

    let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
    let z := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh
      (fun p => L_bary (Φ_of u p)) (w_arc_of u u₁ u₂) x
    have hz_eq : z = (1 - x 2) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
        x 2 • (fun i : Fin (K_sd.n + X₀_sd.card) => L_bary (Φ_of u p) i) := by
      dsimp only [z, cut2shSectorPrismEval]
      rw [if_neg hnot_b1, if_neg hnot_b2]
      exact rfl
    have hz_other_in : ∀ (v : Fin (K_sd.n + X₀_sd.card)), v ≠ u →
        z v = x 2 * (L_bary (Φ_of u p)) v := by
      intro v hvu
      have h_app : z v = (1 - x 2) * (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) v +
          x 2 * (L_bary (Φ_of u p)) v := congrFun hz_eq v
      have h0 : (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) v = 0 := by simp [hvu]
      exact h_app.trans (by
        calc (1 - x 2) * (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) v + x 2 * (L_bary (Φ_of u p)) v
            = (1 - x 2) * 0 + x 2 * (L_bary (Φ_of u p)) v :=
              congrArg (· + x 2 * (L_bary (Φ_of u p)) v) (congrArg ((1 - x 2) * ·) h0)
          _ = x 2 * (L_bary (Φ_of u p)) v := by ring)
    have hzu_in : z u = (1 - x 2) + x 2 * (L_bary (Φ_of u p)) u := by
      have h_app : z u = (1 - x 2) * (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) u +
          x 2 * (L_bary (Φ_of u p)) u := congrFun hz_eq u
      have h1 : (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) u = 1 := by simp
      exact h_app.trans (by
        calc (1 - x 2) * (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) u + x 2 * (L_bary (Φ_of u p)) u
            = (1 - x 2) * 1 + x 2 * (L_bary (Φ_of u p)) u :=
              congrArg (· + x 2 * (L_bary (Φ_of u p)) u) (congrArg ((1 - x 2) * ·) h1)
          _ = (1 - x 2) + x 2 * (L_bary (Φ_of u p)) u := by ring)

    refine ⟨hτ_pos, hw_norm, hp_sq, hz_eq, ?_, ?_⟩
    · intro v hv hvu
      show z v < z u
      nlinarith [hz_other_in v hvu, hzu_in, hDom_y v hv hvu, hτ_pos, hx2_le1]
    · intro v₁ hv₁ v₂ hv₂ hv₁u hv₂u hv₁₂
      show 2 * z v₁ + z v₂ < (1 - ε_col) * x 2
      nlinarith [hz_other_in v₁ hv₁u, hz_other_in v₂ hv₂u,
        hSep_y v₁ hv₁ v₂ hv₂ hv₁u hv₂u hv₁₂, hτ_pos]

  
  
  
  have hSec_of_max : ∀ (z_top : Fin (K_sd.n + X₀_sd.card) → ℝ)
      (u : Fin (K_sd.n + X₀_sd.card)) (τ : ℝ),
      z_top ∈ S_C_opp →
      u ∈ V_act →
      (∀ v ∈ C_opp, z_top v ≤ z_top u) →
      τ ∈ Set.Icc (0 : ℝ) 1 →
      ∃ u₁ u₂ : Fin (K_sd.n + X₀_sd.card), ∃ x : R3,
        u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
        ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ∈ tris_C_opp ∧
        x ∈ pecsStdTriPrism3 0 1 ∧
        x 2 = τ ∧
        (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          x 0 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} +
          x 1 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁, u₂} = z_top ∧
        let z_sec := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
          (fun p => L_bary (Φ_of u p)) (w_arc_of u u₁ u₂) x
        B_cup (z_top, τ) = z_sec ∧
        (∑ v ∈ X_opp, z_sec v) = 1 - ε_col * τ ∧
        (∀ j : Fin (K_sd.n + X₀_sd.card), z_sec j ≤ z_sec u) := by
    intro z_top u τ hz_S hu hz_max hτ
    have hSec_ex' : ∃ (u₁ u₂ : Fin (K_sd.n + X₀_sd.card)),
        u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
        ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ∈ tris_C_opp ∧
        z_top ∈ simplexCarrier (K_sd.n + X₀_sd.card) {u, u₁, u₂} ∧
        z_top u₂ ≤ z_top u₁ ∧ z_top u₁ ≤ z_top u :=
      hSector_ex u hu z_top hz_S hz_max
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, hf', hz_simp, hz₂₁, hz₁₀⟩ := hSec_ex'
    rcases hz_simp with ⟨hz_nonneg, hz_sum, hz_supp⟩
    have hu_not : u ∉ ({u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) := by simp [hu₁.symm, hu₂.symm]
    have hu1_not : u₁ ∉ ({u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) := by simp [hu₁₂]
    have hz_sum3 : z_top u + z_top u₁ + z_top u₂ = 1 := by
      have h_eq : ∑ i ∈ ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))), z_top i =
          ∑ i : Fin (K_sd.n + X₀_sd.card), z_top i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_supp i hi)
      rw [Finset.sum_insert hu_not, Finset.sum_insert hu1_not, Finset.sum_singleton, hz_sum] at h_eq
      linarith
    let x : R3 := BraidClosure.mkR3 (2 * (z_top u₁ - z_top u₂)) (3 * z_top u₂) τ
    have hx0 : x 0 = 2 * (z_top u₁ - z_top u₂) := by simp [x, BraidClosure.mkR3]
    have hx1 : x 1 = 3 * z_top u₂ := by simp [x, BraidClosure.mkR3]
    have hx2 : x 2 = τ := by simp [x, BraidClosure.mkR3]
    have hx_prism : x ∈ pecsStdTriPrism3 0 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hx0]; linarith
      · rw [hx1]; linarith [hz_nonneg u₂]
      · rw [hx0, hx1]; linarith
      · rw [hx2]; exact hτ.1
      · rw [hx2]; exact hτ.2
    have hcard2 : ({u, u₁} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 2 := Finset.card_pair hu₁.symm
    have hcard3 : ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 3 := (hTris_spec _ hf').1
    have hz_recon :
        (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          x 0 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} +
          x 1 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁, u₂} = z_top := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard2, hcard3, hx0, hx1]
      by_cases hju : j = u
      · subst hju; simp; linarith
      · by_cases hju1 : j = u₁
        · subst hju1; simp [hju]; ring
        · by_cases hju2 : j = u₂
          · subst hju2; simp [hju, hju1]; ring
          · have hj_not : j ∉ ({u, u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) := by simp [hju, hju1, hju2]
            rw [hz_supp j hj_not]
            simp [hju, hju1, hju2]
    obtain ⟨hB_eval, hSum_eval, hMax_eval⟩ :=
      (hSecProp u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2.2.2 x hx_prism
    have hpair_eq :
        ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
           x 0 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁} +
           x 1 • simpBarycenter (K_sd.n + X₀_sd.card) {u, u₁, u₂}, x 2) = (z_top, τ) :=
      Prod.ext hz_recon hx2
    have hB_eval' : B_cup (z_top, τ) =
        cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
          (fun p => L_bary (Φ_of u p)) (w_arc_of u u₁ u₂) x :=
      (congrArg B_cup hpair_eq.symm).trans hB_eval
    have hSum_eval' :
        (∑ v ∈ X_opp, cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
          (fun p => L_bary (Φ_of u p)) (w_arc_of u u₁ u₂) x v) = 1 - ε_col * τ :=
      hSum_eval.trans (by rw [hx2])
    exact ⟨u₁, u₂, x, hu₁, hu₂, hu₁₂, hf', hx_prism, hx2, hz_recon, hB_eval', hSum_eval', hMax_eval⟩

  
  
  
  rintro ⟨z₁, τ₁⟩ ⟨⟨hz₁_S, (u_a : Fin (K_sd.n + X₀_sd.card)), hu_a, hz₁_max⟩, hτ₁⟩
         ⟨z₂, τ₂⟩ ⟨⟨hz₂_S, (u' : Fin (K_sd.n + X₀_sd.card)), hu', hz₂_max⟩, hτ₂⟩ hBeq

  obtain ⟨u_a1, u_a2, x_a, hu_a1, hu_a2, hu_a12, hf'_a, hx_a, hx_a2, hz₁_recon_a,
      hB₁_eq_a, hSum₁, hMax₁_a⟩ :=
    hSec_of_max z₁ u_a τ₁ hz₁_S hu_a hz₁_max hτ₁
  obtain ⟨u'₁, u'₂, x', hu'₁, hu'₂, hu'₁₂, hf'', hx', hx'2, hz₂_recon,
      hB₂_eq, hSum₂, hMax₂⟩ :=
    hSec_of_max z₂ u' τ₂ hz₂_S hu' hz₂_max hτ₂

  
  have hSum_eq : 1 - ε_col * τ₁ = 1 - ε_col * τ₂ := by
    rw [← hSum₁, ← hB₁_eq_a, hBeq, hB₂_eq, hSum₂]
  have hτ_eq : τ₁ = τ₂ := by
    have hmul : ε_col * τ₁ = ε_col * τ₂ := by linarith
    exact mul_left_cancel₀ (ne_of_gt hε_pos) hmul
  subst hτ_eq

  
  rcases eq_or_lt_of_le hτ₁.1 with hτ_zero | hτ_pos
  · subst hτ_zero
    have h1_z : cut2shSectorPrismEval X_opp ε_col u_a u_a1 u_a2
        (rimHalfOf {u_a, u_a1} {u_a, u_a1, u_a2})
        (fun p => L_bary (Φ_of u_a p)) (w_arc_of u_a u_a1 u_a2) x_a = z₁ := by
      dsimp only [cut2shSectorPrismEval]
      rw [hx_a2, if_pos hx_a.2.1, sub_zero, zero_smul, add_zero]
      exact hz₁_recon_a
    have h2_z : cut2shSectorPrismEval X_opp ε_col u' u'₁ u'₂
        (rimHalfOf {u', u'₁} {u', u'₁, u'₂})
        (fun p => L_bary (Φ_of u' p)) (w_arc_of u' u'₁ u'₂) x' = z₂ := by
      dsimp only [cut2shSectorPrismEval]
      rw [hx'2, if_pos hx'.2.1, sub_zero, zero_smul, add_zero]
      exact hz₂_recon
    have hz_eq : z₁ = z₂ := by
      rw [← h1_z, ← hB₁_eq_a, hBeq, hB₂_eq, h2_z]
    exact Prod.ext hz_eq rfl

  
  have hz_sec_eq_a :
      cut2shSectorPrismEval X_opp ε_col u_a u_a1 u_a2
        (rimHalfOf {u_a, u_a1} {u_a, u_a1, u_a2})
        (fun p => L_bary (Φ_of u_a p)) (w_arc_of u_a u_a1 u_a2) x_a =
      cut2shSectorPrismEval X_opp ε_col u' u'₁ u'₂
        (rimHalfOf {u', u'₁} {u', u'₁, u'₂})
        (fun p => L_bary (Φ_of u' p)) (w_arc_of u' u'₁ u'₂) x' := by
    rw [← hB₁_eq_a, hBeq, hB₂_eq]

  have h_val_tie :
      cut2shSectorPrismEval X_opp ε_col u_a u_a1 u_a2
        (rimHalfOf {u_a, u_a1} {u_a, u_a1, u_a2})
        (fun p => L_bary (Φ_of u_a p)) (w_arc_of u_a u_a1 u_a2) x_a u' =
      cut2shSectorPrismEval X_opp ε_col u_a u_a1 u_a2
        (rimHalfOf {u_a, u_a1} {u_a, u_a1, u_a2})
        (fun p => L_bary (Φ_of u_a p)) (w_arc_of u_a u_a1 u_a2) x_a u_a := by
    have hle1 : cut2shSectorPrismEval X_opp ε_col u_a u_a1 u_a2
        (rimHalfOf {u_a, u_a1} {u_a, u_a1, u_a2})
        (fun p => L_bary (Φ_of u_a p)) (w_arc_of u_a u_a1 u_a2) x_a u' ≤
      cut2shSectorPrismEval X_opp ε_col u_a u_a1 u_a2
        (rimHalfOf {u_a, u_a1} {u_a, u_a1, u_a2})
        (fun p => L_bary (Φ_of u_a p)) (w_arc_of u_a u_a1 u_a2) x_a u_a := hMax₁_a u'
    have hle2 : cut2shSectorPrismEval X_opp ε_col u_a u_a1 u_a2
        (rimHalfOf {u_a, u_a1} {u_a, u_a1, u_a2})
        (fun p => L_bary (Φ_of u_a p)) (w_arc_of u_a u_a1 u_a2) x_a u_a ≤
      cut2shSectorPrismEval X_opp ε_col u_a u_a1 u_a2
        (rimHalfOf {u_a, u_a1} {u_a, u_a1, u_a2})
        (fun p => L_bary (Φ_of u_a p)) (w_arc_of u_a u_a1 u_a2) x_a u' := by
      rw [hz_sec_eq_a]
      exact hMax₂ u_a
    exact le_antisymm hle1 hle2

  have hz₁_u'_eq : z₁ u' = z₁ u_a := by
    rcases lt_or_ge (x_a 0 + x_a 1) (x_a 2) with h_in_a | h_out_a
    · obtain ⟨_, _, _, _, hDom_a, _⟩ :=
        hInnerCone u_a hu_a u_a1 u_a2 hu_a1 hu_a2 hu_a12 hf'_a x_a hx_a h_in_a
      have hu'_eq_ua : u' = u_a := by
        by_contra hne
        have hlt := hDom_a u' (hVact_in_Xopp u' hu') hne
        linarith
      rw [hu'_eq_ua]
    · have hx_a2_pos : 0 < x_a 2 := by rw [hx_a2]; exact hτ_pos
      have hTrans := (hOuterAnatomy u_a hu_a u_a1 u_a2 hu_a1 hu_a2 hu_a12 hf'_a
        x_a hx_a hx_a2_pos h_out_a).2.2.2.2.2.2 u' (hVact_in_Xopp u' hu') h_val_tie
      exact (congrFun hz₁_recon_a u').symm.trans (hTrans.trans (congrFun hz₁_recon_a u_a))

  have hz₁_max_u' : ∀ v ∈ C_opp, z₁ v ≤ z₁ u' := by
    intro v hv
    rw [hz₁_u'_eq]
    exact hz₁_max v hv

  obtain ⟨u₁, u₂, x, hu₁, hu₂, hu₁₂, hf', hx, hx2, hz₁_recon, hB₁_eq, _, _⟩ :=
    hSec_of_max z₁ u' τ₁ hz₁_S hu' hz₁_max_u' hτ₁

  have hEval_eq :
      cut2shSectorPrismEval X_opp ε_col u' u₁ u₂ (rimHalfOf {u', u₁} {u', u₁, u₂})
        (fun p => L_bary (Φ_of u' p)) (w_arc_of u' u₁ u₂) x =
      cut2shSectorPrismEval X_opp ε_col u' u'₁ u'₂ (rimHalfOf {u', u'₁} {u', u'₁, u'₂})
        (fun p => L_bary (Φ_of u' p)) (w_arc_of u' u'₁ u'₂) x' := by
    rw [← hB₁_eq, hBeq, hB₂_eq]

  have hx2_pos : 0 < x 2 := by rw [hx2]; exact hτ_pos
  have hx'2_pos : 0 < x' 2 := by rw [hx'2]; exact hτ_pos
  have hf'_sub_X : ({u', u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ⊆ X_opp :=
    Finset.Subset.trans (hTris_spec _ hf').2.1 hCopp_sub_Xopp
  have hf''_sub_X : ({u', u'₁, u'₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ⊆ X_opp :=
    Finset.Subset.trans (hTris_spec _ hf'').2.1 hCopp_sub_Xopp
  have hu1_X : u₁ ∈ X_opp := hf'_sub_X (by simp)
  have hu2_X : u₂ ∈ X_opp := hf'_sub_X (by simp)
  have hu'1_X : u'₁ ∈ X_opp := hf''_sub_X (by simp)
  have hu'2_X : u'₂ ∈ X_opp := hf''_sub_X (by simp)

  
  have hApplyS1 : ∀ (v₁ v₂ v'₁ v'₂ : Fin (K_sd.n + X₀_sd.card))
      (hv₁ : v₁ ≠ u') (hv₂ : v₂ ≠ u') (hv₁₂ : v₁ ≠ v₂)
      (hf₁ : ({u', v₁, v₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ∈ tris_C_opp)
      (hv'₁ : v'₁ ≠ u') (hv'₂ : v'₂ ≠ u') (hv'₁₂ : v'₁ ≠ v'₂)
      (hf₂ : ({u', v'₁, v'₂} : Finset (Fin (K_sd.n + X₀_sd.card))) ∈ tris_C_opp)
      (hs_mem₁ : ∀ s ∈ rimHalfOf {u', v₁} {u', v₁, v₂}, s ∈ fc1cSdFinset M_split)
      (hs_mem₂ : ∀ s ∈ rimHalfOf {u', v'₁} {u', v'₁, v'₂}, s ∈ fc1cSdFinset M_split)
      (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1),
      let rh₁ := rimHalfOf {u', v₁} {u', v₁, v₂}
      let rh₂ := rimHalfOf {u', v'₁} {u', v'₁, v'₂}
      fc1cInterpChain
        (List.ofFn (fun r : Fin rh₁.length =>
          (Pi.single (fc1cSdEquiv M_split ⟨rh₁[r.val]'r.isLt, hs_mem₁ _ (List.getElem_mem r.isLt)⟩)
            (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ))) s₁ =
      fc1cInterpChain
        (List.ofFn (fun r' : Fin rh₂.length =>
          (Pi.single (fc1cSdEquiv M_split ⟨rh₂[r'.val]'r'.isLt, hs_mem₂ _ (List.getElem_mem r'.isLt)⟩)
            (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ))) s₂ →
      ((s₁ = 1 → s₂ = 1 ∧ ({u', v₁, v₂} : Finset (Fin (K_sd.n + X₀_sd.card))) = {u', v'₁, v'₂}) ∧
       (s₁ < 1 → v₁ = v'₁) ∧
       (v₁ = v'₁ → v₂ ≠ v'₂ → s₁ = 0 ∧ s₂ = 0)) := by
    intro v₁ v₂ v'₁ v'₂ hv₁ hv₂ hv₁₂ hf₁ hv'₁ hv'₂ hv'₁₂ hf₂ hs_mem₁ hs_mem₂ s₁ s₂ hs₁ hs₂
      rh₁ rh₂ hChEq
    let cyc := cycLidOf u'
    have hCycWalk := (hLid_disk u' hu').2
    have hcyc3 : 3 ≤ cyc.length := hCycWalk.1
    have hcyc_nodup : cyc.Nodup := hCycWalk.2.1
    obtain ⟨hrh₁_len, hrh₁_idx, _, hrh₁_int, _, _, hrh₁_z⟩ :=
      hRim_walk u' hu' v₁ v₂ hv₁ hv₂ hv₁₂ hf₁
    obtain ⟨hrh₂_len, hrh₂_idx, _, hrh₂_int, _, _, _⟩ :=
      hRim_walk u' hu' v'₁ v'₂ hv'₁ hv'₂ hv'₁₂ hf₂
    have hEnd₁ := (hRim_end_inter u' hu' v₁ v₂ hv₁ hv₂ hv₁₂ hf₁).1
    have hEnd₂ := (hRim_end_inter u' hu' v'₁ v'₂ hv'₁ hv'₂ hv'₁₂ hf₂).1
    let L₁ : List (Fin (fc1cSdCard M_split)) :=
      List.ofFn (fun r : Fin rh₁.length =>
        fc1cSdEquiv M_split ⟨rh₁[r.val]'r.isLt, hs_mem₁ _ (List.getElem_mem r.isLt)⟩)
    let L₂ : List (Fin (fc1cSdCard M_split)) :=
      List.ofFn (fun r' : Fin rh₂.length =>
        fc1cSdEquiv M_split ⟨rh₂[r'.val]'r'.isLt, hs_mem₂ _ (List.getElem_mem r'.isLt)⟩)
    have hLenL₁ : L₁.length = rh₁.length := List.length_ofFn
    have hLenL₂ : L₂.length = rh₂.length := List.length_ofFn
    have hrh₁_ge2 : 2 ≤ rh₁.length := hrh₁_len
    have hrh₂_ge2 : 2 ≤ rh₂.length := hrh₂_len
    have hL₁_ge2 : 2 ≤ L₁.length := by rw [hLenL₁]; exact hrh₁_ge2
    have hL₂_ge2 : 2 ≤ L₂.length := by rw [hLenL₂]; exact hrh₂_ge2
    have hL₁_get : ∀ (i j : ℕ) (hi : i < L₁.length) (hj : j < rh₁.length), i = j →
        L₁[i]'hi = fc1cSdEquiv M_split ⟨rh₁[j]'hj, hs_mem₁ _ (List.getElem_mem hj)⟩ := by
      rintro i _ hi hj rfl
      simp [L₁]
    have hL₂_get : ∀ (i j : ℕ) (hi : i < L₂.length) (hj : j < rh₂.length), i = j →
        L₂[i]'hi = fc1cSdEquiv M_split ⟨rh₂[j]'hj, hs_mem₂ _ (List.getElem_mem hj)⟩ := by
      rintro i _ hi hj rfl
      simp [L₂]
    have hEx₁ : ∀ h0 : 0 < cyc.length, ∃ (k₁ : ℕ) (b₁ : Bool),
        k₁ + (L₁.length - 1) ≤ cyc.length ∧
        ∀ (r : ℕ) (hr : r < L₁.length),
          L₁[r]'hr = cyc[(if b₁ then k₁ + r else k₁ + (L₁.length - 1 - r)) % cyc.length]'(Nat.mod_lt _ h0) := by
      intro h0
      obtain ⟨k₁, b₁, hk₁, hEq₁⟩ := hrh₁_idx h0 hs_mem₁
      refine ⟨k₁, b₁, by rw [hLenL₁]; exact hk₁, fun r hr => ?_⟩
      have hr' : r < rh₁.length := by rwa [hLenL₁] at hr
      rw [hL₁_get r r hr hr' rfl]
      simp only [hLenL₁]
      exact hEq₁ r hr'
    have hEx₂ : ∀ h0 : 0 < cyc.length, ∃ (k₂ : ℕ) (b₂ : Bool),
        k₂ + (L₂.length - 1) ≤ cyc.length ∧
        ∀ (r' : ℕ) (hr' : r' < L₂.length),
          L₂[r']'hr' = cyc[(if b₂ then k₂ + r' else k₂ + (L₂.length - 1 - r')) % cyc.length]'(Nat.mod_lt _ h0) := by
      intro h0
      obtain ⟨k₂, b₂, hk₂, hEq₂⟩ := hrh₂_idx h0 hs_mem₂
      refine ⟨k₂, b₂, by rw [hLenL₂]; exact hk₂, fun r' hr' => ?_⟩
      have hr'' : r' < rh₂.length := by rwa [hLenL₂] at hr'
      rw [hL₂_get r' r' hr' hr'' rfl]
      simp only [hLenL₂]
      exact hEq₂ r' hr''
    have hc1_2 : ({u', v₁} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 2 := Finset.card_pair hv₁.symm
    have hc2_2 : ({u', v'₁} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 2 := Finset.card_pair hv'₁.symm
    have hc1_3 : ({u', v₁, v₂} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 3 := (hTris_spec _ hf₁).1
    have hc2_3 : ({u', v'₁, v'₂} : Finset (Fin (K_sd.n + X₀_sd.card))).card = 3 := (hTris_spec _ hf₂).1
    have hAv₁ : ∀ (r : ℕ) (hr : r + 1 < L₁.length) (hL₁ : L₁.length - 1 < L₁.length)
        (hL₂ : L₂.length - 1 < L₂.length),
        L₁[r]'(Nat.lt_of_succ_lt hr) ≠ L₁[L₁.length - 1]'hL₁ ∧
        L₁[r]'(Nat.lt_of_succ_lt hr) ≠ L₂[L₂.length - 1]'hL₂ := by
      intro r hr hL₁ hL₂
      have hr1 : r + 1 < rh₁.length := by rwa [hLenL₁] at hr
      have hL₁' : rh₁.length - 1 < rh₁.length := by omega
      have hL₂' : rh₂.length - 1 < rh₂.length := by omega
      have hint_r : rh₁[r]'(Nat.lt_of_succ_lt hr1) ∩ X_opp =
          ({u', v₁} : Finset (Fin (K_sd.n + X₀_sd.card))) := hrh₁_int r hr1
      have hLr := hL₁_get r r (Nat.lt_of_succ_lt hr) (Nat.lt_of_succ_lt hr1) rfl
      refine ⟨fun heq => ?_, fun heq => ?_⟩
      · have hLe := hL₁_get _ _ hL₁ hL₁' (by rw [hLenL₁])
        have hs_eq : rh₁[r]'(Nat.lt_of_succ_lt hr1) = rh₁[rh₁.length - 1]'hL₁' :=
          congrArg Subtype.val ((fc1cSdEquiv M_split).injective (hLr.symm.trans (heq.trans hLe)))
        have hcard_eq : (({u', v₁} : Finset (Fin (K_sd.n + X₀_sd.card)))).card =
            (({u', v₁, v₂} : Finset (Fin (K_sd.n + X₀_sd.card)))).card := by
          rw [← hint_r, hs_eq, hEnd₁ hL₁']
        omega
      · have hLe := hL₂_get _ _ hL₂ hL₂' (by rw [hLenL₂])
        have hs_eq : rh₁[r]'(Nat.lt_of_succ_lt hr1) = rh₂[rh₂.length - 1]'hL₂' :=
          congrArg Subtype.val ((fc1cSdEquiv M_split).injective (hLr.symm.trans (heq.trans hLe)))
        have hcard_eq : (({u', v₁} : Finset (Fin (K_sd.n + X₀_sd.card)))).card =
            (({u', v'₁, v'₂} : Finset (Fin (K_sd.n + X₀_sd.card)))).card := by
          rw [← hint_r, hs_eq, hEnd₂ hL₂']
        omega
    have hAv₂ : ∀ (r' : ℕ) (hr' : r' + 1 < L₂.length) (hL₁ : L₁.length - 1 < L₁.length)
        (hL₂ : L₂.length - 1 < L₂.length),
        L₂[r']'(Nat.lt_of_succ_lt hr') ≠ L₁[L₁.length - 1]'hL₁ ∧
        L₂[r']'(Nat.lt_of_succ_lt hr') ≠ L₂[L₂.length - 1]'hL₂ := by
      intro r' hr' hL₁ hL₂
      have hr2 : r' + 1 < rh₂.length := by rwa [hLenL₂] at hr'
      have hL₁' : rh₁.length - 1 < rh₁.length := by omega
      have hL₂' : rh₂.length - 1 < rh₂.length := by omega
      have hint_r : rh₂[r']'(Nat.lt_of_succ_lt hr2) ∩ X_opp =
          ({u', v'₁} : Finset (Fin (K_sd.n + X₀_sd.card))) := hrh₂_int r' hr2
      have hLr := hL₂_get r' r' (Nat.lt_of_succ_lt hr') (Nat.lt_of_succ_lt hr2) rfl
      refine ⟨fun heq => ?_, fun heq => ?_⟩
      · have hLe := hL₁_get _ _ hL₁ hL₁' (by rw [hLenL₁])
        have hs_eq : rh₂[r']'(Nat.lt_of_succ_lt hr2) = rh₁[rh₁.length - 1]'hL₁' :=
          congrArg Subtype.val ((fc1cSdEquiv M_split).injective (hLr.symm.trans (heq.trans hLe)))
        have hcard_eq : (({u', v'₁} : Finset (Fin (K_sd.n + X₀_sd.card)))).card =
            (({u', v₁, v₂} : Finset (Fin (K_sd.n + X₀_sd.card)))).card := by
          rw [← hint_r, hs_eq, hEnd₁ hL₁']
        omega
      · have hLe := hL₂_get _ _ hL₂ hL₂' (by rw [hLenL₂])
        have hs_eq : rh₂[r']'(Nat.lt_of_succ_lt hr2) = rh₂[rh₂.length - 1]'hL₂' :=
          congrArg Subtype.val ((fc1cSdEquiv M_split).injective (hLr.symm.trans (heq.trans hLe)))
        have hcard_eq : (({u', v'₁} : Finset (Fin (K_sd.n + X₀_sd.card)))).card =
            (({u', v'₁, v'₂} : Finset (Fin (K_sd.n + X₀_sd.card)))).card := by
          rw [← hint_r, hs_eq, hEnd₂ hL₂']
        omega
    have hE₁_eq :
        List.ofFn (fun r : Fin L₁.length => (Pi.single (L₁[r.val]'r.isLt) (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)) =
        List.ofFn (fun r : Fin rh₁.length =>
          (Pi.single (fc1cSdEquiv M_split ⟨rh₁[r.val]'r.isLt, hs_mem₁ _ (List.getElem_mem r.isLt)⟩)
            (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)) := by
      refine List.ext_getElem (by simp [hLenL₁]) (fun i hi1 hi2 => ?_)
      simp [L₁]
    have hE₂_eq :
        List.ofFn (fun r' : Fin L₂.length => (Pi.single (L₂[r'.val]'r'.isLt) (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)) =
        List.ofFn (fun r' : Fin rh₂.length =>
          (Pi.single (fc1cSdEquiv M_split ⟨rh₂[r'.val]'r'.isLt, hs_mem₂ _ (List.getElem_mem r'.isLt)⟩)
            (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)) := by
      refine List.ext_getElem (by simp [hLenL₂]) (fun i hi1 hi2 => ?_)
      simp [L₂]
    obtain ⟨hC1, hC2, hC3⟩ := hS1 (fc1cSdCard M_split) cyc L₁ L₂
      hcyc3 hcyc_nodup hL₁_ge2 hL₂_ge2
      hEx₁ hEx₂ hAv₁ hAv₂ s₁ hs₁ s₂ hs₂
      (by rw [hE₁_eq, hE₂_eq]; exact hChEq)
    refine ⟨?_, ?_, ?_⟩
    · intro hs₁_1
      obtain ⟨hs₂_1, hEndEq⟩ := hC1 hs₁_1
      have hL₁ : L₁.length - 1 < L₁.length := by omega
      have hL₂ : L₂.length - 1 < L₂.length := by omega
      have hL₁' : rh₁.length - 1 < rh₁.length := by omega
      have hL₂' : rh₂.length - 1 < rh₂.length := by omega
      have hLe1 := hL₁_get _ _ hL₁ hL₁' (by rw [hLenL₁])
      have hLe2 := hL₂_get _ _ hL₂ hL₂' (by rw [hLenL₂])
      have hs_eq : rh₁[rh₁.length - 1]'hL₁' = rh₂[rh₂.length - 1]'hL₂' :=
        congrArg Subtype.val ((fc1cSdEquiv M_split).injective
          (hLe1.symm.trans ((hEndEq hL₁ hL₂).trans hLe2)))
      have hf_eq : ({u', v₁, v₂} : Finset (Fin (K_sd.n + X₀_sd.card))) = {u', v'₁, v'₂} := by
        rw [← hEnd₁ hL₁', hs_eq, hEnd₂ hL₂']
      exact ⟨hs₂_1, hf_eq⟩
    · intro hs₁_lt
      obtain ⟨r, hr, r', hr', hLrEq⟩ := hC2 hs₁_lt
      have hr1 : r + 1 < rh₁.length := by rwa [hLenL₁] at hr
      have hr2 : r' + 1 < rh₂.length := by rwa [hLenL₂] at hr'
      have hLr1 := hL₁_get r r (Nat.lt_of_succ_lt hr) (Nat.lt_of_succ_lt hr1) rfl
      have hLr2 := hL₂_get r' r' (Nat.lt_of_succ_lt hr') (Nat.lt_of_succ_lt hr2) rfl
      have hs_eq : rh₁[r]'(Nat.lt_of_succ_lt hr1) = rh₂[r']'(Nat.lt_of_succ_lt hr2) :=
        congrArg Subtype.val ((fc1cSdEquiv M_split).injective
          (hLr1.symm.trans (hLrEq.trans hLr2)))
      have hint1 : rh₁[r]'(Nat.lt_of_succ_lt hr1) ∩ X_opp =
          ({u', v₁} : Finset (Fin (K_sd.n + X₀_sd.card))) := hrh₁_int r hr1
      have hint2 : rh₂[r']'(Nat.lt_of_succ_lt hr2) ∩ X_opp =
          ({u', v'₁} : Finset (Fin (K_sd.n + X₀_sd.card))) := hrh₂_int r' hr2
      have he_eq : ({u', v₁} : Finset (Fin (K_sd.n + X₀_sd.card))) = {u', v'₁} := by
        rw [← hint1, hs_eq, hint2]
      have hv1_in : v₁ ∈ ({u', v'₁} : Finset (Fin (K_sd.n + X₀_sd.card))) := by
        rw [← he_eq]; simp
      rcases Finset.mem_insert.mp hv1_in with h_eq_u | h_eq_v1'
      · exact absurd h_eq_u hv₁
      · exact Finset.mem_singleton.mp h_eq_v1'
    · intro hv1_eq hv2_ne
      subst v'₁
      refine hC3 (fun h0₁ h0₂ => ?_) (fun hL₁ hL₂ => ?_)
      · have h0₁' : 0 < rh₁.length := by omega
        have h0₂' : 0 < rh₂.length := by omega
        have h0_rh : rh₁[0]'h0₁' = rh₂[0]'h0₂' :=
          hrh₁_z v'₂ hv'₂ hv'₁₂.symm hf₂ h0₁' h0₂'
        rw [hL₁_get 0 0 h0₁ h0₁' rfl, hL₂_get 0 0 h0₂ h0₂' rfl]
        exact congrArg (fc1cSdEquiv M_split) (Subtype.ext h0_rh)
      · intro heq
        have hL₁' : rh₁.length - 1 < rh₁.length := by omega
        have hL₂' : rh₂.length - 1 < rh₂.length := by omega
        have hLe1 := hL₁_get _ _ hL₁ hL₁' (by rw [hLenL₁])
        have hLe2 := hL₂_get _ _ hL₂ hL₂' (by rw [hLenL₂])
        have hs_eq : rh₁[rh₁.length - 1]'hL₁' = rh₂[rh₂.length - 1]'hL₂' :=
          congrArg Subtype.val ((fc1cSdEquiv M_split).injective
            (hLe1.symm.trans (heq.trans hLe2)))
        have hf_eq : ({u', v₁, v₂} : Finset (Fin (K_sd.n + X₀_sd.card))) = {u', v₁, v'₂} := by
          rw [← hEnd₁ hL₁', hs_eq, hEnd₂ hL₂']
        have hv2_in : v₂ ∈ ({u', v₁, v'₂} : Finset (Fin (K_sd.n + X₀_sd.card))) := by
          rw [← hf_eq]; simp
        simp [hv₂, hv₁₂.symm, hv2_ne] at hv2_in

  
  suffices hz_eq : z₁ = z₂ from Prod.ext hz_eq rfl
  rcases le_or_gt (x 2) (x 0 + x 1) with hOut₁ | hIn₁ <;>
    rcases le_or_gt (x' 2) (x' 0 + x' 1) with hOut₂ | hIn₂
  · 
    obtain ⟨hDiff₁, _, _, hOther₁, hB1_₁, hB2_₁, _⟩ :=
      hOuterAnatomy u' hu' u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx hx2_pos hOut₁
    obtain ⟨hDiff₂, _, _, hOther₂, hB1_₂, hB2_₂, _⟩ :=
      hOuterAnatomy u' hu' u'₁ u'₂ hu'₁ hu'₂ hu'₁₂ hf'' x' hx' hx'2_pos hOut₂
    set z := cut2shSectorPrismEval X_opp ε_col u' u₁ u₂ (rimHalfOf {u', u₁} {u', u₁, u₂})
      (fun p => L_bary (Φ_of u' p)) (w_arc_of u' u₁ u₂) x with hz_def
    set z' := cut2shSectorPrismEval X_opp ε_col u' u'₁ u'₂ (rimHalfOf {u', u'₁} {u', u'₁, u'₂})
      (fun p => L_bary (Φ_of u' p)) (w_arc_of u' u'₁ u'₂) x' with hz'_def
    have hτ_same : x' 2 = x 2 := hx'2.trans hx2.symm
    by_cases hc1 : x 2 ≤ x 1 <;> by_cases hc2 : x' 2 ≤ x' 1
    · 
      obtain ⟨hd12_₁, hzu2_₁, hlb_₁⟩ := hB1_₁ hc1
      obtain ⟨hd12_₂, hzu2_₂, hlb_₂⟩ := hB1_₂ hc2
      have hpos_lb : 0 < (1 - ε_col) * x 2 / 3 := by nlinarith
      have hzu2_pos : 0 < z u₂ := lt_of_lt_of_le hpos_lb hlb_₁
      have hzu1_pos : 0 < z u₁ := by linarith [hx.1]
      have hu1_in_pair : u₁ = u'₁ ∨ u₁ = u'₂ := by
        by_contra h_not
        push_neg at h_not
        have hz0 := hOther₂ u₁ hu1_X hu₁ h_not.1 h_not.2
        rw [← hEval_eq] at hz0
        linarith
      have hu2_in_pair : u₂ = u'₁ ∨ u₂ = u'₂ := by
        by_contra h_not
        push_neg at h_not
        have hz0 := hOther₂ u₂ hu2_X hu₂ h_not.1 h_not.2
        rw [← hEval_eq] at hz0
        linarith
      rcases hu1_in_pair with hu1_eq | hu1_eq
      · subst u'₁
        have hu2_eq : u₂ = u'₂ := hu2_in_pair.resolve_left hu₁₂.symm
        subst u'₂
        rw [← hEval_eq] at hzu2_₂ hDiff₂
        rw [hτ_same] at hzu2_₂
        have hx1_eq : x 1 = x' 1 := by linarith [hzu2_₁, hzu2_₂]
        have hx0_eq : x 0 = x' 0 := by linarith [hDiff₁, hDiff₂, hx1_eq]
        rw [← hz₁_recon, ← hz₂_recon, hx0_eq, hx1_eq]
      · subst u'₂
        have hu2_eq : u₂ = u'₁ := hu2_in_pair.resolve_right hu₁₂.symm
        subst u'₁
        rw [← hEval_eq] at hd12_₂ hzu2_₂
        rw [hτ_same] at hzu2_₂
        have hx0_z : x 0 = 0 ∧ x' 0 = 0 := by
          constructor <;> linarith [hd12_₁, hd12_₂, hx.1, hx'.1]
        have hx1_eq : x 1 = x' 1 := by
          linarith [hzu2_₁, hzu2_₂, hd12_₁, hx0_z.1]
        have hset_eq : ({u', u₁, u₂} : Finset (Fin (K_sd.n + X₀_sd.card))) = {u', u₂, u₁} := by
          ext j; simp; tauto
        rw [← hz₁_recon, ← hz₂_recon]
        simp only [hx0_z.1, hx0_z.2, zero_smul, add_zero, sub_zero, hx1_eq, hset_eq]
    · 
      obtain ⟨hd12_₁, _, hlb_₁⟩ := hB1_₁ hc1
      obtain ⟨_, _, hub_₂⟩ := hB2_₂ (lt_of_not_ge hc2)
      have hzu1_lb : (1 - ε_col) * x 2 / 3 ≤ z u₁ := by linarith [hx.1]
      by_cases hv1 : u₁ = u'₁
      · have hv2 : u₂ ≠ u'₁ := fun h => hu₁₂ (hv1.trans h.symm)
        have hlt_v2 : z u₂ < (1 - ε_col) * x 2 / 3 := by
          by_cases hv2' : u₂ = u'₂
          · rw [hEval_eq, hv2', ← hτ_same]; exact hub_₂
          · have hz0 : z u₂ = 0 := by
              rw [hEval_eq]; exact hOther₂ u₂ hu2_X hu₂ hv2 hv2'
            rw [hz0]; nlinarith
        linarith
      · have hlt_v1 : z u₁ < (1 - ε_col) * x 2 / 3 := by
          by_cases hv1' : u₁ = u'₂
          · rw [hEval_eq, hv1', ← hτ_same]; exact hub_₂
          · have hz0 : z u₁ = 0 := by
              rw [hEval_eq]; exact hOther₂ u₁ hu1_X hu₁ hv1 hv1'
            rw [hz0]; nlinarith
        linarith
    · 
      obtain ⟨_, _, hub_₁⟩ := hB2_₁ (lt_of_not_ge hc1)
      obtain ⟨hd12_₂, _, hlb_₂⟩ := hB1_₂ hc2
      rw [← hEval_eq] at hd12_₂ hlb_₂
      rw [hτ_same] at hlb_₂
      have hzu'1_lb : (1 - ε_col) * x 2 / 3 ≤ z u'₁ := by
        linarith [hx'.1]
      have hzu'2_lb : (1 - ε_col) * x 2 / 3 ≤ z u'₂ := hlb_₂
      by_cases hv1 : u'₁ = u₁
      · have hv2 : u'₂ ≠ u₁ := fun h => hu'₁₂ (hv1.trans h.symm)
        have hlt_v2 : z u'₂ < (1 - ε_col) * x 2 / 3 := by
          by_cases hv2' : u'₂ = u₂
          · rw [hv2']; exact hub_₁
          · rw [hOther₁ u'₂ hu'2_X hu'₂ hv2 hv2']; nlinarith
        linarith
      · have hlt_v1 : z u'₁ < (1 - ε_col) * x 2 / 3 := by
          by_cases hv1' : u'₁ = u₂
          · rw [hv1']; exact hub_₁
          · rw [hOther₁ u'₁ hu'1_X hu'₁ hv1 hv1']; nlinarith
        linarith
    · 
      have hlt1 : x 1 < x 2 := lt_of_not_ge hc1
      have hlt2 : x' 1 < x' 2 := lt_of_not_ge hc2
      obtain ⟨hlb_₁, _, _⟩ := hB2_₁ hlt1
      obtain ⟨_, _, hub_₂⟩ := hB2_₂ hlt2
      have hu1_eq : u₁ = u'₁ := by
        by_contra hne
        have hlt_u1 : z u₁ < (1 - ε_col) * x 2 / 3 := by
          by_cases hv1' : u₁ = u'₂
          · rw [hEval_eq, hv1', ← hτ_same]; exact hub_₂
          · have hz0 : z u₁ = 0 := by
              rw [hEval_eq]; exact hOther₂ u₁ hu1_X hu₁ hne hv1'
            rw [hz0]; nlinarith
        linarith
      subst u'₁
      rw [← hEval_eq] at hDiff₂
      have hsum01 : x 0 + x 1 = x' 0 + x' 1 := by linarith [hDiff₁, hDiff₂]
      let rh := rimHalfOf {u', u₁} {u', u₁, u₂}
      let rh' := rimHalfOf {u', u₁} {u', u₁, u'₂}
      have hz1_b2 : z =
          (1 - x 0 - x 1) • (Pi.single u' (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter (K_sd.n + X₀_sd.card) {u', u₁} +
          x 2 • fc1cInterpChain (rh.map (cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col)) (x 1 / x 2) := by
        rw [hz_def]
        dsimp only [cut2shSectorPrismEval]
        rw [if_neg hc1, if_pos hOut₁]
      have hz2_b2 : z' =
          (1 - x 0 - x 1) • (Pi.single u' (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
          (x 0 + x 1 - x 2) • simpBarycenter (K_sd.n + X₀_sd.card) {u', u₁} +
          x 2 • fc1cInterpChain (rh'.map (cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col)) (x' 1 / x 2) := by
        rw [hz'_def]
        dsimp only [cut2shSectorPrismEval]
        rw [if_neg hc2, if_pos hOut₂, hτ_same]
        have hc_a : 1 - x' 0 - x' 1 = 1 - x 0 - x 1 := by linarith
        have hc_b : x' 0 + x' 1 - x 2 = x 0 + x 1 - x 2 := by linarith
        rw [hc_a, hc_b]
      have hSmul_eq :
          x 2 • fc1cInterpChain (rh.map (cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col)) (x 1 / x 2) =
          x 2 • fc1cInterpChain (rh'.map (cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col)) (x' 1 / x 2) :=
        add_left_cancel (by rw [← hz1_b2, hEval_eq, hz2_b2])
      have hInterp_rb :
          fc1cInterpChain (rh.map (cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col)) (x 1 / x 2) =
          fc1cInterpChain (rh'.map (cut2shWeightedBary (K_sd.n + X₀_sd.card) X_opp ε_col)) (x' 1 / x 2) :=
        (smul_right_inj (ne_of_gt hx2_pos)).mp hSmul_eq
      let s₁ := x 1 / x 2
      let s₂ := x' 1 / x 2
      have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx.2.1 (le_of_lt hx2_pos), le_of_lt ((div_lt_one hx2_pos).mpr hlt1)⟩
      have hs₂_mem : s₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx'.2.1 (le_of_lt hx2_pos),
         le_of_lt ((div_lt_one hx2_pos).mpr (by linarith [hlt2, hτ_same]))⟩
      obtain ⟨hrh_len, _, hrh_s, _, _, _, _⟩ := hRim_walk u' hu' u₁ u₂ hu₁ hu₂ hu₁₂ hf'
      obtain ⟨hrh'_len, _, hrh'_s, _, _, _, _⟩ := hRim_walk u' hu' u₁ u'₂ hu₁ hu'₂ hu'₁₂ hf''
      have hs_mem₁ : ∀ s ∈ rh, s ∈ fc1cSdFinset M_split := fun s hs => (hrh_s s hs).1
      have hs_mem₂ : ∀ s ∈ rh', s ∈ fc1cSdFinset M_split := fun s hs => (hrh'_s s hs).1
      obtain ⟨hw_inj₁, hw_sq₁, hw_eval₁, _⟩ := hSecProp u' hu' u₁ u₂ hu₁ hu₂ hu₁₂ hf'
      obtain ⟨_, hw_sq₂, hw_eval₂, _⟩ := hSecProp u' hu' u₁ u'₂ hu₁ hu'₂ hu'₁₂ hf''
      obtain ⟨hΦ_inj, hΦ_maps, _, hL_inj, _⟩ := hLidProp u' hu'
      have hInterp_rb_M :
          fc1cInterpChain (rh.map (cut2shWeightedBary M_split.n X_opp ε_col)) (x 1 / x 2) =
          fc1cInterpChain (rh'.map (cut2shWeightedBary M_split.n X_opp ε_col)) (x' 1 / x 2) :=
        hInterp_rb
      have hLbary_eq :
          L_bary (Φ_of u' (w_arc_of u' u₁ u₂ s₁)) = L_bary (Φ_of u' (w_arc_of u' u₁ u'₂ s₂)) := by
        have h1 := (hLbary_interp rh hs_mem₁ s₁ hrh_len).trans
          (congrArg L_bary (hw_eval₁ hs_mem₁ s₁ hs₁_mem).symm)
        have h2 := (hLbary_interp rh' hs_mem₂ s₂ hrh'_len).trans
          (congrArg L_bary (hw_eval₂ hs_mem₂ s₂ hs₂_mem).symm)
        exact h1.symm.trans (hInterp_rb_M.trans h2)
      have hΦ_eq : Φ_of u' (w_arc_of u' u₁ u₂ s₁) = Φ_of u' (w_arc_of u' u₁ u'₂ s₂) :=
        hL_inj (hΦ_maps (hw_sq₁ s₁ hs₁_mem).1) (hΦ_maps (hw_sq₂ s₂ hs₂_mem).1) hLbary_eq
      by_cases hu2_eq : u₂ = u'₂
      · subst u'₂
        have hw_eq : w_arc_of u' u₁ u₂ s₁ = w_arc_of u' u₁ u₂ s₂ :=
          hΦ_inj (hw_sq₁ s₁ hs₁_mem).1 (hw_sq₁ s₂ hs₂_mem).1 hΦ_eq
        have hs_eq : s₁ = s₂ := hw_inj₁ hs₁_mem hs₂_mem hw_eq
        have hx1_eq : x 1 = x' 1 := by
          have h := congrArg (· * x 2) hs_eq
          dsimp [s₁, s₂] at h
          rwa [div_mul_cancel₀ _ (ne_of_gt hx2_pos),
               div_mul_cancel₀ _ (ne_of_gt hx2_pos)] at h
        have hx0_eq : x 0 = x' 0 := by linarith
        rw [← hz₁_recon, ← hz₂_recon, hx0_eq, hx1_eq]
      · have hChEq := (hw_eval₁ hs_mem₁ s₁ hs₁_mem).symm.trans
          (hΦ_eq.trans (hw_eval₂ hs_mem₂ s₂ hs₂_mem))
        obtain ⟨hs₁_z, hs₂_z⟩ :=
          (hApplyS1 u₁ u₂ u₁ u'₂ hu₁ hu₂ hu₁₂ hf' hu₁ hu'₂ hu'₁₂ hf''
            hs_mem₁ hs_mem₂ s₁ s₂ hs₁_mem hs₂_mem hChEq).2.2 rfl hu2_eq
        have hx1_z : x 1 = 0 := by
          have h := congrArg (· * x 2) hs₁_z
          dsimp [s₁] at h
          simpa [div_mul_cancel₀ _ (ne_of_gt hx2_pos)] using h
        have hx'1_z : x' 1 = 0 := by
          have h := congrArg (· * x 2) hs₂_z
          dsimp [s₂] at h
          simpa [div_mul_cancel₀ _ (ne_of_gt hx2_pos)] using h
        have hx0_eq : x 0 = x' 0 := by linarith
        rw [← hz₁_recon, ← hz₂_recon]
        simp only [hx1_z, hx'1_z, zero_smul, add_zero, sub_zero, hx0_eq]
  · 
    have hSep_out := (hOuterAnatomy u' hu' u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx hx2_pos hOut₁).2.2.1
    have hSep_in := (hInnerCone u' hu' u'₁ u'₂ hu'₁ hu'₂ hu'₁₂ hf'' x' hx' hIn₂).2.2.2.2.2
      u₁ hu1_X u₂ hu2_X hu₁ hu₂ hu₁₂
    dsimp only at hSep_out hSep_in
    rw [← hEval_eq, hx'2, ← hx2] at hSep_in
    linarith
  · 
    have hSep_in := (hInnerCone u' hu' u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx hIn₁).2.2.2.2.2
      u'₁ hu'1_X u'₂ hu'2_X hu'₁ hu'₂ hu'₁₂
    have hSep_out := (hOuterAnatomy u' hu' u'₁ u'₂ hu'₁ hu'₂ hu'₁₂ hf'' x' hx' hx'2_pos hOut₂).2.2.1
    dsimp only at hSep_in hSep_out
    rw [hEval_eq, hx2, ← hx'2] at hSep_in
    linarith
  · 
    obtain ⟨_, hw_norm₁, hp_sq₁, hz_in₁, _, _⟩ :=
      hInnerCone u' hu' u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx hIn₁
    obtain ⟨_, hw_norm₂, hp_sq₂, hz_in₂, _, _⟩ :=
      hInnerCone u' hu' u'₁ u'₂ hu'₁ hu'₂ hu'₁₂ hf'' x' hx' hIn₂
    obtain ⟨hΦ_inj, hΦ_maps, _, hL_inj, _⟩ := hLidProp u' hu'
    have hτ_same : x' 2 = x 2 := hx'2.trans hx2.symm
    let g := x 0 + x 1
    let g' := x' 0 + x' 1
    let w₁ : ℝ × ℝ := if g ≤ 0 then (0, 0) else g • w_arc_of u' u₁ u₂ (x 1 / g)
    let w₂ : ℝ × ℝ := if g' ≤ 0 then (0, 0) else g' • w_arc_of u' u'₁ u'₂ (x' 1 / g')
    let p₁ : ℝ × ℝ := (1 / x 2) • w₁
    let p₂ : ℝ × ℝ := (1 / x' 2) • w₂
    have hSmul_L :
        x 2 • (fun i : Fin (K_sd.n + X₀_sd.card) => L_bary (Φ_of u' p₁) i) =
        x 2 • (fun i : Fin (K_sd.n + X₀_sd.card) => L_bary (Φ_of u' p₂) i) := by
      have h_eq :
          (1 - x 2) • (Pi.single u' (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
            x 2 • (fun i : Fin (K_sd.n + X₀_sd.card) => L_bary (Φ_of u' p₁) i) =
          (1 - x 2) • (Pi.single u' (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
            x 2 • (fun i : Fin (K_sd.n + X₀_sd.card) => L_bary (Φ_of u' p₂) i) := by
        calc _ = cut2shSectorPrismEval X_opp ε_col u' u₁ u₂ (rimHalfOf {u', u₁} {u', u₁, u₂})
                   (fun p => L_bary (Φ_of u' p)) (w_arc_of u' u₁ u₂) x := hz_in₁.symm
          _ = cut2shSectorPrismEval X_opp ε_col u' u'₁ u'₂ (rimHalfOf {u', u'₁} {u', u'₁, u'₂})
                (fun p => L_bary (Φ_of u' p)) (w_arc_of u' u'₁ u'₂) x' := hEval_eq
          _ = (1 - x' 2) • (Pi.single u' (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) +
                x' 2 • (fun i : Fin (K_sd.n + X₀_sd.card) => L_bary (Φ_of u' p₂) i) := hz_in₂
          _ = _ := by rw [hτ_same]
      exact add_left_cancel h_eq
    have hL_eq : L_bary (Φ_of u' p₁) = L_bary (Φ_of u' p₂) := by
      ext j
      exact congrFun ((smul_right_inj (ne_of_gt hx2_pos)).mp hSmul_L) j
    have hΦ_eq : Φ_of u' p₁ = Φ_of u' p₂ :=
      hL_inj (hΦ_maps hp_sq₁) (hΦ_maps hp_sq₂) hL_eq
    have hp_eq : p₁ = p₂ := hΦ_inj hp_sq₁ hp_sq₂ hΦ_eq
    have hw_eq : w₁ = w₂ := by
      have h := congrArg (fun q : ℝ × ℝ => x 2 • q) hp_eq
      dsimp only [p₁, p₂] at h
      rw [hτ_same] at h
      simpa [smul_smul, mul_inv_cancel₀ (ne_of_gt hx2_pos)] using h
    have hg_eq : g = g' := by
      calc g = max (|w₁.1|) (|w₁.2|) := hw_norm₁.symm
        _ = max (|w₂.1|) (|w₂.2|) := by rw [hw_eq]
        _ = g' := hw_norm₂
    have hg0 : 0 ≤ g := add_nonneg hx.1 hx.2.1
    rcases eq_or_lt_of_le hg0 with hg_zero | hg_pos
    · have hx0_z : x 0 = 0 := by dsimp [g] at hg_zero; linarith [hx.1, hx.2.1]
      have hx1_z : x 1 = 0 := by dsimp [g] at hg_zero; linarith [hx.1, hx.2.1]
      have hx'0_z : x' 0 = 0 := by dsimp [g, g'] at hg_eq hg_zero; linarith [hx'.1, hx'.2.1]
      have hx'1_z : x' 1 = 0 := by dsimp [g, g'] at hg_eq hg_zero; linarith [hx'.1, hx'.2.1]
      rw [← hz₁_recon, ← hz₂_recon]
      simp only [hx0_z, hx1_z, hx'0_z, hx'1_z, zero_smul, add_zero]
    · have hg_not_le : ¬ (g ≤ 0) := not_le.mpr hg_pos
      have hg'_not_le : ¬ (g' ≤ 0) := by rw [← hg_eq]; exact hg_not_le
      have hwa_smul : g • w_arc_of u' u₁ u₂ (x 1 / g) = g • w_arc_of u' u'₁ u'₂ (x' 1 / g) := by
        have h := hw_eq
        dsimp only [w₁, w₂] at h
        rw [if_neg hg_not_le, if_neg hg'_not_le, ← hg_eq] at h
        exact h
      have hwa_eq : w_arc_of u' u₁ u₂ (x 1 / g) = w_arc_of u' u'₁ u'₂ (x' 1 / g) :=
        (smul_right_inj (ne_of_gt hg_pos)).mp hwa_smul
      let s₁ := x 1 / g
      let s₂ := x' 1 / g
      have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx.2.1 (le_of_lt hg_pos),
         (div_le_one hg_pos).mpr (by dsimp [g]; linarith [hx.1])⟩
      have hs₂_mem : s₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx'.2.1 (le_of_lt hg_pos),
         (div_le_one hg_pos).mpr (by dsimp [g, g'] at hg_eq ⊢; linarith [hx'.1])⟩
      obtain ⟨_, _, hrh_s, _, _, _, _⟩ := hRim_walk u' hu' u₁ u₂ hu₁ hu₂ hu₁₂ hf'
      obtain ⟨_, _, hrh'_s, _, _, _, _⟩ := hRim_walk u' hu' u'₁ u'₂ hu'₁ hu'₂ hu'₁₂ hf''
      have hs_mem₁ : ∀ s ∈ rimHalfOf {u', u₁} {u', u₁, u₂}, s ∈ fc1cSdFinset M_split :=
        fun s hs => (hrh_s s hs).1
      have hs_mem₂ : ∀ s ∈ rimHalfOf {u', u'₁} {u', u'₁, u'₂}, s ∈ fc1cSdFinset M_split :=
        fun s hs => (hrh'_s s hs).1
      obtain ⟨hw_inj₁, _, hw_eval₁, _⟩ := hSecProp u' hu' u₁ u₂ hu₁ hu₂ hu₁₂ hf'
      obtain ⟨_, _, hw_eval₂, _⟩ := hSecProp u' hu' u'₁ u'₂ hu'₁ hu'₂ hu'₁₂ hf''
      have hChEq := (hw_eval₁ hs_mem₁ s₁ hs₁_mem).symm.trans
        ((congrArg (Φ_of u') hwa_eq).trans (hw_eval₂ hs_mem₂ s₂ hs₂_mem))
      obtain ⟨hS1_1, hS1_2, hS1_3⟩ :=
        hApplyS1 u₁ u₂ u'₁ u'₂ hu₁ hu₂ hu₁₂ hf' hu'₁ hu'₂ hu'₁₂ hf''
          hs_mem₁ hs_mem₂ s₁ s₂ hs₁_mem hs₂_mem hChEq
      rcases lt_or_eq_of_le hs₁_mem.2 with hs₁_lt1 | hs₁_eq1
      · have hu1_eq : u₁ = u'₁ := hS1_2 hs₁_lt1
        subst u'₁
        by_cases hu2_eq : u₂ = u'₂
        · subst u'₂
          have hs_eq : s₁ = s₂ := hw_inj₁ hs₁_mem hs₂_mem hwa_eq
          have hx1_eq : x 1 = x' 1 := by
            have h := congrArg (· * g) hs_eq
            dsimp [s₁, s₂] at h
            rwa [div_mul_cancel₀ _ (ne_of_gt hg_pos),
                 div_mul_cancel₀ _ (ne_of_gt hg_pos)] at h
          have hx0_eq : x 0 = x' 0 := by dsimp [g, g'] at hg_eq; linarith
          rw [← hz₁_recon, ← hz₂_recon, hx0_eq, hx1_eq]
        · obtain ⟨hs₁_z, hs₂_z⟩ := hS1_3 rfl hu2_eq
          have hx1_z : x 1 = 0 := by
            have h := congrArg (· * g) hs₁_z
            dsimp [s₁] at h
            simpa [div_mul_cancel₀ _ (ne_of_gt hg_pos)] using h
          have hx'1_z : x' 1 = 0 := by
            have h := congrArg (· * g) hs₂_z
            dsimp [s₂] at h
            simpa [div_mul_cancel₀ _ (ne_of_gt hg_pos)] using h
          have hx0_eq : x 0 = x' 0 := by dsimp [g, g'] at hg_eq; linarith
          rw [← hz₁_recon, ← hz₂_recon]
          simp only [hx1_z, hx'1_z, zero_smul, add_zero, sub_zero, hx0_eq]
      · obtain ⟨hs₂_eq1, hf_eq⟩ := hS1_1 hs₁_eq1
        have hx1_g : x 1 = g := by
          have h := congrArg (· * g) hs₁_eq1
          dsimp [s₁] at h
          simpa [div_mul_cancel₀ _ (ne_of_gt hg_pos)] using h
        have hx'1_g : x' 1 = g := by
          have h := congrArg (· * g) hs₂_eq1
          dsimp [s₂] at h
          simpa [div_mul_cancel₀ _ (ne_of_gt hg_pos)] using h
        have hx0_z : x 0 = 0 := by dsimp [g] at hx1_g; linarith
        have hx'0_z : x' 0 = 0 := by dsimp [g, g'] at hg_eq hx'1_g; linarith
        rw [← hz₁_recon, ← hz₂_recon]
        simp only [hx0_z, hx'0_z, zero_smul, add_zero, sub_zero, hx1_g, hx'1_g, hf_eq]

