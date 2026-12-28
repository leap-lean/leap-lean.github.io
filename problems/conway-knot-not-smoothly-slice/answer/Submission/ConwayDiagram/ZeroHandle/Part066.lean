import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01
import Submission.ConwayDiagram.ZeroHandle.Part065

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pss_mid_vertex_linear_ktet_bij : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (j : Fin 4),
      (zhTetFinset t₀).card = 4 →
      let M₀ := pssCombMan W₁₁ t₀
      let v : Fin M₀.n := pssVertMid W₁₁.n j
      let K_tet := polyCellSet (tetCell pssModelTet3)
      ∃ (pos_Mj : Fin M₀.n → R3)
        (es_Mj : Fin M₀.n → PSSPAExpr 4),
        let L_Mj : (Fin M₀.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_Mj
        let Ψ_Mj : (Fin 4 → ℝ) → (Fin M₀.n → ℝ) := fun b i => pssEvalPAExpr (es_Mj i) b
        pos_Mj v = 0 ∧
        (∀ τ ∈ M₀.tets, v ∈ zhTetFinset τ →
          0 < tetDet (pos_Mj τ.1, pos_Mj τ.2.1, pos_Mj τ.2.2.1, pos_Mj τ.2.2.2) ∧
          pos_Mj τ.1 ∈ K_tet ∧
          pos_Mj τ.2.1 ∈ K_tet ∧
          pos_Mj τ.2.2.1 ∈ K_tet ∧
          pos_Mj τ.2.2.2 ∈ K_tet) ∧
        (∀ w ∈ M₀.closedStar v,
          ∃ b : Fin 4 → ℝ,
            (∀ q : Fin 4, 0 ≤ b q) ∧
            ∑ q : Fin 4, b q = 1 ∧
            L_Mj w = pssTetEval pssModelTet3 b ∧
            Ψ_Mj b = w ∧
            (w v = 0 ↔ ∃ q : Fin 4, b q = 0)) ∧
        (∀ b : Fin 4 → ℝ,
          (∀ q : Fin 4, 0 ≤ b q) →
          ∑ q : Fin 4, b q = 1 →
          Ψ_Mj b ∈ M₀.closedStar v ∧
          L_Mj (Ψ_Mj b) = pssTetEval pssModelTet3 b ∧
          ((Ψ_Mj b) v = 0 ↔ ∃ q : Fin 4, b q = 0)) :=
by
  classical
  have hInTet4 : ∀ {m : ℕ} (x : Fin m) (q : Fin m × Fin m × Fin m × Fin m),
      x ∈ zhTetFinset q ↔ pssMidInTet4 x q = true := by
    intro m x q
    simp [zhTetFinset, pssMidInTet4, or_assoc]

  have hSameTet4 : ∀ {m : ℕ} (q1 q2 : Fin m × Fin m × Fin m × Fin m),
      pssMidSameTet4 q1 q2 = true → zhTetFinset q1 = zhTetFinset q2 := by
    intro m q1 q2 h
    simp only [pssMidSameTet4, Bool.and_eq_true, ← hInTet4] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    ext x
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
    · rintro (rfl | rfl | rfl | rfl) <;> assumption

  have hMemFin4 : ∀ q : Fin 4, q ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
    intro q; fin_cases q <;> simp
  have hMemFin9 : ∀ s : Fin 9, s ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)) := by
    intro s; fin_cases s <;> simp

  have hInjIdxB : (([0, 1, 2, 3] : List (Fin 4)).all fun j0 =>
      ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).all fun s1 =>
      ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).all fun s2 =>
        (pssMidEmbIdx j0 s1 != pssMidEmbIdx j0 s2) || (s1 == s2)) = true := rfl
  have hInjIdx : ∀ j0 : Fin 4, Function.Injective (pssMidEmbIdx j0) := by
    intro j0 s1 s2 hEq
    have h1 := List.all_eq_true.mp hInjIdxB j0 (hMemFin4 j0)
    have h2 := List.all_eq_true.mp h1 s1 (hMemFin9 s1)
    have h3 := List.all_eq_true.mp h2 s2 (hMemFin9 s2)
    simpa [hEq] using h3

  have hEmbIdx0B : (([0, 1, 2, 3] : List (Fin 4)).all fun j0 =>
      pssMidEmbIdx j0 0 == pssMidIdx12 j0) = true := rfl
  have hEmbIdx0 : ∀ j0 : Fin 4, pssMidEmbIdx j0 0 = pssMidIdx12 j0 := by
    intro j0
    simpa using List.all_eq_true.mp hEmbIdx0B j0 (hMemFin4 j0)

  have hShellIdxFwdB : (([0, 1, 2, 3] : List (Fin 4)).all fun j0 =>
      pssMidShell24Idx.all fun τ₁₂ =>
        !(pssMidInTet4 (pssMidIdx12 j0) τ₁₂) ||
        (pssMidOrientedTets9 j0).any (fun τ₉ =>
          τ₁₂ == pssMidMapTet4 (pssMidEmbIdx j0) τ₉)) = true := rfl
  have hShellIdxFwd : ∀ (j0 : Fin 4) (τ₁₂ : Fin 12 × Fin 12 × Fin 12 × Fin 12),
      τ₁₂ ∈ pssMidShell24Idx → pssMidIdx12 j0 ∈ zhTetFinset τ₁₂ →
      ∃ τ₉ ∈ pssMidOrientedTets9 j0, τ₁₂ = pssMidMapTet4 (pssMidEmbIdx j0) τ₉ := by
    intro j0 τ₁₂ hIn hMidIn
    have h1 := List.all_eq_true.mp hShellIdxFwdB j0 (hMemFin4 j0)
    have h2 := List.all_eq_true.mp h1 τ₁₂ hIn
    rw [hInTet4] at hMidIn
    simp only [hMidIn, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at h2
    exact h2

  have hShellIdxBwdB : (([0, 1, 2, 3] : List (Fin 4)).all fun j0 =>
      (pssMidOrientedTets9 j0).all fun τ₉ =>
        pssMidShell24Idx.contains (pssMidMapTet4 (pssMidEmbIdx j0) τ₉) &&
        pssMidInTet4 0 τ₉) = true := rfl
  have hShellIdxBwd : ∀ (j0 : Fin 4) (τ₉ : Fin 9 × Fin 9 × Fin 9 × Fin 9),
      τ₉ ∈ pssMidOrientedTets9 j0 →
      pssMidMapTet4 (pssMidEmbIdx j0) τ₉ ∈ pssMidShell24Idx ∧
        (0 : Fin 9) ∈ zhTetFinset τ₉ := by
    intro j0 τ₉ hIn
    have h1 := List.all_eq_true.mp hShellIdxBwdB j0 (hMemFin4 j0)
    have h2 := List.all_eq_true.mp h1 τ₉ hIn
    simp only [Bool.and_eq_true, List.contains_iff_mem, ← hInTet4] at h2
    exact h2

  have hTetToSimp9B : (([0, 1, 2, 3] : List (Fin 4)).all fun j0 =>
      (pssMidOrientedTets9 j0).all fun τ₉ =>
        pssMidSimplices9Tup.any (fun σ => pssMidSameTet4 τ₉ σ)) = true := rfl
  have hTetToSimp9 : ∀ (j0 : Fin 4) (τ₉ : Fin 9 × Fin 9 × Fin 9 × Fin 9),
      τ₉ ∈ pssMidOrientedTets9 j0 →
      ∃ σ ∈ pssMidSimplices9Tup, zhTetFinset τ₉ = zhTetFinset σ := by
    intro j0 τ₉ hIn
    have h1 := List.all_eq_true.mp hTetToSimp9B j0 (hMemFin4 j0)
    obtain ⟨σ, hσ_mem, hσ_eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1 τ₉ hIn)
    exact ⟨σ, hσ_mem, hSameTet4 τ₉ σ hσ_eq⟩

  have hSimp9ToTetB : (([0, 1, 2, 3] : List (Fin 4)).all fun j0 =>
      pssMidSimplices9Tup.all fun σ =>
        (pssMidOrientedTets9 j0).any (fun τ₉ => pssMidSameTet4 τ₉ σ)) = true := rfl
  have hSimp9ToTet : ∀ (j0 : Fin 4) (σ : Fin 9 × Fin 9 × Fin 9 × Fin 9),
      σ ∈ pssMidSimplices9Tup →
      ∃ τ₉ ∈ pssMidOrientedTets9 j0, zhTetFinset τ₉ = zhTetFinset σ := by
    intro j0 σ hIn
    have h1 := List.all_eq_true.mp hSimp9ToTetB j0 (hMemFin4 j0)
    obtain ⟨τ₉, hτ₉_mem, hτ₉_eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1 σ hIn)
    exact ⟨τ₉, hτ₉_mem, hSameTet4 τ₉ σ hτ₉_eq⟩

  have hSimpPropsB : (pssMidSimplices9Tup.all fun σ =>
      (!pssMidInTet4 5 σ && !pssMidInTet4 6 σ && !pssMidInTet4 7 σ && !pssMidInTet4 8 σ &&
        (!pssMidInTet4 2 σ || !pssMidInTet4 3 σ || !pssMidInTet4 4 σ)) ||
      (!pssMidInTet4 1 σ &&
       ((!pssMidInTet4 2 σ && !pssMidInTet4 6 σ) ||
        (!pssMidInTet4 3 σ && !pssMidInTet4 7 σ) ||
        (!pssMidInTet4 4 σ && !pssMidInTet4 8 σ)) &&
       ((!pssMidInTet4 2 σ && !pssMidInTet4 3 σ && !pssMidInTet4 4 σ) || !pssMidInTet4 5 σ) &&
       ((!pssMidInTet4 3 σ && !pssMidInTet4 4 σ) || (!pssMidInTet4 5 σ && !pssMidInTet4 6 σ)) &&
       (!pssMidInTet4 4 σ ||
        (!pssMidInTet4 5 σ && !pssMidInTet4 6 σ && !pssMidInTet4 7 σ)))) = true := rfl
  have hSimpProps : ∀ σ ∈ pssMidSimplices9Tup,
      let S := zhTetFinset σ
      ((5 : Fin 9) ∉ S ∧ (6 : Fin 9) ∉ S ∧ (7 : Fin 9) ∉ S ∧ (8 : Fin 9) ∉ S ∧
        ((2 : Fin 9) ∉ S ∨ (3 : Fin 9) ∉ S ∨ (4 : Fin 9) ∉ S)) ∨
      ((1 : Fin 9) ∉ S ∧
       (((2 : Fin 9) ∉ S ∧ (6 : Fin 9) ∉ S) ∨
        ((3 : Fin 9) ∉ S ∧ (7 : Fin 9) ∉ S) ∨
        ((4 : Fin 9) ∉ S ∧ (8 : Fin 9) ∉ S)) ∧
       (((2 : Fin 9) ∉ S ∧ (3 : Fin 9) ∉ S ∧ (4 : Fin 9) ∉ S) ∨ (5 : Fin 9) ∉ S) ∧
       (((3 : Fin 9) ∉ S ∧ (4 : Fin 9) ∉ S) ∨ ((5 : Fin 9) ∉ S ∧ (6 : Fin 9) ∉ S)) ∧
       ((4 : Fin 9) ∉ S ∨ ((5 : Fin 9) ∉ S ∧ (6 : Fin 9) ∉ S ∧ (7 : Fin 9) ∉ S))) := by
    intro σ hσ
    have hb := List.all_eq_true.mp hSimpPropsB σ hσ
    simp only [hInTet4, Bool.not_eq_true]
    simpa [Bool.or_eq_true, Bool.and_eq_true, and_assoc, or_assoc] using hb

  have hSimpCoverB :
      (([false, true] : List Bool).all fun b1 =>
       ([false, true] : List Bool).all fun b2 =>
       ([false, true] : List Bool).all fun b3 =>
       ([false, true] : List Bool).all fun b4 =>
       ([false, true] : List Bool).all fun b5 =>
       ([false, true] : List Bool).all fun b6 =>
       ([false, true] : List Bool).all fun b7 =>
       ([false, true] : List Bool).all fun b8 =>
        !((!b5 && !b6 && !b7 && !b8 && (!b2 || !b3 || !b4)) ||
          (!b1 && ((!b2 && !b6) || (!b3 && !b7) || (!b4 && !b8)) &&
           ((!b2 && !b3 && !b4) || !b5) &&
           ((!b3 && !b4) || (!b5 && !b6)) &&
           (!b4 || (!b5 && !b6 && !b7)))) ||
        pssMidSimplices9Tup.any (fun σ =>
          (pssMidInTet4 1 σ || !b1) && (pssMidInTet4 2 σ || !b2) &&
          (pssMidInTet4 3 σ || !b3) && (pssMidInTet4 4 σ || !b4) &&
          (pssMidInTet4 5 σ || !b5) && (pssMidInTet4 6 σ || !b6) &&
          (pssMidInTet4 7 σ || !b7) && (pssMidInTet4 8 σ || !b8) &&
          pssMidInTet4 0 σ)) = true := rfl

  have hPermLeft : ∀ (ev : Bool) (q : Fin 4), pssMidPermInv ev (pssMidPerm ev q) = q := by
    intro ev q; cases ev <;> fin_cases q <;> rfl
  have hPermRight : ∀ (ev : Bool) (q : Fin 4), pssMidPerm ev (pssMidPermInv ev q) = q := by
    intro ev q; cases ev <;> fin_cases q <;> rfl

  have hBary9Z_nnB : (([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).all fun s =>
      ([0, 1, 2, 3] : List (Fin 4)).all fun q => decide (0 ≤ pssMidBary9Z s q)) = true := rfl
  have hBary9Z_sumB : (([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).all fun s =>
      pssMidBary9Z s 0 + pssMidBary9Z s 1 + pssMidBary9Z s 2 + pssMidBary9Z s 3 == 12) = true := rfl
  have hSlotEvalZB : (([false, true] : List Bool).all fun ev =>
      ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).all fun s =>
        let p := pssMidSlotPosZ ev s
        let b := fun q => pssMidBary9Z s (pssMidPermInv ev q)
        (4 * p.1 == b 0 - b 1 + b 2 - b 3) &&
        (4 * p.2.1 == -b 0 - b 1 + b 2 + b 3) &&
        (4 * p.2.2 == -b 0 + b 1 + b 2 - b 3)) = true := rfl
  have hPosDetZB : (([0, 1, 2, 3] : List (Fin 4)).all fun j0 =>
      let ev := decide (j0.val % 2 = 0)
      (pssMidOrientedTets9 j0).all fun τ₉ =>
        decide (0 < pssMidTetDetZ (pssMidSlotPosZ ev τ₉.1) (pssMidSlotPosZ ev τ₉.2.1)
                            (pssMidSlotPosZ ev τ₉.2.2.1) (pssMidSlotPosZ ev τ₉.2.2.2))) = true := rfl

  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have sum9 : ∀ g : Fin 9 → ℝ,
      ∑ s : Fin 9, g s = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
    intro g
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
    rfl

  have hBary9_nn : ∀ (s : Fin 9) (q : Fin 4), 0 ≤ pssMidBary9 s q := by
    intro s q
    have h1 := List.all_eq_true.mp hBary9Z_nnB s (hMemFin9 s)
    have h2 : 0 ≤ pssMidBary9Z s q := of_decide_eq_true (List.all_eq_true.mp h1 q (hMemFin4 q))
    have h3 : (0 : ℝ) ≤ (pssMidBary9Z s q : ℝ) := by exact_mod_cast h2
    dsimp [pssMidBary9]; linarith

  have hBary9_sum : ∀ s : Fin 9, ∑ q : Fin 4, pssMidBary9 s q = 1 := by
    intro s
    have h1 : pssMidBary9Z s 0 + pssMidBary9Z s 1 + pssMidBary9Z s 2 + pssMidBary9Z s 3 = 12 := by
      simpa using List.all_eq_true.mp hBary9Z_sumB s (hMemFin9 s)
    have h2 : (pssMidBary9Z s 0 : ℝ) + (pssMidBary9Z s 1 : ℝ) +
        (pssMidBary9Z s 2 : ℝ) + (pssMidBary9Z s 3 : ℝ) = 12 := by
      exact_mod_cast h1
    rw [Fin.sum_univ_four]
    dsimp [pssMidBary9]; linarith

  have hSlotEval : ∀ (ev : Bool) (s : Fin 9),
      pssMidSlotPos ev s = pssTetEval pssModelTet3 (fun q => pssMidBary9 s (pssMidPermInv ev q)) := by
    intro ev s
    have hmemB : ev ∈ ([false, true] : List Bool) := by cases ev <;> simp
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hSlotEvalZB ev hmemB) s (hMemFin9 s)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨he0, he1⟩, he2⟩
    have hr0 : (4 : ℝ) * ((pssMidSlotPosZ ev s).1 : ℝ) =
        (pssMidBary9Z s (pssMidPermInv ev 0) : ℝ) - (pssMidBary9Z s (pssMidPermInv ev 1) : ℝ) +
        (pssMidBary9Z s (pssMidPermInv ev 2) : ℝ) - (pssMidBary9Z s (pssMidPermInv ev 3) : ℝ) := by
      exact_mod_cast he0
    have hr1 : (4 : ℝ) * ((pssMidSlotPosZ ev s).2.1 : ℝ) =
        -(pssMidBary9Z s (pssMidPermInv ev 0) : ℝ) - (pssMidBary9Z s (pssMidPermInv ev 1) : ℝ) +
        (pssMidBary9Z s (pssMidPermInv ev 2) : ℝ) + (pssMidBary9Z s (pssMidPermInv ev 3) : ℝ) := by
      exact_mod_cast he1
    have hr2 : (4 : ℝ) * ((pssMidSlotPosZ ev s).2.2 : ℝ) =
        -(pssMidBary9Z s (pssMidPermInv ev 0) : ℝ) + (pssMidBary9Z s (pssMidPermInv ev 1) : ℝ) +
        (pssMidBary9Z s (pssMidPermInv ev 2) : ℝ) - (pssMidBary9Z s (pssMidPermInv ev 3) : ℝ) := by
      exact_mod_cast he2
    apply hExtR3 <;>
      (dsimp only [pssMidSlotPos, pssTetEval, pssModelTet3, pssMidBary9];
       simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3];
       norm_num; linarith)

  have hDetBridge : ∀ (ev : Bool) (s0 s1 s2 s3 : Fin 9),
      tetDet (pssMidSlotPos ev s0, pssMidSlotPos ev s1, pssMidSlotPos ev s2, pssMidSlotPos ev s3) =
        (pssMidTetDetZ (pssMidSlotPosZ ev s0) (pssMidSlotPosZ ev s1)
          (pssMidSlotPosZ ev s2) (pssMidSlotPosZ ev s3) : ℝ) / 27 := by
    intro ev s0 s1 s2 s3
    dsimp only [tetDet, det3Vec, pssMidSlotPos, pssMidTetDetZ]
    simp only [PiLp.sub_apply, BraidClosure.mkR3]
    norm_num
    push_cast
    ring

  have hModelVertsInK :
      pssModelTet3.1 ∈ polyCellSet (tetCell pssModelTet3) ∧
      pssModelTet3.2.1 ∈ polyCellSet (tetCell pssModelTet3) ∧
      pssModelTet3.2.2.1 ∈ polyCellSet (tetCell pssModelTet3) ∧
      pssModelTet3.2.2.2 ∈ polyCellSet (tetCell pssModelTet3) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (intro p hp;
       simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp;
       rcases hp with rfl | rfl | rfl | rfl <;>
         (dsimp only [pssModelTet3, tetNormal0, tetNormal1, tetNormal2, tetNormal3,
            tetDet, det3Vec, crossR3];
          repeat rw [hInnerR3];
          try {
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, BraidClosure.mkR3]
            norm_num
          }))

  have hTetEvalInK : ∀ b : Fin 4 → ℝ, (∀ q : Fin 4, 0 ≤ b q) → ∑ q : Fin 4, b q = 1 →
      pssTetEval pssModelTet3 b ∈ polyCellSet (tetCell pssModelTet3) := by
    intro b hb_nn hb_sum p hp
    have hbs : b 0 + b 1 + b 2 + b 3 = 1 := by simpa [Fin.sum_univ_four] using hb_sum
    calc inner ℝ p.1 (pssTetEval pssModelTet3 b)
        = b 0 * inner ℝ p.1 pssModelTet3.1 + b 1 * inner ℝ p.1 pssModelTet3.2.1 +
          b 2 * inner ℝ p.1 pssModelTet3.2.2.1 + b 3 * inner ℝ p.1 pssModelTet3.2.2.2 := by
            dsimp only [pssTetEval]
            simp only [inner_add_right, inner_smul_right]
      _ ≤ b 0 * p.2 + b 1 * p.2 + b 2 * p.2 + b 3 * p.2 :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left (hModelVertsInK.1 p hp) (hb_nn 0))
              (mul_le_mul_of_nonneg_left (hModelVertsInK.2.1 p hp) (hb_nn 1)))
              (mul_le_mul_of_nonneg_left (hModelVertsInK.2.2.1 p hp) (hb_nn 2)))
              (mul_le_mul_of_nonneg_left (hModelVertsInK.2.2.2 p hp) (hb_nn 3))
      _ = (b 0 + b 1 + b 2 + b 3) * p.2 := by ring
      _ = p.2 := by rw [hbs, one_mul]

  have hSlotInK : ∀ (ev : Bool) (s : Fin 9),
      pssMidSlotPos ev s ∈ polyCellSet (tetCell pssModelTet3) := by
    intro ev s
    rw [hSlotEval ev s]
    refine hTetEvalInK _ (fun q => hBary9_nn s (pssMidPermInv ev q)) ?_
    let eP : Fin 4 ≃ Fin 4 := ⟨pssMidPermInv ev, pssMidPerm ev, hPermRight ev, hPermLeft ev⟩
    rw [show (∑ q : Fin 4, pssMidBary9 s (pssMidPermInv ev q)) =
        ∑ q : Fin 4, pssMidBary9 s (eP q) from rfl,
      Equiv.sum_comp eP]
    exact hBary9_sum s

  have hEvalMidExpr9 : ∀ (σ : Fin 4 → Fin 4) (s : Fin 9) (b : Fin 4 → ℝ),
      pssEvalPAExpr (pssMidExpr9 σ s) b = pssMidPsi9 (b ∘ σ) s := by
    intro σ s b
    fin_cases s <;> rfl

  have hPsi9Unfold : ∀ f : Fin 4 → ℝ,
      let m₀ : ℝ := min (min (f 0) (f 1)) (min (f 2) (f 3))
      let u₀ : ℝ := f 0 - m₀
      let u₁ : ℝ := f 1 - m₀
      let u₂ : ℝ := f 2 - m₀
      let mc : ℝ := min u₀ (min u₁ u₂)
      let c  : ℝ := 3 * mc
      let z₀ : ℝ := u₀ - mc
      let z₁ : ℝ := u₁ - mc
      let z₂ : ℝ := u₂ - mc
      let w₄ : ℝ := max 0 (z₂ - c)
      let w₃ : ℝ := min z₁ (max 0 (z₁ + z₂ - c))
      let w₂ : ℝ := min z₀ (max 0 (z₀ + (z₁ + z₂) - c))
      let w₅ : ℝ := max 0 (c - (z₀ + (z₁ + z₂)))
      pssMidPsi9 f 0 = 4 * m₀ ∧
      pssMidPsi9 f 1 = f 3 - m₀ ∧
      pssMidPsi9 f 2 = w₂ ∧
      pssMidPsi9 f 3 = w₃ ∧
      pssMidPsi9 f 4 = w₄ ∧
      pssMidPsi9 f 5 = w₅ ∧
      pssMidPsi9 f 6 = 2 * (z₀ - w₂) ∧
      pssMidPsi9 f 7 = 2 * (z₁ - w₃) ∧
      pssMidPsi9 f 8 = 2 * (z₂ - w₄) := by
    intro f
    have hFin9Val : (0 : Fin 9).val = 0 ∧ (1 : Fin 9).val = 1 ∧ (2 : Fin 9).val = 2 ∧
        (3 : Fin 9).val = 3 ∧ (4 : Fin 9).val = 4 ∧ (5 : Fin 9).val = 5 ∧
        (6 : Fin 9).val = 6 ∧ (7 : Fin 9).val = 7 ∧ (8 : Fin 9).val = 8 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hSub1 : ∀ x y : ℝ, x + (-1 : ℝ) * y = x - y := fun x y => by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [pssMidPsi9, pssMidExpr9, hFin9Val, pssEvalPAExpr, id_eq, hSub1]

  have hTel : ∀ A z : ℝ, 0 ≤ z → min z (max 0 (A + z)) = max 0 (A + z) - max 0 A := by
    intro A z hz
    rcases le_total 0 A with hA | hA
    · rw [max_eq_right hA, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_left hA]
      rcases le_total 0 (A + z) with hAz | hAz
      · rw [max_eq_right hAz, min_eq_right (by linarith)]
        ring
      · rw [max_eq_left hAz, min_eq_right hz]
        ring

  have hMaxDiff : ∀ X : ℝ, max (0 : ℝ) X - max 0 (-X) = X := by
    intro X
    rcases le_total 0 X with hX | hX
    · rw [max_eq_right hX, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hX, max_eq_right (by linarith)]; ring

  
  have hRightInv9 : ∀ f : Fin 4 → ℝ,
      (∀ q : Fin 4, 0 ≤ f q) → ∑ q : Fin 4, f q = 1 →
      (∃ σ ∈ pssMidSimplices9Tup, pssMidPsi9 f ∈ zhSimplexCarrier 9 (zhTetFinset σ)) ∧
      pssMidEvalBary9 (pssMidPsi9 f) = f ∧
      (pssMidPsi9 f 0 = 0 ↔ ∃ q : Fin 4, f q = 0) := by
    intro f hf_nn hf_sum
    have hfs : f 0 + f 1 + f 2 + f 3 = 1 := by simpa [Fin.sum_univ_four] using hf_sum
    have hf0 := hf_nn 0; have hf1 := hf_nn 1; have hf2 := hf_nn 2; have hf3 := hf_nn 3
    let m₀ : ℝ := min (min (f 0) (f 1)) (min (f 2) (f 3))
    let u₀ : ℝ := f 0 - m₀
    let u₁ : ℝ := f 1 - m₀
    let u₂ : ℝ := f 2 - m₀
    let mc : ℝ := min u₀ (min u₁ u₂)
    let c  : ℝ := 3 * mc
    let z₀ : ℝ := u₀ - mc
    let z₁ : ℝ := u₁ - mc
    let z₂ : ℝ := u₂ - mc
    let S₃ : ℝ := z₀ + z₁ + z₂
    let w₄ : ℝ := max 0 (z₂ - c)
    let w₃ : ℝ := min z₁ (max 0 (z₁ + z₂ - c))
    let w₂ : ℝ := min z₀ (max 0 (z₀ + (z₁ + z₂) - c))
    let w₅ : ℝ := max 0 (c - (z₀ + (z₁ + z₂)))
    let u := pssMidPsi9 f
    obtain ⟨hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩ := hPsi9Unfold f
    change u 0 = 4 * m₀ at hu0
    change u 1 = f 3 - m₀ at hu1
    change u 2 = w₂ at hu2
    change u 3 = w₃ at hu3
    change u 4 = w₄ at hu4
    change u 5 = w₅ at hu5
    change u 6 = 2 * (z₀ - w₂) at hu6
    change u 7 = 2 * (z₁ - w₃) at hu7
    change u 8 = 2 * (z₂ - w₄) at hu8

    have hm0_nn : 0 ≤ m₀ := le_min (le_min hf0 hf1) (le_min hf2 hf3)
    have hm0_le0 : m₀ ≤ f 0 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm0_le1 : m₀ ≤ f 1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm0_le2 : m₀ ≤ f 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm0_le3 : m₀ ≤ f 3 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hu0_nn : 0 ≤ u₀ := by dsimp [u₀]; linarith
    have hu1_nn : 0 ≤ u₁ := by dsimp [u₁]; linarith
    have hu2_nn : 0 ≤ u₂ := by dsimp [u₂]; linarith
    have hmc_nn : 0 ≤ mc := le_min hu0_nn (le_min hu1_nn hu2_nn)
    have hmc_le0 : mc ≤ u₀ := min_le_left _ _
    have hmc_le1 : mc ≤ u₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmc_le2 : mc ≤ u₂ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hc_nn : 0 ≤ c := by dsimp [c]; linarith
    have hz0_nn : 0 ≤ z₀ := by dsimp [z₀]; linarith
    have hz1_nn : 0 ≤ z₁ := by dsimp [z₁]; linarith
    have hz2_nn : 0 ≤ z₂ := by dsimp [z₂]; linarith
    have hw4_nn : 0 ≤ w₄ := le_max_left _ _
    have hw3_nn : 0 ≤ w₃ := le_min hz1_nn (le_max_left _ _)
    have hw2_nn : 0 ≤ w₂ := le_min hz0_nn (le_max_left _ _)
    have hw5_nn : 0 ≤ w₅ := le_max_left _ _
    have hw2_le : w₂ ≤ z₀ := min_le_left _ _
    have hw3_le : w₃ ≤ z₁ := min_le_left _ _
    have hw4_le : w₄ ≤ z₂ := max_le hz2_nn (by linarith)

    have hu_nn : ∀ s : Fin 9, 0 ≤ u s := by
      intro s
      fin_cases s
      · change 0 ≤ u 0; linarith
      · change 0 ≤ u 1; linarith
      · change 0 ≤ u 2; linarith
      · change 0 ≤ u 3; linarith
      · change 0 ≤ u 4; linarith
      · change 0 ≤ u 5; linarith
      · change 0 ≤ u 6; linarith
      · change 0 ≤ u 7; linarith
      · change 0 ≤ u 8; linarith

    have hw3_tel : w₃ = max 0 (z₁ + z₂ - c) - w₄ := by
      have h1 := hTel (z₂ - c) z₁ hz1_nn
      dsimp only [w₃, w₄]
      rw [show z₁ + z₂ - c = (z₂ - c) + z₁ by ring]
      exact h1
    have hw2_tel : w₂ = max 0 (S₃ - c) - max 0 (z₁ + z₂ - c) := by
      have h1 := hTel (z₁ + z₂ - c) z₀ hz0_nn
      dsimp only [w₂, S₃]
      rw [show z₀ + (z₁ + z₂) - c = (z₁ + z₂ - c) + z₀ by ring,
          show z₀ + z₁ + z₂ - c = (z₁ + z₂ - c) + z₀ by ring]
      exact h1
    have hw234 : w₂ + w₃ + w₄ = max 0 (S₃ - c) := by linarith
    have hw_diff : (w₂ + w₃ + w₄) - w₅ = S₃ - c := by
      rw [hw234]
      have h1 := hMaxDiff (S₃ - c)
      dsimp only [w₅, S₃] at h1 ⊢
      rw [show c - (z₀ + (z₁ + z₂)) = -(z₀ + z₁ + z₂ - c) by ring]
      exact h1
    have hS3_c : S₃ + c = (f 0 - m₀) + (f 1 - m₀) + (f 2 - m₀) := by
      dsimp only [S₃, z₀, z₁, z₂, c, u₀, u₁, u₂]; ring

    have hu_sum : ∑ s : Fin 9, u s = 1 := by
      rw [sum9, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      dsimp only [S₃] at hw_diff hS3_c
      linarith

    have hf_rec : pssMidEvalBary9 u = f := by
      ext q
      dsimp only [pssMidEvalBary9]
      rw [sum9, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      dsimp only [S₃] at hw_diff
      fin_cases q <;>
        (dsimp only [pssMidBary9, pssMidBary9Z]; norm_num;
         dsimp only [z₀, z₁, z₂, u₀, u₁, u₂, c] at hw_diff ⊢; linarith)

    have hu0_iff : u 0 = 0 ↔ ∃ q : Fin 4, f q = 0 := by
      rw [hu0]
      constructor
      · intro h4
        have hm0_z : m₀ = 0 := by linarith
        dsimp only [m₀] at hm0_z
        rcases min_eq_iff.mp hm0_z with ⟨hmin01, _⟩ | ⟨hmin23, _⟩
        · rcases min_eq_iff.mp hmin01 with ⟨h0, _⟩ | ⟨h1, _⟩
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · rcases min_eq_iff.mp hmin23 with ⟨h2, _⟩ | ⟨h3, _⟩
          · exact ⟨2, h2⟩
          · exact ⟨3, h3⟩
      · rintro ⟨q, hq⟩
        fin_cases q
        · change f 0 = 0 at hq; linarith
        · change f 1 = 0 at hq; linarith
        · change f 2 = 0 at hq; linarith
        · change f 3 = 0 at hq; linarith

    have hDisj :
        (u 5 = 0 ∧ u 6 = 0 ∧ u 7 = 0 ∧ u 8 = 0 ∧ (u 2 = 0 ∨ u 3 = 0 ∨ u 4 = 0)) ∨
        (u 1 = 0 ∧
         ((u 2 = 0 ∧ u 6 = 0) ∨ (u 3 = 0 ∧ u 7 = 0) ∨ (u 4 = 0 ∧ u 8 = 0)) ∧
         ((u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0) ∨ u 5 = 0) ∧
         ((u 3 = 0 ∧ u 4 = 0) ∨ (u 5 = 0 ∧ u 6 = 0)) ∧
         (u 4 = 0 ∨ (u 5 = 0 ∧ u 6 = 0 ∧ u 7 = 0))) := by
      have hm0_cases : (m₀ = f 0 ∨ m₀ = f 1 ∨ m₀ = f 2) ∨ m₀ = f 3 := by
        rcases min_eq_iff.mp (rfl : m₀ = min (min (f 0) (f 1)) (min (f 2) (f 3))) with
          ⟨h01, _⟩ | ⟨h23, _⟩
        · rcases min_eq_iff.mp h01 with ⟨h0, _⟩ | ⟨h1, _⟩
          · exact Or.inl (Or.inl h0.symm)
          · exact Or.inl (Or.inr (Or.inl h1.symm))
        · rcases min_eq_iff.mp h23 with ⟨h2, _⟩ | ⟨h3, _⟩
          · exact Or.inl (Or.inr (Or.inr h2.symm))
          · exact Or.inr h3.symm
      rcases hm0_cases with hA | hB
      · left
        have hu012_z : u₀ = 0 ∨ u₁ = 0 ∨ u₂ = 0 := by
          rcases hA with h0 | h1 | h2
          · exact Or.inl (by dsimp [u₀]; linarith)
          · exact Or.inr (Or.inl (by dsimp [u₁]; linarith))
          · exact Or.inr (Or.inr (by dsimp [u₂]; linarith))
        have hmc0 : mc = 0 := by
          rcases hu012_z with hz | hz | hz <;> linarith
        have hc0 : c = 0 := by dsimp [c]; linarith
        have hz_eq : z₀ = u₀ ∧ z₁ = u₁ ∧ z₂ = u₂ := ⟨by dsimp [z₀]; linarith,
          by dsimp [z₁]; linarith, by dsimp [z₂]; linarith⟩
        have hw4_eq : w₄ = z₂ := by
          dsimp [w₄]; rw [hc0, sub_zero]; exact max_eq_right hz2_nn
        have hw3_eq : w₃ = z₁ := by
          rw [hw3_tel, hw4_eq, hc0, sub_zero, max_eq_right (by linarith)]; ring
        have hw2_eq : w₂ = z₀ := by
          rw [hw2_tel, hc0, sub_zero, sub_zero, max_eq_right (by dsimp [S₃]; linarith),
            max_eq_right (by linarith)]
          dsimp [S₃]; ring
        have hw5_eq : w₅ = 0 := by
          dsimp [w₅]; exact max_eq_left (by linarith)
        refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
        rcases hu012_z with hz | hz | hz
        · exact Or.inl (by linarith [hz_eq.1])
        · exact Or.inr (Or.inl (by linarith [hz_eq.2.1]))
        · exact Or.inr (Or.inr (by linarith [hz_eq.2.2]))
      · right
        have hu1_0 : u 1 = 0 := by linarith
        have hPair : (u 2 = 0 ∧ u 6 = 0) ∨ (u 3 = 0 ∧ u 7 = 0) ∨ (u 4 = 0 ∧ u 8 = 0) := by
          rcases min_eq_iff.mp (rfl : mc = min u₀ (min u₁ u₂)) with ⟨h0, _⟩ | ⟨h12, _⟩
          · have hz0_0 : z₀ = 0 := by dsimp [z₀]; linarith
            exact Or.inl ⟨by linarith, by linarith⟩
          · rcases min_eq_iff.mp h12 with ⟨h1, _⟩ | ⟨h2, _⟩
            · have hz1_0 : z₁ = 0 := by dsimp [z₁]; linarith
              exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
            · have hz2_0 : z₂ = 0 := by dsimp [z₂]; linarith
              exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
        have hStep1 : (u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0) ∨ u 5 = 0 := by
          rcases le_total S₃ c with hle | hge
          · have hmax0 : max (0 : ℝ) (S₃ - c) = 0 := max_eq_left (by linarith)
            exact Or.inl ⟨by linarith, by linarith, by linarith⟩
          · have hmax0 : w₅ = 0 := max_eq_left (by dsimp [S₃] at hge; linarith)
            exact Or.inr (by linarith)
        have hStep2 : (u 3 = 0 ∧ u 4 = 0) ∨ (u 5 = 0 ∧ u 6 = 0) := by
          rcases le_total (z₁ + z₂) c with hle | hge
          · have hmax0 : max (0 : ℝ) (z₁ + z₂ - c) = 0 := max_eq_left (by linarith)
            exact Or.inl ⟨by linarith, by linarith⟩
          · have hw5_0 : w₅ = 0 := max_eq_left (by linarith)
            have hw2_z : w₂ = z₀ := by
              dsimp [w₂]
              rw [max_eq_right (by linarith)]
              exact min_eq_left (by linarith)
            exact Or.inr ⟨by linarith, by linarith⟩
        have hStep3 : u 4 = 0 ∨ (u 5 = 0 ∧ u 6 = 0 ∧ u 7 = 0) := by
          rcases le_total z₂ c with hle | hge
          · have hw4_0 : w₄ = 0 := max_eq_left (by linarith)
            exact Or.inl (by linarith)
          · have hw5_0 : w₅ = 0 := max_eq_left (by linarith)
            have hw2_z : w₂ = z₀ := by
              dsimp [w₂]; rw [max_eq_right (by linarith)]; exact min_eq_left (by linarith)
            have hw3_z : w₃ = z₁ := by
              dsimp [w₃]; rw [max_eq_right (by linarith)]; exact min_eq_left (by linarith)
            exact Or.inr ⟨by linarith, by linarith, by linarith⟩
        exact ⟨hu1_0, hPair, hStep1, hStep2, hStep3⟩

    have hSupp : ∃ σ ∈ pssMidSimplices9Tup, u ∈ zhSimplexCarrier 9 (zhTetFinset σ) := by
      let b1 := decide (u 1 ≠ 0); let b2 := decide (u 2 ≠ 0)
      let b3 := decide (u 3 ≠ 0); let b4 := decide (u 4 ≠ 0)
      let b5 := decide (u 5 ≠ 0); let b6 := decide (u 6 ≠ 0)
      let b7 := decide (u 7 ≠ 0); let b8 := decide (u 8 ≠ 0)
      have hm2 : ∀ b : Bool, b ∈ ([false, true] : List Bool) := fun b => by cases b <;> simp
      have hCover :=
        List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
            hSimpCoverB b1 (hm2 b1)) b2 (hm2 b2)) b3 (hm2 b3)) b4 (hm2 b4))
          b5 (hm2 b5)) b6 (hm2 b6)) b7 (hm2 b7)) b8 (hm2 b8)
      have hCondTrue :
          ((!b5 && !b6 && !b7 && !b8 && (!b2 || !b3 || !b4)) ||
           (!b1 && ((!b2 && !b6) || (!b3 && !b7) || (!b4 && !b8)) &&
            ((!b2 && !b3 && !b4) || !b5) &&
            ((!b3 && !b4) || (!b5 && !b6)) &&
            (!b4 || (!b5 && !b6 && !b7)))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          b1, b2, b3, b4, b5, b6, b7, b8, decide_eq_false_iff_not, not_not, and_assoc, or_assoc]
        exact hDisj
      simp only [hCondTrue, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at hCover
      obtain ⟨σ, hσ_mem, ⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc0⟩⟩ := hCover
      refine ⟨σ, hσ_mem, hu_nn, hu_sum, ?_⟩
      intro s hs_out
      have hInF : pssMidInTet4 s σ = false := by
        cases h : pssMidInTet4 s σ
        · rfl
        · exfalso; exact hs_out ((hInTet4 s σ).mpr h)
      fin_cases s
      · exfalso; exact Bool.false_ne_true (hInF.symm.trans hc0)
      · change pssMidInTet4 1 σ = false at hInF
        simp only [hInF, Bool.false_or, Bool.not_eq_true'] at hc1
        exact not_not.mp (of_decide_eq_false hc1)
      · change pssMidInTet4 2 σ = false at hInF
        simp only [hInF, Bool.false_or, Bool.not_eq_true'] at hc2
        exact not_not.mp (of_decide_eq_false hc2)
      · change pssMidInTet4 3 σ = false at hInF
        simp only [hInF, Bool.false_or, Bool.not_eq_true'] at hc3
        exact not_not.mp (of_decide_eq_false hc3)
      · change pssMidInTet4 4 σ = false at hInF
        simp only [hInF, Bool.false_or, Bool.not_eq_true'] at hc4
        exact not_not.mp (of_decide_eq_false hc4)
      · change pssMidInTet4 5 σ = false at hInF
        simp only [hInF, Bool.false_or, Bool.not_eq_true'] at hc5
        exact not_not.mp (of_decide_eq_false hc5)
      · change pssMidInTet4 6 σ = false at hInF
        simp only [hInF, Bool.false_or, Bool.not_eq_true'] at hc6
        exact not_not.mp (of_decide_eq_false hc6)
      · change pssMidInTet4 7 σ = false at hInF
        simp only [hInF, Bool.false_or, Bool.not_eq_true'] at hc7
        exact not_not.mp (of_decide_eq_false hc7)
      · change pssMidInTet4 8 σ = false at hInF
        simp only [hInF, Bool.false_or, Bool.not_eq_true'] at hc8
        exact not_not.mp (of_decide_eq_false hc8)

    exact ⟨hSupp, hf_rec, hu0_iff⟩

  
  have hLeftInv9 : ∀ σ ∈ pssMidSimplices9Tup, ∀ u ∈ zhSimplexCarrier 9 (zhTetFinset σ),
      let f : Fin 4 → ℝ := pssMidEvalBary9 u
      (∀ q : Fin 4, 0 ≤ f q) ∧
      ∑ q : Fin 4, f q = 1 ∧
      pssMidPsi9 f = u ∧
      (u 0 = 0 ↔ ∃ q : Fin 4, f q = 0) := by
    intro σ hσ u ⟨hu_nn, hu_sum, hu_supp⟩
    let f : Fin 4 → ℝ := pssMidEvalBary9 u
    have hf_nn : ∀ q : Fin 4, 0 ≤ f q := by
      intro q
      exact Finset.sum_nonneg fun s _ => mul_nonneg (hu_nn s) (hBary9_nn s q)
    have hf_sum : ∑ q : Fin 4, f q = 1 := by
      dsimp only [f, pssMidEvalBary9]
      rw [Finset.sum_comm]
      have h1 : ∀ s : Fin 9, ∑ q : Fin 4, u s * pssMidBary9 s q = u s := by
        intro s
        rw [← Finset.mul_sum, hBary9_sum s, mul_one]
      simp_rw [h1]
      exact hu_sum
    have hf_coords :
        f 0 = u 0 / 4 + u 2 + u 5 / 3 + 2 / 3 * u 6 + 1 / 6 * u 7 + 1 / 6 * u 8 ∧
        f 1 = u 0 / 4 + u 3 + u 5 / 3 + 1 / 6 * u 6 + 2 / 3 * u 7 + 1 / 6 * u 8 ∧
        f 2 = u 0 / 4 + u 4 + u 5 / 3 + 1 / 6 * u 6 + 1 / 6 * u 7 + 2 / 3 * u 8 ∧
        f 3 = u 0 / 4 + u 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (dsimp only [f, pssMidEvalBary9]; rw [sum9]; dsimp only [pssMidBary9, pssMidBary9Z];
         norm_num; ring)
    rcases hf_coords with ⟨hf0_c, hf1_c, hf2_c, hf3_c⟩
    have hu0 := hu_nn 0; have hu1 := hu_nn 1; have hu2 := hu_nn 2
    have hu3 := hu_nn 3; have hu4 := hu_nn 4; have hu5 := hu_nn 5
    have hu6 := hu_nn 6; have hu7 := hu_nn 7; have hu8 := hu_nn 8

    let m₀ : ℝ := min (min (f 0) (f 1)) (min (f 2) (f 3))
    let u₀ : ℝ := f 0 - m₀
    let u₁ : ℝ := f 1 - m₀
    let u₂ : ℝ := f 2 - m₀
    let mc : ℝ := min u₀ (min u₁ u₂)
    let c  : ℝ := 3 * mc
    let z₀ : ℝ := u₀ - mc
    let z₁ : ℝ := u₁ - mc
    let z₂ : ℝ := u₂ - mc
    let w₄ : ℝ := max 0 (z₂ - c)
    let w₃ : ℝ := min z₁ (max 0 (z₁ + z₂ - c))
    let w₂ : ℝ := min z₀ (max 0 (z₀ + (z₁ + z₂) - c))
    let w₅ : ℝ := max 0 (c - (z₀ + (z₁ + z₂)))
    let u' := pssMidPsi9 f
    obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := hPsi9Unfold f
    change u' 0 = 4 * m₀ at hp0
    change u' 1 = f 3 - m₀ at hp1
    change u' 2 = w₂ at hp2
    change u' 3 = w₃ at hp3
    change u' 4 = w₄ at hp4
    change u' 5 = w₅ at hp5
    change u' 6 = 2 * (z₀ - w₂) at hp6
    change u' 7 = 2 * (z₁ - w₃) at hp7
    change u' 8 = 2 * (z₂ - w₄) at hp8

    have hm0_ge : u 0 / 4 ≤ m₀ :=
      le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

    have hRec : u' = u := by
      rcases hSimpProps σ hσ with ⟨hn5, hn6, hn7, hn8, hn234⟩ |
        ⟨hn1, hPair, hStep1, hStep2, hStep3⟩
      · have hz5 := hu_supp 5 hn5; have hz6 := hu_supp 6 hn6
        have hz7 := hu_supp 7 hn7; have hz8 := hu_supp 8 hn8
        have hm0_le : m₀ ≤ u 0 / 4 := by
          rcases hn234 with hn2 | hn3 | hn4
          · have hz2 := hu_supp 2 hn2
            exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
          · have hz3 := hu_supp 3 hn3
            exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
          · have hz4 := hu_supp 4 hn4
            exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
        have hm0_eq : m₀ = u 0 / 4 := le_antisymm hm0_le hm0_ge
        have hu_abc : u₀ = u 2 ∧ u₁ = u 3 ∧ u₂ = u 4 :=
          ⟨by dsimp [u₀]; linarith, by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩
        have hmc_nn : 0 ≤ mc := le_min (by linarith [hu_abc.1])
          (le_min (by linarith [hu_abc.2.1]) (by linarith [hu_abc.2.2]))
        have hmc_le : mc ≤ 0 := by
          rcases hn234 with hn2 | hn3 | hn4
          · have hz2 := hu_supp 2 hn2
            exact le_trans (min_le_left _ _) (by linarith [hu_abc.1])
          · have hz3 := hu_supp 3 hn3
            exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith [hu_abc.2.1]))
          · have hz4 := hu_supp 4 hn4
            exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith [hu_abc.2.2]))
        have hmc_eq : mc = 0 := le_antisymm hmc_le hmc_nn
        have hc_eq : c = 0 := by dsimp [c]; linarith
        have hz_abc : z₀ = u 2 ∧ z₁ = u 3 ∧ z₂ = u 4 :=
          ⟨by dsimp [z₀]; linarith [hu_abc.1], by dsimp [z₁]; linarith [hu_abc.2.1],
           by dsimp [z₂]; linarith [hu_abc.2.2]⟩
        have hw4_eq : w₄ = u 4 := by
          dsimp [w₄]; rw [hz_abc.2.2, hc_eq, sub_zero]; exact max_eq_right hu4
        have hw3_eq : w₃ = u 3 := by
          dsimp [w₃]; rw [hz_abc.2.1, hz_abc.2.2, hc_eq, sub_zero, max_eq_right (by linarith)]
          exact min_eq_left (by linarith)
        have hw2_eq : w₂ = u 2 := by
          dsimp [w₂]
          rw [hz_abc.1, hz_abc.2.1, hz_abc.2.2, hc_eq, sub_zero, max_eq_right (by linarith)]
          exact min_eq_left (by linarith)
        have hw5_eq : w₅ = 0 := by
          dsimp [w₅]; exact max_eq_left (by linarith [hz_abc.1, hz_abc.2.1, hz_abc.2.2])
        ext s
        fin_cases s
        · change u' 0 = u 0; linarith
        · change u' 1 = u 1; linarith
        · change u' 2 = u 2; linarith
        · change u' 3 = u 3; linarith
        · change u' 4 = u 4; linarith
        · change u' 5 = u 5; linarith
        · change u' 6 = u 6; linarith [hz_abc.1]
        · change u' 7 = u 7; linarith [hz_abc.2.1]
        · change u' 8 = u 8; linarith [hz_abc.2.2]
      · have hz1 := hu_supp 1 hn1
        have hm0_le : m₀ ≤ u 0 / 4 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
        have hm0_eq : m₀ = u 0 / 4 := le_antisymm hm0_le hm0_ge
        let base : ℝ := u 5 / 3 + (u 6 + u 7 + u 8) / 6
        have hu_abc : u₀ = base + u 2 + u 6 / 2 ∧
            u₁ = base + u 3 + u 7 / 2 ∧
            u₂ = base + u 4 + u 8 / 2 :=
          ⟨by dsimp [u₀, base]; linarith, by dsimp [u₁, base]; linarith,
           by dsimp [u₂, base]; linarith⟩
        have hmc_ge : base ≤ mc := le_min (by linarith [hu_abc.1])
          (le_min (by linarith [hu_abc.2.1]) (by linarith [hu_abc.2.2]))
        have hmc_le : mc ≤ base := by
          rcases hPair with ⟨hn2, hn6⟩ | ⟨hn3, hn7⟩ | ⟨hn4, hn8⟩
          · have hz2 := hu_supp 2 hn2; have hz6 := hu_supp 6 hn6
            exact le_trans (min_le_left _ _) (by linarith [hu_abc.1])
          · have hz3 := hu_supp 3 hn3; have hz7 := hu_supp 7 hn7
            exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith [hu_abc.2.1]))
          · have hz4 := hu_supp 4 hn4; have hz8 := hu_supp 8 hn8
            exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith [hu_abc.2.2]))
        have hmc_eq : mc = base := le_antisymm hmc_le hmc_ge
        have hc_eq : c = u 5 + (u 6 + u 7 + u 8) / 2 := by dsimp [c, base] at hmc_eq ⊢; linarith
        have hz_abc : z₀ = u 2 + u 6 / 2 ∧ z₁ = u 3 + u 7 / 2 ∧ z₂ = u 4 + u 8 / 2 :=
          ⟨by dsimp [z₀]; linarith [hu_abc.1], by dsimp [z₁]; linarith [hu_abc.2.1],
           by dsimp [z₂]; linarith [hu_abc.2.2]⟩
        have hz0_nn : 0 ≤ z₀ := by linarith [hz_abc.1]
        have hz1_nn : 0 ≤ z₁ := by linarith [hz_abc.2.1]
        have hMax3 : max (0 : ℝ) (z₂ - c) = u 4 := by
          rcases hStep3 with hn4 | ⟨hn5, hn6, hn7⟩
          · have hz4 := hu_supp 4 hn4
            rw [max_eq_left (by linarith [hz_abc.2.2, hc_eq])]; linarith
          · have hz5 := hu_supp 5 hn5; have hz6 := hu_supp 6 hn6; have hz7 := hu_supp 7 hn7
            have hdiff : z₂ - c = u 4 := by linarith [hz_abc.2.2, hc_eq]
            rw [hdiff, max_eq_right hu4]
        have hMax2 : max (0 : ℝ) (z₁ + z₂ - c) = u 3 + u 4 := by
          rcases hStep2 with ⟨hn3, hn4⟩ | ⟨hn5, hn6⟩
          · have hz3 := hu_supp 3 hn3; have hz4 := hu_supp 4 hn4
            rw [max_eq_left (by linarith [hz_abc.2.1, hz_abc.2.2, hc_eq])]; linarith
          · have hz5 := hu_supp 5 hn5; have hz6 := hu_supp 6 hn6
            have hdiff : z₁ + z₂ - c = u 3 + u 4 := by linarith [hz_abc.2.1, hz_abc.2.2, hc_eq]
            rw [hdiff, max_eq_right (by linarith)]
        have hMax1 : max (0 : ℝ) (z₀ + (z₁ + z₂) - c) = u 2 + u 3 + u 4 ∧ w₅ = u 5 := by
          rcases hStep1 with ⟨hn2, hn3, hn4⟩ | hn5
          · have hz2 := hu_supp 2 hn2; have hz3 := hu_supp 3 hn3; have hz4 := hu_supp 4 hn4
            refine ⟨?_, ?_⟩
            · rw [max_eq_left (by linarith [hz_abc.1, hz_abc.2.1, hz_abc.2.2, hc_eq])]; linarith
            · dsimp [w₅]
              have hdiff : c - (z₀ + (z₁ + z₂)) = u 5 := by
                linarith [hz_abc.1, hz_abc.2.1, hz_abc.2.2, hc_eq]
              rw [hdiff, max_eq_right hu5]
          · have hz5 := hu_supp 5 hn5
            refine ⟨?_, ?_⟩
            · have hdiff : z₀ + (z₁ + z₂) - c = u 2 + u 3 + u 4 := by
                linarith [hz_abc.1, hz_abc.2.1, hz_abc.2.2, hc_eq]
              rw [hdiff, max_eq_right (by linarith)]
            · dsimp [w₅]
              rw [max_eq_left (by linarith [hz_abc.1, hz_abc.2.1, hz_abc.2.2, hc_eq])]; linarith
        have hw4_eq : w₄ = u 4 := hMax3
        have hw3_eq : w₃ = u 3 := by
          have ht := hTel (z₂ - c) z₁ hz1_nn
          dsimp [w₃]
          rw [show z₁ + z₂ - c = (z₂ - c) + z₁ by ring] at hMax2 ⊢
          linarith
        have hw2_eq : w₂ = u 2 := by
          have ht := hTel (z₁ + z₂ - c) z₀ hz0_nn
          dsimp [w₂]
          rw [show z₀ + (z₁ + z₂) - c = (z₁ + z₂ - c) + z₀ by ring] at hMax1 ⊢
          linarith [hMax1.1]
        ext s
        fin_cases s
        · change u' 0 = u 0; linarith
        · change u' 1 = u 1; linarith
        · change u' 2 = u 2; linarith
        · change u' 3 = u 3; linarith
        · change u' 4 = u 4; linarith
        · change u' 5 = u 5; linarith [hMax1.2]
        · change u' 6 = u 6; linarith [hz_abc.1]
        · change u' 7 = u 7; linarith [hz_abc.2.1]
        · change u' 8 = u 8; linarith [hz_abc.2.2]

    have hu0_iff : u 0 = 0 ↔ ∃ q : Fin 4, f q = 0 := by
      rw [← congrFun hRec 0]
      exact (hRightInv9 f hf_nn hf_sum).2.2

    exact ⟨hf_nn, hf_sum, hRec, hu0_iff⟩

  
  intro W₁₁ t₀ j hCard4 M₀ v K_tet
  let even : Bool := decide (j.val % 2 = 0)

  let a := t₀.1; let b₀ := t₀.2.1; let c₀ := t₀.2.2.1; let d₀ := t₀.2.2.2
  have hSub3 : ∀ {x y z : Fin W₁₁.n},
      ({a, b₀, c₀, d₀} : Finset (Fin W₁₁.n)) ⊆ {x, y, z} → False := by
    intro x y z hsub
    have hle := Finset.card_le_card hsub
    have h3 : ({x, y, z} : Finset (Fin W₁₁.n)).card ≤ 3 := Finset.card_le_three
    have h4 : ({a, b₀, c₀, d₀} : Finset (Fin W₁₁.n)).card = 4 := hCard4
    omega
  have h4ne : a ≠ b₀ ∧ a ≠ c₀ ∧ a ≠ d₀ ∧ b₀ ≠ c₀ ∧ b₀ ≠ d₀ ∧ c₀ ≠ d₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact hSub3 (x := b₀) (y := c₀) (z := d₀) (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> simp [h])
    · exact hSub3 (x := b₀) (y := c₀) (z := d₀) (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> simp [h])
    · exact hSub3 (x := b₀) (y := c₀) (z := d₀) (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> simp [h])
    · exact hSub3 (x := a) (y := c₀) (z := d₀) (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> simp [h])
    · exact hSub3 (x := a) (y := c₀) (z := d₀) (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> simp [h])
    · exact hSub3 (x := a) (y := b₀) (z := d₀) (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> simp [h])

  let shellVert12 : Fin 12 → Fin M₀.n := fun k =>
    match k.val with
    | 0 => pssVertOld W₁₁.n a
    | 1 => pssVertOld W₁₁.n b₀
    | 2 => pssVertOld W₁₁.n c₀
    | 3 => pssVertOld W₁₁.n d₀
    | 4 => pssVertMid W₁₁.n 0
    | 5 => pssVertMid W₁₁.n 1
    | 6 => pssVertMid W₁₁.n 2
    | 7 => pssVertMid W₁₁.n 3
    | 8 => pssVertIn W₁₁.n 0
    | 9 => pssVertIn W₁₁.n 1
    | 10 => pssVertIn W₁₁.n 2
    | _ => pssVertIn W₁₁.n 3

  have hVert12Val : ∀ k : Fin 12,
      (k.val < 4 ∧ (shellVert12 k).val < W₁₁.n) ∨
      (4 ≤ k.val ∧ (shellVert12 k).val = W₁₁.n + (k.val - 4)) := by
    intro k
    fin_cases k
    · exact Or.inl ⟨by decide, a.isLt⟩
    · exact Or.inl ⟨by decide, b₀.isLt⟩
    · exact Or.inl ⟨by decide, c₀.isLt⟩
    · exact Or.inl ⟨by decide, d₀.isLt⟩
    · exact Or.inr ⟨by decide, rfl⟩
    · exact Or.inr ⟨by decide, rfl⟩
    · exact Or.inr ⟨by decide, rfl⟩
    · exact Or.inr ⟨by decide, rfl⟩
    · exact Or.inr ⟨by decide, by change W₁₁.n + 4 + 0 = W₁₁.n + 4; omega⟩
    · exact Or.inr ⟨by decide, by change W₁₁.n + 4 + 1 = W₁₁.n + 5; omega⟩
    · exact Or.inr ⟨by decide, by change W₁₁.n + 4 + 2 = W₁₁.n + 6; omega⟩
    · exact Or.inr ⟨by decide, by change W₁₁.n + 4 + 3 = W₁₁.n + 7; omega⟩

  have hVert12Lt4 : ∀ k : Fin 12, k.val < 4 →
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    intro k hk
    fin_cases k <;> simp at hk ⊢

  have hInj12 : Function.Injective shellVert12 := by
    rcases h4ne with ⟨hab, hac, had, hbc, hbd, hcd⟩
    intro x y hxy
    have hv : (shellVert12 x).val = (shellVert12 y).val := congrArg Fin.val hxy
    rcases hVert12Val x with ⟨hx4, hlt_x⟩ | ⟨hx4, hxv⟩ <;>
      rcases hVert12Val y with ⟨hy4, hlt_y⟩ | ⟨hy4, hyv⟩
    · rcases hVert12Lt4 x hx4 with rfl | rfl | rfl | rfl <;>
        rcases hVert12Lt4 y hy4 with rfl | rfl | rfl | rfl
      · rfl
      · exact False.elim (hab (Fin.ext hv))
      · exact False.elim (hac (Fin.ext hv))
      · exact False.elim (had (Fin.ext hv))
      · exact False.elim (hab (Fin.ext hv.symm))
      · rfl
      · exact False.elim (hbc (Fin.ext hv))
      · exact False.elim (hbd (Fin.ext hv))
      · exact False.elim (hac (Fin.ext hv.symm))
      · exact False.elim (hbc (Fin.ext hv.symm))
      · rfl
      · exact False.elim (hcd (Fin.ext hv))
      · exact False.elim (had (Fin.ext hv.symm))
      · exact False.elim (hbd (Fin.ext hv.symm))
      · exact False.elim (hcd (Fin.ext hv.symm))
      · rfl
    · omega
    · omega
    · exact Fin.ext (by omega)

  let emb : Fin 9 → Fin M₀.n := fun s => shellVert12 (pssMidEmbIdx j s)
  have hInj : Function.Injective emb := hInj12.comp (hInjIdx j)
  have hMid12 : shellVert12 (pssMidIdx12 j) = v := by
    fin_cases j <;> rfl
  have hEmb0 : emb 0 = v := by
    change shellVert12 (pssMidEmbIdx j 0) = v
    rw [hEmbIdx0 j, hMid12]

  let slotOpt : Fin M₀.n → Option (Fin 9) := fun i =>
    if i = emb 0 then some 0
    else if i = emb 1 then some 1
    else if i = emb 2 then some 2
    else if i = emb 3 then some 3
    else if i = emb 4 then some 4
    else if i = emb 5 then some 5
    else if i = emb 6 then some 6
    else if i = emb 7 then some 7
    else if i = emb 8 then some 8
    else none

  have hOptEmb : ∀ s : Fin 9, slotOpt (emb s) = some s := by
    intro s
    fin_cases s <;> simp only [slotOpt, hInj.eq_iff] <;> decide

  have hOptSomeIff : ∀ (i : Fin M₀.n) (s : Fin 9), slotOpt i = some s ↔ emb s = i := by
    intro i s
    constructor
    · dsimp only [slotOpt]
      split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 <;>
        { intro hs; cases hs; try { symm; assumption } }
    · rintro rfl
      exact hOptEmb s

  have hOptNone : ∀ i : Fin M₀.n, i ∉ Finset.univ.image emb → slotOpt i = none := by
    intro i hi
    cases h : slotOpt i with
    | none => rfl
    | some s =>
        exfalso
        exact hi (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, (hOptSomeIff i s).mp h⟩)

  have hShellEq : pssShell24 W₁₁.n t₀ = pssMidShell24Idx.map (pssMidMapTet4 shellVert12) := rfl

  have hStarTetIff : ∀ τ : Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n,
      (τ ∈ M₀.tets ∧ v ∈ zhTetFinset τ) ↔
        ∃ τ₉ ∈ pssMidOrientedTets9 j, τ = pssMidMapTet4 emb τ₉ := by
    intro τ
    constructor
    · rintro ⟨hτ, hvτ⟩
      rcases List.mem_append.mp hτ with hExt | hSh
      · exfalso
        rw [hInTet4] at hvτ
        simp only [pssMidInTet4, Bool.or_eq_true, beq_iff_eq] at hvτ
        obtain ⟨t, _, hτ_eq⟩ := List.mem_map.mp hExt
        have ht1 : τ.1.val = t.1.val :=
          (congrArg (fun q : Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) => q.1.val) hτ_eq).symm
        have ht2 : τ.2.1.val = t.2.1.val :=
          (congrArg (fun q : Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) => q.2.1.val) hτ_eq).symm
        have ht3 : τ.2.2.1.val = t.2.2.1.val :=
          (congrArg (fun q : Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) => q.2.2.1.val) hτ_eq).symm
        have ht4 : τ.2.2.2.val = t.2.2.2.val :=
          (congrArg (fun q : Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) => q.2.2.2.val) hτ_eq).symm
        have hv_val : v.val = W₁₁.n + j.val := rfl
        have := t.1.isLt; have := t.2.1.isLt; have := t.2.2.1.isLt; have := t.2.2.2.isLt
        rcases hvτ with ((h | h) | h) | h <;>
          { have := congrArg Fin.val h; omega }
      · rw [hShellEq] at hSh
        obtain ⟨τ₁₂, hτ₁₂_mem, hτ_eq⟩ := List.mem_map.mp hSh
        rw [← hτ_eq, ← hMid12, hInTet4] at hvτ
        have hv₁₂ : pssMidIdx12 j ∈ zhTetFinset τ₁₂ := by
          rw [hInTet4]
          simp only [pssMidMapTet4, pssMidInTet4, Bool.or_eq_true, beq_iff_eq,
            hInj12.eq_iff] at hvτ ⊢
          exact hvτ
        obtain ⟨τ₉, hτ₉_mem, rfl⟩ := hShellIdxFwd j τ₁₂ hτ₁₂_mem hv₁₂
        exact ⟨τ₉, hτ₉_mem, hτ_eq.symm⟩
    · rintro ⟨τ₉, hτ₉_mem, rfl⟩
      obtain ⟨hInSh, h0_in⟩ := hShellIdxBwd j τ₉ hτ₉_mem
      refine ⟨?_, ?_⟩
      · apply List.mem_append_right
        rw [hShellEq]
        exact List.mem_map.mpr ⟨pssMidMapTet4 (pssMidEmbIdx j) τ₉, hInSh, rfl⟩
      · rw [← hEmb0, hInTet4]
        rw [hInTet4] at h0_in
        simp only [pssMidMapTet4, pssMidInTet4, Bool.or_eq_true, beq_iff_eq] at h0_in ⊢
        rcases h0_in with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (congrArg emb h)))
        · exact Or.inl (Or.inl (Or.inr (congrArg emb h)))
        · exact Or.inl (Or.inr (congrArg emb h))
        · exact Or.inr (congrArg emb h)

  have hMapTetFinset : ∀ τ₉ : Fin 9 × Fin 9 × Fin 9 × Fin 9,
      zhTetFinset (pssMidMapTet4 emb τ₉) = (zhTetFinset τ₉).image emb := by
    intro τ₉
    ext i
    simp [pssMidMapTet4, zhTetFinset]

  
  let pos_Mj : Fin M₀.n → R3 := fun i =>
    match slotOpt i with
    | some s => pssMidSlotPos even s
    | none => 0
  let es_Mj : Fin M₀.n → PSSPAExpr 4 := fun i =>
    match slotOpt i with
    | some s => pssMidExpr9 (pssMidPerm even) s
    | none => .const 0

  refine ⟨pos_Mj, es_Mj, ?_⟩
  intro L_Mj Ψ_Mj
  let ePerm : Fin 4 ≃ Fin 4 := ⟨pssMidPerm even, pssMidPermInv even, hPermLeft even, hPermRight even⟩

  have hPosEmb : ∀ s : Fin 9, pos_Mj (emb s) = pssMidSlotPos even s := by
    intro s
    dsimp only [pos_Mj]
    rw [hOptEmb s]

  have hPsiEmb : ∀ (b : Fin 4 → ℝ) (s : Fin 9),
      Ψ_Mj b (emb s) = pssMidPsi9 (b ∘ pssMidPerm even) s := by
    intro b s
    dsimp only [Ψ_Mj, es_Mj]
    rw [hOptEmb s]
    exact hEvalMidExpr9 (pssMidPerm even) s b

  have hLMj_collapse : ∀ w : Fin M₀.n → ℝ,
      L_Mj w = pssTetEval pssModelTet3
        (fun q => pssMidEvalBary9 (fun s => w (emb s)) (pssMidPermInv even q)) := by
    intro w
    dsimp only [L_Mj]
    rw [Fintype.linearCombination_apply]
    have hSubSum : ∑ i ∈ Finset.univ.image emb, w i • pos_Mj i = ∑ i : Fin M₀.n, w i • pos_Mj i := by
      refine Fintype.sum_subset fun i hi_nz => ?_
      by_contra hi_out
      have hnone := hOptNone i hi_out
      have hpos0 : pos_Mj i = 0 := by dsimp [pos_Mj]; rw [hnone]
      rw [hpos0, smul_zero] at hi_nz
      exact hi_nz rfl
    rw [← hSubSum, Finset.sum_image (fun x _ y _ hxy => hInj hxy)]
    simp_rw [hPosEmb, hSlotEval even]
    dsimp only [pssTetEval, pssMidEvalBary9]
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, smul_smul]

  refine ⟨?_, ?_, ?_, ?_⟩
  
  · rw [← hEmb0, hPosEmb 0]
    dsimp only [pssMidSlotPos, pssMidSlotPosZ]
    exact hExtR3 (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
      (by simp [BraidClosure.mkR3])

  
  · intro τ hτ hvτ
    obtain ⟨τ₉, hτ₉_mem, rfl⟩ := (hStarTetIff τ).mp ⟨hτ, hvτ⟩
    dsimp only [pssMidMapTet4]
    rw [hPosEmb τ₉.1, hPosEmb τ₉.2.1, hPosEmb τ₉.2.2.1, hPosEmb τ₉.2.2.2]
    refine ⟨?_, hSlotInK even τ₉.1, hSlotInK even τ₉.2.1,
      hSlotInK even τ₉.2.2.1, hSlotInK even τ₉.2.2.2⟩
    rw [hDetBridge]
    have h1 := List.all_eq_true.mp hPosDetZB j (hMemFin4 j)
    have h2 : 0 < pssMidTetDetZ (pssMidSlotPosZ even τ₉.1) (pssMidSlotPosZ even τ₉.2.1)
        (pssMidSlotPosZ even τ₉.2.2.1) (pssMidSlotPosZ even τ₉.2.2.2) :=
      of_decide_eq_true (List.all_eq_true.mp h1 τ₉ hτ₉_mem)
    have h3 : (0 : ℝ) < (pssMidTetDetZ (pssMidSlotPosZ even τ₉.1) (pssMidSlotPosZ even τ₉.2.1)
        (pssMidSlotPosZ even τ₉.2.2.1) (pssMidSlotPosZ even τ₉.2.2.2) : ℝ) := Int.cast_pos.mpr h2
    linarith

  
  · rintro w ⟨τ, hτ, hvτ, hw_nn, hw_sum, hw_supp⟩
    obtain ⟨τ₉, hτ₉_mem, hτ_eq⟩ := (hStarTetIff τ).mp ⟨hτ, hvτ⟩
    rw [hτ_eq] at hw_supp
    obtain ⟨σ₉, hσ₉_mem, hFinsetEq⟩ := hTetToSimp9 j τ₉ hτ₉_mem
    let S : Finset (Fin 9) := zhTetFinset σ₉
    let u : Fin 9 → ℝ := fun s => w (emb s)
    have hu_supp : ∀ s : Fin 9, s ∉ S → u s = 0 := by
      intro s hs_out
      apply hw_supp (emb s)
      rw [hMapTetFinset τ₉, hFinsetEq]
      intro hInImg
      obtain ⟨s', hs'_in, hEq⟩ := Finset.mem_image.mp hInImg
      exact hs_out (hInj hEq ▸ hs'_in)
    have hu_sum : ∑ s : Fin 9, u s = 1 := by
      have h1 : ∑ s ∈ S, u s = ∑ s : Fin 9, u s :=
        Fintype.sum_subset fun s hs_nz => by
          by_contra hs_out; exact hs_nz (hu_supp s hs_out)
      have h2 : ∑ i ∈ S.image emb, w i = ∑ i : Fin M₀.n, w i :=
        Fintype.sum_subset fun i hi_nz => by
          by_contra hi_out
          dsimp only [S] at hi_out
          rw [← hFinsetEq, ← hMapTetFinset τ₉] at hi_out
          exact hi_nz (hw_supp i hi_out)
      rw [← h1, ← Finset.sum_image (fun x _ y _ hxy => hInj hxy), h2, hw_sum]
    have hu_simp : u ∈ zhSimplexCarrier 9 S := ⟨fun s => hw_nn (emb s), hu_sum, hu_supp⟩
    obtain ⟨hf_nn, hf_sum, hPsi_u, hu0_iff⟩ := hLeftInv9 σ₉ hσ₉_mem u hu_simp
    let f : Fin 4 → ℝ := pssMidEvalBary9 u
    let b : Fin 4 → ℝ := fun q => f (pssMidPermInv even q)
    have hb_perm : b ∘ pssMidPerm even = f := by
      funext q; exact congrArg f (hPermLeft even q)
    refine ⟨b, fun q => hf_nn (pssMidPermInv even q), ?_, ?_, ?_, ?_⟩
    · rw [show (∑ q : Fin 4, b q) = ∑ q : Fin 4, f (ePerm.symm q) from rfl,
        Equiv.sum_comp ePerm.symm]
      exact hf_sum
    · exact hLMj_collapse w
    · funext i
      cases hOpt : slotOpt i with
      | some s =>
          have hi : emb s = i := (hOptSomeIff i s).mp hOpt
          rw [← hi, hPsiEmb b s, hb_perm, hPsi_u]
      | none =>
          have hi_out : i ∉ zhTetFinset (pssMidMapTet4 emb τ₉) := by
            rw [hMapTetFinset τ₉]
            intro hi_in
            obtain ⟨s, _, hs_eq⟩ := Finset.mem_image.mp hi_in
            rw [← hs_eq, hOptEmb s] at hOpt
            cases hOpt
          have hw0 : w i = 0 := hw_supp i hi_out
          dsimp only [Ψ_Mj, es_Mj]
          rw [hOpt, hw0]
          rfl
    · rw [← hEmb0]
      change u 0 = 0 ↔ ∃ q : Fin 4, b q = 0
      rw [hu0_iff]
      constructor
      · rintro ⟨q, hfq⟩
        exact ⟨pssMidPerm even q, by dsimp [b]; rw [hPermLeft even q]; exact hfq⟩
      · rintro ⟨q, hbq⟩
        exact ⟨pssMidPermInv even q, hbq⟩

  
  · intro b hb_nn hb_sum
    let f : Fin 4 → ℝ := b ∘ pssMidPerm even
    have hf_nn : ∀ q : Fin 4, 0 ≤ f q := fun q => hb_nn (pssMidPerm even q)
    have hf_sum : ∑ q : Fin 4, f q = 1 := by
      rw [show (∑ q : Fin 4, f q) = ∑ q : Fin 4, b (ePerm q) from rfl, Equiv.sum_comp ePerm]
      exact hb_sum
    obtain ⟨⟨σ₉, hσ₉_mem, hu_nn, hu_sum, hu_supp⟩, hf_rec, hu0_iff⟩ := hRightInv9 f hf_nn hf_sum
    obtain ⟨τ₉, hτ₉_mem, hτ₉_set⟩ := hSimp9ToTet j σ₉ hσ₉_mem
    let τ := pssMidMapTet4 emb τ₉
    obtain ⟨hτ_mem, hv_in_τ⟩ := (hStarTetIff τ).mpr ⟨τ₉, hτ₉_mem, rfl⟩
    have hΨ_nn : ∀ i : Fin M₀.n, 0 ≤ Ψ_Mj b i := by
      intro i
      cases hOpt : slotOpt i with
      | some s =>
          rw [← (hOptSomeIff i s).mp hOpt, hPsiEmb b s]
          exact hu_nn s
      | none =>
          dsimp only [Ψ_Mj, es_Mj]
          rw [hOpt]
          exact le_rfl
    have hΨ_supp : ∀ i : Fin M₀.n, i ∉ zhTetFinset τ → Ψ_Mj b i = 0 := by
      intro i hi_out
      cases hOpt : slotOpt i with
      | some s =>
          have hi : emb s = i := (hOptSomeIff i s).mp hOpt
          rw [← hi, hPsiEmb b s]
          apply hu_supp s
          intro hs_in
          apply hi_out
          rw [show τ = pssMidMapTet4 emb τ₉ from rfl, hMapTetFinset τ₉, hτ₉_set, ← hi]
          exact Finset.mem_image_of_mem emb hs_in
      | none =>
          dsimp only [Ψ_Mj, es_Mj]
          rw [hOpt]
          rfl
    have hΨ_sum : ∑ i : Fin M₀.n, Ψ_Mj b i = 1 := by
      have hSub : ∑ i ∈ Finset.univ.image emb, Ψ_Mj b i = ∑ i : Fin M₀.n, Ψ_Mj b i := by
        refine Fintype.sum_subset fun i hi_nz => ?_
        by_contra hi_out
        have hnone := hOptNone i hi_out
        have hz : Ψ_Mj b i = 0 := by dsimp [Ψ_Mj, es_Mj]; rw [hnone]; rfl
        exact hi_nz hz
      rw [← hSub, Finset.sum_image (fun x _ y _ hxy => hInj hxy)]
      simp_rw [hPsiEmb b]
      exact hu_sum
    refine ⟨⟨τ, hτ_mem, hv_in_τ, hΨ_nn, hΨ_sum, hΨ_supp⟩, ?_, ?_⟩
    · rw [hLMj_collapse (Ψ_Mj b)]
      have hPull : (fun s : Fin 9 => Ψ_Mj b (emb s)) = pssMidPsi9 f := by
        funext s; exact hPsiEmb b s
      rw [hPull, hf_rec]
      have hInvB : (fun q : Fin 4 => f (pssMidPermInv even q)) = b := by
        funext q; exact congrArg b (hPermRight even q)
      rw [hInvB]
    · rw [← hEmb0, hPsiEmb b 0, hu0_iff]
      constructor
      · rintro ⟨q, hfq⟩
        exact ⟨pssMidPerm even q, hfq⟩
      · rintro ⟨q, hbq⟩
        exact ⟨pssMidPermInv even q, by dsimp [f]; rw [hPermRight even q]; exact hbq⟩


theorem pss_in_vertex_linear_pyr_bij : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (j : Fin 4),
      (let M₀ := pssCombMan W₁₁ t₀
       ∀ f : Finset (Fin M₀.n),
         M₀.isBdryFace f ↔
           ∃ q : Fin 4, f = ({pssVertIn W₁₁.n 0, pssVertIn W₁₁.n 1,
             pssVertIn W₁₁.n 2, pssVertIn W₁₁.n 3} : Finset (Fin M₀.n)).erase (pssVertIn W₁₁.n q)) →
      let M₀ := pssCombMan W₁₁ t₀
      let v : Fin M₀.n := pssVertIn W₁₁.n j
      let P_std := polyCellSet (tetCell pssModelPyr3)
      ∃ (pos_Ij : Fin M₀.n → R3)
        (es_Ij : Fin M₀.n → PSSPAExpr 4),
        let L_Ij : (Fin M₀.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_Ij
        let Ψ_Ij : (Fin 4 → ℝ) → (Fin M₀.n → ℝ) := fun b i => pssEvalPAExpr (es_Ij i) b
        pos_Ij v = 0 ∧
        (∀ τ ∈ M₀.tets, v ∈ zhTetFinset τ →
          0 < tetDet (pos_Ij τ.1, pos_Ij τ.2.1, pos_Ij τ.2.2.1, pos_Ij τ.2.2.2) ∧
          pos_Ij τ.1 ∈ P_std ∧
          pos_Ij τ.2.1 ∈ P_std ∧
          pos_Ij τ.2.2.1 ∈ P_std ∧
          pos_Ij τ.2.2.2 ∈ P_std) ∧
        (∀ w ∈ M₀.closedStar v,
          ∃ b : Fin 4 → ℝ,
            (∀ q : Fin 4, 0 ≤ b q) ∧
            ∑ q : Fin 4, b q = 1 ∧
            L_Ij w = pssTetEval pssModelPyr3 b ∧
            Ψ_Ij b = w ∧
            (w ∈ M₀.bdryCarrier ↔ b 3 = 0) ∧
            (w v = 0 ↔ (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0))) ∧
        (∀ b : Fin 4 → ℝ,
          (∀ q : Fin 4, 0 ≤ b q) →
          ∑ q : Fin 4, b q = 1 →
          Ψ_Ij b ∈ M₀.closedStar v ∧
          L_Ij (Ψ_Ij b) = pssTetEval pssModelPyr3 b ∧
          (Ψ_Ij b ∈ M₀.bdryCarrier ↔ b 3 = 0) ∧
          ((Ψ_Ij b) v = 0 ↔ (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0))) :=
by
  intro W₁₁ t₀ j hBdryEq
  let n : ℕ := W₁₁.n
  let M₀ : ZHCombMan3 := pssCombMan W₁₁ t₀
  let v : Fin (n + 8) := pssVertIn n j
  let P_std : Set R3 := polyCellSet (tetCell pssModelPyr3)

  
  
  
  let m8 : Fin 4 → Fin 8 := fun k => ⟨k.val, by omega⟩
  let i8 : Fin 4 → Fin 8 := fun k => ⟨4 + k.val, by omega⟩
  let bdryFace8 : Fin 4 → Finset (Fin 8) := fun q =>
    ({i8 0, i8 1, i8 2, i8 3} : Finset (Fin 8)).erase (i8 q)

  let baryPerm : Fin 4 → Fin 4 → Fin 4 := fun j' q =>
    if j' = 2 then
      match q.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
    else q

  let slotToShell : Fin 4 → Fin 8 → Fin 8 := fun j' s =>
    match j'.val with
    | 0 => match s.val with | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 0 | 4 => 4 | 5 => 1 | 6 => 2 | _ => 3
    | 1 => match s.val with | 0 => 6 | 1 => 7 | 2 => 4 | 3 => 0 | 4 => 5 | 5 => 1 | 6 => 2 | _ => 3
    | 2 => match s.val with | 0 => 5 | 1 => 7 | 2 => 4 | 3 => 0 | 4 => 6 | 5 => 1 | 6 => 2 | _ => 3
    | _ => match s.val with | 0 => 5 | 1 => 6 | 2 => 4 | 3 => 0 | 4 => 7 | 5 => 1 | 6 => 2 | _ => 3

  let shellToSlot : Fin 4 → Fin 8 → Fin 8 := fun j' u =>
    match j'.val with
    | 0 => match u.val with | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 4 | 5 => 2 | 6 => 1 | _ => 0
    | 1 => match u.val with | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 2 | 5 => 4 | 6 => 0 | _ => 1
    | 2 => match u.val with | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 2 | 5 => 0 | 6 => 4 | _ => 1
    | _ => match u.val with | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 2 | 5 => 0 | 6 => 1 | _ => 4

  let stepSubdivL (a b c q : Fin 8) (T : List (List (Fin 8))) : List (List (Fin 8)) :=
    T.flatMap (fun L =>
      if a ∈ L ∧ b ∈ L ∧ c ∈ L then
        [q :: L.filter (· != a), q :: L.filter (· != b), q :: L.filter (· != c)]
      else [L])

  let T₀ : List (List (Fin 8)) := [[0, 1, 2, 3]]
  let T₁ : List (List (Fin 8)) := stepSubdivL 0 1 2 4 T₀
  let T₂ : List (List (Fin 8)) := stepSubdivL 3 0 1 5 T₁
  let T₃ : List (List (Fin 8)) := stepSubdivL 3 5 1 6 T₂
  let T₄ : List (List (Fin 8)) := stepSubdivL 3 5 6 7 T₃
  let univTetsOf : Fin 4 → List (List (Fin 8)) := fun j' =>
    match j'.val with | 0 => T₁ | 1 => T₂ | 2 => T₃ | _ => T₄

  let inTuple4 : Fin 8 → (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Prop := fun u σ =>
    u = σ.1 ∨ u = σ.2.1 ∨ u = σ.2.2.1 ∨ u = σ.2.2.2

  have hInTupleIff : ∀ (u : Fin 8) (σ : Fin 8 × Fin 8 × Fin 8 × Fin 8),
      u ∈ zhTetFinset σ ↔ inTuple4 u σ := by
    intro u σ
    simp [zhTetFinset, inTuple4]

  have hBaryPerm_inv : ∀ (j' q : Fin 4), baryPerm j' (baryPerm j' q) = q := by decide
  have hShellSlot : ∀ (j' : Fin 4) (s : Fin 8), shellToSlot j' (slotToShell j' s) = s := by decide
  have hSlotShell : ∀ (j' : Fin 4) (u : Fin 8), slotToShell j' (shellToSlot j' u) = u := by decide
  have hSlot4 : ∀ j' : Fin 4, slotToShell j' 4 = i8 j' ∧ shellToSlot j' (i8 j') = 4 := by decide

  let slotEquiv : Fin 4 → (Fin 8 ≃ Fin 8) := fun j' =>
    { toFun := slotToShell j'
      invFun := shellToSlot j'
      left_inv := hShellSlot j'
      right_inv := hSlotShell j' }

  have hFresh0 : ∀ L ∈ T₀, (4 : Fin 8) ∉ L := by decide
  have hFresh1 : ∀ L ∈ T₁, (5 : Fin 8) ∉ L := by decide
  have hFresh2 : ∀ L ∈ T₂, (6 : Fin 8) ∉ L := by decide
  have hFresh3 : ∀ L ∈ T₃, (7 : Fin 8) ∉ L := by decide

  have hUnivStarFwdL : ∀ (j' : Fin 4), ∀ L ∈ univTetsOf j',
      ∃ σ ∈ pssLayer12 m8 i8,
        inTuple4 (i8 j') σ ∧
        ∀ u : Fin 8, inTuple4 u σ ↔ u ∈ L.map (slotToShell j') := by decide

  have hUnivStarBwdL : ∀ (j' : Fin 4), ∀ σ ∈ pssLayer12 m8 i8,
      inTuple4 (i8 j') σ →
        ∃ L ∈ univTetsOf j',
          ∀ u : Fin 8, u ∈ L.map (slotToShell j') ↔ inTuple4 u σ := by decide

  have hLayerMissingIL : ∀ σ ∈ pssLayer12 m8 i8,
      ∃ q : Fin 4, ¬ inTuple4 (i8 q) σ := by
    intro σ hσ
    simp only [pssLayer12, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨1, by simp [inTuple4, m8, i8]⟩
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨2, by simp [inTuple4, m8, i8]⟩
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨0, by simp [inTuple4, m8, i8]⟩
    · exact ⟨3, by simp [inTuple4, m8, i8]⟩

  have hMOutBdry8 : ∀ q : Fin 4,
      (0 : Fin 8) ∉ bdryFace8 q ∧ (1 : Fin 8) ∉ bdryFace8 q ∧
      (2 : Fin 8) ∉ bdryFace8 q ∧ (3 : Fin 8) ∉ bdryFace8 q := by
    intro q
    fin_cases q <;> simp [bdryFace8, i8]

  have hOutBdry8Cases : ∀ (q : Fin 4) (y : Fin 8),
      y ∉ bdryFace8 q →
        y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = i8 q := by
    intro q y hy
    fin_cases q <;> fin_cases y <;> simp [bdryFace8, i8] at hy ⊢

  
  
  
  let ι8 : Fin 8 → Fin (n + 8) := Fin.natAdd n
  let π8 : (Fin (n + 8) → ℝ) → (Fin 8 → ℝ) := fun w u => w (ι8 u)
  let lift8 : (Fin 8 → ℝ) → (Fin (n + 8) → ℝ) := fun z k =>
    if hk : n ≤ k.val then z ⟨k.val - n, by have := k.isLt; omega⟩ else 0
  let mapTet8 : (Fin 8 × Fin 8 × Fin 8 × Fin 8) →
      (Fin (n + 8) × Fin (n + 8) × Fin (n + 8) × Fin (n + 8)) := fun σ =>
    (ι8 σ.1, ι8 σ.2.1, ι8 σ.2.2.1, ι8 σ.2.2.2)

  have hι8_inj : Function.Injective ι8 := by
    intro u₁ u₂ h
    have hv := congrArg Fin.val h
    dsimp [ι8, Fin.natAdd] at hv
    exact Fin.ext (by omega)

  have hι8_m8 : ∀ k : Fin 4, ι8 (m8 k) = pssVertMid n k := by
    intro k; ext; dsimp [ι8, Fin.natAdd, m8, pssVertMid]

  have hι8_i8 : ∀ k : Fin 4, ι8 (i8 k) = pssVertIn n k := by
    intro k; ext; dsimp [ι8, Fin.natAdd, i8, pssVertIn]; omega

  have hv_eq : v = ι8 (i8 j) := (hι8_i8 j).symm

  have hπ_lift : ∀ z : Fin 8 → ℝ, π8 (lift8 z) = z := by
    intro z; funext u
    dsimp [π8, lift8, ι8, Fin.natAdd]
    have hge : n ≤ n + u.val := Nat.le_add_right n u.val
    rw [dif_pos hge]
    congr 1; ext; dsimp; omega

  have hlift_π : ∀ w : Fin (n + 8) → ℝ,
      (∀ k : Fin (n + 8), k.val < n → w k = 0) → lift8 (π8 w) = w := by
    intro w hw; funext k
    dsimp [lift8, π8, ι8, Fin.natAdd]
    split_ifs with hk
    · congr 1; ext; dsimp; omega
    · exact (hw k (Nat.lt_of_not_le hk)).symm

  have hSum_lift : ∀ z : Fin 8 → ℝ, ∑ k : Fin (n + 8), lift8 z k = ∑ u : Fin 8, z u := by
    intro z
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin n, lift8 z (Fin.castAdd 8 i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp [lift8]
      have hlt : ¬ (n ≤ (Fin.castAdd 8 i).val) := by simp [Fin.castAdd]
      exact dif_neg hlt
    have h2 : ∑ u : Fin 8, lift8 z (Fin.natAdd n u) = ∑ u : Fin 8, z u :=
      Finset.sum_congr rfl fun u _ => congrFun (hπ_lift z) u
    rw [h1, h2, zero_add]

  have hSimpLift : ∀ (S : Finset (Fin 8)) (z : Fin 8 → ℝ),
      z ∈ zhSimplexCarrier 8 S → lift8 z ∈ zhSimplexCarrier (n + 8) (S.image ι8) := by
    intro S z ⟨hz_nn, hz_sum, hz_out⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k; dsimp [lift8]; split_ifs with hk
      · exact hz_nn _
      · exact le_rfl
    · rw [hSum_lift z, hz_sum]
    · intro k hk_out
      have hk_lt : k.val < n + 8 := k.isLt
      dsimp [lift8]
      split_ifs with hk
      · refine hz_out ⟨k.val - n, by omega⟩ (fun hmem => hk_out ?_)
        refine Finset.mem_image.mpr ⟨⟨k.val - n, by omega⟩, hmem, ?_⟩
        ext; dsimp [ι8, Fin.natAdd]; omega
      · rfl

  have hSimpProj : ∀ (S : Finset (Fin 8)) (w : Fin (n + 8) → ℝ),
      w ∈ zhSimplexCarrier (n + 8) (S.image ι8) →
      lift8 (π8 w) = w ∧ π8 w ∈ zhSimplexCarrier 8 S := by
    intro S w ⟨hw_nn, hw_sum, hw_out⟩
    have hw_lt : ∀ k : Fin (n + 8), k.val < n → w k = 0 := by
      intro k hk_lt
      refine hw_out k (fun hmem => ?_)
      rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
      have hval := congrArg Fin.val hu_eq
      dsimp [ι8, Fin.natAdd] at hval
      omega
    have hlw : lift8 (π8 w) = w := hlift_π w hw_lt
    refine ⟨hlw, ?_, ?_, ?_⟩
    · intro u; exact hw_nn (ι8 u)
    · rw [← hSum_lift (π8 w), hlw, hw_sum]
    · intro u hu_out
      refine hw_out (ι8 u) (fun hmem => hu_out ?_)
      rcases Finset.mem_image.mp hmem with ⟨u', hu'_mem, hu'_eq⟩
      rwa [← hι8_inj hu'_eq]

  have hMapTetFinset : ∀ σ : Fin 8 × Fin 8 × Fin 8 × Fin 8,
      zhTetFinset (mapTet8 σ) = (zhTetFinset σ).image ι8 := by
    intro σ; ext x; simp [zhTetFinset, mapTet8]

  have hLayer2Map : pssLayer12 (pssVertMid n) (pssVertIn n) =
      (pssLayer12 m8 i8).map mapTet8 := by
    simp only [pssLayer12, List.map_cons, List.map_nil, mapTet8, hι8_m8, hι8_i8]

  have hStarTetIff : ∀ τ : Fin (n + 8) × Fin (n + 8) × Fin (n + 8) × Fin (n + 8),
      (τ ∈ M₀.tets ∧ v ∈ zhTetFinset τ) ↔
        ∃ σ ∈ pssLayer12 m8 i8, i8 j ∈ zhTetFinset σ ∧ τ = mapTet8 σ := by
    intro τ
    constructor
    · rintro ⟨hτ, hvτ⟩
      have hv_val : v.val = n + 4 + j.val := rfl
      change τ ∈ (W₁₁.tets.filter (· != t₀)).map _ ++
        (pssLayer12 _ (pssVertMid n) ++ pssLayer12 (pssVertMid n) (pssVertIn n)) at hτ
      rcases List.mem_append.mp hτ with hExt | hShell
      · obtain ⟨t, _, ht_eq⟩ := List.mem_map.mp hExt
        rw [← ht_eq] at hvτ
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hvτ
        rcases hvτ with h | h | h | h <;>
          (have hval := congrArg Fin.val h;
           simp only [pssVertOld, Fin.val_castAdd] at hval;
           omega)
      · rcases List.mem_append.mp hShell with hL1 | hL2
        · simp only [pssLayer12, List.mem_cons, List.not_mem_nil, or_false] at hL1
          rcases hL1 with hτ | hτ | hτ | hτ | hτ | hτ | hτ | hτ | hτ | hτ | hτ | hτ <;>
            (rw [hτ] at hvτ;
             simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hvτ;
             rcases hvτ with h | h | h | h <;>
               (have hval := congrArg Fin.val h;
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  pssVertOld, Fin.val_castAdd, pssVertMid] at hval;
                omega))
        · rw [hLayer2Map] at hL2
          obtain ⟨σ, hσ, hσ_eq⟩ := List.mem_map.mp hL2
          rw [← hσ_eq, hv_eq, hMapTetFinset] at hvτ
          rcases Finset.mem_image.mp hvτ with ⟨u, hu_mem, hu_eq⟩
          rw [hι8_inj hu_eq] at hu_mem
          exact ⟨σ, hσ, hu_mem, hσ_eq.symm⟩
    · rintro ⟨σ, hσ, hi_mem, rfl⟩
      refine ⟨?_, ?_⟩
      · change mapTet8 σ ∈ _ ++ (_ ++ pssLayer12 (pssVertMid n) (pssVertIn n))
        apply List.mem_append_right
        apply List.mem_append_right
        rw [hLayer2Map]
        exact List.mem_map_of_mem hσ
      · rw [hv_eq, hMapTetFinset]
        exact Finset.mem_image_of_mem ι8 hi_mem

  have hBdryFaceImg : ∀ q : Fin 4,
      (bdryFace8 q).image ι8 =
        ({pssVertIn n 0, pssVertIn n 1, pssVertIn n 2, pssVertIn n 3} : Finset (Fin (n + 8))).erase
          (pssVertIn n q) := by
    intro q
    dsimp [bdryFace8]
    rw [Finset.image_erase hι8_inj]
    simp only [Finset.image_insert, Finset.image_singleton, hι8_i8]

  have hBdryLiftIff : ∀ z : Fin 8 → ℝ,
      lift8 z ∈ M₀.bdryCarrier ↔ ∃ q : Fin 4, z ∈ zhSimplexCarrier 8 (bdryFace8 q) := by
    intro z
    constructor
    · rintro ⟨f, hf, hzs⟩
      obtain ⟨q, rfl⟩ := (hBdryEq f).mp hf
      change lift8 z ∈ zhSimplexCarrier (n + 8)
        (({pssVertIn n 0, pssVertIn n 1, pssVertIn n 2, pssVertIn n 3} : Finset (Fin (n + 8))).erase
          (pssVertIn n q)) at hzs
      rw [← hBdryFaceImg q] at hzs
      have hz_proj := (hSimpProj (bdryFace8 q) (lift8 z) hzs).2
      rw [hπ_lift z] at hz_proj
      exact ⟨q, hz_proj⟩
    · rintro ⟨q, hzq⟩
      exact ⟨(bdryFace8 q).image ι8, (hBdryEq _).mpr ⟨q, hBdryFaceImg q⟩,
        hSimpLift (bdryFace8 q) z hzq⟩

  
  
  
  have hPyrEval_lin : ∀ (z : Fin 8 → ℝ) (β : Fin 8 → Fin 4 → ℝ),
      ∑ u : Fin 8, z u • pssTetEval pssModelPyr3 (β u) =
        pssTetEval pssModelPyr3 (fun q => ∑ u : Fin 8, z u * β u q) := by
    intro z β
    simp only [pssTetEval, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]

  have hPyrEval_mem_Pstd : ∀ b : Fin 4 → ℝ,
      (∀ q : Fin 4, 0 ≤ b q) → ∑ q : Fin 4, b q = 1 →
      pssTetEval pssModelPyr3 b ∈ P_std := by
    intro b hb_nn hb_sum p hp
    have hb4 : b 0 + b 1 + b 2 + b 3 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hb_sum
    have hb0 := hb_nn 0
    have hb1 := hb_nn 1
    have hb2 := hb_nn 2
    have hb3 := hb_nn 3
    simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      (rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three];
       simp only [pssTetEval, pssModelPyr3, tetNormal0, tetNormal1, tetNormal2, tetNormal3,
         crossR3, tetDet, det3Vec, BraidClosure.mkR3, WithLp.ofLp_add, WithLp.ofLp_sub,
         WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
         Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Fin.isValue, Fin.val_zero, Fin.val_one,
         Fin.val_two, RCLike.inner_apply, conj_trivial];
       norm_num;
       linarith)

  
  
  
  let univBary : Fin 8 → Fin 4 → ℝ := fun s r =>
    match s.val, r.val with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1
    | 4, 0 => 1 / 3 | 4, 1 => 1 / 3 | 4, 2 => 1 / 3
    | 5, 0 => 1 / 3 | 5, 1 => 1 / 3 | 5, 3 => 1 / 3
    | 6, 0 => 1 / 9 | 6, 1 => 4 / 9 | 6, 3 => 4 / 9
    | 7, 0 => 4 / 27 | 7, 1 => 7 / 27 | 7, 3 => 16 / 27
    | _, _ => 0

  let slotBary : Fin 4 → Fin 8 → Fin 4 → ℝ := fun j' s q =>
    univBary s (baryPerm j' q)

  let pos8 : Fin 4 → Fin 8 → R3 := fun j' u =>
    pssTetEval pssModelPyr3 (slotBary j' (shellToSlot j' u))

  have hUnivBary_nn : ∀ (s : Fin 8) (r : Fin 4), 0 ≤ univBary s r := by
    intro s r; fin_cases s <;> fin_cases r <;> norm_num [univBary]

  have hSlotBary_nn : ∀ (j' : Fin 4) (s : Fin 8) (q : Fin 4), 0 ≤ slotBary j' s q :=
    fun j' s q => hUnivBary_nn s (baryPerm j' q)

  have hSlotBary_sum : ∀ (j' : Fin 4) (s : Fin 8), ∑ q : Fin 4, slotBary j' s q = 1 := by
    intro j' s
    rw [Fin.sum_univ_four]
    fin_cases j' <;> fin_cases s <;> norm_num [slotBary, univBary, baryPerm]

  have hPos8_base : pos8 j (i8 j) = 0 := by
    ext d
    fin_cases j <;> fin_cases d <;>
      norm_num [pos8, slotBary, univBary, baryPerm, shellToSlot, i8,
        pssTetEval, pssModelPyr3, BraidClosure.mkR3]

  have hPos8_mem : ∀ u : Fin 8, pos8 j u ∈ P_std :=
    fun u => hPyrEval_mem_Pstd _ (hSlotBary_nn j _) (hSlotBary_sum j _)

  have hPos8_det : ∀ σ ∈ pssLayer12 m8 i8, i8 j ∈ zhTetFinset σ →
      0 < tetDet (pos8 j σ.1, pos8 j σ.2.1, pos8 j σ.2.2.1, pos8 j σ.2.2.2) := by
    intro σ hσ hiσ
    simp only [pssLayer12, List.mem_cons, List.not_mem_nil, or_false] at hσ
    fin_cases j <;>
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first
       | (exfalso; revert hiσ; decide)
       | norm_num [tetDet, det3Vec, pos8, slotBary, univBary, baryPerm, shellToSlot,
           m8, i8, pssTetEval, pssModelPyr3, BraidClosure.mkR3])

  
  
  
  let evalUnivBary : (Fin 8 → ℝ) → (Fin 4 → ℝ) := fun u r =>
    ∑ s : Fin 8, u s * univBary s r

  let stellarCollapse (a b c q : Fin 8) (u : Fin 8 → ℝ) : Fin 8 → ℝ :=
    u + (u q / 3) • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) - (u q) • Pi.single q 1

  let stellarSplit (a b c q : Fin 8) (z : Fin 8 → ℝ) : Fin 8 → ℝ := fun x =>
    let μ := min (z a) (min (z b) (z c))
    if x = a then z a - μ
    else if x = b then z b - μ
    else if x = c then z c - μ
    else if x = q then 3 * μ
    else z x

  let exprStellarSplit (a b c q : Fin 8) (E : Fin 8 → PSSPAExpr 4) : Fin 8 → PSSPAExpr 4 :=
    fun x =>
      if x = a then
        let μe := PSSPAExpr.min (E a) (PSSPAExpr.min (E b) (E c))
        .add (E a) (.smul (-1) μe)
      else if x = b then
        let μe := PSSPAExpr.min (E a) (PSSPAExpr.min (E b) (E c))
        .add (E b) (.smul (-1) μe)
      else if x = c then
        let μe := PSSPAExpr.min (E a) (PSSPAExpr.min (E b) (E c))
        .add (E c) (.smul (-1) μe)
      else if x = q then
        let μe := PSSPAExpr.min (E a) (PSSPAExpr.min (E b) (E c))
        .smul 3 μe
      else E x

  have hExprSplitEval : ∀ (a b c q : Fin 8) (E : Fin 8 → PSSPAExpr 4) (b_in : Fin 4 → ℝ),
      (fun x => pssEvalPAExpr (exprStellarSplit a b c q E x) b_in) =
        stellarSplit a b c q (fun y => pssEvalPAExpr (E y) b_in) := by
    intro a b c q E b_in
    funext x
    dsimp [exprStellarSplit, stellarSplit]
    split_ifs <;> simp [pssEvalPAExpr] <;> ring

  have hExprSplitSkip : ∀ (a b c q x : Fin 8) (E : Fin 8 → PSSPAExpr 4),
      x ≠ a → x ≠ b → x ≠ c → x ≠ q → exprStellarSplit a b c q E x = E x := by
    intro a b c q x E ha hb hc hq
    dsimp [exprStellarSplit]
    rw [if_neg ha, if_neg hb, if_neg hc, if_neg hq]

  have hSumPiMul : ∀ (s : Fin 8) (f : Fin 8 → ℝ),
      ∑ x : Fin 8, (Pi.single s (1 : ℝ) : Fin 8 → ℝ) x * f x = f s := by
    intro s f; simp [Pi.single_apply]

  have hCollapseInvar : ∀ {a b c q : Fin 8}
      (_hCent : ∀ r : Fin 4, univBary q r = (univBary a r + univBary b r + univBary c r) / 3)
      (u : Fin 8 → ℝ),
      (∑ x : Fin 8, stellarCollapse a b c q u x = ∑ x : Fin 8, u x) ∧
      evalUnivBary (stellarCollapse a b c q u) = evalUnivBary u := by
    intro a b c q hCent u
    refine ⟨?_, ?_⟩
    · simp only [stellarCollapse, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
      ring
    · funext r
      dsimp [evalUnivBary, stellarCollapse]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_mul, add_mul,
        mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hSumPiMul]
      rw [hCent r]
      ring

  have hSplitAsPiSingle : ∀ {a b c q : Fin 8}
      (hDist : a ≠ b ∧ a ≠ c ∧ a ≠ q ∧ b ≠ c ∧ b ≠ q ∧ c ≠ q)
      (z : Fin 8 → ℝ) (hzq : z q = 0),
      let μ := min (z a) (min (z b) (z c))
      stellarSplit a b c q z =
        z - μ • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) + (3 * μ) • Pi.single q 1 := by
    intro a b c q ⟨hab, hac, haq, hbc, hbq, hcq⟩ z hzq
    funext x
    dsimp [stellarSplit]
    by_cases hxa : x = a
    · rw [hxa]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac,
        Pi.single_eq_of_ne haq]
    · by_cases hxb : x = b
      · rw [hxb]
        simp [Ne.symm hab, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab),
          Pi.single_eq_of_ne hbc, Pi.single_eq_of_ne hbq]
      · by_cases hxc : x = c
        · rw [hxc]
          simp [Ne.symm hac, Ne.symm hbc, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hac),
            Pi.single_eq_of_ne (Ne.symm hbc), Pi.single_eq_of_ne hcq]
        · by_cases hxq : x = q
          · rw [hxq]
            simp [Ne.symm haq, Ne.symm hbq, Ne.symm hcq, hzq, Pi.single_eq_same,
              Pi.single_eq_of_ne (Ne.symm haq), Pi.single_eq_of_ne (Ne.symm hbq),
              Pi.single_eq_of_ne (Ne.symm hcq)]
          · simp [hxa, hxb, hxc, hxq, Pi.single_eq_of_ne hxa, Pi.single_eq_of_ne hxb,
              Pi.single_eq_of_ne hxc, Pi.single_eq_of_ne hxq]

  have hSplitInvar : ∀ {a b c q : Fin 8}
      (hDist : a ≠ b ∧ a ≠ c ∧ a ≠ q ∧ b ≠ c ∧ b ≠ q ∧ c ≠ q)
      (hCent : ∀ r : Fin 4, univBary q r = (univBary a r + univBary b r + univBary c r) / 3)
      (z : Fin 8 → ℝ) (hzq : z q = 0),
      (∑ x : Fin 8, stellarSplit a b c q z x = ∑ x : Fin 8, z x) ∧
      evalUnivBary (stellarSplit a b c q z) = evalUnivBary z := by
    intro a b c q hDist hCent z hzq
    rw [hSplitAsPiSingle hDist z hzq]
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
      ring
    · funext r
      dsimp [evalUnivBary]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul, sub_mul,
        mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hSumPiMul]
      rw [hCent r]
      ring

  have hStepLeftInv : ∀ {a b c q : Fin 8} {T : List (List (Fin 8))}
      (hDist : a ≠ b ∧ a ≠ c ∧ a ≠ q ∧ b ≠ c ∧ b ≠ q ∧ c ≠ q)
      (hCent : ∀ r : Fin 4, univBary q r = (univBary a r + univBary b r + univBary c r) / 3)
      (hqT : ∀ L ∈ T, q ∉ L)
      {L' : List (Fin 8)} (hL' : L' ∈ stepSubdivL a b c q T)
      {u : Fin 8 → ℝ} (hu : u ∈ zhSimplexCarrier 8 L'.toFinset),
      let z := stellarCollapse a b c q u
      ∃ L ∈ T, z ∈ zhSimplexCarrier 8 L.toFinset ∧
        evalUnivBary z = evalUnivBary u ∧
        stellarSplit a b c q z = u := by
    intro a b c q T hDist hCent hqT L' hL' u ⟨hu_nn, hu_sum, hu_out⟩
    obtain ⟨hab, hac, haq, hbc, hbq, hcq⟩ := hDist
    let z := stellarCollapse a b c q u
    obtain ⟨hz_sum_eq, hz_bary⟩ := hCollapseInvar hCent u
    have hzq : z q = 0 := by
      dsimp [z, stellarCollapse]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm haq),
        Pi.single_eq_of_ne (Ne.symm hbq), Pi.single_eq_of_ne (Ne.symm hcq)]
    have hza : z a = u a + u q / 3 := by
      dsimp [z, stellarCollapse]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac,
        Pi.single_eq_of_ne haq]
    have hzb : z b = u b + u q / 3 := by
      dsimp [z, stellarCollapse]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab), Pi.single_eq_of_ne hbc,
        Pi.single_eq_of_ne hbq]
    have hzc : z c = u c + u q / 3 := by
      dsimp [z, stellarCollapse]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hac),
        Pi.single_eq_of_ne (Ne.symm hbc), Pi.single_eq_of_ne hcq]
    have hz_other : ∀ x : Fin 8, x ≠ a → x ≠ b → x ≠ c → x ≠ q → z x = u x := by
      intro x hxa hxb hxc hxq
      dsimp [z, stellarCollapse]
      simp [Pi.single_eq_of_ne hxa, Pi.single_eq_of_ne hxb, Pi.single_eq_of_ne hxc,
        Pi.single_eq_of_ne hxq]
    have hz_nn : ∀ x : Fin 8, 0 ≤ z x := by
      intro x
      have huq := hu_nn q
      by_cases hxa : x = a
      · rw [hxa, hza]; linarith [hu_nn a]
      · by_cases hxb : x = b
        · rw [hxb, hzb]; linarith [hu_nn b]
        · by_cases hxc : x = c
          · rw [hxc, hzc]; linarith [hu_nn c]
          · by_cases hxq : x = q
            · rw [hxq, hzq]
            · rw [hz_other x hxa hxb hxc hxq]; exact hu_nn x
    have hSuppAndZero : (∃ L ∈ T, ∀ y : Fin 8, y ∉ L.toFinset → z y = 0) ∧
        (u a = 0 ∨ u b = 0 ∨ u c = 0) := by
      dsimp [stepSubdivL] at hL'
      rcases List.mem_flatMap.mp hL' with ⟨L, hL, hEmit⟩
      by_cases hSub : a ∈ L ∧ b ∈ L ∧ c ∈ L
      · rw [if_pos hSub] at hEmit
        obtain ⟨haL, hbL, hcL⟩ := hSub
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hEmit
        have hFiltHelper : ∀ x₀ : Fin 8, x₀ ≠ q → L' = q :: L.filter (· != x₀) →
            u x₀ = 0 ∧ ∀ y : Fin 8, y ∉ L.toFinset → z y = 0 := by
          intro x₀ hx₀q hEqL'
          refine ⟨hu_out x₀ ?_, ?_⟩
          · rw [hEqL', List.mem_toFinset]
            simp [hx₀q]
          · intro y hyL
            have hyL' : y ∉ L := by rwa [List.mem_toFinset] at hyL
            have hya : y ≠ a := fun h => hyL' (h ▸ haL)
            have hyb : y ≠ b := fun h => hyL' (h ▸ hbL)
            have hyc : y ≠ c := fun h => hyL' (h ▸ hcL)
            by_cases hyq : y = q
            · rw [hyq, hzq]
            · rw [hz_other y hya hyb hyc hyq]
              refine hu_out y ?_
              rw [hEqL', List.mem_toFinset]
              simp [hyq, hyL']
        rcases hEmit with hEa | hEb | hEc
        · obtain ⟨hua0, hzOut⟩ := hFiltHelper a haq hEa
          exact ⟨⟨L, hL, hzOut⟩, Or.inl hua0⟩
        · obtain ⟨hub0, hzOut⟩ := hFiltHelper b hbq hEb
          exact ⟨⟨L, hL, hzOut⟩, Or.inr (Or.inl hub0)⟩
        · obtain ⟨huc0, hzOut⟩ := hFiltHelper c hcq hEc
          exact ⟨⟨L, hL, hzOut⟩, Or.inr (Or.inr huc0)⟩
      · rw [if_neg hSub] at hEmit
        have hEqL' : L' = L := List.mem_singleton.mp hEmit
        have huq0 : u q = 0 := by
          refine hu_out q ?_
          rw [hEqL', List.mem_toFinset]
          exact hqT L hL
        have hzOut : ∀ y : Fin 8, y ∉ L.toFinset → z y = 0 := by
          intro y hyL
          by_cases hyq : y = q
          · rw [hyq, hzq]
          · have huy0 : u y = 0 := hu_out y (by rwa [hEqL'])
            by_cases hya : y = a
            · rw [hya, hza]; rw [hya] at huy0; linarith
            · by_cases hyb : y = b
              · rw [hyb, hzb]; rw [hyb] at huy0; linarith
              · by_cases hyc : y = c
                · rw [hyc, hzc]; rw [hyc] at huy0; linarith
                · rw [hz_other y hya hyb hyc hyq, huy0]
        have hMiss : u a = 0 ∨ u b = 0 ∨ u c = 0 := by
          by_cases haL : a ∈ L
          · by_cases hbL : b ∈ L
            · by_cases hcL : c ∈ L
              · exact False.elim (hSub ⟨haL, hbL, hcL⟩)
              · exact Or.inr (Or.inr (hu_out c (by rw [hEqL', List.mem_toFinset]; exact hcL)))
            · exact Or.inr (Or.inl (hu_out b (by rw [hEqL', List.mem_toFinset]; exact hbL)))
          · exact Or.inl (hu_out a (by rw [hEqL', List.mem_toFinset]; exact haL))
        exact ⟨⟨L, hL, hzOut⟩, hMiss⟩
    obtain ⟨⟨L, hL, hzOut⟩, hZero⟩ := hSuppAndZero
    have hμ_ge : u q / 3 ≤ min (z a) (min (z b) (z c)) :=
      le_min (by linarith [hu_nn a]) (le_min (by linarith [hu_nn b]) (by linarith [hu_nn c]))
    have hμ_le : min (z a) (min (z b) (z c)) ≤ u q / 3 := by
      rcases hZero with hua0 | hub0 | huc0
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
    have hμ_eq : min (z a) (min (z b) (z c)) = u q / 3 := le_antisymm hμ_le hμ_ge
    have hSplitEq : stellarSplit a b c q z = u := by
      funext x
      dsimp [stellarSplit]
      rw [hμ_eq]
      by_cases hxa : x = a
      · rw [hxa]; simp [hza]
      · by_cases hxb : x = b
        · rw [hxb]; simp [Ne.symm hab, hzb]
        · by_cases hxc : x = c
          · rw [hxc]; simp [Ne.symm hac, Ne.symm hbc, hzc]
          · by_cases hxq : x = q
            · rw [hxq]; simp [Ne.symm haq, Ne.symm hbq, Ne.symm hcq]; ring
            · simp [hxa, hxb, hxc, hxq, hz_other x hxa hxb hxc hxq]
    exact ⟨L, hL, ⟨hz_nn, hz_sum_eq.trans hu_sum, hzOut⟩, hz_bary, hSplitEq⟩

  have hStepFwd : ∀ {a b c q : Fin 8} {T : List (List (Fin 8))}
      (hDist : a ≠ b ∧ a ≠ c ∧ a ≠ q ∧ b ≠ c ∧ b ≠ q ∧ c ≠ q)
      (hCent : ∀ r : Fin 4, univBary q r = (univBary a r + univBary b r + univBary c r) / 3)
      (hqT : ∀ L ∈ T, q ∉ L)
      {L : List (Fin 8)} (hL : L ∈ T)
      {z : Fin 8 → ℝ} (hz : z ∈ zhSimplexCarrier 8 L.toFinset),
      let u := stellarSplit a b c q z
      ∃ L' ∈ stepSubdivL a b c q T, u ∈ zhSimplexCarrier 8 L'.toFinset ∧
        evalUnivBary u = evalUnivBary z := by
    intro a b c q T hDist hCent hqT L hL z ⟨hz_nn, hz_sum, hz_out⟩
    have hzq : z q = 0 := hz_out q (by rw [List.mem_toFinset]; exact hqT L hL)
    obtain ⟨hu_sum_eq, hu_bary⟩ := hSplitInvar hDist hCent z hzq
    obtain ⟨hab, hac, haq, hbc, hbq, hcq⟩ := hDist
    let u := stellarSplit a b c q z
    let μ := min (z a) (min (z b) (z c))
    have hμ_nn : 0 ≤ μ := le_min (hz_nn a) (le_min (hz_nn b) (hz_nn c))
    have hμ_a : μ ≤ z a := min_le_left _ _
    have hμ_b : μ ≤ z b := le_trans (min_le_right _ _) (min_le_left _ _)
    have hμ_c : μ ≤ z c := le_trans (min_le_right _ _) (min_le_right _ _)
    have hu_nn : ∀ x : Fin 8, 0 ≤ u x := by
      intro x
      dsimp [u, stellarSplit]
      split_ifs <;> linarith [hz_nn x]
    by_cases hSub : a ∈ L ∧ b ∈ L ∧ c ∈ L
    · obtain ⟨haL, hbL, hcL⟩ := hSub
      have hSub' : a ∈ L ∧ b ∈ L ∧ c ∈ L := ⟨haL, hbL, hcL⟩
      have hOutFilt : ∀ x₀ : Fin 8, u x₀ = 0 →
          ∀ y : Fin 8, y ∉ (q :: L.filter (· != x₀)).toFinset → u y = 0 := by
        intro x₀ hux₀ y hy
        rw [List.mem_toFinset] at hy
        simp only [List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq, not_or, not_and,
          Decidable.not_not] at hy
        obtain ⟨hyq, hyFilt⟩ := hy
        by_cases hyL : y ∈ L
        · rw [hyFilt hyL]; exact hux₀
        · have hya : y ≠ a := fun h => hyL (h ▸ haL)
          have hyb : y ≠ b := fun h => hyL (h ▸ hbL)
          have hyc : y ≠ c := fun h => hyL (h ▸ hcL)
          dsimp [u, stellarSplit]
          simp [hya, hyb, hyc, hyq, hz_out y (by rwa [List.mem_toFinset])]
      rcases min_choice (z a) (min (z b) (z c)) with hMinA | hMinBC
      · have hua0 : u a = 0 := by
          change (if a = a then z a - μ else _) = 0
          rw [if_pos rfl]; dsimp [μ]; linarith [hMinA]
        refine ⟨q :: L.filter (· != a), ?_,
          ⟨hu_nn, hu_sum_eq.trans hz_sum, hOutFilt a hua0⟩, hu_bary⟩
        dsimp [stepSubdivL]
        exact List.mem_flatMap.mpr ⟨L, hL, by simp [hSub']⟩
      · rcases min_choice (z b) (z c) with hMinB | hMinC
        · have hμB : μ = z b := hMinBC.trans hMinB
          have hub0 : u b = 0 := by
            dsimp [u, stellarSplit]
            rw [if_neg (Ne.symm hab), if_pos rfl]
            change z b - μ = 0
            linarith [hμB]
          refine ⟨q :: L.filter (· != b), ?_,
            ⟨hu_nn, hu_sum_eq.trans hz_sum, hOutFilt b hub0⟩, hu_bary⟩
          dsimp [stepSubdivL]
          exact List.mem_flatMap.mpr ⟨L, hL, by simp [hSub']⟩
        · have hμC : μ = z c := hMinBC.trans hMinC
          have huc0 : u c = 0 := by
            dsimp [u, stellarSplit]
            rw [if_neg (Ne.symm hac), if_neg (Ne.symm hbc), if_pos rfl]
            change z c - μ = 0
            linarith [hμC]
          refine ⟨q :: L.filter (· != c), ?_,
            ⟨hu_nn, hu_sum_eq.trans hz_sum, hOutFilt c huc0⟩, hu_bary⟩
          dsimp [stepSubdivL]
          exact List.mem_flatMap.mpr ⟨L, hL, by simp [hSub']⟩
    · have hZeroZ : z a = 0 ∨ z b = 0 ∨ z c = 0 := by
        by_cases haL : a ∈ L
        · by_cases hbL : b ∈ L
          · by_cases hcL : c ∈ L
            · exact False.elim (hSub ⟨haL, hbL, hcL⟩)
            · exact Or.inr (Or.inr (hz_out c (by rw [List.mem_toFinset]; exact hcL)))
          · exact Or.inr (Or.inl (hz_out b (by rw [List.mem_toFinset]; exact hbL)))
        · exact Or.inl (hz_out a (by rw [List.mem_toFinset]; exact haL))
      have hμ0 : μ = 0 := by
        rcases hZeroZ with h0 | h0 | h0 <;> linarith
      have hu_eq_z : u = z := by
        funext x
        dsimp [u, stellarSplit]
        change (if x = a then z a - μ else if x = b then z b - μ else if x = c then z c - μ
          else if x = q then 3 * μ else z x) = z x
        rw [hμ0]
        split_ifs with hxa hxb hxc hxq
        · rw [hxa]; ring
        · rw [hxb]; ring
        · rw [hxc]; ring
        · rw [hxq]; linarith
        · rfl
      refine ⟨L, ?_, ?_, hu_bary⟩
      · dsimp [stepSubdivL]
        exact List.mem_flatMap.mpr ⟨L, hL, by simp [hSub]⟩
      · change u ∈ zhSimplexCarrier 8 L.toFinset
        rw [hu_eq_z]
        exact ⟨hz_nn, hz_sum, hz_out⟩

  
  
  
  have hDist1 : (0 : Fin 8) ≠ 1 ∧ (0 : Fin 8) ≠ 2 ∧ (0 : Fin 8) ≠ 4 ∧
      (1 : Fin 8) ≠ 2 ∧ (1 : Fin 8) ≠ 4 ∧ (2 : Fin 8) ≠ 4 := by decide
  have hDist2 : (3 : Fin 8) ≠ 0 ∧ (3 : Fin 8) ≠ 1 ∧ (3 : Fin 8) ≠ 5 ∧
      (0 : Fin 8) ≠ 1 ∧ (0 : Fin 8) ≠ 5 ∧ (1 : Fin 8) ≠ 5 := by decide
  have hDist3 : (3 : Fin 8) ≠ 5 ∧ (3 : Fin 8) ≠ 1 ∧ (3 : Fin 8) ≠ 6 ∧
      (5 : Fin 8) ≠ 1 ∧ (5 : Fin 8) ≠ 6 ∧ (1 : Fin 8) ≠ 6 := by decide
  have hDist4 : (3 : Fin 8) ≠ 5 ∧ (3 : Fin 8) ≠ 6 ∧ (3 : Fin 8) ≠ 7 ∧
      (5 : Fin 8) ≠ 6 ∧ (5 : Fin 8) ≠ 7 ∧ (6 : Fin 8) ≠ 7 := by decide

  have hCent1 : ∀ r : Fin 4, univBary 4 r = (univBary 0 r + univBary 1 r + univBary 2 r) / 3 := by
    intro r; fin_cases r <;> norm_num [univBary]
  have hCent2 : ∀ r : Fin 4, univBary 5 r = (univBary 3 r + univBary 0 r + univBary 1 r) / 3 := by
    intro r; fin_cases r <;> norm_num [univBary]
  have hCent3 : ∀ r : Fin 4, univBary 6 r = (univBary 3 r + univBary 5 r + univBary 1 r) / 3 := by
    intro r; fin_cases r <;> norm_num [univBary]
  have hCent4 : ∀ r : Fin 4, univBary 7 r = (univBary 3 r + univBary 5 r + univBary 6 r) / 3 := by
    intro r; fin_cases r <;> norm_num [univBary]

  let E₀ : Fin 8 → PSSPAExpr 4 := fun s =>
    if hs : s.val < 4 then .var (baryPerm j ⟨s.val, hs⟩) else .const 0
  let E₁ : Fin 8 → PSSPAExpr 4 := exprStellarSplit 0 1 2 4 E₀
  let E₂ : Fin 8 → PSSPAExpr 4 := exprStellarSplit 3 0 1 5 E₁
  let E₃ : Fin 8 → PSSPAExpr 4 := exprStellarSplit 3 5 1 6 E₂
  let E₄ : Fin 8 → PSSPAExpr 4 := exprStellarSplit 3 5 6 7 E₃
  let univExpr : Fin 8 → PSSPAExpr 4 :=
    match j.val with | 0 => E₁ | 1 => E₂ | 2 => E₃ | _ => E₄
  let es8 : Fin 8 → PSSPAExpr 4 := fun u => univExpr (shellToSlot j u)
  let Ψ8 : (Fin 4 → ℝ) → (Fin 8 → ℝ) := fun b u => pssEvalPAExpr (es8 u) b
  let B8 : (Fin 8 → ℝ) → (Fin 4 → ℝ) := fun z q =>
    ∑ u : Fin 8, z u * slotBary j (shellToSlot j u) q
  let L8 : (Fin 8 → ℝ) → R3 := fun z => ∑ u : Fin 8, z u • pos8 j u

  have hL8_eq : ∀ z : Fin 8 → ℝ, L8 z = pssTetEval pssModelPyr3 (B8 z) :=
    fun z => hPyrEval_lin z (fun u => slotBary j (shellToSlot j u))

  have hB8_as_univ : ∀ (z : Fin 8 → ℝ) (q : Fin 4),
      B8 z q = evalUnivBary (fun s => z (slotToShell j s)) (baryPerm j q) := by
    intro z q
    dsimp [B8, evalUnivBary, slotBary]
    rw [← Equiv.sum_comp (slotEquiv j)]
    refine Finset.sum_congr rfl fun s _ => ?_
    change z (slotToShell j s) * univBary (shellToSlot j (slotToShell j s)) (baryPerm j q) =
      z (slotToShell j s) * univBary s (baryPerm j q)
    rw [hShellSlot j s]

  have hBaseT0Eq : ∀ {L₀ : List (Fin 8)} (hL₀ : L₀ ∈ T₀)
      {v₀ : Fin 8 → ℝ} (hv₀ : v₀ ∈ zhSimplexCarrier 8 L₀.toFinset)
      {b : Fin 4 → ℝ} (hb : ∀ q : Fin 4, b q = evalUnivBary v₀ (baryPerm j q)),
      (fun s => pssEvalPAExpr (E₀ s) b) = v₀ := by
    intro L₀ hL₀ v₀ ⟨_, _, hv₀_out⟩ b hb
    have hEqL0 : L₀ = [0, 1, 2, 3] := List.mem_singleton.mp hL₀
    rw [hEqL0] at hv₀_out
    have hv4 : v₀ 4 = 0 := hv₀_out 4 (by simp)
    have hv5 : v₀ 5 = 0 := hv₀_out 5 (by simp)
    have hv6 : v₀ 6 = 0 := hv₀_out 6 (by simp)
    have hv7 : v₀ 7 = 0 := hv₀_out 7 (by simp)
    have hEval0 : ∀ r : Fin 4, evalUnivBary v₀ r = v₀ ⟨r.val, by omega⟩ := by
      intro r
      rw [show evalUnivBary v₀ r = ∑ s : Fin 8, v₀ s * univBary s r from rfl, Fin.sum_univ_eight]
      fin_cases r <;> simp [univBary, hv4, hv5, hv6, hv7]
    funext s
    fin_cases s
    · dsimp [E₀, pssEvalPAExpr]; rw [hb, hBaryPerm_inv, hEval0]; rfl
    · dsimp [E₀, pssEvalPAExpr]; rw [hb, hBaryPerm_inv, hEval0]; rfl
    · dsimp [E₀, pssEvalPAExpr]; rw [hb, hBaryPerm_inv, hEval0]; rfl
    · dsimp [E₀, pssEvalPAExpr]; rw [hb, hBaryPerm_inv, hEval0]; rfl
    · simp [E₀, pssEvalPAExpr, hv4]
    · simp [E₀, pssEvalPAExpr, hv5]
    · simp [E₀, pssEvalPAExpr, hv6]
    · simp [E₀, pssEvalPAExpr, hv7]

  have hInitBary : ∀ {b : Fin 4 → ℝ},
      (∀ q : Fin 4, 0 ≤ b q) → ∑ q : Fin 4, b q = 1 →
      let v_init : Fin 8 → ℝ := fun s => pssEvalPAExpr (E₀ s) b
      v_init ∈ zhSimplexCarrier 8 ([0, 1, 2, 3] : List (Fin 8)).toFinset ∧
        evalUnivBary v_init = fun r => b (baryPerm j r) := by
    intro b hb_nn hb_sum
    let v_init : Fin 8 → ℝ := fun s => pssEvalPAExpr (E₀ s) b
    have hb4 : b 0 + b 1 + b 2 + b 3 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hb_sum
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro s
      fin_cases s <;> simp [v_init, E₀, pssEvalPAExpr, hb_nn]
    · rw [Fin.sum_univ_eight]
      by_cases hj2 : j = 2
      · simp [v_init, E₀, pssEvalPAExpr, baryPerm, hj2]
        linarith
      · simp [v_init, E₀, pssEvalPAExpr, baryPerm, hj2]
        linarith
    · intro s hs
      rw [List.mem_toFinset] at hs
      fin_cases s <;> simp [v_init, E₀, pssEvalPAExpr] at hs ⊢
    · funext r
      dsimp [evalUnivBary]
      rw [Fin.sum_univ_eight]
      fin_cases r <;> simp [v_init, E₀, pssEvalPAExpr, univBary]

  have hPullSimpL : ∀ {L : List (Fin 8)} {σ : Fin 8 × Fin 8 × Fin 8 × Fin 8} {z : Fin 8 → ℝ},
      (∀ u : Fin 8, u ∈ L.map (slotToShell j) ↔ inTuple4 u σ) →
      z ∈ zhSimplexCarrier 8 (zhTetFinset σ) →
      (fun s => z (slotToShell j s)) ∈ zhSimplexCarrier 8 L.toFinset := by
    intro L σ z hEqMem ⟨hz_nn, hz_sum, hz_out⟩
    refine ⟨fun s => hz_nn (slotToShell j s), ?_, ?_⟩
    · exact (Equiv.sum_comp (slotEquiv j) z).trans hz_sum
    · intro s hs
      rw [List.mem_toFinset] at hs
      refine hz_out (slotToShell j s) (fun hmem => hs ?_)
      rw [hInTupleIff, ← hEqMem] at hmem
      rcases List.mem_map.mp hmem with ⟨s', hs'_mem, hs'_eq⟩
      have heq : s' = s := by
        have := congrArg (shellToSlot j) hs'_eq
        rwa [hShellSlot, hShellSlot] at this
      rwa [← heq]

  have hPushSimpL : ∀ {L : List (Fin 8)} {σ : Fin 8 × Fin 8 × Fin 8 × Fin 8} {u : Fin 8 → ℝ},
      (∀ u' : Fin 8, inTuple4 u' σ ↔ u' ∈ L.map (slotToShell j)) →
      u ∈ zhSimplexCarrier 8 L.toFinset →
      (fun u' => u (shellToSlot j u')) ∈ zhSimplexCarrier 8 (zhTetFinset σ) := by
    intro L σ u hEqMem ⟨hu_nn, hu_sum, hu_out⟩
    refine ⟨fun u' => hu_nn (shellToSlot j u'), ?_, ?_⟩
    · exact (Equiv.sum_comp (slotEquiv j).symm u).trans hu_sum
    · intro u' hu'
      refine hu_out (shellToSlot j u') (fun hmem => hu' ?_)
      rw [List.mem_toFinset] at hmem
      rw [hInTupleIff, hEqMem, ← hSlotShell j u']
      exact List.mem_map_of_mem hmem

  have hFwd8 : ∀ σ ∈ pssLayer12 m8 i8, i8 j ∈ zhTetFinset σ →
      ∀ z ∈ zhSimplexCarrier 8 (zhTetFinset σ),
      let b := B8 z
      (∀ q : Fin 4, 0 ≤ b q) ∧
      ∑ q : Fin 4, b q = 1 ∧
      L8 z = pssTetEval pssModelPyr3 b ∧
      Ψ8 b = z := by
    intro σ hσ hiσ z hz
    let b := B8 z
    have hb_nn : ∀ q : Fin 4, 0 ≤ b q := by
      intro q
      exact Finset.sum_nonneg fun u _ => mul_nonneg (hz.1 u) (hSlotBary_nn j _ q)
    have hb_sum : ∑ q : Fin 4, b q = 1 := by
      dsimp [b, B8]
      rw [Finset.sum_comm]
      have h1 : ∀ u : Fin 8,
          ∑ q : Fin 4, z u * slotBary j (shellToSlot j u) q = z u := by
        intro u
        rw [← Finset.mul_sum, hSlotBary_sum, mul_one]
      simp_rw [h1]
      exact hz.2.1
    obtain ⟨L_m, hLm_mem, hLm_iff⟩ := hUnivStarBwdL j σ hσ ((hInTupleIff _ _).mp hiσ)
    let u : Fin 8 → ℝ := fun s => z (slotToShell j s)
    have hu_mem : u ∈ zhSimplexCarrier 8 L_m.toFinset := hPullSimpL hLm_iff hz
    have hUnivEvalEq : (fun s => pssEvalPAExpr (univExpr s) b) = u := by
      have hEval1 : (fun s => pssEvalPAExpr (E₁ s) b) =
          stellarSplit 0 1 2 4 (fun s => pssEvalPAExpr (E₀ s) b) := hExprSplitEval 0 1 2 4 E₀ b
      have hEval2 : (fun s => pssEvalPAExpr (E₂ s) b) =
          stellarSplit 3 0 1 5 (fun s => pssEvalPAExpr (E₁ s) b) := hExprSplitEval 3 0 1 5 E₁ b
      have hEval3 : (fun s => pssEvalPAExpr (E₃ s) b) =
          stellarSplit 3 5 1 6 (fun s => pssEvalPAExpr (E₂ s) b) := hExprSplitEval 3 5 1 6 E₂ b
      have hEval4 : (fun s => pssEvalPAExpr (E₄ s) b) =
          stellarSplit 3 5 6 7 (fun s => pssEvalPAExpr (E₃ s) b) := hExprSplitEval 3 5 6 7 E₃ b
      fin_cases j
      · change (fun s => pssEvalPAExpr (E₁ s) b) = u
        dsimp [univTetsOf] at hLm_mem
        obtain ⟨L₀, hL₀, hv₀, hbary₀, hsp1⟩ := hStepLeftInv hDist1 hCent1 hFresh0 hLm_mem hu_mem
        have hE0 : (fun s => pssEvalPAExpr (E₀ s) b) = stellarCollapse 0 1 2 4 u :=
          hBaseT0Eq hL₀ hv₀ (fun q => (hB8_as_univ z q).trans (congrFun hbary₀.symm _))
        rw [hEval1, hE0, hsp1]
      · change (fun s => pssEvalPAExpr (E₂ s) b) = u
        dsimp [univTetsOf] at hLm_mem
        obtain ⟨L₁, hL₁, hv₁, hbary₁, hsp2⟩ := hStepLeftInv hDist2 hCent2 hFresh1 hLm_mem hu_mem
        obtain ⟨L₀, hL₀, hv₀, hbary₀, hsp1⟩ := hStepLeftInv hDist1 hCent1 hFresh0 hL₁ hv₁
        have hE0 : (fun s => pssEvalPAExpr (E₀ s) b) =
            stellarCollapse 0 1 2 4 (stellarCollapse 3 0 1 5 u) :=
          hBaseT0Eq hL₀ hv₀ (fun q =>
            (hB8_as_univ z q).trans (congrFun (hbary₀.trans hbary₁).symm _))
        rw [hEval2, hEval1, hE0, hsp1, hsp2]
      · change (fun s => pssEvalPAExpr (E₃ s) b) = u
        dsimp [univTetsOf] at hLm_mem
        obtain ⟨L₂, hL₂, hv₂, hbary₂, hsp3⟩ := hStepLeftInv hDist3 hCent3 hFresh2 hLm_mem hu_mem
        obtain ⟨L₁, hL₁, hv₁, hbary₁, hsp2⟩ := hStepLeftInv hDist2 hCent2 hFresh1 hL₂ hv₂
        obtain ⟨L₀, hL₀, hv₀, hbary₀, hsp1⟩ := hStepLeftInv hDist1 hCent1 hFresh0 hL₁ hv₁
        have hE0 : (fun s => pssEvalPAExpr (E₀ s) b) =
            stellarCollapse 0 1 2 4 (stellarCollapse 3 0 1 5 (stellarCollapse 3 5 1 6 u)) :=
          hBaseT0Eq hL₀ hv₀ (fun q =>
            (hB8_as_univ z q).trans (congrFun (hbary₀.trans (hbary₁.trans hbary₂)).symm _))
        rw [hEval3, hEval2, hEval1, hE0, hsp1, hsp2, hsp3]
      · change (fun s => pssEvalPAExpr (E₄ s) b) = u
        dsimp [univTetsOf] at hLm_mem
        obtain ⟨L₃, hL₃, hv₃, hbary₃, hsp4⟩ := hStepLeftInv hDist4 hCent4 hFresh3 hLm_mem hu_mem
        obtain ⟨L₂, hL₂, hv₂, hbary₂, hsp3⟩ := hStepLeftInv hDist3 hCent3 hFresh2 hL₃ hv₃
        obtain ⟨L₁, hL₁, hv₁, hbary₁, hsp2⟩ := hStepLeftInv hDist2 hCent2 hFresh1 hL₂ hv₂
        obtain ⟨L₀, hL₀, hv₀, hbary₀, hsp1⟩ := hStepLeftInv hDist1 hCent1 hFresh0 hL₁ hv₁
        have hE0 : (fun s => pssEvalPAExpr (E₀ s) b) =
            stellarCollapse 0 1 2 4 (stellarCollapse 3 0 1 5
              (stellarCollapse 3 5 1 6 (stellarCollapse 3 5 6 7 u))) :=
          hBaseT0Eq hL₀ hv₀ (fun q =>
            (hB8_as_univ z q).trans
              (congrFun (hbary₀.trans (hbary₁.trans (hbary₂.trans hbary₃))).symm _))
        rw [hEval4, hEval3, hEval2, hEval1, hE0, hsp1, hsp2, hsp3, hsp4]
    have hΨ8_eq : Ψ8 b = z := by
      funext u'
      change (fun s => pssEvalPAExpr (univExpr s) b) (shellToSlot j u') = z u'
      rw [hUnivEvalEq]
      dsimp [u]
      rw [hSlotShell j u']
    exact ⟨hb_nn, hb_sum, hL8_eq z, hΨ8_eq⟩

  have hInv8 : ∀ b : Fin 4 → ℝ,
      (∀ q : Fin 4, 0 ≤ b q) → ∑ q : Fin 4, b q = 1 →
      (∃ σ ∈ pssLayer12 m8 i8, i8 j ∈ zhTetFinset σ ∧
        Ψ8 b ∈ zhSimplexCarrier 8 (zhTetFinset σ)) ∧
      B8 (Ψ8 b) = b ∧
      L8 (Ψ8 b) = pssTetEval pssModelPyr3 b := by
    intro b hb_nn hb_sum
    obtain ⟨hv_init, hbary_init⟩ := hInitBary hb_nn hb_sum
    have hL0 : ([0, 1, 2, 3] : List (Fin 8)) ∈ T₀ := List.mem_singleton.mpr rfl
    obtain ⟨L₁, hL₁, hu₁, hb₁⟩ := hStepFwd hDist1 hCent1 hFresh0 hL0 hv_init
    obtain ⟨L₂, hL₂, hu₂, hb₂⟩ := hStepFwd hDist2 hCent2 hFresh1 hL₁ hu₁
    obtain ⟨L₃, hL₃, hu₃, hb₃⟩ := hStepFwd hDist3 hCent3 hFresh2 hL₂ hu₂
    obtain ⟨L₄, hL₄, hu₄, hb₄⟩ := hStepFwd hDist4 hCent4 hFresh3 hL₃ hu₃
    have hEval1 : (fun s => pssEvalPAExpr (E₁ s) b) =
        stellarSplit 0 1 2 4 (fun s => pssEvalPAExpr (E₀ s) b) := hExprSplitEval 0 1 2 4 E₀ b
    have hEval2 : (fun s => pssEvalPAExpr (E₂ s) b) =
        stellarSplit 3 0 1 5 (fun s => pssEvalPAExpr (E₁ s) b) := hExprSplitEval 3 0 1 5 E₁ b
    have hEval3 : (fun s => pssEvalPAExpr (E₃ s) b) =
        stellarSplit 3 5 1 6 (fun s => pssEvalPAExpr (E₂ s) b) := hExprSplitEval 3 5 1 6 E₂ b
    have hEval4 : (fun s => pssEvalPAExpr (E₄ s) b) =
        stellarSplit 3 5 6 7 (fun s => pssEvalPAExpr (E₃ s) b) := hExprSplitEval 3 5 6 7 E₃ b
    let u_out : Fin 8 → ℝ := fun s => pssEvalPAExpr (univExpr s) b
    have hStage : ∃ L_m ∈ univTetsOf j,
        u_out ∈ zhSimplexCarrier 8 L_m.toFinset ∧
        evalUnivBary u_out = fun r => b (baryPerm j r) := by
      fin_cases j
      · refine ⟨L₁, hL₁, ?_, ?_⟩
        · change (fun s => pssEvalPAExpr (E₁ s) b) ∈ _; rw [hEval1]; exact hu₁
        · change evalUnivBary (fun s => pssEvalPAExpr (E₁ s) b) = _
          rw [hEval1]; exact hb₁.trans hbary_init
      · refine ⟨L₂, hL₂, ?_, ?_⟩
        · change (fun s => pssEvalPAExpr (E₂ s) b) ∈ _; rw [hEval2, hEval1]; exact hu₂
        · change evalUnivBary (fun s => pssEvalPAExpr (E₂ s) b) = _
          rw [hEval2, hEval1]; exact hb₂.trans (hb₁.trans hbary_init)
      · refine ⟨L₃, hL₃, ?_, ?_⟩
        · change (fun s => pssEvalPAExpr (E₃ s) b) ∈ _; rw [hEval3, hEval2, hEval1]; exact hu₃
        · change evalUnivBary (fun s => pssEvalPAExpr (E₃ s) b) = _
          rw [hEval3, hEval2, hEval1]; exact hb₃.trans (hb₂.trans (hb₁.trans hbary_init))
      · refine ⟨L₄, hL₄, ?_, ?_⟩
        · change (fun s => pssEvalPAExpr (E₄ s) b) ∈ _
          rw [hEval4, hEval3, hEval2, hEval1]; exact hu₄
        · change evalUnivBary (fun s => pssEvalPAExpr (E₄ s) b) = _
          rw [hEval4, hEval3, hEval2, hEval1]
          exact hb₄.trans (hb₃.trans (hb₂.trans (hb₁.trans hbary_init)))
    obtain ⟨L_m, hLm_mem, hu_out_mem, hu_out_bary⟩ := hStage
    obtain ⟨σ, hσ, hiσ_tup, hσ_iff⟩ := hUnivStarFwdL j L_m hLm_mem
    have hiσ : i8 j ∈ zhTetFinset σ := (hInTupleIff _ _).mpr hiσ_tup
    have hΨ8_mem : Ψ8 b ∈ zhSimplexCarrier 8 (zhTetFinset σ) :=
      hPushSimpL hσ_iff hu_out_mem
    have hB8_Ψ8 : B8 (Ψ8 b) = b := by
      funext q
      rw [hB8_as_univ (Ψ8 b) q]
      have hPullΨ : (fun s => Ψ8 b (slotToShell j s)) = u_out := by
        funext s
        change u_out (shellToSlot j (slotToShell j s)) = u_out s
        rw [hShellSlot j s]
      rw [hPullΨ, hu_out_bary]
      dsimp
      rw [hBaryPerm_inv]
    refine ⟨⟨σ, hσ, hiσ, hΨ8_mem⟩, hB8_Ψ8, ?_⟩
    rw [hL8_eq (Ψ8 b), hB8_Ψ8]

  have hLink8 : ∀ b : Fin 4 → ℝ, (∀ q : Fin 4, 0 ≤ b q) →
      ((Ψ8 b) (i8 j) = 0 ↔ (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0)) := by
    intro b hb_nn
    have hSlot4_j : shellToSlot j (i8 j) = 4 := (hSlot4 j).2
    have hE2_4 : E₂ 4 = E₁ 4 := hExprSplitSkip 3 0 1 5 4 E₁
      (by decide) (by decide) (by decide) (by decide)
    have hE3_4 : E₃ 4 = E₁ 4 := (hExprSplitSkip 3 5 1 6 4 E₂
      (by decide) (by decide) (by decide) (by decide)).trans hE2_4
    have hE4_4 : E₄ 4 = E₁ 4 := (hExprSplitSkip 3 5 6 7 4 E₃
      (by decide) (by decide) (by decide) (by decide)).trans hE3_4
    have hUniv4_eq_E1 : univExpr 4 = E₁ 4 := by
      fin_cases j
      · rfl
      · exact hE2_4
      · exact hE3_4
      · exact hE4_4
    have hE1_4_eval : pssEvalPAExpr (E₁ 4) b =
        3 * min (b (baryPerm j 0)) (min (b (baryPerm j 1)) (b (baryPerm j 2))) := by
      dsimp [E₁, exprStellarSplit, E₀, pssEvalPAExpr]
    have hΨ8_val : (Ψ8 b) (i8 j) =
        3 * min (b (baryPerm j 0)) (min (b (baryPerm j 1)) (b (baryPerm j 2))) := by
      change pssEvalPAExpr (univExpr (shellToSlot j (i8 j))) b = _
      rw [hSlot4_j, hUniv4_eq_E1, hE1_4_eval]
    rw [hΨ8_val]
    let x := b (baryPerm j 0)
    let y := b (baryPerm j 1)
    let w_c := b (baryPerm j 2)
    have hx : 0 ≤ x := hb_nn _
    have hy : 0 ≤ y := hb_nn _
    have hw : 0 ≤ w_c := hb_nn _
    have hMinZero : 3 * min x (min y w_c) = 0 ↔ (x = 0 ∨ y = 0 ∨ w_c = 0) := by
      constructor
      · intro h3
        have hm0 : min x (min y w_c) = 0 := by linarith
        rcases min_choice x (min y w_c) with h1 | h2
        · exact Or.inl (h1.symm.trans hm0)
        · rcases min_choice y w_c with h3' | h4'
          · exact Or.inr (Or.inl (h3'.symm.trans (h2.symm.trans hm0)))
          · exact Or.inr (Or.inr (h4'.symm.trans (h2.symm.trans hm0)))
      · intro hOr
        have hm_nn : 0 ≤ min x (min y w_c) := le_min hx (le_min hy hw)
        have hm_le : min x (min y w_c) ≤ 0 := by
          rcases hOr with h0 | h0 | h0
          · exact le_trans (min_le_left _ _) (le_of_eq h0)
          · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_of_eq h0))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_of_eq h0))
        linarith
    rw [hMinZero]
    dsimp [x, y, w_c]
    by_cases hj2 : j = 2
    · have hp0 : baryPerm j 0 = 0 := by simp [baryPerm, hj2]
      have hp1 : baryPerm j 1 = 2 := by simp [baryPerm, hj2]
      have hp2 : baryPerm j 2 = 1 := by simp [baryPerm, hj2]
      rw [hp0, hp1, hp2]
      constructor
      · rintro (h0 | h2 | h1)
        · exact Or.inl h0
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h1)
      · rintro (h0 | h1 | h2)
        · exact Or.inl h0
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
    · have hp0 : baryPerm j 0 = 0 := by simp [baryPerm, hj2]
      have hp1 : baryPerm j 1 = 1 := by simp [baryPerm, hj2]
      have hp2 : baryPerm j 2 = 2 := by simp [baryPerm, hj2]
      rw [hp0, hp1, hp2]

  have hBdry8 : ∀ σ ∈ pssLayer12 m8 i8, ∀ z ∈ zhSimplexCarrier 8 (zhTetFinset σ),
      (∃ q : Fin 4, z ∈ zhSimplexCarrier 8 (bdryFace8 q)) ↔ B8 z 3 = 0 := by
    intro σ hσ z ⟨hz_nn, hz_sum, hz_out⟩
    have hB8_3 : B8 z 3 =
        z 0 + (1 / 3 : ℝ) * z 1 + (4 / 9 : ℝ) * z 2 + (16 / 27 : ℝ) * z 3 := by
      dsimp [B8]
      rw [Fin.sum_univ_eight]
      fin_cases j <;>
        (simp [slotBary, univBary, baryPerm, shellToSlot]; ring)
    rw [hB8_3]
    constructor
    · rintro ⟨q, _, _, hzb_out⟩
      obtain ⟨h0, h1, h2, h3⟩ := hMOutBdry8 q
      rw [hzb_out 0 h0, hzb_out 1 h1, hzb_out 2 h2, hzb_out 3 h3]
      ring
    · intro hSum0
      have hz0 := hz_nn 0
      have hz1 := hz_nn 1
      have hz2 := hz_nn 2
      have hz3 := hz_nn 3
      have h0 : z 0 = 0 := by linarith
      have h1 : z 1 = 0 := by linarith
      have h2 : z 2 = 0 := by linarith
      have h3 : z 3 = 0 := by linarith
      obtain ⟨q, hq_out_tup⟩ := hLayerMissingIL σ hσ
      have hq_out : i8 q ∉ zhTetFinset σ := fun hm => hq_out_tup ((hInTupleIff _ _).mp hm)
      have hzq : z (i8 q) = 0 := hz_out (i8 q) hq_out
      refine ⟨q, hz_nn, hz_sum, ?_⟩
      intro y hy
      rcases hOutBdry8Cases q y hy with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact hzq

  
  
  
  let pos_Ij : Fin (n + 8) → R3 := fun k =>
    if hk : n ≤ k.val then pos8 j ⟨k.val - n, by have hk_lt : k.val < n + 8 := k.isLt; omega⟩ else 0
  let es_Ij : Fin (n + 8) → PSSPAExpr 4 := fun k =>
    if hk : n ≤ k.val then es8 ⟨k.val - n, by have hk_lt : k.val < n + 8 := k.isLt; omega⟩ else .const 0

  refine ⟨pos_Ij, es_Ij, ?_⟩
  let L_Ij : (Fin (n + 8) → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_Ij
  let Ψ_Ij : (Fin 4 → ℝ) → (Fin (n + 8) → ℝ) := fun b k => pssEvalPAExpr (es_Ij k) b

  have hPos_ι8 : ∀ u : Fin 8, pos_Ij (ι8 u) = pos8 j u := by
    intro u
    dsimp [pos_Ij, ι8, Fin.natAdd]
    have hge : n ≤ n + u.val := Nat.le_add_right n u.val
    rw [dif_pos hge]
    congr 1; ext; dsimp; omega

  have hΨ_lift : ∀ b : Fin 4 → ℝ, Ψ_Ij b = lift8 (Ψ8 b) := by
    intro b; funext k
    dsimp [Ψ_Ij, es_Ij, lift8, Ψ8]
    split_ifs with hk
    · rfl
    · rfl

  have hL_eq_L8 : ∀ w : Fin (n + 8) → ℝ, L_Ij w = L8 (π8 w) := by
    intro w
    dsimp [L_Ij]
    rw [Fintype.linearCombination_apply]
    change ∑ k : Fin (n + 8), w k • pos_Ij k = ∑ u : Fin 8, π8 w u • pos8 j u
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin n, w (Fin.castAdd 8 i) • pos_Ij (Fin.castAdd 8 i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hlt : ¬ (n ≤ (Fin.castAdd 8 i).val) := by simp [Fin.castAdd]
      have hp0 : pos_Ij (Fin.castAdd 8 i) = 0 := dif_neg hlt
      rw [hp0, smul_zero]
    have h2 : ∑ u : Fin 8, w (Fin.natAdd n u) • pos_Ij (Fin.natAdd n u) =
        ∑ u : Fin 8, π8 w u • pos8 j u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      change π8 w u • pos_Ij (ι8 u) = π8 w u • pos8 j u
      rw [hPos_ι8 u]
    rw [h1, h2, zero_add]

  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    change pos_Ij v = 0
    rw [hv_eq, hPos_ι8, hPos8_base]
  · 
    intro τ hτ hvτ
    obtain ⟨σ, hσ, hiσ, rfl⟩ := (hStarTetIff τ).mp ⟨hτ, hvτ⟩
    dsimp [mapTet8]
    rw [hPos_ι8, hPos_ι8, hPos_ι8, hPos_ι8]
    exact ⟨hPos8_det σ hσ hiσ, hPos8_mem σ.1, hPos8_mem σ.2.1,
      hPos8_mem σ.2.2.1, hPos8_mem σ.2.2.2⟩
  · 
    rintro w ⟨τ, hτ, hvτ, hw_simp⟩
    obtain ⟨σ, hσ, hiσ, rfl⟩ := (hStarTetIff τ).mp ⟨hτ, hvτ⟩
    change w ∈ zhSimplexCarrier (n + 8) (zhTetFinset (mapTet8 σ)) at hw_simp
    rw [hMapTetFinset] at hw_simp
    obtain ⟨hlw, hz_simp⟩ := hSimpProj (zhTetFinset σ) w hw_simp
    let z := π8 w
    obtain ⟨hb_nn, hb_sum, hL8_z, hΨ8_z⟩ := hFwd8 σ hσ hiσ z hz_simp
    let b := B8 z
    have hΨ_b : Ψ_Ij b = w := by
      rw [hΨ_lift b, hΨ8_z]
      exact hlw
    refine ⟨b, hb_nn, hb_sum, ?_, hΨ_b, ?_, ?_⟩
    · change L_Ij w = pssTetEval pssModelPyr3 b
      rw [hL_eq_L8 w]
      exact hL8_z
    · change w ∈ M₀.bdryCarrier ↔ b 3 = 0
      rw [← hΨ_b, hΨ_lift b, hΨ8_z]
      exact (hBdryLiftIff z).trans (hBdry8 σ hσ z hz_simp)
    · change w v = 0 ↔ _
      rw [← hΨ_b, hΨ_lift b, hv_eq]
      change (π8 (lift8 (Ψ8 b))) (i8 j) = 0 ↔ _
      rw [hπ_lift]
      exact hLink8 b hb_nn
  · 
    intro b hb_nn hb_sum
    obtain ⟨⟨σ, hσ, hiσ, hΨ8_mem⟩, hB8_Ψ8, hL8_Ψ8⟩ := hInv8 b hb_nn hb_sum
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨hmap_mem, hv_map⟩ := (hStarTetIff (mapTet8 σ)).mpr ⟨σ, hσ, hiσ, rfl⟩
      refine ⟨mapTet8 σ, hmap_mem, hv_map, ?_⟩
      change Ψ_Ij b ∈ zhSimplexCarrier (n + 8) (zhTetFinset (mapTet8 σ))
      rw [hΨ_lift b, hMapTetFinset]
      exact hSimpLift (zhTetFinset σ) (Ψ8 b) hΨ8_mem
    · change L_Ij (Ψ_Ij b) = pssTetEval pssModelPyr3 b
      rw [hL_eq_L8 (Ψ_Ij b), hΨ_lift b, hπ_lift]
      exact hL8_Ψ8
    · change Ψ_Ij b ∈ M₀.bdryCarrier ↔ b 3 = 0
      rw [hΨ_lift b, hBdryLiftIff (Ψ8 b), hBdry8 σ hσ (Ψ8 b) hΨ8_mem, hB8_Ψ8]
    · change (Ψ_Ij b) v = 0 ↔ _
      rw [hΨ_lift b, hv_eq]
      change (π8 (lift8 (Ψ8 b))) (i8 j) = 0 ↔ _
      rw [hπ_lift]
      exact hLink8 b hb_nn


theorem shell_puncture_vertex_star_charts : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      (let M₀ := pssCombMan W₁₁ t₀
       ∀ f : Finset (Fin M₀.n),
         M₀.isBdryFace f ↔
           ∃ j : Fin 4, f = ({pssVertIn W₁₁.n 0, pssVertIn W₁₁.n 1,
             pssVertIn W₁₁.n 2, pssVertIn W₁₁.n 3} : Finset (Fin M₀.n)).erase (pssVertIn W₁₁.n j)) →
      (∃ (Θ_tet Θ_tet_inv : R3 → R3),
        let K_tet := polyCellSet (tetCell pssModelTet3)
        IsPLHomeoOn K_tet (closedCube3 1) Θ_tet Θ_tet_inv ∧
        Θ_tet 0 = 0 ∧
        Θ_tet '' (K_tet \ interior K_tet) = closedCube3 1 \ openCube3 1) →
      (∃ (Θ_pyr Θ_pyr_inv : R3 → R3),
        let P_std := polyCellSet (tetCell pssModelPyr3)
        let P_std_upper := {y : R3 | y ∈ P_std ∧
          (tetBary0 pssModelPyr3 y = 0 ∨ tetBary1 pssModelPyr3 y = 0 ∨ tetBary2 pssModelPyr3 y = 0)}
        let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
        IsPLHomeoOn P_std H_plus Θ_pyr Θ_pyr_inv ∧
        Θ_pyr 0 = 0 ∧
        Θ_pyr '' {y : R3 | y ∈ P_std ∧ y 2 = 0} = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
        Θ_pyr '' P_std_upper = {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) →
      (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
        IsPolyCellPartition X cells →
        ∃ cells' : List PolyCell3,
          IsPolyCellPartition X cells' ∧
          (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
          (∀ Q ∈ cells', ∀ p ∈ planes,
            (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x))) →
      let M₀ := pssCombMan W₁₁ t₀
      ∀ v : Fin M₀.n,
        ((∀ f : Finset (Fin M₀.n), M₀.isBdryFace f → v ∉ f) →
          ∃ (φ_v : (Fin M₀.n → ℝ) → R3) (ψ_v : R3 → (Fin M₀.n → ℝ)),
            ContinuousOn φ_v (M₀.closedStar v) ∧
            IsZHChartPAOn (closedCube3 1) ψ_v ∧
            (∀ t ∈ M₀.tets, v ∈ zhTetFinset t →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M₀.n t)) ∧
            Set.MapsTo φ_v (M₀.closedStar v) (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (M₀.closedStar v) ∧
            (∀ w ∈ M₀.closedStar v, ψ_v (φ_v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v 1) = 0 ∧
            φ_v '' {w ∈ M₀.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
        ((∃ f : Finset (Fin M₀.n), M₀.isBdryFace f ∧ v ∈ f) →
          ∃ (φ_v : (Fin M₀.n → ℝ) → R3) (ψ_v : R3 → (Fin M₀.n → ℝ)),
            let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
            ContinuousOn φ_v (M₀.closedStar v) ∧
            IsZHChartPAOn H_plus ψ_v ∧
            (∀ t ∈ M₀.tets, v ∈ zhTetFinset t →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M₀.n t)) ∧
            Set.MapsTo φ_v (M₀.closedStar v) H_plus ∧
            Set.MapsTo ψ_v H_plus (M₀.closedStar v) ∧
            (∀ w ∈ M₀.closedStar v, ψ_v (φ_v w) = w) ∧
            (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v 1) = 0 ∧
            φ_v '' (M₀.closedStar v ∩ M₀.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
            φ_v '' {w ∈ M₀.closedStar v | w v = 0} =
              {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) :=
by
  classical
  intro W₁₁ t₀ hMan hBdryEmpty ht₀ hBdryEq hTetChart hPyrChart hRefiner
  let M₀ : ZHCombMan3 := pssCombMan W₁₁ t₀
  change ∀ v : Fin M₀.n, _

  obtain ⟨Θ_tet, Θ_tet_inv, hPL_tet, hΘtet0, hΘtetBdry⟩ := hTetChart
  obtain ⟨Θ_pyr, Θ_pyr_inv, hPL_pyr, hΘpyr0, hΘpyrFloor, hΘpyrUpper⟩ := hPyrChart
  obtain ⟨hPALattice, hTetBaryPA, hTetBaryFacts, hTetPullback⟩ :=
    pss_pa_lattice_and_tet_pullback hRefiner poly_cell_partition_restriction_and_pullback

  have hCard4_t0 : (zhTetFinset t₀).card = 4 := hMan.2.2.1 t₀ ht₀

  have hNoBdryW : ∀ (u : Fin W₁₁.n) (f : Finset (Fin W₁₁.n)), W₁₁.isBdryFace f → u ∉ f := by
    intro u f hf _
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hf.1
    let w₀ : Fin W₁₁.n → ℝ :=
      (1 / 3 : ℝ) • Pi.single a 1 + (1 / 3 : ℝ) • Pi.single b 1 + (1 / 3 : ℝ) • Pi.single c 1
    have hw₀_simp : w₀ ∈ zhSimplexCarrier W₁₁.n {a, b, c} := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> norm_num
      · simp only [w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
        norm_num
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hia, hib, hic⟩
        simp only [w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic]
        norm_num
    have hw₀_bdry : w₀ ∈ W₁₁.bdryCarrier := ⟨{a, b, c}, hf, hw₀_simp⟩
    rw [hBdryEmpty] at hw₀_bdry
    exact hw₀_bdry

  have hConvPoly : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hConvStdTet : Convex ℝ stdTetSet3 := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx1, hx2, hxs⟩
    rcases hy with ⟨hy0, hy1, hy2, hys⟩
    have hb' : b = 1 - a := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    · exact add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1)
    · exact add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2)
    · nlinarith

  have hDetModelTet : 0 < tetDet pssModelTet3 := by
    simp [tetDet, det3Vec, pssModelTet3, BraidClosure.mkR3]
    norm_num

  have hDetModelPyr : 0 < tetDet pssModelPyr3 := by
    simp [tetDet, det3Vec, pssModelPyr3, BraidClosure.mkR3]
    norm_num

  have hPyrEval2 : ∀ b : Fin 4 → ℝ, (pssTetEval pssModelPyr3 b) 2 = b 3 := by
    intro b
    simp [pssTetEval, pssModelPyr3, BraidClosure.mkR3]

  let I_v : Fin 4 → Fin M₀.n := pssVertIn W₁₁.n
  have hNoBdryLt : ∀ (v : Fin M₀.n), v.val < W₁₁.n + 4 →
      ∀ f : Finset (Fin M₀.n), M₀.isBdryFace f → v ∉ f := by
    intro v hv_lt f hf hv_mem
    obtain ⟨q, rfl⟩ := (hBdryEq f).mp hf
    have hv_in4 : v ∈ ({I_v 0, I_v 1, I_v 2, I_v 3} : Finset (Fin M₀.n)) :=
      Finset.mem_of_mem_erase hv_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in4
    rcases hv_in4 with rfl | rfl | rfl | rfl <;>
      (dsimp [I_v, pssVertIn] at hv_lt; omega)

  have hHasBdryGe : ∀ j : Fin 4, ∃ f : Finset (Fin M₀.n), M₀.isBdryFace f ∧ I_v j ∈ f := by
    intro j
    let q : Fin 4 := if j = 0 then 1 else 0
    let f₀ : Finset (Fin M₀.n) := ({I_v 0, I_v 1, I_v 2, I_v 3} : Finset (Fin M₀.n)).erase (I_v q)
    refine ⟨f₀, (hBdryEq f₀).mpr ⟨q, rfl⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
    · intro hEq
      have hval := congrArg Fin.val hEq
      dsimp [I_v, pssVertIn] at hval
      fin_cases j <;> dsimp [q] at hval <;> omega
    · fin_cases j <;> simp

  have hLayer12Verts : ∀ {m : ℕ} (O I : Fin 4 → Fin m)
      (τ : Fin m × Fin m × Fin m × Fin m),
      τ ∈ pssLayer12 O I → ∀ x ∈ zhTetFinset τ,
        (∃ k : Fin 4, x = O k) ∨ (∃ k : Fin 4, x = I k) := by
    intro m O I τ hτ x hx
    simp only [pssLayer12, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx;
       rcases hx with rfl | rfl | rfl | rfl <;>
         first
         | exact Or.inl ⟨_, rfl⟩
         | exact Or.inr ⟨_, rfl⟩)

  intro v
  by_cases hv_old : v.val < W₁₁.n
  · 
    let u : Fin W₁₁.n := ⟨v.val, hv_old⟩
    have hv_eq : v = pssVertOld W₁₁.n u := by
      ext; rfl
    have hv_lt4 : v.val < W₁₁.n + 4 := by omega
    refine ⟨fun _ => ?_, fun ⟨f, hf, hvf⟩ => False.elim (hNoBdryLt v hv_lt4 f hf hvf)⟩
    by_cases hu_t0 : u ∈ zhTetFinset t₀
    · 
      have hu_idx : ∃ r : Fin 4, u = ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] r := by
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_t0
        rcases hu_t0 with h0 | h1 | h2 | h3
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
        · exact ⟨3, h3⟩
      obtain ⟨r, hu_r⟩ := hu_idx
      let v_r : Fin W₁₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] r
      have hu_vr : u = v_r := hu_r
      have hv_vr : v = pssVertOld W₁₁.n v_r := by rw [hv_eq, hu_vr]
      have hvr_t0 : v_r ∈ zhTetFinset t₀ := by rw [← hu_vr]; exact hu_t0
      obtain ⟨φ_vr, ψ_vr, hCont_φvr, hPA_ψvr, hTetPA_vr, hMaps_φvr, hMaps_ψvr,
          hLeft_vr, hRight_vr, hBase_vr, hLink_vr⟩ :=
        (hMan.2.2.2.2.2.2 v_r).1 (hNoBdryW v_r)
      obtain ⟨L_Vr, pos_3d, es_Vr, hLSingle, hLCoord, hMaps_LVr, hMaps_GVr,
          hLeft_LVr, hRight_LVr, hTetCases⟩ :=
        pss_old_tet0_vertex_linear_star_bij W₁₁ t₀ r hMan ht₀
      let G_Vr : (Fin W₁₁.n → ℝ) → (Fin M₀.n → ℝ) := fun z i => pssEvalPAExpr (es_Vr i) z
      rw [hv_vr]
      let φ_v : (Fin M₀.n → ℝ) → R3 := fun w => φ_vr (L_Vr w)
      let ψ_v : R3 → (Fin M₀.n → ℝ) := fun x i => pssEvalPAExpr (es_Vr i) (ψ_vr x)
      refine ⟨φ_v, ψ_v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hCont_φvr.comp L_Vr.continuous_of_finiteDimensional.continuousOn hMaps_LVr
      · exact (hPALattice W₁₁.n M₀.n es_Vr).2 (closedCube3 1) ψ_vr hPA_ψvr
      · intro τ hτ hvτ
        rcases hTetCases τ hτ hvτ with ⟨t, ht, hvrt, hCompEq⟩ |
          ⟨hDet_τ, hp1, hp2, hp3, hp4, hCompEq⟩
        · have hFnEq : φ_v ∘ zhStdTetEmbed M₀.n τ = φ_vr ∘ zhStdTetEmbed W₁₁.n t := by
            funext x
            exact congrArg φ_vr (congrFun hCompEq x)
          rw [hFnEq]
          exact hTetPA_vr t ht hvrt
        · have hFnEq : φ_v ∘ zhStdTetEmbed M₀.n τ =
              (φ_vr ∘ zhStdTetEmbed W₁₁.n t₀) ∘ (Fintype.linearCombination ℝ pos_3d) ∘
                zhStdTetEmbed M₀.n τ := by
            funext x
            exact congrArg φ_vr (congrFun hCompEq x)
          rw [hFnEq]
          exact hTetPullback M₀.n pos_3d τ stdTetSet3 (φ_vr ∘ zhStdTetEmbed W₁₁.n t₀)
            hDet_τ hConvStdTet hp1 hp2 hp3 hp4 (hTetPA_vr t₀ ht₀ hvr_t0)
      · exact hMaps_φvr.comp hMaps_LVr
      · exact hMaps_GVr.comp hMaps_ψvr
      · intro w hw
        change G_Vr (ψ_vr (φ_vr (L_Vr w))) = w
        rw [hLeft_vr (L_Vr w) (hMaps_LVr hw)]
        exact hLeft_LVr w hw
      · intro x hx
        change φ_vr (L_Vr (G_Vr (ψ_vr x))) = x
        rw [hRight_LVr (ψ_vr x) (hMaps_ψvr hx)]
        exact hRight_vr x hx
      · change φ_vr (L_Vr (Pi.single (pssVertOld W₁₁.n v_r) 1)) = 0
        rw [hLSingle, hBase_vr]
      · have hImgL : L_Vr '' {w ∈ M₀.closedStar (pssVertOld W₁₁.n v_r) |
            w (pssVertOld W₁₁.n v_r) = 0} = {z ∈ W₁₁.closedStar v_r | z v_r = 0} := by
          ext z
          constructor
          · rintro ⟨w, ⟨hw_st, hw_z⟩, rfl⟩
            exact ⟨hMaps_LVr hw_st, by rw [hLCoord w, hw_z]⟩
          · rintro ⟨hz_st, hz_z⟩
            refine ⟨G_Vr z, ⟨hMaps_GVr hz_st, ?_⟩, hRight_LVr z hz_st⟩
            rw [← hLCoord (G_Vr z), hRight_LVr z hz_st, hz_z]
        have hCompImg : φ_v '' {w ∈ M₀.closedStar (pssVertOld W₁₁.n v_r) |
            w (pssVertOld W₁₁.n v_r) = 0} =
            φ_vr '' (L_Vr '' {w ∈ M₀.closedStar (pssVertOld W₁₁.n v_r) |
              w (pssVertOld W₁₁.n v_r) = 0}) :=
          (Set.image_image φ_vr L_Vr _).symm
        rw [hCompImg, hImgL, hLink_vr]
    · 
      obtain ⟨φ_u, ψ_u, hCont_φu, hPA_ψu, hTetPA_u, hMaps_φu, hMaps_ψu,
          hLeft_u, hRight_u, hBase_u, hLink_u⟩ :=
        (hMan.2.2.2.2.2.2 u).1 (hNoBdryW u)
      let oldV : Fin W₁₁.n → Fin M₀.n := pssVertOld W₁₁.n
      have hv_oldV : v = oldV u := hv_eq
      let π_old : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) :=
        { toFun := fun w i => w (oldV i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let extZero8 : (Fin W₁₁.n → ℝ) →ₗ[ℝ] (Fin M₀.n → ℝ) :=
        { toFun := fun z k => if hk : k.val < W₁₁.n then z ⟨k.val, hk⟩ else 0
          map_add' := fun z₁ z₂ => by
            funext k; simp only [Pi.add_apply]; split_ifs <;> simp
          map_smul' := fun r z => by
            funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
      let liftOld : (Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n) →
          (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) := fun t =>
        (oldV t.1, oldV t.2.1, oldV t.2.2.1, oldV t.2.2.2)

      have hOldInj : Function.Injective oldV :=
        fun a b h => Fin.ext (congrArg (fun x : Fin M₀.n => x.val) h)

      have hPiSingleOld : ∀ a i : Fin W₁₁.n,
          (Pi.single (oldV a) (1 : ℝ) : Fin M₀.n → ℝ) (oldV i) =
            (Pi.single a (1 : ℝ) : Fin W₁₁.n → ℝ) i := by
        intro a i
        by_cases h : i = a
        · subst h; simp
        · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun heq => h (hOldInj heq))]

      have hLeft_π : ∀ z : Fin W₁₁.n → ℝ, π_old (extZero8 z) = z := by
        intro z
        funext i
        change (if hk : (oldV i).val < W₁₁.n then z ⟨(oldV i).val, hk⟩ else 0) = z i
        have hi : (oldV i).val < W₁₁.n := i.isLt
        simp only [hi, ↓reduceDIte]
        rfl

      have hRight_π : ∀ w : Fin M₀.n → ℝ,
          (∀ k : Fin M₀.n, W₁₁.n ≤ k.val → w k = 0) → extZero8 (π_old w) = w := by
        intro w hw_tail
        funext k
        change (if hk : k.val < W₁₁.n then w (oldV ⟨k.val, hk⟩) else 0) = w k
        split_ifs with hk
        · congr 1
        · exact (hw_tail k (Nat.le_of_not_lt hk)).symm

      have hSum_ext : ∀ z : Fin W₁₁.n → ℝ, ∑ k : Fin M₀.n, extZero8 z k = ∑ i : Fin W₁₁.n, z i := by
        intro z
        let f : Fin (W₁₁.n + 8) → ℝ := extZero8 z
        have hSum : ∑ k : Fin (W₁₁.n + 8), f k = ∑ i : Fin W₁₁.n, z i := by
          rw [Fin.sum_univ_add]
          have h1 : ∑ i : Fin W₁₁.n, f (Fin.castAdd 8 i) = ∑ i : Fin W₁₁.n, z i :=
            Finset.sum_congr rfl fun i _ => congrFun (hLeft_π z) i
          have h2 : ∑ j : Fin 8, f (Fin.natAdd W₁₁.n j) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            change (if hk : (Fin.natAdd W₁₁.n j).val < W₁₁.n then z ⟨_, hk⟩ else 0) = 0
            have hnk : ¬ (Fin.natAdd W₁₁.n j).val < W₁₁.n := by simp [Fin.natAdd]
            simp only [hnk, ↓reduceDIte]
          rw [h1, h2, add_zero]
        exact hSum

      have hSum_π : ∀ w : Fin M₀.n → ℝ,
          (∀ k : Fin M₀.n, W₁₁.n ≤ k.val → w k = 0) →
          ∑ i : Fin W₁₁.n, π_old w i = ∑ k : Fin M₀.n, w k := by
        intro w hw_tail
        conv_rhs => rw [← hRight_π w hw_tail]
        exact (hSum_ext (π_old w)).symm

      have hv_not_shell : ∀ τ ∈ pssShell24 W₁₁.n t₀, v ∉ zhTetFinset τ := by
        intro τ hτ hvτ
        let V_arr : Fin 4 → Fin M₀.n :=
          ![pssVertOld W₁₁.n t₀.1, pssVertOld W₁₁.n t₀.2.1,
            pssVertOld W₁₁.n t₀.2.2.1, pssVertOld W₁₁.n t₀.2.2.2]
        rcases List.mem_append.mp hτ with hL1 | hL2
        · rcases hLayer12Verts V_arr (pssVertMid W₁₁.n) τ hL1 v hvτ with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hv_oldV] at hk
            apply hu_t0
            fin_cases k
            · rw [hOldInj hk]; simp [zhTetFinset]
            · rw [hOldInj hk]; simp [zhTetFinset]
            · rw [hOldInj hk]; simp [zhTetFinset]
            · rw [hOldInj hk]; simp [zhTetFinset]
          · have hval := congrArg Fin.val hk
            dsimp [pssVertMid] at hval
            omega
        · rcases hLayer12Verts (pssVertMid W₁₁.n) (pssVertIn W₁₁.n) τ hL2 v hvτ with
            ⟨k, hk⟩ | ⟨k, hk⟩
          · have hval := congrArg Fin.val hk
            dsimp [pssVertMid] at hval
            omega
          · have hval := congrArg Fin.val hk
            dsimp [pssVertIn] at hval
            omega

      have hLiftMemIff : ∀ (t : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n) (i : Fin W₁₁.n),
          oldV i ∈ zhTetFinset (liftOld t) ↔ i ∈ zhTetFinset t := by
        intro t i
        simp only [liftOld, zhTetFinset, Finset.mem_insert, Finset.mem_singleton, hOldInj.eq_iff]

      have hLiftTailOut : ∀ (t : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n) (k : Fin M₀.n),
          W₁₁.n ≤ k.val → k ∉ zhTetFinset (liftOld t) := by
        intro t k hk hmem
        simp only [liftOld, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;>
          (dsimp [oldV, pssVertOld] at hk; omega)

      have hStarTetIff : ∀ τ ∈ M₀.tets, v ∈ zhTetFinset τ →
          ∃ t ∈ W₁₁.tets, t ≠ t₀ ∧ u ∈ zhTetFinset t ∧ τ = liftOld t := by
        intro τ hτ hvτ
        rcases List.mem_append.mp hτ with hExt | hSh
        · obtain ⟨t, ht_filt, hτ_eq⟩ := List.mem_map.mp hExt
          obtain ⟨ht_mem, ht_ne_bool⟩ := List.mem_filter.mp ht_filt
          have ht_ne : t ≠ t₀ := by simpa using ht_ne_bool
          have hτ_lift : τ = liftOld t := hτ_eq.symm
          rw [hτ_lift, hv_oldV, hLiftMemIff] at hvτ
          exact ⟨t, ht_mem, ht_ne, hvτ, hτ_lift⟩
        · exact False.elim (hv_not_shell τ hSh hvτ)

      have hMaps_π : Set.MapsTo π_old (M₀.closedStar v) (W₁₁.closedStar u) := by
        rintro w ⟨τ, hτ, hvτ, hw_simp⟩
        obtain ⟨t, ht_mem, _, hu_in_t, rfl⟩ := hStarTetIff τ hτ hvτ
        have hw_tail : ∀ k : Fin M₀.n, W₁₁.n ≤ k.val → w k = 0 :=
          fun k hk => hw_simp.2.2 k (hLiftTailOut t k hk)
        refine ⟨t, ht_mem, hu_in_t, ?_, ?_, ?_⟩
        · intro i; exact hw_simp.1 (oldV i)
        · rw [hSum_π w hw_tail, hw_simp.2.1]
        · intro i hi
          exact hw_simp.2.2 (oldV i) (fun h => hi ((hLiftMemIff t i).mp h))

      have hMaps_ext : Set.MapsTo extZero8 (W₁₁.closedStar u) (M₀.closedStar v) := by
        rintro z ⟨t, ht_mem, hu_in_t, hz_simp⟩
        have ht_ne : t ≠ t₀ := fun hEq => hu_t0 (hEq ▸ hu_in_t)
        have hLiftInM₀ : liftOld t ∈ M₀.tets := by
          apply List.mem_append_left
          apply List.mem_map.mpr
          refine ⟨t, List.mem_filter.mpr ⟨ht_mem, by simpa using ht_ne⟩, rfl⟩
        have hv_in_lift : v ∈ zhTetFinset (liftOld t) := by
          rw [hv_oldV, hLiftMemIff]; exact hu_in_t
        refine ⟨liftOld t, hLiftInM₀, hv_in_lift, ?_, ?_, ?_⟩
        · intro k
          change 0 ≤ (if hk : k.val < W₁₁.n then z ⟨k.val, hk⟩ else 0)
          split_ifs with hk
          · exact hz_simp.1 ⟨k.val, hk⟩
          · exact le_rfl
        · rw [hSum_ext z, hz_simp.2.1]
        · intro k hk_out
          change (if hk : k.val < W₁₁.n then z ⟨k.val, hk⟩ else 0) = 0
          split_ifs with hk
          · refine hz_simp.2.2 ⟨k.val, hk⟩ (fun hin => hk_out ?_)
            exact (hLiftMemIff t ⟨k.val, hk⟩).mpr hin
          · rfl

      have hLeft_star : ∀ w ∈ M₀.closedStar v, extZero8 (π_old w) = w := by
        rintro w ⟨τ, hτ, hvτ, hw_simp⟩
        obtain ⟨t, _, _, _, rfl⟩ := hStarTetIff τ hτ hvτ
        exact hRight_π w (fun k hk => hw_simp.2.2 k (hLiftTailOut t k hk))

      let φ_v : (Fin M₀.n → ℝ) → R3 := fun w => φ_u (π_old w)
      let ψ_v : R3 → (Fin M₀.n → ℝ) := fun x => extZero8 (ψ_u x)
      refine ⟨φ_v, ψ_v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hCont_φu.comp π_old.continuous_of_finiteDimensional.continuousOn hMaps_π
      · obtain ⟨hCont_ψu, cells_u, hPart_u, hAff_u⟩ := hPA_ψu
        refine ⟨extZero8.continuous_of_finiteDimensional.comp_continuousOn hCont_ψu,
          cells_u, hPart_u, fun H hH => ?_⟩
        obtain ⟨A_H, hEq_H⟩ := hAff_u H hH
        refine ⟨extZero8.toAffineMap.comp A_H, fun x hx => ?_⟩
        change extZero8 (ψ_u x) = extZero8 (A_H x)
        rw [hEq_H hx]
      · intro τ hτ hvτ
        obtain ⟨t, ht_mem, _, hu_in_t, rfl⟩ := hStarTetIff τ hτ hvτ
        have hEmbedEq : π_old ∘ zhStdTetEmbed M₀.n (liftOld t) = zhStdTetEmbed W₁₁.n t := by
          funext x i
          change zhStdTetEmbed M₀.n (liftOld t) x (oldV i) = zhStdTetEmbed W₁₁.n t x i
          simp only [liftOld, zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, hPiSingleOld]
        have hFnEq : φ_v ∘ zhStdTetEmbed M₀.n (liftOld t) = φ_u ∘ zhStdTetEmbed W₁₁.n t := by
          funext x
          exact congrArg φ_u (congrFun hEmbedEq x)
        rw [hFnEq]
        exact hTetPA_u t ht_mem hu_in_t
      · exact hMaps_φu.comp hMaps_π
      · exact hMaps_ext.comp hMaps_ψu
      · intro w hw
        change extZero8 (ψ_u (φ_u (π_old w))) = w
        rw [hLeft_u (π_old w) (hMaps_π hw)]
        exact hLeft_star w hw
      · intro x hx
        change φ_u (π_old (extZero8 (ψ_u x))) = x
        rw [hLeft_π (ψ_u x)]
        exact hRight_u x hx
      · have hSingleEq : π_old (Pi.single v 1) = Pi.single u 1 := by
          funext i
          rw [hv_oldV]
          exact hPiSingleOld u i
        change φ_u (π_old (Pi.single v 1)) = 0
        rw [hSingleEq, hBase_u]
      · have hImgπ : π_old '' {w ∈ M₀.closedStar v | w v = 0} =
            {z ∈ W₁₁.closedStar u | z u = 0} := by
          ext z
          constructor
          · rintro ⟨w, ⟨hw_st, hw_z⟩, rfl⟩
            exact ⟨hMaps_π hw_st, by change w (oldV u) = 0; rwa [← hv_oldV]⟩
          · rintro ⟨hz_st, hz_z⟩
            refine ⟨extZero8 z, ⟨hMaps_ext hz_st, ?_⟩, hLeft_π z⟩
            rw [hv_oldV]
            change π_old (extZero8 z) u = 0
            rw [hLeft_π z, hz_z]
        have hCompImg : φ_v '' {w ∈ M₀.closedStar v | w v = 0} =
            φ_u '' (π_old '' {w ∈ M₀.closedStar v | w v = 0}) :=
          (Set.image_image φ_u π_old _).symm
        rw [hCompImg, hImgπ, hLink_u]

  · by_cases hv_mid : v.val < W₁₁.n + 4
    · 
      let j : Fin 4 := ⟨v.val - W₁₁.n, by omega⟩
      have hv_eq : v = pssVertMid W₁₁.n j := by
        ext; dsimp [j, pssVertMid]; omega
      refine ⟨fun _ => ?_, fun ⟨f, hf, hvf⟩ => False.elim (hNoBdryLt v hv_mid f hf hvf)⟩
      rw [hv_eq]
      let K_tet := polyCellSet (tetCell pssModelTet3)
      obtain ⟨hMemKtet, hIntKtet, hBaryEvalK, hEvalBaryK⟩ :=
        hTetBaryFacts pssModelTet3 hDetModelTet
      obtain ⟨pos_Mj, es_Mj, hPosV0, hTetDetMj, hFwdMj, hInvMj⟩ :=
        pss_mid_vertex_linear_ktet_bij W₁₁ t₀ j hCard4_t0
      let v_m : Fin M₀.n := pssVertMid W₁₁.n j
      let L_Mj : (Fin M₀.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_Mj
      let Ψ_Mj : (Fin 4 → ℝ) → (Fin M₀.n → ℝ) := fun b i => pssEvalPAExpr (es_Mj i) b
      let φ_v : (Fin M₀.n → ℝ) → R3 := fun w => Θ_tet (L_Mj w)
      let ψ_v : R3 → (Fin M₀.n → ℝ) := fun x i =>
        pssEvalPAExpr (es_Mj i) ((pssTetBaryVec pssModelTet3 ∘ Θ_tet_inv) x)

      have hMaps_LMj : Set.MapsTo L_Mj (M₀.closedStar v_m) K_tet := by
        intro w hw
        obtain ⟨b, hb_nn, hb_sum, hLw_eq, _, _⟩ := hFwdMj w hw
        rw [hLw_eq, hMemKtet, hBaryEvalK b hb_sum]
        exact ⟨hb_nn, hb_sum⟩

      refine ⟨φ_v, ψ_v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hPL_tet.1.1.comp L_Mj.continuous_of_finiteDimensional.continuousOn hMaps_LMj
      · exact (hPALattice 4 M₀.n es_Mj).2 (closedCube3 1)
          (pssTetBaryVec pssModelTet3 ∘ Θ_tet_inv)
          (hTetBaryPA pssModelTet3 (closedCube3 1) Θ_tet_inv hPL_tet.2.1)
      · intro τ hτ hvτ
        obtain ⟨hDet_τ, hp1, hp2, hp3, hp4⟩ := hTetDetMj τ hτ hvτ
        exact hTetPullback M₀.n pos_Mj τ K_tet Θ_tet
          hDet_τ (hConvPoly (tetCell pssModelTet3)) hp1 hp2 hp3 hp4 hPL_tet.1
      · exact hPL_tet.2.2.1.comp hMaps_LMj
      · intro x hx
        have hy_K : Θ_tet_inv x ∈ K_tet := hPL_tet.2.2.2.1 hx
        obtain ⟨hb_nn, hb_sum⟩ := (hMemKtet (Θ_tet_inv x)).mp hy_K
        exact (hInvMj (pssTetBaryVec pssModelTet3 (Θ_tet_inv x)) hb_nn hb_sum).1
      · intro w hw
        obtain ⟨b, _, hb_sum, hLw_eq, hΨb, _⟩ := hFwdMj w hw
        change Ψ_Mj (pssTetBaryVec pssModelTet3 (Θ_tet_inv (Θ_tet (L_Mj w)))) = w
        rw [hPL_tet.2.2.2.2.1 (L_Mj w) (hMaps_LMj hw), hLw_eq, hBaryEvalK b hb_sum]
        exact hΨb
      · intro x hx
        have hy_K : Θ_tet_inv x ∈ K_tet := hPL_tet.2.2.2.1 hx
        obtain ⟨hb_nn, hb_sum⟩ := (hMemKtet (Θ_tet_inv x)).mp hy_K
        change Θ_tet (L_Mj (Ψ_Mj (pssTetBaryVec pssModelTet3 (Θ_tet_inv x)))) = x
        rw [(hInvMj _ hb_nn hb_sum).2.1, hEvalBaryK (Θ_tet_inv x), hPL_tet.2.2.2.2.2 x hx]
      · change Θ_tet (L_Mj (Pi.single v_m 1)) = 0
        rw [Fintype.linearCombination_apply_single, one_smul, hPosV0, hΘtet0]
      · have hImgL : L_Mj '' {w ∈ M₀.closedStar v_m | w v_m = 0} = K_tet \ interior K_tet := by
          ext y
          constructor
          · rintro ⟨w, ⟨hw_st, hw_z⟩, rfl⟩
            obtain ⟨b, hb_nn, hb_sum, hLw_eq, _, hw_iff⟩ := hFwdMj w hw_st
            obtain ⟨q, hbq0⟩ := hw_iff.mp hw_z
            refine ⟨hMaps_LMj hw_st, ?_⟩
            rw [hIntKtet, hLw_eq, hBaryEvalK b hb_sum]
            intro hAllPos
            linarith [hAllPos q]
          · rintro ⟨hy_K, hy_nint⟩
            let b := pssTetBaryVec pssModelTet3 y
            obtain ⟨hb_nn, hb_sum⟩ := (hMemKtet y).mp hy_K
            have hex0 : ∃ q : Fin 4, b q = 0 := by
              rw [hIntKtet, not_forall] at hy_nint
              obtain ⟨q, hq_not_pos⟩ := hy_nint
              exact ⟨q, le_antisymm (not_lt.mp hq_not_pos) (hb_nn q)⟩
            obtain ⟨hΨ_st, hLΨ_eq, hΨ_iff⟩ := hInvMj b hb_nn hb_sum
            exact ⟨Ψ_Mj b, ⟨hΨ_st, hΨ_iff.mpr hex0⟩, hLΨ_eq.trans (hEvalBaryK y)⟩
        have hCompImg : φ_v '' {w ∈ M₀.closedStar v_m | w v_m = 0} =
            Θ_tet '' (L_Mj '' {w ∈ M₀.closedStar v_m | w v_m = 0}) :=
          (Set.image_image Θ_tet L_Mj _).symm
        rw [hCompImg, hImgL, hΘtetBdry]

    · 
      have hv_ge4 : W₁₁.n + 4 ≤ v.val := Nat.le_of_not_lt hv_mid
      have hv_lt8 : v.val < W₁₁.n + 8 := v.isLt
      let j : Fin 4 := ⟨v.val - (W₁₁.n + 4), by omega⟩
      have hv_eq : v = pssVertIn W₁₁.n j := by
        ext; dsimp [j, pssVertIn]; omega
      refine ⟨fun hNo => by
        obtain ⟨f₀, hf₀, hj_in⟩ := hHasBdryGe j
        exact False.elim (hNo f₀ hf₀ (by rwa [hv_eq])),
        fun _ => ?_⟩
      rw [hv_eq]
      let P_std := polyCellSet (tetCell pssModelPyr3)
      let P_std_upper := {y : R3 | y ∈ P_std ∧
        (tetBary0 pssModelPyr3 y = 0 ∨ tetBary1 pssModelPyr3 y = 0 ∨ tetBary2 pssModelPyr3 y = 0)}
      let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
      obtain ⟨hMemPstd, _, hBaryEvalP, hEvalBaryP⟩ :=
        hTetBaryFacts pssModelPyr3 hDetModelPyr
      obtain ⟨pos_Ij, es_Ij, hPosV0, hTetDetIj, hFwdIj, hInvIj⟩ :=
        pss_in_vertex_linear_pyr_bij W₁₁ t₀ j hBdryEq
      let v_i : Fin M₀.n := pssVertIn W₁₁.n j
      let L_Ij : (Fin M₀.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_Ij
      let Ψ_Ij : (Fin 4 → ℝ) → (Fin M₀.n → ℝ) := fun b i => pssEvalPAExpr (es_Ij i) b
      let φ_v : (Fin M₀.n → ℝ) → R3 := fun w => Θ_pyr (L_Ij w)
      let ψ_v : R3 → (Fin M₀.n → ℝ) := fun x i =>
        pssEvalPAExpr (es_Ij i) ((pssTetBaryVec pssModelPyr3 ∘ Θ_pyr_inv) x)

      have hMaps_LIj : Set.MapsTo L_Ij (M₀.closedStar v_i) P_std := by
        intro w hw
        obtain ⟨b, hb_nn, hb_sum, hLw_eq, _, _, _⟩ := hFwdIj w hw
        rw [hLw_eq, hMemPstd, hBaryEvalP b hb_sum]
        exact ⟨hb_nn, hb_sum⟩

      refine ⟨φ_v, ψ_v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hPL_pyr.1.1.comp L_Ij.continuous_of_finiteDimensional.continuousOn hMaps_LIj
      · exact (hPALattice 4 M₀.n es_Ij).2 H_plus
          (pssTetBaryVec pssModelPyr3 ∘ Θ_pyr_inv)
          (hTetBaryPA pssModelPyr3 H_plus Θ_pyr_inv hPL_pyr.2.1)
      · intro τ hτ hvτ
        obtain ⟨hDet_τ, hp1, hp2, hp3, hp4⟩ := hTetDetIj τ hτ hvτ
        exact hTetPullback M₀.n pos_Ij τ P_std Θ_pyr
          hDet_τ (hConvPoly (tetCell pssModelPyr3)) hp1 hp2 hp3 hp4 hPL_pyr.1
      · exact hPL_pyr.2.2.1.comp hMaps_LIj
      · intro x hx
        have hy_P : Θ_pyr_inv x ∈ P_std := hPL_pyr.2.2.2.1 hx
        obtain ⟨hb_nn, hb_sum⟩ := (hMemPstd (Θ_pyr_inv x)).mp hy_P
        exact (hInvIj (pssTetBaryVec pssModelPyr3 (Θ_pyr_inv x)) hb_nn hb_sum).1
      · intro w hw
        obtain ⟨b, _, hb_sum, hLw_eq, hΨb, _, _⟩ := hFwdIj w hw
        change Ψ_Ij (pssTetBaryVec pssModelPyr3 (Θ_pyr_inv (Θ_pyr (L_Ij w)))) = w
        rw [hPL_pyr.2.2.2.2.1 (L_Ij w) (hMaps_LIj hw), hLw_eq, hBaryEvalP b hb_sum]
        exact hΨb
      · intro x hx
        have hy_P : Θ_pyr_inv x ∈ P_std := hPL_pyr.2.2.2.1 hx
        obtain ⟨hb_nn, hb_sum⟩ := (hMemPstd (Θ_pyr_inv x)).mp hy_P
        change Θ_pyr (L_Ij (Ψ_Ij (pssTetBaryVec pssModelPyr3 (Θ_pyr_inv x)))) = x
        rw [(hInvIj _ hb_nn hb_sum).2.1, hEvalBaryP (Θ_pyr_inv x), hPL_pyr.2.2.2.2.2 x hx]
      · change Θ_pyr (L_Ij (Pi.single v_i 1)) = 0
        rw [Fintype.linearCombination_apply_single, one_smul, hPosV0, hΘpyr0]
      · have hImgFloor : L_Ij '' (M₀.closedStar v_i ∩ M₀.bdryCarrier) =
            {y : R3 | y ∈ P_std ∧ y 2 = 0} := by
          ext y
          constructor
          · rintro ⟨w, ⟨hw_st, hw_bd⟩, rfl⟩
            obtain ⟨b, _, _, hLw_eq, _, hbd_iff, _⟩ := hFwdIj w hw_st
            refine ⟨hMaps_LIj hw_st, ?_⟩
            rw [hLw_eq, hPyrEval2 b, hbd_iff.mp hw_bd]
          · rintro ⟨hy_P, hy2_0⟩
            let b := pssTetBaryVec pssModelPyr3 y
            obtain ⟨hb_nn, hb_sum⟩ := (hMemPstd y).mp hy_P
            have hb3_0 : b 3 = 0 := by
              have hEqY : (pssTetEval pssModelPyr3 b) 2 = y 2 :=
                congrArg (fun z : R3 => z 2) (hEvalBaryP y)
              rw [hPyrEval2 b, hy2_0] at hEqY
              exact hEqY
            obtain ⟨hΨ_st, hLΨ_eq, hbd_iff, _⟩ := hInvIj b hb_nn hb_sum
            exact ⟨Ψ_Ij b, ⟨hΨ_st, hbd_iff.mpr hb3_0⟩, hLΨ_eq.trans (hEvalBaryP y)⟩
        have hCompFloor : φ_v '' (M₀.closedStar v_i ∩ M₀.bdryCarrier) =
            Θ_pyr '' (L_Ij '' (M₀.closedStar v_i ∩ M₀.bdryCarrier)) :=
          (Set.image_image Θ_pyr L_Ij _).symm
        rw [hCompFloor, hImgFloor, hΘpyrFloor]
      · have hImgUpper : L_Ij '' {w ∈ M₀.closedStar v_i | w v_i = 0} = P_std_upper := by
          ext y
          constructor
          · rintro ⟨w, ⟨hw_st, hw_z⟩, rfl⟩
            obtain ⟨b, _, hb_sum, hLw_eq, _, _, hlk_iff⟩ := hFwdIj w hw_st
            have hb_vec : pssTetBaryVec pssModelPyr3 (L_Ij w) = b := by
              rw [hLw_eq, hBaryEvalP b hb_sum]
            have hb0 : tetBary0 pssModelPyr3 (L_Ij w) = b 0 := congrFun hb_vec 0
            have hb1 : tetBary1 pssModelPyr3 (L_Ij w) = b 1 := congrFun hb_vec 1
            have hb2 : tetBary2 pssModelPyr3 (L_Ij w) = b 2 := congrFun hb_vec 2
            refine ⟨hMaps_LIj hw_st, ?_⟩
            rw [hb0, hb1, hb2]
            exact hlk_iff.mp hw_z
          · rintro ⟨hy_P, hy_up⟩
            let b := pssTetBaryVec pssModelPyr3 y
            obtain ⟨hb_nn, hb_sum⟩ := (hMemPstd y).mp hy_P
            have hb_or : b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0 := hy_up
            obtain ⟨hΨ_st, hLΨ_eq, _, hlk_iff⟩ := hInvIj b hb_nn hb_sum
            exact ⟨Ψ_Ij b, ⟨hΨ_st, hlk_iff.mpr hb_or⟩, hLΨ_eq.trans (hEvalBaryP y)⟩
        have hCompUpper : φ_v '' {w ∈ M₀.closedStar v_i | w v_i = 0} =
            Θ_pyr '' (L_Ij '' {w ∈ M₀.closedStar v_i | w v_i = 0}) :=
          (Set.image_image Θ_pyr L_Ij _).symm
        rw [hCompUpper, hImgUpper, hΘpyrUpper]


theorem punctured_carrier_loop_pushoff : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (M_n : ℕ)
      (M_carr : Set (Fin M_n → ℝ))
      (ι₀ : (Fin M_n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsCompact M_carr →
      Set.InjOn ι₀ M_carr →
      ι₀ '' M_carr = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      ∀ γ : ℝ → (Fin M_n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M_carr →
        IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ) →
        IsZHNullhomotopicLoopIn M_carr γ :=
by
  classical
  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    refine ⟨?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3]
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hContCoord3 : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContMkR3 : ∀ {X : Type} [TopologicalSpace X] {f g h : X → ℝ},
      Continuous f → Continuous g → Continuous h →
      Continuous (fun x => BraidClosure.mkR3 (f x) (g x) (h x)) := by
    intro X _ f g h hf hg hh
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [hf, hg, hh]

  
  
  
  let kuhnHat : ℝ → ℝ → ℝ := fun dx dy =>
    max 0 (1 - max (max |dx| |dy|) |dx - dy|)
  let kuhnInterp : ∀ (N : ℕ), (Fin (N + 1) → Fin (N + 1) → R3) → (ℝ × ℝ) → R3 :=
    fun N V p =>
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        kuhnHat ((N : ℝ) * p.1 - (i.val : ℝ)) ((N : ℝ) * p.2 - (j.val : ℝ)) • V i j

  have hHat_comm : ∀ dx dy : ℝ, kuhnHat dx dy = kuhnHat dy dx := by
    intro dx dy
    dsimp only [kuhnHat]
    rw [max_comm |dx| |dy|, abs_sub_comm dx dy]
  have hHat_zero_left : ∀ {dx dy : ℝ}, 1 ≤ |dx| → kuhnHat dx dy = 0 := by
    intro dx dy hdx
    dsimp only [kuhnHat]
    have h1 : 1 ≤ max (max |dx| |dy|) |dx - dy| :=
      le_trans hdx (le_trans (le_max_left _ _) (le_max_left _ _))
    exact max_eq_left (by linarith)
  have hHat_zero_right : ∀ {dx dy : ℝ}, 1 ≤ |dy| → kuhnHat dx dy = 0 := by
    intro dx dy hdy
    rw [hHat_comm]
    exact hHat_zero_left hdy
  have hHat_ordered : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
      kuhnHat v u = 1 - v ∧
      kuhnHat (v - 1) u = v - u ∧
      kuhnHat v (u - 1) = 0 ∧
      kuhnHat (v - 1) (u - 1) = u := by
    intro u v hu huv hv
    have hav : |v| = v := abs_of_nonneg (le_trans hu huv)
    have hau : |u| = u := abs_of_nonneg hu
    have havu : |v - u| = v - u := abs_of_nonneg (by linarith)
    have hav1 : |v - 1| = 1 - v := by
      rw [← abs_neg, neg_sub]
      exact abs_of_nonneg (by linarith)
    have hau1 : |u - 1| = 1 - u := by
      rw [← abs_neg, neg_sub]
      exact abs_of_nonneg (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [kuhnHat]
      have hm1 : max v u = v := max_eq_left huv
      have hm2 : max v (v - u) = v := max_eq_left (by linarith)
      rw [hav, hau, havu, hm1, hm2]
      exact max_eq_right (by linarith)
    · dsimp only [kuhnHat]
      have hd : |(v - 1) - u| = 1 - v + u := by
        rw [← abs_neg]
        have hneg : -((v - 1) - u) = 1 - v + u := by ring
        rw [hneg]
        exact abs_of_nonneg (by linarith)
      have hm : max (max (1 - v) u) (1 - v + u) = 1 - v + u :=
        max_eq_right (max_le (by linarith) (by linarith))
      rw [hav1, hau, hd, hm]
      have hsimpl : 1 - (1 - v + u) = v - u := by ring
      rw [hsimpl]
      exact max_eq_right (by linarith)
    · dsimp only [kuhnHat]
      have hd : |v - (u - 1)| = 1 + v - u := by
        have hpos : v - (u - 1) = 1 + v - u := by ring
        rw [hpos]
        exact abs_of_nonneg (by linarith)
      have hge1 : 1 ≤ max (max |v| |u - 1|) |v - (u - 1)| := by
        rw [hd]
        exact le_trans (by linarith) (le_max_right _ _)
      exact max_eq_left (by linarith)
    · dsimp only [kuhnHat]
      have hd : |(v - 1) - (u - 1)| = v - u := by
        have hsub : (v - 1) - (u - 1) = v - u := by ring
        rw [hsub, havu]
      have hm1 : max (1 - v) (1 - u) = 1 - u := max_eq_right (by linarith)
      have hm2 : max (1 - u) (v - u) = 1 - u := max_eq_left (by linarith)
      rw [hav1, hau1, hd, hm1, hm2]
      have hsimpl : 1 - (1 - u) = u := by ring
      rw [hsimpl]
      exact max_eq_right hu

  have h1D_grid : ∀ (N : ℕ), 1 ≤ N → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∃ i : Fin N,
        let α := (N : ℝ) * x - (i.val : ℝ)
        0 ≤ α ∧ α ≤ 1 ∧
        (i.val : ℝ) / (N : ℝ) ≤ x ∧ x ≤ ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) ∧
        (x = 1 → i.val = N - 1 ∧ α = 1) ∧
        (∀ m : Fin (N + 1), m ≠ Fin.castSucc i → m ≠ Fin.succ i →
          1 ≤ |(N : ℝ) * x - (m.val : ℝ)|) := by
    intro N hN x hx
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let fl : ℤ := Int.floor ((N : ℝ) * x)
    have hNx_nonneg : 0 ≤ (N : ℝ) * x := mul_nonneg (le_of_lt hN_pos) hx.1
    have hfl_nonneg : 0 ≤ fl := Int.floor_nonneg.mpr hNx_nonneg
    have hfl_toNat : (fl.toNat : ℤ) = fl := Int.toNat_of_nonneg hfl_nonneg
    have hfl_real : ((fl.toNat : ℕ) : ℝ) = (fl : ℝ) := by exact_mod_cast hfl_toNat
    let i_nat : ℕ := min (N - 1) fl.toNat
    have hi_lt : i_nat < N := by omega
    let i : Fin N := ⟨i_nat, hi_lt⟩
    refine ⟨i, ?_⟩
    dsimp only
    have hα_and_top :
        (0 ≤ (N : ℝ) * x - (i.val : ℝ) ∧ (N : ℝ) * x - (i.val : ℝ) ≤ 1) ∧
        (x = 1 → i.val = N - 1 ∧ (N : ℝ) * x - (i.val : ℝ) = 1) := by
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · have hNx_lt : (N : ℝ) * x < ((N : ℤ) : ℝ) := by
          have h1 : (N : ℝ) * x < (N : ℝ) * 1 := mul_lt_mul_of_pos_left hlt hN_pos
          simpa using h1
        have hfl_lt_real : (fl : ℝ) < ((N : ℤ) : ℝ) :=
          lt_of_le_of_lt (Int.floor_le _) hNx_lt
        have hfl_lt_int : fl < (N : ℤ) := by exact_mod_cast hfl_lt_real
        have htoNat_lt : fl.toNat < N := by omega
        have hi_eq : i.val = fl.toNat := min_eq_right (by omega)
        have hi_real : (i.val : ℝ) = (fl : ℝ) := by rw [hi_eq, hfl_real]
        refine ⟨⟨?_, ?_⟩, fun h1 => absurd h1 (ne_of_lt hlt)⟩
        · rw [hi_real]; linarith [Int.floor_le ((N : ℝ) * x)]
        · rw [hi_real]; linarith [Int.lt_floor_add_one ((N : ℝ) * x)]
      · have hfl_eq : fl = (N : ℤ) := by
          dsimp only [fl]
          rw [mul_one]
          exact Int.floor_natCast N
        have htoNat_eq : fl.toNat = N := by rw [hfl_eq]; omega
        have hi_eq : i.val = N - 1 := by
          change min (N - 1) fl.toNat = N - 1
          rw [htoNat_eq]
          exact min_eq_left (by omega)
        have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          have hadd : (N - 1) + 1 = N := by omega
          have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hadd
          linarith
        have hα1 : (N : ℝ) * 1 - (i.val : ℝ) = 1 := by
          rw [hi_eq, hN1_cast]; ring
        exact ⟨⟨by linarith, by linarith⟩, fun _ => ⟨hi_eq, hα1⟩⟩
    rcases hα_and_top with ⟨⟨hα0, hα1⟩, hTop1⟩
    have hdiv_lo : (i.val : ℝ) / (N : ℝ) ≤ x :=
      (div_le_iff₀ hN_pos).mpr (by linarith)
    have hdiv_hi : x ≤ ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      push_cast
      linarith
    refine ⟨hα0, hα1, hdiv_lo, hdiv_hi, hTop1, ?_⟩
    intro m hm0 hm1
    have hmv0 : m.val ≠ i.val := fun heq => hm0 (Fin.ext heq)
    have hmv1 : m.val ≠ i.val + 1 := fun heq => hm1 (Fin.ext heq)
    rcases (by omega : m.val + 1 ≤ i.val ∨ i.val + 2 ≤ m.val) with hle | hge
    · have hle_r : (m.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hle
      exact le_trans (by linarith) (le_abs_self ((N : ℝ) * x - (m.val : ℝ)))
    · have hge_r : (i.val : ℝ) + 2 ≤ (m.val : ℝ) := by exact_mod_cast hge
      exact le_trans (by linarith) (neg_le_abs ((N : ℝ) * x - (m.val : ℝ)))

  have hKuhn : ∀ (N : ℕ) (V : Fin (N + 1) → Fin (N + 1) → R3), 1 ≤ N →
      Continuous (kuhnInterp N V) ∧
      ((∀ i : Fin (N + 1), V i 0 = V i (Fin.last N)) →
        ∀ s : ℝ, kuhnInterp N V (s, 0) = kuhnInterp N V (s, 1)) ∧
      (∀ u₀ : R3, (∀ j : Fin (N + 1), V (Fin.last N) j = u₀) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, kuhnInterp N V (1, t) = u₀) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ∃ (i j : Fin N) (a₀ a₁ a₂ : Fin (N + 1)) (b₀ b₁ b₂ : Fin (N + 1)) (c₀ c₁ c₂ : ℝ),
          0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
          (i.val : ℝ) / (N : ℝ) ≤ p.1 ∧ p.1 ≤ ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) ∧
          (j.val : ℝ) / (N : ℝ) ≤ p.2 ∧ p.2 ≤ ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) ∧
          (∀ a ∈ ([a₀, a₁, a₂] : List (Fin (N + 1))), a = Fin.castSucc i ∨ a = Fin.succ i) ∧
          (∀ b ∈ ([b₀, b₁, b₂] : List (Fin (N + 1))), b = Fin.castSucc j ∨ b = Fin.succ j) ∧
          ((V a₀ b₀, V a₁ b₁, V a₂ b₂) =
              (V (Fin.castSucc i) (Fin.castSucc j),
               V (Fin.succ i) (Fin.castSucc j),
               V (Fin.succ i) (Fin.succ j)) ∨
           (V a₀ b₀, V a₁ b₁, V a₂ b₂) =
              (V (Fin.castSucc i) (Fin.castSucc j),
               V (Fin.castSucc i) (Fin.succ j),
               V (Fin.succ i) (Fin.succ j))) ∧
          kuhnInterp N V p = c₀ • V a₀ b₀ + c₁ • V a₁ b₁ + c₂ • V a₂ b₂) := by
    intro N V hN
    have hCont : Continuous (kuhnInterp N V) := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hdx : Continuous (fun p : ℝ × ℝ => (N : ℝ) * p.1 - (i.val : ℝ)) :=
        (continuous_const.mul continuous_fst).sub continuous_const
      have hdy : Continuous (fun p : ℝ × ℝ => (N : ℝ) * p.2 - (j.val : ℝ)) :=
        (continuous_const.mul continuous_snd).sub continuous_const
      have hhat : Continuous (fun p : ℝ × ℝ =>
          kuhnHat ((N : ℝ) * p.1 - (i.val : ℝ)) ((N : ℝ) * p.2 - (j.val : ℝ))) :=
        continuous_const.max (continuous_const.sub ((hdx.abs.max hdy.abs).max (hdx.sub hdy).abs))
      exact hhat.smul continuous_const
    have hPer : (∀ i : Fin (N + 1), V i 0 = V i (Fin.last N)) →
        ∀ s : ℝ, kuhnInterp N V (s, 0) = kuhnInterp N V (s, 1) := by
      intro hVper s
      dsimp only [kuhnInterp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : ∑ j : Fin (N + 1),
          kuhnHat ((N : ℝ) * s - (i.val : ℝ)) ((N : ℝ) * 0 - (j.val : ℝ)) • V i j =
          kuhnHat ((N : ℝ) * s - (i.val : ℝ)) 0 • V i 0 := by
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · simp
        · intro j _ hj0
          have hj_pos : 1 ≤ j.val := by
            have hne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            omega
          have hj_abs : 1 ≤ |(N : ℝ) * 0 - (j.val : ℝ)| := by
            have hj_r : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj_pos
            exact le_trans (by linarith) (neg_le_abs ((N : ℝ) * 0 - (j.val : ℝ)))
          rw [hHat_zero_right hj_abs, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h1 : ∑ j : Fin (N + 1),
          kuhnHat ((N : ℝ) * s - (i.val : ℝ)) ((N : ℝ) * 1 - (j.val : ℝ)) • V i j =
          kuhnHat ((N : ℝ) * s - (i.val : ℝ)) 0 • V i (Fin.last N) := by
        rw [Finset.sum_eq_single (Fin.last N)]
        · simp [Fin.val_last]
        · intro j _ hjL
          have hj_lt : j.val + 1 ≤ N := by
            have hne : j.val ≠ N := fun h => hjL (Fin.ext h)
            have hlt : j.val < N + 1 := j.isLt
            omega
          have hj_abs : 1 ≤ |(N : ℝ) * 1 - (j.val : ℝ)| := by
            have hj_r : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj_lt
            exact le_trans (by linarith) (le_abs_self ((N : ℝ) * 1 - (j.val : ℝ)))
          rw [hHat_zero_right hj_abs, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h0, h1, hVper i]
    have hSumPair : ∀ (k : Fin N) (F : Fin (N + 1) → R3),
        (∀ m : Fin (N + 1), m ≠ Fin.castSucc k → m ≠ Fin.succ k → F m = 0) →
        ∑ m : Fin (N + 1), F m = F (Fin.castSucc k) + F (Fin.succ k) := by
      intro k F hF0
      have hne : Fin.castSucc k ≠ Fin.succ k := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      rw [← Finset.sum_subset (Finset.subset_univ {Fin.castSucc k, Fin.succ k}),
        Finset.sum_pair hne]
      intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hF0 m hm.1 hm.2
    have hCell_core : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ∃ (i j : Fin N),
          let α := (N : ℝ) * p.1 - (i.val : ℝ)
          let β := (N : ℝ) * p.2 - (j.val : ℝ)
          0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
          (i.val : ℝ) / (N : ℝ) ≤ p.1 ∧ p.1 ≤ ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) ∧
          (j.val : ℝ) / (N : ℝ) ≤ p.2 ∧ p.2 ≤ ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) ∧
          (p.1 = 1 → i.val = N - 1 ∧ α = 1) ∧
          kuhnInterp N V p =
            (kuhnHat α β • V (Fin.castSucc i) (Fin.castSucc j) +
             kuhnHat α (β - 1) • V (Fin.castSucc i) (Fin.succ j)) +
            (kuhnHat (α - 1) β • V (Fin.succ i) (Fin.castSucc j) +
             kuhnHat (α - 1) (β - 1) • V (Fin.succ i) (Fin.succ j)) := by
      intro p hp
      obtain ⟨i, hα0, hα1, hi_lo, hi_hi, hi_top, hi_out⟩ := h1D_grid N hN p.1 hp.1
      obtain ⟨j, hβ0, hβ1, hj_lo, hj_hi, _, hj_out⟩ := h1D_grid N hN p.2 hp.2
      refine ⟨i, j, hα0, hα1, hβ0, hβ1, hi_lo, hi_hi, hj_lo, hj_hi, hi_top, ?_⟩
      dsimp only [kuhnInterp]
      rw [hSumPair i _ (fun m hm0 hm1 => by
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hHat_zero_left (hi_out m hm0 hm1), zero_smul])]
      rw [hSumPair j _ (fun n hn0 hn1 => by
        rw [hHat_zero_right (hj_out n hn0 hn1), zero_smul])]
      rw [hSumPair j _ (fun n hn0 hn1 => by
        rw [hHat_zero_right (hj_out n hn0 hn1), zero_smul])]
      have hdx0 : (N : ℝ) * p.1 - ((Fin.castSucc i).val : ℝ) = (N : ℝ) * p.1 - (i.val : ℝ) := by
        simp [Fin.val_castSucc]
      have hdx1 : (N : ℝ) * p.1 - ((Fin.succ i).val : ℝ) = (N : ℝ) * p.1 - (i.val : ℝ) - 1 := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      have hdy0 : (N : ℝ) * p.2 - ((Fin.castSucc j).val : ℝ) = (N : ℝ) * p.2 - (j.val : ℝ) := by
        simp [Fin.val_castSucc]
      have hdy1 : (N : ℝ) * p.2 - ((Fin.succ j).val : ℝ) = (N : ℝ) * p.2 - (j.val : ℝ) - 1 := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      rw [hdx0, hdx1, hdy0, hdy1]
    have hTop : ∀ u₀ : R3, (∀ j : Fin (N + 1), V (Fin.last N) j = u₀) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, kuhnInterp N V (1, t) = u₀ := by
      intro u₀ hVu₀ t ht
      have hp1 : ((1 : ℝ), t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
        ⟨⟨by norm_num, by norm_num⟩, ht⟩
      obtain ⟨i, j, hα0, hα1, hβ0, hβ1, _, _, _, _, hi_top, hEq4⟩ := hCell_core (1, t) hp1
      obtain ⟨hi_val, hα_one⟩ := hi_top rfl
      have hsucc_last : Fin.succ i = Fin.last N := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_last, hi_val]
        omega
      obtain ⟨hw00, hw10, hw01, hw11⟩ := hHat_ordered hβ0 (by linarith) (by linarith : (1 : ℝ) ≤ 1)
      rw [hEq4]
      dsimp only at hα_one ⊢
      rw [hα_one, hw00, hw01, hw10, hw11, hsucc_last, hVu₀ (Fin.castSucc j), hVu₀ (Fin.succ j)]
      simp only [sub_self, zero_smul, zero_add, ← add_smul]
      have hsum1 : 1 - ((N : ℝ) * t - (j.val : ℝ)) + ((N : ℝ) * t - (j.val : ℝ)) = 1 := by ring
      rw [hsum1, one_smul]
    refine ⟨hCont, hPer, hTop, ?_⟩
    intro p hp
    obtain ⟨i, j, hα0, hα1, hβ0, hβ1, hi_lo, hi_hi, hj_lo, hj_hi, _, hEq4⟩ := hCell_core p hp
    let α := (N : ℝ) * p.1 - (i.val : ℝ)
    let β := (N : ℝ) * p.2 - (j.val : ℝ)
    rcases le_total β α with hβα | hαβ
    · obtain ⟨hw00, hw10, hw01, hw11⟩ := hHat_ordered hβ0 hβα hα1
      refine ⟨i, j, Fin.castSucc i, Fin.succ i, Fin.succ i,
        Fin.castSucc j, Fin.castSucc j, Fin.succ j,
        1 - α, α - β, β,
        by linarith, by linarith, hβ0, by ring,
        hi_lo, hi_hi, hj_lo, hj_hi,
        by simp, by simp, Or.inl rfl, ?_⟩
      rw [hEq4]
      change (kuhnHat α β • V (Fin.castSucc i) (Fin.castSucc j) +
          kuhnHat α (β - 1) • V (Fin.castSucc i) (Fin.succ j)) +
          (kuhnHat (α - 1) β • V (Fin.succ i) (Fin.castSucc j) +
          kuhnHat (α - 1) (β - 1) • V (Fin.succ i) (Fin.succ j)) = _
      rw [hw00, hw01, hw10, hw11, zero_smul, add_zero, ← add_assoc]
    · obtain ⟨hw00, hw10, hw01, hw11⟩ := hHat_ordered hα0 hαβ hβ1
      refine ⟨i, j, Fin.castSucc i, Fin.castSucc i, Fin.succ i,
        Fin.castSucc j, Fin.succ j, Fin.succ j,
        1 - β, β - α, α,
        by linarith, by linarith, hα0, by ring,
        hi_lo, hi_hi, hj_lo, hj_hi,
        by simp, by simp, Or.inr rfl, ?_⟩
      rw [hEq4]
      change (kuhnHat α β • V (Fin.castSucc i) (Fin.castSucc j) +
          kuhnHat α (β - 1) • V (Fin.castSucc i) (Fin.succ j)) +
          (kuhnHat (α - 1) β • V (Fin.succ i) (Fin.castSucc j) +
          kuhnHat (α - 1) (β - 1) • V (Fin.succ i) (Fin.succ j)) = _
      rw [hHat_comm α β, hHat_comm α (β - 1), hHat_comm (α - 1) β, hHat_comm (α - 1) (β - 1),
        hw00, hw10, hw01, hw11, zero_smul, zero_add]

  
  
  
  have hMom : ∀ (tris : List (R3 × R3 × R3)) (u₀ : R3),
      ∃ p_miss ∈ wtOpenHomTet (1 / 8),
        p_miss ≠ u₀ ∧
        ∀ T ∈ tris, ∀ c₀ c₁ c₂ : ℝ, c₀ + c₁ + c₂ = 1 →
          c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2 ≠ p_miss := by
    intro tris u₀
    let dot3 : R3 → R3 → ℝ := fun x y => x 0 * y 0 + x 1 * y 1 + x 2 * y 2
    let perp3 : R3 → R3 := fun u =>
      if u 0 ≠ 0 ∨ u 1 ≠ 0 then BraidClosure.mkR3 (-(u 1)) (u 0) 0
      else BraidClosure.mkR3 1 0 0
    have hPerp_spec : ∀ u : R3, perp3 u ≠ 0 ∧ dot3 (perp3 u) u = 0 := by
      intro u
      dsimp only [perp3]
      split_ifs with h01
      · obtain ⟨m0, m1, m2⟩ := hMkR3 (-(u 1)) (u 0) 0
        refine ⟨?_, ?_⟩
        · intro hzero
          have hz0 : (BraidClosure.mkR3 (-(u 1)) (u 0) 0) 0 = 0 := by rw [hzero]; simp
          have hz1 : (BraidClosure.mkR3 (-(u 1)) (u 0) 0) 1 = 0 := by rw [hzero]; simp
          rw [m0] at hz0
          rw [m1] at hz1
          rcases h01 with hu0 | hu1
          · exact hu0 hz1
          · exact hu1 (by linarith)
        · dsimp only [dot3]
          rw [m0, m1, m2]; ring
      · push Not at h01
        obtain ⟨m0, m1, m2⟩ := hMkR3 1 0 0
        refine ⟨?_, ?_⟩
        · intro hzero
          have hz0 : (BraidClosure.mkR3 1 0 0) 0 = 0 := by rw [hzero]; simp
          rw [m0] at hz0
          norm_num at hz0
        · dsimp only [dot3]
          rw [m0, m1, m2, h01.1, h01.2]; ring
    let normalOf : (R3 × R3 × R3) → R3 := fun T =>
      let u₁ := T.2.1 - T.1
      let u₂ := T.2.2 - T.1
      let w := crossR3 u₁ u₂
      if w ≠ 0 then w else if u₁ ≠ 0 then perp3 u₁ else perp3 u₂
    have hNormal_spec : ∀ T : R3 × R3 × R3,
        normalOf T ≠ 0 ∧
        (∀ c₀ c₁ c₂ : ℝ, c₀ + c₁ + c₂ = 1 →
          dot3 (normalOf T) (c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2) =
            dot3 (normalOf T) T.1) := by
      intro T
      let u₁ := T.2.1 - T.1
      let u₂ := T.2.2 - T.1
      let w := crossR3 u₁ u₂
      have hw_coords : w 0 = u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1 ∧
          w 1 = u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 ∧
          w 2 = u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 :=
        hMkR3 _ _ _
      have hOrth : normalOf T ≠ 0 ∧ dot3 (normalOf T) u₁ = 0 ∧ dot3 (normalOf T) u₂ = 0 := by
        change (if w ≠ 0 then w else if u₁ ≠ 0 then perp3 u₁ else perp3 u₂) ≠ 0 ∧
          dot3 (if w ≠ 0 then w else if u₁ ≠ 0 then perp3 u₁ else perp3 u₂) u₁ = 0 ∧
          dot3 (if w ≠ 0 then w else if u₁ ≠ 0 then perp3 u₁ else perp3 u₂) u₂ = 0
        split_ifs with hw hu₁
        · refine ⟨hw, ?_, ?_⟩ <;>
          · dsimp only [dot3]
            rw [hw_coords.1, hw_coords.2.1, hw_coords.2.2]
            ring
        · push Not at hw
          obtain ⟨hperp_ne, hperp_u1⟩ := hPerp_spec u₁
          refine ⟨hperp_ne, hperp_u1, ?_⟩
          have hw0 : u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1 = 0 := by
            rw [← hw_coords.1, hw]; simp
          have hw1 : u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 = 0 := by
            rw [← hw_coords.2.1, hw]; simp
          have hw2 : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by
            rw [← hw_coords.2.2, hw]; simp
          let n := perp3 u₁
          have hLagrange : (u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2) * dot3 n u₂ -
              dot3 u₁ u₂ * dot3 n u₁ =
              -(n 0 * (u₁ 1 * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) - u₁ 2 * (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2)) +
                n 1 * (u₁ 2 * (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) - u₁ 0 * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0)) +
                n 2 * (u₁ 0 * (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2) - u₁ 1 * (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1))) := by
            dsimp only [dot3]
            ring
          rw [hw0, hw1, hw2, hperp_u1] at hLagrange
          have hProd0 : (u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2) * dot3 n u₂ = 0 := by
            linarith [hLagrange]
          have hNormPos : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 ≠ 0 := by
            intro hsq0
            have h0 : u₁ 0 = 0 := by nlinarith [sq_nonneg (u₁ 0), sq_nonneg (u₁ 1), sq_nonneg (u₁ 2)]
            have h1 : u₁ 1 = 0 := by nlinarith [sq_nonneg (u₁ 0), sq_nonneg (u₁ 1), sq_nonneg (u₁ 2)]
            have h2 : u₁ 2 = 0 := by nlinarith [sq_nonneg (u₁ 0), sq_nonneg (u₁ 1), sq_nonneg (u₁ 2)]
            exact hu₁ (hExtR3 (by simp [h0]) (by simp [h1]) (by simp [h2]))
          exact (mul_eq_zero.mp hProd0).resolve_left hNormPos
        · push Not at hu₁
          obtain ⟨hperp_ne, hperp_u2⟩ := hPerp_spec u₂
          refine ⟨hperp_ne, ?_, hperp_u2⟩
          rw [hu₁]
          dsimp only [dot3]
          simp
      refine ⟨hOrth.1, fun c₀ c₁ c₂ hc => ?_⟩
      have hc0 : c₀ = 1 - c₁ - c₂ := by linarith
      have hd1 : dot3 (normalOf T) u₁ = 0 := hOrth.2.1
      have hd2 : dot3 (normalOf T) u₂ = 0 := hOrth.2.2
      calc dot3 (normalOf T) (c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2)
          = dot3 (normalOf T) T.1 + c₁ * dot3 (normalOf T) u₁ + c₂ * dot3 (normalOf T) u₂ := by
            dsimp only [dot3, u₁, u₂]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            rw [hc0]
            ring
        _ = dot3 (normalOf T) T.1 := by rw [hd1, hd2]; ring

    let γ_mom : ℝ → R3 := fun τ => wtBary3 + BraidClosure.mkR3 τ (τ ^ 2) (τ ^ 3)
    have hγ_coords : ∀ τ : ℝ,
        (γ_mom τ) 0 = 1 / 4 + τ ∧
        (γ_mom τ) 1 = 1 / 4 + τ ^ 2 ∧
        (γ_mom τ) 2 = 1 / 4 + τ ^ 3 := by
      intro τ
      obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
      obtain ⟨m0, m1, m2⟩ := hMkR3 τ (τ ^ 2) (τ ^ 3)
      dsimp only [γ_mom, wtBary3]
      simp only [PiLp.add_apply, b0, b1, b2, m0, m1, m2]
      exact ⟨trivial, trivial, trivial⟩
    have hγ_in_tet : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 128), γ_mom τ ∈ wtOpenHomTet (1 / 8) := by
      intro τ ⟨hτ0, hτ1⟩
      have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ0
      have hτ3_pos : 0 < τ ^ 3 := pow_pos hτ0 3
      have hτ2_lt : τ ^ 2 < 1 / 128 := by nlinarith
      have hτ3_lt : τ ^ 3 < 1 / 128 := by nlinarith
      let v : R3 := BraidClosure.mkR3 (1 / 4 + 8 * τ) (1 / 4 + 8 * τ ^ 2) (1 / 4 + 8 * τ ^ 3)
      obtain ⟨v0, v1, v2⟩ := hMkR3 (1 / 4 + 8 * τ) (1 / 4 + 8 * τ ^ 2) (1 / 4 + 8 * τ ^ 3)
      obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
      obtain ⟨g0, g1, g2⟩ := hγ_coords τ
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only [v]; rw [v0]; linarith
      · dsimp only [v]; rw [v1]; linarith
      · dsimp only [v]; rw [v2]; linarith
      · dsimp only [v]; rw [v0, v1, v2]; linarith
      · refine hExtR3 ?_ ?_ ?_ <;>
        · dsimp only [v, wtBary3]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g0, g1, g2, b0, b1, b2, v0, v1, v2]
          ring
    have hNoFourRoots : ∀ (n : R3) (c t₀ t₁ t₂ t₃ : ℝ),
        n ≠ 0 →
        t₀ ≠ t₁ → t₀ ≠ t₂ → t₀ ≠ t₃ → t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
        dot3 n (γ_mom t₀) = c → dot3 n (γ_mom t₁) = c →
        dot3 n (γ_mom t₂) = c → dot3 n (γ_mom t₃) = c → False := by
      intro n c r0 r1 r2 r3 hn h01 h02 h03 h12 h13 h23 he0 he1 he2 he3
      have hDiff1 : ∀ t : ℝ, dot3 n (γ_mom t) = c → t ≠ r0 →
          n 0 + n 1 * (t + r0) + n 2 * (t ^ 2 + t * r0 + r0 ^ 2) = 0 := by
        intro t het hne
        obtain ⟨gt0, gt1, gt2⟩ := hγ_coords t
        obtain ⟨g00, g01, g02⟩ := hγ_coords r0
        have hsub : dot3 n (γ_mom t) - dot3 n (γ_mom r0) = 0 := by linarith
        dsimp only [dot3] at hsub
        rw [gt0, gt1, gt2, g00, g01, g02] at hsub
        have hfac : (t - r0) * (n 0 + n 1 * (t + r0) + n 2 * (t ^ 2 + t * r0 + r0 ^ 2)) = 0 := by
          linarith [show (t - r0) * (n 0 + n 1 * (t + r0) + n 2 * (t ^ 2 + t * r0 + r0 ^ 2)) =
            (n 0 * (1 / 4 + t) + n 1 * (1 / 4 + t ^ 2) + n 2 * (1 / 4 + t ^ 3)) -
            (n 0 * (1 / 4 + r0) + n 1 * (1 / 4 + r0 ^ 2) + n 2 * (1 / 4 + r0 ^ 3)) by ring]
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
      have hd1_1 := hDiff1 r1 he1 h01.symm
      have hd1_2 := hDiff1 r2 he2 h02.symm
      have hd1_3 := hDiff1 r3 he3 h03.symm
      have hDiff2 : ∀ t : ℝ,
          n 0 + n 1 * (t + r0) + n 2 * (t ^ 2 + t * r0 + r0 ^ 2) = 0 → t ≠ r1 →
          n 1 + n 2 * (t + r1 + r0) = 0 := by
        intro t hd1 hne
        have hfac : (t - r1) * (n 1 + n 2 * (t + r1 + r0)) = 0 := by
          linarith [hd1, hd1_1, show (t - r1) * (n 1 + n 2 * (t + r1 + r0)) =
            (n 0 + n 1 * (t + r0) + n 2 * (t ^ 2 + t * r0 + r0 ^ 2)) -
            (n 0 + n 1 * (r1 + r0) + n 2 * (r1 ^ 2 + r1 * r0 + r0 ^ 2)) by ring]
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
      have hd2_2 := hDiff2 r2 hd1_2 h12.symm
      have hd2_3 := hDiff2 r3 hd1_3 h13.symm
      have hfac3 : (r3 - r2) * n 2 = 0 := by linarith [hd2_2, hd2_3]
      have hn2 : n 2 = 0 := (mul_eq_zero.mp hfac3).resolve_left (sub_ne_zero.mpr h23.symm)
      have hn1 : n 1 = 0 := by rw [hn2] at hd2_2; linarith
      have hn0 : n 0 = 0 := by rw [hn2, hn1] at hd1_1; linarith
      exact hn (hExtR3 (by simp [hn0]) (by simp [hn1]) (by simp [hn2]))

    let e0 : R3 := BraidClosure.mkR3 1 0 0
    have he0_ne : e0 ≠ 0 := by
      intro hz
      have h10 : e0 0 = 0 := by rw [hz]; simp
      rw [(hMkR3 1 0 0).1] at h10
      norm_num at h10
    let planes : List (R3 × ℝ) := (e0, u₀ 0) :: tris.map (fun T => (normalOf T, dot3 (normalOf T) T.1))
    let L : ℕ := planes.length
    have hL_pos : 1 ≤ L := by simp [L, planes]
    have hPlanes_ne : ∀ p ∈ planes, p.1 ≠ 0 := by
      intro p hp
      simp only [planes, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨T, _, rfl⟩
      · exact he0_ne
      · exact (hNormal_spec T).1
    let M_cand : ℕ := 3 * L + 1
    let D_denom : ℝ := (((3 * L + 2) * 128 : ℕ) : ℝ)
    have hD_pos : 0 < D_denom := Nat.cast_pos.mpr (by omega)
    let τ_cand : Fin M_cand → ℝ := fun k => ((k.val + 1 : ℕ) : ℝ) / D_denom
    have hτ_in : ∀ k : Fin M_cand, τ_cand k ∈ Set.Ioo (0 : ℝ) (1 / 128) := by
      intro k
      have hk_pos : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨div_pos hk_pos hD_pos, ?_⟩
      rw [div_lt_iff₀ hD_pos]
      have hk_lt_nat : (k.val + 1) * 128 < (3 * L + 2) * 128 := by
        have hk_lt : k.val < 3 * L + 1 := k.isLt
        omega
      have hk_lt_real : (((k.val + 1) * 128 : ℕ) : ℝ) < (((3 * L + 2) * 128 : ℕ) : ℝ) := by
        exact_mod_cast hk_lt_nat
      dsimp only [D_denom]
      push_cast at hk_lt_real ⊢
      linarith
    have hτ_inj : Function.Injective τ_cand := by
      intro k₁ k₂ heq
      dsimp only [τ_cand] at heq
      have hmul : ((k₁.val + 1 : ℕ) : ℝ) = ((k₂.val + 1 : ℕ) : ℝ) := by
        have h1 : ((k₁.val + 1 : ℕ) : ℝ) / D_denom * D_denom =
            ((k₂.val + 1 : ℕ) : ℝ) / D_denom * D_denom := congrArg (· * D_denom) heq
        rwa [div_mul_cancel₀ _ (ne_of_gt hD_pos), div_mul_cancel₀ _ (ne_of_gt hD_pos)] at h1
      have hnat : k₁.val + 1 = k₂.val + 1 := Nat.cast_injective hmul
      exact Fin.ext (by omega)

    have hExists_good : ∃ k : Fin M_cand, ∀ p ∈ planes, dot3 p.1 (γ_mom (τ_cand k)) ≠ p.2 := by
      by_contra hbad
      push Not at hbad
      have hbad_idx : ∀ k : Fin M_cand, ∃ idx : Fin L,
          dot3 (planes[idx.val]'idx.isLt).1 (γ_mom (τ_cand k)) = (planes[idx.val]'idx.isLt).2 := by
        intro k
        obtain ⟨p, hp_mem, hp_eq⟩ := hbad k
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hp_mem
        exact ⟨⟨idx.val, idx.isLt⟩, hp_eq⟩
      let f_hit : Fin M_cand → Fin L := fun k => Classical.choose (hbad_idx k)
      have hf_spec : ∀ k : Fin M_cand,
          dot3 (planes[(f_hit k).val]'(f_hit k).isLt).1 (γ_mom (τ_cand k)) =
            (planes[(f_hit k).val]'(f_hit k).isLt).2 :=
        fun k => Classical.choose_spec (hbad_idx k)
      have hcard_lt : Fintype.card (Fin L) * 3 < Fintype.card (Fin M_cand) := by
        simp only [Fintype.card_fin, M_cand]; omega
      obtain ⟨idx, hfiber⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f_hit hcard_lt
      obtain ⟨k₀, k₁, k₂, k₃, hk₀, hk₁, hk₂, hk₃, h01, h02, h03, h12, h13, h23⟩ :=
        Finset.three_lt_card_iff.mp hfiber
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀ hk₁ hk₂ hk₃
      let pl := planes[idx.val]'idx.isLt
      have hpl_ne : pl.1 ≠ 0 := hPlanes_ne pl (List.getElem_mem _)
      have hr0 : dot3 pl.1 (γ_mom (τ_cand k₀)) = pl.2 := by simpa [pl, hk₀] using hf_spec k₀
      have hr1 : dot3 pl.1 (γ_mom (τ_cand k₁)) = pl.2 := by simpa [pl, hk₁] using hf_spec k₁
      have hr2 : dot3 pl.1 (γ_mom (τ_cand k₂)) = pl.2 := by simpa [pl, hk₂] using hf_spec k₂
      have hr3 : dot3 pl.1 (γ_mom (τ_cand k₃)) = pl.2 := by simpa [pl, hk₃] using hf_spec k₃
      exact hNoFourRoots pl.1 pl.2 (τ_cand k₀) (τ_cand k₁) (τ_cand k₂) (τ_cand k₃) hpl_ne
        (hτ_inj.ne h01) (hτ_inj.ne h02) (hτ_inj.ne h03)
        (hτ_inj.ne h12) (hτ_inj.ne h13) (hτ_inj.ne h23)
        hr0 hr1 hr2 hr3

    obtain ⟨k_star, hk_star⟩ := hExists_good
    refine ⟨γ_mom (τ_cand k_star), hγ_in_tet _ (hτ_in k_star), ?_, ?_⟩
    · intro heq_u0
      have hhead := hk_star (e0, u₀ 0) List.mem_cons_self
      apply hhead
      obtain ⟨e00, e01, e02⟩ := hMkR3 1 0 0
      dsimp only [dot3, e0]
      rw [heq_u0, e00, e01, e02]
      ring
    · intro T hT c₀ c₁ c₂ hc heq_T
      have hmem_T : (normalOf T, dot3 (normalOf T) T.1) ∈ planes :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨T, hT, rfl⟩)
      have hneq := hk_star _ hmem_T
      apply hneq
      dsimp only
      rw [← heq_T]
      exact (hNormal_spec T).2 c₀ c₁ c₂ hc

  
  
  
  intro W₁₁ t₀ M_n M_carr ι₀ hMan ht₀ hComp hInj hImg γ hCont_γ hLoop hMaps_γ hNull
  obtain ⟨H, p₀, hp₀, hCont_H, hMaps_H, hPer_H, hEnd_H⟩ := hNull

  let v₀ : Fin W₁₁.n := t₀.1
  let v₁ : Fin W₁₁.n := t₀.2.1
  let v₂ : Fin W₁₁.n := t₀.2.2.1
  let v₃ : Fin W₁₁.n := t₀.2.2.2
  have hCard4 : ∀ t ∈ W₁₁.tets, (zhTetFinset t).card = 4 := hMan.2.2.1
  have ht0_card : (zhTetFinset t₀).card = 4 := hCard4 t₀ ht₀
  have hCard3_le : ∀ a b c : Fin W₁₁.n, ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin W₁₁.n)).card
        ≤ ({b, c} : Finset (Fin W₁₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin W₁₁.n)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le b {c}
      _ = 3 := by simp
  have hv01 : v₀ ≠ v₁ := by
    intro heq
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      change x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [heq]
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃)
    omega
  have hv02 : v₀ ≠ v₂ := by
    intro heq
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      change x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [heq]
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃)
    omega
  have hv03 : v₀ ≠ v₃ := by
    intro heq
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      change x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [heq]
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃)
    omega
  have hv12 : v₁ ≠ v₂ := by
    intro heq
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₂, v₃} := by
      intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      change x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [heq]
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₂ v₃)
    omega
  have hv13 : v₁ ≠ v₃ := by
    intro heq
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₂, v₃} := by
      intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      change x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [heq]
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₂ v₃)
    omega
  have hv23 : v₂ ≠ v₃ := by
    intro heq
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₁, v₃} := by
      intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      change x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [heq]
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₁ v₃)
    omega

  have hSumSingle1 : ∀ v : Fin W₁₁.n, ∑ i : Fin W₁₁.n, (Pi.single v (1 : ℝ) : Fin W₁₁.n → ℝ) i = 1 := by
    intro v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [hiv]
    · intro hmem; exact absurd (Finset.mem_univ v) hmem

  have hBaryEval : ∀ lam : Fin 4 → ℝ,
      zhTetBaryComb W₁₁.n t₀ lam v₀ = lam 0 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₁ = lam 1 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₂ = lam 2 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₃ = lam 3 ∧
      (∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → zhTetBaryComb W₁₁.n t₀ lam i = 0) ∧
      (∑ i : Fin W₁₁.n, zhTetBaryComb W₁₁.n t₀ lam i = lam 0 + lam 1 + lam 2 + lam 3) := by
    intro lam
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold zhTetBaryComb
      simp [v₀, v₁, v₂, v₃, hv01, hv02, hv03]
    · unfold zhTetBaryComb
      simp [v₀, v₁, v₂, v₃, hv01.symm, hv12, hv13]
    · unfold zhTetBaryComb
      simp [v₀, v₁, v₂, v₃, hv02.symm, hv12.symm, hv23]
    · unfold zhTetBaryComb
      simp [v₀, v₁, v₂, v₃, hv03.symm, hv13.symm, hv23.symm]
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi0, hi1, hi2, hi3⟩
      unfold zhTetBaryComb
      simp [hi0, hi1, hi2, hi3]
    · unfold zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle1, mul_one]

  let μ_min : (Fin W₁₁.n → ℝ) → ℝ := fun w =>
    min (min (w v₀) (w v₁)) (min (w v₂) (w v₃))
  let u_of : (Fin W₁₁.n → ℝ) → R3 := fun w =>
    BraidClosure.mkR3 (w v₁) (w v₂) (w v₃)
  have hCont_μmin : Continuous μ_min :=
    ((continuous_apply v₀).min (continuous_apply v₁)).min
      ((continuous_apply v₂).min (continuous_apply v₃))
  have hCont_uof : Continuous u_of :=
    hContMkR3 (continuous_apply v₁) (continuous_apply v₂) (continuous_apply v₃)
  have hCont_embed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    have hEq : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single v₀ (1 : ℝ) +
        u 0 • Pi.single v₁ (1 : ℝ) +
        u 1 • Pi.single v₂ (1 : ℝ) +
        u 2 • Pi.single v₃ (1 : ℝ) := by
      funext u; rfl
    rw [hEq]
    have hc0 : Continuous (fun u : R3 => 1 - u 0 - u 1 - u 2) :=
      ((continuous_const.sub (hContCoord3 0)).sub (hContCoord3 1)).sub (hContCoord3 2)
    exact (((hc0.smul continuous_const).add ((hContCoord3 0).smul continuous_const)).add
      ((hContCoord3 1).smul continuous_const)).add ((hContCoord3 2).smul continuous_const)

  have hEmbedCoords : ∀ u : R3,
      zhStdTetEmbed W₁₁.n t₀ u v₀ = 1 - u 0 - u 1 - u 2 ∧
      zhStdTetEmbed W₁₁.n t₀ u v₁ = u 0 ∧
      zhStdTetEmbed W₁₁.n t₀ u v₂ = u 1 ∧
      zhStdTetEmbed W₁₁.n t₀ u v₃ = u 2 := by
    intro u
    obtain ⟨he0, he1, he2, he3, _, _⟩ := hBaryEval ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
    exact ⟨he0, he1, he2, he3⟩
  have hu_of_embed : ∀ u : R3, u_of (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    obtain ⟨_, he1, he2, he3⟩ := hEmbedCoords u
    obtain ⟨m0, m1, m2⟩ := hMkR3 (zhStdTetEmbed W₁₁.n t₀ u v₁)
      (zhStdTetEmbed W₁₁.n t₀ u v₂) (zhStdTetEmbed W₁₁.n t₀ u v₃)
    refine hExtR3 ?_ ?_ ?_
    · dsimp only [u_of]; rw [m0, he1]
    · dsimp only [u_of]; rw [m1, he2]
    · dsimp only [u_of]; rw [m2, he3]
  have hμ_of_embed : ∀ u : R3,
      μ_min (zhStdTetEmbed W₁₁.n t₀ u) =
        min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2)) := by
    intro u
    obtain ⟨he0, he1, he2, he3⟩ := hEmbedCoords u
    dsimp only [μ_min]
    rw [he0, he1, he2, he3]
  have hEmbedMemW : ∀ u ∈ stdTetSet3, zhStdTetEmbed W₁₁.n t₀ u ∈ W₁₁.carrier := by
    rintro u ⟨hu0, hu1, hu2, hus⟩
    refine ⟨t₀, ht₀, ?_, ?_, ?_⟩
    · intro i
      by_cases hi0 : i = v₀
      · subst hi0; rw [(hEmbedCoords u).1]; linarith
      · by_cases hi1 : i = v₁
        · subst hi1; rw [(hEmbedCoords u).2.1]; exact hu0
        · by_cases hi2 : i = v₂
          · subst hi2; rw [(hEmbedCoords u).2.2.1]; exact hu1
          · by_cases hi3 : i = v₃
            · subst hi3; rw [(hEmbedCoords u).2.2.2]; exact hu2
            · have hnot : i ∉ zhTetFinset t₀ := by
                simp [zhTetFinset, v₀, v₁, v₂, v₃, hi0, hi1, hi2, hi3]
              unfold zhStdTetEmbed
              rw [(hBaryEval _).2.2.2.2.1 i hnot]
    · unfold zhStdTetEmbed
      rw [(hBaryEval ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]).2.2.2.2.2]
      change (1 - u 0 - u 1 - u 2) + u 0 + u 1 + u 2 = 1
      ring
    · exact (hBaryEval _).2.2.2.2.1

  have hPosInTet0 : ∀ w ∈ W₁₁.carrier, 0 < μ_min w →
      u_of w ∈ stdTetSet3 ∧ zhStdTetEmbed W₁₁.n t₀ (u_of w) = w := by
    rintro w ⟨t, ht, hw_nonneg, hw_sum, hw_out⟩ hμ_pos
    have hw0_pos : 0 < w v₀ := lt_of_lt_of_le hμ_pos (le_trans (min_le_left _ _) (min_le_left _ _))
    have hw1_pos : 0 < w v₁ := lt_of_lt_of_le hμ_pos (le_trans (min_le_left _ _) (min_le_right _ _))
    have hw2_pos : 0 < w v₂ := lt_of_lt_of_le hμ_pos (le_trans (min_le_right _ _) (min_le_left _ _))
    have hw3_pos : 0 < w v₃ := lt_of_lt_of_le hμ_pos (le_trans (min_le_right _ _) (min_le_right _ _))
    have hsub : zhTetFinset t₀ ⊆ zhTetFinset t := by
      intro x hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      change x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ at hx
      by_contra hnot
      have hwx0 : w x = 0 := hw_out x hnot
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
    have hFinEq : zhTetFinset t₀ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le hsub (by rw [ht0_card, hCard4 t ht])
    have hw_eq_bary : w = zhTetBaryComb W₁₁.n t₀ ![w v₀, w v₁, w v₂, w v₃] := by
      obtain ⟨he0, he1, he2, he3, he_out, _⟩ := hBaryEval ![w v₀, w v₁, w v₂, w v₃]
      funext i
      by_cases hi0 : i = v₀
      · subst hi0; exact he0.symm
      · by_cases hi1 : i = v₁
        · subst hi1; exact he1.symm
        · by_cases hi2 : i = v₂
          · subst hi2; exact he2.symm
          · by_cases hi3 : i = v₃
            · subst hi3; exact he3.symm
            · have hnot0 : i ∉ zhTetFinset t₀ := by
                simp [zhTetFinset, v₀, v₁, v₂, v₃, hi0, hi1, hi2, hi3]
              rw [hw_out i (hFinEq ▸ hnot0), he_out i hnot0]
    have hw_sum4 : w v₀ + w v₁ + w v₂ + w v₃ = 1 := by
      have h1 : ∑ i : Fin W₁₁.n, w i = 1 := hw_sum
      rw [hw_eq_bary, (hBaryEval ![w v₀, w v₁, w v₂, w v₃]).2.2.2.2.2] at h1
      exact h1
    obtain ⟨m0, m1, m2⟩ := hMkR3 (w v₁) (w v₂) (w v₃)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only [u_of]; rw [m0]; linarith
    · dsimp only [u_of]; rw [m1]; linarith
    · dsimp only [u_of]; rw [m2]; linarith
    · dsimp only [u_of]; rw [m0, m1, m2]; linarith
    · conv_rhs => rw [hw_eq_bary]
      unfold zhStdTetEmbed
      congr 1
      funext k
      fin_cases k
      · change 1 - (u_of w) 0 - (u_of w) 1 - (u_of w) 2 = w v₀
        dsimp only [u_of]; rw [m0, m1, m2]; linarith
      · change (u_of w) 0 = w v₁
        dsimp only [u_of]; exact m0
      · change (u_of w) 1 = w v₂
        dsimp only [u_of]; exact m1
      · change (u_of w) 2 = w v₃
        dsimp only [u_of]; exact m2

  have hOpen14_iff : ∀ u : R3, u ∈ wtOpenHomTet (1 / 4) ↔
      (3 / 16 < 1 - u 0 - u 1 - u 2 ∧ 3 / 16 < u 0 ∧ 3 / 16 < u 1 ∧ 3 / 16 < u 2) := by
    intro u
    obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      simp only [wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, b1, b2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hu_s, hu0, hu1, hu2⟩
      let v : R3 := BraidClosure.mkR3 (4 * u 0 - 3 / 4) (4 * u 1 - 3 / 4) (4 * u 2 - 3 / 4)
      obtain ⟨v0, v1, v2⟩ := hMkR3 (4 * u 0 - 3 / 4) (4 * u 1 - 3 / 4) (4 * u 2 - 3 / 4)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only [v]; rw [v0]; linarith
      · dsimp only [v]; rw [v1]; linarith
      · dsimp only [v]; rw [v2]; linarith
      · dsimp only [v]; rw [v0, v1, v2]; linarith
      · refine hExtR3 ?_ ?_ ?_ <;>
        · dsimp only [v, wtBary3]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, b1, b2, v0, v1, v2]
          ring

  let Y : Set (Fin W₁₁.n → ℝ) := W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4))
  have hImgY : ι₀ '' M_carr = Y := hImg
  have hShellLe : ∀ w ∈ Y, μ_min w ≤ 3 / 16 := by
    rintro w ⟨hwW, hw_not⟩
    by_contra hgt
    push Not at hgt
    have hpos : 0 < μ_min w := by linarith
    obtain ⟨_, hw_emb⟩ := hPosInTet0 w hwW hpos
    rw [← hw_emb, hμ_of_embed] at hgt
    have hu_in : u_of w ∈ wtOpenHomTet (1 / 4) := by
      rw [hOpen14_iff]
      exact ⟨lt_of_lt_of_le hgt (le_trans (min_le_left _ _) (min_le_left _ _)),
             lt_of_lt_of_le hgt (le_trans (min_le_left _ _) (min_le_right _ _)),
             lt_of_lt_of_le hgt (le_trans (min_le_right _ _) (min_le_left _ _)),
             lt_of_lt_of_le hgt (le_trans (min_le_right _ _) (min_le_right _ _))⟩
    exact hw_not ⟨u_of w, hu_in, hw_emb⟩

  have hOpen18Gt : ∀ u ∈ wtOpenHomTet (1 / 8),
      7 / 32 < 1 - u 0 - u 1 - u 2 ∧ 7 / 32 < u 0 ∧ 7 / 32 < u 1 ∧ 7 / 32 < u 2 := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
    simp only [wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, b1, b2]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  
  
  
  
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hComp_Q : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hUC_H : UniformContinuousOn H Q := hComp_Q.uniformContinuousOn_of_continuous hCont_H
  obtain ⟨δ, hδ_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hUC_H (1 / 256 : ℝ) (by norm_num)
  obtain ⟨N_raw, hN_raw⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max 1 N_raw
  have hN1 : 1 ≤ N := le_max_left 1 N_raw
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hInvN_lt_δ : 1 / (N : ℝ) < δ := by
    have hlt_N : 1 / δ < (N : ℝ) :=
      lt_of_lt_of_le hN_raw (by exact_mod_cast le_max_right 1 N_raw)
    have hmul : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hlt_N
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)

  have hClose_coord : ∀ {p q : ℝ × ℝ}, p ∈ Q → q ∈ Q →
      |p.1 - q.1| ≤ 1 / (N : ℝ) → |p.2 - q.2| ≤ 1 / (N : ℝ) →
      (∀ v : Fin W₁₁.n, |H p v - H q v| < 1 / 256) ∧
      μ_min (H p) - 1 / 256 < μ_min (H q) := by
    intro p q hp hq hd1 hd2
    have hdist_lt : dist p q < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (max_le hd1 hd2) hInvN_lt_δ
    have hH_lt : dist (H p) (H q) < 1 / 256 := hδ_uc p hp q hq hdist_lt
    have hcoord : ∀ v : Fin W₁₁.n, |H p v - H q v| < 1 / 256 := by
      intro v
      have hle : dist (H p v) (H q v) ≤ dist (H p) (H q) := dist_le_pi_dist (H p) (H q) v
      rw [Real.dist_eq] at hle
      exact lt_of_le_of_lt hle hH_lt
    refine ⟨hcoord, ?_⟩
    have hc0 := (abs_lt.mp (hcoord v₀)).2
    have hc1 := (abs_lt.mp (hcoord v₁)).2
    have hc2 := (abs_lt.mp (hcoord v₂)).2
    have hc3 := (abs_lt.mp (hcoord v₃)).2
    have hm0 : μ_min (H p) ≤ H p v₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm1 : μ_min (H p) ≤ H p v₁ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm2 : μ_min (H p) ≤ H p v₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm3 : μ_min (H p) ≤ H p v₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))

  have hGridMemIcc : ∀ a : Fin (N + 1), (a.val : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro a
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), ?_⟩
    rw [div_le_iff₀ hN_pos, one_mul]
    exact_mod_cast Nat.le_of_lt_succ a.isLt

  let V : Fin (N + 1) → Fin (N + 1) → R3 := fun a b =>
    u_of (H ((a.val : ℝ) / (N : ℝ), (b.val : ℝ) / (N : ℝ)))
  let f_PL : ℝ × ℝ → R3 := kuhnInterp N V
  obtain ⟨hCont_fPL, hPer_fPL_raw, hTop_fPL_raw, hCell_fPL⟩ := hKuhn N V hN1
  have hV_per : ∀ a : Fin (N + 1), V a 0 = V a (Fin.last N) := by
    intro a
    dsimp only [V]
    have h0 : (((0 : Fin (N + 1)).val : ℝ) / (N : ℝ)) = 0 := by simp
    have h1 : (((Fin.last N).val : ℝ) / (N : ℝ)) = 1 := by
      simp [Fin.val_last, div_self hN_ne]
    rw [h0, h1, hPer_H _ (hGridMemIcc a)]
  have hPer_fPL : ∀ s : ℝ, f_PL (s, 0) = f_PL (s, 1) := hPer_fPL_raw hV_per
  have hV_top : ∀ b : Fin (N + 1), V (Fin.last N) b = u_of p₀ := by
    intro b
    dsimp only [V]
    have h1 : (((Fin.last N).val : ℝ) / (N : ℝ)) = 1 := by
      simp [Fin.val_last, div_self hN_ne]
    rw [h1, (hEnd_H _ (hGridMemIcc b)).2]
  have hTop_fPL : ∀ t ∈ Set.Icc (0 : ℝ) 1, f_PL (1, t) = u_of p₀ :=
    hTop_fPL_raw (u_of p₀) hV_top

  let tris : List (R3 × R3 × R3) :=
    (List.finRange N).flatMap fun i =>
      (List.finRange N).flatMap fun j =>
        [(V (Fin.castSucc i) (Fin.castSucc j),
          V (Fin.succ i) (Fin.castSucc j),
          V (Fin.succ i) (Fin.succ j)),
         (V (Fin.castSucc i) (Fin.castSucc j),
          V (Fin.castSucc i) (Fin.succ j),
          V (Fin.succ i) (Fin.succ j))]
  obtain ⟨p_miss, hp_miss_in, hp_miss_ne_u0, hp_miss_tris⟩ := hMom tris (u_of p₀)
  let p_W : Fin W₁₁.n → ℝ := zhStdTetEmbed W₁₁.n t₀ p_miss
  have hp₀_ne_pW : p₀ ≠ p_W := by
    intro heq
    apply hp_miss_ne_u0
    dsimp only [p_W] at heq
    rw [heq, hu_of_embed]
  have hfPL_ne_pmiss : ∀ p ∈ Q, f_PL p ≠ p_miss := by
    intro p hp
    obtain ⟨i, j, a₀, a₁, a₂, b₀, b₁, b₂, c₀, c₁, c₂,
      _, _, _, hc_sum, _, _, _, _, _, _, hTriOr, hf_eq⟩ := hCell_fPL p hp
    have hT_mem : (V a₀ b₀, V a₁ b₁, V a₂ b₂) ∈ tris := by
      simp only [tris, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨i, j, hTriOr⟩
    rw [show f_PL p = kuhnInterp N V p from rfl, hf_eq]
    exact hp_miss_tris _ hT_mem c₀ c₁ c₂ hc_sum

  
  let stdBary : R3 → Fin 4 → ℝ := fun u j =>
    if j.val = 0 then 1 - u 0 - u 1 - u 2
    else if j.val = 1 then u 0
    else if j.val = 2 then u 1
    else u 2
  obtain ⟨hpm0_gt, hpm1_gt, hpm2_gt, hpm3_gt⟩ := hOpen18Gt p_miss hp_miss_in
  have hd0_pos : 0 < stdBary p_miss 0 - 3 / 16 := by dsimp [stdBary]; linarith
  have hd1_pos : 0 < stdBary p_miss 1 - 3 / 16 := by dsimp [stdBary]; linarith
  have hd2_pos : 0 < stdBary p_miss 2 - 3 / 16 := by dsimp [stdBary]; linarith
  have hd3_pos : 0 < stdBary p_miss 3 - 3 / 16 := by dsimp [stdBary]; linarith
  let q_miss : Fin 4 → R3 → ℝ := fun j u =>
    (stdBary p_miss j - stdBary u j) / (stdBary p_miss j - 3 / 16)
  let ρ_miss : R3 → ℝ := fun u =>
    max (max (q_miss 0 u) (q_miss 1 u)) (max (q_miss 2 u) (q_miss 3 u))
  let r_push : R3 → R3 := fun u =>
    p_miss + (min (1 : ℝ) (ρ_miss u))⁻¹ • (u - p_miss)
  have hCont_stdBary : ∀ j : Fin 4, Continuous (fun u : R3 => stdBary u j) := by
    intro j
    fin_cases j
    · dsimp [stdBary]
      exact (((continuous_const.sub (hContCoord3 0)).sub (hContCoord3 1)).sub (hContCoord3 2))
    · dsimp [stdBary]; exact hContCoord3 0
    · dsimp [stdBary]; exact hContCoord3 1
    · dsimp [stdBary]; exact hContCoord3 2
  have hCont_qmiss : ∀ j : Fin 4, Continuous (q_miss j) := fun j =>
    (continuous_const.sub (hCont_stdBary j)).div_const _
  have hCont_ρ : Continuous ρ_miss :=
    ((hCont_qmiss 0).max (hCont_qmiss 1)).max ((hCont_qmiss 2).max (hCont_qmiss 3))
  have hρ_pos : ∀ u : R3, u ≠ p_miss → 0 < ρ_miss u := by
    intro u hne
    by_contra hle
    push Not at hle
    have hq0 : q_miss 0 u ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle
    have hq1 : q_miss 1 u ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle
    have hq2 : q_miss 2 u ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
    have hq3 : q_miss 3 u ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
    have hb0 : stdBary p_miss 0 - stdBary u 0 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hq0 (le_of_lt hd0_pos)
      dsimp only [q_miss] at this
      rwa [div_mul_cancel₀ _ (ne_of_gt hd0_pos)] at this
    have hb1 : stdBary p_miss 1 - stdBary u 1 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hq1 (le_of_lt hd1_pos)
      dsimp only [q_miss] at this
      rwa [div_mul_cancel₀ _ (ne_of_gt hd1_pos)] at this
    have hb2 : stdBary p_miss 2 - stdBary u 2 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hq2 (le_of_lt hd2_pos)
      dsimp only [q_miss] at this
      rwa [div_mul_cancel₀ _ (ne_of_gt hd2_pos)] at this
    have hb3 : stdBary p_miss 3 - stdBary u 3 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hq3 (le_of_lt hd3_pos)
      dsimp only [q_miss] at this
      rwa [div_mul_cancel₀ _ (ne_of_gt hd3_pos)] at this
    dsimp [stdBary] at hb0 hb1 hb2 hb3
    exact hne (hExtR3 (by linarith) (by linarith) (by linarith))

  let S_punc : Set R3 := ({p_miss} : Set R3)ᶜ
  have hContOn_rpush : ContinuousOn r_push S_punc := by
    have hContOn_inv : ContinuousOn (fun u : R3 => (min (1 : ℝ) (ρ_miss u))⁻¹) S_punc :=
      (continuous_const.min hCont_ρ).continuousOn.inv₀ fun u hu =>
        ne_of_gt (lt_min zero_lt_one (hρ_pos u hu))
    exact continuousOn_const.add (hContOn_inv.smul (continuousOn_id.sub continuousOn_const))

  have hρ_lt1_iff : ∀ u : R3, ρ_miss u < 1 ↔ u ∈ wtOpenHomTet (1 / 4) := by
    intro u
    rw [hOpen14_iff]
    dsimp only [ρ_miss]
    simp only [max_lt_iff]
    have h0 : q_miss 0 u < 1 ↔ 3 / 16 < 1 - u 0 - u 1 - u 2 := by
      dsimp only [q_miss]
      rw [div_lt_iff₀ hd0_pos]
      dsimp [stdBary]
      constructor <;> intro h <;> linarith
    have h1 : q_miss 1 u < 1 ↔ 3 / 16 < u 0 := by
      dsimp only [q_miss]
      rw [div_lt_iff₀ hd1_pos]
      dsimp [stdBary]
      constructor <;> intro h <;> linarith
    have h2 : q_miss 2 u < 1 ↔ 3 / 16 < u 1 := by
      dsimp only [q_miss]
      rw [div_lt_iff₀ hd2_pos]
      dsimp [stdBary]
      constructor <;> intro h <;> linarith
    have h3 : q_miss 3 u < 1 ↔ 3 / 16 < u 2 := by
      dsimp only [q_miss]
      rw [div_lt_iff₀ hd3_pos]
      dsimp [stdBary]
      constructor <;> intro h <;> linarith
    rw [h0, h1, h2, h3, and_assoc]

  have hrpush_fix : ∀ u : R3, u ∉ wtOpenHomTet (1 / 4) → r_push u = u := by
    intro u hnot
    have hge1 : 1 ≤ ρ_miss u := le_of_not_gt (mt (hρ_lt1_iff u).mp hnot)
    dsimp only [r_push]
    rw [min_eq_left hge1, inv_one, one_smul, add_sub_cancel]

  have hrpush_shell : ∀ u ∈ stdTetSet3, u ≠ p_miss →
      r_push u ∈ stdTetSet3 ∧ r_push u ∉ wtOpenHomTet (1 / 4) := by
    intro u hu_std hne
    by_cases hu_in : u ∈ wtOpenHomTet (1 / 4)
    · have hlt1 : ρ_miss u < 1 := (hρ_lt1_iff u).mpr hu_in
      have hpos : 0 < ρ_miss u := hρ_pos u hne
      have hr_ne : ρ_miss u ≠ 0 := ne_of_gt hpos
      have hrpush_eq : r_push u = p_miss + (ρ_miss u)⁻¹ • (u - p_miss) := by
        dsimp only [r_push]
        rw [min_eq_right (le_of_lt hlt1)]
      have hbary_aff : ∀ j : Fin 4,
          stdBary (r_push u) j =
            stdBary p_miss j - (ρ_miss u)⁻¹ * (stdBary p_miss j - stdBary u j) := by
        intro j
        rw [hrpush_eq]
        fin_cases j <;>
        · dsimp [stdBary]
          ring
      have hd_pos_fn : ∀ j : Fin 4, 0 < stdBary p_miss j - 3 / 16 := by
        intro j; fin_cases j
        · exact hd0_pos
        · exact hd1_pos
        · exact hd2_pos
        · exact hd3_pos
      have hq_le_ρ : ∀ j : Fin 4, q_miss j u ≤ ρ_miss u := by
        intro j; fin_cases j
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hbary_ge : ∀ j : Fin 4, 3 / 16 ≤ stdBary (r_push u) j := by
        intro j
        have hd_j := hd_pos_fn j
        have h1 : stdBary p_miss j - stdBary u j ≤ ρ_miss u * (stdBary p_miss j - 3 / 16) :=
          (div_le_iff₀ hd_j).mp (hq_le_ρ j)
        have h2 : (ρ_miss u)⁻¹ * (stdBary p_miss j - stdBary u j) ≤ stdBary p_miss j - 3 / 16 := by
          have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hpos))
          rwa [inv_mul_cancel_left₀ hr_ne] at this
        rw [hbary_aff j]
        linarith
      have hb0 := hbary_ge 0
      have hb1 := hbary_ge 1
      have hb2 := hbary_ge 2
      have hb3 := hbary_ge 3
      dsimp [stdBary] at hb0 hb1 hb2 hb3
      refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
      have hex_j : ∃ j : Fin 4, ρ_miss u = q_miss j u := by
        dsimp only [ρ_miss]
        rcases max_choice (max (q_miss 0 u) (q_miss 1 u)) (max (q_miss 2 u) (q_miss 3 u)) with hL | hR
        · rw [hL]
          rcases max_choice (q_miss 0 u) (q_miss 1 u) with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · rw [hR]
          rcases max_choice (q_miss 2 u) (q_miss 3 u) with h2 | h3
          · exact ⟨2, h2⟩
          · exact ⟨3, h3⟩
      obtain ⟨j_star, hj_star⟩ := hex_j
      have hd_j := hd_pos_fn j_star
      have hnum_eq : stdBary p_miss j_star - stdBary u j_star =
          ρ_miss u * (stdBary p_miss j_star - 3 / 16) := by
        rw [hj_star]; dsimp only [q_miss]
        exact (div_mul_cancel₀ _ (ne_of_gt hd_j)).symm
      have hb_star_eq : stdBary (r_push u) j_star = 3 / 16 := by
        rw [hbary_aff j_star, hnum_eq, inv_mul_cancel_left₀ hr_ne]
        ring
      rw [hOpen14_iff]
      rintro ⟨hs_gt, h0_gt, h1_gt, h2_gt⟩
      fin_cases j_star <;>
      · dsimp [stdBary] at hb_star_eq
        linarith
    · rw [hrpush_fix u hu_in]
      exact ⟨hu_std, hu_in⟩

  let W_punc : Set (Fin W₁₁.n → ℝ) := W₁₁.carrier \ {p_W}
  let R_W : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun w =>
    if 0 < μ_min w then zhStdTetEmbed W₁₁.n t₀ (r_push (u_of w)) else w
  have hFix_RW : ∀ w ∈ Y, R_W w = w := by
    rintro w ⟨hwW, hw_not⟩
    dsimp only [R_W]
    split_ifs with hpos
    · obtain ⟨_, hw_emb⟩ := hPosInTet0 w hwW hpos
      have hu_not : u_of w ∉ wtOpenHomTet (1 / 4) := fun hu => hw_not ⟨u_of w, hu, hw_emb⟩
      rw [hrpush_fix (u_of w) hu_not, hw_emb]
    · rfl
  have hMaps_RW : Set.MapsTo R_W W_punc Y := by
    rintro w ⟨hwW, hw_ne⟩
    dsimp only [R_W]
    split_ifs with hpos
    · obtain ⟨hu_std, hw_emb⟩ := hPosInTet0 w hwW hpos
      have hu_ne : u_of w ≠ p_miss := by
        intro heq
        exact hw_ne (Set.mem_singleton_iff.mpr (by rw [← hw_emb, heq]))
      obtain ⟨hr_std, hr_not⟩ := hrpush_shell (u_of w) hu_std hu_ne
      refine ⟨hEmbedMemW _ hr_std, ?_⟩
      rintro ⟨u', hu'_in, hu'_eq⟩
      have heq_u : u' = r_push (u_of w) := by
        have := congrArg u_of hu'_eq
        rwa [hu_of_embed, hu_of_embed] at this
      exact hr_not (heq_u ▸ hu'_in)
    · refine ⟨hwW, ?_⟩
      rintro ⟨u', hu'_in, rfl⟩
      obtain ⟨hs_gt, h0_gt, h1_gt, h2_gt⟩ := (hOpen14_iff u').mp hu'_in
      have hμ_gt : 3 / 16 < μ_min (zhStdTetEmbed W₁₁.n t₀ u') := by
        rw [hμ_of_embed]
        exact lt_min (lt_min hs_gt h0_gt) (lt_min h1_gt h2_gt)
      linarith
  have hCont_RW : ContinuousOn R_W W_punc := by
    let U₁ : Set (Fin W₁₁.n → ℝ) := {w | μ_min w < 3 / 16}
    let U₂ : Set (Fin W₁₁.n → ℝ) := {w | 0 < μ_min w} ∩ ({p_W} : Set (Fin W₁₁.n → ℝ))ᶜ
    have hOpen_U₁ : IsOpen U₁ := isOpen_lt hCont_μmin continuous_const
    have hOpen_U₂ : IsOpen U₂ :=
      (isOpen_lt continuous_const hCont_μmin).inter isClosed_singleton.isOpen_compl
    intro w₀ hw₀
    rcases lt_or_ge (μ_min w₀) (3 / 16) with hlt | hge
    · have hEq1 : Set.EqOn R_W id (W_punc ∩ U₁) := by
        rintro w ⟨⟨hwW, _⟩, hw_lt⟩
        apply hFix_RW w ⟨hwW, ?_⟩
        rintro ⟨u', hu'_in, rfl⟩
        obtain ⟨hs_gt, h0_gt, h1_gt, h2_gt⟩ := (hOpen14_iff u').mp hu'_in
        have hμ_gt : 3 / 16 < μ_min (zhStdTetEmbed W₁₁.n t₀ u') := by
          rw [hμ_of_embed]
          exact lt_min (lt_min hs_gt h0_gt) (lt_min h1_gt h2_gt)
        change μ_min (zhStdTetEmbed W₁₁.n t₀ u') < 3 / 16 at hw_lt
        linarith
      have hCw1 : ContinuousWithinAt R_W (W_punc ∩ U₁) w₀ :=
        continuousWithinAt_id.congr hEq1 (hEq1 ⟨hw₀, hlt⟩)
      exact hCw1.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin W_punc (hOpen_U₁.mem_nhds hlt))
    · have hw₀_U₂ : w₀ ∈ U₂ := ⟨show 0 < μ_min w₀ by linarith, hw₀.2⟩
      let g_push : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) :=
        fun w => zhStdTetEmbed W₁₁.n t₀ (r_push (u_of w))
      have hMaps_U₂ : Set.MapsTo u_of (W_punc ∩ U₂) S_punc := by
        rintro w ⟨⟨hwW, hw_ne⟩, hw_pos, _⟩ heq
        change u_of w = p_miss at heq
        obtain ⟨_, hw_emb⟩ := hPosInTet0 w hwW hw_pos
        exact hw_ne (Set.mem_singleton_iff.mpr (by rw [← hw_emb, heq]))
      have hContOn_g : ContinuousOn g_push (W_punc ∩ U₂) :=
        hCont_embed.comp_continuousOn (hContOn_rpush.comp hCont_uof.continuousOn hMaps_U₂)
      have hEq2 : Set.EqOn R_W g_push (W_punc ∩ U₂) := by
        rintro w ⟨_, hw_pos, _⟩
        dsimp only [R_W, g_push]
        split_ifs with h
        · rfl
        · exact absurd hw_pos h
      have hCw2 : ContinuousWithinAt R_W (W_punc ∩ U₂) w₀ :=
        (hContOn_g w₀ ⟨hw₀, hw₀_U₂⟩).congr hEq2 (hEq2 ⟨hw₀, hw₀_U₂⟩)
      exact hCw2.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin W_punc (hOpen_U₂.mem_nhds hw₀_U₂))

  
  let clamp01 : ℝ → ℝ := fun x => min 1 (max 0 x)
  let q_clamp : ℝ × ℝ → ℝ × ℝ := fun p => (clamp01 p.1, clamp01 p.2)
  have hCont_clamp01 : Continuous clamp01 :=
    continuous_const.min (continuous_const.max continuous_id)
  have hCont_qclamp : Continuous q_clamp :=
    (hCont_clamp01.comp continuous_fst).prodMk (hCont_clamp01.comp continuous_snd)
  have hclamp01_mem : ∀ x : ℝ, clamp01 x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_min (by norm_num) (le_max_left 0 x), min_le_left 1 _⟩
  have hclamp01_id : ∀ x ∈ Set.Icc (0 : ℝ) 1, clamp01 x = x := fun x hx => by
    dsimp only [clamp01]
    rw [max_eq_right hx.1, min_eq_right hx.2]
  have hqclamp_mem : ∀ p : ℝ × ℝ, q_clamp p ∈ Q := fun p =>
    ⟨hclamp01_mem p.1, hclamp01_mem p.2⟩
  have hqclamp_id : ∀ p ∈ Q, q_clamp p = p := fun p hp =>
    Prod.ext (hclamp01_id p.1 hp.1) (hclamp01_id p.2 hp.2)

  let H_ext : ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun p => H (q_clamp p)
  have hCont_Hext : Continuous H_ext := hCont_H.comp_continuous hCont_qclamp hqclamp_mem
  have hHext_memW : ∀ p : ℝ × ℝ, H_ext p ∈ W₁₁.carrier := fun p =>
    hMaps_H _ (hqclamp_mem p).1 _ (hqclamp_mem p).2

  let η_s : ℝ → ℝ := fun s => min 1 (max 0 ((N : ℝ) * s))
  let η_μ : (Fin W₁₁.n → ℝ) → ℝ := fun w => min 1 (max 0 (32 * μ_min w - 2))
  let θ : ℝ × ℝ → ℝ := fun p => η_s p.1 * η_μ (H_ext p)
  have hCont_θ : Continuous θ :=
    (continuous_const.min (continuous_const.max (continuous_const.mul continuous_fst))).mul
      (continuous_const.min (continuous_const.max
        ((continuous_const.mul (hCont_μmin.comp hCont_Hext)).sub continuous_const)))
  have hθ_bounds : ∀ p : ℝ × ℝ, 0 ≤ θ p ∧ θ p ≤ 1 := by
    intro p
    have hs0 : 0 ≤ η_s p.1 := le_min (by norm_num) (le_max_left _ _)
    have hs1 : η_s p.1 ≤ 1 := min_le_left _ _
    have hμ0 : 0 ≤ η_μ (H_ext p) := le_min (by norm_num) (le_max_left _ _)
    have hμ1 : η_μ (H_ext p) ≤ 1 := min_le_left _ _
    dsimp only [θ]
    exact ⟨mul_nonneg hs0 hμ0, by nlinarith⟩
  have hθ_zero_of_μ : ∀ p : ℝ × ℝ, μ_min (H_ext p) ≤ 1 / 16 → θ p = 0 := by
    intro p hle
    have hmax0 : max (0 : ℝ) (32 * μ_min (H_ext p) - 2) = 0 := max_eq_left (by linarith)
    have hη0 : η_μ (H_ext p) = 0 := by
      dsimp only [η_μ]; rw [hmax0]; exact min_eq_right (by norm_num)
    dsimp only [θ]; rw [hη0, mul_zero]

  let G_hi : ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun p =>
    zhStdTetEmbed W₁₁.n t₀ ((1 - θ p) • u_of (H_ext p) + θ p • f_PL p)
  have hCont_Ghi : Continuous G_hi :=
    hCont_embed.comp
      (((continuous_const.sub hCont_θ).smul (hCont_uof.comp hCont_Hext)).add
        (hCont_θ.smul hCont_fPL))
  let H₁ : ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun p =>
    if μ_min (H_ext p) ≤ 1 / 32 then H_ext p else G_hi p

  have hCont_H₁ : Continuous H₁ := by
    let C_lo : Set (ℝ × ℝ) := {p | μ_min (H_ext p) ≤ 1 / 16}
    let C_hi : Set (ℝ × ℝ) := {p | 1 / 32 ≤ μ_min (H_ext p)}
    have hClosed_lo : IsClosed C_lo := isClosed_le (hCont_μmin.comp hCont_Hext) continuous_const
    have hClosed_hi : IsClosed C_hi := isClosed_le continuous_const (hCont_μmin.comp hCont_Hext)
    have hUnion : C_lo ∪ C_hi = Set.univ := by
      ext p
      constructor
      · intro _; trivial
      · intro _
        rcases le_total (μ_min (H_ext p)) (1 / 16) with hle | hge
        · exact Or.inl hle
        · exact Or.inr (show (1 / 32 : ℝ) ≤ μ_min (H_ext p) by linarith)
    have hOn_lo : ContinuousOn H₁ C_lo := by
      refine hCont_Hext.continuousOn.congr ?_
      intro p hp
      change (if μ_min (H_ext p) ≤ 1 / 32 then H_ext p else G_hi p) = H_ext p
      split_ifs with h32
      · rfl
      · have hpos : 0 < μ_min (H_ext p) := by linarith
        have hθ0 : θ p = 0 := hθ_zero_of_μ p hp
        dsimp only [G_hi]
        rw [hθ0, sub_zero, one_smul, zero_smul, add_zero]
        exact (hPosInTet0 (H_ext p) (hHext_memW p) hpos).2
    have hOn_hi : ContinuousOn H₁ C_hi := by
      refine hCont_Ghi.continuousOn.congr ?_
      intro p hp
      change (if μ_min (H_ext p) ≤ 1 / 32 then H_ext p else G_hi p) = G_hi p
      split_ifs with h32
      · have hpos : 0 < μ_min (H_ext p) := by linarith [show (1 / 32 : ℝ) ≤ μ_min (H_ext p) from hp]
        have hle16 : μ_min (H_ext p) ≤ 1 / 16 := by linarith
        have hθ0 : θ p = 0 := hθ_zero_of_μ p hle16
        dsimp only [G_hi]
        rw [hθ0, sub_zero, one_smul, zero_smul, add_zero]
        exact ((hPosInTet0 (H_ext p) (hHext_memW p) hpos).2).symm
      · rfl
    have hOn_univ : ContinuousOn H₁ Set.univ := by
      rw [← hUnion]
      exact ContinuousOn.union_of_isClosed hOn_lo hOn_hi hClosed_lo hClosed_hi
    exact continuous_iff_continuousAt.mpr fun p =>
      (hOn_univ p (Set.mem_univ p)).continuousAt Filter.univ_mem

  have hH₁_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (0, t) = ι₀ (γ t) := by
    intro t ht
    have hq0 : q_clamp (0, t) = (0, t) := hqclamp_id (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩
    have hH0 : H_ext (0, t) = ι₀ (γ t) := by
      dsimp only [H_ext]; rw [hq0, (hEnd_H t ht).1]; rfl
    have hηs0 : η_s 0 = 0 := by dsimp only [η_s]; norm_num
    have hθ0 : θ (0, t) = 0 := by dsimp only [θ]; rw [hηs0, zero_mul]
    dsimp only [H₁]
    split_ifs with h32
    · exact hH0
    · have hpos : 0 < μ_min (H_ext (0, t)) := by linarith
      dsimp only [G_hi]
      rw [hθ0, sub_zero, one_smul, zero_smul, add_zero,
        (hPosInTet0 (H_ext (0, t)) (hHext_memW (0, t)) hpos).2, hH0]

  have hH₁_top : ∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (1, t) = p₀ := by
    intro t ht
    have hq1 : q_clamp (1, t) = (1, t) := hqclamp_id (1, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩
    have hH1 : H_ext (1, t) = p₀ := by dsimp only [H_ext]; rw [hq1, (hEnd_H t ht).2]
    dsimp only [H₁]
    split_ifs with h32
    · exact hH1
    · have hpos : 0 < μ_min p₀ := by rw [← hH1]; linarith
      dsimp only [G_hi]
      rw [hH1, hTop_fPL t ht, ← add_smul, sub_add_cancel, one_smul]
      exact (hPosInTet0 p₀ hp₀ hpos).2

  have hH₁_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H₁ (s, 0) = H₁ (s, 1) := by
    intro s hs
    have hq0 : q_clamp (s, 0) = (s, 0) := hqclamp_id (s, 0) ⟨hs, ⟨by norm_num, by norm_num⟩⟩
    have hq1 : q_clamp (s, 1) = (s, 1) := hqclamp_id (s, 1) ⟨hs, ⟨by norm_num, by norm_num⟩⟩
    have hHeq : H_ext (s, 0) = H_ext (s, 1) := by
      dsimp only [H_ext]; rw [hq0, hq1, hPer_H s hs]
    have hθeq : θ (s, 0) = θ (s, 1) := by dsimp only [θ]; rw [hHeq]
    dsimp only [H₁, G_hi]
    rw [hHeq, hθeq, hPer_fPL s]

  have hH₁_punc : ∀ p ∈ Q, H₁ p ∈ W_punc := by
    intro p hp
    have hqp : q_clamp p = p := hqclamp_id p hp
    have hHp_eq : H_ext p = H p := by dsimp only [H_ext]; rw [hqp]
    have hHp_W : H p ∈ W₁₁.carrier := hMaps_H p.1 hp.1 p.2 hp.2
    dsimp only [H₁]
    split_ifs with h32
    · rw [hHp_eq]
      refine ⟨hHp_W, ?_⟩
      intro heq_pW
      have hμ_pW : 7 / 32 < μ_min p_W := by
        dsimp only [p_W]; rw [hμ_of_embed]
        exact lt_min (lt_min hpm0_gt hpm1_gt) (lt_min hpm2_gt hpm3_gt)
      rw [hHp_eq, heq_pW] at h32
      linarith
    · rw [hHp_eq] at h32
      have hμ_gt32 : 1 / 32 < μ_min (H p) := by linarith
      obtain ⟨hu_Hp_std, hHp_emb⟩ := hPosInTet0 (H p) hHp_W (by linarith)
      obtain ⟨i, j, a₀, a₁, a₂, b₀, b₁, b₂, c₀, c₁, c₂,
        hc0, hc1, hc2, hc_sum, hi_lo, hi_hi, hj_lo, hj_hi, ha_mem, hb_mem, _, hf_eq⟩ :=
        hCell_fPL p hp
      have hCorner_props : ∀ (a b : Fin (N + 1)),
          (a = Fin.castSucc i ∨ a = Fin.succ i) →
          (b = Fin.castSucc j ∨ b = Fin.succ j) →
          V a b ∈ stdTetSet3 ∧ ∀ k : Fin 3, |(V a b) k - (u_of (H p)) k| ≤ 1 / 256 := by
        intro a b ha hb
        let q_c : ℝ × ℝ := ((a.val : ℝ) / (N : ℝ), (b.val : ℝ) / (N : ℝ))
        have hqc_Q : q_c ∈ Q := ⟨hGridMemIcc a, hGridMemIcc b⟩
        have hstep_i : ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) - (i.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; rw [← sub_div]; ring
        have hstep_j : ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) - (j.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; rw [← sub_div]; ring
        have hd1 : |p.1 - q_c.1| ≤ 1 / (N : ℝ) := by
          dsimp only [q_c]
          rcases ha with rfl | rfl
          · simp only [Fin.val_castSucc]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · simp only [Fin.val_succ]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hd2 : |p.2 - q_c.2| ≤ 1 / (N : ℝ) := by
          dsimp only [q_c]
          rcases hb with rfl | rfl
          · simp only [Fin.val_castSucc]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · simp only [Fin.val_succ]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        obtain ⟨hcoord_lt, hμ_qc_gt⟩ := hClose_coord hp hqc_Q hd1 hd2
        have hHqc_W : H q_c ∈ W₁₁.carrier := hMaps_H _ hqc_Q.1 _ hqc_Q.2
        have hV_std : V a b ∈ stdTetSet3 :=
          (hPosInTet0 (H q_c) hHqc_W (by linarith)).1
        refine ⟨hV_std, fun k => ?_⟩
        obtain ⟨m_qc0, m_qc1, m_qc2⟩ := hMkR3 (H q_c v₁) (H q_c v₂) (H q_c v₃)
        obtain ⟨m_p0, m_p1, m_p2⟩ := hMkR3 (H p v₁) (H p v₂) (H p v₃)
        fin_cases k
        · change |(u_of (H q_c)) 0 - (u_of (H p)) 0| ≤ 1 / 256
          dsimp only [u_of]; rw [m_qc0, m_p0, abs_sub_comm]; exact le_of_lt (hcoord_lt v₁)
        · change |(u_of (H q_c)) 1 - (u_of (H p)) 1| ≤ 1 / 256
          dsimp only [u_of]; rw [m_qc1, m_p1, abs_sub_comm]; exact le_of_lt (hcoord_lt v₂)
        · change |(u_of (H q_c)) 2 - (u_of (H p)) 2| ≤ 1 / 256
          dsimp only [u_of]; rw [m_qc2, m_p2, abs_sub_comm]; exact le_of_lt (hcoord_lt v₃)
      obtain ⟨hV0_std, hV0_close⟩ :=
        hCorner_props a₀ b₀ (ha_mem a₀ (by simp)) (hb_mem b₀ (by simp))
      obtain ⟨hV1_std, hV1_close⟩ :=
        hCorner_props a₁ b₁ (ha_mem a₁ (by simp)) (hb_mem b₁ (by simp))
      obtain ⟨hV2_std, hV2_close⟩ :=
        hCorner_props a₂ b₂ (ha_mem a₂ (by simp)) (hb_mem b₂ (by simp))
      have hfPL_eq : f_PL p = c₀ • V a₀ b₀ + c₁ • V a₁ b₁ + c₂ • V a₂ b₂ := hf_eq
      have hfPL_std : f_PL p ∈ stdTetSet3 := by
        rcases hV0_std with ⟨hv00, hv01', hv02', hv0s⟩
        rcases hV1_std with ⟨hv10, hv11', hv12', hv1s⟩
        rcases hV2_std with ⟨hv20, hv21', hv22', hv2s⟩
        rw [hfPL_eq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith
      obtain ⟨hθ0, hθ1⟩ := hθ_bounds p
      let u₁ : R3 := (1 - θ p) • u_of (H p) + θ p • f_PL p
      have hu₁_std : u₁ ∈ stdTetSet3 := by
        rcases hu_Hp_std with ⟨hu0, hu1, hu2, hus⟩
        rcases hfPL_std with ⟨hf0, hf1, hf2, hfs⟩
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          dsimp only [u₁] <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith
      have hGhi_eq : G_hi p = zhStdTetEmbed W₁₁.n t₀ u₁ := by
        dsimp only [G_hi, u₁]; rw [hHp_eq]
      rw [hGhi_eq]
      refine ⟨hEmbedMemW u₁ hu₁_std, ?_⟩
      intro heq_pW
      have hu₁_eq : u₁ = p_miss := by
        have := congrArg u_of heq_pW
        dsimp only [p_W] at this
        rwa [hu_of_embed, hu_of_embed] at this
      have hu₁_close : ∀ k : Fin 3, |u₁ k - (u_of (H p)) k| ≤ 1 / 256 := by
        intro k
        rcases abs_le.mp (hV0_close k) with ⟨hd0_lo, hd0_hi⟩
        rcases abs_le.mp (hV1_close k) with ⟨hd1_lo, hd1_hi⟩
        rcases abs_le.mp (hV2_close k) with ⟨hd2_lo, hd2_hi⟩
        have hf_coord : (f_PL p) k = c₀ * (V a₀ b₀) k + c₁ * (V a₁ b₁) k + c₂ * (V a₂ b₂) k := by
          rw [hfPL_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hf_diff : (f_PL p) k - (u_of (H p)) k =
            c₀ * ((V a₀ b₀) k - (u_of (H p)) k) +
            c₁ * ((V a₁ b₁) k - (u_of (H p)) k) +
            c₂ * ((V a₂ b₂) k - (u_of (H p)) k) := by
          rw [hf_coord]
          have h1 : (u_of (H p)) k = (c₀ + c₁ + c₂) * (u_of (H p)) k := by rw [hc_sum, one_mul]
          linarith
        have hf_lo : -(1 / 256) ≤ (f_PL p) k - (u_of (H p)) k := by nlinarith
        have hf_hi : (f_PL p) k - (u_of (H p)) k ≤ 1 / 256 := by nlinarith
        have hu₁_diff : u₁ k - (u_of (H p)) k = θ p * ((f_PL p) k - (u_of (H p)) k) := by
          dsimp only [u₁]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hu₁_diff]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      rcases abs_le.mp (hu₁_close 0) with ⟨hc0_lo, hc0_hi⟩
      rcases abs_le.mp (hu₁_close 1) with ⟨hc1_lo, hc1_hi⟩
      rcases abs_le.mp (hu₁_close 2) with ⟨hc2_lo, hc2_hi⟩
      rw [hu₁_eq] at hc0_lo hc0_hi hc1_lo hc1_hi hc2_lo hc2_hi
      obtain ⟨he_Hp0, he_Hp1, he_Hp2, he_Hp3⟩ := hEmbedCoords (u_of (H p))
      rw [hHp_emb] at he_Hp0 he_Hp1 he_Hp2 he_Hp3
      have hμ_Hp_gt : 53 / 256 < μ_min (H p) := by
        dsimp only [μ_min]
        rw [he_Hp0, he_Hp1, he_Hp2, he_Hp3]
        exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      have hημ_one : η_μ (H_ext p) = 1 := by
        rw [hHp_eq]
        dsimp only [η_μ]
        exact min_eq_left (le_trans (by linarith) (le_max_right 0 _))
      have hp1_ge : 1 / (N : ℝ) ≤ p.1 := by
        by_contra hp1_lt
        push Not at hp1_lt
        let p_bot : ℝ × ℝ := (0, p.2)
        have hp_bot_Q : p_bot ∈ Q := ⟨⟨by norm_num, by norm_num⟩, hp.2⟩
        have hdist_bot : dist p p_bot < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only [p_bot]
          rw [sub_zero, sub_self, abs_zero, abs_of_nonneg hp.1.1, max_eq_left hp.1.1]
          exact lt_trans hp1_lt hInvN_lt_δ
        have hH_bot_lt : dist (H p) (H p_bot) < 1 / 256 := hδ_uc p hp p_bot hp_bot_Q hdist_bot
        have hcoord_bot : ∀ v : Fin W₁₁.n, |H p v - H p_bot v| < 1 / 256 := by
          intro v
          have hle := dist_le_pi_dist (H p) (H p_bot) v
          rw [Real.dist_eq] at hle
          exact lt_of_le_of_lt hle hH_bot_lt
        have hb0 := (abs_lt.mp (hcoord_bot v₀)).2
        have hb1 := (abs_lt.mp (hcoord_bot v₁)).2
        have hb2 := (abs_lt.mp (hcoord_bot v₂)).2
        have hb3 := (abs_lt.mp (hcoord_bot v₃)).2
        have hm0 : μ_min (H p) ≤ H p v₀ := le_trans (min_le_left _ _) (min_le_left _ _)
        have hm1 : μ_min (H p) ≤ H p v₁ := le_trans (min_le_left _ _) (min_le_right _ _)
        have hm2 : μ_min (H p) ≤ H p v₂ := le_trans (min_le_right _ _) (min_le_left _ _)
        have hm3 : μ_min (H p) ≤ H p v₃ := le_trans (min_le_right _ _) (min_le_right _ _)
        have hμ_bot_gt : μ_min (H p) - 1 / 256 < μ_min (H p_bot) :=
          lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
        have hHbot_memY : H p_bot ∈ Y := by
          dsimp only [p_bot]
          rw [(hEnd_H p.2 hp.2).1]
          change ι₀ (γ p.2) ∈ Y
          rw [← hImgY]
          exact Set.mem_image_of_mem ι₀ (hMaps_γ hp.2)
        have hμ_bot_le : μ_min (H p_bot) ≤ 3 / 16 := hShellLe (H p_bot) hHbot_memY
        linarith
      have hηs_one : η_s p.1 = 1 := by
        have hNp1 : 1 ≤ (N : ℝ) * p.1 := by
          have := (div_le_iff₀ hN_pos).mp hp1_ge
          linarith
        dsimp only [η_s]
        exact min_eq_left (le_trans hNp1 (le_max_right 0 _))
      have hθ_one : θ p = 1 := by
        dsimp only [θ]; rw [hηs_one, hημ_one, mul_one]
      have hu₁_fPL : u₁ = f_PL p := by
        dsimp only [u₁]; rw [hθ_one, sub_self, zero_smul, one_smul, zero_add]
      exact hfPL_ne_pmiss p hp (hu₁_fPL.symm.trans hu₁_eq)

  
  have : CompactSpace ↥M_carr := isCompact_iff_compactSpace.mp hComp
  let f_sub : ↥M_carr → ↥Y := fun x => ⟨ι₀ x.1, hImgY ▸ Set.mem_image_of_mem ι₀ x.2⟩
  have hCont_fsub : Continuous f_sub :=
    (ι₀.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  have hBij_fsub : Function.Bijective f_sub := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ heq
      exact Subtype.ext (hInj x₁.2 x₂.2 (congrArg Subtype.val heq))
    · intro y
      have hy_img : y.1 ∈ ι₀ '' M_carr := hImgY.symm ▸ y.2
      rcases hy_img with ⟨x, hx, hιx⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hιx⟩
  let e_M : ↥M_carr ≃ ↥Y := Equiv.ofBijective f_sub hBij_fsub
  have he_M_coe : (⇑e_M : ↥M_carr → ↥Y) = f_sub := rfl
  have hCont_symm : Continuous ⇑e_M.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (he_M_coe ▸ hCont_fsub)

  let y₀_sub : ↥Y := ⟨R_W p₀, hMaps_RW ⟨hp₀, hp₀_ne_pW⟩⟩
  let p₀_M : Fin M_n → ℝ := (e_M.symm y₀_sub).1
  have hp₀_M_mem : p₀_M ∈ M_carr := (e_M.symm y₀_sub).2

  let g_RW : ℝ × ℝ → ↥Y := fun p =>
    ⟨R_W (H₁ (q_clamp p)), hMaps_RW (hH₁_punc (q_clamp p) (hqclamp_mem p))⟩
  have hCont_gRW : Continuous g_RW :=
    (hCont_RW.comp_continuous (hCont_H₁.comp hCont_qclamp)
      (fun p => hH₁_punc (q_clamp p) (hqclamp_mem p))).subtype_mk _
  let H_M : ℝ × ℝ → (Fin M_n → ℝ) := fun p => (e_M.symm (g_RW p)).1
  have hCont_HM : Continuous H_M :=
    continuous_subtype_val.comp (hCont_symm.comp hCont_gRW)

  refine ⟨H_M, p₀_M, hp₀_M_mem, hCont_HM.continuousOn, ?_, ?_, ?_⟩
  · intro s _ t _
    exact (e_M.symm (g_RW (s, t))).2
  · intro s hs
    have hq0 : q_clamp (s, 0) = (s, 0) := hqclamp_id (s, 0) ⟨hs, ⟨by norm_num, by norm_num⟩⟩
    have hq1 : q_clamp (s, 1) = (s, 1) := hqclamp_id (s, 1) ⟨hs, ⟨by norm_num, by norm_num⟩⟩
    have hg_eq : g_RW (s, 0) = g_RW (s, 1) := by
      apply Subtype.ext
      dsimp only [g_RW]
      rw [hq0, hq1, hH₁_per s hs]
    dsimp only [H_M]
    rw [hg_eq]
  · intro t ht
    refine ⟨?_, ?_⟩
    · have hq0 : q_clamp (0, t) = (0, t) := hqclamp_id (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩
      have hγ_mem : γ t ∈ M_carr := hMaps_γ ht
      have hιγ_mem : ι₀ (γ t) ∈ Y := hImgY ▸ Set.mem_image_of_mem ι₀ hγ_mem
      have hg0 : g_RW (0, t) = e_M ⟨γ t, hγ_mem⟩ := by
        apply Subtype.ext
        dsimp only [g_RW]
        rw [hq0, hH₁_bot t ht, hFix_RW (ι₀ (γ t)) hιγ_mem]
        rfl
      dsimp only [H_M]
      rw [hg0, e_M.symm_apply_apply]
    · have hq1 : q_clamp (1, t) = (1, t) := hqclamp_id (1, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩
      have hg1 : g_RW (1, t) = y₀_sub := by
        apply Subtype.ext
        dsimp only [g_RW, y₀_sub]
        rw [hq1, hH₁_top t ht]
      dsimp only [H_M, p₀_M]
      rw [hg1]


theorem punctured_simplex_shell_and_homotopy_crush : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Φ₁₁ (zhTetBaryComb W₁₁.n t₀ (fun _ => 1 / 4)) = 0 →
      ∃ (M₀ : ZHCombMan3)
        (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus₀ : Finset (Fin M₀.n))
        (φ₀ : (Fin W₁₁.n → ℝ) → Torus3)
        (H₀ : ℝ × (Fin W₁₁.n → ℝ) → Torus3),
        IsZHOrientablePLMan3 M₀ ∧
        IsPreconnected M₀.carrier ∧
        Set.InjOn ι₀ M₀.carrier ∧
        ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
        ι₀ '' M₀.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
        M₀.isBdryFace f_minus₀ ∧
        zhSimplexCarrier M₀.n f_minus₀ ⊆ M₀.bdryCarrier ∧
        ι₀ '' zhSimplexCarrier M₀.n f_minus₀ =
          zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
            {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
        (∃ A_m : R3 →ᵃ[ℝ] (Fin M₀.n → ℝ),
          ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
            A_m u ∈ zhSimplexCarrier M₀.n f_minus₀ ∧
            ι₀ (A_m u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
        (∀ γ : ℝ → (Fin M₀.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₀.carrier →
          IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ) →
          IsZHNullhomotopicLoopIn M₀.carrier γ) ∧
        ContinuousOn φ₀ W₁₁.carrier ∧
        ContinuousOn H₀ (Set.Icc (0 : ℝ) 1 ×ˢ W₁₁.carrier) ∧
        (∀ w ∈ W₁₁.carrier, H₀ (0, w) = Φ₁₁ w ∧ H₀ (1, w) = φ₀ w) ∧
        (∀ u ∈ wtClosedHomTet (1 / 2), φ₀ (zhStdTetEmbed W₁₁.n t₀ u) = 0) :=
by
  intro W₁₁ t₀ Φ₁₁ hMan hBdry hPre ht₀ hContΦ hΦ0
  obtain ⟨hTetChart, hPyrChart, hRefiner⟩ := static_tet_and_pyramid_cone_star_charts
  obtain ⟨hNeM₀, hNodupM₀, hCard4M₀, hVertCovM₀, hFaceMultM₀, hOriM₀,
      hBdryEq, hInj, hImgCarr, hImgBdry⟩ :=
    shell_puncture_combinatorics_and_carrier_bij W₁₁ t₀ hMan hBdry ht₀
  have hStarChartsM₀ :=
    shell_puncture_vertex_star_charts W₁₁ t₀ hMan hBdry ht₀
      hBdryEq hTetChart hPyrChart hRefiner
  let M₀ : ZHCombMan3 := pssCombMan W₁₁ t₀
  let ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := pssIncl W₁₁.n t₀
  let f_minus₀ : Finset (Fin M₀.n) := pssInnerFace W₁₁.n
  have hManM₀ : IsZHOrientablePLMan3 M₀ :=
    ⟨hNeM₀, hNodupM₀, hCard4M₀, hVertCovM₀, hFaceMultM₀, hOriM₀, hStarChartsM₀⟩

  
  have hClosedSimp : ∀ (N : ℕ) (s : Finset (Fin N)), IsClosed (zhSimplexCarrier N s) := by
    intro N s
    have hEq : zhSimplexCarrier N s =
        ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
         {w : Fin N → ℝ | ∑ i : Fin N, w i = 1}) ∩
        (⋂ i : Fin N, if i ∈ s then Set.univ else {w : Fin N → ℝ | w i = 0}) := by
      ext w
      simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun i => ?_⟩
        by_cases hi : i ∈ s
        · simp [hi]
        · simp [hi, h3 i hi]
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, fun i hi => ?_⟩
        have h3i := h3 i
        simp only [hi, ↓reduceIte, Set.mem_setOf_eq] at h3i
        exact h3i
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases hi : i ∈ s
    · simp [hi, isClosed_univ]
    · simp [hi, isClosed_eq (continuous_apply i) continuous_const]
  have hCompSimp : ∀ (N : ℕ) (s : Finset (Fin N)), IsCompact (zhSimplexCarrier N s) := by
    intro N s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (hClosedSimp N s) ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hCompCarr : ∀ (K : ZHCombMan3), IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.finite_toSet.isCompact_biUnion fun t _ =>
      hCompSimp K.n (zhTetFinset t)
  have hCompM₀ : IsCompact M₀.carrier := hCompCarr M₀
  have hClosedW : IsClosed W₁₁.carrier := (hCompCarr W₁₁).isClosed

  
  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    refine ⟨?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3]
  have hContCoord3 : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContMkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [hc0, hc1, hc2]

  let v₀ : Fin W₁₁.n := t₀.1
  let v₁ : Fin W₁₁.n := t₀.2.1
  let v₂ : Fin W₁₁.n := t₀.2.2.1
  let v₃ : Fin W₁₁.n := t₀.2.2.2
  have hCard4_t0 : (zhTetFinset t₀).card = 4 := hMan.2.2.1 t₀ ht₀
  have hCard3Le : ∀ a b c : Fin W₁₁.n, ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin W₁₁.n)).card
        ≤ ({b, c} : Finset (Fin W₁₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin W₁₁.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp
  have hv01 : v₀ ≠ v₁ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₁ v₂ v₃]
  have hv02 : v₀ ≠ v₂ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₁ v₂ v₃]
  have hv03 : v₀ ≠ v₃ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₁ v₂ v₃]
  have hv12 : v₁ ≠ v₂ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₀ v₂ v₃]
  have hv13 : v₁ ≠ v₃ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₀ v₂ v₃]
  have hv23 : v₂ ≠ v₃ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₁, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₀ v₁ v₃]

  have hBaryEval : ∀ lam : Fin 4 → ℝ,
      zhTetBaryComb W₁₁.n t₀ lam v₀ = lam 0 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₁ = lam 1 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₂ = lam 2 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₃ = lam 3 ∧
      (∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → zhTetBaryComb W₁₁.n t₀ lam i = 0) ∧
      (∑ i : Fin W₁₁.n, zhTetBaryComb W₁₁.n t₀ lam i = lam 0 + lam 1 + lam 2 + lam 3) := by
    intro lam
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [zhTetBaryComb, v₀, v₁, v₂, v₃, Pi.single_eq_same,
        Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02, Pi.single_eq_of_ne hv03]
    · simp [zhTetBaryComb, v₀, v₁, v₂, v₃, Pi.single_eq_same,
        Pi.single_eq_of_ne hv01.symm, Pi.single_eq_of_ne hv12, Pi.single_eq_of_ne hv13]
    · simp [zhTetBaryComb, v₀, v₁, v₂, v₃, Pi.single_eq_same,
        Pi.single_eq_of_ne hv02.symm, Pi.single_eq_of_ne hv12.symm, Pi.single_eq_of_ne hv23]
    · simp [zhTetBaryComb, v₀, v₁, v₂, v₃, Pi.single_eq_same,
        Pi.single_eq_of_ne hv03.symm, Pi.single_eq_of_ne hv13.symm, Pi.single_eq_of_ne hv23.symm]
    · intro i hi
      have h0 : i ≠ v₀ := fun h => hi (by simp [zhTetFinset, v₀, h])
      have h1 : i ≠ v₁ := fun h => hi (by simp [zhTetFinset, v₁, h])
      have h2 : i ≠ v₂ := fun h => hi (by simp [zhTetFinset, v₂, h])
      have h3 : i ≠ v₃ := fun h => hi (by simp [zhTetFinset, v₃, h])
      simp [zhTetBaryComb, v₀, v₁, v₂, v₃,
        Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
    · simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]

  have hEmbedMemSimp : ∀ u ∈ stdTetSet3,
      zhStdTetEmbed W₁₁.n t₀ u ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    intro u hu
    obtain ⟨hu0, hu1, hu2, husum⟩ := hu
    let lam : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
    obtain ⟨he0, he1, he2, he3, heOut, heSum⟩ := hBaryEval lam
    refine ⟨?_, ?_, heOut⟩
    · intro i
      by_cases hi : i ∈ zhTetFinset t₀
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam v₀; rw [he0]; dsimp [lam]; linarith
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam v₁; rw [he1]; exact hu0
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam v₂; rw [he2]; exact hu1
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam v₃; rw [he3]; exact hu2
      · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam i; rw [heOut i hi]
    · change ∑ i : Fin W₁₁.n, zhTetBaryComb W₁₁.n t₀ lam i = 1
      rw [heSum]; dsimp [lam]; ring

  have hEmbedMemW : ∀ u ∈ stdTetSet3, zhStdTetEmbed W₁₁.n t₀ u ∈ W₁₁.carrier :=
    fun u hu => ⟨t₀, ht₀, hEmbedMemSimp u hu⟩

  have hEmbedAffine : ∀ (a b : ℝ) (x y : R3), a + b = 1 →
      zhStdTetEmbed W₁₁.n t₀ (a • x + b • y) =
        a • zhStdTetEmbed W₁₁.n t₀ x + b • zhStdTetEmbed W₁₁.n t₀ y := by
    intro a b x y hab
    have hb : b = 1 - a := by linarith
    funext i
    simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hb]
    ring

  have hContEmbed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    unfold zhStdTetEmbed zhTetBaryComb
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact (((((continuous_const.sub (hContCoord3 0)).sub (hContCoord3 1)).sub
      (hContCoord3 2)).smul continuous_const).add
      ((hContCoord3 0).smul continuous_const)).add
      ((hContCoord3 1).smul continuous_const) |>.add
      ((hContCoord3 2).smul continuous_const)

  let μ_min : (Fin W₁₁.n → ℝ) → ℝ := fun w =>
    min (min (w v₀) (w v₁)) (min (w v₂) (w v₃))
  let u_of : (Fin W₁₁.n → ℝ) → R3 := fun w =>
    BraidClosure.mkR3 (w v₁) (w v₂) (w v₃)
  have hCont_μmin : Continuous μ_min :=
    (((continuous_apply v₀).min (continuous_apply v₁)).min
     ((continuous_apply v₂).min (continuous_apply v₃)))
  have hCont_uof : Continuous u_of := by
    dsimp [u_of]
    exact hContMkR3
      (continuous_apply v₁ : Continuous fun w : Fin W₁₁.n → ℝ => w v₁)
      (continuous_apply v₂ : Continuous fun w : Fin W₁₁.n → ℝ => w v₂)
      (continuous_apply v₃ : Continuous fun w : Fin W₁₁.n → ℝ => w v₃)

  have hu_of_embed : ∀ u : R3, u_of (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    let lam : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
    obtain ⟨_, he1, he2, he3, _, _⟩ := hBaryEval lam
    ext i
    fin_cases i
    · change (BraidClosure.mkR3 (zhTetBaryComb W₁₁.n t₀ lam v₁)
        (zhTetBaryComb W₁₁.n t₀ lam v₂) (zhTetBaryComb W₁₁.n t₀ lam v₃)) 0 = u 0
      rw [(hMkR3 _ _ _).1, he1]; rfl
    · change (BraidClosure.mkR3 (zhTetBaryComb W₁₁.n t₀ lam v₁)
        (zhTetBaryComb W₁₁.n t₀ lam v₂) (zhTetBaryComb W₁₁.n t₀ lam v₃)) 1 = u 1
      rw [(hMkR3 _ _ _).2.1, he2]; rfl
    · change (BraidClosure.mkR3 (zhTetBaryComb W₁₁.n t₀ lam v₁)
        (zhTetBaryComb W₁₁.n t₀ lam v₂) (zhTetBaryComb W₁₁.n t₀ lam v₃)) 2 = u 2
      rw [(hMkR3 _ _ _).2.2, he3]; rfl

  have hSimpTet0Eq : ∀ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀),
      u_of w ∈ stdTetSet3 ∧ zhStdTetEmbed W₁₁.n t₀ (u_of w) = w := by
    intro w hw
    have hSumSub : ∑ i ∈ zhTetFinset t₀, w i = 1 := by
      rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hnot0 : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin W₁₁.n)) := by
      simp [hv01, hv02, hv03]
    have hnot1 : v₁ ∉ ({v₂, v₃} : Finset (Fin W₁₁.n)) := by
      simp [hv12, hv13]
    have hnot2 : v₂ ∉ ({v₃} : Finset (Fin W₁₁.n)) := by
      simp [hv23]
    have hSum4 : w v₀ + w v₁ + w v₂ + w v₃ = 1 := by
      change ∑ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin W₁₁.n)), w i = 1 at hSumSub
      rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1,
          Finset.sum_insert hnot2, Finset.sum_singleton] at hSumSub
      linarith
    obtain ⟨hm0, hm1, hm2⟩ := hMkR3 (w v₁) (w v₂) (w v₃)
    have hu_std : u_of w ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [u_of]; rw [hm0]; exact hw.1 v₁
      · dsimp [u_of]; rw [hm1]; exact hw.1 v₂
      · dsimp [u_of]; rw [hm2]; exact hw.1 v₃
      · dsimp [u_of]; rw [hm0, hm1, hm2]; linarith [hw.1 v₀]
    refine ⟨hu_std, ?_⟩
    let lam : Fin 4 → ℝ := ![1 - (u_of w) 0 - (u_of w) 1 - (u_of w) 2,
      (u_of w) 0, (u_of w) 1, (u_of w) 2]
    obtain ⟨he0, he1, he2, he3, heOut, _⟩ := hBaryEval lam
    funext i
    by_cases hi : i ∈ zhTetFinset t₀
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · change zhTetBaryComb W₁₁.n t₀ lam v₀ = w v₀
        rw [he0]; dsimp [lam, u_of]; rw [hm0, hm1, hm2]; linarith
      · change zhTetBaryComb W₁₁.n t₀ lam v₁ = w v₁
        rw [he1]; dsimp [lam, u_of]; exact hm0
      · change zhTetBaryComb W₁₁.n t₀ lam v₂ = w v₂
        rw [he2]; dsimp [lam, u_of]; exact hm1
      · change zhTetBaryComb W₁₁.n t₀ lam v₃ = w v₃
        rw [he3]; dsimp [lam, u_of]; exact hm2
    · change zhTetBaryComb W₁₁.n t₀ lam i = w i
      rw [heOut i hi, hw.2.2 i hi]

  have hPosInTet0 : ∀ w ∈ W₁₁.carrier, 0 < μ_min w →
      w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro w ⟨t, ht, hwt⟩ hμ
    have hw0 : 0 < w v₀ := lt_of_lt_of_le hμ (le_trans (min_le_left _ _) (min_le_left _ _))
    have hw1 : 0 < w v₁ := lt_of_lt_of_le hμ (le_trans (min_le_left _ _) (min_le_right _ _))
    have hw2 : 0 < w v₂ := lt_of_lt_of_le hμ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hw3 : 0 < w v₃ := lt_of_lt_of_le hμ (le_trans (min_le_right _ _) (min_le_right _ _))
    have hSub : zhTetFinset t₀ ⊆ zhTetFinset t := by
      intro x hx
      by_contra hnx
      have hzero : w x = 0 := hwt.2.2 x hnx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
    have hEqFin : zhTetFinset t₀ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le hSub (by rw [hMan.2.2.1 t ht, hCard4_t0])
    rwa [hEqFin]

  have hOpenHom14Iff : ∀ u : R3,
      u ∈ wtOpenHomTet (1 / 4) ↔
        (3 / 16 < 1 - u 0 - u 1 - u 2 ∧ 3 / 16 < u 0 ∧ 3 / 16 < u 1 ∧ 3 / 16 < u 2) := by
    intro u
    obtain ⟨hb0, hb1, hb2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
      simp only [wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, hb1, hb2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      let v : R3 := BraidClosure.mkR3 (4 * u 0 - 3 / 4) (4 * u 1 - 3 / 4) (4 * u 2 - 3 / 4)
      obtain ⟨hv0, hv1, hv2⟩ := hMkR3 (4 * u 0 - 3 / 4) (4 * u 1 - 3 / 4) (4 * u 2 - 3 / 4)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · dsimp [v]; rw [hv0]; linarith
      · dsimp [v]; rw [hv1]; linarith
      · dsimp [v]; rw [hv2]; linarith
      · dsimp [v]; rw [hv0, hv1, hv2]; linarith
      · ext i
        fin_cases i
        · change u 0 = ((1 - 1 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • v) 0
          simp only [wtBary3, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, hv0]; ring
        · change u 1 = ((1 - 1 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • v) 1
          simp only [wtBary3, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1, hv1]; ring
        · change u 2 = ((1 - 1 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • v) 2
          simp only [wtBary3, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb2, hv2]; ring

  
  let I_v : Fin 4 → Fin M₀.n := pssVertIn W₁₁.n
  have hIv_inj : Function.Injective I_v := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    dsimp [I_v, pssVertIn] at hv
    exact Fin.ext (by omega)
  have hf_minus_bdry : M₀.isBdryFace f_minus₀ := by
    rw [hBdryEq]
    refine ⟨3, ?_⟩
    ext x
    change x ∈ ({I_v 0, I_v 1, I_v 2} : Finset (Fin M₀.n)) ↔
      x ∈ ({I_v 0, I_v 1, I_v 2, I_v 3} : Finset (Fin M₀.n)).erase (I_v 3)
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun h => absurd (hIv_inj h) (by decide), Or.inl rfl⟩
      · exact ⟨fun h => absurd (hIv_inj h) (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨fun h => absurd (hIv_inj h) (by decide), Or.inr (Or.inr (Or.inl rfl))⟩
    · rintro ⟨hne3, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne3
  have hf_minus_sub : zhSimplexCarrier M₀.n f_minus₀ ⊆ M₀.bdryCarrier :=
    fun w hw => ⟨f_minus₀, hf_minus_bdry, hw⟩

  have hInclSingleIn : ∀ j : Fin 4,
      ι₀ (Pi.single (I_v j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert j) := by
    intro j
    have hSumSingle : ι₀ (Pi.single (I_v j) 1) = pssVertImg W₁₁.n t₀ (I_v j) := by
      let a₀ : Fin (W₁₁.n + 8) := pssVertIn W₁₁.n j
      change (∑ v : Fin (W₁₁.n + 8), (Pi.single a₀ (1 : ℝ) : Fin (W₁₁.n + 8) → ℝ) v •
        pssVertImg W₁₁.n t₀ v) = pssVertImg W₁₁.n t₀ a₀
      simp [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
    rw [hSumSingle]
    unfold pssVertImg
    have hn1 : ¬ (I_v j).val < W₁₁.n := by dsimp [I_v, pssVertIn]; omega
    have hn2 : ¬ (I_v j).val - W₁₁.n < 4 := by dsimp [I_v, pssVertIn]; omega
    simp only [hn1, hn2, ↓reduceDIte]
    congr 2
    ext
    dsimp [I_v, pssVertIn]
    omega

  let L_m : R3 →ₗ[ℝ] (Fin M₀.n → ℝ) :=
    { toFun := fun u =>
        (-4 * u 0 - 4 * u 1) • Pi.single (I_v 0) (1 : ℝ) +
        (4 * u 0) • Pi.single (I_v 1) (1 : ℝ) +
        (4 * u 1) • Pi.single (I_v 2) (1 : ℝ)
      map_add' := fun x y => by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, smul_eq_mul]
        ring
      map_smul' := fun r x => by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let c_m : Fin M₀.n → ℝ :=
    (5 / 2 : ℝ) • Pi.single (I_v 0) (1 : ℝ) +
    (-(3 / 4 : ℝ)) • Pi.single (I_v 1) (1 : ℝ) +
    (-(3 / 4 : ℝ)) • Pi.single (I_v 2) (1 : ℝ)
  let A_m : R3 →ᵃ[ℝ] (Fin M₀.n → ℝ) :=
    L_m.toAffineMap + AffineMap.const ℝ R3 c_m

  have hSingleMemF : ∀ j : Fin 4, j ≠ 3 →
      Pi.single (I_v j) (1 : ℝ) ∈ zhSimplexCarrier M₀.n f_minus₀ := by
    intro j hj3
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = I_v j <;> simp [h]
    · exact Fintype.sum_pi_single' (I_v j) (1 : ℝ)
    · intro i hi
      have hne : i ≠ I_v j := by
        intro hEq; apply hi; rw [hEq]
        change I_v j ∈ ({I_v 0, I_v 1, I_v 2} : Finset (Fin M₀.n))
        fin_cases j
        · simp
        · simp
        · simp
        · exact absurd rfl hj3
      exact Pi.single_eq_of_ne hne 1

  have hAmVert : ∀ j : Fin 4, j ≠ 3 →
      A_m (wtInnerTetVert j) = Pi.single (I_v j) (1 : ℝ) := by
    intro j hj3
    obtain ⟨hb0, hb1, _⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
    let e_j : Fin M₀.n → ℝ := Pi.single (I_v j) (1 : ℝ)
    funext i
    change L_m (wtInnerTetVert j) i + c_m i = e_j i
    fin_cases j
    · obtain ⟨hz0, hz1, _⟩ := hMkR3 0 0 0
      have h0 : wtInnerTetVert 0 0 = 3 / 16 := by
        simp only [wtInnerTetVert, wtBary3, Matrix.cons_val_zero, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, hb0, hz0]; norm_num
      have h1 : wtInnerTetVert 0 1 = 3 / 16 := by
        simp only [wtInnerTetVert, wtBary3, Matrix.cons_val_zero, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, hb1, hz1]; norm_num
      dsimp [L_m, c_m, e_j]; rw [h0, h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · obtain ⟨hz0, hz1, _⟩ := hMkR3 1 0 0
      have h0 : wtInnerTetVert 1 0 = 7 / 16 := by
        simp only [wtInnerTetVert, wtBary3, Matrix.cons_val_one, Matrix.cons_val_zero,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, hz0]; norm_num
      have h1 : wtInnerTetVert 1 1 = 3 / 16 := by
        simp only [wtInnerTetVert, wtBary3, Matrix.cons_val_one, Matrix.cons_val_zero,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1, hz1]; norm_num
      dsimp [L_m, c_m, e_j]; rw [h0, h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · obtain ⟨hz0, hz1, _⟩ := hMkR3 0 1 0
      have h0 : wtInnerTetVert 2 0 = 3 / 16 := by
        simp only [wtInnerTetVert, wtBary3, Matrix.cons_val, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, hb0, hz0]; norm_num
      have h1 : wtInnerTetVert 2 1 = 7 / 16 := by
        simp only [wtInnerTetVert, wtBary3, Matrix.cons_val, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, hb1, hz1]; norm_num
      dsimp [L_m, c_m, e_j]; rw [h0, h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · exact absurd rfl hj3

  have hAmOnHull : ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
      A_m u ∈ zhSimplexCarrier M₀.n f_minus₀ ∧
      ι₀ (A_m u) = zhStdTetEmbed W₁₁.n t₀ u := by
    let S_ok : Set R3 := {u : R3 |
      A_m u ∈ zhSimplexCarrier M₀.n f_minus₀ ∧ ι₀ (A_m u) = zhStdTetEmbed W₁₁.n t₀ u}
    suffices hSub : convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ⊆ S_ok by
      intro u hu; exact hSub hu
    refine convexHull_min ?_ ?_
    · intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · refine ⟨?_, ?_⟩
        · rw [hAmVert 0 (by decide)]; exact hSingleMemF 0 (by decide)
        · rw [hAmVert 0 (by decide), hInclSingleIn 0]
      · refine ⟨?_, ?_⟩
        · rw [hAmVert 1 (by decide)]; exact hSingleMemF 1 (by decide)
        · rw [hAmVert 1 (by decide), hInclSingleIn 1]
      · refine ⟨?_, ?_⟩
        · rw [hAmVert 2 (by decide)]; exact hSingleMemF 2 (by decide)
        · rw [hAmVert 2 (by decide), hInclSingleIn 2]
    · intro x hx y hy a b ha hb hab
      have hAmComb : A_m (a • x + b • y) = a • A_m x + b • A_m y := by
        have hb' : b = 1 - a := by linarith
        funext i
        change L_m (a • x + b • y) i + c_m i = a * (L_m x i + c_m i) + b * (L_m y i + c_m i)
        rw [map_add, map_smul, map_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hb']
        ring
      refine ⟨?_, ?_⟩
      · rw [hAmComb]
        refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hx.1.1 i)) (mul_nonneg hb (hy.1.1 i))
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hx.1.2.1, hy.1.2.1]
          linarith
        · intro i hi
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.1.2.2 i hi, hy.1.2.2 i hi]
          ring
      · rw [hAmComb, map_add, map_smul, map_smul, hx.2, hy.2, ← hEmbedAffine a b x y hab]

  have hf_minus_img : ι₀ '' zhSimplexCarrier M₀.n f_minus₀ =
      zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
        {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} := by
    let H_tri : Set R3 := convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2}
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hnot012 : I_v 0 ∉ ({I_v 1, I_v 2} : Finset (Fin M₀.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
        exact ⟨fun h => absurd (hIv_inj h) (by decide), fun h => absurd (hIv_inj h) (by decide)⟩
      have hnot12 : I_v 1 ∉ ({I_v 2} : Finset (Fin M₀.n)) := by
        simp only [Finset.mem_singleton]; exact fun h => absurd (hIv_inj h) (by decide)
      have hSum3 : w (I_v 0) + w (I_v 1) + w (I_v 2) = 1 := by
        have hSubSum : ∑ i ∈ f_minus₀, w i = 1 := by
          rw [← hw.2.1]
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
        change ∑ i ∈ ({I_v 0, I_v 1, I_v 2} : Finset (Fin M₀.n)), w i = 1 at hSubSum
        rw [Finset.sum_insert hnot012, Finset.sum_insert hnot12, Finset.sum_singleton] at hSubSum
        linarith
      have hwDecomp : w = w (I_v 0) • Pi.single (I_v 0) 1 +
          w (I_v 1) • Pi.single (I_v 1) 1 + w (I_v 2) • Pi.single (I_v 2) 1 := by
        funext i
        by_cases hi : i ∈ f_minus₀
        · change i ∈ ({I_v 0, I_v 1, I_v 2} : Finset (Fin M₀.n)) at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · simp [Pi.single_eq_same,
              Pi.single_eq_of_ne (fun h => absurd (hIv_inj h) (by decide) : I_v 0 ≠ I_v 1),
              Pi.single_eq_of_ne (fun h => absurd (hIv_inj h) (by decide) : I_v 0 ≠ I_v 2)]
          · simp [Pi.single_eq_same,
              Pi.single_eq_of_ne (fun h => absurd (hIv_inj h) (by decide) : I_v 1 ≠ I_v 0),
              Pi.single_eq_of_ne (fun h => absurd (hIv_inj h) (by decide) : I_v 1 ≠ I_v 2)]
          · simp [Pi.single_eq_same,
              Pi.single_eq_of_ne (fun h => absurd (hIv_inj h) (by decide) : I_v 2 ≠ I_v 0),
              Pi.single_eq_of_ne (fun h => absurd (hIv_inj h) (by decide) : I_v 2 ≠ I_v 1)]
        · have h0 : i ≠ I_v 0 := fun h => hi (by
            change i ∈ ({I_v 0, I_v 1, I_v 2} : Finset (Fin M₀.n)); rw [h]; simp)
          have h1 : i ≠ I_v 1 := fun h => hi (by
            change i ∈ ({I_v 0, I_v 1, I_v 2} : Finset (Fin M₀.n)); rw [h]; simp)
          have h2 : i ≠ I_v 2 := fun h => hi (by
            change i ∈ ({I_v 0, I_v 1, I_v 2} : Finset (Fin M₀.n)); rw [h]; simp)
          simp [hw.2.2 i hi, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      let u : R3 := w (I_v 0) • wtInnerTetVert 0 +
        w (I_v 1) • wtInnerTetVert 1 + w (I_v 2) • wtInnerTetVert 2
      have hp0 : wtInnerTetVert 0 ∈ H_tri := subset_convexHull ℝ _ (by simp)
      have hp1 : wtInnerTetVert 1 ∈ H_tri := subset_convexHull ℝ _ (by simp)
      have hp2 : wtInnerTetVert 2 ∈ H_tri := subset_convexHull ℝ _ (by simp)
      have hConvH : Convex ℝ H_tri := convex_convexHull ℝ _
      have hw0 := hw.1 (I_v 0)
      have hw1 := hw.1 (I_v 1)
      have hw2 := hw.1 (I_v 2)
      have hu_mem : u ∈ H_tri := by
        by_cases hs : w (I_v 0) + w (I_v 1) = 0
        · have hz0 : w (I_v 0) = 0 := by linarith
          have hz1 : w (I_v 1) = 0 := by linarith
          have hz2 : w (I_v 2) = 1 := by linarith
          dsimp [u]; rw [hz0, hz1, hz2]; simp [hp2]
        · have hs_pos : 0 < w (I_v 0) + w (I_v 1) := lt_of_le_of_ne (by linarith) (Ne.symm hs)
          let s := w (I_v 0) + w (I_v 1)
          have h01 : (w (I_v 0) / s) • wtInnerTetVert 0 + (w (I_v 1) / s) • wtInnerTetVert 1 ∈ H_tri :=
            hConvH hp0 hp1 (div_nonneg hw0 (le_of_lt hs_pos)) (div_nonneg hw1 (le_of_lt hs_pos))
              (by rw [← add_div, div_self hs])
          have h012 : s • ((w (I_v 0) / s) • wtInnerTetVert 0 +
              (w (I_v 1) / s) • wtInnerTetVert 1) + w (I_v 2) • wtInnerTetVert 2 ∈ H_tri :=
            hConvH h01 hp2 (le_of_lt hs_pos) hw2 hSum3
          have hEqU : s • ((w (I_v 0) / s) • wtInnerTetVert 0 +
              (w (I_v 1) / s) • wtInnerTetVert 1) + w (I_v 2) • wtInnerTetVert 2 = u := by
            dsimp [u]
            rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
          rwa [← hEqU]
      refine ⟨u, hu_mem, ?_⟩
      have hEmbed3 : zhStdTetEmbed W₁₁.n t₀ u =
          w (I_v 0) • zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 0) +
          w (I_v 1) • zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 1) +
          w (I_v 2) • zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 2) := by
        by_cases hs : w (I_v 0) + w (I_v 1) = 0
        · have hz0 : w (I_v 0) = 0 := by linarith
          have hz1 : w (I_v 1) = 0 := by linarith
          have hz2 : w (I_v 2) = 1 := by linarith
          dsimp [u]; rw [hz0, hz1, hz2]; simp
        · let s := w (I_v 0) + w (I_v 1)
          have hEqU : u = s • ((w (I_v 0) / s) • wtInnerTetVert 0 +
              (w (I_v 1) / s) • wtInnerTetVert 1) + w (I_v 2) • wtInnerTetVert 2 := by
            dsimp [u]
            rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
          rw [hEqU, hEmbedAffine s (w (I_v 2)) _ _ hSum3,
              hEmbedAffine (w (I_v 0) / s) (w (I_v 1) / s) _ _
                (by rw [← add_div, div_self hs]),
              smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
      calc zhStdTetEmbed W₁₁.n t₀ u
          = w (I_v 0) • zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 0) +
              w (I_v 1) • zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 1) +
              w (I_v 2) • zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 2) := hEmbed3
        _ = ι₀ (w (I_v 0) • Pi.single (I_v 0) 1 +
              w (I_v 1) • Pi.single (I_v 1) 1 + w (I_v 2) • Pi.single (I_v 2) 1) := by
            rw [map_add, map_add, map_smul, map_smul, map_smul,
                hInclSingleIn 0, hInclSingleIn 1, hInclSingleIn 2]
        _ = ι₀ w := (congrArg ι₀ hwDecomp).symm
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hAm_mem, hAm_eq⟩ := hAmOnHull u hu
      exact ⟨A_m u, hAm_mem, hAm_eq⟩

  
  let Y_punc : Set (Fin W₁₁.n → ℝ) :=
    W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4))
  have hPreY : IsPreconnected Y_punc := by
    let F₀ : Set R3 := {u ∈ stdTetSet3 | 1 - u 0 - u 1 - u 2 ≤ 3 / 16}
    let F₁ : Set R3 := {u ∈ stdTetSet3 | u 0 ≤ 3 / 16}
    let F₂ : Set R3 := {u ∈ stdTetSet3 | u 1 ≤ 3 / 16}
    let F₃ : Set R3 := {u ∈ stdTetSet3 | u 2 ≤ 3 / 16}
    have hConvF0 : Convex ℝ F₀ := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨⟨hx0, hx1, hx2, hxs⟩, hxf⟩
      rcases hy with ⟨⟨hy0, hy1, hy2, hys⟩, hyf⟩
      have hb' : b = 1 - a := by linarith
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · nlinarith
      · nlinarith
      · nlinarith
      · rw [hb']; nlinarith
      · rw [hb']; nlinarith
    have hConvF1 : Convex ℝ F₁ := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨⟨hx0, hx1, hx2, hxs⟩, hxf⟩
      rcases hy with ⟨⟨hy0, hy1, hy2, hys⟩, hyf⟩
      have hb' : b = 1 - a := by linarith
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · nlinarith
      · nlinarith
      · nlinarith
      · rw [hb']; nlinarith
      · rw [hb']; nlinarith
    have hConvF2 : Convex ℝ F₂ := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨⟨hx0, hx1, hx2, hxs⟩, hxf⟩
      rcases hy with ⟨⟨hy0, hy1, hy2, hys⟩, hyf⟩
      have hb' : b = 1 - a := by linarith
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · nlinarith
      · nlinarith
      · nlinarith
      · rw [hb']; nlinarith
      · rw [hb']; nlinarith
    have hConvF3 : Convex ℝ F₃ := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨⟨hx0, hx1, hx2, hxs⟩, hxf⟩
      rcases hy with ⟨⟨hy0, hy1, hy2, hys⟩, hyf⟩
      have hb' : b = 1 - a := by linarith
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · nlinarith
      · nlinarith
      · nlinarith
      · rw [hb']; nlinarith
      · rw [hb']; nlinarith
    have hP01 : IsPreconnected (F₀ ∪ F₁) := by
      refine hConvF0.isPreconnected.union (BraidClosure.mkR3 0 1 0) ?_ ?_ hConvF1.isPreconnected
      · obtain ⟨c0, c1, c2⟩ := hMkR3 0 1 0
        exact ⟨⟨by rw [c0], by rw [c1]; norm_num, by rw [c2], by rw [c0, c1, c2]; norm_num⟩,
               by rw [c0, c1, c2]; norm_num⟩
      · obtain ⟨c0, c1, c2⟩ := hMkR3 0 1 0
        exact ⟨⟨by rw [c0], by rw [c1]; norm_num, by rw [c2], by rw [c0, c1, c2]; norm_num⟩,
               by rw [c0]; norm_num⟩
    have hP012 : IsPreconnected ((F₀ ∪ F₁) ∪ F₂) := by
      refine hP01.union (BraidClosure.mkR3 0 0 1) ?_ ?_ hConvF2.isPreconnected
      · right
        obtain ⟨c0, c1, c2⟩ := hMkR3 0 0 1
        exact ⟨⟨by rw [c0], by rw [c1], by rw [c2]; norm_num, by rw [c0, c1, c2]; norm_num⟩,
               by rw [c0]; norm_num⟩
      · obtain ⟨c0, c1, c2⟩ := hMkR3 0 0 1
        exact ⟨⟨by rw [c0], by rw [c1], by rw [c2]; norm_num, by rw [c0, c1, c2]; norm_num⟩,
               by rw [c1]; norm_num⟩
    have hP0123 : IsPreconnected (((F₀ ∪ F₁) ∪ F₂) ∪ F₃) := by
      refine hP012.union (BraidClosure.mkR3 0 0 0) ?_ ?_ hConvF3.isPreconnected
      · left; right
        obtain ⟨c0, c1, c2⟩ := hMkR3 0 0 0
        exact ⟨⟨by rw [c0], by rw [c1], by rw [c2], by rw [c0, c1, c2]; norm_num⟩,
               by rw [c0]; norm_num⟩
      · obtain ⟨c0, c1, c2⟩ := hMkR3 0 0 0
        exact ⟨⟨by rw [c0], by rw [c1], by rw [c2], by rw [c0, c1, c2]; norm_num⟩,
               by rw [c2]; norm_num⟩
    have hS0Eq : stdTetSet3 \ wtOpenHomTet (1 / 4) = (((F₀ ∪ F₁) ∪ F₂) ∪ F₃) := by
      ext u
      simp only [Set.mem_diff, hOpenHom14Iff, F₀, F₁, F₂, F₃, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hu, hnot⟩
        by_contra hall
        push_neg at hall
        exact hnot ⟨hall.1.1.1 hu, hall.1.1.2 hu, hall.1.2 hu, hall.2 hu⟩
      · intro h
        rcases h with (((⟨hu, h0⟩ | ⟨hu, h1⟩) | ⟨hu, h2⟩) | ⟨hu, h3⟩)
        · exact ⟨hu, fun hh => by linarith [hh.1]⟩
        · exact ⟨hu, fun hh => by linarith [hh.2.1]⟩
        · exact ⟨hu, fun hh => by linarith [hh.2.2.1]⟩
        · exact ⟨hu, fun hh => by linarith [hh.2.2.2]⟩
    let S_shell : Set (Fin W₁₁.n → ℝ) :=
      zhStdTetEmbed W₁₁.n t₀ '' (stdTetSet3 \ wtOpenHomTet (1 / 4))
    have hPreShell : IsPreconnected S_shell := by
      dsimp [S_shell]
      rw [hS0Eq]
      exact hP0123.image _ hContEmbed.continuousOn
    have hShellSubY : S_shell ⊆ Y_punc := by
      rintro w ⟨u, ⟨hu_std, hu_not⟩, rfl⟩
      refine ⟨hEmbedMemW u hu_std, ?_⟩
      rintro ⟨u', hu', hEq⟩
      have huu' : u = u' := by
        calc u = u_of (zhStdTetEmbed W₁₁.n t₀ u) := (hu_of_embed u).symm
          _ = u_of (zhStdTetEmbed W₁₁.n t₀ u') := by rw [hEq]
          _ = u' := hu_of_embed u'
      rw [← huu'] at hu'
      exact hu_not hu'
    have hHalfStep : ∀ (A B : Set (Fin W₁₁.n → ℝ)),
        IsOpen A → IsOpen B → Y_punc ⊆ A ∪ B → Y_punc ∩ (A ∩ B) = ∅ →
        S_shell ⊆ A → Y_punc ⊆ A := by
      intro A B hOA hOB hCovAB hDisjAB hShellA
      let A' : Set (Fin W₁₁.n → ℝ) := A ∪ {w | 0 < μ_min w}
      let B' : Set (Fin W₁₁.n → ℝ) := B \ zhSimplexCarrier W₁₁.n (zhTetFinset t₀)
      have hOA' : IsOpen A' := hOA.union (isOpen_lt continuous_const hCont_μmin)
      have hOB' : IsOpen B' := hOB.sdiff (hClosedSimp W₁₁.n (zhTetFinset t₀))
      have hSimpInA' : zhSimplexCarrier W₁₁.n (zhTetFinset t₀) ⊆ A' := by
        intro w hw
        by_cases hμ : 0 < μ_min w
        · exact Or.inr hμ
        · left
          apply hShellA
          obtain ⟨hu_std, hw_eq⟩ := hSimpTet0Eq w hw
          refine ⟨u_of w, ⟨hu_std, ?_⟩, hw_eq⟩
          intro hu_open
          obtain ⟨_, h1, _, _⟩ := (hOpenHom14Iff (u_of w)).mp hu_open
          obtain ⟨hm0, hm1, hm2⟩ := hMkR3 (w v₁) (w v₂) (w v₃)
          have h1' : 3 / 16 < w v₁ := by dsimp [u_of] at h1; rwa [hm0] at h1
          obtain ⟨h0, _, h2, h3⟩ := (hOpenHom14Iff (u_of w)).mp hu_open
          have h2' : 3 / 16 < w v₂ := by dsimp [u_of] at h2; rwa [hm1] at h2
          have h3' : 3 / 16 < w v₃ := by dsimp [u_of] at h3; rwa [hm2] at h3
          have h0' : 3 / 16 < w v₀ := by
            have hw_v0 : zhStdTetEmbed W₁₁.n t₀ (u_of w) v₀ =
                1 - (u_of w) 0 - (u_of w) 1 - (u_of w) 2 :=
              (hBaryEval ![1 - (u_of w) 0 - (u_of w) 1 - (u_of w) 2,
                (u_of w) 0, (u_of w) 1, (u_of w) 2]).1
            rw [hw_eq] at hw_v0
            linarith
          have hpos : 0 < μ_min w :=
            lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
          exact hμ hpos
      have hW_cov : W₁₁.carrier ⊆ A' ∪ B' := by
        intro w hw
        by_cases hws : w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀)
        · exact Or.inl (hSimpInA' hws)
        · have hwY : w ∈ Y_punc := by
            refine ⟨hw, ?_⟩
            rintro ⟨u, hu, rfl⟩
            obtain ⟨h0, h1, h2, h3⟩ := (hOpenHom14Iff u).mp hu
            have hu_std : u ∈ stdTetSet3 := ⟨by linarith, by linarith, by linarith, by linarith⟩
            exact hws (hEmbedMemSimp u hu_std)
          rcases hCovAB hwY with hwA | hwB
          · exact Or.inl (Or.inl hwA)
          · exact Or.inr ⟨hwB, hws⟩
      have hW_disj : W₁₁.carrier ∩ (A' ∩ B') = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hw, hwA', ⟨hwB, hws⟩⟩
        have hnμ : ¬ (0 < μ_min w) := fun hpos => hws (hPosInTet0 w hw hpos)
        have hwA : w ∈ A := by
          rcases hwA' with ha | hpos
          · exact ha
          · exact absurd hpos hnμ
        have hwY : w ∈ Y_punc := by
          refine ⟨hw, ?_⟩
          rintro ⟨u, hu, rfl⟩
          obtain ⟨h0, h1, h2, h3⟩ := (hOpenHom14Iff u).mp hu
          exact hws (hEmbedMemSimp u ⟨by linarith, by linarith, by linarith, by linarith⟩)
        have hmem : w ∈ Y_punc ∩ (A ∩ B) := ⟨hwY, hwA, hwB⟩
        rw [hDisjAB] at hmem
        exact hmem
      have hW_or := (isPreconnected_iff_subset_of_disjoint.mp hPre) A' B' hOA' hOB' hW_cov hW_disj
      have hbary_std : wtBary3 ∈ stdTetSet3 := by
        obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
        exact ⟨by dsimp [wtBary3]; rw [b0]; norm_num,
               by dsimp [wtBary3]; rw [b1]; norm_num,
               by dsimp [wtBary3]; rw [b2]; norm_num,
               by dsimp [wtBary3]; rw [b0, b1, b2]; norm_num⟩
      have hNotB' : ¬ (W₁₁.carrier ⊆ B') := by
        intro hSubB'
        have hmem := hSubB' (hEmbedMemW wtBary3 hbary_std)
        exact hmem.2 (hEmbedMemSimp wtBary3 hbary_std)
      have hW_in_A' : W₁₁.carrier ⊆ A' := hW_or.resolve_right hNotB'
      intro y hy
      by_cases hys : y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀)
      · obtain ⟨hu_std, hy_eq⟩ := hSimpTet0Eq y hys
        apply hShellA
        refine ⟨u_of y, ⟨hu_std, ?_⟩, hy_eq⟩
        intro hu_open
        exact hy.2 ⟨u_of y, hu_open, hy_eq⟩
      · have hnμ : ¬ (0 < μ_min y) := fun hpos => hys (hPosInTet0 y hy.1 hpos)
        rcases hW_in_A' hy.1 with hyA | hpos
        · exact hyA
        · exact absurd hpos hnμ
    rw [isPreconnected_iff_subset_of_disjoint]
    intro U V hOU hOV hCovUV hDisjUV
    have hShellDisj : S_shell ∩ (U ∩ V) = ∅ :=
      Set.eq_empty_of_subset_empty
        ((Set.inter_subset_inter_left (U ∩ V) hShellSubY).trans (le_of_eq hDisjUV))
    have hShellOr :=
      (isPreconnected_iff_subset_of_disjoint.mp hPreShell) U V hOU hOV
        (hShellSubY.trans hCovUV) hShellDisj
    rcases hShellOr with hSU | hSV
    · exact Or.inl (hHalfStep U V hOU hOV hCovUV hDisjUV hSU)
    · right
      have hCovVU : Y_punc ⊆ V ∪ U := by rwa [Set.union_comm]
      have hDisjVU : Y_punc ∩ (V ∩ U) = ∅ := by rwa [Set.inter_comm V U]
      exact hHalfStep V U hOV hOU hCovVU hDisjVU hSV

  have hPreM₀ : IsPreconnected M₀.carrier := by
    haveI : CompactSpace ↥M₀.carrier := isCompact_iff_compactSpace.mp hCompM₀
    haveI : PreconnectedSpace ↥Y_punc := isPreconnected_iff_preconnectedSpace.mp hPreY
    have hImgY : ι₀ '' M₀.carrier = Y_punc := hImgCarr
    let e_M : ↥M₀.carrier ≃ ↥Y_punc :=
      Equiv.ofBijective
        (fun x => ⟨ι₀ x.1, by rw [← hImgY]; exact ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (hInj x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨y, hy⟩ => by
           rw [← hImgY] at hy
           rcases hy with ⟨x, hx, rfl⟩
           exact ⟨⟨x, hx⟩, rfl⟩⟩
    have hCont_eM : Continuous ⇑e_M :=
      (ι₀.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    have hCont_symm : Continuous ⇑e_M.symm :=
      hCont_eM.continuous_symm_of_equiv_compact_to_t2
    have hEqImg : (fun y : ↥Y_punc => (e_M.symm y).1) '' Set.univ = M₀.carrier := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩; exact (e_M.symm y).2
      · intro hx
        exact ⟨e_M ⟨x, hx⟩, Set.mem_univ _, congrArg Subtype.val (e_M.symm_apply_apply ⟨x, hx⟩)⟩
    rw [← hEqImg]
    exact isPreconnected_univ.image _ (continuous_subtype_val.comp hCont_symm).continuousOn

  have hLoopPush :=
    punctured_carrier_loop_pushoff W₁₁ t₀ M₀.n M₀.carrier ι₀ hMan ht₀ hCompM₀ hInj hImgCarr

  
  classical
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_proj : Continuous torus3Proj :=
    (hCont_q1.comp (hContCoord3 0)).prodMk
      ((hCont_q1.comp (hContCoord3 1)).prodMk (hCont_q1.comp (hContCoord3 2)))
  have hProj_zero : torus3Proj 0 = 0 := by
    change (q1 ((0 : R3) 0), q1 ((0 : R3) 1), q1 ((0 : R3) 2)) = 0
    simp [q1]

  have hbary_std : wtBary3 ∈ stdTetSet3 := by
    obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
    exact ⟨by dsimp [wtBary3]; rw [b0]; norm_num,
           by dsimp [wtBary3]; rw [b1]; norm_num,
           by dsimp [wtBary3]; rw [b2]; norm_num,
           by dsimp [wtBary3]; rw [b0, b1, b2]; norm_num⟩
  have hEmbedBaryEq : zhStdTetEmbed W₁₁.n t₀ wtBary3 =
      zhTetBaryComb W₁₁.n t₀ (fun _ => 1 / 4) := by
    unfold zhStdTetEmbed
    congr 1
    obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
    funext j
    fin_cases j
    · dsimp [wtBary3]; rw [b0, b1, b2]; norm_num
    · dsimp [wtBary3]; rw [b0]
    · dsimp [wtBary3]; rw [b1]
    · dsimp [wtBary3]; rw [b2]

  let seg : ↥unitInterval × ↥stdTetSet3 → R3 := fun p =>
    (1 - (p.1 : ℝ)) • wtBary3 + (p.1 : ℝ) • p.2.1
  have hCont_seg : Continuous seg :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  have hSeg_mem : ∀ p : ↥unitInterval × ↥stdTetSet3, seg p ∈ stdTetSet3 := by
    intro p
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
    obtain ⟨hu0, hu1, hu2, hus⟩ := p.2.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [seg, wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, b1, b2]
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

  let G_torus_fn : ↥unitInterval × ↥stdTetSet3 → Torus3 :=
    fun p => Φ₁₁ (zhStdTetEmbed W₁₁.n t₀ (seg p))
  have hCont_Gtorus : Continuous G_torus_fn :=
    hContΦ.comp_continuous (hContEmbed.comp hCont_seg) (fun p => hEmbedMemW (seg p) (hSeg_mem p))
  have hGtorus_0 : ∀ u : ↥stdTetSet3, G_torus_fn (0, u) = 0 := by
    intro u
    have hseg0 : seg (0, u) = wtBary3 := by
      dsimp [seg]; simp
    dsimp [G_torus_fn]
    rw [hseg0, hEmbedBaryEq, hΦ0]

  let f_zero : C(↥stdTetSet3, ℝ) := ContinuousMap.const ↥stdTetSet3 (0 : ℝ)
  let H_c0 : C(↥unitInterval × ↥stdTetSet3, AddCircle (1 : ℝ)) :=
    ⟨fun p => (G_torus_fn p).1, continuous_fst.comp hCont_Gtorus⟩
  let H_c1 : C(↥unitInterval × ↥stdTetSet3, AddCircle (1 : ℝ)) :=
    ⟨fun p => (G_torus_fn p).2.1, continuous_fst.comp (continuous_snd.comp hCont_Gtorus)⟩
  let H_c2 : C(↥unitInterval × ↥stdTetSet3, AddCircle (1 : ℝ)) :=
    ⟨fun p => (G_torus_fn p).2.2, continuous_snd.comp (continuous_snd.comp hCont_Gtorus)⟩
  have hHc0_0 : ∀ u : ↥stdTetSet3, H_c0 (0, u) = q1 (f_zero u) := by
    intro u; change (G_torus_fn (0, u)).1 = QuotientAddGroup.mk (0 : ℝ)
    rw [hGtorus_0 u, QuotientAddGroup.mk_zero]; rfl
  have hHc1_0 : ∀ u : ↥stdTetSet3, H_c1 (0, u) = q1 (f_zero u) := by
    intro u; change (G_torus_fn (0, u)).2.1 = QuotientAddGroup.mk (0 : ℝ)
    rw [hGtorus_0 u, QuotientAddGroup.mk_zero]; rfl
  have hHc2_0 : ∀ u : ↥stdTetSet3, H_c2 (0, u) = q1 (f_zero u) := by
    intro u; change (G_torus_fn (0, u)).2.2 = QuotientAddGroup.mk (0 : ℝ)
    rw [hGtorus_0 u, QuotientAddGroup.mk_zero]; rfl

  let L_c0 := hc1.liftHomotopy H_c0 f_zero hHc0_0
  let L_c1 := hc1.liftHomotopy H_c1 f_zero hHc1_0
  let L_c2 := hc1.liftHomotopy H_c2 f_zero hHc2_0
  let F_lift : ↥stdTetSet3 → R3 := fun u =>
    BraidClosure.mkR3 (L_c0 (1, u)) (L_c1 (1, u)) (L_c2 (1, u))
  have hCont_Flift : Continuous F_lift :=
    hContMkR3
      (L_c0.continuous.comp (continuous_const.prodMk continuous_id))
      (L_c1.continuous.comp (continuous_const.prodMk continuous_id))
      (L_c2.continuous.comp (continuous_const.prodMk continuous_id))
  have hFlift_proj : ∀ u : ↥stdTetSet3,
      torus3Proj (F_lift u) = Φ₁₁ (zhStdTetEmbed W₁₁.n t₀ u.1) := by
    intro u
    obtain ⟨m0, m1, m2⟩ := hMkR3 (L_c0 (1, u)) (L_c1 (1, u)) (L_c2 (1, u))
    have hl0 : q1 (L_c0 (1, u)) = H_c0 (1, u) :=
      congrFun (hc1.liftHomotopy_lifts H_c0 f_zero hHc0_0) (1, u)
    have hl1 : q1 (L_c1 (1, u)) = H_c1 (1, u) :=
      congrFun (hc1.liftHomotopy_lifts H_c1 f_zero hHc1_0) (1, u)
    have hl2 : q1 (L_c2 (1, u)) = H_c2 (1, u) :=
      congrFun (hc1.liftHomotopy_lifts H_c2 f_zero hHc2_0) (1, u)
    have hseg1 : seg (1, u) = u.1 := by dsimp [seg]; simp
    change (q1 ((F_lift u) 0), q1 ((F_lift u) 1), q1 ((F_lift u) 2)) =
      Φ₁₁ (zhStdTetEmbed W₁₁.n t₀ u.1)
    dsimp only [F_lift]
    rw [m0, m1, m2, hl0, hl1, hl2]
    change ((G_torus_fn (1, u)).1, (G_torus_fn (1, u)).2.1, (G_torus_fn (1, u)).2.2) =
      Φ₁₁ (zhStdTetEmbed W₁₁.n t₀ u.1)
    have hEta : ((G_torus_fn (1, u)).1, (G_torus_fn (1, u)).2.1, (G_torus_fn (1, u)).2.2) =
        G_torus_fn (1, u) := rfl
    rw [hEta]
    dsimp [G_torus_fn]
    rw [hseg1]

  let χ_crush : (Fin W₁₁.n → ℝ) → ℝ := fun w =>
    min 1 (max 0 (16 * μ_min w - 1))
  have hCont_χ : Continuous χ_crush :=
    continuous_const.min (continuous_const.max ((continuous_const.mul hCont_μmin).sub continuous_const))
  let ξ : (Fin W₁₁.n → ℝ) → R3 := fun w =>
    if h : u_of w ∈ stdTetSet3 then χ_crush w • F_lift ⟨u_of w, h⟩ else 0

  let A_lo : Set (Fin W₁₁.n → ℝ) := {w ∈ W₁₁.carrier | μ_min w ≤ 1 / 16}
  let A_hi : Set (Fin W₁₁.n → ℝ) := {w ∈ W₁₁.carrier | 1 / 16 ≤ μ_min w}
  have hClosed_Alo : IsClosed A_lo :=
    hClosedW.inter (isClosed_le hCont_μmin continuous_const)
  have hClosed_Ahi : IsClosed A_hi :=
    hClosedW.inter (isClosed_le continuous_const hCont_μmin)
  have hUnionW : W₁₁.carrier = A_lo ∪ A_hi := by
    ext w
    simp only [A_lo, A_hi, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hw
      rcases le_total (μ_min w) (1 / 16) with hle | hge
      · exact Or.inl ⟨hw, hle⟩
      · exact Or.inr ⟨hw, hge⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hContOn_ξ_lo : ContinuousOn ξ A_lo := by
    refine (continuousOn_const : ContinuousOn (fun _ => (0 : R3)) A_lo).congr ?_
    intro w ⟨_, hw_le⟩
    have hχ0 : χ_crush w = 0 := by
      have hmax0 : max (0 : ℝ) (16 * μ_min w - 1) = 0 :=
        max_eq_left (by linarith)
      dsimp [χ_crush]; rw [hmax0]; exact min_eq_right (by norm_num)
    dsimp [ξ]
    split_ifs with h
    · rw [hχ0, zero_smul]
    · rfl
  have hContOn_ξ_hi : ContinuousOn ξ A_hi := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hInStd : ∀ x : ↥A_hi, u_of x.1 ∈ stdTetSet3 := by
      intro x
      have hpos : 0 < μ_min x.1 := lt_of_lt_of_le (by norm_num) x.2.2
      exact (hSimpTet0Eq x.1 (hPosInTet0 x.1 x.2.1 hpos)).1
    have hDomEq : A_hi.domRestrict ξ =
        fun x : ↥A_hi => χ_crush x.1 • F_lift ⟨u_of x.1, hInStd x⟩ := by
      funext x
      change (if h : u_of x.1 ∈ stdTetSet3 then χ_crush x.1 • F_lift ⟨u_of x.1, h⟩ else 0) =
        χ_crush x.1 • F_lift ⟨u_of x.1, hInStd x⟩
      exact dif_pos (hInStd x)
    rw [hDomEq]
    exact (hCont_χ.comp continuous_subtype_val).smul
      (hCont_Flift.comp ((hCont_uof.comp continuous_subtype_val).subtype_mk hInStd))
  have hContOn_ξ : ContinuousOn ξ W₁₁.carrier := by
    rw [hUnionW]
    exact ContinuousOn.union_of_isClosed hContOn_ξ_lo hContOn_ξ_hi hClosed_Alo hClosed_Ahi

  let φ₀ : (Fin W₁₁.n → ℝ) → Torus3 := fun w => Φ₁₁ w - torus3Proj (ξ w)
  let H₀ : ℝ × (Fin W₁₁.n → ℝ) → Torus3 := fun p => Φ₁₁ p.2 - torus3Proj (p.1 • ξ p.2)
  have hContOn_φ0 : ContinuousOn φ₀ W₁₁.carrier :=
    hContΦ.sub (hCont_proj.comp_continuousOn hContOn_ξ)
  have hContOn_H0 : ContinuousOn H₀ (Set.Icc (0 : ℝ) 1 ×ˢ W₁₁.carrier) :=
    (hContΦ.comp continuousOn_snd (fun _ hp => hp.2)).sub
      (hCont_proj.comp_continuousOn
        (continuousOn_fst.smul (hContOn_ξ.comp continuousOn_snd (fun _ hp => hp.2))))
  have hH0_ends : ∀ w ∈ W₁₁.carrier, H₀ (0, w) = Φ₁₁ w ∧ H₀ (1, w) = φ₀ w := by
    intro w _
    refine ⟨?_, ?_⟩
    · dsimp [H₀]; rw [zero_smul, hProj_zero, sub_zero]
    · dsimp [H₀, φ₀]; rw [one_smul]
  have hφ0_zero : ∀ u ∈ wtClosedHomTet (1 / 2), φ₀ (zhStdTetEmbed W₁₁.n t₀ u) = 0 := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    obtain ⟨b0, b1, b2⟩ := hMkR3 (1 / 4) (1 / 4) (1 / 4)
    let u₀ : R3 := (1 - 1 / 2 : ℝ) • wtBary3 + (1 / 2 : ℝ) • v
    have hu0_std : u₀ ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [u₀, wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, b1, b2]
      · linarith
      · linarith
      · linarith
      · linarith
    let w := zhStdTetEmbed W₁₁.n t₀ u₀
    let lam : Fin 4 → ℝ := ![1 - u₀ 0 - u₀ 1 - u₀ 2, u₀ 0, u₀ 1, u₀ 2]
    obtain ⟨he0, he1, he2, he3, _, _⟩ := hBaryEval lam
    have hw0_ge : 1 / 8 ≤ w v₀ := by
      change 1 / 8 ≤ zhTetBaryComb W₁₁.n t₀ lam v₀
      rw [he0]
      simp only [lam, Matrix.cons_val_zero, u₀, wtBary3, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, b0, b1, b2]
      linarith
    have hw1_ge : 1 / 8 ≤ w v₁ := by
      change 1 / 8 ≤ zhTetBaryComb W₁₁.n t₀ lam v₁
      rw [he1]
      simp only [lam, Matrix.cons_val_one, Matrix.cons_val_zero, u₀, wtBary3,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0]
      linarith
    have hw2_ge : 1 / 8 ≤ w v₂ := by
      change 1 / 8 ≤ zhTetBaryComb W₁₁.n t₀ lam v₂
      rw [he2]
      simp only [lam, Matrix.cons_val, u₀, wtBary3, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, b1]
      linarith
    have hw3_ge : 1 / 8 ≤ w v₃ := by
      change 1 / 8 ≤ zhTetBaryComb W₁₁.n t₀ lam v₃
      rw [he3]
      simp only [lam, Matrix.cons_val, u₀, wtBary3, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, b2]
      linarith
    have hμ_ge : 1 / 8 ≤ μ_min w :=
      le_min (le_min hw0_ge hw1_ge) (le_min hw2_ge hw3_ge)
    have hχ1 : χ_crush w = 1 := by
      have hmax_ge : 1 ≤ max (0 : ℝ) (16 * μ_min w - 1) :=
        le_trans (by linarith) (le_max_right 0 (16 * μ_min w - 1))
      dsimp [χ_crush]
      exact min_eq_left hmax_ge
    have hu_w : u_of w = u₀ := hu_of_embed u₀
    have hξ_eq : ξ w = F_lift ⟨u₀, hu0_std⟩ := by
      have hIn : u_of w ∈ stdTetSet3 := by rwa [hu_w]
      dsimp [ξ]
      rw [dif_pos hIn, hχ1, one_smul]
      congr 1
      exact Subtype.ext hu_w
    change φ₀ w = 0
    dsimp [φ₀]
    rw [hξ_eq, hFlift_proj ⟨u₀, hu0_std⟩]
    exact sub_self _

  exact ⟨M₀, ι₀, f_minus₀, φ₀, H₀,
    hManM₀, hPreM₀, hInj, hImgCarr, hImgBdry,
    hf_minus_bdry, hf_minus_sub, hf_minus_img, ⟨A_m, hAmOnHull⟩, hLoopPush,
    hContOn_φ0, hContOn_H0, hH0_ends, hφ0_zero⟩


theorem fc1imb_facets_bdry_and_orient : ∀ (K : ZHCombMan3) (a b : Fin K.n),
      IsFC1CombMan3 K →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      (∀ f : Finset (Fin K.n), K.isBdryFace f → ¬ (a ∈ f ∧ b ∈ f)) →
      let K' := fc1iMidBisect K a b
      K'.tets ≠ [] ∧
      (K'.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') ∧
      (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      (∀ t₁ ∈ K'.tets, ∀ t₂ ∈ K'.tets, t₁ ≠ t₂ → ∀ x y z : Fin K'.n,
        ¬ (zhTetHasOrientedFace t₁ x y z = true ∧ zhTetHasOrientedFace t₂ x y z = true)) ∧
      (∀ f' : Finset (Fin (K.n + 1)),
        K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) :=
by
  intro K a b hFC1 hab hEdge hNotBdry
  obtain ⟨hNeK, hNodupK, hCard4K, hCoverK, hMultK, hOrientK, _⟩ := hFC1
  have hNodupTets : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodupK
  have hFinsetInj : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets,
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hNodupTets).mp hNodupK
  let m : Fin (K.n + 1) := Fin.last K.n
  let emit : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    fun t =>
      if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
        [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
      else
        [fc1iMapTet4 Fin.castSucc t]
  let tets' : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    K.tets.flatMap emit
  have hTetsEq : tets' = K.tets.flatMap emit := rfl
  change
    tets' ≠ [] ∧
    (tets'.map zhTetFinset).Nodup ∧
    (∀ t' ∈ tets', (zhTetFinset t').card = 4) ∧
    (∀ v' : Fin (K.n + 1), ∃ t' ∈ tets', v' ∈ zhTetFinset t') ∧
    (∀ f' : Finset (Fin (K.n + 1)), f'.card = 3 → (∃ t' ∈ tets', f' ⊆ zhTetFinset t') →
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
    (∀ t₁ ∈ tets', ∀ t₂ ∈ tets', t₁ ≠ t₂ → ∀ x y z : Fin (K.n + 1),
      ¬ (zhTetHasOrientedFace t₁ x y z = true ∧ zhTetHasOrientedFace t₂ x y z = true)) ∧
    (∀ f' : Finset (Fin (K.n + 1)),
      (f'.card = 3 ∧ (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1) ↔
        ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc)

  have hMapFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro m₁ m₂ g t
    unfold zhTetFinset fc1iMapTet4
    simp only [Finset.image_insert, Finset.image_singleton]

  have hInjRep : ∀ {k : ℕ} (target : Fin k), Function.Injective (fc1iRepVert target) := by
    intro k target x y hxy
    unfold fc1iRepVert at hxy
    split_ifs at hxy with hx hy hy
    · exact hx.trans hy.symm
    · exact absurd hxy.symm (Fin.castSucc_ne_last y)
    · exact absurd hxy (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_inj.mp hxy

  have hLastMemRep : ∀ (s : Finset (Fin K.n)) (target : Fin K.n),
      m ∈ s.image (fc1iRepVert target) ↔ target ∈ s := by
    intro s target
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hEq⟩
      unfold fc1iRepVert at hEq
      split_ifs at hEq with hxt
      · exact hxt ▸ hx
      · exact absurd hEq (Fin.castSucc_ne_last x)
    · intro ht
      exact ⟨target, ht, by simp [fc1iRepVert, m]⟩

  have hLastNotMemCast : ∀ (s : Finset (Fin K.n)), m ∉ s.image Fin.castSucc := by
    intro s hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hEq⟩
    exact Fin.castSucc_ne_last x hEq

  have hCastMemRepIff : ∀ (s : Finset (Fin K.n)) (target u : Fin K.n),
      Fin.castSucc u ∈ s.image (fc1iRepVert target) ↔ u ∈ s ∧ u ≠ target := by
    intro s target u
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hEq⟩
      unfold fc1iRepVert at hEq
      split_ifs at hEq with hxt
      · exact absurd hEq.symm (Fin.castSucc_ne_last u)
      · have hxu : x = u := Fin.castSucc_inj.mp hEq
        exact ⟨hxu ▸ hx, hxu ▸ hxt⟩
    · rintro ⟨hu, hne⟩
      exact ⟨u, hu, by simp [fc1iRepVert, hne]⟩

  have hCastMemCastIff : ∀ (s : Finset (Fin K.n)) (u : Fin K.n),
      Fin.castSucc u ∈ s.image Fin.castSucc ↔ u ∈ s := by
    intro s u
    simp only [Finset.mem_image, Fin.castSucc_inj, exists_eq_right]

  have hNoAB : ∀ t' ∈ tets',
      ¬ (Fin.castSucc a ∈ zhTetFinset t' ∧ Fin.castSucc b ∈ zhTetFinset t') := by
    rintro t' ht' ⟨ha', hb'⟩
    rw [hTetsEq] at ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_emit⟩
    by_cases h : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · simp only [emit, h, and_self, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at ht'_emit
      rcases ht'_emit with rfl | rfl
      · rw [hMapFinset] at hb'
        exact ((hCastMemRepIff _ b b).mp hb').2 rfl
      · rw [hMapFinset] at ha'
        exact ((hCastMemRepIff _ a a).mp ha').2 rfl
    · simp only [emit, h, ↓reduceIte, List.mem_singleton] at ht'_emit
      rcases ht'_emit with rfl
      rw [hMapFinset] at ha' hb'
      exact h ⟨(hCastMemCastIff _ a).mp ha', (hCastMemCastIff _ b).mp hb'⟩

  let preSet : Finset (Fin (K.n + 1)) → Finset (Fin K.n) :=
    fun s' => Finset.univ.filter (fun u : Fin K.n => Fin.castSucc u ∈ s')

  have hPreImageErase : ∀ s' : Finset (Fin (K.n + 1)),
      (preSet s').image Fin.castSucc = s'.erase m := by
    intro s'
    ext v'
    refine Fin.lastCases ?_ (fun u => ?_) v'
    · change m ∈ (preSet s').image Fin.castSucc ↔ m ∈ s'.erase m
      simp only [hLastNotMemCast, Finset.notMem_erase]
    · simp [preSet, m, Fin.castSucc_ne_last u]

  have hSplitChildSub : ∀ (s' : Finset (Fin (K.n + 1))), m ∈ s' →
      ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (target : Fin K.n),
        target ∈ zhTetFinset t →
        (s' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert target) t) ↔
          preSet s' ⊆ zhTetFinset t ∧ target ∉ preSet s') := by
    intro s' hm_s' t target htgt
    have hs'_eq : s' = insert m ((preSet s').image Fin.castSucc) := by
      rw [hPreImageErase, Finset.insert_erase hm_s']
    rw [hMapFinset]
    constructor
    · intro hsub
      have hsub_img : (preSet s').image Fin.castSucc ⊆ (zhTetFinset t).image (fc1iRepVert target) := by
        intro w hw
        apply hsub
        rw [hs'_eq]
        exact Finset.mem_insert_of_mem hw
      refine ⟨fun u hu => ?_, fun h_in => ?_⟩
      · exact ((hCastMemRepIff _ target u).mp (hsub_img (Finset.mem_image_of_mem _ hu))).1
      · exact ((hCastMemRepIff _ target target).mp (hsub_img (Finset.mem_image_of_mem _ h_in))).2 rfl
    · rintro ⟨he_sub, htgt_not⟩ w hw
      rw [hs'_eq, Finset.mem_insert] at hw
      rcases hw with rfl | hw_img
      · exact (hLastMemRep _ target).mpr htgt
      · rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
        exact (hCastMemRepIff _ target u).mpr ⟨he_sub hu, fun hEq => htgt_not (hEq ▸ hu)⟩

  have hCard4Eq : ∀ {e : Finset (Fin K.n)} {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n},
      t ∈ K.tets → e.card = 2 → a ∉ e → b ∉ e →
      a ∈ zhTetFinset t → b ∈ zhTetFinset t → e ⊆ zhTetFinset t →
      insert a (insert b e) = zhTetFinset t := by
    intro e t ht he2 hae hbe hat hbt he_sub
    have ha_not_ins : a ∉ insert b e := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hab, hae⟩
    have hcard_Q : (insert a (insert b e)).card = 4 := by
      rw [Finset.card_insert_of_notMem ha_not_ins, Finset.card_insert_of_notMem hbe, he2]
    have hsub_Q : insert a (insert b e) ⊆ zhTetFinset t :=
      Finset.insert_subset_iff.mpr ⟨hat, Finset.insert_subset_iff.mpr ⟨hbt, he_sub⟩⟩
    exact Finset.eq_of_subset_of_card_le hsub_Q (by rw [hCard4K t ht, hcard_Q])

  have hC1 : tets' ≠ [] := by
    rw [hTetsEq]
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K.tets hNeK
    intro hNil
    have hEmpty := List.flatMap_eq_nil_iff.mp hNil t₀ ht₀
    by_cases h : a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀ <;> simp [emit, h] at hEmpty

  have hC3 : ∀ t' ∈ tets', (zhTetFinset t').card = 4 := by
    intro t' ht'
    rw [hTetsEq] at ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_emit⟩
    by_cases h : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · simp only [emit, h, and_self, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at ht'_emit
      rcases ht'_emit with rfl | rfl
      · rw [hMapFinset, Finset.card_image_of_injective _ (hInjRep b), hCard4K t ht]
      · rw [hMapFinset, Finset.card_image_of_injective _ (hInjRep a), hCard4K t ht]
    · simp only [emit, h, ↓reduceIte, List.mem_singleton] at ht'_emit
      rcases ht'_emit with rfl
      rw [hMapFinset, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hCard4K t ht]

  have hC4 : ∀ v' : Fin (K.n + 1), ∃ t' ∈ tets', v' ∈ zhTetFinset t' := by
    intro v'
    rw [hTetsEq]
    refine Fin.lastCases ?_ (fun i => ?_) v'
    · rcases hEdge with ⟨t_e, ht_e, ha_e, hb_e⟩
      have h_ab : a ∈ zhTetFinset t_e ∧ b ∈ zhTetFinset t_e := ⟨ha_e, hb_e⟩
      refine ⟨fc1iMapTet4 (fc1iRepVert b) t_e, List.mem_flatMap.mpr ⟨t_e, ht_e, ?_⟩, ?_⟩
      · simp [emit, h_ab]
      · rw [hMapFinset]
        exact (hLastMemRep _ b).mpr hb_e
    · rcases hCoverK i with ⟨t, ht, hi⟩
      by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
      · by_cases hib : i = b
        · subst hib
          refine ⟨fc1iMapTet4 (fc1iRepVert a) t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩, ?_⟩
          · simp [emit, h_ab]
          · rw [hMapFinset]
            exact (hCastMemRepIff _ a i).mpr ⟨hi, Ne.symm hab⟩
        · refine ⟨fc1iMapTet4 (fc1iRepVert b) t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩, ?_⟩
          · simp [emit, h_ab]
          · rw [hMapFinset]
            exact (hCastMemRepIff _ b i).mpr ⟨hi, hib⟩
      · refine ⟨fc1iMapTet4 Fin.castSucc t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩, ?_⟩
        · simp [emit, h_ab]
        · rw [hMapFinset]
          exact Finset.mem_image_of_mem _ hi

  have hPairwiseOfNodup : ∀ {α : Type} [DecidableEq α] {L : List α} {R : α → α → Prop},
      L.Nodup → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → R x y) → List.Pairwise R L := by
    intro α _ L R
    induction L with
    | nil =>
        intro _ _
        exact List.Pairwise.nil
    | cons x xs ih =>
        rw [List.nodup_cons, List.pairwise_cons]
        rintro ⟨hx_not, hnd⟩ hR
        refine ⟨fun y hy => hR x List.mem_cons_self y (List.mem_cons_of_mem x hy)
          (fun hEq => hx_not (hEq ▸ hy)),
          ih hnd (fun u hu v hv huv =>
            hR u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) huv)⟩

  have hC2 : (tets'.map zhTetFinset).Nodup := by
    rw [hTetsEq, List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro t ht
      by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
      · simp only [emit, h_ab, and_self, ↓reduceIte, List.map_cons, List.map_nil,
          List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        intro hEq
        rw [hMapFinset, hMapFinset] at hEq
        have ha_in : Fin.castSucc a ∈ (zhTetFinset t).image (fc1iRepVert b) :=
          (hCastMemRepIff _ b a).mpr ⟨h_ab.1, hab⟩
        rw [hEq] at ha_in
        exact ((hCastMemRepIff _ a a).mp ha_in).2 rfl
      · simp [emit, h_ab]
    · refine hPairwiseOfNodup hNodupTets (fun t₁ ht₁ t₂ ht₂ ht₁₂ => ?_)
      rw [Function.onFun, List.disjoint_left]
      intro S hS₁ hS₂
      by_cases hmS : m ∈ S
      · have hSplitOfMem : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
            S ∈ (emit t).map zhTetFinset →
            (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
            (S = (zhTetFinset t).image (fc1iRepVert b) ∨
             S = (zhTetFinset t).image (fc1iRepVert a)) := by
          intro t hS
          by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
          · simp only [emit, h_ab, and_self, ↓reduceIte, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false, hMapFinset] at hS
            exact ⟨h_ab, hS⟩
          · simp only [emit, h_ab, ↓reduceIte, List.map_cons, List.map_nil,
              List.mem_singleton, hMapFinset] at hS
            rcases hS with rfl
            exact absurd hmS (hLastNotMemCast _)
        obtain ⟨hab₁, hCases₁⟩ := hSplitOfMem t₁ hS₁
        obtain ⟨hab₂, hCases₂⟩ := hSplitOfMem t₂ hS₂
        by_cases haS : Fin.castSucc a ∈ S
        · have hEq₁ : S = (zhTetFinset t₁).image (fc1iRepVert b) := by
            rcases hCases₁ with h1 | h2
            · exact h1
            · rw [h2] at haS
              exact absurd rfl ((hCastMemRepIff _ a a).mp haS).2
          have hEq₂ : S = (zhTetFinset t₂).image (fc1iRepVert b) := by
            rcases hCases₂ with h1 | h2
            · exact h1
            · rw [h2] at haS
              exact absurd rfl ((hCastMemRepIff _ a a).mp haS).2
          have hFinEq : zhTetFinset t₁ = zhTetFinset t₂ :=
            Finset.image_injective (hInjRep b) (hEq₁.symm.trans hEq₂)
          exact ht₁₂ (hFinsetInj t₁ ht₁ t₂ ht₂ hFinEq)
        · have hEq₁ : S = (zhTetFinset t₁).image (fc1iRepVert a) := by
            rcases hCases₁ with h1 | h2
            · exfalso
              apply haS
              rw [h1]
              exact (hCastMemRepIff _ b a).mpr ⟨hab₁.1, hab⟩
            · exact h2
          have hEq₂ : S = (zhTetFinset t₂).image (fc1iRepVert a) := by
            rcases hCases₂ with h1 | h2
            · exfalso
              apply haS
              rw [h1]
              exact (hCastMemRepIff _ b a).mpr ⟨hab₂.1, hab⟩
            · exact h2
          have hFinEq : zhTetFinset t₁ = zhTetFinset t₂ :=
            Finset.image_injective (hInjRep a) (hEq₁.symm.trans hEq₂)
          exact ht₁₂ (hFinsetInj t₁ ht₁ t₂ ht₂ hFinEq)
      · have hCastOfNotMem : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
            S ∈ (emit t).map zhTetFinset → S = (zhTetFinset t).image Fin.castSucc := by
          intro t hS
          by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
          · simp only [emit, h_ab, and_self, ↓reduceIte, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false, hMapFinset] at hS
            rcases hS with rfl | rfl
            · exact absurd ((hLastMemRep _ b).mpr h_ab.2) hmS
            · exact absurd ((hLastMemRep _ a).mpr h_ab.1) hmS
          · simp only [emit, h_ab, ↓reduceIte, List.map_cons, List.map_nil,
              List.mem_singleton, hMapFinset] at hS
            exact hS
        have hEq₁ := hCastOfNotMem t₁ hS₁
        have hEq₂ := hCastOfNotMem t₂ hS₂
        have hFinEq : zhTetFinset t₁ = zhTetFinset t₂ :=
          Finset.image_injective (Fin.castSucc_injective K.n) (hEq₁.symm.trans hEq₂)
        exact ht₁₂ (hFinsetInj t₁ ht₁ t₂ ht₂ hFinEq)

  have hFilterFlatMapOne : ∀ {α β : Type} (L : List α) (h : α → List β)
      (p' : β → Bool) (q : α → Bool),
      (∀ x ∈ L, ((h x).filter p').length = if q x = true then 1 else 0) →
      ((L.flatMap h).filter p').length = (L.filter q).length := by
    intro α β L h p' q
    induction L with
    | nil =>
        intro _
        rfl
    | cons x xs ih =>
        intro hlen
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          hlen x List.mem_cons_self,
          ih (fun y hy => hlen y (List.mem_cons_of_mem x hy)),
          List.filter_cons]
        (cases q x <;> simp); omega

  have hFilterFlatMapZero : ∀ {α β : Type} (L : List α) (h : α → List β) (p' : β → Bool),
      (∀ x ∈ L, ((h x).filter p').length = 0) →
      ((L.flatMap h).filter p').length = 0 := by
    intro α β L h p'
    induction L with
    | nil =>
        intro _
        rfl
    | cons x xs ih =>
        intro hlen
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          hlen x List.mem_cons_self,
          ih (fun y hy => hlen y (List.mem_cons_of_mem x hy))]

  have hFilterFlatMapUniqueTwo : ∀ {α β : Type} [DecidableEq α] (L : List α) (h : α → List β)
      (p' : β → Bool) (x₀ : α),
      L.Nodup → x₀ ∈ L → ((h x₀).filter p').length = 2 →
      (∀ x ∈ L, x ≠ x₀ → ((h x).filter p').length = 0) →
      ((L.flatMap h).filter p').length = 2 := by
    intro α β _ L h p' x₀
    induction L with
    | nil =>
        intro _ hx₀
        cases hx₀
    | cons x xs ih =>
        rw [List.nodup_cons]
        rintro ⟨hx_not_mem, hnd_xs⟩ hx₀ htwo hzero
        rw [List.flatMap_cons, List.filter_append, List.length_append]
        rcases List.mem_cons.mp hx₀ with rfl | hx₀_xs
        · have hz_xs : ((xs.flatMap h).filter p').length = 0 := by
            refine hFilterFlatMapZero xs h p' (fun y hy => ?_)
            exact hzero y (List.mem_cons_of_mem x₀ hy) (fun hEq => hx_not_mem (hEq ▸ hy))
          omega
        · have hx_ne : x ≠ x₀ := fun hEq => hx_not_mem (hEq ▸ hx₀_xs)
          have hz_x : ((h x).filter p').length = 0 := hzero x List.mem_cons_self hx_ne
          have htwo_xs : ((xs.flatMap h).filter p').length = 2 :=
            ih hnd_xs hx₀_xs htwo (fun y hy hne => hzero y (List.mem_cons_of_mem x hy) hne)
          omega

  have hBranchNotMem : ∀ (f' : Finset (Fin (K.n + 1))),
      f'.card = 3 → m ∉ f' →
      let f := preSet f'
      f.image Fin.castSucc = f' ∧
      f.card = 3 ∧
      ((a ∈ f ∧ b ∈ f →
          (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 0) ∧
       (¬ (a ∈ f ∧ b ∈ f) →
          (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
            (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length)) := by
    intro f' hf'3 hm
    dsimp only
    have hf_img : (preSet f').image Fin.castSucc = f' := by
      rw [hPreImageErase, Finset.erase_eq_of_notMem hm]
    have hf3 : (preSet f').card = 3 := by
      have hci := Finset.card_image_of_injective (preSet f') (Fin.castSucc_injective K.n)
      rw [hf_img] at hci
      exact hci.symm.trans hf'3
    refine ⟨hf_img, hf3, ?_, ?_⟩
    · rintro ⟨haf, hbf⟩
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t' ht'
      simp only [decide_eq_true_eq]
      intro hsub
      have ha' : Fin.castSucc a ∈ f' := by rw [← hf_img]; exact Finset.mem_image_of_mem _ haf
      have hb' : Fin.castSucc b ∈ f' := by rw [← hf_img]; exact Finset.mem_image_of_mem _ hbf
      exact hNoAB t' ht' ⟨hsub ha', hsub hb'⟩
    · intro hNotAB_f
      rw [hTetsEq]
      refine hFilterFlatMapOne K.tets emit
        (fun t' => decide (f' ⊆ zhTetFinset t'))
        (fun t => decide (preSet f' ⊆ zhTetFinset t)) (fun t ht => ?_)
      by_cases hf_sub : preSet f' ⊆ zhTetFinset t
      · simp only [decide_eq_true hf_sub, ↓reduceIte]
        by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · simp only [emit, h_ab, and_self, ↓reduceIte]
          by_cases hbf : b ∈ preSet f'
          · have haf : a ∉ preSet f' := fun haf => hNotAB_f ⟨haf, hbf⟩
            have hSubB : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
              intro hsub
              rw [hMapFinset] at hsub
              have hb' : Fin.castSucc b ∈ f' := by
                rw [← hf_img]; exact Finset.mem_image_of_mem _ hbf
              exact ((hCastMemRepIff _ b b).mp (hsub hb')).2 rfl
            have hSubA : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
              rw [← hf_img, hMapFinset]
              rintro w hw
              rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
              exact (hCastMemRepIff _ a u).mpr ⟨hf_sub hu, fun hEq => haf (hEq ▸ hu)⟩
            simp [hSubB, hSubA]
          · have hf_eq_erase : preSet f' = (zhTetFinset t).erase b := by
              have hsub_er : preSet f' ⊆ (zhTetFinset t).erase b :=
                fun u hu => Finset.mem_erase.mpr ⟨fun hEq => hbf (hEq ▸ hu), hf_sub hu⟩
              have hcard_er : ((zhTetFinset t).erase b).card = 3 := by
                have := Finset.card_erase_add_one h_ab.2
                rw [hCard4K t ht] at this
                omega
              exact Finset.eq_of_subset_of_card_le hsub_er (by rw [hcard_er, hf3])
            have haf : a ∈ preSet f' := by
              rw [hf_eq_erase]
              exact Finset.mem_erase.mpr ⟨hab, h_ab.1⟩
            have hSubB : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
              rw [← hf_img, hMapFinset]
              rintro w hw
              rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
              exact (hCastMemRepIff _ b u).mpr ⟨hf_sub hu, fun hEq => hbf (hEq ▸ hu)⟩
            have hSubA : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
              intro hsub
              rw [hMapFinset] at hsub
              have ha' : Fin.castSucc a ∈ f' := by
                rw [← hf_img]; exact Finset.mem_image_of_mem _ haf
              exact ((hCastMemRepIff _ a a).mp (hsub ha')).2 rfl
            simp [hSubB, hSubA]
        · simp only [emit, h_ab, ↓reduceIte]
          have hSubC : f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
            rw [← hf_img, hMapFinset]
            exact Finset.image_subset_image hf_sub
          simp [hSubC]
      · simp only [decide_eq_false hf_sub, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨u, hu_f, hu_not_t⟩ := Finset.not_subset.mp hf_sub
        have hu' : Fin.castSucc u ∈ f' := by
          rw [← hf_img]; exact Finset.mem_image_of_mem _ hu_f
        by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · simp only [emit, h_ab, and_self, ↓reduceIte]
          have hSubB : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
            intro hsub
            rw [hMapFinset] at hsub
            exact hu_not_t ((hCastMemRepIff _ b u).mp (hsub hu')).1
          have hSubA : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
            intro hsub
            rw [hMapFinset] at hsub
            exact hu_not_t ((hCastMemRepIff _ a u).mp (hsub hu')).1
          simp [hSubB, hSubA]
        · simp only [emit, h_ab, ↓reduceIte]
          have hSubC : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
            intro hsub
            rw [hMapFinset] at hsub
            exact hu_not_t ((hCastMemCastIff _ u).mp (hsub hu'))
          simp [hSubC]

  have hBranchMem : ∀ (f' : Finset (Fin (K.n + 1))),
      f'.card = 3 → m ∈ f' →
      (∀ t' ∈ tets', ¬ (f' ⊆ zhTetFinset t')) ∨
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
    intro f' hf'3 hm
    by_cases hEx : ∃ τ₀ ∈ tets', f' ⊆ zhTetFinset τ₀
    · right
      rcases hEx with ⟨τ₀, hτ₀_mem, hf'_sub₀⟩
      rw [hTetsEq] at hτ₀_mem ⊢
      rcases List.mem_flatMap.mp hτ₀_mem with ⟨t₀, ht₀_mem, hτ₀_emit⟩
      let e := preSet f'
      have he2 : e.card = 2 := by
        have hci := Finset.card_image_of_injective e (Fin.castSucc_injective K.n)
        have her := Finset.card_erase_add_one hm
        rw [hPreImageErase] at hci
        omega
      have hElseNotSub : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
          ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
        intro t hsub
        rw [hMapFinset] at hsub
        exact hLastNotMemCast _ (hsub hm)
      have hab₀ : a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀ := by
        by_contra h_not
        simp only [emit, h_not, ↓reduceIte, List.mem_singleton] at hτ₀_emit
        rcases hτ₀_emit with rfl
        exact hElseNotSub t₀ hf'_sub₀
      have hτ₀_cases : (e ⊆ zhTetFinset t₀ ∧ b ∉ e) ∨ (e ⊆ zhTetFinset t₀ ∧ a ∉ e) := by
        simp only [emit, hab₀, and_self, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hτ₀_emit
        rcases hτ₀_emit with rfl | rfl
        · exact Or.inl ((hSplitChildSub f' hm t₀ b hab₀.2).mp hf'_sub₀)
        · exact Or.inr ((hSplitChildSub f' hm t₀ a hab₀.1).mp hf'_sub₀)
      have he_sub₀ : e ⊆ zhTetFinset t₀ := by
        rcases hτ₀_cases with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hNotAB_e : ¬ (a ∈ e ∧ b ∈ e) := by
        rintro ⟨hae, hbe⟩
        rcases hτ₀_cases with ⟨_, hnb⟩ | ⟨_, hna⟩
        · exact hnb hbe
        · exact hna hae
      by_cases hae : a ∈ e
      · have hbe : b ∉ e := fun hbe => hNotAB_e ⟨hae, hbe⟩
        let F : Finset (Fin K.n) := insert b e
        have hF_card : F.card = 3 := by
          rw [Finset.card_insert_of_notMem hbe, he2]
        have haF : a ∈ F := Finset.mem_insert_of_mem hae
        have hbF : b ∈ F := Finset.mem_insert_self b e
        have hF_sub₀ : F ⊆ zhTetFinset t₀ := Finset.insert_subset_iff.mpr ⟨hab₀.2, he_sub₀⟩
        have hLenEq : ((K.tets.flatMap emit).filter
            (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
            (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
          refine hFilterFlatMapOne K.tets emit
            (fun t' => decide (f' ⊆ zhTetFinset t'))
            (fun t => decide (F ⊆ zhTetFinset t)) (fun t _ => ?_)
          by_cases hF_sub : F ⊆ zhTetFinset t
          · have h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t := ⟨hF_sub haF, hF_sub hbF⟩
            have he_sub : e ⊆ zhTetFinset t :=
              Finset.Subset.trans (Finset.subset_insert b e) hF_sub
            have hSubB : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) :=
              (hSplitChildSub f' hm t b h_ab.2).mpr ⟨he_sub, hbe⟩
            have hSubA : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
              rw [hSplitChildSub f' hm t a h_ab.1]
              exact fun h => h.2 hae
            simp [emit, h_ab, hF_sub, hSubB, hSubA]
          · simp only [decide_eq_false hF_sub, Bool.false_eq_true, ↓reduceIte]
            by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
            · have hne_sub : ¬ (e ⊆ zhTetFinset t) := fun he_sub =>
                hF_sub (Finset.insert_subset_iff.mpr ⟨h_ab.2, he_sub⟩)
              have hSubB : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
                rw [hSplitChildSub f' hm t b h_ab.2]
                exact fun h => hne_sub h.1
              have hSubA : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
                rw [hSplitChildSub f' hm t a h_ab.1]
                exact fun h => hne_sub h.1
              simp [emit, h_ab, hSubB, hSubA]
            · simp [emit, h_ab, hElseNotSub t]
        rw [hLenEq]
        rcases hMultK F hF_card ⟨t₀, ht₀_mem, hF_sub₀⟩ with h1 | h2
        · exfalso
          exact hNotBdry F ⟨hF_card, h1⟩ ⟨haF, hbF⟩
        · exact h2
      · by_cases hbe : b ∈ e
        · let F : Finset (Fin K.n) := insert a e
          have hF_card : F.card = 3 := by
            rw [Finset.card_insert_of_notMem hae, he2]
          have haF : a ∈ F := Finset.mem_insert_self a e
          have hbF : b ∈ F := Finset.mem_insert_of_mem hbe
          have hF_sub₀ : F ⊆ zhTetFinset t₀ := Finset.insert_subset_iff.mpr ⟨hab₀.1, he_sub₀⟩
          have hLenEq : ((K.tets.flatMap emit).filter
              (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
              (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
            refine hFilterFlatMapOne K.tets emit
              (fun t' => decide (f' ⊆ zhTetFinset t'))
              (fun t => decide (F ⊆ zhTetFinset t)) (fun t _ => ?_)
            by_cases hF_sub : F ⊆ zhTetFinset t
            · have h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t := ⟨hF_sub haF, hF_sub hbF⟩
              have he_sub : e ⊆ zhTetFinset t :=
                Finset.Subset.trans (Finset.subset_insert a e) hF_sub
              have hSubB : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
                rw [hSplitChildSub f' hm t b h_ab.2]
                exact fun h => h.2 hbe
              have hSubA : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) :=
                (hSplitChildSub f' hm t a h_ab.1).mpr ⟨he_sub, hae⟩
              simp [emit, h_ab, hF_sub, hSubB, hSubA]
            · simp only [decide_eq_false hF_sub, Bool.false_eq_true, ↓reduceIte]
              by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
              · have hne_sub : ¬ (e ⊆ zhTetFinset t) := fun he_sub =>
                  hF_sub (Finset.insert_subset_iff.mpr ⟨h_ab.1, he_sub⟩)
                have hSubB : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
                  rw [hSplitChildSub f' hm t b h_ab.2]
                  exact fun h => hne_sub h.1
                have hSubA : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
                  rw [hSplitChildSub f' hm t a h_ab.1]
                  exact fun h => hne_sub h.1
                simp [emit, h_ab, hSubB, hSubA]
              · simp [emit, h_ab, hElseNotSub t]
          rw [hLenEq]
          rcases hMultK F hF_card ⟨t₀, ht₀_mem, hF_sub₀⟩ with h1 | h2
          · exfalso
            exact hNotBdry F ⟨hF_card, h1⟩ ⟨haF, hbF⟩
          · exact h2
        · have hQ₀ : insert a (insert b e) = zhTetFinset t₀ :=
            hCard4Eq ht₀_mem he2 hae hbe hab₀.1 hab₀.2 he_sub₀
          refine hFilterFlatMapUniqueTwo K.tets emit
            (fun t' => decide (f' ⊆ zhTetFinset t')) t₀ hNodupTets ht₀_mem ?_ ?_
          · have hSubB : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t₀) :=
              (hSplitChildSub f' hm t₀ b hab₀.2).mpr ⟨he_sub₀, hbe⟩
            have hSubA : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t₀) :=
              (hSplitChildSub f' hm t₀ a hab₀.1).mpr ⟨he_sub₀, hae⟩
            simp [emit, hab₀, hSubB, hSubA]
          · intro t ht ht_ne
            by_cases h_ab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
            · have hne_sub : ¬ (e ⊆ zhTetFinset t) := by
                intro he_sub
                have hQt : insert a (insert b e) = zhTetFinset t :=
                  hCard4Eq ht he2 hae hbe h_ab.1 h_ab.2 he_sub
                exact ht_ne (hFinsetInj t ht t₀ ht₀_mem (hQt.symm.trans hQ₀))
              have hSubB : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
                rw [hSplitChildSub f' hm t b h_ab.2]
                exact fun h => hne_sub h.1
              have hSubA : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
                rw [hSplitChildSub f' hm t a h_ab.1]
                exact fun h => hne_sub h.1
              simp [emit, h_ab, hSubB, hSubA]
            · simp [emit, h_ab, hElseNotSub t]
    · exact Or.inl (fun t' ht' hsub => hEx ⟨t', ht', hsub⟩)

  have hC5 : ∀ f' : Finset (Fin (K.n + 1)), f'.card = 3 → (∃ t' ∈ tets', f' ⊆ zhTetFinset t') →
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
    intro f' hf'3 ⟨τ₀, hτ₀, hf'_sub⟩
    by_cases hm : m ∈ f'
    · rcases hBranchMem f' hf'3 hm with hNone | hTwo
      · exact absurd hf'_sub (hNone τ₀ hτ₀)
      · exact Or.inr hTwo
    · obtain ⟨_, hf3, hCaseAB, hCaseNotAB⟩ := hBranchNotMem f' hf'3 hm
      have hPos : 0 < (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ₀, decide_eq_true hf'_sub⟩)
      by_cases hab_f : a ∈ preSet f' ∧ b ∈ preSet f'
      · rw [hCaseAB hab_f] at hPos
        omega
      · have hLenEq := hCaseNotAB hab_f
        rw [hLenEq] at hPos ⊢
        have hNeNil : K.tets.filter (fun t => decide (preSet f' ⊆ zhTetFinset t)) ≠ [] :=
          List.ne_nil_of_length_pos hPos
        obtain ⟨t, ht_filt⟩ := List.exists_mem_of_ne_nil _ hNeNil
        rw [List.mem_filter, decide_eq_true_eq] at ht_filt
        exact hMultK (preSet f') hf3 ⟨t, ht_filt.1, ht_filt.2⟩

  have hBdryIff : ∀ f' : Finset (Fin (K.n + 1)),
      (f'.card = 3 ∧ (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1) ↔
        ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc := by
    intro f'
    constructor
    · rintro ⟨hf'3, hlen1⟩
      by_cases hm : m ∈ f'
      · exfalso
        rcases hBranchMem f' hf'3 hm with hNone | hTwo
        · have hNil : tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t')) = [] := by
            rw [List.filter_eq_nil_iff]
            intro t' ht'
            simp [hNone t' ht']
          rw [hNil] at hlen1
          simp at hlen1
        · rw [hTwo] at hlen1
          omega
      · obtain ⟨hf_img, hf3, hCaseAB, hCaseNotAB⟩ := hBranchNotMem f' hf'3 hm
        by_cases hab_f : a ∈ preSet f' ∧ b ∈ preSet f'
        · rw [hCaseAB hab_f] at hlen1
          omega
        · have hLenEq := hCaseNotAB hab_f
          rw [hLenEq] at hlen1
          exact ⟨preSet f', ⟨hf3, hlen1⟩, hf_img.symm⟩
    · rintro ⟨f, ⟨hf3, hlen1_K⟩, rfl⟩
      have hf'3 : (f.image Fin.castSucc).card = 3 := by
        rw [Finset.card_image_of_injective f (Fin.castSucc_injective K.n), hf3]
      have hm : m ∉ f.image Fin.castSucc := hLastNotMemCast f
      have hPreEq : preSet (f.image Fin.castSucc) = f := by
        ext u
        simp [preSet, Fin.castSucc_inj]
      obtain ⟨_, _, _, hCaseNotAB⟩ := hBranchNotMem (f.image Fin.castSucc) hf'3 hm
      have hab_f : ¬ (a ∈ preSet (f.image Fin.castSucc) ∧ b ∈ preSet (f.image Fin.castSucc)) := by
        rw [hPreEq]
        exact hNotBdry f ⟨hf3, hlen1_K⟩
      have hLenEq := hCaseNotAB hab_f
      rw [hPreEq] at hLenEq
      exact ⟨hf'3, hLenEq.trans hlen1_K⟩

  have hEvenInj : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (g : α → β), Function.Injective g → ∀ (u v w x y z : α),
      zhEvenCycle3 (g u) (g v) (g w) (g x) (g y) (g z) = zhEvenCycle3 u v w x y z := by
    intro α β _ _ g hg u v w x y z
    unfold zhEvenCycle3
    simp only [hg.eq_iff]

  have hMapOri : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂), Function.Injective g →
      ∀ (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (x y z : Fin m₁),
        zhTetHasOrientedFace (fc1iMapTet4 g t) (g x) (g y) (g z) =
          zhTetHasOrientedFace t x y z := by
    intro m₁ m₂ g hg t x y z
    unfold zhTetHasOrientedFace fc1iMapTet4
    rw [hEvenInj g hg, hEvenInj g hg, hEvenInj g hg, hEvenInj g hg]

  have hEvenSet : ∀ {α : Type} [DecidableEq α] (p q r x y z : α),
      zhEvenCycle3 p q r x y z = true → ({x, y, z} : Finset α) = {p, q, r} := by
    intro α _ p q r x y z h
    unfold zhEvenCycle3 at h
    rw [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · ext w; simp; tauto
    · ext w; simp; tauto

  have hOriSubCard : ∀ {m₂ : ℕ} (τ : Fin m₂ × Fin m₂ × Fin m₂ × Fin m₂) (x y z : Fin m₂),
      (zhTetFinset τ).card = 4 →
      zhTetHasOrientedFace τ x y z = true →
      ({x, y, z} : Finset (Fin m₂)).card = 3 ∧
      ({x, y, z} : Finset (Fin m₂)) ⊆ zhTetFinset τ := by
    intro m₂ τ x y z hCard4 hOri
    unfold zhTetHasOrientedFace at hOri
    simp only [Bool.or_eq_true] at hOri
    have hExOpp : ∃ s : Fin m₂, insert s ({x, y, z} : Finset (Fin m₂)) = zhTetFinset τ := by
      rcases hOri with ((h1 | h2) | h3) | h4
      · refine ⟨τ.1, ?_⟩
        rw [hEvenSet _ _ _ _ _ _ h1]; rfl
      · refine ⟨τ.2.1, ?_⟩
        rw [hEvenSet _ _ _ _ _ _ h2]
        ext w; simp [zhTetFinset]; tauto
      · refine ⟨τ.2.2.1, ?_⟩
        rw [hEvenSet _ _ _ _ _ _ h3]
        ext w; simp [zhTetFinset]; tauto
      · refine ⟨τ.2.2.2, ?_⟩
        rw [hEvenSet _ _ _ _ _ _ h4]
        ext w; simp [zhTetFinset]; tauto
    rcases hExOpp with ⟨s, hs⟩
    have hSub : ({x, y, z} : Finset (Fin m₂)) ⊆ zhTetFinset τ := by
      rw [← hs]; exact Finset.subset_insert s _
    have hLe4 : 4 ≤ ({x, y, z} : Finset (Fin m₂)).card + 1 := by
      calc 4 = (zhTetFinset τ).card := hCard4.symm
        _ = (insert s ({x, y, z} : Finset (Fin m₂))).card := by rw [← hs]
        _ ≤ ({x, y, z} : Finset (Fin m₂)).card + 1 := Finset.card_insert_le _ _
    have hLe3 : ({x, y, z} : Finset (Fin m₂)).card ≤ 3 := by
      calc ({x, y, z} : Finset (Fin m₂)).card
          ≤ ({y, z} : Finset (Fin m₂)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({z} : Finset (Fin m₂)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    exact ⟨by omega, hSub⟩

  have hStdOrient : ∀ (i_a i_b : Fin 4) (p q r : Fin 5),
      i_a ≠ i_b →
      ¬ (zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert i_b) ((0 : Fin 4), 1, 2, 3)) p q r = true ∧
         zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert i_a) ((0 : Fin 4), 1, 2, 3)) p q r = true) := by
    decide

  have hC6 : ∀ t₁ ∈ tets', ∀ t₂ ∈ tets', t₁ ≠ t₂ → ∀ x y z : Fin (K.n + 1),
      ¬ (zhTetHasOrientedFace t₁ x y z = true ∧ zhTetHasOrientedFace t₂ x y z = true) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂ x y z ⟨hO₁, hO₂⟩
    obtain ⟨hxyz_card, hxyz_sub₁⟩ := hOriSubCard t₁ x y z (hC3 t₁ ht₁) hO₁
    obtain ⟨_, hxyz_sub₂⟩ := hOriSubCard t₂ x y z (hC3 t₂ ht₂) hO₂
    rw [hTetsEq] at ht₁ ht₂
    rcases List.mem_flatMap.mp ht₁ with ⟨p₁, hp₁, ht₁_emit⟩
    rcases List.mem_flatMap.mp ht₂ with ⟨p₂, hp₂, ht₂_emit⟩
    by_cases hp : p₁ = p₂
    · subst hp
      have hab_p : a ∈ zhTetFinset p₁ ∧ b ∈ zhTetFinset p₁ := by
        by_contra h_not
        simp only [emit, h_not, ↓reduceIte, List.mem_singleton] at ht₁_emit ht₂_emit
        rcases ht₁_emit with rfl
        rcases ht₂_emit with rfl
        exact ht₁₂ rfl
      simp only [emit, hab_p, and_self, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at ht₁_emit ht₂_emit
      have hBoth :
          zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert b) p₁) x y z = true ∧
          zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert a) p₁) x y z = true ∧
          ({x, y, z} : Finset (Fin (K.n + 1))) ⊆
            zhTetFinset (fc1iMapTet4 (fc1iRepVert b) p₁) := by
        rcases ht₁_emit with rfl | rfl <;> rcases ht₂_emit with rfl | rfl
        · exact absurd rfl ht₁₂
        · exact ⟨hO₁, hO₂, hxyz_sub₁⟩
        · exact ⟨hO₂, hO₁, hxyz_sub₂⟩
        · exact absurd rfl ht₁₂
      rcases hBoth with ⟨hOb, hOa, hSubB⟩
      let idx : Fin 4 → Fin K.n := ![p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2]
      have hIdxImg : (Finset.univ : Finset (Fin 4)).image idx = zhTetFinset p₁ := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp [idx]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have hInjIdx : Function.Injective idx := by
        have hCardEq : ((Finset.univ : Finset (Fin 4)).image idx).card =
            (Finset.univ : Finset (Fin 4)).card := by
          rw [hIdxImg, hCard4K p₁ hp₁]; rfl
        have hInjOn := Finset.injOn_of_card_image_eq hCardEq
        exact fun i j hij => hInjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
      have ha_img : a ∈ (Finset.univ : Finset (Fin 4)).image idx := by
        rw [hIdxImg]; exact hab_p.1
      have hb_img : b ∈ (Finset.univ : Finset (Fin 4)).image idx := by
        rw [hIdxImg]; exact hab_p.2
      rcases Finset.mem_image.mp ha_img with ⟨i_a, _, hi_a⟩
      rcases Finset.mem_image.mp hb_img with ⟨i_b, _, hi_b⟩
      have hi_ab : i_a ≠ i_b := fun hEq => hab (hi_a ▸ hi_b ▸ congrArg idx hEq)
      let idx5 : Fin 5 → Fin (K.n + 1) := Fin.lastCases m (fun k : Fin 4 => Fin.castSucc (idx k))
      have hInjIdx5 : Function.Injective idx5 := by
        intro u v
        refine Fin.lastCases ?_ (fun ku => ?_) u <;> refine Fin.lastCases ?_ (fun kv => ?_) v
        · intro _
          rfl
        · intro huv
          simp only [idx5, Fin.lastCases_last, Fin.lastCases_castSucc, m] at huv
          exact absurd huv.symm (Fin.castSucc_ne_last _)
        · intro huv
          simp only [idx5, Fin.lastCases_castSucc, Fin.lastCases_last, m] at huv
          exact absurd huv (Fin.castSucc_ne_last _)
        · intro huv
          simp only [idx5, Fin.lastCases_castSucc] at huv
          exact congrArg Fin.castSucc (hInjIdx (Fin.castSucc_inj.mp huv))
      have hRepComm : ∀ (i_t k : Fin 4),
          fc1iRepVert (idx i_t) (idx k) = idx5 (fc1iRepVert i_t k) := by
        intro i_t k
        by_cases hk : k = i_t
        · subst hk
          simp only [fc1iRepVert, ↓reduceIte, idx5, Fin.lastCases_last, m]
        · have hne : idx k ≠ idx i_t := fun h => hk (hInjIdx h)
          simp [fc1iRepVert, hk, hne, idx5]
      have hChildB : fc1iMapTet4 (fc1iRepVert b) p₁ =
          fc1iMapTet4 idx5 (fc1iMapTet4 (fc1iRepVert i_b) ((0 : Fin 4), 1, 2, 3)) := by
        rw [← hi_b]
        change (fc1iRepVert (idx i_b) (idx 0), fc1iRepVert (idx i_b) (idx 1),
                fc1iRepVert (idx i_b) (idx 2), fc1iRepVert (idx i_b) (idx 3)) = _
        rw [hRepComm, hRepComm, hRepComm, hRepComm]
        rfl
      have hChildA : fc1iMapTet4 (fc1iRepVert a) p₁ =
          fc1iMapTet4 idx5 (fc1iMapTet4 (fc1iRepVert i_a) ((0 : Fin 4), 1, 2, 3)) := by
        rw [← hi_a]
        change (fc1iRepVert (idx i_a) (idx 0), fc1iRepVert (idx i_a) (idx 1),
                fc1iRepVert (idx i_a) (idx 2), fc1iRepVert (idx i_a) (idx 3)) = _
        rw [hRepComm, hRepComm, hRepComm, hRepComm]
        rfl
      rw [hChildB, hMapFinset] at hSubB
      have hx_mem : x ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert i_b) ((0 : Fin 4), 1, 2, 3))).image idx5 :=
        hSubB (by simp)
      have hy_mem : y ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert i_b) ((0 : Fin 4), 1, 2, 3))).image idx5 :=
        hSubB (by simp)
      have hz_mem : z ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert i_b) ((0 : Fin 4), 1, 2, 3))).image idx5 :=
        hSubB (by simp)
      rcases Finset.mem_image.mp hx_mem with ⟨p₅, _, rfl⟩
      rcases Finset.mem_image.mp hy_mem with ⟨q₅, _, rfl⟩
      rcases Finset.mem_image.mp hz_mem with ⟨r₅, _, rfl⟩
      rw [hChildB, hMapOri idx5 hInjIdx5] at hOb
      rw [hChildA, hMapOri idx5 hInjIdx5] at hOa
      exact hStdOrient i_a i_b p₅ q₅ r₅ hi_ab ⟨hOb, hOa⟩
    · by_cases hm_xyz : m ∈ ({x, y, z} : Finset (Fin (K.n + 1)))
      · let f' : Finset (Fin (K.n + 1)) := {x, y, z}
        have hf'3 : f'.card = 3 := hxyz_card
        have hm_f' : m ∈ f' := hm_xyz
        have he2 : (preSet f').card = 2 := by
          have hci := Finset.card_image_of_injective (preSet f') (Fin.castSucc_injective K.n)
          have her := Finset.card_erase_add_one hm_f'
          rw [hPreImageErase] at hci
          omega
        have hSplitParent : ∀ (p : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
            (τ : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
            τ ∈ emit p → f' ⊆ zhTetFinset τ →
            (a ∈ zhTetFinset p ∧ b ∈ zhTetFinset p) ∧
            (τ = fc1iMapTet4 (fc1iRepVert b) p ∨ τ = fc1iMapTet4 (fc1iRepVert a) p) := by
          intro p τ hτ hsub
          by_cases h_ab : a ∈ zhTetFinset p ∧ b ∈ zhTetFinset p
          · simp only [emit, h_ab, and_self, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hτ
            exact ⟨h_ab, hτ⟩
          · simp only [emit, h_ab, ↓reduceIte, List.mem_singleton] at hτ
            rcases hτ with rfl
            rw [hMapFinset] at hsub
            exact absurd (hsub hm_f') (hLastNotMemCast _)
        obtain ⟨hab₁, hCases₁⟩ := hSplitParent p₁ t₁ ht₁_emit hxyz_sub₁
        obtain ⟨hab₂, hCases₂⟩ := hSplitParent p₂ t₂ ht₂_emit hxyz_sub₂
        have hNoOpp : ∀ (pb pa : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
            pb ∈ K.tets → pa ∈ K.tets →
            (a ∈ zhTetFinset pb ∧ b ∈ zhTetFinset pb) →
            (a ∈ zhTetFinset pa ∧ b ∈ zhTetFinset pa) →
            f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) pb) →
            f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) pa) →
            pb = pa := by
          intro pb pa hpb hpa hab_b hab_a hsub_b hsub_a
          obtain ⟨heb, hnb⟩ := (hSplitChildSub f' hm_f' pb b hab_b.2).mp hsub_b
          obtain ⟨hea, hna⟩ := (hSplitChildSub f' hm_f' pa a hab_a.1).mp hsub_a
          have hQb := hCard4Eq hpb he2 hna hnb hab_b.1 hab_b.2 heb
          have hQa := hCard4Eq hpa he2 hna hnb hab_a.1 hab_a.2 hea
          exact hFinsetInj pb hpb pa hpa (hQb.symm.trans hQa)
        have hCommonTarget : ∃ target : Fin K.n,
            t₁ = fc1iMapTet4 (fc1iRepVert target) p₁ ∧
            t₂ = fc1iMapTet4 (fc1iRepVert target) p₂ := by
          rcases hCases₁ with rfl | rfl <;> rcases hCases₂ with rfl | rfl
          · exact ⟨b, rfl, rfl⟩
          · exact absurd (hNoOpp p₁ p₂ hp₁ hp₂ hab₁ hab₂ hxyz_sub₁ hxyz_sub₂) hp
          · exact absurd (hNoOpp p₂ p₁ hp₂ hp₁ hab₂ hab₁ hxyz_sub₂ hxyz_sub₁).symm hp
          · exact ⟨a, rfl, rfl⟩
        rcases hCommonTarget with ⟨target, rfl, rfl⟩
        let pre : Fin (K.n + 1) → Fin K.n := Fin.lastCases target id
        have hRepPre : ∀ w' : Fin (K.n + 1),
            w' ∈ (zhTetFinset p₁).image (fc1iRepVert target) →
            fc1iRepVert target (pre w') = w' := by
          intro w'
          refine Fin.lastCases ?_ (fun u => ?_) w'
          · intro _
            simp [pre, fc1iRepVert]
          · intro hu_img
            have hne : u ≠ target := ((hCastMemRepIff _ target u).mp hu_img).2
            simp [pre, fc1iRepVert, hne]
        have hx_img : x ∈ (zhTetFinset p₁).image (fc1iRepVert target) := by
          rw [← hMapFinset]; exact hxyz_sub₁ (by simp)
        have hy_img : y ∈ (zhTetFinset p₁).image (fc1iRepVert target) := by
          rw [← hMapFinset]; exact hxyz_sub₁ (by simp)
        have hz_img : z ∈ (zhTetFinset p₁).image (fc1iRepVert target) := by
          rw [← hMapFinset]; exact hxyz_sub₁ (by simp)
        have hx_eq : x = fc1iRepVert target (pre x) := (hRepPre x hx_img).symm
        have hy_eq : y = fc1iRepVert target (pre y) := (hRepPre y hy_img).symm
        have hz_eq : z = fc1iRepVert target (pre z) := (hRepPre z hz_img).symm
        rw [hx_eq, hy_eq, hz_eq, hMapOri (fc1iRepVert target) (hInjRep target)] at hO₁ hO₂
        exact hOrientK p₁ hp₁ p₂ hp₂ hp (pre x) (pre y) (pre z) ⟨hO₁, hO₂⟩
      · have hx_ne : x ≠ m := fun hEq => hm_xyz (by simp [hEq])
        have hy_ne : y ≠ m := fun hEq => hm_xyz (by simp [hEq])
        have hz_ne : z ≠ m := fun hEq => hm_xyz (by simp [hEq])
        have hExCast : ∀ w' : Fin (K.n + 1), w' ≠ m → ∃ u : Fin K.n, w' = Fin.castSucc u := by
          intro w'
          refine Fin.lastCases ?_ (fun u _ => ⟨u, rfl⟩) w'
          intro hne; exact absurd rfl hne
        rcases hExCast x hx_ne with ⟨x₀, rfl⟩
        rcases hExCast y hy_ne with ⟨y₀, rfl⟩
        rcases hExCast z hz_ne with ⟨z₀, rfl⟩
        have hPullCast : ∀ (p : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
            (τ : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
            τ ∈ emit p →
            ({Fin.castSucc x₀, Fin.castSucc y₀, Fin.castSucc z₀} : Finset (Fin (K.n + 1))) ⊆
              zhTetFinset τ →
            zhTetHasOrientedFace τ (Fin.castSucc x₀) (Fin.castSucc y₀) (Fin.castSucc z₀) = true →
            zhTetHasOrientedFace p x₀ y₀ z₀ = true := by
          intro p τ hτ hsub hOri
          by_cases h_ab : a ∈ zhTetFinset p ∧ b ∈ zhTetFinset p
          · simp only [emit, h_ab, and_self, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hτ
            have hForTarget : ∀ target : Fin K.n,
                ({Fin.castSucc x₀, Fin.castSucc y₀, Fin.castSucc z₀} : Finset (Fin (K.n + 1))) ⊆
                  zhTetFinset (fc1iMapTet4 (fc1iRepVert target) p) →
                zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert target) p)
                  (Fin.castSucc x₀) (Fin.castSucc y₀) (Fin.castSucc z₀) = true →
                zhTetHasOrientedFace p x₀ y₀ z₀ = true := by
              intro target hsub_t hOri_t
              rw [hMapFinset] at hsub_t
              have hx_t : fc1iRepVert target x₀ = Fin.castSucc x₀ := by
                have hne := ((hCastMemRepIff _ target x₀).mp (hsub_t (by simp))).2
                simp [fc1iRepVert, hne]
              have hy_t : fc1iRepVert target y₀ = Fin.castSucc y₀ := by
                have hne := ((hCastMemRepIff _ target y₀).mp (hsub_t (by simp))).2
                simp [fc1iRepVert, hne]
              have hz_t : fc1iRepVert target z₀ = Fin.castSucc z₀ := by
                have hne := ((hCastMemRepIff _ target z₀).mp (hsub_t (by simp))).2
                simp [fc1iRepVert, hne]
              rw [← hx_t, ← hy_t, ← hz_t, hMapOri (fc1iRepVert target) (hInjRep target)] at hOri_t
              exact hOri_t
            rcases hτ with rfl | rfl
            · exact hForTarget b hsub hOri
            · exact hForTarget a hsub hOri
          · simp only [emit, h_ab, ↓reduceIte, List.mem_singleton] at hτ
            rcases hτ with rfl
            rw [hMapOri Fin.castSucc (Fin.castSucc_injective K.n)] at hOri
            exact hOri
        have hOp₁ := hPullCast p₁ t₁ ht₁_emit hxyz_sub₁ hO₁
        have hOp₂ := hPullCast p₂ t₂ ht₂_emit hxyz_sub₂ hO₂
        exact hOrientK p₁ hp₁ p₂ hp₂ hp x₀ y₀ z₀ ⟨hOp₁, hOp₂⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hBdryIff⟩

