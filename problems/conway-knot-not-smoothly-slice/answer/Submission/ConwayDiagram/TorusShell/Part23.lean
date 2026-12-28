import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_model_torus_slit_bdry_cube_chart : PAOrientedToolkitProp →
    ∀ (r_bdry c η₀ ε_rad : ℝ) (is_inner : Bool) (u_star : R3),
      r_bdry ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < η₀ →
      η₀ ≤ 1 / 1024 →
      0 < ε_rad →
      plTorusDist u_star = r_bdry →
      (u_star 0 ≤ 0 ∨ η₀ ≤ |u_star 1 - c|) →
      ∃ φ_mod : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) φ_mod ∧
        Set.InjOn φ_mod (closedCube3 1) ∧
        φ_mod 0 = u_star ∧
        (∀ x ∈ closedCube3 1, ‖φ_mod x - u_star‖ < ε_rad) ∧
        {x : R3 | x ∈ closedCube3 1 ∧
          (if is_inner then r_bdry ≤ plTorusDist (φ_mod x) else plTorusDist (φ_mod x) ≤ r_bdry) ∧
          ((φ_mod x) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod x) 1 - c|)} =
          {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
by
  intro hTK r_bdry c η₀ ε_rad is_inner u_star hr_Ioo hc_Ioo hη₀_pos hη₀_le hε_pos hu_dist hu_slit
  classical

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hMk0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a := by
    intro a b d; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b := by
    intro a b d; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d := by
    intro a b d; simp [BraidClosure.mkR3]

  have hVec0 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 0 = a := by
    intro a b d; simp
  have hVec1 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 1 = b := by
    intro a b d; simp
  have hVec2 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 2 = d := by
    intro a b d; simp

  have hInner3 : ∀ p x : R3, inner ℝ p x = p 0 * x 0 + p 1 * x 1 + p 2 * x 2 := by
    intro p x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have hNorm_le_two_mul : ∀ (v : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |v i| ≤ B) → ‖v‖ ≤ 2 * B := by
    intro v B hB hv
    have hsq : ∀ i : Fin 3, |v i| ^ 2 ≤ B ^ 2 := by
      intro i
      have hi := hv i
      have h0 : 0 ≤ |v i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, ‖v.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖v.ofLp 0‖ ^ 2 = |v 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖v.ofLp 1‖ ^ 2 = |v 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖v.ofLp 2‖ ^ 2 = |v 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith

  have hPA_univ_aff : ∀ B : R3 →ᵃ[ℝ] R3, IsPiecewiseAffineMapOn Set.univ B := by
    intro B
    refine ⟨B.continuous_of_finiteDimensional.continuousOn, [([] : PolyCell3)], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rw [List.mem_singleton.mp hH]
        have hUniv : polyCellSet ([] : PolyCell3) = Set.univ := by
          ext x; simp [polyCellSet]
        rw [hUniv, interior_univ]
        exact ⟨0, trivial⟩
      · intro i j hij
        exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; simp at *)) hij
      · ext x
        simp [polyCellSet]
    · intro H _
      exact ⟨B, Set.eqOn_refl B _⟩

  have hPA_cube_id : IsPiecewiseAffineMapOn (closedCube3 1) (fun x => x) := by
    let H_cube : PolyCell3 :=
      boxPolyCell (BraidClosure.mkR3 (-1) (-1) (-1)) (BraidClosure.mkR3 1 1 1)
    have hSet_cube : polyCellSet H_cube = closedCube3 1 := by
      ext x
      simp only [H_cube, boxPolyCell, polyCellSet, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInner3, hMk0, hMk1, hMk2]
      constructor
      · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
        fin_cases i
        · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro hx
        have h0 := abs_le.mp (hx 0)
        have h1 := abs_le.mp (hx 1)
        have h2 := abs_le.mp (hx 2)
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨continuousOn_id, [H_cube], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rw [List.mem_singleton.mp hH, hSet_cube]
        have hOpen1 : IsOpen (openCube3 1) := by
          have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
            ext x; simp [openCube3]
          rw [hEq]
          exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
        have hSub1 : openCube3 1 ⊆ interior (closedCube3 1) :=
          interior_maximal (fun _ hx i => le_of_lt (hx i)) hOpen1
        exact ⟨0, hSub1 (fun i => by simp)⟩
      · intro i j hij
        exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; simp at *)) hij
      · ext x
        simp [hSet_cube]
    · intro H _
      exact ⟨AffineMap.id ℝ R3, fun x _ => rfl⟩

  
  let IsSign : ℝ → Prop := fun s => s = 1 ∨ s = -1

  have hSign_sq : ∀ {s : ℝ}, IsSign s → s * s = 1 := by
    rintro s (rfl | rfl) <;> norm_num
  have hSign_ne : ∀ {s : ℝ}, IsSign s → s ≠ 0 := by
    rintro s (rfl | rfl) <;> norm_num
  have hSign_abs : ∀ {s : ℝ}, IsSign s → |s| = 1 := by
    rintro s (rfl | rfl) <;> norm_num
  have hSign_neg : ∀ {s : ℝ}, IsSign s → IsSign (-s) := by
    rintro s (rfl | rfl)
    · exact Or.inr rfl
    · left; norm_num
  have hSign_mul : ∀ {s t : ℝ}, IsSign s → IsSign t → IsSign (s * t) := by
    rintro s t (rfl | rfl) (rfl | rfl)
    · left; norm_num
    · right; norm_num
    · right; norm_num
    · left; norm_num
  have hSign_cancel : ∀ {s : ℝ} (a : ℝ), IsSign s → s * (s * a) = a := by
    intro s a hs
    rw [← mul_assoc, hSign_sq hs, one_mul]

  have hVec_sign : ∀ {a b d : ℝ}, IsSign a → IsSign b → IsSign d →
      ∀ i : Fin 3, IsSign ((![a, b, d] : Fin 3 → ℝ) i) := by
    intro a b d ha hb hd i
    fin_cases i
    · change IsSign a; exact ha
    · change IsSign b; exact hb
    · change IsSign d; exact hd

  have hSignMaxEqMin : ∀ {s : ℝ}, IsSign s → ∀ a b : ℝ,
      s * max a b = (-s) * min ((-s) * (s * a)) ((-s) * (s * b)) := by
    rintro s (rfl | rfl) a b <;>
      cases' le_total a b with hab hab <;>
      simp [hab]

  have hMaxSub : ∀ t : ℝ, max t 0 - max (-t) 0 = t := by
    intro t
    cases' le_total t 0 with ht ht
    · have h1 : max t 0 = 0 := max_eq_right ht
      have h2 : max (-t) 0 = -t := max_eq_left (by linarith)
      linarith
    · have h1 : max t 0 = t := max_eq_left ht
      have h2 : max (-t) 0 = 0 := max_eq_right (by linarith)
      linarith

  have hMinMax : ∀ t : ℝ, min (max t 0) (max (-t) 0) = 0 := by
    intro t
    cases' le_total t 0 with ht ht
    · rw [max_eq_right ht, max_eq_left (by linarith)]
      exact min_eq_left (by linarith)
    · rw [max_eq_left ht, max_eq_right (by linarith)]
      exact min_eq_right ht

  have hAddMin : ∀ A B C : ℝ, min (A + B) (A + C) = A + min B C := by
    intro A B C
    cases' le_total B C with h h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]

  let T_A : ℝ → R3 → R3 := fun s x =>
    BraidClosure.mkR3 (x 0) (x 2 + s * max (s * x 1) 0) (x 2 + s * max (-(s * x 1)) 0)
  let T_A_inv : ℝ → R3 → R3 := fun s z =>
    BraidClosure.mkR3 (z 0) (z 1 - z 2) (s * min (s * z 1) (s * z 2))

  have hTA_left : ∀ {s : ℝ}, IsSign s → ∀ x : R3, T_A_inv s (T_A s x) = x := by
    intro s hs x
    ext i
    fin_cases i
    · change (T_A_inv s (T_A s x)) 0 = x 0
      simp only [T_A_inv, T_A, hMk0]
    · change (T_A_inv s (T_A s x)) 1 = x 1
      simp only [T_A_inv, T_A, hMk1, hMk2]
      calc (x 2 + s * max (s * x 1) 0) - (x 2 + s * max (-(s * x 1)) 0)
          = s * (max (s * x 1) 0 - max (-(s * x 1)) 0) := by ring
        _ = s * (s * x 1) := by rw [hMaxSub]
        _ = x 1 := hSign_cancel (x 1) hs
    · change (T_A_inv s (T_A s x)) 2 = x 2
      simp only [T_A_inv, T_A, hMk1, hMk2]
      have he1 : s * (x 2 + s * max (s * x 1) 0) = s * x 2 + max (s * x 1) 0 := by
        calc s * (x 2 + s * max (s * x 1) 0)
            = s * x 2 + (s * s) * max (s * x 1) 0 := by ring
          _ = s * x 2 + max (s * x 1) 0 := by rw [hSign_sq hs, one_mul]
      have he2 : s * (x 2 + s * max (-(s * x 1)) 0) = s * x 2 + max (-(s * x 1)) 0 := by
        calc s * (x 2 + s * max (-(s * x 1)) 0)
            = s * x 2 + (s * s) * max (-(s * x 1)) 0 := by ring
          _ = s * x 2 + max (-(s * x 1)) 0 := by rw [hSign_sq hs, one_mul]
      rw [he1, he2, hAddMin, hMinMax, add_zero, hSign_cancel (x 2) hs]

  have hTA_inj : ∀ {s : ℝ}, IsSign s → Function.Injective (T_A s) :=
    fun hs => Function.LeftInverse.injective (hTA_left hs)

  have hTA_lvl : ∀ {s : ℝ}, IsSign s → ∀ x : R3,
      s * min (s * (T_A s x) 1) (s * (T_A s x) 2) = x 2 := by
    intro s hs x
    have h := congr_arg (fun v : R3 => v 2) (hTA_left hs x)
    simpa only [T_A_inv, hMk2] using h

  have hTA_zero : ∀ s : ℝ, T_A s 0 = 0 := by
    intro s
    ext i
    fin_cases i <;> simp [T_A, BraidClosure.mkR3]

  have hTA_bound : ∀ {s : ℝ}, IsSign s → ∀ x : R3,
      |(T_A s x) 0| = |x 0| ∧
      |(T_A s x) 1| ≤ |x 2| + |x 1| ∧
      |(T_A s x) 2| ≤ |x 2| + |x 1| := by
    intro s hs x
    have habs_s : |s| = 1 := hSign_abs hs
    have hmax_le_abs : ∀ t : ℝ, |max t 0| ≤ |t| := by
      intro t
      cases' le_total t 0 with ht ht
      · rw [max_eq_right ht, abs_zero]; exact abs_nonneg t
      · rw [max_eq_left ht]
    refine ⟨by simp only [T_A, hMk0], ?_, ?_⟩
    · simp only [T_A, hMk1]
      have hm := hmax_le_abs (s * x 1)
      calc |x 2 + s * max (s * x 1) 0|
          ≤ |x 2| + |s * max (s * x 1) 0| := abs_add_le _ _
        _ = |x 2| + |max (s * x 1) 0| := by rw [abs_mul, habs_s, one_mul]
        _ ≤ |x 2| + |s * x 1| := by linarith
        _ = |x 2| + |x 1| := by rw [abs_mul, habs_s, one_mul]
    · simp only [T_A, hMk2]
      have hm := hmax_le_abs (-(s * x 1))
      calc |x 2 + s * max (-(s * x 1)) 0|
          ≤ |x 2| + |s * max (-(s * x 1)) 0| := abs_add_le _ _
        _ = |x 2| + |max (-(s * x 1)) 0| := by rw [abs_mul, habs_s, one_mul]
        _ ≤ |x 2| + |-(s * x 1)| := by linarith
        _ = |x 2| + |x 1| := by rw [abs_neg, abs_mul, habs_s, one_mul]

  have hPA_TA : ∀ {s : ℝ}, IsSign s → IsPiecewiseAffineMapOn Set.univ (T_A s) := by
    intro s hs
    have hCont : Continuous (T_A s) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [T_A, BraidClosure.mkR3]
      · exact hCont_coord 0
      · exact (hCont_coord 2).add
          (continuous_const.mul ((continuous_const.mul (hCont_coord 1)).max continuous_const))
      · exact (hCont_coord 2).add
          (continuous_const.mul ((continuous_const.mul (hCont_coord 1)).neg.max continuous_const))
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    have he₁_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = ∑ i : Fin 3, ‖e₁.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₁
      rw [Fin.sum_univ_three] at hsq
      have h0 : ‖e₁.ofLp 0‖ ^ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
      have h1 : ‖e₁.ofLp 1‖ ^ 2 = 1 := by simp [e₁, BraidClosure.mkR3]
      have h2 : ‖e₁.ofLp 2‖ ^ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
      have hnn : 0 ≤ ‖e₁‖ := norm_nonneg e₁
      nlinarith
    let H_le : PolyCell3 := [(e₁, 0)]
    let H_ge : PolyCell3 := [(-e₁, 0)]
    have hSet_le : polyCellSet H_le = {x : R3 | x 1 ≤ 0} := by
      ext x
      simp only [H_le, e₁, polyCellSet, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq, hInner3, hMk0, hMk1, hMk2]
      constructor <;> intro h <;> linarith
    have hSet_ge : polyCellSet H_ge = {x : R3 | 0 ≤ x 1} := by
      ext x
      simp only [H_ge, e₁, polyCellSet, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq, hInner3,
        PiLp.neg_apply, hMk0, hMk1, hMk2]
      constructor <;> intro h <;> linarith
    have hInt_le : (interior (polyCellSet H_le)).Nonempty := by
      rw [hSet_le]
      have hSub : {x : R3 | x 1 < 0} ⊆ interior {x : R3 | x 1 ≤ 0} :=
        interior_maximal (fun x (hx : x 1 < 0) => show x 1 ≤ 0 from le_of_lt hx)
          (isOpen_lt (hCont_coord 1) continuous_const)
      refine ⟨-e₁, hSub ?_⟩
      change (-e₁) 1 < 0
      simp [e₁, BraidClosure.mkR3]
    have hInt_ge : (interior (polyCellSet H_ge)).Nonempty := by
      rw [hSet_ge]
      have hSub : {x : R3 | 0 < x 1} ⊆ interior {x : R3 | 0 ≤ x 1} :=
        interior_maximal (fun x (hx : 0 < x 1) => show 0 ≤ x 1 from le_of_lt hx)
          (isOpen_lt continuous_const (hCont_coord 1))
      refine ⟨e₁, hSub ?_⟩
      change 0 < e₁ 1
      simp [e₁, BraidClosure.mkR3]
    have hDisj_le_ge : Disjoint (interior (polyCellSet H_le)) (interior (polyCellSet H_ge)) := by
      rw [Set.disjoint_left]
      intro x hx_le hx_ge
      have hx_ge' : 0 ≤ x 1 := by
        have := interior_subset hx_ge
        rwa [hSet_ge] at this
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_le
      let y : R3 := x + (r / 2) • e₁
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = (r / 2) • e₁ := by simp [y]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), he₁_norm, mul_one]
        linarith
      have hy_le : y 1 ≤ 0 := by
        have := interior_subset (hBall hy_ball)
        rwa [hSet_le] at this
      have hy1 : y 1 = x 1 + r / 2 := by
        simp [y, e₁, BraidClosure.mkR3]
      linarith
    let M₁ : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => BraidClosure.mkR3 (x 0) (x 2) (x 2 - x 1)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]; ring
    }
    let M₂ : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => BraidClosure.mkR3 (x 0) (x 2 + x 1) (x 2)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]; ring
    }
    refine ⟨hCont.continuousOn, [H_le, H_ge], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl
        · exact hInt_le
        · exact hInt_ge
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hDisj_le_ge
        · exact hDisj_le_ge.symm
        · exact absurd rfl hij
      · ext x
        simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
        rcases le_total (x 1) 0 with h | h
        · exact ⟨H_le, List.mem_cons_self, by rwa [hSet_le]⟩
        · exact ⟨H_ge, List.mem_cons_of_mem _ List.mem_cons_self, by rwa [hSet_ge]⟩
    · intro H hH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hs with rfl | rfl <;> rcases hH with rfl | rfl
      · refine ⟨M₁.toAffineMap, fun x hx => ?_⟩
        rw [hSet_le] at hx
        have hx1 : x 1 ≤ 0 := hx
        ext i; fin_cases i <;>
          simp [T_A, M₁, BraidClosure.mkR3, max_eq_right hx1, max_eq_left (show 0 ≤ -x 1 by linarith)];
        ring
      · refine ⟨M₂.toAffineMap, fun x hx => ?_⟩
        rw [hSet_ge] at hx
        have hx1 : 0 ≤ x 1 := hx
        ext i; fin_cases i <;>
          simp [T_A, M₂, BraidClosure.mkR3, max_eq_left hx1, max_eq_right (show -x 1 ≤ 0 by linarith)]
      · refine ⟨M₂.toAffineMap, fun x hx => ?_⟩
        rw [hSet_le] at hx
        have hx1 : x 1 ≤ 0 := hx
        ext i; fin_cases i <;>
          simp [T_A, M₂, BraidClosure.mkR3, max_eq_left (show 0 ≤ -x 1 by linarith), max_eq_right hx1]
      · refine ⟨M₁.toAffineMap, fun x hx => ?_⟩
        rw [hSet_ge] at hx
        have hx1 : 0 ≤ x 1 := hx
        ext i; fin_cases i <;>
          simp [T_A, M₁, BraidClosure.mkR3, max_eq_right (show -x 1 ≤ 0 by linarith), max_eq_left hx1];
        ring

  
  let swap01 : R3 →ₗ[ℝ] R3 := {
    toFun := fun x => BraidClosure.mkR3 (x 1) (x 0) (x 2)
    map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  }
  have hSwap_inv : ∀ x : R3, swap01 (swap01 x) = x := by
    intro x; ext i; fin_cases i <;> simp [swap01, BraidClosure.mkR3]
  have hSwap_inj : Function.Injective swap01 := Function.LeftInverse.injective hSwap_inv
  have hPA_swap : IsPiecewiseAffineMapOn Set.univ swap01 := hPA_univ_aff swap01.toAffineMap

  let Θ₀ : R3 → R3 := fun x => x
  let Θ₁ : ℝ → R3 → R3 := fun s₁ x => T_A s₁ x
  let Θ₂ : ℝ → ℝ → R3 → R3 := fun s_out s_in x => T_A s_in (swap01 (T_A s_out x))

  have hΘ₀_PA : IsPiecewiseAffineMapOn (closedCube3 1) Θ₀ := hPA_cube_id
  have hΘ₀_inj : Function.Injective Θ₀ := Function.injective_id
  have hΘ₀_zero : Θ₀ 0 = 0 := rfl
  have hΘ₀_bd : ∀ x ∈ closedCube3 1, ∀ j : Fin 3, |Θ₀ x j| ≤ 3 :=
    fun x hx j => le_trans (hx j) (by norm_num)

  have hΘ₁_PA : ∀ {s₁ : ℝ}, IsSign s₁ → IsPiecewiseAffineMapOn (closedCube3 1) (Θ₁ s₁) :=
    fun hs₁ => hTK.1 (closedCube3 1) Set.univ Θ₀ (T_A _) hPA_cube_id (Set.mapsTo_univ _ _) (hPA_TA hs₁)
  have hΘ₁_inj : ∀ {s₁ : ℝ}, IsSign s₁ → Function.Injective (Θ₁ s₁) :=
    fun hs₁ => hTA_inj hs₁
  have hΘ₁_zero : ∀ s₁ : ℝ, Θ₁ s₁ 0 = 0 := hTA_zero
  have hΘ₁_bd : ∀ {s₁ : ℝ}, IsSign s₁ → ∀ x ∈ closedCube3 1, ∀ j : Fin 3, |Θ₁ s₁ x j| ≤ 3 := by
    intro s₁ hs₁ x hx j
    obtain ⟨hb0, hb1, hb2⟩ := hTA_bound hs₁ x
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    fin_cases j
    · change |(T_A s₁ x) 0| ≤ 3; linarith
    · change |(T_A s₁ x) 1| ≤ 3; linarith
    · change |(T_A s₁ x) 2| ≤ 3; linarith

  have hΘ₂_PA : ∀ {s_out s_in : ℝ}, IsSign s_out → IsSign s_in →
      IsPiecewiseAffineMapOn (closedCube3 1) (Θ₂ s_out s_in) := by
    intro s_out s_in hs_out hs_in
    have hStep1 : IsPiecewiseAffineMapOn (closedCube3 1) (fun x => swap01 (Θ₁ s_out x)) :=
      hTK.1 (closedCube3 1) Set.univ (Θ₁ s_out) swap01 (hΘ₁_PA hs_out) (Set.mapsTo_univ _ _) hPA_swap
    exact hTK.1 (closedCube3 1) Set.univ (fun x => swap01 (Θ₁ s_out x)) (T_A s_in)
      hStep1 (Set.mapsTo_univ _ _) (hPA_TA hs_in)

  have hΘ₂_inj : ∀ {s_out s_in : ℝ}, IsSign s_out → IsSign s_in →
      Function.Injective (Θ₂ s_out s_in) :=
    fun hs_out hs_in => (hTA_inj hs_in).comp (hSwap_inj.comp (hTA_inj hs_out))

  have hΘ₂_zero : ∀ s_out s_in : ℝ, Θ₂ s_out s_in 0 = 0 := by
    intro s_out s_in
    dsimp only [Θ₂]
    rw [hTA_zero, map_zero, hTA_zero]

  have hΘ₂_bd : ∀ {s_out s_in : ℝ}, IsSign s_out → IsSign s_in →
      ∀ x ∈ closedCube3 1, ∀ j : Fin 3, |Θ₂ s_out s_in x j| ≤ 3 := by
    intro s_out s_in hs_out hs_in x hx j
    obtain ⟨hy0, hy1, hy2⟩ := hTA_bound hs_out x
    let w : R3 := swap01 (T_A s_out x)
    obtain ⟨hz0, hz1, hz2⟩ := hTA_bound hs_in w
    have hw0 : w 0 = (T_A s_out x) 1 := by simp [w, swap01, hMk0]
    have hw1 : w 1 = (T_A s_out x) 0 := by simp [w, swap01, hMk1]
    have hw2 : w 2 = (T_A s_out x) 2 := by simp [w, swap01, hMk2]
    rw [hw0] at hz0
    rw [hw2, hw1] at hz1 hz2
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    fin_cases j
    · change |(T_A s_in w) 0| ≤ 3; linarith
    · change |(T_A s_in w) 1| ≤ 3; linarith
    · change |(T_A s_in w) 2| ≤ 3; linarith

  have hΘ₂_lvl : ∀ {s_out s_in : ℝ}, IsSign s_out → IsSign s_in → ∀ x : R3,
      let z := Θ₂ s_out s_in x
      s_out * min (s_out * z 0) (s_out * (s_in * min (s_in * z 1) (s_in * z 2))) = x 2 := by
    intro s_out s_in hs_out hs_in x
    dsimp only [Θ₂]
    let y : R3 := T_A s_out x
    have hz0 : (T_A s_in (swap01 y)) 0 = y 1 := by
      simp [T_A, swap01, hMk0]
    have hzin : s_in * min (s_in * (T_A s_in (swap01 y)) 1) (s_in * (T_A s_in (swap01 y)) 2) = y 2 := by
      rw [hTA_lvl hs_in (swap01 y)]
      simp [swap01, hMk2]
    change s_out * min (s_out * (T_A s_in (swap01 y)) 0)
      (s_out * (s_in * min (s_in * (T_A s_in (swap01 y)) 1) (s_in * (T_A s_in (swap01 y)) 2))) = x 2
    rw [hz0, hzin]
    exact hTA_lvl hs_out x

  let linEmbed : ℝ → Equiv.Perm (Fin 3) → (Fin 3 → ℝ) → (R3 →ₗ[ℝ] R3) :=
    fun α π τ => {
      toFun := fun z => BraidClosure.mkR3
        (α * τ 0 * z (π 0))
        (α * τ 1 * z (π 1))
        (α * τ 2 * z (π 2))
      map_add' := fun z₁ z₂ => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun r z => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    }

  have hLin_apply : ∀ (α : ℝ) (π : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) (z : R3) (i : Fin 3),
      (linEmbed α π τ z) i = α * τ i * z (π i) := by
    intro α π τ z i
    fin_cases i <;> simp [linEmbed, BraidClosure.mkR3]

  let affEmbed : ℝ → Equiv.Perm (Fin 3) → (Fin 3 → ℝ) → (R3 →ᵃ[ℝ] R3) :=
    fun α π τ => (linEmbed α π τ).toAffineMap + AffineMap.const ℝ R3 u_star

  have hAff_eq : ∀ (α : ℝ) (π : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) (z : R3),
      affEmbed α π τ z = u_star + linEmbed α π τ z := by
    intro α π τ z
    change linEmbed α π τ z + u_star = u_star + linEmbed α π τ z
    exact add_comm _ _

  have hAff_sub : ∀ (α : ℝ) (π : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) (z : R3),
      affEmbed α π τ z - u_star = linEmbed α π τ z := by
    intro α π τ z
    change linEmbed α π τ z + u_star - u_star = linEmbed α π τ z
    exact add_sub_cancel_right _ _

  have hAff_zero : ∀ (α : ℝ) (π : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ),
      affEmbed α π τ 0 = u_star := by
    intro α π τ
    change linEmbed α π τ 0 + u_star = u_star
    rw [map_zero, zero_add]

  have hAff_inj : ∀ {α : ℝ} {π : Equiv.Perm (Fin 3)} {τ : Fin 3 → ℝ},
      0 < α → (∀ i : Fin 3, IsSign (τ i)) → Function.Injective (affEmbed α π τ) := by
    intro α π τ hα hτ z₁ z₂ hEq
    have hLinEq : linEmbed α π τ z₁ = linEmbed α π τ z₂ := by
      calc linEmbed α π τ z₁ = affEmbed α π τ z₁ - u_star := (hAff_sub α π τ z₁).symm
        _ = affEmbed α π τ z₂ - u_star := by rw [hEq]
        _ = linEmbed α π τ z₂ := hAff_sub α π τ z₂
    ext j
    let i : Fin 3 := π.symm j
    have hi : (linEmbed α π τ z₁) i = (linEmbed α π τ z₂) i :=
      congr_arg (fun v : R3 => v i) hLinEq
    rw [hLin_apply, hLin_apply, π.apply_symm_apply j] at hi
    have hne : α * τ i ≠ 0 := mul_ne_zero (ne_of_gt hα) (hSign_ne (hτ i))
    exact mul_left_cancel₀ hne hi

  have hLin_recover : ∀ (α : ℝ) (π : Equiv.Perm (Fin 3)) {τ : Fin 3 → ℝ},
      (∀ i : Fin 3, IsSign (τ i)) → ∀ (z : R3) (k : Fin 3),
      τ (π.symm k) * (linEmbed α π τ z) (π.symm k) = α * z k := by
    intro α π τ hτ z k
    rw [hLin_apply, π.apply_symm_apply k]
    calc τ (π.symm k) * (α * τ (π.symm k) * z k)
        = α * (τ (π.symm k) * τ (π.symm k)) * z k := by ring
      _ = α * z k := by rw [hSign_sq (hτ (π.symm k)), mul_one]

  let InModel : R3 → Prop := fun v =>
    (if is_inner then r_bdry ≤ plTorusDist v else plTorusDist v ≤ r_bdry) ∧
    (v 0 ≤ 0 ∨ η₀ ≤ |v 1 - c|)

  have hScaleMin : ∀ {α : ℝ}, 0 < α → ∀ (s : ℝ) (a b : ℝ),
      s * min (s * (α * a)) (s * (α * b)) = α * (s * min (s * a) (s * b)) := by
    intro α hα s a b
    have hα0 : 0 ≤ α := le_of_lt hα
    rw [show s * (α * a) = α * (s * a) by ring,
        show s * (α * b) = α * (s * b) by ring,
        ← mul_min_of_nonneg _ _ hα0]
    ring

  have hMasterChart : ∀ (Θ : R3 → R3) (δ_safe : ℝ) (π : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ),
      IsPiecewiseAffineMapOn (closedCube3 1) Θ →
      Function.Injective Θ →
      Θ 0 = 0 →
      (∀ x ∈ closedCube3 1, ∀ j : Fin 3, |Θ x j| ≤ 3) →
      0 < δ_safe →
      δ_safe ≤ ε_rad →
      (∀ i : Fin 3, IsSign (τ i)) →
      (∀ x ∈ closedCube3 1, InModel (affEmbed (δ_safe / 8) π τ (Θ x)) ↔ 0 ≤ x 2) →
      ∃ φ_mod : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) φ_mod ∧
        Set.InjOn φ_mod (closedCube3 1) ∧
        φ_mod 0 = u_star ∧
        (∀ x ∈ closedCube3 1, ‖φ_mod x - u_star‖ < ε_rad) ∧
        {x : R3 | x ∈ closedCube3 1 ∧
          (if is_inner then r_bdry ≤ plTorusDist (φ_mod x) else plTorusDist (φ_mod x) ≤ r_bdry) ∧
          ((φ_mod x) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod x) 1 - c|)} =
          {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    intro Θ δ_safe π τ hPA_Θ hInj_Θ h0_Θ hBd_Θ hδ_pos hδ_le_ε hτ hEquiv
    let α : ℝ := δ_safe / 8
    have hα_pos : 0 < α := by dsimp [α]; linarith
    let φ_mod : R3 → R3 := fun x => affEmbed α π τ (Θ x)
    refine ⟨φ_mod, ?_, ?_, ?_, ?_, ?_⟩
    · exact hTK.1 (closedCube3 1) Set.univ Θ (affEmbed α π τ)
        hPA_Θ (Set.mapsTo_univ _ _) (hPA_univ_aff _)
    · exact ((hAff_inj hα_pos hτ).comp hInj_Θ).injOn
    · dsimp only [φ_mod]
      rw [h0_Θ, hAff_zero]
    · intro x hx
      dsimp only [φ_mod]
      rw [hAff_sub]
      have hcoord : ∀ i : Fin 3, |(linEmbed α π τ (Θ x)) i| ≤ 3 * α := by
        intro i
        rw [hLin_apply, abs_mul, abs_mul, abs_of_pos hα_pos, hSign_abs (hτ i), mul_one]
        have hbj : |Θ x (π i)| ≤ 3 := hBd_Θ x hx (π i)
        nlinarith
      have hnorm : ‖linEmbed α π τ (Θ x)‖ ≤ 2 * (3 * α) :=
        hNorm_le_two_mul _ (3 * α) (by linarith) hcoord
      dsimp only [α] at hnorm
      linarith
    · ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, h1, h2⟩
        exact ⟨hx, (hEquiv x hx).mp ⟨h1, h2⟩⟩
      · rintro ⟨hx, hx2⟩
        have hm := (hEquiv x hx).mpr hx2
        exact ⟨hx, hm.1, hm.2⟩

  have hFinish0 : ∀ (δ_safe : ℝ) (π : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ),
      0 < δ_safe →
      δ_safe ≤ ε_rad →
      (∀ i : Fin 3, IsSign (τ i)) →
      (∀ dv : R3, (∀ i : Fin 3, |dv i| < δ_safe) →
        (InModel (u_star + dv) ↔ 0 ≤ τ (π.symm 2) * dv (π.symm 2))) →
      ∃ φ_mod : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) φ_mod ∧
        Set.InjOn φ_mod (closedCube3 1) ∧
        φ_mod 0 = u_star ∧
        (∀ x ∈ closedCube3 1, ‖φ_mod x - u_star‖ < ε_rad) ∧
        {x : R3 | x ∈ closedCube3 1 ∧
          (if is_inner then r_bdry ≤ plTorusDist (φ_mod x) else plTorusDist (φ_mod x) ≤ r_bdry) ∧
          ((φ_mod x) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod x) 1 - c|)} =
          {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    intro δ_safe π τ hδ_pos hδ_le_ε hτ hLocal
    refine hMasterChart Θ₀ δ_safe π τ hΘ₀_PA hΘ₀_inj hΘ₀_zero hΘ₀_bd hδ_pos hδ_le_ε hτ ?_
    intro x hx
    let α : ℝ := δ_safe / 8
    have hα_pos : 0 < α := by dsimp [α]; linarith
    let dv : R3 := linEmbed α π τ (Θ₀ x)
    have hdv_lt : ∀ i : Fin 3, |dv i| < δ_safe := by
      intro i
      dsimp only [dv]
      rw [hLin_apply, abs_mul, abs_mul, abs_of_pos hα_pos, hSign_abs (hτ i), mul_one]
      have hbj := hΘ₀_bd x hx (π i)
      dsimp only [α] at *
      nlinarith
    rw [hAff_eq, hLocal dv hdv_lt]
    dsimp only [dv, Θ₀]
    rw [hLin_recover α π hτ x 2]
    exact mul_nonneg_iff_of_pos_left hα_pos

  have hFinish1 : ∀ (δ_safe s₁ : ℝ) (π : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ),
      0 < δ_safe →
      δ_safe ≤ ε_rad →
      IsSign s₁ →
      (∀ i : Fin 3, IsSign (τ i)) →
      (∀ dv : R3, (∀ i : Fin 3, |dv i| < δ_safe) →
        (InModel (u_star + dv) ↔
          0 ≤ s₁ * min (s₁ * (τ (π.symm 1) * dv (π.symm 1)))
                       (s₁ * (τ (π.symm 2) * dv (π.symm 2))))) →
      ∃ φ_mod : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) φ_mod ∧
        Set.InjOn φ_mod (closedCube3 1) ∧
        φ_mod 0 = u_star ∧
        (∀ x ∈ closedCube3 1, ‖φ_mod x - u_star‖ < ε_rad) ∧
        {x : R3 | x ∈ closedCube3 1 ∧
          (if is_inner then r_bdry ≤ plTorusDist (φ_mod x) else plTorusDist (φ_mod x) ≤ r_bdry) ∧
          ((φ_mod x) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod x) 1 - c|)} =
          {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    intro δ_safe s₁ π τ hδ_pos hδ_le_ε hs₁ hτ hLocal
    refine hMasterChart (Θ₁ s₁) δ_safe π τ (hΘ₁_PA hs₁) (hΘ₁_inj hs₁) (hΘ₁_zero s₁)
      (hΘ₁_bd hs₁) hδ_pos hδ_le_ε hτ ?_
    intro x hx
    let α : ℝ := δ_safe / 8
    have hα_pos : 0 < α := by dsimp [α]; linarith
    let dv : R3 := linEmbed α π τ (Θ₁ s₁ x)
    have hdv_lt : ∀ i : Fin 3, |dv i| < δ_safe := by
      intro i
      dsimp only [dv]
      rw [hLin_apply, abs_mul, abs_mul, abs_of_pos hα_pos, hSign_abs (hτ i), mul_one]
      have hbj := hΘ₁_bd hs₁ x hx (π i)
      dsimp only [α] at *
      nlinarith
    rw [hAff_eq, hLocal dv hdv_lt]
    dsimp only [dv]
    rw [hLin_recover α π hτ (Θ₁ s₁ x) 1, hLin_recover α π hτ (Θ₁ s₁ x) 2,
        hScaleMin hα_pos s₁, hTA_lvl hs₁ x]
    exact mul_nonneg_iff_of_pos_left hα_pos

  have hFinish2 : ∀ (δ_safe s_out s_in : ℝ) (π : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ),
      0 < δ_safe →
      δ_safe ≤ ε_rad →
      IsSign s_out →
      IsSign s_in →
      (∀ i : Fin 3, IsSign (τ i)) →
      (∀ dv : R3, (∀ i : Fin 3, |dv i| < δ_safe) →
        (InModel (u_star + dv) ↔
          0 ≤ s_out * min (s_out * (τ (π.symm 0) * dv (π.symm 0)))
                (s_out * (s_in * min (s_in * (τ (π.symm 1) * dv (π.symm 1)))
                                     (s_in * (τ (π.symm 2) * dv (π.symm 2))))))) →
      ∃ φ_mod : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) φ_mod ∧
        Set.InjOn φ_mod (closedCube3 1) ∧
        φ_mod 0 = u_star ∧
        (∀ x ∈ closedCube3 1, ‖φ_mod x - u_star‖ < ε_rad) ∧
        {x : R3 | x ∈ closedCube3 1 ∧
          (if is_inner then r_bdry ≤ plTorusDist (φ_mod x) else plTorusDist (φ_mod x) ≤ r_bdry) ∧
          ((φ_mod x) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod x) 1 - c|)} =
          {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    intro δ_safe s_out s_in π τ hδ_pos hδ_le_ε hs_out hs_in hτ hLocal
    refine hMasterChart (Θ₂ s_out s_in) δ_safe π τ (hΘ₂_PA hs_out hs_in) (hΘ₂_inj hs_out hs_in)
      (hΘ₂_zero s_out s_in) (hΘ₂_bd hs_out hs_in) hδ_pos hδ_le_ε hτ ?_
    intro x hx
    let α : ℝ := δ_safe / 8
    have hα_pos : 0 < α := by dsimp [α]; linarith
    let z : R3 := Θ₂ s_out s_in x
    let dv : R3 := linEmbed α π τ z
    have hdv_lt : ∀ i : Fin 3, |dv i| < δ_safe := by
      intro i
      dsimp only [dv]
      rw [hLin_apply, abs_mul, abs_mul, abs_of_pos hα_pos, hSign_abs (hτ i), mul_one]
      have hbj := hΘ₂_bd hs_out hs_in x hx (π i)
      dsimp only [α, z] at *
      nlinarith
    rw [hAff_eq, hLocal dv hdv_lt]
    dsimp only [dv]
    rw [hLin_recover α π hτ z 0, hLin_recover α π hτ z 1, hLin_recover α π hτ z 2,
        hScaleMin hα_pos s_in, hScaleMin hα_pos s_out, hΘ₂_lvl hs_out hs_in x]
    exact mul_nonneg_iff_of_pos_left hα_pos

  
  let σ_r : ℝ := if is_inner then 1 else -1
  have hσ_r_sign : IsSign σ_r := by
    dsimp only [σ_r, IsSign]
    cases is_inner <;> simp

  have hRad_iff : ∀ v : R3,
      (if is_inner then r_bdry ≤ plTorusDist v else plTorusDist v ≤ r_bdry) ↔
        0 ≤ σ_r * (plTorusDist v - r_bdry) := by
    intro v
    dsimp only [σ_r]
    cases is_inner <;> simp

  let M_fn : R3 → ℝ := fun v => max (|v 0|) (|v 1|)
  let M_star : ℝ := M_fn u_star
  rcases hr_Ioo with ⟨hr_gt, hr_lt⟩
  rcases hc_Ioo with ⟨hc_gt, hc_lt⟩

  have hM_sub_le : |M_star - 2| ≤ r_bdry := by
    rw [← hu_dist]; exact le_max_left _ _
  have hu2_le : |u_star 2| ≤ r_bdry := by
    rw [← hu_dist]; exact le_max_right _ _
  have hDist_active : |M_star - 2| = r_bdry ∨ |u_star 2| = r_bdry := by
    rcases max_choice (|M_star - 2|) (|u_star 2|) with h | h
    · exact Or.inl (h.symm.trans hu_dist)
    · exact Or.inr (h.symm.trans hu_dist)
  have hM_star_gt : 3 / 2 < M_star := by
    have h1 := (abs_le.mp hM_sub_le).1
    linarith

  have hAbsAddDiff_lt : ∀ {a b δ : ℝ}, |b| < δ → |(|a + b| - |a|)| < δ := by
    intro a b δ hb
    rw [abs_lt] at hb ⊢
    cases' abs_cases (a + b) with hab hab <;> cases' abs_cases a with ha ha <;>
      constructor <;> linarith

  have hM_diff_lt : ∀ {dv : R3} {δ : ℝ}, (∀ i : Fin 3, |dv i| < δ) →
      |M_fn (u_star + dv) - M_star| < δ := by
    intro dv δ hdv
    have h0 : |(|(u_star + dv) 0| - |u_star 0|)| < δ := by
      simpa only [PiLp.add_apply] using hAbsAddDiff_lt (hdv 0)
    have h1 : |(|(u_star + dv) 1| - |u_star 1|)| < δ := by
      simpa only [PiLp.add_apply] using hAbsAddDiff_lt (hdv 1)
    rw [abs_lt] at h0 h1 ⊢
    dsimp only [M_fn, M_star]
    cases' le_total (|(u_star + dv) 0|) (|(u_star + dv) 1|) with ha ha <;>
      cases' le_total (|u_star 0|) (|u_star 1|) with hb hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;>
      constructor <;> linarith

  let sgnPos : ℝ → ℝ := fun w => if 0 < w then 1 else -1
  have hSgn_isSign : ∀ w : ℝ, IsSign (sgnPos w) := by
    intro w; dsimp only [sgnPos, IsSign]; split_ifs <;> tauto
  have hSgn_mul_self : ∀ {w : ℝ}, 0 < |w| → sgnPos w * w = |w| := by
    intro w hw
    dsimp only [sgnPos]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hlt : w < 0 := by
        rcases lt_trichotomy w 0 with hneg | rfl | hp
        · exact hneg
        · simp at hw
        · exact absurd hp hpos
      rw [abs_of_neg hlt]
      ring
  have hAbs_from_sgn : ∀ {s x : ℝ}, IsSign s → 0 < s * x → |x| = s * x := by
    rintro s x (rfl | rfl) hpos
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · have hneg : x < 0 := by linarith
      rw [abs_of_neg hneg]; ring

  let s_M : ℝ := sgnPos (M_star - 2)
  let s_2 : ℝ := sgnPos (u_star 2)
  let su0 : ℝ := sgnPos (u_star 0)
  let su1 : ℝ := sgnPos (u_star 1)
  have hs_M : IsSign s_M := hSgn_isSign _
  have hs_2 : IsSign s_2 := hSgn_isSign _
  have hsu0 : IsSign su0 := hSgn_isSign _
  have hsu1 : IsSign su1 := hSgn_isSign _

  have hLocalM_0 : ∀ {dv : R3} {δ : ℝ},
      δ ≤ 1 / 8 →
      |u_star 1| < |u_star 0| →
      δ ≤ (|u_star 0| - |u_star 1|) / 4 →
      (∀ i : Fin 3, |dv i| < δ) →
      M_fn (u_star + dv) - M_star = su0 * dv 0 := by
    intro dv δ hδ18 hlt hδ_gap hdv
    have hu0_eq : |u_star 0| = M_star := (max_eq_left (le_of_lt hlt)).symm
    have hsu0_u0 : su0 * u_star 0 = M_star := by
      dsimp only [su0]
      rw [hSgn_mul_self (by linarith), hu0_eq]
    have hsdv0 : |su0 * dv 0| < δ := by
      rw [abs_mul, hSign_abs hsu0, one_mul]; exact hdv 0
    have hsdv0_lo : -δ < su0 * dv 0 := (abs_lt.mp hsdv0).1
    have hpos0 : 0 < su0 * ((u_star + dv) 0) := by
      have hcalc : su0 * ((u_star + dv) 0) = M_star + su0 * dv 0 := by
        calc su0 * (u_star 0 + dv 0) = su0 * u_star 0 + su0 * dv 0 := by ring
          _ = M_star + su0 * dv 0 := by rw [hsu0_u0]
      linarith
    have habs0 : |(u_star + dv) 0| = M_star + su0 * dv 0 := by
      rw [hAbs_from_sgn hsu0 hpos0]
      calc su0 * (u_star 0 + dv 0) = su0 * u_star 0 + su0 * dv 0 := by ring
        _ = M_star + su0 * dv 0 := by rw [hsu0_u0]
    have habs1 : |(u_star + dv) 1| ≤ |u_star 1| + |dv 1| := abs_add_le (u_star 1) (dv 1)
    have hdv1 : |dv 1| < δ := hdv 1
    have hlt_01 : |(u_star + dv) 1| ≤ |(u_star + dv) 0| := by linarith
    dsimp only [M_fn]
    rw [max_eq_left hlt_01, habs0]
    ring

  have hLocalM_1 : ∀ {dv : R3} {δ : ℝ},
      δ ≤ 1 / 8 →
      |u_star 0| < |u_star 1| →
      δ ≤ (|u_star 1| - |u_star 0|) / 4 →
      (∀ i : Fin 3, |dv i| < δ) →
      M_fn (u_star + dv) - M_star = su1 * dv 1 := by
    intro dv δ hδ18 hlt hδ_gap hdv
    have hu1_eq : |u_star 1| = M_star := (max_eq_right (le_of_lt hlt)).symm
    have hsu1_u1 : su1 * u_star 1 = M_star := by
      dsimp only [su1]
      rw [hSgn_mul_self (by linarith), hu1_eq]
    have hsdv1 : |su1 * dv 1| < δ := by
      rw [abs_mul, hSign_abs hsu1, one_mul]; exact hdv 1
    have hsdv1_lo : -δ < su1 * dv 1 := (abs_lt.mp hsdv1).1
    have hpos1 : 0 < su1 * ((u_star + dv) 1) := by
      have hcalc : su1 * ((u_star + dv) 1) = M_star + su1 * dv 1 := by
        calc su1 * (u_star 1 + dv 1) = su1 * u_star 1 + su1 * dv 1 := by ring
          _ = M_star + su1 * dv 1 := by rw [hsu1_u1]
      linarith
    have habs1 : |(u_star + dv) 1| = M_star + su1 * dv 1 := by
      rw [hAbs_from_sgn hsu1 hpos1]
      calc su1 * (u_star 1 + dv 1) = su1 * u_star 1 + su1 * dv 1 := by ring
        _ = M_star + su1 * dv 1 := by rw [hsu1_u1]
    have habs0 : |(u_star + dv) 0| ≤ |u_star 0| + |dv 0| := abs_add_le (u_star 0) (dv 0)
    have hdv0 : |dv 0| < δ := hdv 0
    have hle_01 : |(u_star + dv) 0| ≤ |(u_star + dv) 1| := by linarith
    dsimp only [M_fn]
    rw [max_eq_right hle_01, habs1]
    ring

  have hLocalM_diag : ∀ {dv : R3} {δ : ℝ},
      δ ≤ 1 / 8 →
      |u_star 0| = |u_star 1| →
      (∀ i : Fin 3, |dv i| < δ) →
      M_fn (u_star + dv) - M_star = max (su0 * dv 0) (su1 * dv 1) := by
    intro dv δ hδ18 hEq hdv
    have hu0_eq : |u_star 0| = M_star := by
      dsimp only [M_star, M_fn]; rw [hEq, max_self]
    have hu1_eq : |u_star 1| = M_star := by rw [← hEq, hu0_eq]
    have hsu0_u0 : su0 * u_star 0 = M_star := by
      dsimp only [su0]; rw [hSgn_mul_self (by linarith), hu0_eq]
    have hsu1_u1 : su1 * u_star 1 = M_star := by
      dsimp only [su1]; rw [hSgn_mul_self (by linarith), hu1_eq]
    have hsdv0_lo : -δ < su0 * dv 0 := by
      have h : |su0 * dv 0| < δ := by rw [abs_mul, hSign_abs hsu0, one_mul]; exact hdv 0
      exact (abs_lt.mp h).1
    have hsdv1_lo : -δ < su1 * dv 1 := by
      have h : |su1 * dv 1| < δ := by rw [abs_mul, hSign_abs hsu1, one_mul]; exact hdv 1
      exact (abs_lt.mp h).1
    have habs0 : |(u_star + dv) 0| = M_star + su0 * dv 0 := by
      have hcalc : su0 * ((u_star + dv) 0) = M_star + su0 * dv 0 := by
        calc su0 * (u_star 0 + dv 0) = su0 * u_star 0 + su0 * dv 0 := by ring
          _ = M_star + su0 * dv 0 := by rw [hsu0_u0]
      rw [hAbs_from_sgn hsu0 (by linarith), hcalc]
    have habs1 : |(u_star + dv) 1| = M_star + su1 * dv 1 := by
      have hcalc : su1 * ((u_star + dv) 1) = M_star + su1 * dv 1 := by
        calc su1 * (u_star 1 + dv 1) = su1 * u_star 1 + su1 * dv 1 := by ring
          _ = M_star + su1 * dv 1 := by rw [hsu1_u1]
      rw [hAbs_from_sgn hsu1 (by linarith), hcalc]
    dsimp only [M_fn]
    rw [habs0, habs1]
    cases' le_total (su0 * dv 0) (su1 * dv 1) with hle hle
    · rw [max_eq_right (by linarith), max_eq_right hle]; ring
    · rw [max_eq_left (by linarith), max_eq_left hle]; ring

  have hAbsM_active : ∀ {dv : R3} {δ : ℝ},
      δ ≤ 1 / 8 →
      |M_star - 2| = r_bdry →
      (∀ i : Fin 3, |dv i| < δ) →
      |M_fn (u_star + dv) - 2| = r_bdry + s_M * (M_fn (u_star + dv) - M_star) := by
    intro dv δ hδ18 hMeq hdv
    have hsM_val : s_M * (M_star - 2) = r_bdry := by
      dsimp only [s_M]; rw [hSgn_mul_self (by linarith), hMeq]
    have hmdiff : |s_M * (M_fn (u_star + dv) - M_star)| < δ := by
      rw [abs_mul, hSign_abs hs_M, one_mul]; exact hM_diff_lt hdv
    have hmdiff_lo : -δ < s_M * (M_fn (u_star + dv) - M_star) := (abs_lt.mp hmdiff).1
    have hcalc : s_M * (M_fn (u_star + dv) - 2) = r_bdry + s_M * (M_fn (u_star + dv) - M_star) := by
      calc s_M * (M_fn (u_star + dv) - 2)
          = s_M * (M_star - 2) + s_M * (M_fn (u_star + dv) - M_star) := by ring
        _ = r_bdry + s_M * (M_fn (u_star + dv) - M_star) := by rw [hsM_val]
    rw [hAbs_from_sgn hs_M (by linarith), hcalc]

  have hAbsZ_active : ∀ {dv : R3} {δ : ℝ},
      δ ≤ 1 / 8 →
      |u_star 2| = r_bdry →
      (∀ i : Fin 3, |dv i| < δ) →
      |(u_star + dv) 2| = r_bdry + s_2 * dv 2 := by
    intro dv δ hδ18 hZeq hdv
    have hs2_val : s_2 * u_star 2 = r_bdry := by
      dsimp only [s_2]; rw [hSgn_mul_self (by linarith), hZeq]
    have hzdv : |s_2 * dv 2| < δ := by
      rw [abs_mul, hSign_abs hs_2, one_mul]; exact hdv 2
    have hzdv_lo : -δ < s_2 * dv 2 := (abs_lt.mp hzdv).1
    have hcalc : s_2 * ((u_star + dv) 2) = r_bdry + s_2 * dv 2 := by
      calc s_2 * (u_star 2 + dv 2) = s_2 * u_star 2 + s_2 * dv 2 := by ring
        _ = r_bdry + s_2 * dv 2 := by rw [hs2_val]
    rw [hAbs_from_sgn hs_2 (by linarith), hcalc]

  have hLocalDist_onlyZ : ∀ {dv : R3} {δ : ℝ},
      δ ≤ 1 / 8 →
      |M_star - 2| < r_bdry →
      |u_star 2| = r_bdry →
      δ ≤ (r_bdry - |M_star - 2|) / 4 →
      (∀ i : Fin 3, |dv i| < δ) →
      plTorusDist (u_star + dv) - r_bdry = s_2 * dv 2 := by
    intro dv δ hδ18 hMlt hZeq hδ_M hdv
    have habsZ := hAbsZ_active hδ18 hZeq hdv
    have hmdiff := hM_diff_lt hdv
    have habsM_le : |M_fn (u_star + dv) - 2| ≤ |M_star - 2| + |M_fn (u_star + dv) - M_star| := by
      have hsplit : M_fn (u_star + dv) - 2 = (M_star - 2) + (M_fn (u_star + dv) - M_star) := by ring
      rw [hsplit]; exact abs_add_le _ _
    have hzdv_lo : -δ < s_2 * dv 2 := by
      have h : |s_2 * dv 2| < δ := by rw [abs_mul, hSign_abs hs_2, one_mul]; exact hdv 2
      exact (abs_lt.mp h).1
    have hle_MZ : |M_fn (u_star + dv) - 2| ≤ |(u_star + dv) 2| := by linarith
    dsimp only [plTorusDist]
    change max (|M_fn (u_star + dv) - 2|) (|(u_star + dv) 2|) - r_bdry = s_2 * dv 2
    rw [max_eq_right hle_MZ, habsZ]
    ring

  have hLocalDist_onlyM : ∀ {dv : R3} {δ : ℝ},
      δ ≤ 1 / 8 →
      |M_star - 2| = r_bdry →
      |u_star 2| < r_bdry →
      δ ≤ (r_bdry - |u_star 2|) / 4 →
      (∀ i : Fin 3, |dv i| < δ) →
      plTorusDist (u_star + dv) - r_bdry = s_M * (M_fn (u_star + dv) - M_star) := by
    intro dv δ hδ18 hMeq hZlt hδ_Z hdv
    have habsM := hAbsM_active hδ18 hMeq hdv
    have habsZ_le : |(u_star + dv) 2| ≤ |u_star 2| + |dv 2| := abs_add_le (u_star 2) (dv 2)
    have hdv2 : |dv 2| < δ := hdv 2
    have hmdiff_lo : -δ < s_M * (M_fn (u_star + dv) - M_star) := by
      have h : |s_M * (M_fn (u_star + dv) - M_star)| < δ := by
        rw [abs_mul, hSign_abs hs_M, one_mul]; exact hM_diff_lt hdv
      exact (abs_lt.mp h).1
    have hle_ZM : |(u_star + dv) 2| ≤ |M_fn (u_star + dv) - 2| := by linarith
    dsimp only [plTorusDist]
    change max (|M_fn (u_star + dv) - 2|) (|(u_star + dv) 2|) - r_bdry = _
    rw [max_eq_left hle_ZM, habsM]
    ring

  have hLocalDist_both : ∀ {dv : R3} {δ : ℝ},
      δ ≤ 1 / 8 →
      |M_star - 2| = r_bdry →
      |u_star 2| = r_bdry →
      (∀ i : Fin 3, |dv i| < δ) →
      plTorusDist (u_star + dv) - r_bdry =
        max (s_M * (M_fn (u_star + dv) - M_star)) (s_2 * dv 2) := by
    intro dv δ hδ18 hMeq hZeq hdv
    have habsM := hAbsM_active hδ18 hMeq hdv
    have habsZ := hAbsZ_active hδ18 hZeq hdv
    dsimp only [plTorusDist]
    change max (|M_fn (u_star + dv) - 2|) (|(u_star + dv) 2|) - r_bdry = _
    rw [habsM, habsZ]
    cases' le_total (s_M * (M_fn (u_star + dv) - M_star)) (s_2 * dv 2) with hle hle
    · rw [max_eq_right (by linarith), max_eq_right hle]; ring
    · rw [max_eq_left (by linarith), max_eq_left hle]; ring

  let δ_M : ℝ := if |M_star - 2| < r_bdry then (r_bdry - |M_star - 2|) / 4 else 1
  let δ_Z : ℝ := if |u_star 2| < r_bdry then (r_bdry - |u_star 2|) / 4 else 1
  have hδ_M_pos : 0 < δ_M := by
    dsimp only [δ_M]; split_ifs with h <;> linarith
  have hδ_Z_pos : 0 < δ_Z := by
    dsimp only [δ_Z]; split_ifs with h <;> linarith

  
  by_cases hOnSlit : 0 < u_star 0 ∧ |u_star 1 - c| = η₀
  · 
    rcases hOnSlit with ⟨hu0_pos, hslit_eq⟩
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc_gt, hc_lt⟩
    have hu1_small : |u_star 1| < 1 / 32 := by
      have htri : |u_star 1| ≤ |u_star 1 - c| + |c| := by
        simpa only [sub_add_cancel] using abs_add_le (u_star 1 - c) c
      linarith
    have hu1_lt_u0 : |u_star 1| < |u_star 0| := by
      by_contra hnot
      have hge : |u_star 0| ≤ |u_star 1| := not_lt.mp hnot
      have hM_eq : M_star = |u_star 1| := max_eq_right hge
      linarith
    have hu0_eq_M : u_star 0 = M_star := by
      have h1 : |u_star 0| = M_star := (max_eq_left (le_of_lt hu1_lt_u0)).symm
      rwa [abs_of_pos hu0_pos] at h1
    have hsu0_one : su0 = 1 := by
      simp only [su0, sgnPos, hu0_pos, ↓reduceIte]
    have hgap01 : (1 / 8 : ℝ) ≤ (|u_star 0| - |u_star 1|) / 4 := by
      have h0 : |u_star 0| = M_star := by rw [abs_of_pos hu0_pos, hu0_eq_M]
      linarith

    let s_slit : ℝ := sgnPos (u_star 1 - c)
    have hs_slit : IsSign s_slit := hSgn_isSign _
    have hs_slit_val : s_slit * (u_star 1 - c) = η₀ := by
      dsimp only [s_slit]
      rw [hSgn_mul_self (by linarith), hslit_eq]

    let δ_safe : ℝ := min (min ε_rad η₀) (min (1 / 8) (min δ_M δ_Z))
    have hδ_pos : 0 < δ_safe :=
      lt_min (lt_min hε_pos hη₀_pos) (lt_min (by norm_num) (lt_min hδ_M_pos hδ_Z_pos))
    have hδ_le_ε : δ_safe ≤ ε_rad := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le_η : δ_safe ≤ η₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le_18 : δ_safe ≤ 1 / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_M : δ_safe ≤ δ_M :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_le_Z : δ_safe ≤ δ_Z :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

    have hSlit_local : ∀ dv : R3, (∀ i : Fin 3, |dv i| < δ_safe) →
        (((u_star + dv) 0 ≤ 0 ∨ η₀ ≤ |(u_star + dv) 1 - c|) ↔ 0 ≤ s_slit * dv 1) := by
      intro dv hdv
      have hdv0_lo : -δ_safe < dv 0 := (abs_lt.mp (hdv 0)).1
      have hv0_pos : 0 < (u_star + dv) 0 := by
        change 0 < u_star 0 + dv 0
        linarith
      have hnot_v0 : ¬ ((u_star + dv) 0 ≤ 0) := not_le.mpr hv0_pos
      have hsdv1 : |s_slit * dv 1| < δ_safe := by
        rw [abs_mul, hSign_abs hs_slit, one_mul]; exact hdv 1
      have hsdv1_lo : -δ_safe < s_slit * dv 1 := (abs_lt.mp hsdv1).1
      have hcalc : s_slit * ((u_star + dv) 1 - c) = η₀ + s_slit * dv 1 := by
        calc s_slit * (u_star 1 + dv 1 - c)
            = s_slit * (u_star 1 - c) + s_slit * dv 1 := by ring
          _ = η₀ + s_slit * dv 1 := by rw [hs_slit_val]
      have habs_slit : |(u_star + dv) 1 - c| = η₀ + s_slit * dv 1 := by
        rw [hAbs_from_sgn hs_slit (by linarith), hcalc]
      rw [or_iff_right hnot_v0, habs_slit]
      constructor <;> intro h <;> linarith

    have hM_local_I : ∀ dv : R3, (∀ i : Fin 3, |dv i| < δ_safe) →
        M_fn (u_star + dv) - M_star = dv 0 := by
      intro dv hdv
      rw [hLocalM_0 hδ_le_18 hu1_lt_u0 (le_trans hδ_le_18 hgap01) hdv, hsu0_one, one_mul]

    rcases lt_or_eq_of_le hM_sub_le with hM_lt | hM_eq <;>
      rcases lt_or_eq_of_le hu2_le with hZ_lt | hZ_eq
    · 
      exfalso
      rcases hDist_active with h1 | h2 <;> linarith
    · 
      have hδM_gap : δ_safe ≤ (r_bdry - |M_star - 2|) / 4 := by
        have h : δ_M = (r_bdry - |M_star - 2|) / 4 := by simp only [δ_M, hM_lt, ↓reduceIte]
        linarith
      refine hFinish1 δ_safe 1 (Equiv.refl (Fin 3)) ![1, s_slit, σ_r * s_2]
        hδ_pos hδ_le_ε (Or.inl rfl)
        (hVec_sign (Or.inl rfl) hs_slit (hSign_mul hσ_r_sign hs_2)) ?_
      intro dv hdv
      dsimp only [InModel]
      rw [hRad_iff, hLocalDist_onlyZ hδ_le_18 hM_lt hZ_eq hδM_gap hdv, hSlit_local dv hdv]
      simp only [Equiv.refl_symm, Equiv.refl_apply, hVec1, hVec2, one_mul, le_min_iff]
      rw [show σ_r * (s_2 * dv 2) = (σ_r * s_2) * dv 2 by ring]
      exact and_comm
    · 
      have hδZ_gap : δ_safe ≤ (r_bdry - |u_star 2|) / 4 := by
        have h : δ_Z = (r_bdry - |u_star 2|) / 4 := by simp only [δ_Z, hZ_lt, ↓reduceIte]
        linarith
      refine hFinish1 δ_safe 1 (Equiv.swap 0 2) ![σ_r * s_M, s_slit, 1]
        hδ_pos hδ_le_ε (Or.inl rfl)
        (hVec_sign (hSign_mul hσ_r_sign hs_M) hs_slit (Or.inl rfl)) ?_
      intro dv hdv
      dsimp only [InModel]
      rw [hRad_iff, hLocalDist_onlyM hδ_le_18 hM_eq hZ_lt hδZ_gap hdv,
          hM_local_I dv hdv, hSlit_local dv hdv]
      have hsw1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
      have hsw2 : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
      rw [hsw1, hsw2, hVec0, hVec1, one_mul, one_mul, one_mul, le_min_iff]
      rw [show σ_r * (s_M * dv 0) = (σ_r * s_M) * dv 0 by ring]
      exact and_comm
    · 
      refine hFinish2 δ_safe 1 (-σ_r) (Equiv.swap 0 1) ![σ_r * s_M, s_slit, σ_r * s_2]
        hδ_pos hδ_le_ε (Or.inl rfl) (hSign_neg hσ_r_sign)
        (hVec_sign (hSign_mul hσ_r_sign hs_M) hs_slit (hSign_mul hσ_r_sign hs_2)) ?_
      intro dv hdv
      dsimp only [InModel]
      rw [hRad_iff, hLocalDist_both hδ_le_18 hM_eq hZ_eq hdv,
          hM_local_I dv hdv, hSlit_local dv hdv]
      have hsw0 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
      have hsw1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
      have hsw2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
      rw [hsw0, hsw1, hsw2, hVec0, hVec1, hVec2]
      simp only [one_mul, le_min_iff]
      rw [hSignMaxEqMin hσ_r_sign (s_M * dv 0) (s_2 * dv 2),
          show σ_r * (s_M * dv 0) = (σ_r * s_M) * dv 0 by ring,
          show σ_r * (s_2 * dv 2) = (σ_r * s_2) * dv 2 by ring]
      exact and_comm

  · 
    have hOffSlit : u_star 0 ≤ 0 ∨ η₀ < |u_star 1 - c| := by
      rcases le_or_gt (u_star 0) 0 with hle | hgt
      · exact Or.inl hle
      · rcases hu_slit with hle | hge
        · linarith
        · rcases lt_or_eq_of_le hge with hlt | heq
          · exact Or.inr hlt
          · exact absurd ⟨hgt, heq.symm⟩ hOnSlit

    let δ_slit : ℝ := if η₀ < |u_star 1 - c| then (|u_star 1 - c| - η₀) / 2 else 1
    let δ_diag : ℝ := if |u_star 0| ≠ |u_star 1| then |(|u_star 0| - |u_star 1|)| / 4 else 1
    have hδ_slit_pos : 0 < δ_slit := by
      dsimp only [δ_slit]; split_ifs with h <;> linarith
    have hδ_diag_pos : 0 < δ_diag := by
      dsimp only [δ_diag]
      split_ifs with h
      · have hpos : 0 < |(|u_star 0| - |u_star 1|)| := abs_pos.mpr (sub_ne_zero.mpr h)
        linarith
      · norm_num

    let δ_safe : ℝ := min (min ε_rad (1 / 8)) (min δ_slit (min δ_diag (min δ_M δ_Z)))
    have hδ_pos : 0 < δ_safe :=
      lt_min (lt_min hε_pos (by norm_num))
        (lt_min hδ_slit_pos (lt_min hδ_diag_pos (lt_min hδ_M_pos hδ_Z_pos)))
    have hδ_le_ε : δ_safe ≤ ε_rad := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le_18 : δ_safe ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le_slit : δ_safe ≤ δ_slit := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_diag : δ_safe ≤ δ_diag :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_le_M : δ_safe ≤ δ_M :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hδ_le_Z : δ_safe ≤ δ_Z :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))

    have hSlit_auto : ∀ dv : R3, (∀ i : Fin 3, |dv i| < δ_safe) →
        ((u_star + dv) 0 ≤ 0 ∨ η₀ ≤ |(u_star + dv) 1 - c|) := by
      intro dv hdv
      by_cases hsl : η₀ < |u_star 1 - c|
      · right
        have hgap : δ_safe ≤ (|u_star 1 - c| - η₀) / 2 := by
          have h : δ_slit = (|u_star 1 - c| - η₀) / 2 := by simp only [δ_slit, hsl, ↓reduceIte]
          linarith
        have hdv1 : |dv 1| < δ_safe := hdv 1
        have htri : |u_star 1 - c| ≤ |(u_star + dv) 1 - c| + |-dv 1| := by
          have hsplit : u_star 1 - c = ((u_star + dv) 1 - c) + (-dv 1) := by
            simp only [PiLp.add_apply]; ring
          rw [hsplit]; exact abs_add_le _ _
        rw [abs_neg] at htri
        linarith
      · left
        have hsl_le : |u_star 1 - c| ≤ η₀ := not_lt.mp hsl
        have hu0_le : u_star 0 ≤ 0 := by
          rcases hOffSlit with h0 | h1
          · exact h0
          · exact absurd h1 hsl
        have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc_gt, hc_lt⟩
        have hu1_small : |u_star 1| < 1 / 32 := by
          have htri : |u_star 1| ≤ |u_star 1 - c| + |c| := by
            simpa only [sub_add_cancel] using abs_add_le (u_star 1 - c) c
          linarith
        have hu1_lt_u0 : |u_star 1| < |u_star 0| := by
          by_contra hnot
          have hM_eq : M_star = |u_star 1| := max_eq_right (not_lt.mp hnot)
          linarith
        have hu0_abs_eq : |u_star 0| = M_star := (max_eq_left (le_of_lt hu1_lt_u0)).symm
        have hu0_neg : u_star 0 < -(3 / 2) := by
          rw [abs_of_nonpos hu0_le] at hu0_abs_eq
          linarith
        have hdv0_hi : dv 0 < δ_safe := (abs_lt.mp (hdv 0)).2
        change u_star 0 + dv 0 ≤ 0
        linarith

    have hInModel_II : ∀ dv : R3, (∀ i : Fin 3, |dv i| < δ_safe) →
        (InModel (u_star + dv) ↔ 0 ≤ σ_r * (plTorusDist (u_star + dv) - r_bdry)) := by
      intro dv hdv
      dsimp only [InModel]
      rw [and_iff_left (hSlit_auto dv hdv), hRad_iff]

    rcases lt_or_eq_of_le hM_sub_le with hM_lt | hM_eq
    · 
      have hZ_eq : |u_star 2| = r_bdry := by
        rcases hDist_active with h1 | h2
        · linarith
        · exact h2
      have hδM_gap : δ_safe ≤ (r_bdry - |M_star - 2|) / 4 := by
        have h : δ_M = (r_bdry - |M_star - 2|) / 4 := by simp only [δ_M, hM_lt, ↓reduceIte]
        linarith
      refine hFinish0 δ_safe (Equiv.refl (Fin 3)) ![1, 1, σ_r * s_2]
        hδ_pos hδ_le_ε (hVec_sign (Or.inl rfl) (Or.inl rfl) (hSign_mul hσ_r_sign hs_2)) ?_
      intro dv hdv
      rw [hInModel_II dv hdv, hLocalDist_onlyZ hδ_le_18 hM_lt hZ_eq hδM_gap hdv]
      simp only [Equiv.refl_symm, Equiv.refl_apply, hVec2]
      rw [show σ_r * (s_2 * dv 2) = (σ_r * s_2) * dv 2 by ring]

    · 
      rcases lt_or_eq_of_le hu2_le with hZ_lt | hZ_eq
      · 
        have hδZ_gap : δ_safe ≤ (r_bdry - |u_star 2|) / 4 := by
          have h : δ_Z = (r_bdry - |u_star 2|) / 4 := by simp only [δ_Z, hZ_lt, ↓reduceIte]
          linarith
        rcases lt_trichotomy (|u_star 0|) (|u_star 1|) with h01_lt | h01_eq | h10_lt
        · 
          have hδ_gap : δ_safe ≤ (|u_star 1| - |u_star 0|) / 4 := by
            have hne : |u_star 0| ≠ |u_star 1| := ne_of_lt h01_lt
            have h : δ_diag = |(|u_star 0| - |u_star 1|)| / 4 := by
              simp only [δ_diag, hne, ne_eq, not_false_eq_true, ↓reduceIte]
            have habs : |(|u_star 0| - |u_star 1|)| = |u_star 1| - |u_star 0| := by
              rw [abs_of_neg (by linarith)]; ring
            linarith
          refine hFinish0 δ_safe (Equiv.swap 1 2) ![1, σ_r * s_M * su1, 1]
            hδ_pos hδ_le_ε
            (hVec_sign (Or.inl rfl) (hSign_mul (hSign_mul hσ_r_sign hs_M) hsu1) (Or.inl rfl)) ?_
          intro dv hdv
          rw [hInModel_II dv hdv, hLocalDist_onlyM hδ_le_18 hM_eq hZ_lt hδZ_gap hdv,
              hLocalM_1 hδ_le_18 h01_lt hδ_gap hdv]
          have hsw2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
          rw [hsw2, hVec1]
          rw [show σ_r * (s_M * (su1 * dv 1)) = (σ_r * s_M * su1) * dv 1 by ring]

        · 
          let s_rM : ℝ := σ_r * s_M
          have hs_rM : IsSign s_rM := hSign_mul hσ_r_sign hs_M
          refine hFinish1 δ_safe (-s_rM) (Equiv.swap 0 2) ![s_rM * su0, s_rM * su1, 1]
            hδ_pos hδ_le_ε (hSign_neg hs_rM)
            (hVec_sign (hSign_mul hs_rM hsu0) (hSign_mul hs_rM hsu1) (Or.inl rfl)) ?_
          intro dv hdv
          rw [hInModel_II dv hdv, hLocalDist_onlyM hδ_le_18 hM_eq hZ_lt hδZ_gap hdv,
              hLocalM_diag hδ_le_18 h01_eq hdv]
          have hsw1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
          have hsw2 : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
          rw [hsw1, hsw2, hVec0, hVec1]
          have hrew : σ_r * (s_M * max (su0 * dv 0) (su1 * dv 1)) =
              s_rM * max (su1 * dv 1) (su0 * dv 0) := by
            dsimp only [s_rM]
            rw [max_comm, ← mul_assoc]
          rw [hrew, hSignMaxEqMin hs_rM (su1 * dv 1) (su0 * dv 0)]
          rw [show s_rM * (su1 * dv 1) = (s_rM * su1) * dv 1 by ring,
              show s_rM * (su0 * dv 0) = (s_rM * su0) * dv 0 by ring]

        · 
          have hδ_gap : δ_safe ≤ (|u_star 0| - |u_star 1|) / 4 := by
            have hne : |u_star 0| ≠ |u_star 1| := ne_of_gt h10_lt
            have h : δ_diag = |(|u_star 0| - |u_star 1|)| / 4 := by
              simp only [δ_diag, hne, ne_eq, not_false_eq_true, ↓reduceIte]
            have habs : |(|u_star 0| - |u_star 1|)| = |u_star 0| - |u_star 1| :=
              abs_of_pos (by linarith)
            linarith
          refine hFinish0 δ_safe (Equiv.swap 0 2) ![σ_r * s_M * su0, 1, 1]
            hδ_pos hδ_le_ε
            (hVec_sign (hSign_mul (hSign_mul hσ_r_sign hs_M) hsu0) (Or.inl rfl) (Or.inl rfl)) ?_
          intro dv hdv
          rw [hInModel_II dv hdv, hLocalDist_onlyM hδ_le_18 hM_eq hZ_lt hδZ_gap hdv,
              hLocalM_0 hδ_le_18 h10_lt hδ_gap hdv]
          have hsw2 : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
          rw [hsw2, hVec0]
          rw [show σ_r * (s_M * (su0 * dv 0)) = (σ_r * s_M * su0) * dv 0 by ring]

      · 
        rcases lt_trichotomy (|u_star 0|) (|u_star 1|) with h01_lt | h01_eq | h10_lt
        · 
          have hδ_gap : δ_safe ≤ (|u_star 1| - |u_star 0|) / 4 := by
            have hne : |u_star 0| ≠ |u_star 1| := ne_of_lt h01_lt
            have h : δ_diag = |(|u_star 0| - |u_star 1|)| / 4 := by
              simp only [δ_diag, hne, ne_eq, not_false_eq_true, ↓reduceIte]
            have habs : |(|u_star 0| - |u_star 1|)| = |u_star 1| - |u_star 0| := by
              rw [abs_of_neg (by linarith)]; ring
            linarith
          refine hFinish1 δ_safe (-σ_r) (Equiv.refl (Fin 3)) ![1, σ_r * s_M * su1, σ_r * s_2]
            hδ_pos hδ_le_ε (hSign_neg hσ_r_sign)
            (hVec_sign (Or.inl rfl) (hSign_mul (hSign_mul hσ_r_sign hs_M) hsu1)
              (hSign_mul hσ_r_sign hs_2)) ?_
          intro dv hdv
          rw [hInModel_II dv hdv, hLocalDist_both hδ_le_18 hM_eq hZ_eq hdv,
              hLocalM_1 hδ_le_18 h01_lt hδ_gap hdv]
          simp only [Equiv.refl_symm, Equiv.refl_apply, hVec1, hVec2]
          rw [hSignMaxEqMin hσ_r_sign (s_M * (su1 * dv 1)) (s_2 * dv 2),
              show σ_r * (s_M * (su1 * dv 1)) = (σ_r * s_M * su1) * dv 1 by ring,
              show σ_r * (s_2 * dv 2) = (σ_r * s_2) * dv 2 by ring]

        · 
          let s_rM : ℝ := σ_r * s_M
          have hs_rM : IsSign s_rM := hSign_mul hσ_r_sign hs_M
          refine hFinish2 δ_safe (-σ_r) (-s_rM) (Equiv.swap 0 2)
            ![s_rM * su0, s_rM * su1, σ_r * s_2]
            hδ_pos hδ_le_ε (hSign_neg hσ_r_sign) (hSign_neg hs_rM)
            (hVec_sign (hSign_mul hs_rM hsu0) (hSign_mul hs_rM hsu1)
              (hSign_mul hσ_r_sign hs_2)) ?_
          intro dv hdv
          rw [hInModel_II dv hdv, hLocalDist_both hδ_le_18 hM_eq hZ_eq hdv,
              hLocalM_diag hδ_le_18 h01_eq hdv]
          have hsw0 : (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 := by decide
          have hsw1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
          have hsw2 : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
          rw [hsw0, hsw1, hsw2, hVec0, hVec1, hVec2]
          rw [max_comm (s_M * max (su0 * dv 0) (su1 * dv 1)) (s_2 * dv 2),
              max_comm (su0 * dv 0) (su1 * dv 1),
              hSignMaxEqMin hσ_r_sign (s_2 * dv 2) (s_M * max (su1 * dv 1) (su0 * dv 0))]
          have hinner : σ_r * (s_M * max (su1 * dv 1) (su0 * dv 0)) =
              (-s_rM) * min ((-s_rM) * ((s_rM * su1) * dv 1))
                            ((-s_rM) * ((s_rM * su0) * dv 0)) := by
            calc σ_r * (s_M * max (su1 * dv 1) (su0 * dv 0))
                = s_rM * max (su1 * dv 1) (su0 * dv 0) := by dsimp only [s_rM]; rw [← mul_assoc]
              _ = (-s_rM) * min ((-s_rM) * (s_rM * (su1 * dv 1)))
                                ((-s_rM) * (s_rM * (su0 * dv 0))) :=
                  hSignMaxEqMin hs_rM _ _
              _ = (-s_rM) * min ((-s_rM) * ((s_rM * su1) * dv 1))
                                ((-s_rM) * ((s_rM * su0) * dv 0)) := by
                  rw [show s_rM * (su1 * dv 1) = (s_rM * su1) * dv 1 by ring,
                      show s_rM * (su0 * dv 0) = (s_rM * su0) * dv 0 by ring]
          rw [hinner, show σ_r * (s_2 * dv 2) = (σ_r * s_2) * dv 2 by ring]

        · 
          have hδ_gap : δ_safe ≤ (|u_star 0| - |u_star 1|) / 4 := by
            have hne : |u_star 0| ≠ |u_star 1| := ne_of_gt h10_lt
            have h : δ_diag = |(|u_star 0| - |u_star 1|)| / 4 := by
              simp only [δ_diag, hne, ne_eq, not_false_eq_true, ↓reduceIte]
            have habs : |(|u_star 0| - |u_star 1|)| = |u_star 0| - |u_star 1| :=
              abs_of_pos (by linarith)
            linarith
          refine hFinish1 δ_safe (-σ_r) (Equiv.swap 0 1) ![σ_r * s_M * su0, 1, σ_r * s_2]
            hδ_pos hδ_le_ε (hSign_neg hσ_r_sign)
            (hVec_sign (hSign_mul (hSign_mul hσ_r_sign hs_M) hsu0) (Or.inl rfl)
              (hSign_mul hσ_r_sign hs_2)) ?_
          intro dv hdv
          rw [hInModel_II dv hdv, hLocalDist_both hδ_le_18 hM_eq hZ_eq hdv,
              hLocalM_0 hδ_le_18 h10_lt hδ_gap hdv]
          have hsw1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
          have hsw2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
          rw [hsw1, hsw2, hVec0, hVec2]
          rw [hSignMaxEqMin hσ_r_sign (s_M * (su0 * dv 0)) (s_2 * dv 2),
              show σ_r * (s_M * (su0 * dv 0)) = (σ_r * s_M * su0) * dv 0 by ring,
              show σ_r * (s_2 * dv 2) = (σ_r * s_2) * dv 2 by ring]


theorem tst_tet_bary_frame_and_ray_reduction : ∀ (T : Tet3) (inV0 : Fin 4 → Bool) (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ) (target_sgn : ℝ),
      0 < tetDet T →
      (target_sgn = 1 ∨ target_sgn = -1) →
      (∃ i : Fin 4, inV0 i = true) →
      (∃ j : Fin 4, inV0 j = false) →
      (let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
       (∀ i : Fin 4, ℓ_C (vtx i) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) →
       (∀ i : Fin 4, inV0 i = true → ℓ_B (vtx i) < 0) →
       (∀ i j : Fin 4, inV0 i = true → inV0 j = false →
         3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) ∧
         3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) ∧
         3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i)) →
       (∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k)) →
       (let Δ_T := polyCellSet (tetCell T)
        let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
        let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
        let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
        let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
          ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
        let P_C := {y : R3 | y ∈ Δ_T ∧ ℓ_C y = 0 ∧ ℓ_A y ≤ 0}
        let P_A := {y : R3 | y ∈ Δ_T ∧ ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}
        let P_B := {y : R3 | y ∈ Δ_T ∧ ℓ_B y = 0 ∧ 0 ≤ ℓ_A y}
        let S_T := {y : R3 | y ∈ Δ_T ∧ L_max y = 0}
        (∃ b_aff : Fin 4 → (R3 →ᵃ[ℝ] ℝ),
          (∀ y : R3, (∑ k : Fin 4, b_aff k y) = 1 ∧ (∑ k : Fin 4, b_aff k y • vtx k) = y) ∧
          (∀ k m : Fin 4, b_aff k (vtx m) = if k = m then 1 else 0) ∧
          Δ_T = {y : R3 | ∀ k : Fin 4, 0 ≤ b_aff k y} ∧
          interior Δ_T = {y : R3 | ∀ k : Fin 4, 0 < b_aff k y} ∧
          IsCompact Δ_T ∧
          (∀ m : Fin 4,
            convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3) =
              {y : R3 | y ∈ Δ_T ∧ b_aff m y = 0})) ∧
        (∀ y ∈ Δ_T, (3 / 2 : ℝ) * ℓ_C y ≤ ℓ_B y - ℓ_A y) ∧
        S_T = P_C ∪ {y : R3 | y ∈ P_A ∧ ∃ z ∈ P_A, ℓ_C z < 0} ∪
          {y : R3 | y ∈ P_B ∧ ∃ z ∈ P_B, 0 < ℓ_A z} ∧
        (S_T ∩ interior Δ_T).Nonempty ∧
        IsPreconnected (S_T ∩ interior Δ_T) ∧
        S_T ⊆ closure (S_T ∩ interior Δ_T) ∧
        (∀ v ∈ S_T, v ∉ interior Δ_T →
          (∃ i j : Fin 4, inV0 i = true ∧ inV0 j = false ∧
            v ∈ openSegment ℝ (vtx i) (vtx j) ∧ L_max v = 0) ∨
          (∃ m : Fin 4,
            let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
            v ∈ F_m ∧
            (∀ i : Fin 4, i ≠ m → ∀ j : Fin 4, j ≠ m → i ≠ j → v ∉ segment ℝ (vtx i) (vtx j)) ∧
            L_max v = 0)) ∧
        3 / 10 ≤ ℓ_C.linear ξ_T ∧
        3 / 10 ≤ ℓ_A.linear ξ_T ∧
        3 / 10 ≤ ℓ_B.linear ξ_T ∧
        (∃ (proj_lin : R3 →ₗ[ℝ] ℝ × ℝ) (κ_det : ℝ),
          0 < κ_det ∧
          proj_lin ξ_T = (0, 0) ∧
          (∀ u v : R3, target_sgn * det3Vec u ξ_T v = κ_det * det2D (proj_lin u) (proj_lin v)) ∧
          Set.InjOn proj_lin {y : R3 | L_max y = 0} ∧
          (∀ ℓ : R3 →ᵃ[ℝ] ℝ, 0 < ℓ.linear ξ_T →
            ∃ sec_l : (ℝ × ℝ) →ᵃ[ℝ] R3,
              (∀ p : ℝ × ℝ, ℓ (sec_l p) = 0 ∧ proj_lin (sec_l p) = p) ∧
              (∀ y : R3, ℓ y = 0 → sec_l (proj_lin y) = y)) ∧
          (∀ y₀ ∈ S_T ∩ interior Δ_T, ∃ ρ > 0,
            Metric.ball (proj_lin y₀) ρ ⊆ proj_lin '' (S_T ∩ interior Δ_T))))) :=
by
  classical
  intro T inV0 ℓ_C ℓ_A ℓ_B target_sgn hDet hSgn hexV0 hexV1 vtx hℓC_vtx hℓB_V0 hSlope hDom
  dsimp only
  let Δ_T := polyCellSet (tetCell T)
  let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
  let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
  let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
  let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
    ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
  let P_C := {y : R3 | y ∈ Δ_T ∧ ℓ_C y = 0 ∧ ℓ_A y ≤ 0}
  let P_A := {y : R3 | y ∈ Δ_T ∧ ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}
  let P_B := {y : R3 | y ∈ Δ_T ∧ ℓ_B y = 0 ∧ 0 ≤ ℓ_A y}
  let S_T := {y : R3 | y ∈ Δ_T ∧ L_max y = 0}

  
  
  
  have hInner : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have hNormSq : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]

  have hCross0 : ∀ u v : R3, (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := fun _ _ => rfl
  have hCross1 : ∀ u v : R3, (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := fun _ _ => rfl
  have hCross2 : ∀ u v : R3, (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := fun _ _ => rfl

  have hAffEval0 : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x : R3), f x = f.linear x + f 0 := by
    intro f x
    simpa [vadd_eq_add] using f.map_vadd (0 : R3) x

  have hAffSub : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x y : R3), f x - f y = f.linear (x - y) := by
    intro f x y
    simpa [vsub_eq_sub] using (f.linear_apply_vsub x y).symm

  have hAffShift : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x v : R3) (t : ℝ),
      f (x + t • v) = f x + t * f.linear v := by
    intro f x v t
    have h := f.map_vadd x (t • v)
    simp only [vadd_eq_add, map_smul, smul_eq_mul] at h
    rw [add_comm x (t • v)]
    linarith

  have hAffCombo : ∀ (S : Finset (Fin 4)) (w : Fin 4 → ℝ) (z : Fin 4 → R3) (f : R3 →ᵃ[ℝ] ℝ),
      ∑ i ∈ S, w i = 1 → f (∑ i ∈ S, w i • z i) = ∑ i ∈ S, w i * f (z i) := by
    intro S w z f hw
    rw [hAffEval0 f, map_sum]
    have hf0 : f 0 = (∑ i ∈ S, w i) * f 0 := by rw [hw, one_mul]
    rw [hf0, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, ← mul_add, ← hAffEval0 f (z i)]

  have hStrictMaxMin : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ},
      a₁ < a₂ → b₁ < b₂ → c₁ < c₂ →
      max (min a₁ b₁) c₁ < max (min a₂ b₂) c₂ := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc
    have hmin : min a₁ b₁ < min a₂ b₂ :=
      lt_min (lt_of_le_of_lt (min_le_left _ _) ha) (lt_of_le_of_lt (min_le_right _ _) hb)
    exact max_lt (lt_of_lt_of_le hmin (le_max_left _ _)) (lt_of_lt_of_le hc (le_max_right _ _))

  
  
  
  let D : ℝ := tetDet T
  have hD_pos : 0 < D := hDet
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let n₁ : R3 := tetNormal1 T
  let n₂ : R3 := tetNormal2 T
  let n₃ : R3 := tetNormal3 T
  let mkBaryAff : R3 → (R3 →ᵃ[ℝ] ℝ) := fun n =>
    (D⁻¹ • (innerSL ℝ n).toLinearMap).toAffineMap -
      AffineMap.const ℝ R3 (D⁻¹ * inner ℝ n T.1)
  let φ₁ : R3 →ᵃ[ℝ] ℝ := mkBaryAff n₁
  let φ₂ : R3 →ᵃ[ℝ] ℝ := mkBaryAff n₂
  let φ₃ : R3 →ᵃ[ℝ] ℝ := mkBaryAff n₃
  let φ₀ : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (1 : ℝ) - φ₁ - φ₂ - φ₃
  let b_aff : Fin 4 → (R3 →ᵃ[ℝ] ℝ) := ![φ₀, φ₁, φ₂, φ₃]

  have hMkBaryEval : ∀ (n y : R3), mkBaryAff n y = D⁻¹ * inner ℝ n (y - T.1) := by
    intro n y
    change D⁻¹ * inner ℝ n y - D⁻¹ * inner ℝ n T.1 = D⁻¹ * inner ℝ n (y - T.1)
    rw [inner_sub_right]
    ring

  have hCrossDotSelf1 : ∀ u v : R3, inner ℝ (crossR3 u v) u = 0 := by
    intro u v; rw [hInner, hCross0, hCross1, hCross2]; ring
  have hCrossDotSelf2 : ∀ u v : R3, inner ℝ (crossR3 u v) v = 0 := by
    intro u v; rw [hInner, hCross0, hCross1, hCross2]; ring
  have hCrossDotDet1 : ∀ u₁ u₂ u₃ : R3, inner ℝ (crossR3 u₂ u₃) u₁ = det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃; rw [hInner, hCross0, hCross1, hCross2, det3Vec]; ring
  have hCrossDotDet2 : ∀ u₁ u₂ u₃ : R3, inner ℝ (crossR3 u₃ u₁) u₂ = det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃; rw [hInner, hCross0, hCross1, hCross2, det3Vec]; ring
  have hCrossDotDet3 : ∀ u₁ u₂ u₃ : R3, inner ℝ (crossR3 u₁ u₂) u₃ = det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃; rw [hInner, hCross0, hCross1, hCross2, det3Vec]; ring

  have hCramerPoly : ∀ (u₁ u₂ u₃ w : R3) (c : Fin 3),
      inner ℝ (crossR3 u₂ u₃) w * u₁ c +
      inner ℝ (crossR3 u₃ u₁) w * u₂ c +
      inner ℝ (crossR3 u₁ u₂) w * u₃ c =
      det3Vec u₁ u₂ u₃ * w c := by
    intro u₁ u₂ u₃ w c
    fin_cases c
    · change inner ℝ (crossR3 u₂ u₃) w * u₁ 0 + inner ℝ (crossR3 u₃ u₁) w * u₂ 0 +
        inner ℝ (crossR3 u₁ u₂) w * u₃ 0 = det3Vec u₁ u₂ u₃ * w 0
      rw [hInner, hInner, hInner, hCross0, hCross1, hCross2,
          hCross0, hCross1, hCross2, hCross0, hCross1, hCross2, det3Vec]; ring
    · change inner ℝ (crossR3 u₂ u₃) w * u₁ 1 + inner ℝ (crossR3 u₃ u₁) w * u₂ 1 +
        inner ℝ (crossR3 u₁ u₂) w * u₃ 1 = det3Vec u₁ u₂ u₃ * w 1
      rw [hInner, hInner, hInner, hCross0, hCross1, hCross2,
          hCross0, hCross1, hCross2, hCross0, hCross1, hCross2, det3Vec]; ring
    · change inner ℝ (crossR3 u₂ u₃) w * u₁ 2 + inner ℝ (crossR3 u₃ u₁) w * u₂ 2 +
        inner ℝ (crossR3 u₁ u₂) w * u₃ 2 = det3Vec u₁ u₂ u₃ * w 2
      rw [hInner, hInner, hInner, hCross0, hCross1, hCross2,
          hCross0, hCross1, hCross2, hCross0, hCross1, hCross2, det3Vec]; ring

  have hb_sum : ∀ y : R3, (∑ k : Fin 4, b_aff k y) = 1 ∧ (∑ k : Fin 4, b_aff k y • vtx k) = y := by
    intro y
    constructor
    · rw [Fin.sum_univ_four]
      change (1 - φ₁ y - φ₂ y - φ₃ y) + φ₁ y + φ₂ y + φ₃ y = 1
      ring
    · rw [Fin.sum_univ_four]
      ext c
      change ((1 - φ₁ y - φ₂ y - φ₃ y) • T.1 + φ₁ y • T.2.1 + φ₂ y • T.2.2.1 + φ₃ y • T.2.2.2) c = y c
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hφ1 : φ₁ y = D⁻¹ * inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (y - T.1) :=
        hMkBaryEval n₁ y
      have hφ2 : φ₂ y = D⁻¹ * inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (y - T.1) :=
        hMkBaryEval n₂ y
      have hφ3 : φ₃ y = D⁻¹ * inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (y - T.1) :=
        hMkBaryEval n₃ y
      rw [hφ1, hφ2, hφ3]
      have hcr := hCramerPoly (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (y - T.1) c
      simp only [PiLp.sub_apply] at hcr
      have hD_eq : D = det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) := rfl
      rw [← hD_eq] at hcr
      calc (1 - D⁻¹ * inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (y - T.1) -
              D⁻¹ * inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (y - T.1) -
              D⁻¹ * inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (y - T.1)) * T.1 c +
            D⁻¹ * inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (y - T.1) * T.2.1 c +
            D⁻¹ * inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (y - T.1) * T.2.2.1 c +
            D⁻¹ * inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (y - T.1) * T.2.2.2 c
          = T.1 c + D⁻¹ * (inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (y - T.1) * (T.2.1 c - T.1 c) +
              inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (y - T.1) * (T.2.2.1 c - T.1 c) +
              inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (y - T.1) * (T.2.2.2 c - T.1 c)) := by ring
        _ = T.1 c + D⁻¹ * (D * (y c - T.1 c)) := by rw [hcr]
        _ = y c := by field_simp [hD_ne]; ring

  have hb_vtx : ∀ k m : Fin 4, b_aff k (vtx m) = if k = m then 1 else 0 := by
    have hφ1_0 : φ₁ T.1 = 0 := by rw [hMkBaryEval, sub_self, inner_zero_right, mul_zero]
    have hφ2_0 : φ₂ T.1 = 0 := by rw [hMkBaryEval, sub_self, inner_zero_right, mul_zero]
    have hφ3_0 : φ₃ T.1 = 0 := by rw [hMkBaryEval, sub_self, inner_zero_right, mul_zero]
    have hφ1_1 : φ₁ T.2.1 = 1 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 1
      rw [hCrossDotDet1]; exact inv_mul_cancel₀ hD_ne
    have hφ1_2 : φ₁ T.2.2.1 = 0 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 0
      rw [hCrossDotSelf1, mul_zero]
    have hφ1_3 : φ₁ T.2.2.2 = 0 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 0
      rw [hCrossDotSelf2, mul_zero]
    have hφ2_1 : φ₂ T.2.1 = 0 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 0
      rw [hCrossDotSelf2, mul_zero]
    have hφ2_2 : φ₂ T.2.2.1 = 1 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 1
      rw [hCrossDotDet2]; exact inv_mul_cancel₀ hD_ne
    have hφ2_3 : φ₂ T.2.2.2 = 0 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 0
      rw [hCrossDotSelf1, mul_zero]
    have hφ3_1 : φ₃ T.2.1 = 0 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 0
      rw [hCrossDotSelf1, mul_zero]
    have hφ3_2 : φ₃ T.2.2.1 = 0 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 0
      rw [hCrossDotSelf2, mul_zero]
    have hφ3_3 : φ₃ T.2.2.2 = 1 := by
      rw [hMkBaryEval]; change D⁻¹ * inner ℝ (crossR3 _ _) _ = 1
      rw [hCrossDotDet3]; exact inv_mul_cancel₀ hD_ne
    intro k m
    fin_cases k <;> fin_cases m <;>
      simp [b_aff, vtx, φ₀, hφ1_0, hφ2_0, hφ3_0, hφ1_1, hφ1_2, hφ1_3,
            hφ2_1, hφ2_2, hφ2_3, hφ3_1, hφ3_2, hφ3_3]

  have hΔ_eq : Δ_T = {y : R3 | ∀ k : Fin 4, 0 ≤ b_aff k y} := by
    ext y
    simp only [Δ_T, polyCellSet, tetCell, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    have hDinv_pos : 0 < D⁻¹ := inv_pos.mpr hD_pos
    have h1 : (inner ℝ (-n₁) y ≤ inner ℝ (-n₁) T.1) ↔ 0 ≤ φ₁ y := by
      rw [inner_neg_left, inner_neg_left, hMkBaryEval]
      constructor
      · intro h
        have hsub : 0 ≤ inner ℝ n₁ (y - T.1) := by rw [inner_sub_right]; linarith
        exact mul_nonneg (le_of_lt hDinv_pos) hsub
      · intro h
        have hsub : 0 ≤ inner ℝ n₁ (y - T.1) :=
          (mul_nonneg_iff_of_pos_left hDinv_pos).mp h
        rw [inner_sub_right] at hsub; linarith
    have h2 : (inner ℝ (-n₂) y ≤ inner ℝ (-n₂) T.1) ↔ 0 ≤ φ₂ y := by
      rw [inner_neg_left, inner_neg_left, hMkBaryEval]
      constructor
      · intro h
        have hsub : 0 ≤ inner ℝ n₂ (y - T.1) := by rw [inner_sub_right]; linarith
        exact mul_nonneg (le_of_lt hDinv_pos) hsub
      · intro h
        have hsub : 0 ≤ inner ℝ n₂ (y - T.1) :=
          (mul_nonneg_iff_of_pos_left hDinv_pos).mp h
        rw [inner_sub_right] at hsub; linarith
    have h3 : (inner ℝ (-n₃) y ≤ inner ℝ (-n₃) T.1) ↔ 0 ≤ φ₃ y := by
      rw [inner_neg_left, inner_neg_left, hMkBaryEval]
      constructor
      · intro h
        have hsub : 0 ≤ inner ℝ n₃ (y - T.1) := by rw [inner_sub_right]; linarith
        exact mul_nonneg (le_of_lt hDinv_pos) hsub
      · intro h
        have hsub : 0 ≤ inner ℝ n₃ (y - T.1) :=
          (mul_nonneg_iff_of_pos_left hDinv_pos).mp h
        rw [inner_sub_right] at hsub; linarith
    have h0 : (inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + D) ↔ 0 ≤ φ₀ y := by
      have hsum_inner : inner ℝ (tetNormal0 T) y - inner ℝ (tetNormal0 T) T.1 =
          D * (φ₁ y + φ₂ y + φ₃ y) := by
        rw [← inner_sub_right]
        change inner ℝ (n₁ + n₂ + n₃) (y - T.1) = D * (φ₁ y + φ₂ y + φ₃ y)
        rw [inner_add_left, inner_add_left, hMkBaryEval, hMkBaryEval, hMkBaryEval]
        field_simp [hD_ne]
      change (inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + D) ↔
        0 ≤ 1 - φ₁ y - φ₂ y - φ₃ y
      constructor
      · intro h
        have hle : D * (φ₁ y + φ₂ y + φ₃ y) ≤ D * 1 := by linarith
        have hle1 : φ₁ y + φ₂ y + φ₃ y ≤ 1 := le_of_mul_le_mul_left hle hD_pos
        linarith
      · intro h
        have hle1 : φ₁ y + φ₂ y + φ₃ y ≤ 1 := by linarith
        have hle : D * (φ₁ y + φ₂ y + φ₃ y) ≤ D * 1 :=
          mul_le_mul_of_nonneg_left hle1 (le_of_lt hD_pos)
        linarith
    change (inner ℝ (-n₁) y ≤ inner ℝ (-n₁) T.1 ∧
            inner ℝ (-n₂) y ≤ inner ℝ (-n₂) T.1 ∧
            inner ℝ (-n₃) y ≤ inner ℝ (-n₃) T.1 ∧
            inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + D) ↔
      ∀ k : Fin 4, 0 ≤ b_aff k y
    rw [h1, h2, h3, h0]
    constructor
    · rintro ⟨hp1, hp2, hp3, hp0⟩ k
      fin_cases k <;> assumption
    · intro hk
      exact ⟨hk 1, hk 2, hk 3, hk 0⟩

  have hHullSub : ∀ S : Finset (Fin 4),
      convexHull ℝ ((S.image vtx : Finset R3) : Set R3) =
        {y : R3 | y ∈ Δ_T ∧ ∀ k : Fin 4, k ∉ S → b_aff k y = 0} := by
    intro S
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro x hx
        rw [Finset.coe_image] at hx
        rcases hx with ⟨i, hi, rfl⟩
        rw [Set.mem_setOf_eq, hΔ_eq]
        refine ⟨fun k => ?_, fun k hk => ?_⟩
        · rw [hb_vtx]; split_ifs <;> norm_num
        · rw [hb_vtx, if_neg]
          intro hEq; exact hk (hEq ▸ hi)
      · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        rw [Set.mem_setOf_eq, hΔ_eq] at hy₁ hy₂ ⊢
        refine ⟨fun k => ?_, fun k hk => ?_⟩
        · rw [Convex.combo_affine_apply hab]
          simp only [smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hy₁.1 k)) (mul_nonneg hb (hy₂.1 k))
        · rw [Convex.combo_affine_apply hab]
          simp only [smul_eq_mul, hy₁.2 k hk, hy₂.2 k hk, mul_zero, add_zero]
    · intro y hy
      rw [Set.mem_setOf_eq, hΔ_eq] at hy
      rcases hy with ⟨hy_nonneg, hy_zero⟩
      have hsum_w : ∑ i ∈ S, b_aff i y = 1 := by
        calc ∑ i ∈ S, b_aff i y = ∑ k : Fin 4, b_aff k y :=
              Finset.sum_subset S.subset_univ (fun k _ hk => hy_zero k hk)
          _ = 1 := (hb_sum y).1
      have hsum_v : ∑ i ∈ S, b_aff i y • vtx i = y := by
        calc ∑ i ∈ S, b_aff i y • vtx i = ∑ k : Fin 4, b_aff k y • vtx k :=
              Finset.sum_subset S.subset_univ (fun k _ hk => by rw [hy_zero k hk, zero_smul])
          _ = y := (hb_sum y).2
      have hcm : S.centerMass (fun i => b_aff i y) vtx = y := by
        simp only [Finset.centerMass, hsum_w, inv_one, one_smul, hsum_v]
      rw [← hcm]
      refine S.centerMass_mem_convexHull (fun i _ => hy_nonneg i) (by rw [hsum_w]; exact zero_lt_one) ?_
      intro i hi
      rw [Finset.coe_image]
      exact Set.mem_image_of_mem vtx hi

  have hComp_Δ : IsCompact Δ_T := by
    have hClosed_Δ : IsClosed Δ_T := by
      have hEqInter : Δ_T = ⋂ k : Fin 4, (b_aff k) ⁻¹' Set.Ici (0 : ℝ) := by
        rw [hΔ_eq]; ext y; simp
      rw [hEqInter]
      exact isClosed_iInter fun k =>
        isClosed_Ici.preimage (b_aff k).continuous_of_finiteDimensional
    refine IsCompact.of_isClosed_subset
      (isCompact_closedBall (0 : R3) (∑ k : Fin 4, ‖vtx k‖)) hClosed_Δ ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [hΔ_eq] at hy
    have hbk_le1 : ∀ k : Fin 4, b_aff k y ≤ 1 := by
      intro k
      calc b_aff k y ≤ ∑ m : Fin 4, b_aff m y :=
            Finset.single_le_sum (fun m _ => hy m) (Finset.mem_univ k)
        _ = 1 := (hb_sum y).1
    calc ‖y‖ = ‖∑ k : Fin 4, b_aff k y • vtx k‖ := by rw [(hb_sum y).2]
      _ ≤ ∑ k : Fin 4, ‖b_aff k y • vtx k‖ := norm_sum_le _ _
      _ = ∑ k : Fin 4, b_aff k y * ‖vtx k‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hy k)]
      _ ≤ ∑ k : Fin 4, 1 * ‖vtx k‖ :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (hbk_le1 k) (norm_nonneg (vtx k))
      _ = ∑ k : Fin 4, ‖vtx k‖ := by simp

  have hFm_eq : ∀ m : Fin 4,
      convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3) =
        {y : R3 | y ∈ Δ_T ∧ b_aff m y = 0} := by
    intro m
    rw [hHullSub (Finset.univ.erase m)]
    ext y
    simp only [Set.mem_setOf_eq, Finset.mem_erase, Finset.mem_univ, and_true, not_not, forall_eq]

  have hInt_eq : interior Δ_T = {y : R3 | ∀ k : Fin 4, 0 < b_aff k y} := by
    apply Set.Subset.antisymm
    · intro y hy
      have hyΔ : ∀ k : Fin 4, 0 ≤ b_aff k y := by
        have h := interior_subset hy; rwa [hΔ_eq] at h
      obtain ⟨r, hr_pos, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
      intro k
      by_contra hle
      have hbk0 : b_aff k y = 0 := le_antisymm (not_lt.mp hle) (hyΔ k)
      let j : Fin 4 := k + 1
      have hjk : k ≠ j := by fin_cases k <;> decide
      let d : R3 := vtx j - vtx k
      have hden_pos : 0 < 2 * (‖d‖ + 1) := by linarith [norm_nonneg d]
      let ε : ℝ := r / (2 * (‖d‖ + 1))
      have hε_pos : 0 < ε := div_pos hr_pos hden_pos
      let z : R3 := y + ε • d
      have hz_ball : z ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - y = ε • d := add_sub_cancel_left y (ε • d)
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
        have hlt1 : ‖d‖ < 2 * (‖d‖ + 1) := by linarith [norm_nonneg d]
        calc ε * ‖d‖ = r * (‖d‖ / (2 * (‖d‖ + 1))) := by dsimp [ε]; ring
          _ < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden_pos).mpr hlt1) hr_pos
          _ = r := mul_one r
      have hzΔ : ∀ m : Fin 4, 0 ≤ b_aff m z := by
        have h := hBall hz_ball; rwa [hΔ_eq] at h
      have hbk_z : b_aff k z = -ε := by
        dsimp only [z, d]
        rw [hAffShift, ← hAffSub, hb_vtx k j, hb_vtx k k, if_neg hjk, if_pos rfl, hbk0]
        ring
      linarith [hzΔ k]
    · have hOpenSet : IsOpen {y : R3 | ∀ k : Fin 4, 0 < b_aff k y} := by
        have hEqInter : {y : R3 | ∀ k : Fin 4, 0 < b_aff k y} =
            ⋂ k : Fin 4, (b_aff k) ⁻¹' Set.Ioi (0 : ℝ) := by
          ext y; simp
        rw [hEqInter]
        exact isOpen_iInter_of_finite fun k =>
          isOpen_Ioi.preimage (b_aff k).continuous_of_finiteDimensional
      refine interior_maximal (fun y hy => ?_) hOpenSet
      rw [hΔ_eq]
      exact fun k => le_of_lt (hy k)

  
  
  
  have hAffBary : ∀ (f : R3 →ᵃ[ℝ] ℝ) (y : R3),
      f y = ∑ k : Fin 4, b_aff k y * f (vtx k) := by
    intro f y
    conv_lhs => rw [← (hb_sum y).2]
    exact hAffCombo Finset.univ (fun k => b_aff k y) vtx f (hb_sum y).1

  have hDom_all : ∀ y ∈ Δ_T, (3 / 2 : ℝ) * ℓ_C y ≤ ℓ_B y - ℓ_A y := by
    intro y hy
    rw [hΔ_eq] at hy
    rw [hAffBary ℓ_C y, hAffBary ℓ_B y, hAffBary ℓ_A y]
    have hDiff : (∑ k : Fin 4, b_aff k y * ℓ_B (vtx k)) - (∑ k : Fin 4, b_aff k y * ℓ_A (vtx k)) -
        (3 / 2 : ℝ) * (∑ k : Fin 4, b_aff k y * ℓ_C (vtx k)) =
        ∑ k : Fin 4, b_aff k y * (ℓ_B (vtx k) - ℓ_A (vtx k) - (3 / 2 : ℝ) * ℓ_C (vtx k)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hNonneg : 0 ≤ ∑ k : Fin 4, b_aff k y * (ℓ_B (vtx k) - ℓ_A (vtx k) - (3 / 2 : ℝ) * ℓ_C (vtx k)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hy k) (by linarith [hDom k])
    linarith

  have hS_union : S_T = P_C ∪ {y : R3 | y ∈ P_A ∧ ∃ z ∈ P_A, ℓ_C z < 0} ∪
      {y : R3 | y ∈ P_B ∧ ∃ z ∈ P_B, 0 < ℓ_A z} := by
    have hPA_into : ∀ y : R3, y ∈ P_A →
        y ∈ P_C ∪ {y : R3 | y ∈ P_A ∧ ∃ z ∈ P_A, ℓ_C z < 0} := by
      intro y hyPA
      by_cases hG : ∃ z ∈ P_A, ℓ_C z < 0
      · exact Or.inr ⟨hyPA, hG⟩
      · push_neg at hG
        have hCy0 : ℓ_C y = 0 := le_antisymm hyPA.2.2.1 (hG y hyPA)
        exact Or.inl ⟨hyPA.1, hCy0, le_of_eq hyPA.2.1⟩
    ext y
    constructor
    · rintro ⟨hyΔ, hLy⟩
      have hDom_y := hDom_all y hyΔ
      have hmin_le : min (ℓ_A y) (ℓ_B y) ≤ 0 := by
        calc min (ℓ_A y) (ℓ_B y) ≤ max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) := le_max_left _ _
          _ = 0 := hLy
      have hC_le : ℓ_C y ≤ 0 := by
        calc ℓ_C y ≤ max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) := le_max_right _ _
          _ = 0 := hLy
      rcases max_choice (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) with hmax_min | hmax_C
      · have hmin0 : min (ℓ_A y) (ℓ_B y) = 0 := hmax_min.symm.trans hLy
        have hA_nonneg : 0 ≤ ℓ_A y := by linarith [min_le_left (ℓ_A y) (ℓ_B y)]
        have hB_nonneg : 0 ≤ ℓ_B y := by linarith [min_le_right (ℓ_A y) (ℓ_B y)]
        rcases min_choice (ℓ_A y) (ℓ_B y) with hmin_A | hmin_B
        · have hAy0 : ℓ_A y = 0 := hmin_A.symm.trans hmin0
          exact Or.inl (hPA_into y ⟨hyΔ, hAy0, hC_le, hB_nonneg⟩)
        · have hBy0 : ℓ_B y = 0 := hmin_B.symm.trans hmin0
          have hyPB : y ∈ P_B := ⟨hyΔ, hBy0, hA_nonneg⟩
          by_cases hGB : ∃ z ∈ P_B, 0 < ℓ_A z
          · exact Or.inr ⟨hyPB, hGB⟩
          · push_neg at hGB
            have hAy0 : ℓ_A y = 0 := le_antisymm (hGB y hyPB) hA_nonneg
            exact Or.inl (hPA_into y ⟨hyΔ, hAy0, hC_le, hB_nonneg⟩)
      · have hCy0 : ℓ_C y = 0 := hmax_C.symm.trans hLy
        have hAB : ℓ_A y ≤ ℓ_B y := by linarith
        have hAy_le : ℓ_A y ≤ 0 := by rwa [min_eq_left hAB] at hmin_le
        exact Or.inl (Or.inl ⟨hyΔ, hCy0, hAy_le⟩)
    · rintro ((hyPC | ⟨hyPA, _⟩) | ⟨hyPB, _⟩)
      · rcases hyPC with ⟨hyΔ, hCy0, hAy_le⟩
        refine ⟨hyΔ, ?_⟩
        change max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
        rw [hCy0]
        exact max_eq_right (le_trans (min_le_left _ _) hAy_le)
      · rcases hyPA with ⟨hyΔ, hAy0, hCy_le, hBy_nonneg⟩
        refine ⟨hyΔ, ?_⟩
        change max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
        rw [hAy0, min_eq_left hBy_nonneg]
        exact max_eq_left hCy_le
      · rcases hyPB with ⟨hyΔ, hBy0, hAy_nonneg⟩
        have hDom_y := hDom_all y hyΔ
        have hCy_le : ℓ_C y ≤ 0 := by linarith
        refine ⟨hyΔ, ?_⟩
        change max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
        rw [hBy0, min_eq_right hAy_nonneg]
        exact max_eq_left hCy_le

  have hDisjV01 : Disjoint V0_fin V1_fin := by
    rw [Finset.disjoint_left]
    intro k hk0 hk1
    simp only [V0_fin, V1_fin, Finset.mem_filter] at hk0 hk1
    rw [hk0.2] at hk1; exact Bool.noConfusion hk1.2

  have hUnionV01 : V0_fin ∪ V1_fin = Finset.univ := by
    ext k
    simp only [V0_fin, V1_fin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases inV0 k <;> simp

  have hSumSplit : ∀ {M : Type} [AddCommMonoid M] (g : Fin 4 → M),
      (∑ k : Fin 4, g k) = (∑ i ∈ V0_fin, g i) + (∑ j ∈ V1_fin, g j) := by
    intro M _ g
    rw [← Finset.sum_union hDisjV01, hUnionV01]

  have hV0_nonempty : V0_fin.Nonempty := by
    rcases hexV0 with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hV1_nonempty : V1_fin.Nonempty := by
    rcases hexV1 with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

  have hV0_card_pos : (0 : ℝ) < (V0_fin.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hV0_nonempty)
  have hV1_card_pos : (0 : ℝ) < (V1_fin.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hV1_nonempty)

  let c₀ : R3 := (V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i
  let c₁ : R3 := (V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j

  let Δ_V0 : Set R3 := {p : R3 | p ∈ Δ_T ∧ ∀ j ∈ V1_fin, b_aff j p = 0}
  let Δ_V1 : Set R3 := {q : R3 | q ∈ Δ_T ∧ ∀ i ∈ V0_fin, b_aff i q = 0}
  let Δ_V0_int : Set R3 := {p : R3 | p ∈ Δ_V0 ∧ ∀ i ∈ V0_fin, 0 < b_aff i p}
  let Δ_V1_int : Set R3 := {q : R3 | q ∈ Δ_V1 ∧ ∀ j ∈ V1_fin, 0 < b_aff j q}

  have hb_c0 : ∀ k : Fin 4,
      b_aff k c₀ = if k ∈ V0_fin then (V0_fin.card : ℝ)⁻¹ else 0 := by
    intro k
    have hc0_eq : c₀ = ∑ i ∈ V0_fin, (V0_fin.card : ℝ)⁻¹ • vtx i := Finset.smul_sum
    have hw0 : ∑ _i ∈ V0_fin, (V0_fin.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hV0_card_pos.ne']
    rw [hc0_eq, hAffCombo V0_fin (fun _ => (V0_fin.card : ℝ)⁻¹) vtx (b_aff k) hw0]
    by_cases hk : k ∈ V0_fin
    · rw [if_pos hk, Finset.sum_eq_single k]
      · rw [hb_vtx k k, if_pos rfl, mul_one]
      · intro i _ hik; rw [hb_vtx k i, if_neg hik.symm, mul_zero]
      · intro hnk; exact absurd hk hnk
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hki : k ≠ i := fun hEq => hk (hEq ▸ hi)
      rw [hb_vtx k i, if_neg hki, mul_zero]

  have hb_c1 : ∀ k : Fin 4,
      b_aff k c₁ = if k ∈ V1_fin then (V1_fin.card : ℝ)⁻¹ else 0 := by
    intro k
    have hc1_eq : c₁ = ∑ j ∈ V1_fin, (V1_fin.card : ℝ)⁻¹ • vtx j := Finset.smul_sum
    have hw1 : ∑ _j ∈ V1_fin, (V1_fin.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hV1_card_pos.ne']
    rw [hc1_eq, hAffCombo V1_fin (fun _ => (V1_fin.card : ℝ)⁻¹) vtx (b_aff k) hw1]
    by_cases hk : k ∈ V1_fin
    · rw [if_pos hk, Finset.sum_eq_single k]
      · rw [hb_vtx k k, if_pos rfl, mul_one]
      · intro j _ hjk; rw [hb_vtx k j, if_neg hjk.symm, mul_zero]
      · intro hnk; exact absurd hk hnk
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hkj : k ≠ j := fun hEq => hk (hEq ▸ hj)
      rw [hb_vtx k j, if_neg hkj, mul_zero]

  have hc0_int : c₀ ∈ Δ_V0_int := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hΔ_eq]; intro k; rw [hb_c0 k]
      split_ifs
      · exact le_of_lt (inv_pos.mpr hV0_card_pos)
      · exact le_rfl
    · intro j hj
      rw [hb_c0 j, if_neg (Finset.disjoint_right.mp hDisjV01 hj)]
    · intro i hi
      rw [hb_c0 i, if_pos hi]
      exact inv_pos.mpr hV0_card_pos

  have hc1_int : c₁ ∈ Δ_V1_int := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hΔ_eq]; intro k; rw [hb_c1 k]
      split_ifs
      · exact le_of_lt (inv_pos.mpr hV1_card_pos)
      · exact le_rfl
    · intro i hi
      rw [hb_c1 i, if_neg (Finset.disjoint_left.mp hDisjV01 hi)]
    · intro j hj
      rw [hb_c1 j, if_pos hj]
      exact inv_pos.mpr hV1_card_pos

  have hConvV0Int : Convex ℝ Δ_V0_int := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hΔ_eq]; intro k
      have h1 : 0 ≤ b_aff k p₁ := by have h := hp₁.1.1; rw [hΔ_eq] at h; exact h k
      have h2 : 0 ≤ b_aff k p₂ := by have h := hp₂.1.1; rw [hΔ_eq] at h; exact h k
      rw [Convex.combo_affine_apply hab]; simp only [smul_eq_mul]
      exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
    · intro j hj
      rw [Convex.combo_affine_apply hab]
      simp only [smul_eq_mul, hp₁.1.2 j hj, hp₂.1.2 j hj, mul_zero, add_zero]
    · intro i hi
      rw [Convex.combo_affine_apply hab]; simp only [smul_eq_mul]
      have h1 := hp₁.2 i hi
      have h2 := hp₂.2 i hi
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos h1) (mul_nonneg hb (le_of_lt h2))

  have hConvV1Int : Convex ℝ Δ_V1_int := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hΔ_eq]; intro k
      have h1 : 0 ≤ b_aff k q₁ := by have h := hq₁.1.1; rw [hΔ_eq] at h; exact h k
      have h2 : 0 ≤ b_aff k q₂ := by have h := hq₂.1.1; rw [hΔ_eq] at h; exact h k
      rw [Convex.combo_affine_apply hab]; simp only [smul_eq_mul]
      exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
    · intro i hi
      rw [Convex.combo_affine_apply hab]
      simp only [smul_eq_mul, hq₁.1.2 i hi, hq₂.1.2 i hi, mul_zero, add_zero]
    · intro j hj
      rw [Convex.combo_affine_apply hab]; simp only [smul_eq_mul]
      have h1 := hq₁.2 j hj
      have h2 := hq₂.2 j hj
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos h1) (mul_nonneg hb (le_of_lt h2))

  have hV0Sum : ∀ p ∈ Δ_V0, ∑ i ∈ V0_fin, b_aff i p = 1 := by
    intro p hp
    have h := (hb_sum p).1
    rw [hSumSplit (fun k => b_aff k p), Finset.sum_eq_zero (fun j hj => hp.2 j hj), add_zero] at h
    exact h

  have hV1Sum : ∀ q ∈ Δ_V1, ∑ j ∈ V1_fin, b_aff j q = 1 := by
    intro q hq
    have h := (hb_sum q).1
    rw [hSumSplit (fun k => b_aff k q), Finset.sum_eq_zero (fun i hi => hq.2 i hi), zero_add] at h
    exact h

  have hV0Aff : ∀ (f : R3 →ᵃ[ℝ] ℝ), ∀ p ∈ Δ_V0, f p = ∑ i ∈ V0_fin, b_aff i p * f (vtx i) := by
    intro f p hp
    rw [hAffBary f p, hSumSplit]
    have hz : ∑ j ∈ V1_fin, b_aff j p * f (vtx j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hp.2 j hj, zero_mul]
    rw [hz, add_zero]

  have hV1Aff : ∀ (f : R3 →ᵃ[ℝ] ℝ), ∀ q ∈ Δ_V1, f q = ∑ j ∈ V1_fin, b_aff j q * f (vtx j) := by
    intro f q hq
    rw [hAffBary f q, hSumSplit]
    have hz : ∑ i ∈ V0_fin, b_aff i q * f (vtx i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hq.2 i hi, zero_mul]
    rw [hz, zero_add]

  have hℓC_on_V0 : ∀ p ∈ Δ_V0, ℓ_C p = -(1 / 2 : ℝ) := by
    intro p hp
    rw [hV0Aff ℓ_C p hp]
    have hEq : ∀ i ∈ V0_fin, b_aff i p * ℓ_C (vtx i) = b_aff i p * (-(1 / 2 : ℝ)) := by
      intro i hi
      rw [hℓC_vtx i, if_pos (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hEq, ← Finset.sum_mul, hV0Sum p hp, one_mul]

  have hℓC_on_V1 : ∀ q ∈ Δ_V1, ℓ_C q = (1 / 2 : ℝ) := by
    intro q hq
    rw [hV1Aff ℓ_C q hq]
    have hEq : ∀ j ∈ V1_fin, b_aff j q * ℓ_C (vtx j) = b_aff j q * (1 / 2 : ℝ) := by
      intro j hj
      have hjf : inV0 j = false := (Finset.mem_filter.mp hj).2
      rw [hℓC_vtx j, hjf]; simp
    rw [Finset.sum_congr rfl hEq, ← Finset.sum_mul, hV1Sum q hq, one_mul]

  have hℓB_on_V0 : ∀ p ∈ Δ_V0, ℓ_B p < 0 := by
    intro p hp
    have hp_nonneg : ∀ k : Fin 4, 0 ≤ b_aff k p := by have h := hp.1; rwa [hΔ_eq] at h
    have hex_pos : ∃ i₀ ∈ V0_fin, 0 < b_aff i₀ p := by
      by_contra hAll
      push_neg at hAll
      have hz : ∑ i ∈ V0_fin, b_aff i p = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (hAll i hi) (hp_nonneg i)
      linarith [hV0Sum p hp]
    rcases hex_pos with ⟨i₀, hi₀, hbi₀_pos⟩
    rw [hV0Aff ℓ_B p hp, ← Finset.add_sum_erase _ _ hi₀]
    have hterm_neg : b_aff i₀ p * ℓ_B (vtx i₀) < 0 :=
      mul_neg_of_pos_of_neg hbi₀_pos (hℓB_V0 i₀ (Finset.mem_filter.mp hi₀).2)
    have hrest_nonpos : ∑ i ∈ V0_fin.erase i₀, b_aff i p * ℓ_B (vtx i) ≤ 0 :=
      Finset.sum_nonpos fun i hi =>
        mul_nonpos_of_nonneg_of_nonpos (hp_nonneg i)
          (le_of_lt (hℓB_V0 i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2))
    linarith

  have hDiffBound : ∀ (f : R3 →ᵃ[ℝ] ℝ),
      (∀ i j : Fin 4, inV0 i = true → inV0 j = false → 3 / 10 ≤ f (vtx j) - f (vtx i)) →
      ∀ p ∈ Δ_V0, ∀ q ∈ Δ_V1, 3 / 10 ≤ f q - f p := by
    intro f hf p hp q hq
    have hp_nonneg : ∀ k : Fin 4, 0 ≤ b_aff k p := by have h := hp.1; rwa [hΔ_eq] at h
    have hq_nonneg : ∀ k : Fin 4, 0 ≤ b_aff k q := by have h := hq.1; rwa [hΔ_eq] at h
    have hStep1 : ∀ i ∈ V0_fin, 3 / 10 ≤ f q - f (vtx i) := by
      intro i hi
      have hi_true : inV0 i = true := (Finset.mem_filter.mp hi).2
      have hId : f q - f (vtx i) = ∑ j ∈ V1_fin, b_aff j q * (f (vtx j) - f (vtx i)) := by
        rw [hV1Aff f q hq]
        calc (∑ j ∈ V1_fin, b_aff j q * f (vtx j)) - f (vtx i)
            = (∑ j ∈ V1_fin, b_aff j q * f (vtx j)) - (∑ j ∈ V1_fin, b_aff j q) * f (vtx i) := by
                rw [hV1Sum q hq, one_mul]
          _ = ∑ j ∈ V1_fin, b_aff j q * (f (vtx j) - f (vtx i)) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
      rw [hId]
      calc (3 / 10 : ℝ) = (∑ j ∈ V1_fin, b_aff j q) * (3 / 10) := by rw [hV1Sum q hq, one_mul]
        _ = ∑ j ∈ V1_fin, b_aff j q * (3 / 10) := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ V1_fin, b_aff j q * (f (vtx j) - f (vtx i)) :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (hf i j hi_true (Finset.mem_filter.mp hj).2) (hq_nonneg j)
    have hId2 : f q - f p = ∑ i ∈ V0_fin, b_aff i p * (f q - f (vtx i)) := by
      rw [hV0Aff f p hp]
      calc f q - (∑ i ∈ V0_fin, b_aff i p * f (vtx i))
          = (∑ i ∈ V0_fin, b_aff i p) * f q - (∑ i ∈ V0_fin, b_aff i p * f (vtx i)) := by
              rw [hV0Sum p hp, one_mul]
        _ = ∑ i ∈ V0_fin, b_aff i p * (f q - f (vtx i)) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
    rw [hId2]
    calc (3 / 10 : ℝ) = (∑ i ∈ V0_fin, b_aff i p) * (3 / 10) := by rw [hV0Sum p hp, one_mul]
      _ = ∑ i ∈ V0_fin, b_aff i p * (3 / 10) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ V0_fin, b_aff i p * (f q - f (vtx i)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hStep1 i hi) (hp_nonneg i)

  have hSlope_C : 3 / 10 ≤ ℓ_C.linear ξ_T := by
    change 3 / 10 ≤ ℓ_C.linear (c₁ - c₀)
    rw [← hAffSub ℓ_C c₁ c₀]
    exact hDiffBound ℓ_C (fun i j hi hj => (hSlope i j hi hj).1) c₀ hc0_int.1 c₁ hc1_int.1

  have hSlope_A : 3 / 10 ≤ ℓ_A.linear ξ_T := by
    change 3 / 10 ≤ ℓ_A.linear (c₁ - c₀)
    rw [← hAffSub ℓ_A c₁ c₀]
    exact hDiffBound ℓ_A (fun i j hi hj => (hSlope i j hi hj).2.1) c₀ hc0_int.1 c₁ hc1_int.1

  have hSlope_B : 3 / 10 ≤ ℓ_B.linear ξ_T := by
    change 3 / 10 ≤ ℓ_B.linear (c₁ - c₀)
    rw [← hAffSub ℓ_B c₁ c₀]
    exact hDiffBound ℓ_B (fun i j hi hj => (hSlope i j hi hj).2.2) c₀ hc0_int.1 c₁ hc1_int.1

  
  let d_A : R3 × R3 → ℝ := fun pq => max (ℓ_A pq.2 - ℓ_A pq.1) (3 / 10)
  let d_B : R3 × R3 → ℝ := fun pq => max (ℓ_B pq.2 - ℓ_B pq.1) (3 / 10)
  let t_star : R3 × R3 → ℝ := fun pq =>
    min (max (-ℓ_A pq.1 / d_A pq) (-ℓ_B pq.1 / d_B pq)) (1 / 2)
  let Φ_ray : R3 × R3 → R3 := fun pq => (1 - t_star pq) • pq.1 + t_star pq • pq.2

  have hCont_tstar : Continuous t_star := by
    have hContA1 : Continuous (fun pq : R3 × R3 => ℓ_A pq.1) :=
      ℓ_A.continuous_of_finiteDimensional.comp continuous_fst
    have hContA2 : Continuous (fun pq : R3 × R3 => ℓ_A pq.2) :=
      ℓ_A.continuous_of_finiteDimensional.comp continuous_snd
    have hContB1 : Continuous (fun pq : R3 × R3 => ℓ_B pq.1) :=
      ℓ_B.continuous_of_finiteDimensional.comp continuous_fst
    have hContB2 : Continuous (fun pq : R3 × R3 => ℓ_B pq.2) :=
      ℓ_B.continuous_of_finiteDimensional.comp continuous_snd
    have hCont_dA : Continuous d_A := (hContA2.sub hContA1).max continuous_const
    have hCont_dB : Continuous d_B := (hContB2.sub hContB1).max continuous_const
    have hdA_ne : ∀ pq : R3 × R3, d_A pq ≠ 0 := fun pq => by
      have h : (3 / 10 : ℝ) ≤ d_A pq := le_max_right _ _; linarith
    have hdB_ne : ∀ pq : R3 × R3, d_B pq ≠ 0 := fun pq => by
      have h : (3 / 10 : ℝ) ≤ d_B pq := le_max_right _ _; linarith
    exact ((hContA1.neg.div hCont_dA hdA_ne).max (hContB1.neg.div hCont_dB hdB_ne)).min continuous_const

  have hCont_Φ : Continuous Φ_ray :=
    ((continuous_const.sub hCont_tstar).smul continuous_fst).add (hCont_tstar.smul continuous_snd)

  have hRayProps : ∀ p ∈ Δ_V0, ∀ q ∈ Δ_V1,
      0 < t_star (p, q) ∧
      t_star (p, q) ≤ 1 / 2 ∧
      L_max (Φ_ray (p, q)) = 0 ∧
      (∀ s : ℝ, L_max ((1 - s) • p + s • q) = 0 → s = t_star (p, q)) ∧
      Φ_ray (p, q) ∈ S_T ∧
      (p ∈ Δ_V0_int → q ∈ Δ_V1_int → Φ_ray (p, q) ∈ S_T ∩ interior Δ_T) := by
    intro p hp q hq
    have hdA_ge : 3 / 10 ≤ ℓ_A q - ℓ_A p :=
      hDiffBound ℓ_A (fun i j hi hj => (hSlope i j hi hj).2.1) p hp q hq
    have hdB_ge : 3 / 10 ≤ ℓ_B q - ℓ_B p :=
      hDiffBound ℓ_B (fun i j hi hj => (hSlope i j hi hj).2.2) p hp q hq
    have hdA_eq : d_A (p, q) = ℓ_A q - ℓ_A p := max_eq_left hdA_ge
    have hdB_eq : d_B (p, q) = ℓ_B q - ℓ_B p := max_eq_left hdB_ge
    have hdA_pos : 0 < d_A (p, q) := by linarith
    have hdB_pos : 0 < d_B (p, q) := by linarith
    let r_A : ℝ := -ℓ_A p / d_A (p, q)
    let r_B : ℝ := -ℓ_B p / d_B (p, q)
    have hrB_pos : 0 < r_B := div_pos (neg_pos.mpr (hℓB_on_V0 p hp)) hdB_pos
    have ht_pos : 0 < t_star (p, q) :=
      lt_min (lt_of_lt_of_le hrB_pos (le_max_right r_A r_B)) (by norm_num)
    have ht_le : t_star (p, q) ≤ 1 / 2 := min_le_right _ _
    have hLineEval : ∀ (f : R3 →ᵃ[ℝ] ℝ) (s : ℝ),
        f ((1 - s) • p + s • q) = f p + s * (f q - f p) := by
      intro f s
      rw [Convex.combo_affine_apply (by ring)]
      simp only [smul_eq_mul]; ring
    have hLC_s : ∀ s : ℝ, ℓ_C ((1 - s) • p + s • q) = s - 1 / 2 := by
      intro s; rw [hLineEval ℓ_C s, hℓC_on_V0 p hp, hℓC_on_V1 q hq]; ring
    have hLA_s : ∀ s : ℝ, ℓ_A ((1 - s) • p + s • q) = (s - r_A) * d_A (p, q) := by
      intro s; rw [hLineEval ℓ_A s, ← hdA_eq]
      dsimp only [r_A]; field_simp [hdA_pos.ne']; ring
    have hLB_s : ∀ s : ℝ, ℓ_B ((1 - s) • p + s • q) = (s - r_B) * d_B (p, q) := by
      intro s; rw [hLineEval ℓ_B s, ← hdB_eq]
      dsimp only [r_B]; field_simp [hdB_pos.ne']; ring
    have hLmax_tstar : L_max (Φ_ray (p, q)) = 0 := by
      change max (min (ℓ_A ((1 - t_star (p, q)) • p + t_star (p, q) • q))
                      (ℓ_B ((1 - t_star (p, q)) • p + t_star (p, q) • q)))
                 (ℓ_C ((1 - t_star (p, q)) • p + t_star (p, q) • q)) = 0
      rw [hLA_s, hLB_s, hLC_s]
      rcases le_total (max r_A r_B) (1 / 2) with hle_half | hge_half
      · have ht_eq : t_star (p, q) = max r_A r_B := min_eq_left hle_half
        rw [ht_eq]
        have hC_nonpos : max r_A r_B - 1 / 2 ≤ 0 := by linarith
        have hA_nonneg : 0 ≤ (max r_A r_B - r_A) * d_A (p, q) :=
          mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (le_of_lt hdA_pos)
        have hB_nonneg : 0 ≤ (max r_A r_B - r_B) * d_B (p, q) :=
          mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (le_of_lt hdB_pos)
        have hmin0 : min ((max r_A r_B - r_A) * d_A (p, q))
                         ((max r_A r_B - r_B) * d_B (p, q)) = 0 := by
          rcases max_choice r_A r_B with hmA | hmB
          · rw [hmA, sub_self, zero_mul]
            exact min_eq_left (by rwa [← hmA])
          · rw [hmB, sub_self, zero_mul]
            exact min_eq_right (by rwa [← hmB])
        rw [hmin0]
        exact max_eq_left hC_nonpos
      · have ht_eq : t_star (p, q) = 1 / 2 := min_eq_right hge_half
        rw [ht_eq, sub_self]
        have hmin_nonpos : min ((1 / 2 - r_A) * d_A (p, q)) ((1 / 2 - r_B) * d_B (p, q)) ≤ 0 := by
          rcases max_choice r_A r_B with hmA | hmB
          · rw [hmA] at hge_half
            exact le_trans (min_le_left _ _)
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hdA_pos))
          · rw [hmB] at hge_half
            exact le_trans (min_le_right _ _)
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hdB_pos))
        exact max_eq_right hmin_nonpos
    have hStrictLine : ∀ s₁ s₂ : ℝ, s₁ < s₂ →
        L_max ((1 - s₁) • p + s₁ • q) < L_max ((1 - s₂) • p + s₂ • q) := by
      intro s₁ s₂ hs
      refine hStrictMaxMin ?_ ?_ ?_
      · rw [hLA_s s₁, hLA_s s₂]
        exact mul_lt_mul_of_pos_right (by linarith) hdA_pos
      · rw [hLB_s s₁, hLB_s s₂]
        exact mul_lt_mul_of_pos_right (by linarith) hdB_pos
      · rw [hLC_s s₁, hLC_s s₂]; linarith
    have hUniq : ∀ s : ℝ, L_max ((1 - s) • p + s • q) = 0 → s = t_star (p, q) := by
      intro s hs0
      rcases lt_trichotomy s (t_star (p, q)) with hlt | heq | hgt
      · have h := hStrictLine s (t_star (p, q)) hlt
        change L_max ((1 - s) • p + s • q) < L_max (Φ_ray (p, q)) at h
        linarith
      · exact heq
      · have h := hStrictLine (t_star (p, q)) s hgt
        change L_max (Φ_ray (p, q)) < L_max ((1 - s) • p + s • q) at h
        linarith
    have hBaryRay : ∀ k : Fin 4,
        b_aff k (Φ_ray (p, q)) = (1 - t_star (p, q)) * b_aff k p + t_star (p, q) * b_aff k q := by
      intro k
      change b_aff k ((1 - t_star (p, q)) • p + t_star (p, q) • q) = _
      rw [Convex.combo_affine_apply (by ring)]
      simp only [smul_eq_mul]
    have hpΔ : ∀ k : Fin 4, 0 ≤ b_aff k p := by have h := hp.1; rwa [hΔ_eq] at h
    have hqΔ : ∀ k : Fin 4, 0 ≤ b_aff k q := by have h := hq.1; rwa [hΔ_eq] at h
    have h1t_pos : 0 < 1 - t_star (p, q) := by linarith
    have hMemST : Φ_ray (p, q) ∈ S_T := by
      refine ⟨?_, hLmax_tstar⟩
      rw [hΔ_eq]
      intro k
      rw [hBaryRay k]
      exact add_nonneg (mul_nonneg (le_of_lt h1t_pos) (hpΔ k))
        (mul_nonneg (le_of_lt ht_pos) (hqΔ k))
    refine ⟨ht_pos, ht_le, hLmax_tstar, hUniq, hMemST, ?_⟩
    intro hp_int hq_int
    refine ⟨hMemST, ?_⟩
    rw [hInt_eq]
    intro k
    rw [hBaryRay k]
    by_cases hk : inV0 k = true
    · have hk0 : k ∈ V0_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      exact add_pos_of_pos_of_nonneg (mul_pos h1t_pos (hp_int.2 k hk0))
        (mul_nonneg (le_of_lt ht_pos) (hqΔ k))
    · have hk1 : k ∈ V1_fin :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, Bool.eq_false_iff.mpr hk⟩
      exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1t_pos) (hpΔ k))
        (mul_pos ht_pos (hq_int.2 k hk1))

  have hRayDecomp : ∀ y ∈ S_T, ∃ p ∈ Δ_V0, ∃ q ∈ Δ_V1,
      Φ_ray (p, q) = y ∧ (y ∈ interior Δ_T → p ∈ Δ_V0_int ∧ q ∈ Δ_V1_int) := by
    intro y ⟨hyΔ, hLy⟩
    have hy_nonneg : ∀ k : Fin 4, 0 ≤ b_aff k y := by rwa [hΔ_eq] at hyΔ
    let s : ℝ := ∑ j ∈ V1_fin, b_aff j y
    have h1s_eq : 1 - s = ∑ i ∈ V0_fin, b_aff i y := by
      have h := (hb_sum y).1
      rw [hSumSplit (fun k => b_aff k y)] at h
      dsimp only [s]; linarith
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun j _ => hy_nonneg j
    have h1s_nonneg : 0 ≤ 1 - s := by
      rw [h1s_eq]; exact Finset.sum_nonneg fun i _ => hy_nonneg i
    have hs_pos : 0 < s := by
      rcases lt_or_eq_of_le hs_nonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hz : ∀ j ∈ V1_fin, b_aff j y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hy_nonneg j)).mp hzero.symm
        have hyV0 : y ∈ Δ_V0 := ⟨hyΔ, hz⟩
        have hCy := hℓC_on_V0 y hyV0
        have hBy := hℓB_on_V0 y hyV0
        have hLneg : L_max y < 0 :=
          max_lt (lt_of_le_of_lt (min_le_right _ _) hBy) (by linarith)
        linarith
    have h1s_pos : 0 < 1 - s := by
      rcases lt_or_eq_of_le h1s_nonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hz : ∀ i ∈ V0_fin, b_aff i y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy_nonneg i)).mp (h1s_eq.symm.trans hzero.symm)
        have hyV1 : y ∈ Δ_V1 := ⟨hyΔ, hz⟩
        have hCy := hℓC_on_V1 y hyV1
        have hLpos : (1 / 2 : ℝ) ≤ L_max y := by
          rw [← hCy]; exact le_max_right _ _
        linarith
    let p_y : R3 := (1 - s)⁻¹ • ∑ i ∈ V0_fin, b_aff i y • vtx i
    let q_y : R3 := s⁻¹ • ∑ j ∈ V1_fin, b_aff j y • vtx j
    have hb_py : ∀ k : Fin 4, b_aff k p_y = if k ∈ V0_fin then (1 - s)⁻¹ * b_aff k y else 0 := by
      intro k
      have hpy_sum : p_y = ∑ i ∈ V0_fin, ((1 - s)⁻¹ * b_aff i y) • vtx i := by
        dsimp only [p_y]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
      have hw : ∑ i ∈ V0_fin, (1 - s)⁻¹ * b_aff i y = 1 := by
        rw [← Finset.mul_sum, ← h1s_eq, inv_mul_cancel₀ h1s_pos.ne']
      rw [hpy_sum, hAffCombo V0_fin (fun i => (1 - s)⁻¹ * b_aff i y) vtx (b_aff k) hw]
      by_cases hk : k ∈ V0_fin
      · rw [if_pos hk, Finset.sum_eq_single k]
        · rw [hb_vtx k k, if_pos rfl, mul_one]
        · intro i _ hik; rw [hb_vtx k i, if_neg hik.symm, mul_zero]
        · intro hnk; exact absurd hk hnk
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hki : k ≠ i := fun hEq => hk (hEq ▸ hi)
        rw [hb_vtx k i, if_neg hki, mul_zero]
    have hb_qy : ∀ k : Fin 4, b_aff k q_y = if k ∈ V1_fin then s⁻¹ * b_aff k y else 0 := by
      intro k
      have hqy_sum : q_y = ∑ j ∈ V1_fin, (s⁻¹ * b_aff j y) • vtx j := by
        dsimp only [q_y]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm
      have hw : ∑ j ∈ V1_fin, s⁻¹ * b_aff j y = 1 := by
        rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hs_pos.ne'
      rw [hqy_sum, hAffCombo V1_fin (fun j => s⁻¹ * b_aff j y) vtx (b_aff k) hw]
      by_cases hk : k ∈ V1_fin
      · rw [if_pos hk, Finset.sum_eq_single k]
        · rw [hb_vtx k k, if_pos rfl, mul_one]
        · intro j _ hjk; rw [hb_vtx k j, if_neg hjk.symm, mul_zero]
        · intro hnk; exact absurd hk hnk
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hkj : k ≠ j := fun hEq => hk (hEq ▸ hj)
        rw [hb_vtx k j, if_neg hkj, mul_zero]
    have hpy_V0 : p_y ∈ Δ_V0 := by
      refine ⟨?_, ?_⟩
      · rw [hΔ_eq]; intro k; rw [hb_py k]
        split_ifs
        · exact mul_nonneg (le_of_lt (inv_pos.mpr h1s_pos)) (hy_nonneg k)
        · exact le_rfl
      · intro j hj; rw [hb_py j, if_neg (Finset.disjoint_right.mp hDisjV01 hj)]
    have hqy_V1 : q_y ∈ Δ_V1 := by
      refine ⟨?_, ?_⟩
      · rw [hΔ_eq]; intro k; rw [hb_qy k]
        split_ifs
        · exact mul_nonneg (le_of_lt (inv_pos.mpr hs_pos)) (hy_nonneg k)
        · exact le_rfl
      · intro i hi; rw [hb_qy i, if_neg (Finset.disjoint_left.mp hDisjV01 hi)]
    have hComboEq : (1 - s) • p_y + s • q_y = y := by
      dsimp only [p_y, q_y]
      rw [smul_smul, mul_inv_cancel₀ h1s_pos.ne', one_smul,
          smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul,
          ← hSumSplit (fun k => b_aff k y • vtx k), (hb_sum y).2]
    have hs_eq_tstar : s = t_star (p_y, q_y) :=
      (hRayProps p_y hpy_V0 q_y hqy_V1).2.2.2.1 s (by rwa [hComboEq])
    have hΦ_eq : Φ_ray (p_y, q_y) = y := by
      change (1 - t_star (p_y, q_y)) • p_y + t_star (p_y, q_y) • q_y = y
      rwa [← hs_eq_tstar]
    refine ⟨p_y, hpy_V0, q_y, hqy_V1, hΦ_eq, ?_⟩
    intro hyInt
    rw [hInt_eq] at hyInt
    refine ⟨⟨hpy_V0, fun i hi => ?_⟩, ⟨hqy_V1, fun j hj => ?_⟩⟩
    · rw [hb_py i, if_pos hi]; exact mul_pos (inv_pos.mpr h1s_pos) (hyInt i)
    · rw [hb_qy j, if_pos hj]; exact mul_pos (inv_pos.mpr hs_pos) (hyInt j)

  have hImgIntEq : S_T ∩ interior Δ_T = Φ_ray '' (Δ_V0_int ×ˢ Δ_V1_int) := by
    ext y
    constructor
    · rintro ⟨hyST, hyInt⟩
      obtain ⟨p, _, q, _, hΦ, hIntPQ⟩ := hRayDecomp y hyST
      exact ⟨(p, q), hIntPQ hyInt, hΦ⟩
    · rintro ⟨⟨p, q⟩, ⟨hpInt, hqInt⟩, rfl⟩
      exact (hRayProps p hpInt.1 q hqInt.1).2.2.2.2.2 hpInt hqInt

  have hInt_ne : (S_T ∩ interior Δ_T).Nonempty :=
    ⟨Φ_ray (c₀, c₁), (hRayProps c₀ hc0_int.1 c₁ hc1_int.1).2.2.2.2.2 hc0_int hc1_int⟩

  have hPreconn : IsPreconnected (S_T ∩ interior Δ_T) := by
    rw [hImgIntEq]
    exact (hConvV0Int.isPreconnected.prod hConvV1Int.isPreconnected).image Φ_ray hCont_Φ.continuousOn

  have hClos : S_T ⊆ closure (S_T ∩ interior Δ_T) := by
    intro y hy
    obtain ⟨p, hp, q, hq, hΦ, _⟩ := hRayDecomp y hy
    let γ : ℝ → R3 := fun θ => Φ_ray ((1 - θ) • p + θ • c₀, (1 - θ) • q + θ • c₁)
    have hCont_γ : Continuous γ := by
      refine hCont_Φ.comp (Continuous.prodMk ?_ ?_)
      · exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      · exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = y := by
      dsimp only [γ]; simp only [sub_zero, one_smul, zero_smul, add_zero, hΦ]
    have hγ_Ioo : γ '' Set.Ioo (0 : ℝ) 1 ⊆ S_T ∩ interior Δ_T := by
      rintro z ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have h1θ_pos : 0 < 1 - θ := by linarith
      have hpθ : (1 - θ) • p + θ • c₀ ∈ Δ_V0_int := by
        have hpΔ : ∀ k : Fin 4, 0 ≤ b_aff k p := by have h := hp.1; rwa [hΔ_eq] at h
        have hc0Δ : ∀ k : Fin 4, 0 ≤ b_aff k c₀ := by have h := hc0_int.1.1; rwa [hΔ_eq] at h
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hΔ_eq]; intro k
          rw [Convex.combo_affine_apply (by ring)]; simp only [smul_eq_mul]
          exact add_nonneg (mul_nonneg (le_of_lt h1θ_pos) (hpΔ k))
            (mul_nonneg (le_of_lt hθ0) (hc0Δ k))
        · intro j hj
          rw [Convex.combo_affine_apply (by ring)]
          simp only [smul_eq_mul, hp.2 j hj, hc0_int.1.2 j hj, mul_zero, add_zero]
        · intro i hi
          rw [Convex.combo_affine_apply (by ring)]; simp only [smul_eq_mul]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1θ_pos) (hpΔ i))
            (mul_pos hθ0 (hc0_int.2 i hi))
      have hqθ : (1 - θ) • q + θ • c₁ ∈ Δ_V1_int := by
        have hqΔ : ∀ k : Fin 4, 0 ≤ b_aff k q := by have h := hq.1; rwa [hΔ_eq] at h
        have hc1Δ : ∀ k : Fin 4, 0 ≤ b_aff k c₁ := by have h := hc1_int.1.1; rwa [hΔ_eq] at h
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hΔ_eq]; intro k
          rw [Convex.combo_affine_apply (by ring)]; simp only [smul_eq_mul]
          exact add_nonneg (mul_nonneg (le_of_lt h1θ_pos) (hqΔ k))
            (mul_nonneg (le_of_lt hθ0) (hc1Δ k))
        · intro i hi
          rw [Convex.combo_affine_apply (by ring)]
          simp only [smul_eq_mul, hq.2 i hi, hc1_int.1.2 i hi, mul_zero, add_zero]
        · intro j hj
          rw [Convex.combo_affine_apply (by ring)]; simp only [smul_eq_mul]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1θ_pos) (hqΔ j))
            (mul_pos hθ0 (hc1_int.2 j hj))
      exact (hRayProps _ hpθ.1 _ hqθ.1).2.2.2.2.2 hpθ hqθ
    have h0_mem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩
    have hy_mem_img : y ∈ γ '' closure (Set.Ioo (0 : ℝ) 1) := ⟨0, h0_mem, hγ0⟩
    exact closure_mono hγ_Ioo (image_closure_subset_closure_image hCont_γ hy_mem_img)

  have hVertStrat : ∀ v ∈ S_T, v ∉ interior Δ_T →
      (∃ i j : Fin 4, inV0 i = true ∧ inV0 j = false ∧
        v ∈ openSegment ℝ (vtx i) (vtx j) ∧ L_max v = 0) ∨
      (∃ m : Fin 4,
        let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
        v ∈ F_m ∧
        (∀ i : Fin 4, i ≠ m → ∀ j : Fin 4, j ≠ m → i ≠ j → v ∉ segment ℝ (vtx i) (vtx j)) ∧
        L_max v = 0) := by
    intro v ⟨hvΔ, hLv⟩ hvNotInt
    have hv_nonneg : ∀ k : Fin 4, 0 ≤ b_aff k v := by rwa [hΔ_eq] at hvΔ
    rw [hInt_eq] at hvNotInt
    change ¬ ∀ k : Fin 4, 0 < b_aff k v at hvNotInt
    push_neg at hvNotInt
    rcases hvNotInt with ⟨m, hbm_le⟩
    have hbm0 : b_aff m v = 0 := le_antisymm hbm_le (hv_nonneg m)
    have hv_Fm : v ∈ convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3) := by
      rw [hFm_eq m]; exact ⟨hvΔ, hbm0⟩
    by_cases hEdge : ∃ i : Fin 4, i ≠ m ∧ ∃ j : Fin 4, j ≠ m ∧ i ≠ j ∧ v ∈ segment ℝ (vtx i) (vtx j)
    · rcases hEdge with ⟨a, _, b, _, hab, hv_seg⟩
      have hv_ne_vtx : ∀ k : Fin 4, v ≠ vtx k := by
        intro k hEq
        subst hEq
        cases hk : inV0 k
        · have hC : ℓ_C (vtx k) = 1 / 2 := by rw [hℓC_vtx k, hk]; simp
          have hL : (1 / 2 : ℝ) ≤ L_max (vtx k) := by rw [← hC]; exact le_max_right _ _
          linarith
        · have hC : ℓ_C (vtx k) = -(1 / 2) := by rw [hℓC_vtx k, if_pos hk]
          have hB : ℓ_B (vtx k) < 0 := hℓB_V0 k hk
          have hL : L_max (vtx k) < 0 :=
            max_lt (lt_of_le_of_lt (min_le_right _ _) hB) (by linarith)
          linarith
      rw [← insert_endpoints_openSegment] at hv_seg
      rcases hv_seg with rfl | rfl | hv_open
      · exact absurd rfl (hv_ne_vtx a)
      · exact absurd rfl (hv_ne_vtx b)
      · have hv_img := hv_open
        rw [openSegment_eq_image] at hv_img
        rcases hv_img with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
        have h1θ_pos : 0 < 1 - θ := by linarith
        cases ha : inV0 a <;> cases hb : inV0 b
        · exfalso
          have hC : ℓ_C v = 1 / 2 := by
            rw [← hθ_eq, Convex.combo_affine_apply (by ring), hℓC_vtx a, hℓC_vtx b, ha, hb]
            simp only [smul_eq_mul, Bool.false_eq_true, ↓reduceIte]; ring
          have hL : (1 / 2 : ℝ) ≤ L_max v := by rw [← hC]; exact le_max_right _ _
          linarith
        · left
          exact ⟨b, a, hb, ha, by rwa [openSegment_symm], hLv⟩
        · left
          exact ⟨a, b, ha, hb, hv_open, hLv⟩
        · exfalso
          have hC : ℓ_C v = -(1 / 2) := by
            rw [← hθ_eq, Convex.combo_affine_apply (by ring), hℓC_vtx a, hℓC_vtx b, ha, hb]
            simp only [smul_eq_mul, ↓reduceIte]; ring
          have hB : ℓ_B v < 0 := by
            rw [← hθ_eq, Convex.combo_affine_apply (by ring)]
            simp only [smul_eq_mul]
            exact add_neg (mul_neg_of_pos_of_neg h1θ_pos (hℓB_V0 a ha))
              (mul_neg_of_pos_of_neg hθ0 (hℓB_V0 b hb))
          have hL : L_max v < 0 :=
            max_lt (lt_of_le_of_lt (min_le_right _ _) hB) (by linarith)
          linarith
    · right
      push_neg at hEdge
      exact ⟨m, hv_Fm, hEdge, hLv⟩

  
  
  
  have hξ_ne : ξ_T ≠ 0 := by
    intro h0
    have h : ℓ_C.linear ξ_T = 0 := by rw [h0, map_zero]
    linarith [hSlope_C]

  have hξ_norm_pos : 0 < ‖ξ_T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ_ne)
  have hξ_norm_ne : ‖ξ_T‖ ^ 2 ≠ 0 := hξ_norm_pos.ne'

  let e₁ : R3 :=
    if ξ_T 0 ≠ 0 ∨ ξ_T 1 ≠ 0 then
      BraidClosure.mkR3 (-ξ_T 1) (ξ_T 0) 0
    else
      BraidClosure.mkR3 1 0 0

  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have he₁_props : 0 < ‖e₁‖ ^ 2 ∧ inner ℝ e₁ ξ_T = 0 := by
    dsimp only [e₁]
    split_ifs with h01
    · constructor
      · rw [hNormSq, hMkR3_0, hMkR3_1, hMkR3_2]
        rcases h01 with h0 | h1
        · have hsq : 0 < ξ_T 0 ^ 2 := sq_pos_of_ne_zero h0
          nlinarith [sq_nonneg (ξ_T 1)]
        · have hsq : 0 < ξ_T 1 ^ 2 := sq_pos_of_ne_zero h1
          nlinarith [sq_nonneg (ξ_T 0)]
      · rw [hInner, hMkR3_0, hMkR3_1, hMkR3_2]; ring
    · push_neg at h01
      constructor
      · rw [hNormSq, hMkR3_0, hMkR3_1, hMkR3_2]; norm_num
      · rw [hInner, hMkR3_0, hMkR3_1, hMkR3_2, h01.1, h01.2]; ring

  have he₁_norm_pos : 0 < ‖e₁‖ ^ 2 := he₁_props.1
  have he₁_norm_ne : ‖e₁‖ ^ 2 ≠ 0 := he₁_norm_pos.ne'
  have he₁_ne : ‖e₁‖ ≠ 0 := fun h => he₁_norm_ne (by rw [h, zero_pow two_ne_zero])
  have hξ_ne_norm : ‖ξ_T‖ ≠ 0 := norm_ne_zero_iff.mpr hξ_ne
  have he₁_ξ : inner ℝ e₁ ξ_T = 0 := he₁_props.2

  let c_ex : R3 := crossR3 e₁ ξ_T
  let κ_det : ℝ := ‖c_ex‖ ^ 2
  let e₂ : R3 := target_sgn • c_ex

  have hLagrange : κ_det = ‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2 := by
    have hOrth : e₁ 0 * ξ_T 0 + e₁ 1 * ξ_T 1 + e₁ 2 * ξ_T 2 = 0 := by
      rwa [← hInner e₁ ξ_T]
    change ‖crossR3 e₁ ξ_T‖ ^ 2 = ‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2
    rw [hNormSq, hNormSq, hNormSq, hCross0, hCross1, hCross2]
    linear_combination -((e₁ 0 * ξ_T 0 + e₁ 1 * ξ_T 1 + e₁ 2 * ξ_T 2) : ℝ) * hOrth

  have hκ_pos : 0 < κ_det := by
    rw [hLagrange]; exact mul_pos he₁_norm_pos hξ_norm_pos
  have hκ_ne : κ_det ≠ 0 := hκ_pos.ne'

  have hSgn_sq : target_sgn ^ 2 = 1 := by
    rcases hSgn with rfl | rfl <;> norm_num

  have he₂_norm : ‖e₂‖ ^ 2 = κ_det := by
    dsimp only [e₂, κ_det]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hSgn_sq, one_mul]

  have he₁_e₂ : inner ℝ e₁ e₂ = 0 := by
    dsimp only [e₂, c_ex]
    rw [inner_smul_right, real_inner_comm, hCrossDotSelf1, mul_zero]

  have he₂_ξ : inner ℝ e₂ ξ_T = 0 := by
    dsimp only [e₂, c_ex]
    rw [inner_smul_left, hCrossDotSelf2, mul_zero]

  let proj_lin : R3 →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prod ((‖e₁‖ ^ 2)⁻¹ • (innerSL ℝ e₁).toLinearMap)
                   (κ_det⁻¹ • (innerSL ℝ e₂).toLinearMap)

  let L₀ : (ℝ × ℝ) →ₗ[ℝ] R3 :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight e₁ + (LinearMap.snd ℝ ℝ ℝ).smulRight e₂

  have hProjFst : ∀ u : R3, (proj_lin u).1 = (‖e₁‖ ^ 2)⁻¹ * inner ℝ e₁ u := fun _ => rfl
  have hProjSnd : ∀ u : R3, (proj_lin u).2 = κ_det⁻¹ * inner ℝ e₂ u := fun _ => rfl
  have hL₀_apply : ∀ p : ℝ × ℝ, L₀ p = p.1 • e₁ + p.2 • e₂ := fun _ => rfl

  have hProj_ξ : proj_lin ξ_T = (0, 0) := by
    ext
    · rw [hProjFst, he₁_ξ, mul_zero]
    · rw [hProjSnd, he₂_ξ, mul_zero]

  have hProj_ξ_zero : proj_lin ξ_T = 0 := hProj_ξ

  have hProj_L₀ : ∀ p : ℝ × ℝ, proj_lin (L₀ p) = p := by
    intro p
    ext
    · rw [hProjFst, hL₀_apply, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, he₁_e₂, mul_zero, add_zero,
          mul_comm p.1 (‖e₁‖ ^ 2), inv_mul_cancel_left₀ he₁_norm_ne]
    · rw [hProjSnd, hL₀_apply, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_comm e₁ e₂, he₁_e₂, mul_zero, zero_add,
          real_inner_self_eq_norm_sq, he₂_norm,
          mul_comm p.2 κ_det, inv_mul_cancel_left₀ hκ_ne]

  have hBinetPoly : ∀ u v : R3,
      inner ℝ e₁ u * inner ℝ c_ex v - inner ℝ c_ex u * inner ℝ e₁ v =
        ‖e₁‖ ^ 2 * det3Vec u ξ_T v := by
    intro u v
    have hOrth : e₁ 0 * ξ_T 0 + e₁ 1 * ξ_T 1 + e₁ 2 * ξ_T 2 = 0 := by
      rwa [← hInner e₁ ξ_T]
    dsimp only [c_ex]
    rw [hInner, hInner, hInner, hInner, hNormSq, hCross0, hCross1, hCross2, det3Vec]
    linear_combination -(u 0 * (e₁ 1 * v 2 - e₁ 2 * v 1) -
      u 1 * (e₁ 0 * v 2 - e₁ 2 * v 0) + u 2 * (e₁ 0 * v 1 - e₁ 1 * v 0)) * hOrth

  have hDetTransfer : ∀ u v : R3,
      target_sgn * det3Vec u ξ_T v = κ_det * det2D (proj_lin u) (proj_lin v) := by
    intro u v
    rw [det2D, hProjFst, hProjSnd, hProjFst, hProjSnd]
    have he₂_in : ∀ w : R3, inner ℝ e₂ w = target_sgn * inner ℝ c_ex w := by
      intro w; dsimp only [e₂]; rw [inner_smul_left]; simp
    rw [he₂_in v, he₂_in u]
    calc target_sgn * det3Vec u ξ_T v
        = target_sgn * ((‖e₁‖ ^ 2)⁻¹ * (‖e₁‖ ^ 2 * det3Vec u ξ_T v)) := by
            rw [inv_mul_cancel_left₀ he₁_norm_ne]
      _ = target_sgn * ((‖e₁‖ ^ 2)⁻¹ *
            (inner ℝ e₁ u * inner ℝ c_ex v - inner ℝ c_ex u * inner ℝ e₁ v)) := by
            rw [hBinetPoly u v]
      _ = κ_det * (((‖e₁‖ ^ 2)⁻¹ * inner ℝ e₁ u) * (κ_det⁻¹ * (target_sgn * inner ℝ c_ex v)) -
            (κ_det⁻¹ * (target_sgn * inner ℝ c_ex u)) * ((‖e₁‖ ^ 2)⁻¹ * inner ℝ e₁ v)) := by
            field_simp [hκ_ne, he₁_ne]

  have hOrthDecompPoly : ∀ (u : R3) (c : Fin 3),
      ‖ξ_T‖ ^ 2 * inner ℝ e₁ u * e₁ c +
      inner ℝ c_ex u * c_ex c +
      ‖e₁‖ ^ 2 * inner ℝ ξ_T u * ξ_T c =
      ‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2 * u c := by
    intro u c
    have hOrth : e₁ 0 * ξ_T 0 + e₁ 1 * ξ_T 1 + e₁ 2 * ξ_T 2 = 0 := by
      rwa [← hInner e₁ ξ_T]
    fin_cases c
    · change ‖ξ_T‖ ^ 2 * inner ℝ e₁ u * e₁ 0 + inner ℝ (crossR3 e₁ ξ_T) u * (crossR3 e₁ ξ_T) 0 +
        ‖e₁‖ ^ 2 * inner ℝ ξ_T u * ξ_T 0 = ‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2 * u 0
      rw [hNormSq, hNormSq, hInner, hInner, hInner, hCross0, hCross1, hCross2]
      linear_combination ((e₁ 0 * u 0 + e₁ 1 * u 1 + e₁ 2 * u 2) * ξ_T 0 +
        (ξ_T 0 * u 0 + ξ_T 1 * u 1 + ξ_T 2 * u 2) * e₁ 0 -
        (e₁ 0 * ξ_T 0 + e₁ 1 * ξ_T 1 + e₁ 2 * ξ_T 2) * u 0) * hOrth
    · change ‖ξ_T‖ ^ 2 * inner ℝ e₁ u * e₁ 1 + inner ℝ (crossR3 e₁ ξ_T) u * (crossR3 e₁ ξ_T) 1 +
        ‖e₁‖ ^ 2 * inner ℝ ξ_T u * ξ_T 1 = ‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2 * u 1
      rw [hNormSq, hNormSq, hInner, hInner, hInner, hCross0, hCross1, hCross2]
      linear_combination ((e₁ 0 * u 0 + e₁ 1 * u 1 + e₁ 2 * u 2) * ξ_T 1 +
        (ξ_T 0 * u 0 + ξ_T 1 * u 1 + ξ_T 2 * u 2) * e₁ 1 -
        (e₁ 0 * ξ_T 0 + e₁ 1 * ξ_T 1 + e₁ 2 * ξ_T 2) * u 1) * hOrth
    · change ‖ξ_T‖ ^ 2 * inner ℝ e₁ u * e₁ 2 + inner ℝ (crossR3 e₁ ξ_T) u * (crossR3 e₁ ξ_T) 2 +
        ‖e₁‖ ^ 2 * inner ℝ ξ_T u * ξ_T 2 = ‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2 * u 2
      rw [hNormSq, hNormSq, hInner, hInner, hInner, hCross0, hCross1, hCross2]
      linear_combination ((e₁ 0 * u 0 + e₁ 1 * u 1 + e₁ 2 * u 2) * ξ_T 2 +
        (ξ_T 0 * u 0 + ξ_T 1 * u 1 + ξ_T 2 * u 2) * e₁ 2 -
        (e₁ 0 * ξ_T 0 + e₁ 1 * ξ_T 1 + e₁ 2 * ξ_T 2) * u 2) * hOrth

  have hOrthDecomp : ∀ u : R3, u = L₀ (proj_lin u) + ((‖ξ_T‖ ^ 2)⁻¹ * inner ℝ ξ_T u) • ξ_T := by
    intro u
    ext c
    rw [hL₀_apply, hProjFst, hProjSnd]
    have he₂_in : inner ℝ e₂ u = target_sgn * inner ℝ c_ex u := by
      dsimp only [e₂]; rw [inner_smul_left]; simp
    rw [he₂_in]
    simp only [e₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsc : κ_det⁻¹ * (target_sgn * inner ℝ c_ex u) * (target_sgn * c_ex c) =
        (‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2)⁻¹ * (inner ℝ c_ex u * c_ex c) := by
      rw [← hLagrange]
      calc κ_det⁻¹ * (target_sgn * inner ℝ c_ex u) * (target_sgn * c_ex c)
          = target_sgn ^ 2 * (κ_det⁻¹ * (inner ℝ c_ex u * c_ex c)) := by ring
        _ = κ_det⁻¹ * (inner ℝ c_ex u * c_ex c) := by rw [hSgn_sq, one_mul]
    rw [hsc]
    have hpoly := hOrthDecompPoly u c
    calc u c
        = (‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2)⁻¹ * (‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2 * u c) := by
            rw [inv_mul_cancel_left₀ (mul_ne_zero he₁_norm_ne hξ_norm_ne)]
      _ = (‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2)⁻¹ *
            (‖ξ_T‖ ^ 2 * inner ℝ e₁ u * e₁ c + inner ℝ c_ex u * c_ex c +
              ‖e₁‖ ^ 2 * inner ℝ ξ_T u * ξ_T c) := by rw [hpoly]
      _ = (‖e₁‖ ^ 2)⁻¹ * inner ℝ e₁ u * e₁ c +
            (‖e₁‖ ^ 2 * ‖ξ_T‖ ^ 2)⁻¹ * (inner ℝ c_ex u * c_ex c) +
            (‖ξ_T‖ ^ 2)⁻¹ * inner ℝ ξ_T u * ξ_T c := by
            field_simp [he₁_ne, hξ_ne_norm]

  have hKerProj : ∀ y₁ y₂ : R3, proj_lin y₁ = proj_lin y₂ →
      ∃ s : ℝ, y₂ = y₁ + s • ξ_T := by
    intro y₁ y₂ hEq
    refine ⟨(‖ξ_T‖ ^ 2)⁻¹ * inner ℝ ξ_T (y₂ - y₁), ?_⟩
    have h := hOrthDecomp (y₂ - y₁)
    have hL : proj_lin (y₂ - y₁) = 0 := by rw [map_sub, hEq, sub_self]
    rw [hL, map_zero, zero_add] at h
    calc y₂ = y₁ + (y₂ - y₁) := (add_sub_cancel y₁ y₂).symm
      _ = y₁ + ((‖ξ_T‖ ^ 2)⁻¹ * inner ℝ ξ_T (y₂ - y₁)) • ξ_T := by rw [← h]

  have hLmaxMono : ∀ (x : R3) (s : ℝ), 0 < s → L_max x < L_max (x + s • ξ_T) := by
    intro x s hs
    have hA : ℓ_A x < ℓ_A (x + s • ξ_T) := by
      rw [hAffShift]; nlinarith [hSlope_A]
    have hB : ℓ_B x < ℓ_B (x + s • ξ_T) := by
      rw [hAffShift]; nlinarith [hSlope_B]
    have hC : ℓ_C x < ℓ_C (x + s • ξ_T) := by
      rw [hAffShift]; nlinarith [hSlope_C]
    exact hStrictMaxMin hA hB hC

  have hInjOnLmax : Set.InjOn proj_lin {y : R3 | L_max y = 0} := by
    intro y₁ hy₁ y₂ hy₂ hEq
    obtain ⟨s, hs_eq⟩ := hKerProj y₁ y₂ hEq
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · exfalso
      have hy₁_eq : y₁ = y₂ + (-s) • ξ_T := by
        rw [hs_eq, neg_smul, add_neg_cancel_right]
      have hlt := hLmaxMono y₂ (-s) (neg_pos.mpr hneg)
      rw [← hy₁_eq] at hlt
      change L_max y₂ < L_max y₁ at hlt
      rw [hy₁, hy₂] at hlt
      exact lt_irrefl 0 hlt
    · rw [zero_smul, add_zero] at hs_eq
      exact hs_eq.symm
    · exfalso
      have hlt := hLmaxMono y₁ s hpos
      rw [← hs_eq] at hlt
      change L_max y₁ < L_max y₂ at hlt
      rw [hy₁, hy₂] at hlt
      exact lt_irrefl 0 hlt

  have hSecHyper : ∀ ℓ : R3 →ᵃ[ℝ] ℝ, 0 < ℓ.linear ξ_T →
      ∃ sec_l : (ℝ × ℝ) →ᵃ[ℝ] R3,
        (∀ p : ℝ × ℝ, ℓ (sec_l p) = 0 ∧ proj_lin (sec_l p) = p) ∧
        (∀ y : R3, ℓ y = 0 → sec_l (proj_lin y) = y) := by
    intro ℓ hm_pos
    let m_l : ℝ := ℓ.linear ξ_T
    have hm_ne : m_l ≠ 0 := hm_pos.ne'
    let Λ_l : (ℝ × ℝ) →ₗ[ℝ] R3 := L₀ - (m_l⁻¹ • (ℓ.linear.comp L₀)).smulRight ξ_T
    let sec_l : (ℝ × ℝ) →ᵃ[ℝ] R3 :=
      Λ_l.toAffineMap - AffineMap.const ℝ (ℝ × ℝ) ((m_l⁻¹ * ℓ 0) • ξ_T)
    have hSecEval : ∀ p : ℝ × ℝ, sec_l p = L₀ p + (-(m_l⁻¹ * ℓ (L₀ p))) • ξ_T := by
      intro p
      change (L₀ p - (m_l⁻¹ * ℓ.linear (L₀ p)) • ξ_T) - (m_l⁻¹ * ℓ 0) • ξ_T =
        L₀ p + (-(m_l⁻¹ * ℓ (L₀ p))) • ξ_T
      rw [hAffEval0 ℓ (L₀ p), mul_add, neg_smul, add_smul]
      abel
    refine ⟨sec_l, ?_, ?_⟩
    · intro p
      have hp_eval := hSecEval p
      constructor
      · rw [hp_eval, hAffShift]
        change ℓ (L₀ p) + -(m_l⁻¹ * ℓ (L₀ p)) * m_l = 0
        field_simp [hm_ne]; ring
      · rw [hp_eval, map_add, map_smul, hProj_L₀ p, hProj_ξ_zero, smul_zero, add_zero]
    · intro y hy0
      have hp_eq : proj_lin y = proj_lin (sec_l (proj_lin y)) := by
        rw [hSecEval, map_add, map_smul, hProj_L₀, hProj_ξ_zero, smul_zero, add_zero]
      obtain ⟨s, hs_eq⟩ := hKerProj y (sec_l (proj_lin y)) hp_eq
      have hℓ_sec : ℓ (sec_l (proj_lin y)) = 0 := by
        rw [hSecEval, hAffShift]
        change ℓ (L₀ (proj_lin y)) + -(m_l⁻¹ * ℓ (L₀ (proj_lin y))) * m_l = 0
        field_simp [hm_ne]; ring
      rw [hs_eq, hAffShift, hy0, zero_add] at hℓ_sec
      have hs0 : s = 0 := (mul_eq_zero.mp hℓ_sec).resolve_right hm_ne
      rw [hs_eq, hs0, zero_smul, add_zero]

  
  have hmA_pos : 0 < ℓ_A.linear ξ_T := by linarith [hSlope_A]
  have hmB_pos : 0 < ℓ_B.linear ξ_T := by linarith [hSlope_B]
  have hmC_pos : 0 < ℓ_C.linear ξ_T := by linarith [hSlope_C]

  let s_A : R3 → ℝ := fun x => -ℓ_A x / ℓ_A.linear ξ_T
  let s_B : R3 → ℝ := fun x => -ℓ_B x / ℓ_B.linear ξ_T
  let s_C : R3 → ℝ := fun x => -ℓ_C x / ℓ_C.linear ξ_T
  let s_star : R3 → ℝ := fun x => min (max (s_A x) (s_B x)) (s_C x)
  let Ψ_max : (ℝ × ℝ) → R3 := fun p => L₀ p + s_star (L₀ p) • ξ_T

  have hCont_sstar : Continuous s_star := by
    have hA : Continuous s_A :=
      ℓ_A.continuous_of_finiteDimensional.neg.div_const (ℓ_A.linear ξ_T)
    have hB : Continuous s_B :=
      ℓ_B.continuous_of_finiteDimensional.neg.div_const (ℓ_B.linear ξ_T)
    have hC : Continuous s_C :=
      ℓ_C.continuous_of_finiteDimensional.neg.div_const (ℓ_C.linear ξ_T)
    exact (hA.max hB).min hC

  have hCont_L₀ : Continuous L₀ := L₀.continuous_of_finiteDimensional
  have hCont_Ψ : Continuous Ψ_max :=
    hCont_L₀.add ((hCont_sstar.comp hCont_L₀).smul continuous_const)

  have hProj_Ψ : ∀ p : ℝ × ℝ, proj_lin (Ψ_max p) = p := by
    intro p
    dsimp only [Ψ_max]
    rw [map_add, map_smul, hProj_L₀ p, hProj_ξ_zero, smul_zero, add_zero]

  have hLmax_Ψ : ∀ p : ℝ × ℝ, L_max (Ψ_max p) = 0 := by
    intro p
    let x : R3 := L₀ p
    have hShiftA : ∀ s : ℝ, ℓ_A (x + s • ξ_T) = (s - s_A x) * ℓ_A.linear ξ_T := by
      intro s; rw [hAffShift]; dsimp only [s_A]; field_simp [hmA_pos.ne']; ring
    have hShiftB : ∀ s : ℝ, ℓ_B (x + s • ξ_T) = (s - s_B x) * ℓ_B.linear ξ_T := by
      intro s; rw [hAffShift]; dsimp only [s_B]; field_simp [hmB_pos.ne']; ring
    have hShiftC : ∀ s : ℝ, ℓ_C (x + s • ξ_T) = (s - s_C x) * ℓ_C.linear ξ_T := by
      intro s; rw [hAffShift]; dsimp only [s_C]; field_simp [hmC_pos.ne']; ring
    change max (min (ℓ_A (x + s_star x • ξ_T)) (ℓ_B (x + s_star x • ξ_T)))
               (ℓ_C (x + s_star x • ξ_T)) = 0
    rw [hShiftA, hShiftB, hShiftC]
    rcases le_total (max (s_A x) (s_B x)) (s_C x) with hleC | hgeC
    · have hs_eq : s_star x = max (s_A x) (s_B x) := min_eq_left hleC
      rw [hs_eq]
      have hC_nonpos : (max (s_A x) (s_B x) - s_C x) * ℓ_C.linear ξ_T ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hmC_pos)
      have hA_nonneg : 0 ≤ (max (s_A x) (s_B x) - s_A x) * ℓ_A.linear ξ_T :=
        mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (le_of_lt hmA_pos)
      have hB_nonneg : 0 ≤ (max (s_A x) (s_B x) - s_B x) * ℓ_B.linear ξ_T :=
        mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (le_of_lt hmB_pos)
      have hmin0 : min ((max (s_A x) (s_B x) - s_A x) * ℓ_A.linear ξ_T)
                       ((max (s_A x) (s_B x) - s_B x) * ℓ_B.linear ξ_T) = 0 := by
        rcases max_choice (s_A x) (s_B x) with hmA | hmB
        · rw [hmA, sub_self, zero_mul]
          exact min_eq_left (by rwa [← hmA])
        · rw [hmB, sub_self, zero_mul]
          exact min_eq_right (by rwa [← hmB])
      rw [hmin0]
      exact max_eq_left hC_nonpos
    · have hs_eq : s_star x = s_C x := min_eq_right hgeC
      rw [hs_eq, sub_self, zero_mul]
      have hmin_nonpos :
          min ((s_C x - s_A x) * ℓ_A.linear ξ_T) ((s_C x - s_B x) * ℓ_B.linear ξ_T) ≤ 0 := by
        rcases max_choice (s_A x) (s_B x) with hmA | hmB
        · rw [hmA] at hgeC
          exact le_trans (min_le_left _ _)
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hmA_pos))
        · rw [hmB] at hgeC
          exact le_trans (min_le_right _ _)
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hmB_pos))
      exact max_eq_right hmin_nonpos

  have hBallLift : ∀ y₀ ∈ S_T ∩ interior Δ_T, ∃ ρ > 0,
      Metric.ball (proj_lin y₀) ρ ⊆ proj_lin '' (S_T ∩ interior Δ_T) := by
    rintro y₀ ⟨⟨_, hLy₀⟩, hy₀_int⟩
    have hΨ_y₀ : Ψ_max (proj_lin y₀) = y₀ :=
      hInjOnLmax (hLmax_Ψ (proj_lin y₀)) hLy₀ (hProj_Ψ (proj_lin y₀))
    have hOpenPre : IsOpen (Ψ_max ⁻¹' interior Δ_T) :=
      isOpen_interior.preimage hCont_Ψ
    have hMemPre : proj_lin y₀ ∈ Ψ_max ⁻¹' interior Δ_T := by
      change Ψ_max (proj_lin y₀) ∈ interior Δ_T
      rwa [hΨ_y₀]
    obtain ⟨ρ, hρ_pos, hBallSub⟩ := Metric.isOpen_iff.mp hOpenPre (proj_lin y₀) hMemPre
    refine ⟨ρ, hρ_pos, ?_⟩
    intro p hp
    have hΨp_int : Ψ_max p ∈ interior Δ_T := hBallSub hp
    exact ⟨Ψ_max p, ⟨⟨interior_subset hΨp_int, hLmax_Ψ p⟩, hΨp_int⟩, hProj_Ψ p⟩

  exact ⟨⟨b_aff, hb_sum, hb_vtx, hΔ_eq, hInt_eq, hComp_Δ, hFm_eq⟩,
    hDom_all, hS_union, hInt_ne, hPreconn, hClos, hVertStrat,
    hSlope_C, hSlope_A, hSlope_B,
    ⟨proj_lin, κ_det, hκ_pos, hProj_ξ, hDetTransfer, hInjOnLmax, hSecHyper, hBallLift⟩⟩


theorem tst_bounded_poly2d_cyclic_fan_and_supporting_faces : ∀ (ineqs : List ((ℝ × ℝ) × ℝ)),
      (let Ω : Set (ℝ × ℝ) :=
         {p : ℝ × ℝ | ∀ h ∈ ineqs, 0 ≤ h.1.1 * p.1 + h.1.2 * p.2 + h.2}
       Bornology.IsBounded Ω →
       (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ Ω, a * p.1 + b * p.2 + c = 0) ∨
       (∃ (c_Q : ℝ × ℝ) (Q : List (ℝ × ℝ)),
         3 ≤ Q.length ∧
         Q.Nodup ∧
         c_Q ∈ interior Ω ∧
         (∀ q ∈ Q, q ∈ Ω ∧
           ∃ h₁ ∈ ineqs, ∃ h₂ ∈ ineqs,
             h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1 ≠ 0 ∧
             h₁.1.1 * q.1 + h₁.1.2 * q.2 + h₁.2 = 0 ∧
             h₂.1.1 * q.1 + h₂.1.2 * q.2 + h₂.2 = 0) ∧
         (∀ i : Fin Q.length,
           let q₁ := Q[i.val]'i.isLt
           let q₂ := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
           0 < det2D (q₁ - c_Q) (q₂ - c_Q) ∧
           ¬ Collinear ℝ ({c_Q, q₁, q₂} : Set (ℝ × ℝ))) ∧
         Ω = (⋃ i : Fin Q.length,
           triHull2D (c_Q, Q[i.val]'i.isLt,
             Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
         (∀ i j : Fin Q.length,
           let t₁ := (c_Q, Q[i.val]'i.isLt,
             Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
           let t₂ := (c_Q, Q[j.val]'j.isLt,
             Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
           triHull2D t₁ ∩ triHull2D t₂ =
             convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) ∧
         (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
           (∀ p ∈ Ω, 0 ≤ a * p.1 + b * p.2 + c) → 0 < a * c_Q.1 + b * c_Q.2 + c) ∧
         (∀ a b c : ℝ,
           (∀ p ∈ Ω, 0 ≤ a * p.1 + b * p.2 + c) →
           0 < a * c_Q.1 + b * c_Q.2 + c →
           ({p ∈ Ω | a * p.1 + b * p.2 + c = 0} = ∅ ∨
            (∃ q ∈ Q, {p ∈ Ω | a * p.1 + b * p.2 + c = 0} = {q}) ∨
            (∃ i : Fin Q.length,
              {p ∈ Ω | a * p.1 + b * p.2 + c = 0} =
                segment ℝ (Q[i.val]'i.isLt)
                  (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))))))) :=
by
  classical
  intro ineqs
  dsimp only
  intro hBdd
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ h ∈ ineqs, 0 ≤ h.1.1 * p.1 + h.1.2 * p.2 + h.2}
  let tau : ℝ × ℝ → ℝ := fun d =>
    let s : ℝ := |d.1| + |d.2|
    if 0 ≤ d.2 then 1 - d.1 / s else 3 + d.1 / s
  have hStage1 : ∃ V : Finset (ℝ × ℝ),
      Ω = convexHull ℝ (V : Set (ℝ × ℝ)) ∧
      (∀ q ∈ V, q ∈ Ω ∧
        ∃ h₁ ∈ ineqs, ∃ h₂ ∈ ineqs,
          h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1 ≠ 0 ∧
          h₁.1.1 * q.1 + h₁.1.2 * q.2 + h₁.2 = 0 ∧
          h₂.1.1 * q.1 + h₂.1.2 * q.2 + h₂.2 = 0) ∧
      (∀ q ∈ V, ∀ u ∈ Ω, ∀ w ∈ Ω, q ∈ segment ℝ u w → q = u ∨ q = w) := by
    let evalH : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) → ℝ := fun h p => h.1.1 * p.1 + h.1.2 * p.2 + h.2
    let detH : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) → ℝ := fun h₁ h₂ =>
      h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1
    let intersect2D : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) := fun h₁ h₂ =>
      ((-h₁.2 * h₂.1.2 + h₂.2 * h₁.1.2) / detH h₁ h₂,
       (-h₁.1.1 * h₂.2 + h₂.1.1 * h₁.2) / detH h₁ h₂)
    have hInterZero : ∀ h₁ h₂, detH h₁ h₂ ≠ 0 →
        evalH h₁ (intersect2D h₁ h₂) = 0 ∧ evalH h₂ (intersect2D h₁ h₂) = 0 := by
      intro h₁ h₂ hD
      dsimp only [evalH, intersect2D, detH] at *
      have h1 : h₁.1.1 * (-h₁.2 * h₂.1.2 + h₂.2 * h₁.1.2) +
          h₁.1.2 * (-h₁.1.1 * h₂.2 + h₂.1.1 * h₁.2) +
          h₁.2 * (h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1) = 0 := by ring
      have h2 : h₂.1.1 * (-h₁.2 * h₂.1.2 + h₂.2 * h₁.1.2) +
          h₂.1.2 * (-h₁.1.1 * h₂.2 + h₂.1.1 * h₁.2) +
          h₂.2 * (h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1) = 0 := by ring
      generalize h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1 = d at hD h1 h2 ⊢
      constructor <;> { field_simp [hD]; linarith }
    have hInterUniq : ∀ h₁ h₂ p, detH h₁ h₂ ≠ 0 →
        evalH h₁ p = 0 → evalH h₂ p = 0 → p = intersect2D h₁ h₂ := by
      intro h₁ h₂ p hD hp₁ hp₂
      dsimp only [evalH, intersect2D, detH] at *
      have hx : p.1 * (h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1) = -h₁.2 * h₂.1.2 + h₂.2 * h₁.1.2 := by
        have hcomb : p.1 * (h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1) - (-h₁.2 * h₂.1.2 + h₂.2 * h₁.1.2) =
            h₂.1.2 * (h₁.1.1 * p.1 + h₁.1.2 * p.2 + h₁.2) -
            h₁.1.2 * (h₂.1.1 * p.1 + h₂.1.2 * p.2 + h₂.2) := by ring
        rw [hp₁, hp₂] at hcomb
        linarith
      have hy : p.2 * (h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1) = -h₁.1.1 * h₂.2 + h₂.1.1 * h₁.2 := by
        have hcomb : p.2 * (h₁.1.1 * h₂.1.2 - h₁.1.2 * h₂.1.1) - (-h₁.1.1 * h₂.2 + h₂.1.1 * h₁.2) =
            h₁.1.1 * (h₂.1.1 * p.1 + h₂.1.2 * p.2 + h₂.2) -
            h₂.1.1 * (h₁.1.1 * p.1 + h₁.1.2 * p.2 + h₁.2) := by ring
        rw [hp₁, hp₂] at hcomb
        linarith
      exact Prod.ext ((eq_div_iff hD).mpr hx) ((eq_div_iff hD).mpr hy)
    let pairs := (ineqs.flatMap fun h₁ => ineqs.map fun h₂ => (h₁, h₂)).filter
      (fun pr => decide (detH pr.1 pr.2 ≠ 0 ∧ intersect2D pr.1 pr.2 ∈ Ω))
    let V : Finset (ℝ × ℝ) := (pairs.map (fun pr => intersect2D pr.1 pr.2)).toFinset
    have hV_wit : ∀ q ∈ V, q ∈ Ω ∧
        ∃ h₁ ∈ ineqs, ∃ h₂ ∈ ineqs,
          detH h₁ h₂ ≠ 0 ∧ evalH h₁ q = 0 ∧ evalH h₂ q = 0 := by
      intro q hq
      dsimp only [V, pairs] at hq
      rw [List.mem_toFinset, List.mem_map] at hq
      rcases hq with ⟨⟨h₁, h₂⟩, hpr, rfl⟩
      rw [List.mem_filter] at hpr
      rcases hpr with ⟨hmem, hdec⟩
      simp only [decide_eq_true_eq] at hdec
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨h₁', hh₁', hmem₂⟩
      rw [List.mem_map] at hmem₂
      rcases hmem₂ with ⟨h₂', hh₂', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      obtain ⟨hz₁, hz₂⟩ := hInterZero h₁' h₂' hdec.1
      exact ⟨hdec.2, h₁', hh₁', h₂', hh₂', hdec.1, hz₁, hz₂⟩
    have hMemV : ∀ p ∈ Ω, ∀ h₁ ∈ ineqs, ∀ h₂ ∈ ineqs,
        detH h₁ h₂ ≠ 0 → evalH h₁ p = 0 → evalH h₂ p = 0 → p ∈ V := by
      intro p hp h₁ hh₁ h₂ hh₂ hD hz₁ hz₂
      have hp_eq : p = intersect2D h₁ h₂ := hInterUniq h₁ h₂ p hD hz₁ hz₂
      dsimp only [V, pairs]
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨(h₁, h₂), ?_, hp_eq.symm⟩
      rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [List.mem_flatMap]
        exact ⟨h₁, hh₁, List.mem_map.mpr ⟨h₂, hh₂, rfl⟩⟩
      · simp only [decide_eq_true_eq]
        exact ⟨hD, hp_eq ▸ hp⟩
    have hConvΩ : Convex ℝ Ω := by
      intro x hx y hy a b ha hb hab h hh
      have hlin : h.1.1 * (a • x + b • y).1 + h.1.2 * (a • x + b • y).2 + h.2 =
          a * (h.1.1 * x.1 + h.1.2 * x.2 + h.2) + b * (h.1.1 * y.1 + h.1.2 * y.2 + h.2) := by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc h.1.1 * (a * x.1 + b * y.1) + h.1.2 * (a * x.2 + b * y.2) + h.2
            = h.1.1 * (a * x.1 + b * y.1) + h.1.2 * (a * x.2 + b * y.2) + (a + b) * h.2 := by
                rw [hab, one_mul]
          _ = a * (h.1.1 * x.1 + h.1.2 * x.2 + h.2) + b * (h.1.1 * y.1 + h.1.2 * y.2 + h.2) := by
                ring
      rw [hlin]
      exact add_nonneg (mul_nonneg ha (hx h hh)) (mul_nonneg hb (hy h hh))
    have hMinPos : ∀ L : List ℝ, (∀ x ∈ L, 0 < x) →
        0 < L.foldr min 1 ∧ (∀ x ∈ L, L.foldr min 1 ≤ x) := by
      intro L
      induction L with
      | nil =>
          intro _
          exact ⟨by norm_num, fun _ hx => False.elim (List.not_mem_nil hx)⟩
      | cons a as ih =>
          intro hpos
          have ha : 0 < a := hpos a List.mem_cons_self
          obtain ⟨hrec_pos, hrec_le⟩ := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
          refine ⟨lt_min ha hrec_pos, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hrec_le x hmem)
    obtain ⟨C₀, hC₀⟩ := Metric.isBounded_iff.mp hBdd
    let C : ℝ := max C₀ 0
    have hC_dist : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ C :=
      fun x hx y hy => le_trans (hC₀ hx hy) (le_max_left C₀ 0)
    have hRaySup : ∀ p₀ ∈ Ω, ∀ v : ℝ × ℝ, v ≠ (0, 0) →
        ∃ t : ℝ, 0 ≤ t ∧ p₀ + t • v ∈ Ω ∧
          ∃ h ∈ ineqs, h.1.1 * v.1 + h.1.2 * v.2 < 0 ∧ evalH h (p₀ + t • v) = 0 := by
      intro p₀ hp₀ v hv
      let I : Set ℝ := {t : ℝ | p₀ + t • v ∈ Ω}
      have h0I : (0 : ℝ) ∈ I := by
        show p₀ + (0 : ℝ) • v ∈ Ω
        simpa using hp₀
      have hClosedI : IsClosed I := by
        have hEq : I = ⋂ (h : (ℝ × ℝ) × ℝ) (_ : h ∈ ineqs),
            {t : ℝ | 0 ≤ h.1.1 * (p₀.1 + t * v.1) + h.1.2 * (p₀.2 + t * v.2) + h.2} := by
          ext t
          simp [I, Ω]
        rw [hEq]
        refine isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_le continuous_const ?_
        exact (((continuous_const.add (continuous_id.mul continuous_const)).const_mul h.1.1).add
          ((continuous_const.add (continuous_id.mul continuous_const)).const_mul h.1.2)).add
          continuous_const
      let η : ℝ := max (|v.1|) (|v.2|)
      have hη_pos : 0 < η := by
        by_contra hle
        have h1 : |v.1| ≤ 0 := le_trans (le_max_left _ _) (not_lt.mp hle)
        have h2 : |v.2| ≤ 0 := le_trans (le_max_right _ _) (not_lt.mp hle)
        have hv1 : v.1 = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        have hv2 : v.2 = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
        exact hv (Prod.ext hv1 hv2)
      have hSubIcc : I ⊆ Set.Icc (-(C / η)) (C / η) := by
        intro t ht
        have hd : dist (p₀ + t • v) p₀ ≤ C := hC_dist _ ht _ hp₀
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
        have hd1 : |t| * |v.1| ≤ C := by
          have hsub1 : (p₀ + t • v).1 - p₀.1 = t * v.1 := by simp [smul_eq_mul]
          calc |t| * |v.1| = |t * v.1| := (abs_mul t v.1).symm
            _ = |(p₀ + t • v).1 - p₀.1| := by rw [hsub1]
            _ ≤ max (|(p₀ + t • v).1 - p₀.1|) (|(p₀ + t • v).2 - p₀.2|) := le_max_left _ _
            _ ≤ C := hd
        have hd2 : |t| * |v.2| ≤ C := by
          have hsub2 : (p₀ + t • v).2 - p₀.2 = t * v.2 := by simp [smul_eq_mul]
          calc |t| * |v.2| = |t * v.2| := (abs_mul t v.2).symm
            _ = |(p₀ + t • v).2 - p₀.2| := by rw [hsub2]
            _ ≤ max (|(p₀ + t • v).1 - p₀.1|) (|(p₀ + t • v).2 - p₀.2|) := le_max_right _ _
            _ ≤ C := hd
        have hdη : |t| * η ≤ C := by
          rcases max_choice (|v.1|) (|v.2|) with hη1 | hη2 <;> rw [show η = _ from ‹_›]
          · exact hd1
          · exact hd2
        have htabs : |t| ≤ C / η := (le_div_iff₀ hη_pos).mpr hdη
        exact abs_le.mp htabs
      have hCompI : IsCompact I := IsCompact.of_isClosed_subset isCompact_Icc hClosedI hSubIcc
      obtain ⟨ht_mem, ht_ub⟩ := hCompI.isGreatest_sSup ⟨0, h0I⟩
      let t_hi : ℝ := sSup I
      have ht_nonneg : 0 ≤ t_hi := ht_ub h0I
      let p_hi : ℝ × ℝ := p₀ + t_hi • v
      have hp_hi : p_hi ∈ Ω := ht_mem
      refine ⟨t_hi, ht_nonneg, hp_hi, ?_⟩
      by_contra hNoActive
      let bad := ineqs.filter (fun h => decide (h.1.1 * v.1 + h.1.2 * v.2 < 0))
      let ratios := bad.map (fun h => evalH h p_hi / -(h.1.1 * v.1 + h.1.2 * v.2))
      have hRatPos : ∀ r ∈ ratios, 0 < r := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨h, hh_bad, rfl⟩
        rw [List.mem_filter] at hh_bad
        rcases hh_bad with ⟨hh_in, hdec⟩
        simp only [decide_eq_true_eq] at hdec
        have hge : 0 ≤ evalH h p_hi := hp_hi h hh_in
        have hne : evalH h p_hi ≠ 0 := fun hz => hNoActive ⟨h, hh_in, hdec, hz⟩
        have hgt : 0 < evalH h p_hi := lt_of_le_of_ne hge (Ne.symm hne)
        exact div_pos hgt (neg_pos.mpr hdec)
      obtain ⟨hmin_pos, hmin_le⟩ := hMinPos ratios hRatPos
      let δ : ℝ := (1 / 2 : ℝ) * ratios.foldr min 1
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hInI : t_hi + δ ∈ I := by
        intro h hh_in
        have hexp : h.1.1 * (p₀ + (t_hi + δ) • v).1 + h.1.2 * (p₀ + (t_hi + δ) • v).2 + h.2 =
            evalH h p_hi + δ * (h.1.1 * v.1 + h.1.2 * v.2) := by
          dsimp only [evalH, p_hi]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hexp]
        by_cases hsl : h.1.1 * v.1 + h.1.2 * v.2 < 0
        · have hh_bad : h ∈ bad := List.mem_filter.mpr ⟨hh_in, decide_eq_true hsl⟩
          have hr_mem : evalH h p_hi / -(h.1.1 * v.1 + h.1.2 * v.2) ∈ ratios :=
            List.mem_map.mpr ⟨h, hh_bad, rfl⟩
          have hle_r : ratios.foldr min 1 ≤ evalH h p_hi / -(h.1.1 * v.1 + h.1.2 * v.2) :=
            hmin_le _ hr_mem
          have hδ_lt : δ < evalH h p_hi / -(h.1.1 * v.1 + h.1.2 * v.2) := by
            dsimp only [δ]; linarith
          have hmul_lt : δ * -(h.1.1 * v.1 + h.1.2 * v.2) < evalH h p_hi :=
            (lt_div_iff₀ (neg_pos.mpr hsl)).mp hδ_lt
          linarith
        · have hsl_ge : 0 ≤ h.1.1 * v.1 + h.1.2 * v.2 := not_lt.mp hsl
          exact add_nonneg (hp_hi h hh_in) (mul_nonneg (le_of_lt hδ_pos) hsl_ge)
      have hle_hi : t_hi + δ ≤ t_hi := ht_ub hInI
      linarith
    have hChord : ∀ p₀ ∈ Ω, ∀ v : ℝ × ℝ, v ≠ (0, 0) →
        ∃ (t_lo t_hi : ℝ) (h_lo h_hi : (ℝ × ℝ) × ℝ),
          let p_lo := p₀ - t_lo • v
          let p_hi := p₀ + t_hi • v
          p_lo ∈ Ω ∧ p_hi ∈ Ω ∧ p₀ ∈ segment ℝ p_lo p_hi ∧
          h_lo ∈ ineqs ∧ h_lo.1.1 * v.1 + h_lo.1.2 * v.2 ≠ 0 ∧ evalH h_lo p_lo = 0 ∧
          h_hi ∈ ineqs ∧ h_hi.1.1 * v.1 + h_hi.1.2 * v.2 ≠ 0 ∧ evalH h_hi p_hi = 0 := by
      intro p₀ hp₀ v hv
      obtain ⟨t_hi, ht_hi0, hp_hi, h_hi, hh_hi, hsl_hi, hz_hi⟩ := hRaySup p₀ hp₀ v hv
      obtain ⟨t_lo, ht_lo0, hp_lo0, h_lo, hh_lo, hsl_lo, hz_lo0⟩ :=
        hRaySup p₀ hp₀ (-v) (neg_ne_zero.mpr hv)
      have hp_lo_eq : p₀ + t_lo • (-v) = p₀ - t_lo • v := by
        rw [smul_neg, sub_eq_add_neg]
      rw [hp_lo_eq] at hp_lo0 hz_lo0
      have hsl_lo' : h_lo.1.1 * v.1 + h_lo.1.2 * v.2 ≠ 0 := by
        simp only [Prod.fst_neg, Prod.snd_neg] at hsl_lo
        linarith
      refine ⟨t_lo, t_hi, h_lo, h_hi, hp_lo0, hp_hi, ?_,
        hh_lo, hsl_lo', hz_lo0, hh_hi, ne_of_lt hsl_hi, hz_hi⟩
      rcases eq_or_lt_of_le (add_nonneg ht_lo0 ht_hi0) with hsum0 | hsum_pos
      · have ht0 : t_lo = 0 := by linarith
        have hplo : p₀ - t_lo • v = p₀ := by rw [ht0, zero_smul, sub_zero]
        rw [hplo]
        exact left_mem_segment ℝ p₀ (p₀ + t_hi • v)
      · rw [segment_eq_image]
        refine ⟨t_lo / (t_lo + t_hi), ⟨div_nonneg ht_lo0 (le_of_lt hsum_pos),
          div_le_one_of_le₀ (by linarith) (le_of_lt hsum_pos)⟩, ?_⟩
        generalize hs_sum : t_lo + t_hi = s_tot at hsum_pos ⊢
        have hs_ne : s_tot ≠ 0 := ne_of_gt hsum_pos
        ext <;> {
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hs_ne]
          rw [← hs_sum]
          ring
        }
    have hBdryLine : ∀ p₁ ∈ Ω, ∀ h₁ ∈ ineqs,
        (h₁.1.1 ≠ 0 ∨ h₁.1.2 ≠ 0) → evalH h₁ p₁ = 0 →
        p₁ ∈ convexHull ℝ (V : Set (ℝ × ℝ)) := by
      intro p₁ hp₁ h₁ hh₁ hnz hz₁
      let v : ℝ × ℝ := (-h₁.1.2, h₁.1.1)
      have hv : v ≠ (0, 0) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨h0a, h0b⟩
        rcases hnz with ha | hb
        · exact ha h0b
        · exact hb (by linarith)
      obtain ⟨t_lo, t_hi, h_lo, h_hi, hplo, hphi, hseg,
        hh_lo, hsl_lo, hz_lo, hh_hi, hsl_hi, hz_hi⟩ := hChord p₁ hp₁ v hv
      have hz1_lo : evalH h₁ (p₁ - t_lo • v) = 0 := by
        have hlin : evalH h₁ (p₁ - t_lo • v) = evalH h₁ p₁ := by
          dsimp only [evalH, v]
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hlin, hz₁]
      have hz1_hi : evalH h₁ (p₁ + t_hi • v) = 0 := by
        have hlin : evalH h₁ (p₁ + t_hi • v) = evalH h₁ p₁ := by
          dsimp only [evalH, v]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hlin, hz₁]
      have hD_lo : detH h₁ h_lo ≠ 0 := by
        have hEq : detH h₁ h_lo = h_lo.1.1 * v.1 + h_lo.1.2 * v.2 := by
          dsimp only [detH, v]; ring
        rwa [hEq]
      have hD_hi : detH h₁ h_hi ≠ 0 := by
        have hEq : detH h₁ h_hi = h_hi.1.1 * v.1 + h_hi.1.2 * v.2 := by
          dsimp only [detH, v]; ring
        rwa [hEq]
      have hq_lo_V : p₁ - t_lo • v ∈ V := hMemV _ hplo h₁ hh₁ h_lo hh_lo hD_lo hz1_lo hz_lo
      have hq_hi_V : p₁ + t_hi • v ∈ V := hMemV _ hphi h₁ hh₁ h_hi hh_hi hD_hi hz1_hi hz_hi
      exact (convex_convexHull ℝ (V : Set (ℝ × ℝ))).segment_subset
        (subset_convexHull ℝ _ hq_lo_V) (subset_convexHull ℝ _ hq_hi_V) hseg
    have hΩ_eq : Ω = convexHull ℝ (V : Set (ℝ × ℝ)) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        obtain ⟨t_lo, t_hi, h_lo, h_hi, hplo, hphi, hseg,
          hh_lo, hsl_lo, hz_lo, hh_hi, hsl_hi, hz_hi⟩ :=
          hChord p hp (1, 0) (by intro h; exact one_ne_zero (Prod.mk.inj h).1)
        have hnz_lo : h_lo.1.1 ≠ 0 := by simpa using hsl_lo
        have hnz_hi : h_hi.1.1 ≠ 0 := by simpa using hsl_hi
        exact (convex_convexHull ℝ (V : Set (ℝ × ℝ))).segment_subset
          (hBdryLine _ hplo h_lo hh_lo (Or.inl hnz_lo) hz_lo)
          (hBdryLine _ hphi h_hi hh_hi (Or.inl hnz_hi) hz_hi) hseg
      · exact convexHull_min (fun q hq => (hV_wit q hq).1) hConvΩ
    have hExt : ∀ q ∈ V, ∀ u ∈ Ω, ∀ w ∈ Ω, q ∈ segment ℝ u w → q = u ∨ q = w := by
      intro q hq u hu w hw hseg
      obtain ⟨_, h₁, hh₁, h₂, hh₂, hD, hz₁, hz₂⟩ := hV_wit q hq
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, hq_eq⟩
      dsimp only at hq_eq
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · left; simpa using hq_eq.symm
      · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
        · right; simpa using hq_eq.symm
        · left
          have h1u : 0 ≤ evalH h₁ u := hu h₁ hh₁
          have h1w : 0 ≤ evalH h₁ w := hw h₁ hh₁
          have h2u : 0 ≤ evalH h₂ u := hu h₂ hh₂
          have h2w : 0 ≤ evalH h₂ w := hw h₂ hh₂
          have h1comb : (1 - θ) * evalH h₁ u + θ * evalH h₁ w = 0 := by
            calc (1 - θ) * evalH h₁ u + θ * evalH h₁ w
                = evalH h₁ ((1 - θ) • u + θ • w) := by
                    dsimp only [evalH]
                    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                    ring
              _ = evalH h₁ q := by rw [hq_eq]
              _ = 0 := hz₁
          have h2comb : (1 - θ) * evalH h₂ u + θ * evalH h₂ w = 0 := by
            calc (1 - θ) * evalH h₂ u + θ * evalH h₂ w
                = evalH h₂ ((1 - θ) • u + θ • w) := by
                    dsimp only [evalH]
                    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                    ring
              _ = evalH h₂ q := by rw [hq_eq]
              _ = 0 := hz₂
          have hu1_0 : evalH h₁ u = 0 := by nlinarith
          have hu2_0 : evalH h₂ u = 0 := by nlinarith
          exact (hInterUniq h₁ h₂ q hD hz₁ hz₂).trans (hInterUniq h₁ h₂ u hD hu1_0 hu2_0).symm
    exact ⟨V, hΩ_eq, hV_wit, hExt⟩
  obtain ⟨V, hΩ_eq, hV_wit, hExt⟩ := hStage1
  clear hBdd
  have hStage2 :
      (∀ d : ℝ × ℝ, d ≠ (0, 0) → 0 ≤ tau d ∧ tau d < 4) ∧
      (∀ d₁ d₂ : ℝ × ℝ, d₁ ≠ (0, 0) → d₂ ≠ (0, 0) →
        (tau d₁ = tau d₂ ↔ ∃ lam : ℝ, 0 < lam ∧ d₁ = lam • d₂)) ∧
      (∀ d₁ d₂ : ℝ × ℝ, d₁ ≠ (0, 0) → d₂ ≠ (0, 0) →
        tau d₁ ≤ tau d₂ →
        let δ : ℝ := tau d₂ - tau d₁
        (0 < det2D d₁ d₂ ↔ 0 < δ ∧ δ < 2) ∧
        (det2D d₁ d₂ = 0 ↔ δ = 0 ∨ δ = 2) ∧
        (det2D d₁ d₂ < 0 ↔ 2 < δ)) := by
    let phiPiece : ℝ → ℝ × ℝ := fun t =>
      if t ≤ 1 then (1 - t, t)
      else if t ≤ 2 then (1 - t, 2 - t)
      else if t ≤ 3 then (t - 3, 2 - t)
      else (t - 3, t - 4)
    have hNormPos : ∀ d : ℝ × ℝ, d ≠ (0, 0) → 0 < |d.1| + |d.2| := by
      intro d hd
      by_contra hle
      have h1 : |d.1| = 0 := le_antisymm (by linarith [abs_nonneg d.2]) (abs_nonneg d.1)
      have h2 : |d.2| = 0 := le_antisymm (by linarith [abs_nonneg d.1]) (abs_nonneg d.2)
      exact hd (Prod.ext (abs_eq_zero.mp h1) (abs_eq_zero.mp h2))
    have hRecon : ∀ d : ℝ × ℝ, d ≠ (0, 0) →
        0 ≤ tau d ∧ tau d < 4 ∧ d = (|d.1| + |d.2|) • phiPiece (tau d) := by
      intro d hd
      have hs_pos : 0 < |d.1| + |d.2| := hNormPos d hd
      have hs_ne : |d.1| + |d.2| ≠ 0 := ne_of_gt hs_pos
      by_cases hy : 0 ≤ d.2
      · by_cases hx : 0 ≤ d.1
        · have hs_eq : |d.1| + |d.2| = d.1 + d.2 := by rw [abs_of_nonneg hx, abs_of_nonneg hy]
          have hdiv_ge : 0 ≤ d.1 / (|d.1| + |d.2|) := div_nonneg hx (le_of_lt hs_pos)
          have hdiv_le : d.1 / (|d.1| + |d.2|) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (le_of_lt hs_pos)
          have htau_eq : tau d = 1 - d.1 / (|d.1| + |d.2|) := by dsimp [tau]; simp [hy]
          have ht_le1 : tau d ≤ 1 := by linarith
          refine ⟨by linarith, by linarith, ?_⟩
          dsimp only [phiPiece]
          simp only [ht_le1, ↓reduceIte]
          rw [htau_eq]
          generalize |d.1| + |d.2| = s at hs_ne hs_eq ⊢
          ext <;> {
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            field_simp [hs_ne]
            linarith
          }
        · have hx_lt : d.1 < 0 := not_le.mp hx
          have hs_eq : |d.1| + |d.2| = -d.1 + d.2 := by rw [abs_of_neg hx_lt, abs_of_nonneg hy]
          have hdiv_lt : d.1 / (|d.1| + |d.2|) < 0 := div_neg_of_neg_of_pos hx_lt hs_pos
          have hdiv_ge : -1 ≤ d.1 / (|d.1| + |d.2|) := by
            rw [le_div_iff₀ hs_pos]; linarith
          have htau_eq : tau d = 1 - d.1 / (|d.1| + |d.2|) := by dsimp [tau]; simp [hy]
          have ht_not1 : ¬ (tau d ≤ 1) := by linarith
          have ht_le2 : tau d ≤ 2 := by linarith
          refine ⟨by linarith, by linarith, ?_⟩
          dsimp only [phiPiece]
          simp only [ht_not1, ht_le2, ↓reduceIte]
          rw [htau_eq]
          generalize |d.1| + |d.2| = s at hs_ne hs_eq ⊢
          ext <;> {
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            field_simp [hs_ne]
            linarith
          }
      · have hy_lt : d.2 < 0 := not_le.mp hy
        by_cases hx : d.1 ≤ 0
        · have hs_eq : |d.1| + |d.2| = -d.1 - d.2 := by
            rw [abs_of_nonpos hx, abs_of_neg hy_lt]; ring
          have hdiv_le : d.1 / (|d.1| + |d.2|) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (le_of_lt hs_pos)
          have hdiv_gt : -1 < d.1 / (|d.1| + |d.2|) := by
            rw [lt_div_iff₀ hs_pos]; linarith
          have htau_eq : tau d = 3 + d.1 / (|d.1| + |d.2|) := by dsimp [tau]; simp [hy]
          have ht_not1 : ¬ (tau d ≤ 1) := by linarith
          have ht_not2 : ¬ (tau d ≤ 2) := by linarith
          have ht_le3 : tau d ≤ 3 := by linarith
          refine ⟨by linarith, by linarith, ?_⟩
          dsimp only [phiPiece]
          simp only [ht_not1, ht_not2, ht_le3, ↓reduceIte]
          rw [htau_eq]
          generalize |d.1| + |d.2| = s at hs_ne hs_eq ⊢
          ext <;> {
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            field_simp [hs_ne]
            linarith
          }
        · have hx_gt : 0 < d.1 := not_le.mp hx
          have hs_eq : |d.1| + |d.2| = d.1 - d.2 := by
            rw [abs_of_pos hx_gt, abs_of_neg hy_lt]; ring
          have hdiv_gt : 0 < d.1 / (|d.1| + |d.2|) := div_pos hx_gt hs_pos
          have hdiv_lt : d.1 / (|d.1| + |d.2|) < 1 := (div_lt_one hs_pos).mpr (by linarith)
          have htau_eq : tau d = 3 + d.1 / (|d.1| + |d.2|) := by dsimp [tau]; simp [hy]
          have ht_not1 : ¬ (tau d ≤ 1) := by linarith
          have ht_not2 : ¬ (tau d ≤ 2) := by linarith
          have ht_not3 : ¬ (tau d ≤ 3) := by linarith
          refine ⟨by linarith, by linarith, ?_⟩
          dsimp only [phiPiece]
          simp only [ht_not1, ht_not2, ht_not3, ↓reduceIte]
          rw [htau_eq]
          generalize |d.1| + |d.2| = s at hs_ne hs_eq ⊢
          ext <;> {
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            field_simp [hs_ne]
            linarith
          }
    have hPhiDet : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < 4 →
        let δ := t₂ - t₁
        (δ = 0 → det2D (phiPiece t₁) (phiPiece t₂) = 0) ∧
        (0 < δ → δ < 2 → 0 < det2D (phiPiece t₁) (phiPiece t₂)) ∧
        (δ = 2 → det2D (phiPiece t₁) (phiPiece t₂) = 0) ∧
        (2 < δ → det2D (phiPiece t₁) (phiPiece t₂) < 0) := by
      intro t₁ t₂ ht₁0 hle ht₂4
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hδ0
        have heq : t₁ = t₂ := by linarith
        rw [heq]
        dsimp only [det2D]; ring
      · intro hδ_pos hδ_lt2
        by_cases h1a : t₁ ≤ 1
        · by_cases h2a : t₂ ≤ 1
          · dsimp only [phiPiece, det2D]; simp only [h1a, h2a, ↓reduceIte]; linarith
          · by_cases h2b : t₂ ≤ 2
            · dsimp only [phiPiece, det2D]; simp only [h1a, h2a, h2b, ↓reduceIte]
              have hId : (1 - t₁) * (2 - t₂) - t₁ * (1 - t₂) =
                  (1 - t₁) * (2 - t₂) + t₁ * (t₂ - 1) := by ring
              rw [hId]
              rcases eq_or_lt_of_le ht₁0 with rfl | ht₁_pos
              · nlinarith
              · nlinarith
            · by_cases h2c : t₂ ≤ 3
              · dsimp only [phiPiece, det2D]; simp only [h1a, h2a, h2b, h2c, ↓reduceIte]
                linarith
              · linarith
        · by_cases h1b : t₁ ≤ 2
          · have h2a : ¬ (t₂ ≤ 1) := by linarith
            by_cases h2b : t₂ ≤ 2
            · dsimp only [phiPiece, det2D]; simp only [h1a, h1b, h2a, h2b, ↓reduceIte]
              linarith
            · by_cases h2c : t₂ ≤ 3
              · dsimp only [phiPiece, det2D]
                simp only [h1a, h1b, h2a, h2b, h2c, ↓reduceIte]
                have hId : (1 - t₁) * (2 - t₂) - (2 - t₁) * (t₂ - 3) =
                    (2 - t₁) * (3 - t₂) + (t₁ - 1) * (t₂ - 2) := by ring
                rw [hId]
                nlinarith
              · dsimp only [phiPiece, det2D]
                simp only [h1a, h1b, h2a, h2b, h2c, ↓reduceIte]
                linarith
          · by_cases h1c : t₁ ≤ 3
            · have h2a : ¬ (t₂ ≤ 1) := by linarith
              have h2b : ¬ (t₂ ≤ 2) := by linarith
              by_cases h2c : t₂ ≤ 3
              · dsimp only [phiPiece, det2D]
                simp only [h1a, h1b, h1c, h2a, h2b, h2c, ↓reduceIte]
                linarith
              · dsimp only [phiPiece, det2D]
                simp only [h1a, h1b, h1c, h2a, h2b, h2c, ↓reduceIte]
                have hId : (t₁ - 3) * (t₂ - 4) - (2 - t₁) * (t₂ - 3) =
                    (3 - t₁) * (4 - t₂) + (t₁ - 2) * (t₂ - 3) := by ring
                rw [hId]
                nlinarith
            · have h2a : ¬ (t₂ ≤ 1) := by linarith
              have h2b : ¬ (t₂ ≤ 2) := by linarith
              have h2c : ¬ (t₂ ≤ 3) := by linarith
              dsimp only [phiPiece, det2D]
              simp only [h1a, h1b, h1c, h2a, h2b, h2c, ↓reduceIte]
              linarith
      · intro hδ2
        by_cases h1a : t₁ ≤ 1
        · have h2a : ¬ (t₂ ≤ 1) := by linarith
          by_cases h2b : t₂ ≤ 2
          · have ht1_0 : t₁ = 0 := by linarith
            have ht2_2 : t₂ = 2 := by linarith
            dsimp only [phiPiece, det2D]
            rw [ht1_0, ht2_2]
            norm_num
          · have h2c : t₂ ≤ 3 := by linarith
            dsimp only [phiPiece, det2D]
            simp only [h1a, h2a, h2b, h2c, ↓reduceIte]
            linarith
        · have h1b : t₁ ≤ 2 := by linarith
          have h2a : ¬ (t₂ ≤ 1) := by linarith
          have h2b : ¬ (t₂ ≤ 2) := by linarith
          by_cases h2c : t₂ ≤ 3
          · linarith
          · dsimp only [phiPiece, det2D]
            simp only [h1a, h1b, h2a, h2b, h2c, ↓reduceIte]
            linarith
      · intro hδ_gt2
        by_cases h1a : t₁ ≤ 1
        · have h2a : ¬ (t₂ ≤ 1) := by linarith
          have h2b : ¬ (t₂ ≤ 2) := by linarith
          by_cases h2c : t₂ ≤ 3
          · dsimp only [phiPiece, det2D]
            simp only [h1a, h2a, h2b, h2c, ↓reduceIte]
            linarith
          · dsimp only [phiPiece, det2D]
            simp only [h1a, h2a, h2b, h2c, ↓reduceIte]
            have hId : (1 - t₁) * (t₂ - 4) - t₁ * (t₂ - 3) =
                -((1 - t₁) * (4 - t₂) + t₁ * (t₂ - 3)) := by ring
            rw [hId]
            rcases eq_or_lt_of_le ht₁0 with rfl | ht₁_pos
            · nlinarith
            · nlinarith
        · have h1b : t₁ ≤ 2 := by linarith
          have h2a : ¬ (t₂ ≤ 1) := by linarith
          have h2b : ¬ (t₂ ≤ 2) := by linarith
          have h2c : ¬ (t₂ ≤ 3) := by linarith
          dsimp only [phiPiece, det2D]
          simp only [h1a, h1b, h2a, h2b, h2c, ↓reduceIte]
          linarith
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      exact ⟨(hRecon d hd).1, (hRecon d hd).2.1⟩
    · intro d₁ d₂ hd₁ hd₂
      constructor
      · intro hEq
        have hs₁ : 0 < |d₁.1| + |d₁.2| := hNormPos d₁ hd₁
        have hs₂ : 0 < |d₂.1| + |d₂.2| := hNormPos d₂ hd₂
        have hr₁ := (hRecon d₁ hd₁).2.2
        have hr₂ := (hRecon d₂ hd₂).2.2
        have hEq' : tau d₁ = tau d₂ := hEq
        refine ⟨(|d₁.1| + |d₁.2|) / (|d₂.1| + |d₂.2|), div_pos hs₁ hs₂, ?_⟩
        calc d₁ = (|d₁.1| + |d₁.2|) • phiPiece (tau d₁) := hr₁
          _ = (|d₁.1| + |d₁.2|) • phiPiece (tau d₂) := by rw [hEq']
          _ = ((|d₁.1| + |d₁.2|) / (|d₂.1| + |d₂.2|)) •
                ((|d₂.1| + |d₂.2|) • phiPiece (tau d₂)) := by
              rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt hs₂)]
          _ = ((|d₁.1| + |d₁.2|) / (|d₂.1| + |d₂.2|)) • d₂ := by rw [← hr₂]
      · rintro ⟨lam, hlam_pos, rfl⟩
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        have hs_scale : |(lam • d₂).1| + |(lam • d₂).2| = lam * (|d₂.1| + |d₂.2|) := by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hlam_pos]
          ring
        have hy_iff : (0 ≤ (lam • d₂).2) ↔ (0 ≤ d₂.2) := by
          simp only [Prod.smul_snd, smul_eq_mul]
          exact mul_nonneg_iff_of_pos_left hlam_pos
        have hdiv_eq : (lam • d₂).1 / (|(lam • d₂).1| + |(lam • d₂).2|) =
            d₂.1 / (|d₂.1| + |d₂.2|) := by
          rw [hs_scale]
          simp only [Prod.smul_fst, smul_eq_mul]
          exact mul_div_mul_left d₂.1 (|d₂.1| + |d₂.2|) hlam_ne
        change (if 0 ≤ (lam • d₂).2 then 1 - (lam • d₂).1 / (|(lam • d₂).1| + |(lam • d₂).2|)
                else 3 + (lam • d₂).1 / (|(lam • d₂).1| + |(lam • d₂).2|)) =
               (if 0 ≤ d₂.2 then 1 - d₂.1 / (|d₂.1| + |d₂.2|)
                else 3 + d₂.1 / (|d₂.1| + |d₂.2|))
        by_cases hy : 0 ≤ d₂.2
        · have hy' : 0 ≤ (lam • d₂).2 := hy_iff.mpr hy
          simp only [hy, hy', ↓reduceIte, hdiv_eq]
        · have hy' : ¬ (0 ≤ (lam • d₂).2) := fun h => hy (hy_iff.mp h)
          simp only [hy, hy', ↓reduceIte, hdiv_eq]
    · intro d₁ d₂ hd₁ hd₂ htle
      obtain ⟨ht₁0, _, hr₁⟩ := hRecon d₁ hd₁
      obtain ⟨_, ht₂4, hr₂⟩ := hRecon d₂ hd₂
      have hs₁ : 0 < |d₁.1| + |d₁.2| := hNormPos d₁ hd₁
      have hs₂ : 0 < |d₂.1| + |d₂.2| := hNormPos d₂ hd₂
      have hprod_pos : 0 < (|d₁.1| + |d₁.2|) * (|d₂.1| + |d₂.2|) := mul_pos hs₁ hs₂
      have hdet_scale : det2D d₁ d₂ =
          ((|d₁.1| + |d₁.2|) * (|d₂.1| + |d₂.2|)) * det2D (phiPiece (tau d₁)) (phiPiece (tau d₂)) := by
        conv_lhs => rw [hr₁, hr₂]
        dsimp only [det2D]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      obtain ⟨hc0, hcPos, hc2, hcNeg⟩ := hPhiDet (tau d₁) (tau d₂) ht₁0 htle ht₂4
      let δ := tau d₂ - tau d₁
      have hδ_ge0 : 0 ≤ δ := sub_nonneg.mpr htle
      have hCases : δ = 0 ∨ (0 < δ ∧ δ < 2) ∨ δ = 2 ∨ 2 < δ := by
        rcases eq_or_lt_of_le hδ_ge0 with h0 | hpos
        · exact Or.inl h0.symm
        · rcases lt_trichotomy δ 2 with hlt2 | heq2 | hgt2
          · exact Or.inr (Or.inl ⟨hpos, hlt2⟩)
          · exact Or.inr (Or.inr (Or.inl heq2))
          · exact Or.inr (Or.inr (Or.inr hgt2))
      rw [hdet_scale]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hpos
          rcases hCases with h0 | hmid | h2 | hgt
          · rw [hc0 h0, mul_zero] at hpos; linarith
          · exact hmid
          · rw [hc2 h2, mul_zero] at hpos; linarith
          · have hn := mul_neg_of_pos_of_neg hprod_pos (hcNeg hgt); linarith
        · rintro ⟨hp1, hp2⟩
          exact mul_pos hprod_pos (hcPos hp1 hp2)
      · constructor
        · intro hz
          rcases hCases with h0 | ⟨hp1, hp2⟩ | h2 | hgt
          · exact Or.inl h0
          · have hp := mul_pos hprod_pos (hcPos hp1 hp2); linarith
          · exact Or.inr h2
          · have hn := mul_neg_of_pos_of_neg hprod_pos (hcNeg hgt); linarith
        · rintro (h0 | h2)
          · rw [hc0 h0, mul_zero]
          · rw [hc2 h2, mul_zero]
      · constructor
        · intro hneg
          rcases hCases with h0 | ⟨hp1, hp2⟩ | h2 | hgt
          · rw [hc0 h0, mul_zero] at hneg; linarith
          · have hp := mul_pos hprod_pos (hcPos hp1 hp2); linarith
          · rw [hc2 h2, mul_zero] at hneg; linarith
          · exact hgt
        · intro hgt
          exact mul_neg_of_pos_of_neg hprod_pos (hcNeg hgt)
  obtain ⟨hTauRange, hTauEq, hTauDet⟩ := hStage2
  have hConvΩ : Convex ℝ Ω := by
    rw [hΩ_eq]
    exact convex_convexHull ℝ _
  have hV_sub_Ω : ∀ q ∈ V, q ∈ Ω := fun q hq => (hV_wit q hq).1
  have hProdSum : ∀ (s : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ),
      (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 ∧ (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, Prod.fst_add, Prod.snd_add,
          ih.1, ih.2]
        exact ⟨rfl, rfl⟩
  by_cases hTriple : ∃ q₀ ∈ V, ∃ q₁ ∈ V, ∃ q₂ ∈ V, det2D (q₁ - q₀) (q₂ - q₀) ≠ 0
  · right
    rcases hTriple with ⟨q₀, hq₀, q₁, hq₁, q₂, hq₂, hD₀⟩
    let D₀ : ℝ := det2D (q₁ - q₀) (q₂ - q₀)
    have hq₁₀ : q₁ ≠ q₀ := by
      rintro rfl; apply hD₀; dsimp only [det2D]; simp only [sub_self, Prod.fst_zero, Prod.snd_zero]; ring
    have hq₂₀ : q₂ ≠ q₀ := by
      rintro rfl; apply hD₀; dsimp only [det2D]; simp only [sub_self, Prod.fst_zero, Prod.snd_zero]; ring
    have hq₂₁ : q₂ ≠ q₁ := by
      rintro rfl; apply hD₀; dsimp only [det2D]; ring
    let R₁ := V.erase q₀
    have hq₁_R₁ : q₁ ∈ R₁ := Finset.mem_erase.mpr ⟨hq₁₀, hq₁⟩
    let R₂ := R₁.erase q₁
    have hq₂_R₂ : q₂ ∈ R₂ := Finset.mem_erase.mpr ⟨hq₂₁, Finset.mem_erase.mpr ⟨hq₂₀, hq₂⟩⟩
    let R₃ := R₂.erase q₂
    have hCard1 : R₁.card + 1 = V.card := Finset.card_erase_add_one hq₀
    have hCard2 : R₂.card + 1 = R₁.card := Finset.card_erase_add_one hq₁_R₁
    have hCard3 : R₃.card + 1 = R₂.card := Finset.card_erase_add_one hq₂_R₂
    have hV_card : V.card = R₃.card + 3 := by omega
    have hV_card_ge3 : 3 ≤ V.card := by omega
    have hV_card_pos : 0 < (V.card : ℝ) := by positivity
    have hV_card_ne : (V.card : ℝ) ≠ 0 := ne_of_gt hV_card_pos
    have hSum1 : q₀ + ∑ q ∈ R₁, q = ∑ q ∈ V, q := Finset.add_sum_erase V id hq₀
    have hSum2 : q₁ + ∑ q ∈ R₂, q = ∑ q ∈ R₁, q := Finset.add_sum_erase R₁ id hq₁_R₁
    have hSum3 : q₂ + ∑ q ∈ R₃, q = ∑ q ∈ R₂, q := Finset.add_sum_erase R₂ id hq₂_R₂
    have hV_sum : ∑ q ∈ V, q = (q₀ + q₁ + q₂) + ∑ q ∈ R₃, q := by
      rw [← hSum1, ← hSum2, ← hSum3]
      abel
    let z₀ : ℝ × ℝ := (1 / 3 : ℝ) • (q₀ + q₁ + q₂)
    let lam1 : ℝ × ℝ → ℝ := fun p => det2D (p - q₀) (q₂ - q₀) / D₀
    let lam2 : ℝ × ℝ → ℝ := fun p => det2D (q₁ - q₀) (p - q₀) / D₀
    let lam0 : ℝ × ℝ → ℝ := fun p => 1 - lam1 p - lam2 p
    have hCont1 : Continuous lam1 := by
      dsimp only [lam1, det2D]
      exact ((((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D₀)
    have hCont2 : Continuous lam2 := by
      dsimp only [lam2, det2D]
      exact (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D₀)
    have hCont0 : Continuous lam0 := (continuous_const.sub hCont1).sub hCont2
    let U₀ : Set (ℝ × ℝ) := {p | 0 < lam0 p ∧ 0 < lam1 p ∧ 0 < lam2 p}
    have hOpenU₀ : IsOpen U₀ :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    have hz₀_U₀ : z₀ ∈ U₀ := by
      have hl1 : lam1 z₀ = 1 / 3 := by
        dsimp only [lam1]
        rw [div_eq_iff hD₀]
        dsimp only [z₀, D₀, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hl2 : lam2 z₀ = 1 / 3 := by
        dsimp only [lam2]
        rw [div_eq_iff hD₀]
        dsimp only [z₀, D₀, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hl0 : lam0 z₀ = 1 / 3 := by dsimp only [lam0]; rw [hl1, hl2]; norm_num
      exact ⟨by linarith, by linarith, by linarith⟩
    have hU₀_sub_Ω : U₀ ⊆ Ω := by
      rintro p ⟨hl0, hl1, hl2⟩
      let s := lam1 p + lam2 p
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let m_pt := (lam1 p / s) • q₁ + (lam2 p / s) • q₂
      have hm_Ω : m_pt ∈ Ω := hConvΩ (hV_sub_Ω q₁ hq₁) (hV_sub_Ω q₂ hq₂)
        (div_nonneg (le_of_lt hl1) (le_of_lt hs_pos))
        (div_nonneg (le_of_lt hl2) (le_of_lt hs_pos))
        (by dsimp [s]; field_simp [hs_ne])
      have hsm_eq : s • m_pt = lam1 p • q₁ + lam2 p • q₂ := by
        dsimp only [m_pt]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
      have hp_combo : lam0 p • q₀ + s • m_pt = p := by
        rw [hsm_eq]
        dsimp only [lam0, lam1, lam2]
        have hD₀_ne : D₀ ≠ 0 := hD₀
        generalize hd0_eq : D₀ = d0 at hD₀_ne ⊢
        ext <;> {
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hD₀_ne]
          rw [← hd0_eq]
          dsimp only [D₀, det2D]
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        }
      rw [← hp_combo]
      exact hConvΩ (hV_sub_Ω q₀ hq₀) hm_Ω (le_of_lt hl0) (le_of_lt hs_pos)
        (by dsimp [s, lam0]; ring)
    have hz₀_int : z₀ ∈ interior Ω := interior_maximal hU₀_sub_Ω hOpenU₀ hz₀_U₀
    obtain ⟨ε₀, hε₀_pos, hBall_z₀⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_int
    let c_Q : ℝ × ℝ := (V.card : ℝ)⁻¹ • ∑ q ∈ V, q
    let z_rest : ℝ × ℝ := if R₃ = ∅ then z₀ else (R₃.card : ℝ)⁻¹ • ∑ q ∈ R₃, q
    have hz_rest_Ω : z_rest ∈ Ω := by
      by_cases hR₃ : R₃ = ∅
      · dsimp only [z_rest]; simp only [hR₃, ↓reduceIte]; exact interior_subset hz₀_int
      · dsimp only [z_rest]; simp only [hR₃, ↓reduceIte]
        have hR₃_ne : R₃.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR₃
        have hR₃_pos : 0 < (R₃.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR₃_ne)
        rw [Finset.smul_sum]
        refine hConvΩ.sum_mem (fun _ _ => inv_nonneg.mpr (le_of_lt hR₃_pos)) ?_ (fun q hq => ?_)
        · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hR₃_pos)]
        · exact hV_sub_Ω q
            (Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hq)))
    let a_w : ℝ := 3 / (V.card : ℝ)
    let b_w : ℝ := (R₃.card : ℝ) / (V.card : ℝ)
    have ha_w_pos : 0 < a_w := div_pos (by norm_num) hV_card_pos
    have hb_w_nonneg : 0 ≤ b_w := div_nonneg (Nat.cast_nonneg _) (le_of_lt hV_card_pos)
    have hab_w_sum : a_w + b_w = 1 := by
      dsimp only [a_w, b_w]
      have hcast : (V.card : ℝ) = (R₃.card : ℝ) + 3 := by exact_mod_cast hV_card
      field_simp [hV_card_ne]
      linarith
    have hcQ_combo : a_w • z₀ + b_w • z_rest = c_Q := by
      dsimp only [c_Q, a_w, b_w, z₀, z_rest]
      rw [hV_sum]
      by_cases hR₃ : R₃ = ∅
      · simp only [hR₃, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_div, zero_smul,
          add_zero, Finset.sum_empty]
        ext <;> {
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hV_card_ne]
        }
      · simp only [hR₃, ↓reduceIte]
        have hR₃_ne : (R₃.card : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR₃)))
        ext <;> {
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hV_card_ne, hR₃_ne]
        }
    let ε_c : ℝ := a_w * ε₀
    have hεc_pos : 0 < ε_c := mul_pos ha_w_pos hε₀_pos
    have hBall_cQ : Metric.ball c_Q ε_c ⊆ Ω := by
      intro x hx
      let w : ℝ × ℝ := z₀ + a_w⁻¹ • (x - c_Q)
      have hw_ball : w ∈ Metric.ball z₀ ε₀ := by
        rw [Metric.mem_ball] at hx ⊢
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx ⊢
        have hw1 : |w.1 - z₀.1| = a_w⁻¹ * |x.1 - c_Q.1| := by
          dsimp only [w]
          simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, add_sub_cancel_left,
            abs_mul, abs_of_pos (inv_pos.mpr ha_w_pos)]
        have hw2 : |w.2 - z₀.2| = a_w⁻¹ * |x.2 - c_Q.2| := by
          dsimp only [w]
          simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, add_sub_cancel_left,
            abs_mul, abs_of_pos (inv_pos.mpr ha_w_pos)]
        rw [hw1, hw2]
        have hm1 : |x.1 - c_Q.1| < a_w * ε₀ := lt_of_le_of_lt (le_max_left _ _) hx
        have hm2 : |x.2 - c_Q.2| < a_w * ε₀ := lt_of_le_of_lt (le_max_right _ _) hx
        have hlt1 : a_w⁻¹ * |x.1 - c_Q.1| < ε₀ := by
          calc a_w⁻¹ * |x.1 - c_Q.1| < a_w⁻¹ * (a_w * ε₀) :=
                mul_lt_mul_of_pos_left hm1 (inv_pos.mpr ha_w_pos)
            _ = ε₀ := inv_mul_cancel_left₀ (ne_of_gt ha_w_pos) ε₀
        have hlt2 : a_w⁻¹ * |x.2 - c_Q.2| < ε₀ := by
          calc a_w⁻¹ * |x.2 - c_Q.2| < a_w⁻¹ * (a_w * ε₀) :=
                mul_lt_mul_of_pos_left hm2 (inv_pos.mpr ha_w_pos)
            _ = ε₀ := inv_mul_cancel_left₀ (ne_of_gt ha_w_pos) ε₀
        exact max_lt hlt1 hlt2
      have hw_Ω : w ∈ Ω := interior_subset (hBall_z₀ hw_ball)
      have hx_eq : a_w • w + b_w • z_rest = x := by
        dsimp only [w]
        rw [smul_add, smul_inv_smul₀ (ne_of_gt ha_w_pos)]
        ext <;> {
          have hc1 := congr_arg Prod.fst hcQ_combo
          have hc2 := congr_arg Prod.snd hcQ_combo
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc1 hc2 ⊢
          linarith
        }
      rw [← hx_eq]
      exact hConvΩ hw_Ω hz_rest_Ω (le_of_lt ha_w_pos) hb_w_nonneg hab_w_sum
    have hcQ_int : c_Q ∈ interior Ω :=
      interior_maximal hBall_cQ Metric.isOpen_ball (Metric.mem_ball_self hεc_pos)
    have hcQ_Ω : c_Q ∈ Ω := interior_subset hcQ_int
    have hStrict_cQ : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
        (∀ p ∈ Ω, 0 ≤ a * p.1 + b * p.2 + c) → 0 < a * c_Q.1 + b * c_Q.2 + c := by
      intro a b c hab hNonneg
      let M : ℝ := max (|a|) (|b|)
      have hM_pos : 0 < M := by
        rcases hab with ha | hb
        · exact lt_of_lt_of_le (abs_pos.mpr ha) (le_max_left _ _)
        · exact lt_of_lt_of_le (abs_pos.mpr hb) (le_max_right _ _)
      let δ : ℝ := ε_c / (2 * M)
      have hδ_pos : 0 < δ := div_pos hεc_pos (by linarith)
      let p' : ℝ × ℝ := (c_Q.1 - δ * a, c_Q.2 - δ * b)
      have hp'_ball : p' ∈ Metric.ball c_Q ε_c := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1 : |p'.1 - c_Q.1| ≤ ε_c / 2 := by
          dsimp only [p', δ]
          have hle : |a| ≤ M := le_max_left _ _
          rw [show c_Q.1 - ε_c / (2 * M) * a - c_Q.1 = -(ε_c / (2 * M) * a) by ring,
            abs_neg, abs_mul, abs_of_pos hδ_pos]
          calc ε_c / (2 * M) * |a| ≤ ε_c / (2 * M) * M :=
                mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)
            _ = ε_c / 2 := by field_simp [ne_of_gt hM_pos]
        have h2 : |p'.2 - c_Q.2| ≤ ε_c / 2 := by
          dsimp only [p', δ]
          have hle : |b| ≤ M := le_max_right _ _
          rw [show c_Q.2 - ε_c / (2 * M) * b - c_Q.2 = -(ε_c / (2 * M) * b) by ring,
            abs_neg, abs_mul, abs_of_pos hδ_pos]
          calc ε_c / (2 * M) * |b| ≤ ε_c / (2 * M) * M :=
                mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)
            _ = ε_c / 2 := by field_simp [ne_of_gt hM_pos]
        exact lt_of_le_of_lt (max_le h1 h2) (by linarith)
      have hp'_nonneg := hNonneg p' (hBall_cQ hp'_ball)
      have hab_sq : 0 < a ^ 2 + b ^ 2 := by
        rcases hab with ha | hb
        · positivity
        · positivity
      dsimp only [p'] at hp'_nonneg
      nlinarith
    have hNe_cQ : ∀ q ∈ V, q ≠ c_Q ∧ q - c_Q ≠ (0, 0) := by
      intro q hq
      have hne : q ≠ c_Q := by
        intro hqc
        rw [hqc] at hq
        let u : ℝ × ℝ := (c_Q.1 - ε_c / 2, c_Q.2)
        let w : ℝ × ℝ := (c_Q.1 + ε_c / 2, c_Q.2)
        have hu_Ω : u ∈ Ω := by
          apply hBall_cQ
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only [u]
          rw [show c_Q.1 - ε_c / 2 - c_Q.1 = -(ε_c / 2) by ring, sub_self, abs_neg, abs_zero,
            abs_of_pos (by linarith)]
          exact lt_of_le_of_lt (max_le le_rfl (by linarith)) (by linarith)
        have hw_Ω : w ∈ Ω := by
          apply hBall_cQ
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only [w]
          rw [show c_Q.1 + ε_c / 2 - c_Q.1 = ε_c / 2 by ring, sub_self, abs_zero,
            abs_of_pos (by linarith)]
          exact lt_of_le_of_lt (max_le le_rfl (by linarith)) (by linarith)
        have hseg : c_Q ∈ segment ℝ u w := by
          rw [segment_eq_image]
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          ext <;> dsimp [u, w] <;> ring
        rcases hExt c_Q hq u hu_Ω w hw_Ω hseg with hcu | hcw
        · have h1 := congr_arg Prod.fst hcu; dsimp [u] at h1; linarith
        · have h1 := congr_arg Prod.fst hcw; dsimp [w] at h1; linarith
      exact ⟨hne, sub_ne_zero.mpr hne⟩
    have hTauInj : ∀ x ∈ V, ∀ y ∈ V, tau (x - c_Q) = tau (y - c_Q) → x = y := by
      intro x hx y hy hEq
      obtain ⟨lam, hlam_pos, hray⟩ :=
        (hTauEq (x - c_Q) (y - c_Q) (hNe_cQ x hx).2 (hNe_cQ y hy).2).mp hEq
      rcases lt_trichotomy lam 1 with hlt1 | rfl | hgt1
      · exfalso
        have hx_seg : x ∈ segment ℝ c_Q y := by
          rw [segment_eq_image]
          refine ⟨lam, ⟨le_of_lt hlam_pos, le_of_lt hlt1⟩, ?_⟩
          ext <;> {
            have h1 := congr_arg Prod.fst hray
            have h2 := congr_arg Prod.snd hray
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
            linarith
          }
        rcases hExt x hx c_Q hcQ_Ω y (hV_sub_Ω y hy) hx_seg with hxc | hxy
        · exact (hNe_cQ x hx).1 hxc
        · subst hxy
          have hsub0 : (1 - lam) • (x - c_Q) = (0, 0) := by
            ext <;> {
              have h1 := congr_arg Prod.fst hray
              have h2 := congr_arg Prod.snd hray
              simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] at h1 h2 ⊢
              nlinarith
            }
          rcases smul_eq_zero.mp hsub0 with h1l | h0
          · linarith
          · exact (hNe_cQ x hx).2 h0
      · ext <;> {
          have h1 := congr_arg Prod.fst hray
          have h2 := congr_arg Prod.snd hray
          simp only [one_smul, Prod.fst_sub, Prod.snd_sub] at h1 h2
          linarith
        }
      · exfalso
        let μ : ℝ := lam⁻¹
        have hμ_pos : 0 < μ := inv_pos.mpr hlam_pos
        have hμ_lt1 : μ < 1 := inv_lt_one_of_one_lt₀ hgt1
        have hy_ray : y - c_Q = μ • (x - c_Q) := by
          dsimp only [μ]
          rw [hray, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam_pos), one_smul]
        have hy_seg : y ∈ segment ℝ c_Q x := by
          rw [segment_eq_image]
          refine ⟨μ, ⟨le_of_lt hμ_pos, le_of_lt hμ_lt1⟩, ?_⟩
          ext <;> {
            have h1 := congr_arg Prod.fst hy_ray
            have h2 := congr_arg Prod.snd hy_ray
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
            linarith
          }
        rcases hExt y hy c_Q hcQ_Ω x (hV_sub_Ω x hx) hy_seg with hyc | hyx
        · exact (hNe_cQ y hy).1 hyc
        · subst hyx
          have hsub0 : (1 - lam) • (y - c_Q) = (0, 0) := by
            ext <;> {
              have h1 := congr_arg Prod.fst hray
              have h2 := congr_arg Prod.snd hray
              simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] at h1 h2 ⊢
              nlinarith
            }
          rcases smul_eq_zero.mp hsub0 with h1l | h0
          · linarith
          · exact (hNe_cQ y hy).2 h0
    let r : {x // x ∈ V} → {x // x ∈ V} → Prop := fun a b => tau (a.1 - c_Q) ≤ tau (b.1 - c_Q)
    have : IsTrans {x // x ∈ V} r := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
    have : Std.Total r := ⟨fun a b => le_total (tau (a.1 - c_Q)) (tau (b.1 - c_Q))⟩
    have : Std.Antisymm r :=
      ⟨fun a b h1 h2 => Subtype.ext (hTauInj a.1 a.2 b.1 b.2 (le_antisymm h1 h2))⟩
    let L_sub := V.attach.sort r
    let Q : List (ℝ × ℝ) := L_sub.map Subtype.val
    have hQ_len_eq : Q.length = V.card := by
      simp [Q, L_sub]
    have hQ_len3 : 3 ≤ Q.length := by rw [hQ_len_eq]; exact hV_card_ge3
    have hQ_nodup : Q.Nodup := (V.attach.sort_nodup r).map Subtype.val_injective
    have hMemQ : ∀ x : ℝ × ℝ, x ∈ Q ↔ x ∈ V := by
      intro x
      simp only [Q, L_sub, List.mem_map, Finset.mem_sort, Finset.mem_attach, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx; exact ⟨x, hx, rfl⟩
    have hSort : ∀ i j : Fin Q.length, i.val < j.val →
        tau (Q[i.val]'i.isLt - c_Q) < tau (Q[j.val]'j.isLt - c_Q) := by
      intro i j hij
      have hiL : i.val < L_sub.length := by simpa [Q] using i.isLt
      have hjL : j.val < L_sub.length := by simpa [Q] using j.isLt
      have hpw := V.attach.pairwise_sort r
      have hle : r (L_sub[i.val]'hiL) (L_sub[j.val]'hjL) :=
        List.pairwise_iff_getElem.mp hpw i.val j.val hiL hjL hij
      have hnd : L_sub.Nodup := V.attach.sort_nodup r
      have hneL : L_sub[i.val]'hiL ≠ L_sub[j.val]'hjL := by
        intro heq
        have hidx : (⟨i.val, hiL⟩ : Fin L_sub.length) = ⟨j.val, hjL⟩ :=
          List.nodup_iff_injective_get.mp hnd heq
        have hval : i.val = j.val := Fin.mk.inj hidx
        omega
      have hval_ne : tau (Q[i.val]'i.isLt - c_Q) ≠ tau (Q[j.val]'j.isLt - c_Q) := by
        intro hfeq
        apply hneL
        apply Subtype.ext
        have h1 : Q[i.val]'i.isLt = (L_sub[i.val]'hiL).1 := by simp [Q]
        have h2 : Q[j.val]'j.isLt = (L_sub[j.val]'hjL).1 := by simp [Q]
        rw [h1, h2] at hfeq
        exact hTauInj _ (L_sub[i.val]'hiL).2 _ (L_sub[j.val]'hjL).2 hfeq
      have hle' : tau (Q[i.val]'i.isLt - c_Q) ≤ tau (Q[j.val]'j.isLt - c_Q) := by
        simpa [Q, r] using hle
      exact lt_of_le_of_ne hle' hval_ne
    have hSumDet0 : ∀ u : ℝ × ℝ, ∑ q ∈ V, det2D u (q - c_Q) = 0 := by
      intro u
      obtain ⟨hfst, hsnd⟩ := hProdSum V (fun q => q)
      have hsum1 : ∑ q ∈ V, q.1 = (V.card : ℝ) * c_Q.1 := by
        dsimp only [c_Q]
        simp only [Prod.smul_fst, smul_eq_mul]
        rw [hfst]
        field_simp [hV_card_ne]
      have hsum2 : ∑ q ∈ V, q.2 = (V.card : ℝ) * c_Q.2 := by
        dsimp only [c_Q]
        simp only [Prod.smul_snd, smul_eq_mul]
        rw [hsnd]
        field_simp [hV_card_ne]
      have hRewrite : ∀ q ∈ V, det2D u (q - c_Q) =
          u.1 * q.2 - u.2 * q.1 + (u.2 * c_Q.1 - u.1 * c_Q.2) := by
        intro q _; dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [Finset.sum_congr rfl hRewrite, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum1, hsum2]
      ring
    have hNotAllDet0 : ∀ u : ℝ × ℝ, u ≠ (0, 0) → ¬ (∀ q ∈ V, det2D u (q - c_Q) = 0) := by
      intro u hu hAll
      have hd0 := hAll q₀ hq₀
      have hd1 := hAll q₁ hq₁
      have hd2 := hAll q₂ hq₂
      have h10 : det2D u (q₁ - q₀) = 0 := by
        have hEq : det2D u (q₁ - q₀) = det2D u (q₁ - c_Q) - det2D u (q₀ - c_Q) := by
          dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [hEq, hd1, hd0, sub_zero]
      have h20 : det2D u (q₂ - q₀) = 0 := by
        have hEq : det2D u (q₂ - q₀) = det2D u (q₂ - c_Q) - det2D u (q₀ - c_Q) := by
          dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [hEq, hd2, hd0, sub_zero]
      have hu1 : u.1 * D₀ = 0 := by
        calc u.1 * D₀
            = (q₁ - q₀).1 * det2D u (q₂ - q₀) - (q₂ - q₀).1 * det2D u (q₁ - q₀) := by
                dsimp only [D₀, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          _ = 0 := by rw [h10, h20]; ring
      have hu2 : u.2 * D₀ = 0 := by
        calc u.2 * D₀
            = (q₁ - q₀).2 * det2D u (q₂ - q₀) - (q₂ - q₀).2 * det2D u (q₁ - q₀) := by
                dsimp only [D₀, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          _ = 0 := by rw [h10, h20]; ring
      have hu1' : u.1 = 0 := (mul_eq_zero.mp hu1).resolve_right hD₀
      have hu2' : u.2 = 0 := (mul_eq_zero.mp hu2).resolve_right hD₀
      exact hu (Prod.ext hu1' hu2')
    let m : ℕ := Q.length
    let nxt : Fin m → Fin m := fun i =>
      ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let qAt : Fin m → ℝ × ℝ := fun i => Q[i.val]'i.isLt
    let dAt : Fin m → ℝ × ℝ := fun i => qAt i - c_Q
    let tAt : Fin m → ℝ := fun i => tau (dAt i)
    have hqAt_V : ∀ i : Fin m, qAt i ∈ V :=
      fun i => (hMemQ (qAt i)).mp (List.getElem_mem _)
    have hdAt_ne : ∀ i : Fin m, dAt i ≠ (0, 0) :=
      fun i => (hNe_cQ (qAt i) (hqAt_V i)).2
    have htAt_bounds : ∀ i : Fin m, 0 ≤ tAt i ∧ tAt i < 4 :=
      fun i => hTauRange (dAt i) (hdAt_ne i)
    have htAt_mono : ∀ i j : Fin m, (tAt i ≤ tAt j ↔ i.val ≤ j.val) ∧
        (tAt i < tAt j ↔ i.val < j.val) := by
      intro i j
      refine ⟨?_, ?_⟩
      · constructor
        · intro hle
          by_contra hnot
          have hlt : j.val < i.val := Nat.lt_of_not_ge hnot
          linarith [hSort j i hlt]
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hij : i = j := Fin.ext heq; rw [hij]
          · exact le_of_lt (hSort i j hlt)
      · constructor
        · intro hlt
          by_contra hnot
          have hle : j.val ≤ i.val := Nat.le_of_not_lt hnot
          rcases eq_or_lt_of_le hle with heq | hlt'
          · have hij : i = j := Fin.ext heq.symm; rw [hij] at hlt; linarith
          · linarith [hSort j i hlt']
        · exact hSort i j
    have hDetPos : ∀ i : Fin m, 0 < det2D (dAt i) (dAt (nxt i)) := by
      intro i
      by_cases hi1 : i.val + 1 < m
      · have hnxt_eq : nxt i = ⟨i.val + 1, hi1⟩ := by
          ext; dsimp [nxt]; exact Nat.mod_eq_of_lt hi1
        rw [hnxt_eq]
        let i1 : Fin m := ⟨i.val + 1, hi1⟩
        have ht_lt : tAt i < tAt i1 := hSort i i1 (Nat.lt_succ_self i.val)
        by_contra hnot_pos
        have htau_law := hTauDet (dAt i) (dAt i1) (hdAt_ne i) (hdAt_ne i1) (le_of_lt ht_lt)
        have hδ_ge2 : 2 ≤ tAt i1 - tAt i := by
          by_contra hlt2
          exact hnot_pos (htau_law.1.mpr ⟨by linarith, not_le.mp hlt2⟩)
        have hti_lt2 : tAt i < 2 := by linarith [(htAt_bounds i1).2]
        have hAllNonpos : ∀ k : Fin m, 0 ≤ -det2D (dAt i) (dAt k) := by
          intro k
          rcases lt_trichotomy k.val i.val with hki | heq | hik
          · have htk_lt : tAt k < tAt i := hSort k i hki
            have hlaw_ki := hTauDet (dAt k) (dAt i) (hdAt_ne k) (hdAt_ne i) (le_of_lt htk_lt)
            have hpos_ki : 0 < det2D (dAt k) (dAt i) :=
              hlaw_ki.1.mpr ⟨by linarith, by linarith [(htAt_bounds k).1]⟩
            have hskew : det2D (dAt k) (dAt i) = -det2D (dAt i) (dAt k) := by
              dsimp only [det2D]; ring
            linarith
          · have hki_eq : k = i := Fin.ext heq
            rw [hki_eq]
            have hz : det2D (dAt i) (dAt i) = 0 := by dsimp [det2D]; ring
            linarith
          · have hi1_le_k : i1.val ≤ k.val := hik
            have ht_i1_k : tAt i1 ≤ tAt k := (htAt_mono i1 k).1.mpr hi1_le_k
            have hlaw_ik := hTauDet (dAt i) (dAt k) (hdAt_ne i) (hdAt_ne k) (by linarith)
            have hn_pos : ¬ (0 < det2D (dAt i) (dAt k)) := by
              intro hp
              have hlt2 := (hlaw_ik.1.mp hp).2
              linarith
            linarith [not_lt.mp hn_pos]
        have hNonnegV : ∀ q ∈ V, 0 ≤ -det2D (dAt i) (q - c_Q) := by
          intro q hq
          have hqQ : q ∈ Q := (hMemQ q).mpr hq
          obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hqQ
          simp only [List.get_eq_getElem]
          exact hAllNonpos k
        have hSumNeg0 : ∑ q ∈ V, (-det2D (dAt i) (q - c_Q)) = 0 := by
          rw [Finset.sum_neg_distrib, hSumDet0 (dAt i), neg_zero]
        have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg hNonnegV).mp hSumNeg0
        exact hNotAllDet0 (dAt i) (hdAt_ne i) (fun q hq => neg_eq_zero.mp (hAll0 q hq))
      · have hi_eq : i.val + 1 = m := by have := i.isLt; omega
        let z0_idx : Fin m := ⟨0, by omega⟩
        have hnxt_eq : nxt i = z0_idx := by
          ext; dsimp [nxt, z0_idx]; rw [hi_eq, Nat.mod_self]
        rw [hnxt_eq]
        have h0_lt_i : z0_idx.val < i.val := by dsimp [z0_idx]; omega
        have ht_lt : tAt z0_idx < tAt i := hSort z0_idx i h0_lt_i
        by_contra hnot_pos
        have hdet_ge0 : 0 ≤ det2D (dAt z0_idx) (dAt i) := by
          have hskew : det2D (dAt z0_idx) (dAt i) = -det2D (dAt i) (dAt z0_idx) := by
            dsimp only [det2D]; ring
          linarith [not_lt.mp hnot_pos]
        have hlaw_0i := hTauDet (dAt z0_idx) (dAt i) (hdAt_ne z0_idx) (hdAt_ne i) (le_of_lt ht_lt)
        have hδ_le2 : tAt i - tAt z0_idx ≤ 2 := by
          by_contra hgt2
          have hneg := hlaw_0i.2.2.mpr (not_le.mp hgt2)
          linarith
        have hAllNonneg : ∀ k : Fin m, 0 ≤ det2D (dAt z0_idx) (dAt k) := by
          intro k
          rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hk_pos
          · have hk_eq : k = z0_idx := Fin.ext hk0.symm
            rw [hk_eq]
            have hz : det2D (dAt z0_idx) (dAt z0_idx) = 0 := by dsimp [det2D]; ring
            linarith
          · have hk_le_i : k.val ≤ i.val := by have := k.isLt; omega
            have htk_le_i : tAt k ≤ tAt i := (htAt_mono k i).1.mpr hk_le_i
            have ht0_lt_k : tAt z0_idx < tAt k := hSort z0_idx k hk_pos
            have hlaw_0k := hTauDet (dAt z0_idx) (dAt k) (hdAt_ne z0_idx) (hdAt_ne k)
              (le_of_lt ht0_lt_k)
            have hn_neg : ¬ (det2D (dAt z0_idx) (dAt k) < 0) := by
              intro hn
              have hgt2 := hlaw_0k.2.2.mp hn
              linarith
            exact not_lt.mp hn_neg
        have hNonnegV : ∀ q ∈ V, 0 ≤ det2D (dAt z0_idx) (q - c_Q) := by
          intro q hq
          obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ((hMemQ q).mpr hq)
          simp only [List.get_eq_getElem]
          exact hAllNonneg k
        have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg hNonnegV).mp (hSumDet0 (dAt z0_idx))
        exact hNotAllDet0 (dAt z0_idx) (hdAt_ne z0_idx) hAll0
    have hDetAndNotCol : ∀ i : Fin m,
        0 < det2D (dAt i) (dAt (nxt i)) ∧
        ¬ Collinear ℝ ({c_Q, qAt i, qAt (nxt i)} : Set (ℝ × ℝ)) := by
      intro i
      have hpos := hDetPos i
      refine ⟨hpos, fun hCol => ?_⟩
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol
      rcases hCol with ⟨p_base, v_dir, hpv⟩
      rcases hpv c_Q (Or.inl rfl) with ⟨r₀, hr₀⟩
      rcases hpv (qAt i) (Or.inr (Or.inl rfl)) with ⟨r₁, hr₁⟩
      rcases hpv (qAt (nxt i)) (Or.inr (Or.inr rfl)) with ⟨r₂, hr₂⟩
      have hzero : det2D (dAt i) (dAt (nxt i)) = 0 := by
        dsimp only [dAt]
        rw [hr₀, hr₁, hr₂]
        dsimp only [det2D]
        simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      linarith
    let alphaOf : Fin m → ℝ × ℝ → ℝ := fun i p =>
      det2D (p - c_Q) (dAt (nxt i)) / det2D (dAt i) (dAt (nxt i))
    let betaOf : Fin m → ℝ × ℝ → ℝ := fun i p =>
      det2D (dAt i) (p - c_Q) / det2D (dAt i) (dAt (nxt i))
    have hCramerRecon : ∀ (i : Fin m) (p : ℝ × ℝ),
        p = (1 - alphaOf i p - betaOf i p) • c_Q +
            alphaOf i p • qAt i + betaOf i p • qAt (nxt i) := by
      intro i p
      have hDi_ne : det2D (dAt i) (dAt (nxt i)) ≠ 0 := ne_of_gt (hDetPos i)
      dsimp only [alphaOf, betaOf]
      generalize hd_eq : det2D (dAt i) (dAt (nxt i)) = di at hDi_ne ⊢
      ext <;> {
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hDi_ne]
        rw [← hd_eq]
        dsimp only [dAt, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      }
    have hTriMemIff : ∀ (i : Fin m) (p : ℝ × ℝ),
        p ∈ triHull2D (c_Q, qAt i, qAt (nxt i)) ↔
          0 ≤ alphaOf i p ∧ 0 ≤ betaOf i p ∧ alphaOf i p + betaOf i p ≤ 1 := by
      intro i p
      have hDi_pos : 0 < det2D (dAt i) (dAt (nxt i)) := hDetPos i
      have hDi_ne : det2D (dAt i) (dAt (nxt i)) ≠ 0 := ne_of_gt hDi_pos
      constructor
      · intro hp_tri
        let T_set : Set (ℝ × ℝ) :=
          {x | 0 ≤ alphaOf i x ∧ 0 ≤ betaOf i x ∧ alphaOf i x + betaOf i x ≤ 1}
        have hConvT : Convex ℝ T_set := by
          intro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
          have ha_lin : alphaOf i (a • x + b • y) = a * alphaOf i x + b * alphaOf i y := by
            dsimp only [alphaOf]
            generalize hd_eq : det2D (dAt i) (dAt (nxt i)) = di at hDi_ne ⊢
            calc det2D (a • x + b • y - c_Q) (dAt (nxt i)) / di
                = det2D (a • x + b • y - (a + b) • c_Q) (dAt (nxt i)) / di := by
                    rw [hab, one_smul]
              _ = a * (det2D (x - c_Q) (dAt (nxt i)) / di) +
                  b * (det2D (y - c_Q) (dAt (nxt i)) / di) := by
                    dsimp only [det2D]
                    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                    field_simp [hDi_ne]; ring
          have hb_lin : betaOf i (a • x + b • y) = a * betaOf i x + b * betaOf i y := by
            dsimp only [betaOf]
            generalize hd_eq : det2D (dAt i) (dAt (nxt i)) = di at hDi_ne ⊢
            calc det2D (dAt i) (a • x + b • y - c_Q) / di
                = det2D (dAt i) (a • x + b • y - (a + b) • c_Q) / di := by
                    rw [hab, one_smul]
              _ = a * (det2D (dAt i) (x - c_Q) / di) +
                  b * (det2D (dAt i) (y - c_Q) / di) := by
                    dsimp only [det2D]
                    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                    field_simp [hDi_ne]; ring
          show 0 ≤ alphaOf i (a • x + b • y) ∧ 0 ≤ betaOf i (a • x + b • y) ∧
            alphaOf i (a • x + b • y) + betaOf i (a • x + b • y) ≤ 1
          rw [ha_lin, hb_lin]
          refine ⟨add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1),
            add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2), ?_⟩
          calc a * alphaOf i x + b * alphaOf i y + (a * betaOf i x + b * betaOf i y)
              = a * (alphaOf i x + betaOf i x) + b * (alphaOf i y + betaOf i y) := by ring
            _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx3 ha)
                  (mul_le_mul_of_nonneg_left hy3 hb)
            _ = 1 := by linarith
        have hSub : ({c_Q, qAt i, qAt (nxt i)} : Set (ℝ × ℝ)) ⊆ T_set := by
          rintro x (rfl | rfl | hx')
          · show 0 ≤ alphaOf i c_Q ∧ 0 ≤ betaOf i c_Q ∧ alphaOf i c_Q + betaOf i c_Q ≤ 1
            have ha0 : alphaOf i c_Q = 0 := by dsimp [alphaOf, det2D]; simp
            have hb0 : betaOf i c_Q = 0 := by dsimp [betaOf, det2D]; simp
            rw [ha0, hb0]; norm_num
          · show 0 ≤ alphaOf i (qAt i) ∧ 0 ≤ betaOf i (qAt i) ∧
              alphaOf i (qAt i) + betaOf i (qAt i) ≤ 1
            have ha1 : alphaOf i (qAt i) = 1 := div_self hDi_ne
            have hb0 : betaOf i (qAt i) = 0 := by
              dsimp only [betaOf]
              have hz : det2D (dAt i) (qAt i - c_Q) = 0 := by dsimp [dAt, det2D]; ring
              rw [hz, zero_div]
            rw [ha1, hb0]; norm_num
          · have hx_eq : x = qAt (nxt i) := hx'
            subst hx_eq
            show 0 ≤ alphaOf i (qAt (nxt i)) ∧ 0 ≤ betaOf i (qAt (nxt i)) ∧
              alphaOf i (qAt (nxt i)) + betaOf i (qAt (nxt i)) ≤ 1
            have ha0 : alphaOf i (qAt (nxt i)) = 0 := by
              dsimp only [alphaOf]
              have hz : det2D (qAt (nxt i) - c_Q) (dAt (nxt i)) = 0 := by dsimp [dAt, det2D]; ring
              rw [hz, zero_div]
            have hb1 : betaOf i (qAt (nxt i)) = 1 := div_self hDi_ne
            rw [ha0, hb1]; norm_num
        exact convexHull_min hSub hConvT hp_tri
      · rintro ⟨hα, hβ, hsum⟩
        dsimp only [triHull2D]
        have hConvTri : Convex ℝ (convexHull ℝ ({c_Q, qAt i, qAt (nxt i)} : Set (ℝ × ℝ))) :=
          convex_convexHull ℝ _
        have hc_in : c_Q ∈ convexHull ℝ ({c_Q, qAt i, qAt (nxt i)} : Set (ℝ × ℝ)) :=
          subset_convexHull ℝ _ (Or.inl rfl)
        have hqi_in : qAt i ∈ convexHull ℝ ({c_Q, qAt i, qAt (nxt i)} : Set (ℝ × ℝ)) :=
          subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
        have hqn_in : qAt (nxt i) ∈ convexHull ℝ ({c_Q, qAt i, qAt (nxt i)} : Set (ℝ × ℝ)) :=
          subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
        rcases eq_or_lt_of_le (add_nonneg hα hβ) with h0 | hpos
        · have hα0 : alphaOf i p = 0 := by linarith
          have hβ0 : betaOf i p = 0 := by linarith
          have hp_eq := hCramerRecon i p
          rw [hα0, hβ0] at hp_eq
          have hp_c : p = c_Q := by simpa using hp_eq
          rwa [hp_c]
        · let s := alphaOf i p + betaOf i p
          have hs_ne : s ≠ 0 := ne_of_gt hpos
          let z := (alphaOf i p / s) • qAt i + (betaOf i p / s) • qAt (nxt i)
          have hz_in : z ∈ convexHull ℝ ({c_Q, qAt i, qAt (nxt i)} : Set (ℝ × ℝ)) :=
            hConvTri hqi_in hqn_in (div_nonneg hα (le_of_lt hpos)) (div_nonneg hβ (le_of_lt hpos))
              (by dsimp [s]; field_simp [hs_ne])
          have hsz : s • z = alphaOf i p • qAt i + betaOf i p • qAt (nxt i) := by
            dsimp only [z]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
          have hp_eq : (1 - s) • c_Q + s • z = p := by
            rw [hsz]
            conv_rhs => rw [hCramerRecon i p]
            dsimp only [s]
            ext <;> {
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              ring
            }
          rw [← hp_eq]
          exact hConvTri hc_in hz_in (by dsimp [s]; linarith) (le_of_lt hpos) (by ring)
    let z0_idx : Fin m := ⟨0, by omega⟩
    let inArc : Fin m → ℝ → Prop := fun i t =>
      if h : i.val + 1 < m then tAt i ≤ t ∧ t ≤ tAt ⟨i.val + 1, h⟩
      else tAt i ≤ t ∨ t ≤ tAt z0_idx
    have hInArcIff : ∀ (i : Fin m) (d : ℝ × ℝ), d ≠ (0, 0) →
        (inArc i (tau d) ↔ 0 ≤ det2D (dAt i) d ∧ 0 ≤ det2D d (dAt (nxt i))) := by
      intro i d hd
      obtain ⟨ht0, ht4⟩ := hTauRange d hd
      by_cases hi1 : i.val + 1 < m
      · let i1 : Fin m := ⟨i.val + 1, hi1⟩
        have hnxt : nxt i = i1 := by ext; dsimp [nxt, i1]; exact Nat.mod_eq_of_lt hi1
        dsimp only [inArc]
        simp only [hi1, ↓reduceDIte]
        rw [hnxt]
        have ht_lt : tAt i < tAt i1 := hSort i i1 (Nat.lt_succ_self i.val)
        have hgap_lt2 : tAt i1 - tAt i < 2 :=
          ((hTauDet (dAt i) (dAt i1) (hdAt_ne i) (hdAt_ne i1) (le_of_lt ht_lt)).1.mp
            (by rw [← hnxt]; exact hDetPos i)).2
        constructor
        · rintro ⟨hlo, hhi⟩
          refine ⟨?_, ?_⟩
          · have hlaw := hTauDet (dAt i) d (hdAt_ne i) hd hlo
            by_contra hn
            have hgt2 := hlaw.2.2.mp (not_le.mp hn)
            linarith
          · have hlaw := hTauDet d (dAt i1) hd (hdAt_ne i1) hhi
            by_contra hn
            have hgt2 := hlaw.2.2.mp (not_le.mp hn)
            linarith
        · rintro ⟨hd1, hd2⟩
          refine ⟨?_, ?_⟩
          · by_contra hlt
            have hlt' : tau d < tAt i := not_le.mp hlt
            have hlaw_di := hTauDet d (dAt i) hd (hdAt_ne i) (le_of_lt hlt')
            have hskew : det2D d (dAt i) = -det2D (dAt i) d := by dsimp [det2D]; ring
            have hge2 : 2 ≤ tAt i - tau d := by
              by_contra hlt2
              have hp := hlaw_di.1.mpr ⟨by linarith, not_le.mp hlt2⟩
              linarith
            have hlaw_di1 := hTauDet d (dAt i1) hd (hdAt_ne i1) (by linarith)
            have hle2 : tAt i1 - tau d ≤ 2 := by
              by_contra hgt2
              exact absurd hd2 (not_le.mpr (hlaw_di1.2.2.mpr (not_le.mp hgt2)))
            linarith
          · by_contra hgt
            have hgt' : tAt i1 < tau d := not_le.mp hgt
            have hlaw_i1d := hTauDet (dAt i1) d (hdAt_ne i1) hd (le_of_lt hgt')
            have hskew : det2D (dAt i1) d = -det2D d (dAt i1) := by dsimp [det2D]; ring
            have hge2 : 2 ≤ tau d - tAt i1 := by
              by_contra hlt2
              have hp := hlaw_i1d.1.mpr ⟨by linarith, not_le.mp hlt2⟩
              linarith
            have hlaw_id := hTauDet (dAt i) d (hdAt_ne i) hd (by linarith)
            have hle2 : tau d - tAt i ≤ 2 := by
              by_contra hgt2
              exact absurd hd1 (not_le.mpr (hlaw_id.2.2.mpr (not_le.mp hgt2)))
            linarith
      · have hi_eq : i.val + 1 = m := by have := i.isLt; omega
        have hnxt : nxt i = z0_idx := by ext; dsimp [nxt, z0_idx]; rw [hi_eq, Nat.mod_self]
        dsimp only [inArc]
        simp only [hi1, ↓reduceDIte]
        rw [hnxt]
        have h0_lt_i : z0_idx.val < i.val := by dsimp [z0_idx]; omega
        have ht_lt : tAt z0_idx < tAt i := hSort z0_idx i h0_lt_i
        have hdet_i0 : 0 < det2D (dAt i) (dAt z0_idx) := by rw [← hnxt]; exact hDetPos i
        have hdet_0i : det2D (dAt z0_idx) (dAt i) < 0 := by
          have hskew : det2D (dAt z0_idx) (dAt i) = -det2D (dAt i) (dAt z0_idx) := by
            dsimp [det2D]; ring
          linarith
        have hgap_gt2 : 2 < tAt i - tAt z0_idx :=
          (hTauDet (dAt z0_idx) (dAt i) (hdAt_ne z0_idx) (hdAt_ne i) (le_of_lt ht_lt)).2.2.mp
            hdet_0i
        constructor
        · rintro (hge_i | hle_0)
          · refine ⟨?_, ?_⟩
            · have hlaw := hTauDet (dAt i) d (hdAt_ne i) hd hge_i
              by_contra hn
              have hgt2 := hlaw.2.2.mp (not_le.mp hn)
              linarith [(htAt_bounds z0_idx).1]
            · have hlaw := hTauDet (dAt z0_idx) d (hdAt_ne z0_idx) hd (by linarith)
              have hneg : det2D (dAt z0_idx) d < 0 := hlaw.2.2.mpr (by linarith)
              have hskew : det2D d (dAt z0_idx) = -det2D (dAt z0_idx) d := by dsimp [det2D]; ring
              linarith
          · refine ⟨?_, ?_⟩
            · have hlaw := hTauDet d (dAt i) hd (hdAt_ne i) (by linarith)
              have hneg : det2D d (dAt i) < 0 := hlaw.2.2.mpr (by linarith)
              have hskew : det2D (dAt i) d = -det2D d (dAt i) := by dsimp [det2D]; ring
              linarith
            · have hlaw := hTauDet d (dAt z0_idx) hd (hdAt_ne z0_idx) hle_0
              by_contra hn
              have hgt2 := hlaw.2.2.mp (not_le.mp hn)
              linarith [(htAt_bounds i).2]
        · rintro ⟨hd1, hd2⟩
          by_contra hnot
          have hlt_i : tau d < tAt i := not_le.mp fun h => hnot (Or.inl h)
          have hgt_0 : tAt z0_idx < tau d := not_le.mp fun h => hnot (Or.inr h)
          have hlaw_di := hTauDet d (dAt i) hd (hdAt_ne i) (le_of_lt hlt_i)
          have hskew1 : det2D d (dAt i) = -det2D (dAt i) d := by dsimp [det2D]; ring
          have hge2_1 : 2 ≤ tAt i - tau d := by
            by_contra hlt2
            have hp := hlaw_di.1.mpr ⟨by linarith, not_le.mp hlt2⟩
            linarith
          have hlaw_0d := hTauDet (dAt z0_idx) d (hdAt_ne z0_idx) hd (le_of_lt hgt_0)
          have hskew2 : det2D (dAt z0_idx) d = -det2D d (dAt z0_idx) := by dsimp [det2D]; ring
          have hge2_2 : 2 ≤ tau d - tAt z0_idx := by
            by_contra hlt2
            have hp := hlaw_0d.1.mpr ⟨by linarith, not_le.mp hlt2⟩
            linarith
          linarith [(htAt_bounds z0_idx).1, (htAt_bounds i).2]
    have hRimLe1 : ∀ (i : Fin m), ∀ p ∈ Ω, alphaOf i p + betaOf i p ≤ 1 := by
      intro i
      have hDi_pos : 0 < det2D (dAt i) (dAt (nxt i)) := hDetPos i
      have hDi_ne : det2D (dAt i) (dAt (nxt i)) ≠ 0 := ne_of_gt hDi_pos
      let H_rim : Set (ℝ × ℝ) := {p | alphaOf i p + betaOf i p ≤ 1}
      have hConvRim : Convex ℝ H_rim := by
        intro x hx y hy a b ha hb hab
        have hlin : alphaOf i (a • x + b • y) + betaOf i (a • x + b • y) =
            a * (alphaOf i x + betaOf i x) + b * (alphaOf i y + betaOf i y) := by
          dsimp only [alphaOf, betaOf]
          generalize hd_eq : det2D (dAt i) (dAt (nxt i)) = di at hDi_ne ⊢
          calc det2D (a • x + b • y - c_Q) (dAt (nxt i)) / di +
               det2D (dAt i) (a • x + b • y - c_Q) / di
              = det2D (a • x + b • y - (a + b) • c_Q) (dAt (nxt i)) / di +
                det2D (dAt i) (a • x + b • y - (a + b) • c_Q) / di := by
                  rw [hab, one_smul]
            _ = a * (det2D (x - c_Q) (dAt (nxt i)) / di + det2D (dAt i) (x - c_Q) / di) +
                b * (det2D (y - c_Q) (dAt (nxt i)) / di + det2D (dAt i) (y - c_Q) / di) := by
                  dsimp only [det2D]
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  field_simp [hDi_ne]; ring
        show alphaOf i (a • x + b • y) + betaOf i (a • x + b • y) ≤ 1
        rw [hlin]
        calc a * (alphaOf i x + betaOf i x) + b * (alphaOf i y + betaOf i y)
            ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
                (mul_le_mul_of_nonneg_left hy hb)
          _ = 1 := by linarith
      have hV_sub_Rim : (V : Set (ℝ × ℝ)) ⊆ H_rim := by
        intro q hq
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ((hMemQ q).mpr hq)
        simp only [List.get_eq_getElem]
        show alphaOf i (qAt k) + betaOf i (qAt k) ≤ 1
        by_cases hki : k = i
        · subst hki
          have ha1 : alphaOf k (qAt k) = 1 := div_self hDi_ne
          have hb0 : betaOf k (qAt k) = 0 := by
            dsimp only [betaOf]
            have hz : det2D (dAt k) (qAt k - c_Q) = 0 := by dsimp [dAt, det2D]; ring
            rw [hz, zero_div]
          linarith
        · by_cases hkn : k = nxt i
          · subst hkn
            have ha0 : alphaOf i (qAt (nxt i)) = 0 := by
              dsimp only [alphaOf]
              have hz : det2D (qAt (nxt i) - c_Q) (dAt (nxt i)) = 0 := by dsimp [dAt, det2D]; ring
              rw [hz, zero_div]
            have hb1 : betaOf i (qAt (nxt i)) = 1 := div_self hDi_ne
            linarith
          · have hNotArc : ¬ inArc i (tAt k) := by
              intro hArc
              by_cases hi1 : i.val + 1 < m
              · dsimp only [inArc] at hArc
                simp only [hi1, ↓reduceDIte] at hArc
                have h1 : i.val ≤ k.val := (htAt_mono i k).1.mp hArc.1
                have h2 : k.val ≤ i.val + 1 := (htAt_mono k ⟨i.val + 1, hi1⟩).1.mp hArc.2
                have hcases : k.val = i.val ∨ k.val = i.val + 1 := by omega
                rcases hcases with heq1 | heq2
                · exact hki (Fin.ext heq1)
                · apply hkn; ext; dsimp [nxt]; rw [Nat.mod_eq_of_lt hi1]; exact heq2
              · have hi_eq : i.val + 1 = m := by have := i.isLt; omega
                dsimp only [inArc] at hArc
                simp only [hi1, ↓reduceDIte] at hArc
                rcases hArc with hge | hle
                · have h1 : i.val ≤ k.val := (htAt_mono i k).1.mp hge
                  have heq : k.val = i.val := by have := k.isLt; omega
                  exact hki (Fin.ext heq)
                · have h1 : k.val ≤ 0 := (htAt_mono k z0_idx).1.mp hle
                  apply hkn; ext; dsimp [nxt]; rw [hi_eq, Nat.mod_self]; omega
            have hNotBoth : ¬ (0 ≤ det2D (dAt i) (dAt k) ∧ 0 ≤ det2D (dAt k) (dAt (nxt i))) :=
              fun hB => hNotArc ((hInArcIff i (dAt k) (hdAt_ne k)).mpr hB)
            let α := alphaOf i (qAt k)
            let β := betaOf i (qAt k)
            have hNegOne : α < 0 ∨ β < 0 := by
              by_contra hboth
              have hb1 : 0 ≤ α := not_lt.mp fun h => hboth (Or.inl h)
              have hb2 : 0 ≤ β := not_lt.mp fun h => hboth (Or.inr h)
              have hd2 : 0 ≤ det2D (dAt k) (dAt (nxt i)) := by
                have h := mul_nonneg hb1 (le_of_lt hDi_pos)
                dsimp only [α, alphaOf, dAt] at h ⊢
                rwa [div_mul_cancel₀ _ hDi_ne] at h
              have hd1 : 0 ≤ det2D (dAt i) (dAt k) := by
                have h := mul_nonneg hb2 (le_of_lt hDi_pos)
                dsimp only [β, betaOf, dAt] at h ⊢
                rwa [div_mul_cancel₀ _ hDi_ne] at h
              exact hNotBoth ⟨hd1, hd2⟩
            by_contra hgt1
            have hsum_gt1 : 1 < α + β := not_le.mp hgt1
            have hrec := hCramerRecon i (qAt k)
            change qAt k = (1 - α - β) • c_Q + α • qAt i + β • qAt (nxt i) at hrec
            rcases hNegOne with hα_neg | hβ_neg
            · have h1mα : 0 < 1 - α := by linarith
              have h1mα_ne : 1 - α ≠ 0 := ne_of_gt h1mα
              have hβ_gt : 1 - α < β := by linarith
              have hβ_pos : 0 < β := by linarith
              have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
              let z : ℝ × ℝ := (-α / (1 - α)) • qAt i + (1 / (1 - α)) • qAt k
              have hz_Ω : z ∈ Ω := hConvΩ (hV_sub_Ω _ (hqAt_V i)) (hV_sub_Ω _ (hqAt_V k))
                (div_nonneg (by linarith) (le_of_lt h1mα))
                (div_nonneg zero_le_one (le_of_lt h1mα))
                (by generalize hden : 1 - α = d_a at h1mα_ne ⊢; field_simp [h1mα_ne]; linarith)
              let θ : ℝ := (1 - α) / β
              have hθ_pos : 0 < θ := div_pos h1mα hβ_pos
              have hθ_lt1 : θ < 1 := (div_lt_one hβ_pos).mpr hβ_gt
              have hθz : θ • z = (-α / β) • qAt i + (1 / β) • qAt k := by
                dsimp only [z, θ]
                rw [smul_add, smul_smul, smul_smul]
                congr 2 <;> { generalize hden : 1 - α = d_a at h1mα_ne ⊢; field_simp [h1mα_ne, hβ_ne] }
              have hqn_eq : (1 - θ) • c_Q + θ • z = qAt (nxt i) := by
                rw [hθz, hrec]
                dsimp only [θ]
                generalize hb_gen : β = b_val at hβ_ne ⊢
                ext <;> {
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  field_simp [hβ_ne]
                  ring
                }
              have hqn_seg : qAt (nxt i) ∈ segment ℝ c_Q z := by
                rw [segment_eq_image]
                exact ⟨θ, ⟨le_of_lt hθ_pos, le_of_lt hθ_lt1⟩, hqn_eq⟩
              rcases hExt (qAt (nxt i)) (hqAt_V (nxt i)) c_Q hcQ_Ω z hz_Ω hqn_seg with hqc | hqz
              · exact (hNe_cQ _ (hqAt_V (nxt i))).1 hqc
              · rw [← hqz] at hqn_eq
                have h0 : (1 - θ) • (qAt (nxt i) - c_Q) = (0, 0) := by
                  ext <;> {
                    have h1 := congr_arg Prod.fst hqn_eq
                    have h2 := congr_arg Prod.snd hqn_eq
                    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
                    nlinarith
                  }
                rcases smul_eq_zero.mp h0 with h1θ | hd0
                · linarith
                · exact (hdAt_ne (nxt i)) hd0
            · have h1mβ : 0 < 1 - β := by linarith
              have h1mβ_ne : 1 - β ≠ 0 := ne_of_gt h1mβ
              have hα_gt : 1 - β < α := by linarith
              have hα_pos : 0 < α := by linarith
              have hα_ne : α ≠ 0 := ne_of_gt hα_pos
              let z' : ℝ × ℝ := (-β / (1 - β)) • qAt (nxt i) + (1 / (1 - β)) • qAt k
              have hz'_Ω : z' ∈ Ω := hConvΩ (hV_sub_Ω _ (hqAt_V (nxt i))) (hV_sub_Ω _ (hqAt_V k))
                (div_nonneg (by linarith) (le_of_lt h1mβ))
                (div_nonneg zero_le_one (le_of_lt h1mβ))
                (by generalize hden : 1 - β = d_b at h1mβ_ne ⊢; field_simp [h1mβ_ne]; linarith)
              let θ' : ℝ := (1 - β) / α
              have hθ'_pos : 0 < θ' := div_pos h1mβ hα_pos
              have hθ'_lt1 : θ' < 1 := (div_lt_one hα_pos).mpr hα_gt
              have hθz' : θ' • z' = (-β / α) • qAt (nxt i) + (1 / α) • qAt k := by
                dsimp only [z', θ']
                rw [smul_add, smul_smul, smul_smul]
                congr 2 <;> { generalize hden : 1 - β = d_b at h1mβ_ne ⊢; field_simp [h1mβ_ne, hα_ne] }
              have hqi_eq : (1 - θ') • c_Q + θ' • z' = qAt i := by
                rw [hθz', hrec]
                dsimp only [θ']
                generalize ha_gen : α = a_val at hα_ne ⊢
                ext <;> {
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  field_simp [hα_ne]
                  ring
                }
              have hqi_seg : qAt i ∈ segment ℝ c_Q z' := by
                rw [segment_eq_image]
                exact ⟨θ', ⟨le_of_lt hθ'_pos, le_of_lt hθ'_lt1⟩, hqi_eq⟩
              rcases hExt (qAt i) (hqAt_V i) c_Q hcQ_Ω z' hz'_Ω hqi_seg with hqc | hqz
              · exact (hNe_cQ _ (hqAt_V i)).1 hqc
              · rw [← hqz] at hqi_eq
                have h0 : (1 - θ') • (qAt i - c_Q) = (0, 0) := by
                  ext <;> {
                    have h1 := congr_arg Prod.fst hqi_eq
                    have h2 := congr_arg Prod.snd hqi_eq
                    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
                    nlinarith
                  }
                rcases smul_eq_zero.mp h0 with h1θ | hd0
                · linarith
                · exact (hdAt_ne i) hd0
      intro p hp
      rw [hΩ_eq] at hp
      exact convexHull_min hV_sub_Rim hConvRim hp
    have hΩ_cov : Ω = ⋃ i : Fin m, triHull2D (c_Q, qAt i, qAt (nxt i)) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        rw [Set.mem_iUnion]
        by_cases hpc : p = c_Q
        · subst hpc
          exact ⟨z0_idx, subset_convexHull ℝ _ (Or.inl rfl)⟩
        · have hd_ne : p - c_Q ≠ (0, 0) := sub_ne_zero.mpr hpc
          let t := tau (p - c_Q)
          let last_idx : Fin m := ⟨m - 1, by omega⟩
          have hExArc : ∃ i : Fin m, inArc i t := by
            by_cases hwrap : tAt last_idx ≤ t ∨ t ≤ tAt z0_idx
            · refine ⟨last_idx, ?_⟩
              dsimp only [inArc]
              have hnot_lt : ¬ (last_idx.val + 1 < m) := by dsimp [last_idx]; omega
              simp only [hnot_lt, ↓reduceDIte]
              exact hwrap
            · have ht_lt_last : t < tAt last_idx := not_le.mp fun h => hwrap (Or.inl h)
              have ht_gt_0 : tAt z0_idx < t := not_le.mp fun h => hwrap (Or.inr h)
              let S_le := (Finset.univ : Finset (Fin m)).filter (fun k => decide (tAt k ≤ t))
              have hz0_mem : z0_idx ∈ S_le :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (le_of_lt ht_gt_0)⟩
              let i_star := S_le.max' ⟨z0_idx, hz0_mem⟩
              have hi_mem : i_star ∈ S_le := Finset.max'_mem S_le ⟨z0_idx, hz0_mem⟩
              have hti_le : tAt i_star ≤ t :=
                of_decide_eq_true (Finset.mem_filter.mp hi_mem).2
              have hi_ne_last : i_star ≠ last_idx := by
                intro heq; rw [heq] at hti_le; linarith
              have hi1_lt : i_star.val + 1 < m := by
                have := i_star.isLt
                have hne_val : i_star.val ≠ m - 1 := fun hv => hi_ne_last (Fin.ext hv)
                omega
              let nxt_star : Fin m := ⟨i_star.val + 1, hi1_lt⟩
              have hnxt_not_mem : nxt_star ∉ S_le := by
                intro hmem
                have hle_max : nxt_star ≤ i_star := Finset.le_max' S_le nxt_star hmem
                change i_star.val + 1 ≤ i_star.val at hle_max
                omega
              have ht_lt_nxt : t < tAt nxt_star := by
                by_contra hge
                exact hnxt_not_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (not_lt.mp hge)⟩)
              refine ⟨i_star, ?_⟩
              dsimp only [inArc]
              simp only [hi1_lt, ↓reduceDIte]
              exact ⟨hti_le, le_of_lt ht_lt_nxt⟩
          obtain ⟨i, hi_arc⟩ := hExArc
          obtain ⟨hd1, hd2⟩ := (hInArcIff i (p - c_Q) hd_ne).mp hi_arc
          have hDi_pos : 0 < det2D (dAt i) (dAt (nxt i)) := hDetPos i
          refine ⟨i, (hTriMemIff i p).mpr ⟨div_nonneg hd2 (le_of_lt hDi_pos),
            div_nonneg hd1 (le_of_lt hDi_pos), hRimLe1 i p hp⟩⟩
      · refine Set.iUnion_subset fun i => convexHull_min ?_ hConvΩ
        rintro x (rfl | rfl | hx')
        · exact hcQ_Ω
        · exact hV_sub_Ω _ (hqAt_V i)
        · have hx_eq : x = qAt (nxt i) := hx'
          subst hx_eq
          exact hV_sub_Ω _ (hqAt_V (nxt i))
    have hConforming : ∀ i j : Fin m,
        let t₁ := (c_Q, qAt i, qAt (nxt i))
        let t₂ := (c_Q, qAt j, qAt (nxt j))
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      intro i j
      dsimp only
      let S₁ : Set (ℝ × ℝ) := {c_Q, qAt i, qAt (nxt i)}
      let S₂ : Set (ℝ × ℝ) := {c_Q, qAt j, qAt (nxt j)}
      refine Set.Subset.antisymm ?_ ?_
      · rintro p ⟨hp₁, hp₂⟩
        by_cases hij : i = j
        · subst hij
          simpa [S₁, triHull2D] using hp₁
        · by_cases hpc : p = c_Q
          · subst hpc
            exact subset_convexHull ℝ _ ⟨Or.inl rfl, Or.inl rfl⟩
          · have hd_ne : p - c_Q ≠ (0, 0) := sub_ne_zero.mpr hpc
            obtain ⟨hαi, hβi, hsum_i⟩ := (hTriMemIff i p).mp hp₁
            obtain ⟨hαj, hβj, _⟩ := (hTriMemIff j p).mp hp₂
            have hDi_pos := hDetPos i
            have hDj_pos := hDetPos j
            have hd_i1 : 0 ≤ det2D (dAt i) (p - c_Q) := by
              have h := mul_nonneg hβi (le_of_lt hDi_pos)
              dsimp only [betaOf] at h
              rwa [div_mul_cancel₀ _ (ne_of_gt hDi_pos)] at h
            have hd_i2 : 0 ≤ det2D (p - c_Q) (dAt (nxt i)) := by
              have h := mul_nonneg hαi (le_of_lt hDi_pos)
              dsimp only [alphaOf] at h
              rwa [div_mul_cancel₀ _ (ne_of_gt hDi_pos)] at h
            have hd_j1 : 0 ≤ det2D (dAt j) (p - c_Q) := by
              have h := mul_nonneg hβj (le_of_lt hDj_pos)
              dsimp only [betaOf] at h
              rwa [div_mul_cancel₀ _ (ne_of_gt hDj_pos)] at h
            have hd_j2 : 0 ≤ det2D (p - c_Q) (dAt (nxt j)) := by
              have h := mul_nonneg hαj (le_of_lt hDj_pos)
              dsimp only [alphaOf] at h
              rwa [div_mul_cancel₀ _ (ne_of_gt hDj_pos)] at h
            let t := tau (p - c_Q)
            have hArc_i : inArc i t := (hInArcIff i (p - c_Q) hd_ne).mpr ⟨hd_i1, hd_i2⟩
            have hArc_j : inArc j t := (hInArcIff j (p - c_Q) hd_ne).mpr ⟨hd_j1, hd_j2⟩
            have hSharedVert : ∃ q_s : ℝ × ℝ,
                q_s ∈ ({qAt i, qAt (nxt i)} : Set (ℝ × ℝ)) ∧
                q_s ∈ ({qAt j, qAt (nxt j)} : Set (ℝ × ℝ)) ∧
                t = tau (q_s - c_Q) := by
              by_cases hi1 : i.val + 1 < m <;> by_cases hj1 : j.val + 1 < m
              · dsimp only [inArc] at hArc_i hArc_j
                simp only [hi1, hj1, ↓reduceDIte] at hArc_i hArc_j
                rcases lt_trichotomy i.val j.val with hlt | heq | hgt
                · have hi1_le_j : i.val + 1 ≤ j.val := hlt
                  have ht_le : tAt ⟨i.val + 1, hi1⟩ ≤ tAt j :=
                    (htAt_mono ⟨i.val + 1, hi1⟩ j).1.mpr hi1_le_j
                  have ht_eq1 : t = tAt j := by linarith
                  have ht_eq2 : tAt ⟨i.val + 1, hi1⟩ = tAt j := by linarith
                  have hj_eq : j.val = i.val + 1 := by
                    have h1 := (htAt_mono ⟨i.val + 1, hi1⟩ j).1.mp (le_of_eq ht_eq2)
                    have h2 := (htAt_mono j ⟨i.val + 1, hi1⟩).1.mp (le_of_eq ht_eq2.symm)
                    dsimp only at h1 h2
                    omega
                  have hnxt_i : nxt i = j := by
                    ext; dsimp [nxt]; rw [Nat.mod_eq_of_lt hi1, hj_eq]
                  exact ⟨qAt j, Or.inr (hnxt_i ▸ rfl), Or.inl rfl, ht_eq1⟩
                · exact False.elim (hij (Fin.ext heq))
                · have hj1_le_i : j.val + 1 ≤ i.val := hgt
                  have ht_le : tAt ⟨j.val + 1, hj1⟩ ≤ tAt i :=
                    (htAt_mono ⟨j.val + 1, hj1⟩ i).1.mpr hj1_le_i
                  have ht_eq1 : t = tAt i := by linarith
                  have ht_eq2 : tAt ⟨j.val + 1, hj1⟩ = tAt i := by linarith
                  have hi_eq : i.val = j.val + 1 := by
                    have h1 := (htAt_mono ⟨j.val + 1, hj1⟩ i).1.mp (le_of_eq ht_eq2)
                    have h2 := (htAt_mono i ⟨j.val + 1, hj1⟩).1.mp (le_of_eq ht_eq2.symm)
                    dsimp only at h1 h2
                    omega
                  have hnxt_j : nxt j = i := by
                    ext; dsimp [nxt]; rw [Nat.mod_eq_of_lt hj1, hi_eq]
                  exact ⟨qAt i, Or.inl rfl, Or.inr (hnxt_j ▸ rfl), ht_eq1⟩
              · have hj_end : j.val + 1 = m := by have := j.isLt; omega
                dsimp only [inArc] at hArc_i hArc_j
                simp only [hi1, hj1, ↓reduceDIte] at hArc_i hArc_j
                rcases hArc_j with hge_j | hle_0
                · have hi1_le_j : i.val + 1 ≤ j.val := by omega
                  have ht_le : tAt ⟨i.val + 1, hi1⟩ ≤ tAt j :=
                    (htAt_mono ⟨i.val + 1, hi1⟩ j).1.mpr hi1_le_j
                  have ht_eq1 : t = tAt j := by linarith
                  have ht_eq2 : tAt ⟨i.val + 1, hi1⟩ = tAt j := by linarith
                  have hj_eq : j.val = i.val + 1 := by
                    have h1 := (htAt_mono ⟨i.val + 1, hi1⟩ j).1.mp (le_of_eq ht_eq2)
                    have h2 := (htAt_mono j ⟨i.val + 1, hi1⟩).1.mp (le_of_eq ht_eq2.symm)
                    dsimp only at h1 h2
                    omega
                  have hnxt_i : nxt i = j := by
                    ext; dsimp [nxt]; rw [Nat.mod_eq_of_lt hi1, hj_eq]
                  exact ⟨qAt j, Or.inr (hnxt_i ▸ rfl), Or.inl rfl, ht_eq1⟩
                · have ht_0_le_i : tAt z0_idx ≤ tAt i :=
                    (htAt_mono z0_idx i).1.mpr (Nat.zero_le _)
                  have ht_eq1 : t = tAt i := by linarith
                  have ht_eq2 : tAt z0_idx = tAt i := by linarith
                  have hi_eq0 : i = z0_idx := by
                    ext
                    have h2 := (htAt_mono i z0_idx).1.mp (le_of_eq ht_eq2.symm)
                    dsimp [z0_idx] at h2 ⊢
                    omega
                  have hnxt_j : nxt j = z0_idx := by
                    ext; dsimp [nxt, z0_idx]; rw [hj_end, Nat.mod_self]
                  exact ⟨qAt i, Or.inl rfl, Or.inr (by rw [hnxt_j, hi_eq0]; rfl), ht_eq1⟩
              · have hi_end : i.val + 1 = m := by have := i.isLt; omega
                dsimp only [inArc] at hArc_i hArc_j
                simp only [hi1, hj1, ↓reduceDIte] at hArc_i hArc_j
                rcases hArc_i with hge_i | hle_0
                · have hj1_le_i : j.val + 1 ≤ i.val := by omega
                  have ht_le : tAt ⟨j.val + 1, hj1⟩ ≤ tAt i :=
                    (htAt_mono ⟨j.val + 1, hj1⟩ i).1.mpr hj1_le_i
                  have ht_eq1 : t = tAt i := by linarith
                  have ht_eq2 : tAt ⟨j.val + 1, hj1⟩ = tAt i := by linarith
                  have hi_eq : i.val = j.val + 1 := by
                    have h1 := (htAt_mono ⟨j.val + 1, hj1⟩ i).1.mp (le_of_eq ht_eq2)
                    have h2 := (htAt_mono i ⟨j.val + 1, hj1⟩).1.mp (le_of_eq ht_eq2.symm)
                    dsimp only at h1 h2
                    omega
                  have hnxt_j : nxt j = i := by
                    ext; dsimp [nxt]; rw [Nat.mod_eq_of_lt hj1, hi_eq]
                  exact ⟨qAt i, Or.inl rfl, Or.inr (hnxt_j ▸ rfl), ht_eq1⟩
                · have ht_0_le_j : tAt z0_idx ≤ tAt j :=
                    (htAt_mono z0_idx j).1.mpr (Nat.zero_le _)
                  have ht_eq1 : t = tAt j := by linarith
                  have ht_eq2 : tAt z0_idx = tAt j := by linarith
                  have hj_eq0 : j = z0_idx := by
                    ext
                    have h2 := (htAt_mono j z0_idx).1.mp (le_of_eq ht_eq2.symm)
                    dsimp [z0_idx] at h2 ⊢
                    omega
                  have hnxt_i : nxt i = z0_idx := by
                    ext; dsimp [nxt, z0_idx]; rw [hi_end, Nat.mod_self]
                  exact ⟨qAt j, Or.inr (by rw [hnxt_i, hj_eq0]; rfl), Or.inl rfl, ht_eq1⟩
              · have hi_end : i.val + 1 = m := by have := i.isLt; omega
                have hj_end : j.val + 1 = m := by have := j.isLt; omega
                exact False.elim (hij (Fin.ext (by omega)))
            obtain ⟨q_s, hqs_i, hqs_j, ht_eq_qs⟩ := hSharedVert
            have hqs_V : q_s ∈ V := by
              rcases hqs_i with rfl | hqs_n
              · exact hqAt_V i
              · have hqs_eq : q_s = qAt (nxt i) := hqs_n
                exact hqs_eq ▸ hqAt_V (nxt i)
            obtain ⟨lam, hlam_pos, hray⟩ :=
              (hTauEq (p - c_Q) (q_s - c_Q) hd_ne (hNe_cQ q_s hqs_V).2).mp ht_eq_qs
            have hlam_le1 : lam ≤ 1 := by
              have hDi_ne : det2D (dAt i) (dAt (nxt i)) ≠ 0 := ne_of_gt hDi_pos
              rcases hqs_i with rfl | hqs_n
              · have ha_lam : alphaOf i p = lam := by
                  dsimp only [alphaOf]
                  rw [hray]
                  have hlin : det2D (lam • dAt i) (dAt (nxt i)) =
                      lam * det2D (dAt i) (dAt (nxt i)) := by
                    dsimp only [det2D]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
                  change det2D (lam • dAt i) (dAt (nxt i)) / det2D (dAt i) (dAt (nxt i)) = lam
                  rw [hlin, mul_div_cancel_right₀ _ hDi_ne]
                have hb_0 : betaOf i p = 0 := by
                  dsimp only [betaOf]
                  rw [hray]
                  have hz : det2D (dAt i) (lam • dAt i) = 0 := by
                    dsimp only [det2D]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
                  change det2D (dAt i) (lam • dAt i) / det2D (dAt i) (dAt (nxt i)) = 0
                  rw [hz, zero_div]
                linarith
              · have hqs_eq : q_s = qAt (nxt i) := hqs_n
                subst hqs_eq
                have ha_0 : alphaOf i p = 0 := by
                  dsimp only [alphaOf]
                  rw [hray]
                  have hz : det2D (lam • dAt (nxt i)) (dAt (nxt i)) = 0 := by
                    dsimp only [det2D]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
                  change det2D (lam • dAt (nxt i)) (dAt (nxt i)) / det2D (dAt i) (dAt (nxt i)) = 0
                  rw [hz, zero_div]
                have hb_lam : betaOf i p = lam := by
                  dsimp only [betaOf]
                  rw [hray]
                  have hlin : det2D (dAt i) (lam • dAt (nxt i)) =
                      lam * det2D (dAt i) (dAt (nxt i)) := by
                    dsimp only [det2D]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
                  change det2D (dAt i) (lam • dAt (nxt i)) / det2D (dAt i) (dAt (nxt i)) = lam
                  rw [hlin, mul_div_cancel_right₀ _ hDi_ne]
                linarith
            have hp_seg : p ∈ segment ℝ c_Q q_s := by
              rw [segment_eq_image]
              refine ⟨lam, ⟨le_of_lt hlam_pos, hlam_le1⟩, ?_⟩
              ext <;> {
                have h1 := congr_arg Prod.fst hray
                have h2 := congr_arg Prod.snd hray
                simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
                linarith
              }
            rw [← convexHull_pair] at hp_seg
            refine convexHull_mono ?_ hp_seg
            rintro x (rfl | hx')
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · have hx_eq : x = q_s := hx'
              subst hx_eq
              exact ⟨Or.inr hqs_i, Or.inr hqs_j⟩
      · intro p hp
        exact ⟨convexHull_mono Set.inter_subset_left hp,
          convexHull_mono Set.inter_subset_right hp⟩
    have hSuppFaces : ∀ a b c : ℝ,
        (∀ p ∈ Ω, 0 ≤ a * p.1 + b * p.2 + c) →
        0 < a * c_Q.1 + b * c_Q.2 + c →
        ({p ∈ Ω | a * p.1 + b * p.2 + c = 0} = ∅ ∨
         (∃ q ∈ Q, {p ∈ Ω | a * p.1 + b * p.2 + c = 0} = {q}) ∨
         (∃ i : Fin m, {p ∈ Ω | a * p.1 + b * p.2 + c = 0} = segment ℝ (qAt i) (qAt (nxt i)))) := by
      intro a b c hL_nonneg hLc_pos
      let L_fn : ℝ × ℝ → ℝ := fun p => a * p.1 + b * p.2 + c
      let Z_L : Finset (ℝ × ℝ) := V.filter (fun q => decide (L_fn q = 0))
      have hFaceEq : {p ∈ Ω | L_fn p = 0} = convexHull ℝ (Z_L : Set (ℝ × ℝ)) := by
        refine Set.Subset.antisymm ?_ ?_
        · rintro p ⟨hp_Ω, hLp0⟩
          rw [hΩ_eq] at hp_Ω
          obtain ⟨w, hw_nonneg, hw_sum, hw_pt⟩ := Finset.mem_convexHull'.mp hp_Ω
          obtain ⟨hfst_w, hsnd_w⟩ := hProdSum V (fun q => w q • q)
          have hLp_sum : ∑ q ∈ V, w q * L_fn q = 0 := by
            calc ∑ q ∈ V, w q * L_fn q
                = ∑ q ∈ V, (a * (w q * q.1) + b * (w q * q.2) + w q * c) := by
                    refine Finset.sum_congr rfl fun q _ => ?_
                    dsimp only [L_fn]; ring
              _ = a * (∑ q ∈ V, w q * q.1) + b * (∑ q ∈ V, w q * q.2) +
                  (∑ q ∈ V, w q) * c := by
                    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
              _ = a * (∑ q ∈ V, w q • q).1 + b * (∑ q ∈ V, w q • q).2 + 1 * c := by
                    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfst_w hsnd_w
                    rw [← hfst_w, ← hsnd_w, hw_sum]
              _ = L_fn p := by rw [hw_pt]; dsimp only [L_fn]; ring
              _ = 0 := hLp0
          have hTerms0 : ∀ q ∈ V, w q * L_fn q = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun q hq =>
              mul_nonneg (hw_nonneg q hq) (hL_nonneg q (hV_sub_Ω q hq))).mp hLp_sum
          have hw_zero_out : ∀ q ∈ V, q ∉ Z_L → w q = 0 := by
            intro q hq hnotZ
            have hLq_ne : L_fn q ≠ 0 := by
              intro hz
              exact hnotZ (Finset.mem_filter.mpr ⟨hq, decide_eq_true hz⟩)
            exact (mul_eq_zero.mp (hTerms0 q hq)).resolve_right hLq_ne
          refine Finset.mem_convexHull'.mpr ⟨w, fun q hq => hw_nonneg q (Finset.filter_subset _ V hq),
            ?_, ?_⟩
          · rw [Finset.sum_subset (Finset.filter_subset _ V) hw_zero_out, hw_sum]
          · rw [Finset.sum_subset (Finset.filter_subset _ V) (fun q hq hn => by
              rw [hw_zero_out q hq hn, zero_smul]), hw_pt]
        · refine convexHull_min ?_ ?_
          · intro q hq
            have hq' := Finset.mem_filter.mp hq
            exact ⟨hV_sub_Ω q hq'.1, of_decide_eq_true hq'.2⟩
          · intro x ⟨hxΩ, hx0⟩ y ⟨hyΩ, hy0⟩ α β hα hβ hαβ
            refine ⟨hConvΩ hxΩ hyΩ hα hβ hαβ, ?_⟩
            show a * (α • x + β • y).1 + b * (α • x + β • y).2 + c = 0
            calc a * (α • x + β • y).1 + b * (α • x + β • y).2 + c
                = a * (α * x.1 + β * y.1) + b * (α * x.2 + β * y.2) + (α + β) * c := by
                    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                      smul_eq_mul]
                    rw [hαβ, one_mul]
              _ = α * L_fn x + β * L_fn y := by dsimp [L_fn]; ring
              _ = 0 := by rw [hx0, hy0]; ring
      have hCardLe2 : Z_L.card ≤ 2 := by
        by_contra hgt2
        have hge3 : 3 ≤ Z_L.card := by omega
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (show 0 < Z_L.card by omega)
        have hc_er1 : (Z_L.erase u₁).card = Z_L.card - 1 := Finset.card_erase_of_mem hu₁
        obtain ⟨u₂, hu₂_er⟩ := Finset.card_pos.mp (show 0 < (Z_L.erase u₁).card by omega)
        obtain ⟨hu₂₁, hu₂⟩ := Finset.mem_erase.mp hu₂_er
        have hc_er2 : ((Z_L.erase u₁).erase u₂).card = (Z_L.erase u₁).card - 1 :=
          Finset.card_erase_of_mem hu₂_er
        obtain ⟨u₃, hu₃_er⟩ := Finset.card_pos.mp (show 0 < ((Z_L.erase u₁).erase u₂).card by omega)
        obtain ⟨hu₃₂, hu₃_er1⟩ := Finset.mem_erase.mp hu₃_er
        obtain ⟨hu₃₁, hu₃⟩ := Finset.mem_erase.mp hu₃_er1
        have hLu₁ : L_fn u₁ = 0 := of_decide_eq_true (Finset.mem_filter.mp hu₁).2
        have hab_pos : 0 < a ^ 2 + b ^ 2 := by
          by_contra hle
          have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
          have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
          dsimp only [L_fn] at hLu₁
          rw [ha0, hb0] at hLu₁ hLc_pos
          linarith
        have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hab_pos
        let v_tan : ℝ × ℝ := (-b, a)
        let sOf : ℝ × ℝ → ℝ := fun x => (-b * (x.1 - u₁.1) + a * (x.2 - u₁.2)) / (a ^ 2 + b ^ 2)
        have hParamZ : ∀ x ∈ Z_L, x = u₁ + sOf x • v_tan := by
          intro x hx
          have hLx : L_fn x = 0 := of_decide_eq_true (Finset.mem_filter.mp hx).2
          have horth : a * (x.1 - u₁.1) + b * (x.2 - u₁.2) = 0 := by
            dsimp only [L_fn] at hLx hLu₁; linarith
          have hx1 : (-b * (x.1 - u₁.1) + a * (x.2 - u₁.2)) * (-b) =
              (x.1 - u₁.1) * (a ^ 2 + b ^ 2) := by
            calc (-b * (x.1 - u₁.1) + a * (x.2 - u₁.2)) * (-b)
                = (x.1 - u₁.1) * (a ^ 2 + b ^ 2) - a * (a * (x.1 - u₁.1) + b * (x.2 - u₁.2)) := by
                    ring
              _ = (x.1 - u₁.1) * (a ^ 2 + b ^ 2) := by rw [horth]; ring
          have hx2 : (-b * (x.1 - u₁.1) + a * (x.2 - u₁.2)) * a =
              (x.2 - u₁.2) * (a ^ 2 + b ^ 2) := by
            calc (-b * (x.1 - u₁.1) + a * (x.2 - u₁.2)) * a
                = (x.2 - u₁.2) * (a ^ 2 + b ^ 2) - b * (a * (x.1 - u₁.1) + b * (x.2 - u₁.2)) := by
                    ring
              _ = (x.2 - u₁.2) * (a ^ 2 + b ^ 2) := by rw [horth]; ring
          ext
          · dsimp only [sOf, v_tan]
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            rw [div_mul_eq_mul_div, hx1, mul_div_cancel_right₀ _ hab_ne]
            ring
          · dsimp only [sOf, v_tan]
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            rw [div_mul_eq_mul_div, hx2, mul_div_cancel_right₀ _ hab_ne]
            ring
        have hMidContra : ∀ x₁ ∈ Z_L, ∀ x₂ ∈ Z_L, ∀ x₃ ∈ Z_L,
            sOf x₁ < sOf x₂ → sOf x₂ < sOf x₃ → False := by
          intro x₁ hx₁ x₂ hx₂ x₃ hx₃ hs12 hs23
          let d_s := sOf x₃ - sOf x₁
          have hden_pos : 0 < d_s := by dsimp [d_s]; linarith
          have hden_ne : d_s ≠ 0 := ne_of_gt hden_pos
          let θ := (sOf x₂ - sOf x₁) / d_s
          have hθ0 : 0 < θ := div_pos (by linarith) hden_pos
          have hθ1 : θ < 1 := (div_lt_one hden_pos).mpr (by dsimp [d_s]; linarith)
          have hx₂_seg : x₂ ∈ segment ℝ x₁ x₃ := by
            rw [segment_eq_image]
            refine ⟨θ, ⟨le_of_lt hθ0, le_of_lt hθ1⟩, ?_⟩
            conv_rhs => rw [hParamZ x₂ hx₂]
            rw [hParamZ x₁ hx₁, hParamZ x₃ hx₃]
            dsimp only [θ]
            generalize hd_gen : d_s = ds_val at hden_ne ⊢
            ext <;> {
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              field_simp [hden_ne]
              rw [← hd_gen]
              dsimp only [d_s]
              ring
            }
          have hx₁_V := (Finset.mem_filter.mp hx₁).1
          have hx₂_V := (Finset.mem_filter.mp hx₂).1
          have hx₃_V := (Finset.mem_filter.mp hx₃).1
          rcases hExt x₂ hx₂_V x₁ (hV_sub_Ω x₁ hx₁_V) x₃ (hV_sub_Ω x₃ hx₃_V) hx₂_seg with heq1 | heq3
          · rw [heq1] at hs12; linarith
          · rw [heq3] at hs23; linarith
        have hs12_ne : sOf u₁ ≠ sOf u₂ := fun h =>
          hu₂₁ ((hParamZ u₂ hu₂).trans (h ▸ (hParamZ u₁ hu₁).symm))
        have hs23_ne : sOf u₂ ≠ sOf u₃ := fun h =>
          hu₃₂ ((hParamZ u₃ hu₃).trans (h ▸ (hParamZ u₂ hu₂).symm))
        have hs13_ne : sOf u₁ ≠ sOf u₃ := fun h =>
          hu₃₁ ((hParamZ u₃ hu₃).trans (h ▸ (hParamZ u₁ hu₁).symm))
        rcases lt_or_gt_of_ne hs12_ne with h12 | h21 <;>
          rcases lt_or_gt_of_ne hs23_ne with h23 | h32 <;>
          rcases lt_or_gt_of_ne hs13_ne with h13 | h31
        · exact hMidContra u₁ hu₁ u₂ hu₂ u₃ hu₃ h12 h23
        · linarith
        · exact hMidContra u₁ hu₁ u₃ hu₃ u₂ hu₂ h13 h32
        · exact hMidContra u₃ hu₃ u₁ hu₁ u₂ hu₂ h31 h12
        · exact hMidContra u₂ hu₂ u₁ hu₁ u₃ hu₃ h21 h13
        · exact hMidContra u₂ hu₂ u₃ hu₃ u₁ hu₁ h23 h31
        · linarith
        · exact hMidContra u₃ hu₃ u₂ hu₂ u₁ hu₁ h32 h21
      have hCardCases : Z_L.card = 0 ∨ Z_L.card = 1 ∨ Z_L.card = 2 := by omega
      rcases hCardCases with hc0 | hc1 | hc2
      · left
        rw [hFaceEq, Finset.card_eq_zero.mp hc0, Finset.coe_empty, convexHull_empty]
      · right; left
        obtain ⟨q, hZL_eq⟩ := Finset.card_eq_one.mp hc1
        have hq_Z : q ∈ Z_L := hZL_eq ▸ Finset.mem_singleton_self q
        have hq_Q : q ∈ Q := (hMemQ q).mpr (Finset.mem_filter.mp hq_Z).1
        refine ⟨q, hq_Q, ?_⟩
        rw [hFaceEq, hZL_eq, Finset.coe_singleton, convexHull_singleton]
      · right; right
        obtain ⟨x₀, y₀, hxy_ne, hZL_pair⟩ := Finset.card_eq_two.mp hc2
        have hx₀_Z : x₀ ∈ Z_L := hZL_pair ▸ Finset.mem_insert_self x₀ {y₀}
        have hy₀_Z : y₀ ∈ Z_L := hZL_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₀)
        obtain ⟨r₀, rfl⟩ := List.mem_iff_get.mp ((hMemQ x₀).mpr (Finset.mem_filter.mp hx₀_Z).1)
        obtain ⟨s₀, rfl⟩ := List.mem_iff_get.mp ((hMemQ y₀).mpr (Finset.mem_filter.mp hy₀_Z).1)
        simp only [List.get_eq_getElem] at hx₀_Z hy₀_Z hxy_ne hZL_pair
        change qAt r₀ ∈ Z_L at hx₀_Z
        change qAt s₀ ∈ Z_L at hy₀_Z
        change qAt r₀ ≠ qAt s₀ at hxy_ne
        change Z_L = {qAt r₀, qAt s₀} at hZL_pair
        have hrs_ne : r₀ ≠ s₀ := fun h => hxy_ne (congr_arg qAt h)
        have hDetRS_ne : det2D (dAt r₀) (dAt s₀) ≠ 0 := by
          intro hΔ0
          let N₀ : ℝ := (dAt r₀).1 ^ 2 + (dAt r₀).2 ^ 2
          have hN₀_pos : 0 < N₀ := by
            by_contra hle
            have h1 : (dAt r₀).1 = 0 := by nlinarith [sq_nonneg (dAt r₀).1, sq_nonneg (dAt r₀).2]
            have h2 : (dAt r₀).2 = 0 := by nlinarith [sq_nonneg (dAt r₀).1, sq_nonneg (dAt r₀).2]
            exact hdAt_ne r₀ (Prod.ext h1 h2)
          have hN₀_ne : N₀ ≠ 0 := ne_of_gt hN₀_pos
          let μ : ℝ := ((dAt r₀).1 * (dAt s₀).1 + (dAt r₀).2 * (dAt s₀).2) / N₀
          have hCol1 : ((dAt r₀).1 * (dAt s₀).1 + (dAt r₀).2 * (dAt s₀).2) * (dAt r₀).1 =
              (dAt s₀).1 * N₀ := by
            calc ((dAt r₀).1 * (dAt s₀).1 + (dAt r₀).2 * (dAt s₀).2) * (dAt r₀).1
                = (dAt s₀).1 * N₀ + (dAt r₀).2 * det2D (dAt r₀) (dAt s₀) := by
                    dsimp only [N₀, det2D]; ring
              _ = (dAt s₀).1 * N₀ := by rw [hΔ0]; ring
          have hCol2 : ((dAt r₀).1 * (dAt s₀).1 + (dAt r₀).2 * (dAt s₀).2) * (dAt r₀).2 =
              (dAt s₀).2 * N₀ := by
            calc ((dAt r₀).1 * (dAt s₀).1 + (dAt r₀).2 * (dAt s₀).2) * (dAt r₀).2
                = (dAt s₀).2 * N₀ - (dAt r₀).1 * det2D (dAt r₀) (dAt s₀) := by
                    dsimp only [N₀, det2D]; ring
              _ = (dAt s₀).2 * N₀ := by rw [hΔ0]; ring
          have hColRay : dAt s₀ = μ • dAt r₀ := by
            ext
            · dsimp only [μ]
              simp only [Prod.smul_fst, smul_eq_mul]
              rw [div_mul_eq_mul_div, hCol1, mul_div_cancel_right₀ _ hN₀_ne]
            · dsimp only [μ]
              simp only [Prod.smul_snd, smul_eq_mul]
              rw [div_mul_eq_mul_div, hCol2, mul_div_cancel_right₀ _ hN₀_ne]
          rcases lt_trichotomy μ 0 with hμ_neg | hμ0 | hμ_pos
          · let lam := -μ
            have hlam_pos : 0 < lam := neg_pos.mpr hμ_neg
            have h1lam_pos : 0 < 1 + lam := by linarith
            have h1lam_ne : 1 + lam ≠ 0 := ne_of_gt h1lam_pos
            have hcQ_between : c_Q = (lam / (1 + lam)) • qAt r₀ + (1 / (1 + lam)) • qAt s₀ := by
              have h1 := congr_arg Prod.fst hColRay
              have h2 := congr_arg Prod.snd hColRay
              dsimp only [dAt] at h1 h2
              simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] at h1 h2
              have hlam1 : (qAt s₀).1 - c_Q.1 = -lam * ((qAt r₀).1 - c_Q.1) := by
                dsimp [lam]; linarith
              have hlam2 : (qAt s₀).2 - c_Q.2 = -lam * ((qAt r₀).2 - c_Q.2) := by
                dsimp [lam]; linarith
              generalize hl_gen : 1 + lam = d_l at h1lam_ne ⊢
              ext
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                field_simp [h1lam_ne]
                rw [← hl_gen]; linarith
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                field_simp [h1lam_ne]
                rw [← hl_gen]; linarith
            have hLr0 : L_fn (qAt r₀) = 0 := of_decide_eq_true (Finset.mem_filter.mp hx₀_Z).2
            have hLs0 : L_fn (qAt s₀) = 0 := of_decide_eq_true (Finset.mem_filter.mp hy₀_Z).2
            have hLc0 : L_fn c_Q = 0 := by
              calc L_fn c_Q
                  = (lam / (1 + lam)) * L_fn (qAt r₀) + (1 / (1 + lam)) * L_fn (qAt s₀) := by
                      conv_lhs => rw [hcQ_between]
                      dsimp only [L_fn]
                      generalize hl_gen : 1 + lam = d_l at h1lam_ne ⊢
                      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                        smul_eq_mul]
                      field_simp [h1lam_ne]
                      rw [← hl_gen]; ring
                _ = 0 := by rw [hLr0, hLs0]; ring
            dsimp only [L_fn] at hLc0
            linarith
          · rw [hμ0, zero_smul] at hColRay
            exact hdAt_ne s₀ hColRay
          · have htau_eq :=
              (hTauEq (dAt s₀) (dAt r₀) (hdAt_ne s₀) (hdAt_ne r₀)).mpr ⟨μ, hμ_pos, hColRay⟩
            exact hxy_ne (hTauInj _ (hqAt_V r₀) _ (hqAt_V s₀) htau_eq.symm)
        have hConsecOfPos : ∀ r_i s_i : Fin m,
            Z_L = {qAt r_i, qAt s_i} → 0 < det2D (dAt r_i) (dAt s_i) → s_i = nxt r_i := by
          intro r_i s_i hZ_rs hΔ_pos
          by_contra hs_ne_nxt
          let k := nxt r_i
          have hk_ne_r : k ≠ r_i := by
            intro heq
            have hmod : (r_i.val + 1) % m = r_i.val := congr_arg Fin.val heq
            by_cases hr1 : r_i.val + 1 < m
            · rw [Nat.mod_eq_of_lt hr1] at hmod; omega
            · have hr_end : r_i.val + 1 = m := by have := r_i.isLt; omega
              rw [hr_end, Nat.mod_self] at hmod; omega
          have hk_ne_s : k ≠ s_i := fun h => hs_ne_nxt h.symm
          have hInjGet : Function.Injective qAt := List.nodup_iff_injective_get.mp hQ_nodup
          have hqk_not_Z : qAt k ∉ Z_L := by
            rw [hZ_rs, Finset.mem_insert, Finset.mem_singleton]
            rintro (h1 | h2)
            · exact hk_ne_r (hInjGet h1)
            · exact hk_ne_s (hInjGet h2)
          have hLk_ge : 0 ≤ L_fn (qAt k) := hL_nonneg _ (hV_sub_Ω _ (hqAt_V k))
          have hLk_ne : L_fn (qAt k) ≠ 0 := fun hz =>
            hqk_not_Z (Finset.mem_filter.mpr ⟨hqAt_V k, decide_eq_true hz⟩)
          have hLk_pos : 0 < L_fn (qAt k) := lt_of_le_of_ne hLk_ge (Ne.symm hLk_ne)
          have hdrk_pos : 0 < det2D (dAt r_i) (dAt k) := hDetPos r_i
          have hrs_ne' : r_i ≠ s_i := by
            rintro rfl
            have hz : det2D (dAt r_i) (dAt r_i) = 0 := by dsimp [det2D]; ring
            linarith
          have hdks_pos : 0 < det2D (dAt k) (dAt s_i) := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrs_ne') with hr_lt_s | hs_lt_r
            · have hr1_lt_m : r_i.val + 1 < m := by have := s_i.isLt; omega
              have hk_val : k.val = r_i.val + 1 := by dsimp [k, nxt]; exact Nat.mod_eq_of_lt hr1_lt_m
              have hk_lt_s : k.val < s_i.val := by
                have hne_ks : k.val ≠ s_i.val := Fin.val_ne_of_ne hk_ne_s
                omega
              have htr_lt_tk : tAt r_i < tAt k := hSort r_i k (by omega)
              have htk_lt_ts : tAt k < tAt s_i := hSort k s_i hk_lt_s
              have hts_tr_lt2 : tAt s_i - tAt r_i < 2 :=
                ((hTauDet (dAt r_i) (dAt s_i) (hdAt_ne r_i) (hdAt_ne s_i)
                  (by linarith)).1.mp hΔ_pos).2
              exact (hTauDet (dAt k) (dAt s_i) (hdAt_ne k) (hdAt_ne s_i)
                (le_of_lt htk_lt_ts)).1.mpr ⟨by linarith, by linarith⟩
            · by_cases hr1_lt_m : r_i.val + 1 < m
              · have hk_val : k.val = r_i.val + 1 := by
                  dsimp [k, nxt]; exact Nat.mod_eq_of_lt hr1_lt_m
                have hts_lt_tr : tAt s_i < tAt r_i := hSort s_i r_i hs_lt_r
                have htr_lt_tk : tAt r_i < tAt k := hSort r_i k (by omega)
                have hd_sr_neg : det2D (dAt s_i) (dAt r_i) < 0 := by
                  have hskew : det2D (dAt s_i) (dAt r_i) = -det2D (dAt r_i) (dAt s_i) := by
                    dsimp [det2D]; ring
                  linarith
                have hgt2 : 2 < tAt r_i - tAt s_i :=
                  (hTauDet (dAt s_i) (dAt r_i) (hdAt_ne s_i) (hdAt_ne r_i)
                    (le_of_lt hts_lt_tr)).2.2.mp hd_sr_neg
                have hd_sk_neg : det2D (dAt s_i) (dAt k) < 0 :=
                  (hTauDet (dAt s_i) (dAt k) (hdAt_ne s_i) (hdAt_ne k)
                    (by linarith)).2.2.mpr (by linarith)
                have hskew2 : det2D (dAt k) (dAt s_i) = -det2D (dAt s_i) (dAt k) := by
                  dsimp [det2D]; ring
                linarith
              · have hr_end : r_i.val + 1 = m := by have := r_i.isLt; omega
                have hk_val : k.val = 0 := by dsimp [k, nxt]; rw [hr_end, Nat.mod_self]
                have hk_lt_s : k.val < s_i.val := by
                  have hne_ks : k.val ≠ s_i.val := Fin.val_ne_of_ne hk_ne_s
                  omega
                have htk_lt_ts : tAt k < tAt s_i := hSort k s_i hk_lt_s
                have hts_lt_tr : tAt s_i < tAt r_i := hSort s_i r_i hs_lt_r
                have hd_sr_neg : det2D (dAt s_i) (dAt r_i) < 0 := by
                  have hskew : det2D (dAt s_i) (dAt r_i) = -det2D (dAt r_i) (dAt s_i) := by
                    dsimp [det2D]; ring
                  linarith
                have hgt2 : 2 < tAt r_i - tAt s_i :=
                  (hTauDet (dAt s_i) (dAt r_i) (hdAt_ne s_i) (hdAt_ne r_i)
                    (le_of_lt hts_lt_tr)).2.2.mp hd_sr_neg
                have hts_tk_lt2 : tAt s_i - tAt k < 2 := by
                  linarith [(htAt_bounds k).1, (htAt_bounds r_i).2]
                exact (hTauDet (dAt k) (dAt s_i) (hdAt_ne k) (hdAt_ne s_i)
                  (le_of_lt htk_lt_ts)).1.mpr ⟨by linarith, hts_tk_lt2⟩
          let Δ := det2D (dAt r_i) (dAt s_i)
          have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
          let α := det2D (dAt k) (dAt s_i) / Δ
          let β := det2D (dAt r_i) (dAt k) / Δ
          have hα_pos : 0 < α := div_pos hdks_pos hΔ_pos
          have hβ_pos : 0 < β := div_pos hdrk_pos hΔ_pos
          have hqk_comb : qAt k = (1 - α - β) • c_Q + α • qAt r_i + β • qAt s_i := by
            dsimp only [α, β]
            generalize hΔ_gen : Δ = del at hΔ_ne ⊢
            ext <;> {
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              field_simp [hΔ_ne]
              rw [← hΔ_gen]
              dsimp only [Δ, dAt, det2D]
              simp only [Prod.fst_sub, Prod.snd_sub]
              ring
            }
          have hqr_Z : qAt r_i ∈ Z_L := hZ_rs ▸ Finset.mem_insert_self _ _
          have hqs_Z : qAt s_i ∈ Z_L :=
            hZ_rs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hLr0 : L_fn (qAt r_i) = 0 := of_decide_eq_true (Finset.mem_filter.mp hqr_Z).2
          have hLs0 : L_fn (qAt s_i) = 0 := of_decide_eq_true (Finset.mem_filter.mp hqs_Z).2
          have hLk_eq : L_fn (qAt k) = (1 - α - β) * L_fn c_Q := by
            calc L_fn (qAt k)
                = (1 - α - β) * L_fn c_Q + α * L_fn (qAt r_i) + β * L_fn (qAt s_i) := by
                    conv_lhs => rw [hqk_comb]
                    dsimp only [L_fn]
                    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                      smul_eq_mul]
                    ring
              _ = (1 - α - β) * L_fn c_Q := by rw [hLr0, hLs0]; ring
          have hLc_pos' : 0 < L_fn c_Q := hLc_pos
          have h1m_pos : 0 < 1 - α - β := by nlinarith
          let θ := α + β
          have hθ_pos : 0 < θ := by dsimp [θ]; linarith
          have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
          have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
          let z_seg := (α / θ) • qAt r_i + (β / θ) • qAt s_i
          have hz_seg_Ω : z_seg ∈ Ω := hConvΩ (hV_sub_Ω _ (hqAt_V r_i)) (hV_sub_Ω _ (hqAt_V s_i))
            (div_nonneg (le_of_lt hα_pos) (le_of_lt hθ_pos))
            (div_nonneg (le_of_lt hβ_pos) (le_of_lt hθ_pos))
            (by rw [← add_div]; exact div_self hθ_ne)
          have hθz : θ • z_seg = α • qAt r_i + β • qAt s_i := by
            dsimp only [z_seg]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hθ_ne, mul_div_cancel₀ _ hθ_ne]
          have hqk_seg_eq : (1 - θ) • c_Q + θ • z_seg = qAt k := by
            rw [hθz]
            conv_rhs => rw [hqk_comb]
            dsimp only [θ]
            ext <;> {
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              ring
            }
          have hqk_in_seg : qAt k ∈ segment ℝ c_Q z_seg := by
            rw [segment_eq_image]
            exact ⟨θ, ⟨le_of_lt hθ_pos, le_of_lt hθ_lt1⟩, hqk_seg_eq⟩
          rcases hExt (qAt k) (hqAt_V k) c_Q hcQ_Ω z_seg hz_seg_Ω hqk_in_seg with hkc | hkz
          · exact (hNe_cQ _ (hqAt_V k)).1 hkc
          · rw [← hkz] at hqk_seg_eq
            have h0 : (1 - θ) • (qAt k - c_Q) = (0, 0) := by
              ext <;> {
                have h1 := congr_arg Prod.fst hqk_seg_eq
                have h2 := congr_arg Prod.snd hqk_seg_eq
                simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
                nlinarith
              }
            rcases smul_eq_zero.mp h0 with h1θ | hd0
            · linarith
            · exact hdAt_ne k hd0
        rcases lt_or_gt_of_ne hDetRS_ne with hΔ_neg | hΔ_pos
        · have hΔ_sr : 0 < det2D (dAt s₀) (dAt r₀) := by
            have hskew : det2D (dAt s₀) (dAt r₀) = -det2D (dAt r₀) (dAt s₀) := by
              dsimp [det2D]; ring
            linarith
          have hZL_swap : Z_L = {qAt s₀, qAt r₀} := by
            rw [hZL_pair]
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact or_comm
          have hr_eq : r₀ = nxt s₀ := hConsecOfPos s₀ r₀ hZL_swap hΔ_sr
          refine ⟨s₀, ?_⟩
          rw [hFaceEq, hZL_swap, hr_eq]
          simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
        · have hs_eq : s₀ = nxt r₀ := hConsecOfPos r₀ s₀ hZL_pair hΔ_pos
          refine ⟨r₀, ?_⟩
          rw [hFaceEq, hZL_pair, hs_eq]
          simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    refine ⟨c_Q, Q, hQ_len3, hQ_nodup, hcQ_int,
      fun q hq => hV_wit q ((hMemQ q).mp hq),
      hDetAndNotCol, hΩ_cov, hConforming, hStrict_cQ, hSuppFaces⟩
  · left
    by_cases hV_empty : V = ∅
    · refine ⟨1, 0, 0, Or.inl one_ne_zero, fun p hp => ?_⟩
      change p ∈ Ω at hp
      rw [hΩ_eq, hV_empty, Finset.coe_empty, convexHull_empty] at hp
      exact False.elim hp
    · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hV_empty
      by_cases hAllEq : ∀ q ∈ V, q = q₀
      · have hSubSing : Ω ⊆ ({q₀} : Set (ℝ × ℝ)) := by
          rw [hΩ_eq, ← convexHull_singleton (𝕜 := ℝ) q₀]
          exact convexHull_mono fun q hq => hAllEq q hq
        refine ⟨1, 0, -q₀.1, Or.inl one_ne_zero, fun p hp => ?_⟩
        have hp0 : p = q₀ := hSubSing hp
        rw [hp0]; ring
      · have hExNe : ∃ q₁ ∈ V, q₁ ≠ q₀ := by
          by_contra hnone
          exact hAllEq fun q hq => by_contra fun hne => hnone ⟨q, hq, hne⟩
        rcases hExNe with ⟨q₁, hq₁, hq₁_ne⟩
        let a : ℝ := -(q₁.2 - q₀.2)
        let b : ℝ := q₁.1 - q₀.1
        let c : ℝ := -(a * q₀.1 + b * q₀.2)
        have hab_nz : a ≠ 0 ∨ b ≠ 0 := by
          by_contra h
          have ha0 : a = 0 := by_contra fun h1 => h (Or.inl h1)
          have hb0 : b = 0 := by_contra fun h2 => h (Or.inr h2)
          apply hq₁_ne
          ext <;> dsimp only [a, b] at ha0 hb0 <;> linarith
        let H₀ : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 + c = 0}
        have hConvH₀ : Convex ℝ H₀ := by
          intro x hx y hy α β _ _ hαβ
          change a * x.1 + b * x.2 + c = 0 at hx
          change a * y.1 + b * y.2 + c = 0 at hy
          show a * (α • x + β • y).1 + b * (α • x + β • y).2 + c = 0
          calc a * (α • x + β • y).1 + b * (α • x + β • y).2 + c
              = a * (α * x.1 + β * y.1) + b * (α * x.2 + β * y.2) + (α + β) * c := by
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  rw [hαβ, one_mul]
            _ = α * (a * x.1 + b * x.2 + c) + β * (a * y.1 + b * y.2 + c) := by ring
            _ = 0 := by rw [hx, hy]; ring
        have hV_sub_H₀ : (V : Set (ℝ × ℝ)) ⊆ H₀ := by
          intro q hq
          have hd0 : det2D (q₁ - q₀) (q - q₀) = 0 := by
            by_contra hne
            exact hTriple ⟨q₀, hq₀, q₁, hq₁, q, hq, hne⟩
          show a * q.1 + b * q.2 + c = 0
          dsimp only [a, b, c, det2D] at hd0 ⊢
          simp only [Prod.fst_sub, Prod.snd_sub] at hd0
          linarith
        have hΩ_sub_H₀ : Ω ⊆ H₀ := by
          rw [hΩ_eq]
          exact convexHull_min hV_sub_H₀ hConvH₀
        exact ⟨a, b, c, hab_nz, fun p hp => hΩ_sub_H₀ hp⟩


theorem tst_mixed_face_canonical_segments_and_sign : ∀ (T : Tet3) (inV0 : Fin 4 → Bool) (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ) (target_sgn : ℝ),
      0 < tetDet T →
      (target_sgn = 1 ∨ target_sgn = -1) →
      (∃ i : Fin 4, inV0 i = true) →
      (∃ j : Fin 4, inV0 j = false) →
      (let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
       (∀ i : Fin 4, ℓ_C (vtx i) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) →
       (∀ i : Fin 4, inV0 i = true → ℓ_B (vtx i) < 0) →
       (∀ i j : Fin 4, inV0 i = true → inV0 j = false →
         3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) ∧
         3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) ∧
         3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i)) →
       (∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k)) →
       (let Δ_T := polyCellSet (tetCell T)
        let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
        let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
        let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
        let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
          ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
        let P_C := {y : R3 | y ∈ Δ_T ∧ ℓ_C y = 0 ∧ ℓ_A y ≤ 0}
        let P_A := {y : R3 | y ∈ Δ_T ∧ ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}
        let P_B := {y : R3 | y ∈ Δ_T ∧ ℓ_B y = 0 ∧ 0 ≤ ℓ_A y}
        ∀ m : Fin 4,
          let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
          let V0_m := (Finset.univ.erase m).filter (fun i => inV0 i = true)
          let V1_m := (Finset.univ.erase m).filter (fun j => inV0 j = false)
          let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx j) -
            ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx i)
          let IsCanon : Set R3 → Prop := fun S =>
            (S = {y ∈ F_m | ℓ_C y = 0 ∧ ℓ_A y ≤ 0}) ∨
            ((∃ y ∈ F_m, ℓ_A y = 0 ∧ ℓ_C y < 0 ∧ 0 ≤ ℓ_B y) ∧
             S = {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}) ∨
            ((∃ y ∈ F_m, ℓ_B y = 0 ∧ 0 < ℓ_A y) ∧
             S = {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y})
          (((∀ i ∈ Finset.univ.erase m, inV0 i = true) ∨
            (∀ j ∈ Finset.univ.erase m, inV0 j = false)) →
            ∀ y ∈ F_m, L_max y ≠ 0) ∧
          (((∃ i ∈ Finset.univ.erase m, inV0 i = true) ∧
            (∃ j ∈ Finset.univ.erase m, inV0 j = false)) →
            (∀ ℓ : R3 →ᵃ[ℝ] ℝ, (ℓ = ℓ_C ∨ ℓ = ℓ_A ∨ ℓ = ℓ_B) →
              ∀ b ∈ interior Δ_T, ℓ b = 0 →
              ∀ u ∈ F_m, ∀ w ∈ F_m, ℓ u = 0 → ℓ w = 0 →
              (0 < target_sgn * det3Vec (u - b) ξ_T (w - b) ↔
                target_sgn * det3Vec (vtx m - u) ξ_Fm (w - u) < 0)) ∧
            (∀ u w : R3, u ≠ w →
              (segment ℝ u w = P_C ∩ F_m ∨
               segment ℝ u w = P_A ∩ F_m ∨
               segment ℝ u w = P_B ∩ F_m) →
              IsCanon (segment ℝ u w)) ∧
            ((∃ y ∈ P_C, ℓ_A y < 0) → (∃ y ∈ P_A, ℓ_C y < 0) →
              ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_C ∩ P_A ∩ F_m) ∧
            ((∃ y ∈ P_A, 0 < ℓ_B y) → (∃ y ∈ P_B, 0 < ℓ_A y) →
              ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_A ∩ P_B ∩ F_m) ∧
            ((∃ y ∈ P_C, ℓ_A y < 0) → (∃ y ∈ P_B, 0 < ℓ_A y) →
              ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_C ∩ P_B ∩ F_m) ∧
            (∀ S₁ S₂ : Set R3, IsCanon S₁ → IsCanon S₂ →
              (∃ z₁ ∈ S₁ ∩ S₂, ∃ z₂ ∈ S₁ ∩ S₂, z₁ ≠ z₂) → S₁ = S₂)))) :=
by
  classical
  intro T inV0 ℓ_C ℓ_A ℓ_B target_sgn hDet _hSgn hexV0 hexV1 vtx hℓC_vtx hℓB_V0 hSlope hDom
    Δ_T L_max V0_fin V1_fin ξ_T P_C P_A P_B m F_m V0_m V1_m ξ_Fm IsCanon

  
  let dot3 : R3 → R3 → ℝ := fun x y => x 0 * y 0 + x 1 * y 1 + x 2 * y 2
  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hz_basis : ∀ z : R3, z = (z 0) • e₀ + (z 1) • e₁ + (z 2) • e₂ := by
    intro z
    refine PiLp.ext fun c => ?_
    fin_cases c <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
  let grad3 : (R3 →ₗ[ℝ] ℝ) → R3 := fun L => BraidClosure.mkR3 (L e₀) (L e₁) (L e₂)
  have hLinDot : ∀ (L : R3 →ₗ[ℝ] ℝ) (z : R3), L z = dot3 (grad3 L) z := by
    intro L z
    conv_lhs => rw [hz_basis z]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    dsimp only [dot3, grad3]
    rw [hmk0, hmk1, hmk2]
    simp only [smul_eq_mul]
    ring
  let dot3Lin : R3 → (R3 →ₗ[ℝ] ℝ) := fun n =>
    { toFun := fun y => dot3 n y
      map_add' := fun x y => by
        dsimp only [dot3]
        simp only [PiLp.add_apply]
        ring
      map_smul' := fun r x => by
        dsimp only [dot3]
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hInnerDot : ∀ x y : R3, inner ℝ x y = dot3 x y := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    dsimp only [dot3]
    simp [mul_comm]
  have hDotCross : ∀ a b z : R3, dot3 (crossR3 a b) z = det3Vec z a b := by
    intro a b z
    dsimp only [dot3, crossR3, det3Vec]
    rw [hmk0, hmk1, hmk2]
    ring
  have hAffDiff : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x y : R3), f.linear (y - x) = f y - f x := by
    intro f x y
    simpa only [vsub_eq_sub] using AffineMap.linear_apply_vsub f y x
  have hAffShift : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x v : R3) (c : ℝ),
      f (x + c • v) = f x + c * f.linear v := by
    intro f x v c
    have h : x + c • v = (c • v) +ᵥ x := by rw [vadd_eq_add, add_comm]
    rw [h, AffineMap.map_vadd, vadd_eq_add, map_smul, smul_eq_mul, add_comm]
  have hCramer : ∀ d₁ d₂ d₃ z : R3,
      (det3Vec z d₂ d₃) • d₁ + (det3Vec z d₃ d₁) • d₂ + (det3Vec z d₁ d₂) • d₃ =
        (det3Vec d₁ d₂ d₃) • z := by
    intro d₁ d₂ d₃ z
    refine PiLp.ext fun c => ?_
    have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide
    rcases hc with rfl | rfl | rfl <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec] <;>
      ring

  let D : ℝ := tetDet T
  have hD_pos : 0 < D := hDet
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  let n₁ : R3 := tetNormal1 T
  let n₂ : R3 := tetNormal2 T
  let n₃ : R3 := tetNormal3 T
  let mkBaryAff : R3 → (R3 →ᵃ[ℝ] ℝ) := fun n =>
    (D⁻¹ • dot3Lin n).toAffineMap - AffineMap.const ℝ R3 (D⁻¹ * dot3 n T.1)
  let b₁ : R3 →ᵃ[ℝ] ℝ := mkBaryAff n₁
  let b₂ : R3 →ᵃ[ℝ] ℝ := mkBaryAff n₂
  let b₃ : R3 →ᵃ[ℝ] ℝ := mkBaryAff n₃
  let b₀ : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 1 - b₁ - b₂ - b₃
  let b_aff : Fin 4 → (R3 →ᵃ[ℝ] ℝ) := ![b₀, b₁, b₂, b₃]

  have hMkBaryEval : ∀ n y : R3, mkBaryAff n y = D⁻¹ * dot3 n (y - T.1) := by
    intro n y
    dsimp only [mkBaryAff, dot3Lin, dot3]
    simp only [AffineMap.coe_sub, LinearMap.coe_toAffineMap, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, AffineMap.coe_const, Function.const_apply,
      Pi.sub_apply, smul_eq_mul, PiLp.sub_apply]
    ring
  have hb1_eval : ∀ y : R3, b₁ y = D⁻¹ * det3Vec (y - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) := by
    intro y; dsimp only [b₁, n₁, tetNormal1]; rw [hMkBaryEval, hDotCross]
  have hb2_eval : ∀ y : R3, b₂ y = D⁻¹ * det3Vec (y - T.1) (T.2.2.2 - T.1) (T.2.1 - T.1) := by
    intro y; dsimp only [b₂, n₂, tetNormal2]; rw [hMkBaryEval, hDotCross]
  have hb3_eval : ∀ y : R3, b₃ y = D⁻¹ * det3Vec (y - T.1) (T.2.1 - T.1) (T.2.2.1 - T.1) := by
    intro y; dsimp only [b₃, n₃, tetNormal3]; rw [hMkBaryEval, hDotCross]
  have hb0_eval : ∀ y : R3, b₀ y = 1 - b₁ y - b₂ y - b₃ y := by
    intro y
    dsimp only [b₀]
    simp only [AffineMap.coe_sub, AffineMap.coe_const, Function.const_apply, Pi.sub_apply]

  have hb_vtx : ∀ k j : Fin 4, b_aff k (vtx j) = if k = j then 1 else 0 := by
    have hdet0 : ∀ a b : R3, det3Vec 0 a b = 0 := fun _ _ => by simp [det3Vec]
    have hdet11 : ∀ a b : R3, det3Vec a a b = 0 := fun _ _ => by unfold det3Vec; ring
    have hdet12 : ∀ a b : R3, det3Vec a b a = 0 := fun _ _ => by unfold det3Vec; ring
    have hcyc1 : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) = D := rfl
    have hcyc2 : det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (T.2.1 - T.1) = D := by
      dsimp only [D, tetDet]; unfold det3Vec; ring
    have hcyc3 : det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (T.2.2.1 - T.1) = D := by
      dsimp only [D, tetDet]; unfold det3Vec; ring
    have hb1_0 : b₁ T.1 = 0 := by rw [hb1_eval, sub_self, hdet0, mul_zero]
    have hb1_1 : b₁ T.2.1 = 1 := by rw [hb1_eval, hcyc1, inv_mul_cancel₀ hD_ne]
    have hb1_2 : b₁ T.2.2.1 = 0 := by rw [hb1_eval, hdet11, mul_zero]
    have hb1_3 : b₁ T.2.2.2 = 0 := by rw [hb1_eval, hdet12, mul_zero]
    have hb2_0 : b₂ T.1 = 0 := by rw [hb2_eval, sub_self, hdet0, mul_zero]
    have hb2_1 : b₂ T.2.1 = 0 := by rw [hb2_eval, hdet12, mul_zero]
    have hb2_2 : b₂ T.2.2.1 = 1 := by rw [hb2_eval, hcyc2, inv_mul_cancel₀ hD_ne]
    have hb2_3 : b₂ T.2.2.2 = 0 := by rw [hb2_eval, hdet11, mul_zero]
    have hb3_0 : b₃ T.1 = 0 := by rw [hb3_eval, sub_self, hdet0, mul_zero]
    have hb3_1 : b₃ T.2.1 = 0 := by rw [hb3_eval, hdet11, mul_zero]
    have hb3_2 : b₃ T.2.2.1 = 0 := by rw [hb3_eval, hdet12, mul_zero]
    have hb3_3 : b₃ T.2.2.2 = 1 := by rw [hb3_eval, hcyc3, inv_mul_cancel₀ hD_ne]
    intro k j
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> decide
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
    rcases hk with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [show b_aff 0 = b₀ from rfl, show b_aff 1 = b₁ from rfl,
        show b_aff 2 = b₂ from rfl, show b_aff 3 = b₃ from rfl,
        show vtx 0 = T.1 from rfl, show vtx 1 = T.2.1 from rfl,
        show vtx 2 = T.2.2.1 from rfl, show vtx 3 = T.2.2.2 from rfl] <;>
      simp [hb0_eval, hb1_0, hb1_1, hb1_2, hb1_3, hb2_0, hb2_1, hb2_2, hb2_3,
        hb3_0, hb3_1, hb3_2, hb3_3]

  have hBaryVec : ∀ y : R3,
      b₁ y • (T.2.1 - T.1) + b₂ y • (T.2.2.1 - T.1) + b₃ y • (T.2.2.2 - T.1) = y - T.1 := by
    intro y
    rw [hb1_eval, hb2_eval, hb3_eval]
    rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add,
      hCramer (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (y - T.1)]
    change D⁻¹ • (D • (y - T.1)) = y - T.1
    rw [← mul_smul, inv_mul_cancel₀ hD_ne, one_smul]

  have hAffBary4 : ∀ (f : R3 →ᵃ[ℝ] ℝ) (y : R3),
      f y = b₀ y * f (vtx 0) + b₁ y * f (vtx 1) + b₂ y * f (vtx 2) + b₃ y * f (vtx 3) := by
    intro f y
    have hlin := congrArg f.linear (hBaryVec y)
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      hAffDiff, hAffDiff, hAffDiff, hAffDiff] at hlin
    simp only [smul_eq_mul] at hlin
    have hv0 : vtx 0 = T.1 := rfl
    have hv1 : vtx 1 = T.2.1 := rfl
    have hv2 : vtx 2 = T.2.2.1 := rfl
    have hv3 : vtx 3 = T.2.2.2 := rfl
    rw [hv0, hv1, hv2, hv3, hb0_eval]
    linarith

  have hΔ_eq : ∀ y : R3, y ∈ Δ_T ↔ ∀ k : Fin 4, 0 ≤ b_aff k y := by
    intro y
    have hDotNeg : ∀ a x : R3, dot3 (-a) x = -dot3 a x := by
      intro a x; dsimp only [dot3]; simp only [PiLp.neg_apply]; ring
    have hDotAdd3 : ∀ a b c x : R3, dot3 (a + b + c) x = dot3 a x + dot3 b x + dot3 c x := by
      intro a b c x; dsimp only [dot3]; simp only [PiLp.add_apply]; ring
    dsimp only [Δ_T, polyCellSet, tetCell, tetNormal0]
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInnerDot, hDotNeg, hDotAdd3]
    have hd1 : dot3 n₁ y - dot3 n₁ T.1 = D * b₁ y := by
      have h1 : b₁ y = D⁻¹ * dot3 n₁ (y - T.1) := hMkBaryEval n₁ y
      have h2 : dot3 n₁ (y - T.1) = dot3 n₁ y - dot3 n₁ T.1 := by
        dsimp only [dot3]; simp only [PiLp.sub_apply]; ring
      rw [h1, ← h2, mul_inv_cancel_left₀ hD_ne]
    have hd2 : dot3 n₂ y - dot3 n₂ T.1 = D * b₂ y := by
      have h1 : b₂ y = D⁻¹ * dot3 n₂ (y - T.1) := hMkBaryEval n₂ y
      have h2 : dot3 n₂ (y - T.1) = dot3 n₂ y - dot3 n₂ T.1 := by
        dsimp only [dot3]; simp only [PiLp.sub_apply]; ring
      rw [h1, ← h2, mul_inv_cancel_left₀ hD_ne]
    have hd3 : dot3 n₃ y - dot3 n₃ T.1 = D * b₃ y := by
      have h1 : b₃ y = D⁻¹ * dot3 n₃ (y - T.1) := hMkBaryEval n₃ y
      have h2 : dot3 n₃ (y - T.1) = dot3 n₃ y - dot3 n₃ T.1 := by
        dsimp only [dot3]; simp only [PiLp.sub_apply]; ring
      rw [h1, ← h2, mul_inv_cancel_left₀ hD_ne]
    change (-dot3 n₁ y ≤ -dot3 n₁ T.1 ∧
        -dot3 n₂ y ≤ -dot3 n₂ T.1 ∧
        -dot3 n₃ y ≤ -dot3 n₃ T.1 ∧
        dot3 n₁ y + dot3 n₂ y + dot3 n₃ y ≤ dot3 n₁ T.1 + dot3 n₂ T.1 + dot3 n₃ T.1 + D) ↔
      ∀ k : Fin 4, 0 ≤ b_aff k y
    constructor
    · rintro ⟨h1, h2, h3, h0⟩ k
      have hb1_ge : 0 ≤ b₁ y := by nlinarith
      have hb2_ge : 0 ≤ b₂ y := by nlinarith
      have hb3_ge : 0 ≤ b₃ y := by nlinarith
      have hb0_ge : 0 ≤ b₀ y := by rw [hb0_eval]; nlinarith
      fin_cases k
      · exact hb0_ge
      · exact hb1_ge
      · exact hb2_ge
      · exact hb3_ge
    · intro hk
      have hb0_ge : 0 ≤ b₀ y := hk 0
      have hb1_ge : 0 ≤ b₁ y := hk 1
      have hb2_ge : 0 ≤ b₂ y := hk 2
      have hb3_ge : 0 ≤ b₃ y := hk 3
      rw [hb0_eval] at hb0_ge
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

  have hDom_all : ∀ y ∈ Δ_T, (3 / 2 : ℝ) * ℓ_C y ≤ ℓ_B y - ℓ_A y := by
    intro y hy
    have hb := (hΔ_eq y).mp hy
    have hb0 : 0 ≤ b₀ y := hb 0
    have hb1 : 0 ≤ b₁ y := hb 1
    have hb2 : 0 ≤ b₂ y := hb 2
    have hb3 : 0 ≤ b₃ y := hb 3
    have hd0 := hDom 0
    have hd1 := hDom 1
    have hd2 := hDom 2
    have hd3 := hDom 3
    rw [hAffBary4 ℓ_C y, hAffBary4 ℓ_B y, hAffBary4 ℓ_A y]
    nlinarith

  have hb_int_pos : ∀ b ∈ interior Δ_T, 0 < b_aff m b := by
    intro b hb
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior b hb
    let i₀ : Fin 4 := if m = 0 then 1 else 0
    have hi₀_ne : m ≠ i₀ := by
      dsimp only [i₀]
      split_ifs with hm0
      · rw [hm0]; decide
      · exact hm0
    let v : R3 := vtx m - vtx i₀
    let δ : ℝ := ε / (2 * (‖v‖ + 1))
    have hden_pos : 0 < 2 * (‖v‖ + 1) := by positivity [norm_nonneg v]
    have hδ_pos : 0 < δ := div_pos hε_pos hden_pos
    have hInBall : b + (-δ) • v ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      have h1 : δ * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt hden_pos)
      nlinarith [norm_nonneg v]
    have hInΔ : b + (-δ) • v ∈ Δ_T := interior_subset (hBall hInBall)
    have hge : 0 ≤ b_aff m (b + (-δ) • v) := (hΔ_eq _).mp hInΔ m
    rw [hAffShift, hAffDiff, hb_vtx m m, hb_vtx m i₀] at hge
    simp only [↓reduceIte, hi₀_ne, sub_zero, mul_one] at hge
    linarith

  have hFm_props : ∀ y ∈ F_m, y ∈ Δ_T ∧ b_aff m y = 0 := by
    have hSub : F_m ⊆ {y : R3 | (∀ k : Fin 4, 0 ≤ b_aff k y) ∧ b_aff m y = 0} := by
      refine convexHull_min ?_ ?_
      · intro z hz
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_univ, and_true] at hz
        rcases hz with ⟨i, him, rfl⟩
        refine ⟨fun k => ?_, ?_⟩
        · rw [hb_vtx k i]; split_ifs <;> norm_num
        · rw [hb_vtx m i]; simp [him.symm]
      · intro x hx y hy α β hα hβ hαβ
        refine ⟨fun k => ?_, ?_⟩
        · have h := Convex.combo_affine_apply (f := b_aff k) (x := x) (y := y) hαβ
          simp only [smul_eq_mul] at h
          rw [h]
          exact add_nonneg (mul_nonneg hα (hx.1 k)) (mul_nonneg hβ (hy.1 k))
        · have h := Convex.combo_affine_apply (f := b_aff m) (x := x) (y := y) hαβ
          simp only [smul_eq_mul] at h
          rw [h, hx.2, hy.2]
          ring
    intro y hy
    obtain ⟨h1, h2⟩ := hSub hy
    exact ⟨(hΔ_eq y).mpr h1, h2⟩

  refine ⟨?_, ?_⟩
  · 
    rintro (hAll0 | hAll1) y hyFm
    · have hSub : F_m ⊆ {z : R3 | ℓ_C z = -(1 / 2 : ℝ) ∧ ℓ_B z < 0} := by
        refine convexHull_min ?_ ?_
        · intro z hz
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
          rcases hz with ⟨i, hi_er, rfl⟩
          have hi0 : inV0 i = true := hAll0 i hi_er
          refine ⟨?_, hℓB_V0 i hi0⟩
          rw [hℓC_vtx i, hi0]
          simp
        · intro x hx y' hy' α β hα hβ hαβ
          refine ⟨?_, ?_⟩
          · have h := Convex.combo_affine_apply (f := ℓ_C) (x := x) (y := y') hαβ
            simp only [smul_eq_mul] at h
            rw [h, hx.1, hy'.1]
            linarith
          · have h := Convex.combo_affine_apply (f := ℓ_B) (x := x) (y := y') hαβ
            simp only [smul_eq_mul] at h
            rw [h]
            rcases eq_or_lt_of_le hα with rfl | hα_pos
            · have hβ1 : β = 1 := by linarith
              rw [hβ1]
              linarith [hy'.2]
            · nlinarith [hx.2, hy'.2]
      obtain ⟨hyC, hyB⟩ := hSub hyFm
      dsimp only [L_max]
      have hlt : max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) < 0 :=
        max_lt (lt_of_le_of_lt (min_le_right _ _) hyB) (by linarith)
      exact ne_of_lt hlt
    · have hSub : F_m ⊆ {z : R3 | ℓ_C z = (1 / 2 : ℝ)} := by
        refine convexHull_min ?_ ?_
        · intro z hz
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
          rcases hz with ⟨j, hj_er, rfl⟩
          have hj1 : inV0 j = false := hAll1 j hj_er
          change ℓ_C (vtx j) = 1 / 2
          rw [hℓC_vtx j, hj1]
          simp
        · intro x hx y' hy' α β _ _ hαβ
          have h := Convex.combo_affine_apply (f := ℓ_C) (x := x) (y := y') hαβ
          simp only [smul_eq_mul] at h
          change ℓ_C (α • x + β • y') = 1 / 2
          have hx' : ℓ_C x = 1 / 2 := hx
          have hy'' : ℓ_C y' = 1 / 2 := hy'
          rw [h, hx', hy'']
          linarith
      have hyC : ℓ_C y = 1 / 2 := hSub hyFm
      dsimp only [L_max]
      have hgt : 0 < max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact ne_of_gt hgt

  · 
    rintro ⟨⟨i_m, hi_m_er, hi_m0⟩, ⟨j_m, hj_m_er, hj_m1⟩⟩

    
    have hDoubleSlope : ∀ (A B : Finset (Fin 4)) (ℓ : R3 →ᵃ[ℝ] ℝ),
        A.Nonempty → B.Nonempty →
        (∀ i ∈ A, inV0 i = true) →
        (∀ j ∈ B, inV0 j = false) →
        (ℓ = ℓ_C ∨ ℓ = ℓ_A ∨ ℓ = ℓ_B) →
        3 / 10 ≤ ℓ.linear (((B.card : ℝ)⁻¹ • ∑ j ∈ B, vtx j) -
          ((A.card : ℝ)⁻¹ • ∑ i ∈ A, vtx i)) := by
      intro A B ℓ hA_ne hB_ne hA0 hB1 hℓ_ch
      have hSl_ℓ : ∀ i j : Fin 4, inV0 i = true → inV0 j = false →
          3 / 10 ≤ ℓ (vtx j) - ℓ (vtx i) := by
        intro i j hi hj
        rcases hℓ_ch with rfl | rfl | rfl
        · exact (hSlope i j hi hj).1
        · exact (hSlope i j hi hj).2.1
        · exact (hSlope i j hi hj).2.2
      let N_A : ℝ := (A.card : ℝ)
      let N_B : ℝ := (B.card : ℝ)
      have hNA_pos : 0 < N_A := Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
      have hNB_pos : 0 < N_B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
      have hNA_ne : N_A ≠ 0 := ne_of_gt hNA_pos
      have hNB_ne : N_B ≠ 0 := ne_of_gt hNB_pos
      have hExp : (N_A * N_B) * ℓ.linear (((B.card : ℝ)⁻¹ • ∑ j ∈ B, vtx j) -
          ((A.card : ℝ)⁻¹ • ∑ i ∈ A, vtx i)) =
          ∑ i ∈ A, ∑ j ∈ B, (ℓ (vtx j) - ℓ (vtx i)) := by
        rw [map_sub, map_smul, map_smul, map_sum, map_sum]
        simp only [smul_eq_mul]
        have hDbl : (∑ i ∈ A, ∑ j ∈ B, (ℓ (vtx j) - ℓ (vtx i))) =
            N_A * (∑ j ∈ B, ℓ.linear (vtx j)) - N_B * (∑ i ∈ A, ℓ.linear (vtx i)) := by
          have hStep1 : ∀ i ∈ A, (∑ j ∈ B, (ℓ (vtx j) - ℓ (vtx i))) =
              (∑ j ∈ B, ℓ.linear (vtx j)) - N_B * ℓ.linear (vtx i) := by
            intro i _
            have hcongr : (∑ j ∈ B, (ℓ (vtx j) - ℓ (vtx i))) =
                ∑ j ∈ B, (ℓ.linear (vtx j) - ℓ.linear (vtx i)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← hAffDiff ℓ (vtx i) (vtx j), map_sub]
            rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_congr rfl hStep1, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [hDbl]
        change (N_A * N_B) * (N_B⁻¹ * (∑ j ∈ B, ℓ.linear (vtx j)) -
            N_A⁻¹ * (∑ i ∈ A, ℓ.linear (vtx i))) =
          N_A * (∑ j ∈ B, ℓ.linear (vtx j)) - N_B * (∑ i ∈ A, ℓ.linear (vtx i))
        calc (N_A * N_B) * (N_B⁻¹ * (∑ j ∈ B, ℓ.linear (vtx j)) -
              N_A⁻¹ * (∑ i ∈ A, ℓ.linear (vtx i)))
            = N_A * (N_B * (N_B⁻¹ * (∑ j ∈ B, ℓ.linear (vtx j)))) -
              N_B * (N_A * (N_A⁻¹ * (∑ i ∈ A, ℓ.linear (vtx i)))) := by ring
          _ = N_A * (∑ j ∈ B, ℓ.linear (vtx j)) -
              N_B * (∑ i ∈ A, ℓ.linear (vtx i)) := by
              rw [mul_inv_cancel_left₀ hNB_ne, mul_inv_cancel_left₀ hNA_ne]
      have hLower : (N_A * N_B) * (3 / 10 : ℝ) ≤ ∑ i ∈ A, ∑ j ∈ B, (ℓ (vtx j) - ℓ (vtx i)) := by
        have hConst : ∑ _i ∈ A, ∑ _j ∈ B, (3 / 10 : ℝ) = (N_A * N_B) * (3 / 10 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          dsimp only [N_A, N_B]
          ring
        rw [← hConst]
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        exact hSl_ℓ i j (hA0 i hi) (hB1 j hj)
      have hNAB_pos : 0 < N_A * N_B := mul_pos hNA_pos hNB_pos
      nlinarith

    have hV0_fin_ne : V0_fin.Nonempty := by
      rcases hexV0 with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hV1_fin_ne : V1_fin.Nonempty := by
      rcases hexV1 with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hV0_m_ne : V0_m.Nonempty := ⟨i_m, Finset.mem_filter.mpr ⟨hi_m_er, hi_m0⟩⟩
    have hV1_m_ne : V1_m.Nonempty := ⟨j_m, Finset.mem_filter.mpr ⟨hj_m_er, hj_m1⟩⟩

    have hSlope_ξT : ∀ ℓ : R3 →ᵃ[ℝ] ℝ, (ℓ = ℓ_C ∨ ℓ = ℓ_A ∨ ℓ = ℓ_B) →
        3 / 10 ≤ ℓ.linear ξ_T := fun ℓ hℓ =>
      hDoubleSlope V0_fin V1_fin ℓ hV0_fin_ne hV1_fin_ne
        (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ h => (Finset.mem_filter.mp h).2) hℓ

    have hSlope_ξFm : ∀ ℓ : R3 →ᵃ[ℝ] ℝ, (ℓ = ℓ_C ∨ ℓ = ℓ_A ∨ ℓ = ℓ_B) →
        3 / 10 ≤ ℓ.linear ξ_Fm := fun ℓ hℓ =>
      hDoubleSlope V0_m V1_m ℓ hV0_m_ne hV1_m_ne
        (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ h => (Finset.mem_filter.mp h).2) hℓ

    have hb_ξFm_zero : (b_aff m).linear ξ_Fm = 0 := by
      have hN0_ne : (V0_m.card : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr hV0_m_ne))
      have hN1_ne : (V1_m.card : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr hV1_m_ne))
      have hOnEr : ∀ k ∈ Finset.univ.erase m, (b_aff m).linear (vtx k) = -b_aff m 0 := by
        intro k hk
        have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
        have h := hAffDiff (b_aff m) 0 (vtx k)
        rw [sub_zero, hb_vtx m k] at h
        simp only [hkm.symm, ↓reduceIte, zero_sub] at h
        exact h
      dsimp only [ξ_Fm]
      rw [map_sub, map_smul, map_smul, map_sum, map_sum]
      simp only [smul_eq_mul]
      have hSum1 : (∑ j ∈ V1_m, (b_aff m).linear (vtx j)) =
          (V1_m.card : ℝ) * (-b_aff m 0) := by
        calc (∑ j ∈ V1_m, (b_aff m).linear (vtx j))
            = ∑ _j ∈ V1_m, (-b_aff m 0) :=
              Finset.sum_congr rfl fun j hj => hOnEr j (Finset.mem_filter.mp hj).1
          _ = (V1_m.card : ℝ) * (-b_aff m 0) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hSum0 : (∑ i ∈ V0_m, (b_aff m).linear (vtx i)) =
          (V0_m.card : ℝ) * (-b_aff m 0) := by
        calc (∑ i ∈ V0_m, (b_aff m).linear (vtx i))
            = ∑ _i ∈ V0_m, (-b_aff m 0) :=
              Finset.sum_congr rfl fun i hi => hOnEr i (Finset.mem_filter.mp hi).1
          _ = (V0_m.card : ℝ) * (-b_aff m 0) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hSum1, hSum0, inv_mul_cancel_left₀ hN1_ne, inv_mul_cancel_left₀ hN0_ne, sub_self]

    
    have hAffDecomp : ∀ (ℓ₁ ℓ₂ : R3 →ᵃ[ℝ] ℝ) (u w : R3),
        u ∈ F_m → w ∈ F_m → u ≠ w →
        0 < ℓ₁.linear ξ_Fm →
        ℓ₁ u = 0 → ℓ₁ w = 0 → ℓ₂ u = 0 → ℓ₂ w = 0 →
        ∃ lam mu : ℝ, lam = ℓ₂.linear ξ_Fm / ℓ₁.linear ξ_Fm ∧
          ∀ y : R3, ℓ₂ y = lam * ℓ₁ y + mu * b_aff m y := by
      intro ℓ₁ ℓ₂ u w huFm hwFm huw hSl1 h1u h1w h2u h2w
      let d₁ : R3 := w - u
      let d₂ : R3 := ξ_Fm
      let d₃ : R3 := vtx m - u
      let g₁ : R3 := grad3 ℓ₁.linear
      let g_m : R3 := grad3 (b_aff m).linear
      have hbm_u : b_aff m u = 0 := (hFm_props u huFm).2
      have hbm_w : b_aff m w = 0 := (hFm_props w hwFm).2
      have hbm_vm : b_aff m (vtx m) = 1 := by rw [hb_vtx m m]; simp
      have hProd : det3Vec d₁ g₁ g_m * det3Vec d₁ d₂ d₃ =
          dot3 d₁ d₁ * (dot3 g₁ d₂ * dot3 g_m d₃ - dot3 g₁ d₃ * dot3 g_m d₂) -
          dot3 d₁ d₂ * (dot3 g₁ d₁ * dot3 g_m d₃ - dot3 g₁ d₃ * dot3 g_m d₁) +
          dot3 d₁ d₃ * (dot3 g₁ d₁ * dot3 g_m d₂ - dot3 g₁ d₂ * dot3 g_m d₁) := by
        unfold det3Vec
        dsimp only [dot3]
        ring
      have hg1_d1 : dot3 g₁ d₁ = 0 := by
        rw [← hLinDot ℓ₁.linear d₁, hAffDiff, h1w, h1u, sub_self]
      have hgm_d1 : dot3 g_m d₁ = 0 := by
        rw [← hLinDot (b_aff m).linear d₁, hAffDiff, hbm_w, hbm_u, sub_self]
      have hgm_d2 : dot3 g_m d₂ = 0 := by
        rw [← hLinDot (b_aff m).linear d₂]; exact hb_ξFm_zero
      have hgm_d3 : dot3 g_m d₃ = 1 := by
        rw [← hLinDot (b_aff m).linear d₃, hAffDiff, hbm_vm, hbm_u, sub_zero]
      have hg1_d2 : dot3 g₁ d₂ = ℓ₁.linear ξ_Fm := (hLinDot ℓ₁.linear d₂).symm
      rw [hg1_d1, hgm_d1, hgm_d2, hgm_d3, hg1_d2] at hProd
      have hd1_pos : 0 < dot3 d₁ d₁ := by
        by_contra hle
        have hd0 : d₁ 0 = 0 := by dsimp only [dot3] at hle; nlinarith
        have hd1' : d₁ 1 = 0 := by dsimp only [dot3] at hle; nlinarith
        have hd2' : d₁ 2 = 0 := by dsimp only [dot3] at hle; nlinarith
        apply huw
        refine PiLp.ext fun c => ?_
        have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide
        rcases hc with rfl | rfl | rfl
        · dsimp only [d₁] at hd0; rw [PiLp.sub_apply] at hd0; linarith
        · dsimp only [d₁] at hd1'; rw [PiLp.sub_apply] at hd1'; linarith
        · dsimp only [d₁] at hd2'; rw [PiLp.sub_apply] at hd2'; linarith
      have hDet_ne : det3Vec d₁ d₂ d₃ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hProd
        nlinarith [mul_pos hd1_pos hSl1]
      let lam : ℝ := ℓ₂.linear ξ_Fm / ℓ₁.linear ξ_Fm
      let mu : ℝ := ℓ₂ (vtx m) - lam * ℓ₁ (vtx m)
      refine ⟨lam, mu, rfl, fun y => ?_⟩
      let H_lin : R3 →ₗ[ℝ] ℝ := ℓ₂.linear - lam • ℓ₁.linear - mu • (b_aff m).linear
      have hH_eval : ∀ z : R3, H_lin z = ℓ₂.linear z - lam * ℓ₁.linear z - mu * (b_aff m).linear z := by
        intro z
        dsimp only [H_lin]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      have hH1 : H_lin d₁ = 0 := by
        rw [hH_eval, hAffDiff, hAffDiff, hAffDiff, h2w, h2u, h1w, h1u, hbm_w, hbm_u]
        ring
      have hH2 : H_lin d₂ = 0 := by
        rw [hH_eval, hb_ξFm_zero]
        dsimp only [d₂, lam]
        rw [div_mul_cancel₀ _ (ne_of_gt hSl1)]
        ring
      have hH3 : H_lin d₃ = 0 := by
        rw [hH_eval, hAffDiff, hAffDiff, hAffDiff, h2u, h1u, hbm_vm, hbm_u]
        dsimp only [mu]
        ring
      have hCramH := congrArg H_lin (hCramer d₁ d₂ d₃ (y - u))
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul] at hCramH
      simp only [smul_eq_mul, hH1, hH2, hH3, mul_zero, add_zero] at hCramH
      have hHyu : H_lin (y - u) = 0 := by
        rcases mul_eq_zero.mp hCramH.symm with h0 | h0
        · exact False.elim (hDet_ne h0)
        · exact h0
      rw [hH_eval, hAffDiff, hAffDiff, hAffDiff, h2u, h1u, hbm_u] at hHyu
      linarith

    have hPCF_eq : P_C ∩ F_m = {y ∈ F_m | ℓ_C y = 0 ∧ ℓ_A y ≤ 0} := by
      ext y
      constructor
      · rintro ⟨⟨_, hC, hA⟩, hyF⟩; exact ⟨hyF, hC, hA⟩
      · rintro ⟨hyF, hC, hA⟩; exact ⟨⟨(hFm_props y hyF).1, hC, hA⟩, hyF⟩
    have hPAF_eq : P_A ∩ F_m = {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y} := by
      ext y
      constructor
      · rintro ⟨⟨_, hA, hC, hB⟩, hyF⟩; exact ⟨hyF, hA, hC, hB⟩
      · rintro ⟨hyF, hA, hC, hB⟩; exact ⟨⟨(hFm_props y hyF).1, hA, hC, hB⟩, hyF⟩
    have hPBF_eq : P_B ∩ F_m = {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y} := by
      ext y
      constructor
      · rintro ⟨⟨_, hB, hA⟩, hyF⟩; exact ⟨hyF, hB, hA⟩
      · rintro ⟨hyF, hB, hA⟩; exact ⟨⟨(hFm_props y hyF).1, hB, hA⟩, hyF⟩

    have hSlC_pos : 0 < ℓ_C.linear ξ_Fm := by linarith [hSlope_ξFm ℓ_C (Or.inl rfl)]
    have hSlA_pos : 0 < ℓ_A.linear ξ_Fm := by linarith [hSlope_ξFm ℓ_A (Or.inr (Or.inl rfl))]
    have hSlB_pos : 0 < ℓ_B.linear ξ_Fm := by linarith [hSlope_ξFm ℓ_B (Or.inr (Or.inr rfl))]

    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      intro ℓ hℓ_ch b hb_int hℓb u huFm w hwFm hℓu hℓw
      have hOrthoDet : ∀ n p q x y : R3, dot3 n p = 0 → dot3 n q = 0 →
          det3Vec p x q * dot3 n y = det3Vec p y q * dot3 n x := by
        intro n p q x y hnp hnq
        have hId : det3Vec p x q * dot3 n y - det3Vec p y q * dot3 n x =
            dot3 n q * dot3 p (crossR3 x y) - dot3 n p * dot3 q (crossR3 x y) := by
          unfold det3Vec crossR3
          dsimp only [dot3]
          rw [hmk0, hmk1, hmk2]
          ring
        rw [hnp, hnq] at hId
        linarith
      let n_ℓ : R3 := grad3 ℓ.linear
      have hn_ub : dot3 n_ℓ (u - b) = 0 := by
        rw [← hLinDot ℓ.linear (u - b), hAffDiff, hℓu, hℓb, sub_self]
      have hn_wb : dot3 n_ℓ (w - b) = 0 := by
        rw [← hLinDot ℓ.linear (w - b), hAffDiff, hℓw, hℓb, sub_self]
      have hStage1 : det3Vec (u - b) ξ_T (w - b) * ℓ.linear ξ_Fm =
          det3Vec (u - b) ξ_Fm (w - b) * ℓ.linear ξ_T := by
        rw [hLinDot ℓ.linear ξ_Fm, hLinDot ℓ.linear ξ_T]
        exact hOrthoDet n_ℓ (u - b) (w - b) ξ_T ξ_Fm hn_ub hn_wb
      have hShiftDet : det3Vec (u - b) ξ_Fm (w - b) = det3Vec ξ_Fm (b - u) (w - u) := by
        unfold det3Vec
        simp only [PiLp.sub_apply]
        ring
      let g_m : R3 := grad3 (b_aff m).linear
      have hgm_ξ : dot3 g_m ξ_Fm = 0 := by
        rw [← hLinDot (b_aff m).linear ξ_Fm]; exact hb_ξFm_zero
      have hgm_wu : dot3 g_m (w - u) = 0 := by
        rw [← hLinDot (b_aff m).linear (w - u), hAffDiff,
          (hFm_props w hwFm).2, (hFm_props u huFm).2, sub_self]
      have hStage2 := hOrthoDet g_m ξ_Fm (w - u) (b - u) (vtx m - u) hgm_ξ hgm_wu
      have hgm_vmu : dot3 g_m (vtx m - u) = 1 := by
        rw [← hLinDot (b_aff m).linear (vtx m - u), hAffDiff,
          hb_vtx m m, (hFm_props u huFm).2]
        simp
      have hgm_bu : dot3 g_m (b - u) = b_aff m b := by
        rw [← hLinDot (b_aff m).linear (b - u), hAffDiff, (hFm_props u huFm).2, sub_zero]
      have hSwapDet : det3Vec ξ_Fm (vtx m - u) (w - u) = -det3Vec (vtx m - u) ξ_Fm (w - u) := by
        unfold det3Vec; ring
      rw [hgm_vmu, hgm_bu, hSwapDet] at hStage2
      have hMaster : (target_sgn * det3Vec (u - b) ξ_T (w - b)) * ℓ.linear ξ_Fm =
          -((b_aff m b * ℓ.linear ξ_T) * (target_sgn * det3Vec (vtx m - u) ξ_Fm (w - u))) := by
        calc (target_sgn * det3Vec (u - b) ξ_T (w - b)) * ℓ.linear ξ_Fm
            = target_sgn * (det3Vec (u - b) ξ_T (w - b) * ℓ.linear ξ_Fm) := by ring
          _ = target_sgn * (det3Vec (u - b) ξ_Fm (w - b) * ℓ.linear ξ_T) := by rw [hStage1]
          _ = target_sgn * ((det3Vec ξ_Fm (b - u) (w - u) * 1) * ℓ.linear ξ_T) := by
              rw [hShiftDet, mul_one]
          _ = target_sgn * ((-det3Vec (vtx m - u) ξ_Fm (w - u) * b_aff m b) * ℓ.linear ξ_T) := by
              rw [hStage2]
          _ = -((b_aff m b * ℓ.linear ξ_T) * (target_sgn * det3Vec (vtx m - u) ξ_Fm (w - u))) := by
              ring
      have hSl_Fm_pos : 0 < ℓ.linear ξ_Fm := by linarith [hSlope_ξFm ℓ hℓ_ch]
      have hSl_T_pos : 0 < ℓ.linear ξ_T := by linarith [hSlope_ξT ℓ hℓ_ch]
      have hbm_b_pos : 0 < b_aff m b := hb_int_pos b hb_int
      have hCoeff_pos : 0 < b_aff m b * ℓ.linear ξ_T := mul_pos hbm_b_pos hSl_T_pos
      constructor
      · intro hPos
        have hLHS_pos : 0 < (target_sgn * det3Vec (u - b) ξ_T (w - b)) * ℓ.linear ξ_Fm :=
          mul_pos hPos hSl_Fm_pos
        nlinarith
      · intro hNeg
        have hRHS_pos : 0 < -((b_aff m b * ℓ.linear ξ_T) *
            (target_sgn * det3Vec (vtx m - u) ξ_Fm (w - u))) := by nlinarith
        nlinarith

    · 
      have hPA_canon : ∀ u w : R3, u ≠ w →
          segment ℝ u w = {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y} →
          IsCanon (segment ℝ u w) := by
        intro u w huw hSeg
        by_cases hG2 : ∃ y ∈ F_m, ℓ_A y = 0 ∧ ℓ_C y < 0 ∧ 0 ≤ ℓ_B y
        · exact Or.inr (Or.inl ⟨hG2, hSeg⟩)
        · have hu : u ∈ {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y} :=
            hSeg ▸ left_mem_segment ℝ u w
          have hw : w ∈ {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y} :=
            hSeg ▸ right_mem_segment ℝ u w
          have hCu : ℓ_C u = 0 := by
            rcases lt_or_eq_of_le hu.2.2.1 with hlt | heq
            · exact False.elim (hG2 ⟨u, hu.1, hu.2.1, hlt, hu.2.2.2⟩)
            · exact heq
          have hCw : ℓ_C w = 0 := by
            rcases lt_or_eq_of_le hw.2.2.1 with hlt | heq
            · exact False.elim (hG2 ⟨w, hw.1, hw.2.1, hlt, hw.2.2.2⟩)
            · exact heq
          obtain ⟨lam, mu, hlam_eq, hDecomp⟩ :=
            hAffDecomp ℓ_C ℓ_A u w hu.1 hw.1 huw hSlC_pos hCu hCw hu.2.1 hw.2.1
          have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos hSlA_pos hSlC_pos
          have hC2_eq_C1 : {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y} =
              {y ∈ F_m | ℓ_C y = 0 ∧ ℓ_A y ≤ 0} := by
            ext y
            constructor
            · rintro ⟨hyF, hAy, _, _⟩
              have hEq := hDecomp y
              rw [(hFm_props y hyF).2, mul_zero, add_zero, hAy] at hEq
              have hCy : ℓ_C y = 0 := by nlinarith
              exact ⟨hyF, hCy, by linarith⟩
            · rintro ⟨hyF, hCy, _⟩
              have hEq := hDecomp y
              rw [(hFm_props y hyF).2, hCy, mul_zero, mul_zero, add_zero] at hEq
              have hdom := hDom_all y (hFm_props y hyF).1
              exact ⟨hyF, hEq, le_of_eq hCy, by linarith⟩
          exact Or.inl (hSeg.trans hC2_eq_C1)
      intro u w huw hCases
      rcases hCases with hSeg | hSeg | hSeg
      · rw [hPCF_eq] at hSeg
        exact Or.inl hSeg
      · rw [hPAF_eq] at hSeg
        exact hPA_canon u w huw hSeg
      · rw [hPBF_eq] at hSeg
        by_cases hG3 : ∃ y ∈ F_m, ℓ_B y = 0 ∧ 0 < ℓ_A y
        · exact Or.inr (Or.inr ⟨hG3, hSeg⟩)
        · have hu : u ∈ {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y} :=
            hSeg ▸ left_mem_segment ℝ u w
          have hw : w ∈ {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y} :=
            hSeg ▸ right_mem_segment ℝ u w
          have hAu : ℓ_A u = 0 := by
            rcases lt_or_eq_of_le hu.2.2 with hgt | heq
            · exact False.elim (hG3 ⟨u, hu.1, hu.2.1, hgt⟩)
            · exact heq.symm
          have hAw : ℓ_A w = 0 := by
            rcases lt_or_eq_of_le hw.2.2 with hgt | heq
            · exact False.elim (hG3 ⟨w, hw.1, hw.2.1, hgt⟩)
            · exact heq.symm
          obtain ⟨lam, mu, hlam_eq, hDecomp⟩ :=
            hAffDecomp ℓ_A ℓ_B u w hu.1 hw.1 huw hSlA_pos hAu hAw hu.2.1 hw.2.1
          have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos hSlB_pos hSlA_pos
          have hC3_eq_C2 : {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y} =
              {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y} := by
            ext y
            constructor
            · rintro ⟨hyF, hBy, _⟩
              have hEq := hDecomp y
              rw [(hFm_props y hyF).2, mul_zero, add_zero, hBy] at hEq
              have hAy : ℓ_A y = 0 := by nlinarith
              have hdom := hDom_all y (hFm_props y hyF).1
              exact ⟨hyF, hAy, by linarith, le_of_eq hBy.symm⟩
            · rintro ⟨hyF, hAy, _, _⟩
              have hEq := hDecomp y
              rw [(hFm_props y hyF).2, hAy, mul_zero, mul_zero, add_zero] at hEq
              exact ⟨hyF, hEq, le_of_eq hAy.symm⟩
          exact hPA_canon u w huw (hSeg.trans hC3_eq_C2)

    · 
      rintro ⟨y₁, hy₁_PC, hy₁_A⟩ ⟨y₂, hy₂_PA, hy₂_C⟩ ⟨u, w, huw, hsub⟩
      have hu := hsub (left_mem_segment ℝ u w)
      have hw := hsub (right_mem_segment ℝ u w)
      obtain ⟨lam, mu, hlam_eq, hDecomp⟩ :=
        hAffDecomp ℓ_C ℓ_A u w hu.2 hw.2 huw hSlC_pos
          hu.1.1.2.1 hw.1.1.2.1 hu.1.2.2.1 hw.1.2.2.1
      have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos hSlA_pos hSlC_pos
      have hbm1 : 0 ≤ b_aff m y₁ := (hΔ_eq y₁).mp hy₁_PC.1 m
      have hbm2 : 0 ≤ b_aff m y₂ := (hΔ_eq y₂).mp hy₂_PA.1 m
      have hEq1 := hDecomp y₁
      rw [hy₁_PC.2.1, mul_zero, zero_add] at hEq1
      have hmu_neg : mu < 0 := by nlinarith
      have hEq2 := hDecomp y₂
      rw [hy₂_PA.2.1] at hEq2
      nlinarith

    · 
      rintro ⟨y₁, hy₁_PA, hy₁_B⟩ ⟨y₂, hy₂_PB, hy₂_A⟩ ⟨u, w, huw, hsub⟩
      have hu := hsub (left_mem_segment ℝ u w)
      have hw := hsub (right_mem_segment ℝ u w)
      obtain ⟨lam, mu, hlam_eq, hDecomp⟩ :=
        hAffDecomp ℓ_A ℓ_B u w hu.2 hw.2 huw hSlA_pos
          hu.1.1.2.1 hw.1.1.2.1 hu.1.2.2.1 hw.1.2.2.1
      have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos hSlB_pos hSlA_pos
      have hbm1 : 0 ≤ b_aff m y₁ := (hΔ_eq y₁).mp hy₁_PA.1 m
      have hbm2 : 0 ≤ b_aff m y₂ := (hΔ_eq y₂).mp hy₂_PB.1 m
      have hEq1 := hDecomp y₁
      rw [hy₁_PA.2.1, mul_zero, zero_add] at hEq1
      have hmu_pos : 0 < mu := by nlinarith
      have hEq2 := hDecomp y₂
      rw [hy₂_PB.2.1] at hEq2
      nlinarith

    · 
      rintro ⟨y₁, hy₁_PC, hy₁_A⟩ ⟨y₂, hy₂_PB, hy₂_A⟩ ⟨u, w, huw, hsub⟩
      have hu := hsub (left_mem_segment ℝ u w)
      have hw := hsub (right_mem_segment ℝ u w)
      have hAu : ℓ_A u = 0 := le_antisymm hu.1.1.2.2 hu.1.2.2.2
      have hAw : ℓ_A w = 0 := le_antisymm hw.1.1.2.2 hw.1.2.2.2
      obtain ⟨lam, mu, hlam_eq, hDecomp⟩ :=
        hAffDecomp ℓ_C ℓ_A u w hu.2 hw.2 huw hSlC_pos
          hu.1.1.2.1 hw.1.1.2.1 hAu hAw
      have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos hSlA_pos hSlC_pos
      have hbm1 : 0 ≤ b_aff m y₁ := (hΔ_eq y₁).mp hy₁_PC.1 m
      have hbm2 : 0 ≤ b_aff m y₂ := (hΔ_eq y₂).mp hy₂_PB.1 m
      have hEq1 := hDecomp y₁
      rw [hy₁_PC.2.1, mul_zero, zero_add] at hEq1
      have hmu_neg : mu < 0 := by nlinarith
      have hdom2 := hDom_all y₂ hy₂_PB.1
      have hCy2_neg : ℓ_C y₂ < 0 := by linarith [hy₂_PB.2.1]
      have hEq2 := hDecomp y₂
      nlinarith

    · 
      have hNo12 : (∃ y ∈ F_m, ℓ_A y = 0 ∧ ℓ_C y < 0 ∧ 0 ≤ ℓ_B y) →
          ∀ z₁ z₂ : R3, z₁ ≠ z₂ → z₁ ∈ F_m → z₂ ∈ F_m →
          ℓ_C z₁ = 0 → ℓ_C z₂ = 0 → ℓ_A z₁ = 0 → ℓ_A z₂ = 0 → False := by
        rintro ⟨y, hyF, hyA, hyC, _⟩ z₁ z₂ hne hz₁F hz₂F hC1 hC2 hA1 hA2
        obtain ⟨lam, mu, hlam_eq, hDecomp⟩ :=
          hAffDecomp ℓ_C ℓ_A z₁ z₂ hz₁F hz₂F hne hSlC_pos hC1 hC2 hA1 hA2
        have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos hSlA_pos hSlC_pos
        have hEq := hDecomp y
        rw [(hFm_props y hyF).2, mul_zero, add_zero, hyA] at hEq
        nlinarith
      have hNo_AB_G3 : (∃ y ∈ F_m, ℓ_B y = 0 ∧ 0 < ℓ_A y) →
          ∀ z₁ z₂ : R3, z₁ ≠ z₂ → z₁ ∈ F_m → z₂ ∈ F_m →
          ℓ_A z₁ = 0 → ℓ_A z₂ = 0 → ℓ_B z₁ = 0 → ℓ_B z₂ = 0 → False := by
        rintro ⟨y, hyF, hyB, hyA⟩ z₁ z₂ hne hz₁F hz₂F hA1 hA2 hB1 hB2
        obtain ⟨lam, mu, hlam_eq, hDecomp⟩ :=
          hAffDecomp ℓ_A ℓ_B z₁ z₂ hz₁F hz₂F hne hSlA_pos hA1 hA2 hB1 hB2
        have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos hSlB_pos hSlA_pos
        have hEq := hDecomp y
        rw [(hFm_props y hyF).2, mul_zero, add_zero, hyB] at hEq
        nlinarith
      intro S₁ S₂ hS₁ hS₂ ⟨z₁, hz₁, z₂, hz₂, hne⟩
      rcases hS₁ with rfl | ⟨hG2_1, rfl⟩ | ⟨hG3_1, rfl⟩ <;>
        rcases hS₂ with rfl | ⟨hG2_2, rfl⟩ | ⟨hG3_2, rfl⟩
      · rfl
      · exact False.elim (hNo12 hG2_2 z₁ z₂ hne hz₁.1.1 hz₂.1.1
          hz₁.1.2.1 hz₂.1.2.1 hz₁.2.2.1 hz₂.2.2.1)
      · exact False.elim (hNo_AB_G3 hG3_2 z₁ z₂ hne hz₁.1.1 hz₂.1.1
          (le_antisymm hz₁.1.2.2 hz₁.2.2.2) (le_antisymm hz₂.1.2.2 hz₂.2.2.2)
          hz₁.2.2.1 hz₂.2.2.1)
      · exact False.elim (hNo12 hG2_1 z₁ z₂ hne hz₁.1.1 hz₂.1.1
          hz₁.2.2.1 hz₂.2.2.1 hz₁.1.2.1 hz₂.1.2.1)
      · rfl
      · exact False.elim (hNo_AB_G3 hG3_2 z₁ z₂ hne hz₁.1.1 hz₂.1.1
          hz₁.1.2.1 hz₂.1.2.1 hz₁.2.2.1 hz₂.2.2.1)
      · exact False.elim (hNo_AB_G3 hG3_1 z₁ z₂ hne hz₁.1.1 hz₂.1.1
          (le_antisymm hz₁.2.2.2 hz₁.1.2.2) (le_antisymm hz₂.2.2.2 hz₂.1.2.2)
          hz₁.1.2.1 hz₂.1.2.1)
      · exact False.elim (hNo_AB_G3 hG3_1 z₁ z₂ hne hz₁.1.1 hz₂.1.1
          hz₁.2.2.1 hz₂.2.2.1 hz₁.1.2.1 hz₂.1.2.1)
      · rfl

