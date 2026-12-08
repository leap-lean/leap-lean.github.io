import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06
import Submission.ConwayDiagram.SharedPL.Part71

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem clamp_cube_unfold_cone_homeo (hSplitCube : ∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) :
    IsGlobalPLHomeoR3 puncConeFwd puncConeInv ∧
    puncConeFwd '' closedCube3 1 = closedCube3 4 ∧
    puncConeFwd '' plCubeBdry 1 = plCubeBdry 4 ∧
    puncConeFwd (BraidClosure.mkR3 0 0 (-1)) = BraidClosure.mkR3 0 0 (-4) ∧
    puncConeInv (BraidClosure.mkR3 0 0 (-4)) = BraidClosure.mkR3 0 0 (-1) ∧
    (∀ z ∈ plCubeBdry 1, z ∉ plCubeBotPatch →
      (puncConeFwd z) 2 = 4 ∧ |(puncConeFwd z) 0| < 4 ∧ |(puncConeFwd z) 1| < 4) ∧
    (∀ w : R3, puncConeInv w ∈ plCubeEquator ↔ (w 2 = 4 ∧ max (|w 0|) (|w 1|) = 2)) :=
by
  
  
  
  let IsPA : (R3 → ℝ) → Prop := fun f =>
    Continuous f ∧
    ∃ (planes : List (R3 × ℝ)) (pieces : List (R3 × ℝ)),
      ∀ S : Set R3,
        (∀ p ∈ planes, (∀ x ∈ S, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ S, p.2 ≤ inner ℝ p.1 x)) →
        ∃ vc ∈ pieces, ∀ x ∈ S, f x = inner ℝ vc.1 x + vc.2
  have hPA_aff : ∀ (w : R3) (c : ℝ), IsPA (fun x => inner ℝ w x + c) := by
    intro w c
    refine ⟨(continuous_const.inner continuous_id).add continuous_const, [], [(w, c)], ?_⟩
    intro S _
    exact ⟨(w, c), List.mem_singleton.mpr rfl, fun _ _ => rfl⟩
  have hPA_smul : ∀ (a : ℝ) (f : R3 → ℝ), IsPA f → IsPA (fun x => a * f x) := by
    intro a f ⟨hcf, planes, pieces, hf⟩
    refine ⟨continuous_const.mul hcf, planes, pieces.map (fun vc => (a • vc.1, a * vc.2)), ?_⟩
    intro S hS
    obtain ⟨vc, hvc, hEq⟩ := hf S hS
    refine ⟨(a • vc.1, a * vc.2), List.mem_map.mpr ⟨vc, hvc, rfl⟩, ?_⟩
    intro x hx
    dsimp only
    rw [hEq x hx, real_inner_smul_left]
    ring
  have pa_add : ∀ {f g : R3 → ℝ}, IsPA f → IsPA g → IsPA (fun x => f x + g x) := by
    rintro f g ⟨hcf, pl_f, pc_f, hf⟩ ⟨hcg, pl_g, pc_g, hg⟩
    refine ⟨hcf.add hcg, pl_f ++ pl_g,
      pc_f.flatMap (fun u => pc_g.map (fun v => (u.1 + v.1, u.2 + v.2))), ?_⟩
    intro S hS
    obtain ⟨u, hu, hEq_f⟩ := hf S (fun p hp => hS p (List.mem_append_left _ hp))
    obtain ⟨v, hv, hEq_g⟩ := hg S (fun p hp => hS p (List.mem_append_right _ hp))
    refine ⟨(u.1 + v.1, u.2 + v.2),
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
    intro x hx
    dsimp only
    rw [hEq_f x hx, hEq_g x hx, inner_add_left]
    ring
  have pa_sub : ∀ {f g : R3 → ℝ}, IsPA f → IsPA g → IsPA (fun x => f x - g x) := by
    intro f g hf hg
    have hEq : (fun x => f x - g x) = (fun x => f x + (-1 : ℝ) * g x) := by
      funext x; ring
    rw [hEq]
    exact pa_add hf (hPA_smul (-1) g hg)
  have pa_max : ∀ {f g : R3 → ℝ}, IsPA f → IsPA g → IsPA (fun x => max (f x) (g x)) := by
    rintro f g ⟨hcf, pl_f, pc_f, hf⟩ ⟨hcg, pl_g, pc_g, hg⟩
    let cutPlanes : List (R3 × ℝ) :=
      pc_f.flatMap (fun u => pc_g.map (fun v => (u.1 - v.1, v.2 - u.2)))
    refine ⟨hcf.max hcg, (pl_f ++ pl_g) ++ cutPlanes, pc_f ++ pc_g, ?_⟩
    intro S hS
    have hS_fg : ∀ p ∈ pl_f ++ pl_g,
        (∀ x ∈ S, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ S, p.2 ≤ inner ℝ p.1 x) :=
      fun p hp => hS p (List.mem_append_left _ hp)
    obtain ⟨u, hu, hEq_f⟩ := hf S (fun p hp => hS_fg p (List.mem_append_left _ hp))
    obtain ⟨v, hv, hEq_g⟩ := hg S (fun p hp => hS_fg p (List.mem_append_right _ hp))
    have hCutMem : (u.1 - v.1, v.2 - u.2) ∈ (pl_f ++ pl_g) ++ cutPlanes :=
      List.mem_append_right _
        (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩)
    rcases hS (u.1 - v.1, v.2 - u.2) hCutMem with hle | hge
    · refine ⟨v, List.mem_append_right _ hv, ?_⟩
      intro x hx
      dsimp only
      have hsub := hle x hx
      dsimp only at hsub
      rw [inner_sub_left] at hsub
      rw [hEq_f x hx, hEq_g x hx]
      exact max_eq_right (by linarith)
    · refine ⟨u, List.mem_append_left _ hu, ?_⟩
      intro x hx
      dsimp only
      have hsub := hge x hx
      dsimp only at hsub
      rw [inner_sub_left] at hsub
      rw [hEq_f x hx, hEq_g x hx]
      exact max_eq_left (by linarith)
  have pa_min : ∀ {f g : R3 → ℝ}, IsPA f → IsPA g → IsPA (fun x => min (f x) (g x)) := by
    intro f g hf hg
    have hEq : (fun x => min (f x) (g x)) =
        (fun x => (-1 : ℝ) * max ((-1 : ℝ) * f x) ((-1 : ℝ) * g x)) := by
      funext x
      rcases le_total (f x) (g x) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    rw [hEq]
    exact hPA_smul (-1) _ (pa_max (hPA_smul (-1) f hf) (hPA_smul (-1) g hg))
  have hPA_cube : ∀ (R : ℝ), 0 < R → ∀ (f₀ f₁ f₂ : R3 → ℝ),
      IsPA f₀ → IsPA f₁ → IsPA f₂ →
      IsPiecewiseAffineMapOn (closedCube3 R) (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    rintro R hR f₀ f₁ f₂ ⟨hc0, pl0, _, hf0⟩ ⟨hc1, pl1, _, hf1⟩ ⟨hc2, pl2, _, hf2⟩
    have hContVec : Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    obtain ⟨cells, hPart, hSign⟩ := hSplitCube R hR ((pl0 ++ pl1) ++ pl2)
    refine ⟨hContVec.continuousOn, cells, hPart, ?_⟩
    intro H hH
    have hS01 : ∀ p ∈ pl0 ++ pl1,
        (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x) :=
      fun p hp => hSign H hH p (List.mem_append_left _ hp)
    obtain ⟨u0, _, hEq0⟩ := hf0 (polyCellSet H) (fun p hp => hS01 p (List.mem_append_left _ hp))
    obtain ⟨u1, _, hEq1⟩ := hf1 (polyCellSet H) (fun p hp => hS01 p (List.mem_append_right _ hp))
    obtain ⟨u2, _, hEq2⟩ := hf2 (polyCellSet H)
      (fun p hp => hSign H hH p (List.mem_append_right _ hp))
    let L : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => BraidClosure.mkR3 (inner ℝ u0.1 x) (inner ℝ u1.1 x) (inner ℝ u2.1 x)
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp [BraidClosure.mkR3, inner_add_right]
        · simp [BraidClosure.mkR3, inner_add_right]
        · simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r x => by
        ext i
        fin_cases i
        · simp [BraidClosure.mkR3, inner_smul_right]
        · simp [BraidClosure.mkR3, inner_smul_right]
        · simp [BraidClosure.mkR3, inner_smul_right]
    }
    refine ⟨L.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 u0.2 u1.2 u2.2), ?_⟩
    intro x hx
    ext i
    fin_cases i
    · change f₀ x = inner ℝ u0.1 x + u0.2; exact hEq0 x hx
    · change f₁ x = inner ℝ u1.1 x + u1.2; exact hEq1 x hx
    · change f₂ x = inner ℝ u2.1 x + u2.2; exact hEq2 x hx

  have pa_const : ∀ c : ℝ, IsPA (fun _ : R3 => c) := by
    intro c
    have hEq : (fun _ : R3 => c) = (fun x : R3 => inner ℝ (0 : R3) x + c) := by
      funext x
      rw [inner_zero_left, zero_add]
    rw [hEq]
    exact hPA_aff 0 c
  have pa_coord0 : IsPA (fun x : R3 => x 0) := by
    have hEq : (fun x : R3 => x 0) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    rw [hEq]
    exact hPA_aff (BraidClosure.mkR3 1 0 0) 0
  have pa_coord1 : IsPA (fun x : R3 => x 1) := by
    have hEq : (fun x : R3 => x 1) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    rw [hEq]
    exact hPA_aff (BraidClosure.mkR3 0 1 0) 0
  have pa_coord2 : IsPA (fun x : R3 => x 2) := by
    have hEq : (fun x : R3 => x 2) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    rw [hEq]
    exact hPA_aff (BraidClosure.mkR3 0 0 1) 0
  have pa_neg : ∀ {f : R3 → ℝ}, IsPA f → IsPA (fun x => -f x) := by
    intro f hf
    have hEq : (fun x : R3 => -f x) = (fun x : R3 => (-1 : ℝ) * f x) := by
      funext x
      ring
    rw [hEq]
    exact hPA_smul (-1) f hf
  have pa_abs : ∀ {f : R3 → ℝ}, IsPA f → IsPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) (-f x)) := by
      funext x
      exact abs_eq_max_neg
    rw [hEq]
    exact pa_max hf (pa_neg hf)
  have pa_clamp : ∀ {f g : R3 → ℝ}, IsPA f → IsPA g →
      IsPA (fun x => puncClampSym (f x) (g x)) :=
    fun hf hg => pa_max (pa_neg hg) (pa_min hg hf)
  have pa_dead : ∀ {f g : R3 → ℝ}, IsPA f → IsPA g →
      IsPA (fun x => puncDeadzone (f x) (g x)) :=
    fun hf hg => pa_sub hf (pa_clamp hf hg)
  have cont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  
  have pa_fwd_rxy : IsPA (fun z : R3 => max (|z 0|) (|z 1|)) :=
    pa_max (pa_abs pa_coord0) (pa_abs pa_coord1)
  have pa_fwd_r : IsPA (fun z : R3 => max (max (|z 0|) (|z 1|)) (|z 2|)) :=
    pa_max pa_fwd_rxy (pa_abs pa_coord2)
  have pa_fwd_m0 : IsPA (fun z : R3 => max (max (|z 0|) (|z 1|)) (|z 2|) - z 2) :=
    pa_sub pa_fwd_r pa_coord2
  have pa_fwd_b1 : IsPA (fun z : R3 =>
      max 0 (min (1 / 2 * max (max (|z 0|) (|z 1|)) (|z 2|))
        (-z 2 - max (|z 0|) (|z 1|)))) :=
    pa_max (pa_const 0)
      (pa_min (hPA_smul (1 / 2) _ pa_fwd_r) (pa_sub (pa_neg pa_coord2) pa_fwd_rxy))
  have pa_fwd_b2 : IsPA (fun z : R3 =>
      max 0 (min (1 / 4 * max (max (|z 0|) (|z 1|)) (|z 2|))
        (-(1 / 2) * z 2 - max (|z 0|) (|z 1|)))) :=
    pa_max (pa_const 0)
      (pa_min (hPA_smul (1 / 4) _ pa_fwd_r)
        (pa_sub (hPA_smul (-(1 / 2)) _ pa_coord2) pa_fwd_rxy))
  have pa_fwd0 : IsPA (fun z : R3 => (puncConeFwd z) 0) :=
    pa_add
      (pa_add
        (pa_add pa_coord0 (pa_clamp (hPA_smul 2 _ pa_coord0) pa_fwd_m0))
        (pa_clamp (hPA_smul 5 _ pa_coord0) (hPA_smul 5 _ pa_fwd_b1)))
      (pa_clamp (hPA_smul 8 _ pa_coord0) (hPA_smul 8 _ pa_fwd_b2))
  have pa_fwd1 : IsPA (fun z : R3 => (puncConeFwd z) 1) :=
    pa_add
      (pa_add
        (pa_add pa_coord1 (pa_clamp (hPA_smul 2 _ pa_coord1) pa_fwd_m0))
        (pa_clamp (hPA_smul 5 _ pa_coord1) (hPA_smul 5 _ pa_fwd_b1)))
      (pa_clamp (hPA_smul 8 _ pa_coord1) (hPA_smul 8 _ pa_fwd_b2))
  have pa_fwd2 : IsPA (fun z : R3 => (puncConeFwd z) 2) :=
    pa_sub (hPA_smul 4 _ pa_fwd_r) (hPA_smul 32 _ pa_fwd_b2)

  
  have pa_inv_Wxy : IsPA (fun w : R3 => max (|w 0|) (|w 1|)) :=
    pa_max (pa_abs pa_coord0) (pa_abs pa_coord1)
  have pa_inv_W : IsPA (fun w : R3 => max (max (|w 0|) (|w 1|)) (|w 2|)) :=
    pa_max pa_inv_Wxy (pa_abs pa_coord2)
  have pa_inv_r : IsPA (fun w : R3 => 1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|)) :=
    hPA_smul (1 / 4) _ pa_inv_W
  have pa_inv_t0 : IsPA (fun w : R3 =>
      1 / 32 * (max (max (|w 0|) (|w 1|)) (|w 2|) - w 2)) :=
    hPA_smul (1 / 32) _ (pa_sub pa_inv_W pa_coord2)
  have pa_inv_d : IsPA (fun w : R3 => max 0 (w 2 - max (|w 0|) (|w 1|))) :=
    pa_max (pa_const 0) (pa_sub pa_coord2 pa_inv_Wxy)
  have pa_inv_d1 : IsPA (fun w : R3 =>
      min (1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|)) (max 0 (w 2 - max (|w 0|) (|w 1|)))) :=
    pa_min pa_inv_r pa_inv_d
  have pa_inv_d2 : IsPA (fun w : R3 =>
      max 0 (min (2 * (1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|)))
        (max 0 (w 2 - max (|w 0|) (|w 1|)) - 1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|)))) :=
    pa_max (pa_const 0) (pa_min (hPA_smul 2 _ pa_inv_r) (pa_sub pa_inv_d pa_inv_r))
  have pa_inv_T1 : IsPA (fun w : R3 =>
      5 / 6 * (1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|) -
        min (1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|)) (max 0 (w 2 - max (|w 0|) (|w 1|))))) :=
    hPA_smul (5 / 6) _ (pa_sub pa_inv_r pa_inv_d1)
  have pa_inv_T2 : IsPA (fun w : R3 =>
      2 * (1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|)) -
        max 0 (min (2 * (1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|)))
          (max 0 (w 2 - max (|w 0|) (|w 1|)) - 1 / 4 * max (max (|w 0|) (|w 1|)) (|w 2|)))) :=
    pa_sub (hPA_smul 2 _ pa_inv_r) pa_inv_d2
  have pa_inv0 : IsPA (fun w : R3 => (puncConeInv w) 0) :=
    pa_add
      (pa_add
        (pa_add (hPA_smul (1 / 16) _ pa_coord0)
          (pa_dead (hPA_smul (1 / 16) _ pa_coord0) pa_inv_t0))
        (pa_dead (hPA_smul (5 / 24) _ pa_coord0) pa_inv_T1))
      (pa_dead (hPA_smul (2 / 3) _ (pa_clamp pa_coord0 (hPA_smul 3 _ pa_inv_r))) pa_inv_T2)
  have pa_inv1 : IsPA (fun w : R3 => (puncConeInv w) 1) :=
    pa_add
      (pa_add
        (pa_add (hPA_smul (1 / 16) _ pa_coord1)
          (pa_dead (hPA_smul (1 / 16) _ pa_coord1) pa_inv_t0))
        (pa_dead (hPA_smul (5 / 24) _ pa_coord1) pa_inv_T1))
      (pa_dead (hPA_smul (2 / 3) _ (pa_clamp pa_coord1 (hPA_smul 3 _ pa_inv_r))) pa_inv_T2)
  have pa_inv2 : IsPA (fun w : R3 => (puncConeInv w) 2) :=
    pa_sub pa_inv_d2 pa_inv_r

  have hContFwd : Continuous puncConeFwd :=
    cont_mkR3 pa_fwd0.1 pa_fwd1.1 pa_fwd2.1
  have hContInv : Continuous puncConeInv :=
    cont_mkR3 pa_inv0.1 pa_inv1.1 pa_inv2.1
  have hPA_both : ∀ R : ℝ, 0 < R →
      IsPiecewiseAffineMapOn (closedCube3 R) puncConeFwd ∧
      IsPiecewiseAffineMapOn (closedCube3 R) puncConeInv :=
    fun R hR => ⟨hPA_cube R hR _ _ _ pa_fwd0 pa_fwd1 pa_fwd2,
      hPA_cube R hR _ _ _ pa_inv0 pa_inv1 pa_inv2⟩

  
  
  
  have clamp_zero_right : ∀ t : ℝ, puncClampSym t 0 = 0 := by
    intro t
    unfold puncClampSym
    rw [neg_zero, max_eq_left (min_le_left 0 t)]
  have dead_zero_right : ∀ s : ℝ, puncDeadzone s 0 = s := by
    intro s
    unfold puncDeadzone
    rw [clamp_zero_right, sub_zero]
  have abs_clamp_le : ∀ (t m : ℝ), 0 ≤ m → |puncClampSym t m| ≤ m := by
    intro t m hm
    unfold puncClampSym
    exact abs_le.mpr ⟨le_max_left (-m) (min m t), max_le (by linarith) (min_le_left m t)⟩
  have clamp_of_abs_le : ∀ (t m : ℝ), |t| ≤ m → puncClampSym t m = t := by
    intro t m ht
    rcases abs_le.mp ht with ⟨hlo, hhi⟩
    unfold puncClampSym
    rw [min_eq_right hhi, max_eq_right hlo]
  have dead_of_abs_le : ∀ (s m : ℝ), |s| ≤ m → puncDeadzone s m = 0 := by
    intro s m hs
    unfold puncDeadzone
    rw [clamp_of_abs_le s m hs, sub_self]
  have clamp_nonneg : ∀ (t m : ℝ), 0 ≤ t → 0 ≤ m → puncClampSym t m = min m t := by
    intro t m ht hm
    unfold puncClampSym
    exact max_eq_right (le_trans (by linarith) (le_min hm ht))
  have dead_nonneg : ∀ (s m : ℝ), 0 ≤ s → 0 ≤ m → puncDeadzone s m = max 0 (s - m) := by
    intro s m hs hm
    unfold puncDeadzone
    rw [clamp_nonneg s m hs hm]
    rcases le_total m s with hms | hsm
    · rw [min_eq_left hms, max_eq_right (by linarith)]
    · rw [min_eq_right hsm, sub_self, max_eq_left (by linarith)]
  have clamp_odd : ∀ (t m : ℝ), 0 ≤ m → puncClampSym (-t) m = -puncClampSym t m := by
    intro t m hm
    unfold puncClampSym
    rcases le_total t (-m) with h1 | h1
    · rw [min_eq_left (by linarith : m ≤ -t), max_eq_right (by linarith : -m ≤ m),
          min_eq_right (by linarith : t ≤ m), max_eq_left h1, neg_neg]
    · rcases le_total t m with h2 | h2
      · rw [min_eq_right (by linarith : -t ≤ m), max_eq_right (by linarith : -m ≤ -t),
            min_eq_right h2, max_eq_right h1]
      · rw [min_eq_right (by linarith : -t ≤ m), max_eq_left (by linarith : -t ≤ -m),
            min_eq_left h2, max_eq_right (by linarith : -m ≤ m)]
  have dead_odd : ∀ (s m : ℝ), 0 ≤ m → puncDeadzone (-s) m = -puncDeadzone s m := by
    intro s m hm
    unfold puncDeadzone
    rw [clamp_odd s m hm]
    ring
  have clamp_mono : ∀ m : ℝ, Monotone (fun t => puncClampSym t m) := by
    intro m a b hab
    exact max_le_max_left (-m) (min_le_min_left m hab)
  have dead_eq_min_max : ∀ (s m : ℝ), 0 ≤ m → puncDeadzone s m = min (s + m) (max 0 (s - m)) := by
    intro s m hm
    unfold puncDeadzone puncClampSym
    rcases le_total s (-m) with h1 | h1
    · rw [min_eq_right (by linarith : s ≤ m), max_eq_left h1,
          max_eq_left (by linarith : s - m ≤ 0), min_eq_left (by linarith : s + m ≤ 0)]
      ring
    · rcases le_total s m with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, sub_self,
            max_eq_left (by linarith : s - m ≤ 0), min_eq_right (by linarith : 0 ≤ s + m)]
      · rw [min_eq_left h2, max_eq_right (by linarith : -m ≤ m),
            max_eq_right (by linarith : 0 ≤ s - m), min_eq_right (by linarith : s - m ≤ s + m)]
  have dead_mono : ∀ m : ℝ, 0 ≤ m → Monotone (fun s => puncDeadzone s m) := by
    intro m hm a b hab
    dsimp only
    rw [dead_eq_min_max a m hm, dead_eq_min_max b m hm]
    exact min_le_min (by linarith) (max_le_max le_rfl (by linarith))

  have odd_mono_max_abs : ∀ {f : ℝ → ℝ},
      (∀ x : ℝ, f (-x) = -f x) → Monotone f →
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
      (∀ a b : ℝ, max (|f a|) (|f b|) = f (max (|a|) (|b|))) := by
    intro f hodd hmono
    have hf0 : f 0 = 0 := by
      have h := hodd 0
      rw [neg_zero] at h
      linarith
    have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
      intro x hx
      rw [← hf0]
      exact hmono hx
    have habs : ∀ x : ℝ, |f x| = f (|x|) := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, abs_of_nonneg (hnn x hx)]
      · have hfx_le : f x ≤ 0 := by
          have h := hnn (-x) (by linarith)
          rw [hodd x] at h
          linarith
        rw [abs_of_nonpos hx, abs_of_nonpos hfx_le, hodd x]
    exact ⟨hnn, fun a b => by rw [habs a, habs b, ← hmono.map_max]⟩

  have odd_inv_of_nonneg : ∀ {f g : ℝ → ℝ} {M : ℝ},
      (∀ x : ℝ, f (-x) = -f x) →
      (∀ y : ℝ, g (-y) = -g y) →
      (∀ x : ℝ, 0 ≤ x → x ≤ M → g (f x) = x) →
      ∀ x : ℝ, |x| ≤ M → g (f x) = x := by
    intro f g M hf hg hpos x hx
    rcases le_total 0 x with hx0 | hx0
    · exact hpos x hx0 (le_trans (le_abs_self x) hx)
    · have h1 := hpos (-x) (by linarith) (le_trans (neg_le_abs x) hx)
      rw [hf x, hg (f x)] at h1
      linarith

  have max0_min_eq_zero : ∀ a b : ℝ, b ≤ 0 → max 0 (min a b) = 0 :=
    fun a b hb => max_eq_left (le_trans (min_le_right a b) hb)
  have max0_min_eq_right : ∀ a b : ℝ, 0 ≤ b → b ≤ a → max 0 (min a b) = b :=
    fun a b hb0 hba => by rw [min_eq_right hba, max_eq_right hb0]
  have max0_min_eq_left : ∀ a b : ℝ, 0 ≤ a → a ≤ b → max 0 (min a b) = a :=
    fun a b ha0 hab => by rw [min_eq_left hab, max_eq_right ha0]

  
  let phiFwd : ℝ → ℝ → ℝ → ℝ → ℝ := fun m0 b1 b2 x =>
    x + puncClampSym (2 * x) m0 + puncClampSym (5 * x) (5 * b1) +
      puncClampSym (8 * x) (8 * b2)
  let phiInv : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun r t0 T1 T2 y =>
    1 / 16 * y + puncDeadzone (1 / 16 * y) t0 +
      puncDeadzone (5 / 24 * y) T1 + puncDeadzone (2 / 3 * puncClampSym y (3 * r)) T2

  have phiFwd_odd : ∀ m0 b1 b2 : ℝ, 0 ≤ m0 → 0 ≤ b1 → 0 ≤ b2 →
      ∀ x : ℝ, phiFwd m0 b1 b2 (-x) = -phiFwd m0 b1 b2 x := by
    intro m0 b1 b2 hm0 hb1 hb2 x
    dsimp only [phiFwd]
    rw [show 2 * -x = -(2 * x) by ring, show 5 * -x = -(5 * x) by ring,
        show 8 * -x = -(8 * x) by ring,
        clamp_odd (2 * x) m0 hm0,
        clamp_odd (5 * x) (5 * b1) (by linarith),
        clamp_odd (8 * x) (8 * b2) (by linarith)]
    ring
  have phiFwd_mono : ∀ m0 b1 b2 : ℝ, Monotone (phiFwd m0 b1 b2) := by
    intro m0 b1 b2 a b hab
    dsimp only [phiFwd]
    have h2 : puncClampSym (2 * a) m0 ≤ puncClampSym (2 * b) m0 :=
      clamp_mono m0 (by linarith)
    have h5 : puncClampSym (5 * a) (5 * b1) ≤ puncClampSym (5 * b) (5 * b1) :=
      clamp_mono (5 * b1) (by linarith)
    have h8 : puncClampSym (8 * a) (8 * b2) ≤ puncClampSym (8 * b) (8 * b2) :=
      clamp_mono (8 * b2) (by linarith)
    linarith

  have phiInv_odd : ∀ r t0 T1 T2 : ℝ, 0 ≤ r → 0 ≤ t0 → 0 ≤ T1 → 0 ≤ T2 →
      ∀ y : ℝ, phiInv r t0 T1 T2 (-y) = -phiInv r t0 T1 T2 y := by
    intro r t0 T1 T2 hr ht0 hT1 hT2 y
    dsimp only [phiInv]
    rw [show 1 / 16 * -y = -(1 / 16 * y) by ring,
        show 5 / 24 * -y = -(5 / 24 * y) by ring,
        clamp_odd y (3 * r) (by linarith),
        show 2 / 3 * -puncClampSym y (3 * r) = -(2 / 3 * puncClampSym y (3 * r)) by ring,
        dead_odd (1 / 16 * y) t0 ht0,
        dead_odd (5 / 24 * y) T1 hT1,
        dead_odd (2 / 3 * puncClampSym y (3 * r)) T2 hT2]
    ring
  have phiInv_mono : ∀ r t0 T1 T2 : ℝ, 0 ≤ t0 → 0 ≤ T1 → 0 ≤ T2 →
      Monotone (phiInv r t0 T1 T2) := by
    intro r t0 T1 T2 ht0 hT1 hT2 a b hab
    dsimp only [phiInv]
    have h1 : puncDeadzone (1 / 16 * a) t0 ≤ puncDeadzone (1 / 16 * b) t0 :=
      dead_mono t0 ht0 (by linarith)
    have h2 : puncDeadzone (5 / 24 * a) T1 ≤ puncDeadzone (5 / 24 * b) T1 :=
      dead_mono T1 hT1 (by linarith)
    have hc : puncClampSym a (3 * r) ≤ puncClampSym b (3 * r) := clamp_mono (3 * r) hab
    have h3 : puncDeadzone (2 / 3 * puncClampSym a (3 * r)) T2 ≤
        puncDeadzone (2 / 3 * puncClampSym b (3 * r)) T2 :=
      dead_mono T2 hT2 (by linarith)
    linarith

  
  have hPhiFwd1 : ∀ x : ℝ, phiFwd 0 0 0 x = x := by
    intro x
    dsimp only [phiFwd]
    simp only [mul_zero, clamp_zero_right]
    ring
  have hPhiFwd2 : ∀ (m0 x : ℝ), 0 ≤ m0 → 0 ≤ x →
      phiFwd m0 0 0 x = x + min m0 (2 * x) := by
    intro m0 x hm0 hx
    dsimp only [phiFwd]
    rw [clamp_nonneg (2 * x) m0 (by linarith) hm0]
    simp only [mul_zero, clamp_zero_right]
    ring
  have hPhiFwd3 : ∀ (r b1 x : ℝ), 0 ≤ b1 → 0 ≤ x → x ≤ r →
      phiFwd (2 * r) b1 0 x = 3 * x + min (5 * b1) (5 * x) := by
    intro r b1 x hb1 hx hxr
    dsimp only [phiFwd]
    have hc2 : puncClampSym (2 * x) (2 * r) = 2 * x :=
      clamp_of_abs_le (2 * x) (2 * r) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [hc2, clamp_nonneg (5 * x) (5 * b1) (by linarith) (by linarith)]
    simp only [mul_zero, clamp_zero_right]
    ring
  have hPhiFwd4 : ∀ (r b2 x : ℝ), 0 ≤ b2 → 0 ≤ x → x ≤ 1 / 2 * r →
      phiFwd (2 * r) (1 / 2 * r) b2 x = 8 * x + min (8 * b2) (8 * x) := by
    intro r b2 x hb2 hx hxr
    dsimp only [phiFwd]
    have hc2 : puncClampSym (2 * x) (2 * r) = 2 * x :=
      clamp_of_abs_le (2 * x) (2 * r) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hc5 : puncClampSym (5 * x) (5 * (1 / 2 * r)) = 5 * x :=
      clamp_of_abs_le (5 * x) (5 * (1 / 2 * r)) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [hc2, hc5, clamp_nonneg (8 * x) (8 * b2) (by linarith) (by linarith)]
    ring
  have hPhiFwd5 : ∀ (r x : ℝ), 0 ≤ x → x ≤ 1 / 4 * r →
      phiFwd (2 * r) (1 / 2 * r) (1 / 4 * r) x = 16 * x := by
    intro r x hx hxr
    have hr0 : 0 ≤ r := by linarith
    rw [hPhiFwd4 r (1 / 4 * r) x (by linarith) hx (by linarith),
        min_eq_right (by linarith : 8 * x ≤ 8 * (1 / 4 * r))]
    ring

  have hPhiInv1 : ∀ (r y : ℝ), 0 ≤ y → y ≤ 3 * r →
      phiInv r 0 0 0 y = y := by
    intro r y hy hy3
    dsimp only [phiInv]
    have hc : puncClampSym y (3 * r) = y :=
      clamp_of_abs_le y (3 * r) (by rw [abs_of_nonneg hy]; exact hy3)
    rw [hc, dead_zero_right, dead_zero_right, dead_zero_right]
    ring
  have hPhiInv2 : ∀ (r T2 y : ℝ), 0 ≤ T2 → 0 ≤ y → y ≤ 3 * r →
      phiInv r 0 0 T2 y = 1 / 3 * y + max 0 (2 / 3 * y - T2) := by
    intro r T2 y hT2 hy hy3
    dsimp only [phiInv]
    have hc : puncClampSym y (3 * r) = y :=
      clamp_of_abs_le y (3 * r) (by rw [abs_of_nonneg hy]; exact hy3)
    rw [hc, dead_zero_right, dead_zero_right, dead_nonneg (2 / 3 * y) T2 (by linarith) hT2]
    ring
  have hPhiInv3 : ∀ (r T1 y : ℝ), 0 ≤ r → 0 ≤ T1 → 0 ≤ y →
      phiInv r 0 T1 (2 * r) y = 1 / 8 * y + max 0 (5 / 24 * y - T1) := by
    intro r T1 y hr hT1 hy
    dsimp only [phiInv]
    have hd4 : puncDeadzone (2 / 3 * puncClampSym y (3 * r)) (2 * r) = 0 := by
      apply dead_of_abs_le
      have hcle := abs_clamp_le y (3 * r) (by linarith)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      linarith
    rw [dead_zero_right, dead_nonneg (5 / 24 * y) T1 (by linarith) hT1, hd4]
    ring
  have hPhiInv4 : ∀ (r t0 y : ℝ), 0 ≤ r → 0 ≤ t0 → 0 ≤ y → y ≤ 4 * r →
      phiInv r t0 (5 / 6 * r) (2 * r) y = 1 / 16 * y + max 0 (1 / 16 * y - t0) := by
    intro r t0 y hr ht0 hy hy4
    dsimp only [phiInv]
    have hd3 : puncDeadzone (5 / 24 * y) (5 / 6 * r) = 0 :=
      dead_of_abs_le _ _ (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hd4 : puncDeadzone (2 / 3 * puncClampSym y (3 * r)) (2 * r) = 0 := by
      apply dead_of_abs_le
      have hcle := abs_clamp_le y (3 * r) (by linarith)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      linarith
    rw [dead_nonneg (1 / 16 * y) t0 (by linarith) ht0, hd3, hd4]
    ring
  have hPhiInv5 : ∀ (r y : ℝ), 0 ≤ r → 0 ≤ y → y ≤ 4 * r →
      phiInv r (1 / 4 * r) (5 / 6 * r) (2 * r) y = 1 / 16 * y := by
    intro r y hr hy hy4
    rw [hPhiInv4 r (1 / 4 * r) y hr (by linarith) hy hy4,
        max_eq_left (by linarith : 1 / 16 * y - 1 / 4 * r ≤ 0)]
    ring

  have hFwdProj : ∀ z : R3,
      let r_xy : ℝ := max (|z 0|) (|z 1|)
      let r : ℝ := max r_xy (|z 2|)
      let m0 : ℝ := r - z 2
      let b1 : ℝ := max 0 (min (1 / 2 * r) (-z 2 - r_xy))
      let b2 : ℝ := max 0 (min (1 / 4 * r) (-(1 / 2) * z 2 - r_xy))
      (puncConeFwd z) 0 = phiFwd m0 b1 b2 (z 0) ∧
      (puncConeFwd z) 1 = phiFwd m0 b1 b2 (z 1) ∧
      (puncConeFwd z) 2 = 4 * r - 32 * b2 :=
    fun _ => ⟨rfl, rfl, rfl⟩
  have hInvProj : ∀ w : R3,
      let W_xy : ℝ := max (|w 0|) (|w 1|)
      let W : ℝ := max W_xy (|w 2|)
      let r : ℝ := 1 / 4 * W
      let t0 : ℝ := 1 / 32 * (W - w 2)
      let d : ℝ := max 0 (w 2 - W_xy)
      let d1 : ℝ := min r d
      let d2 : ℝ := max 0 (min (2 * r) (d - r))
      let T1 : ℝ := 5 / 6 * (r - d1)
      let T2 : ℝ := 2 * r - d2
      (puncConeInv w) 0 = phiInv r t0 T1 T2 (w 0) ∧
      (puncConeInv w) 1 = phiInv r t0 T1 T2 (w 1) ∧
      (puncConeInv w) 2 = d2 - r :=
    fun _ => ⟨rfl, rfl, rfl⟩

  
  
  
  have hBotFwd : puncConeFwd (BraidClosure.mkR3 0 0 (-1)) = BraidClosure.mkR3 0 0 (-4) := by
    ext i
    fin_cases i
    · simp [puncConeFwd, puncClampSym, BraidClosure.mkR3]
    · simp [puncConeFwd, puncClampSym, BraidClosure.mkR3]
    · simp [puncConeFwd, puncClampSym, BraidClosure.mkR3]; norm_num
  have hBotInv : puncConeInv (BraidClosure.mkR3 0 0 (-4)) = BraidClosure.mkR3 0 0 (-1) := by
    ext i
    fin_cases i
    · simp [puncConeInv, puncDeadzone, puncClampSym, BraidClosure.mkR3]; norm_num
    · simp [puncConeInv, puncDeadzone, puncClampSym, BraidClosure.mkR3]; norm_num
    · simp [puncConeInv, puncDeadzone, puncClampSym, BraidClosure.mkR3]

  have hPuncBdry : ∀ z ∈ plCubeBdry 1, z ∉ plCubeBotPatch →
      (puncConeFwd z) 2 = 4 ∧ |(puncConeFwd z) 0| < 4 ∧ |(puncConeFwd z) 1| < 4 := by
    intro z ⟨hz_closed, hz_not_open⟩ hz_not_bot
    have hz0 : |z 0| ≤ 1 := hz_closed 0
    have hz1 : |z 1| ≤ 1 := hz_closed 1
    have hz2 : |z 2| ≤ 1 := hz_closed 2
    rcases abs_le.mp hz2 with ⟨hz2_lo, hz2_hi⟩
    set r_xy : ℝ := max (|z 0|) (|z 1|)
    set r : ℝ := max r_xy (|z 2|)
    set m0 : ℝ := r - z 2
    set b1 : ℝ := max 0 (min (1 / 2 * r) (-z 2 - r_xy))
    set b2 : ℝ := max 0 (min (1 / 4 * r) (-(1 / 2) * z 2 - r_xy))
    obtain ⟨hw0, hw1, hw2⟩ := hFwdProj z
    change (puncConeFwd z) 0 = phiFwd m0 b1 b2 (z 0) at hw0
    change (puncConeFwd z) 1 = phiFwd m0 b1 b2 (z 1) at hw1
    change (puncConeFwd z) 2 = 4 * r - 32 * b2 at hw2
    have hrxy_nn : 0 ≤ r_xy := le_trans (abs_nonneg _) (le_max_left _ _)
    have hrxy_le1 : r_xy ≤ 1 := max_le hz0 hz1
    have hr_le1 : r ≤ 1 := max_le hrxy_le1 hz2
    have hr_eq1 : r = 1 := by
      rcases lt_or_eq_of_le hr_le1 with hlt | heq
      · exfalso
        apply hz_not_open
        intro i
        fin_cases i
        · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt
        · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt
        · exact lt_of_le_of_lt (le_max_right _ _) hlt
      · exact heq
    rcases eq_or_lt_of_le hz2_lo with hz2_eq | hz2_gt
    · 
      have hz2_val : z 2 = -1 := hz2_eq.symm
      have hrxy_gt : 1 / 2 < r_xy := by
        by_contra hle
        have hle' : r_xy ≤ 1 / 2 := not_lt.mp hle
        exact hz_not_bot ⟨hz2_val,
          le_trans (le_max_left _ _) hle',
          le_trans (le_max_right _ _) hle'⟩
      have hb2_0 : b2 = 0 := by
        dsimp only [b2]; exact max0_min_eq_zero _ _ (by linarith)
      have hb1_eq : b1 = 1 - r_xy := by
        dsimp only [b1]
        rw [max0_min_eq_right _ _ (by linarith) (by linarith)]
        linarith
      have hm0_eq : m0 = 2 := by dsimp only [m0]; linarith
      have hcoord_lt : ∀ t : ℝ, |t| ≤ r_xy → |phiFwd m0 b1 b2 t| < 4 := by
        intro t ht
        dsimp only [phiFwd]
        rw [hm0_eq, hb1_eq, hb2_0, mul_zero, clamp_zero_right, add_zero]
        have hc2 : puncClampSym (2 * t) 2 = 2 * t :=
          clamp_of_abs_le (2 * t) 2 (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)
        rw [hc2, show t + 2 * t = 3 * t by ring]
        have hcle := abs_clamp_le (5 * t) (5 * (1 - r_xy)) (by linarith)
        have h3t : |3 * t| ≤ 3 * r_xy := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
          linarith
        calc |3 * t + puncClampSym (5 * t) (5 * (1 - r_xy))|
            ≤ |3 * t| + |puncClampSym (5 * t) (5 * (1 - r_xy))| := abs_add_le _ _
          _ ≤ 3 * r_xy + 5 * (1 - r_xy) := add_le_add h3t hcle
          _ < 4 := by linarith
      refine ⟨by rw [hw2, hr_eq1, hb2_0]; ring, ?_, ?_⟩
      · rw [hw0]; exact hcoord_lt (z 0) (le_max_left _ _)
      · rw [hw1]; exact hcoord_lt (z 1) (le_max_right _ _)
    · 
      have hneg_le : -z 2 - r_xy ≤ 0 ∧ -(1 / 2) * z 2 - r_xy ≤ 0 := by
        rcases max_choice r_xy (|z 2|) with hch | hch
        · have hrxy1 : r_xy = 1 := hch.symm.trans hr_eq1
          exact ⟨by linarith, by linarith⟩
        · have habs1 : |z 2| = 1 := hch.symm.trans hr_eq1
          have hz2_1 : z 2 = 1 := by
            rcases le_or_gt 0 (z 2) with hnn | hneg
            · rw [abs_of_nonneg hnn] at habs1; exact habs1
            · rw [abs_of_neg hneg] at habs1; linarith
          exact ⟨by linarith, by linarith⟩
      have hb1_0 : b1 = 0 := by
        dsimp only [b1]; exact max0_min_eq_zero _ _ hneg_le.1
      have hb2_0 : b2 = 0 := by
        dsimp only [b2]; exact max0_min_eq_zero _ _ hneg_le.2
      have hm0_nn : 0 ≤ m0 := by dsimp only [m0]; linarith
      have hcoord_lt : ∀ t : ℝ, |t| ≤ 1 → |phiFwd m0 b1 b2 t| < 4 := by
        intro t ht
        dsimp only [phiFwd]
        rw [hb1_0, hb2_0, mul_zero, mul_zero, clamp_zero_right, clamp_zero_right, add_zero, add_zero]
        have hcle := abs_clamp_le (2 * t) m0 hm0_nn
        calc |t + puncClampSym (2 * t) m0|
            ≤ |t| + |puncClampSym (2 * t) m0| := abs_add_le _ _
          _ ≤ 1 + m0 := add_le_add ht hcle
          _ = 2 - z 2 := by dsimp only [m0]; linarith
          _ < 4 := by linarith
      refine ⟨by rw [hw2, hr_eq1, hb2_0]; ring, ?_, ?_⟩
      · rw [hw0]; exact hcoord_lt (z 0) hz0
      · rw [hw1]; exact hcoord_lt (z 1) hz1

  
  
  
  let infNorm : R3 → ℝ := fun x => max (max (|x 0|) (|x 1|)) (|x 2|)

  have hLeftInv_and_Norm :
      (∀ z : R3, puncConeInv (puncConeFwd z) = z) ∧
      (∀ z : R3, infNorm (puncConeFwd z) = 4 * infNorm z) := by
    have hBoth : ∀ z : R3,
        puncConeInv (puncConeFwd z) = z ∧ infNorm (puncConeFwd z) = 4 * infNorm z := by
      intro z
      set r_xy : ℝ := max (|z 0|) (|z 1|)
      set r : ℝ := max r_xy (|z 2|)
      set m0 : ℝ := r - z 2
      set b1 : ℝ := max 0 (min (1 / 2 * r) (-z 2 - r_xy))
      set b2 : ℝ := max 0 (min (1 / 4 * r) (-(1 / 2) * z 2 - r_xy))
      set w : R3 := puncConeFwd z
      obtain ⟨hw0, hw1, hw2⟩ := hFwdProj z
      change w 0 = phiFwd m0 b1 b2 (z 0) at hw0
      change w 1 = phiFwd m0 b1 b2 (z 1) at hw1
      change w 2 = 4 * r - 32 * b2 at hw2
      have hrxy_nn : 0 ≤ r_xy := le_trans (abs_nonneg _) (le_max_left _ _)
      have hrxy_le : r_xy ≤ r := le_max_left _ _
      have hz2_abs : |z 2| ≤ r := le_max_right _ _
      rcases abs_le.mp hz2_abs with ⟨hz2_lo, hz2_hi⟩
      have hr_nn : 0 ≤ r := le_trans hrxy_nn hrxy_le
      have hm0_nn : 0 ≤ m0 := by dsimp only [m0]; linarith
      have hb1_nn : 0 ≤ b1 := le_max_left _ _
      have hb2_nn : 0 ≤ b2 := le_max_left _ _
      obtain ⟨hFwd_nn, hFwd_max⟩ :=
        odd_mono_max_abs (phiFwd_odd m0 b1 b2 hm0_nn hb1_nn hb2_nn) (phiFwd_mono m0 b1 b2)
      set W_xy : ℝ := max (|w 0|) (|w 1|)
      have hWxy_eq : W_xy = phiFwd m0 b1 b2 r_xy := by
        dsimp only [W_xy, r_xy]
        rw [hw0, hw1, hFwd_max]
      set W : ℝ := max W_xy (|w 2|)
      set r' : ℝ := 1 / 4 * W
      set t0 : ℝ := 1 / 32 * (W - w 2)
      set d : ℝ := max 0 (w 2 - W_xy)
      set d1 : ℝ := min r' d
      set d2 : ℝ := max 0 (min (2 * r') (d - r'))
      set T1 : ℝ := 5 / 6 * (r' - d1)
      set T2 : ℝ := 2 * r' - d2
      obtain ⟨hz0', hz1', hz2'⟩ := hInvProj w
      change (puncConeInv w) 0 = phiInv r' t0 T1 T2 (w 0) at hz0'
      change (puncConeInv w) 1 = phiInv r' t0 T1 T2 (w 1) at hz1'
      change (puncConeInv w) 2 = d2 - r' at hz2'
      have hW_nn : 0 ≤ W := le_trans (abs_nonneg _) (le_max_right _ _)
      have hr'_nn : 0 ≤ r' := by dsimp only [r']; linarith
      have ht0_nn : 0 ≤ t0 := by
        have hw2_le_W : w 2 ≤ W := le_trans (le_abs_self _) (le_max_right _ _)
        dsimp only [t0]; linarith
      have hT1_nn : 0 ≤ T1 := by
        have hd1_le : d1 ≤ r' := min_le_left _ _
        dsimp only [T1]; linarith
      have hT2_nn : 0 ≤ T2 := by
        have hd2_le : d2 ≤ 2 * r' := max_le (by linarith) (min_le_left _ _)
        dsimp only [T2]; linarith
      have hFinish :
          W = 4 * r →
          d2 - r' = z 2 →
          (∀ x : ℝ, 0 ≤ x → x ≤ r_xy → phiInv r' t0 T1 T2 (phiFwd m0 b1 b2 x) = x) →
          puncConeInv w = z ∧ infNorm w = 4 * infNorm z := by
        intro hW4 hd2z h1D
        have hAll : ∀ x : ℝ, |x| ≤ r_xy → phiInv r' t0 T1 T2 (phiFwd m0 b1 b2 x) = x :=
          odd_inv_of_nonneg
            (phiFwd_odd m0 b1 b2 hm0_nn hb1_nn hb2_nn)
            (phiInv_odd r' t0 T1 T2 hr'_nn ht0_nn hT1_nn hT2_nn)
            h1D
        refine ⟨?_, hW4⟩
        ext i
        fin_cases i
        · change (puncConeInv w) 0 = z 0
          rw [hz0', hw0]
          exact hAll (z 0) (le_max_left _ _)
        · change (puncConeInv w) 1 = z 1
          rw [hz1', hw1]
          exact hAll (z 1) (le_max_right _ _)
        · change (puncConeInv w) 2 = z 2
          rw [hz2', hd2z]

      rcases max_choice r_xy (|z 2|) with h_r_eq_rxy | h_r_eq_z2
      · 
        have hr_rxy : r_xy = r := h_r_eq_rxy.symm
        have hb1_0 : b1 = 0 := by
          dsimp only [b1]; exact max0_min_eq_zero _ _ (by linarith)
        have hb2_0 : b2 = 0 := by
          dsimp only [b2]; exact max0_min_eq_zero _ _ (by linarith)
        have hw2_eq : w 2 = 4 * r := by rw [hw2, hb2_0]; ring
        have hWxy_val : W_xy = 2 * r - z 2 := by
          rw [hWxy_eq, hr_rxy, hb1_0, hb2_0, hPhiFwd2 m0 r hm0_nn hr_nn,
              min_eq_left (by dsimp only [m0]; linarith)]
          dsimp only [m0]; ring
        have hW4 : W = 4 * r := by
          dsimp only [W]
          rw [hw2_eq, abs_of_nonneg (by linarith), hWxy_val]
          exact max_eq_right (by linarith)
        have hr'_eq : r' = r := by dsimp only [r']; linarith
        have ht0_0 : t0 = 0 := by dsimp only [t0]; linarith
        have hd_eq : d = 2 * r + z 2 := by
          dsimp only [d]; rw [max_eq_right (by linarith)]; linarith
        have hd1_eq : d1 = r := by
          dsimp only [d1]; rw [min_eq_left (by linarith)]; exact hr'_eq
        have hd2_eq : d2 = r + z 2 := by
          dsimp only [d2]
          rw [max0_min_eq_right _ _ (by linarith) (by linarith)]
          linarith
        have hT1_0 : T1 = 0 := by dsimp only [T1]; linarith
        have hT2_eq : T2 = m0 := by dsimp only [T2, m0]; linarith
        refine hFinish hW4 (by linarith) ?_
        intro x hx0 hxr
        rw [hb1_0, hb2_0, hPhiFwd2 m0 x hm0_nn hx0, hr'_eq, ht0_0, hT1_0, hT2_eq]
        have hy_nn : 0 ≤ x + min m0 (2 * x) :=
          add_nonneg hx0 (le_min hm0_nn (by linarith))
        have hy_le : x + min m0 (2 * x) ≤ 3 * r := by
          have hmle : min m0 (2 * x) ≤ m0 := min_le_left _ _
          dsimp only [m0] at hmle; linarith
        rw [hPhiInv2 r m0 (x + min m0 (2 * x)) hm0_nn hy_nn hy_le]
        rcases le_total (2 * x) m0 with hsub | hsub
        · rw [min_eq_right hsub, max_eq_left (by linarith)]
          ring
        · rw [min_eq_left hsub, max_eq_right (by linarith)]
          ring
      · 
        have hr_z2 : r = |z 2| := h_r_eq_z2
        rcases le_or_gt 0 (z 2) with hz2_nn | hz2_neg
        · 
          have hz2_r : z 2 = r := by
            linarith [hr_z2, abs_of_nonneg hz2_nn]
          have hm0_0 : m0 = 0 := by dsimp only [m0]; linarith
          have hb1_0 : b1 = 0 := by
            dsimp only [b1]; exact max0_min_eq_zero _ _ (by linarith)
          have hb2_0 : b2 = 0 := by
            dsimp only [b2]; exact max0_min_eq_zero _ _ (by linarith)
          have hw2_eq : w 2 = 4 * r := by rw [hw2, hb2_0]; ring
          have hWxy_val : W_xy = r_xy := by
            rw [hWxy_eq, hm0_0, hb1_0, hb2_0, hPhiFwd1]
          have hW4 : W = 4 * r := by
            dsimp only [W]
            rw [hw2_eq, abs_of_nonneg (by linarith), hWxy_val]
            exact max_eq_right (by linarith)
          have hr'_eq : r' = r := by dsimp only [r']; linarith
          have ht0_0 : t0 = 0 := by dsimp only [t0]; linarith
          have hd_eq : d = 4 * r - r_xy := by
            dsimp only [d]; rw [max_eq_right (by linarith)]; linarith
          have hd1_eq : d1 = r := by
            dsimp only [d1]; rw [min_eq_left (by linarith)]; exact hr'_eq
          have hd2_eq : d2 = 2 * r := by
            dsimp only [d2]
            rw [max0_min_eq_left _ _ (by linarith) (by linarith)]
            linarith
          have hT1_0 : T1 = 0 := by dsimp only [T1]; linarith
          have hT2_0 : T2 = 0 := by dsimp only [T2]; linarith
          refine hFinish hW4 (by linarith) ?_
          intro x hx0 hxr
          rw [hm0_0, hb1_0, hb2_0, hPhiFwd1, hr'_eq, ht0_0, hT1_0, hT2_0]
          exact hPhiInv1 r x hx0 (by linarith)
        · 
          have hz2_nr : z 2 = -r := by
            linarith [hr_z2, abs_of_neg hz2_neg]
          have hm0_eq : m0 = 2 * r := by dsimp only [m0]; linarith
          rcases le_or_gt (1 / 2 * r) r_xy with hrxy_ge_half | hrxy_lt_half
          · 
            have hb1_eq : b1 = r - r_xy := by
              dsimp only [b1]
              rw [max0_min_eq_right _ _ (by linarith) (by linarith)]
              linarith
            have hb2_0 : b2 = 0 := by
              dsimp only [b2]; exact max0_min_eq_zero _ _ (by linarith)
            have hw2_eq : w 2 = 4 * r := by rw [hw2, hb2_0]; ring
            have hWxy_val : W_xy = 5 * r - 2 * r_xy := by
              rw [hWxy_eq, hm0_eq, hb2_0, hPhiFwd3 r b1 r_xy hb1_nn hrxy_nn hrxy_le,
                  hb1_eq, min_eq_left (by linarith)]
              ring
            have hW4 : W = 4 * r := by
              dsimp only [W]
              rw [hw2_eq, abs_of_nonneg (by linarith), hWxy_val]
              exact max_eq_right (by linarith)
            have hr'_eq : r' = r := by dsimp only [r']; linarith
            have ht0_0 : t0 = 0 := by dsimp only [t0]; linarith
            have hd_eq : d = 2 * r_xy - r := by
              dsimp only [d]; rw [max_eq_right (by linarith)]; linarith
            have hd1_eq : d1 = 2 * r_xy - r := by
              dsimp only [d1]; rw [min_eq_right (by linarith)]; exact hd_eq
            have hd2_0 : d2 = 0 := by
              dsimp only [d2]; exact max0_min_eq_zero _ _ (by linarith)
            have hT1_eq : T1 = 5 / 3 * (r - r_xy) := by dsimp only [T1]; linarith
            have hT2_eq : T2 = 2 * r := by dsimp only [T2]; linarith
            refine hFinish hW4 (by linarith) ?_
            intro x hx0 hxr
            rw [hm0_eq, hb2_0, hPhiFwd3 r b1 x hb1_nn hx0 (by linarith),
                hr'_eq, ht0_0, hT1_eq, hT2_eq, hb1_eq]
            have hy_nn : 0 ≤ 3 * x + min (5 * (r - r_xy)) (5 * x) :=
              add_nonneg (by linarith) (le_min (by linarith) (by linarith))
            rw [hPhiInv3 r (5 / 3 * (r - r_xy)) _ hr_nn (by linarith) hy_nn]
            rcases le_total x (r - r_xy) with hsub | hsub
            · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
              ring
            · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
              ring
          · rcases le_or_gt (1 / 4 * r) r_xy with hrxy_ge_qtr | hrxy_lt_qtr
            · 
              have hb1_eq : b1 = 1 / 2 * r := by
                dsimp only [b1]
                rw [max0_min_eq_left _ _ (by linarith) (by linarith)]
              have hb2_eq : b2 = 1 / 2 * r - r_xy := by
                dsimp only [b2]
                rw [max0_min_eq_right _ _ (by linarith) (by linarith)]
                linarith
              have hw2_eq : w 2 = 32 * r_xy - 12 * r := by rw [hw2, hb2_eq]; ring
              have hWxy_val : W_xy = 4 * r := by
                rw [hWxy_eq, hm0_eq, hb1_eq,
                    hPhiFwd4 r b2 r_xy hb2_nn hrxy_nn (le_of_lt hrxy_lt_half),
                    hb2_eq, min_eq_left (by linarith)]
                ring
              have hw2_abs_le : |w 2| ≤ 4 * r :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              have hW4 : W = 4 * r := by
                dsimp only [W]
                rw [hWxy_val]
                exact max_eq_left hw2_abs_le
              have hr'_eq : r' = r := by dsimp only [r']; linarith
              have ht0_eq : t0 = b2 := by dsimp only [t0]; linarith
              have hd_0 : d = 0 := by dsimp only [d]; exact max_eq_left (by linarith)
              have hd1_0 : d1 = 0 := by
                dsimp only [d1]; rw [hd_0]; exact min_eq_right hr'_nn
              have hd2_0 : d2 = 0 := by
                dsimp only [d2]; exact max0_min_eq_zero _ _ (by linarith)
              have hT1_eq : T1 = 5 / 6 * r := by dsimp only [T1]; linarith
              have hT2_eq : T2 = 2 * r := by dsimp only [T2]; linarith
              refine hFinish hW4 (by linarith) ?_
              intro x hx0 hxr
              have hy_le_Wxy : phiFwd m0 b1 b2 x ≤ W_xy := by
                rw [hWxy_eq]
                exact phiFwd_mono m0 b1 b2 hxr
              have hy_le_4r : 8 * x + min (8 * b2) (8 * x) ≤ 4 * r := by
                have hEq := hPhiFwd4 r b2 x hb2_nn hx0 (by linarith)
                rw [← hm0_eq, ← hb1_eq] at hEq
                linarith
              rw [hm0_eq, hb1_eq, hPhiFwd4 r b2 x hb2_nn hx0 (by linarith),
                  hr'_eq, ht0_eq, hT1_eq, hT2_eq]
              have hy_nn : 0 ≤ 8 * x + min (8 * b2) (8 * x) :=
                add_nonneg (by linarith) (le_min (by linarith) (by linarith))
              rw [hPhiInv4 r b2 _ hr_nn hb2_nn hy_nn hy_le_4r]
              rcases le_total x b2 with hsub | hsub
              · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
                ring
              · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
                ring
            · 
              have hb1_eq : b1 = 1 / 2 * r := by
                dsimp only [b1]
                rw [max0_min_eq_left _ _ (by linarith) (by linarith)]
              have hb2_eq : b2 = 1 / 4 * r := by
                dsimp only [b2]
                rw [max0_min_eq_left _ _ (by linarith) (by linarith)]
              have hw2_eq : w 2 = -4 * r := by rw [hw2, hb2_eq]; ring
              have hWxy_val : W_xy = 16 * r_xy := by
                rw [hWxy_eq, hm0_eq, hb1_eq, hb2_eq,
                    hPhiFwd5 r r_xy hrxy_nn (le_of_lt hrxy_lt_qtr)]
              have hw2_abs : |w 2| = 4 * r := by
                rw [hw2_eq, show -4 * r = -(4 * r) by ring, abs_neg,
                    abs_of_nonneg (by linarith)]
              have hW4 : W = 4 * r := by
                dsimp only [W]
                rw [hw2_abs, hWxy_val]
                exact max_eq_right (by linarith)
              have hr'_eq : r' = r := by dsimp only [r']; linarith
              have ht0_eq : t0 = 1 / 4 * r := by dsimp only [t0]; linarith
              have hd_0 : d = 0 := by dsimp only [d]; exact max_eq_left (by linarith)
              have hd1_0 : d1 = 0 := by
                dsimp only [d1]; rw [hd_0]; exact min_eq_right hr'_nn
              have hd2_0 : d2 = 0 := by
                dsimp only [d2]; exact max0_min_eq_zero _ _ (by linarith)
              have hT1_eq : T1 = 5 / 6 * r := by dsimp only [T1]; linarith
              have hT2_eq : T2 = 2 * r := by dsimp only [T2]; linarith
              refine hFinish hW4 (by linarith) ?_
              intro x hx0 hxr
              rw [hm0_eq, hb1_eq, hb2_eq, hPhiFwd5 r x hx0 (by linarith),
                  hr'_eq, ht0_eq, hT1_eq, hT2_eq,
                  hPhiInv5 r (16 * x) hr_nn (by linarith) (by linarith)]
              ring
    exact ⟨fun z => (hBoth z).1, fun z => (hBoth z).2⟩

  obtain ⟨hLeftInv, hNormFwd⟩ := hLeftInv_and_Norm

  
  
  
  have hRightInv : ∀ w : R3, puncConeFwd (puncConeInv w) = w := by
    intro w
    set W_xy : ℝ := max (|w 0|) (|w 1|)
    set W : ℝ := max W_xy (|w 2|)
    set r : ℝ := 1 / 4 * W
    set t0 : ℝ := 1 / 32 * (W - w 2)
    set d : ℝ := max 0 (w 2 - W_xy)
    set d1 : ℝ := min r d
    set d2 : ℝ := max 0 (min (2 * r) (d - r))
    set T1 : ℝ := 5 / 6 * (r - d1)
    set T2 : ℝ := 2 * r - d2
    set z : R3 := puncConeInv w
    obtain ⟨hz0, hz1, hz2⟩ := hInvProj w
    change z 0 = phiInv r t0 T1 T2 (w 0) at hz0
    change z 1 = phiInv r t0 T1 T2 (w 1) at hz1
    change z 2 = d2 - r at hz2
    have hWxy_nn : 0 ≤ W_xy := le_trans (abs_nonneg _) (le_max_left _ _)
    have hWxy_le : W_xy ≤ W := le_max_left _ _
    have hw2_abs : |w 2| ≤ W := le_max_right _ _
    rcases abs_le.mp hw2_abs with ⟨hw2_lo, hw2_hi⟩
    have hW_nn : 0 ≤ W := le_trans hWxy_nn hWxy_le
    have hr_nn : 0 ≤ r := by dsimp only [r]; linarith
    have hW_4r : W = 4 * r := by dsimp only [r]; ring
    have ht0_nn : 0 ≤ t0 := by dsimp only [t0]; linarith
    have hT1_nn : 0 ≤ T1 := by
      have hd1_le : d1 ≤ r := min_le_left _ _
      dsimp only [T1]; linarith
    have hT2_nn : 0 ≤ T2 := by
      have hd2_le : d2 ≤ 2 * r := max_le (by linarith) (min_le_left _ _)
      dsimp only [T2]; linarith
    obtain ⟨hInv_nn, hInv_max⟩ :=
      odd_mono_max_abs
        (phiInv_odd r t0 T1 T2 hr_nn ht0_nn hT1_nn hT2_nn)
        (phiInv_mono r t0 T1 T2 ht0_nn hT1_nn hT2_nn)
    set r_xy : ℝ := max (|z 0|) (|z 1|)
    have hrxy_eq : r_xy = phiInv r t0 T1 T2 W_xy := by
      dsimp only [r_xy, W_xy]
      rw [hz0, hz1, hInv_max]
    have hrxy_nn : 0 ≤ r_xy := by
      rw [hrxy_eq]
      exact hInv_nn W_xy hWxy_nn
    set r_out : ℝ := max r_xy (|z 2|)
    set m0 : ℝ := r_out - z 2
    set b1 : ℝ := max 0 (min (1 / 2 * r_out) (-z 2 - r_xy))
    set b2 : ℝ := max 0 (min (1 / 4 * r_out) (-(1 / 2) * z 2 - r_xy))
    obtain ⟨hw0', hw1', hw2'⟩ := hFwdProj z
    change (puncConeFwd z) 0 = phiFwd m0 b1 b2 (z 0) at hw0'
    change (puncConeFwd z) 1 = phiFwd m0 b1 b2 (z 1) at hw1'
    change (puncConeFwd z) 2 = 4 * r_out - 32 * b2 at hw2'
    have hm0_nn : 0 ≤ m0 := by
      have hz2_le : z 2 ≤ r_out := le_trans (le_abs_self _) (le_max_right _ _)
      dsimp only [m0]; linarith
    have hb1_nn : 0 ≤ b1 := le_max_left _ _
    have hb2_nn : 0 ≤ b2 := le_max_left _ _
    have hFinishTgt :
        4 * r_out - 32 * b2 = w 2 →
        (∀ y : ℝ, 0 ≤ y → y ≤ W_xy → phiFwd m0 b1 b2 (phiInv r t0 T1 T2 y) = y) →
        puncConeFwd z = w := by
      intro hw2_eq h1D
      have hAll : ∀ y : ℝ, |y| ≤ W_xy → phiFwd m0 b1 b2 (phiInv r t0 T1 T2 y) = y :=
        odd_inv_of_nonneg
          (phiInv_odd r t0 T1 T2 hr_nn ht0_nn hT1_nn hT2_nn)
          (phiFwd_odd m0 b1 b2 hm0_nn hb1_nn hb2_nn)
          h1D
      ext i
      fin_cases i
      · change (puncConeFwd z) 0 = w 0
        rw [hw0', hz0]
        exact hAll (w 0) (le_max_left _ _)
      · change (puncConeFwd z) 1 = w 1
        rw [hw1', hz1]
        exact hAll (w 1) (le_max_right _ _)
      · change (puncConeFwd z) 2 = w 2
        rw [hw2', hw2_eq]

    rcases max_choice W_xy (|w 2|) with h_W_eq_Wxy | h_W_eq_w2
    · 
      have hWxy_4r : W_xy = 4 * r := h_W_eq_Wxy.symm.trans hW_4r
      have ht0_le : t0 ≤ 1 / 4 * r := by dsimp only [t0]; linarith
      have hd_0 : d = 0 := by dsimp only [d]; exact max_eq_left (by linarith)
      have hd1_0 : d1 = 0 := by dsimp only [d1]; rw [hd_0]; exact min_eq_right hr_nn
      have hd2_0 : d2 = 0 := by
        dsimp only [d2]; exact max0_min_eq_zero _ _ (by linarith)
      have hT1_eq : T1 = 5 / 6 * r := by dsimp only [T1]; linarith
      have hT2_eq : T2 = 2 * r := by dsimp only [T2]; linarith
      have hz2_eq : z 2 = -r := by linarith
      have hrxy_val : r_xy = 1 / 2 * r - t0 := by
        rw [hrxy_eq, hWxy_4r, hT1_eq, hT2_eq,
            hPhiInv4 r t0 (4 * r) hr_nn ht0_nn (by linarith) le_rfl,
            max_eq_right (by dsimp only [t0]; linarith)]
        ring
      have hrout_eq : r_out = r := by
        dsimp only [r_out]
        rw [hz2_eq, abs_neg, abs_of_nonneg hr_nn, hrxy_val]
        exact max_eq_right (by linarith)
      have hm0_eq : m0 = 2 * r := by dsimp only [m0]; linarith
      have hb1_eq : b1 = 1 / 2 * r := by
        dsimp only [b1]
        rw [max0_min_eq_left _ _ (by linarith) (by linarith)]
        linarith
      have hb2_eq : b2 = t0 := by
        dsimp only [b2]
        rw [max0_min_eq_right _ _ (by linarith) (by linarith)]
        linarith
      refine hFinishTgt (by dsimp only [t0] at hb2_eq; linarith) ?_
      intro y hy0 hyW
      have hx_le : phiInv r t0 T1 T2 y ≤ 1 / 2 * r := by
        have hle : phiInv r t0 T1 T2 y ≤ r_xy := by
          rw [hrxy_eq]
          exact phiInv_mono r t0 T1 T2 ht0_nn hT1_nn hT2_nn hyW
        linarith
      have hx_nn : 0 ≤ phiInv r t0 T1 T2 y := hInv_nn y hy0
      rw [hm0_eq, hb1_eq, hb2_eq, hPhiFwd4 r t0 _ ht0_nn hx_nn hx_le,
          hT1_eq, hT2_eq, hPhiInv4 r t0 y hr_nn ht0_nn hy0 (by linarith)]
      rcases le_total (1 / 16 * y) t0 with hsub | hsub
      · rw [max_eq_left (by linarith), add_zero, min_eq_right (by linarith)]
        ring
      · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        ring
    · 
      have hw2_abs_4r : |w 2| = 4 * r := h_W_eq_w2.symm.trans hW_4r
      rcases lt_or_ge (w 2) 0 with hw2_neg | hw2_nn
      · 
        have hw2_val : w 2 = -4 * r := by
          rw [abs_of_neg hw2_neg] at hw2_abs_4r; linarith
        have ht0_eq : t0 = 1 / 4 * r := by dsimp only [t0]; linarith
        have hd_0 : d = 0 := by dsimp only [d]; exact max_eq_left (by linarith)
        have hd1_0 : d1 = 0 := by dsimp only [d1]; rw [hd_0]; exact min_eq_right hr_nn
        have hd2_0 : d2 = 0 := by
          dsimp only [d2]; exact max0_min_eq_zero _ _ (by linarith)
        have hT1_eq : T1 = 5 / 6 * r := by dsimp only [T1]; linarith
        have hT2_eq : T2 = 2 * r := by dsimp only [T2]; linarith
        have hz2_eq : z 2 = -r := by linarith
        have hrxy_val : r_xy = 1 / 16 * W_xy := by
          rw [hrxy_eq, ht0_eq, hT1_eq, hT2_eq,
              hPhiInv5 r W_xy hr_nn hWxy_nn (by linarith)]
        have hrout_eq : r_out = r := by
          dsimp only [r_out]
          rw [hz2_eq, abs_neg, abs_of_nonneg hr_nn, hrxy_val]
          exact max_eq_right (by linarith)
        have hm0_eq : m0 = 2 * r := by dsimp only [m0]; linarith
        have hb1_eq : b1 = 1 / 2 * r := by
          dsimp only [b1]
          rw [max0_min_eq_left _ _ (by linarith) (by linarith)]
          linarith
        have hb2_eq : b2 = 1 / 4 * r := by
          dsimp only [b2]
          rw [max0_min_eq_left _ _ (by linarith) (by linarith)]
          linarith
        refine hFinishTgt (by linarith) ?_
        intro y hy0 hyW
        rw [ht0_eq, hT1_eq, hT2_eq, hPhiInv5 r y hr_nn hy0 (by linarith),
            hm0_eq, hb1_eq, hb2_eq, hPhiFwd5 r (1 / 16 * y) (by linarith) (by linarith)]
        ring
      · 
        have hw2_val : w 2 = 4 * r := by
          rwa [abs_of_nonneg hw2_nn] at hw2_abs_4r
        have ht0_0 : t0 = 0 := by dsimp only [t0]; linarith
        have hd_eq : d = 4 * r - W_xy := by
          dsimp only [d]; rw [max_eq_right (by linarith)]; linarith
        rcases le_or_gt W_xy r with hWxy_le_r | hWxy_gt_r
        · 
          have hd1_eq : d1 = r := by dsimp only [d1]; exact min_eq_left (by linarith)
          have hd2_eq : d2 = 2 * r := by
            dsimp only [d2]
            rw [max0_min_eq_left _ _ (by linarith) (by linarith)]
          have hT1_0 : T1 = 0 := by dsimp only [T1]; linarith
          have hT2_0 : T2 = 0 := by dsimp only [T2]; linarith
          have hz2_eq : z 2 = r := by linarith
          have hrxy_val : r_xy = W_xy := by
            rw [hrxy_eq, ht0_0, hT1_0, hT2_0, hPhiInv1 r W_xy hWxy_nn (by linarith)]
          have hrout_eq : r_out = r := by
            dsimp only [r_out]
            rw [hz2_eq, abs_of_nonneg hr_nn, hrxy_val]
            exact max_eq_right hWxy_le_r
          have hm0_0 : m0 = 0 := by dsimp only [m0]; linarith
          have hb1_0 : b1 = 0 := by
            dsimp only [b1]; exact max0_min_eq_zero _ _ (by linarith)
          have hb2_0 : b2 = 0 := by
            dsimp only [b2]; exact max0_min_eq_zero _ _ (by linarith)
          refine hFinishTgt (by linarith) ?_
          intro y hy0 hyW
          rw [ht0_0, hT1_0, hT2_0, hPhiInv1 r y hy0 (by linarith),
              hm0_0, hb1_0, hb2_0, hPhiFwd1]
        · rcases le_or_gt W_xy (3 * r) with hWxy_le_3r | hWxy_gt_3r
          · 
            have hd1_eq : d1 = r := by dsimp only [d1]; exact min_eq_left (by linarith)
            have hd2_eq : d2 = 3 * r - W_xy := by
              dsimp only [d2]
              rw [max0_min_eq_right _ _ (by linarith) (by linarith)]
              linarith
            have hT1_0 : T1 = 0 := by dsimp only [T1]; linarith
            have hT2_eq : T2 = W_xy - r := by dsimp only [T2]; linarith
            have hz2_eq : z 2 = 2 * r - W_xy := by linarith
            have hrxy_val : r_xy = r := by
              rw [hrxy_eq, ht0_0, hT1_0, hPhiInv2 r T2 W_xy hT2_nn hWxy_nn hWxy_le_3r,
                  hT2_eq, max_eq_right (by linarith)]
              ring
            have hz2_abs_le : |z 2| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
            have hrout_eq : r_out = r := by
              dsimp only [r_out]
              rw [hrxy_val]
              exact max_eq_left hz2_abs_le
            have hm0_eq : m0 = T2 := by dsimp only [m0]; linarith
            have hb1_0 : b1 = 0 := by
              dsimp only [b1]; exact max0_min_eq_zero _ _ (by linarith)
            have hb2_0 : b2 = 0 := by
              dsimp only [b2]; exact max0_min_eq_zero _ _ (by linarith)
            refine hFinishTgt (by linarith) ?_
            intro y hy0 hyW
            have hx_nn : 0 ≤ phiInv r 0 0 T2 y := by
              have h := hInv_nn y hy0
              rwa [ht0_0, hT1_0] at h
            rw [ht0_0, hT1_0, hm0_eq, hb1_0, hb2_0,
                hPhiFwd2 T2 (phiInv r 0 0 T2 y) hT2_nn hx_nn,
                hPhiInv2 r T2 y hT2_nn hy0 (by linarith)]
            rcases le_total (2 / 3 * y) T2 with hsub | hsub
            · rw [max_eq_left (by linarith), add_zero, min_eq_right (by linarith)]
              ring
            · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
              ring
          · 
            have hd1_eq : d1 = 4 * r - W_xy := by
              dsimp only [d1]; rw [min_eq_right (by linarith)]; exact hd_eq
            have hd2_0 : d2 = 0 := by
              dsimp only [d2]; exact max0_min_eq_zero _ _ (by linarith)
            have hT1_eq : T1 = 5 / 6 * (W_xy - 3 * r) := by dsimp only [T1]; linarith
            have hT2_eq : T2 = 2 * r := by dsimp only [T2]; linarith
            have hz2_eq : z 2 = -r := by linarith
            have hrxy_val : r_xy = 5 / 2 * r - 1 / 2 * W_xy := by
              rw [hrxy_eq, ht0_0, hT2_eq, hPhiInv3 r T1 W_xy hr_nn hT1_nn hWxy_nn,
                  hT1_eq, max_eq_right (by linarith)]
              ring
            have hrout_eq : r_out = r := by
              dsimp only [r_out]
              rw [hz2_eq, abs_neg, abs_of_nonneg hr_nn, hrxy_val]
              exact max_eq_right (by linarith)
            have hm0_eq : m0 = 2 * r := by dsimp only [m0]; linarith
            have hb1_eq : b1 = 1 / 2 * (W_xy - 3 * r) := by
              dsimp only [b1]
              rw [max0_min_eq_right _ _ (by linarith) (by linarith)]
              linarith
            have hb2_0 : b2 = 0 := by
              dsimp only [b2]; exact max0_min_eq_zero _ _ (by linarith)
            refine hFinishTgt (by linarith) ?_
            intro y hy0 hyW
            have hx_nn : 0 ≤ phiInv r t0 T1 T2 y := hInv_nn y hy0
            have hx_le_r : phiInv r t0 T1 T2 y ≤ r := by
              have hle : phiInv r t0 T1 T2 y ≤ r_xy := by
                rw [hrxy_eq]
                exact phiInv_mono r t0 T1 T2 ht0_nn hT1_nn hT2_nn hyW
              linarith
            rw [hm0_eq, hb2_0, hPhiFwd3 r b1 (phiInv r t0 T1 T2 y) hb1_nn hx_nn hx_le_r,
                ht0_0, hT2_eq, hPhiInv3 r T1 y hr_nn hT1_nn hy0, hb1_eq, hT1_eq]
            rcases le_total (5 / 24 * y) (5 / 6 * (W_xy - 3 * r)) with hsub | hsub
            · rw [max_eq_left (by linarith), add_zero, min_eq_right (by linarith)]
              ring
            · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
              ring

  
  
  
  have hNormInv : ∀ w : R3, 4 * infNorm (puncConeInv w) = infNorm w := by
    intro w
    have h := hNormFwd (puncConeInv w)
    rw [hRightInv w] at h
    exact h.symm

  have mem_closedCube3_iff : ∀ (R : ℝ) (x : R3), x ∈ closedCube3 R ↔ infNorm x ≤ R := by
    intro R x
    constructor
    · intro hx
      exact max_le (max_le (hx 0) (hx 1)) (hx 2)
    · intro hle i
      fin_cases i
      · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle
      · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle
      · exact le_trans (le_max_right _ _) hle

  have mem_openCube3_iff : ∀ (R : ℝ) (x : R3), x ∈ openCube3 R ↔ infNorm x < R := by
    intro R x
    constructor
    · intro hx
      exact max_lt (max_lt (hx 0) (hx 1)) (hx 2)
    · intro hlt i
      fin_cases i
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt
      · exact lt_of_le_of_lt (le_max_right _ _) hlt

  have mem_plCubeBdry_iff : ∀ (R : ℝ) (x : R3), x ∈ plCubeBdry R ↔ infNorm x = R := by
    intro R x
    change (x ∈ closedCube3 R ∧ x ∉ openCube3 R) ↔ infNorm x = R
    rw [mem_closedCube3_iff, mem_openCube3_iff]
    constructor
    · rintro ⟨hle, hnlt⟩
      exact le_antisymm hle (not_lt.mp hnlt)
    · intro heq
      exact ⟨le_of_eq heq, by rw [heq]; exact lt_irrefl R⟩

  have hCubeImg : puncConeFwd '' closedCube3 1 = closedCube3 4 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedCube3_iff] at hz ⊢
      rw [hNormFwd z]
      linarith
    · intro hw
      refine ⟨puncConeInv w, ?_, hRightInv w⟩
      rw [mem_closedCube3_iff] at hw ⊢
      have h := hNormInv w
      linarith

  have hBdryImg : puncConeFwd '' plCubeBdry 1 = plCubeBdry 4 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_plCubeBdry_iff] at hz ⊢
      rw [hNormFwd z, hz]
      ring
    · intro hw
      refine ⟨puncConeInv w, ?_, hRightInv w⟩
      rw [mem_plCubeBdry_iff] at hw ⊢
      have h := hNormInv w
      linarith

  have hEquatorIff : ∀ w : R3,
      puncConeInv w ∈ plCubeEquator ↔ (w 2 = 4 ∧ max (|w 0|) (|w 1|) = 2) := by
    intro w
    constructor
    · rintro ⟨hz_xy, hz2⟩
      set z : R3 := puncConeInv w
      have hw_eq : w = puncConeFwd z := (hRightInv w).symm
      set r_xy : ℝ := max (|z 0|) (|z 1|)
      set r : ℝ := max r_xy (|z 2|)
      set m0 : ℝ := r - z 2
      set b1 : ℝ := max 0 (min (1 / 2 * r) (-z 2 - r_xy))
      set b2 : ℝ := max 0 (min (1 / 4 * r) (-(1 / 2) * z 2 - r_xy))
      obtain ⟨hw0, hw1, hw2⟩ := hFwdProj z
      change (puncConeFwd z) 0 = phiFwd m0 b1 b2 (z 0) at hw0
      change (puncConeFwd z) 1 = phiFwd m0 b1 b2 (z 1) at hw1
      change (puncConeFwd z) 2 = 4 * r - 32 * b2 at hw2
      rw [← hw_eq] at hw0 hw1 hw2
      have hrxy_eq1 : r_xy = 1 := hz_xy
      have hr_eq1 : r = 1 := by
        dsimp only [r]; rw [hrxy_eq1, hz2, abs_zero]; norm_num
      have hm0_eq1 : m0 = 1 := by
        dsimp only [m0]; rw [hr_eq1, hz2]; norm_num
      have hb1_0 : b1 = 0 := by
        dsimp only [b1]; rw [hr_eq1, hz2, hrxy_eq1]; norm_num
      have hb2_0 : b2 = 0 := by
        dsimp only [b2]; rw [hr_eq1, hz2, hrxy_eq1]; norm_num
      rw [hm0_eq1, hb1_0, hb2_0] at hw0 hw1
      rw [hr_eq1, hb2_0] at hw2
      obtain ⟨_, hFwd1_max⟩ :=
        odd_mono_max_abs (phiFwd_odd 1 0 0 (by norm_num) (by norm_num) (by norm_num))
          (phiFwd_mono 1 0 0)
      refine ⟨by linarith, ?_⟩
      rw [hw0, hw1, hFwd1_max, show max (|z 0|) (|z 1|) = 1 from hz_xy,
          hPhiFwd2 1 1 (by norm_num) (by norm_num)]
      norm_num
    · rintro ⟨hw2, hWxy⟩
      set W_xy : ℝ := max (|w 0|) (|w 1|)
      set W : ℝ := max W_xy (|w 2|)
      set r : ℝ := 1 / 4 * W
      set t0 : ℝ := 1 / 32 * (W - w 2)
      set d : ℝ := max 0 (w 2 - W_xy)
      set d1 : ℝ := min r d
      set d2 : ℝ := max 0 (min (2 * r) (d - r))
      set T1 : ℝ := 5 / 6 * (r - d1)
      set T2 : ℝ := 2 * r - d2
      obtain ⟨hz0, hz1, hz2⟩ := hInvProj w
      change (puncConeInv w) 0 = phiInv r t0 T1 T2 (w 0) at hz0
      change (puncConeInv w) 1 = phiInv r t0 T1 T2 (w 1) at hz1
      change (puncConeInv w) 2 = d2 - r at hz2
      have hWxy_eq2 : W_xy = 2 := hWxy
      have hW_eq4 : W = 4 := by dsimp only [W]; rw [hWxy_eq2, hw2]; norm_num
      have hr_eq1 : r = 1 := by dsimp only [r]; rw [hW_eq4]; norm_num
      have ht0_0 : t0 = 0 := by dsimp only [t0]; rw [hW_eq4, hw2]; norm_num
      have hd_eq2 : d = 2 := by dsimp only [d]; rw [hw2, hWxy_eq2]; norm_num
      have hd1_eq1 : d1 = 1 := by dsimp only [d1]; rw [hr_eq1, hd_eq2]; norm_num
      have hd2_eq1 : d2 = 1 := by dsimp only [d2]; rw [hr_eq1, hd_eq2]; norm_num
      have hT1_0 : T1 = 0 := by dsimp only [T1]; rw [hr_eq1, hd1_eq1]; norm_num
      have hT2_eq1 : T2 = 1 := by dsimp only [T2]; rw [hr_eq1, hd2_eq1]; norm_num
      rw [hr_eq1, ht0_0, hT1_0, hT2_eq1] at hz0 hz1
      rw [hd2_eq1, hr_eq1] at hz2
      obtain ⟨_, hInv1_max⟩ :=
        odd_mono_max_abs
          (phiInv_odd 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          (phiInv_mono 1 0 0 1 (by norm_num) (by norm_num) (by norm_num))
      refine ⟨?_, by linarith⟩
      rw [hz0, hz1, hInv1_max, show max (|w 0|) (|w 1|) = 2 from hWxy,
          hPhiInv2 1 1 2 (by norm_num) (by norm_num) (by norm_num)]
      norm_num

  exact ⟨⟨hContFwd, hContInv, hLeftInv, hRightInv, hPA_both⟩,
    hCubeImg, hBdryImg, hBotFwd, hBotInv, hPuncBdry, hEquatorIff⟩


theorem subdiv_simple_loop_and_top_plane_proj (R : ℝ) (hR : 0 < R) (F : R3 → R3)
    (hInj : Function.Injective F)
    (hPA : IsPiecewiseAffineMapOn (closedCube3 R) F)
    (V : List R3)
    (hSimp : SegmentSimple V)
    (hInCube : plEdgeUnion V ⊆ closedCube3 R)
    (hTopPlane : F '' plEdgeUnion V ⊆ {w : R3 | w 2 = 4 ∧ |w 0| < 4 ∧ |w 1| < 4}) :
    ∃ Q : List (ℝ × ℝ),
      IsSimplePoly2D Q ∧
      (∀ q ∈ Q, |q.1| < 4 ∧ |q.2| < 4) ∧
      puncLiftSq4 '' polyEdgeSet2D Q = F '' plEdgeUnion V :=
by
  have _ := hR
  have hget_eq : ∀ {α : Type} (xs : List α) {a b : ℕ} (h : a = b)
      (ha : a < xs.length) (hb : b < xs.length), xs[a]'ha = xs[b]'hb := by
    intro α xs a b h _ _
    subst h
    rfl
  have hgetD_R3 : ∀ (xs : List R3) (j : ℕ) (hj : j < xs.length),
      xs.getD j 0 = xs[j]'hj := by
    intro xs j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

  
  have hSubdivEdge : ∀ (planes : List (R3 × ℝ)) (X Y : R3), X ≠ Y →
      let E := subdivEdge planes X Y
      let P := E ++ [Y]
      1 ≤ E.length ∧
      P.getD 0 0 = X ∧
      P.getD E.length 0 = Y ∧
      (∀ r : Fin E.length, ∀ p ∈ planes,
        ¬ strictSplitsSeg p (P.getD r.val 0) (P.getD (r.val + 1) 0)) ∧
      (⋃ r : Fin E.length, segment ℝ (P.getD r.val 0) (P.getD (r.val + 1) 0)) =
        segment ℝ X Y ∧
      (∀ r : Fin E.length, P.getD r.val 0 ≠ P.getD (r.val + 1) 0) ∧
      (∀ r : Fin E.length,
        (X ∈ segment ℝ (P.getD r.val 0) (P.getD (r.val + 1) 0) → r.val = 0) ∧
        (Y ∈ segment ℝ (P.getD r.val 0) (P.getD (r.val + 1) 0) → r.val + 1 = E.length)) ∧
      (∀ r₁ r₂ : Fin E.length,
        ∀ z ∈ segment ℝ (P.getD r₁.val 0) (P.getD (r₁.val + 1) 0) ∩
              segment ℝ (P.getD r₂.val 0) (P.getD (r₂.val + 1) 0),
          r₁.val = r₂.val ∨
          (r₁.val + 1 = r₂.val ∧ z = P.getD r₂.val 0) ∨
          (r₂.val + 1 = r₁.val ∧ z = P.getD r₁.val 0)) := by
    intro planes X Y hXY
    dsimp only
    let S : Finset ℝ := cutParamFinset planes X Y
    let ts : List ℝ := S.sort (· ≤ ·)
    let d : ℕ := ts.length
    let ts_ext : List ℝ := ts ++ [1]
    let ℓ : ℝ → R3 := fun u => (1 - u) • X + u • Y
    have hℓ0 : ℓ 0 = X := by simp [ℓ]
    have hℓ1 : ℓ 1 = Y := by simp [ℓ]
    have hℓ_combo : ∀ (s t a b : ℝ), a + b = 1 → a • ℓ s + b • ℓ t = ℓ (a * s + b * t) := by
      intro s t a b hab
      dsimp only [ℓ]
      have ha : a * (1 - s) + b * (1 - t) = 1 - (a * s + b * t) := by linear_combination hab
      calc a • ((1 - s) • X + s • Y) + b • ((1 - t) • X + t • Y)
          = (a * (1 - s) + b * (1 - t)) • X + (a * s + b * t) • Y := by
              simp only [smul_add, smul_smul, add_smul]
              abel
        _ = (1 - (a * s + b * t)) • X + (a * s + b * t) • Y := by rw [ha]
    have hℓ_inj : Function.Injective ℓ := by
      intro u₁ u₂ h
      have hdiff : (u₁ - u₂) • (Y - X) = 0 := by
        calc (u₁ - u₂) • (Y - X)
            = ℓ u₁ - ℓ u₂ := by
                dsimp only [ℓ]
                simp [sub_smul, smul_sub]
                abel
          _ = 0 := sub_eq_zero.mpr h
      rcases smul_eq_zero.mp hdiff with hu | hYX
      · linarith
      · exact absurd (sub_eq_zero.mp hYX).symm hXY
    have h0_mem_S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have hS_bounds : ∀ u ∈ S, 0 ≤ u ∧ u < 1 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact ⟨le_rfl, zero_lt_one⟩
      · rw [List.mem_toFinset, List.mem_map] at hu'
        rcases hu' with ⟨p, hp_filt, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hp_filt
        rcases hp_filt.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hpos_den : 0 < inner ℝ p.1 Y - inner ℝ p.1 X := by linarith
          exact ⟨div_nonneg (by linarith) (le_of_lt hpos_den),
            (div_lt_one hpos_den).mpr (by linarith)⟩
        · have hpos_den : 0 < inner ℝ p.1 X - inner ℝ p.1 Y := by linarith
          have heq : (p.2 - inner ℝ p.1 X) / (inner ℝ p.1 Y - inner ℝ p.1 X) =
              (inner ℝ p.1 X - p.2) / (inner ℝ p.1 X - inner ℝ p.1 Y) := by
            have hne1 : inner ℝ p.1 Y - inner ℝ p.1 X ≠ 0 := by linarith
            have hne2 : inner ℝ p.1 X - inner ℝ p.1 Y ≠ 0 := by linarith
            field_simp
            ring
          rw [heq]
          exact ⟨div_nonneg (by linarith) (le_of_lt hpos_den),
            (div_lt_one hpos_den).mpr (by linarith)⟩
    have hPairTs : List.Pairwise (· < ·) ts := by
      have hle : List.Pairwise (· ≤ ·) ts := Finset.pairwise_sort S (· ≤ ·)
      have hne : List.Pairwise (· ≠ ·) ts :=
        List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·))
      exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have hPairExt : List.Pairwise (· < ·) ts_ext := by
      rw [List.pairwise_append]
      refine ⟨hPairTs, List.pairwise_singleton _ _, ?_⟩
      intro u hu v hv
      rw [List.mem_singleton] at hv
      subst hv
      exact (hS_bounds u ((Finset.mem_sort (· ≤ ·)).mp hu)).2
    have hExtLen : ts_ext.length = d + 1 := by simp [ts_ext, d]
    have hExtLt : ∀ i j (hi : i < d + 1) (hj : j < d + 1), i < j →
        ts_ext[i]'(by rw [hExtLen]; exact hi) < ts_ext[j]'(by rw [hExtLen]; exact hj) := by
      intro i j hi hj hij
      exact List.pairwise_iff_getElem.mp hPairExt i j
        (by rw [hExtLen]; exact hi) (by rw [hExtLen]; exact hj) hij
    have hExtLe : ∀ i j (hi : i < d + 1) (hj : j < d + 1), i ≤ j →
        ts_ext[i]'(by rw [hExtLen]; exact hi) ≤ ts_ext[j]'(by rw [hExtLen]; exact hj) := by
      intro i j hi hj hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact le_of_lt (hExtLt i j hi hj hlt)
      · exact le_rfl
    have h0_mem_ts : (0 : ℝ) ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr h0_mem_S
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := List.mem_iff_getElem.mp h0_mem_ts
    have hd_pos : 1 ≤ d := by dsimp only [d]; omega
    have hts0 : ts_ext[0]'(by rw [hExtLen]; omega) = 0 := by
      have h0_lt : 0 < ts.length := by dsimp only [d] at hd_pos; omega
      have h0_ext : ts_ext[0]'(by rw [hExtLen]; omega) = ts[0]'h0_lt :=
        List.getElem_append_left h0_lt
      have hk0_ext : ts_ext[k0]'(by rw [hExtLen]; omega) = ts[k0]'hk0_lt :=
        List.getElem_append_left hk0_lt
      have hge0 : (0 : ℝ) ≤ ts[0]'h0_lt :=
        (hS_bounds (ts[0]'h0_lt) ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt))).1
      rcases Nat.eq_zero_or_pos k0 with rfl | hk0_pos
      · rw [h0_ext]; exact hk0_eq
      · exfalso
        have hlt := hExtLt 0 k0 (by omega) (by dsimp only [d]; omega) hk0_pos
        rw [h0_ext, hk0_ext, hk0_eq] at hlt
        linarith
    have htsd : ts_ext[d]'(by rw [hExtLen]; omega) = 1 := by
      rw [List.getElem_append_right (le_refl ts.length)]
      simp
    have hExtBounds : ∀ j (hj : j < d + 1),
        0 ≤ ts_ext[j]'(by rw [hExtLen]; exact hj) ∧ ts_ext[j]'(by rw [hExtLen]; exact hj) ≤ 1 := by
      intro j hj
      refine ⟨?_, ?_⟩
      · have hle := hExtLe 0 j (by omega) hj (Nat.zero_le j)
        rwa [hts0] at hle
      · have hle := hExtLe j d hj (by omega) (Nat.lt_succ_iff.mp hj)
        rwa [htsd] at hle
    have hE_eq : subdivEdge planes X Y = ts.map ℓ := rfl
    have hE_len : (subdivEdge planes X Y).length = d := by simp [hE_eq, d]
    have hP_eq : subdivEdge planes X Y ++ [Y] = ts_ext.map ℓ := by
      dsimp only [ts_ext]
      rw [List.map_append, List.map_singleton, hℓ1, hE_eq]
    have hP_getD : ∀ j (hj : j < d + 1),
        (subdivEdge planes X Y ++ [Y]).getD j 0 = ℓ (ts_ext[j]'(by rw [hExtLen]; exact hj)) := by
      intro j hj
      rw [hP_eq, hgetD_R3 (ts_ext.map ℓ) j (by rw [List.length_map, hExtLen]; exact hj),
        List.getElem_map]
    have hSegChar : ∀ {s t : ℝ}, s < t →
        ∀ z : R3, z ∈ segment ℝ (ℓ s) (ℓ t) ↔ ∃ u ∈ Set.Icc s t, z = ℓ u := by
      intro s t hst z
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a * s + b * t, ⟨?_, ?_⟩, hℓ_combo s t a b hab⟩
        · calc s = (a + b) * s := by rw [hab, one_mul]
            _ = a * s + b * s := add_mul a b s
            _ ≤ a * s + b * t := add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hst) hb)
        · calc a * s + b * t ≤ a * t + b * t :=
              add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hst) ha) le_rfl
            _ = (a + b) * t := (add_mul a b t).symm
            _ = t := by rw [hab, one_mul]
      · rintro ⟨u, ⟨hsu, hut⟩, rfl⟩
        let β : ℝ := (u - s) / (t - s)
        let α : ℝ := 1 - β
        have hpos : 0 < t - s := by linarith
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hpos)
        have hβ1 : β ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hα0 : 0 ≤ α := by dsimp only [α]; linarith
        have hαβ : α + β = 1 := by dsimp only [α]; ring
        have hcomb : α * s + β * t = u := by
          dsimp only [α, β]
          have hne : t - s ≠ 0 := ne_of_gt hpos
          field_simp
          ring
        refine ⟨α, β, hα0, hβ0, hαβ, ?_⟩
        rw [hℓ_combo s t α β hαβ, hcomb]
    have hSegXY : ∀ z : R3, z ∈ segment ℝ X Y ↔ ∃ u ∈ Set.Icc (0 : ℝ) 1, z = ℓ u := by
      intro z
      rw [← hℓ0, ← hℓ1]
      exact hSegChar zero_lt_one z

    refine ⟨by rw [hE_len]; exact hd_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      rw [hP_getD 0 (by omega), hts0, hℓ0]
    · 
      rw [hE_len, hP_getD d (by omega), htsd, hℓ1]
    · 
      intro r p hp hSplit
      have hr_lt_d : r.val < d := by rw [← hE_len]; exact r.isLt
      have hr0 : r.val < d + 1 := by omega
      have hr1 : r.val + 1 < d + 1 := by omega
      rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1] at hSplit
      let a : ℝ := ts_ext[r.val]'(by rw [hExtLen]; exact hr0)
      let b : ℝ := ts_ext[r.val + 1]'(by rw [hExtLen]; exact hr1)
      have hab_lt : a < b := hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _)
      obtain ⟨ha0, ha1⟩ := hExtBounds r.val hr0
      obtain ⟨hb0, hb1⟩ := hExtBounds (r.val + 1) hr1
      let g0 : ℝ := inner ℝ p.1 X - p.2
      let g1 : ℝ := inner ℝ p.1 Y - p.2
      have hg_eval : ∀ u : ℝ, inner ℝ p.1 (ℓ u) - p.2 = (1 - u) * g0 + u * g1 := by
        intro u
        dsimp only [ℓ, g0, g1]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        ring
      have hga := hg_eval a
      have hgb := hg_eval b
      have hSplitXY : strictSplitsSeg p X Y := by
        dsimp only [strictSplitsSeg] at hSplit ⊢
        by_contra hNot
        simp only [not_or, not_and, not_lt] at hNot
        rcases le_total g0 0 with hg0_le | hg0_ge
        · have hg1_le : g1 ≤ 0 := by
            by_contra hg1_gt
            have hpX : inner ℝ p.1 X ≤ p.2 := by dsimp only [g0] at hg0_le; linarith
            have hpY : p.2 < inner ℝ p.1 Y := by dsimp only [g1] at hg1_gt; linarith
            rcases lt_or_eq_of_le hpX with hpX_lt | hpX_eq
            · exact absurd hpY (not_lt_of_ge (hNot.1 hpX_lt))
            · have ha_val : inner ℝ p.1 (ℓ a) - p.2 ≥ 0 := by
                rw [hga]
                have hg0_zero : g0 = 0 := by dsimp only [g0]; linarith
                rw [hg0_zero]; nlinarith
              have hb_val : inner ℝ p.1 (ℓ b) - p.2 ≥ 0 := by
                rw [hgb]
                have hg0_zero : g0 = 0 := by dsimp only [g0]; linarith
                rw [hg0_zero]; nlinarith
              rcases hSplit with ⟨hsa, _⟩ | ⟨hsb, _⟩ <;> linarith
          have ha_le : inner ℝ p.1 (ℓ a) - p.2 ≤ 0 := by rw [hga]; nlinarith
          have hb_le : inner ℝ p.1 (ℓ b) - p.2 ≤ 0 := by rw [hgb]; nlinarith
          rcases hSplit with ⟨_, hsb⟩ | ⟨_, hsa⟩ <;> linarith
        · have hg1_ge : 0 ≤ g1 := by
            by_contra hg1_lt
            have hpY : inner ℝ p.1 Y < p.2 := by dsimp only [g1] at hg1_lt; linarith
            have hpX : p.2 ≤ inner ℝ p.1 X := by dsimp only [g0] at hg0_ge; linarith
            rcases lt_or_eq_of_le hpX with hpX_lt | hpX_eq
            · exact absurd hpX_lt (not_lt_of_ge (hNot.2 hpY))
            · have ha_val : inner ℝ p.1 (ℓ a) - p.2 ≤ 0 := by
                rw [hga]
                have hg0_zero : g0 = 0 := by dsimp only [g0]; linarith
                rw [hg0_zero]; nlinarith
              have hb_val : inner ℝ p.1 (ℓ b) - p.2 ≤ 0 := by
                rw [hgb]
                have hg0_zero : g0 = 0 := by dsimp only [g0]; linarith
                rw [hg0_zero]; nlinarith
              rcases hSplit with ⟨_, hsb⟩ | ⟨_, hsa⟩ <;> linarith
          have ha_ge : 0 ≤ inner ℝ p.1 (ℓ a) - p.2 := by rw [hga]; nlinarith
          have hb_ge : 0 ≤ inner ℝ p.1 (ℓ b) - p.2 := by rw [hgb]; nlinarith
          rcases hSplit with ⟨hsa, _⟩ | ⟨hsb, _⟩ <;> linarith
      let t_star : ℝ := (p.2 - inner ℝ p.1 X) / (inner ℝ p.1 Y - inner ℝ p.1 X)
      have ht_mem_S : t_star ∈ S := by
        apply Finset.mem_insert_of_mem
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨p, ?_, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨hp, hSplitXY⟩
      have ht_mem_ts : t_star ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr ht_mem_S
      obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp ht_mem_ts
      have hm_lt_d1 : m < d + 1 := by dsimp only [d]; omega
      have hm_ext : ts_ext[m]'(by rw [hExtLen]; exact hm_lt_d1) = t_star := by
        rw [List.getElem_append_left hm_lt]
        exact hm_eq
      have hdiff_ne : g1 - g0 ≠ 0 := by
        dsimp only [g0, g1]
        rcases hSplitXY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have ht_prod : g0 + t_star * (g1 - g0) = 0 := by
        dsimp only [t_star, g0, g1]
        have hden : inner ℝ p.1 Y - inner ℝ p.1 X ≠ 0 := by
          intro h0
          apply hdiff_ne
          dsimp only [g0, g1]
          linarith
        field_simp
        ring
      have hfa : inner ℝ p.1 (ℓ a) - p.2 = (a - t_star) * (g1 - g0) := by
        rw [hga]; linear_combination ht_prod
      have hfb : inner ℝ p.1 (ℓ b) - p.2 = (b - t_star) * (g1 - g0) := by
        rw [hgb]; linear_combination ht_prod
      have hatb : a < t_star ∧ t_star < b := by
        rcases hSplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : (a - t_star) * (g1 - g0) < 0 := by linarith [hfa]
          have h2' : 0 < (b - t_star) * (g1 - g0) := by linarith [hfb]
          have hpos_diff : 0 < g1 - g0 := by nlinarith
          exact ⟨by nlinarith, by nlinarith⟩
        · have h1' : (b - t_star) * (g1 - g0) < 0 := by linarith [hfb]
          have h2' : 0 < (a - t_star) * (g1 - g0) := by linarith [hfa]
          have hneg_diff : g1 - g0 < 0 := by nlinarith
          exact ⟨by nlinarith, by nlinarith⟩
      rcases le_or_gt m r.val with hm_le | hm_gt
      · have hle := hExtLe m r.val hm_lt_d1 hr0 hm_le
        rw [hm_ext] at hle
        exact absurd hle (not_le_of_gt hatb.1)
      · have hle := hExtLe (r.val + 1) m hr1 hm_lt_d1 hm_gt
        rw [hm_ext] at hle
        exact absurd hle (not_le_of_gt hatb.2)
    · 
      ext z
      rw [Set.mem_iUnion, hSegXY]
      constructor
      · rintro ⟨r, hz⟩
        have hr_lt_d : r.val < d := by rw [← hE_len]; exact r.isLt
        have hr0 : r.val < d + 1 := by omega
        have hr1 : r.val + 1 < d + 1 := by omega
        rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
          hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))] at hz
        rcases hz with ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨u, ⟨le_trans (hExtBounds r.val hr0).1 hu0,
          le_trans hu1 (hExtBounds (r.val + 1) hr1).2⟩, rfl⟩
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        rcases lt_or_eq_of_le hu1 with hu_lt1 | rfl
        · have hFind : ∀ (k : ℕ) (hk : k ≤ d),
              u < ts_ext[k]'(by rw [hExtLen]; omega) →
              ∃ (r : ℕ) (hr : r < k),
                u ∈ Set.Icc (ts_ext[r]'(by rw [hExtLen]; omega))
                            (ts_ext[r + 1]'(by rw [hExtLen]; omega)) := by
            intro k
            induction k with
            | zero =>
              intro _ hlt
              rw [hts0] at hlt
              linarith
            | succ k' ih =>
              intro hk hlt
              by_cases hlt' : u < ts_ext[k']'(by rw [hExtLen]; omega)
              · obtain ⟨r, hr, hmem⟩ := ih (by omega) hlt'
                exact ⟨r, by omega, hmem⟩
              · exact ⟨k', Nat.lt_succ_self k', ⟨not_lt.mp hlt', le_of_lt hlt⟩⟩
          obtain ⟨r_val, hr_lt, hmem⟩ := hFind d (le_refl d) (by rwa [htsd])
          let r : Fin (subdivEdge planes X Y).length := ⟨r_val, by rw [hE_len]; exact hr_lt⟩
          have hr0 : r.val < d + 1 := by dsimp only [r]; omega
          have hr1 : r.val + 1 < d + 1 := by dsimp only [r]; omega
          refine ⟨r, ?_⟩
          rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
            hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))]
          exact ⟨u, hmem, rfl⟩
        · let r : Fin (subdivEdge planes X Y).length := ⟨d - 1, by rw [hE_len]; omega⟩
          have hr0 : r.val < d + 1 := by dsimp only [r]; omega
          have hr1 : r.val + 1 < d + 1 := by dsimp only [r]; omega
          refine ⟨r, ?_⟩
          rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
            hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))]
          refine ⟨1, ⟨(hExtBounds r.val hr0).2, ?_⟩, rfl⟩
          have hr1_eq : r.val + 1 = d := by dsimp only [r]; omega
          rw [hget_eq ts_ext hr1_eq _ (by rw [hExtLen]; omega), htsd]
    · 
      intro r hEq
      have hr_lt_d : r.val < d := by rw [← hE_len]; exact r.isLt
      have hr0 : r.val < d + 1 := by omega
      have hr1 : r.val + 1 < d + 1 := by omega
      rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1] at hEq
      have hlt := hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _)
      linarith [hℓ_inj hEq]
    · 
      intro r
      have hr_lt : r.val < d := by rw [← hE_len]; exact r.isLt
      have hr0 : r.val < d + 1 := by omega
      have hr1 : r.val + 1 < d + 1 := by omega
      constructor
      · intro hX
        rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
          hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))] at hX
        rcases hX with ⟨u, ⟨hu0, _⟩, hEq⟩
        have hu_zero : u = 0 := hℓ_inj (by rw [← hEq, hℓ0])
        rw [hu_zero] at hu0
        rcases Nat.eq_zero_or_pos r.val with hr_zero | hr_pos
        · exact hr_zero
        · exfalso
          have hlt := hExtLt 0 r.val (by omega) hr0 hr_pos
          rw [hts0] at hlt
          linarith
      · intro hY
        rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
          hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))] at hY
        rcases hY with ⟨u, ⟨_, hu1⟩, hEq⟩
        have hu_one : u = 1 := hℓ_inj (by rw [← hEq, hℓ1])
        rw [hu_one] at hu1
        refine Eq.trans ?_ hE_len.symm
        rcases lt_or_eq_of_le (show r.val + 1 ≤ d by omega) with hlt_d | heq_d
        · exfalso
          have hlt := hExtLt (r.val + 1) d hr1 (by omega) hlt_d
          rw [htsd] at hlt
          linarith
        · exact heq_d
    · 
      intro r₁ r₂ z ⟨hz1, hz2⟩
      have hr1_d : r₁.val < d := by rw [← hE_len]; exact r₁.isLt
      have hr2_d : r₂.val < d := by rw [← hE_len]; exact r₂.isLt
      have hr1_0 : r₁.val < d + 1 := by omega
      have hr1_1 : r₁.val + 1 < d + 1 := by omega
      have hr2_0 : r₂.val < d + 1 := by omega
      have hr2_1 : r₂.val + 1 < d + 1 := by omega
      rw [hP_getD r₁.val hr1_0, hP_getD (r₁.val + 1) hr1_1,
        hSegChar (hExtLt r₁.val (r₁.val + 1) hr1_0 hr1_1 (Nat.lt_succ_self _))] at hz1
      rw [hP_getD r₂.val hr2_0, hP_getD (r₂.val + 1) hr2_1,
        hSegChar (hExtLt r₂.val (r₂.val + 1) hr2_0 hr2_1 (Nat.lt_succ_self _))] at hz2
      rcases hz1 with ⟨u₁, ⟨hu1_lo, hu1_hi⟩, rfl⟩
      rcases hz2 with ⟨u₂, ⟨hu2_lo, hu2_hi⟩, hu_eq⟩
      have hu12 : u₁ = u₂ := hℓ_inj hu_eq
      subst hu12
      rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
      · right; left
        rcases lt_or_eq_of_le (show r₁.val + 1 ≤ r₂.val by omega) with hgap | hadj
        · exfalso
          have hlt_ext := hExtLt (r₁.val + 1) r₂.val hr1_1 hr2_0 hgap
          linarith
        · refine ⟨hadj, ?_⟩
          rw [hP_getD r₂.val hr2_0]
          have hsame : ts_ext[r₁.val + 1]'(by rw [hExtLen]; exact hr1_1) =
              ts_ext[r₂.val]'(by rw [hExtLen]; exact hr2_0) :=
            hget_eq ts_ext hadj _ _
          have hu_val : u₁ = ts_ext[r₂.val]'(by rw [hExtLen]; exact hr2_0) := by linarith
          rw [hu_val]
      · exact Or.inl heq
      · right; right
        rcases lt_or_eq_of_le (show r₂.val + 1 ≤ r₁.val by omega) with hgap | hadj
        · exfalso
          have hlt_ext := hExtLt (r₂.val + 1) r₁.val hr2_1 hr1_0 hgap
          linarith
        · refine ⟨hadj, ?_⟩
          rw [hP_getD r₁.val hr1_0]
          have hsame : ts_ext[r₂.val + 1]'(by rw [hExtLen]; exact hr2_1) =
              ts_ext[r₁.val]'(by rw [hExtLen]; exact hr1_0) :=
            hget_eq ts_ext hadj _ _
          have hu_val : u₁ = ts_ext[r₁.val]'(by rw [hExtLen]; exact hr1_0) := by linarith
          rw [hu_val]

  
  obtain ⟨_, cells, hPart, hAff⟩ := hPA
  let planes : List (R3 × ℝ) := cells.flatten
  have hn3 : 3 ≤ V.length := hSimp.1
  have hn_pos : 0 < V.length := by omega

  
  let B : Fin V.length → List R3 := fun i =>
    subdivEdge planes (V[i.val]'i.isLt) (V[(i.val + 1) % V.length]'(Nat.mod_lt _ hn_pos))
  let P_blk : Fin V.length → List R3 := fun i =>
    B i ++ [V[(i.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)]
  have hBlkProps := fun (i : Fin V.length) =>
    hSubdivEdge planes (V[i.val]'i.isLt) (V[(i.val + 1) % V.length]'(Nat.mod_lt _ hn_pos))
      (hSimp.2.1 i)

  let Ls : List (List R3) := (List.finRange V.length).map B
  let U : List R3 := Ls.flatten

  have hLs_len : Ls.length = V.length := by simp [Ls]
  have hLs_get : ∀ (m : ℕ) (hm : m < V.length) (hmL : m < Ls.length),
      Ls[m]'hmL = B ⟨m, hm⟩ := by
    intro m _ _
    simp [Ls]

  have hFlatGet : ∀ (L : List (List R3)) (m : ℕ) (hm : m < L.length) (r : ℕ)
      (hr : r < (L[m]'hm).length),
      let off := ((L.take m).map List.length).sum
      ∃ hlt : off + r < L.flatten.length, L.flatten[off + r]'hlt = (L[m]'hm)[r]'hr := by
    intro L
    induction L with
    | nil =>
      intro m hm
      exact absurd hm (Nat.not_lt_zero m)
    | cons x xs ih =>
      intro m hm r hr
      cases m with
      | zero =>
        have hr' : r < x.length := hr
        have h0r : (((x :: xs).take 0).map List.length).sum + r = r := Nat.zero_add r
        have hlt_tot : (((x :: xs).take 0).map List.length).sum + r < (x :: xs).flatten.length := by
          rw [h0r, List.flatten_cons, List.length_append]
          omega
        refine ⟨hlt_tot, ?_⟩
        change (x ++ xs.flatten)[(((x :: xs).take 0).map List.length).sum + r]'hlt_tot = x[r]'hr'
        have hlt_rhs : r < (x ++ xs.flatten).length := by rw [List.length_append]; omega
        rw [hget_eq (x ++ xs.flatten) h0r hlt_tot hlt_rhs, List.getElem_append_left hr']
      | succ m' =>
        have hm' : m' < xs.length := Nat.lt_of_succ_lt_succ hm
        have hr' : r < (xs[m']'hm').length := hr
        obtain ⟨hlt', heq'⟩ := ih m' hm' r hr'
        have hsum : (((x :: xs).take (m' + 1)).map List.length).sum + r =
            x.length + (((xs.take m').map List.length).sum + r) := by
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
        have hlt_tot : (((x :: xs).take (m' + 1)).map List.length).sum + r <
            (x :: xs).flatten.length := by
          rw [hsum, List.flatten_cons, List.length_append]
          omega
        refine ⟨hlt_tot, ?_⟩
        change (x ++ xs.flatten)[(((x :: xs).take (m' + 1)).map List.length).sum + r]'hlt_tot =
          (xs[m']'hm')[r]'hr'
        have hlt_rhs : x.length + (((xs.take m').map List.length).sum + r) <
            (x ++ xs.flatten).length := by
          rw [List.length_append]
          omega
        rw [hget_eq (x ++ xs.flatten) hsum hlt_tot hlt_rhs,
          List.getElem_append_right (Nat.le_add_right _ _)]
        have hsub : x.length + (((xs.take m').map List.length).sum + r) - x.length =
            ((xs.take m').map List.length).sum + r := Nat.add_sub_cancel_left _ _
        exact (hget_eq xs.flatten hsub _ hlt').trans heq'

  let off : ℕ → ℕ := fun m => ((Ls.take m).map List.length).sum
  have hoff0 : off 0 = 0 := rfl
  have hoff_n : off V.length = U.length := by
    dsimp only [off, U]
    have htake : Ls.take V.length = Ls := List.take_of_length_le (by rw [hLs_len])
    rw [htake, List.length_flatten]
  have hoff_succ : ∀ (m : ℕ) (hm : m < V.length), off (m + 1) = off m + (B ⟨m, hm⟩).length := by
    intro m hm
    dsimp only [off]
    have hmL : m < Ls.length := by rw [hLs_len]; exact hm
    rw [List.take_succ_eq_append_getElem hmL, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, hLs_get m hm hmL]
  have hoff_succ_fin : ∀ i : Fin V.length, off (i.val + 1) = off i.val + (B i).length :=
    fun i => hoff_succ i.val i.isLt
  have hoff_step_pos : ∀ (m : ℕ) (hm : m < V.length), off m + 1 ≤ off (m + 1) := by
    intro m hm
    rw [hoff_succ m hm]
    have h1 : 1 ≤ (B ⟨m, hm⟩).length := (hBlkProps ⟨m, hm⟩).1
    omega
  have hoff_mono : ∀ m₁ m₂, m₁ ≤ m₂ → m₂ ≤ V.length → off m₁ ≤ off m₂ := by
    intro m₁ m₂ h12 h2n
    induction m₂ with
    | zero =>
      have hm1 : m₁ = 0 := by omega
      subst hm1; exact le_rfl
    | succ m₂' ih =>
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega))
          (le_trans (Nat.le_succ _) (hoff_step_pos m₂' (by omega)))
  have hoff_strict : ∀ m₁ m₂, m₁ < m₂ → m₂ ≤ V.length → off m₁ < off m₂ := by
    intro m₁ m₂ h12 h2n
    calc off m₁ < off m₁ + 1 := Nat.lt_succ_self _
      _ ≤ off (m₁ + 1) := hoff_step_pos m₁ (by omega)
      _ ≤ off m₂ := hoff_mono (m₁ + 1) m₂ h12 h2n
  have hoff_ge_id : ∀ m, m ≤ V.length → m ≤ off m := by
    intro m hmn
    induction m with
    | zero => omega
    | succ m' ih =>
      have h1 := ih (by omega)
      have h2 := hoff_step_pos m' (by omega)
      omega
  have hM3 : 3 ≤ U.length := by
    rw [← hoff_n]
    exact le_trans hn3 (hoff_ge_id V.length (le_refl _))
  have hM_pos : 0 < U.length := by omega

  have hIdxLt : ∀ (i : Fin V.length) (r : Fin (B i).length), off i.val + r.val < U.length := by
    intro i r
    calc off i.val + r.val
        < off i.val + (B i).length := Nat.add_lt_add_left r.isLt _
      _ = off (i.val + 1) := (hoff_succ_fin i).symm
      _ ≤ off V.length := hoff_mono (i.val + 1) V.length i.isLt (le_refl _)
      _ = U.length := hoff_n
  let idx : ∀ (i : Fin V.length), Fin (B i).length → Fin U.length :=
    fun i r => ⟨off i.val + r.val, hIdxLt i r⟩

  have hU_idx_val : ∀ (i : Fin V.length) (r : Fin (B i).length),
      U[(idx i r).val]'(idx i r).isLt = (P_blk i).getD r.val 0 := by
    intro i r
    have hiL : i.val < Ls.length := by rw [hLs_len]; exact i.isLt
    have hr_ls : r.val < (Ls[i.val]'hiL).length := by
      rw [hLs_get i.val i.isLt hiL]; exact r.isLt
    obtain ⟨hlt_f, heq_f⟩ := hFlatGet Ls i.val hiL r.val hr_ls
    have hU_eq : U[(idx i r).val]'(idx i r).isLt = (Ls[i.val]'hiL)[r.val]'hr_ls :=
      (hget_eq U rfl (idx i r).isLt hlt_f).trans heq_f
    rw [hU_eq]
    have hBi_eq : (Ls[i.val]'hiL)[r.val]'hr_ls = (B i)[r.val]'r.isLt := by
      have hL : Ls[i.val]'hiL = B i := hLs_get i.val i.isLt hiL
      exact (hgetD_R3 (Ls[i.val]'hiL) r.val hr_ls).symm.trans
        ((congrArg (fun l : List R3 => l.getD r.val 0) hL).trans (hgetD_R3 (B i) r.val r.isLt))
    rw [hBi_eq]
    dsimp only [P_blk]
    rw [hgetD_R3 _ r.val (by rw [List.length_append]; exact Nat.lt_add_right 1 r.isLt),
      List.getElem_append_left r.isLt]

  have hIdx_surj : ∀ k : Fin U.length,
      ∃ (i : Fin V.length) (r : Fin (B i).length), idx i r = k := by
    intro k
    have hFindBlk : ∀ (m : ℕ) (hm : m ≤ V.length), k.val < off m →
        ∃ (i_val : ℕ) (hi : i_val < m), off i_val ≤ k.val ∧ k.val < off (i_val + 1) := by
      intro m
      induction m with
      | zero =>
        intro _ hlt
        rw [hoff0] at hlt; omega
      | succ m' ih =>
        intro hm hlt
        by_cases hlt' : k.val < off m'
        · obtain ⟨i_val, hi, hmem⟩ := ih (by omega) hlt'
          exact ⟨i_val, by omega, hmem⟩
        · exact ⟨m', Nat.lt_succ_self m', ⟨Nat.le_of_not_lt hlt', hlt⟩⟩
    obtain ⟨i_val, hi_lt, hlo, hhi⟩ :=
      hFindBlk V.length (le_refl _) (by rw [hoff_n]; exact k.isLt)
    let i : Fin V.length := ⟨i_val, hi_lt⟩
    have hhi' : k.val < off i_val + (B i).length := by rwa [← hoff_succ i_val hi_lt]
    let r : Fin (B i).length := ⟨k.val - off i_val, Nat.sub_lt_left_of_lt_add hlo hhi'⟩
    refine ⟨i, r, ?_⟩
    ext
    dsimp only [idx, i, r]
    omega

  have hIdx_succ_in : ∀ (i : Fin V.length) (r : Fin (B i).length)
      (hr1 : r.val + 1 < (B i).length),
      ((idx i r).val + 1) % U.length = (idx i ⟨r.val + 1, hr1⟩).val := by
    intro i r hr1
    have hltM : (idx i r).val + 1 < U.length := by
      dsimp only [idx]
      have h := hIdxLt i ⟨r.val + 1, hr1⟩
      omega
    rw [Nat.mod_eq_of_lt hltM]
    dsimp only [idx]
    omega

  have hIdx_succ_end : ∀ (i : Fin V.length) (r : Fin (B i).length),
      r.val + 1 = (B i).length →
      let i_next : Fin V.length := ⟨(i.val + 1) % V.length, Nat.mod_lt _ hn_pos⟩
      ((idx i r).val + 1) % U.length = (idx i_next ⟨0, (hBlkProps i_next).1⟩).val := by
    intro i r hrend i_next
    have hk1 : (idx i r).val + 1 = off (i.val + 1) := by
      dsimp only [idx]
      rw [hoff_succ_fin i]
      omega
    rw [hk1]
    dsimp only [idx, i_next]
    rw [Nat.add_zero]
    rcases lt_or_eq_of_le (show i.val + 1 ≤ V.length by omega) with hlt_n | heq_n
    · rw [Nat.mod_eq_of_lt hlt_n]
      have hoff_lt : off (i.val + 1) < U.length := by
        rw [← hoff_n]
        exact hoff_strict (i.val + 1) V.length hlt_n (le_refl _)
      exact Nat.mod_eq_of_lt hoff_lt
    · rw [heq_n, hoff_n, Nat.mod_self, Nat.mod_self, hoff0]

  have hU_next_val : ∀ (i : Fin V.length) (r : Fin (B i).length),
      U[((idx i r).val + 1) % U.length]'(Nat.mod_lt _ hM_pos) = (P_blk i).getD (r.val + 1) 0 := by
    intro i r
    have hr_bound : r.val < (B i).length := r.isLt
    rcases lt_or_eq_of_le (show r.val + 1 ≤ (B i).length by omega) with hr1 | hrend
    · have hmod := hIdx_succ_in i r hr1
      rw [hget_eq U hmod _ (idx i ⟨r.val + 1, hr1⟩).isLt]
      exact hU_idx_val i ⟨r.val + 1, hr1⟩
    · let i_next : Fin V.length := ⟨(i.val + 1) % V.length, Nat.mod_lt _ hn_pos⟩
      have hmod := hIdx_succ_end i r hrend
      rw [hget_eq U hmod _ (idx i_next ⟨0, (hBlkProps i_next).1⟩).isLt,
        hU_idx_val i_next ⟨0, (hBlkProps i_next).1⟩,
        (hBlkProps i_next).2.1, hrend, (hBlkProps i).2.2.1]

  have hEdgeUnionU : plEdgeUnion U = plEdgeUnion V := by
    ext z
    simp only [plEdgeUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hz⟩
      obtain ⟨i, r, rfl⟩ := hIdx_surj k
      rw [hU_idx_val i r, hU_next_val i r] at hz
      refine ⟨i, ?_⟩
      rw [← (hBlkProps i).2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨r, hz⟩
    · rintro ⟨i, hz⟩
      rw [← (hBlkProps i).2.2.2.2.1, Set.mem_iUnion] at hz
      rcases hz with ⟨r, hz⟩
      refine ⟨idx i r, ?_⟩
      rwa [hU_idx_val i r, hU_next_val i r]

  have hUnsplitU : ∀ (k : Fin U.length) (p : R3 × ℝ), p ∈ planes →
      ¬ strictSplitsSeg p (U[k.val]'k.isLt) (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) := by
    intro k p hp
    obtain ⟨i, r, rfl⟩ := hIdx_surj k
    rw [hU_idx_val i r, hU_next_val i r]
    exact (hBlkProps i).2.2.2.1 r p hp

  
  have hAdjBlockInter : ∀ (i₁ : Fin V.length) (r₁ : Fin (B i₁).length)
      (i₂ : Fin V.length) (r₂ : Fin (B i₂).length) (z : R3),
      (i₁.val + 1) % V.length = i₂.val →
      z ∈ segment ℝ (U[(idx i₁ r₁).val]'(idx i₁ r₁).isLt)
            (U[((idx i₁ r₁).val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) →
      z ∈ segment ℝ (U[(idx i₂ r₂).val]'(idx i₂ r₂).isLt)
            (U[((idx i₂ r₂).val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) →
      ((idx i₁ r₁).val + 1) % U.length = (idx i₂ r₂).val ∧
        z = U[(idx i₂ r₂).val]'(idx i₂ r₂).isLt := by
    intro i₁ r₁ i₂ r₂ z h12 hz1 hz2
    rw [hU_idx_val i₁ r₁, hU_next_val i₁ r₁] at hz1
    rw [hU_idx_val i₂ r₂, hU_next_val i₂ r₂] at hz2
    have hzV1 : z ∈ segment ℝ (V[i₁.val]'i₁.isLt)
        (V[(i₁.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
      rw [← (hBlkProps i₁).2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨r₁, hz1⟩
    have hzV2 : z ∈ segment ℝ (V[i₂.val]'i₂.isLt)
        (V[(i₂.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
      rw [← (hBlkProps i₂).2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨r₂, hz2⟩
    have hmod2 : (i₂.val + 1) % V.length = (i₁.val + 2) % V.length := by
      calc (i₂.val + 1) % V.length
          = ((i₁.val + 1) % V.length + 1) % V.length := by rw [← h12]
        _ = (i₁.val + 1 + 1) % V.length := Nat.mod_add_mod _ _ _
    have hzV2' : z ∈ segment ℝ (V[(i₁.val + 1) % V.length]'(Nat.mod_lt _ hn_pos))
        (V[(i₁.val + 2) % V.length]'(Nat.mod_lt _ hn_pos)) := by
      rwa [hget_eq V h12.symm i₂.isLt (Nat.mod_lt _ hn_pos),
        hget_eq V hmod2 (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos)] at hzV2
    have hz_eq : z = V[(i₁.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) :=
      Set.mem_singleton_iff.mp (hSimp.2.2.1 i₁ ⟨hzV1, hzV2'⟩)
    have hY1_in := hz1
    rw [hz_eq] at hY1_in
    have hr1_end : r₁.val + 1 = (B i₁).length :=
      ((hBlkProps i₁).2.2.2.2.2.2.1 r₁).2 hY1_in
    have hz_eq2 : z = V[i₂.val]'i₂.isLt :=
      hz_eq.trans (hget_eq V h12 (Nat.mod_lt _ hn_pos) i₂.isLt)
    have hX2_in := hz2
    rw [hz_eq2] at hX2_in
    have hr2_zero : r₂.val = 0 :=
      ((hBlkProps i₂).2.2.2.2.2.2.1 r₂).1 hX2_in
    have hsucc := hIdx_succ_end i₁ r₁ hr1_end
    have hidx_eq : (idx ⟨(i₁.val + 1) % V.length, Nat.mod_lt _ hn_pos⟩
        ⟨0, (hBlkProps ⟨(i₁.val + 1) % V.length, Nat.mod_lt _ hn_pos⟩).1⟩).val =
          (idx i₂ r₂).val := by
      dsimp only [idx]
      rw [h12, hr2_zero]
    refine ⟨hsucc.trans hidx_eq, ?_⟩
    rw [hU_idx_val i₂ r₂, hr2_zero, (hBlkProps i₂).2.1]
    exact hz_eq2

  have hEdgeInterU : ∀ (k₁ k₂ : Fin U.length) (z : R3),
      z ∈ segment ℝ (U[k₁.val]'k₁.isLt) (U[(k₁.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) ∩
          segment ℝ (U[k₂.val]'k₂.isLt) (U[(k₂.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) →
      k₁.val = k₂.val ∨
      ((k₁.val + 1) % U.length = k₂.val ∧ z = U[k₂.val]'k₂.isLt) ∨
      ((k₂.val + 1) % U.length = k₁.val ∧ z = U[k₁.val]'k₁.isLt) := by
    intro k₁ k₂ z ⟨hz1, hz2⟩
    obtain ⟨i₁, r₁, rfl⟩ := hIdx_surj k₁
    obtain ⟨i₂, r₂, rfl⟩ := hIdx_surj k₂
    by_cases hi_eq : i₁ = i₂
    · subst hi_eq
      have hz1' := hz1
      have hz2' := hz2
      rw [hU_idx_val i₁ r₁, hU_next_val i₁ r₁] at hz1'
      rw [hU_idx_val i₁ r₂, hU_next_val i₁ r₂] at hz2'
      rcases (hBlkProps i₁).2.2.2.2.2.2.2 r₁ r₂ z ⟨hz1', hz2'⟩ with
        hreq | ⟨hr12, hzeq⟩ | ⟨hr21, hzeq⟩
      · left
        have hr_fin : r₁ = r₂ := Fin.ext hreq
        rw [hr_fin]
      · right; left
        have hr2_bound : r₂.val < (B i₁).length := r₂.isLt
        have hr1_lt : r₁.val + 1 < (B i₁).length := by omega
        have hsucc := hIdx_succ_in i₁ r₁ hr1_lt
        have hr_fin : (⟨r₁.val + 1, hr1_lt⟩ : Fin (B i₁).length) = r₂ := Fin.ext hr12
        rw [hr_fin] at hsucc
        refine ⟨hsucc, ?_⟩
        rw [hU_idx_val i₁ r₂]
        exact hzeq
      · right; right
        have hr1_bound : r₁.val < (B i₁).length := r₁.isLt
        have hr2_lt : r₂.val + 1 < (B i₁).length := by omega
        have hsucc := hIdx_succ_in i₁ r₂ hr2_lt
        have hr_fin : (⟨r₂.val + 1, hr2_lt⟩ : Fin (B i₁).length) = r₁ := Fin.ext hr21
        rw [hr_fin] at hsucc
        refine ⟨hsucc, ?_⟩
        rw [hU_idx_val i₁ r₁]
        exact hzeq
    · by_cases h12 : (i₁.val + 1) % V.length = i₂.val
      · exact Or.inr (Or.inl (hAdjBlockInter i₁ r₁ i₂ r₂ z h12 hz1 hz2))
      · by_cases h21 : (i₂.val + 1) % V.length = i₁.val
        · exact Or.inr (Or.inr (hAdjBlockInter i₂ r₂ i₁ r₁ z h21 hz2 hz1))
        · exfalso
          have hi_val_ne : i₁.val ≠ i₂.val := fun h => hi_eq (Fin.ext h)
          rw [hU_idx_val i₁ r₁, hU_next_val i₁ r₁] at hz1
          rw [hU_idx_val i₂ r₂, hU_next_val i₂ r₂] at hz2
          have hzV1 : z ∈ segment ℝ (V[i₁.val]'i₁.isLt)
              (V[(i₁.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
            rw [← (hBlkProps i₁).2.2.2.2.1]; exact Set.mem_iUnion.mpr ⟨r₁, hz1⟩
          have hzV2 : z ∈ segment ℝ (V[i₂.val]'i₂.isLt)
              (V[(i₂.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
            rw [← (hBlkProps i₂).2.2.2.2.1]; exact Set.mem_iUnion.mpr ⟨r₂, hz2⟩
          exact Set.disjoint_left.mp (hSimp.2.2.2 i₁ i₂ hi_val_ne h12 h21) hzV1 hzV2

  have hModNe1 : ∀ k : ℕ, k < U.length → (k + 1) % U.length ≠ k := by
    intro k hk
    by_cases h1 : k + 1 < U.length
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have hk_eq : k + 1 = U.length := by omega
      rw [hk_eq, Nat.mod_self]; omega

  have hModNe2 : ∀ k : ℕ, k < U.length → (k + 2) % U.length ≠ k := by
    intro k hk
    by_cases h2 : k + 2 < U.length
    · rw [Nat.mod_eq_of_lt h2]; omega
    · have hsub : k + 2 - U.length < U.length := by omega
      rw [Nat.mod_eq_sub_mod (by omega : k + 2 ≥ U.length), Nat.mod_eq_of_lt hsub]
      omega

  have hSimpU : SegmentSimple U := by
    refine ⟨hM3, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨i, r, rfl⟩ := hIdx_surj k
      rw [hU_idx_val i r, hU_next_val i r]
      exact (hBlkProps i).2.2.2.2.2.1 r
    · intro k z ⟨hz1, hz2⟩
      let k₂ : Fin U.length := ⟨(k.val + 1) % U.length, Nat.mod_lt _ hM_pos⟩
      have hk2_next : (k₂.val + 1) % U.length = (k.val + 2) % U.length := by
        dsimp only [k₂]
        exact Nat.mod_add_mod _ _ _
      have hz2' : z ∈ segment ℝ (U[k₂.val]'k₂.isLt)
          (U[(k₂.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) := by
        rwa [hget_eq U hk2_next (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos)]
      rcases hEdgeInterU k k₂ z ⟨hz1, hz2'⟩ with heq | ⟨_, hzeq⟩ | ⟨hback, _⟩
      · exact absurd heq.symm (hModNe1 k.val k.isLt)
      · exact Set.mem_singleton_iff.mpr hzeq
      · rw [hk2_next] at hback
        exact absurd hback (hModNe2 k.val k.isLt)
    · intro k₁ k₂ hne h12 h21
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rcases hEdgeInterU k₁ k₂ z ⟨hz1, hz2⟩ with heq | ⟨ha12, _⟩ | ⟨ha21, _⟩
      · exact hne heq
      · exact h12 ha12
      · exact h21 ha21

  
  have hSubEdgeF : ∀ k : Fin U.length,
      F '' segment ℝ (U[k.val]'k.isLt) (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) =
        segment ℝ (F (U[k.val]'k.isLt)) (F (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos))) := by
    intro k
    let Z₀ : R3 := U[k.val]'k.isLt
    let Z₁ : R3 := U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)
    have hSegInU : segment ℝ Z₀ Z₁ ⊆ plEdgeUnion U := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨k, hx⟩
    have hSegInCube : segment ℝ Z₀ Z₁ ⊆ closedCube3 R :=
      hSegInU.trans (hEdgeUnionU.symm ▸ hInCube)
    let mid : R3 := (1 / 2 : ℝ) • Z₀ + (1 / 2 : ℝ) • Z₁
    have hmid_seg : mid ∈ segment ℝ Z₀ Z₁ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmid_cube : mid ∈ {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} := by
      rw [← hPart.2.2]
      exact hSegInCube hmid_seg
    obtain ⟨H_star, hH_mem, hmid_H⟩ := hmid_cube
    have hZ0_H : Z₀ ∈ polyCellSet H_star := by
      intro p hp
      have hp_pl : p ∈ planes := List.mem_flatten.mpr ⟨H_star, hH_mem, hp⟩
      have hno := hUnsplitU k p hp_pl
      have hm_le : inner ℝ p.1 mid ≤ p.2 := hmid_H p hp
      dsimp only [mid] at hm_le
      rw [inner_add_right, inner_smul_right, inner_smul_right] at hm_le
      by_contra hgt
      have hgt' : p.2 < inner ℝ p.1 Z₀ := lt_of_not_ge hgt
      exact hno (Or.inr ⟨by linarith, hgt'⟩)
    have hZ1_H : Z₁ ∈ polyCellSet H_star := by
      intro p hp
      have hp_pl : p ∈ planes := List.mem_flatten.mpr ⟨H_star, hH_mem, hp⟩
      have hno := hUnsplitU k p hp_pl
      have hm_le : inner ℝ p.1 mid ≤ p.2 := hmid_H p hp
      dsimp only [mid] at hm_le
      rw [inner_add_right, inner_smul_right, inner_smul_right] at hm_le
      by_contra hgt
      have hgt' : p.2 < inner ℝ p.1 Z₁ := lt_of_not_ge hgt
      exact hno (Or.inl ⟨by linarith, hgt'⟩)
    have hSeg_H : segment ℝ Z₀ Z₁ ⊆ polyCellSet H_star := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩ p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h0 := hZ0_H p hp
      have h1 := hZ1_H p hp
      calc a * inner ℝ p.1 Z₀ + b * inner ℝ p.1 Z₁
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left h0 ha) (mul_le_mul_of_nonneg_left h1 hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    obtain ⟨A, hEqA⟩ := hAff H_star hH_mem
    have hFZ0 : F Z₀ = A Z₀ := hEqA (hSeg_H (left_mem_segment ℝ Z₀ Z₁))
    have hFZ1 : F Z₁ = A Z₁ := hEqA (hSeg_H (right_mem_segment ℝ Z₀ Z₁))
    rw [(hEqA.mono hSeg_H).image_eq, image_segment ℝ A Z₀ Z₁, hFZ0, hFZ1]

  
  let Q : List (ℝ × ℝ) := U.map (fun x => (F x 0, F x 1))
  have hQ_len : Q.length = U.length := by simp [Q]

  have hInjLift : Function.Injective puncLiftSq4 := by
    intro p₁ p₂ hEq
    have h0 : (puncLiftSq4 p₁) 0 = (puncLiftSq4 p₂) 0 := congrArg (fun w : R3 => w 0) hEq
    have h1 : (puncLiftSq4 p₁) 1 = (puncLiftSq4 p₂) 1 := congrArg (fun w : R3 => w 1) hEq
    simp only [puncLiftSq4, BraidClosure.mkR3, WithLp.ofLp_toLp] at h0 h1
    norm_num at h0 h1
    exact Prod.ext h0 h1

  have hLiftCombo : ∀ (p₀ p₁ : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      puncLiftSq4 (a • p₀ + b • p₁) = a • puncLiftSq4 p₀ + b • puncLiftSq4 p₁ := by
    intro p₀ p₁ a b hab
    ext j
    fin_cases j <;> simp [puncLiftSq4, BraidClosure.mkR3]
    linarith

  have hLiftSeg : ∀ p₀ p₁ : ℝ × ℝ,
      puncLiftSq4 '' segment ℝ p₀ p₁ = segment ℝ (puncLiftSq4 p₀) (puncLiftSq4 p₁) := by
    intro p₀ p₁
    ext w
    constructor
    · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, hab, (hLiftCombo p₀ p₁ a b hab).symm⟩
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a • p₀ + b • p₁, ⟨a, b, ha, hb, hab, rfl⟩, hLiftCombo p₀ p₁ a b hab⟩

  have hVertTop : ∀ (m : ℕ) (hm : m < U.length),
      (F (U[m]'hm)) 2 = 4 ∧ |(F (U[m]'hm)) 0| < 4 ∧ |(F (U[m]'hm)) 1| < 4 := by
    intro m hm
    have hmemU : U[m]'hm ∈ plEdgeUnion U :=
      Set.mem_iUnion.mpr ⟨⟨m, hm⟩, left_mem_segment ℝ _ _⟩
    have hmemV : U[m]'hm ∈ plEdgeUnion V := hEdgeUnionU ▸ hmemU
    exact hTopPlane (Set.mem_image_of_mem F hmemV)

  have hQ_lift : ∀ (m : ℕ) (hmQ : m < Q.length) (hmU : m < U.length),
      puncLiftSq4 (Q[m]'hmQ) = F (U[m]'hmU) := by
    intro m hmQ hmU
    have hQget : Q[m]'hmQ = (F (U[m]'hmU) 0, F (U[m]'hmU) 1) := by
      dsimp only [Q]
      rw [List.getElem_map]
    rw [hQget]
    ext j
    fin_cases j <;> simp [puncLiftSq4, BraidClosure.mkR3]
    exact ((hVertTop m hmU).1).symm

  have hEdgeQ_eq_F : ∀ i : Fin Q.length,
      let k : Fin U.length := ⟨i.val, by rw [← hQ_len]; exact i.isLt⟩
      puncLiftSq4 '' segment ℝ (Q[i.val]'i.isLt)
          (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        F '' segment ℝ (U[k.val]'k.isLt) (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) := by
    intro i k
    have hm1Q : (i.val + 1) % Q.length < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    have hm1U : (i.val + 1) % Q.length < U.length := by rwa [← hQ_len]
    rw [hLiftSeg, hQ_lift i.val i.isLt k.isLt, hQ_lift ((i.val + 1) % Q.length) hm1Q hm1U]
    have hmod : (i.val + 1) % Q.length = (k.val + 1) % U.length := by
      change (k.val + 1) % Q.length = (k.val + 1) % U.length
      rw [hQ_len]
    rw [hget_eq U hmod hm1U (Nat.mod_lt _ hM_pos), hSubEdgeF k]

  refine ⟨Q, ?_, ?_, ?_⟩
  · 
    refine ⟨by rw [hQ_len]; exact hM3, ?_, ?_, ?_⟩
    · intro i hEqQ
      let k : Fin U.length := ⟨i.val, by rw [← hQ_len]; exact i.isLt⟩
      have hm1Q : (i.val + 1) % Q.length < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hm1U : (i.val + 1) % Q.length < U.length := by rwa [← hQ_len]
      have hLiftEq : puncLiftSq4 (Q[i.val]'i.isLt) = puncLiftSq4 (Q[(i.val + 1) % Q.length]'hm1Q) :=
        congrArg puncLiftSq4 hEqQ
      rw [hQ_lift i.val i.isLt k.isLt, hQ_lift ((i.val + 1) % Q.length) hm1Q hm1U] at hLiftEq
      have hmod : (i.val + 1) % Q.length = (k.val + 1) % U.length := by
        change (k.val + 1) % Q.length = (k.val + 1) % U.length
        rw [hQ_len]
      rw [hget_eq U hmod hm1U (Nat.mod_lt _ hM_pos)] at hLiftEq
      exact hSimpU.2.1 k (hInj hLiftEq)
    · intro i p ⟨hp1, hp2⟩
      let k : Fin U.length := ⟨i.val, by rw [← hQ_len]; exact i.isLt⟩
      let i₂ : Fin Q.length := ⟨(i.val + 1) % Q.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      have hi2_next : (i₂.val + 1) % Q.length = (i.val + 2) % Q.length :=
        Nat.mod_add_mod _ _ _
      have hp2' : p ∈ segment ℝ (Q[i₂.val]'i₂.isLt)
          (Q[(i₂.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))) := by
        rwa [hget_eq Q hi2_next (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
      have hw1 : puncLiftSq4 p ∈ F '' segment ℝ (U[k.val]'k.isLt)
          (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) := by
        rw [← hEdgeQ_eq_F i]
        exact Set.mem_image_of_mem puncLiftSq4 hp1
      let k₂ : Fin U.length := ⟨i₂.val, by rw [← hQ_len]; exact i₂.isLt⟩
      have hw2 : puncLiftSq4 p ∈ F '' segment ℝ (U[k₂.val]'k₂.isLt)
          (U[(k₂.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) := by
        rw [← hEdgeQ_eq_F i₂]
        exact Set.mem_image_of_mem puncLiftSq4 hp2'
      have hk2_val : k₂.val = (k.val + 1) % U.length := by
        change (k.val + 1) % Q.length = (k.val + 1) % U.length
        rw [hQ_len]
      have hk2_next : (k₂.val + 1) % U.length = (k.val + 2) % U.length := by
        rw [hk2_val]; exact Nat.mod_add_mod _ _ _
      have hw2' : puncLiftSq4 p ∈ F '' segment ℝ (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos))
          (U[(k.val + 2) % U.length]'(Nat.mod_lt _ hM_pos)) := by
        rwa [hget_eq U hk2_val k₂.isLt (Nat.mod_lt _ hM_pos),
          hget_eq U hk2_next (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos)] at hw2
      have hw_inter : puncLiftSq4 p ∈ F '' (
          segment ℝ (U[k.val]'k.isLt) (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) ∩
          segment ℝ (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos))
            (U[(k.val + 2) % U.length]'(Nat.mod_lt _ hM_pos))) := by
        rw [Set.image_inter hInj]
        exact ⟨hw1, hw2'⟩
      rcases hw_inter with ⟨x, hx_inter, hx_eq⟩
      have hx_val : x = U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos) :=
        Set.mem_singleton_iff.mp (hSimpU.2.2.1 k hx_inter)
      rw [hx_val] at hx_eq
      have hm1Q : (i.val + 1) % Q.length < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hm1U : (i.val + 1) % Q.length < U.length := by rwa [← hQ_len]
      have hLiftTarget : F (U[(k.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) =
          puncLiftSq4 (Q[(i.val + 1) % Q.length]'hm1Q) := by
        rw [hQ_lift ((i.val + 1) % Q.length) hm1Q hm1U,
          hget_eq U hk2_val hm1U (Nat.mod_lt _ hM_pos)]
      rw [hLiftTarget] at hx_eq
      exact Set.mem_singleton_iff.mpr (hInjLift hx_eq.symm)
    · intro i j hne h12 h21
      rw [Set.disjoint_left]
      intro p hp1 hp2
      let k₁ : Fin U.length := ⟨i.val, by rw [← hQ_len]; exact i.isLt⟩
      let k₂ : Fin U.length := ⟨j.val, by rw [← hQ_len]; exact j.isLt⟩
      have hw1 : puncLiftSq4 p ∈ F '' segment ℝ (U[k₁.val]'k₁.isLt)
          (U[(k₁.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) := by
        rw [← hEdgeQ_eq_F i]; exact Set.mem_image_of_mem puncLiftSq4 hp1
      have hw2 : puncLiftSq4 p ∈ F '' segment ℝ (U[k₂.val]'k₂.isLt)
          (U[(k₂.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) := by
        rw [← hEdgeQ_eq_F j]; exact Set.mem_image_of_mem puncLiftSq4 hp2
      have hw_inter : puncLiftSq4 p ∈ F '' (
          segment ℝ (U[k₁.val]'k₁.isLt) (U[(k₁.val + 1) % U.length]'(Nat.mod_lt _ hM_pos)) ∩
          segment ℝ (U[k₂.val]'k₂.isLt) (U[(k₂.val + 1) % U.length]'(Nat.mod_lt _ hM_pos))) := by
        rw [Set.image_inter hInj]; exact ⟨hw1, hw2⟩
      rcases hw_inter with ⟨x, ⟨hx1, hx2⟩, _⟩
      have hk12 : (k₁.val + 1) % U.length ≠ k₂.val := by
        change (i.val + 1) % U.length ≠ j.val
        rw [← hQ_len]; exact h12
      have hk21 : (k₂.val + 1) % U.length ≠ k₁.val := by
        change (j.val + 1) % U.length ≠ i.val
        rw [← hQ_len]; exact h21
      exact Set.disjoint_left.mp (hSimpU.2.2.2 k₁ k₂ hne hk12 hk21) hx1 hx2
  · 
    intro q hq
    rcases List.mem_map.mp hq with ⟨x, hxU, rfl⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hxU
    exact (hVertTop m hm).2
  · 
    rw [← hEdgeUnionU]
    dsimp only [polyEdgeSet2D, plEdgeUnion]
    rw [Set.image_iUnion, Set.image_iUnion]
    ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hw⟩
      refine ⟨⟨i.val, by rw [← hQ_len]; exact i.isLt⟩, ?_⟩
      rwa [← hEdgeQ_eq_F i]
    · rintro ⟨k, hw⟩
      let i : Fin Q.length := ⟨k.val, by rw [hQ_len]; exact k.isLt⟩
      refine ⟨i, ?_⟩
      rwa [hEdgeQ_eq_F i]


theorem top_pyramid_sq4_cone_lift (hSplitCube : ∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x))
    (Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ)
    (hPA2 : IsPAHomeoSq4 Φ₂ Φ₂_inv) :
    IsGlobalPLHomeoR3 (puncTopPyrLift Φ₂) (puncTopPyrLift Φ₂_inv) ∧
    (puncTopPyrLift Φ₂) '' closedCube3 4 = closedCube3 4 ∧
    (puncTopPyrLift Φ₂) '' plCubeBdry 4 = plCubeBdry 4 ∧
    puncTopPyrLift Φ₂ (BraidClosure.mkR3 0 0 (-4)) = BraidClosure.mkR3 0 0 (-4) ∧
    (∀ p ∈ closedSquare2 4, puncTopPyrLift Φ₂ (puncLiftSq4 p) = puncLiftSq4 (Φ₂ p)) :=
by
  rcases hPA2 with ⟨hCont₂, hCont₂_inv, hMaps₂, hMaps₂_inv, hLeft₂, hRight₂, hBdry₂,
    ⟨lines₂, hLines₂⟩, ⟨lines₂_inv, hLines₂_inv⟩⟩
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMkSelf : ∀ w : R3, BraidClosure.mkR3 (w 0) (w 1) (w 2) = w := by
    intro w
    ext i
    fin_cases i <;> rfl
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (c : ℝ) (a : R3) (i : Fin 3), (c • a) i = c * a i := fun _ _ _ => rfl
  have hZeroApp : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
  have hInnerMkR3 : ∀ (a b c : ℝ) (w : R3),
      inner ℝ (BraidClosure.mkR3 a b c) w = a * w 0 + b * w 1 + c * w 2 := by
    intro a b c w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hBdry₂_inv : ∀ q ∈ closedSquare2 4, max (|q.1|) (|q.2|) = 4 → Φ₂_inv q = q := by
    intro q hq hmax
    calc Φ₂_inv q = Φ₂_inv (Φ₂ q) := by rw [hBdry₂ q hq hmax]
      _ = q := hLeft₂ q hq

  let K_pos : Set R3 := {w : R3 | 0 < w 2 ∧ |w 0| ≤ w 2 ∧ |w 1| ≤ w 2}
  let K_top : Set R3 := {w : R3 | 0 ≤ w 2 ∧ |w 0| ≤ w 2 ∧ |w 1| ≤ w 2}
  let E_ext : Set R3 := {w : R3 | w 2 ≤ 0 ∨ w 2 ≤ |w 0| ∨ w 2 ≤ |w 1|}
  let π_sq : R3 → ℝ × ℝ := fun w => (4 * w 0 / w 2, 4 * w 1 / w 2)

  have hLiftPos : ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (w : R3), w ∈ K_pos →
      puncTopPyrLift Φ w =
        BraidClosure.mkR3 (w 2 / 4 * (Φ (π_sq w)).1) (w 2 / 4 * (Φ (π_sq w)).2) (w 2) := by
    intro Φ w hw
    unfold puncTopPyrLift
    split_ifs with h
    · rfl
    · exact absurd hw h
  have hLiftNeg : ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (w : R3), w ∉ K_pos →
      puncTopPyrLift Φ w = w := by
    intro Φ w hw
    unfold puncTopPyrLift
    split_ifs with h
    · exact absurd h hw
    · rfl

  have hProjInSq : ∀ w ∈ K_pos, π_sq w ∈ closedSquare2 4 := by
    rintro w ⟨hw2, hw0, hw1⟩
    refine ⟨?_, ?_⟩
    · change |4 * w 0 / w 2| ≤ 4
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hw2,
        div_le_iff₀ hw2]
      linarith
    · change |4 * w 1 / w 2| ≤ 4
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hw2,
        div_le_iff₀ hw2]
      linarith

  have hLiftInKpos : ∀ (Φ : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
      ∀ w ∈ K_pos,
        puncTopPyrLift Φ w ∈ K_pos ∧
        (puncTopPyrLift Φ w) 2 = w 2 ∧
        π_sq (puncTopPyrLift Φ w) = Φ (π_sq w) := by
    intro Φ hMaps w hw
    rcases hMaps (hProjInSq w hw) with ⟨hq1, hq2⟩
    have hw2 : 0 < w 2 := hw.1
    have hw2_ne : w 2 ≠ 0 := ne_of_gt hw2
    have hw4_pos : 0 < w 2 / 4 := by linarith
    rw [hLiftPos Φ w hw]
    refine ⟨⟨?_, ?_, ?_⟩, hMk2 _ _ _, ?_⟩
    · rw [hMk2]
      exact hw2
    · rw [hMk0, hMk2, abs_mul, abs_of_pos hw4_pos]
      nlinarith
    · rw [hMk1, hMk2, abs_mul, abs_of_pos hw4_pos]
      nlinarith
    · dsimp only [π_sq]
      rw [hMk0, hMk1, hMk2]
      apply Prod.ext
      · dsimp only
        calc 4 * (w 2 / 4 * (Φ (4 * w 0 / w 2, 4 * w 1 / w 2)).1) / w 2
            = (Φ (4 * w 0 / w 2, 4 * w 1 / w 2)).1 * (w 2 / w 2) := by ring
          _ = (Φ (4 * w 0 / w 2, 4 * w 1 / w 2)).1 * 1 := by rw [div_self hw2_ne]
          _ = (Φ (4 * w 0 / w 2, 4 * w 1 / w 2)).1 := mul_one _
      · dsimp only
        calc 4 * (w 2 / 4 * (Φ (4 * w 0 / w 2, 4 * w 1 / w 2)).2) / w 2
            = (Φ (4 * w 0 / w 2, 4 * w 1 / w 2)).2 * (w 2 / w 2) := by ring
          _ = (Φ (4 * w 0 / w 2, 4 * w 1 / w 2)).2 * 1 := by rw [div_self hw2_ne]
          _ = (Φ (4 * w 0 / w 2, 4 * w 1 / w 2)).2 := mul_one _

  have hLiftRoundtrip : ∀ (Φ Ψ : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
      (∀ p ∈ closedSquare2 4, Ψ (Φ p) = p) →
      ∀ w : R3, puncTopPyrLift Ψ (puncTopPyrLift Φ w) = w := by
    intro Φ Ψ hMaps hInv w
    by_cases hw : w ∈ K_pos
    · obtain ⟨hw', hw'2, hπ'⟩ := hLiftInKpos Φ hMaps w hw
      have hw2_ne : w 2 ≠ 0 := ne_of_gt hw.1
      rw [hLiftPos Ψ (puncTopPyrLift Φ w) hw', hw'2, hπ', hInv (π_sq w) (hProjInSq w hw)]
      dsimp only [π_sq]
      have hc0 : w 2 / 4 * (4 * w 0 / w 2) = w 0 := by
        calc w 2 / 4 * (4 * w 0 / w 2) = w 0 * (w 2 / w 2) := by ring
          _ = w 0 * 1 := by rw [div_self hw2_ne]
          _ = w 0 := mul_one _
      have hc1 : w 2 / 4 * (4 * w 1 / w 2) = w 1 := by
        calc w 2 / 4 * (4 * w 1 / w 2) = w 1 * (w 2 / w 2) := by ring
          _ = w 1 * 1 := by rw [div_self hw2_ne]
          _ = w 1 := mul_one _
      rw [hc0, hc1, hMkSelf]
    · rw [hLiftNeg Φ w hw, hLiftNeg Ψ w hw]

  have hLiftCube : ∀ (Φ : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
      ∀ (R : ℝ) (w : R3), w ∈ closedCube3 R → puncTopPyrLift Φ w ∈ closedCube3 R := by
    intro Φ hMaps R w hw
    by_cases hK : w ∈ K_pos
    · obtain ⟨⟨hw'2_pos, hw'0, hw'1⟩, hw'2_eq, _⟩ := hLiftInKpos Φ hMaps w hK
      have hw2_le : |w 2| ≤ R := hw 2
      have hw2_abs : |w 2| = w 2 := abs_of_pos hK.1
      intro i
      fin_cases i
      · change |(puncTopPyrLift Φ w) 0| ≤ R
        linarith
      · change |(puncTopPyrLift Φ w) 1| ≤ R
        linarith
      · change |(puncTopPyrLift Φ w) 2| ≤ R
        rw [hw'2_eq]
        exact hw2_le
    · rw [hLiftNeg Φ w hK]
      exact hw

  have hLiftOpenCube : ∀ (Φ : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
      ∀ (R : ℝ) (w : R3), w ∈ openCube3 R → puncTopPyrLift Φ w ∈ openCube3 R := by
    intro Φ hMaps R w hw
    by_cases hK : w ∈ K_pos
    · obtain ⟨⟨hw'2_pos, hw'0, hw'1⟩, hw'2_eq, _⟩ := hLiftInKpos Φ hMaps w hK
      have hw2_lt : |w 2| < R := hw 2
      have hw2_abs : |w 2| = w 2 := abs_of_pos hK.1
      intro i
      fin_cases i
      · change |(puncTopPyrLift Φ w) 0| < R
        linarith
      · change |(puncTopPyrLift Φ w) 1| < R
        linarith
      · change |(puncTopPyrLift Φ w) 2| < R
        rw [hw'2_eq]
        exact hw2_lt
    · rw [hLiftNeg Φ w hK]
      exact hw

  have hLiftEqOnExt : ∀ (Φ : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
      (∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Φ p = p) →
      Set.EqOn (puncTopPyrLift Φ) id E_ext := by
    intro Φ _ hBdry w hwE
    change puncTopPyrLift Φ w = w
    by_cases hw : w ∈ K_pos
    · have hp_sq : π_sq w ∈ closedSquare2 4 := hProjInSq w hw
      have hw2 : 0 < w 2 := hw.1
      have hw2_ne : w 2 ≠ 0 := ne_of_gt hw2
      have hmax : max (|(π_sq w).1|) (|(π_sq w).2|) = 4 := by
        rcases hwE with hw2_le | hw0_ge | hw1_ge
        · linarith
        · have hw0_eq : |w 0| = w 2 := le_antisymm hw.2.1 hw0_ge
          have hp1 : |(π_sq w).1| = 4 := by
            change |4 * w 0 / w 2| = 4
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hw2,
              hw0_eq, mul_div_cancel_right₀ 4 hw2_ne]
          exact le_antisymm (max_le (le_of_eq hp1) hp_sq.2) (hp1 ▸ le_max_left _ _)
        · have hw1_eq : |w 1| = w 2 := le_antisymm hw.2.2 hw1_ge
          have hp2 : |(π_sq w).2| = 4 := by
            change |4 * w 1 / w 2| = 4
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hw2,
              hw1_eq, mul_div_cancel_right₀ 4 hw2_ne]
          exact le_antisymm (max_le hp_sq.1 (le_of_eq hp2)) (hp2 ▸ le_max_right _ _)
      rw [hLiftPos Φ w hw, hBdry (π_sq w) hp_sq hmax]
      dsimp only [π_sq]
      have hc0 : w 2 / 4 * (4 * w 0 / w 2) = w 0 := by
        calc w 2 / 4 * (4 * w 0 / w 2) = w 0 * (w 2 / w 2) := by ring
          _ = w 0 * 1 := by rw [div_self hw2_ne]
          _ = w 0 := mul_one _
      have hc1 : w 2 / 4 * (4 * w 1 / w 2) = w 1 := by
        calc w 2 / 4 * (4 * w 1 / w 2) = w 1 * (w 2 / w 2) := by ring
          _ = w 1 * 1 := by rw [div_self hw2_ne]
          _ = w 1 := mul_one _
      rw [hc0, hc1, hMkSelf]
    · exact hLiftNeg Φ w hw

  have hCont_coord : ∀ i : Fin 3, Continuous (fun w : R3 => w i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : Continuous (fun t : ℝ × ℝ × ℝ => BraidClosure.mkR3 t.1 t.2.1 t.2.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hClosed_Ktop : IsClosed K_top :=
    (isClosed_le continuous_const (hCont_coord 2)).inter
      ((isClosed_le (hCont_coord 0).abs (hCont_coord 2)).inter
        (isClosed_le (hCont_coord 1).abs (hCont_coord 2)))
  have hClosed_Eext : IsClosed E_ext :=
    (isClosed_le (hCont_coord 2) continuous_const).union
      ((isClosed_le (hCont_coord 2) (hCont_coord 0).abs).union
        (isClosed_le (hCont_coord 2) (hCont_coord 1).abs))
  have hCover : K_top ∪ E_ext = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases le_total 0 (w 2) with h2 | h2
    · rcases le_total (|w 0|) (w 2) with h0 | h0
      · rcases le_total (|w 1|) (w 2) with h1 | h1
        · exact Or.inl ⟨h2, h0, h1⟩
        · exact Or.inr (Or.inr (Or.inr h1))
      · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inl h2)

  have hLiftCont : ∀ (Φ : ℝ × ℝ → ℝ × ℝ),
      ContinuousOn Φ (closedSquare2 4) →
      Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
      (∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Φ p = p) →
      Continuous (puncTopPyrLift Φ) := by
    intro Φ hCont hMaps hBdry
    have hCont_Eext : ContinuousOn (puncTopPyrLift Φ) E_ext :=
      continuousOn_id.congr (hLiftEqOnExt Φ hMaps hBdry)
    have hZeroNotPos : (0 : R3) ∉ K_pos := by
      intro h0
      have h02 : (0 : ℝ) < (0 : R3) 2 := h0.1
      rw [hZeroApp 2] at h02
      exact lt_irrefl 0 h02
    have hLift0 : puncTopPyrLift Φ 0 = 0 := hLiftNeg Φ 0 hZeroNotPos
    have hNormBound : ∀ z : R3, ‖puncTopPyrLift Φ z‖ ≤ 2 * ‖z‖ := by
      intro z
      by_cases hz : z ∈ K_pos
      · set w' : R3 := puncTopPyrLift Φ z
        obtain ⟨⟨hw'2_pos, hw'0, hw'1⟩, hw'2_eq, _⟩ := hLiftInKpos Φ hMaps z hz
        have hz2_pos : 0 < z 2 := hz.1
        have hnorm_sq : ‖w'‖ ^ 2 = ∑ i : Fin 3, ‖w'.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w'
        rw [Fin.sum_univ_three] at hnorm_sq
        have hn0 : ‖w'.ofLp 0‖ ^ 2 = |w' 0| ^ 2 := by simp [Real.norm_eq_abs]
        have hn1 : ‖w'.ofLp 1‖ ^ 2 = |w' 1| ^ 2 := by simp [Real.norm_eq_abs]
        have hn2 : ‖w'.ofLp 2‖ ^ 2 = (z 2) ^ 2 := by
          rw [hw'2_eq, Real.norm_eq_abs, sq_abs]
        have hsq0 : |w' 0| ^ 2 ≤ (z 2) ^ 2 := by
          have h0_nn : 0 ≤ |w' 0| := abs_nonneg _
          rw [hw'2_eq] at hw'0
          nlinarith
        have hsq1 : |w' 1| ^ 2 ≤ (z 2) ^ 2 := by
          have h1_nn : 0 ≤ |w' 1| := abs_nonneg _
          rw [hw'2_eq] at hw'1
          nlinarith
        have hz2_le_norm : z 2 ≤ ‖z‖ := by
          have hcoord : |z 2| ≤ ‖z‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 2
          rwa [abs_of_pos hz2_pos] at hcoord
        have hz2_sq_le : (z 2) ^ 2 ≤ ‖z‖ ^ 2 := by
          have hnorm_nn : 0 ≤ ‖z‖ := norm_nonneg z
          nlinarith
        have hw'_nn : 0 ≤ ‖w'‖ := norm_nonneg w'
        have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
        nlinarith
      · rw [hLiftNeg Φ z hz]
        linarith [norm_nonneg z]
    have hContAt0 : ContinuousAt (puncTopPyrLift Φ) 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 2, by linarith, ?_⟩
      intro z hz_dist
      rw [dist_zero_right] at hz_dist
      rw [hLift0, dist_zero_right]
      linarith [hNormBound z]
    let U_pos : Set R3 := {z : R3 | 0 < z 2}
    have hOpen_Upos : IsOpen U_pos := isOpen_lt continuous_const (hCont_coord 2)
    have hInterK : K_top ∩ U_pos = K_pos := by
      ext z
      constructor
      · rintro ⟨⟨_, h0, h1⟩, h2⟩
        exact ⟨h2, h0, h1⟩
      · rintro ⟨h2, h0, h1⟩
        exact ⟨⟨le_of_lt h2, h0, h1⟩, h2⟩
    have hw2_ne_on : ∀ z ∈ K_pos, z 2 ≠ 0 := fun _ hz => ne_of_gt hz.1
    have hCont_π : ContinuousOn π_sq K_pos :=
      ((continuousOn_const.mul (hCont_coord 0).continuousOn).div
        (hCont_coord 2).continuousOn hw2_ne_on).prodMk
      ((continuousOn_const.mul (hCont_coord 1).continuousOn).div
        (hCont_coord 2).continuousOn hw2_ne_on)
    have hCont_Φπ : ContinuousOn (Φ ∘ π_sq) K_pos :=
      hCont.comp hCont_π hProjInSq
    let g : R3 → R3 := fun z =>
      BraidClosure.mkR3 (z 2 / 4 * (Φ (π_sq z)).1) (z 2 / 4 * (Φ (π_sq z)).2) (z 2)
    have hCont_z2_4 : ContinuousOn (fun z : R3 => z 2 / 4) K_pos :=
      (hCont_coord 2).continuousOn.div continuousOn_const (fun _ _ => by norm_num)
    have hCont_g : ContinuousOn g K_pos :=
      hCont_mkR3.comp_continuousOn
        ((hCont_z2_4.mul (continuous_fst.comp_continuousOn hCont_Φπ)).prodMk
          ((hCont_z2_4.mul (continuous_snd.comp_continuousOn hCont_Φπ)).prodMk
            (hCont_coord 2).continuousOn))
    have hCont_Kpos : ContinuousOn (puncTopPyrLift Φ) K_pos :=
      hCont_g.congr (fun z hz => hLiftPos Φ z hz)
    have hCont_Ktop : ContinuousOn (puncTopPyrLift Φ) K_top := by
      intro w hw
      rcases lt_or_eq_of_le hw.1 with hw_pos | hw_zero
      · have hw_Kpos : w ∈ K_pos := ⟨hw_pos, hw.2.1, hw.2.2⟩
        have hWithin : ContinuousWithinAt (puncTopPyrLift Φ) K_pos w := hCont_Kpos w hw_Kpos
        rw [← hInterK] at hWithin
        exact (continuousWithinAt_inter (hOpen_Upos.mem_nhds hw_pos)).mp hWithin
      · have hw2_eq0 : w 2 = 0 := hw_zero.symm
        have hw0_eq0 : w 0 = 0 := abs_nonpos_iff.mp (hw2_eq0 ▸ hw.2.1)
        have hw1_eq0 : w 1 = 0 := abs_nonpos_iff.mp (hw2_eq0 ▸ hw.2.2)
        have hw_eq0 : w = 0 := by
          ext i
          fin_cases i
          · exact hw0_eq0
          · exact hw1_eq0
          · exact hw2_eq0
        rw [hw_eq0]
        exact hContAt0.continuousWithinAt
    have hCont_univ : ContinuousOn (puncTopPyrLift Φ) Set.univ := by
      rw [← hCover]
      exact hCont_Ktop.union_of_isClosed hCont_Eext hClosed_Ktop hClosed_Eext
    exact continuousOn_univ.mp hCont_univ

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hLiftPA : ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (lines : List ((ℝ × ℝ) × ℝ)),
      Continuous (puncTopPyrLift Φ) →
      Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
      (∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Φ p = p) →
      (∀ C : Set (ℝ × ℝ), C ⊆ closedSquare2 4 → Convex ℝ C →
        (∀ l ∈ lines, (∀ p ∈ C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ C, l.2 ≤ dot2D l.1 p)) →
        IsAffine2DOn C Φ) →
      ∀ R : ℝ, 0 < R → IsPiecewiseAffineMapOn (closedCube3 R) (puncTopPyrLift Φ) := by
    intro Φ lines hContGlobal hMaps hBdry hLines R hR
    let p₀_pos : R3 × ℝ := (BraidClosure.mkR3 1 0 (-1), 0)
    let p₀_neg : R3 × ℝ := (BraidClosure.mkR3 (-1) 0 (-1), 0)
    let p₁_pos : R3 × ℝ := (BraidClosure.mkR3 0 1 (-1), 0)
    let p₁_neg : R3 × ℝ := (BraidClosure.mkR3 0 (-1) (-1), 0)
    let p_z : R3 × ℝ := (BraidClosure.mkR3 0 0 (-1), 0)
    let pyrPlanes : List (R3 × ℝ) := [p₀_pos, p₀_neg, p₁_pos, p₁_neg, p_z]
    let linePlanes : List (R3 × ℝ) :=
      lines.map (fun l => (BraidClosure.mkR3 (4 * l.1.1) (4 * l.1.2) (-l.2), 0))
    obtain ⟨cells, hPart, hSigns⟩ := hSplitCube R hR (pyrPlanes ++ linePlanes)
    refine ⟨hContGlobal.continuousOn, cells, hPart, ?_⟩
    intro H hH
    rcases hSigns H hH p₀_pos (List.mem_append_left _ (by simp [pyrPlanes])) with h0p_le | h0p_ge
    swap
    · refine ⟨AffineMap.id ℝ R3, fun w hw => ?_⟩
      apply hLiftEqOnExt Φ hMaps hBdry
      have h_in := h0p_ge w hw
      dsimp only [p₀_pos] at h_in
      rw [hInnerMkR3] at h_in
      exact Or.inr (Or.inl (le_trans (by linarith) (le_abs_self (w 0))))
    rcases hSigns H hH p₀_neg (List.mem_append_left _ (by simp [pyrPlanes])) with h0n_le | h0n_ge
    swap
    · refine ⟨AffineMap.id ℝ R3, fun w hw => ?_⟩
      apply hLiftEqOnExt Φ hMaps hBdry
      have h_in := h0n_ge w hw
      dsimp only [p₀_neg] at h_in
      rw [hInnerMkR3] at h_in
      exact Or.inr (Or.inl (le_trans (by linarith) (neg_le_abs (w 0))))
    rcases hSigns H hH p₁_pos (List.mem_append_left _ (by simp [pyrPlanes])) with h1p_le | h1p_ge
    swap
    · refine ⟨AffineMap.id ℝ R3, fun w hw => ?_⟩
      apply hLiftEqOnExt Φ hMaps hBdry
      have h_in := h1p_ge w hw
      dsimp only [p₁_pos] at h_in
      rw [hInnerMkR3] at h_in
      exact Or.inr (Or.inr (le_trans (by linarith) (le_abs_self (w 1))))
    rcases hSigns H hH p₁_neg (List.mem_append_left _ (by simp [pyrPlanes])) with h1n_le | h1n_ge
    swap
    · refine ⟨AffineMap.id ℝ R3, fun w hw => ?_⟩
      apply hLiftEqOnExt Φ hMaps hBdry
      have h_in := h1n_ge w hw
      dsimp only [p₁_neg] at h_in
      rw [hInnerMkR3] at h_in
      exact Or.inr (Or.inr (le_trans (by linarith) (neg_le_abs (w 1))))
    rcases hSigns H hH p_z (List.mem_append_left _ (by simp [pyrPlanes])) with hz_le | hz_ge
    swap
    · refine ⟨AffineMap.id ℝ R3, fun w hw => ?_⟩
      apply hLiftEqOnExt Φ hMaps hBdry
      have h_in := hz_ge w hw
      dsimp only [p_z] at h_in
      rw [hInnerMkR3] at h_in
      exact Or.inl (by linarith)
    have hSubK : polyCellSet H ⊆ K_top := by
      intro w hw
      have i0p := h0p_le w hw; dsimp only [p₀_pos] at i0p; rw [hInnerMkR3] at i0p
      have i0n := h0n_le w hw; dsimp only [p₀_neg] at i0n; rw [hInnerMkR3] at i0n
      have i1p := h1p_le w hw; dsimp only [p₁_pos] at i1p; rw [hInnerMkR3] at i1p
      have i1n := h1n_le w hw; dsimp only [p₁_neg] at i1n; rw [hInnerMkR3] at i1n
      have iz  := hz_le  w hw; dsimp only [p_z]    at iz;  rw [hInnerMkR3] at iz
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
    let S_H : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ w ∈ polyCellSet H, 0 < w 2 ∧ p = π_sq w}
    have hSH_sub : S_H ⊆ closedSquare2 4 := by
      rintro _ ⟨w, hwH, hw2, rfl⟩
      have hwK := hSubK hwH
      exact hProjInSq w ⟨hw2, hwK.2.1, hwK.2.2⟩
    have hSH_conv : Convex ℝ S_H := by
      rintro _ ⟨x, hxH, hx2, rfl⟩ _ ⟨y, hyH, hy2, rfl⟩ a b ha hb hab
      let D : ℝ := a * y 2 + b * x 2
      have hD_pos : 0 < D := by
        dsimp only [D]
        rcases lt_or_eq_of_le ha with ha_pos | rfl
        · have h1 : 0 < a * y 2 := mul_pos ha_pos hy2
          have h2 : 0 ≤ b * x 2 := mul_nonneg hb (le_of_lt hx2)
          linarith
        · have hb1 : b = 1 := by linarith
          rw [zero_mul, zero_add, hb1, one_mul]
          exact hx2
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let θ₁ : ℝ := a * y 2 / D
      let θ₂ : ℝ := b * x 2 / D
      have hθ₁ : 0 ≤ θ₁ := div_nonneg (mul_nonneg ha (le_of_lt hy2)) (le_of_lt hD_pos)
      have hθ₂ : 0 ≤ θ₂ := div_nonneg (mul_nonneg hb (le_of_lt hx2)) (le_of_lt hD_pos)
      have hθ_sum : θ₁ + θ₂ = 1 := by
        dsimp only [θ₁, θ₂]
        rw [← add_div]
        exact div_self hD_ne
      let w : R3 := θ₁ • x + θ₂ • y
      have hwH : w ∈ polyCellSet H := hCellConvex H hxH hyH hθ₁ hθ₂ hθ_sum
      have hw_coord : ∀ i : Fin 3, w i = (a * y 2 / D) * x i + (b * x 2 / D) * y i :=
        fun _ => rfl
      have hw2_eq : w 2 = x 2 * y 2 / D := by
        rw [hw_coord 2]
        calc (a * y 2 / D) * x 2 + (b * x 2 / D) * y 2
            = (a + b) * (x 2 * y 2 / D) := by ring
          _ = 1 * (x 2 * y 2 / D) := by rw [hab]
          _ = x 2 * y 2 / D := one_mul _
      have hw2_pos : 0 < w 2 := by
        rw [hw2_eq]
        exact div_pos (mul_pos hx2 hy2) hD_pos
      have hw2_ne : w 2 ≠ 0 := ne_of_gt hw2_pos
      have hx2_ne : x 2 ≠ 0 := ne_of_gt hx2
      have hy2_ne : y 2 ≠ 0 := ne_of_gt hy2
      refine ⟨w, hwH, hw2_pos, ?_⟩
      apply Prod.ext
      · change a * (4 * x 0 / x 2) + b * (4 * y 0 / y 2) = 4 * w 0 / w 2
        symm
        rw [div_eq_iff hw2_ne, hw_coord 0, hw2_eq]
        calc 4 * ((a * y 2 / D) * x 0 + (b * x 2 / D) * y 0)
            = (a * 4 * x 0 * y 2 / D) * 1 + (b * 4 * y 0 * x 2 / D) * 1 := by ring
          _ = (a * 4 * x 0 * y 2 / D) * (x 2 / x 2) +
                (b * 4 * y 0 * x 2 / D) * (y 2 / y 2) := by
              rw [div_self hx2_ne, div_self hy2_ne]
          _ = (a * (4 * x 0 / x 2) + b * (4 * y 0 / y 2)) * (x 2 * y 2 / D) := by ring
      · change a * (4 * x 1 / x 2) + b * (4 * y 1 / y 2) = 4 * w 1 / w 2
        symm
        rw [div_eq_iff hw2_ne, hw_coord 1, hw2_eq]
        calc 4 * ((a * y 2 / D) * x 1 + (b * x 2 / D) * y 1)
            = (a * 4 * x 1 * y 2 / D) * 1 + (b * 4 * y 1 * x 2 / D) * 1 := by ring
          _ = (a * 4 * x 1 * y 2 / D) * (x 2 / x 2) +
                (b * 4 * y 1 * x 2 / D) * (y 2 / y 2) := by
              rw [div_self hx2_ne, div_self hy2_ne]
          _ = (a * (4 * x 1 / x 2) + b * (4 * y 1 / y 2)) * (x 2 * y 2 / D) := by ring
    have hSH_lines : ∀ l ∈ lines,
        (∀ p ∈ S_H, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ S_H, l.2 ≤ dot2D l.1 p) := by
      intro l hl
      let q_l : R3 × ℝ := (BraidClosure.mkR3 (4 * l.1.1) (4 * l.1.2) (-l.2), 0)
      have hql_mem : q_l ∈ pyrPlanes ++ linePlanes :=
        List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
      have hDotRel : ∀ w : R3, 0 < w 2 →
          dot2D l.1 (π_sq w) - l.2 = inner ℝ q_l.1 w / w 2 := by
        intro w hw2
        have hw2_ne : w 2 ≠ 0 := ne_of_gt hw2
        dsimp only [dot2D, π_sq, q_l]
        rw [hInnerMkR3]
        calc l.1.1 * (4 * w 0 / w 2) + l.1.2 * (4 * w 1 / w 2) - l.2
            = l.1.1 * (4 * w 0 / w 2) + l.1.2 * (4 * w 1 / w 2) - l.2 * (w 2 / w 2) := by
              rw [div_self hw2_ne, mul_one]
          _ = (4 * l.1.1 * w 0 + 4 * l.1.2 * w 1 + -l.2 * w 2) / w 2 := by ring
      rcases hSigns H hH q_l hql_mem with h_le | h_ge
      · left
        rintro _ ⟨w, hwH, hw2, rfl⟩
        have hdiv : inner ℝ q_l.1 w / w 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (h_le w hwH) (le_of_lt hw2)
        linarith [hDotRel w hw2]
      · right
        rintro _ ⟨w, hwH, hw2, rfl⟩
        have hdiv : 0 ≤ inner ℝ q_l.1 w / w 2 :=
          div_nonneg (h_ge w hwH) (le_of_lt hw2)
        linarith [hDotRel w hw2]
    obtain ⟨m00, m01, m10, m11, b0, b1, hAff_SH⟩ :=
      hLines S_H hSH_sub hSH_conv hSH_lines
    let L_H : R3 →ₗ[ℝ] R3 := {
      toFun := fun w =>
        BraidClosure.mkR3
          (m00 * w 0 + m01 * w 1 + (b0 / 4) * w 2)
          (m10 * w 0 + m11 * w 1 + (b1 / 4) * w 2)
          (w 2)
      map_add' := fun x y => by
        ext i
        fin_cases i <;>
          simp only [hAddApp] <;>
          dsimp [BraidClosure.mkR3] <;>
          ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;>
          simp only [RingHom.id_apply, hSmulApp] <;>
          dsimp [BraidClosure.mkR3] <;>
          ring
    }
    refine ⟨L_H.toAffineMap, fun w hw => ?_⟩
    have hwK : w ∈ K_top := hSubK hw
    by_cases hw2 : 0 < w 2
    · have hw_pos : w ∈ K_pos := ⟨hw2, hwK.2.1, hwK.2.2⟩
      have hw2_ne : w 2 ≠ 0 := ne_of_gt hw2
      have hπ_mem : π_sq w ∈ S_H := ⟨w, hw, hw2, rfl⟩
      rw [hLiftPos Φ w hw_pos, hAff_SH (π_sq w) hπ_mem]
      change BraidClosure.mkR3
          (w 2 / 4 * (m00 * (4 * w 0 / w 2) + m01 * (4 * w 1 / w 2) + b0))
          (w 2 / 4 * (m10 * (4 * w 0 / w 2) + m11 * (4 * w 1 / w 2) + b1))
          (w 2) =
        BraidClosure.mkR3
          (m00 * w 0 + m01 * w 1 + b0 / 4 * w 2)
          (m10 * w 0 + m11 * w 1 + b1 / 4 * w 2)
          (w 2)
      have hc0 : w 2 / 4 * (m00 * (4 * w 0 / w 2) + m01 * (4 * w 1 / w 2) + b0) =
          m00 * w 0 + m01 * w 1 + b0 / 4 * w 2 := by
        calc w 2 / 4 * (m00 * (4 * w 0 / w 2) + m01 * (4 * w 1 / w 2) + b0)
            = (m00 * w 0 + m01 * w 1) * (w 2 / w 2) + b0 / 4 * w 2 := by ring
          _ = (m00 * w 0 + m01 * w 1) * 1 + b0 / 4 * w 2 := by rw [div_self hw2_ne]
          _ = m00 * w 0 + m01 * w 1 + b0 / 4 * w 2 := by ring
      have hc1 : w 2 / 4 * (m10 * (4 * w 0 / w 2) + m11 * (4 * w 1 / w 2) + b1) =
          m10 * w 0 + m11 * w 1 + b1 / 4 * w 2 := by
        calc w 2 / 4 * (m10 * (4 * w 0 / w 2) + m11 * (4 * w 1 / w 2) + b1)
            = (m10 * w 0 + m11 * w 1) * (w 2 / w 2) + b1 / 4 * w 2 := by ring
          _ = (m10 * w 0 + m11 * w 1) * 1 + b1 / 4 * w 2 := by rw [div_self hw2_ne]
          _ = m10 * w 0 + m11 * w 1 + b1 / 4 * w 2 := by ring
      rw [hc0, hc1]
    · have hw_not_pos : w ∉ K_pos := fun h => hw2 h.1
      have hw2_eq0 : w 2 = 0 := le_antisymm (not_lt.mp hw2) hwK.1
      have hw0_eq0 : w 0 = 0 := abs_nonpos_iff.mp (hw2_eq0 ▸ hwK.2.1)
      have hw1_eq0 : w 1 = 0 := abs_nonpos_iff.mp (hw2_eq0 ▸ hwK.2.2)
      rw [hLiftNeg Φ w hw_not_pos]
      change w = BraidClosure.mkR3
        (m00 * w 0 + m01 * w 1 + b0 / 4 * w 2)
        (m10 * w 0 + m11 * w 1 + b1 / 4 * w 2)
        (w 2)
      ext i
      fin_cases i
      · change w 0 = m00 * w 0 + m01 * w 1 + b0 / 4 * w 2
        rw [hw0_eq0, hw1_eq0, hw2_eq0]; ring
      · change w 1 = m10 * w 0 + m11 * w 1 + b1 / 4 * w 2
        rw [hw0_eq0, hw1_eq0, hw2_eq0]; ring
      · change w 2 = w 2
        rfl

  have hCont_lift₂ : Continuous (puncTopPyrLift Φ₂) :=
    hLiftCont Φ₂ hCont₂ hMaps₂ hBdry₂
  have hCont_lift₂_inv : Continuous (puncTopPyrLift Φ₂_inv) :=
    hLiftCont Φ₂_inv hCont₂_inv hMaps₂_inv hBdry₂_inv
  have hLeft_lift : ∀ x : R3, puncTopPyrLift Φ₂_inv (puncTopPyrLift Φ₂ x) = x :=
    hLiftRoundtrip Φ₂ Φ₂_inv hMaps₂ hLeft₂
  have hRight_lift : ∀ y : R3, puncTopPyrLift Φ₂ (puncTopPyrLift Φ₂_inv y) = y :=
    hLiftRoundtrip Φ₂_inv Φ₂ hMaps₂_inv hRight₂
  have hPA_lift₂ : ∀ R : ℝ, 0 < R → IsPiecewiseAffineMapOn (closedCube3 R) (puncTopPyrLift Φ₂) :=
    hLiftPA Φ₂ lines₂ hCont_lift₂ hMaps₂ hBdry₂ hLines₂
  have hPA_lift₂_inv : ∀ R : ℝ, 0 < R →
      IsPiecewiseAffineMapOn (closedCube3 R) (puncTopPyrLift Φ₂_inv) :=
    hLiftPA Φ₂_inv lines₂_inv hCont_lift₂_inv hMaps₂_inv hBdry₂_inv hLines₂_inv

  refine ⟨⟨hCont_lift₂, hCont_lift₂_inv, hLeft_lift, hRight_lift,
      fun R hR => ⟨hPA_lift₂ R hR, hPA_lift₂_inv R hR⟩⟩, ?_, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact hLiftCube Φ₂ hMaps₂ 4 w hw
    · intro y hy
      exact ⟨puncTopPyrLift Φ₂_inv y, hLiftCube Φ₂_inv hMaps₂_inv 4 y hy, hRight_lift y⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, ⟨hw_cl, hw_no⟩, rfl⟩
      refine ⟨hLiftCube Φ₂ hMaps₂ 4 w hw_cl, ?_⟩
      intro hy_open
      have hw_open := hLiftOpenCube Φ₂_inv hMaps₂_inv 4 (puncTopPyrLift Φ₂ w) hy_open
      rw [hLeft_lift w] at hw_open
      exact hw_no hw_open
    · rintro y ⟨hy_cl, hy_no⟩
      refine ⟨puncTopPyrLift Φ₂_inv y, ⟨hLiftCube Φ₂_inv hMaps₂_inv 4 y hy_cl, ?_⟩, hRight_lift y⟩
      intro hx_open
      have hy_open := hLiftOpenCube Φ₂ hMaps₂ 4 (puncTopPyrLift Φ₂_inv y) hx_open
      rw [hRight_lift y] at hy_open
      exact hy_no hy_open
  · apply hLiftNeg Φ₂
    intro h
    have h2 : (0 : ℝ) < (BraidClosure.mkR3 0 0 (-4)) 2 := h.1
    rw [hMk2] at h2
    norm_num at h2
  · intro p hp
    have hw_pos : puncLiftSq4 p ∈ K_pos := by
      refine ⟨?_, ?_, ?_⟩
      · change (0 : ℝ) < (BraidClosure.mkR3 p.1 p.2 4) 2
        rw [hMk2]
        norm_num
      · change |(BraidClosure.mkR3 p.1 p.2 4) 0| ≤ (BraidClosure.mkR3 p.1 p.2 4) 2
        rw [hMk0, hMk2]
        exact hp.1
      · change |(BraidClosure.mkR3 p.1 p.2 4) 1| ≤ (BraidClosure.mkR3 p.1 p.2 4) 2
        rw [hMk1, hMk2]
        exact hp.2
    rw [hLiftPos Φ₂ (puncLiftSq4 p) hw_pos]
    dsimp only [puncLiftSq4, π_sq]
    rw [hMk0, hMk1, hMk2]
    have hp_eq : (4 * p.1 / 4, 4 * p.2 / 4) = p := by
      apply Prod.ext <;> dsimp only <;> ring
    rw [hp_eq]
    ext i
    fin_cases i <;> dsimp [BraidClosure.mkR3] <;> ring


theorem punctured_cube_unfold_and_cone_lift (hCompPL : ∀ Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3,
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv →
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv →
      IsGlobalPLHomeoR3 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv))
    (hSplitCube : ∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x))
    (V_γ : List R3) (Ψ_pos Ψ_pos_inv : R3 → R3) (A_pos A_cap : Set R3)
    (hSimp : SegmentSimple V_γ)
    (hPL_pos : IsGlobalPLHomeoR3 Ψ_pos Ψ_pos_inv)
    (hClosed_pos : IsClosed A_pos)
    (hUnion : A_pos ∪ A_cap = plCubeBdry 1)
    (hInter : A_pos ∩ A_cap = Ψ_pos '' plEdgeUnion V_γ)
    (hNe_cap : (A_cap \ (Ψ_pos '' plEdgeUnion V_γ)).Nonempty) :
    ∃ (Ψ_norm Ψ_norm_inv : R3 → R3) (Q : List (ℝ × ℝ)),
      IsGlobalPLHomeoR3 Ψ_norm Ψ_norm_inv ∧
      Ψ_norm '' closedCube3 1 = closedCube3 1 ∧
      Ψ_norm '' plCubeBdry 1 = plCubeBdry 1 ∧
      plCubeBotPatch ⊆ Ψ_norm '' (A_cap \ (Ψ_pos '' plEdgeUnion V_γ)) ∧
      IsSimplePoly2D Q ∧
      (∀ q ∈ Q, |q.1| < 4 ∧ |q.2| < 4) ∧
      (∀ Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ,
        IsPAHomeoSq4 Φ₂ Φ₂_inv →
        Φ₂ '' polyEdgeSet2D Q = {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2} →
        ∃ Ψ_align Ψ_align_inv : R3 → R3,
          IsGlobalPLHomeoR3 Ψ_align Ψ_align_inv ∧
          Ψ_align '' closedCube3 1 = closedCube3 1 ∧
          Ψ_align '' plCubeBdry 1 = plCubeBdry 1 ∧
          Ψ_align (BraidClosure.mkR3 0 0 (-1)) = BraidClosure.mkR3 0 0 (-1) ∧
          Ψ_align '' (Ψ_norm '' (Ψ_pos '' plEdgeUnion V_γ)) = plCubeEquator) :=
by
  have hPLSymm : ∀ {Φ Φ_inv : R3 → R3},
      IsGlobalPLHomeoR3 Φ Φ_inv → IsGlobalPLHomeoR3 Φ_inv Φ := by
    rintro Φ Φ_inv ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h4, h3, fun R hR => ⟨(h5 R hR).2, (h5 R hR).1⟩⟩
  have hInvImg : ∀ {Φ Φ_inv : R3 → R3} {A B : Set R3},
      IsGlobalPLHomeoR3 Φ Φ_inv → Φ '' A = B → Φ_inv '' B = A := by
    intro Φ Φ_inv A B hPL hEq
    rw [← hEq, Set.image_image]
    have hId : (fun x => Φ_inv (Φ x)) = id := funext hPL.2.2.1
    rw [hId, Set.image_id]
  let Γ : Set R3 := Ψ_pos '' plEdgeUnion V_γ
  obtain ⟨Ψ_norm, Ψ_norm_inv, hPL_norm, hNorm_cube, hNorm_bdry, hBot_sub⟩ :=
    open_face_patch_normalization hCompPL hSplitCube A_pos A_cap Γ
      hClosed_pos hUnion hInter hNe_cap
  obtain ⟨hPL_cone, hCone_cube, hCone_bdry, hCone_bot, hConeInv_bot, hCone_punc, hCone_eq⟩ :=
    clamp_cube_unfold_cone_homeo hSplitCube
  let Φ_mid : R3 → R3 := Ψ_norm ∘ Ψ_pos
  let Φ_mid_inv : R3 → R3 := Ψ_pos_inv ∘ Ψ_norm_inv
  have hPL_mid : IsGlobalPLHomeoR3 Φ_mid Φ_mid_inv :=
    hCompPL Ψ_pos Ψ_pos_inv Ψ_norm Ψ_norm_inv hPL_pos hPL_norm
  let Φ_tot : R3 → R3 := puncConeFwd ∘ Φ_mid
  let Φ_tot_inv : R3 → R3 := Φ_mid_inv ∘ puncConeInv
  have hPL_tot : IsGlobalPLHomeoR3 Φ_tot Φ_tot_inv :=
    hCompPL Φ_mid Φ_mid_inv puncConeFwd puncConeInv hPL_mid hPL_cone
  have hInj_tot : Function.Injective Φ_tot :=
    Function.LeftInverse.injective hPL_tot.2.2.1
  have hInj_norm : Function.Injective Ψ_norm :=
    Function.LeftInverse.injective hPL_norm.2.2.1
  let S_γ : ℝ := (V_γ.map (fun v : R3 => ‖v‖)).sum
  let R_γ : ℝ := S_γ + 1
  have hListNonneg : ∀ t ∈ V_γ.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ t := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨v, _, rfl⟩
    exact norm_nonneg v
  have hS_nonneg : 0 ≤ S_γ := List.sum_nonneg hListNonneg
  have hR_γ : 0 < R_γ := by
    dsimp only [R_γ]
    linarith
  have hInCube_γ : plEdgeUnion V_γ ⊆ closedCube3 R_γ := by
    intro x hx j
    rcases Set.mem_iUnion.mp hx with ⟨i, hx_seg⟩
    let u : R3 := V_γ[i.val]'i.isLt
    let v : R3 := V_γ[(i.val + 1) % V_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    rcases hx_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have hu_le : ‖u‖ ≤ S_γ :=
      List.single_le_sum hListNonneg ‖u‖ (List.mem_map.mpr ⟨u, List.getElem_mem _, rfl⟩)
    have hv_le : ‖v‖ ≤ S_γ :=
      List.single_le_sum hListNonneg ‖v‖ (List.mem_map.mpr ⟨v, List.getElem_mem _, rfl⟩)
    have hnorm_le : ‖a • u + b • v‖ ≤ R_γ := by
      have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
        calc ‖a • u + b • v‖
            ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
          _ = ‖a‖ * ‖u‖ + ‖b‖ * ‖v‖ := by rw [norm_smul, norm_smul]
          _ = a * ‖u‖ + b * ‖v‖ := by rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hcomb : a * ‖u‖ + b * ‖v‖ ≤ S_γ := by
        calc a * ‖u‖ + b * ‖v‖
            ≤ a * S_γ + b * S_γ :=
              add_le_add (mul_le_mul_of_nonneg_left hu_le ha)
                (mul_le_mul_of_nonneg_left hv_le hb)
          _ = (a + b) * S_γ := by ring
          _ = S_γ := by rw [hab, one_mul]
      dsimp only [R_γ]
      linarith
    have hcoord : |(a • u + b • v) j| ≤ ‖a • u + b • v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (a • u + b • v) j
    exact le_trans hcoord hnorm_le
  have hTopPlane_γ : Φ_tot '' plEdgeUnion V_γ ⊆ {w : R3 | w 2 = 4 ∧ |w 0| < 4 ∧ |w 1| < 4} := by
    rintro _ ⟨x, hx, rfl⟩
    have hy_Γ : Ψ_pos x ∈ Γ := Set.mem_image_of_mem Ψ_pos hx
    have hy_inter : Ψ_pos x ∈ A_pos ∩ A_cap := by
      rwa [hInter]
    have hy_bdry : Ψ_pos x ∈ plCubeBdry 1 := by
      rw [← hUnion]
      exact Or.inl hy_inter.1
    have hz_bdry : Ψ_norm (Ψ_pos x) ∈ plCubeBdry 1 := by
      rw [← hNorm_bdry]
      exact Set.mem_image_of_mem Ψ_norm hy_bdry
    have hz_not_bot : Ψ_norm (Ψ_pos x) ∉ plCubeBotPatch := by
      intro hz_bot
      rcases hBot_sub hz_bot with ⟨y', hy'_diff, hy'_eq⟩
      have hy'_eq_y : y' = Ψ_pos x := hInj_norm hy'_eq
      exact hy'_diff.2 (hy'_eq_y ▸ hy_Γ)
    exact hCone_punc (Ψ_norm (Ψ_pos x)) hz_bdry hz_not_bot
  obtain ⟨Q, hSimp_Q, hInSq_Q, hLift_Q⟩ :=
    subdiv_simple_loop_and_top_plane_proj R_γ hR_γ Φ_tot hInj_tot
      (hPL_tot.2.2.2.2 R_γ hR_γ).1 V_γ hSimp hInCube_γ hTopPlane_γ
  have hEdgeSubSq4 : polyEdgeSet2D Q ⊆ closedSquare2 4 := by
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨i, hp_seg⟩
    let u : ℝ × ℝ := Q[i.val]'i.isLt
    let v : ℝ × ℝ := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hu_sq := hInSq_Q u (List.getElem_mem _)
    have hv_sq := hInSq_Q v (List.getElem_mem _)
    rcases hp_seg with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · change |a * u.1 + b * v.1| ≤ 4
      calc |a * u.1 + b * v.1|
          ≤ |a * u.1| + |b * v.1| := abs_add_le _ _
        _ = a * |u.1| + b * |v.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 4 + b * 4 :=
            add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hu_sq.1) ha)
              (mul_le_mul_of_nonneg_left (le_of_lt hv_sq.1) hb)
        _ = 4 := by linarith
    · change |a * u.2 + b * v.2| ≤ 4
      calc |a * u.2 + b * v.2|
          ≤ |a * u.2| + |b * v.2| := abs_add_le _ _
        _ = a * |u.2| + b * |v.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 4 + b * 4 :=
            add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hu_sq.2) ha)
              (mul_le_mul_of_nonneg_left (le_of_lt hv_sq.2) hb)
        _ = 4 := by linarith
  refine ⟨Ψ_norm, Ψ_norm_inv, Q, hPL_norm, hNorm_cube, hNorm_bdry, hBot_sub,
    hSimp_Q, hInSq_Q, ?_⟩
  intro Φ₂ Φ₂_inv hPA2 hImg_Φ₂
  obtain ⟨hPL_lift, hLift_cube4, hLift_bdry4, hLift_bot4, hLift_sq4⟩ :=
    top_pyramid_sq4_cone_lift hSplitCube Φ₂ Φ₂_inv hPA2
  let Ψ_align : R3 → R3 := puncConeInv ∘ (puncTopPyrLift Φ₂ ∘ puncConeFwd)
  let Ψ_align_inv : R3 → R3 := (puncConeInv ∘ puncTopPyrLift Φ₂_inv) ∘ puncConeFwd
  have hPL_step1 : IsGlobalPLHomeoR3 (puncTopPyrLift Φ₂ ∘ puncConeFwd)
      (puncConeInv ∘ puncTopPyrLift Φ₂_inv) :=
    hCompPL puncConeFwd puncConeInv (puncTopPyrLift Φ₂) (puncTopPyrLift Φ₂_inv)
      hPL_cone hPL_lift
  have hPL_align : IsGlobalPLHomeoR3 Ψ_align Ψ_align_inv :=
    hCompPL (puncTopPyrLift Φ₂ ∘ puncConeFwd) (puncConeInv ∘ puncTopPyrLift Φ₂_inv)
      puncConeInv puncConeFwd hPL_step1 (hPLSymm hPL_cone)
  refine ⟨Ψ_align, Ψ_align_inv, hPL_align, ?_, ?_, ?_, ?_⟩
  · dsimp only [Ψ_align]
    rw [Set.image_comp, Set.image_comp, hCone_cube, hLift_cube4,
      hInvImg hPL_cone hCone_cube]
  · dsimp only [Ψ_align]
    rw [Set.image_comp, Set.image_comp, hCone_bdry, hLift_bdry4,
      hInvImg hPL_cone hCone_bdry]
  · change puncConeInv (puncTopPyrLift Φ₂ (puncConeFwd (BraidClosure.mkR3 0 0 (-1)))) =
      BraidClosure.mkR3 0 0 (-1)
    rw [hCone_bot, hLift_bot4, hConeInv_bot]
  · have hFwd_Γ : puncConeFwd '' (Ψ_norm '' Γ) = puncLiftSq4 '' polyEdgeSet2D Q := by
      have hComp_tot : puncConeFwd '' (Ψ_norm '' (Ψ_pos '' plEdgeUnion V_γ)) =
          Φ_tot '' plEdgeUnion V_γ := by
        dsimp only [Φ_tot, Φ_mid]
        rw [Set.image_comp, Set.image_comp]
      exact hComp_tot.trans hLift_Q.symm
    have hLift_img : (puncTopPyrLift Φ₂) '' (puncLiftSq4 '' polyEdgeSet2D Q) =
        puncLiftSq4 '' (Φ₂ '' polyEdgeSet2D Q) := by
      rw [← Set.image_comp, ← Set.image_comp]
      refine Set.image_congr ?_
      intro p hp
      exact hLift_sq4 p (hEdgeSubSq4 hp)
    have hLift_sq2 : puncLiftSq4 '' {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2} =
        {w : R3 | w 2 = 4 ∧ max (|w 0|) (|w 1|) = 2} := by
      ext w
      constructor
      · rintro ⟨p, ⟨_, hmax⟩, rfl⟩
        exact ⟨rfl, hmax⟩
      · rintro ⟨hw2, hmax⟩
        refine ⟨(w 0, w 1), ⟨⟨?_, ?_⟩, hmax⟩, ?_⟩
        · exact le_trans (le_max_left (|w 0|) (|w 1|)) (by linarith)
        · exact le_trans (le_max_right (|w 0|) (|w 1|)) (by linarith)
        · ext i
          fin_cases i
          · rfl
          · rfl
          · exact hw2.symm
    have hInv_eq : puncConeInv '' {w : R3 | w 2 = 4 ∧ max (|w 0|) (|w 1|) = 2} =
        plCubeEquator := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hCone_eq w).mpr hw
      · intro hz
        refine ⟨puncConeFwd z, ?_, hPL_cone.2.2.1 z⟩
        apply (hCone_eq (puncConeFwd z)).mp
        rwa [hPL_cone.2.2.1 z]
    dsimp only [Ψ_align]
    rw [Set.image_comp, Set.image_comp]
    change puncConeInv '' ((puncTopPyrLift Φ₂) '' (puncConeFwd '' (Ψ_norm '' Γ))) =
      plCubeEquator
    rw [hFwd_Γ, hLift_img, hImg_Φ₂, hLift_sq2, hInv_eq]


theorem sphere_loop_pullback_and_equator_split (K : List (R3 × R3 × R3)) (V : List R3)
    (hSphere : IsPoly2Sphere K)
    (hSimp : SegmentSimple V)
    (hSub : plEdgeUnion V ⊆ surfCarrier K)
    (hNe : (surfCarrier K \ plEdgeUnion V).Nonempty) :
    ∃ (domTris_eq : List (R3 × R3 × R3)) (f_eq : R3 → R3),
      IsEquatorAlignedSphere K V domTris_eq f_eq :=
by
  classical
  obtain ⟨_, domTris, f, hDomConf, hDomCar, hContF, hInjF, hAffF, hImgF⟩ := hSphere
  have hSubF : plEdgeUnion V ⊆ f '' plCubeBdry 1 := by
    rwa [hImgF]

  
  
  
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have hInnerEz : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [hInnerEq]
    simp [eVertical, BraidClosure.mkR3]

  have hAffDecomp : ∀ (A : R3 →ᵃ[ℝ] R3) (z : R3), A z = A.linear z + A 0 := by
    intro A z
    simpa [vadd_eq_add] using A.map_vadd 0 z

  have hAffCombo2 : ∀ (A : R3 →ᵃ[ℝ] R3) (x₀ x₁ : R3) (a b : ℝ),
      a + b = 1 → A (a • x₀ + b • x₁) = a • A x₀ + b • A x₁ := by
    intro A x₀ x₁ a b hab
    have ha_eq : a = 1 - b := by linarith
    rw [hAffDecomp A (a • x₀ + b • x₁), hAffDecomp A x₀, hAffDecomp A x₁,
        map_add, map_smul, map_smul, ha_eq]
    ext idx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hHalfSpaceConv : ∀ (m : R3) (c : ℝ), Convex ℝ {x : R3 | inner ℝ m x ≤ c} := by
    intro m c x hx y hy a b ha hb hab
    change inner ℝ m (a • x + b • y) ≤ c
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : inner ℝ m x ≤ c := hx
    have hy' : inner ℝ m y ≤ c := hy
    calc a * inner ℝ m x + b * inner ℝ m y
        ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]

  have hTriBaryMem : ∀ d : R3 × R3 × R3,
      ((1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2) ∈ surfTriHull d := by
    intro d
    have hv1 : d.1 ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts])
    have hv2 : d.2.1 ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts])
    have hv3 : d.2.2 ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts])
    have hConv : Convex ℝ (surfTriHull d) := convex_convexHull ℝ _
    have hm12 : (1 / 2 : ℝ) • d.1 + (1 / 2 : ℝ) • d.2.1 ∈ surfTriHull d :=
      hConv hv1 hv2 (by norm_num) (by norm_num) (by norm_num)
    have hEq : (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2 =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • d.1 + (1 / 2 : ℝ) • d.2.1) + (1 / 3 : ℝ) • d.2.2 := by
      ext idx; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hEq]
    exact hConv hm12 hv3 (by norm_num) (by norm_num) (by norm_num)

  have hBary3Mem : ∀ (d : R3 × R3 × R3) (l1 l2 l3 : ℝ),
      0 ≤ l1 → 0 ≤ l2 → 0 ≤ l3 → l1 + l2 + l3 = 1 →
      l1 • d.1 + l2 • d.2.1 + l3 • d.2.2 ∈ surfTriHull d := by
    intro d l1 l2 l3 hl1 hl2 hl3 hsum
    have hv1 : d.1 ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts])
    have hv2 : d.2.1 ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts])
    have hv3 : d.2.2 ∈ surfTriHull d := subset_convexHull ℝ _ (by simp [surfTriVerts])
    have hConv : Convex ℝ (surfTriHull d) := convex_convexHull ℝ _
    by_cases h12 : l1 + l2 = 0
    · have hl1_0 : l1 = 0 := by linarith
      have hl2_0 : l2 = 0 := by linarith
      have hl3_1 : l3 = 1 := by linarith
      rw [hl1_0, hl2_0, hl3_1]
      simpa using hv3
    · have h12_pos : 0 < l1 + l2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hm12 : (l1 / (l1 + l2)) • d.1 + (l2 / (l1 + l2)) • d.2.1 ∈ surfTriHull d :=
        hConv hv1 hv2 (div_nonneg hl1 (le_of_lt h12_pos)) (div_nonneg hl2 (le_of_lt h12_pos))
          (by field_simp [h12])
      have hEq : l1 • d.1 + l2 • d.2.1 + l3 • d.2.2 =
          (l1 + l2) • ((l1 / (l1 + l2)) • d.1 + (l2 / (l1 + l2)) • d.2.1) + l3 • d.2.2 := by
        ext idx; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h12]
      rw [hEq]
      exact hConv hm12 hv3 (le_of_lt h12_pos) hl3 hsum

  
  
  
  have hHullSubBdry : ∀ d ∈ domTris, surfTriHull d ⊆ plCubeBdry 1 := by
    intro d hd
    rw [← hDomCar]
    exact Set.subset_biUnion_of_mem hd

  have hClosedYd : ∀ d ∈ domTris, IsClosed (f '' surfTriHull d) := by
    intro d hd
    obtain ⟨A, hA⟩ := hAffF d hd
    rw [hA.image_eq]
    unfold surfTriHull
    rw [AffineMap.image_convexHull]
    have hFin : (A '' surfTriVerts d).Finite :=
      (((Set.finite_singleton d.2.2).insert d.2.1).insert d.1).image A
    exact Set.Finite.isClosed_convexHull ℝ hFin

  have hConvYd : ∀ d ∈ domTris, Convex ℝ (f '' surfTriHull d) := by
    intro d hd
    obtain ⟨A, hA⟩ := hAffF d hd
    rw [hA.image_eq]
    exact (convex_convexHull ℝ (surfTriVerts d)).affine_image A

  have hImgUnionYd : f '' plCubeBdry 1 = ⋃ d ∈ domTris, f '' surfTriHull d := by
    rw [← hDomCar]
    simp only [surfCarrier, Set.image_iUnion]

  
  have hSubdivEdge : ∀ (X Y : R3), X ≠ Y → segment ℝ X Y ⊆ f '' plCubeBdry 1 →
      ∃ T : List ℝ,
        2 ≤ T.length ∧
        (∀ (i j : ℕ) (hi : i < T.length) (hj : j < T.length), i < j → T[i]'hi < T[j]'hj) ∧
        (∀ h0 : 0 < T.length, T[0]'h0 = 0) ∧
        (∀ hL : T.length - 1 < T.length, T[T.length - 1]'hL = 1) ∧
        (∀ (j : ℕ) (hj : j + 1 < T.length),
          let l : ℝ → R3 := fun u => (1 - u) • X + u • Y
          ∃ d ∈ domTris,
            l (T[j]'(Nat.lt_of_succ_lt hj)) ∈ f '' surfTriHull d ∧
            l (T[j + 1]'hj) ∈ f '' surfTriHull d) := by
    intro X Y hXY hSegSub
    let l : ℝ → R3 := fun u => (1 - u) • X + u • Y
    have hl_cont : Continuous l :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hl_aff : ∀ a b s t : ℝ, a + b = 1 → a • l s + b • l t = l (a * s + b * t) := by
      intro a b s t hab
      have ha_eq : a = 1 - b := by linarith
      ext idx
      simp only [l, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha_eq]
      ring
    have hSegEq : segment ℝ X Y = l '' Set.Icc (0 : ℝ) 1 := by
      ext z
      rw [segment_eq_image₂]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        dsimp only [l]
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨(1 - u, u), ⟨by linarith, hu0, by ring⟩, rfl⟩

    let Id_set : R3 × R3 × R3 → Set ℝ := fun d => Set.Icc (0 : ℝ) 1 ∩ l ⁻¹' (f '' surfTriHull d)
    have hCompId : ∀ d ∈ domTris, IsCompact (Id_set d) :=
      fun d hd => isCompact_Icc.inter_right ((hClosedYd d hd).preimage hl_cont)
    have hConvId : ∀ d ∈ domTris, Convex ℝ (Id_set d) := by
      intro d hd u₁ ⟨hu₁_I, hu₁_Y⟩ u₂ ⟨hu₂_I, hu₂_Y⟩ a b ha hb hab
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change 0 ≤ a * u₁ + b * u₂
        exact add_nonneg (mul_nonneg ha hu₁_I.1) (mul_nonneg hb hu₂_I.1)
      · change a * u₁ + b * u₂ ≤ 1
        calc a * u₁ + b * u₂
            ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hu₁_I.2 ha)
                (mul_le_mul_of_nonneg_left hu₂_I.2 hb)
          _ = 1 := by linarith
      · change l (a * u₁ + b * u₂) ∈ f '' surfTriHull d
        rw [← hl_aff a b u₁ u₂ hab]
        exact hConvYd d hd hu₁_Y hu₂_Y ha hb hab

    have hMinMaxId : ∀ (d : R3 × R3 × R3) (hd : d ∈ domTris) (hne : (Id_set d).Nonempty),
        ∃ α β : ℝ, α ∈ Id_set d ∧ β ∈ Id_set d ∧
          ∀ u : ℝ, u ∈ Id_set d ↔ α ≤ u ∧ u ≤ β := by
      intro d hd hne
      obtain ⟨α, hα_mem, hα_min⟩ := (hCompId d hd).exists_isMinOn hne continuousOn_id
      obtain ⟨β, hβ_mem, hβ_max⟩ := (hCompId d hd).exists_isMaxOn hne continuousOn_id
      have hα_le : ∀ u ∈ Id_set d, α ≤ u := isMinOn_iff.mp hα_min
      have hβ_ge : ∀ u ∈ Id_set d, u ≤ β := isMaxOn_iff.mp hβ_max
      refine ⟨α, β, hα_mem, hβ_mem, fun u => ⟨fun hu => ⟨hα_le u hu, hβ_ge u hu⟩, ?_⟩⟩
      rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le (hα_le β hβ_mem) with hlt | heq
      · have hne_ba : β - α ≠ 0 := by linarith
        let θ : ℝ := (u - α) / (β - α)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : 0 ≤ 1 - θ := by
          have : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        have hcomb : (1 - θ) * α + θ * β = u := by
          dsimp only [θ]; field_simp [hne_ba]; ring
        have hmem := hConvId d hd hα_mem hβ_mem hθ1 hθ0 (by ring)
        simpa [hcomb] using hmem
      · have hu_eq : u = α := by linarith
        rwa [hu_eq]

    let endptsOf : R3 × R3 × R3 → Finset ℝ := fun d =>
      if h : d ∈ domTris ∧ (Id_set d).Nonempty then
        let α := Classical.choose (hMinMaxId d h.1 h.2)
        let β := Classical.choose (Classical.choose_spec (hMinMaxId d h.1 h.2))
        {α, β}
      else ∅

    let S : Finset ℝ := insert 0 (insert 1 (domTris.toFinset.biUnion endptsOf))
    let T : List ℝ := S.sort (· ≤ ·)

    have hMemT : ∀ x : ℝ, x ∈ T ↔ x ∈ S := fun _ => Finset.mem_sort (· ≤ ·)
    have hNodupT : T.Nodup := S.sort_nodup (· ≤ ·)
    have hStrictT : ∀ (i j : ℕ) (hi : i < T.length) (hj : j < T.length),
        i < j → T[i]'hi < T[j]'hj := by
      have hpw := List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·))
      intro i j hi hj hij
      have hle : T[i]'hi ≤ T[j]'hj := hpw i j hi hj hij
      have hne : T[i]'hi ≠ T[j]'hj := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hNodupT).mp heq
        omega
      exact lt_of_le_of_ne hle hne

    have hSubIcc : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset] at hx
      rcases hx with rfl | rfl | ⟨d, hd, hx_end⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · by_cases h : d ∈ domTris ∧ (Id_set d).Nonempty
        · have hEnd : endptsOf d =
              {Classical.choose (hMinMaxId d h.1 h.2),
               Classical.choose (Classical.choose_spec (hMinMaxId d h.1 h.2))} := by
            dsimp only [endptsOf]; split_ifs; rfl
          rw [hEnd, Finset.mem_insert, Finset.mem_singleton] at hx_end
          have hspec := Classical.choose_spec (Classical.choose_spec (hMinMaxId d h.1 h.2))
          rcases hx_end with rfl | rfl
          · exact hspec.1.1
          · exact hspec.2.1.1
        · have hEnd : endptsOf d = ∅ := by
            dsimp only [endptsOf]; split_ifs; rfl
          rw [hEnd] at hx_end
          exact absurd hx_end (Finset.notMem_empty x)

    have h0_in_T : (0 : ℝ) ∈ T := (hMemT 0).mpr (Finset.mem_insert_self _ _)
    have h1_in_T : (1 : ℝ) ∈ T :=
      (hMemT 1).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨i₀, hi₀, hTi₀⟩ := List.mem_iff_getElem.mp h0_in_T
    obtain ⟨i₁, hi₁, hTi₁⟩ := List.mem_iff_getElem.mp h1_in_T
    have hi₀_ne_i₁ : i₀ ≠ i₁ := by
      intro heq; subst heq; linarith
    have hLen2 : 2 ≤ T.length := by omega

    have hT0 : ∀ h0 : 0 < T.length, T[0]'h0 = 0 := by
      intro h0
      have hge0 : (0 : ℝ) ≤ T[0]'h0 := (hSubIcc _ ((hMemT _).mp (List.getElem_mem h0))).1
      by_cases hpos : 0 < i₀
      · linarith [hStrictT 0 i₀ h0 hi₀ hpos]
      · have hi₀_eq : i₀ = 0 := by omega
        simpa [hi₀_eq] using hTi₀

    have hTL : ∀ hL : T.length - 1 < T.length, T[T.length - 1]'hL = 1 := by
      intro hL
      have hle1 : T[T.length - 1]'hL ≤ 1 := (hSubIcc _ ((hMemT _).mp (List.getElem_mem hL))).2
      by_cases hlt : i₁ < T.length - 1
      · linarith [hStrictT i₁ (T.length - 1) hi₁ hL hlt]
      · have hi₁_eq : i₁ = T.length - 1 := by omega
        simpa [hi₁_eq] using hTi₁

    refine ⟨T, hLen2, hStrictT, hT0, hTL, ?_⟩
    intro j hj
    have hj0 : j < T.length := Nat.lt_of_succ_lt hj
    let s₀ := T[j]'hj0
    let s₁ := T[j + 1]'hj
    have hs_lt : s₀ < s₁ := hStrictT j (j + 1) hj0 hj (Nat.lt_succ_self j)
    have hs₀_I : s₀ ∈ Set.Icc (0 : ℝ) 1 := hSubIcc s₀ ((hMemT s₀).mp (List.getElem_mem hj0))
    have hs₁_I : s₁ ∈ Set.Icc (0 : ℝ) 1 := hSubIcc s₁ ((hMemT s₁).mp (List.getElem_mem hj))
    let s_mid : ℝ := (s₀ + s₁) / 2
    have hmid_I : s_mid ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [s_mid]; linarith [hs₀_I.1], by dsimp only [s_mid]; linarith [hs₁_I.2]⟩
    have hl_mid : l s_mid ∈ f '' plCubeBdry 1 := by
      apply hSegSub
      rw [hSegEq]
      exact Set.mem_image_of_mem l hmid_I
    rw [hImgUnionYd] at hl_mid
    simp only [Set.mem_iUnion] at hl_mid
    rcases hl_mid with ⟨d, hd, hl_mid_d⟩
    have hmid_Id : s_mid ∈ Id_set d := ⟨hmid_I, hl_mid_d⟩
    have hcond : d ∈ domTris ∧ (Id_set d).Nonempty := ⟨hd, ⟨s_mid, hmid_Id⟩⟩
    let α := Classical.choose (hMinMaxId d hcond.1 hcond.2)
    let β := Classical.choose (Classical.choose_spec (hMinMaxId d hcond.1 hcond.2))
    have hspec := Classical.choose_spec (Classical.choose_spec (hMinMaxId d hcond.1 hcond.2))
    have hmid_ab : α ≤ s_mid ∧ s_mid ≤ β := (hspec.2.2 s_mid).mp hmid_Id
    have hα_S : α ∈ S := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [Finset.mem_biUnion]
      refine ⟨d, List.mem_toFinset.mpr hd, ?_⟩
      have hEnd : endptsOf d = {α, β} := by
        dsimp only [endptsOf, α, β]; split_ifs; rfl
      rw [hEnd]; exact Finset.mem_insert_self _ _
    have hβ_S : β ∈ S := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [Finset.mem_biUnion]
      refine ⟨d, List.mem_toFinset.mpr hd, ?_⟩
      have hEnd : endptsOf d = {α, β} := by
        dsimp only [endptsOf, α, β]; split_ifs; rfl
      rw [hEnd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨qα, hqα, hTqα⟩ := List.mem_iff_getElem.mp ((hMemT α).mpr hα_S)
    obtain ⟨qβ, hqβ, hTqβ⟩ := List.mem_iff_getElem.mp ((hMemT β).mpr hβ_S)
    have hα_le_s₀ : α ≤ s₀ := by
      by_cases hq : qα ≤ j
      · rcases lt_or_eq_of_le hq with hlt | rfl
        · exact le_of_lt (hTqα ▸ hStrictT qα j hqα hj0 hlt)
        · dsimp only [s₀]; exact le_of_eq hTqα.symm
      · exfalso
        have hj1_le : j + 1 ≤ qα := by omega
        have hs₁_le_α : s₁ ≤ α := by
          rcases lt_or_eq_of_le hj1_le with hlt | heq
          · exact le_of_lt (hTqα ▸ hStrictT (j + 1) qα hj hqα hlt)
          · dsimp only [s₁]; exact le_of_eq (by simpa [heq] using hTqα)
        dsimp only [s_mid] at hmid_ab
        linarith
    have hs₁_le_β : s₁ ≤ β := by
      by_cases hq : j + 1 ≤ qβ
      · rcases lt_or_eq_of_le hq with hlt | heq
        · exact le_of_lt (hTqβ ▸ hStrictT (j + 1) qβ hj hqβ hlt)
        · dsimp only [s₁]; exact le_of_eq (by simpa [heq] using hTqβ)
      · exfalso
        have hq_le_j : qβ ≤ j := by omega
        have hβ_le_s₀ : β ≤ s₀ := by
          rcases lt_or_eq_of_le hq_le_j with hlt | rfl
          · exact le_of_lt (hTqβ ▸ hStrictT qβ j hqβ hj0 hlt)
          · dsimp only [s₀]; exact le_of_eq hTqβ.symm
        dsimp only [s_mid] at hmid_ab
        linarith
    have hs₀_Id : s₀ ∈ Id_set d := (hspec.2.2 s₀).mpr ⟨hα_le_s₀, by linarith⟩
    have hs₁_Id : s₁ ∈ Id_set d := (hspec.2.2 s₁).mpr ⟨by linarith, hs₁_le_β⟩
    exact ⟨d, hd, hs₀_Id.2, hs₁_Id.2⟩

  
  let offFn : List (List R3) → ℕ → ℕ := fun Bs a => ((Bs.take a).map List.length).sum
  have hFlatDecomp : ∀ (Bs : List (List R3)), (∀ B ∈ Bs, 0 < B.length) →
      offFn Bs 0 = 0 ∧
      offFn Bs Bs.length = Bs.flatten.length ∧
      (∀ (k : ℕ) (hk : k < Bs.length),
        offFn Bs (k + 1) = offFn Bs k + (Bs[k]'hk).length) ∧
      (∀ (k : ℕ) (hk : k < Bs.length) (j : ℕ) (hj : j < (Bs[k]'hk).length),
        ∃ hm : offFn Bs k + j < Bs.flatten.length,
          Bs.flatten[offFn Bs k + j]'hm = (Bs[k]'hk)[j]'hj) ∧
      (∀ (m : ℕ) (hm : m < Bs.flatten.length),
        ∃ (k : ℕ) (hk : k < Bs.length) (j : ℕ) (hj : j < (Bs[k]'hk).length),
          m = offFn Bs k + j) := by
    intro Bs
    induction Bs with
    | nil =>
      intro _
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · intro k hk; simp at hk
      · intro k hk; simp at hk
      · intro m hm; simp at hm
    | cons B rest ih =>
      intro hPos
      have hB_pos : 0 < B.length := hPos B List.mem_cons_self
      have hRest_pos : ∀ B' ∈ rest, 0 < B'.length :=
        fun B' hB' => hPos B' (List.mem_cons_of_mem B hB')
      obtain ⟨h0_r, hL_r, hStep_r, hGet_r, hSurj_r⟩ := ih hRest_pos
      have hOffSucc : ∀ a : ℕ, offFn (B :: rest) (a + 1) = B.length + offFn rest a := by
        intro a; simp [offFn]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons, hOffSucc rest.length, hL_r, List.flatten_cons, List.length_append]
      · intro k hk
        cases k with
        | zero => simp [offFn]
        | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          rw [hOffSucc (k' + 1), hOffSucc k', hStep_r k' hk']
          simp [Nat.add_assoc]
      · intro k hk j hj
        cases k with
        | zero =>
          have hjB : j < B.length := hj
          have hj_lt : offFn (B :: rest) 0 + j < (B :: rest).flatten.length := by
            dsimp only [offFn]
            simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
              List.flatten_cons, List.length_append]
            omega
          refine ⟨hj_lt, ?_⟩
          simp [offFn, hjB]
        | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          have hj' : j < (rest[k']'hk').length := hj
          obtain ⟨hm_r, hget_r⟩ := hGet_r k' hk' j hj'
          have hm_tot : offFn (B :: rest) (k' + 1) + j < (B :: rest).flatten.length := by
            rw [hOffSucc k', List.flatten_cons, List.length_append]; omega
          refine ⟨hm_tot, ?_⟩
          have hge : B.length ≤ offFn (B :: rest) (k' + 1) + j := by
            rw [hOffSucc k']; omega
          have hsub : offFn (B :: rest) (k' + 1) + j - B.length = offFn rest k' + j := by
            rw [hOffSucc k']; omega
          calc (B :: rest).flatten[offFn (B :: rest) (k' + 1) + j]'hm_tot
              = (B ++ rest.flatten)[offFn (B :: rest) (k' + 1) + j]'hm_tot := rfl
            _ = rest.flatten[offFn (B :: rest) (k' + 1) + j - B.length]'(by
                  rw [hsub]; exact hm_r) := List.getElem_append_right hge
            _ = rest.flatten[offFn rest k' + j]'hm_r := by simp [hsub]
            _ = (rest[k']'hk')[j]'hj' := hget_r
      · intro m hm
        by_cases hmB : m < B.length
        · refine ⟨0, Nat.zero_lt_succ _, m, hmB, ?_⟩
          simp [offFn]
        · have hm_rest : m - B.length < rest.flatten.length := by
            have hm_lt : m < B.length + rest.flatten.length := by
              simpa [List.flatten_cons, List.length_append] using hm
            omega
          obtain ⟨k', hk', j', hj', hmj⟩ := hSurj_r (m - B.length) hm_rest
          refine ⟨k' + 1, Nat.succ_lt_succ hk', j', hj', ?_⟩
          rw [hOffSucc k']
          omega

  
  let n := V.length
  have hn3 : 3 ≤ n := hSimp.1
  have hn_pos : 0 < n := by omega
  let nextV : Fin n → Fin n := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩
  let lineK : Fin n → ℝ → R3 := fun k u =>
    (1 - u) • (V[k.val]'k.isLt) + u • (V[(nextV k).val]'(nextV k).isLt)

  have hSegK_sub : ∀ k : Fin n,
      segment ℝ (V[k.val]'k.isLt) (V[(nextV k).val]'(nextV k).isLt) ⊆ f '' plCubeBdry 1 := by
    intro k z hz
    apply hSubF
    simp only [plEdgeUnion, Set.mem_iUnion]
    exact ⟨k, hz⟩

  let T_of : Fin n → List ℝ := fun k =>
    Classical.choose (hSubdivEdge (V[k.val]'k.isLt) (V[(nextV k).val]'(nextV k).isLt)
      (hSimp.2.1 k) (hSegK_sub k))
  have hT_spec : ∀ k : Fin n,
      2 ≤ (T_of k).length ∧
      (∀ (i j : ℕ) (hi : i < (T_of k).length) (hj : j < (T_of k).length),
        i < j → (T_of k)[i]'hi < (T_of k)[j]'hj) ∧
      (∀ h0 : 0 < (T_of k).length, (T_of k)[0]'h0 = 0) ∧
      (∀ hL : (T_of k).length - 1 < (T_of k).length, (T_of k)[(T_of k).length - 1]'hL = 1) ∧
      (∀ (j : ℕ) (hj : j + 1 < (T_of k).length),
        ∃ d ∈ domTris,
          lineK k ((T_of k)[j]'(Nat.lt_of_succ_lt hj)) ∈ f '' surfTriHull d ∧
          lineK k ((T_of k)[j + 1]'hj) ∈ f '' surfTriHull d) :=
    fun k => Classical.choose_spec (hSubdivEdge (V[k.val]'k.isLt) (V[(nextV k).val]'(nextV k).isLt)
      (hSimp.2.1 k) (hSegK_sub k))

  let r_of : Fin n → ℕ := fun k => (T_of k).length - 1
  have hr_pos : ∀ k : Fin n, 0 < r_of k := by
    intro k; have := (hT_spec k).1; dsimp only [r_of]; omega
  let E_of : Fin n → List R3 := fun k =>
    (List.finRange (r_of k)).map (fun j =>
      lineK k ((T_of k)[j.val]'(by have := j.isLt; dsimp only [r_of] at this; omega)))
  have hE_len : ∀ k : Fin n, (E_of k).length = r_of k := by
    intro k; simp [E_of]

  let blocks : List (List R3) := (List.finRange n).map E_of
  have hBlocks_len : blocks.length = n := by simp [blocks]
  have hBlocks_get : ∀ (k : Fin n) (hk : k.val < blocks.length), blocks[k.val]'hk = E_of k := by
    intro k hk; simp [blocks]
  have hBlocks_pos : ∀ B ∈ blocks, 0 < B.length := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨k, _, rfl⟩
    rw [hE_len k]; exact hr_pos k

  let V_sub : List R3 := blocks.flatten
  let M : ℕ := V_sub.length
  obtain ⟨hOff0, hOffN, hOffStep, hFlatGet, hFlatSurj⟩ := hFlatDecomp blocks hBlocks_pos

  have hOffMono : ∀ a b : ℕ, a ≤ b → b ≤ n → offFn blocks a ≤ offFn blocks b := by
    intro a b hab hbn
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ b' ih =>
      rcases Nat.of_le_succ hab with hle | rfl
      · have hb' : b' < blocks.length := by omega
        have hstep := hOffStep b' hb'
        have hle_prev := ih hle (by omega)
        omega
      · exact le_rfl

  have hOffGeIdx : ∀ a : ℕ, a ≤ n → a ≤ offFn blocks a := by
    intro a han
    induction a with
    | zero => omega
    | succ a' ih =>
      have ha' : a' < blocks.length := by omega
      have hstep := hOffStep a' ha'
      have hpos : 0 < (blocks[a']'ha').length := hBlocks_pos _ (List.getElem_mem ha')
      have hprev := ih (by omega)
      omega

  have hM_ge3 : 3 ≤ M := by
    have hn_le : n ≤ offFn blocks n := hOffGeIdx n le_rfl
    have hEqN : offFn blocks n = M := by
      rw [← hBlocks_len]; exact hOffN
    omega
  have hM_pos : 0 < M := by omega

  have hDecompM : ∀ m : Fin M, ∃ (k : Fin n) (j : Fin (r_of k)),
      m.val = offFn blocks k.val + j.val := by
    intro m
    obtain ⟨kb, hkb, jb, hjb, hmj⟩ := hFlatSurj m.val m.isLt
    let k : Fin n := ⟨kb, by omega⟩
    have hj_lt : jb < r_of k := by
      have hbk : blocks[kb]'hkb = E_of k := hBlocks_get k hkb
      have hlen : (blocks[kb]'hkb).length = r_of k := by rw [hbk, hE_len k]
      omega
    exact ⟨k, ⟨jb, hj_lt⟩, hmj⟩

  have hGetAt : ∀ (k : Fin n) (j : Fin (r_of k)),
      ∃ hm : offFn blocks k.val + j.val < M,
        V_sub[offFn blocks k.val + j.val]'hm =
          lineK k ((T_of k)[j.val]'(by have := j.isLt; dsimp only [r_of] at this; omega)) := by
    intro k j
    have hkb : k.val < blocks.length := by have := k.isLt; omega
    have hbk : blocks[k.val]'hkb = E_of k := hBlocks_get k hkb
    have hjb : j.val < (blocks[k.val]'hkb).length := by
      have hlen : (blocks[k.val]'hkb).length = r_of k := by rw [hbk, hE_len k]
      have := j.isLt; omega
    obtain ⟨hm, hget⟩ := hFlatGet k.val hkb j.val hjb
    refine ⟨hm, ?_⟩
    change blocks.flatten[offFn blocks k.val + j.val]'hm = _
    rw [hget]
    have hEqGet : (blocks[k.val]'hkb)[j.val]'hjb =
        (E_of k)[j.val]'(by rw [hE_len]; exact j.isLt) := by
      simp [blocks]
    rw [hEqGet]
    simp [E_of]

  
  have hSuccSpec : ∀ (k : Fin n) (j : Fin (r_of k)) (hm : offFn blocks k.val + j.val < M),
      let m_next := (offFn blocks k.val + j.val + 1) % M
      have hm_next : m_next < M := Nat.mod_lt _ hM_pos
      V_sub[m_next]'hm_next =
        lineK k ((T_of k)[j.val + 1]'(by have := j.isLt; dsimp only [r_of] at this; omega)) ∧
      ((j.val + 1 < r_of k ∧ m_next = offFn blocks k.val + (j.val + 1)) ∨
       (j.val + 1 = r_of k ∧ m_next = offFn blocks (nextV k).val + 0)) := by
    intro k j hm
    dsimp only
    have hj_lt : j.val < r_of k := j.isLt
    have hkb : k.val < blocks.length := by have := k.isLt; omega
    have hstep := hOffStep k.val hkb
    have hlen_k : (blocks[k.val]'hkb).length = r_of k := by rw [hBlocks_get k hkb, hE_len k]
    by_cases hj1 : j.val + 1 < r_of k
    · obtain ⟨hm1, hget1⟩ := hGetAt k ⟨j.val + 1, hj1⟩
      have hmod : (offFn blocks k.val + j.val + 1) % M = offFn blocks k.val + (j.val + 1) := by
        rw [show offFn blocks k.val + j.val + 1 = offFn blocks k.val + (j.val + 1) by omega]
        exact Nat.mod_eq_of_lt hm1
      refine ⟨?_, Or.inl ⟨hj1, hmod⟩⟩
      simpa [hmod] using hget1
    · have hj_eq : j.val + 1 = r_of k := by omega
      have hTk_last : (T_of k)[j.val + 1]'(by dsimp only [r_of] at hj_eq; omega) = 1 := by
        have hidx : j.val + 1 = (T_of k).length - 1 := hj_eq
        have hL := (hT_spec k).2.2.2.1 (by have := (hT_spec k).1; omega)
        simpa [hidx] using hL
      have hLine1 : lineK k 1 = V[(nextV k).val]'(nextV k).isLt := by
        simp [lineK]
      let k' : Fin n := nextV k
      obtain ⟨hm_k', hget_k'⟩ := hGetAt k' ⟨0, hr_pos k'⟩
      have hTk'_0 : (T_of k')[0]'(by have := (hT_spec k').1; omega) = 0 :=
        (hT_spec k').2.2.1 (by have := (hT_spec k').1; omega)
      have hLine0 : lineK k' 0 = V[k'.val]'k'.isLt := by
        simp [lineK]
      have hSumEq : offFn blocks k.val + j.val + 1 = offFn blocks (k.val + 1) := by omega
      by_cases hk1 : k.val + 1 < n
      · have hnext_val : k'.val = k.val + 1 := Nat.mod_eq_of_lt hk1
        have hmod : (offFn blocks k.val + j.val + 1) % M = offFn blocks k'.val + 0 := by
          rw [hSumEq, ← hnext_val]
          have hltM : offFn blocks k'.val < M := by omega
          simpa using Nat.mod_eq_of_lt hltM
        refine ⟨?_, Or.inr ⟨hj_eq, hmod⟩⟩
        have hget' : V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos) =
            V[k'.val]'k'.isLt := by
          calc V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos)
              = V_sub[offFn blocks k'.val + 0]'hm_k' := by simp [hmod]
            _ = lineK k' ((T_of k')[0]'(by have := (hT_spec k').1; omega)) := hget_k'
            _ = V[k'.val]'k'.isLt := by rw [hTk'_0, hLine0]
        rw [hget', hTk_last, hLine1]
      · have hk_eq : k.val + 1 = n := by omega
        have hnext_val : k'.val = 0 := by
          dsimp only [k', nextV]; rw [hk_eq, Nat.mod_self]
        have hSumM : offFn blocks k.val + j.val + 1 = M := by
          rw [hSumEq, hk_eq, ← hBlocks_len, hOffN]
        have hmod : (offFn blocks k.val + j.val + 1) % M = offFn blocks k'.val + 0 := by
          rw [hSumM, Nat.mod_self, hnext_val, hOff0]
        refine ⟨?_, Or.inr ⟨hj_eq, hmod⟩⟩
        have hget' : V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos) =
            V[k'.val]'k'.isLt := by
          calc V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos)
              = V_sub[offFn blocks k'.val + 0]'hm_k' := by simp [hmod]
            _ = lineK k' ((T_of k')[0]'(by have := (hT_spec k').1; omega)) := hget_k'
            _ = V[k'.val]'k'.isLt := by rw [hTk'_0, hLine0]
        rw [hget', hTk_last, hLine1]

  
  have hLineInj : ∀ k : Fin n, Function.Injective (lineK k) := by
    intro k u₁ u₂ heq
    have hne : V[(nextV k).val]'(nextV k).isLt - V[k.val]'k.isLt ≠ 0 :=
      sub_ne_zero.mpr (hSimp.2.1 k).symm
    have hdiff : (u₁ - u₂) • (V[(nextV k).val]'(nextV k).isLt - V[k.val]'k.isLt) = 0 := by
      ext idx
      have hidx := congrArg (fun v : R3 => v idx) heq
      dsimp only [lineK] at hidx
      have h0 : (0 : R3) idx = 0 := rfl
      rw [h0]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hidx ⊢
      linarith
    rcases smul_eq_zero.mp hdiff with hu | hv
    · linarith
    · exact absurd hv hne

  have hLineSubSeg : ∀ (k : Fin n) {s₀ s₁ : ℝ}, s₀ ≤ s₁ →
      segment ℝ (lineK k s₀) (lineK k s₁) = lineK k '' Set.Icc s₀ s₁ := by
    intro k s₀ s₁ hs
    have hl_aff : ∀ a b s t : ℝ, a + b = 1 →
        a • lineK k s + b • lineK k t = lineK k (a * s + b * t) := by
      intro a b s t hab
      have ha_eq : a = 1 - b := by linarith
      ext idx
      simp only [lineK, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha_eq]
      ring
    ext z
    rw [segment_eq_image₂]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      dsimp only
      rw [hl_aff a b s₀ s₁ hab]
      refine ⟨a * s₀ + b * s₁, ⟨?_, ?_⟩, rfl⟩
      · calc s₀ = (a + b) * s₀ := by rw [hab, one_mul]
          _ = a * s₀ + b * s₀ := by ring
          _ ≤ a * s₀ + b * s₁ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hb)
      · calc a * s₀ + b * s₁
          ≤ a * s₁ + b * s₁ := add_le_add (mul_le_mul_of_nonneg_left hs ha) le_rfl
          _ = (a + b) * s₁ := by ring
          _ = s₁ := by rw [hab, one_mul]
    · rintro ⟨u, ⟨hu₀, hu₁⟩, rfl⟩
      rcases lt_or_eq_of_le hs with hlt | rfl
      · have hne : s₁ - s₀ ≠ 0 := by linarith
        let θ : ℝ := (u - s₀) / (s₁ - s₀)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : 0 ≤ 1 - θ := by
          have : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        refine ⟨(1 - θ, θ), ⟨hθ1, hθ0, by ring⟩, ?_⟩
        dsimp only
        rw [hl_aff (1 - θ) θ s₀ s₁ (by ring)]
        congr 1
        dsimp only [θ]; field_simp [hne]; ring
      · have hu_eq : u = s₀ := by linarith
        rw [hu_eq]
        exact ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by simp⟩

  
  have hIccCover : ∀ (k : Fin n) (q : ℕ) (hq : q + 1 < (T_of k).length),
      Set.Icc (0 : ℝ) ((T_of k)[q + 1]'hq) =
        ⋃ (j : Fin (r_of k)) (_ : j.val ≤ q),
          Set.Icc ((T_of k)[j.val]'(by have := j.isLt; dsimp only [r_of] at this; omega))
                  ((T_of k)[j.val + 1]'(by have := j.isLt; dsimp only [r_of] at this; omega)) := by
    intro k q
    induction q with
    | zero =>
      intro hq
      have h0 := (hT_spec k).2.2.1 (Nat.lt_of_succ_lt hq)
      ext u
      simp only [Set.mem_iUnion]
      constructor
      · intro hu
        refine ⟨⟨0, by dsimp only [r_of]; omega⟩, le_rfl, ?_⟩
        simpa [h0] using hu
      · rintro ⟨j, hj0, huj⟩
        have hj_eq : j.val = 0 := Nat.eq_zero_of_le_zero hj0
        simpa [hj_eq, h0] using huj
    | succ q' ih =>
      intro hq
      have hq' : q' + 1 < (T_of k).length := Nat.lt_of_succ_lt hq
      have hprev := ih hq'
      have h0_le : 0 ≤ (T_of k)[q' + 1]'hq' := by
        have h0 := (hT_spec k).2.2.1 (by omega)
        have hlt := (hT_spec k).2.1 0 (q' + 1) (by omega) hq' (Nat.zero_lt_succ q')
        linarith
      have hstep_lt : (T_of k)[q' + 1]'hq' < (T_of k)[q' + 2]'hq :=
        (hT_spec k).2.1 (q' + 1) (q' + 2) hq' hq (Nat.lt_succ_self _)
      ext u
      simp only [Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨hu0, hu2⟩
        rcases le_total u ((T_of k)[q' + 1]'hq') with hle | hge
        · have hu_prev : u ∈ Set.Icc (0 : ℝ) ((T_of k)[q' + 1]'hq') := ⟨hu0, hle⟩
          rw [hprev] at hu_prev
          simp only [Set.mem_iUnion, Set.mem_Icc] at hu_prev
          rcases hu_prev with ⟨j, hj, h1, h2⟩
          exact ⟨j, Nat.le_succ_of_le hj, h1, h2⟩
        · exact ⟨⟨q' + 1, by dsimp only [r_of]; omega⟩, le_rfl, hge, hu2⟩
      · rintro ⟨j, hj_le, h1, h2⟩
        rcases Nat.of_le_succ hj_le with hj' | hj_eq
        · have hu_prev : u ∈ ⋃ (i : Fin (r_of k)) (_ : i.val ≤ q'),
              Set.Icc ((T_of k)[i.val]'(by have := i.isLt; dsimp only [r_of] at this; omega))
                      ((T_of k)[i.val + 1]'(by have := i.isLt; dsimp only [r_of] at this; omega)) := by
            simp only [Set.mem_iUnion]
            exact ⟨j, hj', h1, h2⟩
          rw [← hprev] at hu_prev
          exact ⟨hu_prev.1, le_trans hu_prev.2 (le_of_lt hstep_lt)⟩
        · have h1' : (T_of k)[q' + 1]'hq' ≤ u := by simpa [hj_eq] using h1
          have h2' : u ≤ (T_of k)[q' + 2]'hq := by simpa [hj_eq] using h2
          exact ⟨le_trans h0_le h1', h2'⟩

  have hEdgeSegEq : ∀ (k : Fin n) (j : Fin (r_of k)) (hm : offFn blocks k.val + j.val < M),
      segment ℝ (V_sub[offFn blocks k.val + j.val]'hm)
        (V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) =
      lineK k '' Set.Icc
        ((T_of k)[j.val]'(by have := j.isLt; dsimp only [r_of] at this; omega))
        ((T_of k)[j.val + 1]'(by have := j.isLt; dsimp only [r_of] at this; omega)) := by
    intro k j hm
    obtain ⟨_, hget0⟩ := hGetAt k j
    have hget1 := (hSuccSpec k j hm).1
    have hlt := (hT_spec k).2.1 j.val (j.val + 1)
      (by have := j.isLt; dsimp only [r_of] at this; omega)
      (by have := j.isLt; dsimp only [r_of] at this; omega)
      (Nat.lt_succ_self j.val)
    rw [hget0, hget1, hLineSubSeg k (le_of_lt hlt)]

  have hSubSegInParent : ∀ (k : Fin n) (j : Fin (r_of k)) (hm : offFn blocks k.val + j.val < M),
      segment ℝ (V_sub[offFn blocks k.val + j.val]'hm)
        (V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) ⊆
      segment ℝ (V[k.val]'k.isLt) (V[(nextV k).val]'(nextV k).isLt) := by
    intro k j hm
    rw [hEdgeSegEq k j hm]
    have hParent : segment ℝ (V[k.val]'k.isLt) (V[(nextV k).val]'(nextV k).isLt) =
        lineK k '' Set.Icc (0 : ℝ) 1 := by
      have h0 : lineK k 0 = V[k.val]'k.isLt := by simp [lineK]
      have h1 : lineK k 1 = V[(nextV k).val]'(nextV k).isLt := by simp [lineK]
      rw [← h0, ← h1, hLineSubSeg k zero_le_one]
    rw [hParent]
    refine Set.image_mono ?_
    intro u ⟨hu1, hu2⟩
    have hT0 := (hT_spec k).2.2.1 (by have := (hT_spec k).1; omega)
    have hTL := (hT_spec k).2.2.2.1 (by have := (hT_spec k).1; omega)
    have hlo : 0 ≤ (T_of k)[j.val]'(by have := j.isLt; dsimp only [r_of] at this; omega) := by
      by_cases hj0 : j.val = 0
      · exact le_of_eq (by simpa [hj0] using hT0.symm)
      · exact le_of_lt (hT0 ▸ (hT_spec k).2.1 0 j.val
          (by have := (hT_spec k).1; omega)
          (by have := j.isLt; dsimp only [r_of] at this; omega)
          (Nat.pos_of_ne_zero hj0))
    have hhi : (T_of k)[j.val + 1]'(by have := j.isLt; dsimp only [r_of] at this; omega) ≤ 1 := by
      by_cases hjL : j.val + 1 = (T_of k).length - 1
      · exact le_of_eq (by simpa [hjL] using hTL)
      · exact le_of_lt (hTL ▸ (hT_spec k).2.1 (j.val + 1) ((T_of k).length - 1)
          (by have := j.isLt; dsimp only [r_of] at this; omega)
          (by have := (hT_spec k).1; omega)
          (by have := j.isLt; dsimp only [r_of] at this; omega))
    exact ⟨le_trans hlo hu1, le_trans hu2 hhi⟩

  have hEdgeUnionVsub : plEdgeUnion V_sub = plEdgeUnion V := by
    ext z
    simp only [plEdgeUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨m, hzm⟩
      obtain ⟨k, j, hmj⟩ := hDecompM m
      have hm_lt : offFn blocks k.val + j.val < M := hmj ▸ m.isLt
      have hzm' : z ∈ segment ℝ (V_sub[offFn blocks k.val + j.val]'hm_lt)
          (V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        simpa [hmj] using hzm
      exact ⟨k, hSubSegInParent k j hm_lt hzm'⟩
    · rintro ⟨k, hzk⟩
      have hParent : segment ℝ (V[k.val]'k.isLt) (V[(nextV k).val]'(nextV k).isLt) =
          lineK k '' Set.Icc (0 : ℝ) 1 := by
        have h0 : lineK k 0 = V[k.val]'k.isLt := by simp [lineK]
        have h1 : lineK k 1 = V[(nextV k).val]'(nextV k).isLt := by simp [lineK]
        rw [← h0, ← h1, hLineSubSeg k zero_le_one]
      rw [hParent] at hzk
      rcases hzk with ⟨u, huI, rfl⟩
      have hTL := (hT_spec k).2.2.2.1 (by have := (hT_spec k).1; omega)
      have hq : (r_of k - 1) + 1 < (T_of k).length := by
        have := hr_pos k; dsimp only [r_of] at this ⊢; omega
      have h1_eq : (T_of k)[(r_of k - 1) + 1]'hq = 1 := by
        have hidx : (r_of k - 1) + 1 = (T_of k).length - 1 := by
          have := hr_pos k; dsimp only [r_of] at this ⊢; omega
        simpa [hidx] using hTL
      have hu_cov : u ∈ Set.Icc (0 : ℝ) ((T_of k)[(r_of k - 1) + 1]'hq) := by rwa [h1_eq]
      rw [hIccCover k (r_of k - 1) hq] at hu_cov
      simp only [Set.mem_iUnion] at hu_cov
      rcases hu_cov with ⟨j, _, huj⟩
      obtain ⟨hm, _⟩ := hGetAt k j
      refine ⟨⟨offFn blocks k.val + j.val, hm⟩, ?_⟩
      change lineK k u ∈ segment ℝ (V_sub[offFn blocks k.val + j.val]'hm)
        (V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos))
      rw [hEdgeSegEq k j hm]
      exact Set.mem_image_of_mem (lineK k) huj

  have hSimpVsub : SegmentSimple V_sub := by
    refine ⟨hM_ge3, ?_, ?_, ?_⟩
    · intro m
      obtain ⟨k, j, hmj⟩ := hDecompM m
      have hm_lt : offFn blocks k.val + j.val < M := hmj ▸ m.isLt
      obtain ⟨_, hget0⟩ := hGetAt k j
      have hget1 := (hSuccSpec k j hm_lt).1
      have hlt := (hT_spec k).2.1 j.val (j.val + 1)
        (by have := j.isLt; dsimp only [r_of] at this; omega)
        (by have := j.isLt; dsimp only [r_of] at this; omega)
        (Nat.lt_succ_self j.val)
      intro heq
      have heq' : V_sub[offFn blocks k.val + j.val]'hm_lt =
          V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
        simpa [hmj] using heq
      rw [hget0, hget1] at heq'
      have := hLineInj k heq'
      linarith
    · intro m z ⟨hz1, hz2⟩
      obtain ⟨k, j, hmj⟩ := hDecompM m
      have hm_lt : offFn blocks k.val + j.val < M := hmj ▸ m.isLt
      have hz1' : z ∈ segment ℝ (V_sub[offFn blocks k.val + j.val]'hm_lt)
          (V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        simpa [hmj] using hz1
      obtain ⟨hget_m1, hcases⟩ := hSuccSpec k j hm_lt
      rcases hcases with ⟨hj1, hmod1⟩ | ⟨hj_eq, hmod1⟩
      · have hm1_lt : offFn blocks k.val + (j.val + 1) < M := by
          have h := Nat.mod_lt (offFn blocks k.val + j.val + 1) hM_pos
          rwa [hmod1] at h
        have hm2_mod : (m.val + 2) % M = (offFn blocks k.val + (j.val + 1) + 1) % M := by
          have h1 : (m.val + 2) % M = ((m.val + 1) % M + 1) % M := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [h1, hmj, hmod1]
        have hz2' : z ∈ segment ℝ (V_sub[offFn blocks k.val + (j.val + 1)]'hm1_lt)
            (V_sub[(offFn blocks k.val + (j.val + 1) + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
          have hi1 : (m.val + 1) % V_sub.length = offFn blocks k.val + (j.val + 1) := by
            dsimp only [M] at hmod1; rw [hmj, hmod1]
          have hi2 : (m.val + 2) % V_sub.length = (offFn blocks k.val + (j.val + 1) + 1) % M :=
            hm2_mod
          simpa only [hi1, hi2] using hz2
        rw [hEdgeSegEq k j hm_lt] at hz1'
        rw [hEdgeSegEq k ⟨j.val + 1, hj1⟩ hm1_lt] at hz2'
        rcases hz1' with ⟨u₁, hu₁, rfl⟩
        rcases hz2' with ⟨u₂, hu₂, hu_eq⟩
        have hu12 : u₁ = u₂ := hLineInj k hu_eq.symm
        have hu_mid : u₁ = (T_of k)[j.val + 1]'(by have := j.isLt; dsimp only [r_of] at this; omega) := by
          have hle1 : u₁ ≤ (T_of k)[j.val + 1]'(by have := j.isLt; dsimp only [r_of] at this; omega) := hu₁.2
          have hge1 : (T_of k)[j.val + 1]'(by have := j.isLt; dsimp only [r_of] at this; omega) ≤ u₂ := hu₂.1
          linarith
        rw [Set.mem_singleton_iff]
        have hmid_val : V_sub[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos) =
            lineK k ((T_of k)[j.val + 1]'(by have := j.isLt; dsimp only [r_of] at this; omega)) := by
          simpa [M, hmj] using hget_m1
        dsimp only [M] at hmid_val
        rw [hmid_val, hu_mid]
      · let k' : Fin n := nextV k
        have hm1_lt : offFn blocks k'.val + 0 < M := by
          have h := Nat.mod_lt (offFn blocks k.val + j.val + 1) hM_pos
          rwa [hmod1] at h
        have hm2_mod : (m.val + 2) % M = (offFn blocks k'.val + 0 + 1) % M := by
          have h1 : (m.val + 2) % M = ((m.val + 1) % M + 1) % M := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [h1, hmj, hmod1]
        have hz2' : z ∈ segment ℝ (V_sub[offFn blocks k'.val + 0]'hm1_lt)
            (V_sub[(offFn blocks k'.val + 0 + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
          have hi1 : (m.val + 1) % V_sub.length = offFn blocks k'.val + 0 := by
            dsimp only [M] at hmod1; rw [hmj, hmod1]
          have hi2 : (m.val + 2) % V_sub.length = (offFn blocks k'.val + 0 + 1) % M :=
            hm2_mod
          simpa only [hi1, hi2] using hz2
        have hz_p1 : z ∈ segment ℝ (V[k.val]'k.isLt) (V[k'.val]'k'.isLt) :=
          hSubSegInParent k j hm_lt hz1'
        have hz_p2 : z ∈ segment ℝ (V[k'.val]'k'.isLt) (V[(nextV k').val]'(nextV k').isLt) :=
          hSubSegInParent k' ⟨0, hr_pos k'⟩ hm1_lt hz2'
        have hk''_mod : (nextV k').val = (k.val + 2) % n := by
          dsimp only [nextV, k']
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hz_p2' : z ∈ segment ℝ (V[(k.val + 1) % n]'(Nat.mod_lt _ hn_pos))
            (V[(k.val + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
          simpa [k', nextV, hk''_mod] using hz_p2
        have hz_eq : z = V[k'.val]'k'.isLt :=
          Set.mem_singleton_iff.mp (hSimp.2.2.1 k ⟨hz_p1, hz_p2'⟩)
        rw [Set.mem_singleton_iff, hz_eq]
        obtain ⟨_, hget_k'0⟩ := hGetAt k' ⟨0, hr_pos k'⟩
        have hT0 := (hT_spec k').2.2.1 (by have := (hT_spec k').1; omega)
        have hVsub_m1 : V_sub[(m.val + 1) % V_sub.length]'(Nat.mod_lt _ hM_pos) = V[k'.val]'k'.isLt := by
          have hidx_eq : (m.val + 1) % V_sub.length = offFn blocks k'.val + 0 := by
            dsimp only [M] at hmod1
            rw [hmj, hmod1]
          calc V_sub[(m.val + 1) % V_sub.length]'(Nat.mod_lt _ hM_pos)
              = V_sub[offFn blocks k'.val + 0]'hm1_lt := by simp [hidx_eq]
            _ = lineK k' ((T_of k')[0]'(by have := (hT_spec k').1; omega)) := hget_k'0
            _ = V[k'.val]'k'.isLt := by rw [hT0]; simp [lineK]
        exact hVsub_m1.symm
    · intro m₁ m₂ hm_ne hm12_ne hm21_ne
      rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨k₁, j₁, hm₁_eq⟩ := hDecompM m₁
      obtain ⟨k₂, j₂, hm₂_eq⟩ := hDecompM m₂
      have hm₁_lt : offFn blocks k₁.val + j₁.val < M := hm₁_eq ▸ m₁.isLt
      have hm₂_lt : offFn blocks k₂.val + j₂.val < M := hm₂_eq ▸ m₂.isLt
      have hz1' : z ∈ segment ℝ (V_sub[offFn blocks k₁.val + j₁.val]'hm₁_lt)
          (V_sub[(offFn blocks k₁.val + j₁.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        simpa [hm₁_eq] using hz1
      have hz2' : z ∈ segment ℝ (V_sub[offFn blocks k₂.val + j₂.val]'hm₂_lt)
          (V_sub[(offFn blocks k₂.val + j₂.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        simpa [hm₂_eq] using hz2
      by_cases hk12 : k₁ = k₂
      · subst hk12
        rw [hEdgeSegEq k₁ j₁ hm₁_lt] at hz1'
        rw [hEdgeSegEq k₁ j₂ hm₂_lt] at hz2'
        rcases hz1' with ⟨u₁, hu₁, rfl⟩
        rcases hz2' with ⟨u₂, hu₂, hu_eq⟩
        have hu12 : u₁ = u₂ := hLineInj k₁ hu_eq.symm
        subst hu12
        have hj1_le_j21 : j₁.val ≤ j₂.val + 1 := by
          by_contra hc
          have hlt : j₂.val + 1 < j₁.val := by omega
          have hTlt := (hT_spec k₁).2.1 (j₂.val + 1) j₁.val
            (by have := j₂.isLt; dsimp only [r_of] at this; omega)
            (by have := j₁.isLt; dsimp only [r_of] at this; omega) hlt
          linarith [hu₁.1, hu₂.2]
        have hj2_le_j11 : j₂.val ≤ j₁.val + 1 := by
          by_contra hc
          have hlt : j₁.val + 1 < j₂.val := by omega
          have hTlt := (hT_spec k₁).2.1 (j₁.val + 1) j₂.val
            (by have := j₁.isLt; dsimp only [r_of] at this; omega)
            (by have := j₂.isLt; dsimp only [r_of] at this; omega) hlt
          linarith [hu₂.1, hu₁.2]
        have hj_ne : j₁.val ≠ j₂.val := by
          intro hjeq; apply hm_ne; rw [hm₁_eq, hm₂_eq, hjeq]
        rcases (show j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val by omega) with h12 | h21
        · have hj1_lt : j₁.val + 1 < r_of k₁ := by rw [h12]; exact j₂.isLt
          rcases (hSuccSpec k₁ j₁ hm₁_lt).2 with ⟨_, hmod⟩ | ⟨heq_r, _⟩
          · apply hm12_ne; rw [hm₁_eq, hm₂_eq, hmod, h12]
          · omega
        · have hj2_lt : j₂.val + 1 < r_of k₁ := by rw [h21]; exact j₁.isLt
          rcases (hSuccSpec k₁ j₂ hm₂_lt).2 with ⟨_, hmod⟩ | ⟨heq_r, _⟩
          · apply hm21_ne; rw [hm₂_eq, hm₁_eq, hmod, h21]
          · omega
      · by_cases hk1_next : (k₁.val + 1) % n = k₂.val
        · have hk2_eq : k₂ = nextV k₁ := Fin.ext hk1_next.symm
          have hz_p1 := hSubSegInParent k₁ j₁ hm₁_lt hz1'
          have hz_p2 := hSubSegInParent k₂ j₂ hm₂_lt hz2'
          have hk''_mod : (nextV k₂).val = (k₁.val + 2) % n := by
            dsimp only [nextV]; rw [← hk1_next, Nat.mod_add_mod, Nat.add_assoc]
          have hz_p2' : z ∈ segment ℝ (V[(k₁.val + 1) % n]'(Nat.mod_lt _ hn_pos))
              (V[(k₁.val + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
            simpa [hk2_eq, nextV, hk''_mod] using hz_p2
          have hz_v : z = V[k₂.val]'k₂.isLt := by
            have h := Set.mem_singleton_iff.mp (hSimp.2.2.1 k₁ ⟨hz_p1, hz_p2'⟩)
            simpa [n, hk1_next] using h
          rw [hEdgeSegEq k₁ j₁ hm₁_lt] at hz1'
          rw [hEdgeSegEq k₂ j₂ hm₂_lt] at hz2'
          rcases hz1' with ⟨u₁, hu₁, hu₁_eq⟩
          rcases hz2' with ⟨u₂, hu₂, hu₂_eq⟩
          have hu₁_1 : u₁ = 1 := hLineInj k₁ (by rw [hu₁_eq, hz_v]; simp [lineK, hk2_eq])
          have hu₂_0 : u₂ = 0 := hLineInj k₂ (by rw [hu₂_eq, hz_v]; simp [lineK])
          have hj1_last : j₁.val + 1 = r_of k₁ := by
            by_contra hc
            have hlt : j₁.val + 1 < (T_of k₁).length - 1 := by
              have := j₁.isLt; dsimp only [r_of] at this hc; omega
            have hTL := (hT_spec k₁).2.2.2.1 (by have := (hT_spec k₁).1; omega)
            have hTlt := (hT_spec k₁).2.1 (j₁.val + 1) ((T_of k₁).length - 1)
              (by have := j₁.isLt; dsimp only [r_of] at this; omega)
              (by have := (hT_spec k₁).1; omega) hlt
            linarith [hu₁.2]
          have hj2_zero : j₂.val = 0 := by
            by_contra hc
            have hT0 := (hT_spec k₂).2.2.1 (by have := (hT_spec k₂).1; omega)
            have hTlt := (hT_spec k₂).2.1 0 j₂.val
              (by have := (hT_spec k₂).1; omega)
              (by have := j₂.isLt; dsimp only [r_of] at this; omega)
              (Nat.pos_of_ne_zero hc)
            linarith [hu₂.1]
          rcases (hSuccSpec k₁ j₁ hm₁_lt).2 with ⟨hlt_r, _⟩ | ⟨_, hmod⟩
          · omega
          · apply hm12_ne
            rw [hm₁_eq, hm₂_eq, hmod, ← hk2_eq, hj2_zero]
        · by_cases hk2_next : (k₂.val + 1) % n = k₁.val
          · have hk1_eq : k₁ = nextV k₂ := Fin.ext hk2_next.symm
            have hz_p2 := hSubSegInParent k₂ j₂ hm₂_lt hz2'
            have hz_p1 := hSubSegInParent k₁ j₁ hm₁_lt hz1'
            have hk''_mod : (nextV k₁).val = (k₂.val + 2) % n := by
              dsimp only [nextV]; rw [← hk2_next, Nat.mod_add_mod, Nat.add_assoc]
            have hz_p1' : z ∈ segment ℝ (V[(k₂.val + 1) % n]'(Nat.mod_lt _ hn_pos))
                (V[(k₂.val + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
              simpa [hk1_eq, nextV, hk''_mod] using hz_p1
            have hz_v : z = V[k₁.val]'k₁.isLt := by
              have h := Set.mem_singleton_iff.mp (hSimp.2.2.1 k₂ ⟨hz_p2, hz_p1'⟩)
              simpa [n, hk2_next] using h
            rw [hEdgeSegEq k₂ j₂ hm₂_lt] at hz2'
            rw [hEdgeSegEq k₁ j₁ hm₁_lt] at hz1'
            rcases hz2' with ⟨u₂, hu₂, hu₂_eq⟩
            rcases hz1' with ⟨u₁, hu₁, hu₁_eq⟩
            have hu₂_1 : u₂ = 1 := hLineInj k₂ (by rw [hu₂_eq, hz_v]; simp [lineK, hk1_eq])
            have hu₁_0 : u₁ = 0 := hLineInj k₁ (by rw [hu₁_eq, hz_v]; simp [lineK])
            have hj2_last : j₂.val + 1 = r_of k₂ := by
              by_contra hc
              have hlt : j₂.val + 1 < (T_of k₂).length - 1 := by
                have := j₂.isLt; dsimp only [r_of] at this hc; omega
              have hTL := (hT_spec k₂).2.2.2.1 (by have := (hT_spec k₂).1; omega)
              have hTlt := (hT_spec k₂).2.1 (j₂.val + 1) ((T_of k₂).length - 1)
                (by have := j₂.isLt; dsimp only [r_of] at this; omega)
                (by have := (hT_spec k₂).1; omega) hlt
              linarith [hu₂.2]
            have hj1_zero : j₁.val = 0 := by
              by_contra hc
              have hT0 := (hT_spec k₁).2.2.1 (by have := (hT_spec k₁).1; omega)
              have hTlt := (hT_spec k₁).2.1 0 j₁.val
                (by have := (hT_spec k₁).1; omega)
                (by have := j₁.isLt; dsimp only [r_of] at this; omega)
                (Nat.pos_of_ne_zero hc)
              linarith [hu₁.1]
            rcases (hSuccSpec k₂ j₂ hm₂_lt).2 with ⟨hlt_r, _⟩ | ⟨_, hmod⟩
            · omega
            · apply hm21_ne
              rw [hm₂_eq, hm₁_eq, hmod, ← hk1_eq, hj1_zero]
          · have hk_val_ne : k₁.val ≠ k₂.val := fun h => hk12 (Fin.ext h)
            have hDisj := hSimp.2.2.2 k₁ k₂ hk_val_ne hk1_next hk2_next
            exact Set.disjoint_left.mp hDisj
              (hSubSegInParent k₁ j₁ hm₁_lt hz1')
              (hSubSegInParent k₂ j₂ hm₂_lt hz2')

  
  let f_inv : R3 → R3 := fun y =>
    if h : ∃ x ∈ plCubeBdry 1, f x = y then Classical.choose h else 0
  have hf_inv_left : ∀ x ∈ plCubeBdry 1, f_inv (f x) = x := by
    intro x hx
    have h : ∃ x' ∈ plCubeBdry 1, f x' = f x := ⟨x, hx, rfl⟩
    dsimp only [f_inv]
    simp only [h, ↓reduceDIte]
    obtain ⟨hx'_mem, hx'_eq⟩ := Classical.choose_spec h
    exact hInjF hx'_mem hx hx'_eq

  let L_dom : List R3 := V_sub.map f_inv
  have hLenL : L_dom.length = M := List.length_map f_inv

  have hSubEdgePull : ∀ m : Fin M,
      let mL : Fin L_dom.length := ⟨m.val, by rw [hLenL]; exact m.isLt⟩
      let mL_next : Fin L_dom.length :=
        ⟨(mL.val + 1) % L_dom.length, Nat.mod_lt _ (by rw [hLenL]; exact hM_pos)⟩
      let m_next : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      segment ℝ (L_dom[mL.val]'mL.isLt) (L_dom[mL_next.val]'mL_next.isLt) ⊆ plCubeBdry 1 ∧
      f '' segment ℝ (L_dom[mL.val]'mL.isLt) (L_dom[mL_next.val]'mL_next.isLt) =
        segment ℝ (V_sub[m.val]'m.isLt) (V_sub[m_next.val]'m_next.isLt) ∧
      f (L_dom[mL.val]'mL.isLt) = V_sub[m.val]'m.isLt ∧
      f (L_dom[mL_next.val]'mL_next.isLt) = V_sub[m_next.val]'m_next.isLt := by
    intro m
    dsimp only
    obtain ⟨k, j, hmj⟩ := hDecompM m
    have hm_lt : offFn blocks k.val + j.val < M := by have := m.isLt; omega
    obtain ⟨_, hget0⟩ := hGetAt k j
    have hget1 := (hSuccSpec k j hm_lt).1
    have hj1_lt : j.val + 1 < (T_of k).length := by
      have := j.isLt; dsimp only [r_of] at this; omega
    obtain ⟨d, hd, hy0_d, hy1_d⟩ := (hT_spec k).2.2.2.2 j.val hj1_lt
    rcases hy0_d with ⟨x₀, hx₀_hull, hfx₀⟩
    rcases hy1_d with ⟨x₁, hx₁_hull, hfx₁⟩
    have hx₀_bdry : x₀ ∈ plCubeBdry 1 := hHullSubBdry d hd hx₀_hull
    have hx₁_bdry : x₁ ∈ plCubeBdry 1 := hHullSubBdry d hd hx₁_hull
    have hVm : V_sub[m.val]'m.isLt = f x₀ := by
      calc V_sub[m.val]'m.isLt
          = V_sub[offFn blocks k.val + j.val]'hm_lt := by simp [hmj]
        _ = lineK k ((T_of k)[j.val]'(Nat.lt_of_succ_lt hj1_lt)) := hget0
        _ = f x₀ := hfx₀.symm
    have hVm1 : V_sub[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos) = f x₁ := by
      calc V_sub[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos)
          = V_sub[(offFn blocks k.val + j.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by simp [hmj]
        _ = lineK k ((T_of k)[j.val + 1]'hj1_lt) := hget1
        _ = f x₁ := hfx₁.symm
    have hLm : L_dom[m.val]'(by rw [hLenL]; exact m.isLt) = x₀ := by
      simp only [L_dom, List.getElem_map, hVm, hf_inv_left x₀ hx₀_bdry]
    have hLm1 : L_dom[(m.val + 1) % L_dom.length]'(Nat.mod_lt _ (by rw [hLenL]; exact hM_pos)) = x₁ := by
      simp only [L_dom, List.getElem_map, hLenL, hVm1, hf_inv_left x₁ hx₁_bdry]
    rw [hLm, hLm1, hVm, hVm1]
    obtain ⟨A, hA⟩ := hAffF d hd
    have hConvD : Convex ℝ (surfTriHull d) := convex_convexHull ℝ _
    have hSegInHull : segment ℝ x₀ x₁ ⊆ surfTriHull d := by
      intro x hx
      rw [segment_eq_image₂] at hx
      rcases hx with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      exact hConvD hx₀_hull hx₁_hull ha hb hab
    refine ⟨fun x hx => hHullSubBdry d hd (hSegInHull hx), ?_, rfl, rfl⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_hull : x ∈ surfTriHull d := hSegInHull hx
      rw [segment_eq_image₂] at hx ⊢
      rcases hx with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      dsimp only at hx_hull ⊢
      refine ⟨(a, b), ⟨ha, hb, hab⟩, ?_⟩
      dsimp only
      rw [hA hx_hull, hAffCombo2 A x₀ x₁ a b hab, ← hA hx₀_hull, ← hA hx₁_hull]
    · intro hy
      rw [segment_eq_image₂] at hy
      rcases hy with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      dsimp only
      have hx_seg : a • x₀ + b • x₁ ∈ segment ℝ x₀ x₁ := by
        rw [segment_eq_image₂]; exact ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
      have hx_hull : a • x₀ + b • x₁ ∈ surfTriHull d := hSegInHull hx_seg
      refine ⟨a • x₀ + b • x₁, hx_seg, ?_⟩
      rw [hA hx_hull, hAffCombo2 A x₀ x₁ a b hab, ← hA hx₀_hull, ← hA hx₁_hull]

  have hSubDom : plEdgeUnion L_dom ⊆ plCubeBdry 1 := by
    intro x hx
    simp only [plEdgeUnion, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hxi⟩
    exact (hSubEdgePull ⟨i.val, by rw [← hLenL]; exact i.isLt⟩).1 (by simpa [hLenL] using hxi)

  have hImgDom : f '' plEdgeUnion L_dom = plEdgeUnion V := by
    rw [← hEdgeUnionVsub]
    ext y
    simp only [plEdgeUnion, Set.image_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hyi⟩
      have hiM : i.val < M := by have := i.isLt; omega
      refine ⟨⟨i.val, hiM⟩, ?_⟩
      have hpull := (hSubEdgePull ⟨i.val, hiM⟩).2.1
      have hyi' : y ∈ f '' segment ℝ (L_dom[i.val]'i.isLt)
          (L_dom[(i.val + 1) % L_dom.length]'(Nat.mod_lt _ (by rw [hLenL]; exact hM_pos))) := hyi
      rwa [hpull] at hyi'
    · rintro ⟨m, hym⟩
      have hmL : m.val < L_dom.length := by have := m.isLt; dsimp only [M] at hLenL; omega
      refine ⟨⟨m.val, hmL⟩, ?_⟩
      have hpull := (hSubEdgePull m).2.1
      dsimp only at hpull
      rwa [hpull]

  have hSimpDom : SegmentSimple L_dom := by
    rcases hSimpVsub with ⟨_, hNeSub, hAdjSub, hDisjSub⟩
    refine ⟨by rw [hLenL]; exact hM_ge3, ?_, ?_, ?_⟩
    · intro i heq
      let m : Fin M := ⟨i.val, by rw [← hLenL]; exact i.isLt⟩
      apply hNeSub m
      have hp := hSubEdgePull m
      dsimp only at hp
      have hf_eq : f (L_dom[i.val]'i.isLt) =
          f (L_dom[(i.val + 1) % L_dom.length]'(Nat.mod_lt _ (by rw [hLenL]; exact hM_pos))) :=
        congrArg f heq
      rw [hp.2.2.1, hp.2.2.2] at hf_eq
      exact hf_eq
    · intro i x ⟨hx1, hx2⟩
      let m : Fin M := ⟨i.val, by rw [← hLenL]; exact i.isLt⟩
      let m1 : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      have hp0 := hSubEdgePull m
      have hp1 := hSubEdgePull m1
      dsimp only at hp0 hp1
      have hx_bdry : x ∈ plCubeBdry 1 := hp0.1 hx1
      have hmid_bdry : L_dom[(i.val + 1) % L_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈
          plCubeBdry 1 := hp0.1 (right_mem_segment ℝ _ _)
      have hfx1 : f x ∈ segment ℝ (V_sub[m.val]'m.isLt)
          (V_sub[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        rw [← hp0.2.1]; exact Set.mem_image_of_mem f hx1
      have hm2_eq : ((i.val + 1) % M + 1) % M = (i.val + 2) % M := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hx2' : x ∈ segment ℝ (L_dom[m1.val]'(by rw [hLenL]; exact m1.isLt))
          (L_dom[(m1.val + 1) % L_dom.length]'(Nat.mod_lt _ (by rw [hLenL]; exact hM_pos))) := by
        simpa [m1, hLenL, hm2_eq] using hx2
      have hfx2 : f x ∈ segment ℝ (V_sub[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos))
          (V_sub[(m.val + 2) % M]'(Nat.mod_lt _ hM_pos)) := by
        have h := Set.mem_image_of_mem f hx2'
        rw [hp1.2.1] at h
        simpa [m1, m, hm2_eq] using h
      have hfx_eq : f x = V_sub[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
        Set.mem_singleton_iff.mp (hAdjSub m ⟨hfx1, hfx2⟩)
      rw [← hp0.2.2.2] at hfx_eq
      rw [Set.mem_singleton_iff]
      exact hInjF hx_bdry hmid_bdry hfx_eq
    · intro i₁ i₂ hi_ne hi12 hi21
      rw [Set.disjoint_left]
      intro x hx1 hx2
      let m₁ : Fin M := ⟨i₁.val, by rw [← hLenL]; exact i₁.isLt⟩
      let m₂ : Fin M := ⟨i₂.val, by rw [← hLenL]; exact i₂.isLt⟩
      have hp1 := hSubEdgePull m₁
      have hp2 := hSubEdgePull m₂
      dsimp only at hp1 hp2
      have hfx1 : f x ∈ segment ℝ (V_sub[m₁.val]'m₁.isLt)
          (V_sub[(m₁.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        rw [← hp1.2.1]; exact Set.mem_image_of_mem f hx1
      have hfx2 : f x ∈ segment ℝ (V_sub[m₂.val]'m₂.isLt)
          (V_sub[(m₂.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        rw [← hp2.2.1]; exact Set.mem_image_of_mem f hx2
      have hDisj := hDisjSub m₁ m₂ hi_ne (by simpa [m₁, m₂, hLenL] using hi12)
        (by simpa [m₁, m₂, hLenL] using hi21)
      exact Set.disjoint_left.mp hDisj hfx1 hfx2

  
  
  
  have hCompPL := global_pl_comp_arrangement_and_hull_push.1
  have hSplitCube := global_pl_comp_arrangement_and_hull_push.2.1

  have hPL_id : IsGlobalPLHomeoR3 (fun x => x) (fun x => x) := by
    refine ⟨continuous_id, continuous_id, fun _ => rfl, fun _ => rfl, fun R hR => ?_⟩
    obtain ⟨cells_R, hPart_R, _⟩ := hSplitCube R hR []
    have hPA : IsPiecewiseAffineMapOn (closedCube3 R) (fun x => x) :=
      ⟨continuousOn_id, cells_R, hPart_R, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩
    exact ⟨hPA, hPA⟩

  have hClosed_Ldom : IsClosed (plEdgeUnion L_dom) := by
    unfold plEdgeUnion
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← convexHull_pair]
    exact Set.Finite.isClosed_convexHull ℝ
      ((Set.finite_singleton _).insert _)

  have hUnion_Ldom : plEdgeUnion L_dom ∪ plCubeBdry 1 = plCubeBdry 1 :=
    Set.union_eq_right.mpr hSubDom

  have hInter_Ldom : plEdgeUnion L_dom ∩ plCubeBdry 1 = (fun x => x) '' plEdgeUnion L_dom := by
    rw [Set.inter_eq_left.mpr hSubDom, Set.image_id']

  have hNe_cap : (plCubeBdry 1 \ ((fun x => x) '' plEdgeUnion L_dom)).Nonempty := by
    rw [Set.image_id']
    obtain ⟨y₀, hy₀_K, hy₀_notV⟩ := hNe
    rw [← hImgF] at hy₀_K
    rcases hy₀_K with ⟨x₀, hx₀_bdry, rfl⟩
    refine ⟨x₀, hx₀_bdry, ?_⟩
    intro hx₀_L
    apply hy₀_notV
    rw [← hImgDom]
    exact Set.mem_image_of_mem f hx₀_L

  obtain ⟨Ψ_norm, Ψ_norm_inv, Q, hPL_norm, hNorm_cube, hNorm_bdry, _,
      hSimpQ, hInSqQ, hAlignCont⟩ :=
    punctured_cube_unfold_and_cone_lift hCompPL hSplitCube L_dom (fun x => x) (fun x => x)
      (plEdgeUnion L_dom) (plCubeBdry 1) hSimpDom hPL_id hClosed_Ldom
      hUnion_Ldom hInter_Ldom hNe_cap

  obtain ⟨Φ₂, Φ₂_inv, hPA2, hImgQ2⟩ := ambient_pl_schoenflies_square4 Q hSimpQ hInSqQ
  obtain ⟨Ψ_align, Ψ_align_inv, hPL_align, hAlign_cube, hAlign_bdry, _, hAlign_eq⟩ :=
    hAlignCont Φ₂ Φ₂_inv hPA2 hImgQ2

  let Ψ_tot : R3 → R3 := Ψ_align ∘ Ψ_norm
  let Ψ_tot_inv : R3 → R3 := Ψ_norm_inv ∘ Ψ_align_inv
  have hPL_tot : IsGlobalPLHomeoR3 Ψ_tot Ψ_tot_inv :=
    hCompPL Ψ_norm Ψ_norm_inv Ψ_align Ψ_align_inv hPL_norm hPL_align

  have hInvImgTot : ∀ {A B : Set R3}, Ψ_tot '' A = B → Ψ_tot_inv '' B = A := by
    intro A B hEq
    rw [← hEq, Set.image_image]
    have hId : (fun x => Ψ_tot_inv (Ψ_tot x)) = id := funext hPL_tot.2.2.1
    rw [hId, Set.image_id]

  have hTot_cube : Ψ_tot '' closedCube3 1 = closedCube3 1 := by
    dsimp only [Ψ_tot]; rw [Set.image_comp, hNorm_cube, hAlign_cube]
  have hTot_bdry : Ψ_tot '' plCubeBdry 1 = plCubeBdry 1 := by
    dsimp only [Ψ_tot]; rw [Set.image_comp, hNorm_bdry, hAlign_bdry]
  have hTot_eq : Ψ_tot '' plEdgeUnion L_dom = plCubeEquator := by
    dsimp only [Ψ_tot]
    rw [Set.image_comp]
    simpa [Set.image_id] using hAlign_eq

  have hTotInv_bdry : Ψ_tot_inv '' plCubeBdry 1 = plCubeBdry 1 := hInvImgTot hTot_bdry
  have hTotInv_eq : Ψ_tot_inv '' plCubeEquator = plEdgeUnion L_dom := hInvImgTot hTot_eq
  have hMaps_bdry : Set.MapsTo Ψ_tot_inv (plCubeBdry 1) (plCubeBdry 1) := by
    intro x hx; rw [← hTotInv_bdry]; exact Set.mem_image_of_mem Ψ_tot_inv hx

  
  
  
  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let eBasis : Fin 3 → R3 := fun k =>
    if k.val = 0 then e₀ else if k.val = 1 then e₁ else e₂

  have hInnerBasis : ∀ (k : Fin 3) (y : R3), inner ℝ (eBasis k) y = y k := by
    intro k y
    fin_cases k <;> (rw [hInnerEq]; simp [eBasis, e₀, e₁, e₂, BraidClosure.mkR3])

  have hInnerCross : ∀ (a b y : R3), inner ℝ (crossR3 a b) y = det3Vec y a b := by
    intro a b y
    rw [hInnerEq]
    unfold crossR3 det3Vec
    simp [BraidClosure.mkR3]
    ring

  
  have hFin3Cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
    intro i; fin_cases i <;> decide

  have hColOfCrossZero : ∀ v₁ v₂ v₃ : R3,
      crossR3 (v₂ - v₁) (v₃ - v₁) = 0 → Collinear ℝ ({v₁, v₂, v₃} : Set R3) := by
    intro v₁ v₂ v₃ hcr
    let u := v₂ - v₁
    let w := v₃ - v₁
    have hc0 : u 1 * w 2 - u 2 * w 1 = 0 := by
      simpa [crossR3, BraidClosure.mkR3, u, w] using congrArg (fun z : R3 => z 0) hcr
    have hc1 : u 2 * w 0 - u 0 * w 2 = 0 := by
      simpa [crossR3, BraidClosure.mkR3, u, w] using congrArg (fun z : R3 => z 1) hcr
    have hc2 : u 0 * w 1 - u 1 * w 0 = 0 := by
      simpa [crossR3, BraidClosure.mkR3, u, w] using congrArg (fun z : R3 => z 2) hcr
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hu : u = 0
    · refine ⟨v₁, w, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz1 | hz2 | hz3
      · rw [hz1]; exact ⟨0, by simp⟩
      · rw [hz2]; refine ⟨0, ?_⟩
        have hv2 : v₂ = v₁ := sub_eq_zero.mp hu
        rw [hv2]; simp
      · rw [hz3]; exact ⟨1, by change v₃ = (1 : ℝ) • (v₃ - v₁) + v₁; simp⟩
    · have hExistsCoord : ∃ i : Fin 3, u i ≠ 0 := by
        by_contra hAll
        apply hu
        ext i
        exact not_not.mp fun hne => hAll ⟨i, hne⟩
      obtain ⟨i, hui⟩ := hExistsCoord
      let r : ℝ := w i / u i
      have hw_eq : w = r • u := by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, r]
        have hij : u i * w j = w i * u j := by
          rcases hFin3Cases i with rfl | rfl | rfl <;>
            rcases hFin3Cases j with rfl | rfl | rfl <;> linarith
        field_simp [hui]
        linarith
      refine ⟨v₁, u, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz1 | hz2 | hz3
      · rw [hz1]; exact ⟨0, by simp⟩
      · rw [hz2]; exact ⟨1, by change v₂ = (1 : ℝ) • (v₂ - v₁) + v₁; simp⟩
      · rw [hz3]; refine ⟨r, ?_⟩
        change v₃ = r • u + v₁
        rw [← hw_eq]
        dsimp only [w]
        abel

  
  let coneN1 : R3 × R3 × R3 → R3 := fun d₀ =>
    (-det3Vec d₀.1 d₀.2.1 d₀.2.2) • crossR3 d₀.2.1 d₀.2.2
  let coneN2 : R3 × R3 × R3 → R3 := fun d₀ =>
    (-det3Vec d₀.1 d₀.2.1 d₀.2.2) • crossR3 d₀.2.2 d₀.1
  let coneN3 : R3 × R3 × R3 → R3 := fun d₀ =>
    (-det3Vec d₀.1 d₀.2.1 d₀.2.2) • crossR3 d₀.1 d₀.2.1

  have hDomTriChar : ∀ d₀ ∈ domTris,
      ∃ (k : Fin 3) (σ : ℝ),
        (σ = 1 ∨ σ = -1) ∧
        (∀ w ∈ surfTriHull d₀,
          inner ℝ (eBasis k) w ≤ σ ∧
          inner ℝ (-eBasis k) w ≤ -σ ∧
          inner ℝ (coneN1 d₀) w ≤ 0 ∧
          inner ℝ (coneN2 d₀) w ≤ 0 ∧
          inner ℝ (coneN3 d₀) w ≤ 0) ∧
        (∀ y : R3,
          inner ℝ (eBasis k) y ≤ σ →
          inner ℝ (-eBasis k) y ≤ -σ →
          inner ℝ (coneN1 d₀) y ≤ 0 →
          inner ℝ (coneN2 d₀) y ≤ 0 →
          inner ℝ (coneN3 d₀) y ≤ 0 →
          y ∈ surfTriHull d₀) := by
    intro d₀ hd₀
    let v₁ := d₀.1
    let v₂ := d₀.2.1
    let v₃ := d₀.2.2
    have hv₁_b : v₁ ∈ plCubeBdry 1 := hHullSubBdry d₀ hd₀ (subset_convexHull ℝ _ (by simp [surfTriVerts, v₁]))
    have hv₂_b : v₂ ∈ plCubeBdry 1 := hHullSubBdry d₀ hd₀ (subset_convexHull ℝ _ (by simp [surfTriVerts, v₂]))
    have hv₃_b : v₃ ∈ plCubeBdry 1 := hHullSubBdry d₀ hd₀ (subset_convexHull ℝ _ (by simp [surfTriVerts, v₃]))
    let b₀ : R3 := (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ + (1 / 3 : ℝ) • v₃
    have hb₀_b : b₀ ∈ plCubeBdry 1 := hHullSubBdry d₀ hd₀ (hTriBaryMem d₀)
    have hExistsK : ∃ k : Fin 3, 1 ≤ |b₀ k| := by
      by_contra hAll
      exact hb₀_b.2 (fun i => lt_of_not_ge (fun hge => hAll ⟨i, hge⟩))
    obtain ⟨k, hk_abs⟩ := hExistsK
    have hv₁_k := abs_le.mp (hv₁_b.1 k)
    have hv₂_k := abs_le.mp (hv₂_b.1 k)
    have hv₃_k := abs_le.mp (hv₃_b.1 k)
    have hb₀_k : b₀ k = (1 / 3 : ℝ) * v₁ k + (1 / 3 : ℝ) * v₂ k + (1 / 3 : ℝ) * v₃ k := by
      simp [b₀]
    have hSameFace : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ v₁ k = σ ∧ v₂ k = σ ∧ v₃ k = σ := by
      rcases le_abs.mp hk_abs with hge1 | hle_neg1
      · exact ⟨1, Or.inl rfl, by linarith, by linarith, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith, by linarith, by linarith⟩
    obtain ⟨σ, hσ_cases, hv₁_eq, hv₂_eq, hv₃_eq⟩ := hSameFace
    have hσ_ne : σ ≠ 0 := by rcases hσ_cases with rfl | rfl <;> norm_num

    let D : ℝ := det3Vec v₁ v₂ v₃
    have hD_ne : D ≠ 0 := by
      intro hD0
      apply hDomConf.2.1 d₀ hd₀
      apply hColOfCrossZero v₁ v₂ v₃
      ext idx
      have h0 : (0 : R3) idx = 0 := rfl
      rw [h0]
      dsimp only [D] at hD0
      unfold crossR3
      rcases hFin3Cases k with rfl | rfl | rfl <;>
        rcases hFin3Cases idx with rfl | rfl | rfl <;>
        simp [BraidClosure.mkR3]
      all_goals
        unfold det3Vec at hD0
        rw [hv₁_eq, hv₂_eq, hv₃_eq] at hD0
        try rw [hv₁_eq, hv₂_eq, hv₃_eq]
      all_goals
        rcases hσ_cases with rfl | rfl <;> (ring_nf at hD0 ⊢; try linarith)

    have hD2_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hD_ne

    refine ⟨k, σ, hσ_cases, ?_, ?_⟩
    · have hSub1 : surfTriVerts d₀ ⊆ {w : R3 | inner ℝ (eBasis k) w ≤ σ} := by
        rintro z (rfl | rfl | rfl) <;> (change inner ℝ (eBasis k) _ ≤ σ; rw [hInnerBasis]; linarith)
      have hSub2 : surfTriVerts d₀ ⊆ {w : R3 | inner ℝ (-eBasis k) w ≤ -σ} := by
        rintro z (rfl | rfl | rfl) <;>
          (change inner ℝ (-eBasis k) _ ≤ -σ; rw [inner_neg_left, hInnerBasis]; linarith)
      have hSubN1 : surfTriVerts d₀ ⊆ {w : R3 | inner ℝ (coneN1 d₀) w ≤ 0} := by
        rintro z (rfl | rfl | rfl)
        · change inner ℝ (coneN1 d₀) v₁ ≤ 0; dsimp only [coneN1]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]; change (-D) * D ≤ 0; nlinarith
        · change inner ℝ (coneN1 d₀) v₂ ≤ 0; dsimp only [coneN1]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]; unfold det3Vec; linarith [show v₂ 0 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) - v₂ 1 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) + v₂ 2 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0) = 0 by ring]
        · change inner ℝ (coneN1 d₀) v₃ ≤ 0; dsimp only [coneN1]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]; unfold det3Vec; linarith [show v₃ 0 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) - v₃ 1 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) + v₃ 2 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0) = 0 by ring]
      have hSubN2 : surfTriVerts d₀ ⊆ {w : R3 | inner ℝ (coneN2 d₀) w ≤ 0} := by
        rintro z (rfl | rfl | rfl)
        · change inner ℝ (coneN2 d₀) v₁ ≤ 0; dsimp only [coneN2]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]; unfold det3Vec; nlinarith [show (-D) * (v₁ 0 * (v₃ 1 * v₁ 2 - v₃ 2 * v₁ 1) - v₁ 1 * (v₃ 0 * v₁ 2 - v₃ 2 * v₁ 0) + v₁ 2 * (v₃ 0 * v₁ 1 - v₃ 1 * v₁ 0)) = 0 by ring]
        · change inner ℝ (coneN2 d₀) v₂ ≤ 0; dsimp only [coneN2]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]
          have hcyc : det3Vec v₂ v₃ v₁ = D := by dsimp only [D]; unfold det3Vec; ring
          rw [hcyc]; nlinarith
        · change inner ℝ (coneN2 d₀) v₃ ≤ 0; dsimp only [coneN2]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]; unfold det3Vec; nlinarith [show (-D) * (v₃ 0 * (v₃ 1 * v₁ 2 - v₃ 2 * v₁ 1) - v₃ 1 * (v₃ 0 * v₁ 2 - v₃ 2 * v₁ 0) + v₃ 2 * (v₃ 0 * v₁ 1 - v₃ 1 * v₁ 0)) = 0 by ring]
      have hSubN3 : surfTriVerts d₀ ⊆ {w : R3 | inner ℝ (coneN3 d₀) w ≤ 0} := by
        rintro z (rfl | rfl | rfl)
        · change inner ℝ (coneN3 d₀) v₁ ≤ 0; dsimp only [coneN3]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]; unfold det3Vec; nlinarith [show (-D) * (v₁ 0 * (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) - v₁ 1 * (v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0) + v₁ 2 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)) = 0 by ring]
        · change inner ℝ (coneN3 d₀) v₂ ≤ 0; dsimp only [coneN3]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]; unfold det3Vec; nlinarith [show (-D) * (v₂ 0 * (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) - v₂ 1 * (v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0) + v₂ 2 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)) = 0 by ring]
        · change inner ℝ (coneN3 d₀) v₃ ≤ 0; dsimp only [coneN3]; rw [inner_smul_left, hInnerCross]
          simp only [conj_trivial]
          have hcyc : det3Vec v₃ v₁ v₂ = D := by dsimp only [D]; unfold det3Vec; ring
          rw [hcyc]; nlinarith
      intro w hw
      exact ⟨convexHull_min hSub1 (hHalfSpaceConv _ _) hw,
        convexHull_min hSub2 (hHalfSpaceConv _ _) hw,
        convexHull_min hSubN1 (hHalfSpaceConv _ _) hw,
        convexHull_min hSubN2 (hHalfSpaceConv _ _) hw,
        convexHull_min hSubN3 (hHalfSpaceConv _ _) hw⟩
    · intro y hy1 hy2 hn1 hn2 hn3
      rw [hInnerBasis] at hy1
      rw [inner_neg_left, hInnerBasis] at hy2
      have hy_k : y k = σ := by linarith
      let l1 : ℝ := det3Vec y v₂ v₃ / D
      let l2 : ℝ := det3Vec y v₃ v₁ / D
      let l3 : ℝ := det3Vec y v₁ v₂ / D
      have hy_comb : y = l1 • v₁ + l2 • v₂ + l3 • v₃ := by
        ext idx
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, l1, l2, l3]
        field_simp [hD_ne]
        dsimp only [D]
        rcases hFin3Cases idx with rfl | rfl | rfl <;> (unfold det3Vec; ring)
      have hsum : l1 + l2 + l3 = 1 := by
        have hk_eval := congrArg (fun z : R3 => z k) hy_comb
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk_eval
        rw [hy_k, hv₁_eq, hv₂_eq, hv₃_eq] at hk_eval
        have hmul : (l1 + l2 + l3 - 1) * σ = 0 := by linear_combination -hk_eval
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hσ_ne)
      have hl1 : 0 ≤ l1 := by
        dsimp only [coneN1] at hn1
        rw [inner_smul_left, hInnerCross, conj_trivial] at hn1
        have hrel : (-D) * det3Vec y v₂ v₃ = -(D ^ 2) * l1 := by
          dsimp only [l1, D]; field_simp [hD_ne]
        change (-D) * det3Vec y v₂ v₃ ≤ 0 at hn1
        rw [hrel] at hn1; nlinarith
      have hl2 : 0 ≤ l2 := by
        dsimp only [coneN2] at hn2
        rw [inner_smul_left, hInnerCross, conj_trivial] at hn2
        have hrel : (-D) * det3Vec y v₃ v₁ = -(D ^ 2) * l2 := by
          dsimp only [l2, D]; field_simp [hD_ne]
        change (-D) * det3Vec y v₃ v₁ ≤ 0 at hn2
        rw [hrel] at hn2; nlinarith
      have hl3 : 0 ≤ l3 := by
        dsimp only [coneN3] at hn3
        rw [inner_smul_left, hInnerCross, conj_trivial] at hn3
        have hrel : (-D) * det3Vec y v₁ v₂ = -(D ^ 2) * l3 := by
          dsimp only [l3, D]; field_simp [hD_ne]
        change (-D) * det3Vec y v₁ v₂ ≤ 0 at hn3
        rw [hrel] at hn3; nlinarith
      rw [hy_comb]
      exact hBary3Mem d₀ l1 l2 l3 hl1 hl2 hl3 hsum

  
  obtain ⟨_, cells_Ψ, hPart_Ψ, hAff_Ψ⟩ := (hPL_tot.2.2.2.2 1 one_pos).2
  let B_of : Fin cells_Ψ.length → R3 →ᵃ[ℝ] R3 := fun r =>
    Classical.choose (hAff_Ψ (cells_Ψ[r.val]'r.isLt) (List.getElem_mem r.isLt))
  have hB_spec : ∀ r : Fin cells_Ψ.length,
      Set.EqOn Ψ_tot_inv (B_of r) (polyCellSet (cells_Ψ[r.val]'r.isLt)) :=
    fun r => Classical.choose_spec (hAff_Ψ (cells_Ψ[r.val]'r.isLt) (List.getElem_mem r.isLt))

  let pullPlane : (R3 →ᵃ[ℝ] R3) → R3 × ℝ → R3 × ℝ := fun B p =>
    (BraidClosure.mkR3 (inner ℝ p.1 (B.linear e₀))
                       (inner ℝ p.1 (B.linear e₁))
                       (inner ℝ p.1 (B.linear e₂)),
     p.2 - inner ℝ p.1 (B 0))

  have hPullPlaneIff : ∀ (B : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
      inner ℝ (pullPlane B p).1 x ≤ (pullPlane B p).2 ↔ inner ℝ p.1 (B x) ≤ p.2 := by
    intro B p x
    have hx_decomp : x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
      ext idx
      fin_cases idx <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
    have hBx : B x = x 0 • B.linear e₀ + x 1 • B.linear e₁ + x 2 • B.linear e₂ + B 0 := by
      rw [hAffDecomp B x]
      conv_lhs => rw [hx_decomp]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    have hId : inner ℝ (pullPlane B p).1 x = inner ℝ p.1 (B x) - inner ℝ p.1 (B 0) := by
      rw [hBx, inner_add_right, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
      dsimp only [pullPlane]
      rw [hInnerEq (BraidClosure.mkR3 _ _ _) x]
      simp [BraidClosure.mkR3]
      ring
    constructor <;> intro h
    · dsimp only [pullPlane] at h; linarith
    · dsimp only [pullPlane]; linarith

  let facePlanes : List (R3 × ℝ) :=
    [e₀, e₁, e₂].flatMap (fun e => [(e, 1), (-e, -1), (e, -1), (-e, 1)])
  let conePlanes : List (R3 × ℝ) :=
    facePlanes ++ domTris.flatMap (fun d₀ => [(coneN1 d₀, 0), (coneN2 d₀, 0), (coneN3 d₀, 0)])
  let pullPlanes : List (R3 × ℝ) :=
    (List.finRange cells_Ψ.length).flatMap (fun r => conePlanes.map (pullPlane (B_of r)))
  let allPlanes : List (R3 × ℝ) :=
    (eVertical, 0) :: (cells_Ψ.flatten ++ pullPlanes)

  obtain ⟨domTris_eq, hConf_eq, hCar_eq, _, hSign_eq⟩ :=
    cube_bdry_sign_definite_conforming_triangulation allPlanes

  let f_eq : R3 → R3 := f ∘ Ψ_tot_inv

  
  have hBaryPin : ∀ d ∈ domTris_eq, ∀ p ∈ allPlanes,
      inner ℝ p.1 ((1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2) ≤ p.2 →
      ∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2 := by
    intro d hd p hp hb_le
    rcases hSign_eq d hd p hp with hAllLe | hAllGe
    · exact hAllLe
    · have hv1 : p.2 ≤ inner ℝ p.1 d.1 := hAllGe d.1 (subset_convexHull ℝ _ (by simp [surfTriVerts]))
      have hv2 : p.2 ≤ inner ℝ p.1 d.2.1 := hAllGe d.2.1 (subset_convexHull ℝ _ (by simp [surfTriVerts]))
      have hv3 : p.2 ≤ inner ℝ p.1 d.2.2 := hAllGe d.2.2 (subset_convexHull ℝ _ (by simp [surfTriVerts]))
      rw [inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right] at hb_le
      have hSub : surfTriVerts d ⊆ {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        rintro z (rfl | rfl | rfl) <;> (change inner ℝ p.1 _ ≤ p.2; linarith)
      exact fun x hx => convexHull_min hSub (hHalfSpaceConv p.1 p.2) hx

  refine ⟨domTris_eq, f_eq, hConf_eq, hCar_eq, ?_, ?_, ?_, ?_, ?_⟩
  · exact hContF.comp hPL_tot.2.1.continuousOn hMaps_bdry
  · exact hInjF.comp (Function.LeftInverse.injective hPL_tot.2.2.2.1).injOn hMaps_bdry
  · intro d hd
    have hHullSubEq : surfTriHull d ⊆ plCubeBdry 1 := by
      rw [← hCar_eq]; exact Set.subset_biUnion_of_mem hd
    refine ⟨?_, ?_⟩
    · rcases hSign_eq d hd (eVertical, 0) List.mem_cons_self with hle | hge
      · left; intro x hx; simpa [hInnerEz x] using hle x hx
      · right; intro x hx; simpa [hInnerEz x] using hge x hx
    · let b_d : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
      have hb_bdry : b_d ∈ plCubeBdry 1 := hHullSubEq (hTriBaryMem d)
      have hb_cube : b_d ∈ closedCube3 1 := hb_bdry.1
      rw [hPart_Ψ.2.2] at hb_cube
      rcases hb_cube with ⟨H, hH_mem, hb_H⟩
      obtain ⟨r_idx, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hH_mem
      let r : Fin cells_Ψ.length := ⟨r_idx, hr_lt⟩
      have hHullInCell : surfTriHull d ⊆ polyCellSet (cells_Ψ[r.val]'r.isLt) := by
        intro x hx p hp
        have hp_all : p ∈ allPlanes :=
          List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_flatten.mpr ⟨cells_Ψ[r.val]'r.isLt, List.getElem_mem r.isLt, hp⟩))
        exact hBaryPin d hd p hp_all (hb_H p hp) x hx
      have hPullPin : ∀ p ∈ conePlanes,
          inner ℝ p.1 (B_of r b_d) ≤ p.2 →
          ∀ x ∈ surfTriHull d, inner ℝ p.1 (B_of r x) ≤ p.2 := by
        intro p hp_cone hb_cone x hx
        have hp_pull : pullPlane (B_of r) p ∈ allPlanes := by
          refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
          rw [List.mem_flatMap]
          exact ⟨r, List.mem_finRange r, List.mem_map_of_mem hp_cone⟩
        have hb_pull : inner ℝ (pullPlane (B_of r) p).1 b_d ≤ (pullPlane (B_of r) p).2 :=
          (hPullPlaneIff (B_of r) p b_d).mpr hb_cone
        exact (hPullPlaneIff (B_of r) p x).mp (hBaryPin d hd _ hp_pull hb_pull x hx)

      let w_b : R3 := B_of r b_d
      have hw_eq : w_b = Ψ_tot_inv b_d := (hB_spec r hb_H).symm
      have hw_bdry : w_b ∈ plCubeBdry 1 := by
        rw [hw_eq]; exact hMaps_bdry hb_bdry
      rw [← hDomCar] at hw_bdry
      simp only [surfCarrier, Set.mem_iUnion] at hw_bdry
      rcases hw_bdry with ⟨d₀, hd₀, hw_d₀⟩
      obtain ⟨k, σ, hσ_cases, hFwd0, hBwd0⟩ := hDomTriChar d₀ hd₀
      obtain ⟨hw_ek1, hw_ek2, hw_n1, hw_n2, hw_n3⟩ := hFwd0 w_b hw_d₀
      have hMemFace1 : (eBasis k, σ) ∈ conePlanes := by
        refine List.mem_append_left _ ?_
        rcases hσ_cases with rfl | rfl <;> fin_cases k <;> simp [facePlanes, eBasis]
      have hMemFace2 : (-eBasis k, -σ) ∈ conePlanes := by
        refine List.mem_append_left _ ?_
        rcases hσ_cases with rfl | rfl <;> fin_cases k <;> simp [facePlanes, eBasis]
      have hMemN1 : (coneN1 d₀, 0) ∈ conePlanes :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨d₀, hd₀, by simp⟩)
      have hMemN2 : (coneN2 d₀, 0) ∈ conePlanes :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨d₀, hd₀, by simp⟩)
      have hMemN3 : (coneN3 d₀, 0) ∈ conePlanes :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨d₀, hd₀, by simp⟩)
      obtain ⟨A₀, hA₀⟩ := hAffF d₀ hd₀
      refine ⟨A₀.comp (B_of r), ?_⟩
      intro x hx
      have hx_Ψ : Ψ_tot_inv x = B_of r x := hB_spec r (hHullInCell hx)
      have hx_d₀ : B_of r x ∈ surfTriHull d₀ :=
        hBwd0 (B_of r x)
          (hPullPin (eBasis k, σ) hMemFace1 hw_ek1 x hx)
          (hPullPin (-eBasis k, -σ) hMemFace2 hw_ek2 x hx)
          (hPullPin (coneN1 d₀, 0) hMemN1 hw_n1 x hx)
          (hPullPin (coneN2 d₀, 0) hMemN2 hw_n2 x hx)
          (hPullPin (coneN3 d₀, 0) hMemN3 hw_n3 x hx)
      change f (Ψ_tot_inv x) = A₀ (B_of r x)
      rw [hx_Ψ]
      exact hA₀ hx_d₀
  · dsimp only [f_eq]
    rw [Set.image_comp, hTotInv_bdry, hImgF]
  · dsimp only [f_eq]
    rw [Set.image_comp, hTotInv_eq, hImgDom]


theorem saddle_level_tri_slice_classification (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hMan : PolySphereManifoldSpec K)
    (hGen : IsGenericHeightDir K eVertical)
    (Q : R3) (hQ : Q ∈ surfVertFinset K) :
    let K_s := stradTris K (Q 2)
    (∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t) ∧
    (∀ t ∈ K, ¬ isStradTri (Q 2) t → surfTriHull t ∩ {y : R3 | y 2 = Q 2} ⊆ {Q}) ∧
    ∃ ends : Fin K_s.length → R3 × R3,
      (∀ i : Fin K_s.length,
        let t := K_s[i.val]'i.isLt
        let p₁ := (ends i).1
        let p₂ := (ends i).2
        p₁ ≠ p₂ ∧
        p₁ 2 = Q 2 ∧
        p₂ 2 = Q 2 ∧
        surfTriHull t ∩ {y : R3 | y 2 = Q 2} = segment ℝ p₁ p₂ ∧
        (∀ t' ∈ K, segment ℝ p₁ p₂ ⊆ surfTriHull t' → t' = t) ∧
        (Q ∈ surfTriVerts t ↔ (p₁ = Q ∨ p₂ = Q))) ∧
      (∀ i j : Fin K_s.length, i ≠ j →
        segment ℝ (ends i).1 (ends i).2 ∩ segment ℝ (ends j).1 (ends j).2 =
          ({(ends i).1, (ends i).2} : Set R3) ∩ {(ends j).1, (ends j).2} ∧
        ({(ends i).1, (ends i).2} : Set R3) ≠ {(ends j).1, (ends j).2}) ∧
      (∀ (i : Fin K_s.length) (p : R3),
        (p = (ends i).1 ∨ p = (ends i).2) → p ≠ Q →
        (∃ u_lo ∈ surfVertFinset K, ∃ u_hi ∈ surfVertFinset K,
          u_lo 2 < Q 2 ∧ Q 2 < u_hi 2 ∧
          p ∈ openSegment ℝ u_lo u_hi ∧
          ∀ t ∈ K, p ∈ surfTriHull t ↔ u_lo ∈ surfTriVerts t ∧ u_hi ∈ surfTriVerts t) ∧
        (∃! j : Fin K_s.length, j ≠ i ∧ (p = (ends j).1 ∨ p = (ends j).2))) :=
by
  classical
  have hOfDec : ∀ {P : Prop} {inst : Decidable P}, @decide P inst = true → P :=
    fun h => @of_decide_eq_true _ _ h
  have hToDec : ∀ {P : Prop} {inst : Decidable P}, P → @decide P inst = true :=
    fun h => @decide_eq_true _ _ h
  have hR3Ext : ∀ {x y : R3}, (∀ k : Fin 3, x k = y k) → x = y := by
    intro x y h
    ext k
    exact h k
  have hInnerZ : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [eVertical, BraidClosure.mkR3]
  have hMemVertListIff : ∀ (t : R3 × R3 × R3) (v : R3),
      v ∈ surfTriVertList t ↔ v ∈ surfTriVerts t := by
    intro t v
    simp [surfTriVertList, surfTriVerts]
  have hMemVertFinset : ∀ v : R3,
      v ∈ surfVertFinset K ↔ v ∈ K.flatMap surfTriVertList := by
    intro v
    unfold surfVertFinset
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) v

  
  have hSegCollinear : ∀ u₁ u₂ : R3, Collinear ℝ (segment ℝ u₁ u₂) := by
    intro u₁ u₂
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨u₁, u₂ - u₁, ?_⟩
    intro z hz
    rw [segment_eq_image₂] at hz
    rcases hz with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, rfl⟩
    refine ⟨β, ?_⟩
    apply hR3Ext
    intro k
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hαβ ⊢
    have hα : α = 1 - β := by linarith
    rw [hα]
    ring

  have hTriVertsNe : ∀ {a b d : R3}, ¬ Collinear ℝ (surfTriVerts (a, b, d)) →
      a ≠ b ∧ b ≠ d ∧ d ≠ a := by
    intro a b d hNC
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      apply hNC
      refine (collinear_pair ℝ a d).subset ?_
      rintro z (rfl | rfl | rfl) <;> simp
    · rintro rfl
      apply hNC
      refine (collinear_pair ℝ a b).subset ?_
      rintro z (rfl | rfl | rfl) <;> simp
    · rintro rfl
      apply hNC
      refine (collinear_pair ℝ d b).subset ?_
      rintro z (rfl | rfl | rfl) <;> simp

  have hTriBary : ∀ (a b d y : R3),
      y ∈ surfTriHull (a, b, d) ↔
        ∃ w_a w_b w_d : ℝ,
          0 ≤ w_a ∧ 0 ≤ w_b ∧ 0 ≤ w_d ∧ w_a + w_b + w_d = 1 ∧
          y = w_a • a + w_b • b + w_d • d := by
    intro a b d y
    constructor
    · intro hy
      let S : Set R3 := {z : R3 | ∃ w_a w_b w_d : ℝ,
        0 ≤ w_a ∧ 0 ≤ w_b ∧ 0 ≤ w_d ∧ w_a + w_b + w_d = 1 ∧
        z = w_a • a + w_b • b + w_d • d}
      have hSub : surfTriVerts (a, b, d) ⊆ S := by
        rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S := by
        rintro z₁ ⟨a₁, b₁, d₁, ha₁, hb₁, hd₁, hsum₁, rfl⟩
               z₂ ⟨a₂, b₂, d₂, ha₂, hb₂, hd₂, hsum₂, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₁ + β * a₂, α * b₁ + β * b₂, α * d₁ + β * d₂,
          by positivity, by positivity, by positivity,
          by linear_combination α * hsum₁ + β * hsum₂ + hαβ, ?_⟩
        apply hR3Ext
        intro k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      exact convexHull_min hSub hConv hy
    · rintro ⟨w_a, w_b, w_d, hwa, hwb, hwd, hsum, rfl⟩
      have ha_mem : a ∈ surfTriHull (a, b, d) := subset_convexHull ℝ _ (Or.inl rfl)
      have hb_mem : b ∈ surfTriHull (a, b, d) := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hd_mem : d ∈ surfTriHull (a, b, d) := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      have hConvHull : Convex ℝ (surfTriHull (a, b, d)) := convex_convexHull ℝ _
      let s : ℝ := w_b + w_d
      by_cases hs0 : s = 0
      · have hwb0 : w_b = 0 := by linarith
        have hwd0 : w_d = 0 := by linarith
        have hwa1 : w_a = 1 := by linarith
        rw [hwa1, hwb0, hwd0]
        simpa using ha_mem
      · have hs_pos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
        let q : R3 := (w_b / s) • b + (w_d / s) • d
        have hq_mem : q ∈ surfTriHull (a, b, d) := by
          refine hConvHull.segment_subset hb_mem hd_mem ?_
          rw [segment_eq_image₂]
          refine ⟨(w_b / s, w_d / s), ⟨div_nonneg hwb (le_of_lt hs_pos),
            div_nonneg hwd (le_of_lt hs_pos), ?_⟩, rfl⟩
          dsimp only
          rw [← add_div]
          exact div_self hs0
        have hEqY : w_a • a + w_b • b + w_d • d = w_a • a + s • q := by
          apply hR3Ext
          intro k
          dsimp only [q]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp
          ring
        rw [hEqY]
        refine hConvHull.segment_subset ha_mem hq_mem ?_
        rw [segment_eq_image₂]
        exact ⟨(w_a, s), ⟨hwa, le_of_lt hs_pos, by dsimp [s]; linarith⟩, rfl⟩

  have hBaryUniq : ∀ {a b d : R3}, ¬ Collinear ℝ (surfTriVerts (a, b, d)) →
      ∀ {α_a α_b α_d β_a β_b β_d : ℝ},
        α_a + α_b + α_d = 1 →
        β_a + β_b + β_d = 1 →
        α_a • a + α_b • b + α_d • d = β_a • a + β_b • b + β_d • d →
        α_a = β_a ∧ α_b = β_b ∧ α_d = β_d := by
    intro a b d hNC α_a α_b α_d β_a β_b β_d hsumα hsumβ hEq
    have ⟨hab, _, _⟩ := hTriVertsNe hNC
    let δ_b : ℝ := α_b - β_b
    let δ_d : ℝ := α_d - β_d
    have hRel : ∀ k : Fin 3, δ_b * (b k - a k) + δ_d * (d k - a k) = 0 := by
      intro k
      have hk : (α_a • a + α_b • b + α_d • d) k = (β_a • a + β_b • b + β_d • d) k :=
        congrArg (fun v : R3 => v k) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk
      dsimp only [δ_b, δ_d]
      linear_combination hk - (a k) * (hsumα - hsumβ)
    have hδd : δ_d = 0 := by
      by_contra hne_d
      apply hNC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b - a, ?_⟩
      rintro z (rfl | rfl | rfl)
      · refine ⟨0, ?_⟩
        simp [vadd_eq_add]
      · refine ⟨1, ?_⟩
        simp [vadd_eq_add]
      · refine ⟨-δ_b / δ_d, ?_⟩
        apply hR3Ext
        intro k
        have hk := hRel k
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        linear_combination hk
    have hδb_smul : δ_b • (b - a) = 0 := by
      apply hR3Ext
      intro k
      have hk := hRel k
      rw [hδd, zero_mul, add_zero] at hk
      simpa [PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] using hk
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hδb : δ_b = 0 := (smul_eq_zero.mp hδb_smul).resolve_right hba_ne
    have h1 : α_b = β_b := by dsimp [δ_b] at hδb; linarith
    have h2 : α_d = β_d := by dsimp [δ_d] at hδd; linarith
    exact ⟨by linarith, h1, h2⟩

  have hOpenOfPos : ∀ {a b d : R3}, ¬ Collinear ℝ (surfTriVerts (a, b, d)) →
      ∀ {w_a w_b w_d : ℝ},
        0 < w_a → 0 < w_b → 0 < w_d → w_a + w_b + w_d = 1 →
        w_a • a + w_b • b + w_d • d ∈ surfTriOpen (a, b, d) := by
    intro a b d hNC w_a w_b w_d hwa hwb hwd hsum
    refine ⟨(hTriBary a b d _).mpr ⟨w_a, w_b, w_d, le_of_lt hwa, le_of_lt hwb, le_of_lt hwd,
      hsum, rfl⟩, ?_⟩
    simp only [surfTriEdges, Set.mem_union]
    rintro ((h_ab | h_bd) | h_da)
    · rw [segment_eq_image₂] at h_ab
      rcases h_ab with ⟨⟨u, v⟩, ⟨_, _, huv⟩, hEq⟩
      have hEq' : w_a • a + w_b • b + w_d • d = u • a + v • b + (0 : ℝ) • d := by
        simpa using hEq.symm
      have hU := hBaryUniq hNC hsum (by dsimp at huv; linarith : u + v + 0 = 1) hEq'
      linarith [hU.2.2]
    · rw [segment_eq_image₂] at h_bd
      rcases h_bd with ⟨⟨u, v⟩, ⟨_, _, huv⟩, hEq⟩
      have hEq' : w_a • a + w_b • b + w_d • d = (0 : ℝ) • a + u • b + v • d := by
        simpa using hEq.symm
      have hU := hBaryUniq hNC hsum (by dsimp at huv; linarith : 0 + u + v = 1) hEq'
      linarith [hU.1]
    · rw [segment_eq_image₂] at h_da
      rcases h_da with ⟨⟨u, v⟩, ⟨_, _, huv⟩, hEq⟩
      have hEq' : w_a • a + w_b • b + w_d • d = v • a + (0 : ℝ) • b + u • d := by
        apply hR3Ext
        intro k
        have hk := congrArg (fun z : R3 => z k) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      have hU := hBaryUniq hNC hsum (by dsimp at huv; linarith : v + 0 + u = 1) hEq'
      linarith [hU.2.1]

  
  have hNodupK : K.Nodup := hMan.2.1
  have hVertsUniq : ∀ t₁ ∈ K, ∀ t₂ ∈ K, surfTriVerts t₁ = surfTriVerts t₂ → t₁ = t₂ :=
    hMan.2.2.2.1
  have hEdgeTwo : ∀ t₀ ∈ K, ∀ a ∈ surfTriVerts t₀, ∀ b ∈ surfTriVerts t₀, a ≠ b →
      ∃! t' : R3 × R3 × R3,
        t' ∈ K ∧ t' ≠ t₀ ∧ a ∈ surfTriVerts t' ∧ b ∈ surfTriVerts t' :=
    hMan.2.2.2.2.1

  have hVertHull : ∀ v ∈ surfVertFinset K, ∀ t ∈ K, v ∈ surfTriHull t → v ∈ surfTriVerts t := by
    intro v hv t ht hv_hull
    have hv_flat : v ∈ K.flatMap surfTriVertList := (hMemVertFinset v).mp hv
    obtain ⟨t_v, htv_K, hv_list⟩ := List.mem_flatMap.mp hv_flat
    have hv_tv : v ∈ surfTriVerts t_v := (hMemVertListIff t_v v).mp hv_list
    have hv_hull_tv : v ∈ surfTriHull t_v := subset_convexHull ℝ _ hv_tv
    have hv_inter : v ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts t_v) := by
      rw [← hConf.2.2.2 t ht t_v htv_K]
      exact ⟨hv_hull, hv_hull_tv⟩
    by_contra hv_not
    have hCol_tv : Collinear ℝ (surfTriVerts t_v) := by
      rcases hv_tv with rfl | rfl | rfl
      · have hSub : surfTriVerts t ∩ surfTriVerts t_v ⊆ {t_v.2.1, t_v.2.2} := by
          rintro x ⟨hxt, rfl | rfl | rfl⟩
          · exact absurd hxt hv_not
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hv_seg : t_v.1 ∈ segment ℝ t_v.2.1 t_v.2.2 := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub hv_inter
        refine (hSegCollinear t_v.2.1 t_v.2.2).subset ?_
        rintro x (rfl | rfl | rfl)
        · exact hv_seg
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      · have hSub : surfTriVerts t ∩ surfTriVerts t_v ⊆ {t_v.1, t_v.2.2} := by
          rintro x ⟨hxt, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd hxt hv_not
          · exact Or.inr rfl
        have hv_seg : t_v.2.1 ∈ segment ℝ t_v.1 t_v.2.2 := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub hv_inter
        refine (hSegCollinear t_v.1 t_v.2.2).subset ?_
        rintro x (rfl | rfl | rfl)
        · exact left_mem_segment ℝ _ _
        · exact hv_seg
        · exact right_mem_segment ℝ _ _
      · have hSub : surfTriVerts t ∩ surfTriVerts t_v ⊆ {t_v.1, t_v.2.1} := by
          rintro x ⟨hxt, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxt hv_not
        have hv_seg : t_v.2.2 ∈ segment ℝ t_v.1 t_v.2.1 := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub hv_inter
        refine (hSegCollinear t_v.1 t_v.2.1).subset ?_
        rintro x (rfl | rfl | rfl)
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
        · exact hv_seg
    exact hConf.2.1 t_v htv_K hCol_tv

  have hEdgeHullHalf : ∀ {t₀ : R3 × R3 × R3}, t₀ ∈ K →
      ∀ {x y : R3}, x ∈ surfTriVerts t₀ → y ∈ surfTriVerts t₀ → x ≠ y →
      ∀ {p : R3}, p ∈ openSegment ℝ x y →
      ∀ {t : R3 × R3 × R3}, t ∈ K → p ∈ surfTriHull t → x ∈ surfTriVerts t := by
    intro t₀ ht₀ x y hx hy hxy p hp_open t ht hp_hull
    have hp_hull₀ : p ∈ surfTriHull t₀ :=
      (convex_convexHull ℝ _).openSegment_subset (subset_convexHull ℝ _ hx)
        (subset_convexHull ℝ _ hy) hp_open
    have hp_inter : p ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts t₀) := by
      rw [← hConf.2.2.2 t ht t₀ ht₀]
      exact ⟨hp_hull, hp_hull₀⟩
    have hex_d : ∃ d : R3, surfTriVerts t₀ ⊆ {x, y, d} := by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · refine ⟨t₀.2.2, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp
      · refine ⟨t₀.2.1, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp
      · refine ⟨t₀.2.2, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp
      · exact absurd rfl hxy
      · refine ⟨t₀.1, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp
      · refine ⟨t₀.2.1, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp
      · refine ⟨t₀.1, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp
      · exact absurd rfl hxy
    obtain ⟨d, hd_sub⟩ := hex_d
    by_contra hx_not
    have hSub_yd : surfTriVerts t ∩ surfTriVerts t₀ ⊆ {y, d} := by
      intro z ⟨hzt, hzt₀⟩
      rcases hd_sub hzt₀ with rfl | rfl | rfl
      · exact absurd hzt hx_not
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hp_seg_yd : p ∈ segment ℝ y d := by
      rw [← convexHull_pair]
      exact convexHull_mono hSub_yd hp_inter
    rw [openSegment_eq_image₂] at hp_open
    rcases hp_open with ⟨⟨u, w⟩, ⟨hu_pos, _, huw⟩, hp_eq1⟩
    rw [segment_eq_image₂] at hp_seg_yd
    rcases hp_seg_yd with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hp_eq2⟩
    have hVec : ∀ k : Fin 3, β * (d k - y k) = u * (x k - y k) := by
      intro k
      have hk1 := congrArg (fun z : R3 => z k) hp_eq1
      have hk2 := congrArg (fun z : R3 => z k) hp_eq2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk1 hk2 huw hαβ
      have hw_eq : w = 1 - u := by linarith
      have hα_eq : α = 1 - β := by linarith
      rw [hw_eq] at hk1
      rw [hα_eq] at hk2
      linarith
    by_cases hβ0 : β = 0
    · have hu_smul : u • (x - y) = 0 := by
        apply hR3Ext
        intro k
        have hk := hVec k
        rw [hβ0, zero_mul] at hk
        simpa [PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] using hk.symm
      have hxy_zero : x - y = 0 := (smul_eq_zero.mp hu_smul).resolve_left (ne_of_gt hu_pos)
      exact hxy (sub_eq_zero.mp hxy_zero)
    · apply hConf.2.1 t₀ ht₀
      refine Collinear.subset hd_sub ?_
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨y, x - y, ?_⟩
      rintro z (rfl | rfl | rfl)
      · refine ⟨1, ?_⟩; simp [vadd_eq_add]
      · refine ⟨0, ?_⟩; simp [vadd_eq_add]
      · refine ⟨u / β, ?_⟩
        apply hR3Ext
        intro k
        have hk := hVec k
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        linarith

  have hEdgeHull : ∀ t₀ ∈ K, ∀ a ∈ surfTriVerts t₀, ∀ b ∈ surfTriVerts t₀, a ≠ b →
      ∀ p ∈ openSegment ℝ a b, ∀ t ∈ K,
        p ∈ surfTriHull t ↔ a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t := by
    intro t₀ ht₀ a ha b hb hab p hp_open t ht
    constructor
    · intro hp_hull
      refine ⟨hEdgeHullHalf ht₀ ha hb hab hp_open ht hp_hull, ?_⟩
      have hp_open' : p ∈ openSegment ℝ b a := by rwa [openSegment_symm] at hp_open
      exact hEdgeHullHalf ht₀ hb ha hab.symm hp_open' ht hp_hull
    · rintro ⟨ha_t, hb_t⟩
      exact (convex_convexHull ℝ _).openSegment_subset (subset_convexHull ℝ _ ha_t)
        (subset_convexHull ℝ _ hb_t) hp_open

  have hOpenDisj : ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ →
      Disjoint (surfTriOpen t₁) (surfTriHull t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    have hNotSub : ¬ (surfTriVerts t₁ ⊆ surfTriVerts t₂) := by
      intro hSub12
      by_cases hSub21 : surfTriVerts t₂ ⊆ surfTriVerts t₁
      · exact hne (hVertsUniq t₁ ht₁ t₂ ht₂ (Set.Subset.antisymm hSub12 hSub21))
      · obtain ⟨w, hw2, hw1⟩ := Set.not_subset.mp hSub21
        apply hConf.2.1 t₁ ht₁
        rcases hw2 with rfl | rfl | rfl
        · refine (collinear_pair ℝ t₂.2.1 t₂.2.2).subset (fun x hx => ?_)
          rcases hSub12 hx with rfl | rfl | rfl
          · exact absurd hx hw1
          · exact Or.inl rfl
          · exact Or.inr rfl
        · refine (collinear_pair ℝ t₂.1 t₂.2.2).subset (fun x hx => ?_)
          rcases hSub12 hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx hw1
          · exact Or.inr rfl
        · refine (collinear_pair ℝ t₂.1 t₂.2.1).subset (fun x hx => ?_)
          rcases hSub12 hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx hw1
    obtain ⟨v_miss, hv1, hv2⟩ := Set.not_subset.mp hNotSub
    rw [Set.disjoint_left]
    intro y hy_open hy_hull2
    have hy_inter : y ∈ convexHull ℝ (surfTriVerts t₁ ∩ surfTriVerts t₂) := by
      rw [← hConf.2.2.2 t₁ ht₁ t₂ ht₂]
      exact ⟨hy_open.1, hy_hull2⟩
    apply hy_open.2
    simp only [surfTriEdges, Set.mem_union]
    rcases hv1 with rfl | rfl | rfl
    · left; right
      rw [← convexHull_pair]
      refine convexHull_mono ?_ hy_inter
      rintro x ⟨rfl | rfl | rfl, hx2⟩
      · exact absurd hx2 hv2
      · exact Or.inl rfl
      · exact Or.inr rfl
    · right
      rw [← convexHull_pair]
      refine convexHull_mono ?_ hy_inter
      rintro x ⟨rfl | rfl | rfl, hx2⟩
      · exact Or.inr rfl
      · exact absurd hx2 hv2
      · exact Or.inl rfl
    · left; left
      rw [← convexHull_pair]
      refine convexHull_mono ?_ hy_inter
      rintro x ⟨rfl | rfl | rfl, hx2⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx2 hv2

  
  let rotTri : R3 × R3 × R3 → R3 × R3 × R3 := fun t => (t.2.1, t.2.2, t.1)
  have hVerts_rot : ∀ t : R3 × R3 × R3, surfTriVerts (rotTri t) = surfTriVerts t := by
    intro t
    ext x
    simp only [surfTriVerts, rotTri, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hHull_rot : ∀ t : R3 × R3 × R3, surfTriHull (rotTri t) = surfTriHull t := by
    intro t
    unfold surfTriHull
    rw [hVerts_rot]
  have hEdges_rot : ∀ t : R3 × R3 × R3, surfTriEdges (rotTri t) = surfTriEdges t := by
    intro t
    ext x
    simp only [surfTriEdges, rotTri, Set.mem_union]
    tauto
  have hOpen_rot : ∀ t : R3 × R3 × R3, surfTriOpen (rotTri t) = surfTriOpen t := by
    intro t
    unfold surfTriOpen
    rw [hHull_rot, hEdges_rot]
  have hStrad_rot : ∀ (c : ℝ) (t : R3 × R3 × R3),
      isStradTri c (rotTri t) ↔ isStradTri c t := by
    intro c t
    simp only [isStradTri, surfTriVertList, rotTri, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> rintro ⟨⟨u, hu, hu2⟩, ⟨w, hw, hw2⟩⟩ <;>
      refine ⟨⟨u, by tauto, hu2⟩, ⟨w, by tauto, hw2⟩⟩

  let SliceSpec : ℝ → R3 × R3 × R3 → Prop := fun c t =>
    ∃ p₁ p₂ : R3,
      p₁ ≠ p₂ ∧
      p₁ 2 = c ∧
      p₂ 2 = c ∧
      surfTriHull t ∩ {y : R3 | y 2 = c} = segment ℝ p₁ p₂ ∧
      openSegment ℝ p₁ p₂ ⊆ surfTriOpen t ∧
      (∀ v ∈ surfTriVerts t, v 2 = c ↔ (v = p₁ ∨ v = p₂)) ∧
      (∀ p : R3, (p = p₁ ∨ p = p₂) →
        (p ∈ surfTriVerts t ∧ p 2 = c) ∨
        (∃ u_lo ∈ surfTriVerts t, ∃ u_hi ∈ surfTriVerts t,
          u_lo 2 < c ∧ c < u_hi 2 ∧ p ∈ openSegment ℝ u_lo u_hi))

  have hSlice_rot : ∀ (c : ℝ) (t : R3 × R3 × R3),
      SliceSpec c (rotTri t) → SliceSpec c t := by
    intro c t hS
    dsimp only [SliceSpec] at hS ⊢
    rwa [hHull_rot, hOpen_rot, hVerts_rot] at hS

  let ec : ℝ → R3 → R3 → R3 := fun c u w =>
    ((w 2 - c) / (w 2 - u 2)) • u + ((c - u 2) / (w 2 - u 2)) • w

  have hEcProps : ∀ (c : ℝ) (u w : R3),
      ((u 2 < c ∧ c < w 2) ∨ (w 2 < c ∧ c < u 2)) →
      0 < (w 2 - c) / (w 2 - u 2) ∧
      0 < (c - u 2) / (w 2 - u 2) ∧
      (w 2 - c) / (w 2 - u 2) + (c - u 2) / (w 2 - u 2) = 1 ∧
      (ec c u w) 2 = c ∧
      ec c u w ∈ openSegment ℝ u w ∧
      ∀ S : Set R3, u ∈ S → w ∈ S →
        ∃ u_lo ∈ S, ∃ u_hi ∈ S,
          u_lo 2 < c ∧ c < u_hi 2 ∧ ec c u w ∈ openSegment ℝ u_lo u_hi := by
    intro c u w hOpp
    have hPos : 0 < (w 2 - c) / (w 2 - u 2) ∧ 0 < (c - u 2) / (w 2 - u 2) ∧ w 2 - u 2 ≠ 0 := by
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith), by linarith⟩
      · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          div_pos_of_neg_of_neg (by linarith) (by linarith), by linarith⟩
    obtain ⟨hlam_pos, hmu_pos, hden_ne⟩ := hPos
    have hSum : (w 2 - c) / (w 2 - u 2) + (c - u 2) / (w 2 - u 2) = 1 := by
      field_simp
      ring
    have hZ : (ec c u w) 2 = c := by
      dsimp only [ec]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hOpen : ec c u w ∈ openSegment ℝ u w := by
      rw [openSegment_eq_image₂]
      exact ⟨((w 2 - c) / (w 2 - u 2), (c - u 2) / (w 2 - u 2)), ⟨hlam_pos, hmu_pos, hSum⟩, rfl⟩
    refine ⟨hlam_pos, hmu_pos, hSum, hZ, hOpen, ?_⟩
    intro S huS hwS
    rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u, huS, w, hwS, h1, h2, hOpen⟩
    · refine ⟨w, hwS, u, huS, h1, h2, ?_⟩
      rwa [openSegment_symm]

  have hModelM1 : ∀ (c : ℝ) (a b d : R3),
      ¬ Collinear ℝ (surfTriVerts (a, b, d)) →
      (∀ u ∈ surfTriVerts (a, b, d), ∀ w ∈ surfTriVerts (a, b, d), u 2 = c → w 2 = c → u = w) →
      a 2 = c →
      ((b 2 < c ∧ c < d 2) ∨ (d 2 < c ∧ c < b 2)) →
      SliceSpec c (a, b, d) := by
    intro c a b d hNC hAtMost ha hbd
    obtain ⟨hlam_pos, hmu_pos, hSum, hp₂_z, hp₂_open, hp₂_wit⟩ := hEcProps c b d hbd
    let lam : ℝ := (d 2 - c) / (d 2 - b 2)
    let mu : ℝ := (c - b 2) / (d 2 - b 2)
    let p₁ : R3 := a
    let p₂ : R3 := ec c b d
    have hden_ne : d 2 - b 2 ≠ 0 := by
      rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hp₂_eq : p₂ = (0 : ℝ) • a + lam • b + mu • d := by
      dsimp only [p₂, ec, lam, mu]
      simp
    have hp₂_not_verts : p₂ ∉ surfTriVerts (a, b, d) := by
      rintro (hEq | hEq | hEq)
      · have hEq' : (0 : ℝ) • a + lam • b + mu • d = (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • d := by
          rw [← hp₂_eq, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam, mu]; linarith : 0 + lam + mu = 1) (by norm_num) hEq'
        linarith [hU.1]
      · have hEq' : (0 : ℝ) • a + lam • b + mu • d = (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • d := by
          rw [← hp₂_eq, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam, mu]; linarith : 0 + lam + mu = 1) (by norm_num) hEq'
        linarith [hU.2.2]
      · have hEq' : (0 : ℝ) • a + lam • b + mu • d = (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • d := by
          rw [← hp₂_eq, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam, mu]; linarith : 0 + lam + mu = 1) (by norm_num) hEq'
        linarith [hU.2.1]
    have ha_verts : a ∈ surfTriVerts (a, b, d) := Or.inl rfl
    have hb_verts : b ∈ surfTriVerts (a, b, d) := Or.inr (Or.inl rfl)
    have hd_verts : d ∈ surfTriVerts (a, b, d) := Or.inr (Or.inr rfl)
    have hp₁_ne_p₂ : p₁ ≠ p₂ := fun h => hp₂_not_verts (h ▸ ha_verts)
    refine ⟨p₁, p₂, hp₁_ne_p₂, ha, hp₂_z, ?_, ?_, ?_, ?_⟩
    · refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨hy_hull, hy_z⟩
        obtain ⟨w_a, w_b, w_d, hwa, hwb, hwd, hsum_w, rfl⟩ := (hTriBary a b d y).mp hy_hull
        have hy_z' : w_a * a 2 + w_b * b 2 + w_d * d 2 = c := by
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hy_z
        have hRelZ : w_d * (d 2 - c) = -(w_b * (b 2 - c)) := by
          have hc_eq : c = (1 - w_b - w_d) * c + w_b * c + w_d * c := by ring
          have hwa_eq : w_a = 1 - w_b - w_d := by linarith
          rw [ha, hwa_eq] at hy_z'
          linarith
        have hwb_lam : (w_b + w_d) * lam = w_b := by
          dsimp only [lam]
          field_simp
          calc (w_b + w_d) * (d 2 - c) = w_b * (d 2 - c) + w_d * (d 2 - c) := by ring
            _ = w_b * (d 2 - c) + -(w_b * (b 2 - c)) := by rw [hRelZ]
            _ = w_b * (d 2 - b 2) := by ring
        have hwd_mu : (w_b + w_d) * mu = w_d := by
          have hmu_eq : mu = 1 - lam := by dsimp [lam, mu]; linarith [hSum]
          calc (w_b + w_d) * mu = (w_b + w_d) * (1 - lam) := by rw [hmu_eq]
            _ = (w_b + w_d) - (w_b + w_d) * lam := by ring
            _ = (w_b + w_d) - w_b := by rw [hwb_lam]
            _ = w_d := by ring
        rw [segment_eq_image₂]
        refine ⟨(w_a, w_b + w_d), ⟨hwa, by linarith, by linarith⟩, ?_⟩
        apply hR3Ext
        intro k
        dsimp only [p₁, p₂, ec]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc w_a * a k + (w_b + w_d) * (lam * b k + mu * d k)
            = w_a * a k + ((w_b + w_d) * lam) * b k + ((w_b + w_d) * mu) * d k := by ring
          _ = w_a * a k + w_b * b k + w_d * d k := by rw [hwb_lam, hwd_mu]
      · intro y hy_seg
        have hp₁_hull : p₁ ∈ surfTriHull (a, b, d) := subset_convexHull ℝ _ ha_verts
        have hp₂_hull : p₂ ∈ surfTriHull (a, b, d) :=
          (convex_convexHull ℝ _).openSegment_subset (subset_convexHull ℝ _ hb_verts)
            (subset_convexHull ℝ _ hd_verts) hp₂_open
        refine ⟨(convex_convexHull ℝ _).segment_subset hp₁_hull hp₂_hull hy_seg, ?_⟩
        rw [segment_eq_image₂] at hy_seg
        rcases hy_seg with ⟨⟨u, w⟩, ⟨_, _, huw⟩, rfl⟩
        dsimp only [p₁, p₂] at huw ⊢
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hp₂_z]
        calc u * c + w * c = (u + w) * c := by ring
          _ = c := by rw [huw, one_mul]
    · intro y hy_open
      rw [openSegment_eq_image₂] at hy_open
      rcases hy_open with ⟨⟨u, w⟩, ⟨hu_pos, hw_pos, huw⟩, rfl⟩
      dsimp only at hu_pos hw_pos huw ⊢
      have hEqY : u • p₁ + w • p₂ = u • a + (w * lam) • b + (w * mu) • d := by
        apply hR3Ext
        intro k
        dsimp only [p₁, p₂, ec, lam, mu]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hEqY]
      exact hOpenOfPos hNC hu_pos (mul_pos hw_pos hlam_pos) (mul_pos hw_pos hmu_pos)
        (by
          have hlm : lam + mu = 1 := hSum
          calc u + w * lam + w * mu = u + w * (lam + mu) := by ring
            _ = u + w * 1 := by rw [hlm]
            _ = 1 := by linarith)
    · intro v hv
      constructor
      · intro hv_z
        exact Or.inl (hAtMost v hv a ha_verts hv_z ha)
      · rintro (rfl | rfl)
        · exact ha
        · exact absurd hv hp₂_not_verts
    · intro p hp
      rcases hp with rfl | rfl
      · exact Or.inl ⟨ha_verts, ha⟩
      · exact Or.inr (hp₂_wit (surfTriVerts (a, b, d)) hb_verts hd_verts)

  have hModelM23 : ∀ (c : ℝ) (a b d : R3),
      ¬ Collinear ℝ (surfTriVerts (a, b, d)) →
      ((a 2 < c ∧ c < b 2 ∧ c < d 2) ∨ (c < a 2 ∧ b 2 < c ∧ d 2 < c)) →
      SliceSpec c (a, b, d) := by
    intro c a b d hNC hLone
    have hOpp_ab : (a 2 < c ∧ c < b 2) ∨ (b 2 < c ∧ c < a 2) := by
      rcases hLone with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
    have hOpp_ad : (a 2 < c ∧ c < d 2) ∨ (d 2 < c ∧ c < a 2) := by
      rcases hLone with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h3, h1⟩
    obtain ⟨hlamb_pos, hmub_pos, hSumb, hp₁_z, hp₁_open, hp₁_wit⟩ := hEcProps c a b hOpp_ab
    obtain ⟨hlamd_pos, hmud_pos, hSumd, hp₂_z, hp₂_open, hp₂_wit⟩ := hEcProps c a d hOpp_ad
    let lam_b : ℝ := (b 2 - c) / (b 2 - a 2)
    let mu_b : ℝ := (c - a 2) / (b 2 - a 2)
    let lam_d : ℝ := (d 2 - c) / (d 2 - a 2)
    let mu_d : ℝ := (c - a 2) / (d 2 - a 2)
    let p₁ : R3 := ec c a b
    let p₂ : R3 := ec c a d
    have hp₁_bary : p₁ = lam_b • a + mu_b • b + (0 : ℝ) • d := by
      dsimp only [p₁, ec, lam_b, mu_b]; simp
    have hp₂_bary : p₂ = lam_d • a + (0 : ℝ) • b + mu_d • d := by
      dsimp only [p₂, ec, lam_d, mu_d]; simp
    have hp₁_not_verts : p₁ ∉ surfTriVerts (a, b, d) := by
      rintro (hEq | hEq | hEq)
      · have hEq' : lam_b • a + mu_b • b + (0 : ℝ) • d = (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • d := by
          rw [← hp₁_bary, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam_b, mu_b]; linarith : lam_b + mu_b + 0 = 1) (by norm_num) hEq'
        linarith [hU.2.1]
      · have hEq' : lam_b • a + mu_b • b + (0 : ℝ) • d = (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • d := by
          rw [← hp₁_bary, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam_b, mu_b]; linarith : lam_b + mu_b + 0 = 1) (by norm_num) hEq'
        linarith [hU.1]
      · have hEq' : lam_b • a + mu_b • b + (0 : ℝ) • d = (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • d := by
          rw [← hp₁_bary, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam_b, mu_b]; linarith : lam_b + mu_b + 0 = 1) (by norm_num) hEq'
        linarith [hU.2.2]
    have hp₂_not_verts : p₂ ∉ surfTriVerts (a, b, d) := by
      rintro (hEq | hEq | hEq)
      · have hEq' : lam_d • a + (0 : ℝ) • b + mu_d • d = (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • d := by
          rw [← hp₂_bary, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam_d, mu_d]; linarith : lam_d + 0 + mu_d = 1) (by norm_num) hEq'
        linarith [hU.2.2]
      · have hEq' : lam_d • a + (0 : ℝ) • b + mu_d • d = (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • d := by
          rw [← hp₂_bary, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam_d, mu_d]; linarith : lam_d + 0 + mu_d = 1) (by norm_num) hEq'
        linarith [hU.2.1]
      · have hEq' : lam_d • a + (0 : ℝ) • b + mu_d • d = (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • d := by
          rw [← hp₂_bary, hEq]; simp
        have hU := hBaryUniq hNC (by dsimp [lam_d, mu_d]; linarith : lam_d + 0 + mu_d = 1) (by norm_num) hEq'
        linarith [hU.1]
    have hp₁_ne_p₂ : p₁ ≠ p₂ := by
      intro hEq
      have hEq' : lam_b • a + mu_b • b + (0 : ℝ) • d = lam_d • a + (0 : ℝ) • b + mu_d • d := by
        rw [← hp₁_bary, ← hp₂_bary, hEq]
      have hU := hBaryUniq hNC (by dsimp [lam_b, mu_b]; linarith : lam_b + mu_b + 0 = 1)
        (by dsimp [lam_d, mu_d]; linarith : lam_d + 0 + mu_d = 1) hEq'
      linarith [hU.2.1]
    have ha_verts : a ∈ surfTriVerts (a, b, d) := Or.inl rfl
    have hb_verts : b ∈ surfTriVerts (a, b, d) := Or.inr (Or.inl rfl)
    have hd_verts : d ∈ surfTriVerts (a, b, d) := Or.inr (Or.inr rfl)
    refine ⟨p₁, p₂, hp₁_ne_p₂, hp₁_z, hp₂_z, ?_, ?_, ?_, ?_⟩
    · refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨hy_hull, hy_z⟩
        obtain ⟨w_a, w_b, w_d, hwa, hwb, hwd, hsum_w, rfl⟩ := (hTriBary a b d y).mp hy_hull
        have hy_z' : w_a * a 2 + w_b * b 2 + w_d * d 2 = c := by
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hy_z
        have hRatPos : 0 < (b 2 - a 2) / (c - a 2) ∧ 0 < (d 2 - a 2) / (c - a 2) ∧
            c - a 2 ≠ 0 ∧ b 2 - a 2 ≠ 0 ∧ d 2 - a 2 ≠ 0 := by
          rcases hLone with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith),
              by linarith, by linarith, by linarith⟩
          · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
              div_pos_of_neg_of_neg (by linarith) (by linarith),
              by linarith, by linarith, by linarith⟩
        obtain ⟨hrb_pos, hrd_pos, hca_ne, hba_ne, hda_ne⟩ := hRatPos
        let η₁ : ℝ := w_b * ((b 2 - a 2) / (c - a 2))
        let η₂ : ℝ := w_d * ((d 2 - a 2) / (c - a 2))
        have hη_sum : η₁ + η₂ = 1 := by
          have hwa_eq : w_a = 1 - w_b - w_d := by linarith
          have hc_rel : w_b * (b 2 - a 2) + w_d * (d 2 - a 2) = c - a 2 := by
            rw [← hy_z', hwa_eq]; ring
          dsimp only [η₁, η₂]
          field_simp
          exact hc_rel
        have hη₁_mu : η₁ * mu_b = w_b := by
          dsimp only [η₁, mu_b]
          field_simp
        have hη₂_mu : η₂ * mu_d = w_d := by
          dsimp only [η₂, mu_d]
          field_simp
        have hη_lam : η₁ * lam_b + η₂ * lam_d = w_a := by
          have hlb : lam_b = 1 - mu_b := by dsimp [lam_b, mu_b]; linarith [hSumb]
          have hld : lam_d = 1 - mu_d := by dsimp [lam_d, mu_d]; linarith [hSumd]
          calc η₁ * lam_b + η₂ * lam_d
              = η₁ * (1 - mu_b) + η₂ * (1 - mu_d) := by rw [hlb, hld]
            _ = (η₁ + η₂) - η₁ * mu_b - η₂ * mu_d := by ring
            _ = 1 - w_b - w_d := by rw [hη_sum, hη₁_mu, hη₂_mu]
            _ = w_a := by linarith
        rw [segment_eq_image₂]
        refine ⟨(η₁, η₂), ⟨mul_nonneg hwb (le_of_lt hrb_pos),
          mul_nonneg hwd (le_of_lt hrd_pos), hη_sum⟩, ?_⟩
        apply hR3Ext
        intro k
        dsimp only [p₁, p₂, ec]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc η₁ * (lam_b * a k + mu_b * b k) + η₂ * (lam_d * a k + mu_d * d k)
            = (η₁ * lam_b + η₂ * lam_d) * a k + (η₁ * mu_b) * b k + (η₂ * mu_d) * d k := by ring
          _ = w_a * a k + w_b * b k + w_d * d k := by rw [hη_lam, hη₁_mu, hη₂_mu]
      · intro y hy_seg
        have hp₁_hull : p₁ ∈ surfTriHull (a, b, d) :=
          (convex_convexHull ℝ _).openSegment_subset (subset_convexHull ℝ _ ha_verts)
            (subset_convexHull ℝ _ hb_verts) hp₁_open
        have hp₂_hull : p₂ ∈ surfTriHull (a, b, d) :=
          (convex_convexHull ℝ _).openSegment_subset (subset_convexHull ℝ _ ha_verts)
            (subset_convexHull ℝ _ hd_verts) hp₂_open
        refine ⟨(convex_convexHull ℝ _).segment_subset hp₁_hull hp₂_hull hy_seg, ?_⟩
        rw [segment_eq_image₂] at hy_seg
        rcases hy_seg with ⟨⟨u, w⟩, ⟨_, _, huw⟩, rfl⟩
        dsimp only [p₁, p₂] at huw ⊢
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp₁_z, hp₂_z]
        calc u * c + w * c = (u + w) * c := by ring
          _ = c := by rw [huw, one_mul]
    · intro y hy_open
      rw [openSegment_eq_image₂] at hy_open
      rcases hy_open with ⟨⟨u, w⟩, ⟨hu_pos, hw_pos, huw⟩, rfl⟩
      dsimp only at hu_pos hw_pos huw ⊢
      have hEqY : u • p₁ + w • p₂ =
          (u * lam_b + w * lam_d) • a + (u * mu_b) • b + (w * mu_d) • d := by
        apply hR3Ext
        intro k
        dsimp only [p₁, p₂, ec, lam_b, mu_b, lam_d, mu_d]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hEqY]
      exact hOpenOfPos hNC
        (add_pos (mul_pos hu_pos hlamb_pos) (mul_pos hw_pos hlamd_pos))
        (mul_pos hu_pos hmub_pos)
        (mul_pos hw_pos hmud_pos)
        (by
          have hsb : lam_b + mu_b = 1 := hSumb
          have hsd : lam_d + mu_d = 1 := hSumd
          calc u * lam_b + w * lam_d + u * mu_b + w * mu_d
              = u * (lam_b + mu_b) + w * (lam_d + mu_d) := by ring
            _ = u * 1 + w * 1 := by rw [hsb, hsd]
            _ = 1 := by linarith)
    · intro v hv
      constructor
      · intro hv_z
        exfalso
        rcases hv with rfl | rfl | rfl <;> rcases hLone with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
      · rintro (rfl | rfl)
        · exact absurd hv hp₁_not_verts
        · exact absurd hv hp₂_not_verts
    · intro p hp
      rcases hp with rfl | rfl
      · exact Or.inr (hp₁_wit (surfTriVerts (a, b, d)) ha_verts hb_verts)
      · exact Or.inr (hp₂_wit (surfTriVerts (a, b, d)) ha_verts hd_verts)

  have hCaseHeadEq : ∀ (c : ℝ) (t : R3 × R3 × R3),
      ¬ Collinear ℝ (surfTriVerts t) →
      (∀ u ∈ surfTriVerts t, ∀ w ∈ surfTriVerts t, u 2 = c → w 2 = c → u = w) →
      isStradTri c t →
      t.1 2 = c →
      SliceSpec c t := by
    intro c t hNC hAtMost hStrad h1_eq
    have hbd : (t.2.1 2 < c ∧ c < t.2.2 2) ∨ (t.2.2 2 < c ∧ c < t.2.1 2) := by
      rcases hStrad with ⟨⟨u, hu, hu_lt⟩, ⟨w, hw, hw_gt⟩⟩
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first | linarith | exact Or.inl ⟨hu_lt, hw_gt⟩ | exact Or.inr ⟨hu_lt, hw_gt⟩
    exact hModelM1 c t.1 t.2.1 t.2.2 hNC hAtMost h1_eq hbd

  have hSingleSlice : ∀ (t : R3 × R3 × R3) (c : ℝ),
      ¬ Collinear ℝ (surfTriVerts t) →
      (∀ u ∈ surfTriVerts t, ∀ w ∈ surfTriVerts t, u 2 = c → w 2 = c → u = w) →
      isStradTri c t →
      SliceSpec c t := by
    intro t c hNC hAtMost hStrad
    have hNC1 : ¬ Collinear ℝ (surfTriVerts (rotTri t)) := by rwa [hVerts_rot]
    have hNC2 : ¬ Collinear ℝ (surfTriVerts (rotTri (rotTri t))) := by rwa [hVerts_rot, hVerts_rot]
    have hAt1 : ∀ u ∈ surfTriVerts (rotTri t), ∀ w ∈ surfTriVerts (rotTri t),
        u 2 = c → w 2 = c → u = w := by rwa [hVerts_rot]
    have hAt2 : ∀ u ∈ surfTriVerts (rotTri (rotTri t)), ∀ w ∈ surfTriVerts (rotTri (rotTri t)),
        u 2 = c → w 2 = c → u = w := by rwa [hVerts_rot, hVerts_rot]
    have hSt1 : isStradTri c (rotTri t) := (hStrad_rot c t).mpr hStrad
    have hSt2 : isStradTri c (rotTri (rotTri t)) := (hStrad_rot c (rotTri t)).mpr hSt1
    by_cases h1 : t.1 2 = c
    · exact hCaseHeadEq c t hNC hAtMost hStrad h1
    · by_cases h2 : t.2.1 2 = c
      · exact hSlice_rot c t (hCaseHeadEq c (rotTri t) hNC1 hAt1 hSt1 h2)
      · by_cases h3 : t.2.2 2 = c
        · exact hSlice_rot c t (hSlice_rot c (rotTri t)
            (hCaseHeadEq c (rotTri (rotTri t)) hNC2 hAt2 hSt2 h3))
        · rcases lt_or_gt_of_ne h1 with h1_lt | h1_gt <;>
            rcases lt_or_gt_of_ne h2 with h2_lt | h2_gt <;>
            rcases lt_or_gt_of_ne h3 with h3_lt | h3_gt
          · exfalso
            rcases hStrad.2 with ⟨w, hw, hw_gt⟩
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl <;> linarith
          · exact hSlice_rot c t (hSlice_rot c (rotTri t)
              (hModelM23 c t.2.2 t.1 t.2.1 hNC2 (Or.inr ⟨h3_gt, h1_lt, h2_lt⟩)))
          · exact hSlice_rot c t
              (hModelM23 c t.2.1 t.2.2 t.1 hNC1 (Or.inr ⟨h2_gt, h3_lt, h1_lt⟩))
          · exact hModelM23 c t.1 t.2.1 t.2.2 hNC (Or.inl ⟨h1_lt, h2_gt, h3_gt⟩)
          · exact hModelM23 c t.1 t.2.1 t.2.2 hNC (Or.inr ⟨h1_gt, h2_lt, h3_lt⟩)
          · exact hSlice_rot c t
              (hModelM23 c t.2.1 t.2.2 t.1 hNC1 (Or.inl ⟨h2_lt, h3_gt, h1_gt⟩))
          · exact hSlice_rot c t (hSlice_rot c (rotTri t)
              (hModelM23 c t.2.2 t.1 t.2.1 hNC2 (Or.inl ⟨h3_lt, h1_gt, h2_gt⟩)))
          · exfalso
            rcases hStrad.1 with ⟨u, hu, hu_lt⟩
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl <;> linarith

  
  have hQ_flat : Q ∈ K.flatMap surfTriVertList := (hMemVertFinset Q).mp hQ
  have hVertMemFinset : ∀ {t : R3 × R3 × R3}, t ∈ K → ∀ {v : R3}, v ∈ surfTriVerts t →
      v ∈ surfVertFinset K := by
    intro t ht v hv
    rw [hMemVertFinset]
    exact List.mem_flatMap.mpr ⟨t, ht, (hMemVertListIff t v).mpr hv⟩
  have hVertEqQOfZ : ∀ {t : R3 × R3 × R3}, t ∈ K → ∀ {v : R3}, v ∈ surfTriVerts t →
      v 2 = Q 2 → v = Q := by
    intro t ht v hv hv_z
    have hv_flat : v ∈ K.flatMap surfTriVertList :=
      List.mem_flatMap.mpr ⟨t, ht, (hMemVertListIff t v).mpr hv⟩
    exact hGen.2 v hv_flat Q hQ_flat (by rw [hInnerZ, hInnerZ, hv_z])
  have hAtMostOne_t : ∀ {t : R3 × R3 × R3}, t ∈ K →
      ∀ u ∈ surfTriVerts t, ∀ w ∈ surfTriVerts t, u 2 = Q 2 → w 2 = Q 2 → u = w := by
    intro t ht u hu w hw hu_z hw_z
    rw [hVertEqQOfZ ht hu hu_z, hVertEqQOfZ ht hw hw_z]

  
  have hConj1 : ∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t :=
    hVertHull Q hQ
  have hConj2 : ∀ t ∈ K, ¬ isStradTri (Q 2) t →
      surfTriHull t ∩ {y : R3 | y 2 = Q 2} ⊆ {Q} := by
    intro t ht hNotStrad y ⟨hy_hull, hy_z⟩
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum_α, rfl⟩ :=
      (hTriBary t.1 t.2.1 t.2.2 y).mp hy_hull
    have hy_z' : α₀ * t.1 2 + α₁ * t.2.1 2 + α₂ * t.2.2 2 = Q 2 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hy_z
    have hDiffSum : α₀ * (t.1 2 - Q 2) + α₁ * (t.2.1 2 - Q 2) + α₂ * (t.2.2 2 - Q 2) = 0 := by
      linear_combination hy_z' - (Q 2) * hsum_α
    have hProdZero : α₀ * (t.1 2 - Q 2) = 0 ∧ α₁ * (t.2.1 2 - Q 2) = 0 ∧
        α₂ * (t.2.2 2 - Q 2) = 0 := by
      unfold isStradTri at hNotStrad
      rcases not_and_or.mp hNotStrad with hNoLo | hNoHi
      · have h0_ge : Q 2 ≤ t.1 2 := not_lt.mp (fun hlt => hNoLo ⟨t.1, by simp [surfTriVertList], hlt⟩)
        have h1_ge : Q 2 ≤ t.2.1 2 := not_lt.mp (fun hlt => hNoLo ⟨t.2.1, by simp [surfTriVertList], hlt⟩)
        have h2_ge : Q 2 ≤ t.2.2 2 := not_lt.mp (fun hlt => hNoLo ⟨t.2.2, by simp [surfTriVertList], hlt⟩)
        have hp0 : 0 ≤ α₀ * (t.1 2 - Q 2) := mul_nonneg hα₀ (by linarith)
        have hp1 : 0 ≤ α₁ * (t.2.1 2 - Q 2) := mul_nonneg hα₁ (by linarith)
        have hp2 : 0 ≤ α₂ * (t.2.2 2 - Q 2) := mul_nonneg hα₂ (by linarith)
        exact ⟨by linarith, by linarith, by linarith⟩
      · have h0_le : t.1 2 ≤ Q 2 := not_lt.mp (fun hlt => hNoHi ⟨t.1, by simp [surfTriVertList], hlt⟩)
        have h1_le : t.2.1 2 ≤ Q 2 := not_lt.mp (fun hlt => hNoHi ⟨t.2.1, by simp [surfTriVertList], hlt⟩)
        have h2_le : t.2.2 2 ≤ Q 2 := not_lt.mp (fun hlt => hNoHi ⟨t.2.2, by simp [surfTriVertList], hlt⟩)
        have hp0 : 0 ≤ α₀ * (Q 2 - t.1 2) := mul_nonneg hα₀ (by linarith)
        have hp1 : 0 ≤ α₁ * (Q 2 - t.2.1 2) := mul_nonneg hα₁ (by linarith)
        have hp2 : 0 ≤ α₂ * (Q 2 - t.2.2 2) := mul_nonneg hα₂ (by linarith)
        exact ⟨by linarith, by linarith, by linarith⟩
    have hTermEq : ∀ {v : R3} {α : ℝ}, v ∈ surfTriVerts t → α * (v 2 - Q 2) = 0 →
        α • v = α • Q := by
      intro v α hv hmul
      rcases mul_eq_zero.mp hmul with rfl | hsub
      · simp
      · rw [hVertEqQOfZ ht hv (sub_eq_zero.mp hsub)]
    rw [Set.mem_singleton_iff,
        hTermEq (Or.inl rfl) hProdZero.1,
        hTermEq (Or.inr (Or.inl rfl)) hProdZero.2.1,
        hTermEq (Or.inr (Or.inr rfl)) hProdZero.2.2]
    apply hR3Ext
    intro k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (Q k) * hsum_α

  
  let K_s : List (R3 × R3 × R3) := stradTris K (Q 2)
  have hNodupKs : K_s.Nodup := hNodupK.filter _
  have hKsMem : ∀ i : Fin K_s.length,
      (K_s[i.val]'i.isLt) ∈ K ∧ isStradTri (Q 2) (K_s[i.val]'i.isLt) := by
    intro i
    obtain ⟨ht_K, ht_dec⟩ := List.mem_filter.mp (List.getElem_mem i.isLt)
    exact ⟨ht_K, hOfDec ht_dec⟩
  have hKsEx : ∀ i : Fin K_s.length, SliceSpec (Q 2) (K_s[i.val]'i.isLt) := by
    intro i
    obtain ⟨ht_K, ht_strad⟩ := hKsMem i
    exact hSingleSlice (K_s[i.val]'i.isLt) (Q 2) (hConf.2.1 _ ht_K) (hAtMostOne_t ht_K) ht_strad

  let ends : Fin K_s.length → R3 × R3 := fun i =>
    (Classical.choose (hKsEx i), Classical.choose (Classical.choose_spec (hKsEx i)))
  have hEndsRaw : ∀ i : Fin K_s.length,
      let t := K_s[i.val]'i.isLt
      let p₁ := (ends i).1
      let p₂ := (ends i).2
      p₁ ≠ p₂ ∧
      p₁ 2 = Q 2 ∧
      p₂ 2 = Q 2 ∧
      surfTriHull t ∩ {y : R3 | y 2 = Q 2} = segment ℝ p₁ p₂ ∧
      openSegment ℝ p₁ p₂ ⊆ surfTriOpen t ∧
      (∀ v ∈ surfTriVerts t, v 2 = Q 2 ↔ (v = p₁ ∨ v = p₂)) ∧
      (∀ p : R3, (p = p₁ ∨ p = p₂) →
        (p ∈ surfTriVerts t ∧ p 2 = Q 2) ∨
        (∃ u_lo ∈ surfTriVerts t, ∃ u_hi ∈ surfTriVerts t,
          u_lo 2 < Q 2 ∧ Q 2 < u_hi 2 ∧ p ∈ openSegment ℝ u_lo u_hi)) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hKsEx i))

  have hUniqueOwner : ∀ i : Fin K_s.length, ∀ t' ∈ K,
      segment ℝ (ends i).1 (ends i).2 ⊆ surfTriHull t' → t' = K_s[i.val]'i.isLt := by
    intro i t' ht' hSub
    obtain ⟨ht_K, _⟩ := hKsMem i
    obtain ⟨_, _, _, _, hOpenSub, _, _⟩ := hEndsRaw i
    let m : R3 := (1 / 2 : ℝ) • (ends i).1 + (1 / 2 : ℝ) • (ends i).2
    have hm_open_seg : m ∈ openSegment ℝ (ends i).1 (ends i).2 := by
      rw [openSegment_eq_image₂]
      exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    have hm_open_tri : m ∈ surfTriOpen (K_s[i.val]'i.isLt) := hOpenSub hm_open_seg
    have hm_hull' : m ∈ surfTriHull t' := hSub (openSegment_subset_segment ℝ _ _ hm_open_seg)
    by_contra hne
    exact Set.disjoint_left.mp (hOpenDisj _ ht_K t' ht' (Ne.symm hne)) hm_open_tri hm_hull'

  refine ⟨hConj1, hConj2, ends, ?_, ?_, ?_⟩
  
  · intro i
    obtain ⟨ht_K, _⟩ := hKsMem i
    obtain ⟨hne, hz1, hz2, hSlice, _, hVertIff, _⟩ := hEndsRaw i
    refine ⟨hne, hz1, hz2, hSlice, hUniqueOwner i, ?_⟩
    constructor
    · intro hQt
      rcases (hVertIff Q hQt).mp rfl with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    · intro hpQ
      have hQ_seg : Q ∈ segment ℝ (ends i).1 (ends i).2 := by
        rcases hpQ with h1 | h2
        · rw [← h1]; exact left_mem_segment ℝ _ _
        · rw [← h2]; exact right_mem_segment ℝ _ _
      rw [← hSlice] at hQ_seg
      exact hConj1 _ ht_K hQ_seg.1
  
  · intro i j hij
    have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hNeTri : K_s[i.val]'i.isLt ≠ K_s[j.val]'j.isLt :=
      (hNodupKs.getElem_inj_iff).not.mpr hij_val
    obtain ⟨hti_K, _⟩ := hKsMem i
    obtain ⟨htj_K, _⟩ := hKsMem j
    obtain ⟨_, _, _, hSlice_i, hOpen_i, _, _⟩ := hEndsRaw i
    obtain ⟨_, _, _, hSlice_j, hOpen_j, _, _⟩ := hEndsRaw j
    refine ⟨?_, ?_⟩
    · refine Set.Subset.antisymm ?_ ?_
      · rintro x ⟨hxi, hxj⟩
        have hxi_end : x ∈ ({(ends i).1, (ends i).2} : Set R3) := by
          rw [← insert_endpoints_openSegment ℝ (ends i).1 (ends i).2] at hxi
          rcases hxi with rfl | rfl | hxi_open
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            have hxj_hull : x ∈ surfTriHull (K_s[j.val]'j.isLt) := by
              rw [← hSlice_j] at hxj; exact hxj.1
            exact Set.disjoint_left.mp (hOpenDisj _ hti_K _ htj_K hNeTri)
              (hOpen_i hxi_open) hxj_hull
        have hxj_end : x ∈ ({(ends j).1, (ends j).2} : Set R3) := by
          rw [← insert_endpoints_openSegment ℝ (ends j).1 (ends j).2] at hxj
          rcases hxj with rfl | rfl | hxj_open
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            have hxi_hull : x ∈ surfTriHull (K_s[i.val]'i.isLt) := by
              rw [← hSlice_i] at hxi; exact hxi.1
            exact Set.disjoint_left.mp (hOpenDisj _ htj_K _ hti_K hNeTri.symm)
              (hOpen_j hxj_open) hxi_hull
        exact ⟨hxi_end, hxj_end⟩
      · rintro x ⟨rfl | rfl, hxj1 | hxj2⟩
        · exact ⟨left_mem_segment ℝ _ _, hxj1 ▸ left_mem_segment ℝ _ _⟩
        · exact ⟨left_mem_segment ℝ _ _, hxj2 ▸ right_mem_segment ℝ _ _⟩
        · exact ⟨right_mem_segment ℝ _ _, hxj1 ▸ left_mem_segment ℝ _ _⟩
        · exact ⟨right_mem_segment ℝ _ _, hxj2 ▸ right_mem_segment ℝ _ _⟩
    · intro hPairEq
      have hSegEq : segment ℝ (ends i).1 (ends i).2 = segment ℝ (ends j).1 (ends j).2 := by
        rw [← convexHull_pair, ← convexHull_pair, hPairEq]
      have hSub_j : segment ℝ (ends i).1 (ends i).2 ⊆ surfTriHull (K_s[j.val]'j.isLt) := by
        rw [hSegEq, ← hSlice_j]
        exact Set.inter_subset_left
      exact hNeTri (hUniqueOwner i _ htj_K hSub_j).symm
  
  · intro i p hp_end hp_ne_Q
    obtain ⟨hti_K, _⟩ := hKsMem i
    obtain ⟨_, hz1_i, hz2_i, _, _, _, hEndCases_i⟩ := hEndsRaw i
    have hp_z : p 2 = Q 2 := by
      rcases hp_end with rfl | rfl
      · exact hz1_i
      · exact hz2_i
    have hBranch2 : ∃ u_lo ∈ surfTriVerts (K_s[i.val]'i.isLt),
        ∃ u_hi ∈ surfTriVerts (K_s[i.val]'i.isLt),
          u_lo 2 < Q 2 ∧ Q 2 < u_hi 2 ∧ p ∈ openSegment ℝ u_lo u_hi := by
      rcases hEndCases_i p hp_end with ⟨hp_v, hp_vz⟩ | hB2
      · exact absurd (hVertEqQOfZ hti_K hp_v hp_vz) hp_ne_Q
      · exact hB2
    obtain ⟨u_lo, hu_lo_i, u_hi, hu_hi_i, hu_lo_lt, hu_hi_gt, hp_open⟩ := hBranch2
    have hu_ne : u_lo ≠ u_hi := fun h => by rw [h] at hu_lo_lt; linarith
    have hCarrierIff : ∀ t ∈ K,
        p ∈ surfTriHull t ↔ u_lo ∈ surfTriVerts t ∧ u_hi ∈ surfTriVerts t :=
      hEdgeHull _ hti_K u_lo hu_lo_i u_hi hu_hi_i hu_ne p hp_open
    refine ⟨⟨u_lo, hVertMemFinset hti_K hu_lo_i, u_hi, hVertMemFinset hti_K hu_hi_i,
      hu_lo_lt, hu_hi_gt, hp_open, hCarrierIff⟩, ?_⟩
    obtain ⟨t', ⟨ht'_K, ht'_ne, hu_lo', hu_hi'⟩, ht'_uniq⟩ :=
      hEdgeTwo _ hti_K u_lo hu_lo_i u_hi hu_hi_i hu_ne
    have ht'_strad : isStradTri (Q 2) t' :=
      ⟨⟨u_lo, (hMemVertListIff t' u_lo).mpr hu_lo', hu_lo_lt⟩,
       ⟨u_hi, (hMemVertListIff t' u_hi).mpr hu_hi', hu_hi_gt⟩⟩
    have ht'_Ks : t' ∈ K_s := List.mem_filter.mpr ⟨ht'_K, hToDec ht'_strad⟩
    obtain ⟨j_val, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp ht'_Ks
    let j : Fin K_s.length := ⟨j_val, hj_lt⟩
    have hj_ne_i : j ≠ i := by
      intro hEq
      have hj_val_eq : j_val = i.val := congrArg Fin.val hEq
      apply ht'_ne
      rw [← hj_eq]
      simp only [hj_val_eq]
    have hp_ends_j : p = (ends j).1 ∨ p = (ends j).2 := by
      obtain ⟨_, _, _, hSlice_j, hOpen_j, _, _⟩ := hEndsRaw j
      have hp_hull' : p ∈ surfTriHull t' := (hCarrierIff t' ht'_K).mpr ⟨hu_lo', hu_hi'⟩
      have hp_seg_j : p ∈ segment ℝ (ends j).1 (ends j).2 := by
        rw [← hSlice_j]
        exact ⟨hj_eq ▸ hp_hull', hp_z⟩
      have hp_edges' : p ∈ surfTriEdges t' := by
        have hp_seg_u : p ∈ segment ℝ u_lo u_hi := openSegment_subset_segment ℝ _ _ hp_open
        simp only [surfTriEdges, Set.mem_union]
        rcases hu_lo' with rfl | rfl | rfl <;> rcases hu_hi' with rfl | rfl | rfl
        · exact absurd rfl hu_ne
        · exact Or.inl (Or.inl hp_seg_u)
        · rw [segment_symm] at hp_seg_u; exact Or.inr hp_seg_u
        · rw [segment_symm] at hp_seg_u; exact Or.inl (Or.inl hp_seg_u)
        · exact absurd rfl hu_ne
        · exact Or.inl (Or.inr hp_seg_u)
        · exact Or.inr hp_seg_u
        · rw [segment_symm] at hp_seg_u; exact Or.inl (Or.inr hp_seg_u)
        · exact absurd rfl hu_ne
      rw [← insert_endpoints_openSegment ℝ (ends j).1 (ends j).2] at hp_seg_j
      rcases hp_seg_j with rfl | rfl | hp_open_j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have hp_open_tri : p ∈ surfTriOpen t' := hj_eq ▸ hOpen_j hp_open_j
        exact hp_open_tri.2 hp_edges'
    refine ⟨j, ⟨hj_ne_i, hp_ends_j⟩, ?_⟩
    rintro j' ⟨hj'_ne_i, hp_ends_j'⟩
    obtain ⟨htj'_K, _⟩ := hKsMem j'
    obtain ⟨_, _, _, hSlice_j', _, _, _⟩ := hEndsRaw j'
    have hNeTri_j' : K_s[j'.val]'j'.isLt ≠ K_s[i.val]'i.isLt :=
      (hNodupKs.getElem_inj_iff).not.mpr (fun h => hj'_ne_i (Fin.ext h))
    have hp_seg_j' : p ∈ segment ℝ (ends j').1 (ends j').2 := by
      rcases hp_ends_j' with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    have hp_hull_j' : p ∈ surfTriHull (K_s[j'.val]'j'.isLt) := by
      rw [← hSlice_j'] at hp_seg_j'
      exact hp_seg_j'.1
    obtain ⟨hu_lo_j', hu_hi_j'⟩ := (hCarrierIff _ htj'_K).mp hp_hull_j'
    have ht''_eq : K_s[j'.val]'j'.isLt = t' :=
      ht'_uniq _ ⟨htj'_K, hNeTri_j', hu_lo_j', hu_hi_j'⟩
    have hj'_val_eq : j'.val = j.val :=
      (hNodupKs.getElem_inj_iff).mp (ht''_eq.trans hj_eq.symm)
    exact Fin.ext hj'_val_eq


theorem twin_flag_lobe_and_cycle_partition (α : Type) (q₀ : α) (N : ℕ)
    (ends : Fin N → α × α)
    (hNoLoop : ∀ i : Fin N, (ends i).1 ≠ (ends i).2)
    (hNoTwo : ∀ i j : Fin N, ({(ends i).1, (ends i).2} : Set α) = {(ends j).1, (ends j).2} → i = j)
    (hDegTwo : ∀ (i : Fin N) (v : α), (v = (ends i).1 ∨ v = (ends i).2) → v ≠ q₀ →
      ∃! j : Fin N, j ≠ i ∧ (v = (ends j).1 ∨ v = (ends j).2))
    (hHasRoot : ∃ i₀ : Fin N, q₀ = (ends i₀).1 ∨ q₀ = (ends i₀).2) :
    ∃ (M : ℕ) (W_fam : Fin M → List α) (T_fam : ∀ c : Fin M, Fin (W_fam c).length → Fin N),
      0 < M ∧
      (∃ c₀ : Fin M, (W_fam c₀)[0]? = some q₀) ∧
      (∀ c : Fin M,
        3 ≤ (W_fam c).length ∧
        (W_fam c).Nodup ∧
        Function.Injective (T_fam c) ∧
        (((W_fam c)[0]? = some q₀ ∧ ∀ k : Fin (W_fam c).length, 0 < k.val → (W_fam c)[k.val]'k.isLt ≠ q₀) ∨
         (∀ k : Fin (W_fam c).length, (W_fam c)[k.val]'k.isLt ≠ q₀)) ∧
        ∀ k : Fin (W_fam c).length,
          let next := (k.val + 1) % (W_fam c).length
          have hn : next < (W_fam c).length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
          let idx := T_fam c k
          ({(ends idx).1, (ends idx).2} : Set α) = {(W_fam c)[k.val]'k.isLt, (W_fam c)[next]'hn}) ∧
      (∀ idx : Fin N, ∃ (c : Fin M) (k : Fin (W_fam c).length), T_fam c k = idx) ∧
      (∀ (c₁ c₂ : Fin M) (k₁ : Fin (W_fam c₁).length) (k₂ : Fin (W_fam c₂).length),
        c₁ ≠ c₂ → T_fam c₁ k₁ ≠ T_fam c₂ k₂) ∧
      (∀ c₁ c₂ : Fin M, c₁ ≠ c₂ → ∀ v : α, v ≠ q₀ → v ∈ W_fam c₁ → v ∉ W_fam c₂) :=
by
  classical
  let src : Fin N × Bool → α := fun f => if f.2 then (ends f.1).2 else (ends f.1).1
  let dst : Fin N × Bool → α := fun f => if f.2 then (ends f.1).1 else (ends f.1).2
  let rev : Fin N × Bool → Fin N × Bool := fun f => (f.1, !f.2)
  have hSrcDstNe : ∀ f : Fin N × Bool, src f ≠ dst f := by
    intro ⟨i, b⟩
    cases b
    · exact hNoLoop i
    · exact (hNoLoop i).symm
  have hPairEq : ∀ f : Fin N × Bool, ({(ends f.1).1, (ends f.1).2} : Set α) = {src f, dst f} := by
    intro ⟨i, b⟩
    cases b
    · rfl
    · exact Set.pair_comm _ _
  have hSrcEnds : ∀ f : Fin N × Bool, src f = (ends f.1).1 ∨ src f = (ends f.1).2 := by
    intro ⟨i, b⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hDstEnds : ∀ f : Fin N × Bool, dst f = (ends f.1).1 ∨ dst f = (ends f.1).2 := by
    intro ⟨i, b⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hRevInvol : ∀ f : Fin N × Bool, rev (rev f) = f := by
    intro ⟨i, b⟩
    cases b <;> rfl
  have hRevNe : ∀ f : Fin N × Bool, f ≠ rev f := by
    intro ⟨i, b⟩ h
    have h2 := congrArg Prod.snd h
    cases b <;> simp [rev] at h2
  have hSrcRev : ∀ f : Fin N × Bool, src (rev f) = dst f := by
    intro ⟨i, b⟩
    cases b <;> rfl
  have hSameEdge : ∀ f₁ f₂ : Fin N × Bool, f₁.1 = f₂.1 → f₁ = f₂ ∨ f₂ = rev f₁ := by
    intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    dsimp at h
    subst h
    cases b₁ <;> cases b₂ <;> simp [rev]
  have hFlagEqOfSrc : ∀ f₁ f₂ : Fin N × Bool, f₁.1 = f₂.1 → src f₁ = src f₂ → f₁ = f₂ := by
    intro f₁ f₂ h1 hs
    rcases hSameEdge f₁ f₂ h1 with hEq | hRev
    · exact hEq
    · exfalso
      rw [hRev, hSrcRev] at hs
      exact hSrcDstNe f₁ hs

  have hExFlip : ∃ flipEdge : Fin N × Bool → Fin N × Bool,
      (∀ g, src (flipEdge g) = src g) ∧
      (∀ g, flipEdge (flipEdge g) = g) ∧
      (∀ g, src g ≠ q₀ → (flipEdge g).1 ≠ g.1) ∧
      (∀ g, src g = q₀ → flipEdge g = g) := by
    let rawFlip : Fin N × Bool → Fin N × Bool := fun g =>
      if h : src g = q₀ then g
      else
        let j := Classical.choose (hDegTwo g.1 (src g) (hSrcEnds g) h)
        (j, decide ((ends j).2 = src g))
    have hSrcRaw : ∀ g, src (rawFlip g) = src g := by
      intro g
      by_cases h : src g = q₀
      · simp only [rawFlip, h, ↓reduceDIte]
      · simp only [rawFlip, h, ↓reduceDIte]
        set j := Classical.choose (hDegTwo g.1 (src g) (hSrcEnds g) h)
        have hj := (Classical.choose_spec (hDegTwo g.1 (src g) (hSrcEnds g) h)).1.2
        by_cases h2 : (ends j).2 = src g
        · simp [src, h2]
        · simp only [src, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
          rcases hj with h1 | h2'
          · exact h1.symm
          · exact absurd h2'.symm h2
    have hNeRaw : ∀ g, src g ≠ q₀ → (rawFlip g).1 ≠ g.1 := by
      intro g h
      simp only [rawFlip, h, ↓reduceDIte]
      exact (Classical.choose_spec (hDegTwo g.1 (src g) (hSrcEnds g) h)).1.1
    have hFixRaw : ∀ g, src g = q₀ → rawFlip g = g := by
      intro g h
      simp only [rawFlip, h, ↓reduceDIte]
    have hInvolRaw : ∀ g, rawFlip (rawFlip g) = g := by
      intro g
      by_cases h : src g = q₀
      · rw [hFixRaw g h, hFixRaw g h]
      · set g' := rawFlip g
        have hs' : src g' = src g := hSrcRaw g
        have h' : src g' ≠ q₀ := by rwa [hs']
        have hne' : g'.1 ≠ g.1 := hNeRaw g h
        have h1 : (rawFlip g').1 = g.1 := by
          simp only [rawFlip, h', ↓reduceDIte]
          have hUniq := (Classical.choose_spec (hDegTwo g'.1 (src g') (hSrcEnds g') h')).2
          exact (hUniq g.1 ⟨hne'.symm, hs' ▸ hSrcEnds g⟩).symm
        exact hFlagEqOfSrc (rawFlip g') g h1 ((hSrcRaw g').trans hs')
    exact ⟨rawFlip, hSrcRaw, hInvolRaw, hNeRaw, hFixRaw⟩

  obtain ⟨flipEdge, hSrcFlip, hFlipInvol, hFlipNe, _hFlipFix⟩ := hExFlip
  let stepFlag : Fin N × Bool → Fin N × Bool := fun f => flipEdge (rev f)
  let prevFlag : Fin N × Bool → Fin N × Bool := fun f => rev (flipEdge f)
  have hPrevStep : ∀ f, prevFlag (stepFlag f) = f := by
    intro f
    dsimp only [prevFlag, stepFlag]
    rw [hFlipInvol, hRevInvol]
  have hStepInj : Function.Injective stepFlag :=
    Function.LeftInverse.injective hPrevStep
  have hSrcStep : ∀ f, src (stepFlag f) = dst f := by
    intro f
    dsimp only [stepFlag]
    rw [hSrcFlip, hSrcRev]
  have hStepEdgeNe : ∀ f, dst f ≠ q₀ → (stepFlag f).1 ≠ f.1 := by
    intro f hd
    dsimp only [stepFlag]
    have hs : src (rev f) ≠ q₀ := by rwa [hSrcRev]
    exact hFlipNe (rev f) hs
  have hStepSucc : ∀ (r : ℕ) (f : Fin N × Bool), stepFlag^[r + 1] f = stepFlag (stepFlag^[r] f) :=
    fun r f => Function.iterate_succ_apply' stepFlag r f
  have hStepPred : ∀ (r : ℕ) (f : Fin N × Bool), 0 < r → stepFlag (stepFlag^[r - 1] f) = stepFlag^[r] f := by
    intro r f hr
    rcases r with _ | r
    · omega
    · simp only [Nat.add_sub_cancel]
      exact (hStepSucc r f).symm
  have hDstPrev : ∀ (r : ℕ) (f : Fin N × Bool), 0 < r → dst (stepFlag^[r - 1] f) = src (stepFlag^[r] f) := by
    intro r f hr
    rw [← hSrcStep, hStepPred r f hr]
  have hNoUTurn : ∀ (d : ℕ) (f : Fin N × Bool),
      (∀ r < d, dst (stepFlag^[r] f) ≠ q₀) → stepFlag^[d] f ≠ rev f := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro f hBefore hEq
      match d with
      | 0 =>
        exact hRevNe f hEq
      | 1 =>
        have hd0 : dst f ≠ q₀ := hBefore 0 (by omega)
        have h1 : (stepFlag^[1] f).1 = (rev f).1 := congrArg Prod.fst hEq
        exact hStepEdgeNe f hd0 h1
      | m + 2 =>
        have hEq' : stepFlag (stepFlag^[m] (stepFlag f)) = rev f := by
          rw [← Function.iterate_succ_apply stepFlag m f, ← hStepSucc (m + 1) f]
          exact hEq
        have hSub : stepFlag^[m] (stepFlag f) = rev (stepFlag f) := by
          have h := congrArg prevFlag hEq'
          rw [hPrevStep] at h
          exact h
        refine ih m (by omega) (stepFlag f) ?_ hSub
        intro r hr
        rw [← Function.iterate_succ_apply stepFlag r f]
        exact hBefore (r + 1) (by omega)
  have hCancelIter : ∀ (a b : ℕ) (f : Fin N × Bool),
      a < b → stepFlag^[a] f = stepFlag^[b] f → stepFlag^[b - a] f = f := by
    intro a b f hab hEq
    apply hStepInj.iterate a
    rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
    exact hEq.symm
  have hExistsPeriod : ∀ f₀ : Fin N × Bool, ∃ P : ℕ, 0 < P ∧ stepFlag^[P] f₀ = f₀ := by
    intro f₀
    obtain ⟨x, y, hxy, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : ℕ => stepFlag^[r] f₀)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨y - x, by omega, hCancelIter x y f₀ hlt hEq⟩
    · exact ⟨x - y, by omega, hCancelIter y x f₀ hgt hEq.symm⟩

  let IsClosedSub : Finset (Fin N) → Prop := fun U =>
    ∀ i ∈ U, ∀ j : Fin N, ∀ v : α,
      v ≠ q₀ →
      (v = (ends i).1 ∨ v = (ends i).2) →
      (v = (ends j).1 ∨ v = (ends j).2) →
      j ∈ U
  let IsValidCycle : ∀ (W : List α), (Fin W.length → Fin N) → Prop := fun W T =>
    3 ≤ W.length ∧
    W.Nodup ∧
    Function.Injective T ∧
    ((W[0]? = some q₀ ∧ ∀ k : Fin W.length, 0 < k.val → W[k.val]'k.isLt ≠ q₀) ∨
     (∀ k : Fin W.length, W[k.val]'k.isLt ≠ q₀)) ∧
    ∀ k : Fin W.length,
      let next := (k.val + 1) % W.length
      have hn : next < W.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      let idx := T k
      ({(ends idx).1, (ends idx).2} : Set α) = {W[k.val]'k.isLt, W[next]'hn}

  have hStepClosed : ∀ (U : Finset (Fin N)), IsClosedSub U →
      ∀ f : Fin N × Bool, f.1 ∈ U → dst f ≠ q₀ → (stepFlag f).1 ∈ U := by
    intro U hClosed f hfU hd
    have hv_step : dst f = (ends (stepFlag f).1).1 ∨ dst f = (ends (stepFlag f).1).2 := by
      rw [← hSrcStep f]
      exact hSrcEnds (stepFlag f)
    exact hClosed f.1 hfU (stepFlag f).1 (dst f) hd (hDstEnds f) hv_step

  have hExtract : ∀ (U : Finset (Fin N)), IsClosedSub U → U.Nonempty →
      ∃ (W : List α) (T : Fin W.length → Fin N),
        (∀ k : Fin W.length, T k ∈ U) ∧ IsValidCycle W T := by
    intro U hClosed hNe
    by_cases hHasQ : ∃ i₁ ∈ U, q₀ = (ends i₁).1 ∨ q₀ = (ends i₁).2
    · obtain ⟨i₁, hi₁_U, hi₁_q₀⟩ := hHasQ
      let f₀ : Fin N × Bool := (i₁, decide ((ends i₁).2 = q₀))
      have hSrc0 : src f₀ = q₀ := by
        by_cases h2 : (ends i₁).2 = q₀
        · simp [f₀, src, h2]
        · simp only [f₀, src, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
          rcases hi₁_q₀ with h1 | h2'
          · exact h1.symm
          · exact absurd h2'.symm h2
      have hDst0 : dst f₀ ≠ q₀ := by
        intro hd
        exact hSrcDstNe f₀ (hSrc0.trans hd.symm)
      have hf0_U : f₀.1 ∈ U := hi₁_U
      have hExRet : ∃ r : ℕ, dst (stepFlag^[r] f₀) = q₀ := by
        obtain ⟨P, hP_pos, hP_eq⟩ := hExistsPeriod f₀
        refine ⟨P - 1, ?_⟩
        rw [hDstPrev P f₀ hP_pos, hP_eq, hSrc0]
      let s := Nat.find hExRet
      have hs_spec : dst (stepFlag^[s] f₀) = q₀ := Nat.find_spec hExRet
      have hs_min : ∀ r < s, dst (stepFlag^[r] f₀) ≠ q₀ := fun r hr => Nat.find_min hExRet hr
      have hs_ge2 : 2 ≤ s := by
        by_contra hlt
        interval_cases s
        · exact hDst0 hs_spec
        · have hf1_ne : (stepFlag f₀).1 ≠ f₀.1 := hStepEdgeNe f₀ hDst0
          have hPair1 : ({(ends (stepFlag f₀).1).1, (ends (stepFlag f₀).1).2} : Set α) =
              {(ends f₀.1).1, (ends f₀.1).2} := by
            rw [hPairEq (stepFlag f₀), hPairEq f₀, hSrcStep f₀]
            have hd1 : dst (stepFlag f₀) = q₀ := hs_spec
            rw [hd1, ← hSrc0, Set.pair_comm]
          exact hf1_ne (hNoTwo (stepFlag f₀).1 f₀.1 hPair1)
      let m := s + 1
      have hMemU : ∀ r ≤ s, (stepFlag^[r] f₀).1 ∈ U := by
        intro r hr
        induction r with
        | zero => exact hf0_U
        | succ r ih =>
          rw [hStepSucc]
          exact hStepClosed U hClosed (stepFlag^[r] f₀) (ih (by omega)) (hs_min r (by omega))
      let W : List α := List.ofFn (fun k : Fin m => src (stepFlag^[k.val] f₀))
      have hW_len : W.length = m := List.length_ofFn
      have hW_get : ∀ (r : ℕ) (hr : r < W.length), W[r]'hr = src (stepFlag^[r] f₀) := by
        intro r hr
        dsimp only [W]
        rw [List.getElem_ofFn]
      let T : Fin W.length → Fin N := fun k => (stepFlag^[k.val] f₀).1
      have hEdgeDisj : ∀ a b : ℕ, a < b → b ≤ s →
          (stepFlag^[a] f₀).1 ≠ (stepFlag^[b] f₀).1 := by
        intro a b hab hbs hEq1
        rcases hSameEdge _ _ hEq1 with hEqFlag | hRevFlag
        · have hPer : stepFlag^[b - a] f₀ = f₀ := hCancelIter a b f₀ hab hEqFlag
          have hRetEarly : dst (stepFlag^[b - a - 1] f₀) = q₀ := by
            rw [hDstPrev (b - a) f₀ (by omega), hPer, hSrc0]
          exact hs_min (b - a - 1) (by omega) hRetEarly
        · have hUT : stepFlag^[b - a] (stepFlag^[a] f₀) = rev (stepFlag^[a] f₀) := by
            rw [← Function.iterate_add_apply, show b - a + a = b by omega]
            exact hRevFlag
          refine hNoUTurn (b - a) (stepFlag^[a] f₀) ?_ hUT
          intro r hr
          rw [← Function.iterate_add_apply]
          exact hs_min (r + a) (by omega)
      have hInjT : Function.Injective T := by
        intro k₁ k₂ hEq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
        · exfalso
          exact hEdgeDisj k₁.val k₂.val hlt (by omega) hEq
        · exact Fin.ext heq
        · exfalso
          exact hEdgeDisj k₂.val k₁.val hgt (by omega) hEq.symm
      have hSrcDisj : ∀ a b : ℕ, a < b → b ≤ s →
          src (stepFlag^[a] f₀) ≠ src (stepFlag^[b] f₀) := by
        intro a b hab hbs hEqSrc
        by_cases ha0 : a = 0
        · subst ha0
          have hq : dst (stepFlag^[b - 1] f₀) = q₀ := by
            rw [hDstPrev b f₀ (by omega), ← hEqSrc, Function.iterate_zero_apply, hSrc0]
          exact hs_min (b - 1) (by omega) hq
        · let v := src (stepFlag^[a] f₀)
          have hv_dst : dst (stepFlag^[a - 1] f₀) = v :=
            hDstPrev a f₀ (by omega)
          have hv_ne : v ≠ q₀ := by
            rw [← hv_dst]
            exact hs_min (a - 1) (by omega)
          have hv_b : v = (ends (stepFlag^[b] f₀).1).1 ∨ v = (ends (stepFlag^[b] f₀).1).2 := by
            dsimp only [v]
            rw [hEqSrc]
            exact hSrcEnds _
          obtain ⟨j_star, _, hj_uniq⟩ :=
            hDegTwo (stepFlag^[a] f₀).1 v (hSrcEnds _) hv_ne
          have hj_prev : (stepFlag^[a - 1] f₀).1 = j_star :=
            hj_uniq (stepFlag^[a - 1] f₀).1
              ⟨hEdgeDisj (a - 1) a (by omega) (by omega), hv_dst ▸ hDstEnds _⟩
          have hj_b : (stepFlag^[b] f₀).1 = j_star :=
            hj_uniq (stepFlag^[b] f₀).1 ⟨(hEdgeDisj a b hab hbs).symm, hv_b⟩
          exact hEdgeDisj (a - 1) b (by omega) hbs (hj_prev.trans hj_b.symm)
      have hNodupW : W.Nodup := by
        rw [List.nodup_ofFn]
        intro k₁ k₂ hEq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
        · exfalso
          exact hSrcDisj k₁.val k₂.val hlt (by omega) hEq
        · exact Fin.ext heq
        · exfalso
          exact hSrcDisj k₂.val k₁.val hgt (by omega) hEq.symm
      refine ⟨W, T, fun k => hMemU k.val (by omega), ?_⟩
      refine ⟨by rw [hW_len]; omega, hNodupW, hInjT, Or.inl ⟨?_, ?_⟩, ?_⟩
      · have h0 : 0 < W.length := by rw [hW_len]; omega
        rw [List.getElem?_eq_getElem h0, hW_get 0 h0]
        exact congrArg some hSrc0
      · intro k hk_pos
        rw [hW_get k.val k.isLt, ← hDstPrev k.val f₀ hk_pos]
        exact hs_min (k.val - 1) (by omega)
      · intro k next hn idx
        dsimp only [idx, T]
        rw [hPairEq (stepFlag^[k.val] f₀), hW_get k.val k.isLt, hW_get next hn]
        congr 1
        congr 1
        by_cases hks : k.val < s
        · have hnext : next = k.val + 1 := by
            dsimp only [next]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hnext, hStepSucc, hSrcStep]
        · have hkeq : k.val = s := by omega
          have hnext : next = 0 := by
            dsimp only [next]
            rw [hkeq, show s + 1 = W.length from hW_len.symm]
            exact Nat.mod_self _
          rw [hnext, hkeq, hs_spec, Function.iterate_zero_apply, hSrc0]
    · have hNoQ : ∀ i ∈ U, q₀ ≠ (ends i).1 ∧ q₀ ≠ (ends i).2 :=
        fun i hi => ⟨fun h1 => hHasQ ⟨i, hi, Or.inl h1⟩, fun h2 => hHasQ ⟨i, hi, Or.inr h2⟩⟩
      obtain ⟨i₁, hi₁_U⟩ := hNe
      let f₀ : Fin N × Bool := (i₁, false)
      have hSrcNeOfU : ∀ g : Fin N × Bool, g.1 ∈ U → src g ≠ q₀ := by
        intro g hg heq
        rcases hSrcEnds g with h1 | h2
        · exact (hNoQ g.1 hg).1 (heq.symm.trans h1)
        · exact (hNoQ g.1 hg).2 (heq.symm.trans h2)
      have hDstNeOfU : ∀ g : Fin N × Bool, g.1 ∈ U → dst g ≠ q₀ := by
        intro g hg heq
        rcases hDstEnds g with h1 | h2
        · exact (hNoQ g.1 hg).1 (heq.symm.trans h1)
        · exact (hNoQ g.1 hg).2 (heq.symm.trans h2)
      have hOrbU : ∀ r : ℕ, (stepFlag^[r] f₀).1 ∈ U := by
        intro r
        induction r with
        | zero => exact hi₁_U
        | succ r ih =>
          rw [hStepSucc]
          exact hStepClosed U hClosed (stepFlag^[r] f₀) ih (hDstNeOfU _ ih)
      have hOrbSrcNe : ∀ r : ℕ, src (stepFlag^[r] f₀) ≠ q₀ :=
        fun r => hSrcNeOfU _ (hOrbU r)
      have hOrbDstNe : ∀ r : ℕ, dst (stepFlag^[r] f₀) ≠ q₀ :=
        fun r => hDstNeOfU _ (hOrbU r)
      have hExPer : ∃ r : ℕ, 0 < r ∧ stepFlag^[r] f₀ = f₀ := hExistsPeriod f₀
      let m := Nat.find hExPer
      have hm_pos : 0 < m := (Nat.find_spec hExPer).1
      have hm_per : stepFlag^[m] f₀ = f₀ := (Nat.find_spec hExPer).2
      have hm_min : ∀ r < m, 0 < r → stepFlag^[r] f₀ ≠ f₀ :=
        fun r hr hpos hEq => Nat.find_min hExPer hr ⟨hpos, hEq⟩
      have hm_ge3 : 3 ≤ m := by
        by_contra hlt
        interval_cases m
        · exact hStepEdgeNe f₀ (hOrbDstNe 0) (congrArg Prod.fst hm_per)
        · have hf1_ne : (stepFlag f₀).1 ≠ f₀.1 := hStepEdgeNe f₀ (hOrbDstNe 0)
          have hStep2 : stepFlag (stepFlag f₀) = f₀ := hm_per
          have hPair1 : ({(ends (stepFlag f₀).1).1, (ends (stepFlag f₀).1).2} : Set α) =
              {(ends f₀.1).1, (ends f₀.1).2} := by
            rw [hPairEq (stepFlag f₀), hPairEq f₀, hSrcStep f₀,
                ← hSrcStep (stepFlag f₀), hStep2, Set.pair_comm]
          exact hf1_ne (hNoTwo (stepFlag f₀).1 f₀.1 hPair1)
      let W : List α := List.ofFn (fun k : Fin m => src (stepFlag^[k.val] f₀))
      have hW_len : W.length = m := List.length_ofFn
      have hW_get : ∀ (r : ℕ) (hr : r < W.length), W[r]'hr = src (stepFlag^[r] f₀) := by
        intro r hr
        dsimp only [W]
        rw [List.getElem_ofFn]
      let T : Fin W.length → Fin N := fun k => (stepFlag^[k.val] f₀).1
      have hEdgeDisj : ∀ a b : ℕ, a < b → b < m →
          (stepFlag^[a] f₀).1 ≠ (stepFlag^[b] f₀).1 := by
        intro a b hab hbm hEq1
        rcases hSameEdge _ _ hEq1 with hEqFlag | hRevFlag
        · exact hm_min (b - a) (by omega) (by omega) (hCancelIter a b f₀ hab hEqFlag)
        · have hUT : stepFlag^[b - a] (stepFlag^[a] f₀) = rev (stepFlag^[a] f₀) := by
            rw [← Function.iterate_add_apply, show b - a + a = b by omega]
            exact hRevFlag
          refine hNoUTurn (b - a) (stepFlag^[a] f₀) ?_ hUT
          intro r _
          rw [← Function.iterate_add_apply]
          exact hOrbDstNe (r + a)
      have hInjT : Function.Injective T := by
        intro k₁ k₂ hEq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
        · exfalso
          exact hEdgeDisj k₁.val k₂.val hlt (by omega) hEq
        · exact Fin.ext heq
        · exfalso
          exact hEdgeDisj k₂.val k₁.val hgt (by omega) hEq.symm
      have hSrcDisj : ∀ a b : ℕ, a < b → b < m →
          src (stepFlag^[a] f₀) ≠ src (stepFlag^[b] f₀) := by
        intro a b hab hbm hEqSrc
        let v := src (stepFlag^[a] f₀)
        have hv_ne : v ≠ q₀ := hOrbSrcNe a
        let p_a : ℕ := if a = 0 then m - 1 else a - 1
        have hp_lt : p_a < m := by
          dsimp only [p_a]
          split_ifs <;> omega
        have hStepPa : stepFlag (stepFlag^[p_a] f₀) = stepFlag^[a] f₀ := by
          dsimp only [p_a]
          split_ifs with ha0
          · rw [ha0, hStepPred m f₀ hm_pos, hm_per, Function.iterate_zero_apply]
          · exact hStepPred a f₀ (by omega)
        have hv_dst : dst (stepFlag^[p_a] f₀) = v := by
          dsimp only [v]
          rw [← hStepPa, hSrcStep]
        have hPaNeA : (stepFlag^[p_a] f₀).1 ≠ (stepFlag^[a] f₀).1 := by
          rw [← hStepPa]
          exact (hStepEdgeNe (stepFlag^[p_a] f₀) (hOrbDstNe p_a)).symm
        have hv_b : v = (ends (stepFlag^[b] f₀).1).1 ∨ v = (ends (stepFlag^[b] f₀).1).2 := by
          dsimp only [v]
          rw [hEqSrc]
          exact hSrcEnds _
        obtain ⟨j_star, _, hj_uniq⟩ :=
          hDegTwo (stepFlag^[a] f₀).1 v (hSrcEnds _) hv_ne
        have hj_pa : (stepFlag^[p_a] f₀).1 = j_star :=
          hj_uniq (stepFlag^[p_a] f₀).1 ⟨hPaNeA, hv_dst ▸ hDstEnds _⟩
        have hj_b : (stepFlag^[b] f₀).1 = j_star :=
          hj_uniq (stepFlag^[b] f₀).1 ⟨(hEdgeDisj a b hab hbm).symm, hv_b⟩
        have hEqIdx : T ⟨p_a, by omega⟩ = T ⟨b, by omega⟩ := hj_pa.trans hj_b.symm
        have hPaEqB : p_a = b := congrArg Fin.val (hInjT hEqIdx)
        have hLoop : src (stepFlag^[p_a] f₀) = dst (stepFlag^[p_a] f₀) := by
          rw [hv_dst, hPaEqB]
          exact hEqSrc.symm
        exact hSrcDstNe (stepFlag^[p_a] f₀) hLoop
      have hNodupW : W.Nodup := by
        rw [List.nodup_ofFn]
        intro k₁ k₂ hEq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
        · exfalso
          exact hSrcDisj k₁.val k₂.val hlt (by omega) hEq
        · exact Fin.ext heq
        · exfalso
          exact hSrcDisj k₂.val k₁.val hgt (by omega) hEq.symm
      refine ⟨W, T, fun k => hOrbU k.val, ?_⟩
      refine ⟨by rw [hW_len]; exact hm_ge3, hNodupW, hInjT, Or.inr ?_, ?_⟩
      · intro k
        rw [hW_get k.val k.isLt]
        exact hOrbSrcNe k.val
      · intro k next hn idx
        dsimp only [idx, T]
        rw [hPairEq (stepFlag^[k.val] f₀), hW_get k.val k.isLt, hW_get next hn]
        congr 1
        congr 1
        by_cases hkm : k.val + 1 < m
        · have hnext : next = k.val + 1 := by
            dsimp only [next]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hnext, hStepSucc, hSrcStep]
        · have hkeq : k.val + 1 = m := by omega
          have hnext : next = 0 := by
            dsimp only [next]
            rw [hkeq, ← hW_len]
            exact Nat.mod_self _
          rw [hnext, ← hSrcStep (stepFlag^[k.val] f₀), ← hStepSucc k.val f₀,
              hkeq, hm_per, Function.iterate_zero_apply]

  have hVertSat : ∀ (W : List α) (T : Fin W.length → Fin N),
      IsValidCycle W T →
      ∀ (k : Fin W.length), W[k.val]'k.isLt ≠ q₀ →
      ∀ (j : Fin N), (W[k.val]'k.isLt = (ends j).1 ∨ W[k.val]'k.isLt = (ends j).2) →
      ∃ r : Fin W.length, T r = j := by
    intro W T hValid k hv_ne j hj_inc
    rcases hValid with ⟨hLen3, _, hInj, _, hMatch⟩
    let v := W[k.val]'k.isLt
    let prevVal : ℕ := if k.val = 0 then W.length - 1 else k.val - 1
    have hPrevLt : prevVal < W.length := by
      dsimp only [prevVal]
      split_ifs <;> omega
    let prev : Fin W.length := ⟨prevVal, hPrevLt⟩
    have hPrevNe : prev ≠ k := by
      intro hEq
      have h := congrArg Fin.val hEq
      dsimp only [prev, prevVal] at h
      split_ifs at h <;> omega
    have hNextPrev : (prev.val + 1) % W.length = k.val := by
      dsimp only [prev, prevVal]
      split_ifs with hk0
      · rw [hk0, show W.length - 1 + 1 = W.length by omega]
        exact Nat.mod_self _
      · rw [show k.val - 1 + 1 = k.val by omega]
        exact Nat.mod_eq_of_lt k.isLt
    have hv_Tk : v = (ends (T k)).1 ∨ v = (ends (T k)).2 := by
      have hm := hMatch k
      have hmem : v ∈ ({W[k.val]'k.isLt, W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Set α) :=
        Set.mem_insert _ _
      rw [← hm] at hmem
      rcases hmem with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Set.mem_singleton_iff.mp h2)
    have hv_Tprev : v = (ends (T prev)).1 ∨ v = (ends (T prev)).2 := by
      have hm := hMatch prev
      have hn_prev : (prev.val + 1) % W.length < W.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt prev.isLt)
      have hEqElem : W[(prev.val + 1) % W.length]'hn_prev = v := by
        dsimp only [v]
        congr 1
      have hmem : v ∈ ({W[prev.val]'prev.isLt, W[(prev.val + 1) % W.length]'hn_prev} : Set α) := by
        rw [hEqElem]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rw [← hm] at hmem
      rcases hmem with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Set.mem_singleton_iff.mp h2)
    by_cases hjk : j = T k
    · exact ⟨k, hjk.symm⟩
    · obtain ⟨j_star, _, hj_uniq⟩ := hDegTwo (T k) v hv_Tk hv_ne
      have hj_eq : j = j_star := hj_uniq j ⟨hjk, hj_inc⟩
      have hp_eq : T prev = j_star :=
        hj_uniq (T prev) ⟨fun h => hPrevNe (hInj h), hv_Tprev⟩
      exact ⟨prev, hp_eq.trans hj_eq.symm⟩

  let Comp := Σ W : List α, (Fin W.length → Fin N)
  have hPart : ∀ (n : ℕ) (U : Finset (Fin N)), U.card = n → IsClosedSub U →
      ∃ L : List Comp,
        (∀ c ∈ L, (∀ k : Fin c.1.length, c.2 k ∈ U) ∧ IsValidCycle c.1 c.2) ∧
        (∀ idx ∈ U, ∃ c ∈ L, ∃ k : Fin c.1.length, c.2 k = idx) ∧
        List.Pairwise (fun c₁ c₂ =>
          ∀ (k₁ : Fin c₁.1.length) (k₂ : Fin c₂.1.length), c₁.2 k₁ ≠ c₂.2 k₂) L := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hCard hClosed
      rcases Finset.eq_empty_or_nonempty U with rfl | hNe
      · exact ⟨[], by simp, by simp, List.Pairwise.nil⟩
      · obtain ⟨W, T, hTU, hValid⟩ := hExtract U hClosed hNe
        let S : Finset (Fin N) := Finset.univ.image T
        have hLen3 : 3 ≤ W.length := hValid.1
        let k0 : Fin W.length := ⟨0, by omega⟩
        have hk0_S : T k0 ∈ S := Finset.mem_image_of_mem T (Finset.mem_univ k0)
        have hCardLt : (U \ S).card < n := by
          rw [← hCard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          exact ⟨T k0, hTU k0, fun hm => (Finset.mem_sdiff.mp hm).2 hk0_S⟩
        have hClosedRem : IsClosedSub (U \ S) := by
          intro i hi j v hv_ne hv_i hv_j
          rcases Finset.mem_sdiff.mp hi with ⟨hiU, hiNotS⟩
          refine Finset.mem_sdiff.mpr ⟨hClosed i hiU j v hv_ne hv_i hv_j, ?_⟩
          intro hjS
          rcases Finset.mem_image.mp hjS with ⟨r, _, rfl⟩
          have hm := hValid.2.2.2.2 r
          have hmem : v ∈ ({(ends (T r)).1, (ends (T r)).2} : Set α) := by
            rcases hv_j with h1 | h2
            · rw [h1]; exact Set.mem_insert _ _
            · rw [h2]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
          rw [hm] at hmem
          have hExR' : ∃ r' : Fin W.length, T r' = i := by
            rcases hmem with h1 | h2
            · exact hVertSat W T hValid r (h1 ▸ hv_ne) i (h1 ▸ hv_i)
            · have h2' : v = W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) :=
                Set.mem_singleton_iff.mp h2
              let r_next : Fin W.length := ⟨(r.val + 1) % W.length, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
              exact hVertSat W T hValid r_next (h2' ▸ hv_ne) i (h2' ▸ hv_i)
          rcases hExR' with ⟨r', hr'⟩
          exact hiNotS (hr' ▸ Finset.mem_image_of_mem T (Finset.mem_univ r'))
        obtain ⟨L', hL'_valid, hL'_cov, hL'_disj⟩ :=
          ih (U \ S).card hCardLt (U \ S) rfl hClosedRem
        refine ⟨⟨W, T⟩ :: L', ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨hTU, hValid⟩
          · refine ⟨fun k => (Finset.mem_sdiff.mp ((hL'_valid c hc').1 k)).1,
              (hL'_valid c hc').2⟩
        · intro idx hIdxU
          by_cases hInS : idx ∈ S
          · rcases Finset.mem_image.mp hInS with ⟨k, _, hk⟩
            exact ⟨⟨W, T⟩, List.mem_cons_self, k, hk⟩
          · obtain ⟨c, hc', k, hk⟩ := hL'_cov idx (Finset.mem_sdiff.mpr ⟨hIdxU, hInS⟩)
            exact ⟨c, List.mem_cons_of_mem _ hc', k, hk⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, hL'_disj⟩
          intro c hc' k₁ k₂ hEq
          have hInS : T k₁ ∈ S := Finset.mem_image_of_mem T (Finset.mem_univ k₁)
          have hNotInS : c.2 k₂ ∉ S := (Finset.mem_sdiff.mp ((hL'_valid c hc').1 k₂)).2
          exact hNotInS (hEq ▸ hInS)

  have hClosedUniv : IsClosedSub Finset.univ :=
    fun _ _ _ _ _ _ _ => Finset.mem_univ _
  obtain ⟨L, hL_valid, hL_cov, hL_disj⟩ :=
    hPart Finset.univ.card Finset.univ rfl hClosedUniv
  let M := L.length
  let W_fam : Fin M → List α := fun c => (L[c.val]'c.isLt).1
  let T_fam : ∀ c : Fin M, Fin (W_fam c).length → Fin N := fun c => (L[c.val]'c.isLt).2
  have hFamValid : ∀ c : Fin M, IsValidCycle (W_fam c) (T_fam c) :=
    fun c => (hL_valid (L[c.val]'c.isLt) (List.getElem_mem c.isLt)).2
  have hCov : ∀ idx : Fin N, ∃ (c : Fin M) (k : Fin (W_fam c).length), T_fam c k = idx := by
    intro idx
    obtain ⟨c_comp, hc_mem, hExK⟩ := hL_cov idx (Finset.mem_univ idx)
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hc_mem
    rw [← hEq] at hExK
    rcases hExK with ⟨k, hk⟩
    exact ⟨⟨i, hi⟩, k, hk⟩
  have hDisjT : ∀ (c₁ c₂ : Fin M) (k₁ : Fin (W_fam c₁).length) (k₂ : Fin (W_fam c₂).length),
      c₁ ≠ c₂ → T_fam c₁ k₁ ≠ T_fam c₂ k₂ := by
    intro c₁ c₂ k₁ k₂ hc_ne
    have hPairGet := List.pairwise_iff_getElem.mp hL_disj
    rcases lt_trichotomy c₁.val c₂.val with hlt | heq | hgt
    · exact hPairGet c₁.val c₂.val c₁.isLt c₂.isLt hlt k₁ k₂
    · exact absurd (Fin.ext heq) hc_ne
    · exact (hPairGet c₂.val c₁.val c₂.isLt c₁.isLt hgt k₂ k₁).symm
  obtain ⟨i₀, hi₀⟩ := hHasRoot
  obtain ⟨c₀, k₀, hk₀⟩ := hCov i₀
  have hM_pos : 0 < M := Nat.zero_lt_of_lt c₀.isLt
  have hc₀_root : (W_fam c₀)[0]? = some q₀ := by
    have hVal0 := hFamValid c₀
    rcases hVal0.2.2.2.1 with ⟨hRoot, _⟩ | hNoQ0
    · exact hRoot
    · exfalso
      have hm0 := hVal0.2.2.2.2 k₀
      dsimp only at hm0
      rw [hk₀] at hm0
      have hmem : q₀ ∈ ({(ends i₀).1, (ends i₀).2} : Set α) := by
        rcases hi₀ with h1 | h2
        · rw [h1]; exact Set.mem_insert _ _
        · rw [h2]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rw [hm0] at hmem
      rcases hmem with h1 | h2
      · exact hNoQ0 k₀ h1.symm
      · have h2' := Set.mem_singleton_iff.mp h2
        exact hNoQ0 ⟨(k₀.val + 1) % (W_fam c₀).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt)⟩ h2'.symm
  have hDisjV : ∀ c₁ c₂ : Fin M, c₁ ≠ c₂ → ∀ v : α, v ≠ q₀ → v ∈ W_fam c₁ → v ∉ W_fam c₂ := by
    intro c₁ c₂ hc_ne v hv_ne hv₁ hv₂
    obtain ⟨idx₁, hlt₁, hEq₁⟩ := List.mem_iff_getElem.mp hv₁
    obtain ⟨idx₂, hlt₂, hEq₂⟩ := List.mem_iff_getElem.mp hv₂
    let k₁ : Fin (W_fam c₁).length := ⟨idx₁, hlt₁⟩
    let k₂ : Fin (W_fam c₂).length := ⟨idx₂, hlt₂⟩
    have hm₂ := (hFamValid c₂).2.2.2.2 k₂
    have hmem₂ : v ∈ ({(W_fam c₂)[k₂.val]'k₂.isLt,
        (W_fam c₂)[(k₂.val + 1) % (W_fam c₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))} : Set α) := by
      rw [show (W_fam c₂)[k₂.val]'k₂.isLt = v from hEq₂]
      exact Set.mem_insert _ _
    rw [← hm₂] at hmem₂
    have hv_inc₂ : v = (ends (T_fam c₂ k₂)).1 ∨ v = (ends (T_fam c₂ k₂)).2 := by
      rcases hmem₂ with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Set.mem_singleton_iff.mp h2)
    obtain ⟨r₁, hr₁⟩ :=
      hVertSat (W_fam c₁) (T_fam c₁) (hFamValid c₁) k₁ (hEq₁.symm ▸ hv_ne)
        (T_fam c₂ k₂) (hEq₁.symm ▸ hv_inc₂)
    exact hDisjT c₁ c₂ r₁ k₂ hc_ne hr₁
  exact ⟨M, W_fam, T_fam, hM_pos, ⟨c₀, hc₀_root⟩, hFamValid, hCov, hDisjT, hDisjV⟩

