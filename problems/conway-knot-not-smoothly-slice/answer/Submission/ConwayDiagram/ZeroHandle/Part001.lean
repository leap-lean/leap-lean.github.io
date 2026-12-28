import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem punctured_torus3_pl_immersion : ∃ ι₃ : Torus3 → R3,
      let M_imm := (punctureBox3 (1 / 32))ᶜ
      ContinuousOn ι₃ M_imm ∧
      Set.MapsTo ι₃ M_imm (openCube3 2) ∧
      (∀ x ∈ closedCube3 (1 / 8), ι₃ (torus3Proj x) = x) ∧
      (∀ p ∈ M_imm,
        ∃ (U : Set Torus3) (ψ_loc : R3 → Torus3),
          IsOpen U ∧ p ∈ U ∧ U ⊆ M_imm ∧
          IsOpen (ι₃ '' U) ∧
          ContinuousOn ψ_loc (ι₃ '' U) ∧
          (∀ q ∈ U, ψ_loc (ι₃ q) = q) ∧
          (∀ y ∈ ι₃ '' U, ι₃ (ψ_loc y) = y)) :=
by
  classical
  let mkR3 (x y z : ℝ) : R3 :=
    WithLp.toLp 2 (fun i : Fin 3 => if i.val = 0 then x else if i.val = 1 then y else z)

  have hBlock2 :
      let zVec3 : (Fin 3 → ℤ) → R3 := fun k => WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))
      ∃ (δ₁ δ₂ : ℝ) (F_raw : R3 → R3),
        δ₁ ∈ Set.Ioo (0 : ℝ) (1 / 5) ∧
        δ₂ ∈ Set.Ioo (0 : ℝ) (1 / 5) ∧
        ContDiff ℝ (⊤ : ℕ∞) F_raw ∧
        (∀ (x : R3) (k : Fin 3 → ℤ), F_raw (x + zVec3 k) = F_raw x) ∧
        (∀ y : R3,
          (¬ ∃ k : Fin 3 → ℤ, ∀ i : Fin 3, |y i - (k i : ℝ) - 1 / 2| ≤ 1 / 2 - (![1 / 5, δ₁, δ₂] i)) →
          Function.Injective (fderiv ℝ F_raw y)) := by
    intro zVec3
    let zVec (m : ℕ) (k : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m => (k i : ℝ))
    let projCLM (m : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toContinuousLinearMap

    have hCoord_le_norm : ∀ {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (i : Fin m), |u i| ≤ ‖u‖ := by
      intro m u i
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

    have hCos_quad : ∀ θ : ℝ, 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
      intro θ
      have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have hc := Real.cos_two_mul' (θ / 2)
        have hs := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at hc
        linarith
      have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
        nlinarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2),
          sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2)]
      linarith

    have hAvoidMid_nearInt : ∀ (s δ : ℝ), (∀ m : ℤ, 1 / 2 - δ < |s - (m : ℝ) - 1 / 2|) →
        ∃ n : ℤ, |s - (n : ℝ)| < δ := by
      intro s δ hAvoid
      let m : ℤ := Int.floor s
      have hm_lo : (m : ℝ) ≤ s := Int.floor_le s
      have hm_hi : s < (m : ℝ) + 1 := Int.lt_floor_add_one s
      rcases lt_abs.mp (hAvoid m) with hpos | hneg
      · refine ⟨m + 1, ?_⟩
        push_cast
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · exact ⟨m, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

    let initCLM (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin d => projCLM (d + 1) (Fin.castSucc i))
    let lastCLM (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := projCLM (d + 1) (Fin.last d)

    have hInner_split : ∀ (d : ℕ) (x y : EuclideanSpace ℝ (Fin (d + 1))),
        inner ℝ x y = inner ℝ (initCLM d x) (initCLM d y) + (lastCLM d x) * (lastCLM d y) := by
      intro d x y
      change inner ℝ x y = inner ℝ (initCLM d x) (initCLM d y) + x.ofLp (Fin.last d) * y.ofLp (Fin.last d)
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
      change (∑ i : Fin d, y.ofLp i.castSucc * x.ofLp i.castSucc) + y.ofLp (Fin.last d) * x.ofLp (Fin.last d) =
        (∑ i : Fin d, y.ofLp i.castSucc * x.ofLp i.castSucc) + x.ofLp (Fin.last d) * y.ofLp (Fin.last d)
      ring

    have hNormSq_split : ∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))),
        ‖x‖ ^ 2 = ‖initCLM d x‖ ^ 2 + (lastCLM d x) ^ 2 := by
      intro d x
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hInner_split, sq]

    have hOrth_pyth : ∀ {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (r : ℝ),
        inner ℝ x y = 0 → ‖y‖ = 1 → ‖x + r • y‖ ^ 2 = ‖x‖ ^ 2 + r ^ 2 := by
      intro m x y r hxy hy
      have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, hxy, hyx,
          real_inner_self_eq_norm_sq, hy]
      ring

    obtain ⟨snoc2CLM, rot0LastCLM, hInner_snoc2, hNormSq_snoc2, hSnoc2_zero, hSnoc2_last,
        hRot_inner, hRot_norm, hRot_zero⟩ :
      ∃ (snoc2CLM : (d : ℕ) → (EuclideanSpace ℝ (Fin d) × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)))
        (rot0LastCLM : (d : ℕ) → ℝ → ℝ → EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2))),
        (∀ (d : ℕ) (p q : EuclideanSpace ℝ (Fin d) × ℝ × ℝ),
          inner ℝ (snoc2CLM d p) (snoc2CLM d q) = inner ℝ p.1 q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2) ∧
        (∀ (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ),
          ‖snoc2CLM d p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ∧
        (∀ (d : ℕ) (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ),
          (snoc2CLM d p) 0 = p.1 ⟨0, hd⟩) ∧
        (∀ (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ),
          (snoc2CLM d p) (Fin.last (d + 1)) = p.2.2) ∧
        (∀ (d : ℕ), 0 < d → ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
          ∀ x y : EuclideanSpace ℝ (Fin (d + 2)),
            inner ℝ (rot0LastCLM d c s x) (rot0LastCLM d c s y) = inner ℝ x y) ∧
        (∀ (d : ℕ), 0 < d → ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
          ∀ x : EuclideanSpace ℝ (Fin (d + 2)), ‖rot0LastCLM d c s x‖ = ‖x‖) ∧
        (∀ (d : ℕ) (c s : ℝ) (z : EuclideanSpace ℝ (Fin (d + 2))),
          rot0LastCLM d c s z 0 = c * z 0 - s * z (Fin.last (d + 1))) := by
      let snoc2CLM (d : ℕ) : (EuclideanSpace ℝ (Fin d) × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun p => WithLp.toLp 2 (Fin.lastCases p.2.2 (Fin.lastCases p.2.1 p.1.ofLp))
            map_add' := fun p q => by
              ext i
              refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp
            map_smul' := fun r p => by
              ext i
              refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp }
      have hInner_snoc2 : ∀ (d : ℕ) (p q : EuclideanSpace ℝ (Fin d) × ℝ × ℝ),
          inner ℝ (snoc2CLM d p) (snoc2CLM d q) = inner ℝ p.1 q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2 := by
        intro d p q
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [snoc2CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, Fin.lastCases_last, Fin.lastCases_castSucc, RCLike.inner_apply, conj_trivial]
        ring
      have hNormSq_snoc2 : ∀ (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ),
          ‖snoc2CLM d p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
        intro d p
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hInner_snoc2, sq, sq]
      have hSnoc2_zero : ∀ (d : ℕ) (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ),
          (snoc2CLM d p) 0 = p.1 ⟨0, hd⟩ := by
        intro d hd p
        have h0 : (0 : Fin (d + 2)) = Fin.castSucc (Fin.castSucc ⟨0, hd⟩) := Fin.ext rfl
        dsimp [snoc2CLM]
        rw [h0, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      have hSnoc2_last : ∀ (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ),
          (snoc2CLM d p) (Fin.last (d + 1)) = p.2.2 := fun d p => by simp [snoc2CLM]
      let rot0LastCLM (d : ℕ) (c s : ℝ) :
          EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
        let i0 : Fin (d + 2) := 0
        let iL : Fin (d + 2) := Fin.last (d + 1)
        LinearMap.toContinuousLinearMap
          { toFun := fun z => WithLp.toLp 2 (fun i : Fin (d + 2) =>
              if i = i0 then c * z i0 - s * z iL
              else if i = iL then s * z i0 + c * z iL
              else z i)
            map_add' := fun x y => by ext i; dsimp; split_ifs <;> ring
            map_smul' := fun r x => by ext i; dsimp; split_ifs <;> ring }
      have hRot_inner : ∀ (d : ℕ), 0 < d → ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
          ∀ x y : EuclideanSpace ℝ (Fin (d + 2)),
            inner ℝ (rot0LastCLM d c s x) (rot0LastCLM d c s y) = inner ℝ x y := by
        intro d hd c s hcs x y
        let i0 : Fin (d + 2) := 0
        let iL : Fin (d + 2) := Fin.last (d + 1)
        have hne : iL ≠ i0 := by
          intro h; have hv := congrArg Fin.val h; simp [i0, iL] at hv
        rw [PiLp.inner_apply, PiLp.inner_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ iL⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ iL⟩)]
        have hRest : ∑ i ∈ (Finset.univ.erase i0).erase iL,
            inner ℝ ((rot0LastCLM d c s x).ofLp i) ((rot0LastCLM d c s y).ofLp i) =
            ∑ i ∈ (Finset.univ.erase i0).erase iL, inner ℝ (x.ofLp i) (y.ofLp i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hiL : i ≠ iL := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          change inner ℝ (if i = i0 then _ else if i = iL then _ else x i)
                         (if i = i0 then _ else if i = iL then _ else y i) = inner ℝ (x i) (y i)
          simp [hi0, hiL]
        rw [hRest]
        have h0_x : (rot0LastCLM d c s x).ofLp i0 = c * x i0 - s * x iL := by
          simp [rot0LastCLM, i0, iL]
        have h0_y : (rot0LastCLM d c s y).ofLp i0 = c * y i0 - s * y iL := by
          simp [rot0LastCLM, i0, iL]
        have hL_x : (rot0LastCLM d c s x).ofLp iL = s * x i0 + c * x iL := by
          have hne' : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := hne
          simp [rot0LastCLM, i0, iL, hne']
        have hL_y : (rot0LastCLM d c s y).ofLp iL = s * y i0 + c * y iL := by
          have hne' : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := hne
          simp [rot0LastCLM, i0, iL, hne']
        rw [h0_x, h0_y, hL_x, hL_y]
        simp only [RCLike.inner_apply, conj_trivial]
        have hquad : (c * y.ofLp i0 - s * y.ofLp iL) * (c * x.ofLp i0 - s * x.ofLp iL) +
            (s * y.ofLp i0 + c * y.ofLp iL) * (s * x.ofLp i0 + c * x.ofLp iL) =
            (c ^ 2 + s ^ 2) * (y.ofLp i0 * x.ofLp i0 + y.ofLp iL * x.ofLp iL) := by ring
        calc (c * y.ofLp i0 - s * y.ofLp iL) * (c * x.ofLp i0 - s * x.ofLp iL) +
            ((s * y.ofLp i0 + c * y.ofLp iL) * (s * x.ofLp i0 + c * x.ofLp iL) +
              ∑ x_1 ∈ (Finset.univ.erase i0).erase iL, y.ofLp x_1 * x.ofLp x_1)
          _ = ((c * y.ofLp i0 - s * y.ofLp iL) * (c * x.ofLp i0 - s * x.ofLp iL) +
              (s * y.ofLp i0 + c * y.ofLp iL) * (s * x.ofLp i0 + c * x.ofLp iL)) +
              ∑ x_1 ∈ (Finset.univ.erase i0).erase iL, y.ofLp x_1 * x.ofLp x_1 := by ring
          _ = (c ^ 2 + s ^ 2) * (y.ofLp i0 * x.ofLp i0 + y.ofLp iL * x.ofLp iL) +
              ∑ x_1 ∈ (Finset.univ.erase i0).erase iL, y.ofLp x_1 * x.ofLp x_1 := by rw [hquad]
          _ = y.ofLp i0 * x.ofLp i0 + (y.ofLp iL * x.ofLp iL +
              ∑ x_1 ∈ (Finset.univ.erase i0).erase iL, y.ofLp x_1 * x.ofLp x_1) := by rw [hcs]; ring
      have hRot_norm : ∀ (d : ℕ), 0 < d → ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
          ∀ x : EuclideanSpace ℝ (Fin (d + 2)), ‖rot0LastCLM d c s x‖ = ‖x‖ := by
        intro d hd c s hcs x
        have hsq : ‖rot0LastCLM d c s x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hRot_inner d hd c s hcs]
        nlinarith [norm_nonneg (rot0LastCLM d c s x), norm_nonneg x]
      exact ⟨snoc2CLM, rot0LastCLM, hInner_snoc2, hNormSq_snoc2, hSnoc2_zero, hSnoc2_last,
        hRot_inner, hRot_norm, fun d c s z => by simp [rot0LastCLM]⟩

    have milnorSpinStep : ∀ (d : ℕ) (hd : 0 < d)
        (Φ n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
        (ρ_min β α : ℝ) (G_d : Set (EuclideanSpace ℝ (Fin d))),
        0 < ρ_min → ρ_min ≤ β → 0 < α →
        ContDiff ℝ (⊤ : ℕ∞) Φ → ContDiff ℝ (⊤ : ℕ∞) n →
        (∀ u k, Φ (u + zVec d k) = Φ u) →
        (∀ u k, n (u + zVec d k) = n u) →
        (∀ u, Function.Injective (fderiv ℝ Φ u)) →
        (∀ u, ‖n u‖ = 1) →
        (∀ u v, inner ℝ (fderiv ℝ Φ u v) (n u) = 0) →
        (∀ u, ρ_min ≤ Φ u (Fin.last d) ∧ ‖Φ u‖ ≤ β) →
        (∀ u ∈ G_d, 2 * α ≤ n u 0) →
        ∃ (δ ρ_next β_next α_next : ℝ)
          (Φ_next n_next : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 2))),
          δ ∈ Set.Ioo (0 : ℝ) (1 / 5) ∧
          0 < ρ_next ∧ ρ_next ≤ β_next ∧ 0 < α_next ∧
          ContDiff ℝ (⊤ : ℕ∞) Φ_next ∧ ContDiff ℝ (⊤ : ℕ∞) n_next ∧
          (∀ w k, Φ_next (w + zVec (d + 1) k) = Φ_next w) ∧
          (∀ w k, n_next (w + zVec (d + 1) k) = n_next w) ∧
          (∀ w, Function.Injective (fderiv ℝ Φ_next w)) ∧
          (∀ w, ‖n_next w‖ = 1) ∧
          (∀ w dw, inner ℝ (fderiv ℝ Φ_next w dw) (n_next w) = 0) ∧
          (∀ w, ρ_next ≤ Φ_next w (Fin.last (d + 1)) ∧ ‖Φ_next w‖ ≤ β_next) ∧
          (∀ w, (initCLM d w ∈ G_d ∨ ∃ m : ℤ, |lastCLM d w - (m : ℝ)| < δ) →
            2 * α_next ≤ n_next w 0) := by
      intro d hd Φ n ρ_min β α G_d hρ_pos hρ_le_β hα_pos hCD_Φ hCD_n hPer_Φ hPer_n
        hInj_Φ hn_unit hOrth_Φ hSlab_Φ hGood_n

      have hn_orth : ∀ u v, inner ℝ (fderiv ℝ n u v) (n u) = 0 := by
        intro u v
        have hdn := (hCD_n.differentiable (by simp) u).hasFDerivAt
        have hIn := hdn.inner ℝ hdn
        have hConst : (fun z => inner ℝ (n z) (n z)) = fun _ => (1 : ℝ) := by
          funext z; rw [real_inner_self_eq_norm_sq, hn_unit z, one_pow]
        rw [hConst] at hIn
        have hZero := hIn.unique (hasFDerivAt_const (1 : ℝ) u)
        have hv := ContinuousLinearMap.ext_iff.mp hZero v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          fderivInnerCLM_apply, zero_apply] at hv
        rw [real_inner_comm (fderiv ℝ n u v) (n u)] at hv
        linarith

      have hfderiv_per : ∀ (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))),
          ContDiff ℝ (⊤ : ℕ∞) F → (∀ u k, F (u + zVec d k) = F u) →
          ∀ u k, fderiv ℝ F (u + zVec d k) = fderiv ℝ F u := by
        intro F hCD hPer u k
        have hc := ((hCD.differentiable (by simp) (u + zVec d k)).hasFDerivAt).comp u
          ((hasFDerivAt_id u).add_const (zVec d k))
        have hEq : (F ∘ fun z => id z + zVec d k) = F := funext fun z => hPer z k
        rw [hEq] at hc
        simpa using hc.fderiv.symm

      obtain ⟨c_tan, C_dn, hc_tan_pos, hC_dn_nn, hTan_bound, hDn_bound⟩ :
        ∃ c_tan C_dn : ℝ, 0 < c_tan ∧ 0 ≤ C_dn ∧
          (∀ u v : EuclideanSpace ℝ (Fin d), c_tan * ‖v‖ ≤ ‖fderiv ℝ Φ u v‖) ∧
          (∀ u v : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ n u v‖ ≤ C_dn * ‖v‖) := by
        let Q_d : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i : Fin d, 0 ≤ u i ∧ u i ≤ 1}
        have hClosed_Q : IsClosed Q_d := by
          have hEq : Q_d = ⋂ i : Fin d, {u | 0 ≤ projCLM d i u} ∩ {u | projCLM d i u ≤ 1} := by
            ext u; simp [Q_d, projCLM]
          rw [hEq]
          exact isClosed_iInter fun i =>
            (isClosed_le continuous_const (projCLM d i).continuous).inter
              (isClosed_le (projCLM d i).continuous continuous_const)
        have hCompact_Q : IsCompact Q_d := by
          refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (d : ℝ)) hClosed_Q ?_
          intro u hu
          rw [Metric.mem_closedBall, dist_zero_right]
          have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hsq : ‖u‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            have hsum_le : ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              simp only [Real.norm_eq_abs, sq_abs]
              have hi := hu i
              nlinarith
            have hcard : (∑ _i : Fin d, (1 : ℝ)) = (d : ℝ) := by simp
            nlinarith
          nlinarith [norm_nonneg u]
        have hNe_Q : Q_d.Nonempty := ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩

        let S_d : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
        have hCompact_S : IsCompact S_d := isCompact_sphere 0 1
        let e0_d : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d => if i = ⟨0, hd⟩ then 1 else 0)
        have he0_mem : e0_d ∈ S_d := by
          rw [Metric.mem_sphere, dist_zero_right]
          have hsq : ‖e0_d‖ ^ 2 = 1 := by
            rw [PiLp.norm_sq_eq_of_L2]
            rw [Finset.sum_eq_single ⟨0, hd⟩]
            · change ‖(if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ then (1 : ℝ) else 0)‖ ^ 2 = 1; simp
            · intro b _ hb
              change ‖(if b = ⟨0, hd⟩ then (1 : ℝ) else 0)‖ ^ 2 = 0; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          nlinarith [norm_nonneg e0_d]

        have hCont_evalΦ : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            ‖fderiv ℝ Φ p.1 p.2‖) :=
          continuous_norm.comp (isBoundedBilinearMap_apply.continuous.comp
            (((hCD_Φ.continuous_fderiv (by simp)).comp continuous_fst).prodMk continuous_snd))
        obtain ⟨⟨u_min, v_min⟩, ⟨hu_min, hv_min⟩, hMin⟩ :=
          (hCompact_Q.prod hCompact_S).exists_isMinOn (hNe_Q.prod ⟨e0_d, he0_mem⟩) hCont_evalΦ.continuousOn
        have hMin' := isMinOn_iff.mp hMin
        let c_tan : ℝ := ‖fderiv ℝ Φ u_min v_min‖
        have hv_min_norm : ‖v_min‖ = 1 := by simpa [S_d] using hv_min
        have hc_tan_pos : 0 < c_tan := by
          refine norm_pos_iff.mpr fun h0 => ?_
          have hv0 : v_min = 0 := hInj_Φ u_min (by rw [h0, map_zero])
          rw [hv0, norm_zero] at hv_min_norm; norm_num at hv_min_norm

        have hTan_bound : ∀ u v : EuclideanSpace ℝ (Fin d), c_tan * ‖v‖ ≤ ‖fderiv ℝ Φ u v‖ := by
          intro u v
          let k_fl : Fin d → ℤ := fun i => Int.floor (u i)
          let u_red : EuclideanSpace ℝ (Fin d) := u - zVec d k_fl
          have hu_red_Q : u_red ∈ Q_d := fun i =>
            ⟨by change 0 ≤ u i - (Int.floor (u i) : ℝ); linarith [Int.floor_le (u i)],
             by change u i - (Int.floor (u i) : ℝ) ≤ 1; linarith [Int.lt_floor_add_one (u i)]⟩
          have hd_eq : fderiv ℝ Φ u = fderiv ℝ Φ u_red := by
            have hp := hfderiv_per Φ hCD_Φ hPer_Φ u_red k_fl
            dsimp [u_red] at hp; rwa [sub_add_cancel] at hp
          rw [hd_eq]
          by_cases hv0 : v = 0
          · simp [hv0]
          · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
            have hvn_ne : ‖v‖ ≠ 0 := ne_of_gt hvn_pos
            let v_hat : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
            have hv_hat_S : v_hat ∈ S_d := by
              rw [Metric.mem_sphere, dist_zero_right]
              dsimp [v_hat]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvn_pos)), inv_mul_cancel₀ hvn_ne]
            have hle : c_tan ≤ ‖fderiv ℝ Φ u_red v_hat‖ := hMin' (u_red, v_hat) ⟨hu_red_Q, hv_hat_S⟩
            dsimp [v_hat] at hle
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvn_pos))] at hle
            exact (le_inv_mul_iff₀' hvn_pos).mp hle

        obtain ⟨u_max, _, hu_max⟩ :=
          hCompact_Q.exists_isMaxOn hNe_Q (continuous_norm.comp (hCD_n.continuous_fderiv (by simp))).continuousOn
        have hu_max' := isMaxOn_iff.mp hu_max
        let C_dn : ℝ := ‖fderiv ℝ n u_max‖
        have hC_dn_nn : 0 ≤ C_dn := norm_nonneg _
        have hDn_bound : ∀ u v : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ n u v‖ ≤ C_dn * ‖v‖ := by
          intro u v
          let k_fl : Fin d → ℤ := fun i => Int.floor (u i)
          let u_red : EuclideanSpace ℝ (Fin d) := u - zVec d k_fl
          have hu_red_Q : u_red ∈ Q_d := fun i =>
            ⟨by change 0 ≤ u i - (Int.floor (u i) : ℝ); linarith [Int.floor_le (u i)],
             by change u i - (Int.floor (u i) : ℝ) ≤ 1; linarith [Int.lt_floor_add_one (u i)]⟩
          have hd_eq : fderiv ℝ n u = fderiv ℝ n u_red := by
            have hp := hfderiv_per n hCD_n hPer_n u_red k_fl
            dsimp [u_red] at hp; rwa [sub_add_cancel] at hp
          rw [hd_eq]
          exact le_trans ((fderiv ℝ n u_red).le_opNorm v)
            (mul_le_mul_of_nonneg_right (hu_max' u_red hu_red_Q) (norm_nonneg v))
        exact ⟨c_tan, C_dn, hc_tan_pos, hC_dn_nn, hTan_bound, hDn_bound⟩

      obtain ⟨ε, c_t, ρ', β', c_ψ, s_ψ, K, δ, t_K, t_K',
          hε_pos, hε_Cdn, hc_t_pos, hρ'_pos, hρ'_def, hβ'_pos, hβ'_def,
          hc_ψ_pos, hs_ψ_pos, hcs_sq, hsβ_lt, hK_pos, hK_large, hδ_pos, hδ_lt5,
          hCD_tK, hCD_tK', htK_deriv, htK_abs, htK'_cos_nn, htK'_abs, htK'_nearInt,
          htK_sin_per, htK'_sc_per⟩ :
        ∃ (ε c_t ρ' β' c_ψ s_ψ K δ : ℝ) (t_K t_K' : ℝ → ℝ),
          0 < ε ∧ ε * C_dn ≤ c_tan / 2 ∧ 0 < c_t ∧
          0 < ρ' ∧ ρ' = ρ_min - ε ∧ 0 < β' ∧ β' = β + ε ∧
          0 < c_ψ ∧ 0 < s_ψ ∧ c_ψ ^ 2 + s_ψ ^ 2 = 1 ∧ s_ψ * β' < (c_ψ * α * ρ') / 2 ∧
          0 < K ∧ (c_ψ + s_ψ) * β' + c_ψ * α * ρ' < s_ψ * (c_t * K / 4) ∧
          0 < δ ∧ δ < 1 / 5 ∧
          ContDiff ℝ (⊤ : ℕ∞) t_K ∧ ContDiff ℝ (⊤ : ℕ∞) t_K' ∧
          (∀ θ : ℝ, HasDerivAt t_K (t_K' θ) θ) ∧
          (∀ θ : ℝ, |t_K θ| ≤ ε) ∧
          (∀ θ : ℝ, 0 ≤ t_K' θ * Real.cos θ) ∧
          (∀ θ : ℝ, |t_K' θ| ≤ c_t * K) ∧
          (∀ (s : ℝ) (m : ℤ), |s - (m : ℝ)| < δ →
            c_t * K / 4 < t_K' (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)) ∧
          (∀ θ₁ θ₂ : ℝ, Real.sin θ₁ = Real.sin θ₂ → t_K θ₁ = t_K θ₂) ∧
          (∀ θ₁ θ₂ : ℝ, Real.sin θ₁ = Real.sin θ₂ → Real.cos θ₁ = Real.cos θ₂ → t_K' θ₁ = t_K' θ₂) := by
        let ε : ℝ := min (ρ_min / 2) (c_tan / (2 * (C_dn + 1)))
        have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hc_tan_pos (by linarith))
        have hε_le_ρ : ε ≤ ρ_min / 2 := min_le_left _ _
        have hε_le_tan : ε ≤ c_tan / (2 * (C_dn + 1)) := min_le_right _ _
        have hε_Cdn : ε * C_dn ≤ c_tan / 2 := by
          have h1 : ε * (2 * (C_dn + 1)) ≤ c_tan := (le_div_iff₀ (by linarith)).mp hε_le_tan
          nlinarith
        let c_t : ℝ := ε / 2
        have hc_t_pos : 0 < c_t := by dsimp [c_t]; linarith
        let ρ' : ℝ := ρ_min - ε
        have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
        let β' : ℝ := β + ε
        have hβ'_pos : 0 < β' := by dsimp [β']; linarith

        let M_tilt : ℝ := 2 + (4 * β') / (α * ρ')
        have hMtilt_gt2 : 2 < M_tilt := by
          dsimp [M_tilt]
          linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hβ'_pos) (mul_pos hα_pos hρ'_pos)]
        have hMsq_pos : 0 < M_tilt ^ 2 + 1 := by positivity
        let c_ψ : ℝ := (M_tilt ^ 2 - 1) / (M_tilt ^ 2 + 1)
        let s_ψ : ℝ := (2 * M_tilt) / (M_tilt ^ 2 + 1)
        have hc_ψ_pos : 0 < c_ψ := div_pos (by nlinarith) hMsq_pos
        have hs_ψ_pos : 0 < s_ψ := div_pos (by linarith) hMsq_pos
        have hcs_sq : c_ψ ^ 2 + s_ψ ^ 2 = 1 := by
          dsimp [c_ψ, s_ψ]
          have hne : M_tilt ^ 2 + 1 ≠ 0 := ne_of_gt hMsq_pos
          field_simp [hne]; ring
        have hsβ_lt : s_ψ * β' < (c_ψ * α * ρ') / 2 := by
          have hsβ0 : s_ψ * β' < c_ψ * (α * ρ' / 2) := by
            dsimp [c_ψ, s_ψ]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hMsq_pos]
            have hM_sub1 : (4 * β') / (α * ρ') < M_tilt - 1 := by dsimp [M_tilt]; linarith
            have hprod : ((4 * β') / (α * ρ')) * M_tilt < (M_tilt - 1) * (M_tilt + 1) :=
              mul_lt_mul'' hM_sub1 (by linarith) (div_nonneg (by positivity) (by positivity)) (by linarith)
            have hαp_pos : 0 < α * ρ' := mul_pos hα_pos hρ'_pos
            have hmul := mul_lt_mul_of_pos_right hprod (half_pos hαp_pos)
            have hdiv_simp : ((4 * β') / (α * ρ')) * M_tilt * (α * ρ' / 2) = 2 * M_tilt * β' := by
              have hne : α * ρ' ≠ 0 := ne_of_gt hαp_pos
              field_simp [hne]; ring
            nlinarith
          linarith [show c_ψ * (α * ρ' / 2) = (c_ψ * α * ρ') / 2 by ring]

        let K : ℝ := max 10 ((8 * ((c_ψ + s_ψ) * β' + c_ψ * α * ρ')) / (s_ψ * c_t))
        have hK_ge10 : 10 ≤ K := le_max_left _ _
        have hK_pos : 0 < K := by linarith
        have hK_large : (c_ψ + s_ψ) * β' + c_ψ * α * ρ' < s_ψ * (c_t * K / 4) := by
          have hle : (8 * ((c_ψ + s_ψ) * β' + c_ψ * α * ρ')) / (s_ψ * c_t) ≤ K := le_max_right _ _
          have hsc_pos : 0 < s_ψ * c_t := mul_pos hs_ψ_pos hc_t_pos
          have hm := (div_le_iff₀ hsc_pos).mp hle
          have hpos_lhs : 0 < (c_ψ + s_ψ) * β' + c_ψ * α * ρ' := by positivity
          linarith

        let δ : ℝ := min (1 / 10) (1 / (2 * Real.pi * K))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos zero_lt_one (mul_pos (mul_pos zero_lt_two Real.pi_pos) hK_pos))
        have hδ_lt5 : δ < 1 / 5 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)

        let t_K (θ : ℝ) : ℝ := c_t * Real.arctan (K * Real.sin θ)
        let t_K' (θ : ℝ) : ℝ := c_t * ((K * Real.cos θ) / (1 + (K * Real.sin θ) ^ 2))
        have hCD_tK : ContDiff ℝ (⊤ : ℕ∞) t_K :=
          contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul Real.contDiff_sin))
        have hCD_tK' : ContDiff ℝ (⊤ : ℕ∞) t_K' :=
          contDiff_const.mul ((contDiff_const.mul Real.contDiff_cos).div
            (contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).pow 2)) fun θ => by positivity)
        have htK_deriv : ∀ θ : ℝ, HasDerivAt t_K (t_K' θ) θ := by
          intro θ
          have h1 := ((Real.hasDerivAt_arctan (K * Real.sin θ)).comp θ
            ((Real.hasDerivAt_sin θ).const_mul K)).const_mul c_t
          refine h1.congr_deriv ?_
          dsimp [t_K']; ring
        have htK_abs : ∀ θ : ℝ, |t_K θ| ≤ ε := by
          intro θ
          dsimp [t_K, c_t]
          rw [abs_mul, abs_of_pos (half_pos hε_pos)]
          have hlt : |Real.arctan (K * Real.sin θ)| < Real.pi / 2 :=
            abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
          have hpi4 := Real.pi_lt_four
          nlinarith
        have htK'_cos_nn : ∀ θ : ℝ, 0 ≤ t_K' θ * Real.cos θ := by
          intro θ
          have hEq : t_K' θ * Real.cos θ = (c_t * K * Real.cos θ ^ 2) / (1 + (K * Real.sin θ) ^ 2) := by
            dsimp [t_K']; ring
          rw [hEq]
          exact div_nonneg (by positivity) (by positivity)
        have htK'_abs : ∀ θ : ℝ, |t_K' θ| ≤ c_t * K := by
          intro θ
          have hden_pos : 0 < 1 + (K * Real.sin θ) ^ 2 := by positivity
          dsimp only [t_K']
          rw [abs_mul, abs_of_pos hc_t_pos, abs_div, abs_of_pos hden_pos]
          have hnum : |K * Real.cos θ| ≤ K := by
            rw [abs_mul, abs_of_pos hK_pos]
            exact mul_le_of_le_one_right (le_of_lt hK_pos) (Real.abs_cos_le_one θ)
          have hdiv : |K * Real.cos θ| / (1 + (K * Real.sin θ) ^ 2) ≤ K := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg (K * Real.sin θ)]
          exact mul_le_mul_of_nonneg_left hdiv (le_of_lt hc_t_pos)
        have htK'_nearInt : ∀ (s : ℝ) (m : ℤ), |s - (m : ℝ)| < δ →
            c_t * K / 4 < t_K' (2 * Real.pi * s) * Real.cos (2 * Real.pi * s) := by
          intro s m hsm
          let θ₀ : ℝ := 2 * Real.pi * (s - (m : ℝ))
          have hδ_le : δ ≤ 1 / (2 * Real.pi * K) := min_le_right _ _
          have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
          have hθ₀_lt : |θ₀| < 1 / K := by
            dsimp [θ₀]
            rw [abs_mul, abs_of_pos h2pi_pos]
            have h1 : 2 * Real.pi * |s - (m : ℝ)| < 2 * Real.pi * (1 / (2 * Real.pi * K)) :=
              mul_lt_mul_of_pos_left (lt_of_lt_of_le hsm hδ_le) h2pi_pos
            have hpi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
            have hK_ne : K ≠ 0 := ne_of_gt hK_pos
            have hrhs : 2 * Real.pi * (1 / (2 * Real.pi * K)) = 1 / K := by field_simp [hpi_ne, hK_ne]
            linarith
          have hθ₀_le10 : |θ₀| < 1 / 10 := by
            have h1K : 1 / K ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hK_ge10
            linarith
          have hsin_eq : Real.sin (2 * Real.pi * s) = Real.sin θ₀ := by
            rw [show 2 * Real.pi * s = θ₀ + (m : ℝ) * (2 * Real.pi) by dsimp [θ₀]; ring,
                Real.sin_add_int_mul_two_pi]
          have hcos_eq : Real.cos (2 * Real.pi * s) = Real.cos θ₀ := by
            rw [show 2 * Real.pi * s = θ₀ + (m : ℝ) * (2 * Real.pi) by dsimp [θ₀]; ring,
                Real.cos_add_int_mul_two_pi]
          have hdenom_lt2 : 1 + (K * Real.sin θ₀) ^ 2 < 2 := by
            have hsin_le : |Real.sin θ₀| ≤ |θ₀| := Real.abs_sin_le_abs
            have hsin_abs : |Real.sin θ₀| < 1 / K := lt_of_le_of_lt hsin_le hθ₀_lt
            have hKsin : |K * Real.sin θ₀| < 1 := by
              rw [abs_mul, abs_of_pos hK_pos]
              have hm1 := mul_lt_mul_of_pos_left hsin_abs hK_pos
              rwa [mul_one_div_cancel (ne_of_gt hK_pos)] at hm1
            have hsq1 : (K * Real.sin θ₀) ^ 2 < 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (K * Real.sin θ₀)]
            linarith
          have hcos_sq_gt : 1 / 2 < Real.cos θ₀ ^ 2 := by
            have hsq_θ : θ₀ ^ 2 < 1 / 100 := by
              rw [← sq_abs]; nlinarith [abs_nonneg θ₀]
            have hc_lo : 3 / 4 < Real.cos θ₀ := by linarith [hCos_quad θ₀]
            nlinarith
          dsimp only [t_K']
          rw [hsin_eq, hcos_eq]
          rw [show c_t * (K * Real.cos θ₀ / (1 + (K * Real.sin θ₀) ^ 2)) * Real.cos θ₀ =
              (c_t * K * Real.cos θ₀ ^ 2) / (1 + (K * Real.sin θ₀) ^ 2) by ring]
          rw [lt_div_iff₀ (by positivity)]
          nlinarith [mul_pos hc_t_pos hK_pos]
        exact ⟨ε, c_t, ρ', β', c_ψ, s_ψ, K, δ, t_K, t_K',
          hε_pos, hε_Cdn, hc_t_pos, hρ'_pos, rfl, hβ'_pos, rfl,
          hc_ψ_pos, hs_ψ_pos, hcs_sq, hsβ_lt, hK_pos, hK_large, hδ_pos, hδ_lt5,
          hCD_tK, hCD_tK', htK_deriv, htK_abs, htK'_cos_nn, htK'_abs, htK'_nearInt,
          fun θ₁ θ₂ hsin => by dsimp only [t_K]; rw [hsin],
          fun θ₁ θ₂ hsin hcos => by dsimp only [t_K']; rw [hsin, hcos]⟩

      let u_fn : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) := initCLM d
      let s_fn : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := lastCLM d
      let θ_fn : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := (2 * Real.pi : ℝ) • s_fn
      let p_fn (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
        Φ (u_fn w) + t_K (θ_fn w) • n (u_fn w)
      let p_init (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) := initCLM d (p_fn w)
      let ρ_fn (w : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := lastCLM d (p_fn w)

      have hρ_bounds : ∀ w, ρ' ≤ ρ_fn w ∧ ‖p_fn w‖ ≤ β' ∧ |ρ_fn w| ≤ β' := by
        intro w
        obtain ⟨hΦ_lo, hΦ_hi⟩ := hSlab_Φ (u_fn w)
        have ht_le : |t_K (θ_fn w)| ≤ ε := htK_abs (θ_fn w)
        have hn_last : |n (u_fn w) (Fin.last d)| ≤ 1 := by
          calc |n (u_fn w) (Fin.last d)| ≤ ‖n (u_fn w)‖ := hCoord_le_norm _ _
            _ = 1 := hn_unit _
        have hprod_le : |t_K (θ_fn w) * n (u_fn w) (Fin.last d)| ≤ ε := by
          rw [abs_mul]
          calc |t_K (θ_fn w)| * |n (u_fn w) (Fin.last d)| ≤ ε * 1 :=
              mul_le_mul ht_le hn_last (abs_nonneg _) (le_of_lt hε_pos)
            _ = ε := mul_one _
        have hρ_val : ρ_fn w = Φ (u_fn w) (Fin.last d) + t_K (θ_fn w) * n (u_fn w) (Fin.last d) := rfl
        have hρ_lo : ρ' ≤ ρ_fn w := by
          rw [hρ_val, hρ'_def]; linarith [(abs_le.mp hprod_le).1]
        have hp_norm : ‖p_fn w‖ ≤ β' := by
          dsimp only [p_fn]; rw [hβ'_def]
          calc ‖Φ (u_fn w) + t_K (θ_fn w) • n (u_fn w)‖
              ≤ ‖Φ (u_fn w)‖ + ‖t_K (θ_fn w) • n (u_fn w)‖ := norm_add_le _ _
            _ = ‖Φ (u_fn w)‖ + |t_K (θ_fn w)| * ‖n (u_fn w)‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ β + ε * 1 := add_le_add hΦ_hi (by rw [hn_unit]; linarith)
            _ = β + ε := by ring
        have hρ_abs : |ρ_fn w| ≤ β' := le_trans (hCoord_le_norm (p_fn w) (Fin.last d)) hp_norm
        exact ⟨hρ_lo, hp_norm, hρ_abs⟩

      let Y_fn (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 2)) :=
        snoc2CLM d (p_init w, (ρ_fn w * Real.cos (θ_fn w), ρ_fn w * Real.sin (θ_fn w)))
      let M_fn (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 2)) :=
        snoc2CLM d (ρ_fn w • initCLM d (n (u_fn w)),
          (ρ_fn w * lastCLM d (n (u_fn w)) * Real.cos (θ_fn w) + t_K' (θ_fn w) * Real.sin (θ_fn w),
           ρ_fn w * lastCLM d (n (u_fn w)) * Real.sin (θ_fn w) - t_K' (θ_fn w) * Real.cos (θ_fn w)))

      have hCD_p : ContDiff ℝ (⊤ : ℕ∞) p_fn :=
        (hCD_Φ.comp u_fn.contDiff).add ((hCD_tK.comp θ_fn.contDiff).smul (hCD_n.comp u_fn.contDiff))
      have hCD_pinit : ContDiff ℝ (⊤ : ℕ∞) p_init := (initCLM d).contDiff.comp hCD_p
      have hCD_ρ : ContDiff ℝ (⊤ : ℕ∞) ρ_fn := (lastCLM d).contDiff.comp hCD_p
      have hCD_cos : ContDiff ℝ (⊤ : ℕ∞) (fun w => Real.cos (θ_fn w)) := Real.contDiff_cos.comp θ_fn.contDiff
      have hCD_sin : ContDiff ℝ (⊤ : ℕ∞) (fun w => Real.sin (θ_fn w)) := Real.contDiff_sin.comp θ_fn.contDiff
      have hCD_Y : ContDiff ℝ (⊤ : ℕ∞) Y_fn :=
        (snoc2CLM d).contDiff.comp (hCD_pinit.prodMk ((hCD_ρ.mul hCD_cos).prodMk (hCD_ρ.mul hCD_sin)))
      have hCD_n_u : ContDiff ℝ (⊤ : ℕ∞) (fun w => n (u_fn w)) := hCD_n.comp u_fn.contDiff
      have hCD_M : ContDiff ℝ (⊤ : ℕ∞) M_fn :=
        (snoc2CLM d).contDiff.comp
          ((hCD_ρ.smul ((initCLM d).contDiff.comp hCD_n_u)).prodMk
            ((((hCD_ρ.mul ((lastCLM d).contDiff.comp hCD_n_u)).mul hCD_cos).add
                ((hCD_tK'.comp θ_fn.contDiff).mul hCD_sin)).prodMk
              (((hCD_ρ.mul ((lastCLM d).contDiff.comp hCD_n_u)).mul hCD_sin).sub
                ((hCD_tK'.comp θ_fn.contDiff).mul hCD_cos))))

      let e_last : EuclideanSpace ℝ (Fin (d + 2)) :=
        WithLp.toLp 2 (fun i : Fin (d + 2) => if i = Fin.last (d + 1) then 1 else 0)
      have he_last_norm : ‖e_last‖ = 1 := by
        have hsq : ‖e_last‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (Fin.last (d + 1))]
          · change ‖(if Fin.last (d + 1) = Fin.last (d + 1) then (1 : ℝ) else 0)‖ ^ 2 = 1; simp
          · intro b _ hb; change ‖(if b = Fin.last (d + 1) then (1 : ℝ) else 0)‖ ^ 2 = 0; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        nlinarith [norm_nonneg e_last]

      let Φ_next (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 2)) :=
        rot0LastCLM d c_ψ s_ψ (Y_fn w) + (β' + 2 : ℝ) • e_last
      let N_next (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 2)) :=
        rot0LastCLM d c_ψ s_ψ (M_fn w)

      have hM_norm_sq : ∀ w, ‖M_fn w‖ ^ 2 = (ρ_fn w) ^ 2 + (t_K' (θ_fn w)) ^ 2 := by
        intro w
        dsimp [M_fn]
        rw [hNormSq_snoc2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hn_sq : ‖initCLM d (n (u_fn w))‖ ^ 2 + (lastCLM d (n (u_fn w))) ^ 2 = 1 := by
          rw [← hNormSq_split, hn_unit, one_pow]
        have hsc : Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        calc ρ_fn w ^ 2 * ‖initCLM d (n (u_fn w))‖ ^ 2 +
            (ρ_fn w * lastCLM d (n (u_fn w)) * Real.cos (θ_fn w) + t_K' (θ_fn w) * Real.sin (θ_fn w)) ^ 2 +
            (ρ_fn w * lastCLM d (n (u_fn w)) * Real.sin (θ_fn w) - t_K' (θ_fn w) * Real.cos (θ_fn w)) ^ 2
          _ = ρ_fn w ^ 2 * (‖initCLM d (n (u_fn w))‖ ^ 2 +
                lastCLM d (n (u_fn w)) ^ 2 * (Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2)) +
              t_K' (θ_fn w) ^ 2 * (Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2) := by ring
          _ = ρ_fn w ^ 2 + t_K' (θ_fn w) ^ 2 := by rw [hsc, mul_one, mul_one, hn_sq, mul_one]

      have hN_inner_pos : ∀ w, 0 < inner ℝ (N_next w) (N_next w) := by
        intro w
        rw [real_inner_self_eq_norm_sq, hRot_norm d hd c_ψ s_ψ hcs_sq, hM_norm_sq]
        have hρ_lo := (hρ_bounds w).1
        nlinarith [sq_nonneg (t_K' (θ_fn w))]

      let n_next (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 2)) :=
        (Real.sqrt (inner ℝ (N_next w) (N_next w)))⁻¹ • N_next w

      have hCD_Φnext : ContDiff ℝ (⊤ : ℕ∞) Φ_next :=
        ((rot0LastCLM d c_ψ s_ψ).contDiff.comp hCD_Y).add contDiff_const
      have hCD_Nnext : ContDiff ℝ (⊤ : ℕ∞) N_next :=
        (rot0LastCLM d c_ψ s_ψ).contDiff.comp hCD_M
      have hCD_normN : ContDiff ℝ (⊤ : ℕ∞) (fun w => Real.sqrt (inner ℝ (N_next w) (N_next w))) :=
        (hCD_Nnext.inner ℝ hCD_Nnext).sqrt fun w => ne_of_gt (hN_inner_pos w)
      have hCD_nnext : ContDiff ℝ (⊤ : ℕ∞) n_next :=
        (hCD_normN.inv fun w => ne_of_gt (Real.sqrt_pos.mpr (hN_inner_pos w))).smul hCD_Nnext

      have hInit_zVec : ∀ k : Fin (d + 1) → ℤ,
          u_fn (zVec (d + 1) k) = zVec d (fun i => k (Fin.castSucc i)) := by
        intro k; ext i; rfl
      have hSin_per : ∀ w k, Real.sin (θ_fn (w + zVec (d + 1) k)) = Real.sin (θ_fn w) := by
        intro w k
        change Real.sin (2 * Real.pi * (w (Fin.last d) + (k (Fin.last d) : ℝ))) =
          Real.sin (2 * Real.pi * w (Fin.last d))
        rw [show 2 * Real.pi * (w (Fin.last d) + (k (Fin.last d) : ℝ)) =
          2 * Real.pi * w (Fin.last d) + (k (Fin.last d) : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      have hCos_per : ∀ w k, Real.cos (θ_fn (w + zVec (d + 1) k)) = Real.cos (θ_fn w) := by
        intro w k
        change Real.cos (2 * Real.pi * (w (Fin.last d) + (k (Fin.last d) : ℝ))) =
          Real.cos (2 * Real.pi * w (Fin.last d))
        rw [show 2 * Real.pi * (w (Fin.last d) + (k (Fin.last d) : ℝ)) =
          2 * Real.pi * w (Fin.last d) + (k (Fin.last d) : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      have hu_n_per : ∀ w k, n (u_fn (w + zVec (d + 1) k)) = n (u_fn w) := by
        intro w k; rw [map_add, hInit_zVec, hPer_n]
      have hp_per : ∀ w k, p_fn (w + zVec (d + 1) k) = p_fn w := by
        intro w k
        dsimp only [p_fn]
        rw [map_add, hInit_zVec, hPer_Φ, hPer_n]
        have ht_eq : t_K (θ_fn (w + zVec (d + 1) k)) = t_K (θ_fn w) :=
          htK_sin_per _ _ (hSin_per w k)
        rw [ht_eq]
      have hρ_per : ∀ w k, ρ_fn (w + zVec (d + 1) k) = ρ_fn w := by
        intro w k; dsimp only [ρ_fn]; rw [hp_per]
      have ht'_per : ∀ w k, t_K' (θ_fn (w + zVec (d + 1) k)) = t_K' (θ_fn w) :=
        fun w k => htK'_sc_per _ _ (hSin_per w k) (hCos_per w k)
      have hPer_Φnext : ∀ w k, Φ_next (w + zVec (d + 1) k) = Φ_next w := by
        intro w k
        dsimp only [Φ_next, Y_fn, p_init]
        rw [hp_per, hρ_per, hCos_per, hSin_per]
      have hPer_M : ∀ w k, M_fn (w + zVec (d + 1) k) = M_fn w := by
        intro w k
        dsimp only [M_fn]
        rw [hρ_per, hu_n_per, hCos_per, hSin_per, ht'_per]
      have hPer_nnext : ∀ w k, n_next (w + zVec (d + 1) k) = n_next w := by
        intro w k
        dsimp only [n_next, N_next]
        rw [hPer_M]

      have hSqrt_eq_norm : ∀ w, Real.sqrt (inner ℝ (N_next w) (N_next w)) = ‖N_next w‖ := by
        intro w
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      have hn_next_unit : ∀ w, ‖n_next w‖ = 1 := by
        intro w
        have hpos : 0 < ‖N_next w‖ := by
          rw [← hSqrt_eq_norm]; exact Real.sqrt_pos.mpr (hN_inner_pos w)
        dsimp only [n_next]
        rw [hSqrt_eq_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
            inv_mul_cancel₀ (ne_of_gt hpos)]

      have hY_deriv_props : ∀ w dw,
          inner ℝ (fderiv ℝ Y_fn w dw) (M_fn w) = 0 ∧
          (fderiv ℝ Y_fn w dw = 0 → dw = 0) := by
        intro w dw
        have hdΦ : HasFDerivAt (fun z => Φ (u_fn z)) ((fderiv ℝ Φ (u_fn w)).comp u_fn) w :=
          ((hCD_Φ.differentiable (by simp) (u_fn w)).hasFDerivAt).comp w u_fn.hasFDerivAt
        have hdn : HasFDerivAt (fun z => n (u_fn z)) ((fderiv ℝ n (u_fn w)).comp u_fn) w :=
          ((hCD_n.differentiable (by simp) (u_fn w)).hasFDerivAt).comp w u_fn.hasFDerivAt
        have hdt : HasFDerivAt (fun z => t_K (θ_fn z)) (t_K' (θ_fn w) • θ_fn) w :=
          (htK_deriv (θ_fn w)).comp_hasFDerivAt w θ_fn.hasFDerivAt
        have hdp := hdΦ.add (hdt.smul hdn)
        have hdp_init := (initCLM d).hasFDerivAt.comp w hdp
        have hdρ := (lastCLM d).hasFDerivAt.comp w hdp
        have hdcos : HasFDerivAt (fun z => Real.cos (θ_fn z)) ((-Real.sin (θ_fn w)) • θ_fn) w :=
          (Real.hasDerivAt_cos (θ_fn w)).comp_hasFDerivAt w θ_fn.hasFDerivAt
        have hdsin : HasFDerivAt (fun z => Real.sin (θ_fn z)) ((Real.cos (θ_fn w)) • θ_fn) w :=
          (Real.hasDerivAt_sin (θ_fn w)).comp_hasFDerivAt w θ_fn.hasFDerivAt
        have hdY : HasFDerivAt Y_fn _ w :=
          (snoc2CLM d).hasFDerivAt.comp w (hdp_init.prodMk ((hdρ.mul hdcos).prodMk (hdρ.mul hdsin)))

        let ξ : EuclideanSpace ℝ (Fin (d + 1)) :=
          fderiv ℝ Φ (u_fn w) (u_fn dw) + t_K (θ_fn w) • fderiv ℝ n (u_fn w) (u_fn dw)
        have hξ_orth0 : inner ℝ ξ (n (u_fn w)) = 0 := by
          dsimp only [ξ]
          rw [inner_add_left, real_inner_smul_left, hOrth_Φ, hn_orth]
          ring
        have hξ_orth : inner ℝ (initCLM d ξ) (initCLM d (n (u_fn w))) +
            (lastCLM d ξ) * (lastCLM d (n (u_fn w))) = 0 := by
          rw [← hInner_split d ξ (n (u_fn w)), hξ_orth0]
        have hn_sq : ‖initCLM d (n (u_fn w))‖ ^ 2 + (lastCLM d (n (u_fn w))) ^ 2 = 1 := by
          rw [← hNormSq_split, hn_unit, one_pow]
        have hdY_eval : fderiv ℝ Y_fn w dw = snoc2CLM d
            (initCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) • initCLM d (n (u_fn w)),
             ((lastCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) * lastCLM d (n (u_fn w))) * Real.cos (θ_fn w) -
                ρ_fn w * Real.sin (θ_fn w) * θ_fn dw,
              (lastCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) * lastCLM d (n (u_fn w))) * Real.sin (θ_fn w) +
                ρ_fn w * Real.cos (θ_fn w) * θ_fn dw)) := by
          rw [hdY.fderiv]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
            map_add, map_smul, smul_eq_mul, ξ]
          congr 1; ext1
          · module
          · ext1 <;> (dsimp [ρ_fn, p_fn]; ring)

        refine ⟨?_, ?_⟩
        · rw [hdY_eval]
          dsimp only [M_fn]
          rw [hInner_snoc2]
          dsimp only
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq]
          have hsc : Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
          set a := inner ℝ (initCLM d ξ) (initCLM d (n (u_fn w)))
          set b := lastCLM d ξ
          set nu_last := lastCLM d (n (u_fn w))
          have hab : a + b * nu_last = 0 := hξ_orth
          calc ρ_fn w * a + t_K' (θ_fn w) * θ_fn dw * (ρ_fn w * ‖initCLM d (n (u_fn w))‖ ^ 2) +
              ((b + t_K' (θ_fn w) * θ_fn dw * nu_last) * Real.cos (θ_fn w) -
                  ρ_fn w * Real.sin (θ_fn w) * θ_fn dw) *
                (ρ_fn w * nu_last * Real.cos (θ_fn w) + t_K' (θ_fn w) * Real.sin (θ_fn w)) +
              ((b + t_K' (θ_fn w) * θ_fn dw * nu_last) * Real.sin (θ_fn w) +
                  ρ_fn w * Real.cos (θ_fn w) * θ_fn dw) *
                (ρ_fn w * nu_last * Real.sin (θ_fn w) - t_K' (θ_fn w) * Real.cos (θ_fn w))
            _ = ρ_fn w * (a + b * nu_last * (Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2)) +
                t_K' (θ_fn w) * θ_fn dw * ρ_fn w *
                  (‖initCLM d (n (u_fn w))‖ ^ 2 +
                    nu_last ^ 2 * (Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2) -
                    (Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2)) := by ring
            _ = 0 := by rw [hsc, mul_one, mul_one, hab, hn_sq]; ring
        · intro hZero
          have hNorm0 : ‖fderiv ℝ Y_fn w dw‖ ^ 2 = 0 := by rw [hZero, norm_zero, sq, mul_zero]
          rw [hdY_eval, hNormSq_snoc2] at hNorm0
          dsimp only at hNorm0
          have hsc : Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
          have hPyth1 :
              ‖initCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) • initCLM d (n (u_fn w))‖ ^ 2 +
              ((lastCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) * lastCLM d (n (u_fn w))) * Real.cos (θ_fn w) -
                ρ_fn w * Real.sin (θ_fn w) * θ_fn dw) ^ 2 +
              ((lastCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) * lastCLM d (n (u_fn w))) * Real.sin (θ_fn w) +
                ρ_fn w * Real.cos (θ_fn w) * θ_fn dw) ^ 2 =
              ‖ξ + (t_K' (θ_fn w) * θ_fn dw) • n (u_fn w)‖ ^ 2 + (ρ_fn w * θ_fn dw) ^ 2 := by
            have hSplit_vec : ‖ξ + (t_K' (θ_fn w) * θ_fn dw) • n (u_fn w)‖ ^ 2 =
                ‖initCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) • initCLM d (n (u_fn w))‖ ^ 2 +
                (lastCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) * lastCLM d (n (u_fn w))) ^ 2 := by
              simpa [map_add, map_smul, smul_eq_mul] using
                hNormSq_split d (ξ + (t_K' (θ_fn w) * θ_fn dw) • n (u_fn w))
            rw [hSplit_vec]
            calc ‖initCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) • initCLM d (n (u_fn w))‖ ^ 2 +
                ((lastCLM d ξ + t_K' (θ_fn w) * θ_fn dw * lastCLM d (n (u_fn w))) * Real.cos (θ_fn w) -
                  ρ_fn w * Real.sin (θ_fn w) * θ_fn dw) ^ 2 +
                ((lastCLM d ξ + t_K' (θ_fn w) * θ_fn dw * lastCLM d (n (u_fn w))) * Real.sin (θ_fn w) +
                  ρ_fn w * Real.cos (θ_fn w) * θ_fn dw) ^ 2
              _ = ‖initCLM d ξ + (t_K' (θ_fn w) * θ_fn dw) • initCLM d (n (u_fn w))‖ ^ 2 +
                  (lastCLM d ξ + t_K' (θ_fn w) * θ_fn dw * lastCLM d (n (u_fn w))) ^ 2 *
                    (Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2) +
                  (ρ_fn w * θ_fn dw) ^ 2 * (Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2) := by ring
              _ = _ := by rw [hsc]; ring
          have hPyth2 : ‖ξ + (t_K' (θ_fn w) * θ_fn dw) • n (u_fn w)‖ ^ 2 =
              ‖ξ‖ ^ 2 + (t_K' (θ_fn w) * θ_fn dw) ^ 2 :=
            hOrth_pyth ξ (n (u_fn w)) (t_K' (θ_fn w) * θ_fn dw) hξ_orth0 (hn_unit (u_fn w))
          rw [hPyth1, hPyth2] at hNorm0
          have hρ_lo := (hρ_bounds w).1
          have hρdθ_zero : ρ_fn w * θ_fn dw = 0 := by
            nlinarith [sq_nonneg ‖ξ‖, sq_nonneg (t_K' (θ_fn w) * θ_fn dw)]
          have hdθ_zero : θ_fn dw = 0 :=
            (mul_eq_zero.mp hρdθ_zero).resolve_left (ne_of_gt (lt_of_lt_of_le hρ'_pos hρ_lo))
          have hξ_norm_zero : ‖ξ‖ = 0 := by
            have : ‖ξ‖ ^ 2 = 0 := by rw [hdθ_zero] at hNorm0; nlinarith
            nlinarith [norm_nonneg ξ]
          have hξ_zero : ξ = 0 := norm_eq_zero.mp hξ_norm_zero
          have hdu_le : (c_tan / 2) * ‖u_fn dw‖ ≤ ‖ξ‖ := by
            have htri : ‖fderiv ℝ Φ (u_fn w) (u_fn dw)‖ ≤
                ‖ξ‖ + ‖t_K (θ_fn w) • fderiv ℝ n (u_fn w) (u_fn dw)‖ := by
              have := norm_sub_le
                (fderiv ℝ Φ (u_fn w) (u_fn dw) + t_K (θ_fn w) • fderiv ℝ n (u_fn w) (u_fn dw))
                (t_K (θ_fn w) • fderiv ℝ n (u_fn w) (u_fn dw))
              rwa [add_sub_cancel_right] at this
            have h1 : c_tan * ‖u_fn dw‖ ≤ ‖fderiv ℝ Φ (u_fn w) (u_fn dw)‖ :=
              hTan_bound (u_fn w) (u_fn dw)
            have h2 : ‖t_K (θ_fn w) • fderiv ℝ n (u_fn w) (u_fn dw)‖ ≤ ε * (C_dn * ‖u_fn dw‖) := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (htK_abs (θ_fn w)) (hDn_bound (u_fn w) (u_fn dw))
                (norm_nonneg _) (le_of_lt hε_pos)
            have h3 : ε * C_dn * ‖u_fn dw‖ ≤ (c_tan / 2) * ‖u_fn dw‖ :=
              mul_le_mul_of_nonneg_right hε_Cdn (norm_nonneg (u_fn dw))
            linarith
          have hdu_norm_zero : ‖u_fn dw‖ = 0 := by
            rw [hξ_zero, norm_zero] at hdu_le
            exact le_antisymm (by nlinarith [hc_tan_pos]) (norm_nonneg (u_fn dw))
          have hsdw_zero : s_fn dw = 0 := by
            have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos zero_lt_two Real.pi_pos)
            exact (mul_eq_zero.mp hdθ_zero).resolve_left h2pi_ne
          have hdw_sq : ‖dw‖ ^ 2 = 0 := by
            rw [hNormSq_split d dw]
            change ‖u_fn dw‖ ^ 2 + (s_fn dw) ^ 2 = 0
            rw [hdu_norm_zero, hsdw_zero]; ring
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg dw])

      have hfderiv_Φnext : ∀ w, fderiv ℝ Φ_next w = (rot0LastCLM d c_ψ s_ψ).comp (fderiv ℝ Y_fn w) := by
        intro w
        have hdY := (hCD_Y.differentiable (by simp) w).hasFDerivAt
        exact (((rot0LastCLM d c_ψ s_ψ).hasFDerivAt.comp w hdY).add_const ((β' + 2 : ℝ) • e_last)).fderiv

      have hInj_Φnext : ∀ w, Function.Injective (fderiv ℝ Φ_next w) := by
        intro w dw₁ dw₂ hEq
        have hSub : fderiv ℝ Φ_next w (dw₁ - dw₂) = 0 := by rw [map_sub, hEq, sub_self]
        rw [hfderiv_Φnext w, ContinuousLinearMap.comp_apply] at hSub
        have hNorm0 : ‖fderiv ℝ Y_fn w (dw₁ - dw₂)‖ = 0 := by
          rw [← hRot_norm d hd c_ψ s_ψ hcs_sq, hSub, norm_zero]
        exact sub_eq_zero.mp ((hY_deriv_props w (dw₁ - dw₂)).2 (norm_eq_zero.mp hNorm0))

      have hOrth_Φnext : ∀ w dw, inner ℝ (fderiv ℝ Φ_next w dw) (n_next w) = 0 := by
        intro w dw
        rw [hfderiv_Φnext w, ContinuousLinearMap.comp_apply]
        dsimp only [n_next]
        rw [real_inner_smul_right]
        have hInner0 : inner ℝ (rot0LastCLM d c_ψ s_ψ (fderiv ℝ Y_fn w dw)) (N_next w) = 0 := by
          dsimp only [N_next]
          rw [hRot_inner d hd c_ψ s_ψ hcs_sq (fderiv ℝ Y_fn w dw) (M_fn w), (hY_deriv_props w dw).1]
        rw [hInner0, mul_zero]

      let ρ_next : ℝ := 2
      let β_next : ℝ := 2 * β' + 2
      have hY_norm_le : ∀ w, ‖Y_fn w‖ ≤ β' := by
        intro w
        have hsq : ‖Y_fn w‖ ^ 2 = ‖p_fn w‖ ^ 2 := by
          dsimp [Y_fn, p_init, ρ_fn]
          rw [hNormSq_snoc2, hNormSq_split d (p_fn w)]
          have hsc := Real.sin_sq_add_cos_sq (θ_fn w)
          calc ‖initCLM d (p_fn w)‖ ^ 2 + (lastCLM d (p_fn w) * Real.cos (θ_fn w)) ^ 2 +
              (lastCLM d (p_fn w) * Real.sin (θ_fn w)) ^ 2
            _ = ‖initCLM d (p_fn w)‖ ^ 2 + lastCLM d (p_fn w) ^ 2 *
                (Real.sin (θ_fn w) ^ 2 + Real.cos (θ_fn w) ^ 2) := by ring
            _ = _ := by rw [hsc, mul_one]
        have hp_le := (hρ_bounds w).2.1
        nlinarith [norm_nonneg (Y_fn w), norm_nonneg (p_fn w)]

      have hSlab_Φnext : ∀ w, ρ_next ≤ Φ_next w (Fin.last (d + 1)) ∧ ‖Φ_next w‖ ≤ β_next := by
        intro w
        have hRotY_norm : ‖rot0LastCLM d c_ψ s_ψ (Y_fn w)‖ ≤ β' := by
          rw [hRot_norm d hd c_ψ s_ψ hcs_sq]; exact hY_norm_le w
        have hRotY_last : |rot0LastCLM d c_ψ s_ψ (Y_fn w) (Fin.last (d + 1))| ≤ β' :=
          le_trans (hCoord_le_norm _ _) hRotY_norm
        refine ⟨?_, ?_⟩
        · have hel : e_last (Fin.last (d + 1)) = 1 := by
            change (if Fin.last (d + 1) = Fin.last (d + 1) then (1 : ℝ) else 0) = 1; simp
          change rot0LastCLM d c_ψ s_ψ (Y_fn w) (Fin.last (d + 1)) + (β' + 2) * e_last (Fin.last (d + 1)) ≥ 2
          rw [hel, mul_one]
          linarith [(abs_le.mp hRotY_last).1]
        · dsimp [Φ_next, β_next]
          calc ‖rot0LastCLM d c_ψ s_ψ (Y_fn w) + (β' + 2 : ℝ) • e_last‖
              ≤ ‖rot0LastCLM d c_ψ s_ψ (Y_fn w)‖ + ‖(β' + 2 : ℝ) • e_last‖ := norm_add_le _ _
            _ = ‖rot0LastCLM d c_ψ s_ψ (Y_fn w)‖ + (β' + 2) * ‖e_last‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]
            _ ≤ β' + (β' + 2) * 1 := by rw [he_last_norm]; linarith
            _ = 2 * β' + 2 := by ring

      let B_max : ℝ := β' + c_t * K
      have hB_max_pos : 0 < B_max := by positivity
      let α_next : ℝ := (c_ψ * α * ρ') / (2 * B_max)
      have hα_next_pos : 0 < α_next := div_pos (by positivity) (by positivity)

      have hGood_nnext : ∀ w, (initCLM d w ∈ G_d ∨ ∃ m : ℤ, |lastCLM d w - (m : ℝ)| < δ) →
          2 * α_next ≤ n_next w 0 := by
        intro w hw
        have hM0 : M_fn w 0 = ρ_fn w * (n (u_fn w) 0) := by
          dsimp only [M_fn]; rw [hSnoc2_zero d hd]
          rfl
        have hMlast : M_fn w (Fin.last (d + 1)) =
            ρ_fn w * lastCLM d (n (u_fn w)) * Real.sin (θ_fn w) - t_K' (θ_fn w) * Real.cos (θ_fn w) := by
          dsimp only [M_fn]; rw [hSnoc2_last d]
        have hN0 : N_next w 0 = c_ψ * (ρ_fn w * n (u_fn w) 0) +
            s_ψ * (t_K' (θ_fn w) * Real.cos (θ_fn w)) -
            s_ψ * (ρ_fn w * lastCLM d (n (u_fn w)) * Real.sin (θ_fn w)) := by
          have hrot0 : N_next w 0 = c_ψ * M_fn w 0 - s_ψ * M_fn w (Fin.last (d + 1)) :=
            hRot_zero d c_ψ s_ψ (M_fn w)
          rw [hrot0, hM0, hMlast]; ring
        obtain ⟨hρ_lo, _, hρ_abs⟩ := hρ_bounds w
        have hρ_pos_w : 0 < ρ_fn w := lt_of_lt_of_le hρ'_pos hρ_lo
        have hρ_le_β' : ρ_fn w ≤ β' := (abs_le.mp hρ_abs).2
        have hCross_abs : |ρ_fn w * lastCLM d (n (u_fn w)) * Real.sin (θ_fn w)| ≤ β' := by
          rw [abs_mul, abs_mul, abs_of_pos hρ_pos_w]
          have hn1 : |lastCLM d (n (u_fn w))| ≤ 1 := by
            calc |n (u_fn w) (Fin.last d)| ≤ ‖n (u_fn w)‖ := hCoord_le_norm _ _
              _ = 1 := hn_unit _
          have hs1 : |Real.sin (θ_fn w)| ≤ 1 := Real.abs_sin_le_one _
          calc ρ_fn w * |lastCLM d (n (u_fn w))| * |Real.sin (θ_fn w)|
              ≤ ρ_fn w * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hn1 (le_of_lt hρ_pos_w)) hs1
                  (abs_nonneg _) (mul_nonneg (le_of_lt hρ_pos_w) zero_le_one)
            _ ≤ β' := by linarith
        have hCross_lo : -(s_ψ * β') ≤ -(s_ψ * (ρ_fn w * lastCLM d (n (u_fn w)) * Real.sin (θ_fn w))) := by
          have := mul_le_mul_of_nonneg_left (abs_le.mp hCross_abs).2 (le_of_lt hs_ψ_pos)
          linarith
        have hN0_ge : c_ψ * α * ρ' ≤ N_next w 0 := by
          rw [hN0]
          rcases hw with hu_good | ⟨m, hm⟩
          · have hn0_ge : 2 * α ≤ n (u_fn w) 0 := hGood_n (u_fn w) hu_good
            have h1 : 2 * (c_ψ * α * ρ') ≤ c_ψ * (ρ_fn w * n (u_fn w) 0) := by
              have hp : ρ' * (2 * α) ≤ ρ_fn w * n (u_fn w) 0 :=
                mul_le_mul hρ_lo hn0_ge (by positivity) (le_of_lt hρ_pos_w)
              have hcp := mul_le_mul_of_nonneg_left hp (le_of_lt hc_ψ_pos)
              linarith
            have h2 : 0 ≤ s_ψ * (t_K' (θ_fn w) * Real.cos (θ_fn w)) :=
              mul_nonneg (le_of_lt hs_ψ_pos) (htK'_cos_nn (θ_fn w))
            have hαc_pos : 0 < c_ψ * α * ρ' := by positivity
            linarith [hsβ_lt]
          · have hn0_abs : |n (u_fn w) 0| ≤ 1 := by
              calc |n (u_fn w) 0| ≤ ‖n (u_fn w)‖ := hCoord_le_norm _ _
                _ = 1 := hn_unit _
            have h1 : -(c_ψ * β') ≤ c_ψ * (ρ_fn w * n (u_fn w) 0) := by
              have hlo1 : -1 ≤ n (u_fn w) 0 := (abs_le.mp hn0_abs).1
              have hlo2 : -ρ_fn w ≤ ρ_fn w * n (u_fn w) 0 := by nlinarith
              have hlo3 : -β' ≤ ρ_fn w * n (u_fn w) 0 := by linarith
              have hm3 := mul_le_mul_of_nonneg_left hlo3 (le_of_lt hc_ψ_pos)
              linarith
            have h2 : s_ψ * (c_t * K / 4) < s_ψ * (t_K' (θ_fn w) * Real.cos (θ_fn w)) :=
              mul_lt_mul_of_pos_left (htK'_nearInt (s_fn w) m hm) hs_ψ_pos
            linarith [hK_large]
        have hN_norm_le : ‖N_next w‖ ≤ B_max := by
          have hsq : ‖N_next w‖ ^ 2 ≤ B_max ^ 2 := by
            rw [hRot_norm d hd c_ψ s_ψ hcs_sq, hM_norm_sq]
            have ht'_le := htK'_abs (θ_fn w)
            have ht'_sq : t_K' (θ_fn w) ^ 2 ≤ (c_t * K) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (t_K' (θ_fn w))]
            have hρ_sq : ρ_fn w ^ 2 ≤ β' ^ 2 := by nlinarith
            dsimp [B_max]
            nlinarith [mul_pos hβ'_pos (mul_pos hc_t_pos hK_pos)]
          nlinarith [norm_nonneg (N_next w)]
        have hN_norm_pos : 0 < ‖N_next w‖ := by
          rw [← hSqrt_eq_norm]; exact Real.sqrt_pos.mpr (hN_inner_pos w)
        change 2 * ((c_ψ * α * ρ') / (2 * B_max)) ≤ (Real.sqrt (inner ℝ (N_next w) (N_next w)))⁻¹ * N_next w 0
        rw [hSqrt_eq_norm, show 2 * ((c_ψ * α * ρ') / (2 * B_max)) = (c_ψ * α * ρ') / B_max by ring]
        rw [inv_mul_eq_div]
        exact le_trans (div_le_div_of_nonneg_left (by positivity) hN_norm_pos hN_norm_le)
          (div_le_div_of_nonneg_right hN0_ge (le_of_lt hN_norm_pos))

      exact ⟨δ, ρ_next, β_next, α_next, Φ_next, n_next,
        ⟨hδ_pos, hδ_lt5⟩, (by dsimp [ρ_next]; norm_num), (by dsimp [ρ_next, β_next]; linarith),
        hα_next_pos, hCD_Φnext, hCD_nnext, hPer_Φnext, hPer_nnext,
        hInj_Φnext, hn_next_unit, hOrth_Φnext, hSlab_Φnext, hGood_nnext⟩

    let mkE2 : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          if i.val = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
    let u0_fn : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 * Real.pi : ℝ) • projCLM 1 0
    let Φ₁ (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
      mkE2 (Real.cos (u0_fn u), 3 + Real.sin (u0_fn u))
    let n₁ (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
      mkE2 (Real.cos (u0_fn u), Real.sin (u0_fn u))
    let G₁ : Set (EuclideanSpace ℝ (Fin 1)) :=
      {u | ∀ m : ℤ, 3 / 10 < |u 0 - (m : ℝ) - 1 / 2|}

    have hCD_Φ₁ : ContDiff ℝ (⊤ : ℕ∞) Φ₁ :=
      mkE2.contDiff.comp ((Real.contDiff_cos.comp u0_fn.contDiff).prodMk
        (contDiff_const.add (Real.contDiff_sin.comp u0_fn.contDiff)))
    have hCD_n₁ : ContDiff ℝ (⊤ : ℕ∞) n₁ :=
      mkE2.contDiff.comp ((Real.contDiff_cos.comp u0_fn.contDiff).prodMk
        (Real.contDiff_sin.comp u0_fn.contDiff))
    have hPer_Φ₁ : ∀ u k, Φ₁ (u + zVec 1 k) = Φ₁ u := by
      intro u k
      have hθ : u0_fn (u + zVec 1 k) = u0_fn u + (k 0 : ℝ) * (2 * Real.pi) := by
        change 2 * Real.pi * (u 0 + (k 0 : ℝ)) = 2 * Real.pi * u 0 + (k 0 : ℝ) * (2 * Real.pi); ring
      dsimp [Φ₁]; rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hPer_n₁ : ∀ u k, n₁ (u + zVec 1 k) = n₁ u := by
      intro u k
      have hθ : u0_fn (u + zVec 1 k) = u0_fn u + (k 0 : ℝ) * (2 * Real.pi) := by
        change 2 * Real.pi * (u 0 + (k 0 : ℝ)) = 2 * Real.pi * u 0 + (k 0 : ℝ) * (2 * Real.pi); ring
      dsimp [n₁]; rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hn₁_unit : ∀ u, ‖n₁ u‖ = 1 := by
      intro u
      have hsq : ‖n₁ u‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖Real.cos (u0_fn u)‖ ^ 2 + ‖Real.sin (u0_fn u)‖ ^ 2 = 1
        simp only [Real.norm_eq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq _
      nlinarith [norm_nonneg (n₁ u)]
    have hfderiv_Φ₁ : ∀ u v, fderiv ℝ Φ₁ u v =
        mkE2 (-Real.sin (u0_fn u) * (2 * Real.pi * v 0), Real.cos (u0_fn u) * (2 * Real.pi * v 0)) := by
      intro u v
      have hcos : HasFDerivAt (fun z => Real.cos (u0_fn z)) ((-Real.sin (u0_fn u)) • u0_fn) u :=
        (Real.hasDerivAt_cos (u0_fn u)).comp_hasFDerivAt u u0_fn.hasFDerivAt
      have hsin : HasFDerivAt (fun z => 3 + Real.sin (u0_fn z)) ((Real.cos (u0_fn u)) • u0_fn) u :=
        ((Real.hasDerivAt_sin (u0_fn u)).comp_hasFDerivAt u u0_fn.hasFDerivAt).const_add 3
      have hd : HasFDerivAt Φ₁ _ u := mkE2.hasFDerivAt.comp u (hcos.prodMk hsin)
      rw [hd.fderiv]
      rfl
    have hInj_Φ₁ : ∀ u, Function.Injective (fderiv ℝ Φ₁ u) := by
      intro u v₁ v₂ hEq
      have hSub : fderiv ℝ Φ₁ u (v₁ - v₂) = 0 := by rw [map_sub, hEq, sub_self]
      rw [hfderiv_Φ₁] at hSub
      have h0 : -Real.sin (u0_fn u) * (2 * Real.pi * (v₁ - v₂) 0) = 0 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hSub
      have h1 : Real.cos (u0_fn u) * (2 * Real.pi * (v₁ - v₂) 0) = 0 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hSub
      have hsq : (2 * Real.pi * (v₁ - v₂) 0) ^ 2 * (Real.sin (u0_fn u) ^ 2 + Real.cos (u0_fn u) ^ 2) = 0 := by
        calc (2 * Real.pi * (v₁ - v₂) 0) ^ 2 * (Real.sin (u0_fn u) ^ 2 + Real.cos (u0_fn u) ^ 2)
            = (-Real.sin (u0_fn u) * (2 * Real.pi * (v₁ - v₂) 0)) ^ 2 +
              (Real.cos (u0_fn u) * (2 * Real.pi * (v₁ - v₂) 0)) ^ 2 := by ring
          _ = 0 := by rw [h0, h1]; ring
      rw [Real.sin_sq_add_cos_sq, mul_one] at hsq
      have hprod0 : 2 * Real.pi * (v₁ - v₂) 0 = 0 := sq_eq_zero_iff.mp hsq
      have hv0 : (v₁ - v₂) 0 = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (mul_pos zero_lt_two Real.pi_pos))
      ext i; fin_cases i; exact sub_eq_zero.mp hv0
    have hOrth_Φ₁ : ∀ u v, inner ℝ (fderiv ℝ Φ₁ u v) (n₁ u) = 0 := by
      intro u v
      rw [hfderiv_Φ₁, PiLp.inner_apply, Fin.sum_univ_two]
      change inner ℝ (-Real.sin (u0_fn u) * (2 * Real.pi * v 0)) (Real.cos (u0_fn u)) +
             inner ℝ (Real.cos (u0_fn u) * (2 * Real.pi * v 0)) (Real.sin (u0_fn u)) = 0
      simp only [RCLike.inner_apply, conj_trivial]; ring
    have hSlab_Φ₁ : ∀ u, 2 ≤ Φ₁ u (Fin.last 1) ∧ ‖Φ₁ u‖ ≤ 5 := by
      intro u
      have hs_lo : -1 ≤ Real.sin (u0_fn u) := Real.neg_one_le_sin _
      have hs_hi : Real.sin (u0_fn u) ≤ 1 := Real.sin_le_one _
      have hc_abs : |Real.cos (u0_fn u)| ≤ 1 := Real.abs_cos_le_one _
      refine ⟨?_, ?_⟩
      · change 2 ≤ 3 + Real.sin (u0_fn u); linarith
      · have hsq : ‖Φ₁ u‖ ^ 2 ≤ 5 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          change ‖Real.cos (u0_fn u)‖ ^ 2 + ‖3 + Real.sin (u0_fn u)‖ ^ 2 ≤ 5 ^ 2
          simp only [Real.norm_eq_abs, sq_abs]
          have hc2 : Real.cos (u0_fn u) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (u0_fn u))]
          nlinarith
        nlinarith [norm_nonneg (Φ₁ u)]
    have hGood_n₁ : ∀ u ∈ G₁, 2 * (1 / 10 : ℝ) ≤ n₁ u 0 := by
      intro u hu
      have hu' : ∀ m : ℤ, 1 / 2 - 1 / 5 < |u 0 - (m : ℝ) - 1 / 2| := by
        intro m; have := hu m; linarith
      obtain ⟨m, hm⟩ := hAvoidMid_nearInt (u 0) (1 / 5) hu'
      let θ₀ : ℝ := 2 * Real.pi * (u 0 - (m : ℝ))
      have hcos_eq : n₁ u 0 = Real.cos θ₀ := by
        change Real.cos (2 * Real.pi * u 0) = Real.cos θ₀
        rw [show 2 * Real.pi * u 0 = θ₀ + (m : ℝ) * (2 * Real.pi) by dsimp [θ₀]; ring,
            Real.cos_add_int_mul_two_pi]
      have hθ₀_abs : |θ₀| < 1.26 := by
        dsimp [θ₀]
        rw [abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
        have hpi := Real.pi_lt_d2
        nlinarith [abs_nonneg (u 0 - (m : ℝ))]
      have hθ₀_sq : θ₀ ^ 2 < 1.26 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ₀]
      rw [hcos_eq]
      linarith [hCos_quad θ₀]

    obtain ⟨δ₁, ρ₂, β₂, α₂, Φ₂, n₂, hδ₁, hρ₂_pos, hρ₂_le, hα₂_pos,
        hCD_Φ₂, hCD_n₂, hPer_Φ₂, hPer_n₂, hInj_Φ₂, hn₂_unit, hOrth_Φ₂, hSlab_Φ₂, hGood_n₂⟩ :=
      milnorSpinStep 1 zero_lt_one Φ₁ n₁ 2 5 (1 / 10) G₁
        zero_lt_two (by norm_num) (by norm_num) hCD_Φ₁ hCD_n₁ hPer_Φ₁ hPer_n₁
        hInj_Φ₁ hn₁_unit hOrth_Φ₁ hSlab_Φ₁ hGood_n₁

    let G₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {u | initCLM 1 u ∈ G₁ ∨ ∃ m : ℤ, |lastCLM 1 u - (m : ℝ)| < δ₁}
    obtain ⟨δ₂, _, _, α₃, Φ₃, n₃, hδ₂, _, _, hα₃_pos,
        hCD_Φ₃, _, hPer_Φ₃, _, hInj_Φ₃, _, hOrth_Φ₃, _, hGood_n₃⟩ :=
      milnorSpinStep 2 zero_lt_two Φ₂ n₂ ρ₂ β₂ α₂ G₂
        hρ₂_pos hρ₂_le hα₂_pos hCD_Φ₂ hCD_n₂ hPer_Φ₂ hPer_n₂
        hInj_Φ₂ hn₂_unit hOrth_Φ₂ hSlab_Φ₂ (fun u hu => hGood_n₂ u hu)

    let π₁₂₃ : EuclideanSpace ℝ (Fin 4) →L[ℝ] R3 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          if i.val = 0 then projCLM 4 1 else if i.val = 1 then projCLM 4 2 else projCLM 4 3)
    let F_raw (x : R3) : R3 := π₁₂₃ (Φ₃ x)

    refine ⟨δ₁, δ₂, F_raw, hδ₁, hδ₂, π₁₂₃.contDiff.comp hCD_Φ₃,
      fun x k => by dsimp [F_raw]; rw [hPer_Φ₃ x k],
      fun y hy => ?_⟩
    have hn3_pos : 0 < n₃ y 0 := by
      have hy_G3 : initCLM 2 y ∈ G₂ ∨ ∃ m : ℤ, |lastCLM 2 y - (m : ℝ)| < δ₂ := by
        by_cases h0 : ∀ m : ℤ, 3 / 10 < |y 0 - (m : ℝ) - 1 / 2|
        · exact Or.inl (Or.inl h0)
        · obtain ⟨m₀, hm₀⟩ := not_forall.mp h0
          have hm₀' : |y 0 - (m₀ : ℝ) - 1 / 2| ≤ 3 / 10 := not_lt.mp hm₀
          by_cases h1 : ∀ m : ℤ, 1 / 2 - δ₁ < |y 1 - (m : ℝ) - 1 / 2|
          · exact Or.inl (Or.inr (hAvoidMid_nearInt (y 1) δ₁ h1))
          · obtain ⟨m₁, hm₁⟩ := not_forall.mp h1
            have hm₁' : |y 1 - (m₁ : ℝ) - 1 / 2| ≤ 1 / 2 - δ₁ := not_lt.mp hm₁
            have h2 : ∀ m : ℤ, 1 / 2 - δ₂ < |y 2 - (m : ℝ) - 1 / 2| := by
              intro m₂
              by_contra hle₂
              have hm₂' : |y 2 - (m₂ : ℝ) - 1 / 2| ≤ 1 / 2 - δ₂ := not_lt.mp hle₂
              apply hy
              refine ⟨![m₀, m₁, m₂], fun i => ?_⟩
              fin_cases i
              · simpa using by linarith [hm₀']
              · exact hm₁'
              · exact hm₂'
            exact Or.inr (hAvoidMid_nearInt (y 2) δ₂ h2)
      have hge := hGood_n₃ y hy_G3
      linarith
    have hfderiv_Fraw : fderiv ℝ F_raw y = π₁₂₃.comp (fderiv ℝ Φ₃ y) :=
      (π₁₂₃.hasFDerivAt.comp y ((hCD_Φ₃.differentiable (by simp) y).hasFDerivAt)).fderiv
    intro w₁ w₂ hEq
    have hSub : fderiv ℝ F_raw y (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
    rw [hfderiv_Fraw, ContinuousLinearMap.comp_apply] at hSub
    set v := fderiv ℝ Φ₃ y (w₁ - w₂)
    have hv1 : v 1 = 0 := congrArg (fun z : R3 => z 0) hSub
    have hv2 : v 2 = 0 := congrArg (fun z : R3 => z 1) hSub
    have hv3 : v 3 = 0 := congrArg (fun z : R3 => z 2) hSub
    have horth : inner ℝ v (n₃ y) = 0 := hOrth_Φ₃ y (w₁ - w₂)
    rw [PiLp.inner_apply, Fin.sum_univ_four] at horth
    simp only [RCLike.inner_apply, conj_trivial] at horth
    change n₃ y 0 * v 0 + n₃ y 1 * v 1 + n₃ y 2 * v 2 + n₃ y 3 * v 3 = 0 at horth
    rw [hv1, hv2, hv3] at horth
    have hv0 : v 0 = 0 := by nlinarith
    have hv_zero : v = 0 := by
      ext j; fin_cases j <;> [exact hv0; exact hv1; exact hv2; exact hv3]
    exact sub_eq_zero.mp (hInj_Φ₃ y (by rw [← map_zero (fderiv ℝ Φ₃ y)] at hv_zero; exact hv_zero))

  have hBlock3 : ∀ (δ₁ δ₂ : ℝ),
      δ₁ ∈ Set.Ioo (0 : ℝ) (1 / 5) →
      δ₂ ∈ Set.Ioo (0 : ℝ) (1 / 5) →
      ∀ (F_raw : R3 → R3),
        ContDiff ℝ (⊤ : ℕ∞) F_raw →
        (∀ (x : R3) (k : Fin 3 → ℤ),
          F_raw (x + WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))) = F_raw x) →
        (∀ y : R3,
          (¬ ∃ k : Fin 3 → ℤ, ∀ i : Fin 3, |y i - (k i : ℝ) - 1 / 2| ≤ 1 / 2 - (![1 / 5, δ₁, δ₂] i)) →
          Function.Injective (fderiv ℝ F_raw y)) →
        let zVec3 : (Fin 3 → ℤ) → R3 := fun k => WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))
        let δ_vec : Fin 3 → ℝ := ![1 / 5, δ₁, δ₂]
        let U_raw : Set R3 := {y : R3 | ¬ ∃ k : Fin 3 → ℤ, ∀ i : Fin 3, |y i - (k i : ℝ) - 1 / 2| ≤ 1 / 2 - δ_vec i}
        ∃ (r_lin μ : ℝ) (G_lin : R3 → R3),
          r_lin ∈ Set.Ioo (0 : ℝ) (min (1 / 16) (min δ₁ δ₂)) ∧
          μ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          Continuous G_lin ∧
          (∀ x : R3, G_lin x ∈ openCube3 1) ∧
          (∀ (x : R3) (k : Fin 3 → ℤ), G_lin (x + zVec3 k) = G_lin x) ∧
          (∀ x ∈ closedCube3 r_lin, G_lin x = μ • x) ∧
          (∀ y ∈ U_raw, ∃ φ : OpenPartialHomeomorph R3 R3,
            y ∈ φ.source ∧ (φ : R3 → R3) = G_lin) := by
    intro δ₁ δ₂ hδ₁ hδ₂ F_raw hCD_Fraw hPer_Fraw hInj_Fraw zVec3 δ_vec U_raw
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
      intro u i
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

    obtain ⟨g, hCD_g, hg_0, hg_per, hfderiv_g0, hInj_dg, hfderiv_g_per⟩ :
        ∃ g : R3 → R3,
          ContDiff ℝ (⊤ : ℕ∞) g ∧ g 0 = 0 ∧
          (∀ (x : R3) (k : Fin 3 → ℤ), g (x + zVec3 k) = g x) ∧
          fderiv ℝ g 0 = ContinuousLinearMap.id ℝ R3 ∧
          (∀ x ∈ U_raw, Function.Injective (fderiv ℝ g x)) ∧
          (∀ (x : R3) (k : Fin 3 → ℤ), fderiv ℝ g (x + zVec3 k) = fderiv ℝ g x) := by
      have h0_Uraw : (0 : R3) ∈ U_raw := by
        rintro ⟨k, hk⟩
        have hk0 := hk 0
        change |(0 : ℝ) - (k 0 : ℝ) - 1 / 2| ≤ 1 / 2 - 1 / 5 at hk0
        rcases abs_le.mp hk0 with ⟨h1, h2⟩
        have hlo : (-1 : ℝ) < (k 0 : ℝ) := by linarith
        have hhi : (k 0 : ℝ) < (0 : ℝ) := by linarith
        have hz1 : (-1 : ℤ) < k 0 := by exact_mod_cast hlo
        have hz2 : k 0 < (0 : ℤ) := by exact_mod_cast hhi
        omega
      let L₀ : R3 →L[ℝ] R3 := fderiv ℝ F_raw 0
      have hInj_L₀ : Function.Injective L₀ := hInj_Fraw 0 h0_Uraw
      let e₀ : R3 ≃L[ℝ] R3 := (LinearEquiv.ofInjectiveEndo L₀.toLinearMap hInj_L₀).toContinuousLinearEquiv
      have he₀_apply : ∀ v : R3, e₀ v = L₀ v := fun _ => rfl
      let g : R3 → R3 := fun x => e₀.symm (F_raw x - F_raw 0)
      have hCD_g : ContDiff ℝ (⊤ : ℕ∞) g := e₀.symm.contDiff.comp (hCD_Fraw.sub contDiff_const)
      have hg_0 : g 0 = 0 := by simp [g]
      have hg_per : ∀ (x : R3) (k : Fin 3 → ℤ), g (x + zVec3 k) = g x := by
        intro x k; dsimp [g]; rw [hPer_Fraw]
      have hHasFDeriv_g : ∀ x : R3, HasFDerivAt g (e₀.symm.toContinuousLinearMap.comp (fderiv ℝ F_raw x)) x :=
        fun x => e₀.symm.toContinuousLinearMap.hasFDerivAt.comp x
          (((hCD_Fraw.differentiable (by simp)) x).hasFDerivAt.sub_const (F_raw 0))
      have hfderiv_g : ∀ x : R3, fderiv ℝ g x = e₀.symm.toContinuousLinearMap.comp (fderiv ℝ F_raw x) :=
        fun x => (hHasFDeriv_g x).fderiv
      have hfderiv_g0 : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ R3 := by
        rw [hfderiv_g 0]
        refine ContinuousLinearMap.ext fun v => ?_
        change e₀.symm (L₀ v) = v
        rw [← he₀_apply v, e₀.symm_apply_apply]
      have hInj_dg : ∀ x ∈ U_raw, Function.Injective (fderiv ℝ g x) := by
        intro x hx
        rw [hfderiv_g x]
        exact e₀.symm.injective.comp (hInj_Fraw x hx)
      have hfderiv_g_per : ∀ (x : R3) (k : Fin 3 → ℤ), fderiv ℝ g (x + zVec3 k) = fderiv ℝ g x := by
        intro x k
        have hc := (hHasFDeriv_g (x + zVec3 k)).comp x ((hasFDerivAt_id x).add_const (zVec3 k))
        have hEq : (g ∘ fun u => id u + zVec3 k) = g := funext fun u => hg_per u k
        rw [hEq] at hc
        simpa [hfderiv_g] using hc.fderiv.symm
      exact ⟨g, hCD_g, hg_0, hg_per, hfderiv_g0, hInj_dg, hfderiv_g_per⟩

    let h : R3 → R3 := fun u => u - g u
    have hCD_h : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_id.sub hCD_g
    have hh_0 : h 0 = 0 := by simp [h, hg_0]
    have hHasFDeriv_h : ∀ u : R3, HasFDerivAt h (ContinuousLinearMap.id ℝ R3 - fderiv ℝ g u) u :=
      fun u => (hasFDerivAt_id u).sub ((hCD_g.differentiable (by simp) u).hasFDerivAt)
    have hfderiv_h : ∀ u : R3, fderiv ℝ h u = ContinuousLinearMap.id ℝ R3 - fderiv ℝ g u :=
      fun u => (hHasFDeriv_h u).fderiv
    have hfderiv_h0 : fderiv ℝ h 0 = 0 := by rw [hfderiv_h 0, hfderiv_g0, sub_self]
    have hCont_Dh : Continuous (fderiv ℝ h) := hCD_h.continuous_fderiv (by simp)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ :=
      Metric.continuousAt_iff.mp hCont_Dh.continuousAt (1 / 10) (by norm_num)

    let r₀ : ℝ := min (ρ₀ / 4) (min (1 / 24) (min (δ₁ / 2) (δ₂ / 2)))
    have hr₀_pos : 0 < r₀ :=
      lt_min (by linarith) (lt_min (by norm_num) (lt_min (by linarith [hδ₁.1]) (by linarith [hδ₂.1])))
    have hr₀_le_ρ4 : r₀ ≤ ρ₀ / 4 := min_le_left _ _
    have hr₀_le_24 : r₀ ≤ 1 / 24 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr₀_le_d1 : r₀ ≤ δ₁ / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr₀_le_d2 : r₀ ≤ δ₂ / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

    let r_lin : ℝ := r₀ / 2
    have hr_lin_mem : r_lin ∈ Set.Ioo (0 : ℝ) (min (1 / 16) (min δ₁ δ₂)) := by
      refine ⟨by dsimp [r_lin]; linarith, lt_min ?_ (lt_min ?_ ?_)⟩
      · dsimp [r_lin]; linarith
      · dsimp [r_lin]; linarith [hδ₁.1]
      · dsimp [r_lin]; linarith [hδ₂.1]

    have hDh_le : ∀ u : R3, ‖u‖ ≤ 3 * r₀ → ‖fderiv ℝ h u‖ ≤ 1 / 10 := by
      intro u hu
      have hdist : dist u 0 < ρ₀ := by
        rw [dist_zero_right]; linarith
      have hlt := hρ₀_ball hdist
      rw [hfderiv_h0, dist_zero_right] at hlt
      exact le_of_lt hlt

    have hh_norm_le : ∀ u : R3, ‖u‖ ≤ 3 * r₀ → ‖h u‖ ≤ (1 / 10) * ‖u‖ := by
      intro u hu
      let B₃ := Metric.closedBall (0 : R3) (3 * r₀)
      have hu_mem : u ∈ B₃ := by rwa [Metric.mem_closedBall, dist_zero_right]
      have h0_mem : (0 : R3) ∈ B₃ := by
        rw [Metric.mem_closedBall, dist_self]; linarith
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := h) (f' := fun z => ContinuousLinearMap.id ℝ R3 - fderiv ℝ g z)
        (C := 1 / 10) (s := B₃) (x := 0) (y := u)
        (fun z _ => (hHasFDeriv_h z).hasFDerivWithinAt)
        (fun z hz => by
          rw [← hfderiv_h z]
          exact hDh_le z (by rwa [Metric.mem_closedBall, dist_zero_right] at hz))
        (convex_closedBall (0 : R3) (3 * r₀)) h0_mem hu_mem
      simpa [hh_0] using hmvt

    obtain ⟨χ, χ', hχ_hasDeriv, hCont_χ, hCont_χ', hχ_bounds, hχ_eq1, hχ_eq0⟩ :
        ∃ χ χ' : ℝ → ℝ,
          (∀ s : ℝ, HasDerivAt χ (χ' s) s) ∧
          Continuous χ ∧ Continuous χ' ∧
          (∀ s : ℝ, 0 ≤ χ s ∧ χ s ≤ 1 ∧ |χ' s| ≤ 1 / 2) ∧
          (∀ s : ℝ, s ≤ 1 → χ s = 1) ∧
          (∀ s : ℝ, 4 < s → χ s = 0 ∧ χ' s = 0) := by
      let P_cub (s : ℝ) : ℝ := ((4 - s) ^ 2 * (2 * s + 1)) / 27
      let P_deriv (s : ℝ) : ℝ := (2 * (s - 1) * (s - 4)) / 9
      let χ (s : ℝ) : ℝ := if s ≤ 1 then 1 else if s ≤ 4 then P_cub s else 0
      let χ' (s : ℝ) : ℝ := if s ≤ 1 then 0 else if s ≤ 4 then P_deriv s else 0

      have hP_hasDeriv : ∀ s : ℝ, HasDerivAt P_cub (P_deriv s) s := by
        intro s
        have hEq : P_cub = fun t : ℝ => (2 / 27 : ℝ) * t ^ 3 - (5 / 9 : ℝ) * t ^ 2 + (8 / 9 : ℝ) * t + 16 / 27 := by
          funext t; dsimp [P_cub]; ring
        rw [hEq]
        have hd1 : HasDerivAt (fun t : ℝ => (2 / 27 : ℝ) * t ^ 3) ((2 / 27 : ℝ) * (3 * s ^ 2)) s :=
          (hasDerivAt_pow 3 s).const_mul (2 / 27 : ℝ)
        have hd2 : HasDerivAt (fun t : ℝ => (5 / 9 : ℝ) * t ^ 2) ((5 / 9 : ℝ) * (2 * s ^ 1)) s :=
          (hasDerivAt_pow 2 s).const_mul (5 / 9 : ℝ)
        have hd3 : HasDerivAt (fun t : ℝ => (8 / 9 : ℝ) * t) ((8 / 9 : ℝ) * 1) s :=
          (hasDerivAt_id s).const_mul (8 / 9 : ℝ)
        convert ((hd1.sub hd2).add hd3).add_const (16 / 27 : ℝ) using 1
        dsimp [P_deriv]; ring

      have hχ_hasDeriv : ∀ s : ℝ, HasDerivAt χ (χ' s) s := by
        intro s
        rcases lt_trichotomy s 1 with hs_lt1 | rfl | hs_gt1
        · have hNhds : {t : ℝ | t < 1} ∈ nhds s := (isOpen_lt continuous_id continuous_const).mem_nhds hs_lt1
          have hEq : χ =ᶠ[nhds s] fun _ => (1 : ℝ) := by
            filter_upwards [hNhds] with t ht
            simp only [χ, le_of_lt ht, ↓reduceIte]
          have hd0 : χ' s = 0 := by simp only [χ', le_of_lt hs_lt1, ↓reduceIte]
          rw [hd0]
          exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hEq
        · rw [show χ' 1 = 0 by simp only [χ', le_rfl, ↓reduceIte], ← hasDerivWithinAt_univ,
              ← Set.Iic_union_Ici (a := (1 : ℝ))]
          refine HasDerivWithinAt.union ?_ ?_
          · refine (hasDerivWithinAt_const (1 : ℝ) (Set.Iic (1 : ℝ)) (1 : ℝ)).congr
              (fun t ht => by simp only [χ, show t ≤ 1 from ht, ↓reduceIte])
              (by simp only [χ, le_rfl, ↓reduceIte])
          · have hP1 : HasDerivWithinAt P_cub 0 (Set.Ici 1) 1 := by
              simpa [P_deriv] using (hP_hasDeriv 1).hasDerivWithinAt
            have hMem : Set.Ico (1 : ℝ) 4 ∈ nhdsWithin (1 : ℝ) (Set.Ici 1) :=
              Filter.inter_mem self_mem_nhdsWithin
                (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds (by norm_num)))
            refine hP1.congr_of_eventuallyEq ?_ (by dsimp [χ, P_cub]; norm_num)
            filter_upwards [hMem] with t ht
            rcases eq_or_lt_of_le ht.1 with rfl | hgt
            · dsimp [χ, P_cub]; norm_num
            · simp only [χ, not_le.mpr hgt, le_of_lt ht.2, ↓reduceIte]
        · rcases lt_trichotomy s 4 with hs_lt4 | rfl | hs_gt4
          · have hNhds : {t : ℝ | 1 < t ∧ t < 4} ∈ nhds s :=
              ((isOpen_lt continuous_const continuous_id).inter
                (isOpen_lt continuous_id continuous_const)).mem_nhds ⟨hs_gt1, hs_lt4⟩
            have hEq : χ =ᶠ[nhds s] P_cub := by
              filter_upwards [hNhds] with t ht
              simp only [χ, not_le.mpr ht.1, le_of_lt ht.2, ↓reduceIte]
            have hd_eq : χ' s = P_deriv s := by simp only [χ', not_le.mpr hs_gt1, le_of_lt hs_lt4, ↓reduceIte]
            rw [hd_eq]
            exact (hP_hasDeriv s).congr_of_eventuallyEq hEq
          · rw [show χ' 4 = 0 by dsimp [χ', P_deriv]; norm_num, ← hasDerivWithinAt_univ,
                ← Set.Iic_union_Ici (a := (4 : ℝ))]
            refine HasDerivWithinAt.union ?_ ?_
            · have hP4 : HasDerivWithinAt P_cub 0 (Set.Iic 4) 4 := by
                simpa [P_deriv] using (hP_hasDeriv 4).hasDerivWithinAt
              have hMem : Set.Ioc (1 : ℝ) 4 ∈ nhdsWithin (4 : ℝ) (Set.Iic 4) :=
                Filter.inter_mem
                  (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds (by norm_num)))
                  self_mem_nhdsWithin
              refine hP4.congr_of_eventuallyEq ?_ (by dsimp [χ, P_cub]; norm_num)
              filter_upwards [hMem] with t ht
              simp only [χ, not_le.mpr ht.1, ht.2, ↓reduceIte]
            · refine (hasDerivWithinAt_const (4 : ℝ) (Set.Ici (4 : ℝ)) (0 : ℝ)).congr
                (fun t ht => ?_) (by dsimp [χ, P_cub]; norm_num)
              rcases eq_or_lt_of_le (show 4 ≤ t from ht) with rfl | hgt
              · dsimp [χ, P_cub]; norm_num
              · simp only [χ, show ¬ t ≤ 1 by linarith, not_le.mpr hgt, ↓reduceIte]
          · have hNhds : {t : ℝ | 4 < t} ∈ nhds s := (isOpen_lt continuous_const continuous_id).mem_nhds hs_gt4
            have hEq : χ =ᶠ[nhds s] fun _ => (0 : ℝ) := by
              filter_upwards [hNhds] with t ht
              simp only [χ, show ¬ t ≤ 1 by linarith, not_le.mpr ht, ↓reduceIte]
            have hd0 : χ' s = 0 := by simp only [χ', show ¬ s ≤ 1 by linarith, not_le.mpr hs_gt4, ↓reduceIte]
            rw [hd0]
            exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hEq

      have hCont_χ : Continuous χ :=
        continuous_iff_continuousAt.mpr fun s => (hχ_hasDeriv s).continuousAt
      have hCont_χ' : Continuous χ' := by
        have h14 : ContinuousOn χ' (Set.Iic 4) := by
          have hEq : Set.Iic (4 : ℝ) = Set.Iic 1 ∪ Set.Icc 1 4 := by
            ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
            exact ⟨fun h => le_or_gt s 1 |>.imp id fun hgt => ⟨le_of_lt hgt, h⟩,
              fun h => h.elim (fun h1 => by linarith) And.right⟩
          rw [hEq]
          refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc
          · exact (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).continuousOn.congr
              fun s hs => by simp only [χ', show s ≤ 1 from hs, ↓reduceIte]
          · have hCP : Continuous P_deriv := by
              dsimp [P_deriv]
              exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul
                (continuous_id.sub continuous_const)).div_const 9
            refine hCP.continuousOn.congr fun s hs => ?_
            rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · dsimp [χ', P_deriv]; norm_num
            · simp only [χ', not_le.mpr hgt, hs.2, ↓reduceIte]
        rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (4 : ℝ))]
        refine ContinuousOn.union_of_isClosed h14 ?_ isClosed_Iic isClosed_Ici
        refine (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).continuousOn.congr fun s hs => ?_
        rcases eq_or_lt_of_le (show 4 ≤ s from hs) with rfl | hgt
        · dsimp [χ', P_deriv]; norm_num
        · simp only [χ', show ¬ s ≤ 1 by linarith, not_le.mpr hgt, ↓reduceIte]

      have hχ_bounds : ∀ s : ℝ, 0 ≤ χ s ∧ χ s ≤ 1 ∧ |χ' s| ≤ 1 / 2 := by
        intro s
        by_cases h1 : s ≤ 1
        · simp only [χ, χ', h1, ↓reduceIte, abs_zero]; norm_num
        · have h1' : 1 < s := not_le.mp h1
          by_cases h4 : s ≤ 4
          · simp only [χ, χ', h1, h4, ↓reduceIte]
            have hP_nn : 0 ≤ P_cub s := by
              dsimp [P_cub]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
            have hP_le1 : P_cub s ≤ 1 := by
              have h1sub : 1 - P_cub s = ((s - 1) ^ 2 * (11 - 2 * s)) / 27 := by dsimp [P_cub]; ring
              have hnn : 0 ≤ 1 - P_cub s := by
                rw [h1sub]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
              linarith
            have hPd_abs : |P_deriv s| ≤ 1 / 2 := by
              dsimp [P_deriv]
              rw [abs_le]
              constructor <;> nlinarith [sq_nonneg (2 * s - 5)]
            exact ⟨hP_nn, hP_le1, hPd_abs⟩
          · simp only [χ, χ', h1, h4, ↓reduceIte, abs_zero]; norm_num

      exact ⟨χ, χ', hχ_hasDeriv, hCont_χ, hCont_χ', hχ_bounds,
        fun s hs => if_pos hs,
        fun s hs => by
          have h1 : ¬ s ≤ 1 := by linarith
          have h4 : ¬ s ≤ 4 := not_le.mpr hs
          exact ⟨by dsimp only [χ]; rw [if_neg h1, if_neg h4],
                 by dsimp only [χ']; rw [if_neg h1, if_neg h4]⟩⟩

    let sqScaled (u : R3) : ℝ := ‖u‖ ^ 2 / r₀ ^ 2
    have hr₀_sq_pos : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀_pos
    have hr₀_sq_ne : r₀ ^ 2 ≠ 0 := ne_of_gt hr₀_sq_pos
    let dSqScaled (u : R3) : R3 →L[ℝ] ℝ :=
      (2 / r₀ ^ 2 : ℝ) • (innerSL ℝ u)
    have hHasFDeriv_sq : ∀ u : R3, HasFDerivAt sqScaled (dSqScaled u) u := by
      intro u
      have hEq : sqScaled = fun z : R3 => (1 / r₀ ^ 2 : ℝ) * inner ℝ z z := by
        funext z; dsimp [sqScaled]; rw [real_inner_self_eq_norm_sq]; ring
      rw [hEq]
      have hIn := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
      have hMul := hIn.const_mul (1 / r₀ ^ 2 : ℝ)
      refine hMul.congr_fderiv ?_
      ext v
      simp only [smul_apply, dSqScaled, innerSL_apply_apply, smul_eq_mul]
      change (1 / r₀ ^ 2) * (inner ℝ u v + inner ℝ v u) = (2 / r₀ ^ 2) * inner ℝ u v
      rw [real_inner_comm v u]; ring

    let G₀ (u : R3) : R3 := g u + χ (sqScaled u) • h u
    let D_G₀ (u : R3) : R3 →L[ℝ] R3 :=
      fderiv ℝ g u + χ (sqScaled u) • fderiv ℝ h u +
        (χ' (sqScaled u) • dSqScaled u).smulRight (h u)
    have hHasFDeriv_G₀ : ∀ u : R3, HasFDerivAt G₀ (D_G₀ u) u := by
      intro u
      have hχ_comp : HasFDerivAt (fun z => χ (sqScaled z)) (χ' (sqScaled u) • dSqScaled u) u :=
        (hχ_hasDeriv (sqScaled u)).comp_hasFDerivAt u (hHasFDeriv_sq u)
      have hDh_u : HasFDerivAt h (fderiv ℝ h u) u := by rw [hfderiv_h u]; exact hHasFDeriv_h u
      have hSmul := hχ_comp.smul hDh_u
      exact ((hCD_g.differentiable (by simp) u).hasFDerivAt.add hSmul).congr_fderiv (by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [D_G₀, add_assoc])

    have hCont_DG₀ : Continuous D_G₀ := by
      have hCont_sq : Continuous sqScaled := (continuous_norm.pow 2).div_const (r₀ ^ 2)
      have hCont_dSq : Continuous dSqScaled :=
        (continuous_const : Continuous fun _ : R3 => (2 / r₀ ^ 2 : ℝ)).smul
          (innerSL ℝ (E := R3)).continuous
      have hTerm1 : Continuous (fun u => fderiv ℝ g u) := hCD_g.continuous_fderiv (by simp)
      have hTerm2 : Continuous (fun u => χ (sqScaled u) • fderiv ℝ h u) :=
        (hCont_χ.comp hCont_sq).smul hCont_Dh
      have hBil : IsBoundedBilinearMap ℝ
          (fun p : (R3 →L[ℝ] ℝ) × R3 => p.1.smulRight p.2) :=
        ContinuousLinearMap.smulRightL ℝ R3 R3 |>.isBoundedBilinearMap
      have hTerm3 : Continuous (fun u => (χ' (sqScaled u) • dSqScaled u).smulRight (h u)) :=
        hBil.continuous.comp (((hCont_χ'.comp hCont_sq).smul hCont_dSq).prodMk hCD_h.continuous)
      exact (hTerm1.add hTerm2).add hTerm3

    let kNear (x : R3) : Fin 3 → ℤ := fun i => Int.floor (x i + 1 / 2)
    let uNear (x : R3) : R3 := x - zVec3 (kNear x)
    let G_tilde (x : R3) : R3 := g x + χ (sqScaled (uNear x)) • h (uNear x)
    let D_G (x : R3) : R3 →L[ℝ] R3 :=
      fderiv ℝ g x + χ (sqScaled (uNear x)) • fderiv ℝ h (uNear x) +
        (χ' (sqScaled (uNear x)) • dSqScaled (uNear x)).smulRight (h (uNear x))

    have huNear_per : ∀ (x : R3) (k : Fin 3 → ℤ), uNear (x + zVec3 k) = uNear x := by
      intro x k
      have hkNear : kNear (x + zVec3 k) = fun i => kNear x i + k i := by
        funext i
        dsimp [kNear, zVec3]
        have hadd : x i + (k i : ℝ) + 1 / 2 = (x i + 1 / 2) + (k i : ℝ) := by ring
        rw [hadd, Int.floor_add_intCast]
      ext i
      dsimp [uNear, zVec3]
      rw [hkNear]; push_cast; ring

    have hGtilde_per : ∀ (x : R3) (k : Fin 3 → ℤ), G_tilde (x + zVec3 k) = G_tilde x := by
      intro x k; dsimp [G_tilde]; rw [hg_per, huNear_per]

    have hLocal_near : ∀ (k : Fin 3 → ℤ) (x : R3), ‖x - zVec3 k‖ < 1 / 3 →
        uNear x = x - zVec3 k ∧ G_tilde x = G₀ (x - zVec3 k) ∧ D_G x = D_G₀ (x - zVec3 k) := by
      intro k x hx
      have hk_eq : kNear x = k := by
        funext i
        have hxi : |x i - (k i : ℝ)| < 1 / 3 :=
          lt_of_le_of_lt (hCoord_le_norm (x - zVec3 k) i) hx
        rcases abs_lt.mp hxi with ⟨hlo, hhi⟩
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      have hu_eq : uNear x = x - zVec3 k := by dsimp [uNear]; rw [hk_eq]
      have hg_eq : g x = g (x - zVec3 k) := by
        have := hg_per (x - zVec3 k) k; rwa [sub_add_cancel] at this
      have hdg_eq : fderiv ℝ g x = fderiv ℝ g (x - zVec3 k) := by
        have := hfderiv_g_per (x - zVec3 k) k; rwa [sub_add_cancel] at this
      refine ⟨hu_eq, ?_, ?_⟩
      · dsimp [G_tilde, G₀]; rw [hg_eq, hu_eq]
      · dsimp [D_G, D_G₀]; rw [hdg_eq, hu_eq]

    have hLocal_far : ∀ x : R3, 2 * r₀ < ‖uNear x‖ →
        G_tilde x = g x ∧ D_G x = fderiv ℝ g x := by
      intro x hx
      have hgt4 : 4 < sqScaled (uNear x) := by
        dsimp [sqScaled]
        rw [lt_div_iff₀ hr₀_sq_pos]
        nlinarith [norm_nonneg (uNear x)]
      obtain ⟨hχ0, hχ'0⟩ := hχ_eq0 (sqScaled (uNear x)) hgt4
      refine ⟨by dsimp only [G_tilde]; rw [hχ0, zero_smul, add_zero], ?_⟩
      refine ContinuousLinearMap.ext fun v => ?_
      dsimp only [D_G]
      rw [hχ0, hχ'0]
      simp only [zero_smul, add_zero, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.zero_apply]

    have hHasFDeriv_Gtilde : ∀ x₀ : R3, HasFDerivAt G_tilde (D_G x₀) x₀ ∧ ContinuousAt D_G x₀ := by
      intro x₀
      by_cases hNear : ∃ k : Fin 3 → ℤ, ‖x₀ - zVec3 k‖ < 1 / 3
      · obtain ⟨k, hk⟩ := hNear
        have hNhds : Metric.ball (zVec3 k) (1 / 3) ∈ nhds x₀ :=
          Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm])
        have hEqG : G_tilde =ᶠ[nhds x₀] fun x => G₀ (x - zVec3 k) := by
          filter_upwards [hNhds] with x hx
          rw [Metric.mem_ball, dist_eq_norm] at hx
          exact (hLocal_near k x hx).2.1
        have hEqDG : D_G =ᶠ[nhds x₀] fun x => D_G₀ (x - zVec3 k) := by
          filter_upwards [hNhds] with x hx
          rw [Metric.mem_ball, dist_eq_norm] at hx
          exact (hLocal_near k x hx).2.2
        have hDeriv0 : HasFDerivAt (fun x => G₀ (x - zVec3 k)) (D_G₀ (x₀ - zVec3 k)) x₀ := by
          have hc := (hHasFDeriv_G₀ (x₀ - zVec3 k)).comp x₀ ((hasFDerivAt_id x₀).sub_const (zVec3 k))
          exact hc.congr_fderiv (ContinuousLinearMap.comp_id _)
        refine ⟨?_, ?_⟩
        · rw [(hLocal_near k x₀ hk).2.2]
          exact hDeriv0.congr_of_eventuallyEq hEqG
        · exact (hCont_DG₀.comp (continuous_id.sub continuous_const)).continuousAt.congr_of_eventuallyEq hEqDG
      · have hFar_all : ∀ k : Fin 3 → ℤ, 1 / 3 ≤ ‖x₀ - zVec3 k‖ := fun k =>
          not_lt.mp fun hlt => hNear ⟨k, hlt⟩
        have hNhds : Metric.ball x₀ (1 / 12) ∈ nhds x₀ := Metric.ball_mem_nhds x₀ (by norm_num)
        have hBall_far : ∀ x ∈ Metric.ball x₀ (1 / 12), 2 * r₀ < ‖uNear x‖ := by
          intro x hx
          rw [Metric.mem_ball, dist_eq_norm] at hx
          have h1 := hFar_all (kNear x)
          have htri : ‖x₀ - zVec3 (kNear x)‖ ≤ ‖x₀ - x‖ + ‖x - zVec3 (kNear x)‖ :=
            norm_sub_le_norm_sub_add_norm_sub x₀ x (zVec3 (kNear x))
          rw [norm_sub_rev x₀ x] at htri
          change 2 * r₀ < ‖x - zVec3 (kNear x)‖
          linarith
        have hEqG : G_tilde =ᶠ[nhds x₀] g := by
          filter_upwards [hNhds] with x hx; exact (hLocal_far x (hBall_far x hx)).1
        have hEqDG : D_G =ᶠ[nhds x₀] fderiv ℝ g := by
          filter_upwards [hNhds] with x hx; exact (hLocal_far x (hBall_far x hx)).2
        have hx₀_ball : x₀ ∈ Metric.ball x₀ (1 / 12) := Metric.mem_ball_self (by norm_num)
        refine ⟨?_, ?_⟩
        · rw [(hLocal_far x₀ (hBall_far x₀ hx₀_ball)).2]
          exact ((hCD_g.differentiable (by simp) x₀).hasFDerivAt).congr_of_eventuallyEq hEqG
        · exact (hCD_g.continuous_fderiv (by simp)).continuousAt.congr_of_eventuallyEq hEqDG

    have hCont_Gtilde : Continuous G_tilde :=
      continuous_iff_continuousAt.mpr fun x => (hHasFDeriv_Gtilde x).1.continuousAt

    have hInj_DG : ∀ y ∈ U_raw, Function.Injective (D_G y) := by
      intro y hy
      by_cases hu_le : ‖uNear y‖ ≤ 2 * r₀
      · set u := uNear y
        have hu_3 : ‖u‖ ≤ 3 * r₀ := by linarith
        have hd_g_eq : fderiv ℝ g y = fderiv ℝ g u := by
          have := hfderiv_g_per u (kNear y)
          dsimp [u, uNear] at this
          rwa [sub_add_cancel] at this
        intro v₁ v₂ hv_eq
        suffices hv0 : ∀ v : R3, D_G y v = 0 → v = 0 by
          have hsub : D_G y (v₁ - v₂) = 0 := by rw [map_sub, hv_eq, sub_self]
          exact sub_eq_zero.mp (hv0 (v₁ - v₂) hsub)
        intro v hv0
        have hDiff : D_G y v - v =
            (χ (sqScaled u) - 1) • (fderiv ℝ h u v) +
              (χ' (sqScaled u) * ((2 / r₀ ^ 2) * inner ℝ u v)) • h u := by
          dsimp [D_G, dSqScaled]
          rw [hd_g_eq, hfderiv_h u]
          simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
          module
        obtain ⟨hχ_nn, hχ_le1, hχ'_le⟩ := hχ_bounds (sqScaled u)
        have hTerm1 : ‖(χ (sqScaled u) - 1) • (fderiv ℝ h u v)‖ ≤ (1 / 10) * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have habs : |χ (sqScaled u) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hfv : ‖fderiv ℝ h u v‖ ≤ (1 / 10) * ‖v‖ :=
            le_trans ((fderiv ℝ h u).le_opNorm v) (mul_le_mul_of_nonneg_right (hDh_le u hu_3) (norm_nonneg v))
          calc |χ (sqScaled u) - 1| * ‖fderiv ℝ h u v‖
              ≤ 1 * ((1 / 10) * ‖v‖) := mul_le_mul habs hfv (norm_nonneg _) zero_le_one
            _ = (1 / 10) * ‖v‖ := one_mul _
        have hTerm2 : ‖(χ' (sqScaled u) * ((2 / r₀ ^ 2) * inner ℝ u v)) • h u‖ ≤ (4 / 10) * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_two hr₀_sq_pos)]
          have hin : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
          have hhu : ‖h u‖ ≤ (1 / 10) * ‖u‖ := hh_norm_le u hu_3
          have hprod1 : |χ' (sqScaled u)| * ((2 / r₀ ^ 2) * |inner ℝ u v|) ≤
              (1 / 2) * ((2 / r₀ ^ 2) * (‖u‖ * ‖v‖)) :=
            mul_le_mul hχ'_le
              (mul_le_mul_of_nonneg_left hin (le_of_lt (div_pos zero_lt_two hr₀_sq_pos)))
              (mul_nonneg (le_of_lt (div_pos zero_lt_two hr₀_sq_pos)) (abs_nonneg _))
              (by norm_num)
          calc |χ' (sqScaled u)| * ((2 / r₀ ^ 2) * |inner ℝ u v|) * ‖h u‖
              ≤ ((1 / 2) * ((2 / r₀ ^ 2) * (‖u‖ * ‖v‖))) * ((1 / 10) * ‖u‖) :=
                mul_le_mul hprod1 hhu (norm_nonneg _)
                  (mul_nonneg (by norm_num) (mul_nonneg (le_of_lt (div_pos zero_lt_two hr₀_sq_pos))
                    (mul_nonneg (norm_nonneg u) (norm_nonneg v))))
            _ = (‖u‖ ^ 2 / r₀ ^ 2) * ((1 / 10) * ‖v‖) := by ring
            _ ≤ 4 * ((1 / 10) * ‖v‖) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (norm_nonneg v))
                rw [div_le_iff₀ hr₀_sq_pos]
                nlinarith [norm_nonneg u]
            _ = (4 / 10) * ‖v‖ := by ring
        have hNorm_v : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
          calc ‖v‖ = ‖D_G y v - v‖ := by rw [hv0, zero_sub, norm_neg]
            _ ≤ ‖(χ (sqScaled u) - 1) • (fderiv ℝ h u v)‖ +
                ‖(χ' (sqScaled u) * ((2 / r₀ ^ 2) * inner ℝ u v)) • h u‖ := by
                rw [hDiff]; exact norm_add_le _ _
            _ ≤ (1 / 10) * ‖v‖ + (4 / 10) * ‖v‖ := add_le_add hTerm1 hTerm2
            _ = (1 / 2) * ‖v‖ := by ring
        have hv_zero : ‖v‖ = 0 := le_antisymm (by linarith) (norm_nonneg v)
        exact norm_eq_zero.mp hv_zero
      · rw [(hLocal_far y (not_le.mp hu_le)).2]
        exact hInj_dg y hy

    have hGtilde_cube : ∀ x ∈ closedCube3 r_lin, G_tilde x = x := by
      intro x hx
      have hk0 : kNear x = 0 := by
        funext i; dsimp [kNear]
        rcases abs_le.mp (hx i) with ⟨hlo, hhi⟩
        exact Int.floor_eq_iff.mpr ⟨by dsimp [r_lin] at hlo; linarith, by dsimp [r_lin] at hhi; linarith⟩
      have hu_eq : uNear x = x := by
        dsimp [uNear]; rw [hk0]
        have hz0 : zVec3 0 = 0 := by ext i; simp [zVec3]
        rw [hz0, sub_zero]
      have hsq_le1 : sqScaled x ≤ 1 := by
        dsimp [sqScaled]
        rw [div_le_one hr₀_sq_pos]
        have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
        rw [Fin.sum_univ_three] at hnorm_sq
        simp only [Real.norm_eq_abs] at hnorm_sq
        have h0 : |x 0| ^ 2 ≤ r_lin ^ 2 := by nlinarith [hx 0, abs_nonneg (x 0)]
        have h1 : |x 1| ^ 2 ≤ r_lin ^ 2 := by nlinarith [hx 1, abs_nonneg (x 1)]
        have h2 : |x 2| ^ 2 ≤ r_lin ^ 2 := by nlinarith [hx 2, abs_nonneg (x 2)]
        dsimp [r_lin] at h0 h1 h2
        linarith
      dsimp only [G_tilde]
      rw [hu_eq, hχ_eq1 (sqScaled x) hsq_le1, one_smul]
      dsimp only [h]; abel

    have hClosed_c1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by ext x; simp [closedCube3]
      rw [hEq]; exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompact_c1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_c1 ?_
      intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq; simp only [Real.norm_eq_abs] at hnorm_sq
      have h0 : |x 0| ^ 2 ≤ 1 := by nlinarith [hx 0, abs_nonneg (x 0)]
      have h1 : |x 1| ^ 2 ≤ 1 := by nlinarith [hx 1, abs_nonneg (x 1)]
      have h2 : |x 2| ^ 2 ≤ 1 := by nlinarith [hx 2, abs_nonneg (x 2)]
      nlinarith [norm_nonneg x]
    obtain ⟨x_max, _, hx_max⟩ :=
      hCompact_c1.exists_isMaxOn ⟨0, fun _ => by simp⟩ (continuous_norm.comp hCont_Gtilde).continuousOn
    have hx_max' : ∀ x ∈ closedCube3 1, ‖G_tilde x‖ ≤ ‖G_tilde x_max‖ := isMaxOn_iff.mp hx_max
    let M₀ : ℝ := ‖G_tilde x_max‖
    have hM₀_nn : 0 ≤ M₀ := norm_nonneg _
    have hGtilde_bd : ∀ x : R3, ‖G_tilde x‖ ≤ M₀ := by
      intro x
      let k_fl : Fin 3 → ℤ := fun i => Int.floor (x i)
      have hred_mem : x - zVec3 k_fl ∈ closedCube3 1 := by
        intro i; change |x i - (Int.floor (x i) : ℝ)| ≤ 1
        rw [abs_le]
        exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
      have hper := hGtilde_per (x - zVec3 k_fl) k_fl
      rw [sub_add_cancel] at hper
      rw [hper]
      exact hx_max' (x - zVec3 k_fl) hred_mem

    let μ : ℝ := 1 / (2 * (M₀ + 2))
    have hμ_pos : 0 < μ := div_pos zero_lt_one (by linarith)
    have hμ_lt_half : μ < 1 / 2 := by
      dsimp [μ]
      rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
      linarith
    let G_lin (x : R3) : R3 := μ • G_tilde x

    refine ⟨r_lin, μ, G_lin, hr_lin_mem, ⟨hμ_pos, hμ_lt_half⟩,
      (continuous_const : Continuous fun _ : R3 => μ).smul hCont_Gtilde,
      fun x i => ?_,
      fun x k => by dsimp [G_lin]; rw [hGtilde_per],
      fun x hx => by dsimp [G_lin]; rw [hGtilde_cube x hx],
      fun y hy => ?_⟩
    · have h1 : |G_lin x i| ≤ ‖G_lin x‖ := hCoord_le_norm (G_lin x) i
      have h2 : ‖G_lin x‖ ≤ μ * M₀ := by
        dsimp [G_lin]; rw [norm_smul, Real.norm_of_nonneg (le_of_lt hμ_pos)]
        exact mul_le_mul_of_nonneg_left (hGtilde_bd x) (le_of_lt hμ_pos)
      have h3 : μ * M₀ < 1 := by
        dsimp [μ]
        rw [one_div_mul_eq_div, div_lt_one (by linarith)]
        linarith
      linarith
    · let L_y : R3 →L[ℝ] R3 := μ • D_G y
      have hInj_Ly : Function.Injective L_y := by
        intro v₁ v₂ hEq
        exact hInj_DG y hy (smul_right_injective R3 (ne_of_gt hμ_pos) hEq)
      let e_y : R3 ≃L[ℝ] R3 := (LinearEquiv.ofInjectiveEndo L_y.toLinearMap hInj_Ly).toContinuousLinearEquiv
      have hStrict : HasStrictFDerivAt G_lin (e_y : R3 →L[ℝ] R3) y := by
        have hStrict0 : HasStrictFDerivAt G_lin (μ • D_G y) y :=
          hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
            (Filter.Eventually.of_forall fun z => (hHasFDeriv_Gtilde z).1.const_smul μ)
            ((continuousAt_const : ContinuousAt (fun _ : R3 => μ) y).smul (hHasFDeriv_Gtilde y).2)
        exact hStrict0
      exact ⟨hStrict.toOpenPartialHomeomorph G_lin,
        hStrict.mem_toOpenPartialHomeomorph_source,
        hStrict.toOpenPartialHomeomorph_coe⟩

  have hBlock1 : ∀ (δ₁ δ₂ r_lin μ : ℝ),
      δ₁ ∈ Set.Ioo (0 : ℝ) (1 / 5) →
      δ₂ ∈ Set.Ioo (0 : ℝ) (1 / 5) →
      r_lin ∈ Set.Ioo (0 : ℝ) (min (1 / 16) (min δ₁ δ₂)) →
      μ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      let M_imm := (punctureBox3 (1 / 32))ᶜ
      let zVec3 : (Fin 3 → ℤ) → R3 := fun k => WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))
      let δ_vec : Fin 3 → ℝ := ![1 / 5, δ₁, δ₂]
      let U_raw : Set R3 := {y : R3 | ¬ ∃ k : Fin 3 → ℤ, ∀ i : Fin 3, |y i - (k i : ℝ) - 1 / 2| ≤ 1 / 2 - δ_vec i}
      let ν : ℝ := 8 * r_lin * μ
      Continuous torus3Proj ∧
      Function.Surjective torus3Proj ∧
      IsOpenMap torus3Proj ∧
      Topology.IsQuotientMap torus3Proj ∧
      (∀ x y : R3, torus3Proj x = torus3Proj y ↔ ∃ k : Fin 3 → ℤ, x = y + zVec3 k) ∧
      IsOpen M_imm ∧
      (∃ Γ_fwd Γ_inv β_tgt β_tgt_inv : R3 → R3,
        Continuous Γ_fwd ∧ Continuous Γ_inv ∧
        (∀ x : R3, Γ_inv (Γ_fwd x) = x) ∧
        (∀ y : R3, Γ_fwd (Γ_inv y) = y) ∧
        (∀ x : R3, ∀ k : Fin 3 → ℤ, Γ_fwd (x + zVec3 k) = Γ_fwd x + zVec3 k) ∧
        (∀ x ∈ closedCube3 (1 / 8), Γ_fwd x = (8 * r_lin) • x) ∧
        (∀ x : R3, torus3Proj x ∈ M_imm → Γ_fwd x ∈ U_raw) ∧
        Continuous β_tgt ∧ Continuous β_tgt_inv ∧
        (∀ x : R3, β_tgt_inv (β_tgt x) = x) ∧
        (∀ y : R3, β_tgt (β_tgt_inv y) = y) ∧
        Set.MapsTo β_tgt (openCube3 2) (openCube3 2) ∧
        (∀ x ∈ closedCube3 (1 / 8), β_tgt (ν • x) = x)) := by
    intro δ₁ δ₂ r_lin μ hδ₁ hδ₂ hr_lin hμ M_imm zVec3 δ_vec U_raw ν
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
    have hCont_q1 : Continuous q1 := continuous_quot_mk
    have hSurj_q1 : Function.Surjective q1 := QuotientAddGroup.mk_surjective
    have hOpen_q1 : IsOpenMap q1 := (AddCircle.isCoveringMap_coe (1 : ℝ)).isOpenMap
    let eTuple : R3 ≃ₜ ℝ × ℝ × ℝ := {
      toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => mkR3 p.1 p.2.1 p.2.2
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by rcases p with ⟨a, b, c⟩; rfl
      continuous_toFun := (hCont_coord 0).prodMk ((hCont_coord 1).prodMk (hCont_coord 2))
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [mkR3]
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd
    }
    have hProj_eq : torus3Proj = (Prod.map q1 (Prod.map q1 q1)) ∘ eTuple := by
      funext x; rfl
    have hCont_proj : Continuous torus3Proj :=
      (hCont_q1.comp (hCont_coord 0)).prodMk
        ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))
    have hSurj_proj : Function.Surjective torus3Proj := by
      rintro ⟨a, b, c⟩
      obtain ⟨x₀, rfl⟩ := hSurj_q1 a
      obtain ⟨x₁, rfl⟩ := hSurj_q1 b
      obtain ⟨x₂, rfl⟩ := hSurj_q1 c
      exact ⟨mkR3 x₀ x₁ x₂, rfl⟩
    have hOpen_proj : IsOpenMap torus3Proj := by
      rw [hProj_eq]
      exact (hOpen_q1.prodMap (hOpen_q1.prodMap hOpen_q1)).comp eTuple.isOpenMap
    have hQuot_proj : Topology.IsQuotientMap torus3Proj :=
      hOpen_proj.isQuotientMap hCont_proj hSurj_proj

    have hq1_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ n : ℤ, (n : ℝ) = a := by
      intro a
      rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
      simp
    have hProj_eq_iff : ∀ x y : R3, torus3Proj x = torus3Proj y ↔ ∃ k : Fin 3 → ℤ, x = y + zVec3 k := by
      intro x y
      constructor
      · intro h
        have h0 : q1 (x 0 - y 0) = 0 := by
          have h_eq : QuotientAddGroup.mk (x 0) = (QuotientAddGroup.mk (y 0) : AddCircle (1 : ℝ)) :=
            congrArg Prod.fst h
          change QuotientAddGroup.mk (x 0 - y 0) = (0 : AddCircle (1 : ℝ))
          rw [QuotientAddGroup.mk_sub, h_eq, sub_self]
        have h1 : q1 (x 1 - y 1) = 0 := by
          have h_eq : QuotientAddGroup.mk (x 1) = (QuotientAddGroup.mk (y 1) : AddCircle (1 : ℝ)) :=
            congrArg (Prod.fst ∘ Prod.snd) h
          change QuotientAddGroup.mk (x 1 - y 1) = (0 : AddCircle (1 : ℝ))
          rw [QuotientAddGroup.mk_sub, h_eq, sub_self]
        have h2 : q1 (x 2 - y 2) = 0 := by
          have h_eq : QuotientAddGroup.mk (x 2) = (QuotientAddGroup.mk (y 2) : AddCircle (1 : ℝ)) :=
            congrArg (Prod.snd ∘ Prod.snd) h
          change QuotientAddGroup.mk (x 2 - y 2) = (0 : AddCircle (1 : ℝ))
          rw [QuotientAddGroup.mk_sub, h_eq, sub_self]
        obtain ⟨k₀, hk₀⟩ := (hq1_zero_iff _).mp h0
        obtain ⟨k₁, hk₁⟩ := (hq1_zero_iff _).mp h1
        obtain ⟨k₂, hk₂⟩ := (hq1_zero_iff _).mp h2
        refine ⟨![k₀, k₁, k₂], ?_⟩
        ext i; fin_cases i <;> simp [zVec3] <;> linarith
      · rintro ⟨k, rfl⟩
        have hcoord : ∀ i : Fin 3, q1 ((y + zVec3 k) i) = q1 (y i) := by
          intro i
          have hki : q1 (k i : ℝ) = 0 := (hq1_zero_iff _).mpr ⟨k i, rfl⟩
          change QuotientAddGroup.mk (y i + (k i : ℝ)) = q1 (y i)
          rw [QuotientAddGroup.mk_add]
          exact (add_eq_left.mpr hki)
        exact Prod.ext (hcoord 0) (Prod.ext (hcoord 1) (hcoord 2))

    have hOpen_Mimm : IsOpen M_imm := by
      have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
      let K_punc : Set R3 := {x : R3 | ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| ≤ 1 / 32}
      have hClosed_K : IsClosed K_punc := by
        have hEq : K_punc = ⋂ i : Fin 3, {x : R3 | |x i - (1 / 2 : ℝ)| ≤ 1 / 32} := by
          ext x; simp [K_punc]
        rw [hEq]
        exact isClosed_iInter fun i =>
          isClosed_le ((hCont_coord i).sub continuous_const).abs continuous_const
      have hCompact_K : IsCompact K_punc := by
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_K ?_
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
          intro i
          have hi := abs_le.mp (hx i)
          have hxi : |x i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (x i)]
        have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
        rw [Fin.sum_univ_three] at hnorm_sq
        simp only [Real.norm_eq_abs] at hnorm_sq
        have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
        nlinarith [norm_nonneg x]
      exact isOpen_compl_iff.mpr (hCompact_K.image hCont_proj).isClosed

    let segMap (a₁ a₂ b₁ b₂ s : ℝ) : ℝ := b₁ + (b₂ - b₁) / (a₂ - a₁) * (s - a₁)
    have hSeg_left : ∀ a₁ a₂ b₁ b₂, segMap a₁ a₂ b₁ b₂ a₁ = b₁ := by
      intro a₁ a₂ b₁ b₂; dsimp [segMap]; ring
    have hSeg_right : ∀ a₁ a₂ b₁ b₂, a₁ < a₂ → segMap a₁ a₂ b₁ b₂ a₂ = b₂ := by
      intro a₁ a₂ b₁ b₂ hlt
      dsimp [segMap]
      have hne : a₂ - a₁ ≠ 0 := by linarith
      field_simp [hne]; ring
    have hSeg_cont : ∀ a₁ a₂ b₁ b₂, Continuous (segMap a₁ a₂ b₁ b₂) := fun _ _ _ _ =>
      continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have hSeg_inv : ∀ a₁ a₂ b₁ b₂ s, a₁ < a₂ → b₁ < b₂ →
        segMap b₁ b₂ a₁ a₂ (segMap a₁ a₂ b₁ b₂ s) = s := by
      intro a₁ a₂ b₁ b₂ s ha hb
      dsimp [segMap]
      have ha' : a₂ - a₁ ≠ 0 := by linarith
      have hb' : b₂ - b₁ ≠ 0 := by linarith
      field_simp [ha', hb']; ring
    have hSeg_mono_le : ∀ a₁ a₂ b₁ b₂ s₁ s₂, a₁ < a₂ → b₁ < b₂ → s₁ ≤ s₂ →
        segMap a₁ a₂ b₁ b₂ s₁ ≤ segMap a₁ a₂ b₁ b₂ s₂ := by
      intro a₁ a₂ b₁ b₂ s₁ s₂ ha hb hs
      dsimp [segMap]
      have hpos : 0 < (b₂ - b₁) / (a₂ - a₁) := div_pos (by linarith) (by linarith)
      nlinarith
    have hSeg_mono_lt : ∀ a₁ a₂ b₁ b₂ s₁ s₂, a₁ < a₂ → b₁ < b₂ → s₁ < s₂ →
        segMap a₁ a₂ b₁ b₂ s₁ < segMap a₁ a₂ b₁ b₂ s₂ := by
      intro a₁ a₂ b₁ b₂ s₁ s₂ ha hb hs
      dsimp [segMap]
      have hpos : 0 < (b₂ - b₁) / (a₂ - a₁) := div_pos (by linarith) (by linarith)
      nlinarith

    let pl5 (x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅ s : ℝ) : ℝ :=
      if s ≤ x₁ then segMap x₀ x₁ y₀ y₁ s
      else if s ≤ x₂ then segMap x₁ x₂ y₁ y₂ s
      else if s ≤ x₃ then segMap x₂ x₃ y₂ y₃ s
      else if s ≤ x₄ then segMap x₃ x₄ y₃ y₄ s
      else segMap x₄ x₅ y₄ y₅ s

    have hPL5_props : ∀ (x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅ : ℝ),
        x₀ < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < x₄ → x₄ < x₅ →
        y₀ < y₁ → y₁ < y₂ → y₂ < y₃ → y₃ < y₄ → y₄ < y₅ →
        let f := pl5 x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅
        let g := pl5 y₀ y₁ y₂ y₃ y₄ y₅ x₀ x₁ x₂ x₃ x₄ x₅
        Continuous f ∧
        f x₀ = y₀ ∧ f x₁ = y₁ ∧ f x₂ = y₂ ∧ f x₃ = y₃ ∧ f x₄ = y₄ ∧ f x₅ = y₅ ∧
        (∀ s₁ s₂, s₁ ≤ s₂ → f s₁ ≤ f s₂) ∧
        (∀ s₁ s₂, s₁ < s₂ → f s₁ < f s₂) ∧
        (∀ s, g (f s) = s) := by
      intro x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅ hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4 f g
      have hCont : Continuous f := by
        have h12 : ContinuousOn f (Set.Iic x₂) := by
          have hEq : Set.Iic x₂ = Set.Iic x₁ ∪ Set.Icc x₁ x₂ := by
            ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
            exact ⟨fun h => le_or_gt s x₁ |>.imp id fun hgt => ⟨le_of_lt hgt, h⟩,
              fun h => h.elim (fun h1 => le_trans h1 (le_of_lt hx1)) And.right⟩
          rw [hEq]
          refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc
          · exact (hSeg_cont x₀ x₁ y₀ y₁).continuousOn.congr fun s hs => by
              simp only [f, pl5, show s ≤ x₁ from hs, ↓reduceIte]
          · refine (hSeg_cont x₁ x₂ y₁ y₂).continuousOn.congr fun s hs => ?_
            rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · simp only [f, pl5, le_rfl, ↓reduceIte, hSeg_right _ _ _ _ hx0, hSeg_left]
            · simp only [f, pl5, not_le.mpr hgt, hs.2, ↓reduceIte]
        have h13 : ContinuousOn f (Set.Iic x₃) := by
          have hEq : Set.Iic x₃ = Set.Iic x₂ ∪ Set.Icc x₂ x₃ := by
            ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
            exact ⟨fun h => le_or_gt s x₂ |>.imp id fun hgt => ⟨le_of_lt hgt, h⟩,
              fun h => h.elim (fun h1 => le_trans h1 (le_of_lt hx2)) And.right⟩
          rw [hEq]
          refine ContinuousOn.union_of_isClosed h12 ?_ isClosed_Iic isClosed_Icc
          refine (hSeg_cont x₂ x₃ y₂ y₃).continuousOn.congr fun s hs => ?_
          have hn1 : ¬ s ≤ x₁ := by linarith [hs.1]
          rcases eq_or_lt_of_le hs.1 with rfl | hgt
          · simp only [f, pl5, hn1, le_rfl, ↓reduceIte, hSeg_right _ _ _ _ hx1, hSeg_left]
          · simp only [f, pl5, hn1, not_le.mpr hgt, hs.2, ↓reduceIte]
        have h14 : ContinuousOn f (Set.Iic x₄) := by
          have hEq : Set.Iic x₄ = Set.Iic x₃ ∪ Set.Icc x₃ x₄ := by
            ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
            exact ⟨fun h => le_or_gt s x₃ |>.imp id fun hgt => ⟨le_of_lt hgt, h⟩,
              fun h => h.elim (fun h1 => le_trans h1 (le_of_lt hx3)) And.right⟩
          rw [hEq]
          refine ContinuousOn.union_of_isClosed h13 ?_ isClosed_Iic isClosed_Icc
          refine (hSeg_cont x₃ x₄ y₃ y₄).continuousOn.congr fun s hs => ?_
          have hn1 : ¬ s ≤ x₁ := by linarith [hs.1]
          have hn2 : ¬ s ≤ x₂ := by linarith [hs.1]
          rcases eq_or_lt_of_le hs.1 with rfl | hgt
          · simp only [f, pl5, hn1, hn2, le_rfl, ↓reduceIte, hSeg_right _ _ _ _ hx2, hSeg_left]
          · simp only [f, pl5, hn1, hn2, not_le.mpr hgt, hs.2, ↓reduceIte]
        rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := x₄)]
        refine ContinuousOn.union_of_isClosed h14 ?_ isClosed_Iic isClosed_Ici
        refine (hSeg_cont x₄ x₅ y₄ y₅).continuousOn.congr fun s hs => ?_
        have hn1 : ¬ s ≤ x₁ := by linarith [show x₄ ≤ s from hs]
        have hn2 : ¬ s ≤ x₂ := by linarith [show x₄ ≤ s from hs]
        have hn3 : ¬ s ≤ x₃ := by linarith [show x₄ ≤ s from hs]
        rcases eq_or_lt_of_le (show x₄ ≤ s from hs) with rfl | hgt
        · simp only [f, pl5, hn1, hn2, hn3, le_rfl, ↓reduceIte, hSeg_right _ _ _ _ hx3, hSeg_left]
        · simp only [f, pl5, hn1, hn2, hn3, not_le.mpr hgt, ↓reduceIte]
      have hfx0 : f x₀ = y₀ := by
        dsimp [f, pl5]; simp only [le_of_lt hx0, ↓reduceIte, hSeg_left]
      have hfx1 : f x₁ = y₁ := by
        dsimp [f, pl5]; simp only [le_rfl, ↓reduceIte, hSeg_right _ _ _ _ hx0]
      have hfx2 : f x₂ = y₂ := by
        dsimp [f, pl5]; simp only [not_le.mpr hx1, le_rfl, ↓reduceIte, hSeg_right _ _ _ _ hx1]
      have hfx3 : f x₃ = y₃ := by
        dsimp [f, pl5]
        simp only [show ¬ x₃ ≤ x₁ by linarith, show ¬ x₃ ≤ x₂ by linarith, le_rfl, ↓reduceIte,
          hSeg_right _ _ _ _ hx2]
      have hfx4 : f x₄ = y₄ := by
        dsimp [f, pl5]
        simp only [show ¬ x₄ ≤ x₁ by linarith, show ¬ x₄ ≤ x₂ by linarith,
          show ¬ x₄ ≤ x₃ by linarith, le_rfl, ↓reduceIte, hSeg_right _ _ _ _ hx3]
      have hfx5 : f x₅ = y₅ := by
        dsimp [f, pl5]
        simp only [show ¬ x₅ ≤ x₁ by linarith, show ¬ x₅ ≤ x₂ by linarith,
          show ¬ x₅ ≤ x₃ by linarith, show ¬ x₅ ≤ x₄ by linarith, ↓reduceIte, hSeg_right _ _ _ _ hx4]
      have hStep1 : ∀ s, s ≤ x₁ → f s = segMap x₀ x₁ y₀ y₁ s ∧ f s ≤ y₁ := fun s hs => by
        have hfs : f s = segMap x₀ x₁ y₀ y₁ s := by simp only [f, pl5, hs, ↓reduceIte]
        refine ⟨hfs, ?_⟩
        calc f s = segMap x₀ x₁ y₀ y₁ s := hfs
          _ ≤ segMap x₀ x₁ y₀ y₁ x₁ := hSeg_mono_le x₀ x₁ y₀ y₁ s x₁ hx0 hy0 hs
          _ = y₁ := hSeg_right x₀ x₁ y₀ y₁ hx0
      have hStep2 : ∀ s, x₁ < s → s ≤ x₂ →
          f s = segMap x₁ x₂ y₁ y₂ s ∧ y₁ < f s ∧ f s ≤ y₂ := fun s hlo hhi => by
        have hfs : f s = segMap x₁ x₂ y₁ y₂ s := by simp only [f, pl5, not_le.mpr hlo, hhi, ↓reduceIte]
        refine ⟨hfs, ?_, ?_⟩
        · calc y₁ = segMap x₁ x₂ y₁ y₂ x₁ := (hSeg_left x₁ x₂ y₁ y₂).symm
            _ < segMap x₁ x₂ y₁ y₂ s := hSeg_mono_lt x₁ x₂ y₁ y₂ x₁ s hx1 hy1 hlo
            _ = f s := hfs.symm
        · calc f s = segMap x₁ x₂ y₁ y₂ s := hfs
            _ ≤ segMap x₁ x₂ y₁ y₂ x₂ := hSeg_mono_le x₁ x₂ y₁ y₂ s x₂ hx1 hy1 hhi
            _ = y₂ := hSeg_right x₁ x₂ y₁ y₂ hx1
      have hStep3 : ∀ s, x₂ < s → s ≤ x₃ →
          f s = segMap x₂ x₃ y₂ y₃ s ∧ y₂ < f s ∧ f s ≤ y₃ := fun s hlo hhi => by
        have hfs : f s = segMap x₂ x₃ y₂ y₃ s := by
          simp only [f, pl5, show ¬ s ≤ x₁ by linarith, not_le.mpr hlo, hhi, ↓reduceIte]
        refine ⟨hfs, ?_, ?_⟩
        · calc y₂ = segMap x₂ x₃ y₂ y₃ x₂ := (hSeg_left x₂ x₃ y₂ y₃).symm
            _ < segMap x₂ x₃ y₂ y₃ s := hSeg_mono_lt x₂ x₃ y₂ y₃ x₂ s hx2 hy2 hlo
            _ = f s := hfs.symm
        · calc f s = segMap x₂ x₃ y₂ y₃ s := hfs
            _ ≤ segMap x₂ x₃ y₂ y₃ x₃ := hSeg_mono_le x₂ x₃ y₂ y₃ s x₃ hx2 hy2 hhi
            _ = y₃ := hSeg_right x₂ x₃ y₂ y₃ hx2
      have hStep4 : ∀ s, x₃ < s → s ≤ x₄ →
          f s = segMap x₃ x₄ y₃ y₄ s ∧ y₃ < f s ∧ f s ≤ y₄ := fun s hlo hhi => by
        have hfs : f s = segMap x₃ x₄ y₃ y₄ s := by
          simp only [f, pl5, show ¬ s ≤ x₁ by linarith, show ¬ s ≤ x₂ by linarith, not_le.mpr hlo, hhi, ↓reduceIte]
        refine ⟨hfs, ?_, ?_⟩
        · calc y₃ = segMap x₃ x₄ y₃ y₄ x₃ := (hSeg_left x₃ x₄ y₃ y₄).symm
            _ < segMap x₃ x₄ y₃ y₄ s := hSeg_mono_lt x₃ x₄ y₃ y₄ x₃ s hx3 hy3 hlo
            _ = f s := hfs.symm
        · calc f s = segMap x₃ x₄ y₃ y₄ s := hfs
            _ ≤ segMap x₃ x₄ y₃ y₄ x₄ := hSeg_mono_le x₃ x₄ y₃ y₄ s x₄ hx3 hy3 hhi
            _ = y₄ := hSeg_right x₃ x₄ y₃ y₄ hx3
      have hStep5 : ∀ s, x₄ < s → f s = segMap x₄ x₅ y₄ y₅ s ∧ y₄ < f s := fun s hlo => by
        have hfs : f s = segMap x₄ x₅ y₄ y₅ s := by
          simp only [f, pl5, show ¬ s ≤ x₁ by linarith, show ¬ s ≤ x₂ by linarith,
            show ¬ s ≤ x₃ by linarith, not_le.mpr hlo, ↓reduceIte]
        refine ⟨hfs, ?_⟩
        calc y₄ = segMap x₄ x₅ y₄ y₅ x₄ := (hSeg_left x₄ x₅ y₄ y₅).symm
          _ < segMap x₄ x₅ y₄ y₅ s := hSeg_mono_lt x₄ x₅ y₄ y₅ x₄ s hx4 hy4 hlo
          _ = f s := hfs.symm
      have hInv : ∀ s, g (f s) = s := by
        intro s
        change (if f s ≤ y₁ then segMap y₀ y₁ x₀ x₁ (f s)
          else if f s ≤ y₂ then segMap y₁ y₂ x₁ x₂ (f s)
          else if f s ≤ y₃ then segMap y₂ y₃ x₂ x₃ (f s)
          else if f s ≤ y₄ then segMap y₃ y₄ x₃ x₄ (f s)
          else segMap y₄ y₅ x₄ x₅ (f s)) = s
        by_cases h1 : s ≤ x₁
        · obtain ⟨hfs, hle⟩ := hStep1 s h1
          simp only [hle, ↓reduceIte]
          rw [hfs, hSeg_inv x₀ x₁ y₀ y₁ s hx0 hy0]
        · have h1' : x₁ < s := not_le.mp h1
          by_cases h2 : s ≤ x₂
          · obtain ⟨hfs, hgt, hle⟩ := hStep2 s h1' h2
            simp only [not_le.mpr hgt, hle, ↓reduceIte]
            rw [hfs, hSeg_inv x₁ x₂ y₁ y₂ s hx1 hy1]
          · have h2' : x₂ < s := not_le.mp h2
            by_cases h3 : s ≤ x₃
            · obtain ⟨hfs, hgt, hle⟩ := hStep3 s h2' h3
              simp only [show ¬ f s ≤ y₁ by linarith, not_le.mpr hgt, hle, ↓reduceIte]
              rw [hfs, hSeg_inv x₂ x₃ y₂ y₃ s hx2 hy2]
            · have h3' : x₃ < s := not_le.mp h3
              by_cases h4 : s ≤ x₄
              · obtain ⟨hfs, hgt, hle⟩ := hStep4 s h3' h4
                simp only [show ¬ f s ≤ y₁ by linarith, show ¬ f s ≤ y₂ by linarith,
                  not_le.mpr hgt, hle, ↓reduceIte]
                rw [hfs, hSeg_inv x₃ x₄ y₃ y₄ s hx3 hy3]
              · have h4' : x₄ < s := not_le.mp h4
                obtain ⟨hfs, hgt⟩ := hStep5 s h4'
                simp only [show ¬ f s ≤ y₁ by linarith, show ¬ f s ≤ y₂ by linarith,
                  show ¬ f s ≤ y₃ by linarith, not_le.mpr hgt, ↓reduceIte]
                rw [hfs, hSeg_inv x₄ x₅ y₄ y₅ s hx4 hy4]
      have hStrictMono : ∀ s₁ s₂, s₁ < s₂ → f s₁ < f s₂ := by
        intro s₁ s₂ hlt
        by_cases a1 : s₁ ≤ x₁
        · have ha1_le : f s₁ ≤ y₁ := (hStep1 s₁ a1).2
          by_cases b1 : s₂ ≤ x₁
          · rw [(hStep1 s₁ a1).1, (hStep1 s₂ b1).1]
            exact hSeg_mono_lt x₀ x₁ y₀ y₁ s₁ s₂ hx0 hy0 hlt
          · have b1' : x₁ < s₂ := not_le.mp b1
            by_cases b2 : s₂ ≤ x₂
            · linarith [(hStep2 s₂ b1' b2).2.1]
            · have b2' : x₂ < s₂ := not_le.mp b2
              by_cases b3 : s₂ ≤ x₃
              · linarith [(hStep3 s₂ b2' b3).2.1]
              · have b3' : x₃ < s₂ := not_le.mp b3
                by_cases b4 : s₂ ≤ x₄
                · linarith [(hStep4 s₂ b3' b4).2.1]
                · linarith [(hStep5 s₂ (not_le.mp b4)).2]
        · have a1' : x₁ < s₁ := not_le.mp a1
          by_cases a2 : s₁ ≤ x₂
          · have ha2_le : f s₁ ≤ y₂ := (hStep2 s₁ a1' a2).2.2
            have b1' : x₁ < s₂ := lt_trans a1' hlt
            by_cases b2 : s₂ ≤ x₂
            · rw [(hStep2 s₁ a1' a2).1, (hStep2 s₂ b1' b2).1]
              exact hSeg_mono_lt x₁ x₂ y₁ y₂ s₁ s₂ hx1 hy1 hlt
            · have b2' : x₂ < s₂ := not_le.mp b2
              by_cases b3 : s₂ ≤ x₃
              · linarith [(hStep3 s₂ b2' b3).2.1]
              · have b3' : x₃ < s₂ := not_le.mp b3
                by_cases b4 : s₂ ≤ x₄
                · linarith [(hStep4 s₂ b3' b4).2.1]
                · linarith [(hStep5 s₂ (not_le.mp b4)).2]
          · have a2' : x₂ < s₁ := not_le.mp a2
            by_cases a3 : s₁ ≤ x₃
            · have ha3_le : f s₁ ≤ y₃ := (hStep3 s₁ a2' a3).2.2
              have b2' : x₂ < s₂ := lt_trans a2' hlt
              by_cases b3 : s₂ ≤ x₃
              · rw [(hStep3 s₁ a2' a3).1, (hStep3 s₂ b2' b3).1]
                exact hSeg_mono_lt x₂ x₃ y₂ y₃ s₁ s₂ hx2 hy2 hlt
              · have b3' : x₃ < s₂ := not_le.mp b3
                by_cases b4 : s₂ ≤ x₄
                · linarith [(hStep4 s₂ b3' b4).2.1]
                · linarith [(hStep5 s₂ (not_le.mp b4)).2]
            · have a3' : x₃ < s₁ := not_le.mp a3
              by_cases a4 : s₁ ≤ x₄
              · have ha4_le : f s₁ ≤ y₄ := (hStep4 s₁ a3' a4).2.2
                have b3' : x₃ < s₂ := lt_trans a3' hlt
                by_cases b4 : s₂ ≤ x₄
                · rw [(hStep4 s₁ a3' a4).1, (hStep4 s₂ b3' b4).1]
                  exact hSeg_mono_lt x₃ x₄ y₃ y₄ s₁ s₂ hx3 hy3 hlt
                · linarith [(hStep5 s₂ (not_le.mp b4)).2]
              · have a4' : x₄ < s₁ := not_le.mp a4
                have b4' : x₄ < s₂ := lt_trans a4' hlt
                rw [(hStep5 s₁ a4').1, (hStep5 s₂ b4').1]
                exact hSeg_mono_lt x₄ x₅ y₄ y₅ s₁ s₂ hx4 hy4 hlt
      have hMono : ∀ s₁ s₂, s₁ ≤ s₂ → f s₁ ≤ f s₂ := fun s₁ s₂ hle =>
        (eq_or_lt_of_le hle).elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (hStrictMono s₁ s₂ h))
      exact ⟨hCont, hfx0, hfx1, hfx2, hfx3, hfx4, hfx5, hMono, hStrictMono, hInv⟩

    let perLift (f : ℝ → ℝ) (t : ℝ) : ℝ := (Int.floor t : ℝ) + f (t - (Int.floor t : ℝ))
    have hPerLift_Icc : ∀ (f : ℝ → ℝ), f 0 = 0 → f 1 = 1 → ∀ (k : ℤ) (t : ℝ),
        t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) → perLift f t = (k : ℝ) + f (t - (k : ℝ)) := by
      intro f hf0 hf1 k t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hfl : Int.floor ((k : ℝ) + 1) = k + 1 := by
          rw [show ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
        have hfl_r : (Int.floor ((k : ℝ) + 1) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hfl
        change (Int.floor ((k : ℝ) + 1) : ℝ) + f ((k : ℝ) + 1 - (Int.floor ((k : ℝ) + 1) : ℝ)) =
          (k : ℝ) + f ((k : ℝ) + 1 - (k : ℝ))
        rw [hfl_r, sub_self, hf0, add_zero, add_sub_cancel_left, hf1]
      · have hfl : Int.floor t = k := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
        change (Int.floor t : ℝ) + f (t - (Int.floor t : ℝ)) = (k : ℝ) + f (t - (k : ℝ))
        rw [hfl]

    have hPerLift_cont : ∀ (f : ℝ → ℝ), Continuous f → f 0 = 0 → f 1 = 1 → Continuous (perLift f) := by
      intro f hCf hf0 hf1
      rw [continuous_iff_continuousAt]
      intro t₀
      let k : ℤ := Int.floor t₀
      have hCont1 : ContinuousOn (perLift f) (Set.Icc ((k : ℝ) - 1) (k : ℝ)) := by
        have hC1 : Continuous (fun t : ℝ => ((k - 1 : ℤ) : ℝ) + f (t - ((k - 1 : ℤ) : ℝ))) :=
          continuous_const.add (hCf.comp (continuous_id.sub continuous_const))
        refine hC1.continuousOn.congr fun t ht => ?_
        have ht' : t ∈ Set.Icc ((k - 1 : ℤ) : ℝ) (((k - 1 : ℤ) : ℝ) + 1) := by
          push_cast; exact ⟨ht.1, by linarith [ht.2]⟩
        exact hPerLift_Icc f hf0 hf1 (k - 1) t ht'
      have hCont2 : ContinuousOn (perLift f) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
        have hC2 : Continuous (fun t : ℝ => (k : ℝ) + f (t - (k : ℝ))) :=
          continuous_const.add (hCf.comp (continuous_id.sub continuous_const))
        exact hC2.continuousOn.congr fun t ht => hPerLift_Icc f hf0 hf1 k t ht
      have hUnion : Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1) =
          Set.Icc ((k : ℝ) - 1) (k : ℝ) ∪ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
        ext t; simp only [Set.mem_Icc, Set.mem_union]
        exact ⟨fun h => le_or_gt t (k : ℝ) |>.imp (fun hle => ⟨h.1, hle⟩) (fun hgt => ⟨le_of_lt hgt, h.2⟩),
          fun h => h.elim (fun h1 => ⟨h1.1, by linarith [h1.2]⟩) (fun h2 => ⟨by linarith [h2.1], h2.2⟩)⟩
      have hContBoth : ContinuousOn (perLift f) (Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1)) := by
        rw [hUnion]
        exact ContinuousOn.union_of_isClosed hCont1 hCont2 isClosed_Icc isClosed_Icc
      exact hContBoth.continuousAt (Icc_mem_nhds (by dsimp [k]; linarith [Int.floor_le t₀])
        (by dsimp [k]; linarith [Int.lt_floor_add_one t₀]))

    have hPerLift_shift : ∀ (f : ℝ → ℝ) (t : ℝ) (m : ℤ),
        perLift f (t + (m : ℝ)) = perLift f t + (m : ℝ) := by
      intro f t m
      change (Int.floor (t + (m : ℝ)) : ℝ) + f (t + (m : ℝ) - (Int.floor (t + (m : ℝ)) : ℝ)) =
        (Int.floor t : ℝ) + f (t - (Int.floor t : ℝ)) + (m : ℝ)
      have hfl : (Int.floor (t + (m : ℝ)) : ℝ) = (Int.floor t : ℝ) + (m : ℝ) := by
        exact_mod_cast Int.floor_add_intCast t m
      rw [hfl, show t + (m : ℝ) - ((Int.floor t : ℝ) + (m : ℝ)) = t - (Int.floor t : ℝ) by ring]
      ring

    have hPerLift_inv : ∀ (f g : ℝ → ℝ),
        f 0 = 0 → f 1 = 1 → g 0 = 0 → g 1 = 1 →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, f s ∈ Set.Icc (0 : ℝ) 1) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, g (f s) = s) →
        ∀ t : ℝ, perLift g (perLift f t) = t := by
      intro f g hf0 hf1 hg0 hg1 hMaps hgf t
      let k : ℤ := Int.floor t
      let s : ℝ := t - (k : ℝ)
      have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · change 0 ≤ t - (Int.floor t : ℝ); linarith [Int.floor_le t]
        · change t - (Int.floor t : ℝ) ≤ 1; linarith [Int.lt_floor_add_one t]
      have hft_eq : perLift f t = (k : ℝ) + f s := rfl
      have hfs : f s ∈ Set.Icc (0 : ℝ) 1 := hMaps s hs
      have hft_mem : perLift f t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
        rw [hft_eq]; exact ⟨by linarith [hfs.1], by linarith [hfs.2]⟩
      rw [hPerLift_Icc g hg0 hg1 k (perLift f t) hft_mem, hft_eq, add_sub_cancel_left, hgf s hs]
      dsimp [s]; ring

    have hr_pos : 0 < r_lin := hr_lin.1
    have hr_lt16 : r_lin < 1 / 16 := lt_of_lt_of_le hr_lin.2 (min_le_left _ _)
    have hr_lt_d1 : r_lin < δ₁ :=
      lt_of_lt_of_le hr_lin.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr_lt_d2 : r_lin < δ₂ :=
      lt_of_lt_of_le hr_lin.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hd_bounds' : ∀ i : Fin 3, r_lin < δ_vec i ∧ δ_vec i ≤ 1 / 5 := by
      intro i; fin_cases i
      · change r_lin < 1 / 5 ∧ (1 / 5 : ℝ) ≤ 1 / 5; exact ⟨by linarith, le_rfl⟩
      · change r_lin < δ₁ ∧ δ₁ ≤ 1 / 5; exact ⟨hr_lt_d1, le_of_lt hδ₁.2⟩
      · change r_lin < δ₂ ∧ δ₂ ≤ 1 / 5; exact ⟨hr_lt_d2, le_of_lt hδ₂.2⟩

    let f_unit (i : Fin 3) : ℝ → ℝ :=
      pl5 0 (1 / 8) (15 / 32) (17 / 32) (7 / 8) 1
          0 r_lin (δ_vec i) (1 - δ_vec i) (1 - r_lin) 1
    let g_unit (i : Fin 3) : ℝ → ℝ :=
      pl5 0 r_lin (δ_vec i) (1 - δ_vec i) (1 - r_lin) 1
          0 (1 / 8) (15 / 32) (17 / 32) (7 / 8) 1
    let F_coord (i : Fin 3) : ℝ → ℝ := perLift (f_unit i)
    let G_coord (i : Fin 3) : ℝ → ℝ := perLift (g_unit i)

    have hUnit_f : ∀ i : Fin 3,
        Continuous (f_unit i) ∧ f_unit i 0 = 0 ∧ f_unit i 1 = 1 ∧
        f_unit i (15 / 32) = δ_vec i ∧ f_unit i (17 / 32) = 1 - δ_vec i ∧
        (∀ s₁ s₂, s₁ ≤ s₂ → f_unit i s₁ ≤ f_unit i s₂) ∧
        (∀ s, g_unit i (f_unit i s) = s) := by
      intro i
      obtain ⟨hrd, hd5⟩ := hd_bounds' i
      obtain ⟨hC, h0, _, h2, h3, _, h5, hM, _, hI⟩ :=
        hPL5_props 0 (1 / 8) (15 / 32) (17 / 32) (7 / 8) 1
          0 r_lin (δ_vec i) (1 - δ_vec i) (1 - r_lin) 1
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hr_pos hrd (by linarith) (by linarith) (by linarith)
      exact ⟨hC, h0, h5, h2, h3, hM, hI⟩

    have hUnit_g : ∀ i : Fin 3,
        Continuous (g_unit i) ∧ g_unit i 0 = 0 ∧ g_unit i 1 = 1 ∧
        g_unit i (δ_vec i) = 15 / 32 ∧ g_unit i (1 - δ_vec i) = 17 / 32 ∧
        (∀ s₁ s₂, s₁ ≤ s₂ → g_unit i s₁ ≤ g_unit i s₂) ∧
        (∀ s, f_unit i (g_unit i s) = s) := by
      intro i
      obtain ⟨hrd, hd5⟩ := hd_bounds' i
      obtain ⟨hC, h0, _, h2, h3, _, h5, hM, _, hI⟩ :=
        hPL5_props 0 r_lin (δ_vec i) (1 - δ_vec i) (1 - r_lin) 1
          0 (1 / 8) (15 / 32) (17 / 32) (7 / 8) 1
          hr_pos hrd (by linarith) (by linarith) (by linarith)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact ⟨hC, h0, h5, h2, h3, hM, hI⟩

    have hFG_inv : ∀ (i : Fin 3) (t : ℝ), G_coord i (F_coord i t) = t ∧ F_coord i (G_coord i t) = t := by
      intro i t
      obtain ⟨_, hf0, hf1, _, _, hMf, hgf⟩ := hUnit_f i
      obtain ⟨_, hg0, hg1, _, _, hMg, hfg⟩ := hUnit_g i
      refine ⟨hPerLift_inv (f_unit i) (g_unit i) hf0 hf1 hg0 hg1
        (fun s hs => ⟨hf0 ▸ hMf 0 s hs.1, hf1 ▸ hMf s 1 hs.2⟩) (fun s _ => hgf s) t,
        hPerLift_inv (g_unit i) (f_unit i) hg0 hg1 hf0 hf1
        (fun s hs => ⟨hg0 ▸ hMg 0 s hs.1, hg1 ▸ hMg s 1 hs.2⟩) (fun s _ => hfg s) t⟩

    let Γ_fwd : R3 → R3 := fun x => mkR3 (F_coord 0 (x 0)) (F_coord 1 (x 1)) (F_coord 2 (x 2))
    let Γ_inv : R3 → R3 := fun y => mkR3 (G_coord 0 (y 0)) (G_coord 1 (y 1)) (G_coord 2 (y 2))
    have hΓ_apply : ∀ (x : R3) (i : Fin 3), Γ_fwd x i = F_coord i (x i) := by
      intro x i; fin_cases i <;> rfl
    have hΓinv_apply : ∀ (y : R3) (i : Fin 3), Γ_inv y i = G_coord i (y i) := by
      intro y i; fin_cases i <;> rfl
    have hCont_Γfwd : Continuous Γ_fwd := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [mkR3]
      · exact (hPerLift_cont _ (hUnit_f 0).1 (hUnit_f 0).2.1 (hUnit_f 0).2.2.1).comp (hCont_coord 0)
      · exact (hPerLift_cont _ (hUnit_f 1).1 (hUnit_f 1).2.1 (hUnit_f 1).2.2.1).comp (hCont_coord 1)
      · exact (hPerLift_cont _ (hUnit_f 2).1 (hUnit_f 2).2.1 (hUnit_f 2).2.2.1).comp (hCont_coord 2)
    have hCont_Γinv : Continuous Γ_inv := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [mkR3]
      · exact (hPerLift_cont _ (hUnit_g 0).1 (hUnit_g 0).2.1 (hUnit_g 0).2.2.1).comp (hCont_coord 0)
      · exact (hPerLift_cont _ (hUnit_g 1).1 (hUnit_g 1).2.1 (hUnit_g 1).2.2.1).comp (hCont_coord 1)
      · exact (hPerLift_cont _ (hUnit_g 2).1 (hUnit_g 2).2.1 (hUnit_g 2).2.2.1).comp (hCont_coord 2)
    have hΓ_left : ∀ x : R3, Γ_inv (Γ_fwd x) = x := by
      intro x; ext i; rw [hΓinv_apply, hΓ_apply, (hFG_inv i (x i)).1]
    have hΓ_right : ∀ y : R3, Γ_fwd (Γ_inv y) = y := by
      intro y; ext i; rw [hΓ_apply, hΓinv_apply, (hFG_inv i (y i)).2]
    have hΓ_shift : ∀ (x : R3) (k : Fin 3 → ℤ), Γ_fwd (x + zVec3 k) = Γ_fwd x + zVec3 k := by
      intro x k; ext i
      rw [hΓ_apply]
      change perLift (f_unit i) (x i + (k i : ℝ)) = Γ_fwd x i + (k i : ℝ)
      rw [hΓ_apply]; exact hPerLift_shift (f_unit i) (x i) (k i)
    have hΓ_cube8 : ∀ x ∈ closedCube3 (1 / 8), Γ_fwd x = (8 * r_lin) • x := by
      intro x hx; ext i
      rw [hΓ_apply]
      change perLift (f_unit i) (x i) = 8 * r_lin * x i
      rcases abs_le.mp (hx i) with ⟨hlo, hhi⟩
      by_cases h0 : 0 ≤ x i
      · have hmem : x i ∈ Set.Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1) := by
          push_cast; exact ⟨h0, by linarith⟩
        rw [hPerLift_Icc (f_unit i) (hUnit_f i).2.1 (hUnit_f i).2.2.1 0 (x i) hmem]
        push_cast; rw [zero_add, sub_zero]
        dsimp [f_unit, pl5]
        simp only [hhi, ↓reduceIte]; dsimp [segMap]; ring
      · have h0' : x i < 0 := not_le.mp h0
        have hmem : x i ∈ Set.Icc ((-1 : ℤ) : ℝ) (((-1 : ℤ) : ℝ) + 1) := by
          push_cast; exact ⟨by linarith, by linarith⟩
        rw [hPerLift_Icc (f_unit i) (hUnit_f i).2.1 (hUnit_f i).2.2.1 (-1) (x i) hmem]
        push_cast
        rcases eq_or_lt_of_le hlo with hEq | hGt
        · rw [← hEq]
          dsimp [f_unit, pl5, segMap]
          norm_num
          ring
        · dsimp [f_unit, pl5]
          simp only [show ¬ (x i - (-1 : ℝ) ≤ 1 / 8) by linarith,
            show ¬ (x i - (-1 : ℝ) ≤ 15 / 32) by linarith,
            show ¬ (x i - (-1 : ℝ) ≤ 17 / 32) by linarith,
            show ¬ (x i - (-1 : ℝ) ≤ 7 / 8) by linarith, ↓reduceIte]
          dsimp [segMap]; ring
    have hΓ_maps_Uraw : ∀ x : R3, torus3Proj x ∈ M_imm → Γ_fwd x ∈ U_raw := by
      rintro x hx_imm ⟨k, hk⟩
      apply hx_imm
      refine ⟨x - zVec3 k, ?_, ?_⟩
      · intro i
        have hki := hk i
        rw [hΓ_apply] at hki
        rcases abs_le.mp hki with ⟨h1, h2⟩
        obtain ⟨hrd, hd5⟩ := hd_bounds' i
        set s_i := F_coord i (x i) - (k i : ℝ)
        have hs_lo : δ_vec i ≤ s_i := by dsimp [s_i]; linarith
        have hs_hi : s_i ≤ 1 - δ_vec i := by dsimp [s_i]; linarith
        have hs_Icc : s_i ∈ Set.Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1) := by
          push_cast; exact ⟨by linarith, by linarith⟩
        have hGs_eq : G_coord i s_i = x i - (k i : ℝ) := by
          have hshift := hPerLift_shift (g_unit i) (F_coord i (x i)) (-k i)
          push_cast at hshift
          change G_coord i (F_coord i (x i) + -(k i : ℝ)) = G_coord i (F_coord i (x i)) + -(k i : ℝ) at hshift
          rw [← sub_eq_add_neg, ← sub_eq_add_neg, (hFG_inv i (x i)).1] at hshift
          exact hshift
        have hGs_unit : G_coord i s_i = g_unit i s_i := by
          change perLift (g_unit i) s_i = g_unit i s_i
          rw [hPerLift_Icc (g_unit i) (hUnit_g i).2.1 (hUnit_g i).2.2.1 0 s_i hs_Icc]
          simp
        obtain ⟨_, _, _, hg_d, hg_1d, hMg, _⟩ := hUnit_g i
        have hlo_x : 15 / 32 ≤ x i - (k i : ℝ) := by
          rw [← hGs_eq, hGs_unit, ← hg_d]; exact hMg _ _ hs_lo
        have hhi_x : x i - (k i : ℝ) ≤ 17 / 32 := by
          rw [← hGs_eq, hGs_unit, ← hg_1d]; exact hMg _ _ hs_hi
        change |x i - (k i : ℝ) - 1 / 2| ≤ 1 / 32
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · symm
        exact (hProj_eq_iff _ _).mpr ⟨k, by ext i; simp [zVec3]⟩

    have hν_pos : 0 < ν := by dsimp [ν]; exact mul_pos (by linarith) hμ.1
    have hν_lt_half : ν < 1 / 2 := by
      dsimp [ν]
      have h8r : 8 * r_lin < 1 / 2 := by linarith
      nlinarith [hμ.1, hμ.2]
    let cube2Scale1D (a b t : ℝ) : ℝ :=
      if t ≤ -2 then t
      else if t ≤ -a then segMap (-2) (-a) (-2) (-b) t
      else if t ≤ a then segMap (-a) a (-b) b t
      else if t ≤ 2 then segMap a 2 b 2 t
      else t
    have hCube2_props : ∀ (a b : ℝ), 0 < a → a < 2 → 0 < b → b < 2 →
        Continuous (cube2Scale1D a b) ∧
        (∀ t : ℝ, |t| < 2 → |cube2Scale1D a b t| < 2) ∧
        (∀ t : ℝ, |t| ≤ a → cube2Scale1D a b t = (b / a) * t) ∧
        (∀ t : ℝ, cube2Scale1D b a (cube2Scale1D a b t) = t) := by
      intro a b ha ha2 hb hb2
      let p_ab := pl5 (-3) (-2) (-a) a 2 3 (-3) (-2) (-b) b 2 3
      let p_ba := pl5 (-3) (-2) (-b) b 2 3 (-3) (-2) (-a) a 2 3
      obtain ⟨hC_mid, _, hm2, _, _, hp2, _, _, hSM_mid, hInv_mid⟩ :=
        hPL5_props (-3) (-2) (-a) a 2 3 (-3) (-2) (-b) b 2 3
          (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
          (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
      have hEq_pl5 : cube2Scale1D a b = p_ab := by
        funext t
        dsimp [cube2Scale1D, p_ab, pl5]
        by_cases h1 : t ≤ -2
        · simp only [h1, ↓reduceIte]; dsimp [segMap]; ring
        · simp only [h1, ↓reduceIte]
          by_cases h2 : t ≤ -a
          · simp [h2]
          · simp only [h2, ↓reduceIte]
            by_cases h3 : t ≤ a
            · simp [h3]
            · simp only [h3, ↓reduceIte]
              by_cases h4 : t ≤ 2
              · simp [h4]
              · simp only [h4, ↓reduceIte]; dsimp [segMap]; ring
      have hEq_inv : cube2Scale1D b a = p_ba := by
        funext t
        dsimp [cube2Scale1D, p_ba, pl5]
        by_cases h1 : t ≤ -2
        · simp only [h1, ↓reduceIte]; dsimp [segMap]; ring
        · simp only [h1, ↓reduceIte]
          by_cases h2 : t ≤ -b
          · simp [h2]
          · simp only [h2, ↓reduceIte]
            by_cases h3 : t ≤ b
            · simp [h3]
            · simp only [h3, ↓reduceIte]
              by_cases h4 : t ≤ 2
              · simp [h4]
              · simp only [h4, ↓reduceIte]; dsimp [segMap]; ring
      refine ⟨hEq_pl5 ▸ hC_mid, ?_, ?_, fun t => by rw [hEq_pl5, hEq_inv]; exact hInv_mid t⟩
      · intro t ht
        rw [hEq_pl5]
        rcases abs_lt.mp ht with ⟨ht_lo, ht_hi⟩
        refine abs_lt.mpr ⟨?_, ?_⟩
        · calc -2 = p_ab (-2) := hm2.symm
            _ < p_ab t := hSM_mid (-2) t ht_lo
        · calc p_ab t < p_ab 2 := hSM_mid t 2 ht_hi
            _ = 2 := hp2
      · intro t ht
        rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
        dsimp [cube2Scale1D]
        simp only [show ¬ t ≤ -2 by linarith, ↓reduceIte]
        rcases eq_or_lt_of_le ht_lo with hEq | hGt
        · rw [← hEq]
          simp only [le_rfl, ↓reduceIte, hSeg_right (-2) (-a) (-2) (-b) (by linarith)]
          have ha_ne : a ≠ 0 := ne_of_gt ha
          field_simp [ha_ne]
        · simp only [not_le.mpr hGt, ht_hi, ↓reduceIte]
          dsimp [segMap]
          have ha_ne : a - -a ≠ 0 := by linarith
          have ha_ne0 : a ≠ 0 := ne_of_gt ha
          field_simp [ha_ne, ha_ne0]; ring

    obtain ⟨hC_β1, hMaps_β1, hLin_β1, hInv_β1⟩ :=
      hCube2_props (ν / 8) (1 / 8) (by linarith) (by linarith) (by norm_num) (by norm_num)
    obtain ⟨hC_βinv1, _, _, hInv_βinv1⟩ :=
      hCube2_props (1 / 8) (ν / 8) (by norm_num) (by norm_num) (by linarith) (by linarith)

    let β_tgt : R3 → R3 := fun y =>
      mkR3 (cube2Scale1D (ν / 8) (1 / 8) (y 0))
           (cube2Scale1D (ν / 8) (1 / 8) (y 1))
           (cube2Scale1D (ν / 8) (1 / 8) (y 2))
    let β_tgt_inv : R3 → R3 := fun w =>
      mkR3 (cube2Scale1D (1 / 8) (ν / 8) (w 0))
           (cube2Scale1D (1 / 8) (ν / 8) (w 1))
           (cube2Scale1D (1 / 8) (ν / 8) (w 2))
    have hβ_apply : ∀ (y : R3) (i : Fin 3), β_tgt y i = cube2Scale1D (ν / 8) (1 / 8) (y i) := by
      intro y i; fin_cases i <;> rfl
    have hβinv_apply : ∀ (w : R3) (i : Fin 3), β_tgt_inv w i = cube2Scale1D (1 / 8) (ν / 8) (w i) := by
      intro w i; fin_cases i <;> rfl
    have hCont_β : Continuous β_tgt := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [mkR3] <;> exact hC_β1.comp (hCont_coord _)
    have hCont_βinv : Continuous β_tgt_inv := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [mkR3] <;> exact hC_βinv1.comp (hCont_coord _)

    refine ⟨hCont_proj, hSurj_proj, hOpen_proj, hQuot_proj, hProj_eq_iff, hOpen_Mimm,
      Γ_fwd, Γ_inv, β_tgt, β_tgt_inv, hCont_Γfwd, hCont_Γinv, hΓ_left, hΓ_right,
      hΓ_shift, hΓ_cube8, hΓ_maps_Uraw, hCont_β, hCont_βinv,
      fun x => by ext i; rw [hβinv_apply, hβ_apply, hInv_β1],
      fun y => by ext i; rw [hβ_apply, hβinv_apply, hInv_βinv1],
      fun y hy i => by rw [hβ_apply]; exact hMaps_β1 (y i) (hy i),
      fun x hx => ?_⟩
    ext i
    rw [hβ_apply]
    change cube2Scale1D (ν / 8) (1 / 8) (ν * x i) = x i
    have hle : |ν * x i| ≤ ν / 8 := by
      rw [abs_mul, abs_of_pos hν_pos]
      nlinarith [hx i]
    rw [hLin_β1 (ν * x i) hle]
    have hν_ne : ν ≠ 0 := ne_of_gt hν_pos
    field_simp [hν_ne]

  obtain ⟨δ₁, δ₂, F_raw, hδ₁, hδ₂, hCD_Fraw, hPer_Fraw, hInj_Fraw⟩ := hBlock2
  obtain ⟨r_lin, μ, G_lin, hr_lin, hμ, hCont_Glin, hGlin_in1, hPer_Glin, hGlin_cube, hGlin_chart⟩ :=
    hBlock3 δ₁ δ₂ hδ₁ hδ₂ F_raw hCD_Fraw hPer_Fraw hInj_Fraw
  obtain ⟨hCont_proj, hSurj_proj, hOpen_proj, hQuot_proj, hProj_eq_iff, hOpen_Mimm,
      Γ_fwd, Γ_inv, β_tgt, β_tgt_inv, hCont_Γfwd, hCont_Γinv, hΓ_left, hΓ_right,
      hΓ_shift, hΓ_cube8, hΓ_maps_Uraw, hCont_β, hCont_βinv, hβ_left, hβ_right,
      hMaps_β, hβ_cube8⟩ :=
    hBlock1 δ₁ δ₂ r_lin μ hδ₁ hδ₂ hr_lin hμ

  let zVec3 : (Fin 3 → ℤ) → R3 := fun k => WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))
  let H_per (x : R3) : R3 := β_tgt (G_lin (Γ_fwd x))
  have hCont_Hper : Continuous H_per := hCont_β.comp (hCont_Glin.comp hCont_Γfwd)
  have hHper_per : ∀ (x : R3) (k : Fin 3 → ℤ), H_per (x + zVec3 k) = H_per x := by
    intro x k; dsimp [H_per]; rw [hΓ_shift, hPer_Glin]
  have hHper_in2 : ∀ x : R3, H_per x ∈ openCube3 2 := by
    intro x
    refine hMaps_β fun i => lt_trans (hGlin_in1 (Γ_fwd x) i) (by norm_num)

  let ι₃ (p : Torus3) : R3 := H_per (Function.surjInv hSurj_proj p)
  have hι_proj : ∀ x : R3, ι₃ (torus3Proj x) = H_per x := by
    intro x
    have hEq : torus3Proj (Function.surjInv hSurj_proj (torus3Proj x)) = torus3Proj x :=
      Function.surjInv_eq hSurj_proj (torus3Proj x)
    obtain ⟨k, hk⟩ := (hProj_eq_iff _ _).mp hEq
    dsimp [ι₃]; rw [hk, hHper_per]
  have hCont_ι : Continuous ι₃ :=
    (hQuot_proj.continuous_iff).mpr (by rw [show ι₃ ∘ torus3Proj = H_per from funext hι_proj]; exact hCont_Hper)

  let M_imm : Set Torus3 := (punctureBox3 (1 / 32))ᶜ
  refine ⟨ι₃, hCont_ι.continuousOn, ?_, ?_, ?_⟩
  · intro p _
    obtain ⟨x, rfl⟩ := hSurj_proj p
    rw [hι_proj]; exact hHper_in2 x
  · intro x hx
    rw [hι_proj]; dsimp [H_per]
    have h8r_pos : 0 < 8 * r_lin := by linarith [hr_lin.1]
    have hu_mem : (8 * r_lin) • x ∈ closedCube3 r_lin := by
      intro i
      change |8 * r_lin * x i| ≤ r_lin
      rw [abs_mul, abs_of_pos h8r_pos]
      nlinarith [hx i]
    rw [hΓ_cube8 x hx, hGlin_cube _ hu_mem, smul_smul,
        show μ * (8 * r_lin) = 8 * r_lin * μ by ring, hβ_cube8 x hx]
  · intro p hp
    obtain ⟨x₀, rfl⟩ := hSurj_proj p
    obtain ⟨φ, hy₀_src, hφ_coe⟩ := hGlin_chart (Γ_fwd x₀) (hΓ_maps_Uraw x₀ hp)
    let W_x : Set R3 := Γ_fwd ⁻¹' φ.source ∩ torus3Proj ⁻¹' M_imm
    have hOpen_Wx : IsOpen W_x :=
      (φ.open_source.preimage hCont_Γfwd).inter (hOpen_Mimm.preimage hCont_proj)
    have hx₀_Wx : x₀ ∈ W_x := ⟨hy₀_src, hp⟩
    let U : Set Torus3 := torus3Proj '' W_x
    have hOpen_U : IsOpen U := hOpen_proj W_x hOpen_Wx
    have hp_U : torus3Proj x₀ ∈ U := ⟨x₀, hx₀_Wx, rfl⟩
    have hU_sub : U ⊆ M_imm := by rintro _ ⟨x, hx, rfl⟩; exact hx.2

    have hΓ_img_eq : Γ_fwd '' W_x = Γ_inv ⁻¹' W_x := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; simp [hΓ_left, hx]
      · intro hz; exact ⟨Γ_inv z, hz, hΓ_right z⟩
    have hOpen_ΓWx : IsOpen (Γ_fwd '' W_x) := by
      rw [hΓ_img_eq]; exact hOpen_Wx.preimage hCont_Γinv
    have hSub_src : Γ_fwd '' W_x ⊆ φ.source := by
      rintro _ ⟨x, hx, rfl⟩; exact hx.1
    let V_g : Set R3 := φ '' (Γ_fwd '' W_x)
    have hOpen_Vg : IsOpen V_g := φ.isOpen_image_of_subset_source hOpen_ΓWx hSub_src
    have hVg_sub_tgt : V_g ⊆ φ.target := by
      rintro _ ⟨z, hz, rfl⟩; exact φ.map_source (hSub_src hz)
    have hImg_eq : ι₃ '' U = β_tgt_inv ⁻¹' V_g := by
      ext w; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [hι_proj]; dsimp [H_per]
        rw [Set.mem_preimage, hβ_left, ← hφ_coe]
        exact ⟨Γ_fwd x, ⟨x, hx, rfl⟩, rfl⟩
      · intro hw
        rcases hw with ⟨_, ⟨x, hx, rfl⟩, hφx⟩
        refine ⟨torus3Proj x, ⟨x, hx, rfl⟩, ?_⟩
        rw [hι_proj]; dsimp [H_per]
        rw [← hφ_coe, hφx, hβ_right]
    have hOpen_img : IsOpen (ι₃ '' U) := by
      rw [hImg_eq]; exact hOpen_Vg.preimage hCont_βinv

    let ψ_loc (w : R3) : Torus3 := torus3Proj (Γ_inv (φ.symm (β_tgt_inv w)))
    have hCont_ψ : ContinuousOn ψ_loc (ι₃ '' U) := by
      have hCont_symm : ContinuousOn (fun w => φ.symm (β_tgt_inv w)) (ι₃ '' U) :=
        φ.continuousOn_symm.comp hCont_βinv.continuousOn fun w hw => by
          rw [hImg_eq] at hw; exact hVg_sub_tgt hw
      exact (hCont_proj.comp hCont_Γinv).comp_continuousOn hCont_symm

    refine ⟨U, ψ_loc, hOpen_U, hp_U, hU_sub, hOpen_img, hCont_ψ, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      dsimp [ψ_loc]
      rw [hι_proj]; dsimp [H_per]
      rw [hβ_left, ← hφ_coe, φ.left_inv hx.1, hΓ_left]
    · intro y hy
      rcases hy with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hι_proj x]
      dsimp [ψ_loc, H_per]
      rw [hβ_left, ← hφ_coe, φ.left_inv hx.1, hΓ_left, hι_proj x]
      dsimp [H_per]; rw [← hφ_coe]


theorem punctured_collar_and_cube_ball_homeos : (∀ (c : R3) (ρ : ℝ), 0 < ρ →
      ∃ (c2b b2c : R3 → R3),
        ContinuousOn c2b (closedCube3 1) ∧
        ContinuousOn b2c (Metric.closedBall c ρ) ∧
        Set.MapsTo c2b (closedCube3 1) (Metric.closedBall c ρ) ∧
        Set.MapsTo b2c (Metric.closedBall c ρ) (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, b2c (c2b x) = x) ∧
        (∀ y ∈ Metric.closedBall c ρ, c2b (b2c y) = y) ∧
        c2b '' openCube3 1 = Metric.ball c ρ) ∧
    (∃ (μ μ_inv : R3 → R3),
      let u₀ := BraidClosure.mkR3 (9 / 8) 0 0
      let p_N : R3 := 0
      let p_S := BraidClosure.mkR3 1 0 0
      let S_punc := (openCube3 (5 / 4) \ closedCube3 (3 / 4)) \ {u₀}
      let T_punc : Set R3 := ({p_N, p_S} : Set R3)ᶜ
      ContinuousOn μ S_punc ∧
      ContinuousOn μ_inv T_punc ∧
      Set.MapsTo μ S_punc T_punc ∧
      Set.MapsTo μ_inv T_punc S_punc ∧
      (∀ u ∈ S_punc, μ_inv (μ u) = u) ∧
      (∀ w ∈ T_punc, μ (μ_inv w) = w) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∀ u ∈ openCube3 (3 / 4 + δ) \ closedCube3 (3 / 4), ‖μ u - p_N‖ < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∀ u ∈ openCube3 (5 / 4) \ closedCube3 (5 / 4 - δ), ‖μ u - p_S‖ < ε) ∧
      (∀ R : ℝ, 0 < R → ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ u ∈ S_punc, ‖u - u₀‖ < δ₀ → R < ‖μ u‖)) ∧
    (∃ (lam_in lam_in_inv : R3 → R3),
      let C_in := closedCube3 1 \ openCube3 (3 / 4)
      let K_in := closedCube3 (3 / 4) \ openCube3 (3 / 4)
      ContinuousOn lam_in C_in ∧
      Set.MapsTo lam_in C_in (closedCube3 1) ∧
      (∀ u ∈ K_in, lam_in u = 0) ∧
      (∀ u ∈ closedCube3 1 \ openCube3 1, lam_in u = u) ∧
      (∀ u ∈ C_in \ K_in, lam_in u ≠ 0 ∧ lam_in_inv (lam_in u) = u) ∧
      (∀ x ∈ closedCube3 1 \ ({0} : Set R3),
        lam_in_inv x ∈ C_in \ K_in ∧ lam_in (lam_in_inv x) = x)) :=
by
  classical
  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hSup_zero : supNorm3 0 = 0 := by
    simp [supNorm3]
  have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
    intro x i
    fin_cases i
    · change |x 0| ≤ supNorm3 x
      exact le_max_left (|x 0|) _
    · change |x 1| ≤ supNorm3 x
      exact le_trans (le_max_left (|x 1|) (|x 2|)) (le_max_right (|x 0|) _)
    · change |x 2| ≤ supNorm3 x
      exact le_trans (le_max_right (|x 1|) (|x 2|)) (le_max_right (|x 0|) _)
  have hSup_nonneg : ∀ x : R3, 0 ≤ supNorm3 x :=
    fun x => le_trans (abs_nonneg (x 0)) (hCoord_le_sup x 0)
  have hSup_le_norm : ∀ x : R3, supNorm3 x ≤ ‖x‖ := by
    intro x
    have hcoord : ∀ i : Fin 3, |x i| ≤ ‖x‖ := fun i => by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  have hNorm_le_two_sup : ∀ x : R3, ‖x‖ ≤ 2 * supNorm3 x := by
    intro x
    have hB0 : 0 ≤ supNorm3 x := hSup_nonneg x
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (supNorm3 x) ^ 2 := by
      intro i
      have hi : |x i| ≤ supNorm3 x := hCoord_le_sup x i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hSup_eq_zero_iff : ∀ x : R3, supNorm3 x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      have hle : ‖x‖ ≤ 0 := by linarith [hNorm_le_two_sup x]
      exact norm_le_zero_iff.mp hle
    · rintro rfl
      exact hSup_zero
  have hSup_pos_iff : ∀ x : R3, 0 < supNorm3 x ↔ x ≠ 0 := by
    intro x
    constructor
    · intro h hx
      subst hx
      linarith [hSup_zero]
    · intro hx
      exact lt_of_le_of_ne (hSup_nonneg x) (fun h => hx ((hSup_eq_zero_iff x).mp h.symm))
  have hSup_smul : ∀ (a : ℝ) (x : R3), 0 ≤ a → supNorm3 (a • x) = a * supNorm3 x := by
    intro a x ha
    dsimp only [supNorm3]
    have h : ∀ i : Fin 3, |(a • x) i| = a * |x i| := by
      intro i
      change |a * x i| = a * |x i|
      rw [abs_mul, abs_of_nonneg ha]
    rw [h 0, h 1, h 2, ← mul_max_of_nonneg _ _ ha, ← mul_max_of_nonneg _ _ ha]
  have hOpenCube_iff : ∀ (r : ℝ) (x : R3), x ∈ openCube3 r ↔ supNorm3 x < r := by
    intro r x
    constructor
    · intro hx
      exact max_lt (hx 0) (max_lt (hx 1) (hx 2))
    · intro h i
      exact lt_of_le_of_lt (hCoord_le_sup x i) h
  have hClosedCube_iff : ∀ (r : ℝ) (x : R3), x ∈ closedCube3 r ↔ supNorm3 x ≤ r := by
    intro r x
    constructor
    · intro hx
      exact max_le (hx 0) (max_le (hx 1) (hx 2))
    · intro h i
      exact le_trans (hCoord_le_sup x i) h

  
  have hConj1 : ∀ (c : R3) (ρ : ℝ), 0 < ρ →
      ∃ (c2b b2c : R3 → R3),
        ContinuousOn c2b (closedCube3 1) ∧
        ContinuousOn b2c (Metric.closedBall c ρ) ∧
        Set.MapsTo c2b (closedCube3 1) (Metric.closedBall c ρ) ∧
        Set.MapsTo b2c (Metric.closedBall c ρ) (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, b2c (c2b x) = x) ∧
        (∀ y ∈ Metric.closedBall c ρ, c2b (b2c y) = y) ∧
        c2b '' openCube3 1 = Metric.ball c ρ := by
    intro c ρ hρ
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    let c2b : R3 → R3 := fun x => c + (ρ * supNorm3 x / ‖x‖) • x
    let b2c : R3 → R3 := fun y => (‖y - c‖ / (ρ * supNorm3 (y - c))) • (y - c)
    have hc2b_zero : c2b 0 = c := by simp [c2b]
    have hb2c_center : b2c c = 0 := by simp [b2c]
    have hc2b_norm : ∀ x : R3, ‖c2b x - c‖ = ρ * supNorm3 x := by
      intro x
      dsimp only [c2b]
      rw [add_sub_cancel_left]
      by_cases hx : x = 0
      · subst hx
        simp [hSup_zero]
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hα : 0 ≤ ρ * supNorm3 x / ‖x‖ :=
          div_nonneg (mul_nonneg (le_of_lt hρ) (hSup_nonneg x)) (le_of_lt hnx)
        rw [norm_smul, Real.norm_of_nonneg hα, div_mul_cancel₀ _ (ne_of_gt hnx)]
    have hb2c_sup : ∀ y : R3, supNorm3 (b2c y) = ‖y - c‖ / ρ := by
      intro y
      dsimp only [b2c]
      by_cases hy : y = c
      · subst hy
        simp [hSup_zero]
      · have hd : y - c ≠ 0 := sub_ne_zero.mpr hy
        have hs : 0 < supNorm3 (y - c) := (hSup_pos_iff (y - c)).mpr hd
        have hs_ne : supNorm3 (y - c) ≠ 0 := ne_of_gt hs
        have hβ : 0 ≤ ‖y - c‖ / (ρ * supNorm3 (y - c)) :=
          div_nonneg (norm_nonneg _) (le_of_lt (mul_pos hρ hs))
        rw [hSup_smul _ _ hβ]
        field_simp [hρ_ne, hs_ne]
    have hContAt_c2b : ∀ x₀ : R3, ContinuousAt c2b x₀ := by
      intro x₀
      by_cases hx₀ : x₀ = 0
      · subst hx₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε / ρ, div_pos hε hρ, ?_⟩
        intro x hx
        rw [dist_zero_right] at hx
        rw [hc2b_zero, dist_eq_norm, hc2b_norm x]
        calc ρ * supNorm3 x
            ≤ ρ * ‖x‖ := mul_le_mul_of_nonneg_left (hSup_le_norm x) (le_of_lt hρ)
          _ < ρ * (ε / ρ) := mul_lt_mul_of_pos_left hx hρ
          _ = ε := mul_div_cancel₀ ε hρ_ne
      · have hnx₀ : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
        exact continuousAt_const.add
          (((continuousAt_const.mul hCont_sup.continuousAt).div
            continuous_norm.continuousAt hnx₀).smul continuousAt_id)
    have hContAt_b2c : ∀ y₀ : R3, ContinuousAt b2c y₀ := by
      intro y₀
      by_cases hy₀ : y₀ = c
      · subst y₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ρ * ε / 2, div_pos (mul_pos hρ hε) zero_lt_two, ?_⟩
        intro y hy
        rw [dist_eq_norm] at hy
        rw [hb2c_center, dist_zero_right]
        have hdiv : ‖y - c‖ / ρ < (ρ * ε / 2) / ρ := div_lt_div_of_pos_right hy hρ
        have hsimp : (ρ * ε / 2) / ρ = ε / 2 := by field_simp [hρ_ne]
        linarith [hNorm_le_two_sup (b2c y), hb2c_sup y]
      · have hd₀ : y₀ - c ≠ 0 := sub_ne_zero.mpr hy₀
        have hs₀ : 0 < supNorm3 (y₀ - c) := (hSup_pos_iff (y₀ - c)).mpr hd₀
        have hden : ρ * supNorm3 (y₀ - c) ≠ 0 := ne_of_gt (mul_pos hρ hs₀)
        have hSub : Continuous (fun y : R3 => y - c) := continuous_id.sub continuous_const
        exact (((continuous_norm.comp hSub).continuousAt.div
          (continuousAt_const.mul (hCont_sup.comp hSub).continuousAt) hden).smul
          hSub.continuousAt)
    have hLeft_all : ∀ x : R3, b2c (c2b x) = x := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [c2b, b2c]
      · have hs : 0 < supNorm3 x := (hSup_pos_iff x).mpr hx
        have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hs_ne : supNorm3 x ≠ 0 := ne_of_gt hs
        have hn_ne : ‖x‖ ≠ 0 := ne_of_gt hn
        have hα : 0 ≤ ρ * supNorm3 x / ‖x‖ :=
          div_nonneg (mul_nonneg (le_of_lt hρ) (le_of_lt hs)) (le_of_lt hn)
        have hdiff : c2b x - c = (ρ * supNorm3 x / ‖x‖) • x := add_sub_cancel_left c _
        have hsup_d : supNorm3 (c2b x - c) = (ρ * supNorm3 x / ‖x‖) * supNorm3 x := by
          rw [hdiff, hSup_smul _ _ hα]
        dsimp only [b2c]
        rw [hc2b_norm x, hsup_d]
        rw [hdiff, smul_smul]
        have hsc : (ρ * supNorm3 x / (ρ * (ρ * supNorm3 x / ‖x‖ * supNorm3 x))) *
            (ρ * supNorm3 x / ‖x‖) = 1 := by
          field_simp [hρ_ne, hs_ne, hn_ne]
        rw [hsc, one_smul]
    have hRight_all : ∀ y : R3, c2b (b2c y) = y := by
      intro y
      by_cases hy : y = c
      · subst hy
        simp [c2b, b2c]
      · have hd : y - c ≠ 0 := sub_ne_zero.mpr hy
        have hs : 0 < supNorm3 (y - c) := (hSup_pos_iff (y - c)).mpr hd
        have hn : 0 < ‖y - c‖ := norm_pos_iff.mpr hd
        have hs_ne : supNorm3 (y - c) ≠ 0 := ne_of_gt hs
        have hn_ne : ‖y - c‖ ≠ 0 := ne_of_gt hn
        have hβ : 0 ≤ ‖y - c‖ / (ρ * supNorm3 (y - c)) :=
          div_nonneg (le_of_lt hn) (le_of_lt (mul_pos hρ hs))
        have hnorm_b : ‖b2c y‖ = (‖y - c‖ / (ρ * supNorm3 (y - c))) * ‖y - c‖ := by
          dsimp only [b2c]
          rw [norm_smul, Real.norm_of_nonneg hβ]
        dsimp only [c2b]
        rw [hb2c_sup y, hnorm_b]
        dsimp only [b2c]
        rw [smul_smul]
        have hsc : (ρ * (‖y - c‖ / ρ) / (‖y - c‖ / (ρ * supNorm3 (y - c)) * ‖y - c‖)) *
            (‖y - c‖ / (ρ * supNorm3 (y - c))) = 1 := by
          field_simp [hρ_ne, hs_ne, hn_ne]
        rw [hsc, one_smul, add_sub_cancel]
    refine ⟨c2b, b2c,
      continuousOn_of_forall_continuousAt (fun x _ => hContAt_c2b x),
      continuousOn_of_forall_continuousAt (fun y _ => hContAt_b2c y),
      ?_, ?_,
      fun x _ => hLeft_all x,
      fun y _ => hRight_all y,
      ?_⟩
    · intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, hc2b_norm x]
      have hx' : supNorm3 x ≤ 1 := (hClosedCube_iff 1 x).mp hx
      nlinarith
    · intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      rw [hClosedCube_iff, hb2c_sup y]
      exact (div_le_one hρ).mpr hy
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm, hc2b_norm x]
        have hx' : supNorm3 x < 1 := (hOpenCube_iff 1 x).mp hx
        nlinarith
      · intro hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        refine ⟨b2c y, ?_, hRight_all y⟩
        rw [hOpenCube_iff, hb2c_sup y]
        exact (div_lt_one hρ).mpr hy

  
  have hConj2 : ∃ (μ μ_inv : R3 → R3),
      let u₀ := BraidClosure.mkR3 (9 / 8) 0 0
      let p_N : R3 := 0
      let p_S := BraidClosure.mkR3 1 0 0
      let S_punc := (openCube3 (5 / 4) \ closedCube3 (3 / 4)) \ {u₀}
      let T_punc : Set R3 := ({p_N, p_S} : Set R3)ᶜ
      ContinuousOn μ S_punc ∧
      ContinuousOn μ_inv T_punc ∧
      Set.MapsTo μ S_punc T_punc ∧
      Set.MapsTo μ_inv T_punc S_punc ∧
      (∀ u ∈ S_punc, μ_inv (μ u) = u) ∧
      (∀ w ∈ T_punc, μ (μ_inv w) = w) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∀ u ∈ openCube3 (3 / 4 + δ) \ closedCube3 (3 / 4), ‖μ u - p_N‖ < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∀ u ∈ openCube3 (5 / 4) \ closedCube3 (5 / 4 - δ), ‖μ u - p_S‖ < ε) ∧
      (∀ R : ℝ, 0 < R → ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ u ∈ S_punc, ‖u - u₀‖ < δ₀ → R < ‖μ u‖) := by
    let u₀ : R3 := BraidClosure.mkR3 (9 / 8) 0 0
    let p_N : R3 := 0
    let p_S : R3 := BraidClosure.mkR3 1 0 0
    let S_open : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
    let S_punc : Set R3 := S_open \ {u₀}
    let T_punc : Set R3 := ({p_N, p_S} : Set R3)ᶜ
    have hpS_0 : p_S 0 = 1 := by simp [p_S, BraidClosure.mkR3]
    have hpS_1 : p_S 1 = 0 := by simp [p_S, BraidClosure.mkR3]
    have hpS_2 : p_S 2 = 0 := by simp [p_S, BraidClosure.mkR3]
    have hpS_ne_zero : p_S ≠ 0 := by
      intro h
      have h0 : p_S 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h
      rw [hpS_0] at h0
      simp at h0
    have hpN_ne_pS : p_N ≠ p_S := fun h => hpS_ne_zero h.symm
    have hNorm_pS : ‖p_S‖ = 1 := by
      have hsq : ‖p_S‖ ^ 2 = ∑ i : Fin 3, ‖p_S.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) p_S
      rw [Fin.sum_univ_three] at hsq
      have h0' : ‖p_S.ofLp 0‖ ^ 2 = |p_S 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖p_S.ofLp 1‖ ^ 2 = |p_S 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖p_S.ofLp 2‖ ^ 2 = |p_S 2| ^ 2 := by simp [Real.norm_eq_abs]
      rw [h0', h1', h2', hpS_0, hpS_1, hpS_2] at hsq
      norm_num at hsq
      rcases hsq with h | h
      · exact h
      · linarith [norm_nonneg p_S]
    have hu₀_0 : u₀ 0 = 9 / 8 := by simp [u₀, BraidClosure.mkR3]
    have hu₀_1 : u₀ 1 = 0 := by simp [u₀, BraidClosure.mkR3]
    have hu₀_2 : u₀ 2 = 0 := by simp [u₀, BraidClosure.mkR3]
    have hSup_u₀ : supNorm3 u₀ = 9 / 8 := by
      dsimp only [supNorm3]
      rw [hu₀_0, hu₀_1, hu₀_2]
      norm_num
    have hu₀_eq_smul : u₀ = (9 / 8 : ℝ) • p_S := by
      ext i
      fin_cases i <;> simp [u₀, p_S, BraidClosure.mkR3]
    have hMem_Sopen : ∀ u : R3, u ∈ S_open ↔ 3 / 4 < supNorm3 u ∧ supNorm3 u < 5 / 4 := by
      intro u
      simp only [S_open, Set.mem_diff, hOpenCube_iff, hClosedCube_iff, not_le]
      exact and_comm
    have hu₀_in_Sopen : u₀ ∈ S_open := by
      rw [hMem_Sopen, hSup_u₀]
      norm_num
    have hMem_Tpunc : ∀ w : R3, w ∈ T_punc ↔ w ≠ p_N ∧ w ≠ p_S := by
      intro w
      simp only [T_punc, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    let σ_rad : R3 → R3 :=
      fun u => ((supNorm3 u - 3 / 4) / (3 * (5 / 4 - supNorm3 u) * supNorm3 u)) • u
    let σ_rad_inv : R3 → R3 :=
      fun v => ((3 + 15 * supNorm3 v) / (4 * (1 + 3 * supNorm3 v) * supNorm3 v)) • v
    have hCont_σ : ContinuousOn σ_rad S_open := by
      refine (((hCont_sup.continuousOn.sub continuousOn_const).div
        ((continuousOn_const.mul (continuousOn_const.sub hCont_sup.continuousOn)).mul
          hCont_sup.continuousOn) ?_).smul continuousOn_id)
      intro u hu
      change 3 * (5 / 4 - supNorm3 u) * supNorm3 u ≠ 0
      obtain ⟨hlo, hhi⟩ := (hMem_Sopen u).mp hu
      exact ne_of_gt (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
    have hCont_σinv : ContinuousOn σ_rad_inv ({0} : Set R3)ᶜ := by
      refine (((continuousOn_const.add (continuousOn_const.mul hCont_sup.continuousOn)).div
        ((continuousOn_const.mul
          (continuousOn_const.add (continuousOn_const.mul hCont_sup.continuousOn))).mul
          hCont_sup.continuousOn) ?_).smul continuousOn_id)
      intro v hv
      change 4 * (1 + 3 * supNorm3 v) * supNorm3 v ≠ 0
      have hs : 0 < supNorm3 v := (hSup_pos_iff v).mpr hv
      exact ne_of_gt (mul_pos (mul_pos (by norm_num) (by linarith)) hs)
    have hσ_sup : ∀ u ∈ S_open,
        supNorm3 (σ_rad u) = (supNorm3 u - 3 / 4) / (3 * (5 / 4 - supNorm3 u)) := by
      intro u hu
      obtain ⟨hlo, hhi⟩ := (hMem_Sopen u).mp hu
      have hr_ne : supNorm3 u ≠ 0 := by linarith
      have hd_ne : 3 * (5 / 4 - supNorm3 u) ≠ 0 := by linarith
      have hα : 0 ≤ (supNorm3 u - 3 / 4) / (3 * (5 / 4 - supNorm3 u) * supNorm3 u) :=
        div_nonneg (by linarith) (le_of_lt (mul_pos (by linarith) (by linarith)))
      dsimp only [σ_rad]
      rw [hSup_smul _ _ hα]
      field_simp [hr_ne, hd_ne]
    have hσ_ne_zero : ∀ u ∈ S_open, σ_rad u ≠ 0 := by
      intro u hu
      obtain ⟨hlo, hhi⟩ := (hMem_Sopen u).mp hu
      refine (hSup_pos_iff (σ_rad u)).mp ?_
      rw [hσ_sup u hu]
      exact div_pos (by linarith) (by linarith)
    have hσ_left_inv : ∀ u ∈ S_open, σ_rad_inv (σ_rad u) = u := by
      intro u hu
      obtain ⟨hlo, hhi⟩ := (hMem_Sopen u).mp hu
      set r : ℝ := supNorm3 u
      set s : ℝ := supNorm3 (σ_rad u)
      have hs_eq : s = (r - 3 / 4) / (3 * (5 / 4 - r)) := hσ_sup u hu
      have hr_ne : r ≠ 0 := by linarith
      have hd_ne : 3 * (5 / 4 - r) ≠ 0 := by linarith
      have h54_ne : 5 - 4 * r ≠ 0 := by linarith
      have hs_pos : 0 < s := by
        rw [hs_eq]
        exact div_pos (by linarith) (by linarith)
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have h1s_ne : 1 + 3 * s ≠ 0 := by linarith
      have hrel1 : 3 * (5 / 4 - r) * s = r - 3 / 4 := by
        rw [hs_eq]
        exact mul_div_cancel₀ _ hd_ne
      have hrel2 : 3 + 15 * s = 4 * (1 + 3 * s) * r := by linarith
      dsimp only [σ_rad_inv, σ_rad]
      change ((3 + 15 * s) / (4 * (1 + 3 * s) * s)) •
        (((r - 3 / 4) / (3 * (5 / 4 - r) * r)) • u) = u
      rw [smul_smul, hrel2, ← hrel1]
      have hsc : (4 * (1 + 3 * s) * r / (4 * (1 + 3 * s) * s)) *
          (3 * (5 / 4 - r) * s / (3 * (5 / 4 - r) * r)) = 1 := by
        field_simp [h1s_ne, hs_ne, hd_ne, h54_ne, hr_ne]
      rw [hsc, one_smul]
    have hσinv_sup : ∀ v : R3, v ≠ 0 →
        supNorm3 (σ_rad_inv v) = (3 + 15 * supNorm3 v) / (4 * (1 + 3 * supNorm3 v)) := by
      intro v hv
      have hs : 0 < supNorm3 v := (hSup_pos_iff v).mpr hv
      have hs_ne : supNorm3 v ≠ 0 := ne_of_gt hs
      have h1s_ne : 4 * (1 + 3 * supNorm3 v) ≠ 0 := by linarith
      have hβ : 0 ≤ (3 + 15 * supNorm3 v) / (4 * (1 + 3 * supNorm3 v) * supNorm3 v) :=
        div_nonneg (by linarith) (le_of_lt (mul_pos (by linarith) hs))
      dsimp only [σ_rad_inv]
      rw [hSup_smul _ _ hβ]
      field_simp [hs_ne, h1s_ne]
    have hσinv_in_Sopen : ∀ v : R3, v ≠ 0 → σ_rad_inv v ∈ S_open := by
      intro v hv
      have hs : 0 < supNorm3 v := (hSup_pos_iff v).mpr hv
      have hden_pos : 0 < 4 * (1 + 3 * supNorm3 v) := by linarith
      rw [hMem_Sopen, hσinv_sup v hv]
      constructor
      · rw [lt_div_iff₀ hden_pos]
        linarith
      · rw [div_lt_iff₀ hden_pos]
        linarith
    have hσ_right_inv : ∀ v : R3, v ≠ 0 → σ_rad (σ_rad_inv v) = v := by
      intro v hv
      set s : ℝ := supNorm3 v
      set r : ℝ := supNorm3 (σ_rad_inv v)
      have hs_pos : 0 < s := (hSup_pos_iff v).mpr hv
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have h1s_ne : 4 * (1 + 3 * s) ≠ 0 := by linarith
      have hr_bounds : 3 / 4 < r ∧ r < 5 / 4 :=
        (hMem_Sopen (σ_rad_inv v)).mp (hσinv_in_Sopen v hv)
      have hr_ne : r ≠ 0 := by linarith [hr_bounds.1]
      have hd_ne : 3 * (5 / 4 - r) ≠ 0 := by linarith [hr_bounds.2]
      have h54_ne : 5 - 4 * r ≠ 0 := by linarith [hr_bounds.2]
      have hr_eq : r = (3 + 15 * s) / (4 * (1 + 3 * s)) := hσinv_sup v hv
      have hrel2 : 4 * (1 + 3 * s) * r = 3 + 15 * s := by
        rw [hr_eq]
        exact mul_div_cancel₀ _ h1s_ne
      have hrel1 : r - 3 / 4 = 3 * (5 / 4 - r) * s := by linarith
      dsimp only [σ_rad, σ_rad_inv]
      change ((r - 3 / 4) / (3 * (5 / 4 - r) * r)) •
        (((3 + 15 * s) / (4 * (1 + 3 * s) * s)) • v) = v
      rw [smul_smul, hrel1, ← hrel2]
      have hsc : (3 * (5 / 4 - r) * s / (3 * (5 / 4 - r) * r)) *
          (4 * (1 + 3 * s) * r / (4 * (1 + 3 * s) * s)) = 1 := by
        field_simp [hd_ne, h54_ne, hr_ne, h1s_ne, hs_ne]
      rw [hsc, one_smul]
    have hσ_u₀ : σ_rad u₀ = p_S := by
      dsimp only [σ_rad]
      rw [hSup_u₀, hu₀_eq_smul, smul_smul]
      norm_num
    have hσinv_pS : σ_rad_inv p_S = u₀ := by
      rw [← hσ_u₀]
      exact hσ_left_inv u₀ hu₀_in_Sopen
    have hMaps_σ : Set.MapsTo σ_rad S_punc T_punc := by
      intro u hu
      rw [hMem_Tpunc]
      refine ⟨hσ_ne_zero u hu.1, ?_⟩
      intro hEq
      apply hu.2
      calc u = σ_rad_inv (σ_rad u) := (hσ_left_inv u hu.1).symm
        _ = σ_rad_inv p_S := by rw [hEq]
        _ = u₀ := hσinv_pS
    have hMaps_σinv : Set.MapsTo σ_rad_inv T_punc S_punc := by
      intro v hv
      obtain ⟨hv0, hvS⟩ := (hMem_Tpunc v).mp hv
      refine ⟨hσinv_in_Sopen v hv0, ?_⟩
      intro hEq
      apply hvS
      calc v = σ_rad (σ_rad_inv v) := (hσ_right_inv v hv0).symm
        _ = σ_rad u₀ := by rw [hEq]
        _ = p_S := hσ_u₀
    let K₀ : R3 → R3 := fun w => p_S + (1 / ‖w - p_S‖ ^ 2) • (w - p_S)
    have hCont_K₀ : ContinuousOn K₀ ({p_S} : Set R3)ᶜ := by
      have hSub : Continuous (fun w : R3 => w - p_S) := continuous_id.sub continuous_const
      refine continuousOn_const.add
        ((continuousOn_const.div (((continuous_norm.comp hSub).pow 2).continuousOn) ?_).smul
          hSub.continuousOn)
      intro w hw
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))
    have hK₀_norm : ∀ w : R3, w ≠ p_S → ‖K₀ w - p_S‖ = 1 / ‖w - p_S‖ := by
      intro w hw
      have hn : 0 < ‖w - p_S‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
      have hn_ne : ‖w - p_S‖ ≠ 0 := ne_of_gt hn
      dsimp only [K₀]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hn_ne]
    have hK₀_ne_pS : ∀ w : R3, w ≠ p_S → K₀ w ≠ p_S := by
      intro w hw
      have hn : 0 < ‖w - p_S‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
      have hpos : 0 < ‖K₀ w - p_S‖ := by
        rw [hK₀_norm w hw]
        exact div_pos one_pos hn
      exact sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt hpos))
    have hK₀_inv : ∀ w : R3, w ≠ p_S → K₀ (K₀ w) = w := by
      intro w hw
      have hn_ne : ‖w - p_S‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
      have hdiff : K₀ w - p_S = (1 / ‖w - p_S‖ ^ 2) • (w - p_S) := add_sub_cancel_left p_S _
      dsimp only [K₀]
      rw [hK₀_norm w hw, hdiff, smul_smul]
      have hsc : (1 / (1 / ‖w - p_S‖) ^ 2) * (1 / ‖w - p_S‖ ^ 2) = 1 := by
        field_simp [hn_ne]
      rw [hsc, one_smul, add_sub_cancel]
    have hK₀_zero : K₀ 0 = 0 := by
      dsimp only [K₀]
      rw [zero_sub, norm_neg, hNorm_pS]
      norm_num
    have hMaps_K₀ : Set.MapsTo K₀ T_punc T_punc := by
      intro w hw
      obtain ⟨hwN, hwS⟩ := (hMem_Tpunc w).mp hw
      rw [hMem_Tpunc]
      refine ⟨?_, hK₀_ne_pS w hwS⟩
      intro h0
      apply hwN
      calc w = K₀ (K₀ w) := (hK₀_inv w hwS).symm
        _ = K₀ 0 := by rw [h0]
        _ = p_N := hK₀_zero
    let μ : R3 → R3 := fun u => K₀ (σ_rad u)
    let μ_inv : R3 → R3 := fun w => σ_rad_inv (K₀ w)
    have hSub_Tpunc_notS : T_punc ⊆ ({p_S} : Set R3)ᶜ :=
      fun w hw => ((hMem_Tpunc w).mp hw).2
    have hSub_Tpunc_not0 : T_punc ⊆ ({0} : Set R3)ᶜ :=
      fun w hw => ((hMem_Tpunc w).mp hw).1
    have hCont_μ : ContinuousOn μ S_punc :=
      show ContinuousOn (K₀ ∘ σ_rad) S_punc from
        (hCont_K₀.mono hSub_Tpunc_notS).comp (hCont_σ.mono Set.diff_subset) hMaps_σ
    have hCont_μinv : ContinuousOn μ_inv T_punc :=
      show ContinuousOn (σ_rad_inv ∘ K₀) T_punc from
        (hCont_σinv.mono hSub_Tpunc_not0).comp (hCont_K₀.mono hSub_Tpunc_notS) hMaps_K₀
    refine ⟨μ, μ_inv, hCont_μ, hCont_μinv,
      hMaps_K₀.comp hMaps_σ, hMaps_σinv.comp hMaps_K₀,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have hσu : σ_rad u ∈ T_punc := hMaps_σ hu
      dsimp only [μ, μ_inv]
      rw [hK₀_inv (σ_rad u) ((hMem_Tpunc _).mp hσu).2, hσ_left_inv u hu.1]
    · intro w hw
      have hKw : K₀ w ∈ T_punc := hMaps_K₀ hw
      dsimp only [μ, μ_inv]
      rw [hσ_right_inv (K₀ w) ((hMem_Tpunc _).mp hKw).1,
        hK₀_inv w ((hMem_Tpunc _).mp hw).2]
    · 
      intro ε hε
      obtain ⟨η, hη, hK₀_at0⟩ :=
        Metric.continuousOn_iff.mp hCont_K₀ 0 hpN_ne_pS ε hε
      let δ : ℝ := min (1 / 16) (η / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_lt : δ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hδ_le1 : δ ≤ 1 / 16 := min_le_left _ _
      have hδ_le2 : δ ≤ η / 2 := min_le_right _ _
      refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, ?_⟩
      intro u hu
      have hr_hi : supNorm3 u < 3 / 4 + δ := (hOpenCube_iff _ u).mp hu.1
      have hr_lo : 3 / 4 < supNorm3 u := not_le.mp (mt (hClosedCube_iff _ u).mpr hu.2)
      have hu_open : u ∈ S_open := by
        rw [hMem_Sopen]
        exact ⟨hr_lo, by linarith⟩
      have hden_gt1 : 1 < 3 * (5 / 4 - supNorm3 u) := by linarith
      have hden_pos : 0 < 3 * (5 / 4 - supNorm3 u) := by linarith
      have hsup_lt : supNorm3 (σ_rad u) < δ := by
        rw [hσ_sup u hu_open, div_lt_iff₀ hden_pos]
        nlinarith
      have hnorm_lt_2δ : ‖σ_rad u‖ < 2 * δ :=
        lt_of_le_of_lt (hNorm_le_two_sup (σ_rad u)) (by linarith)
      have hσ_ne_pS : σ_rad u ≠ p_S := by
        intro hEq
        have h1 : ‖σ_rad u‖ = 1 := by rw [hEq, hNorm_pS]
        linarith
      have hdist_η : dist (σ_rad u) 0 < η := by
        rw [dist_zero_right]
        linarith
      have hclose := hK₀_at0 (σ_rad u) hσ_ne_pS hdist_η
      rw [hK₀_zero, dist_eq_norm] at hclose
      exact hclose
    · 
      intro ε hε
      let δ : ℝ := min (1 / 16) (ε / (8 * ε + 16))
      have hden_ε : 0 < 8 * ε + 16 := by linarith
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hden_ε)
      have hδ_lt : δ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hδ_le1 : δ ≤ 1 / 16 := min_le_left _ _
      have hδ_le2 : δ ≤ ε / (8 * ε + 16) := min_le_right _ _
      have hδ_prod : δ * (8 * ε + 16) ≤ ε := (le_div_iff₀ hden_ε).mp hδ_le2
      refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, ?_⟩
      intro u hu
      have hr_hi : supNorm3 u < 5 / 4 := (hOpenCube_iff _ u).mp hu.1
      have hr_lo : 5 / 4 - δ < supNorm3 u := not_le.mp (mt (hClosedCube_iff _ u).mpr hu.2)
      have hu_open : u ∈ S_open := by
        rw [hMem_Sopen]
        exact ⟨by linarith, hr_hi⟩
      set s : ℝ := supNorm3 (σ_rad u)
      have hs_eq : s = (supNorm3 u - 3 / 4) / (3 * (5 / 4 - supNorm3 u)) := hσ_sup u hu_open
      have hden_pos : 0 < 3 * (5 / 4 - supNorm3 u) := by linarith
      have hs_pos : 0 < s := by
        rw [hs_eq]
        exact div_pos (by linarith) hden_pos
      have hs_mul : s * (3 * (5 / 4 - supNorm3 u)) = supNorm3 u - 3 / 4 := by
        rw [hs_eq]
        exact div_mul_cancel₀ _ (ne_of_gt hden_pos)
      have h8δs : 1 < 8 * δ * s := by nlinarith
      have hs_le_norm : s ≤ ‖σ_rad u‖ := hSup_le_norm (σ_rad u)
      have htri : ‖σ_rad u‖ ≤ ‖σ_rad u - p_S‖ + 1 := by
        calc ‖σ_rad u‖ = ‖(σ_rad u - p_S) + p_S‖ := by rw [sub_add_cancel]
          _ ≤ ‖σ_rad u - p_S‖ + ‖p_S‖ := norm_add_le _ _
          _ = ‖σ_rad u - p_S‖ + 1 := by rw [hNorm_pS]
      have h8δ_diff : 1 - 8 * δ < 8 * δ * ‖σ_rad u - p_S‖ := by nlinarith
      have hdiff_pos : 0 < ‖σ_rad u - p_S‖ := by nlinarith
      have hσ_ne_pS : σ_rad u ≠ p_S :=
        sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt hdiff_pos))
      have hε_gt1 : 1 < ε * ‖σ_rad u - p_S‖ := by nlinarith
      dsimp only [μ]
      rw [hK₀_norm (σ_rad u) hσ_ne_pS, div_lt_iff₀ hdiff_pos]
      linarith
    · 
      intro R hR
      have hR2_pos : 0 < R + 2 := by linarith
      obtain ⟨δ₀, hδ₀, hσ_at_u₀⟩ :=
        Metric.continuousOn_iff.mp hCont_σ u₀ hu₀_in_Sopen (1 / (R + 2)) (div_pos one_pos hR2_pos)
      refine ⟨δ₀, hδ₀, ?_⟩
      intro u hu hdist
      have hσu : σ_rad u ∈ T_punc := hMaps_σ hu
      have hσ_ne_pS : σ_rad u ≠ p_S := ((hMem_Tpunc _).mp hσu).2
      have hdiff_pos : 0 < ‖σ_rad u - p_S‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hσ_ne_pS)
      have hclose := hσ_at_u₀ u hu.1 (by rwa [dist_eq_norm])
      rw [hσ_u₀, dist_eq_norm] at hclose
      have hprod_lt : (R + 2) * ‖σ_rad u - p_S‖ < 1 := by
        have h' := (lt_div_iff₀ hR2_pos).mp hclose
        linarith
      have hμ_gt : R + 2 < ‖μ u - p_S‖ := by
        dsimp only [μ]
        rw [hK₀_norm (σ_rad u) hσ_ne_pS]
        exact (lt_div_iff₀ hdiff_pos).mpr hprod_lt
      have htri : ‖μ u - p_S‖ ≤ ‖μ u‖ + 1 := by
        calc ‖μ u - p_S‖ ≤ ‖μ u‖ + ‖p_S‖ := norm_sub_le (μ u) p_S
          _ = ‖μ u‖ + 1 := by rw [hNorm_pS]
      linarith

  
  have hConj3 : ∃ (lam_in lam_in_inv : R3 → R3),
      let C_in := closedCube3 1 \ openCube3 (3 / 4)
      let K_in := closedCube3 (3 / 4) \ openCube3 (3 / 4)
      ContinuousOn lam_in C_in ∧
      Set.MapsTo lam_in C_in (closedCube3 1) ∧
      (∀ u ∈ K_in, lam_in u = 0) ∧
      (∀ u ∈ closedCube3 1 \ openCube3 1, lam_in u = u) ∧
      (∀ u ∈ C_in \ K_in, lam_in u ≠ 0 ∧ lam_in_inv (lam_in u) = u) ∧
      (∀ x ∈ closedCube3 1 \ ({0} : Set R3),
        lam_in_inv x ∈ C_in \ K_in ∧ lam_in (lam_in_inv x) = x) := by
    let C_in : Set R3 := closedCube3 1 \ openCube3 (3 / 4)
    let K_in : Set R3 := closedCube3 (3 / 4) \ openCube3 (3 / 4)
    let lam_in : R3 → R3 := fun u => (4 * (supNorm3 u - 3 / 4) / supNorm3 u) • u
    let lam_in_inv : R3 → R3 := fun x => ((3 + supNorm3 x) / (4 * supNorm3 x)) • x
    have hMem_Cin : ∀ u : R3, u ∈ C_in ↔ 3 / 4 ≤ supNorm3 u ∧ supNorm3 u ≤ 1 := by
      intro u
      simp only [C_in, Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt]
      exact and_comm
    have hMem_Kin : ∀ u : R3, u ∈ K_in ↔ supNorm3 u = 3 / 4 := by
      intro u
      simp only [K_in, Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
    have hLam_sup : ∀ u ∈ C_in, supNorm3 (lam_in u) = 4 * supNorm3 u - 3 := by
      intro u hu
      obtain ⟨hlo, _⟩ := (hMem_Cin u).mp hu
      have hr_ne : supNorm3 u ≠ 0 := by linarith
      have hα : 0 ≤ 4 * (supNorm3 u - 3 / 4) / supNorm3 u :=
        div_nonneg (by linarith) (by linarith)
      dsimp only [lam_in]
      rw [hSup_smul _ _ hα, div_mul_cancel₀ _ hr_ne]
      ring
    refine ⟨lam_in, lam_in_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (((continuousOn_const.mul (hCont_sup.continuousOn.sub continuousOn_const)).div
        hCont_sup.continuousOn ?_).smul continuousOn_id)
      intro u hu
      obtain ⟨hlo, _⟩ := (hMem_Cin u).mp hu
      linarith
    · intro u hu
      obtain ⟨_, hhi⟩ := (hMem_Cin u).mp hu
      rw [hClosedCube_iff, hLam_sup u hu]
      linarith
    · intro u hu
      have hr : supNorm3 u = 3 / 4 := (hMem_Kin u).mp hu
      dsimp only [lam_in]
      rw [hr]
      norm_num
    · intro u hu
      have h1 : supNorm3 u ≤ 1 := (hClosedCube_iff 1 u).mp hu.1
      have h2 : 1 ≤ supNorm3 u := not_lt.mp (mt (hOpenCube_iff 1 u).mpr hu.2)
      have hr : supNorm3 u = 1 := le_antisymm h1 h2
      dsimp only [lam_in]
      rw [hr]
      norm_num
    · intro u hu
      obtain ⟨hlo, hhi⟩ := (hMem_Cin u).mp hu.1
      have hne : supNorm3 u ≠ 3 / 4 := mt (hMem_Kin u).mpr hu.2
      have hr_gt : 3 / 4 < supNorm3 u := lt_of_le_of_ne hlo hne.symm
      have hr_ne : supNorm3 u ≠ 0 := by linarith
      have hs_eq : supNorm3 (lam_in u) = 4 * supNorm3 u - 3 := hLam_sup u hu.1
      have hs_pos : 0 < supNorm3 (lam_in u) := by linarith
      have hs_ne : 4 * supNorm3 u - 3 ≠ 0 := by linarith
      refine ⟨(hSup_pos_iff (lam_in u)).mp hs_pos, ?_⟩
      dsimp only [lam_in_inv]
      rw [hs_eq]
      dsimp only [lam_in]
      rw [smul_smul]
      have hsc : ((3 + (4 * supNorm3 u - 3)) / (4 * (4 * supNorm3 u - 3))) *
          (4 * (supNorm3 u - 3 / 4) / supNorm3 u) = 1 := by
        field_simp [hs_ne, hr_ne]
        ring
      rw [hsc, one_smul]
    · intro x hx
      have hs_hi : supNorm3 x ≤ 1 := (hClosedCube_iff 1 x).mp hx.1
      have hs_pos : 0 < supNorm3 x := (hSup_pos_iff x).mpr hx.2
      have hs_ne : supNorm3 x ≠ 0 := ne_of_gt hs_pos
      have hβ : 0 ≤ (3 + supNorm3 x) / (4 * supNorm3 x) :=
        div_nonneg (by linarith) (by linarith)
      have hr_eq : supNorm3 (lam_in_inv x) = (3 + supNorm3 x) / 4 := by
        dsimp only [lam_in_inv]
        rw [hSup_smul _ _ hβ]
        field_simp [hs_ne]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hMem_Cin, hr_eq]
        exact ⟨by linarith, by linarith⟩
      · rw [hMem_Kin, hr_eq]
        linarith
      · dsimp only [lam_in]
        rw [hr_eq]
        dsimp only [lam_in_inv]
        rw [smul_smul]
        have h3s_ne : (3 + supNorm3 x) / 4 ≠ 0 := by linarith
        have hsc : (4 * ((3 + supNorm3 x) / 4 - 3 / 4) / ((3 + supNorm3 x) / 4)) *
            ((3 + supNorm3 x) / (4 * supNorm3 x)) = 1 := by
          field_simp [hs_ne, h3s_ne]
          ring
        rw [hsc, one_smul]

  exact ⟨hConj1, hConj2, hConj3⟩


theorem kelvin_inversion_two_fiber_bridge : ∀ (e μ μ_inv : R3 → R3) (A B_fin : Set R3),
      let u₀ := BraidClosure.mkR3 (9 / 8) 0 0
      let p_N : R3 := 0
      let p_S := BraidClosure.mkR3 1 0 0
      let S_open := openCube3 (5 / 4) \ closedCube3 (3 / 4)
      let S_punc := S_open \ {u₀}
      let T_punc : Set R3 := ({p_N, p_S} : Set R3)ᶜ
      IsCompact A →
      A.Nonempty →
      IsClosed B_fin →
      B_fin.Nonempty →
      Bornology.IsBounded B_finᶜ →
      Disjoint A B_fin →
      ContinuousOn e (closedCube3 (5 / 4) \ openCube3 (3 / 4)) →
      Set.InjOn e (closedCube3 (5 / 4) \ openCube3 (3 / 4)) →
      (A ∪ B_fin)ᶜ = e '' S_open →
      (∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
        IsOpen (A ∪ e '' (openCube3 (3 / 4 + δ) \ openCube3 (3 / 4)))) →
      (∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
        IsOpen (B_fin ∪ e '' (openCube3 (5 / 4) \ closedCube3 (5 / 4 - δ)))) →
      ContinuousOn μ S_punc →
      ContinuousOn μ_inv T_punc →
      Set.MapsTo μ S_punc T_punc →
      Set.MapsTo μ_inv T_punc S_punc →
      (∀ u ∈ S_punc, μ_inv (μ u) = u) →
      (∀ w ∈ T_punc, μ (μ_inv w) = w) →
      (∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∀ u ∈ openCube3 (3 / 4 + δ) \ closedCube3 (3 / 4), ‖μ u - p_N‖ < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∀ u ∈ openCube3 (5 / 4) \ closedCube3 (5 / 4 - δ), ‖μ u - p_S‖ < ε) →
      (∀ R : ℝ, 0 < R → ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ u ∈ S_punc, ‖u - u₀‖ < δ₀ → R < ‖μ u‖) →
      ∃ (x₀ : R3) (ρ₀ : ℝ) (I₀ : R3 → R3) (B_til : Set R3) (f_til Ψ_mid : R3 → R3),
        0 < ρ₀ ∧
        Disjoint (Metric.closedBall x₀ (2 * ρ₀))
          (A ∪ e '' (closedCube3 1 \ openCube3 (3 / 4))) ∧
        ContinuousOn I₀ ({x₀} : Set R3)ᶜ ∧
        (∀ y : R3, y ≠ x₀ → I₀ y ≠ x₀ ∧ I₀ (I₀ y) = y) ∧
        (∀ y : R3, ρ₀ < ‖y - x₀‖ → I₀ y ∈ Metric.ball x₀ ρ₀ \ {x₀}) ∧
        (∀ z ∈ Metric.ball x₀ ρ₀ \ {x₀}, ρ₀ < ‖I₀ z - x₀‖) ∧
        (let A_til := I₀ '' A
         IsCompact A_til ∧
         IsCompact B_til ∧
         A_til.Nonempty ∧
         B_til.Nonempty ∧
         A_til ⊆ Metric.ball x₀ ρ₀ ∧
         B_til ⊆ Metric.ball x₀ ρ₀ ∧
         Disjoint A_til B_til ∧
         ContinuousOn f_til (Metric.closedBall x₀ ρ₀) ∧
         ContinuousOn Ψ_mid T_punc ∧
         (∀ z ∈ A_til, f_til z = p_N) ∧
         (∀ z ∈ B_til, f_til z = p_S) ∧
         (∀ z ∈ Metric.closedBall x₀ ρ₀ \ (A_til ∪ B_til),
           f_til z ∈ T_punc ∧ Ψ_mid (f_til z) = z) ∧
         IsOpen (f_til '' Metric.ball x₀ ρ₀) ∧
         (∀ w ∈ f_til '' Metric.ball x₀ ρ₀, w ∈ T_punc →
           Ψ_mid w ∈ Metric.ball x₀ ρ₀ \ (A_til ∪ B_til) ∧ f_til (Ψ_mid w) = w)) :=
by
  intro e μ μ_inv A B_fin u₀ p_N p_S S_open S_punc T_punc
    hCompA hNeA hClosedB hNeB hBdB hDisjAB
    hCont_e hInj_e hComplAB hOpenIn hOpenOut
    hCont_μ hCont_μinv hMaps_μ hMaps_μinv hLeft_μ hRight_μ
    hLimIn hLimOut hBlowup
  classical

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (x : R3) (i : Fin 3), |x i| ≤ ‖x‖ := by
    intro x i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hNorm_le_two_sup : ∀ (x : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |x i| ≤ B) → ‖x‖ ≤ 2 * B := by
    intro x B hB hle
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ B ^ 2 := by
      intro i
      have hi := hle i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M))
      (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))
  have hClosedMono : ∀ {a b : ℝ}, a ≤ b → closedCube3 a ⊆ closedCube3 b :=
    fun hle _ hx i => le_trans (hx i) hle
  have hOpenMono : ∀ {a b : ℝ}, a ≤ b → openCube3 a ⊆ openCube3 b :=
    fun hle _ hx i => lt_of_lt_of_le (hx i) hle
  have hOpenSubClosed : ∀ B : ℝ, openCube3 B ⊆ closedCube3 B :=
    fun _ _ hx i => le_of_lt (hx i)

  let C_bic : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let K_in : Set R3 := closedCube3 (3 / 4) \ openCube3 (3 / 4)
  let C_in : Set R3 := closedCube3 1 \ openCube3 (3 / 4)

  have hComp_Cbic : IsCompact C_bic := (hCompactCube (5 / 4)).diff (hOpenCube (3 / 4))
  have hSopen_sub_Cbic : S_open ⊆ C_bic :=
    fun _ hu => ⟨hOpenSubClosed (5 / 4) hu.1, fun h => hu.2 (hOpenSubClosed (3 / 4) h)⟩
  have hKin_sub_Cbic : K_in ⊆ C_bic :=
    fun _ hu => ⟨hClosedMono (by norm_num) hu.1, hu.2⟩
  have hCin_sub_Cbic : C_in ⊆ C_bic :=
    fun _ hu => ⟨hClosedMono (by norm_num) hu.1, hu.2⟩

  let e_inv : R3 → R3 := fun y => if hy : y ∈ e '' C_bic then Classical.choose hy else 0
  have he_inv_spec : ∀ y (hy : y ∈ e '' C_bic), e_inv y ∈ C_bic ∧ e (e_inv y) = y := by
    intro y hy
    simp only [e_inv, hy, ↓reduceDIte]
    exact Classical.choose_spec hy
  have hMaps_einv : Set.MapsTo e_inv (e '' C_bic) C_bic :=
    fun y hy => (he_inv_spec y hy).1
  have hRight_einv : ∀ y ∈ e '' C_bic, e (e_inv y) = y :=
    fun y hy => (he_inv_spec y hy).2
  have hLeft_einv : ∀ u ∈ C_bic, e_inv (e u) = u := by
    intro u hu
    obtain ⟨h_in, h_eq⟩ := he_inv_spec (e u) (Set.mem_image_of_mem e hu)
    exact hInj_e h_in hu h_eq
  have hCont_einv : ContinuousOn e_inv (e '' C_bic) := by
    rw [continuousOn_iff_isClosed]
    intro F hClosedF
    refine ⟨e '' (F ∩ C_bic), ?_, ?_⟩
    · exact ((hComp_Cbic.inter_left hClosedF).image_of_continuousOn
        (hCont_e.mono Set.inter_subset_right)).isClosed
    · ext y
      constructor
      · rintro ⟨hyF, hyImg⟩
        exact ⟨⟨e_inv y, ⟨hyF, hMaps_einv hyImg⟩, hRight_einv y hyImg⟩, hyImg⟩
      · rintro ⟨⟨u, ⟨huF, huC⟩, rfl⟩, hyImg⟩
        refine ⟨?_, hyImg⟩
        change e_inv (e u) ∈ F
        rw [hLeft_einv u huC]
        exact huF

  
  have hKin_in_A : ∀ u ∈ K_in, e u ∈ A := by
    intro u hu
    have hu_Cbic : u ∈ C_bic := hKin_sub_Cbic hu
    have heu_AB : e u ∈ A ∪ B_fin := by
      by_contra hnot
      have heu_compl : e u ∈ (A ∪ B_fin)ᶜ := hnot
      rw [hComplAB] at heu_compl
      rcases heu_compl with ⟨w, hw, hw_eq⟩
      have huw : u = w := hInj_e hu_Cbic (hSopen_sub_Cbic hw) hw_eq.symm
      exact hw.2 (huw ▸ hu.1)
    rcases heu_AB with hA | hB
    · exact hA
    · exfalso
      let G_out : Set R3 := B_fin ∪ e '' (openCube3 (5 / 4) \ closedCube3 (5 / 4 - 1 / 8))
      have hOpen_Gout : IsOpen G_out := hOpenOut (1 / 8) ⟨by norm_num, by norm_num⟩
      obtain ⟨ε, hε, hBall_ε⟩ := Metric.isOpen_iff.mp hOpen_Gout (e u) (Or.inl hB)
      obtain ⟨η, hη, hCont_η⟩ := Metric.continuousOn_iff.mp hCont_e u hu_Cbic ε hε
      let t : ℝ := min (1 / 12) (η / 4)
      have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_le_12 : t ≤ 1 / 12 := min_le_left _ _
      have ht_le_η : t ≤ η / 4 := min_le_right _ _
      have h1t_pos : 0 < 1 + t := by linarith
      let v : R3 := (1 + t) • u
      have hu_norm : ‖u‖ ≤ 3 / 2 := by
        have h := hNorm_le_two_sup u (3 / 4) (by norm_num) hu.1
        linarith
      have hv_dist : dist v u < η := by
        rw [dist_eq_norm]
        have hdiff : v - u = t • u := by
          dsimp only [v]
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hmul : t * ‖u‖ ≤ (η / 4) * (3 / 2) :=
          mul_le_mul ht_le_η hu_norm (norm_nonneg u) (by linarith)
        linarith
      have hv_closed_mid : v ∈ closedCube3 (5 / 4 - 1 / 8) := by
        intro i
        change |(1 + t) * u i| ≤ 5 / 4 - 1 / 8
        rw [abs_mul, abs_of_pos h1t_pos]
        have hui : |u i| ≤ 3 / 4 := hu.1 i
        have hmul : (1 + t) * |u i| ≤ (1 + 1 / 12) * (3 / 4) :=
          mul_le_mul (by linarith) hui (abs_nonneg _) (by norm_num)
        linarith
      have hv_open54 : v ∈ openCube3 (5 / 4) := by
        intro i
        have hvi : |v i| ≤ 5 / 4 - 1 / 8 := hv_closed_mid i
        linarith
      have hv_not_closed34 : v ∉ closedCube3 (3 / 4) := by
        intro hv34
        apply hu.2
        intro i
        have hvi : |(1 + t) * u i| ≤ 3 / 4 := hv34 i
        rw [abs_mul, abs_of_pos h1t_pos] at hvi
        nlinarith [abs_nonneg (u i)]
      have hv_Sopen : v ∈ S_open := ⟨hv_open54, hv_not_closed34⟩
      have hv_Cbic : v ∈ C_bic := hSopen_sub_Cbic hv_Sopen
      have hev_Gout : e v ∈ G_out := hBall_ε (hCont_η v hv_Cbic hv_dist)
      rcases hev_Gout with hev_B | ⟨w, hw, hw_eq⟩
      · have hev_compl : e v ∈ (A ∪ B_fin)ᶜ := by
          rw [hComplAB]
          exact Set.mem_image_of_mem e hv_Sopen
        exact hev_compl (Or.inr hev_B)
      · have hw_Cbic : w ∈ C_bic :=
          ⟨hOpenSubClosed (5 / 4) hw.1,
           fun h => hw.2 (hClosedMono (by norm_num) (hOpenSubClosed (3 / 4) h))⟩
        have hvw : v = w := hInj_e hv_Cbic hw_Cbic hw_eq.symm
        exact hw.2 (hvw ▸ hv_closed_mid)

  
  let B_u : Set R3 := Metric.ball u₀ (1 / 16)
  have hu₀_0 : u₀ 0 = 9 / 8 := rfl
  have hu₀_1 : u₀ 1 = 0 := rfl
  have hu₀_2 : u₀ 2 = 0 := rfl
  have hBu_props : ∀ u ∈ B_u, u ∈ S_open ∧ u ∉ closedCube3 1 := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hc0 : |u 0 - 9 / 8| < 1 / 16 := by
      have h := lt_of_le_of_lt (hCoord_le_norm (u - u₀) 0) hu
      simpa only [PiLp.sub_apply, hu₀_0] using h
    have hc1 : |u 1| < 1 / 16 := by
      have h := lt_of_le_of_lt (hCoord_le_norm (u - u₀) 1) hu
      simpa only [PiLp.sub_apply, hu₀_1, sub_zero] using h
    have hc2 : |u 2| < 1 / 16 := by
      have h := lt_of_le_of_lt (hCoord_le_norm (u - u₀) 2) hu
      simpa only [PiLp.sub_apply, hu₀_2, sub_zero] using h
    rcases abs_lt.mp hc0 with ⟨h0_lo, h0_hi⟩
    have hu0_gt1 : 1 < |u 0| := by
      have : 0 < u 0 := by linarith
      rw [abs_of_pos this]; linarith
    have hu_open54 : u ∈ openCube3 (5 / 4) := by
      intro i
      fin_cases i
      · change |u 0| < 5 / 4
        rw [abs_lt]; constructor <;> linarith
      · change |u 1| < 5 / 4; linarith
      · change |u 2| < 5 / 4; linarith
    have hu_not1 : u ∉ closedCube3 1 := by
      intro hc
      have h1 := hc 0
      linarith
    have hu_not34 : u ∉ closedCube3 (3 / 4) :=
      fun hc => hu_not1 (hClosedMono (by norm_num) hc)
    exact ⟨⟨hu_open54, hu_not34⟩, hu_not1⟩

  have hBu_sub_Sopen : B_u ⊆ S_open := fun u hu => (hBu_props u hu).1
  have hBu_sub_Cbic : B_u ⊆ C_bic := hBu_sub_Sopen.trans hSopen_sub_Cbic

  have heBu_compl : (e '' B_u)ᶜ = (A ∪ B_fin) ∪ e '' (C_bic \ B_u) := by
    ext y
    constructor
    · intro hy
      by_cases hAB : y ∈ A ∪ B_fin
      · exact Or.inl hAB
      · have hy_compl : y ∈ (A ∪ B_fin)ᶜ := hAB
        rw [hComplAB] at hy_compl
        rcases hy_compl with ⟨u, huS, rfl⟩
        refine Or.inr ⟨u, ⟨hSopen_sub_Cbic huS, ?_⟩, rfl⟩
        intro huBu
        exact hy (Set.mem_image_of_mem e huBu)
    · rintro (hAB | ⟨u, ⟨huC, hu_not_Bu⟩, rfl⟩) ⟨v, hvBu, hv_eq⟩
      · have hv_compl : e v ∈ (A ∪ B_fin)ᶜ := by
          rw [hComplAB]
          exact Set.mem_image_of_mem e (hBu_sub_Sopen hvBu)
        exact hv_compl (hv_eq ▸ hAB)
      · have hvu : v = u := hInj_e (hBu_sub_Cbic hvBu) huC hv_eq
        exact hu_not_Bu (hvu ▸ hvBu)

  have hOpen_eBu : IsOpen (e '' B_u) := by
    rw [← isClosed_compl_iff, heBu_compl]
    have hClosed_rem : IsClosed (e '' (C_bic \ B_u)) :=
      ((hComp_Cbic.diff Metric.isOpen_ball).image_of_continuousOn
        (hCont_e.mono Set.sdiff_subset)).isClosed
    exact (hCompA.isClosed.union hClosedB).union hClosed_rem

  let x₀ : R3 := e u₀
  have hu₀_Bu : u₀ ∈ B_u := Metric.mem_ball_self (by norm_num)
  have hu₀_Cbic : u₀ ∈ C_bic := hBu_sub_Cbic hu₀_Bu
  have hx₀_eBu : x₀ ∈ e '' B_u := Set.mem_image_of_mem e hu₀_Bu
  obtain ⟨r_ball, hr_ball, hBall_in_eBu⟩ := Metric.isOpen_iff.mp hOpen_eBu x₀ hx₀_eBu
  let ρ₀ : ℝ := r_ball / 3
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
  have hρ₀_ne : ρ₀ ≠ 0 := ne_of_gt hρ₀
  have hCB1_sub_CB2 : Metric.closedBall x₀ ρ₀ ⊆ Metric.closedBall x₀ (2 * ρ₀) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hCB2_sub_eBu : Metric.closedBall x₀ (2 * ρ₀) ⊆ e '' B_u :=
    (Metric.closedBall_subset_ball (by dsimp only [ρ₀]; linarith)).trans hBall_in_eBu
  have hCB1_sub_eBu : Metric.closedBall x₀ ρ₀ ⊆ e '' B_u :=
    hCB1_sub_CB2.trans hCB2_sub_eBu

  have heBu_disj_all : ∀ y ∈ e '' B_u, y ∉ A ∧ y ∉ B_fin ∧ y ∉ e '' C_in := by
    rintro y ⟨v, hvBu, rfl⟩
    have hv_compl : e v ∈ (A ∪ B_fin)ᶜ := by
      rw [hComplAB]
      exact Set.mem_image_of_mem e (hBu_sub_Sopen hvBu)
    refine ⟨fun hA => hv_compl (Or.inl hA), fun hB => hv_compl (Or.inr hB), ?_⟩
    rintro ⟨u, huCin, hEq⟩
    have hvu : v = u := hInj_e (hBu_sub_Cbic hvBu) (hCin_sub_Cbic huCin) hEq.symm
    exact (hBu_props v hvBu).2 (hvu ▸ huCin.1)

  have hDisj_2ρ₀ : Disjoint (Metric.closedBall x₀ (2 * ρ₀)) (A ∪ e '' C_in) := by
    rw [Set.disjoint_left]
    rintro y hyCB (hyA | hyCin)
    · exact (heBu_disj_all y (hCB2_sub_eBu hyCB)).1 hyA
    · exact (heBu_disj_all y (hCB2_sub_eBu hyCB)).2.2 hyCin

  have hAB_out : ∀ y ∈ A ∪ B_fin, ρ₀ < ‖y - x₀‖ ∧ y ≠ x₀ := by
    intro y hyAB
    have hy_not_CB2 : y ∉ Metric.closedBall x₀ (2 * ρ₀) := by
      intro hyCB
      rcases hyAB with hyA | hyB
      · exact (heBu_disj_all y (hCB2_sub_eBu hyCB)).1 hyA
      · exact (heBu_disj_all y (hCB2_sub_eBu hyCB)).2.1 hyB
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy_not_CB2
    refine ⟨by linarith, ?_⟩
    intro hEq
    rw [hEq, sub_self, norm_zero] at hy_not_CB2
    linarith

  
  let I₀ : R3 → R3 := fun y => x₀ + (ρ₀ ^ 2 / ‖y - x₀‖ ^ 2) • (y - x₀)

  have hCont_I₀ : ContinuousOn I₀ ({x₀} : Set R3)ᶜ := by
    have hsub_cont : ContinuousOn (fun y : R3 => y - x₀) ({x₀} : Set R3)ᶜ :=
      continuousOn_id.sub continuousOn_const
    have hdiv_cont : ContinuousOn (fun y : R3 => ρ₀ ^ 2 / ‖y - x₀‖ ^ 2) ({x₀} : Set R3)ᶜ := by
      refine continuousOn_const.div ((hsub_cont.norm).pow 2) ?_
      intro y hy
      have hy_ne : y ≠ x₀ := fun hEq => hy (by simp [hEq])
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy_ne))
    exact continuousOn_const.add (hdiv_cont.smul hsub_cont)

  have hI₀_norm : ∀ y : R3, y ≠ x₀ → ‖I₀ y - x₀‖ = ρ₀ ^ 2 / ‖y - x₀‖ := by
    intro y hy
    have hd_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hd_ne : ‖y - x₀‖ ≠ 0 := ne_of_gt hd_pos
    have hc_nonneg : 0 ≤ ρ₀ ^ 2 / ‖y - x₀‖ ^ 2 :=
      div_nonneg (sq_nonneg ρ₀) (sq_nonneg _)
    dsimp only [I₀]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc_nonneg]
    field_simp [hd_ne]

  have hInv_I₀ : ∀ y : R3, y ≠ x₀ → I₀ y ≠ x₀ ∧ I₀ (I₀ y) = y := by
    intro y hy
    have hd_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hd_ne : ‖y - x₀‖ ≠ 0 := ne_of_gt hd_pos
    have hIy_norm : ‖I₀ y - x₀‖ = ρ₀ ^ 2 / ‖y - x₀‖ := hI₀_norm y hy
    have hIy_pos : 0 < ‖I₀ y - x₀‖ := by
      rw [hIy_norm]
      exact div_pos (sq_pos_of_pos hρ₀) hd_pos
    have hIy_ne : I₀ y ≠ x₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt hIy_pos))
    refine ⟨hIy_ne, ?_⟩
    have hsub : I₀ y - x₀ = (ρ₀ ^ 2 / ‖y - x₀‖ ^ 2) • (y - x₀) := by
      dsimp only [I₀]
      exact add_sub_cancel_left _ _
    calc I₀ (I₀ y)
        = x₀ + (ρ₀ ^ 2 / ‖I₀ y - x₀‖ ^ 2) • (I₀ y - x₀) := rfl
      _ = x₀ + ((ρ₀ ^ 2 / (ρ₀ ^ 2 / ‖y - x₀‖) ^ 2) * (ρ₀ ^ 2 / ‖y - x₀‖ ^ 2)) • (y - x₀) := by
          rw [hIy_norm, hsub, smul_smul]
      _ = x₀ + (1 : ℝ) • (y - x₀) := by
          congr 2
          field_simp [hρ₀_ne, hd_ne]
      _ = y := by rw [one_smul, add_sub_cancel]

  have hI₀_out : ∀ y : R3, ρ₀ < ‖y - x₀‖ → I₀ y ∈ Metric.ball x₀ ρ₀ \ {x₀} := by
    intro y hy_gt
    have hy_pos : 0 < ‖y - x₀‖ := lt_trans hρ₀ hy_gt
    have hy_ne : y ≠ x₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt hy_pos))
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, hI₀_norm y hy_ne, div_lt_iff₀ hy_pos]
      nlinarith
    · intro hEq
      exact (hInv_I₀ y hy_ne).1 (by simpa using hEq)

  have hI₀_in : ∀ z ∈ Metric.ball x₀ ρ₀ \ {x₀}, ρ₀ < ‖I₀ z - x₀‖ := by
    rintro z ⟨hz_ball, hz_ne_set⟩
    have hz_ne : z ≠ x₀ := fun hEq => hz_ne_set (by simp [hEq])
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have hz_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    rw [hI₀_norm z hz_ne, lt_div_iff₀ hz_pos]
    nlinarith

  
  let A_til : Set R3 := I₀ '' A
  let B_til : Set R3 := (I₀ '' B_fin) ∪ {x₀}

  have hAtil_iff : ∀ z : R3, z ∈ A_til ↔ (z ≠ x₀ ∧ I₀ z ∈ A) := by
    intro z
    constructor
    · rintro ⟨y, hyA, rfl⟩
      have hy_ne : y ≠ x₀ := (hAB_out y (Or.inl hyA)).2
      obtain ⟨hIy_ne, hIy_inv⟩ := hInv_I₀ y hy_ne
      exact ⟨hIy_ne, by rwa [hIy_inv]⟩
    · rintro ⟨hz_ne, hz_A⟩
      exact ⟨I₀ z, hz_A, (hInv_I₀ z hz_ne).2⟩

  have hBtil_iff : ∀ z : R3, z ∈ B_til ↔ (z = x₀ ∨ (z ≠ x₀ ∧ I₀ z ∈ B_fin)) := by
    intro z
    constructor
    · rintro (⟨y, hyB, rfl⟩ | hz_eq)
      · have hy_ne : y ≠ x₀ := (hAB_out y (Or.inr hyB)).2
        obtain ⟨hIy_ne, hIy_inv⟩ := hInv_I₀ y hy_ne
        exact Or.inr ⟨hIy_ne, by rwa [hIy_inv]⟩
      · exact Or.inl (by simpa using hz_eq)
    · rintro (rfl | ⟨hz_ne, hz_B⟩)
      · exact Or.inr (Set.mem_singleton x₀)
      · exact Or.inl ⟨I₀ z, hz_B, (hInv_I₀ z hz_ne).2⟩

  have hBtil_compl : B_tilᶜ = ({x₀} : Set R3)ᶜ ∩ I₀ ⁻¹' B_finᶜ := by
    ext z
    simp only [Set.mem_compl_iff, hBtil_iff, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_preimage]
    constructor
    · intro hnot
      exact ⟨fun hEq => hnot (Or.inl hEq),
        fun hzB => hnot (Or.inr ⟨fun hEq => hnot (Or.inl hEq), hzB⟩)⟩
    · rintro ⟨hz_ne, hz_notB⟩ (hEq | ⟨_, hzB⟩)
      · exact hz_ne hEq
      · exact hz_notB hzB

  have hA_punc : A ⊆ ({x₀} : Set R3)ᶜ :=
    fun y hyA hEq => (hAB_out y (Or.inl hyA)).2 (by simpa using hEq)
  have hComp_Atil : IsCompact A_til :=
    hCompA.image_of_continuousOn (hCont_I₀.mono hA_punc)
  have hClosed_Atil : IsClosed A_til := hComp_Atil.isClosed
  have hNe_Atil : A_til.Nonempty := hNeA.image I₀
  have hNe_Btil : B_til.Nonempty := ⟨x₀, Or.inr (Set.mem_singleton x₀)⟩

  have hAtil_sub : A_til ⊆ Metric.ball x₀ ρ₀ := by
    rintro z ⟨y, hyA, rfl⟩
    exact (hI₀_out y (hAB_out y (Or.inl hyA)).1).1

  have hBtil_sub : B_til ⊆ Metric.ball x₀ ρ₀ := by
    rintro z (⟨y, hyB, rfl⟩ | hz_eq)
    · exact (hI₀_out y (hAB_out y (Or.inr hyB)).1).1
    · have : z = x₀ := by simpa using hz_eq
      rw [this]
      exact Metric.mem_ball_self hρ₀

  have hClosed_Btil : IsClosed B_til := by
    rw [← isOpen_compl_iff, hBtil_compl]
    exact hCont_I₀.isOpen_inter_preimage isOpen_compl_singleton hClosedB.isOpen_compl

  have hComp_Btil : IsCompact B_til :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x₀ ρ₀) hClosed_Btil
      (hBtil_sub.trans Metric.ball_subset_closedBall)

  have hDisj_Atil_Btil : Disjoint A_til B_til := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    obtain ⟨hz_ne, hIz_A⟩ := (hAtil_iff z).mp hzA
    rcases (hBtil_iff z).mp hzB with rfl | ⟨_, hIz_B⟩
    · exact hz_ne rfl
    · exact Set.disjoint_left.mp hDisjAB hIz_A hIz_B

  
  let f_til : R3 → R3 := fun z =>
    if z ∈ A_til then p_N
    else if z ∈ B_til then p_S
    else μ (e_inv (I₀ z))
  let Ψ_mid : R3 → R3 := fun w => I₀ (e (μ_inv w))

  have hftil_A : ∀ z ∈ A_til, f_til z = p_N := by
    intro z hz
    simp only [f_til, hz, ↓reduceIte]

  have hftil_B : ∀ z ∈ B_til, f_til z = p_S := by
    intro z hz
    have hz_notA : z ∉ A_til := fun hzA => Set.disjoint_left.mp hDisj_Atil_Btil hzA hz
    simp only [f_til, hz_notA, hz, ↓reduceIte]

  have hMaps_μinv_Cbic : Set.MapsTo μ_inv T_punc C_bic :=
    fun w hw => hSopen_sub_Cbic (hMaps_μinv hw).1
  have hMaps_eμinv_punc : Set.MapsTo (fun w => e (μ_inv w)) T_punc ({x₀} : Set R3)ᶜ := by
    intro w hw hEq
    have hw_eq : e (μ_inv w) = e u₀ := by simpa [x₀] using hEq
    have hu_eq : μ_inv w = u₀ := hInj_e (hMaps_μinv_Cbic hw) hu₀_Cbic hw_eq
    exact (hMaps_μinv hw).2 (by simp [hu_eq])

  have hCont_Ψmid : ContinuousOn Ψ_mid T_punc :=
    hCont_I₀.comp (hCont_e.comp hCont_μinv hMaps_μinv_Cbic) hMaps_eμinv_punc

  have hMid_global : ∀ z : R3, z ∉ A_til → z ∉ B_til →
      z ≠ x₀ ∧ I₀ z ∈ e '' C_bic ∧ e_inv (I₀ z) ∈ S_punc ∧
      f_til z = μ (e_inv (I₀ z)) ∧ f_til z ∈ T_punc ∧ Ψ_mid (f_til z) = z := by
    intro z hz_notA hz_notB
    have hz_ne : z ≠ x₀ := fun hEq => hz_notB (hEq ▸ Or.inr (Set.mem_singleton x₀))
    obtain ⟨hIz_ne, hIz_inv⟩ := hInv_I₀ z hz_ne
    have hIz_notA : I₀ z ∉ A := fun hA => hz_notA ((hAtil_iff z).mpr ⟨hz_ne, hA⟩)
    have hIz_notB : I₀ z ∉ B_fin := fun hB => hz_notB ((hBtil_iff z).mpr (Or.inr ⟨hz_ne, hB⟩))
    have hIz_compl : I₀ z ∈ (A ∪ B_fin)ᶜ := by
      rintro (hA | hB)
      · exact hIz_notA hA
      · exact hIz_notB hB
    rw [hComplAB] at hIz_compl
    rcases hIz_compl with ⟨u, huS, hu_eq⟩
    have hu_Cbic : u ∈ C_bic := hSopen_sub_Cbic huS
    have hIz_eCbic : I₀ z ∈ e '' C_bic := ⟨u, hu_Cbic, hu_eq⟩
    have hu_ne_u₀ : u ≠ u₀ := by
      intro hEq
      apply hIz_ne
      rw [← hu_eq, hEq]
    have hu_punc : u ∈ S_punc := ⟨huS, fun hEq => hu_ne_u₀ (by simpa using hEq)⟩
    have heinv_eq : e_inv (I₀ z) = u := by
      rw [← hu_eq, hLeft_einv u hu_Cbic]
    have hftil_eq : f_til z = μ (e_inv (I₀ z)) := by
      simp only [f_til, hz_notA, hz_notB, ↓reduceIte]
    have hftil_Tpunc : f_til z ∈ T_punc := by
      rw [hftil_eq, heinv_eq]
      exact hMaps_μ hu_punc
    have hΨ_ftil : Ψ_mid (f_til z) = z := by
      dsimp only [Ψ_mid]
      rw [hftil_eq, heinv_eq, hLeft_μ u hu_punc, hu_eq, hIz_inv]
    exact ⟨hz_ne, hIz_eCbic, heinv_eq ▸ hu_punc, hftil_eq, hftil_Tpunc, hΨ_ftil⟩

  have hftil_mid : ∀ z ∈ Metric.closedBall x₀ ρ₀ \ (A_til ∪ B_til),
      f_til z ∈ T_punc ∧ Ψ_mid (f_til z) = z := by
    rintro z ⟨_, hz_notAB⟩
    have hmid := hMid_global z (fun hA => hz_notAB (Or.inl hA)) (fun hB => hz_notAB (Or.inr hB))
    exact ⟨hmid.2.2.2.2.1, hmid.2.2.2.2.2⟩

  have hΨmid_ball : ∀ w ∈ f_til '' Metric.ball x₀ ρ₀, w ∈ T_punc →
      Ψ_mid w ∈ Metric.ball x₀ ρ₀ \ (A_til ∪ B_til) ∧ f_til (Ψ_mid w) = w := by
    rintro w ⟨z, hz_ball, rfl⟩ hw_Tpunc
    have hz_notA : z ∉ A_til := by
      intro hzA
      rw [hftil_A z hzA] at hw_Tpunc
      exact hw_Tpunc (by simp)
    have hz_notB : z ∉ B_til := by
      intro hzB
      rw [hftil_B z hzB] at hw_Tpunc
      exact hw_Tpunc (by simp)
    have hΨz : Ψ_mid (f_til z) = z := (hMid_global z hz_notA hz_notB).2.2.2.2.2
    rw [hΨz]
    refine ⟨⟨hz_ball, ?_⟩, rfl⟩
    rintro (hA | hB)
    · exact hz_notA hA
    · exact hz_notB hB

  
  obtain ⟨R_max, hR_max_gt, hBd_sub⟩ := hBdB.subset_closedBall_lt ρ₀ x₀
  have hR_max_pos : 0 < R_max := lt_trans hρ₀ hR_max_gt
  have hExt_in_B : ∀ y : R3, R_max < ‖y - x₀‖ → y ∈ B_fin := by
    intro y hy_gt
    by_contra hy_notB
    have hy_CB : y ∈ Metric.closedBall x₀ R_max := hBd_sub hy_notB
    rw [Metric.mem_closedBall, dist_eq_norm] at hy_CB
    linarith

  have hCont_ftil : Continuous f_til := by
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀A : z₀ ∈ A_til
    · rw [Metric.continuousAt_iff]
      intro ε hε
      rw [hftil_A z₀ hz₀A]
      obtain ⟨δ, hδ, hδ_lim⟩ := hLimIn ε hε
      let G_in : Set R3 := A ∪ e '' (openCube3 (3 / 4 + δ) \ openCube3 (3 / 4))
      have hOpen_Gin : IsOpen G_in := hOpenIn δ ⟨hδ.1, by linarith [hδ.2]⟩
      let O_in : Set R3 := ({x₀} : Set R3)ᶜ ∩ I₀ ⁻¹' G_in
      have hOpen_Oin : IsOpen O_in :=
        hCont_I₀.isOpen_inter_preimage isOpen_compl_singleton hOpen_Gin
      obtain ⟨hz₀_ne, hIz₀_A⟩ := (hAtil_iff z₀).mp hz₀A
      have hz₀_Oin : z₀ ∈ O_in := ⟨by simp [hz₀_ne], Or.inl hIz₀_A⟩
      obtain ⟨r_in, hr_in, hBall_in⟩ := Metric.isOpen_iff.mp hOpen_Oin z₀ hz₀_Oin
      refine ⟨r_in, hr_in, ?_⟩
      intro z hz_dist
      have hz_Oin : z ∈ O_in := hBall_in hz_dist
      have hz_ne : z ≠ x₀ := fun hEq => hz_Oin.1 (by simp [hEq])
      by_cases hzA : z ∈ A_til
      · rw [hftil_A z hzA, dist_self]; exact hε
      · have hIz_notA : I₀ z ∉ A := fun hA => hzA ((hAtil_iff z).mpr ⟨hz_ne, hA⟩)
        rcases hz_Oin.2 with hA | ⟨u, hu, hu_eq⟩
        · exact absurd hA hIz_notA
        · have hu_not_closed34 : u ∉ closedCube3 (3 / 4) := by
            intro hu_cl
            exact hIz_notA (hu_eq ▸ hKin_in_A u ⟨hu_cl, hu.2⟩)
          have hu_band : u ∈ openCube3 (3 / 4 + δ) \ closedCube3 (3 / 4) :=
            ⟨hu.1, hu_not_closed34⟩
          have hu_Sopen : u ∈ S_open :=
            ⟨hOpenMono (by linarith [hδ.2]) hu.1, hu_not_closed34⟩
          have hIz_compl : I₀ z ∈ (A ∪ B_fin)ᶜ := by
            rw [hComplAB, ← hu_eq]
            exact Set.mem_image_of_mem e hu_Sopen
          have hz_notB : z ∉ B_til := by
            intro hzB
            rcases (hBtil_iff z).mp hzB with rfl | ⟨_, hIz_B⟩
            · exact hz_ne rfl
            · exact hIz_compl (Or.inr hIz_B)
          have hftil_z : f_til z = μ u := by
            simp only [f_til, hzA, hz_notB, ↓reduceIte, ← hu_eq,
              hLeft_einv u (hSopen_sub_Cbic hu_Sopen)]
          rw [hftil_z, dist_eq_norm]
          exact hδ_lim u hu_band
    · by_cases hz₀B : z₀ ∈ B_til
      · rw [Metric.continuousAt_iff]
        intro ε hε
        rw [hftil_B z₀ hz₀B]
        obtain ⟨δ, hδ, hδ_lim⟩ := hLimOut ε hε
        let G_out_δ : Set R3 := B_fin ∪ e '' (openCube3 (5 / 4) \ closedCube3 (5 / 4 - δ))
        have hOpen_Goutδ : IsOpen G_out_δ := hOpenOut δ ⟨hδ.1, by linarith [hδ.2]⟩
        let r_pole : ℝ := ρ₀ ^ 2 / R_max
        have hr_pole : 0 < r_pole := div_pos (sq_pos_of_pos hρ₀) hR_max_pos
        let O_out : Set R3 :=
          Metric.ball x₀ r_pole ∪ (({x₀} : Set R3)ᶜ ∩ I₀ ⁻¹' G_out_δ)
        have hOpen_Oout : IsOpen O_out :=
          Metric.isOpen_ball.union
            (hCont_I₀.isOpen_inter_preimage isOpen_compl_singleton hOpen_Goutδ)
        have hz₀_Oout : z₀ ∈ O_out := by
          rcases (hBtil_iff z₀).mp hz₀B with rfl | ⟨hz₀_ne, hIz₀_B⟩
          · exact Or.inl (Metric.mem_ball_self hr_pole)
          · exact Or.inr ⟨by simp [hz₀_ne], Or.inl hIz₀_B⟩
        obtain ⟨r_out, hr_out, hBall_out⟩ := Metric.isOpen_iff.mp hOpen_Oout z₀ hz₀_Oout
        refine ⟨r_out, hr_out, ?_⟩
        intro z hz_dist
        have hz_Oout : z ∈ O_out := hBall_out hz_dist
        by_cases hzB : z ∈ B_til
        · rw [hftil_B z hzB, dist_self]; exact hε
        · have hz_ne : z ≠ x₀ := fun hEq => hzB (hEq ▸ Or.inr (Set.mem_singleton x₀))
          have hIz_notB : I₀ z ∉ B_fin :=
            fun hB => hzB ((hBtil_iff z).mpr (Or.inr ⟨hz_ne, hB⟩))
          rcases hz_Oout with hz_pole | ⟨_, hz_Gout⟩
          · exfalso
            rw [Metric.mem_ball, dist_eq_norm] at hz_pole
            have hz_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
            have hmul : ‖z - x₀‖ * R_max < ρ₀ ^ 2 := (lt_div_iff₀ hR_max_pos).mp hz_pole
            have hIz_gt : R_max < ‖I₀ z - x₀‖ := by
              rw [hI₀_norm z hz_ne, lt_div_iff₀ hz_pos]
              linarith
            exact hIz_notB (hExt_in_B (I₀ z) hIz_gt)
          · rcases hz_Gout with hB | ⟨u, hu, hu_eq⟩
            · exact absurd hB hIz_notB
            · have hu_not_closed34 : u ∉ closedCube3 (3 / 4) :=
                fun hc => hu.2 (hClosedMono (by linarith [hδ.2]) hc)
              have hu_Sopen : u ∈ S_open := ⟨hu.1, hu_not_closed34⟩
              have hIz_compl : I₀ z ∈ (A ∪ B_fin)ᶜ := by
                rw [hComplAB, ← hu_eq]
                exact Set.mem_image_of_mem e hu_Sopen
              have hz_notA : z ∉ A_til := by
                intro hzA
                exact hIz_compl (Or.inl ((hAtil_iff z).mp hzA).2)
              have hftil_z : f_til z = μ u := by
                simp only [f_til, hz_notA, hzB, ↓reduceIte, ← hu_eq,
                  hLeft_einv u (hSopen_sub_Cbic hu_Sopen)]
              rw [hftil_z, dist_eq_norm]
              exact hδ_lim u hu
      · let U_mid : Set R3 := (A_til ∪ B_til)ᶜ
        have hOpen_Umid : IsOpen U_mid := (hClosed_Atil.union hClosed_Btil).isOpen_compl
        have hz₀_Umid : z₀ ∈ U_mid := by
          rintro (hA | hB)
          · exact hz₀A hA
          · exact hz₀B hB
        have hUmid_punc : U_mid ⊆ ({x₀} : Set R3)ᶜ := by
          intro z hz hEq
          have hz_ne := (hMid_global z (fun hA => hz (Or.inl hA)) (fun hB => hz (Or.inr hB))).1
          exact hz_ne (by simpa using hEq)
        have hMaps_I₀_mid : Set.MapsTo I₀ U_mid (e '' C_bic) := fun z hz =>
          (hMid_global z (fun hA => hz (Or.inl hA)) (fun hB => hz (Or.inr hB))).2.1
        have hMaps_einv_mid : Set.MapsTo (fun z => e_inv (I₀ z)) U_mid S_punc := fun z hz =>
          (hMid_global z (fun hA => hz (Or.inl hA)) (fun hB => hz (Or.inr hB))).2.2.1
        have hCont_comp : ContinuousOn (fun z => μ (e_inv (I₀ z))) U_mid :=
          hCont_μ.comp (hCont_einv.comp (hCont_I₀.mono hUmid_punc) hMaps_I₀_mid) hMaps_einv_mid
        have hContOn_mid : ContinuousOn f_til U_mid :=
          hCont_comp.congr (fun z hz =>
            (hMid_global z (fun hA => hz (Or.inl hA)) (fun hB => hz (Or.inr hB))).2.2.2.1)
        exact hContOn_mid.continuousAt (hOpen_Umid.mem_nhds hz₀_Umid)

  
  let K_om : Set R3 := e_inv '' Metric.closedBall x₀ ρ₀
  have hCB1_sub_eCbic : Metric.closedBall x₀ ρ₀ ⊆ e '' C_bic :=
    hCB1_sub_eBu.trans (Set.image_mono hBu_sub_Cbic)
  have hComp_Kom : IsCompact K_om :=
    (isCompact_closedBall x₀ ρ₀).image_of_continuousOn (hCont_einv.mono hCB1_sub_eCbic)

  have hKom_props : ∀ u ∈ K_om, u ∈ S_open ∧ e u ∈ Metric.closedBall x₀ ρ₀ := by
    rintro u ⟨y, hyCB, rfl⟩
    have hy_eBu : y ∈ e '' B_u := hCB1_sub_eBu hyCB
    rcases hy_eBu with ⟨v, hvBu, rfl⟩
    rw [hLeft_einv v (hBu_sub_Cbic hvBu)]
    exact ⟨hBu_sub_Sopen hvBu, hyCB⟩

  have hpN_in_img : p_N ∈ f_til '' Metric.ball x₀ ρ₀ := by
    rcases hNe_Atil with ⟨z_N, hz_N⟩
    exact ⟨z_N, hAtil_sub hz_N, hftil_A z_N hz_N⟩

  have hpS_in_img : p_S ∈ f_til '' Metric.ball x₀ ρ₀ :=
    ⟨x₀, Metric.mem_ball_self hρ₀, hftil_B x₀ (Or.inr (Set.mem_singleton x₀))⟩

  have hImg_compl_sub : (f_til '' Metric.ball x₀ ρ₀)ᶜ ⊆ μ '' (K_om \ {u₀}) := by
    intro w hw_not
    have hw_ne_N : w ≠ p_N := fun hEq => hw_not (hEq ▸ hpN_in_img)
    have hw_ne_S : w ≠ p_S := fun hEq => hw_not (hEq ▸ hpS_in_img)
    have hw_Tpunc : w ∈ T_punc := by simp [T_punc, hw_ne_N, hw_ne_S]
    let u : R3 := μ_inv w
    have hu_Spunc : u ∈ S_punc := hMaps_μinv hw_Tpunc
    have hu_Cbic : u ∈ C_bic := hSopen_sub_Cbic hu_Spunc.1
    have hμu : μ u = w := hRight_μ w hw_Tpunc
    have heu_CB : e u ∈ Metric.closedBall x₀ ρ₀ := by
      by_contra heu_not_CB
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at heu_not_CB
      have heu_ne : e u ≠ x₀ := by
        intro hEq
        rw [hEq, sub_self, norm_zero] at heu_not_CB
        linarith
      let z : R3 := I₀ (e u)
      have hz_mem : z ∈ Metric.ball x₀ ρ₀ \ {x₀} := hI₀_out (e u) heu_not_CB
      have hz_ne : z ≠ x₀ := fun hEq => hz_mem.2 (by simp [hEq])
      have hIz : I₀ z = e u := (hInv_I₀ (e u) heu_ne).2
      have heu_compl : e u ∈ (A ∪ B_fin)ᶜ := by
        rw [hComplAB]
        exact Set.mem_image_of_mem e hu_Spunc.1
      have hz_notA : z ∉ A_til := by
        intro hzA
        have hIzA := ((hAtil_iff z).mp hzA).2
        rw [hIz] at hIzA
        exact heu_compl (Or.inl hIzA)
      have hz_notB : z ∉ B_til := by
        intro hzB
        rcases (hBtil_iff z).mp hzB with hEq | ⟨_, hIzB⟩
        · exact hz_ne hEq
        · rw [hIz] at hIzB
          exact heu_compl (Or.inr hIzB)
      have hftil_z : f_til z = w := by
        simp only [f_til, hz_notA, hz_notB, ↓reduceIte, hIz, hLeft_einv u hu_Cbic, hμu]
      exact hw_not ⟨z, hz_mem.1, hftil_z⟩
    have hu_Kom : u ∈ K_om := by
      have : e_inv (e u) ∈ K_om := Set.mem_image_of_mem e_inv heu_CB
      rwa [hLeft_einv u hu_Cbic] at this
    exact ⟨u, ⟨hu_Kom, hu_Spunc.2⟩, hμu⟩

  have hDisj_img_Kom : Disjoint (f_til '' Metric.ball x₀ ρ₀) (μ '' (K_om \ {u₀})) := by
    rw [Set.disjoint_left]
    rintro w hw_img ⟨u, ⟨hu_Kom, hu_ne_set⟩, rfl⟩
    have hu_Sopen : u ∈ S_open := (hKom_props u hu_Kom).1
    have heu_CB : e u ∈ Metric.closedBall x₀ ρ₀ := (hKom_props u hu_Kom).2
    have hu_Spunc : u ∈ S_punc := ⟨hu_Sopen, hu_ne_set⟩
    have hμu_Tpunc : μ u ∈ T_punc := hMaps_μ hu_Spunc
    have hΨ_mem : Ψ_mid (μ u) ∈ Metric.ball x₀ ρ₀ \ (A_til ∪ B_til) :=
      (hΨmid_ball (μ u) hw_img hμu_Tpunc).1
    have hΨ_ne : Ψ_mid (μ u) ≠ x₀ :=
      fun hEq => hΨ_mem.2 (Or.inr (hEq ▸ Or.inr (Set.mem_singleton x₀)))
    have hgt : ρ₀ < ‖I₀ (Ψ_mid (μ u)) - x₀‖ :=
      hI₀_in (Ψ_mid (μ u)) ⟨hΨ_mem.1, by simp [hΨ_ne]⟩
    have heu_ne : e u ≠ x₀ := by
      intro hEq
      have hu_eq : u = u₀ := hInj_e (hSopen_sub_Cbic hu_Sopen) hu₀_Cbic (by simpa [x₀] using hEq)
      exact hu_ne_set (by simp [hu_eq])
    have hΨ_eq : Ψ_mid (μ u) = I₀ (e u) := by
      dsimp only [Ψ_mid]
      rw [hLeft_μ u hu_Spunc]
    rw [hΨ_eq, (hInv_I₀ (e u) heu_ne).2] at hgt
    rw [Metric.mem_closedBall, dist_eq_norm] at heu_CB
    linarith

  have hOpen_ftil_ball : IsOpen (f_til '' Metric.ball x₀ ρ₀) := by
    rw [isOpen_iff_forall_mem_open]
    intro w_star hw_star
    let R_star : ℝ := ‖w_star‖ + 1
    have hR_star : 0 < R_star := by dsimp only [R_star]; linarith [norm_nonneg w_star]
    obtain ⟨δ₀, hδ₀, hδ₀_blow⟩ := hBlowup R_star hR_star
    let K_far : Set R3 := K_om \ Metric.ball u₀ δ₀
    have hComp_Kfar : IsCompact K_far := hComp_Kom.diff Metric.isOpen_ball
    have hKfar_sub_Kom_punc : K_far ⊆ K_om \ {u₀} := by
      rintro u ⟨hu_Kom, hu_not_ball⟩
      refine ⟨hu_Kom, ?_⟩
      intro hu_eq
      have : u = u₀ := by simpa using hu_eq
      exact hu_not_ball (this ▸ Metric.mem_ball_self hδ₀)
    have hKfar_sub_Spunc : K_far ⊆ S_punc :=
      fun u hu => ⟨(hKom_props u hu.1).1, (hKfar_sub_Kom_punc hu).2⟩
    have hClosed_μKfar : IsClosed (μ '' K_far) :=
      (hComp_Kfar.image_of_continuousOn (hCont_μ.mono hKfar_sub_Spunc)).isClosed
    let V_star : Set R3 := Metric.ball w_star 1 ∩ (μ '' K_far)ᶜ
    refine ⟨V_star, ?_, Metric.isOpen_ball.inter hClosed_μKfar.isOpen_compl, ?_⟩
    · intro w hwV
      by_contra hw_not_img
      rcases hImg_compl_sub hw_not_img with ⟨u, ⟨hu_Kom, hu_ne_set⟩, hμu_eq⟩
      have hu_Spunc : u ∈ S_punc := ⟨(hKom_props u hu_Kom).1, hu_ne_set⟩
      by_cases hu_ball : u ∈ Metric.ball u₀ δ₀
      · rw [Metric.mem_ball, dist_eq_norm] at hu_ball
        have h_big : R_star < ‖μ u‖ := hδ₀_blow u hu_Spunc hu_ball
        rw [hμu_eq] at h_big
        have hw_dist : ‖w - w_star‖ < 1 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hwV.1
        have hw_tri : ‖w‖ ≤ ‖w - w_star‖ + ‖w_star‖ := by
          calc ‖w‖ = ‖w - w_star + w_star‖ := by rw [sub_add_cancel]
            _ ≤ ‖w - w_star‖ + ‖w_star‖ := norm_add_le _ _
        dsimp only [R_star] at h_big
        linarith
      · exact hwV.2 ⟨u, ⟨hu_Kom, hu_ball⟩, hμu_eq⟩
    · refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
      intro hw_in_far
      exact Set.disjoint_left.mp hDisj_img_Kom hw_star
        (Set.image_mono hKfar_sub_Kom_punc hw_in_far)

  
  refine ⟨x₀, ρ₀, I₀, B_til, f_til, Ψ_mid,
    hρ₀, hDisj_2ρ₀, hCont_I₀, hInv_I₀, hI₀_out, hI₀_in, ?_⟩
  dsimp only
  exact ⟨hComp_Atil, hComp_Btil, hNe_Atil, hNe_Btil, hAtil_sub, hBtil_sub,
    hDisj_Atil_Btil, hCont_ftil.continuousOn, hCont_Ψmid, hftil_A, hftil_B,
    hftil_mid, hOpen_ftil_ball, hΨmid_ball⟩


theorem two_fiber_ball_map_cellularity : ∀ (x₀ p_N p_S : R3) (ρ₀ : ℝ) (A_til B_til : Set R3) (f_til Ψ_mid : R3 → R3),
      let Q_ball := Metric.closedBall x₀ ρ₀
      let O_ball := Metric.ball x₀ ρ₀
      let T_punc : Set R3 := ({p_N, p_S} : Set R3)ᶜ
      0 < ρ₀ →
      p_N ≠ p_S →
      IsCompact A_til →
      IsCompact B_til →
      A_til.Nonempty →
      B_til.Nonempty →
      A_til ⊆ O_ball →
      B_til ⊆ O_ball →
      Disjoint A_til B_til →
      ContinuousOn f_til Q_ball →
      ContinuousOn Ψ_mid T_punc →
      (∀ z ∈ A_til, f_til z = p_N) →
      (∀ z ∈ B_til, f_til z = p_S) →
      (∀ z ∈ Q_ball \ (A_til ∪ B_til), f_til z ∈ T_punc ∧ Ψ_mid (f_til z) = z) →
      IsOpen (f_til '' O_ball) →
      (∀ w ∈ f_til '' O_ball, w ∈ T_punc →
        Ψ_mid w ∈ O_ball \ (A_til ∪ B_til) ∧ f_til (Ψ_mid w) = w) →
      ∀ W_til : Set R3,
        IsOpen W_til →
        W_til ⊆ O_ball →
        A_til ⊆ W_til →
        ∃ θ_til : R3 → R3,
          ContinuousOn θ_til Q_ball ∧
          Set.InjOn θ_til Q_ball ∧
          θ_til '' Q_ball ⊆ W_til ∧
          IsOpen (θ_til '' O_ball) ∧
          (∀ z ∈ A_til, θ_til z = z) :=
by
  classical
  intro x₀ p_N p_S ρ₀ A_til B_til f_til Ψ_mid Q_ball O_ball T_punc hρ₀ hpNS_ne
    _hComp_Atil _hComp_Btil hNe_Atil hNe_Btil hAtil_sub hBtil_sub hDisj_AB
    hCont_ftil hCont_Ψmid hftil_A hftil_B hftil_mid hOpen_ftil_O hΨmid_O
    W_til hOpen_W hW_sub_O hA_sub_W

  
  
  
  have hSqueeze : ∀ (c : R3) (r₁ a b : ℝ), 0 < r₁ → r₁ < a → r₁ < b →
      ∃ Φ : R3 → R3,
        Continuous Φ ∧
        Function.Injective Φ ∧
        (∀ U : Set R3, IsOpen U → IsOpen (Φ '' U)) ∧
        Set.MapsTo Φ (Metric.closedBall c a) (Metric.closedBall c b) ∧
        (∀ y : R3, ‖y - c‖ ≤ r₁ → Φ y = y) ∧
        (∀ y : R3, r₁ ≤ ‖Φ y - c‖ ↔ r₁ ≤ ‖y - c‖) := by
    intro c r₁ a b hr₁ ha hb
    let tau : ℝ → ℝ → ℝ → ℝ := fun α β t =>
      if t ≤ r₁ then t
      else if t ≤ α then r₁ + ((β - r₁) / (α - r₁)) * (t - r₁)
      else β + (t - α)
    have hCont_tau : ∀ (α β : ℝ), r₁ < α → r₁ < β → Continuous (tau α β) := by
      intro α β hα _hβ
      let C₁ : Set ℝ := Set.Iic r₁
      let C₂ : Set ℝ := Set.Icc r₁ α
      let C₃ : Set ℝ := Set.Ici α
      have hCont₁ : ContinuousOn (tau α β) C₁ := by
        refine continuousOn_id.congr ?_
        intro t ht
        have hle : t ≤ r₁ := ht
        dsimp only [tau]
        simp only [hle, ↓reduceIte, id_eq]
      have hCont₂ : ContinuousOn (tau α β) C₂ := by
        let f₂ : ℝ → ℝ := fun t => r₁ + ((β - r₁) / (α - r₁)) * (t - r₁)
        have hf₂ : Continuous f₂ :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        refine hf₂.continuousOn.congr ?_
        intro t ht
        rcases ht with ⟨ht1, ht2⟩
        by_cases hle : t ≤ r₁
        · have heq : t = r₁ := le_antisymm hle ht1
          dsimp only [tau, f₂]
          simp only [hle, ↓reduceIte]
          rw [heq]
          ring
        · dsimp only [tau, f₂]
          simp only [hle, ht2, ↓reduceIte]
      have hCont₃ : ContinuousOn (tau α β) C₃ := by
        let f₃ : ℝ → ℝ := fun t => β + (t - α)
        have hf₃ : Continuous f₃ :=
          continuous_const.add (continuous_id.sub continuous_const)
        refine hf₃.continuousOn.congr ?_
        intro t ht
        have ht_ge : α ≤ t := ht
        have hn1 : ¬ (t ≤ r₁) := by linarith
        by_cases hle : t ≤ α
        · have heq : t = α := le_antisymm hle ht_ge
          have hne : α - r₁ ≠ 0 := by linarith
          dsimp only [tau, f₃]
          simp only [hn1, hle, ↓reduceIte]
          rw [heq]
          field_simp
          ring
        · dsimp only [tau, f₃]
          simp only [hn1, hle, ↓reduceIte]
      have h12 : ContinuousOn (tau α β) (C₁ ∪ C₂) :=
        hCont₁.union_of_isClosed hCont₂ isClosed_Iic isClosed_Icc
      have h123 : ContinuousOn (tau α β) ((C₁ ∪ C₂) ∪ C₃) :=
        h12.union_of_isClosed hCont₃ (isClosed_Iic.union isClosed_Icc) isClosed_Ici
      have hUniv : (C₁ ∪ C₂) ∪ C₃ = Set.univ := by
        ext t
        simp only [C₁, C₂, C₃, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici,
          Set.mem_univ, iff_true]
        rcases le_total t r₁ with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_total t α with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      rw [hUniv] at h123
      exact continuousOn_univ.mp h123
    have htau_regimes : ∀ (α β : ℝ), r₁ < α → r₁ < β → ∀ t : ℝ,
        (t ≤ r₁ → tau α β t = t) ∧
        (r₁ < t → t ≤ α → r₁ < tau α β t ∧ tau α β t ≤ β) ∧
        (α < t → β < tau α β t) := by
      intro α β hα hβ t
      refine ⟨?_, ?_, ?_⟩
      · intro hle
        dsimp only [tau]
        simp only [hle, ↓reduceIte]
      · intro hgt hle
        have hn1 : ¬ (t ≤ r₁) := by linarith
        let m : ℝ := (β - r₁) / (α - r₁)
        have hm_pos : 0 < m := div_pos (by linarith) (by linarith)
        have hm_mul : m * (α - r₁) = β - r₁ := div_mul_cancel₀ _ (by linarith)
        have hpos_prod : 0 < m * (t - r₁) := mul_pos hm_pos (by linarith)
        have hle_prod : m * (t - r₁) ≤ β - r₁ := by
          calc m * (t - r₁) ≤ m * (α - r₁) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hm_pos)
            _ = β - r₁ := hm_mul
        have hval : tau α β t = r₁ + m * (t - r₁) := by
          dsimp only [tau, m]
          simp only [hn1, hle, ↓reduceIte]
        rw [hval]
        exact ⟨by linarith, by linarith⟩
      · intro hgt
        have hn1 : ¬ (t ≤ r₁) := by linarith
        have hn2 : ¬ (t ≤ α) := by linarith
        have hval : tau α β t = β + (t - α) := by
          dsimp only [tau]
          simp only [hn1, hn2, ↓reduceIte]
        rw [hval]
        linarith
    have htau_gt_r1 : ∀ (α β : ℝ), r₁ < α → r₁ < β → ∀ t : ℝ,
        r₁ < tau α β t ↔ r₁ < t := by
      intro α β hα hβ t
      obtain ⟨hR1, hR2, hR3⟩ := htau_regimes α β hα hβ t
      constructor
      · intro hgt
        by_contra hle
        have hle' : t ≤ r₁ := not_lt.mp hle
        have heq := hR1 hle'
        linarith
      · intro hgt
        rcases le_or_gt t α with hle | hgtα
        · exact (hR2 hgt hle).1
        · have h := hR3 hgtα
          linarith
    have htau_ge_r1 : ∀ (α β : ℝ), r₁ < α → r₁ < β → ∀ t : ℝ,
        r₁ ≤ tau α β t ↔ r₁ ≤ t := by
      intro α β hα hβ t
      obtain ⟨hR1, hR2, hR3⟩ := htau_regimes α β hα hβ t
      constructor
      · intro hge
        by_contra hlt
        have hlt' : t < r₁ := not_le.mp hlt
        have heq := hR1 (le_of_lt hlt')
        linarith
      · intro hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hR1 le_rfl]
        · exact le_of_lt ((htau_gt_r1 α β hα hβ t).mpr hgt)
    have htau_le_beta : ∀ (α β : ℝ), r₁ < α → r₁ < β → ∀ t : ℝ,
        tau α β t ≤ β ↔ t ≤ α := by
      intro α β hα hβ t
      obtain ⟨hR1, hR2, hR3⟩ := htau_regimes α β hα hβ t
      constructor
      · intro hle
        by_contra hgt
        have hgt' : α < t := not_le.mp hgt
        have h := hR3 hgt'
        linarith
      · intro hle
        rcases le_or_gt t r₁ with hle1 | hgt1
        · rw [hR1 hle1]
          linarith
        · exact (hR2 hgt1 hle).2
    have htau_inv : ∀ (α β : ℝ), r₁ < α → r₁ < β → ∀ t : ℝ,
        tau β α (tau α β t) = t := by
      intro α β hα hβ t
      obtain ⟨hR1, hR2, hR3⟩ := htau_regimes α β hα hβ t
      let s : ℝ := tau α β t
      change tau β α s = t
      by_cases h1 : t ≤ r₁
      · have hs : s = t := hR1 h1
        rw [hs, (htau_regimes β α hβ hα t).1 h1]
      · have hgt1 : r₁ < t := not_le.mp h1
        by_cases h2 : t ≤ α
        · obtain ⟨hs_gt, hs_le⟩ := hR2 hgt1 h2
          have hs_gt' : r₁ < s := hs_gt
          have hs_le' : s ≤ β := hs_le
          have hs_nle : ¬ (s ≤ r₁) := by linarith
          have hs_val : s = r₁ + ((β - r₁) / (α - r₁)) * (t - r₁) := by
            dsimp only [s, tau]
            simp only [h1, h2, ↓reduceIte]
          have hinv_val : tau β α s = r₁ + ((α - r₁) / (β - r₁)) * (s - r₁) := by
            dsimp only [tau]
            simp only [hs_nle, hs_le', ↓reduceIte]
          have hα0 : α - r₁ ≠ 0 := by linarith
          have hβ0 : β - r₁ ≠ 0 := by linarith
          rw [hinv_val, hs_val]
          field_simp
          ring
        · have hgt2 : α < t := not_le.mp h2
          have hs_gtβ : β < s := hR3 hgt2
          have hs_nle1 : ¬ (s ≤ r₁) := by linarith
          have hs_nle2 : ¬ (s ≤ β) := by linarith
          have hs_val : s = β + (t - α) := by
            dsimp only [s, tau]
            simp only [h1, h2, ↓reduceIte]
          have hinv_val : tau β α s = α + (s - β) := by
            dsimp only [tau]
            simp only [hs_nle1, hs_nle2, ↓reduceIte]
          rw [hinv_val, hs_val]
          ring
    let radialSq : ℝ → ℝ → R3 → R3 := fun α β y =>
      if ‖y - c‖ ≤ r₁ then y
      else c + (tau α β ‖y - c‖ / ‖y - c‖) • (y - c)
    have hCont_nsub : Continuous (fun y : R3 => ‖y - c‖) :=
      continuous_norm.comp (continuous_id.sub continuous_const)
    have hCont_rad : ∀ (α β : ℝ), r₁ < α → r₁ < β → Continuous (radialSq α β) := by
      intro α β hα hβ
      let C_in : Set R3 := {y | ‖y - c‖ ≤ r₁}
      let C_out : Set R3 := {y | r₁ ≤ ‖y - c‖}
      have hClosed_in : IsClosed C_in := isClosed_le hCont_nsub continuous_const
      have hClosed_out : IsClosed C_out := isClosed_le continuous_const hCont_nsub
      have hCont_in : ContinuousOn (radialSq α β) C_in := by
        refine continuousOn_id.congr ?_
        intro y hy
        have hle : ‖y - c‖ ≤ r₁ := hy
        dsimp only [radialSq]
        simp only [hle, ↓reduceIte, id_eq]
      have hCont_out : ContinuousOn (radialSq α β) C_out := by
        let F_out : R3 → R3 := fun y => c + (tau α β ‖y - c‖ / ‖y - c‖) • (y - c)
        have hDen_ne : ∀ y ∈ C_out, ‖y - c‖ ≠ 0 := by
          intro y hy
          have hge : r₁ ≤ ‖y - c‖ := hy
          linarith
        have hCont_F : ContinuousOn F_out C_out :=
          continuousOn_const.add
            (((((hCont_tau α β hα hβ).comp hCont_nsub).continuousOn).div
              hCont_nsub.continuousOn hDen_ne).smul
              (continuous_id.sub continuous_const).continuousOn)
        refine hCont_F.congr ?_
        intro y hy
        have hge : r₁ ≤ ‖y - c‖ := hy
        by_cases hle : ‖y - c‖ ≤ r₁
        · have heq_r : ‖y - c‖ = r₁ := le_antisymm hle hge
          have htau_eq : tau α β ‖y - c‖ = ‖y - c‖ := (htau_regimes α β hα hβ _).1 hle
          dsimp only [radialSq, F_out]
          simp only [hle, ↓reduceIte]
          rw [htau_eq, div_self (hDen_ne y hy), one_smul, add_sub_cancel]
        · dsimp only [radialSq, F_out]
          simp only [hle, ↓reduceIte]
      have hUnion : ContinuousOn (radialSq α β) (C_in ∪ C_out) :=
        hCont_in.union_of_isClosed hCont_out hClosed_in hClosed_out
      have hUniv : C_in ∪ C_out = Set.univ := by
        ext y
        simp only [C_in, C_out, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_total ‖y - c‖ r₁
      rw [hUniv] at hUnion
      exact continuousOn_univ.mp hUnion
    have hNorm_rad : ∀ (α β : ℝ), r₁ < α → r₁ < β → ∀ y : R3,
        ‖radialSq α β y - c‖ = tau α β ‖y - c‖ := by
      intro α β hα hβ y
      by_cases hle : ‖y - c‖ ≤ r₁
      · dsimp only [radialSq]
        simp only [hle, ↓reduceIte]
        exact ((htau_regimes α β hα hβ _).1 hle).symm
      · have hgt : r₁ < ‖y - c‖ := not_le.mp hle
        have hn_pos : 0 < ‖y - c‖ := by linarith
        have ht_gt : r₁ < tau α β ‖y - c‖ := (htau_gt_r1 α β hα hβ _).mpr hgt
        have hdiv_nonneg : 0 ≤ tau α β ‖y - c‖ / ‖y - c‖ :=
          div_nonneg (by linarith) (le_of_lt hn_pos)
        dsimp only [radialSq]
        simp only [hle, ↓reduceIte, add_sub_cancel_left]
        rw [norm_smul, Real.norm_of_nonneg hdiv_nonneg, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
    have hInv_rad : ∀ (α β : ℝ), r₁ < α → r₁ < β → ∀ y : R3,
        radialSq β α (radialSq α β y) = y := by
      intro α β hα hβ y
      by_cases hle : ‖y - c‖ ≤ r₁
      · have h1 : radialSq α β y = y := by
          dsimp only [radialSq]
          simp only [hle, ↓reduceIte]
        rw [h1]
        dsimp only [radialSq]
        simp only [hle, ↓reduceIte]
      · have hgt : r₁ < ‖y - c‖ := not_le.mp hle
        let t : ℝ := ‖y - c‖
        let z : R3 := radialSq α β y
        let s : ℝ := tau α β t
        have hz_norm : ‖z - c‖ = s := hNorm_rad α β hα hβ y
        have hs_gt : r₁ < s := (htau_gt_r1 α β hα hβ t).mpr hgt
        have hz_nle : ¬ (‖z - c‖ ≤ r₁) := by
          rw [hz_norm]
          linarith
        have hz_sub : z - c = (s / t) • (y - c) := by
          dsimp only [z, radialSq, s, t]
          simp only [hle, ↓reduceIte, add_sub_cancel_left]
        have ht_ne : t ≠ 0 := by dsimp only [t]; linarith
        have hs_ne : s ≠ 0 := by linarith
        change radialSq β α z = y
        dsimp only [radialSq]
        simp only [hz_nle, ↓reduceIte]
        rw [hz_norm, show tau β α s = t from htau_inv α β hα hβ t, hz_sub, smul_smul]
        have hmul : (t / s) * (s / t) = 1 := by field_simp
        rw [hmul, one_smul, add_sub_cancel]
    let Φ : R3 → R3 := radialSq a b
    let Φ_inv : R3 → R3 := radialSq b a
    have hLeft : Function.LeftInverse Φ_inv Φ := hInv_rad a b ha hb
    have hRight : Function.RightInverse Φ_inv Φ := hInv_rad b a hb ha
    refine ⟨Φ, hCont_rad a b ha hb, hLeft.injective, ?_, ?_, ?_, ?_⟩
    · intro U hOpenU
      have hEq : Φ '' U = Φ_inv ⁻¹' U := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          change Φ_inv (Φ y) ∈ U
          rw [hLeft y]
          exact hy
        · intro hz
          exact ⟨Φ_inv z, hz, hRight z⟩
      rw [hEq]
      exact hOpenU.preimage (hCont_rad b a hb ha)
    · intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      rw [hNorm_rad a b ha hb y]
      exact (htau_le_beta a b ha hb ‖y - c‖).mpr hy
    · intro y hy
      dsimp only [Φ, radialSq]
      simp only [hy, ↓reduceIte]
    · intro y
      rw [hNorm_rad a b ha hb y]
      exact htau_ge_r1 a b ha hb ‖y - c‖

  
  
  
  have hComp_Q : IsCompact Q_ball := isCompact_closedBall x₀ ρ₀
  have hClosed_Q : IsClosed Q_ball := Metric.isClosed_closedBall
  have hO_sub_Q : O_ball ⊆ Q_ball := Metric.ball_subset_closedBall
  have hNe_Q : Q_ball.Nonempty := ⟨x₀, Metric.mem_closedBall_self (le_of_lt hρ₀)⟩
  have hTpunc_iff : ∀ w : R3, w ∈ T_punc ↔ w ≠ p_N ∧ w ≠ p_S := by
    intro w
    simp only [T_punc, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hz_A_iff : ∀ z ∈ Q_ball, z ∈ A_til ↔ f_til z = p_N := by
    intro z hzQ
    constructor
    · exact fun hzA => hftil_A z hzA
    · intro hfN
      by_contra hzNA
      by_cases hzB : z ∈ B_til
      · exact hpNS_ne (hfN.symm.trans (hftil_B z hzB))
      · have hz_mid : z ∈ Q_ball \ (A_til ∪ B_til) :=
          ⟨hzQ, fun h => h.elim hzNA hzB⟩
        exact ((hTpunc_iff (f_til z)).mp (hftil_mid z hz_mid).1).1 hfN
  have hz_B_iff : ∀ z ∈ Q_ball, z ∈ B_til ↔ f_til z = p_S := by
    intro z hzQ
    constructor
    · exact fun hzB => hftil_B z hzB
    · intro hfS
      by_contra hzNB
      by_cases hzA : z ∈ A_til
      · exact hpNS_ne ((hftil_A z hzA).symm.trans hfS)
      · have hz_mid : z ∈ Q_ball \ (A_til ∪ B_til) :=
          ⟨hzQ, fun h => h.elim hzA hzNB⟩
        exact ((hTpunc_iff (f_til z)).mp (hftil_mid z hz_mid).1).2 hfS

  
  
  
  have hComp_fQ : IsCompact (f_til '' Q_ball) := hComp_Q.image_of_continuousOn hCont_ftil
  obtain ⟨y_max, _, hy_max⟩ :=
    hComp_fQ.exists_isMaxOn (hNe_Q.image f_til)
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
  have hy_max' : ∀ y ∈ f_til '' Q_ball, ‖y - p_S‖ ≤ ‖y_max - p_S‖ := isMaxOn_iff.mp hy_max
  have hpNS_pos : 0 < ‖p_N - p_S‖ := norm_sub_pos_iff.mpr hpNS_ne
  let R_B : ℝ := max ‖y_max - p_S‖ ‖p_N - p_S‖ + 1
  have hRB_gt_pNS : ‖p_N - p_S‖ < R_B := by
    dsimp only [R_B]
    linarith [le_max_right ‖y_max - p_S‖ ‖p_N - p_S‖]
  have hf_in_RB : ∀ z ∈ Q_ball, f_til z ∈ Metric.closedBall p_S R_B := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle : ‖f_til z - p_S‖ ≤ ‖y_max - p_S‖ := hy_max' (f_til z) (Set.mem_image_of_mem f_til hz)
    dsimp only [R_B]
    linarith [le_max_left ‖y_max - p_S‖ ‖p_N - p_S‖]
  obtain ⟨b₀, hb₀⟩ := hNe_Btil
  have hpS_in_fO : p_S ∈ f_til '' O_ball :=
    ⟨b₀, hBtil_sub hb₀, hftil_B b₀ hb₀⟩
  obtain ⟨ε_B, hε_B_pos, hBall_pS_sub⟩ := Metric.isOpen_iff.mp hOpen_ftil_O p_S hpS_in_fO
  let r_B2 : ℝ := min (ε_B / 2) (‖p_N - p_S‖ / 2)
  let r_B1 : ℝ := r_B2 / 2
  have hr_B2_pos : 0 < r_B2 := lt_min (by linarith) (by linarith)
  have hr_B1_pos : 0 < r_B1 := by dsimp only [r_B1]; linarith
  have hr_B2_lt_εB : r_B2 < ε_B := by
    calc r_B2 ≤ ε_B / 2 := min_le_left _ _
      _ < ε_B := by linarith
  have hr_B2_lt_pNS : r_B2 < ‖p_N - p_S‖ := by
    calc r_B2 ≤ ‖p_N - p_S‖ / 2 := min_le_right _ _
      _ < ‖p_N - p_S‖ := by linarith
  have hr_B1_lt_rB2 : r_B1 < r_B2 := by dsimp only [r_B1]; linarith
  have hr_B1_lt_RB : r_B1 < R_B := by linarith
  have hr_B1_lt_pNS : r_B1 < ‖p_N - p_S‖ := by linarith

  obtain ⟨h_B, hCont_hB, hInj_hB, hOpen_hB, hMaps_hB, hFix_hB, _⟩ :=
    hSqueeze p_S r_B1 R_B r_B2 hr_B1_pos hr_B1_lt_RB hr_B1_lt_rB2
  have hhB_pS : h_B p_S = p_S := by
    apply hFix_hB
    rw [sub_self, norm_zero]
    exact le_of_lt hr_B1_pos
  have hhB_in_O_ne_pN : ∀ z ∈ Q_ball, h_B (f_til z) ∈ f_til '' O_ball ∧ h_B (f_til z) ≠ p_N := by
    intro z hz
    have hmem_cb : h_B (f_til z) ∈ Metric.closedBall p_S r_B2 := hMaps_hB (hf_in_RB z hz)
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem_cb
    refine ⟨?_, ?_⟩
    · apply hBall_pS_sub
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    · intro hEq
      rw [hEq] at hmem_cb
      linarith

  let g : R3 → R3 := fun z => if z ∈ B_til then z else Ψ_mid (h_B (f_til z))
  let p_A : R3 := Ψ_mid (h_B p_N)

  have hhB_punc_outside_B : ∀ z ∈ Q_ball, z ∉ B_til →
      h_B (f_til z) ∈ f_til '' O_ball ∧ h_B (f_til z) ∈ T_punc := by
    intro z hzQ hzNB
    obtain ⟨hinO, hneN⟩ := hhB_in_O_ne_pN z hzQ
    have hf_ne_S : f_til z ≠ p_S := fun h => hzNB ((hz_B_iff z hzQ).mpr h)
    have hhB_ne_S : h_B (f_til z) ≠ p_S := by
      intro hEq
      rw [← hhB_pS] at hEq
      exact hf_ne_S (hInj_hB hEq)
    exact ⟨hinO, (hTpunc_iff _).mpr ⟨hneN, hhB_ne_S⟩⟩

  have hg_master : ∀ z ∈ Q_ball, g z ∈ O_ball ∧ f_til (g z) = h_B (f_til z) := by
    intro z hzQ
    by_cases hzB : z ∈ B_til
    · dsimp only [g]
      simp only [hzB, ↓reduceIte]
      refine ⟨hBtil_sub hzB, ?_⟩
      rw [hftil_B z hzB, hhB_pS]
    · obtain ⟨hinO, hpunc⟩ := hhB_punc_outside_B z hzQ hzB
      obtain ⟨hΨ_mem, hΨ_eq⟩ := hΨmid_O _ hinO hpunc
      dsimp only [g]
      simp only [hzB, ↓reduceIte]
      exact ⟨hΨ_mem.1, hΨ_eq⟩

  obtain ⟨a₀, ha₀⟩ := hNe_Atil
  have ha₀_O : a₀ ∈ O_ball := hAtil_sub ha₀
  have ha₀_Q : a₀ ∈ Q_ball := hO_sub_Q ha₀_O
  have ha₀_NB : a₀ ∉ B_til := Set.disjoint_left.mp hDisj_AB ha₀
  have hg_a₀ : g a₀ = p_A := by
    dsimp only [g, p_A]
    simp only [ha₀_NB, ↓reduceIte, hftil_A a₀ ha₀]
  have hpA_in_gO : p_A ∈ g '' O_ball := ⟨a₀, ha₀_O, hg_a₀⟩
  have hftil_pA : f_til p_A = h_B p_N := by
    have h := (hg_master a₀ ha₀_Q).2
    rw [hg_a₀, hftil_A a₀ ha₀] at h
    exact h

  have hCont_g : ContinuousOn g Q_ball := by
    let F_B1 : Set R3 := Q_ball ∩ f_til ⁻¹' {w : R3 | r_B1 ≤ ‖w - p_S‖}
    let F_B2 : Set R3 := Q_ball ∩ f_til ⁻¹' {w : R3 | ‖w - p_S‖ ≤ r_B1}
    have hCont_npS : Continuous (fun w : R3 => ‖w - p_S‖) :=
      continuous_norm.comp (continuous_id.sub continuous_const)
    have hClosed_FB1 : IsClosed F_B1 :=
      hCont_ftil.preimage_isClosed_of_isClosed hClosed_Q (isClosed_le continuous_const hCont_npS)
    have hClosed_FB2 : IsClosed F_B2 :=
      hCont_ftil.preimage_isClosed_of_isClosed hClosed_Q (isClosed_le hCont_npS continuous_const)
    have hCont_FB1 : ContinuousOn g F_B1 := by
      have hMaps_FB1 : Set.MapsTo (fun z => h_B (f_til z)) F_B1 T_punc := by
        intro z hz
        have hzNB : z ∉ B_til := by
          intro hzB
          have hge : r_B1 ≤ ‖f_til z - p_S‖ := hz.2
          rw [hftil_B z hzB, sub_self, norm_zero] at hge
          linarith
        exact (hhB_punc_outside_B z hz.1 hzNB).2
      have hComp : ContinuousOn (fun z => Ψ_mid (h_B (f_til z))) F_B1 :=
        hCont_Ψmid.comp (hCont_hB.comp_continuousOn (hCont_ftil.mono Set.inter_subset_left)) hMaps_FB1
      refine hComp.congr ?_
      intro z hz
      have hzNB : z ∉ B_til := by
        intro hzB
        have hge : r_B1 ≤ ‖f_til z - p_S‖ := hz.2
        rw [hftil_B z hzB, sub_self, norm_zero] at hge
        linarith
      dsimp only [g]
      simp only [hzNB, ↓reduceIte]
    have hCont_FB2 : ContinuousOn g F_B2 := by
      refine continuousOn_id.congr ?_
      intro z hz
      rcases hz with ⟨hzQ, hz_le⟩
      have hle : ‖f_til z - p_S‖ ≤ r_B1 := hz_le
      by_cases hzB : z ∈ B_til
      · dsimp only [g]
        simp only [hzB, ↓reduceIte, id_eq]
      · have hzNA : z ∉ A_til := by
          intro hzA
          rw [hftil_A z hzA] at hle
          linarith
        have hz_mid : z ∈ Q_ball \ (A_til ∪ B_til) := ⟨hzQ, fun h => h.elim hzNA hzB⟩
        dsimp only [g]
        simp only [hzB, ↓reduceIte, id_eq]
        rw [hFix_hB (f_til z) hle, (hftil_mid z hz_mid).2]
    have hUnion : F_B1 ∪ F_B2 = Q_ball := by
      ext z
      simp only [F_B1, F_B2, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hzQ, _⟩ | ⟨hzQ, _⟩) <;> exact hzQ
      · intro hzQ
        rcases le_total r_B1 ‖f_til z - p_S‖ with h1 | h2
        · exact Or.inl ⟨hzQ, h1⟩
        · exact Or.inr ⟨hzQ, h2⟩
    rw [← hUnion]
    exact hCont_FB1.union_of_isClosed hCont_FB2 hClosed_FB1 hClosed_FB2

  have hg_A_iff : ∀ z ∈ Q_ball, g z = p_A ↔ z ∈ A_til := by
    intro z hzQ
    constructor
    · intro hgz
      have hhB_eq : h_B (f_til z) = h_B p_N := by
        calc h_B (f_til z) = f_til (g z) := (hg_master z hzQ).2.symm
          _ = f_til p_A := by rw [hgz]
          _ = h_B p_N := hftil_pA
      exact (hz_A_iff z hzQ).mpr (hInj_hB hhB_eq)
    · intro hzA
      have hzNB : z ∉ B_til := Set.disjoint_left.mp hDisj_AB hzA
      dsimp only [g, p_A]
      simp only [hzNB, ↓reduceIte, hftil_A z hzA]

  have hg_fib : ∀ z₁ ∈ Q_ball, ∀ z₂ ∈ Q_ball,
      g z₁ = g z₂ ↔ (z₁ = z₂ ∨ (z₁ ∈ A_til ∧ z₂ ∈ A_til)) := by
    intro z₁ hz₁Q z₂ hz₂Q
    constructor
    · intro hEq
      have hhB_eq : h_B (f_til z₁) = h_B (f_til z₂) := by
        calc h_B (f_til z₁) = f_til (g z₁) := (hg_master z₁ hz₁Q).2.symm
          _ = f_til (g z₂) := by rw [hEq]
          _ = h_B (f_til z₂) := (hg_master z₂ hz₂Q).2
      have hf_eq : f_til z₁ = f_til z₂ := hInj_hB hhB_eq
      by_cases hz₁A : z₁ ∈ A_til
      · have hz₂A : z₂ ∈ A_til := (hz_A_iff z₂ hz₂Q).mpr (hf_eq.symm.trans (hftil_A z₁ hz₁A))
        exact Or.inr ⟨hz₁A, hz₂A⟩
      · by_cases hz₁B : z₁ ∈ B_til
        · have hz₂B : z₂ ∈ B_til := (hz_B_iff z₂ hz₂Q).mpr (hf_eq.symm.trans (hftil_B z₁ hz₁B))
          left
          have hg1 : g z₁ = z₁ := by dsimp only [g]; simp only [hz₁B, ↓reduceIte]
          have hg2 : g z₂ = z₂ := by dsimp only [g]; simp only [hz₂B, ↓reduceIte]
          calc z₁ = g z₁ := hg1.symm
            _ = g z₂ := hEq
            _ = z₂ := hg2
        · have hz₁_mid : z₁ ∈ Q_ball \ (A_til ∪ B_til) := ⟨hz₁Q, fun h => h.elim hz₁A hz₁B⟩
          have hz₂NA : z₂ ∉ A_til := fun hz₂A =>
            hz₁A ((hz_A_iff z₁ hz₁Q).mpr (hf_eq.trans (hftil_A z₂ hz₂A)))
          have hz₂NB : z₂ ∉ B_til := fun hz₂B =>
            hz₁B ((hz_B_iff z₁ hz₁Q).mpr (hf_eq.trans (hftil_B z₂ hz₂B)))
          have hz₂_mid : z₂ ∈ Q_ball \ (A_til ∪ B_til) := ⟨hz₂Q, fun h => h.elim hz₂NA hz₂NB⟩
          left
          calc z₁ = Ψ_mid (f_til z₁) := (hftil_mid z₁ hz₁_mid).2.symm
            _ = Ψ_mid (f_til z₂) := by rw [hf_eq]
            _ = z₂ := (hftil_mid z₂ hz₂_mid).2
    · rintro (rfl | ⟨hz₁A, hz₂A⟩)
      · rfl
      · rw [(hg_A_iff z₁ hz₁Q).mpr hz₁A, (hg_A_iff z₂ hz₂Q).mpr hz₂A]

  have hOpen_gO : IsOpen (g '' O_ball) := by
    let G_img : Set R3 := h_B '' (f_til '' O_ball)
    have hOpen_Gimg : IsOpen G_img := hOpen_hB _ hOpen_ftil_O
    have hEq : g '' O_ball = O_ball ∩ f_til ⁻¹' G_img := by
      ext u
      constructor
      · rintro ⟨z, hzO, rfl⟩
        have hzQ : z ∈ Q_ball := hO_sub_Q hzO
        obtain ⟨hgz_O, hgz_eq⟩ := hg_master z hzQ
        refine ⟨hgz_O, ?_⟩
        change f_til (g z) ∈ G_img
        rw [hgz_eq]
        exact Set.mem_image_of_mem h_B (Set.mem_image_of_mem f_til hzO)
      · rintro ⟨huO, _, ⟨z, hzO, rfl⟩, hfu_eq⟩
        have huQ : u ∈ Q_ball := hO_sub_Q huO
        have hzQ : z ∈ Q_ball := hO_sub_Q hzO
        have huNA : u ∉ A_til := by
          intro huA
          have hEqN : h_B (f_til z) = p_N := hfu_eq.trans (hftil_A u huA)
          exact (hhB_in_O_ne_pN z hzQ).2 hEqN
        by_cases huB : u ∈ B_til
        · refine ⟨u, huO, ?_⟩
          dsimp only [g]
          simp only [huB, ↓reduceIte]
        · have hu_mid : u ∈ Q_ball \ (A_til ∪ B_til) := ⟨huQ, fun h => h.elim huNA huB⟩
          obtain ⟨hfu_punc, hΨ_u⟩ := hftil_mid u hu_mid
          obtain ⟨hgz_O, hgz_eq⟩ := hg_master z hzQ
          have hgz_Q : g z ∈ Q_ball := hO_sub_Q hgz_O
          have hfgz_eq : f_til (g z) = f_til u := hgz_eq.trans hfu_eq
          have hfgz_punc : f_til (g z) ∈ T_punc := hfgz_eq.symm ▸ hfu_punc
          have hgz_NA : g z ∉ A_til := fun hA =>
            ((hTpunc_iff _).mp hfgz_punc).1 (hftil_A (g z) hA)
          have hgz_NB : g z ∉ B_til := fun hB =>
            ((hTpunc_iff _).mp hfgz_punc).2 (hftil_B (g z) hB)
          have hgz_mid : g z ∈ Q_ball \ (A_til ∪ B_til) := ⟨hgz_Q, fun h => h.elim hgz_NA hgz_NB⟩
          refine ⟨z, hzO, ?_⟩
          calc g z = Ψ_mid (f_til (g z)) := (hftil_mid (g z) hgz_mid).2.symm
            _ = Ψ_mid (f_til u) := by rw [hfgz_eq]
            _ = u := hΨ_u
    rw [hEq]
    exact (hCont_ftil.mono hO_sub_Q).isOpen_inter_preimage Metric.isOpen_ball hOpen_Gimg

  
  
  
  let K_out : Set R3 := Q_ball \ W_til
  have hComp_Kout : IsCompact K_out := hComp_Q.diff hOpen_W
  have hClosed_gKout : IsClosed (g '' K_out) :=
    (hComp_Kout.image_of_continuousOn (hCont_g.mono Set.sdiff_subset)).isClosed
  let O_W : Set R3 := (g '' O_ball) \ (g '' K_out)
  have hOpen_OW : IsOpen O_W := IsOpen.sdiff hOpen_gO hClosed_gKout
  have hpA_in_OW : p_A ∈ O_W := by
    refine ⟨hpA_in_gO, ?_⟩
    rintro ⟨z, ⟨hzQ, hzNW⟩, hgz⟩
    exact hzNW (hA_sub_W ((hg_A_iff z hzQ).mp hgz))
  have hOW_sub_gW : O_W ⊆ g '' W_til := by
    rintro y ⟨⟨u, huO, rfl⟩, hy_nout⟩
    by_cases huW : u ∈ W_til
    · exact Set.mem_image_of_mem g huW
    · exfalso
      exact hy_nout (Set.mem_image_of_mem g ⟨hO_sub_Q huO, huW⟩)

  have hComp_gQ : IsCompact (g '' Q_ball) := hComp_Q.image_of_continuousOn hCont_g
  obtain ⟨w_max, _, hw_max⟩ :=
    hComp_gQ.exists_isMaxOn (hNe_Q.image g)
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
  have hw_max' : ∀ y ∈ g '' Q_ball, ‖y - p_A‖ ≤ ‖w_max - p_A‖ := isMaxOn_iff.mp hw_max
  let R_A : ℝ := max ‖w_max - p_A‖ 1 + 1
  have hRA_gt_one : 1 < R_A := by
    dsimp only [R_A]
    linarith [le_max_right ‖w_max - p_A‖ 1]
  have hg_in_RA : ∀ z ∈ Q_ball, g z ∈ Metric.closedBall p_A R_A := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle : ‖g z - p_A‖ ≤ ‖w_max - p_A‖ := hw_max' (g z) (Set.mem_image_of_mem g hz)
    dsimp only [R_A]
    linarith [le_max_left ‖w_max - p_A‖ 1]

  obtain ⟨ε_A, hε_A_pos, hBall_pA_sub⟩ := Metric.isOpen_iff.mp hOpen_OW p_A hpA_in_OW
  let r_A2 : ℝ := min (ε_A / 2) (1 / 2)
  let r_A1 : ℝ := r_A2 / 2
  have hr_A2_pos : 0 < r_A2 := lt_min (by linarith) (by norm_num)
  have hr_A1_pos : 0 < r_A1 := by dsimp only [r_A1]; linarith
  have hr_A2_lt_εA : r_A2 < ε_A := by
    calc r_A2 ≤ ε_A / 2 := min_le_left _ _
      _ < ε_A := by linarith
  have hr_A2_le_half : r_A2 ≤ 1 / 2 := min_le_right _ _
  have hr_A1_lt_rA2 : r_A1 < r_A2 := by dsimp only [r_A1]; linarith
  have hr_A1_lt_RA : r_A1 < R_A := by linarith

  obtain ⟨k, hCont_k, hInj_k, hOpen_k, hMaps_k, hFix_k, hThresh_k⟩ :=
    hSqueeze p_A r_A1 R_A r_A2 hr_A1_pos hr_A1_lt_RA hr_A1_lt_rA2
  have hk_in_gW : ∀ z ∈ Q_ball, k (g z) ∈ g '' W_til := by
    intro z hz
    have hcb : k (g z) ∈ Metric.closedBall p_A r_A2 := hMaps_k (hg_in_RA z hz)
    rw [Metric.mem_closedBall, dist_eq_norm] at hcb
    apply hOW_sub_gW
    apply hBall_pA_sub
    rw [Metric.mem_ball, dist_eq_norm]
    linarith

  let F_A1 : Set R3 := Q_ball ∩ g ⁻¹' {w : R3 | r_A1 ≤ ‖w - p_A‖}
  let F_A2 : Set R3 := Q_ball ∩ g ⁻¹' {w : R3 | ‖w - p_A‖ ≤ r_A1}
  have hCont_npA : Continuous (fun w : R3 => ‖w - p_A‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hClosed_FA1 : IsClosed F_A1 :=
    hCont_g.preimage_isClosed_of_isClosed hClosed_Q (isClosed_le continuous_const hCont_npA)
  have hClosed_FA2 : IsClosed F_A2 :=
    hCont_g.preimage_isClosed_of_isClosed hClosed_Q (isClosed_le hCont_npA continuous_const)
  have hComp_FA1 : IsCompact F_A1 :=
    IsCompact.of_isClosed_subset hComp_Q hClosed_FA1 Set.inter_subset_left

  have hInj_FA1 : Set.InjOn g F_A1 := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hz₁_NA : z₁ ∉ A_til := by
      intro hzA
      have hge : r_A1 ≤ ‖g z₁ - p_A‖ := hz₁.2
      rw [(hg_A_iff z₁ hz₁.1).mpr hzA, sub_self, norm_zero] at hge
      linarith
    rcases (hg_fib z₁ hz₁.1 z₂ hz₂.1).mp hEq with heq | ⟨hA1, _⟩
    · exact heq
    · exact absurd hA1 hz₁_NA

  let g_inv : R3 → R3 := fun w =>
    if hw : w ∈ g '' F_A1 then Classical.choose hw else 0
  have hginv_spec : ∀ w ∈ g '' F_A1, g_inv w ∈ F_A1 ∧ g (g_inv w) = w := by
    intro w hw
    dsimp only [g_inv]
    simp only [hw, ↓reduceDIte]
    exact Classical.choose_spec hw
  have hginv_left : ∀ z ∈ F_A1, g_inv (g z) = z := by
    intro z hz
    obtain ⟨hmem, heq⟩ := hginv_spec (g z) (Set.mem_image_of_mem g hz)
    exact hInj_FA1 hmem hz heq
  have hCont_ginv : ContinuousOn g_inv (g '' F_A1) := by
    rw [continuousOn_iff_isClosed]
    intro C hClosedC
    refine ⟨g '' (C ∩ F_A1), ?_, ?_⟩
    · exact ((hComp_FA1.inter_left hClosedC).image_of_continuousOn
        (hCont_g.mono (Set.inter_subset_right.trans Set.inter_subset_left))).isClosed
    · ext w
      constructor
      · rintro ⟨hwC, hwImg⟩
        obtain ⟨hwFA1, hgw⟩ := hginv_spec w hwImg
        exact ⟨⟨g_inv w, ⟨hwC, hwFA1⟩, hgw⟩, hwImg⟩
      · rintro ⟨⟨z, ⟨hzC, hzFA1⟩, rfl⟩, hwImg⟩
        refine ⟨?_, hwImg⟩
        change g_inv (g z) ∈ C
        rw [hginv_left z hzFA1]
        exact hzC

  have hMaps_FA1 : Set.MapsTo (fun z => k (g z)) F_A1 (g '' F_A1) := by
    intro z hz
    rcases hk_in_gW z hz.1 with ⟨w, hwW, hgw⟩
    have hwQ : w ∈ Q_ball := hO_sub_Q (hW_sub_O hwW)
    have hge : r_A1 ≤ ‖g w - p_A‖ := by
      rw [hgw]
      exact (hThresh_k (g z)).mpr hz.2
    exact ⟨w, ⟨hwQ, hge⟩, hgw⟩

  let θ_til : R3 → R3 := fun z =>
    if ‖g z - p_A‖ ≤ r_A1 then z else g_inv (k (g z))

  have hθ_master : ∀ z ∈ Q_ball, θ_til z ∈ Q_ball ∧ g (θ_til z) = k (g z) := by
    intro z hzQ
    by_cases hle : ‖g z - p_A‖ ≤ r_A1
    · dsimp only [θ_til]
      simp only [hle, ↓reduceIte]
      exact ⟨hzQ, (hFix_k (g z) hle).symm⟩
    · have hzFA1 : z ∈ F_A1 := ⟨hzQ, le_of_lt (not_le.mp hle)⟩
      obtain ⟨hmem_FA1, hg_eq⟩ := hginv_spec (k (g z)) (hMaps_FA1 hzFA1)
      dsimp only [θ_til]
      simp only [hle, ↓reduceIte]
      exact ⟨hmem_FA1.1, hg_eq⟩

  have hθ_in_W : ∀ z ∈ Q_ball, θ_til z ∈ W_til := by
    intro z hzQ
    obtain ⟨hθ_Q, hθ_eq⟩ := hθ_master z hzQ
    rcases hk_in_gW z hzQ with ⟨w, hwW, hgw⟩
    have hwQ : w ∈ Q_ball := hO_sub_Q (hW_sub_O hwW)
    rcases (hg_fib (θ_til z) hθ_Q w hwQ).mp (hθ_eq.trans hgw.symm) with heq | ⟨hA, _⟩
    · rw [heq]
      exact hwW
    · exact hA_sub_W hA

  refine ⟨θ_til, ?_, ?_, ?_, ?_, ?_⟩
  · 
    have hCont_FA2 : ContinuousOn θ_til F_A2 := by
      refine continuousOn_id.congr ?_
      intro z hz
      have hle : ‖g z - p_A‖ ≤ r_A1 := hz.2
      dsimp only [θ_til]
      simp only [hle, ↓reduceIte, id_eq]
    have hCont_FA1 : ContinuousOn θ_til F_A1 := by
      have hComp : ContinuousOn (fun z => g_inv (k (g z))) F_A1 :=
        hCont_ginv.comp (hCont_k.comp_continuousOn (hCont_g.mono Set.inter_subset_left)) hMaps_FA1
      refine hComp.congr ?_
      intro z hz
      by_cases hle : ‖g z - p_A‖ ≤ r_A1
      · dsimp only [θ_til]
        simp only [hle, ↓reduceIte]
        rw [hFix_k (g z) hle, hginv_left z hz]
      · dsimp only [θ_til]
        simp only [hle, ↓reduceIte]
    have hUnion : F_A2 ∪ F_A1 = Q_ball := by
      ext z
      simp only [F_A2, F_A1, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hzQ, _⟩ | ⟨hzQ, _⟩) <;> exact hzQ
      · intro hzQ
        rcases le_total ‖g z - p_A‖ r_A1 with h1 | h2
        · exact Or.inl ⟨hzQ, h1⟩
        · exact Or.inr ⟨hzQ, h2⟩
    rw [← hUnion]
    exact hCont_FA2.union_of_isClosed hCont_FA1 hClosed_FA2 hClosed_FA1
  · 
    intro z₁ hz₁Q z₂ hz₂Q hEq
    have hk_eq : k (g z₁) = k (g z₂) := by
      calc k (g z₁) = g (θ_til z₁) := (hθ_master z₁ hz₁Q).2.symm
        _ = g (θ_til z₂) := by rw [hEq]
        _ = k (g z₂) := (hθ_master z₂ hz₂Q).2
    have hg_eq : g z₁ = g z₂ := hInj_k hk_eq
    by_cases hle1 : ‖g z₁ - p_A‖ ≤ r_A1
    · have hle2 : ‖g z₂ - p_A‖ ≤ r_A1 := hg_eq ▸ hle1
      have hθ1 : θ_til z₁ = z₁ := by dsimp only [θ_til]; simp only [hle1, ↓reduceIte]
      have hθ2 : θ_til z₂ = z₂ := by dsimp only [θ_til]; simp only [hle2, ↓reduceIte]
      calc z₁ = θ_til z₁ := hθ1.symm
        _ = θ_til z₂ := hEq
        _ = z₂ := hθ2
    · have hge1 : r_A1 ≤ ‖g z₁ - p_A‖ := le_of_lt (not_le.mp hle1)
      have hge2 : r_A1 ≤ ‖g z₂ - p_A‖ := hg_eq ▸ hge1
      exact hInj_FA1 ⟨hz₁Q, hge1⟩ ⟨hz₂Q, hge2⟩ hg_eq
  · 
    rintro y ⟨z, hzQ, rfl⟩
    exact hθ_in_W z hzQ
  · 
    let K_img : Set R3 := k '' (g '' O_ball)
    have hOpen_Kimg : IsOpen K_img := hOpen_k _ hOpen_gO
    have hEq : θ_til '' O_ball = O_ball ∩ g ⁻¹' K_img := by
      ext u
      constructor
      · rintro ⟨z, hzO, rfl⟩
        have hzQ : z ∈ Q_ball := hO_sub_Q hzO
        refine ⟨hW_sub_O (hθ_in_W z hzQ), ?_⟩
        change g (θ_til z) ∈ K_img
        rw [(hθ_master z hzQ).2]
        exact Set.mem_image_of_mem k (Set.mem_image_of_mem g hzO)
      · rintro ⟨huO, _, ⟨z, hzO, rfl⟩, hgu_eq⟩
        have huQ : u ∈ Q_ball := hO_sub_Q huO
        have hzQ : z ∈ Q_ball := hO_sub_Q hzO
        by_cases hle : ‖g u - p_A‖ ≤ r_A1
        · refine ⟨u, huO, ?_⟩
          dsimp only [θ_til]
          simp only [hle, ↓reduceIte]
        · have hge_u : r_A1 ≤ ‖g u - p_A‖ := le_of_lt (not_le.mp hle)
          obtain ⟨hθz_Q, hθz_eq⟩ := hθ_master z hzQ
          have hg_eq : g (θ_til z) = g u := hθz_eq.trans hgu_eq
          have hge_θz : r_A1 ≤ ‖g (θ_til z) - p_A‖ := hg_eq.symm ▸ hge_u
          refine ⟨z, hzO, ?_⟩
          exact hInj_FA1 ⟨hθz_Q, hge_θz⟩ ⟨huQ, hge_u⟩ hg_eq
    rw [hEq]
    exact (hCont_g.mono hO_sub_Q).isOpen_inter_preimage Metric.isOpen_ball hOpen_Kimg
  · 
    intro z hzA
    have hzQ : z ∈ Q_ball := hO_sub_Q (hAtil_sub hzA)
    have hgz : g z = p_A := (hg_A_iff z hzQ).mpr hzA
    have hle : ‖g z - p_A‖ ≤ r_A1 := by
      rw [hgz, sub_self, norm_zero]
      exact le_of_lt hr_A1_pos
    dsimp only [θ_til]
    simp only [hle, ↓reduceIte]


theorem cellular_cube_shrinking_surjection : ∀ (M₀ : Set R3),
      IsCompact M₀ →
      M₀.Nonempty →
      M₀ ⊆ openCube3 1 →
      (∀ W : Set R3,
        IsOpen W →
        W ⊆ openCube3 1 →
        M₀ ⊆ W →
        ∃ α : R3 → R3,
          ContinuousOn α (closedCube3 1) ∧
          Set.InjOn α (closedCube3 1) ∧
          α '' closedCube3 1 ⊆ W ∧
          IsOpen (α '' openCube3 1) ∧
          M₀ ⊆ α '' openCube3 1) →
      ∃ h_inf : R3 → R3,
        ContinuousOn h_inf (closedCube3 1) ∧
        h_inf '' closedCube3 1 = closedCube3 1 ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, h_inf x = x) ∧
        (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
          h_inf x₁ = h_inf x₂ ↔ (x₁ = x₂ ∨ (x₁ ∈ M₀ ∧ x₂ ∈ M₀))) :=
by
  intro M₀ hComp_M₀ hNe_M₀ hM₀_sub hCell
  classical

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hSup_nonneg : ∀ x : R3, 0 ≤ supNorm3 x :=
    fun x => le_trans (abs_nonneg (x 0)) (le_max_left _ _)
  have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
    intro x i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hSup_le_iff : ∀ (x : R3) (B : ℝ), supNorm3 x ≤ B ↔ ∀ i : Fin 3, |x i| ≤ B := by
    intro x B
    constructor
    · intro h i
      exact le_trans (hCoord_le_sup x i) h
    · intro h
      exact max_le (h 0) (max_le (h 1) (h 2))
  have hSup_lt_iff : ∀ (x : R3) (B : ℝ), supNorm3 x < B ↔ ∀ i : Fin 3, |x i| < B := by
    intro x B
    constructor
    · intro h i
      exact lt_of_le_of_lt (hCoord_le_sup x i) h
    · intro h
      exact max_lt (h 0) (max_lt (h 1) (h 2))
  have hOpenCube_iff_sup : ∀ (B : ℝ) (x : R3), x ∈ openCube3 B ↔ supNorm3 x < B :=
    fun B x => (hSup_lt_iff x B).symm
  have hClosedCube_iff_sup : ∀ (B : ℝ) (x : R3), x ∈ closedCube3 B ↔ supNorm3 x ≤ B :=
    fun B x => (hSup_le_iff x B).symm
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = {x : R3 | supNorm3 x < B} := by
      ext x; exact hOpenCube_iff_sup B x
    rw [hEq]
    exact isOpen_lt hCont_sup continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = {x : R3 | supNorm3 x ≤ B} := by
      ext x; exact hClosedCube_iff_sup B x
    rw [hEq]
    exact isClosed_le hCont_sup continuous_const
  have hOpenSubClosed : ∀ B : ℝ, openCube3 B ⊆ closedCube3 B :=
    fun _ _ hx i => le_of_lt (hx i)
  have hNorm_le_two_sup : ∀ x : R3, ‖x‖ ≤ 2 * supNorm3 x := by
    intro x
    set B := supNorm3 x
    have hB0 : 0 ≤ B := hSup_nonneg x
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ B ^ 2 := by
      intro i
      have hi : |x i| ≤ B := hCoord_le_sup x i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) (hClosedCube 1) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsup1 : supNorm3 x ≤ 1 := (hClosedCube_iff_sup 1 x).mp hx
    linarith [hNorm_le_two_sup x]
  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    change max (|c * x 0|) (max (|c * x 1|) (|c * x 2|)) = c * max (|x 0|) (max (|x 1|) (|x 2|))
    simp only [abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]

  have hCompactInv : ∀ (f : R3 → R3),
      ContinuousOn f (closedCube3 1) → Set.InjOn f (closedCube3 1) →
      ∃ f_inv : R3 → R3,
        ContinuousOn f_inv (f '' closedCube3 1) ∧
        Set.MapsTo f_inv (f '' closedCube3 1) (closedCube3 1) ∧
        (∀ u ∈ closedCube3 1, f_inv (f u) = u) ∧
        (∀ y ∈ f '' closedCube3 1, f (f_inv y) = y) := by
    intro f hContf hInjf
    let f_inv : R3 → R3 := fun y => if hy : y ∈ f '' closedCube3 1 then Classical.choose hy else 0
    have hSpec : ∀ y (hy : y ∈ f '' closedCube3 1), f_inv y ∈ closedCube3 1 ∧ f (f_inv y) = y := by
      intro y hy
      simp only [f_inv, hy, ↓reduceDIte]
      exact Classical.choose_spec hy
    have hLeft : ∀ u ∈ closedCube3 1, f_inv (f u) = u := by
      intro u hu
      obtain ⟨h_in, h_eq⟩ := hSpec (f u) (Set.mem_image_of_mem f hu)
      exact hInjf h_in hu h_eq
    refine ⟨f_inv, ?_, fun y hy => (hSpec y hy).1, hLeft, fun y hy => (hSpec y hy).2⟩
    rw [continuousOn_iff_isClosed]
    intro F hClosedF
    refine ⟨f '' (F ∩ closedCube3 1), ?_, ?_⟩
    · exact ((hCompactCube1.inter_left hClosedF).image_of_continuousOn
        (hContf.mono Set.inter_subset_right)).isClosed
    · ext y
      constructor
      · rintro ⟨hyF, hyImg⟩
        obtain ⟨h_in, h_eq⟩ := hSpec y hyImg
        exact ⟨⟨f_inv y, ⟨hyF, h_in⟩, h_eq⟩, hyImg⟩
      · rintro ⟨⟨u, ⟨huF, huK⟩, rfl⟩, hyImg⟩
        refine ⟨?_, hyImg⟩
        change f_inv (f u) ∈ F
        rw [hLeft u huK]
        exact huF

  
  let V : ℕ → Set R3 := fun n => ⋃ a ∈ M₀, Metric.ball a (1 / ((n : ℝ) + 1))
  have hOpenV : ∀ n : ℕ, IsOpen (V n) :=
    fun n => isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hSubV : ∀ n : ℕ, M₀ ⊆ V n := by
    intro n a ha
    refine Set.mem_biUnion ha ?_
    rw [Metric.mem_ball, dist_self]
    exact div_pos zero_lt_one (Nat.cast_add_one_pos n)
  let GoodOpen : Set R3 → Prop := fun O => IsOpen O ∧ O ⊆ openCube3 1 ∧ M₀ ⊆ O
  have hCellGood : ∀ (n : ℕ) (O : Set R3), GoodOpen O →
      ∃ α : R3 → R3,
        ContinuousOn α (closedCube3 1) ∧
        Set.InjOn α (closedCube3 1) ∧
        α '' closedCube3 1 ⊆ O ∩ V n ∧
        IsOpen (α '' openCube3 1) ∧
        M₀ ⊆ α '' openCube3 1 := by
    intro n O ⟨hOpenO, hSubO, hM₀O⟩
    exact hCell (O ∩ V n) (hOpenO.inter (hOpenV n))
      (Set.inter_subset_left.trans hSubO) (Set.subset_inter hM₀O (hSubV n))
  let pickCell : ℕ → Set R3 → R3 → R3 := fun n O =>
    if hO : GoodOpen O then Classical.choose (hCellGood n O hO) else id
  have hPickSpec : ∀ (n : ℕ) (O : Set R3) (hO : GoodOpen O),
      ContinuousOn (pickCell n O) (closedCube3 1) ∧
      Set.InjOn (pickCell n O) (closedCube3 1) ∧
      pickCell n O '' closedCube3 1 ⊆ O ∩ V n ∧
      IsOpen (pickCell n O '' openCube3 1) ∧
      M₀ ⊆ pickCell n O '' openCube3 1 := by
    intro n O hO
    simp only [pickCell, hO, ↓reduceDIte]
    exact Classical.choose_spec (hCellGood n O hO)
  let α : ℕ → R3 → R3 := fun n =>
    Nat.rec (pickCell 0 (openCube3 1)) (fun k α_k => pickCell (k + 1) (α_k '' openCube3 1)) n
  have hTowerBase : ∀ n : ℕ,
      ContinuousOn (α n) (closedCube3 1) ∧
      Set.InjOn (α n) (closedCube3 1) ∧
      α n '' closedCube3 1 ⊆ openCube3 1 ∧
      α n '' closedCube3 1 ⊆ V n ∧
      IsOpen (α n '' openCube3 1) ∧
      M₀ ⊆ α n '' openCube3 1 := by
    intro n
    induction n with
    | zero =>
      have hG0 : GoodOpen (openCube3 1) := ⟨hOpenCube 1, Set.Subset.rfl, hM₀_sub⟩
      obtain ⟨hC, hI, hSub, hOp, hM⟩ := hPickSpec 0 (openCube3 1) hG0
      exact ⟨hC, hI, hSub.trans Set.inter_subset_left, hSub.trans Set.inter_subset_right, hOp, hM⟩
    | succ k ih =>
      obtain ⟨_, _, hSubCube, _, hOp_k, hM_k⟩ := ih
      have hGk : GoodOpen (α k '' openCube3 1) :=
        ⟨hOp_k, (Set.image_mono (hOpenSubClosed 1)).trans hSubCube, hM_k⟩
      obtain ⟨hC, hI, hSub, hOp, hM⟩ := hPickSpec (k + 1) (α k '' openCube3 1) hGk
      exact ⟨hC, hI, (hSub.trans Set.inter_subset_left).trans hGk.2.1,
        hSub.trans Set.inter_subset_right, hOp, hM⟩
  have hTowerNest : ∀ n : ℕ, α (n + 1) '' closedCube3 1 ⊆ α n '' openCube3 1 := by
    intro n
    obtain ⟨_, _, hSubCube, _, hOp_n, hM_n⟩ := hTowerBase n
    have hGn : GoodOpen (α n '' openCube3 1) :=
      ⟨hOp_n, (Set.image_mono (hOpenSubClosed 1)).trans hSubCube, hM_n⟩
    exact (hPickSpec (n + 1) (α n '' openCube3 1) hGn).2.2.1.trans Set.inter_subset_left

  let C_cell : ℕ → Set R3 := fun n => α n '' closedCube3 1
  let O_cell : ℕ → Set R3 := fun n => α n '' openCube3 1
  have hInvAll : ∀ n : ℕ, ∃ f_inv : R3 → R3,
      ContinuousOn f_inv (C_cell n) ∧
      Set.MapsTo f_inv (C_cell n) (closedCube3 1) ∧
      (∀ u ∈ closedCube3 1, f_inv (α n u) = u) ∧
      (∀ y ∈ C_cell n, α n (f_inv y) = y) :=
    fun n => hCompactInv (α n) (hTowerBase n).1 (hTowerBase n).2.1
  choose α_inv hCont_αinv hMaps_αinv hLeft_α hRight_α using hInvAll

  have hInter_C : ∀ x : R3, (∀ n : ℕ, x ∈ C_cell n) ↔ x ∈ M₀ := by
    intro x
    constructor
    · intro hxAll
      by_contra hxNot
      have hOpenCompl : IsOpen M₀ᶜ := isOpen_compl_iff.mpr hComp_M₀.isClosed
      obtain ⟨ε, hε, hBallCompl⟩ := Metric.isOpen_iff.mp hOpenCompl x hxNot
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hxVn : x ∈ V n := (hTowerBase n).2.2.2.1 (hxAll n)
      rcases Set.mem_iUnion₂.mp hxVn with ⟨a, haM₀, hxBall⟩
      rw [Metric.mem_ball, dist_comm] at hxBall
      have haBall : a ∈ Metric.ball x ε := Metric.mem_ball.mpr (lt_trans hxBall hn)
      exact hBallCompl haBall haM₀
    · intro hxM₀ n
      exact Set.image_mono (hOpenSubClosed 1) ((hTowerBase n).2.2.2.2.2 hxM₀)

  
  let γ_hi : ℝ → ℝ → ℝ → ℝ := fun r δ t =>
    if t ≤ 1 then δ + ((1 - δ) / (1 - r)) * (t - r) else t
  let γ : ℝ → ℝ → ℝ → ℝ := fun r δ t =>
    if t ≤ r then (δ / r) * t else γ_hi r δ t
  let m_scale : ℝ → ℝ → ℝ → ℝ := fun r δ t =>
    if t ≤ r then δ / r else γ r δ t / t
  let S_rad : ℝ → ℝ → R3 → R3 := fun r δ u =>
    m_scale r δ (supNorm3 u) • u

  have hCont_γhi : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → Continuous (γ_hi r δ) := by
    intro r δ hr
    refine Continuous.if_le
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      continuous_id continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr.2)
    field_simp [h1r]
    ring
  have hCont_γ : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → Continuous (γ r δ) := by
    intro r δ hr
    refine Continuous.if_le (continuous_const.mul continuous_id) (hCont_γhi hr)
      continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have hr_ne : r ≠ 0 := ne_of_gt hr.1
    have hr_le1 : r ≤ 1 := le_of_lt hr.2
    dsimp only [γ_hi]
    simp only [hr_le1, ↓reduceIte]
    field_simp [hr_ne]
    ring
  have hCont_m : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → Continuous (m_scale r δ) := by
    intro r δ hr
    refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
    · refine (hCont_γ hr).continuousOn.div continuousOn_id ?_
      intro t ht
      exact ne_of_gt (lt_of_lt_of_le hr.1 ht)
    · intro t ht
      rw [ht]
      have hr_ne : r ≠ 0 := ne_of_gt hr.1
      dsimp only [γ]
      simp only [le_rfl, ↓reduceIte, mul_div_cancel_right₀ _ hr_ne]
  have hCont_S : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → Continuous (S_rad r δ) :=
    fun hr => ((hCont_m hr).comp hCont_sup).smul continuous_id

  have hγ_props : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ t : ℝ, 0 ≤ t →
        0 ≤ γ r δ t ∧
        0 < m_scale r δ t ∧
        m_scale r δ t * t = γ r δ t ∧
        (t ≤ r → γ r δ t ≤ δ) ∧
        (r < t → t ≤ 1 → δ < γ r δ t ∧ γ r δ t ≤ 1) ∧
        (1 ≤ t → γ r δ t = t) := by
    intro r δ hr hδ t ht0
    have hr_pos : 0 < r := hr.1
    have hr_lt1 : r < 1 := hr.2
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt1 : δ < 1 := hδ.2
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
    have hslope_pos : 0 < (1 - δ) / (1 - r) := div_pos h1δ_pos h1r_pos
    by_cases htr : t ≤ r
    · have hγ_eq : γ r δ t = (δ / r) * t := by dsimp only [γ]; simp only [htr, ↓reduceIte]
      have hm_eq : m_scale r δ t = δ / r := by dsimp only [m_scale]; simp only [htr, ↓reduceIte]
      have hδr_pos : 0 < δ / r := div_pos hδ_pos hr_pos
      have hγ_nn : 0 ≤ γ r δ t := by rw [hγ_eq]; exact mul_nonneg (le_of_lt hδr_pos) ht0
      have hγ_le_δ : γ r δ t ≤ δ := by
        rw [hγ_eq]
        calc (δ / r) * t ≤ (δ / r) * r := mul_le_mul_of_nonneg_left htr (le_of_lt hδr_pos)
          _ = δ := div_mul_cancel₀ δ (ne_of_gt hr_pos)
      refine ⟨hγ_nn, hm_eq ▸ hδr_pos, by rw [hm_eq, hγ_eq], fun _ => hγ_le_δ,
        fun hgt _ => absurd htr (not_le.mpr hgt), fun hge1 => by linarith⟩
    · have hrt : r < t := not_le.mp htr
      have ht_pos : 0 < t := lt_trans hr_pos hrt
      have hm_eq : m_scale r δ t = γ r δ t / t := by dsimp only [m_scale]; simp only [htr, ↓reduceIte]
      by_cases ht1 : t ≤ 1
      · have hγ_eq : γ r δ t = δ + ((1 - δ) / (1 - r)) * (t - r) := by
          dsimp only [γ, γ_hi]; simp only [htr, ht1, ↓reduceIte]
        have hgt_δ : δ < γ r δ t := by
          rw [hγ_eq]
          have : 0 < ((1 - δ) / (1 - r)) * (t - r) := mul_pos hslope_pos (sub_pos.mpr hrt)
          linarith
        have hle_1 : γ r δ t ≤ 1 := by
          rw [hγ_eq]
          have hmul : ((1 - δ) / (1 - r)) * (t - r) ≤ ((1 - δ) / (1 - r)) * (1 - r) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hslope_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt h1r_pos)] at hmul
          linarith
        have hγ_pos : 0 < γ r δ t := lt_trans hδ_pos hgt_δ
        refine ⟨le_of_lt hγ_pos, ?_, ?_, fun hle => absurd hle htr,
          fun _ _ => ⟨hgt_δ, hle_1⟩, ?_⟩
        · rw [hm_eq]; exact div_pos hγ_pos ht_pos
        · rw [hm_eq, div_mul_cancel₀ _ (ne_of_gt ht_pos)]
        · intro hge1
          have ht_eq1 : t = 1 := le_antisymm ht1 hge1
          subst ht_eq1
          rw [hγ_eq, div_mul_cancel₀ _ (ne_of_gt h1r_pos)]
          ring
      · have h1t : 1 < t := not_le.mp ht1
        have hγ_eq : γ r δ t = t := by
          dsimp only [γ, γ_hi]; simp only [htr, ht1, ↓reduceIte]
        refine ⟨by linarith, ?_, ?_, fun hle => absurd hle htr,
          fun _ hle1 => absurd hle1 ht1, fun _ => hγ_eq⟩
        · rw [hm_eq, hγ_eq, div_self (ne_of_gt ht_pos)]; exact zero_lt_one
        · rw [hm_eq, div_mul_cancel₀ _ (ne_of_gt ht_pos)]

  have hγ_inv : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ t : ℝ, 0 ≤ t → γ δ r (γ r δ t) = t := by
    have hγ_le_eq : ∀ (a b s : ℝ), s ≤ a → γ a b s = (b / a) * s := by
      intro a b s hs; dsimp only [γ]; simp only [hs, ↓reduceIte]
    have hγ_mid_eq : ∀ (a b s : ℝ), ¬ (s ≤ a) → s ≤ 1 →
        γ a b s = b + ((1 - b) / (1 - a)) * (s - a) := by
      intro a b s h1 h2; dsimp only [γ, γ_hi]; simp only [h1, h2, ↓reduceIte]
    intro r δ hr hδ t ht0
    obtain ⟨_, _, _, h_le_r, h_mid, h_ge1⟩ := hγ_props hr hδ t ht0
    by_cases htr : t ≤ r
    · rw [hγ_le_eq δ r _ (h_le_r htr), hγ_le_eq r δ t htr]
      field_simp [ne_of_gt hr.1, ne_of_gt hδ.1]
    · have hrt : r < t := not_le.mp htr
      by_cases ht1 : t ≤ 1
      · obtain ⟨hs_gt, hs_le1⟩ := h_mid hrt ht1
        rw [hγ_mid_eq δ r _ (not_le.mpr hs_gt) hs_le1, hγ_mid_eq r δ t htr ht1]
        have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr.2)
        have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hδ.2)
        field_simp [h1r, h1δ]
        ring
      · have h1t : 1 < t := not_le.mp ht1
        have hγ1 : γ r δ t = t := h_ge1 (le_of_lt h1t)
        rw [hγ1]
        exact (hγ_props hδ hr t ht0).2.2.2.2.2 (le_of_lt h1t)

  have hSup_S : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ u : R3, supNorm3 (S_rad r δ u) = γ r δ (supNorm3 u) := by
    intro r δ hr hδ u
    obtain ⟨_, hm_pos, hm_mul, _, _, _⟩ := hγ_props hr hδ (supNorm3 u) (hSup_nonneg u)
    dsimp only [S_rad]
    rw [hSup_smul _ _ (le_of_lt hm_pos), hm_mul]

  have hS_inv : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ u : R3, S_rad δ r (S_rad r δ u) = u := by
    intro r δ hr hδ u
    by_cases hu0 : u = 0
    · subst hu0; simp [S_rad]
    · set t := supNorm3 u
      have ht0 : 0 ≤ t := hSup_nonneg u
      have ht_ne : t ≠ 0 := by
        intro htz
        apply hu0
        ext i
        have hi : |u i| ≤ 0 := htz ▸ hCoord_le_sup u i
        exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
      have hs_eq : supNorm3 (S_rad r δ u) = γ r δ t := hSup_S hr hδ u
      obtain ⟨hs0, _, hm1, _, _, _⟩ := hγ_props hr hδ t ht0
      obtain ⟨_, _, hm2, _, _, _⟩ := hγ_props hδ hr (γ r δ t) hs0
      dsimp only [S_rad]
      rw [hs_eq, smul_smul]
      have hprod_t : (m_scale δ r (γ r δ t) * m_scale r δ t) * t = 1 * t := by
        rw [mul_assoc, hm1, hm2, hγ_inv hr hδ t ht0, one_mul]
      rw [mul_right_cancel₀ ht_ne hprod_t, one_smul]

  have hS_fix_out : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ u : R3, u ∉ openCube3 1 → S_rad r δ u = u := by
    intro r δ hr hδ u huOut
    have ht_ge1 : 1 ≤ supNorm3 u := not_lt.mp (mt (hOpenCube_iff_sup 1 u).mpr huOut)
    have ht_pos : 0 < supNorm3 u := lt_of_lt_of_le zero_lt_one ht_ge1
    obtain ⟨_, _, hm_mul, _, _, h_ge1⟩ := hγ_props hr hδ (supNorm3 u) (le_of_lt ht_pos)
    have hm_one : m_scale r δ (supNorm3 u) = 1 := by
      have h1 : m_scale r δ (supNorm3 u) * supNorm3 u = 1 * supNorm3 u := by
        rw [hm_mul, h_ge1 ht_ge1, one_mul]
      exact mul_right_cancel₀ (ne_of_gt ht_pos) h1
    dsimp only [S_rad]
    rw [hm_one, one_smul]

  have hS_maps_cube1 : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
      Set.MapsTo (S_rad r δ) (closedCube3 1) (closedCube3 1) := by
    intro r δ hr hδ u hu
    rw [hClosedCube_iff_sup] at hu ⊢
    rw [hSup_S hr hδ u]
    obtain ⟨_, _, _, h_le_r, h_mid, _⟩ := hγ_props hr hδ (supNorm3 u) (hSup_nonneg u)
    by_cases htr : supNorm3 u ≤ r
    · exact le_trans (h_le_r htr) (le_of_lt hδ.2)
    · exact (h_mid (not_le.mp htr) hu).2

  have hS_maps_inner : ∀ {r δ : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ u ∈ closedCube3 r, S_rad r δ u ∈ closedCube3 δ := by
    intro r δ hr hδ u hu
    rw [hClosedCube_iff_sup] at hu ⊢
    rw [hSup_S hr hδ u]
    exact (hγ_props hr hδ (supNorm3 u) (hSup_nonneg u)).2.2.2.1 hu

  let ValidHomeo : ((R3 → R3) × (R3 → R3)) → Prop := fun p =>
    ContinuousOn p.1 (closedCube3 1) ∧
    Set.MapsTo p.1 (closedCube3 1) (closedCube3 1) ∧
    Set.MapsTo p.2 (closedCube3 1) (closedCube3 1) ∧
    (∀ x ∈ closedCube3 1, p.2 (p.1 x) = x) ∧
    (∀ y ∈ closedCube3 1, p.1 (p.2 y) = y)

  have hSingleStep : ∀ (n : ℕ) (p : (R3 → R3) × (R3 → R3)),
      ValidHomeo p →
      ∃ q : (R3 → R3) × (R3 → R3),
        ValidHomeo q ∧
        (∀ x ∈ closedCube3 1 \ C_cell n, q.1 x = p.1 x) ∧
        (∀ x ∈ C_cell n, q.1 x ∈ p.1 '' C_cell n) ∧
        (∀ u ∈ q.1 '' C_cell (n + 1), ∀ v ∈ q.1 '' C_cell (n + 1),
          ‖u - v‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n ⟨h, h_inv⟩ ⟨hCont_h, hMaps_h, hMaps_hinv, hLeft_h, hRight_h⟩
    dsimp only at hCont_h hMaps_h hMaps_hinv hLeft_h hRight_h
    obtain ⟨hCont_αn, _, hCn_sub_open1, _, hOpen_On, _⟩ := hTowerBase n
    have hComp_Cn : IsCompact (C_cell n) := hCompactCube1.image_of_continuousOn hCont_αn
    have hComp_Cn1 : IsCompact (C_cell (n + 1)) :=
      hCompactCube1.image_of_continuousOn (hTowerBase (n + 1)).1
    have hNe_Cn1 : (C_cell (n + 1)).Nonempty :=
      hNe_M₀.mono ((hTowerBase (n + 1)).2.2.2.2.2.trans (Set.image_mono (hOpenSubClosed 1)))
    have hCn1_sub_On : C_cell (n + 1) ⊆ O_cell n := hTowerNest n
    have hOn_sub_Cn : O_cell n ⊆ C_cell n := Set.image_mono (hOpenSubClosed 1)
    have hCn_sub_cube1 : C_cell n ⊆ closedCube3 1 := hCn_sub_open1.trans (hOpenSubClosed 1)

    let K_pre : Set R3 := α_inv n '' C_cell (n + 1)
    have hComp_Kpre : IsCompact K_pre :=
      hComp_Cn1.image_of_continuousOn (hCont_αinv n |>.mono (hCn1_sub_On.trans hOn_sub_Cn))
    have hNe_Kpre : K_pre.Nonempty := hNe_Cn1.image (α_inv n)
    have hKpre_in_open1 : K_pre ⊆ openCube3 1 := by
      rintro u ⟨x, hx, rfl⟩
      rcases hCn1_sub_On hx with ⟨w, hw, rfl⟩
      rw [hLeft_α n w (hOpenSubClosed 1 hw)]
      exact hw
    obtain ⟨u_max, hu_max_mem, hu_max_le⟩ :=
      hComp_Kpre.exists_isMaxOn hNe_Kpre hCont_sup.continuousOn
    have hu_max_lt1 : supNorm3 u_max < 1 :=
      (hOpenCube_iff_sup 1 u_max).mp (hKpre_in_open1 hu_max_mem)
    have hu_max_nn : 0 ≤ supNorm3 u_max := hSup_nonneg u_max
    let r : ℝ := (1 + supNorm3 u_max) / 2
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hKpre_sub_r : K_pre ⊆ closedCube3 r := by
      intro u hu
      rw [hClosedCube_iff_sup]
      have hle : supNorm3 u ≤ supNorm3 u_max := isMaxOn_iff.mp hu_max_le u hu
      dsimp [r]
      linarith

    let ε_n : ℝ := (1 / 2 : ℝ) ^ (n + 1)
    have hε_pos : 0 < ε_n := pow_pos (by norm_num) (n + 1)
    have hCont_hα : ContinuousOn (h ∘ α n) (closedCube3 1) :=
      hCont_h.comp hCont_αn (fun u hu => hCn_sub_cube1 (Set.mem_image_of_mem (α n) hu))
    have hUC := hCompactCube1.uniformContinuousOn_of_continuous hCont_hα
    obtain ⟨δ_uc, hδ_uc_pos, hUC_spec⟩ := Metric.uniformContinuousOn_iff.mp hUC ε_n hε_pos
    let δ : ℝ := min (δ_uc / 8) (1 / 2)
    have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hδ_le_uc : δ ≤ δ_uc / 8 := min_le_left _ _
    have hDiam_δ : ∀ u ∈ closedCube3 δ, ∀ v ∈ closedCube3 δ,
        ‖h (α n u) - h (α n v)‖ ≤ ε_n := by
      intro u hu v hv
      have hu1 : u ∈ closedCube3 1 := fun i => le_trans (hu i) (le_of_lt hδ_mem.2)
      have hv1 : v ∈ closedCube3 1 := fun i => le_trans (hv i) (le_of_lt hδ_mem.2)
      have hsup_uv : supNorm3 (u - v) ≤ 2 * δ := by
        rw [hSup_le_iff]
        intro i
        calc |(u - v) i| = |u i - v i| := rfl
          _ ≤ |u i| + |v i| := abs_sub _ _
          _ ≤ δ + δ := add_le_add (hu i) (hv i)
          _ = 2 * δ := by ring
      have hdist_lt : dist u v < δ_uc := by
        rw [dist_eq_norm]
        have h1 : ‖u - v‖ ≤ 2 * supNorm3 (u - v) := hNorm_le_two_sup (u - v)
        linarith
      have hlt_ε : dist (h (α n u)) (h (α n v)) < ε_n := hUC_spec u hu1 v hv1 hdist_lt
      rw [dist_eq_norm] at hlt_ε
      exact le_of_lt hlt_ε

    let ϕ : R3 → R3 := fun x =>
      if x ∈ C_cell n then α n (S_rad r δ (α_inv n x)) else x
    let ϕ_inv : R3 → R3 := fun y =>
      if y ∈ C_cell n then α n (S_rad δ r (α_inv n y)) else y
    have hCont_ϕ : Continuous ϕ := by
      rw [← continuousOn_univ]
      have hUniv : (Set.univ : Set R3) = C_cell n ∪ (O_cell n)ᶜ := by
        ext x
        simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
        by_cases hxO : x ∈ O_cell n
        · exact Or.inl (hOn_sub_Cn hxO)
        · exact Or.inr hxO
      rw [hUniv]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hComp_Cn.isClosed
        (isClosed_compl_iff.mpr hOpen_On)
      · have hC_in : ContinuousOn (fun x => α n (S_rad r δ (α_inv n x))) (C_cell n) :=
          hCont_αn.comp ((hCont_S hr_mem).continuousOn.comp (hCont_αinv n) (hMaps_αinv n))
            (fun x hx => hS_maps_cube1 hr_mem hδ_mem (hMaps_αinv n hx))
        exact hC_in.congr (fun x hx => by simp [ϕ, hx])
      · refine continuousOn_id.congr (fun x hx => ?_)
        change x ∉ O_cell n at hx
        by_cases hxC : x ∈ C_cell n
        · simp only [ϕ, hxC, ↓reduceIte, id_eq]
          have hu_not_open : α_inv n x ∉ openCube3 1 := by
            intro hu_open
            exact hx ⟨α_inv n x, hu_open, hRight_α n x hxC⟩
          rw [hS_fix_out hr_mem hδ_mem _ hu_not_open, hRight_α n x hxC]
        · simp [ϕ, hxC]

    have hϕ_mem_C : ∀ x ∈ C_cell n, ϕ x ∈ C_cell n := by
      intro x hx
      simp only [ϕ, hx, ↓reduceIte]
      exact Set.mem_image_of_mem (α n) (hS_maps_cube1 hr_mem hδ_mem (hMaps_αinv n hx))
    have hϕinv_mem_C : ∀ y ∈ C_cell n, ϕ_inv y ∈ C_cell n := by
      intro y hy
      simp only [ϕ_inv, hy, ↓reduceIte]
      exact Set.mem_image_of_mem (α n) (hS_maps_cube1 hδ_mem hr_mem (hMaps_αinv n hy))
    have hϕ_left : ∀ x : R3, ϕ_inv (ϕ x) = x := by
      intro x
      by_cases hx : x ∈ C_cell n
      · have hϕx_C : ϕ x ∈ C_cell n := hϕ_mem_C x hx
        have hSu : S_rad r δ (α_inv n x) ∈ closedCube3 1 :=
          hS_maps_cube1 hr_mem hδ_mem (hMaps_αinv n hx)
        have hϕx_eq : ϕ x = α n (S_rad r δ (α_inv n x)) := by simp [ϕ, hx]
        have hϕinv_eq : ϕ_inv (ϕ x) = α n (S_rad δ r (α_inv n (ϕ x))) := by simp [ϕ_inv, hϕx_C]
        rw [hϕinv_eq, hϕx_eq, hLeft_α n _ hSu, hS_inv hr_mem hδ_mem, hRight_α n x hx]
      · have hϕx_eq : ϕ x = x := by simp [ϕ, hx]
        rw [hϕx_eq]
        simp [ϕ_inv, hx]
    have hϕ_right : ∀ y : R3, ϕ (ϕ_inv y) = y := by
      intro y
      by_cases hy : y ∈ C_cell n
      · have hϕy_C : ϕ_inv y ∈ C_cell n := hϕinv_mem_C y hy
        have hSu : S_rad δ r (α_inv n y) ∈ closedCube3 1 :=
          hS_maps_cube1 hδ_mem hr_mem (hMaps_αinv n hy)
        have hϕy_eq : ϕ_inv y = α n (S_rad δ r (α_inv n y)) := by simp [ϕ_inv, hy]
        have hϕ_eq : ϕ (ϕ_inv y) = α n (S_rad r δ (α_inv n (ϕ_inv y))) := by simp [ϕ, hϕy_C]
        rw [hϕ_eq, hϕy_eq, hLeft_α n _ hSu, hS_inv hδ_mem hr_mem, hRight_α n y hy]
      · have hϕy_eq : ϕ_inv y = y := by simp [ϕ_inv, hy]
        rw [hϕy_eq]
        simp [ϕ, hy]
    have hMaps_ϕ : Set.MapsTo ϕ (closedCube3 1) (closedCube3 1) := by
      intro x hx
      by_cases hxC : x ∈ C_cell n
      · exact hCn_sub_cube1 (hϕ_mem_C x hxC)
      · simpa [ϕ, hxC] using hx
    have hMaps_ϕinv : Set.MapsTo ϕ_inv (closedCube3 1) (closedCube3 1) := by
      intro y hy
      by_cases hyC : y ∈ C_cell n
      · exact hCn_sub_cube1 (hϕinv_mem_C y hyC)
      · simpa [ϕ_inv, hyC] using hy

    let h' : R3 → R3 := fun x => h (ϕ x)
    let h'_inv : R3 → R3 := fun y => ϕ_inv (h_inv y)
    refine ⟨(h', h'_inv), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact hCont_h.comp hCont_ϕ.continuousOn hMaps_ϕ
    · exact hMaps_h.comp hMaps_ϕ
    · exact hMaps_ϕinv.comp hMaps_hinv
    · intro x hx
      dsimp only [h', h'_inv]
      rw [hLeft_h (ϕ x) (hMaps_ϕ hx), hϕ_left x]
    · intro y hy
      dsimp only [h', h'_inv]
      rw [hϕ_right (h_inv y), hRight_h y hy]
    · intro x hx
      simp [h', ϕ, hx.2]
    · intro x hx
      exact Set.mem_image_of_mem h (hϕ_mem_C x hx)
    · rintro u ⟨x₁, hx₁, rfl⟩ v ⟨x₂, hx₂, rfl⟩
      have hx₁_C : x₁ ∈ C_cell n := hOn_sub_Cn (hCn1_sub_On hx₁)
      have hx₂_C : x₂ ∈ C_cell n := hOn_sub_Cn (hCn1_sub_On hx₂)
      have hw₁ : S_rad r δ (α_inv n x₁) ∈ closedCube3 δ :=
        hS_maps_inner hr_mem hδ_mem _ (hKpre_sub_r (Set.mem_image_of_mem (α_inv n) hx₁))
      have hw₂ : S_rad r δ (α_inv n x₂) ∈ closedCube3 δ :=
        hS_maps_inner hr_mem hδ_mem _ (hKpre_sub_r (Set.mem_image_of_mem (α_inv n) hx₂))
      have h1 : h' x₁ = h (α n (S_rad r δ (α_inv n x₁))) := by simp [h', ϕ, hx₁_C]
      have h2 : h' x₂ = h (α n (S_rad r δ (α_inv n x₂))) := by simp [h', ϕ, hx₂_C]
      dsimp only
      rw [h1, h2]
      exact hDiam_δ _ hw₁ _ hw₂

  
  let stepHomeo : ℕ → ((R3 → R3) × (R3 → R3)) → ((R3 → R3) × (R3 → R3)) := fun n p =>
    if hp : ValidHomeo p then Classical.choose (hSingleStep n p hp) else (id, id)
  let stage : ℕ → ((R3 → R3) × (R3 → R3)) := fun n =>
    Nat.rec (id, id) (fun k p_k => stepHomeo k p_k) n
  have hStageValid : ∀ n : ℕ, ValidHomeo (stage n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨continuousOn_id, fun _ hx => hx, fun _ hy => hy, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      change ValidHomeo (stepHomeo k (stage k))
      simp only [stepHomeo, ih, ↓reduceDIte]
      exact (Classical.choose_spec (hSingleStep k (stage k) ih)).1
  have hStageStep : ∀ n : ℕ,
      (∀ x ∈ closedCube3 1 \ C_cell n, (stage (n + 1)).1 x = (stage n).1 x) ∧
      (∀ x ∈ C_cell n, (stage (n + 1)).1 x ∈ (stage n).1 '' C_cell n) ∧
      (∀ u ∈ (stage (n + 1)).1 '' C_cell (n + 1),
        ∀ v ∈ (stage (n + 1)).1 '' C_cell (n + 1), ‖u - v‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    have hv := hStageValid n
    have hEqStep : stage (n + 1) = Classical.choose (hSingleStep n (stage n) hv) := by
      change stepHomeo n (stage n) = _
      simp only [stepHomeo, hv, ↓reduceDIte]
    rw [hEqStep]
    exact (Classical.choose_spec (hSingleStep n (stage n) hv)).2
  have hStageBdry : ∀ n : ℕ, ∀ x ∈ closedCube3 1 \ openCube3 1, (stage n).1 x = x := by
    intro n
    induction n with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      have hx_not_C : x ∉ C_cell k := fun hxC => hx.2 ((hTowerBase k).2.2.1 hxC)
      rw [(hStageStep k).1 x ⟨hx.1, hx_not_C⟩, ih x hx]

  let D : ℕ → Set R3 := fun n => C_cell (n + 1)
  let H : ℕ → R3 → R3 := fun n => (stage (n + 1)).1
  let H_inv : ℕ → R3 → R3 := fun n => (stage (n + 1)).2
  have hD_compact : ∀ n : ℕ, IsCompact (D n) :=
    fun n => hCompactCube1.image_of_continuousOn (hTowerBase (n + 1)).1
  have hD_nest : ∀ n : ℕ, D (n + 1) ⊆ D n :=
    fun n => (hTowerNest (n + 1)).trans (Set.image_mono (hOpenSubClosed 1))
  have hD_antitone : Antitone D := antitone_nat_of_succ_le hD_nest
  have hD_sub_open1 : ∀ n : ℕ, D n ⊆ openCube3 1 :=
    fun n => (hTowerBase (n + 1)).2.2.1
  have hD_sub_cube1 : ∀ n : ℕ, D n ⊆ closedCube3 1 :=
    fun n => (hD_sub_open1 n).trans (hOpenSubClosed 1)
  have hD_inter : ∀ x : R3, (∀ n : ℕ, x ∈ D n) ↔ x ∈ M₀ := by
    intro x
    rw [← hInter_C x]
    constructor
    · intro h k
      cases k with
      | zero => exact Set.image_mono (hOpenSubClosed 1) (hTowerNest 0 (h 0))
      | succ m => exact h m
    · intro h n
      exact h (n + 1)
  have hH_valid : ∀ n : ℕ, ValidHomeo (H n, H_inv n) := fun n => hStageValid (n + 1)
  have hH_bdry : ∀ n : ℕ, ∀ x ∈ closedCube3 1 \ openCube3 1, H n x = x :=
    fun n => hStageBdry (n + 1)
  have hH_out : ∀ n : ℕ, ∀ x ∈ closedCube3 1 \ D n, H (n + 1) x = H n x :=
    fun n => (hStageStep (n + 1)).1
  have hH_in : ∀ n : ℕ, ∀ x ∈ D n, H (n + 1) x ∈ H n '' D n :=
    fun n => (hStageStep (n + 1)).2.1
  have hH_diam : ∀ n : ℕ, ∀ u ∈ H n '' D n, ∀ v ∈ H n '' D n, ‖u - v‖ ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    fun n => (hStageStep n).2.2

  have hStepDist : ∀ x ∈ closedCube3 1, ∀ n : ℕ,
      dist (H n x) (H (n + 1) x) ≤ (1 : ℝ) / 2 / 2 ^ n := by
    intro x hx n
    have hPowEq : ((1 / 2 : ℝ) ^ (n + 1)) = (1 : ℝ) / 2 / 2 ^ n := by
      rw [pow_succ, div_pow, one_pow]
      ring
    by_cases hxD : x ∈ D n
    · rw [dist_eq_norm, ← hPowEq]
      exact hH_diam n _ (Set.mem_image_of_mem (H n) hxD) _ (hH_in n x hxD)
    · rw [hH_out n x ⟨hx, hxD⟩, dist_self]
      exact div_nonneg (by norm_num) (pow_nonneg (by norm_num) n)

  have hHasLim : ∀ x ∈ closedCube3 1, ∃ y : R3,
      Filter.Tendsto (fun n => H n x) Filter.atTop (nhds y) :=
    fun x hx => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hStepDist x hx))
  let h_inf : R3 → R3 := fun x =>
    if hx : x ∈ closedCube3 1 then Classical.choose (hHasLim x hx) else x
  have hTendsto : ∀ x ∈ closedCube3 1,
      Filter.Tendsto (fun n => H n x) Filter.atTop (nhds (h_inf x)) := by
    intro x hx
    simp only [h_inf, hx, ↓reduceDIte]
    exact Classical.choose_spec (hHasLim x hx)
  have hDistLim : ∀ x ∈ closedCube3 1, ∀ n : ℕ,
      dist (H n x) (h_inf x) ≤ (1 / 2 : ℝ) ^ n := by
    intro x hx n
    have hbd := dist_le_of_le_geometric_two_of_tendsto (hStepDist x hx) (hTendsto x hx) n
    rwa [div_pow, one_pow]
  have hUnif : TendstoUniformlyOn H h_inf Filter.atTop (closedCube3 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
    rw [dist_comm]
    exact lt_of_le_of_lt
      (le_trans (hDistLim x hx n) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)) hN
  have hCont_hinf : ContinuousOn h_inf (closedCube3 1) :=
    hUnif.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall
      (fun n => (hH_valid n).1)))

  have hFix_hinf : ∀ x ∈ closedCube3 1 \ openCube3 1, h_inf x = x := by
    intro x hx
    have hEqSeq : (fun n => H n x) = fun _ => x := funext (fun n => hH_bdry n x hx)
    have hT1 := hTendsto x hx.1
    rw [hEqSeq] at hT1
    exact tendsto_nhds_unique hT1 tendsto_const_nhds

  have hImg_hinf : h_inf '' closedCube3 1 = closedCube3 1 := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact (hClosedCube 1).mem_of_tendsto (hTendsto x hx)
        (Filter.Eventually.of_forall (fun n => (hH_valid n).2.1 hx))
    · intro z hz
      let x_seq : ℕ → R3 := fun n => H_inv n z
      have hx_mem : ∀ n : ℕ, x_seq n ∈ closedCube3 1 := fun n => (hH_valid n).2.2.1 hz
      have hHx_eq : ∀ n : ℕ, H n (x_seq n) = z := fun n => (hH_valid n).2.2.2.2 z hz
      obtain ⟨x_star, hx_star, φ, hφ_mono, hSubseq⟩ :=
        hCompactCube1.tendsto_subseq hx_mem
      refine ⟨x_star, hx_star, ?_⟩
      by_contra hne
      let ε : ℝ := dist (h_inf x_star) z
      have hε_pos : 0 < ε := dist_pos.mpr hne
      obtain ⟨δ_c, hδ_c, hCont_at⟩ :=
        Metric.continuousOn_iff.mp hCont_hinf x_star hx_star (ε / 2) (by linarith)
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hSubseq δ_c hδ_c
      obtain ⟨K₂, hK₂⟩ :=
        exists_pow_lt_of_lt_one (by linarith : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      let k : ℕ := max K₁ K₂
      have hk₁ : K₁ ≤ k := le_max_left _ _
      have hk₂ : K₂ ≤ φ k := le_trans (le_max_right _ _) (hφ_mono.id_le k)
      have hd1 : dist (h_inf (x_seq (φ k))) (h_inf x_star) < ε / 2 :=
        hCont_at (x_seq (φ k)) (hx_mem (φ k)) (hK₁ k hk₁)
      have hd2 : dist z (h_inf (x_seq (φ k))) < ε / 2 := by
        rw [← hHx_eq (φ k)]
        exact lt_of_le_of_lt
          (le_trans (hDistLim (x_seq (φ k)) (hx_mem (φ k)) (φ k))
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk₂))
          hK₂
      have htri : dist (h_inf x_star) z ≤
          dist (h_inf x_star) (h_inf (x_seq (φ k))) + dist (h_inf (x_seq (φ k))) z :=
        dist_triangle _ _ _
      rw [dist_comm (h_inf x_star) (h_inf (x_seq (φ k))),
          dist_comm (h_inf (x_seq (φ k))) z] at htri
      dsimp only [ε] at hd1 hd2
      linarith

  have hImg_antitone : Antitone (fun n => H n '' D n) := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    rintro y ⟨x, hx, rfl⟩
    exact hH_in n x (hD_nest n hx)
  have hConstOut : ∀ n : ℕ, ∀ x ∈ closedCube3 1 \ D n, h_inf x = H n x := by
    intro n x hx
    have hStepEq : ∀ d : ℕ, H (n + d) x = H n x := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        have hx_not_nd : x ∉ D (n + d) :=
          fun hnd => hx.2 (hD_antitone (Nat.le_add_right n d) hnd)
        rw [Nat.add_succ, hH_out (n + d) x ⟨hx.1, hx_not_nd⟩, ih]
    have hTendConst : Filter.Tendsto (fun m => H m x) Filter.atTop (nhds (H n x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨n, fun m hm => ?_⟩
      have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hm
      rw [← hm_eq, hStepEq (m - n), dist_self]
      exact hε
    exact tendsto_nhds_unique (hTendsto x hx.1) hTendConst

  have hTrapIn : ∀ n : ℕ, ∀ x ∈ D n, h_inf x ∈ H n '' D n := by
    intro n x hx
    have hStepMem : ∀ d : ℕ, H (n + d) x ∈ H n '' D n := by
      intro d
      induction d with
      | zero => exact Set.mem_image_of_mem (H n) hx
      | succ d ih =>
        rw [Nat.add_succ]
        by_cases hxd : x ∈ D (n + d)
        · exact hImg_antitone (Nat.le_add_right n d) (hH_in (n + d) x hxd)
        · rw [hH_out (n + d) x ⟨hD_sub_cube1 n hx, hxd⟩]
          exact ih
    have hClosedImg : IsClosed (H n '' D n) :=
      ((hD_compact n).image_of_continuousOn ((hH_valid n).1.mono (hD_sub_cube1 n))).isClosed
    refine hClosedImg.mem_of_tendsto (hTendsto x (hD_sub_cube1 n hx)) ?_
    refine Filter.eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
    have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hm
    rw [← hm_eq]
    exact hStepMem (m - n)

  have hFib_hinf : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      h_inf x₁ = h_inf x₂ ↔ (x₁ = x₂ ∨ (x₁ ∈ M₀ ∧ x₂ ∈ M₀)) := by
    intro x₁ hx₁ x₂ hx₂
    constructor
    · intro hEq
      by_cases hm₁ : x₁ ∈ M₀ <;> by_cases hm₂ : x₂ ∈ M₀
      · exact Or.inr ⟨hm₁, hm₂⟩
      · exfalso
        obtain ⟨n, hx₂_not⟩ := not_forall.mp (mt (hD_inter x₂).mp hm₂)
        have hx₁_D : x₁ ∈ D n := (hD_inter x₁).mpr hm₁ n
        have hy₁ : h_inf x₁ ∈ H n '' D n := hTrapIn n x₁ hx₁_D
        have hy₂ : h_inf x₂ = H n x₂ := hConstOut n x₂ ⟨hx₂, hx₂_not⟩
        rw [hEq, hy₂] at hy₁
        rcases hy₁ with ⟨z, hzD, hzEq⟩
        have hz_eq_x₂ : z = x₂ := by
          calc z = H_inv n (H n z) := ((hH_valid n).2.2.2.1 z (hD_sub_cube1 n hzD)).symm
            _ = H_inv n (H n x₂) := by rw [hzEq]
            _ = x₂ := (hH_valid n).2.2.2.1 x₂ hx₂
        exact hx₂_not (hz_eq_x₂ ▸ hzD)
      · exfalso
        obtain ⟨n, hx₁_not⟩ := not_forall.mp (mt (hD_inter x₁).mp hm₁)
        have hx₂_D : x₂ ∈ D n := (hD_inter x₂).mpr hm₂ n
        have hy₂ : h_inf x₂ ∈ H n '' D n := hTrapIn n x₂ hx₂_D
        have hy₁ : h_inf x₁ = H n x₁ := hConstOut n x₁ ⟨hx₁, hx₁_not⟩
        rw [← hEq, hy₁] at hy₂
        rcases hy₂ with ⟨z, hzD, hzEq⟩
        have hz_eq_x₁ : z = x₁ := by
          calc z = H_inv n (H n z) := ((hH_valid n).2.2.2.1 z (hD_sub_cube1 n hzD)).symm
            _ = H_inv n (H n x₁) := by rw [hzEq]
            _ = x₁ := (hH_valid n).2.2.2.1 x₁ hx₁
        exact hx₁_not (hz_eq_x₁ ▸ hzD)
      · obtain ⟨n₁, hx₁_not⟩ := not_forall.mp (mt (hD_inter x₁).mp hm₁)
        obtain ⟨n₂, hx₂_not⟩ := not_forall.mp (mt (hD_inter x₂).mp hm₂)
        let N : ℕ := max n₁ n₂
        have hx₁_notN : x₁ ∉ D N := fun hN => hx₁_not (hD_antitone (le_max_left n₁ n₂) hN)
        have hx₂_notN : x₂ ∉ D N := fun hN => hx₂_not (hD_antitone (le_max_right n₁ n₂) hN)
        have hHN_eq : H N x₁ = H N x₂ := by
          rw [← hConstOut N x₁ ⟨hx₁, hx₁_notN⟩, ← hConstOut N x₂ ⟨hx₂, hx₂_notN⟩, hEq]
        refine Or.inl ?_
        calc x₁ = H_inv N (H N x₁) := ((hH_valid N).2.2.2.1 x₁ hx₁).symm
          _ = H_inv N (H N x₂) := by rw [hHN_eq]
          _ = x₂ := (hH_valid N).2.2.2.1 x₂ hx₂
    · rintro (rfl | ⟨hm₁, hm₂⟩)
      · rfl
      · by_contra hne
        have hpos : 0 < ‖h_inf x₁ - h_inf x₂‖ := norm_sub_pos_iff.mpr hne
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
        have hy₁ : h_inf x₁ ∈ H n '' D n := hTrapIn n x₁ ((hD_inter x₁).mpr hm₁ n)
        have hy₂ : h_inf x₂ ∈ H n '' D n := hTrapIn n x₂ ((hD_inter x₂).mpr hm₂ n)
        have hle : ‖h_inf x₁ - h_inf x₂‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := hH_diam n _ hy₁ _ hy₂
        have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
        linarith

  exact ⟨h_inf, hCont_hinf, hImg_hinf, hFix_hinf, hFib_hinf⟩


theorem compact_single_fiber_quotient_homeo : ∀ (A Q₀ U₀ E_in : Set R3) (ψ₀ ψ₀_inv h_inf π_cube : R3 → R3),
      IsCompact Q₀ →
      IsCompact E_in →
      IsOpen U₀ →
      A ⊆ U₀ →
      U₀ ⊆ Q₀ →
      Q₀ ⊆ E_in →
      ContinuousOn ψ₀ (closedCube3 1) →
      ContinuousOn ψ₀_inv Q₀ →
      Set.MapsTo ψ₀ (closedCube3 1) Q₀ →
      Set.MapsTo ψ₀_inv Q₀ (closedCube3 1) →
      (∀ x ∈ closedCube3 1, ψ₀_inv (ψ₀ x) = x) →
      (∀ y ∈ Q₀, ψ₀ (ψ₀_inv y) = y) →
      ψ₀ '' openCube3 1 = U₀ →
      ContinuousOn h_inf (closedCube3 1) →
      h_inf '' closedCube3 1 = closedCube3 1 →
      (∀ x ∈ closedCube3 1 \ openCube3 1, h_inf x = x) →
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
        h_inf x₁ = h_inf x₂ ↔ (x₁ = x₂ ∨ (x₁ ∈ ψ₀_inv '' A ∧ x₂ ∈ ψ₀_inv '' A))) →
      ContinuousOn π_cube E_in →
      π_cube '' E_in = closedCube3 1 →
      (∀ y₁ ∈ E_in, ∀ y₂ ∈ E_in,
        π_cube y₁ = π_cube y₂ ↔ (y₁ = y₂ ∨ (y₁ ∈ A ∧ y₂ ∈ A))) →
      ∃ (B_homeo B_homeo_inv : R3 → R3),
        ContinuousOn B_homeo (closedCube3 1) ∧
        ContinuousOn B_homeo_inv E_in ∧
        Set.MapsTo B_homeo (closedCube3 1) E_in ∧
        Set.MapsTo B_homeo_inv E_in (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, B_homeo_inv (B_homeo x) = x) ∧
        (∀ y ∈ E_in, B_homeo (B_homeo_inv y) = y) ∧
        (∀ y ∈ E_in \ Q₀, B_homeo (π_cube y) = y) :=
by
  classical
  intro A Q₀ U₀ E_in ψ₀ ψ₀_inv h_inf π_cube
    hComp_Q₀ hComp_Ein hOpen_U₀ hA_sub_U₀ hU₀_sub_Q₀ hQ₀_sub_Ein
    hCont_ψ₀ hCont_ψ₀inv hMaps_ψ₀ hMaps_ψ₀inv hLeft_ψ₀ hRight_ψ₀ hImg_open
    hCont_hinf hImg_hinf hFix_hinf hFib_hinf
    hCont_π hImg_π hFib_π
  have hA_sub_Q₀ : A ⊆ Q₀ := Set.Subset.trans hA_sub_U₀ hU₀_sub_Q₀
  have hMaps_hinf : Set.MapsTo h_inf (closedCube3 1) (closedCube3 1) := by
    intro x hx
    rw [← hImg_hinf]
    exact Set.mem_image_of_mem h_inf hx
  let α' : R3 → R3 := fun y => if y ∈ Q₀ then ψ₀ (h_inf (ψ₀_inv y)) else y
  have hCover_univ : Q₀ ∪ U₀ᶜ = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hy : y ∈ U₀
    · exact Or.inl (hU₀_sub_Q₀ hy)
    · exact Or.inr hy
  have hEqOn_Q₀ : Set.EqOn α' (fun y => ψ₀ (h_inf (ψ₀_inv y))) Q₀ := by
    intro y hy
    dsimp only [α']
    simp only [hy, ↓reduceIte]
  have hEqOn_U₀c : Set.EqOn α' (fun y => y) U₀ᶜ := by
    intro y hyU
    dsimp only [α']
    by_cases hyQ : y ∈ Q₀
    · simp only [hyQ, ↓reduceIte]
      have hx_in : ψ₀_inv y ∈ closedCube3 1 := hMaps_ψ₀inv hyQ
      have hx_not_open : ψ₀_inv y ∉ openCube3 1 := by
        intro hx_open
        have hy_in_U₀ : y ∈ U₀ := by
          rw [← hImg_open, ← hRight_ψ₀ y hyQ]
          exact Set.mem_image_of_mem ψ₀ hx_open
        exact hyU hy_in_U₀
      rw [hFix_hinf (ψ₀_inv y) ⟨hx_in, hx_not_open⟩, hRight_ψ₀ y hyQ]
    · simp only [hyQ, ↓reduceIte]
  have hCont_α'_Q₀ : ContinuousOn α' Q₀ := by
    have h1 : ContinuousOn (h_inf ∘ ψ₀_inv) Q₀ :=
      hCont_hinf.comp hCont_ψ₀inv hMaps_ψ₀inv
    have h2 : Set.MapsTo (h_inf ∘ ψ₀_inv) Q₀ (closedCube3 1) :=
      hMaps_hinf.comp hMaps_ψ₀inv
    exact (hCont_ψ₀.comp h1 h2).congr hEqOn_Q₀
  have hCont_α'_U₀c : ContinuousOn α' U₀ᶜ :=
    (continuousOn_id' U₀ᶜ).congr hEqOn_U₀c
  have hCont_α' : Continuous α' := by
    have hUnion : ContinuousOn α' (Q₀ ∪ U₀ᶜ) :=
      hCont_α'_Q₀.union_of_isClosed hCont_α'_U₀c hComp_Q₀.isClosed hOpen_U₀.isClosed_compl
    rw [hCover_univ] at hUnion
    exact continuousOn_univ.mp hUnion
  have hMem_Q₀_iff : ∀ y : R3, α' y ∈ Q₀ ↔ y ∈ Q₀ := by
    intro y
    by_cases hy : y ∈ Q₀
    · dsimp only [α']
      simp only [hy, ↓reduceIte, iff_true]
      exact hMaps_ψ₀ (hMaps_hinf (hMaps_ψ₀inv hy))
    · dsimp only [α']
      simp only [hy, ↓reduceIte]
  have hMaps_α' : Set.MapsTo α' E_in E_in := by
    intro y hy
    by_cases hyQ : y ∈ Q₀
    · exact hQ₀_sub_Ein ((hMem_Q₀_iff y).mpr hyQ)
    · dsimp only [α']
      simp only [hyQ, ↓reduceIte]
      exact hy
  have hSurj_α' : ∀ z ∈ E_in, ∃ y ∈ E_in, α' y = z := by
    intro z hz
    by_cases hzQ : z ∈ Q₀
    · have h_mem : ψ₀_inv z ∈ h_inf '' closedCube3 1 := by
        rw [hImg_hinf]
        exact hMaps_ψ₀inv hzQ
      rcases h_mem with ⟨x, hx, hx_eq⟩
      have hyQ : ψ₀ x ∈ Q₀ := hMaps_ψ₀ hx
      refine ⟨ψ₀ x, hQ₀_sub_Ein hyQ, ?_⟩
      dsimp only [α']
      simp only [hyQ, ↓reduceIte]
      rw [hLeft_ψ₀ x hx, hx_eq, hRight_ψ₀ z hzQ]
    · refine ⟨z, hz, ?_⟩
      dsimp only [α']
      simp only [hzQ, ↓reduceIte]
  have hFib_α' : ∀ y₁ ∈ E_in, ∀ y₂ ∈ E_in, α' y₁ = α' y₂ ↔ π_cube y₁ = π_cube y₂ := by
    intro y₁ hy₁ y₂ hy₂
    rw [hFib_π y₁ hy₁ y₂ hy₂]
    constructor
    · intro hEq
      by_cases h1 : y₁ ∈ Q₀
      · have hα1 : α' y₁ ∈ Q₀ := (hMem_Q₀_iff y₁).mpr h1
        have h2 : y₂ ∈ Q₀ := (hMem_Q₀_iff y₂).mp (hEq ▸ hα1)
        have hx₁ : ψ₀_inv y₁ ∈ closedCube3 1 := hMaps_ψ₀inv h1
        have hx₂ : ψ₀_inv y₂ ∈ closedCube3 1 := hMaps_ψ₀inv h2
        have hψ_eq : ψ₀ (h_inf (ψ₀_inv y₁)) = ψ₀ (h_inf (ψ₀_inv y₂)) := by
          have e1 : α' y₁ = ψ₀ (h_inf (ψ₀_inv y₁)) := hEqOn_Q₀ h1
          have e2 : α' y₂ = ψ₀ (h_inf (ψ₀_inv y₂)) := hEqOn_Q₀ h2
          rw [← e1, ← e2, hEq]
        have hh_eq : h_inf (ψ₀_inv y₁) = h_inf (ψ₀_inv y₂) := by
          calc h_inf (ψ₀_inv y₁)
              = ψ₀_inv (ψ₀ (h_inf (ψ₀_inv y₁))) := (hLeft_ψ₀ _ (hMaps_hinf hx₁)).symm
            _ = ψ₀_inv (ψ₀ (h_inf (ψ₀_inv y₂))) := by rw [hψ_eq]
            _ = h_inf (ψ₀_inv y₂) := hLeft_ψ₀ _ (hMaps_hinf hx₂)
        rcases (hFib_hinf _ hx₁ _ hx₂).mp hh_eq with hx_eq | ⟨⟨a₁, ha₁, ha₁_eq⟩, ⟨a₂, ha₂, ha₂_eq⟩⟩
        · left
          calc y₁ = ψ₀ (ψ₀_inv y₁) := (hRight_ψ₀ y₁ h1).symm
            _ = ψ₀ (ψ₀_inv y₂) := by rw [hx_eq]
            _ = y₂ := hRight_ψ₀ y₂ h2
        · right
          have hy₁_eq : a₁ = y₁ := by
            calc a₁ = ψ₀ (ψ₀_inv a₁) := (hRight_ψ₀ a₁ (hA_sub_Q₀ ha₁)).symm
              _ = ψ₀ (ψ₀_inv y₁) := by rw [ha₁_eq]
              _ = y₁ := hRight_ψ₀ y₁ h1
          have hy₂_eq : a₂ = y₂ := by
            calc a₂ = ψ₀ (ψ₀_inv a₂) := (hRight_ψ₀ a₂ (hA_sub_Q₀ ha₂)).symm
              _ = ψ₀ (ψ₀_inv y₂) := by rw [ha₂_eq]
              _ = y₂ := hRight_ψ₀ y₂ h2
          exact ⟨hy₁_eq ▸ ha₁, hy₂_eq ▸ ha₂⟩
      · have hα1 : α' y₁ ∉ Q₀ := fun h => h1 ((hMem_Q₀_iff y₁).mp h)
        have h2 : y₂ ∉ Q₀ := fun h => hα1 (hEq.symm ▸ (hMem_Q₀_iff y₂).mpr h)
        left
        dsimp only [α'] at hEq
        simpa only [h1, h2, ↓reduceIte] using hEq
    · rintro (rfl | ⟨hy₁A, hy₂A⟩)
      · rfl
      · have h1 : y₁ ∈ Q₀ := hA_sub_Q₀ hy₁A
        have h2 : y₂ ∈ Q₀ := hA_sub_Q₀ hy₂A
        have hh_eq : h_inf (ψ₀_inv y₁) = h_inf (ψ₀_inv y₂) :=
          (hFib_hinf _ (hMaps_ψ₀inv h1) _ (hMaps_ψ₀inv h2)).mpr
            (Or.inr ⟨Set.mem_image_of_mem ψ₀_inv hy₁A, Set.mem_image_of_mem ψ₀_inv hy₂A⟩)
        rw [hEqOn_Q₀ h1, hEqOn_Q₀ h2]
        dsimp only
        rw [hh_eq]
  let B_homeo_inv : R3 → R3 := fun z =>
    if hz : z ∈ E_in then π_cube (Classical.choose (hSurj_α' z hz)) else 0
  have hBinv_spec : ∀ z ∈ E_in, ∃ w ∈ E_in, α' w = z ∧ B_homeo_inv z = π_cube w := by
    intro z hz
    obtain ⟨hw_mem, hw_eq⟩ := Classical.choose_spec (hSurj_α' z hz)
    refine ⟨Classical.choose (hSurj_α' z hz), hw_mem, hw_eq, ?_⟩
    dsimp only [B_homeo_inv]
    simp only [hz, ↓reduceDIte]
  have hFactor : ∀ y ∈ E_in, B_homeo_inv (α' y) = π_cube y := by
    intro y hy
    obtain ⟨w, hw_mem, hw_eq, hB_eq⟩ := hBinv_spec (α' y) (hMaps_α' hy)
    rw [hB_eq, (hFib_α' w hw_mem y hy).mp hw_eq]
  have hMaps_Binv : Set.MapsTo B_homeo_inv E_in (closedCube3 1) := by
    intro z hz
    obtain ⟨w, hw_mem, _, hB_eq⟩ := hBinv_spec z hz
    rw [hB_eq, ← hImg_π]
    exact Set.mem_image_of_mem π_cube hw_mem
  have hSurj_Binv : ∀ x ∈ closedCube3 1, ∃ z ∈ E_in, B_homeo_inv z = x := by
    intro x hx
    have hx_img : x ∈ π_cube '' E_in := by rwa [hImg_π]
    rcases hx_img with ⟨y, hy, rfl⟩
    exact ⟨α' y, hMaps_α' hy, hFactor y hy⟩
  have hInj_Binv : Set.InjOn B_homeo_inv E_in := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨w₁, hw₁, rfl, hB₁⟩ := hBinv_spec z₁ hz₁
    obtain ⟨w₂, hw₂, rfl, hB₂⟩ := hBinv_spec z₂ hz₂
    have hπ_eq : π_cube w₁ = π_cube w₂ := by rw [← hB₁, hEq, hB₂]
    exact (hFib_α' w₁ hw₁ w₂ hw₂).mpr hπ_eq
  have hCont_Binv : ContinuousOn B_homeo_inv E_in := by
    rw [continuousOn_iff_isClosed]
    intro F hClosedF
    obtain ⟨C_π, hClosed_Cπ, hPre_π⟩ := continuousOn_iff_isClosed.mp hCont_π F hClosedF
    have hComp_KF : IsCompact (π_cube ⁻¹' F ∩ E_in) := by
      rw [hPre_π]
      exact hComp_Ein.inter_left hClosed_Cπ
    refine ⟨α' '' (π_cube ⁻¹' F ∩ E_in), (hComp_KF.image hCont_α').isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hzF, hzE⟩
      obtain ⟨w, hw_mem, rfl, hB_eq⟩ := hBinv_spec z hzE
      have hwF : w ∈ π_cube ⁻¹' F := by
        change π_cube w ∈ F
        rw [← hB_eq]
        exact hzF
      exact ⟨Set.mem_image_of_mem α' ⟨hwF, hw_mem⟩, hzE⟩
    · rintro ⟨⟨y, ⟨hyF, hyE⟩, rfl⟩, hzE⟩
      refine ⟨?_, hzE⟩
      change B_homeo_inv (α' y) ∈ F
      rw [hFactor y hyE]
      exact hyF
  let B_homeo : R3 → R3 := fun x =>
    if hx : x ∈ closedCube3 1 then Classical.choose (hSurj_Binv x hx) else 0
  have hB_spec : ∀ x ∈ closedCube3 1, B_homeo x ∈ E_in ∧ B_homeo_inv (B_homeo x) = x := by
    intro x hx
    obtain ⟨hz_mem, hz_eq⟩ := Classical.choose_spec (hSurj_Binv x hx)
    have h_def : B_homeo x = Classical.choose (hSurj_Binv x hx) := by
      dsimp only [B_homeo]
      simp only [hx, ↓reduceDIte]
    exact ⟨h_def ▸ hz_mem, h_def ▸ hz_eq⟩
  have hMaps_B : Set.MapsTo B_homeo (closedCube3 1) E_in :=
    fun x hx => (hB_spec x hx).1
  have hLeft_B : ∀ x ∈ closedCube3 1, B_homeo_inv (B_homeo x) = x :=
    fun x hx => (hB_spec x hx).2
  have hRight_B : ∀ y ∈ E_in, B_homeo (B_homeo_inv y) = y := by
    intro y hy
    have hx : B_homeo_inv y ∈ closedCube3 1 := hMaps_Binv hy
    exact hInj_Binv (hMaps_B hx) hy (hLeft_B (B_homeo_inv y) hx)
  have hCont_B : ContinuousOn B_homeo (closedCube3 1) := by
    rw [continuousOn_iff_isClosed]
    intro F hClosedF
    have hComp_FE : IsCompact (F ∩ E_in) := hComp_Ein.inter_left hClosedF
    have hComp_img : IsCompact (B_homeo_inv '' (F ∩ E_in)) :=
      hComp_FE.image_of_continuousOn (hCont_Binv.mono Set.inter_subset_right)
    refine ⟨B_homeo_inv '' (F ∩ E_in), hComp_img.isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hxF, hxC⟩
      refine ⟨⟨B_homeo x, ⟨hxF, hMaps_B hxC⟩, hLeft_B x hxC⟩, hxC⟩
    · rintro ⟨⟨y, ⟨hyF, hyE⟩, rfl⟩, hxC⟩
      refine ⟨?_, hxC⟩
      change B_homeo (B_homeo_inv y) ∈ F
      rw [hRight_B y hyE]
      exact hyF
  refine ⟨B_homeo, B_homeo_inv, hCont_B, hCont_Binv, hMaps_B, hMaps_Binv, hLeft_B, hRight_B, ?_⟩
  rintro y ⟨hyE, hyQ⟩
  have hα_id : α' y = y := by
    dsimp only [α']
    simp only [hyQ, ↓reduceIte]
  have hπ_eq : π_cube y = B_homeo_inv y := by
    rw [← hFactor y hyE, hα_id]
  rw [hπ_eq, hRight_B y hyE]

