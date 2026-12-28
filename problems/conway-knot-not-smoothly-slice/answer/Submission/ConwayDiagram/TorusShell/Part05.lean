import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part91
import Submission.ConwayDiagram.TorusShell.Part03
import Submission.ConwayDiagram.TorusShell.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem oriented_pa_and_model_shell_toolkit : OrientedPAShellToolkitProp :=
by
  classical
  
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hConvexCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hy' : inner ℝ p.1 y ≤ p.2 := hy p hp
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h₁, h₂⟩ p hp => hp.elim (h₁ p) (h₂ p)⟩
  let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 :=
    fun C K => K.map (fun p => (LinearMap.adjoint C.linear p.1, p.2 - inner ℝ p.1 (C 0)))
  have hPullbackSet : ∀ (C : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
      polyCellSet (pullbackCell C K) = C ⁻¹' polyCellSet K := by
    intro C K
    ext x
    simp only [pullbackCell, polyCellSet, List.mem_map, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h p hp
      have h' := h (LinearMap.adjoint C.linear p.1, p.2 - inner ℝ p.1 (C 0)) ⟨p, hp, rfl⟩
      dsimp only at h'
      rw [LinearMap.adjoint_inner_left] at h'
      have hCx : C x = C.linear x + C 0 := congr_fun (AffineMap.decomp C) x
      rw [hCx, inner_add_right]
      linarith
    · rintro h q ⟨p, hp, rfl⟩
      dsimp only
      rw [LinearMap.adjoint_inner_left]
      have hp' : inner ℝ p.1 (C x) ≤ p.2 := h p hp
      have hCx : C x = C.linear x + C 0 := congr_fun (AffineMap.decomp C) x
      rw [hCx, inner_add_right] at hp'
      linarith
  
  have hAffineInvData : ∀ (A : R3 →ᵃ[ℝ] R3), LinearMap.det A.linear ≠ 0 →
      ∃ (B : R3 →ᵃ[ℝ] R3) (hA : R3 ≃ₜ R3),
        (∀ x : R3, hA x = A x) ∧
        (∀ y : R3, hA.symm y = B y) ∧
        LinearMap.det B.linear * LinearMap.det A.linear = 1 := by
    intro A hdet
    have hUnitDet : IsUnit (LinearMap.det A.linear) := isUnit_iff_ne_zero.mpr hdet
    have hUnitL : IsUnit A.linear := (LinearMap.isUnit_iff_isUnit_det A.linear).mpr hUnitDet
    have hKer : LinearMap.ker A.linear = ⊥ := (LinearMap.isUnit_iff_ker_eq_bot A.linear).mp hUnitL
    have hInjL : Function.Injective A.linear := LinearMap.ker_eq_bot.mp hKer
    let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInjL
    let B : R3 →ᵃ[ℝ] R3 :=
      eL.symm.toLinearMap.toAffineMap + AffineMap.const ℝ R3 (- eL.symm (A 0))
    have hB_apply : ∀ y : R3, B y = eL.symm (y - A 0) := by
      intro y
      change eL.symm y + (- eL.symm (A 0)) = eL.symm (y - A 0)
      rw [map_sub, sub_eq_add_neg]
    have hLeft : Function.LeftInverse B A := by
      intro x
      rw [hB_apply]
      have hAx : A x - A 0 = eL x := by
        have hdecomp : A x = A.linear x + A 0 := congr_fun (AffineMap.decomp A) x
        change A x - A 0 = A.linear x
        rw [hdecomp, add_sub_cancel_right]
      rw [hAx, eL.symm_apply_apply]
    have hRight : Function.RightInverse B A := by
      intro y
      have hdecomp : A (B y) = A.linear (B y) + A 0 := congr_fun (AffineMap.decomp A) (B y)
      rw [hdecomp, hB_apply]
      have heL : A.linear (eL.symm (y - A 0)) = y - A 0 := eL.apply_symm_apply (y - A 0)
      rw [heL, sub_add_cancel]
    let hA : R3 ≃ₜ R3 := {
      toFun := A
      invFun := B
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := A.continuous_of_finiteDimensional
      continuous_invFun := B.continuous_of_finiteDimensional
    }
    have hB_lin : B.linear = eL.symm.toLinearMap := by
      dsimp only [B]
      rw [AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear, add_zero]
    have hCompId : B.linear.comp A.linear = LinearMap.id := by
      rw [hB_lin]
      exact LinearMap.ext fun x => eL.symm_apply_apply x
    have hDetMul : LinearMap.det B.linear * LinearMap.det A.linear = 1 := by
      rw [← LinearMap.det_comp, hCompId, LinearMap.det_id]
    exact ⟨B, hA, fun _ => rfl, fun _ => rfl, hDetMul⟩
  
  have hAvoidEmptyInt : ∀ (Fs : List (Set R3)),
      (∀ S ∈ Fs, IsClosed S ∧ interior S = ∅) →
      ∀ {U : Set R3}, IsOpen U → U.Nonempty →
      ∃ y ∈ U, ∀ S ∈ Fs, y ∉ S := by
    intro Fs
    induction Fs with
    | nil =>
      intro _ U _ ⟨y, hy⟩
      exact ⟨y, hy, fun _ h => absurd h List.not_mem_nil⟩
    | cons S₀ rest ih =>
      intro hFs U hOpenU hNeU
      have hS₀ := hFs S₀ List.mem_cons_self
      have hOpenDiff : IsOpen (U \ S₀) := hOpenU.sdiff hS₀.1
      have hNeDiff : (U \ S₀).Nonempty := by
        by_contra hEmpty
        have hSub : U ⊆ S₀ := fun y hyU => by_contra fun hyS => hEmpty ⟨y, hyU, hyS⟩
        have hSubInt : U ⊆ interior S₀ := interior_maximal hSub hOpenU
        rw [hS₀.2, Set.subset_empty_iff] at hSubInt
        exact hNeU.ne_empty hSubInt
      obtain ⟨y, ⟨hyU, hyNotS₀⟩, hyRest⟩ :=
        ih (fun S hS => hFs S (List.mem_cons_of_mem _ hS)) hOpenDiff hNeDiff
      refine ⟨y, hyU, fun S hS => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hMem
      · exact hyNotS₀
      · exact hyRest S hMem
  
  have hOriComp : ∀ {σ₁ σ₂ : ℝ} {X Y : Set R3} {F G : R3 → R3},
      HasOrientedPAOn σ₁ X F →
      HasOrientedPAOn σ₂ Y G →
      Set.MapsTo F X Y →
      HasOrientedPAOn (σ₁ * σ₂) X (fun x => G (F x)) := by
    intro σ₁ σ₂ X Y F G ⟨hContF, cellsX, hPartX, hAffX⟩ ⟨hContG, cellsY, hPartY, hAffY⟩ hMaps
    have hContGF : ContinuousOn (fun x => G (F x)) X := hContG.comp hContF hMaps
    let A : Fin cellsX.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hAffX cellsX[i.val] (List.getElem_mem _))
    have hA_spec : ∀ i : Fin cellsX.length,
        0 < σ₁ * LinearMap.det (A i).linear ∧ Set.EqOn F (A i) (polyCellSet cellsX[i.val]) :=
      fun i => Classical.choose_spec (hAffX cellsX[i.val] (List.getElem_mem _))
    have hA_det_ne : ∀ i : Fin cellsX.length, LinearMap.det (A i).linear ≠ 0 := by
      intro i hzero
      have hpos := (hA_spec i).1
      rw [hzero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    let hA_homeo : Fin cellsX.length → (R3 ≃ₜ R3) :=
      fun i => Classical.choose (Classical.choose_spec (hAffineInvData (A i) (hA_det_ne i)))
    have hhA_apply : ∀ (i : Fin cellsX.length) (x : R3), hA_homeo i x = A i x :=
      fun i => (Classical.choose_spec (Classical.choose_spec
        (hAffineInvData (A i) (hA_det_ne i)))).1
    let B : Fin cellsY.length → (R3 →ᵃ[ℝ] R3) :=
      fun j => Classical.choose (hAffY cellsY[j.val] (List.getElem_mem _))
    have hB_spec : ∀ j : Fin cellsY.length,
        0 < σ₂ * LinearMap.det (B j).linear ∧ Set.EqOn G (B j) (polyCellSet cellsY[j.val]) :=
      fun j => Classical.choose_spec (hAffY cellsY[j.val] (List.getElem_mem _))
    let candCell : Fin cellsX.length × Fin cellsY.length → PolyCell3 :=
      fun p => cellsX[p.1.val] ++ pullbackCell (A p.1) cellsY[p.2.val]
    have hCandSet : ∀ p : Fin cellsX.length × Fin cellsY.length,
        polyCellSet (candCell p) =
          polyCellSet cellsX[p.1.val] ∩ (hA_homeo p.1) ⁻¹' polyCellSet cellsY[p.2.val] := by
      intro p
      rw [hCellAppend, hPullbackSet]
      ext x
      simp [hhA_apply]
    have hCandInt : ∀ p : Fin cellsX.length × Fin cellsY.length,
        interior (polyCellSet (candCell p)) =
          interior (polyCellSet cellsX[p.1.val]) ∩
            (hA_homeo p.1) ⁻¹' interior (polyCellSet cellsY[p.2.val]) := by
      intro p
      rw [hCandSet, interior_inter, (hA_homeo p.1).preimage_interior]
    let allPairs : List (Fin cellsX.length × Fin cellsY.length) :=
      (List.finRange cellsX.length).flatMap (fun i =>
        (List.finRange cellsY.length).map (fun j => (i, j)))
    have hMemAllPairs : ∀ p : Fin cellsX.length × Fin cellsY.length, p ∈ allPairs := by
      intro ⟨i, j⟩
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have hNodupFlat : ∀ (L : List (Fin cellsX.length)), L.Nodup →
        (L.flatMap (fun i => (List.finRange cellsY.length).map (fun j => (i, j)))).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons i₀ rest ih =>
        rw [List.nodup_cons] at hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨(List.nodup_finRange cellsY.length).map (fun j₁ j₂ h => (Prod.mk.inj h).2),
          ih hL.2, ?_⟩
        rintro p hp₁ _ hp₂ rfl
        rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hp₂ with ⟨i₁, hi₁, hp₂'⟩
        rcases List.mem_map.mp hp₂' with ⟨_, _, hEq⟩
        exact hL.1 ((Prod.mk.inj hEq).1 ▸ hi₁)
    have hNodupAll : allPairs.Nodup := hNodupFlat _ (List.nodup_finRange cellsX.length)
    let validPairs : List (Fin cellsX.length × Fin cellsY.length) :=
      allPairs.filter (fun p =>
        @decide (interior (polyCellSet (candCell p))).Nonempty (Classical.propDecidable _))
    have hNodupValid : validPairs.Nodup := hNodupAll.filter _
    let cellsXY : List PolyCell3 := validPairs.map candCell
    have hSubX : ∀ i : Fin cellsX.length, polyCellSet cellsX[i.val] ⊆ X := by
      intro i x hx
      rw [hPartX.2.2]
      exact ⟨cellsX[i.val], List.getElem_mem _, hx⟩
    refine ⟨hContGF, cellsXY, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
      have hDec := (List.mem_filter.mp hp).2
      exact of_decide_eq_true hDec
    · intro u v huv
      have hu_lt : u.val < validPairs.length := by simpa [cellsXY] using u.isLt
      have hv_lt : v.val < validPairs.length := by simpa [cellsXY] using v.isLt
      change Disjoint (interior (polyCellSet ((validPairs.map candCell)[u.val]'u.isLt)))
        (interior (polyCellSet ((validPairs.map candCell)[v.val]'v.isLt)))
      rw [List.getElem_map, List.getElem_map]
      let pu := validPairs[u.val]'hu_lt
      let pv := validPairs[v.val]'hv_lt
      have hp_ne : pu ≠ pv := by
        intro hEq
        have hIdxEq : u.val = v.val :=
          (List.Nodup.getElem_inj_iff hNodupValid).mp hEq
        exact huv (Fin.ext hIdxEq)
      rw [hCandInt pu, hCandInt pv]
      by_cases hi : pu.1 = pv.1
      · have hj : pu.2 ≠ pv.2 := fun hj_eq => hp_ne (Prod.ext hi hj_eq)
        rw [Set.disjoint_left]
        rintro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
        rw [hi] at hx₁
        exact Set.disjoint_left.mp (hPartY.2.1 pu.2 pv.2 hj) hx₁ hx₂
      · exact (hPartX.2.1 pu.1 pv.1 hi).mono Set.inter_subset_left Set.inter_subset_left
    · ext x
      simp only [cellsXY, List.mem_map, Set.mem_ofPred_eq]
      constructor
      · intro hx
        rw [hPartX.2.2] at hx
        rcases hx with ⟨Hx, hHx_mem, hx_Hx⟩
        obtain ⟨idx_i, hidx_lt, rfl⟩ := List.getElem_of_mem hHx_mem
        let i : Fin cellsX.length := ⟨idx_i, hidx_lt⟩
        let K_kept : Set R3 := {w : R3 | ∃ p ∈ validPairs, w ∈ polyCellSet (candCell p)}
        have hClosedUnion : ∀ L : List (Fin cellsX.length × Fin cellsY.length),
            IsClosed {w : R3 | ∃ p ∈ L, w ∈ polyCellSet (candCell p)} := by
          intro L
          induction L with
          | nil =>
            have hEqEmpty : {w : R3 | ∃ p ∈ ([] : List _), w ∈ polyCellSet (candCell p)} = ∅ := by
              ext w; simp
            rw [hEqEmpty]
            exact isClosed_empty
          | cons p₀ rest ih =>
            have hEqCons : {w : R3 | ∃ p ∈ p₀ :: rest, w ∈ polyCellSet (candCell p)} =
                polyCellSet (candCell p₀) ∪ {w : R3 | ∃ p ∈ rest, w ∈ polyCellSet (candCell p)} := by
              ext w; simp [List.mem_cons, or_and_right, exists_or]
            rw [hEqCons]
            exact (hClosedCell (candCell p₀)).union ih
        have hClosed_K : IsClosed K_kept := hClosedUnion validPairs
        have hIntSubK : interior (polyCellSet cellsX[i.val]) ⊆ K_kept := by
          intro z hz
          rw [← hClosed_K.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          let U_z : Set R3 := Metric.ball z ε ∩ interior (polyCellSet cellsX[i.val])
          have hOpen_Uz : IsOpen U_z := Metric.isOpen_ball.inter isOpen_interior
          have hz_Uz : z ∈ U_z := ⟨Metric.mem_ball_self hε, hz⟩
          let V_y : Set R3 := (hA_homeo i) '' U_z
          have hOpen_Vy : IsOpen V_y := (hA_homeo i).isOpenMap _ hOpen_Uz
          have hNe_Vy : V_y.Nonempty := ⟨hA_homeo i z, Set.mem_image_of_mem _ hz_Uz⟩
          let Fs : List (Set R3) := cellsY.map (fun K => frontier (polyCellSet K))
          have hFs_props : ∀ S ∈ Fs, IsClosed S ∧ interior S = ∅ := by
            intro S hS
            rcases List.mem_map.mp hS with ⟨K, _, rfl⟩
            exact ⟨isClosed_frontier, interior_frontier (hClosedCell K)⟩
          obtain ⟨y, hy_Vy, hy_avoid⟩ := hAvoidEmptyInt Fs hFs_props hOpen_Vy hNe_Vy
          rcases hy_Vy with ⟨z', ⟨hz'_ball, hz'_int⟩, rfl⟩
          have hz'_cell : z' ∈ polyCellSet cellsX[i.val] := interior_subset hz'_int
          have hy_Y : hA_homeo i z' ∈ Y := by
            rw [hhA_apply i z', ← (hA_spec i).2 hz'_cell]
            exact hMaps (hSubX i hz'_cell)
          rw [hPartY.2.2] at hy_Y
          rcases hy_Y with ⟨Ky, hKy_mem, hy_Ky⟩
          obtain ⟨idx_j, hj_lt, rfl⟩ := List.getElem_of_mem hKy_mem
          let j : Fin cellsY.length := ⟨idx_j, hj_lt⟩
          have hy_not_fr : hA_homeo i z' ∉ frontier (polyCellSet cellsY[j.val]) :=
            hy_avoid _ (List.mem_map.mpr ⟨cellsY[j.val], List.getElem_mem _, rfl⟩)
          have hy_intY : hA_homeo i z' ∈ interior (polyCellSet cellsY[j.val]) := by
            have hcl : hA_homeo i z' ∈ closure (polyCellSet cellsY[j.val]) := subset_closure hy_Ky
            rw [closure_eq_interior_union_frontier] at hcl
            exact hcl.resolve_right hy_not_fr
          have hz'_candInt : z' ∈ interior (polyCellSet (candCell (i, j))) := by
            rw [hCandInt]
            exact ⟨hz'_int, hy_intY⟩
          have hp_valid : (i, j) ∈ validPairs := by
            refine List.mem_filter.mpr ⟨hMemAllPairs (i, j), ?_⟩
            exact decide_eq_true ⟨z', hz'_candInt⟩
          refine ⟨z', ⟨(i, j), hp_valid, interior_subset hz'_candInt⟩, ?_⟩
          rwa [dist_comm]
        have hCellEqClos : polyCellSet cellsX[i.val] = closure (interior (polyCellSet cellsX[i.val])) := by
          rw [(hConvexCell _).closure_interior_eq_closure_of_nonempty_interior
                (hPartX.1 _ (List.getElem_mem _)),
              (hClosedCell _).closure_eq]
        have hx_K : x ∈ K_kept := by
          have hSubClos : polyCellSet cellsX[i.val] ⊆ K_kept := by
            rw [hCellEqClos]
            exact closure_minimal hIntSubK hClosed_K
          exact hSubClos hx_Hx
        rcases hx_K with ⟨p, hp, hx_p⟩
        exact ⟨candCell p, ⟨p, hp, rfl⟩, hx_p⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, hx_p⟩
        rw [hCandSet p] at hx_p
        exact hSubX p.1 hx_p.1
    · intro H hH
      rcases List.mem_map.mp hH with ⟨p, _, rfl⟩
      refine ⟨(B p.2).comp (A p.1), ?_, ?_⟩
      · rw [AffineMap.comp_linear, LinearMap.det_comp]
        have h1 := (hA_spec p.1).1
        have h2 := (hB_spec p.2).1
        have hmul : 0 < (σ₁ * LinearMap.det (A p.1).linear) * (σ₂ * LinearMap.det (B p.2).linear) :=
          mul_pos h1 h2
        linarith
      · intro x hx
        rw [hCandSet p] at hx
        rcases hx with ⟨hx₁, hx₂⟩
        change G (F x) = B p.2 (A p.1 x)
        have hFx : F x = A p.1 x := (hA_spec p.1).2 hx₁
        rw [hFx]
        have hAx_Y : A p.1 x ∈ polyCellSet cellsY[p.2.val] := by
          simpa [hhA_apply] using hx₂
        exact (hB_spec p.2).2 hAx_Y
  
  have hOriInv : ∀ {σ : ℝ} {X : Set R3} {F : R3 → R3},
      (σ = 1 ∨ σ = -1) →
      IsCompact X →
      HasOrientedPAOn σ X F →
      Set.InjOn F X →
      ∃ F_inv : R3 → R3,
        HasOrientedPAOn σ (F '' X) F_inv ∧
        Set.MapsTo F_inv (F '' X) X ∧
        (∀ x ∈ X, F_inv (F x) = x) ∧
        (∀ y ∈ F '' X, F (F_inv y) = y) := by
    intro σ X F hσ hCompX ⟨hContF, cellsX, hPartX, hAffX⟩ hInjF
    have hPA_F : IsPiecewiseAffineMapOn X F :=
      ⟨hContF, cellsX, hPartX, fun H hH => let ⟨A, _, hEq⟩ := hAffX H hH; ⟨A, hEq⟩⟩
    obtain ⟨F_inv, hPA_inv, hLeft, hRight⟩ :=
      farkas_pa_extension_and_collar_inverse.1 X F hCompX hPA_F hInjF
    have hMapsInv : Set.MapsTo F_inv (F '' X) X := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hLeft x hx]
      exact hx
    let A : Fin cellsX.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hAffX cellsX[i.val] (List.getElem_mem _))
    have hA_spec : ∀ i : Fin cellsX.length,
        0 < σ * LinearMap.det (A i).linear ∧ Set.EqOn F (A i) (polyCellSet cellsX[i.val]) :=
      fun i => Classical.choose_spec (hAffX cellsX[i.val] (List.getElem_mem _))
    have hA_det_ne : ∀ i : Fin cellsX.length, LinearMap.det (A i).linear ≠ 0 := by
      intro i hzero
      have hpos := (hA_spec i).1
      rw [hzero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    let B_inv : Fin cellsX.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hAffineInvData (A i) (hA_det_ne i))
    let hA_homeo : Fin cellsX.length → (R3 ≃ₜ R3) :=
      fun i => Classical.choose (Classical.choose_spec (hAffineInvData (A i) (hA_det_ne i)))
    have hhA_spec : ∀ i : Fin cellsX.length,
        (∀ x : R3, hA_homeo i x = A i x) ∧
        (∀ y : R3, (hA_homeo i).symm y = B_inv i y) ∧
        LinearMap.det (B_inv i).linear * LinearMap.det (A i).linear = 1 :=
      fun i => Classical.choose_spec (Classical.choose_spec (hAffineInvData (A i) (hA_det_ne i)))
    have hSubX : ∀ i : Fin cellsX.length, polyCellSet cellsX[i.val] ⊆ X := by
      intro i x hx
      rw [hPartX.2.2]
      exact ⟨cellsX[i.val], List.getElem_mem _, hx⟩
    let imgCell : Fin cellsX.length → PolyCell3 :=
      fun i => pullbackCell (B_inv i) cellsX[i.val]
    have hImgCellSet : ∀ i : Fin cellsX.length,
        polyCellSet (imgCell i) = (hA_homeo i) '' polyCellSet cellsX[i.val] := by
      intro i
      rw [hPullbackSet]
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      rw [← (hhA_spec i).2.1 y]
      constructor
      · intro hy
        exact ⟨(hA_homeo i).symm y, hy, (hA_homeo i).apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        rwa [(hA_homeo i).symm_apply_apply]
    have hImgCellInt : ∀ i : Fin cellsX.length,
        interior (polyCellSet (imgCell i)) = (hA_homeo i) '' interior (polyCellSet cellsX[i.val]) := by
      intro i
      rw [hImgCellSet i, ← (hA_homeo i).image_interior]
    let cellsImg : List PolyCell3 := (List.finRange cellsX.length).map imgCell
    refine ⟨F_inv, ⟨hPA_inv.1, cellsImg, ⟨?_, ?_, ?_⟩, ?_⟩, hMapsInv, hLeft, hRight⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨i, _, rfl⟩
      rw [hImgCellInt i]
      exact (hPartX.1 cellsX[i.val] (List.getElem_mem _)).image _
    · intro u v huv
      have hu_lt : u.val < cellsX.length := by simpa [cellsImg] using u.isLt
      have hv_lt : v.val < cellsX.length := by simpa [cellsImg] using v.isLt
      let iu : Fin cellsX.length := ⟨u.val, hu_lt⟩
      let iv : Fin cellsX.length := ⟨v.val, hv_lt⟩
      have hne_iv : iu ≠ iv := fun h => huv (Fin.ext (Fin.mk.inj h))
      change Disjoint (interior (polyCellSet (((List.finRange cellsX.length).map imgCell)[u.val]'u.isLt)))
        (interior (polyCellSet (((List.finRange cellsX.length).map imgCell)[v.val]'v.isLt)))
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      change Disjoint (interior (polyCellSet (imgCell iu))) (interior (polyCellSet (imgCell iv)))
      rw [hImgCellInt iu, hImgCellInt iv, Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hx₁_cell : x₁ ∈ polyCellSet cellsX[iu.val] := interior_subset hx₁
      have hx₂_cell : x₂ ∈ polyCellSet cellsX[iv.val] := interior_subset hx₂
      have hFeq : F x₂ = F x₁ := by
        rw [(hA_spec iu).2 hx₁_cell, (hA_spec iv).2 hx₂_cell,
            ← (hhA_spec iu).1 x₁, ← (hhA_spec iv).1 x₂]
        exact hEq
      have hx_eq : x₂ = x₁ := hInjF (hSubX iv hx₂_cell) (hSubX iu hx₁_cell) hFeq
      rw [hx_eq] at hx₂
      exact Set.disjoint_left.mp (hPartX.2.1 iu iv hne_iv) hx₁ hx₂
    · ext y
      simp only [cellsImg, List.mem_map, List.mem_finRange, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' := hx
        rw [hPartX.2.2] at hx'
        rcases hx' with ⟨Hx, hHx_mem, hx_Hx⟩
        obtain ⟨idx_i, hi_lt, rfl⟩ := List.getElem_of_mem hHx_mem
        let i : Fin cellsX.length := ⟨idx_i, hi_lt⟩
        refine ⟨imgCell i, ⟨i, rfl⟩, ?_⟩
        rw [hImgCellSet i]
        refine ⟨x, hx_Hx, ?_⟩
        rw [(hhA_spec i).1 x, ← (hA_spec i).2 hx_Hx]
      · rintro ⟨_, ⟨i, rfl⟩, hy⟩
        rw [hImgCellSet i] at hy
        rcases hy with ⟨x, hx, rfl⟩
        refine ⟨x, hSubX i hx, ?_⟩
        rw [(hhA_spec i).1 x, (hA_spec i).2 hx]
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨i, _, rfl⟩
      refine ⟨B_inv i, ?_, ?_⟩
      · have hσ2 : σ * σ = 1 := by
          rcases hσ with rfl | rfl <;> norm_num
        have hdet1 := (hhA_spec i).2.2
        have hposA := (hA_spec i).1
        have hprod : (σ * LinearMap.det (B_inv i).linear) * (σ * LinearMap.det (A i).linear) = 1 := by
          calc (σ * LinearMap.det (B_inv i).linear) * (σ * LinearMap.det (A i).linear)
              = (σ * σ) * (LinearMap.det (B_inv i).linear * LinearMap.det (A i).linear) := by ring
            _ = 1 * 1 := by rw [hσ2, hdet1]
            _ = 1 := one_mul 1
        nlinarith
      · intro y hy
        rw [hImgCellSet i] at hy
        rcases hy with ⟨x, hx, rfl⟩
        have hFy : hA_homeo i x = F x := by
          rw [(hhA_spec i).1 x, (hA_spec i).2 hx]
        calc F_inv (hA_homeo i x)
            = F_inv (F x) := by rw [hFy]
          _ = x := hLeft x (hSubX i hx)
          _ = (hA_homeo i).symm (hA_homeo i x) := ((hA_homeo i).symm_apply_apply x).symm
          _ = B_inv i (hA_homeo i x) := (hhA_spec i).2.1 _
  
  have hOriPaste : ∀ {σ : ℝ} {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      HasOrientedPAOn σ X₁ F₁ →
      HasOrientedPAOn σ X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      HasOrientedPAOn σ (X₁ ∪ X₂) F := by
    intro σ X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj ⟨hCont₁, L₁, hP₁, hA₁⟩ ⟨hCont₂, L₂, hP₂, hA₂⟩ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hCont₁.congr hEq₁).union_of_isClosed (hCont₂.congr hEq₂) hCl₁ hCl₂
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨hCont, L₁ ++ L₂, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisj.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisj.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by simpa [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by simpa [List.length_append] using j.isLt
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hP₂.2.1 ⟨i.val - L₁.length, by omega⟩ ⟨j.val - L₁.length, by omega⟩
          (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega)))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      exact ⟨fun h => h.elim (fun ⟨H, hH, hx⟩ => ⟨H, Or.inl hH, hx⟩)
                            (fun ⟨H, hH, hx⟩ => ⟨H, Or.inr hH, hx⟩),
             fun ⟨H, hH, hx⟩ => hH.elim (fun h1 => Or.inl ⟨H, h1, hx⟩)
                                        (fun h2 => Or.inr ⟨H, h2, hx⟩)⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · obtain ⟨A, hdet, hEq⟩ := hA₁ H h1
        exact ⟨A, hdet, (hEq₁.mono (hSub₁ H h1)).trans hEq⟩
      · obtain ⟨A, hdet, hEq⟩ := hA₂ H h2
        exact ⟨A, hdet, (hEq₂.mono (hSub₂ H h2)).trans hEq⟩
  
  obtain ⟨hConstShell, hConstTorus⟩ := wall_crossing_jacobian_sign_constancy
  obtain ⟨hρ_id, hρ_comp, hρ_maps, hPartShell, hΨ, hℱ, hπ,
      hPA_base, hMaps_base, hCollarFwd, hCollarBwd, hCollarEnds⟩ :=
    model_shell_96tet_bijections_and_retractions
  have hIdOriented : ∀ {X : Set R3} (cells : List PolyCell3),
      IsPolyCellPartition X cells → HasOrientedPAOn 1 X (fun x => x) := by
    intro X cells hPart
    refine ⟨continuousOn_id, cells, hPart, fun H _ => ⟨AffineMap.id ℝ R3, ?_, fun _ _ => rfl⟩⟩
    have hIdLin : (AffineMap.id ℝ R3).linear = LinearMap.id := rfl
    rw [hIdLin, LinearMap.det_id]
    norm_num
  have hOriRestShell : ∀ {σ r₁ r₂ r₁' r₂' : ℝ} {F : R3 → R3},
      0 < r₁ → r₁ ≤ r₁' → r₁' < r₂' → r₂' ≤ r₂ → r₂ < 1 →
      HasOrientedPAOn σ (plTorusShell r₁ r₂) F →
      HasOrientedPAOn σ (plTorusShell r₁' r₂') F := by
    intro σ r₁ r₂ r₁' r₂' F hr₁ hr₁' hr₁₂' hr₂' hr₂ hOriF
    have hIdSub : HasOrientedPAOn 1 (plTorusShell r₁' r₂') (fun x => x) :=
      hIdOriented _ (hPartShell r₁' r₂' (lt_of_lt_of_le hr₁ hr₁') hr₁₂' (lt_of_le_of_lt hr₂' hr₂))
    have hSub : Set.MapsTo (fun x => x) (plTorusShell r₁' r₂') (plTorusShell r₁ r₂) :=
      fun _ hu => ⟨le_trans hr₁' hu.1, le_trans hu.2 hr₂'⟩
    simpa only [one_mul] using hOriComp hIdSub hOriF hSub
  have hOriRestTorus : ∀ {σ : ℝ} {F : R3 → R3},
      HasOrientedPAOn σ (plSolidTorus (1 / 4)) F →
      HasOrientedPAOn σ (plTorusShell (1 / 8) (1 / 4)) F := by
    intro σ F hOriF
    have hIdSub : HasOrientedPAOn 1 (plTorusShell (1 / 8) (1 / 4)) (fun x => x) :=
      hIdOriented _ (hPartShell (1 / 8) (1 / 4) (by norm_num) (by norm_num) (by norm_num))
    have hSub : Set.MapsTo (fun x => x) (plTorusShell (1 / 8) (1 / 4)) (plSolidTorus (1 / 4)) :=
      fun _ hu => hu.2
    simpa only [one_mul] using hOriComp hIdSub hOriF hSub
  
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_lat, hGPA_mk, _⟩ := global_pa_lattice_and_mcshane_approx
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    simpa [inner_zero_left] using hGPA_aff 0 c
  let stdBasisR3 : Fin 3 → R3 := fun i =>
    if i.val = 0 then BraidClosure.mkR3 1 0 0
    else if i.val = 1 then BraidClosure.mkR3 0 1 0
    else BraidClosure.mkR3 0 0 1
  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x => x i) := by
    intro i
    have hEq : (fun x : R3 => inner ℝ (stdBasisR3 i) x + 0) = (fun x : R3 => x i) := by
      funext x
      rw [add_zero, hInnerEq]
      fin_cases i <;> simp [stdBasisR3, BraidClosure.mkR3]
    rw [← hEq]
    exact hGPA_aff (stdBasisR3 i) 0
  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x => max (f x) ((-1 : ℝ) * f x)) = (fun x => |f x|) := by
      funext x
      rw [neg_one_mul, abs_eq_max_neg]
    rw [← hEq]
    exact (hGPA_lat f _ hf (hGPA_smul (-1) f hf)).2.2.1
  have hGPA_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → R3 → ℝ),
      (∀ i ∈ s, IsGlobalPA (f i)) → IsGlobalPA (fun x => ∑ i ∈ s, f i x) := by
    intro ι s f
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      simpa using hGPA_const 0
    | cons a s ha ih =>
      intro hf
      have ha_gpa : IsGlobalPA (f a) := hf a (Finset.mem_cons_self a s)
      have hs_gpa : IsGlobalPA (fun x => ∑ i ∈ s, f i x) :=
        ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      have hEq : (fun x => f a x + ∑ i ∈ s, f i x) = (fun x => ∑ i ∈ Finset.cons a s ha, f i x) := by
        funext x
        rw [Finset.sum_cons]
      rw [← hEq]
      exact (hGPA_lat _ _ ha_gpa hs_gpa).1
  have hGPA_dist : IsGlobalPA plTorusDist := by
    have hM : IsGlobalPA (fun x : R3 => max (|x 0|) (|x 1|)) :=
      (hGPA_lat _ _ (hGPA_abs (hGPA_coord 0)) (hGPA_abs (hGPA_coord 1))).2.2.1
    have hM2 : IsGlobalPA (fun x : R3 => max (|x 0|) (|x 1|) - 2) :=
      (hGPA_lat _ _ hM (hGPA_const 2)).2.1
    exact (hGPA_lat _ _ (hGPA_abs hM2) (hGPA_abs (hGPA_coord 2))).2.2.1
  have hGPA_ht : IsGlobalPA modelCollarHeight :=
    hGPA_smul 4 _ ((hGPA_lat _ _ hGPA_dist (hGPA_const (1 / 2))).2.1)
  have hBoxPart : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      a₀ < b₀ → a₁ < b₁ → a₂ < b₂ →
      ∃ H_box : PolyCell3,
        IsPolyCellPartition
          {z : R3 | a₀ ≤ z 0 ∧ z 0 ≤ b₀ ∧ a₁ ≤ z 1 ∧ z 1 ≤ b₁ ∧ a₂ ≤ z 2 ∧ z 2 ≤ b₂}
          [H_box] := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ h0 h1 h2
    let e₀ := BraidClosure.mkR3 1 0 0
    let e₁ := BraidClosure.mkR3 0 1 0
    let e₂ := BraidClosure.mkR3 0 0 1
    let H_box : PolyCell3 :=
      [(e₀, b₀), (-e₀, -a₀), (e₁, b₁), (-e₁, -a₁), (e₂, b₂), (-e₂, -a₂)]
    have hSetEq : polyCellSet H_box =
        {z : R3 | a₀ ≤ z 0 ∧ z 0 ≤ b₀ ∧ a₁ ≤ z 1 ∧ z 1 ≤ b₁ ∧ a₂ ≤ z 2 ∧ z 2 ≤ b₂} := by
      ext z
      simp only [polyCellSet, H_box, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, inner_neg_left, Set.mem_ofPred_eq]
      have hz0 : inner ℝ e₀ z = z 0 := by rw [hInnerEq]; simp [e₀, BraidClosure.mkR3]
      have hz1 : inner ℝ e₁ z = z 1 := by rw [hInnerEq]; simp [e₁, BraidClosure.mkR3]
      have hz2 : inner ℝ e₂ z = z 2 := by rw [hInnerEq]; simp [e₂, BraidClosure.mkR3]
      rw [hz0, hz1, hz2]
      constructor
      · rintro ⟨hb0, ha0, hb1, ha1, hb2, ha2⟩
        exact ⟨by linarith, hb0, by linarith, hb1, by linarith, hb2⟩
      · rintro ⟨ha0, hb0, ha1, hb1, ha2, hb2⟩
        exact ⟨hb0, by linarith, hb1, by linarith, hb2, by linarith⟩
    refine ⟨H_box, ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hSetEq]
      let z_mid : R3 := BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)
      let U_open : Set R3 :=
        {z : R3 | a₀ < z 0 ∧ z 0 < b₀ ∧ a₁ < z 1 ∧ z 1 < b₁ ∧ a₂ < z 2 ∧ z 2 < b₂}
      have hContCoord : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hOpenU : IsOpen U_open :=
        (isOpen_lt continuous_const (hContCoord 0)).inter
          ((isOpen_lt (hContCoord 0) continuous_const).inter
            ((isOpen_lt continuous_const (hContCoord 1)).inter
              ((isOpen_lt (hContCoord 1) continuous_const).inter
                ((isOpen_lt continuous_const (hContCoord 2)).inter
                  (isOpen_lt (hContCoord 2) continuous_const)))))
      refine ⟨z_mid, mem_interior.mpr ⟨U_open, ?_, hOpenU, ?_⟩⟩
      · intro z ⟨ha0, hb0, ha1, hb1, ha2, hb2⟩
        exact ⟨le_of_lt ha0, le_of_lt hb0, le_of_lt ha1, le_of_lt hb1, le_of_lt ha2, le_of_lt hb2⟩
      · change a₀ < z_mid 0 ∧ z_mid 0 < b₀ ∧ a₁ < z_mid 1 ∧ z_mid 1 < b₁ ∧
          a₂ < z_mid 2 ∧ z_mid 2 < b₂
        have hm0 : z_mid 0 = (a₀ + b₀) / 2 := rfl
        have hm1 : z_mid 1 = (a₁ + b₁) / 2 := rfl
        have hm2 : z_mid 2 = (a₂ + b₂) / 2 := rfl
        rw [hm0, hm1, hm2]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · intro i j hij
      have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
    · rw [← hSetEq]
      ext z
      simp
  have hPA_ht : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8))
      (fun w => BraidClosure.mkR3 (modelCollarHeight w) 0 0) :=
    hGPA_mk _ _ _ _ _ (hPartShell (1 / 2) (5 / 8) (by norm_num) (by norm_num) (by norm_num))
      hGPA_ht (hGPA_const 0) (hGPA_const 0)
  have hMaps_ht : Set.MapsTo modelCollarHeight (plTorusShell (1 / 2) (5 / 8))
      (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro w hw
    change 0 ≤ 4 * (plTorusDist w - 1 / 2) ∧ 4 * (plTorusDist w - 1 / 2) ≤ 1 / 2
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hLevel_ht : ∀ w ∈ plTorusShell (1 / 2) (5 / 8),
      (modelCollarHeight w = 0 ↔ w ∈ plTorusBdry (1 / 2)) ∧
      (modelCollarHeight w = 1 / 2 ↔ w ∈ plTorusBdry (5 / 8)) := by
    intro w _
    change (4 * (plTorusDist w - 1 / 2) = 0 ↔ plTorusDist w = 1 / 2) ∧
      (4 * (plTorusDist w - 1 / 2) = 1 / 2 ↔ plTorusDist w = 5 / 8)
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hPull_sq : ∀ α : R3 → R3,
      (∀ i : Fin 3, IsGlobalPA (fun x => α x i)) →
      Set.MapsTo α {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} (plTorusBdry (1 / 2)) →
      IsPiecewiseAffineMapOn
        {z : R3 | |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1 / 2}
        (fun z => modelCollarPrismExt (α (BraidClosure.mkR3 (z 0) (z 1) 0), z 2)) := by
    intro α hα_gpa _
    obtain ⟨H_cube, hPartCube0⟩ :=
      hBoxPart (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
    have hCubeEq : closedCube3 1 =
        {z : R3 | -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1 ∧ -1 ≤ z 2 ∧ z 2 ≤ 1} := by
      ext z
      simp only [closedCube3, Set.mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨a0, b0⟩ := abs_le.mp (h 0)
        obtain ⟨a1, b1⟩ := abs_le.mp (h 1)
        obtain ⟨a2, b2⟩ := abs_le.mp (h 2)
        exact ⟨a0, b0, a1, b1, a2, b2⟩
      · rintro ⟨a0, b0, a1, b1, a2, b2⟩ i
        fin_cases i
        · exact abs_le.mpr ⟨a0, b0⟩
        · exact abs_le.mpr ⟨a1, b1⟩
        · exact abs_le.mpr ⟨a2, b2⟩
    have hPartCube : IsPolyCellPartition (closedCube3 1) [H_cube] := by
      rwa [hCubeEq]
    have hPA_α_mk : IsPiecewiseAffineMapOn (closedCube3 1)
        (fun x => BraidClosure.mkR3 (α x 0) (α x 1) (α x 2)) :=
      hGPA_mk (closedCube3 1) [H_cube] _ _ _ hPartCube (hα_gpa 0) (hα_gpa 1) (hα_gpa 2)
    have hMkSelf : ∀ v : R3, BraidClosure.mkR3 (v 0) (v 1) (v 2) = v := by
      intro v; ext i; fin_cases i <;> rfl
    have hPA_α : IsPiecewiseAffineMapOn (closedCube3 1) α := by
      have hEqFn : (fun x => BraidClosure.mkR3 (α x 0) (α x 1) (α x 2)) = α := by
        funext x; exact hMkSelf (α x)
      rwa [hEqFn] at hPA_α_mk
    have hCompCube : IsCompact (closedCube3 1) := by
      have hContCoord : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hClosedCube : IsClosed (closedCube3 1) := by
        have hEq : closedCube3 1 = ⋂ i : Fin 3, {z : R3 | |z i| ≤ 1} := by
          ext z; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hContCoord i).abs continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube ?_
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz0 : |z 0| ≤ 1 := hz 0
      have hz1 : |z 1| ≤ 1 := hz 1
      have hz2 : |z 2| ≤ 1 := hz 2
      have hsq0 : |z 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z 0)]
      have hsq1 : |z 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z 1)]
      have hsq2 : |z 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z 2)]
      have hnorm_sq : ‖z‖ ^ 2 = ∑ i : Fin 3, ‖z.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) z
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖z.ofLp 0‖ ^ 2 = |z 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖z.ofLp 1‖ ^ 2 = |z 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖z.ofLp 2‖ ^ 2 = |z 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg z]
    have hNeCube : (closedCube3 1).Nonempty := ⟨0, fun i => by simp⟩
    obtain ⟨cells_b, M_pen, w_pen, c_pen, hCells_ne, _, _, hPenSpec⟩ :=
      farkas_pa_extension_and_collar_inverse.2 (closedCube3 1) α hCompCube hNeCube hPA_α
    let π_xy : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) 0
    have hInner_π : ∀ (v z : R3), inner ℝ v (π_xy z) = inner ℝ (π_xy v) z := by
      intro v z
      rw [hInnerEq, hInnerEq]
      change v 0 * z 0 + v 1 * z 1 + v 2 * 0 = v 0 * z 0 + v 1 * z 1 + 0 * z 2
      ring
    have hGPA_cellDist_π : ∀ H : PolyCell3, IsGlobalPA (fun z => cellDist H (π_xy z)) := by
      intro H
      induction H with
      | nil =>
        simpa [cellDist] using hGPA_const 0
      | cons p rest ih =>
        have hLin : IsGlobalPA (fun z => inner ℝ p.1 (π_xy z) - p.2) := by
          have hEq : (fun z => inner ℝ p.1 (π_xy z) - p.2) =
              (fun z => inner ℝ (π_xy p.1) z + (-p.2)) := by
            funext z
            rw [hInner_π, sub_eq_add_neg]
          rw [hEq]
          exact hGPA_aff (π_xy p.1) (-p.2)
        simpa only [cellDist, List.foldr_cons] using (hGPA_lat _ _ hLin ih).2.2.1
    let Φ_pen : Fin 3 → PolyCell3 → R3 → ℝ :=
      fun i H z => inner ℝ (w_pen i H) (π_xy z) + c_pen i H + M_pen * cellDist H (π_xy z)
    have hGPA_Φ : ∀ (i : Fin 3) (H : PolyCell3), IsGlobalPA (Φ_pen i H) := by
      intro i H
      have hAffPart : IsGlobalPA (fun z => inner ℝ (w_pen i H) (π_xy z) + c_pen i H) := by
        have hEq : (fun z => inner ℝ (w_pen i H) (π_xy z) + c_pen i H) =
            (fun z => inner ℝ (π_xy (w_pen i H)) z + c_pen i H) := by
          funext z; rw [hInner_π]
        rw [hEq]
        exact hGPA_aff (π_xy (w_pen i H)) (c_pen i H)
      exact (hGPA_lat _ _ hAffPart (hGPA_smul M_pen _ (hGPA_cellDist_π H))).1
    cases cells_b with
    | nil => exact absurd rfl hCells_ne
    | cons H_hd H_tl =>
      let foldMin : (PolyCell3 → R3 → ℝ) → List PolyCell3 → PolyCell3 → R3 → ℝ :=
        fun g L H₀ z => L.foldr (fun H acc => min (g H z) acc) (g H₀ z)
      have hGPA_foldMin : ∀ (i : Fin 3) (L : List PolyCell3),
          IsGlobalPA (foldMin (Φ_pen i) L H_hd) := by
        intro i L
        induction L with
        | nil => exact hGPA_Φ i H_hd
        | cons H rest ih =>
          simpa only [foldMin, List.foldr_cons] using (hGPA_lat _ _ (hGPA_Φ i H) ih).2.2.2
      have hFoldMin_le : ∀ (g : PolyCell3 → ℝ) (H_init : PolyCell3) (L : List PolyCell3),
          (∀ H ∈ H_init :: L, foldMin (fun K _ => g K) L H_init 0 ≤ g H) ∧
          (∀ b : ℝ, (∀ H ∈ H_init :: L, b ≤ g H) → b ≤ foldMin (fun K _ => g K) L H_init 0) := by
        intro g H_init L
        induction L with
        | nil =>
          simp only [foldMin, List.foldr_nil, List.mem_singleton]
          exact ⟨fun _ h => h ▸ le_rfl, fun b hb => hb H_init rfl⟩
        | cons H₁ rest ih =>
          simp only [foldMin, List.foldr_cons]
          refine ⟨?_, ?_⟩
          · intro H hH
            rcases List.mem_cons.mp hH with rfl | hMem
            · exact le_trans (min_le_right _ _) (ih.1 H List.mem_cons_self)
            · rcases List.mem_cons.mp hMem with rfl | hRest
              · exact min_le_left _ _
              · exact le_trans (min_le_right _ _) (ih.1 H (List.mem_cons_of_mem _ hRest))
          · intro b hb
            refine le_min (hb H₁ (List.mem_cons_of_mem _ List.mem_cons_self)) (ih.2 b ?_)
            intro H hH
            rcases List.mem_cons.mp hH with rfl | hRest
            · exact hb H List.mem_cons_self
            · exact hb H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hRest))
      let α_xy : Fin 3 → R3 → ℝ := fun i => foldMin (Φ_pen i) H_tl H_hd
      have hα_xy_gpa : ∀ i : Fin 3, IsGlobalPA (α_xy i) := fun i => hGPA_foldMin i H_tl
      have hα_xy_eq : ∀ z : R3, |z 0| ≤ 1 → |z 1| ≤ 1 → ∀ i : Fin 3,
          α_xy i z = α (π_xy z) i := by
        intro z hz0 hz1 i
        have hπ_cube : π_xy z ∈ closedCube3 1 := by
          intro q
          fin_cases q
          · exact hz0
          · exact hz1
          · change |(0 : ℝ)| ≤ 1; norm_num
        obtain ⟨hBoundAll, H₀, hH₀_mem, hDist0, hEqH₀⟩ := hPenSpec i (π_xy z) hπ_cube
        have hBounds := hFoldMin_le (fun H => Φ_pen i H z) H_hd H_tl
        have hValEq : foldMin (fun K _ => Φ_pen i K z) H_tl H_hd 0 = α_xy i z := by
          dsimp only [α_xy, foldMin]
        have hLe : α_xy i z ≤ α (π_xy z) i := by
          have h1 : α_xy i z ≤ Φ_pen i H₀ z := by
            rw [← hValEq]
            exact hBounds.1 H₀ hH₀_mem
          have h2 : Φ_pen i H₀ z = α (π_xy z) i := by
            dsimp only [Φ_pen]
            rw [hDist0, mul_zero, add_zero, hEqH₀]
          linarith
        have hGe : α (π_xy z) i ≤ α_xy i z := by
          rw [← hValEq]
          exact hBounds.2 (α (π_xy z) i) hBoundAll
        exact le_antisymm hLe hGe
      let u_xy : R3 → R3 := fun z => BraidClosure.mkR3 (α_xy 0 z) (α_xy 1 z) (α_xy 2 z)
      have hu_coord_gpa : ∀ i : Fin 3, IsGlobalPA (fun z => u_xy z i) := by
        intro i
        fin_cases i
        · exact hα_xy_gpa 0
        · exact hα_xy_gpa 1
        · exact hα_xy_gpa 2
      have hM_u : IsGlobalPA (fun z => max (|u_xy z 0|) (|u_xy z 1|)) :=
        (hGPA_lat _ _ (hGPA_abs (hu_coord_gpa 0)) (hGPA_abs (hu_coord_gpa 1))).2.2.1
      have hRay_u : ∀ k : Fin 4, IsGlobalPA (fun z => shellRayVal (u_xy z) k) := by
        intro k
        let d := lonSign4 k
        have h1 : IsGlobalPA (fun z => max (|u_xy z 0|) (|u_xy z 1|) + d.1 * u_xy z 0) :=
          (hGPA_lat _ _ hM_u (hGPA_smul d.1 _ (hu_coord_gpa 0))).1
        have h2 : IsGlobalPA (fun z => max (|u_xy z 0|) (|u_xy z 1|) + d.2 * u_xy z 1) :=
          (hGPA_lat _ _ hM_u (hGPA_smul d.2 _ (hu_coord_gpa 1))).1
        have hMin : IsGlobalPA (fun z =>
            max (0 : ℝ) (min (max (|u_xy z 0|) (|u_xy z 1|) + d.1 * u_xy z 0)
                             (max (|u_xy z 0|) (|u_xy z 1|) + d.2 * u_xy z 1))) :=
          (hGPA_lat _ _ (hGPA_const 0) ((hGPA_lat _ _ h1 h2).2.2.2)).2.2.1
        have hEq : (fun z => (1 / 2 : ℝ) *
            max (0 : ℝ) (min (max (|u_xy z 0|) (|u_xy z 1|) + d.1 * u_xy z 0)
                             (max (|u_xy z 0|) (|u_xy z 1|) + d.2 * u_xy z 1))) =
            (fun z => shellRayVal (u_xy z) k) := by
          funext z
          dsimp only [shellRayVal, d]
          ring
        rw [← hEq]
        exact hGPA_smul (1 / 2) _ hMin
      have hMer_u : ∀ j : Fin 4, IsGlobalPA (fun z => shellMerMu (1 / 2) (u_xy z) j) := by
        intro j
        let c := stdCorner2 j
        have hw1 : IsGlobalPA (fun z => max (|u_xy z 0|) (|u_xy z 1|) - 2) :=
          (hGPA_lat _ _ hM_u (hGPA_const 2)).2.1
        have h1 : IsGlobalPA (fun z => (1 / 2 : ℝ) + c.1 * (max (|u_xy z 0|) (|u_xy z 1|) - 2)) :=
          (hGPA_lat _ _ (hGPA_const (1 / 2)) (hGPA_smul c.1 _ hw1)).1
        have h2 : IsGlobalPA (fun z => (1 / 2 : ℝ) + c.2 * u_xy z 2) :=
          (hGPA_lat _ _ (hGPA_const (1 / 2)) (hGPA_smul c.2 _ (hu_coord_gpa 2))).1
        have hMax0 : IsGlobalPA (fun z =>
            max (0 : ℝ) (min ((1 / 2 : ℝ) + c.1 * (max (|u_xy z 0|) (|u_xy z 1|) - 2))
                             ((1 / 2 : ℝ) + c.2 * u_xy z 2))) :=
          (hGPA_lat _ _ (hGPA_const 0) ((hGPA_lat _ _ h1 h2).2.2.2)).2.2.1
        have hEq : (fun z =>
            max (0 : ℝ) (min ((1 / 2 : ℝ) + c.1 * (max (|u_xy z 0|) (|u_xy z 1|) - 2))
                             ((1 / 2 : ℝ) + c.2 * u_xy z 2))) =
            (fun z => shellMerMu (1 / 2) (u_xy z) j) := by
          funext z
          dsimp only [shellMerMu, c]
          norm_num
        rwa [hEq] at hMax0
      have hLam_u : ∀ k j : Fin 4, IsGlobalPA (fun z => shellLambda (1 / 2) (u_xy z) k j) := by
        intro k j
        let km1 := prevIdx4 k
        let kp1 := nextCornerIdx k
        let jm1 := prevIdx4 j
        let jp1 := nextCornerIdx j
        let Mj   := 2 + (1 / 2 : ℝ) * (stdCorner2 j).1
        let Mjm1 := 2 + (1 / 2 : ℝ) * (stdCorner2 jm1).1
        let Mjp1 := 2 + (1 / 2 : ℝ) * (stdCorner2 jp1).1
        have hLossPrev : IsGlobalPA (fun z =>
            max (0 : ℝ) (shellRayVal (u_xy z) km1 - Mjm1 * shellMerMu (1 / 2) (u_xy z) jm1)) :=
          (hGPA_lat _ _ (hGPA_const 0)
            ((hGPA_lat _ _ (hRay_u km1) (hGPA_smul Mjm1 _ (hMer_u jm1))).2.1)).2.2.1
        have hLossNext : IsGlobalPA (fun z =>
            max (0 : ℝ) (shellRayVal (u_xy z) kp1 - Mjp1 * shellMerMu (1 / 2) (u_xy z) jp1)) :=
          (hGPA_lat _ _ (hGPA_const 0)
            ((hGPA_lat _ _ (hRay_u kp1) (hGPA_smul Mjp1 _ (hMer_u jp1))).2.1)).2.2.1
        have hRhs : IsGlobalPA (fun z =>
            Mj * shellMerMu (1 / 2) (u_xy z) j -
              max (0 : ℝ) (shellRayVal (u_xy z) km1 - Mjm1 * shellMerMu (1 / 2) (u_xy z) jm1) -
              max (0 : ℝ) (shellRayVal (u_xy z) kp1 - Mjp1 * shellMerMu (1 / 2) (u_xy z) jp1)) :=
          (hGPA_lat _ _
            ((hGPA_lat _ _ (hGPA_smul Mj _ (hMer_u j)) hLossPrev).2.1)
            hLossNext).2.1
        have hNum : IsGlobalPA (fun z =>
            max (0 : ℝ) (min (shellRayVal (u_xy z) k)
              (Mj * shellMerMu (1 / 2) (u_xy z) j -
                max (0 : ℝ) (shellRayVal (u_xy z) km1 - Mjm1 * shellMerMu (1 / 2) (u_xy z) jm1) -
                max (0 : ℝ) (shellRayVal (u_xy z) kp1 - Mjp1 * shellMerMu (1 / 2) (u_xy z) jp1)))) :=
          (hGPA_lat _ _ (hGPA_const 0) ((hGPA_lat _ _ (hRay_u k) hRhs).2.2.2)).2.2.1
        have hEq : (fun z => (1 / Mj) *
            max (0 : ℝ) (min (shellRayVal (u_xy z) k)
              (Mj * shellMerMu (1 / 2) (u_xy z) j -
                max (0 : ℝ) (shellRayVal (u_xy z) km1 - Mjm1 * shellMerMu (1 / 2) (u_xy z) jm1) -
                max (0 : ℝ) (shellRayVal (u_xy z) kp1 - Mjp1 * shellMerMu (1 / 2) (u_xy z) jp1)))) =
            (fun z => shellLambda (1 / 2) (u_xy z) k j) := by
          funext z
          dsimp only [shellLambda, km1, kp1, jm1, jp1, Mj, Mjm1, Mjp1]
          ring
        rw [← hEq]
        exact hGPA_smul (1 / Mj) _ hNum
      have hMu1_u : ∀ k j : Fin 4, IsGlobalPA (fun z =>
          let k1 := nextCornerIdx k
          let j1 := nextCornerIdx j
          let before := shellLambda (1 / 2) (u_xy z) k j1 +
            shellLambda (1 / 2) (u_xy z) k1 j + shellLambda (1 / 2) (u_xy z) k1 j1
          max (0 : ℝ) (min (2 * z 2 - before) (shellLambda (1 / 2) (u_xy z) k j))) := by
        intro k j
        let k1 := nextCornerIdx k
        let j1 := nextCornerIdx j
        have hBefore : IsGlobalPA (fun z =>
            shellLambda (1 / 2) (u_xy z) k j1 +
              shellLambda (1 / 2) (u_xy z) k1 j + shellLambda (1 / 2) (u_xy z) k1 j1) :=
          (hGPA_lat _ _
            ((hGPA_lat _ _ (hLam_u k j1) (hLam_u k1 j)).1)
            (hLam_u k1 j1)).1
        have h2s : IsGlobalPA (fun z => 2 * z 2 -
            (shellLambda (1 / 2) (u_xy z) k j1 +
              shellLambda (1 / 2) (u_xy z) k1 j + shellLambda (1 / 2) (u_xy z) k1 j1)) :=
          (hGPA_lat _ _ (hGPA_smul 2 _ (hGPA_coord 2)) hBefore).2.1
        exact (hGPA_lat _ _ (hGPA_const 0) ((hGPA_lat _ _ h2s (hLam_u k j)).2.2.2)).2.2.1
      have hExtCoord_gpa : ∀ q : Fin 3,
          IsGlobalPA (fun z => modelCollarPrismExt (u_xy z, z 2) q) := by
        intro q
        have hSum_q : IsGlobalPA (fun z =>
            ∑ k : Fin 4, ∑ j : Fin 4,
              (let k1 := nextCornerIdx k
               let j1 := nextCornerIdx j
               let before := shellLambda (1 / 2) (u_xy z) k j1 +
                 shellLambda (1 / 2) (u_xy z) k1 j + shellLambda (1 / 2) (u_xy z) k1 j1
               max (0 : ℝ) (min (2 * z 2 - before) (shellLambda (1 / 2) (u_xy z) k j))) *
                (shellVert (5 / 8) k j q - shellVert (1 / 2) k j q)) := by
          refine hGPA_sum Finset.univ _ (fun k _ => ?_)
          refine hGPA_sum Finset.univ _ (fun j _ => ?_)
          have hEqMul : (fun z =>
              (let k1 := nextCornerIdx k
               let j1 := nextCornerIdx j
               let before := shellLambda (1 / 2) (u_xy z) k j1 +
                 shellLambda (1 / 2) (u_xy z) k1 j + shellLambda (1 / 2) (u_xy z) k1 j1
               max (0 : ℝ) (min (2 * z 2 - before) (shellLambda (1 / 2) (u_xy z) k j))) *
                (shellVert (5 / 8) k j q - shellVert (1 / 2) k j q)) =
              (fun z => (shellVert (5 / 8) k j q - shellVert (1 / 2) k j q) *
                (let k1 := nextCornerIdx k
                 let j1 := nextCornerIdx j
                 let before := shellLambda (1 / 2) (u_xy z) k j1 +
                   shellLambda (1 / 2) (u_xy z) k1 j + shellLambda (1 / 2) (u_xy z) k1 j1
                 max (0 : ℝ) (min (2 * z 2 - before) (shellLambda (1 / 2) (u_xy z) k j)))) := by
            funext z; ring
          rw [hEqMul]
          exact hGPA_smul _ _ (hMu1_u k j)
        have hEqCoord : (fun z => u_xy z q +
            ∑ k : Fin 4, ∑ j : Fin 4,
              (let k1 := nextCornerIdx k
               let j1 := nextCornerIdx j
               let before := shellLambda (1 / 2) (u_xy z) k j1 +
                 shellLambda (1 / 2) (u_xy z) k1 j + shellLambda (1 / 2) (u_xy z) k1 j1
               max (0 : ℝ) (min (2 * z 2 - before) (shellLambda (1 / 2) (u_xy z) k j))) *
                (shellVert (5 / 8) k j q - shellVert (1 / 2) k j q)) =
            (fun z => modelCollarPrismExt (u_xy z, z 2) q) := by
          funext z
          simp [modelCollarPrismExt]
        rw [← hEqCoord]
        exact (hGPA_lat _ _ (hu_coord_gpa q) hSum_q).1
      let BoxCollar : Set R3 :=
        {z : R3 | |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1 / 2}
      obtain ⟨H_col, hPartCol0⟩ :=
        hBoxPart (-1) 1 (-1) 1 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have hBoxEq : BoxCollar =
          {z : R3 | -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1 / 2} := by
        ext z
        simp only [BoxCollar, Set.mem_ofPred_eq, abs_le]
        tauto
      have hPartCol : IsPolyCellPartition BoxCollar [H_col] := by
        rwa [hBoxEq]
      have hPA_ext_global : IsPiecewiseAffineMapOn BoxCollar
          (fun z => modelCollarPrismExt (u_xy z, z 2)) := by
        have hPA_mk := hGPA_mk BoxCollar [H_col] _ _ _ hPartCol
          (hExtCoord_gpa 0) (hExtCoord_gpa 1) (hExtCoord_gpa 2)
        have hEqFn : (fun z => BraidClosure.mkR3 (modelCollarPrismExt (u_xy z, z 2) 0)
            (modelCollarPrismExt (u_xy z, z 2) 1) (modelCollarPrismExt (u_xy z, z 2) 2)) =
            (fun z => modelCollarPrismExt (u_xy z, z 2)) := by
          funext z; exact hMkSelf _
        rwa [hEqFn] at hPA_mk
      have hEqOnBox : Set.EqOn (fun z => modelCollarPrismExt (α (π_xy z), z 2))
          (fun z => modelCollarPrismExt (u_xy z, z 2)) BoxCollar := by
        intro z hz
        have hu_eq : u_xy z = α (π_xy z) := by
          dsimp only [u_xy]
          rw [hα_xy_eq z hz.1 hz.2.1 0, hα_xy_eq z hz.1 hz.2.1 1, hα_xy_eq z hz.1 hz.2.1 2]
          exact hMkSelf _
        change modelCollarPrismExt (α (π_xy z), z 2) = modelCollarPrismExt (u_xy z, z 2)
        rw [hu_eq]
      obtain ⟨hContExt, cells_col, hPart_col, hAff_col⟩ := hPA_ext_global
      refine ⟨hContExt.congr hEqOnBox, cells_col, hPart_col, fun H hH => ?_⟩
      obtain ⟨A, hA⟩ := hAff_col H hH
      refine ⟨A, (hEqOnBox.mono ?_).trans hA⟩
      intro z hz
      rw [hPart_col.2.2]
      exact ⟨H, hH, hz⟩
  
  exact ⟨hOriComp, hOriInv, hOriPaste, hOriRestShell, hOriRestTorus,
    hConstShell, hConstTorus,
    modelBdryRescale, hρ_id, hρ_comp, hρ_maps, hΨ, hℱ, hπ,
    ⟨modelCollarBaseProj, modelCollarHeight, modelCollarPrismExt,
      hPA_base, hPA_ht, hMaps_base, hMaps_ht, hLevel_ht,
      hCollarFwd, hCollarBwd, hCollarEnds, hPull_sq⟩⟩


theorem local_collared_torus_cone_and_link_loop (M O_sup : Set R3) (cells_M : List PolyCell3) (b_ext : R3 → R3)
    (hComp_M : IsCompact M)
    (hOpen_Osup : IsOpen O_sup)
    (hPart_M : IsPolyCellPartition M cells_M)
    (hPA_ext : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) b_ext)
    (hInj_ext : Set.InjOn b_ext (plTorusShell (1 / 2) (5 / 8)))
    (hBdry_ext : O_sup ∩ (M \ interior M) = b_ext '' plTorusBdry (1 / 2))
    (hDisj_ext : Disjoint M (b_ext '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2)))) :
    ∀ y₀ ∈ b_ext '' plTorusBdry (1 / 2), ∀ R₀ : ℝ, 0 < R₀ →
      ∃ (ρ : ℝ) (L_verts : List R3) (k_pole : Fin 3) (σ_pole c₀ c₁ r_p : ℝ),
        0 < ρ ∧ ρ < R₀ ∧
        {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} ⊆ O_sup ∧
        y₀ ∈ M ∧
        (∀ z ∈ closedCube3 1, z ≠ 0 →
          (y₀ + ρ • z ∈ M ↔ y₀ + ρ • ((bdryCubeNorm z)⁻¹ • z) ∈ M)) ∧
        bdryIsFaceSimpleLoop3D L_verts ∧
        bdryLoopSet3D L_verts =
          {q : R3 | q ∈ plCubeBdry 1 ∧ y₀ + ρ • q ∈ M \ interior M} ∧
        (∃ q_int ∈ plCubeBdry 1, y₀ + ρ • q_int ∈ interior M) ∧
        (σ_pole = 1 ∨ σ_pole = -1) ∧
        0 < r_p ∧ |c₀| + r_p < 1 ∧ |c₁| + r_p < 1 ∧
        (∀ q ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p, y₀ + ρ • q ∉ M) :=
by
  classical
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : X => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro X _ f₀ f₁ f₂ h0 h1 h2
    change Continuous (fun x : X =>
      WithLp.toLp 2 (fun i : Fin 3 => if i.val = 0 then f₀ x else if i.val = 1 then f₁ x else f₂ x))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [h0, h1, h2]
  have hCont_cubeNorm : Continuous bdryCubeNorm :=
    (((hCont_coord 0).abs.max (hCont_coord 1).abs).max (hCont_coord 2).abs)
  have hCont_torusDist : Continuous plTorusDist :=
    (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hCoord_le_norm : ∀ (z : R3) (i : Fin 3), |z i| ≤ bdryCubeNorm z := by
    intro z i
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  have hSubCoord_le : ∀ (a b : R3) (i : Fin 3), |a i - b i| ≤ bdryCubeNorm (a - b) :=
    fun a b i => hCoord_le_norm (a - b) i
  have hCube_iff : ∀ (R : ℝ) (z : R3), z ∈ closedCube3 R ↔ bdryCubeNorm z ≤ R := by
    intro R z
    exact ⟨fun hz => max_le (max_le (hz 0) (hz 1)) (hz 2),
      fun h i => le_trans (hCoord_le_norm z i) h⟩
  have hOpenCube_iff : ∀ (R : ℝ) (z : R3), z ∈ openCube3 R ↔ bdryCubeNorm z < R := by
    intro R z
    exact ⟨fun hz => max_lt (max_lt (hz 0) (hz 1)) (hz 2),
      fun h i => lt_of_le_of_lt (hCoord_le_norm z i) h⟩
  have hBdryCube_iff : ∀ (R : ℝ) (z : R3), z ∈ plCubeBdry R ↔ bdryCubeNorm z = R := by
    intro R z
    rw [plCubeBdry, Set.mem_sdiff, hCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hNorm_nonneg : ∀ z : R3, 0 ≤ bdryCubeNorm z :=
    fun z => le_trans (abs_nonneg (z 2)) (le_max_right _ _)
  have hNorm_eq_zero_iff : ∀ z : R3, bdryCubeNorm z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have hle : z ∈ closedCube3 0 := (hCube_iff 0 z).mpr (le_of_eq h)
      ext i
      exact abs_nonpos_iff.mp (hle i)
    · rintro rfl
      simp [bdryCubeNorm]
  have hNorm_smul : ∀ (r : ℝ) (z : R3), bdryCubeNorm (r • z) = |r| * bdryCubeNorm z := by
    intro r z
    have hcoord : ∀ i : Fin 3, |(r • z) i| = |r| * |z i| := fun i => abs_mul r (z i)
    dsimp only [bdryCubeNorm]
    rw [hcoord 0, hcoord 1, hcoord 2,
      ← mul_max_of_nonneg (|z 0|) (|z 1|) (abs_nonneg r),
      ← mul_max_of_nonneg (max (|z 0|) (|z 1|)) (|z 2|) (abs_nonneg r)]
  have hL2_le_two_norm : ∀ w : R3, ‖w‖ ≤ 2 * bdryCubeNorm w := by
    intro w
    have hb0 : 0 ≤ bdryCubeNorm w := hNorm_nonneg w
    have hc0 : |w 0| ≤ bdryCubeNorm w := hCoord_le_norm w 0
    have hc1 : |w 1| ≤ bdryCubeNorm w := hCoord_le_norm w 1
    have hc2 : |w 2| ≤ bdryCubeNorm w := hCoord_le_norm w 2
    have hsq0 : |w 0| ^ 2 ≤ (bdryCubeNorm w) ^ 2 := by nlinarith [abs_nonneg (w 0)]
    have hsq1 : |w 1| ^ 2 ≤ (bdryCubeNorm w) ^ 2 := by nlinarith [abs_nonneg (w 1)]
    have hsq2 : |w 2| ^ 2 ≤ (bdryCubeNorm w) ^ 2 := by nlinarith [abs_nonneg (w 2)]
    have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖w.ofLp 0‖ ^ 2 = |w 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖w.ofLp 1‖ ^ 2 = |w 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖w.ofLp 2‖ ^ 2 = |w 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg w]
  have hConv_cell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hConvPos : ∀ {t a b : ℝ}, 0 ≤ t → t ≤ 1 → 0 < a → 0 < b → 0 < (1 - t) * a + t * b := by
    intro t a b ht0 ht1 ha hb
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · linarith
    · have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) (le_of_lt ha)
      have h2 : 0 < t * b := mul_pos hpos hb
      linarith
  have hMaxLip : ∀ a₁ b₁ a₂ b₂ : ℝ, |max a₁ b₁ - max a₂ b₂| ≤ max (|a₁ - a₂|) (|b₁ - b₂|) := by
    intro a₁ b₁ a₂ b₂
    have h1 := abs_le.mp (le_max_left (|a₁ - a₂|) (|b₁ - b₂|))
    have h2 := abs_le.mp (le_max_right (|a₁ - a₂|) (|b₁ - b₂|))
    refine abs_le.mpr ⟨?_, ?_⟩
    · rcases max_choice a₂ b₂ with h | h <;> rw [h]
      · linarith [le_max_left a₁ b₁]
      · linarith [le_max_right a₁ b₁]
    · rcases max_choice a₁ b₁ with h | h <;> rw [h]
      · linarith [le_max_left a₂ b₂]
      · linarith [le_max_right a₂ b₂]

  
  obtain ⟨gapRadius, hGap_pos, hGap_le_init, hGap_lt_pres, hGap_gt_pres⟩ :
      ∃ gapRadius : R3 → List (R3 × ℝ) → ℝ → ℝ,
        (∀ x₀ L init, 0 < init → 0 < gapRadius x₀ L init) ∧
        (∀ x₀ L init, gapRadius x₀ L init ≤ init) ∧
        (∀ x₀ L init, 0 < init → ∀ p ∈ L, ∀ w : R3,
          bdryCubeNorm w < gapRadius x₀ L init →
          inner ℝ p.1 x₀ < p.2 → inner ℝ p.1 (x₀ + w) < p.2) ∧
        (∀ x₀ L init, 0 < init → ∀ p ∈ L, ∀ w : R3,
          bdryCubeNorm w < gapRadius x₀ L init →
          p.2 < inner ℝ p.1 x₀ → p.2 < inner ℝ p.1 (x₀ + w)) := by
    let step : R3 → R3 × ℝ → ℝ → ℝ := fun x₀ p acc =>
      if inner ℝ p.1 x₀ = p.2 then acc
      else min acc (|inner ℝ p.1 x₀ - p.2| / (2 * (2 * ‖p.1‖ + 1)))
    let gr : R3 → List (R3 × ℝ) → ℝ → ℝ := fun x₀ L init => L.foldr (step x₀) init
    have hPos : ∀ x₀ L init, 0 < init → 0 < gr x₀ L init := by
      intro x₀ L init hinit
      induction L with
      | nil => exact hinit
      | cons p ps ih =>
        dsimp only [gr, List.foldr, step]
        split_ifs with heq
        · exact ih
        · refine lt_min ih (div_pos (abs_pos.mpr (sub_ne_zero.mpr heq)) ?_)
          linarith [norm_nonneg p.1]
    have hLeInit : ∀ x₀ L init, gr x₀ L init ≤ init := by
      intro x₀ L init
      induction L with
      | nil => exact le_rfl
      | cons p ps ih =>
        dsimp only [gr, List.foldr, step]
        split_ifs
        · exact ih
        · exact le_trans (min_le_left _ _) ih
    have hBound : ∀ x₀ L init p, p ∈ L → inner ℝ p.1 x₀ ≠ p.2 →
        gr x₀ L init ≤ |inner ℝ p.1 x₀ - p.2| / (2 * (2 * ‖p.1‖ + 1)) := by
      intro x₀ L init p hp hne
      induction L with
      | nil => simp at hp
      | cons q qs ih =>
        rcases List.mem_cons.mp hp with rfl | hmem
        · dsimp only [gr, List.foldr, step]
          simp only [hne, ↓reduceIte]
          exact min_le_right _ _
        · have hstep_le : step x₀ q (gr x₀ qs init) ≤ gr x₀ qs init := by
            dsimp only [step]
            split_ifs
            · exact le_rfl
            · exact min_le_left _ _
          exact le_trans hstep_le (ih hmem)
    have hInnerLip : ∀ (n w : R3), |inner ℝ n w| ≤ (2 * ‖n‖ + 1) * bdryCubeNorm w := by
      intro n w
      calc |inner ℝ n w| ≤ ‖n‖ * ‖w‖ := abs_real_inner_le_norm n w
        _ ≤ ‖n‖ * (2 * bdryCubeNorm w) :=
          mul_le_mul_of_nonneg_left (hL2_le_two_norm w) (norm_nonneg n)
        _ ≤ (2 * ‖n‖ + 1) * bdryCubeNorm w := by nlinarith [hNorm_nonneg w, norm_nonneg n]
    refine ⟨gr, hPos, hLeInit, ?_, ?_⟩
    · intro x₀ L init _ p hp w hw hlt
      have hden : 0 < 2 * (2 * ‖p.1‖ + 1) := by linarith [norm_nonneg p.1]
      have hw_lt : bdryCubeNorm w < |inner ℝ p.1 x₀ - p.2| / (2 * (2 * ‖p.1‖ + 1)) :=
        lt_of_lt_of_le hw (hBound x₀ L init p hp (ne_of_lt hlt))
      have hmul : bdryCubeNorm w * (2 * (2 * ‖p.1‖ + 1)) < |inner ℝ p.1 x₀ - p.2| :=
        (lt_div_iff₀ hden).mp hw_lt
      rw [abs_of_neg (by linarith)] at hmul
      rw [inner_add_right]
      linarith [(abs_le.mp (hInnerLip p.1 w)).2]
    · intro x₀ L init _ p hp w hw hgt
      have hden : 0 < 2 * (2 * ‖p.1‖ + 1) := by linarith [norm_nonneg p.1]
      have hw_lt : bdryCubeNorm w < |inner ℝ p.1 x₀ - p.2| / (2 * (2 * ‖p.1‖ + 1)) :=
        lt_of_lt_of_le hw (hBound x₀ L init p hp (ne_of_gt hgt))
      have hmul : bdryCubeNorm w * (2 * (2 * ‖p.1‖ + 1)) < |inner ℝ p.1 x₀ - p.2| :=
        (lt_div_iff₀ hden).mp hw_lt
      rw [abs_of_pos (by linarith)] at hmul
      rw [inner_add_right]
      linarith [(abs_le.mp (hInnerLip p.1 w)).1]

  
  obtain ⟨p_perim, hCont_perim, hPerim_0, hPerim_8, hPerim_max,
      hPerim_inj, hPerim_surj, hPerim_seg⟩ :
      ∃ p_perim : ℝ → ℝ × ℝ,
        Continuous p_perim ∧
        p_perim 0 = (1, 0) ∧
        p_perim 8 = (1, 0) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 8, max (|(p_perim s).1|) (|(p_perim s).2|) = 1) ∧
        Set.InjOn p_perim (Set.Ico (0 : ℝ) 8) ∧
        (∀ u : ℝ × ℝ, max (|u.1|) (|u.2|) = 1 → ∃ s ∈ Set.Ico (0 : ℝ) 8, p_perim s = u) ∧
        (∀ m : Fin 8, ∃ s₀ s₁ s_dom : ℝ,
          (s₀ = 1 ∨ s₀ = -1) ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s_dom = 1 ∨ s_dom = -1) ∧
          (∀ r ∈ Set.Icc (m.val : ℝ) ((m.val : ℝ) + 1),
            0 ≤ s₀ * (p_perim r).1 ∧ 0 ≤ s₁ * (p_perim r).2 ∧
              0 ≤ s_dom * (s₀ * (p_perim r).1 - s₁ * (p_perim r).2)) ∧
          (∀ θ ∈ Set.Icc (0 : ℝ) 1,
            p_perim ((m.val : ℝ) + θ) =
              (1 - θ) • p_perim (m.val : ℝ) + θ • p_perim ((m.val : ℝ) + 1))) := by
    let g4 : ℝ → ℝ × ℝ := fun s =>
      if s ≤ 7 then (s - 6, -1) else (1, s - 8)
    let g3 : ℝ → ℝ × ℝ := fun s =>
      if s ≤ 5 then (-1, 4 - s) else g4 s
    let g2 : ℝ → ℝ × ℝ := fun s =>
      if s ≤ 3 then (2 - s, 1) else g3 s
    let pp : ℝ → ℝ × ℝ := fun s =>
      if s ≤ 1 then (1, s) else g2 s
    have hCg4 : Continuous g4 := by
      refine continuous_if_le continuous_id continuous_const
        ((continuous_id.sub continuous_const).prodMk continuous_const).continuousOn
        (continuous_const.prodMk (continuous_id.sub continuous_const)).continuousOn ?_
      intro s hs; rw [hs]; norm_num
    have hCg3 : Continuous g3 := by
      refine continuous_if_le continuous_id continuous_const
        (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
        hCg4.continuousOn ?_
      intro s hs; rw [hs]; dsimp only [g4]; norm_num
    have hCg2 : Continuous g2 := by
      refine continuous_if_le continuous_id continuous_const
        ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
        hCg3.continuousOn ?_
      intro s hs; rw [hs]; dsimp only [g3]; norm_num
    have hCpp : Continuous pp := by
      refine continuous_if_le continuous_id continuous_const
        (continuous_const.prodMk continuous_id).continuousOn
        hCg2.continuousOn ?_
      intro s hs; rw [hs]; dsimp only [g2]; norm_num
    refine ⟨pp, hCpp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [pp]; norm_num
    · dsimp only [pp, g2, g3, g4]; norm_num
    · intro s ⟨hs0, hs8⟩
      dsimp only [pp, g2, g3, g4]
      split_ifs with h1 h3 h5 h7
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_nonneg hs0, max_eq_left h1]
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [show |(-1 : ℝ)| = 1 by norm_num]
        exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [show |(-1 : ℝ)| = 1 by norm_num]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]
        exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · intro s₁ ⟨hs₁0, hs₁8⟩ s₂ ⟨hs₂0, hs₂8⟩ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only [pp, g2, g3, g4] at h1 h2
      split_ifs at h1 h2 <;> linarith
    · intro u hu
      have hu1 : |u.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hu)
      have hu2 : |u.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hu)
      rcases abs_le.mp hu1 with ⟨hu1a, hu1b⟩
      rcases abs_le.mp hu2 with ⟨hu2a, hu2b⟩
      by_cases hx1 : u.1 = 1
      · by_cases hy0 : 0 ≤ u.2
        · refine ⟨u.2, ⟨hy0, by linarith⟩, ?_⟩
          dsimp only [pp]; simp only [hu2b, ↓reduceIte]; exact Prod.ext hx1.symm rfl
        · refine ⟨u.2 + 8, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp only [pp, g2, g3, g4]
          split_ifs <;> (ext <;> dsimp <;> linarith)
      · by_cases hy1 : u.2 = 1
        · refine ⟨2 - u.1, ⟨by linarith, by linarith⟩, ?_⟩
          have hgt1 : ¬ (2 - u.1 ≤ 1) := by intro h; exact hx1 (by linarith)
          dsimp only [pp, g2]
          split_ifs <;> first | linarith | (ext <;> dsimp <;> linarith)
        · by_cases hxm1 : u.1 = -1
          · refine ⟨4 - u.2, ⟨by linarith, by linarith⟩, ?_⟩
            have hgt3 : ¬ (4 - u.2 ≤ 3) := by intro h; exact hy1 (by linarith)
            dsimp only [pp, g2, g3]
            split_ifs <;> first | linarith | (ext <;> dsimp <;> linarith)
          · have hym1 : u.2 = -1 := by
              rcases max_choice (|u.1|) (|u.2|) with hm | hm
              · rw [hm] at hu
                rcases eq_or_eq_neg_of_abs_eq hu with h | h
                · exact False.elim (hx1 h)
                · exact False.elim (hxm1 h)
              · rw [hm] at hu
                rcases eq_or_eq_neg_of_abs_eq hu with h | h
                · exact False.elim (hy1 h)
                · exact h
            refine ⟨u.1 + 6, ⟨by linarith, by linarith⟩, ?_⟩
            have hgt5 : ¬ (u.1 + 6 ≤ 5) := by intro h; exact hxm1 (by linarith)
            dsimp only [pp, g2, g3, g4]
            split_ifs <;> first | linarith | (ext <;> dsimp <;> linarith)
    · intro m
      fin_cases m
      · refine ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
        · intro r ⟨hr0, hr1⟩
          norm_num at hr0 hr1
          dsimp only [pp]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
        · intro θ ⟨hθ0, hθ1⟩
          norm_num
          dsimp only [pp]; split_ifs <;> (ext <;> simp <;> linarith)
      · refine ⟨1, 1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
        · intro r ⟨hr0, hr1⟩
          norm_num at hr0 hr1
          dsimp only [pp, g2]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
        · intro θ ⟨hθ0, hθ1⟩
          norm_num
          dsimp only [pp, g2]; split_ifs <;> (ext <;> simp <;> linarith)
      · refine ⟨-1, 1, -1, Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
        · intro r ⟨hr0, hr1⟩
          norm_num at hr0 hr1
          dsimp only [pp, g2]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
        · intro θ ⟨hθ0, hθ1⟩
          norm_num
          dsimp only [pp, g2]; split_ifs <;> (ext <;> simp <;> linarith)
      · refine ⟨-1, 1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
        · intro r ⟨hr0, hr1⟩
          norm_num at hr0 hr1
          dsimp only [pp, g2, g3]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
        · intro θ ⟨hθ0, hθ1⟩
          norm_num
          dsimp only [pp, g2, g3]; split_ifs <;> (ext <;> simp <;> linarith)
      · refine ⟨-1, -1, 1, Or.inr rfl, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
        · intro r ⟨hr0, hr1⟩
          norm_num at hr0 hr1
          dsimp only [pp, g2, g3]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
        · intro θ ⟨hθ0, hθ1⟩
          norm_num
          dsimp only [pp, g2, g3]; split_ifs <;> (ext <;> simp <;> linarith)
      · refine ⟨-1, -1, -1, Or.inr rfl, Or.inr rfl, Or.inr rfl, ?_, ?_⟩
        · intro r ⟨hr0, hr1⟩
          norm_num at hr0 hr1
          dsimp only [pp, g2, g3, g4]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
        · intro θ ⟨hθ0, hθ1⟩
          norm_num
          dsimp only [pp, g2, g3, g4]; split_ifs <;> (ext <;> simp <;> linarith)
      · refine ⟨1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_, ?_⟩
        · intro r ⟨hr0, hr1⟩
          norm_num at hr0 hr1
          dsimp only [pp, g2, g3, g4]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
        · intro θ ⟨hθ0, hθ1⟩
          norm_num
          dsimp only [pp, g2, g3, g4]; split_ifs <;> (ext <;> simp <;> linarith)
      · refine ⟨1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
        · intro r ⟨hr0, hr1⟩
          norm_num at hr0 hr1
          dsimp only [pp, g2, g3, g4]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
        · intro θ ⟨hθ0, hθ1⟩
          norm_num
          dsimp only [pp, g2, g3, g4]; split_ifs <;> (ext <;> simp <;> linarith)

  
  intro y₀ hy₀ R₀ hR₀
  obtain ⟨u₀, hu₀, hbu₀⟩ := hy₀
  have hy₀_both : y₀ ∈ O_sup ∩ (M \ interior M) := by
    rw [hBdry_ext]
    exact ⟨u₀, hu₀, hbu₀⟩
  have hy₀_sup : y₀ ∈ O_sup := hy₀_both.1
  have hy₀_M : y₀ ∈ M := hy₀_both.2.1
  have hy₀_not_int : y₀ ∉ interior M := hy₀_both.2.2
  obtain ⟨ε_sup, hε_sup, hBall_sup⟩ := Metric.isOpen_iff.mp hOpen_Osup y₀ hy₀_sup
  let r_sup : ℝ := ε_sup / 3
  have hr_sup_pos : 0 < r_sup := by dsimp only [r_sup]; linarith

  
  obtain ⟨r_cone, q_int, hr_cone_pos, hq_int_bdry, hCone_M⟩ :
      ∃ (r_cone : ℝ) (q_int : R3),
        0 < r_cone ∧
        q_int ∈ plCubeBdry 1 ∧
        ∀ ρ ∈ Set.Ioo (0 : ℝ) r_cone,
          y₀ + ρ • q_int ∈ interior M ∧
          ∀ z ∈ closedCube3 1, z ≠ 0 →
            (y₀ + ρ • z ∈ M ↔ y₀ + ρ • ((bdryCubeNorm z)⁻¹ • z) ∈ M) := by
    have hy₀_part : y₀ ∈ {x : R3 | ∃ H ∈ cells_M, x ∈ polyCellSet H} := by
      rwa [← hPart_M.2.2]
    obtain ⟨H_int, hH_int, hy₀_Hint⟩ := hy₀_part
    obtain ⟨p_int, hp_int⟩ := hPart_M.1 H_int hH_int
    have hSub_Hint : polyCellSet H_int ⊆ M := by
      intro x hx; rw [hPart_M.2.2]; exact ⟨H_int, hH_int, hx⟩
    have hp_int_M : p_int ∈ interior M := interior_mono hSub_Hint hp_int
    have hp_ne : p_int - y₀ ≠ 0 := by
      intro h0
      have heq : p_int = y₀ := sub_eq_zero.mp h0
      rw [heq] at hp_int_M
      exact hy₀_not_int hp_int_M
    let d_int : ℝ := bdryCubeNorm (p_int - y₀)
    have hd_int_pos : 0 < d_int :=
      lt_of_le_of_ne (hNorm_nonneg _)
        (Ne.symm (fun h0 => hp_ne ((hNorm_eq_zero_iff _).mp h0)))
    let q_int : R3 := d_int⁻¹ • (p_int - y₀)
    have hq_int_bdry : q_int ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, hNorm_smul, abs_of_pos (inv_pos.mpr hd_int_pos)]
      exact inv_mul_cancel₀ hd_int_pos.ne'
    let r_cone : ℝ := gapRadius y₀ cells_M.flatten d_int
    have hr_cone_pos : 0 < r_cone := hGap_pos y₀ cells_M.flatten d_int hd_int_pos
    have hr_cone_le : r_cone ≤ d_int := hGap_le_init y₀ cells_M.flatten d_int
    have hCell_char : ∀ H ∈ cells_M, ∀ w : R3, bdryCubeNorm w < r_cone →
        (y₀ + w ∈ polyCellSet H ↔
          (y₀ ∈ polyCellSet H ∧ ∀ p ∈ H, inner ℝ p.1 y₀ = p.2 → inner ℝ p.1 w ≤ 0)) := by
      intro H hH w hw
      constructor
      · intro hmem
        refine ⟨?_, ?_⟩
        · intro p hp
          have hp_flat : p ∈ cells_M.flatten := List.mem_flatten.mpr ⟨H, hH, hp⟩
          by_contra hgt
          have hgt' := hGap_gt_pres y₀ cells_M.flatten d_int hd_int_pos p hp_flat w hw (lt_of_not_ge hgt)
          linarith [hmem p hp]
        · intro p hp heq
          have hle := hmem p hp
          rw [inner_add_right, heq] at hle
          linarith
      · rintro ⟨hy₀H, hAct⟩ p hp
        have hp_flat : p ∈ cells_M.flatten := List.mem_flatten.mpr ⟨H, hH, hp⟩
        rcases lt_or_eq_of_le (hy₀H p hp) with hlt | heq
        · exact le_of_lt (hGap_lt_pres y₀ cells_M.flatten d_int hd_int_pos p hp_flat w hw hlt)
        · rw [inner_add_right, heq]
          linarith [hAct p hp heq]
    refine ⟨r_cone, q_int, hr_cone_pos, hq_int_bdry, ?_⟩
    intro ρ ⟨hρ_pos, hρ_lt⟩
    refine ⟨?_, ?_⟩
    · have hθ_pos : 0 < ρ / d_int := div_pos hρ_pos hd_int_pos
      have hθ_le1 : ρ / d_int ≤ 1 := (div_le_one hd_int_pos).mpr (le_of_lt (lt_of_lt_of_le hρ_lt hr_cone_le))
      have hEq_pt : y₀ + ρ • q_int = y₀ + (ρ / d_int) • (p_int - y₀) := by
        dsimp only [q_int]
        rw [smul_smul, div_eq_mul_inv]
      rw [hEq_pt]
      exact interior_mono hSub_Hint
        ((hConv_cell H_int).add_smul_sub_mem_interior hy₀_Hint hp_int ⟨hθ_pos, hθ_le1⟩)
    · intro z hz hz_ne
      let s : ℝ := bdryCubeNorm z
      have hs_pos : 0 < s :=
        lt_of_le_of_ne (hNorm_nonneg z) (Ne.symm (fun h0 => hz_ne ((hNorm_eq_zero_iff z).mp h0)))
      have hs_le1 : s ≤ 1 := (hCube_iff 1 z).mp hz
      have hw1_lt : bdryCubeNorm (ρ • z) < r_cone := by
        rw [hNorm_smul, abs_of_pos hρ_pos]
        calc ρ * s ≤ ρ * 1 := mul_le_mul_of_nonneg_left hs_le1 (le_of_lt hρ_pos)
          _ < r_cone := by linarith
      have hw2_lt : bdryCubeNorm (ρ • (s⁻¹ • z)) < r_cone := by
        rw [smul_smul, hNorm_smul, abs_of_pos (mul_pos hρ_pos (inv_pos.mpr hs_pos))]
        change (ρ * s⁻¹) * s < r_cone
        rw [mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
        exact hρ_lt
      have hCell_eq : ∀ H ∈ cells_M,
          y₀ + ρ • z ∈ polyCellSet H ↔ y₀ + ρ • (s⁻¹ • z) ∈ polyCellSet H := by
        intro H hH
        rw [hCell_char H hH _ hw1_lt, hCell_char H hH _ hw2_lt]
        refine and_congr_right fun _ => forall₂_congr fun p _ => imp_congr_right fun _ => ?_
        rw [smul_smul, inner_smul_right, inner_smul_right]
        have hc1 : 0 < ρ := hρ_pos
        have hc2 : 0 < ρ * s⁻¹ := mul_pos hρ_pos (inv_pos.mpr hs_pos)
        exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc2) (nonpos_of_mul_nonpos_right h hc1),
          fun h => mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc1) (nonpos_of_mul_nonpos_right h hc2)⟩
      rw [hPart_M.2.2]
      exact ⟨fun ⟨H, hH, hmem⟩ => ⟨H, hH, (hCell_eq H hH).mp hmem⟩,
        fun ⟨H, hH, hmem⟩ => ⟨H, hH, (hCell_eq H hH).mpr hmem⟩⟩

  
  obtain ⟨hCont_ext, cells_ext, hPart_ext, hAff_ext⟩ := hPA_ext
  let r_u : ℝ := gapRadius u₀ cells_ext.flatten 1
  have hr_u_pos : 0 < r_u := hGap_pos u₀ cells_ext.flatten 1 (by norm_num)
  have hRay_bext : ∀ u ∈ plTorusShell (1 / 2) (5 / 8), bdryCubeNorm (u - u₀) < r_u →
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, b_ext (u₀ + lam • (u - u₀)) - y₀ = lam • (b_ext u - y₀) := by
    intro u hu hnorm lam ⟨hlam0, hlam1⟩
    have hu_part : u ∈ {x : R3 | ∃ H ∈ cells_ext, x ∈ polyCellSet H} := by
      rwa [← hPart_ext.2.2]
    obtain ⟨H, hH, huH⟩ := hu_part
    have hu₀H : u₀ ∈ polyCellSet H := by
      intro p hp
      have hp_flat : p ∈ cells_ext.flatten := List.mem_flatten.mpr ⟨H, hH, hp⟩
      by_contra hgt
      have hgt' := hGap_gt_pres u₀ cells_ext.flatten 1 (by norm_num) p hp_flat (u - u₀) hnorm (lt_of_not_ge hgt)
      rw [add_sub_cancel] at hgt'
      linarith [huH p hp]
    have hseg_pt : u₀ + lam • (u - u₀) = (1 - lam) • u₀ + lam • u := by
      ext i; simp; ring
    have hlamH : u₀ + lam • (u - u₀) ∈ polyCellSet H := by
      rw [hseg_pt]
      exact hConv_cell H hu₀H huH (by linarith) hlam0 (by ring)
    obtain ⟨A_H, hEq_H⟩ := hAff_ext H hH
    have hAff_line : A_H ((1 - lam) • u₀ + lam • u) = (1 - lam) • A_H u₀ + lam • A_H u := by
      rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    rw [hEq_H hlamH, hseg_pt, hAff_line, ← hEq_H hu₀H, ← hEq_H huH, hbu₀]
    ext i; simp; ring

  
  obtain ⟨δ₁, γ_u, u_ext, W_open, hδ₁_pos, hCont_γu,
      hγ_zero, hγ_bdry, hγ_norm, hγ_ray, hγ_sector, hγ_inj,
      hu_ext_shell, hu_ext_norm,
      hOpen_W, hu₀_W, hW_cone⟩ :
      ∃ (δ₁ : ℝ) (γ_u : ℝ × ℝ → R3) (u_ext : R3) (W_open : Set R3),
        0 < δ₁ ∧
        Continuous γ_u ∧
        γ_u (0, 0) = u₀ ∧
        (∀ w : ℝ × ℝ, |w.1| ≤ δ₁ → |w.2| ≤ δ₁ → γ_u w ∈ plTorusBdry (1 / 2)) ∧
        (∀ w : ℝ × ℝ, |w.1| ≤ δ₁ → |w.2| ≤ δ₁ → bdryCubeNorm (γ_u w - u₀) < r_u) ∧
        (∀ w : ℝ × ℝ, |w.1| ≤ δ₁ → |w.2| ≤ δ₁ → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          γ_u (lam • w) = u₀ + lam • (γ_u w - u₀)) ∧
        (∀ s₀ s₁ s_dom : ℝ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s_dom = 1 ∨ s_dom = -1) →
          ∀ w₁ w₂ : ℝ × ℝ,
            (|w₁.1| ≤ δ₁ ∧ |w₁.2| ≤ δ₁ ∧ 0 ≤ s₀ * w₁.1 ∧ 0 ≤ s₁ * w₁.2 ∧
              0 ≤ s_dom * (s₀ * w₁.1 - s₁ * w₁.2)) →
            (|w₂.1| ≤ δ₁ ∧ |w₂.2| ≤ δ₁ ∧ 0 ≤ s₀ * w₂.1 ∧ 0 ≤ s₁ * w₂.2 ∧
              0 ≤ s_dom * (s₀ * w₂.1 - s₁ * w₂.2)) →
            ∀ θ ∈ Set.Icc (0 : ℝ) 1,
              γ_u ((1 - θ) • w₁ + θ • w₂) = (1 - θ) • γ_u w₁ + θ • γ_u w₂) ∧
        Function.Injective γ_u ∧
        (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
          u₀ + lam • (u_ext - u₀) ∈ plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2)) ∧
        bdryCubeNorm (u_ext - u₀) < r_u ∧
        IsOpen W_open ∧
        u₀ ∈ W_open ∧
        (∀ u ∈ plTorusBdry (1 / 2) ∩ W_open, u ≠ u₀ →
          ∃ w_rim : ℝ × ℝ, max (|w_rim.1|) (|w_rim.2|) = δ₁ ∧
            ∃ lam ∈ Set.Ioo (0 : ℝ) 1, u = u₀ + lam • (γ_u w_rim - u₀)) := by
    let sgnOf : ℝ → ℝ := fun c => if 0 ≤ c then 1 else -1
    have hSgn_cases : ∀ c : ℝ, sgnOf c = 1 ∨ sgnOf c = -1 := by
      intro c; dsimp only [sgnOf]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hSgn_sq : ∀ c : ℝ, sgnOf c * sgnOf c = 1 := by
      intro c; rcases hSgn_cases c with h | h <;> rw [h] <;> norm_num
    have hSgn_abs : ∀ c : ℝ, |sgnOf c| = 1 := by
      intro c; rcases hSgn_cases c with h | h <;> rw [h] <;> norm_num
    have hSgn_self : ∀ c : ℝ, sgnOf c * c = |c| := by
      intro c; dsimp only [sgnOf]; split_ifs with hc
      · rw [one_mul, abs_of_nonneg hc]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hc)]
    have hSignAbs : ∀ c x : ℝ, |x - c| ≤ |c| → |x| = sgnOf c * x := by
      intro c x h
      dsimp only [sgnOf]; split_ifs with hc
      · rw [abs_of_nonneg hc] at h
        rw [one_mul, abs_of_nonneg (by linarith [(abs_le.mp h).1])]
      · rw [abs_of_neg (lt_of_not_ge hc)] at h
        rw [neg_one_mul, abs_of_nonpos (by linarith [(abs_le.mp h).2])]
    let M_xy : R3 → ℝ := fun v => max (|v 0|) (|v 1|)
    have hMLip : ∀ a b : R3, |M_xy a - M_xy b| ≤ bdryCubeNorm (a - b) := by
      intro a b
      calc |M_xy a - M_xy b|
          ≤ max (|(|a 0| - |b 0|)|) (|(|a 1| - |b 1|)|) := hMaxLip _ _ _ _
        _ ≤ max (|a 0 - b 0|) (|a 1 - b 1|) :=
          max_le_max (abs_abs_sub_abs_le_abs_sub _ _) (abs_abs_sub_abs_le_abs_sub _ _)
        _ ≤ bdryCubeNorm (a - b) :=
          max_le (hCoord_le_norm (a - b) 0) (hCoord_le_norm (a - b) 1)
    have hDistLip : ∀ a b : R3, |plTorusDist a - plTorusDist b| ≤ bdryCubeNorm (a - b) := by
      intro a b
      calc |plTorusDist a - plTorusDist b|
          ≤ max (|(|M_xy a - 2| - |M_xy b - 2|)|) (|(|a 2| - |b 2|)|) := hMaxLip _ _ _ _
        _ ≤ max (|M_xy a - M_xy b|) (|a 2 - b 2|) := by
          refine max_le_max ?_ (abs_abs_sub_abs_le_abs_sub _ _)
          have hsub : (M_xy a - 2) - (M_xy b - 2) = M_xy a - M_xy b := by ring
          simpa only [hsub] using abs_abs_sub_abs_le_abs_sub (M_xy a - 2) (M_xy b - 2)
        _ ≤ bdryCubeNorm (a - b) :=
          max_le (hMLip a b) (hCoord_le_norm (a - b) 2)
    let M₀ : ℝ := M_xy u₀
    have hu₀_eq : max (|M₀ - 2|) (|u₀ 2|) = 1 / 2 := hu₀
    have hM₀_le : |M₀ - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) (le_of_eq hu₀_eq)
    have hu₀2_le : |u₀ 2| ≤ 1 / 2 := le_trans (le_max_right _ _) (le_of_eq hu₀_eq)
    let σ₀ : ℝ := sgnOf (u₀ 0)
    let σ₁ : ℝ := sgnOf (u₀ 1)
    let τ_z : ℝ := sgnOf (u₀ 2)
    let τ_M : ℝ := sgnOf (M₀ - 2)
    let ξ : R3 := BraidClosure.mkR3 (τ_M * σ₀) (τ_M * σ₁) τ_z
    have hξ0 : ξ 0 = τ_M * σ₀ := by simp [ξ, BraidClosure.mkR3]
    have hξ1 : ξ 1 = τ_M * σ₁ := by simp [ξ, BraidClosure.mkR3]
    have hξ2 : ξ 2 = τ_z := by simp [ξ, BraidClosure.mkR3]
    have hξ_abs : ∀ i : Fin 3, |ξ i| = 1 := by
      intro i
      fin_cases i
      · change |ξ 0| = 1; rw [hξ0, abs_mul, hSgn_abs, hSgn_abs, mul_one]
      · change |ξ 1| = 1; rw [hξ1, abs_mul, hSgn_abs, hSgn_abs, mul_one]
      · change |ξ 2| = 1; rw [hξ2, hSgn_abs]
    let d_a : ℝ := 1 / 8
    let d_b : ℝ := if |M₀ - 2| < 1 / 2 then min d_a ((1 / 2 - |M₀ - 2|) / 4) else d_a
    let d_c : ℝ := if |u₀ 0| < M₀ then min d_b ((M₀ - |u₀ 0|) / 4) else d_b
    let d_d : ℝ := if |u₀ 1| < M₀ then min d_c ((M₀ - |u₀ 1|) / 4) else d_c
    let δ₀ : ℝ := if |u₀ 2| < 1 / 2 then min d_d ((1 / 2 - |u₀ 2|) / 4) else d_d
    have hd_b_pos : 0 < d_b := by dsimp only [d_b, d_a]; split_ifs <;> [exact lt_min (by norm_num) (by linarith); norm_num]
    have hd_c_pos : 0 < d_c := by dsimp only [d_c]; split_ifs <;> [exact lt_min hd_b_pos (by linarith); exact hd_b_pos]
    have hd_d_pos : 0 < d_d := by dsimp only [d_d]; split_ifs <;> [exact lt_min hd_c_pos (by linarith); exact hd_c_pos]
    have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; split_ifs <;> [exact lt_min hd_d_pos (by linarith); exact hd_d_pos]
    have hδ₀_le_d : δ₀ ≤ d_d := by dsimp only [δ₀]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have hd_d_le_c : d_d ≤ d_c := by dsimp only [d_d]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have hd_c_le_b : d_c ≤ d_b := by dsimp only [d_c]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have hd_b_le_a : d_b ≤ 1 / 8 := by dsimp only [d_b, d_a]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have hδ₀_le18 : δ₀ ≤ 1 / 8 := le_trans hδ₀_le_d (le_trans hd_d_le_c (le_trans hd_c_le_b hd_b_le_a))
    have hGap_M : |M₀ - 2| < 1 / 2 → 4 * δ₀ ≤ 1 / 2 - |M₀ - 2| := by
      intro h; have h1 : d_b ≤ (1 / 2 - |M₀ - 2|) / 4 := by dsimp only [d_b]; simp only [h, ↓reduceIte]; exact min_le_right _ _
      linarith [le_trans hδ₀_le_d (le_trans hd_d_le_c hd_c_le_b)]
    have hGap_0 : |u₀ 0| < M₀ → 4 * δ₀ ≤ M₀ - |u₀ 0| := by
      intro h; have h1 : d_c ≤ (M₀ - |u₀ 0|) / 4 := by dsimp only [d_c]; simp only [h, ↓reduceIte]; exact min_le_right _ _
      linarith [le_trans hδ₀_le_d hd_d_le_c]
    have hGap_1 : |u₀ 1| < M₀ → 4 * δ₀ ≤ M₀ - |u₀ 1| := by
      intro h; have h1 : d_d ≤ (M₀ - |u₀ 1|) / 4 := by dsimp only [d_d]; simp only [h, ↓reduceIte]; exact min_le_right _ _
      linarith [hδ₀_le_d]
    have hGap_2 : |u₀ 2| < 1 / 2 → 4 * δ₀ ≤ 1 / 2 - |u₀ 2| := by
      intro h; have h1 : δ₀ ≤ (1 / 2 - |u₀ 2|) / 4 := by dsimp only [δ₀]; simp only [h, ↓reduceIte]; exact min_le_right _ _
      linarith
    
    have hShift : ∀ u : R3, bdryCubeNorm (u - u₀) ≤ δ₀ → ∀ s : ℝ, |s| ≤ δ₀ →
        plTorusDist (u + s • ξ) = plTorusDist u + s := by
      intro u hu_norm s hs_abs
      let us : R3 := u + s • ξ
      have hus_coord : ∀ i : Fin 3, |us i - u₀ i| ≤ 2 * δ₀ := by
        intro i
        have hi : |u i - u₀ i| ≤ δ₀ := le_trans (hSubCoord_le u u₀ i) hu_norm
        have hxi : |(s • ξ) i| = |s| := by change |s * ξ i| = |s|; rw [abs_mul, hξ_abs i, mul_one]
        have htri : |us i - u₀ i| ≤ |u i - u₀ i| + |(s • ξ) i| := by
          have heq : us i - u₀ i = (u i - u₀ i) + (s • ξ) i := by dsimp only [us]; simp; ring
          rw [heq]; exact abs_add_le _ _
        linarith
      have hus_norm : bdryCubeNorm (us - u₀) ≤ 2 * δ₀ :=
        max_le (max_le (hus_coord 0) (hus_coord 1)) (hus_coord 2)
      have hSubZ : |u₀ 2| = 1 / 2 → |us 2| = |u 2| + s ∧ 1 / 2 - 2 * δ₀ ≤ |us 2| ∧ 1 / 2 - 2 * δ₀ ≤ |u 2| := by
        intro hz12
        have h1 : |us 2| = τ_z * us 2 := hSignAbs (u₀ 2) (us 2) (by linarith [hus_coord 2])
        have h2 : |u 2| = τ_z * u 2 := hSignAbs (u₀ 2) (u 2) (by linarith [le_trans (hSubCoord_le u u₀ 2) hu_norm])
        have h3 : τ_z * us 2 = τ_z * u 2 + s := by
          change τ_z * (u 2 + s * ξ 2) = τ_z * u 2 + s
          rw [hξ2]
          calc τ_z * (u 2 + s * τ_z) = τ_z * u 2 + s * (τ_z * τ_z) := by ring
            _ = τ_z * u 2 + s := by rw [hSgn_sq (u₀ 2), mul_one]
        have h4 : 1 / 2 - 2 * δ₀ ≤ |us 2| := by
          have := abs_sub_abs_le_abs_sub (u₀ 2) (us 2)
          rw [abs_sub_comm] at this
          linarith [hus_coord 2]
        have h5 : 1 / 2 - 2 * δ₀ ≤ |u 2| := by
          have := abs_sub_abs_le_abs_sub (u₀ 2) (u 2)
          rw [abs_sub_comm] at this
          linarith [le_trans (hSubCoord_le u u₀ 2) hu_norm]
        exact ⟨by linarith, h4, h5⟩
      rcases lt_or_eq_of_le hM₀_le with hM_lt | hM_eq
      · have hz12 : |u₀ 2| = 1 / 2 := by
          rcases max_choice (|M₀ - 2|) (|u₀ 2|) with hm | hm <;> linarith [hu₀_eq]
        obtain ⟨hz_sh, hzus_lo, hzu_lo⟩ := hSubZ hz12
        have hgap := hGap_M hM_lt
        have hMus_le : |M_xy us - 2| ≤ |us 2| := by
          have hlip := hMLip us u₀
          have htri : |M_xy us - 2| ≤ |M₀ - 2| + |M_xy us - M₀| := by
            have heq : M_xy us - 2 = (M₀ - 2) + (M_xy us - M₀) := by ring
            rw [heq]; exact abs_add_le _ _
          linarith
        have hMu_le : |M_xy u - 2| ≤ |u 2| := by
          have hlip := hMLip u u₀
          have htri : |M_xy u - 2| ≤ |M₀ - 2| + |M_xy u - M₀| := by
            have heq : M_xy u - 2 = (M₀ - 2) + (M_xy u - M₀) := by ring
            rw [heq]; exact abs_add_le _ _
          linarith
        dsimp only [plTorusDist]
        change max (|M_xy us - 2|) (|us 2|) = max (|M_xy u - 2|) (|u 2|) + s
        rw [max_eq_right hMus_le, max_eq_right hMu_le, hz_sh]
      · have hM₀_ge : 3 / 2 ≤ M₀ := by linarith [(abs_le.mp (le_of_eq hM_eq)).1]
        have hCoord0 : |u₀ 0| = M₀ → |us 0| = |u 0| + τ_M * s ∧ M₀ - 2 * δ₀ ≤ |us 0| ∧ M₀ - 2 * δ₀ ≤ |u 0| := by
          intro h0eq
          have h1 : |us 0| = σ₀ * us 0 := hSignAbs (u₀ 0) (us 0) (by linarith [hus_coord 0])
          have h2 : |u 0| = σ₀ * u 0 := hSignAbs (u₀ 0) (u 0) (by linarith [le_trans (hSubCoord_le u u₀ 0) hu_norm])
          have h3 : σ₀ * us 0 = σ₀ * u 0 + τ_M * s := by
            change σ₀ * (u 0 + s * ξ 0) = σ₀ * u 0 + τ_M * s
            rw [hξ0]
            calc σ₀ * (u 0 + s * (τ_M * σ₀)) = σ₀ * u 0 + τ_M * s * (σ₀ * σ₀) := by ring
              _ = σ₀ * u 0 + τ_M * s := by rw [hSgn_sq (u₀ 0), mul_one]
          have h4 : M₀ - 2 * δ₀ ≤ |us 0| := by
            have := abs_sub_abs_le_abs_sub (u₀ 0) (us 0); rw [abs_sub_comm] at this; linarith [hus_coord 0]
          have h5 : M₀ - 2 * δ₀ ≤ |u 0| := by
            have := abs_sub_abs_le_abs_sub (u₀ 0) (u 0); rw [abs_sub_comm] at this
            linarith [le_trans (hSubCoord_le u u₀ 0) hu_norm]
          exact ⟨by linarith, h4, h5⟩
        have hCoord1 : |u₀ 1| = M₀ → |us 1| = |u 1| + τ_M * s ∧ M₀ - 2 * δ₀ ≤ |us 1| ∧ M₀ - 2 * δ₀ ≤ |u 1| := by
          intro h1eq
          have h1 : |us 1| = σ₁ * us 1 := hSignAbs (u₀ 1) (us 1) (by linarith [hus_coord 1])
          have h2 : |u 1| = σ₁ * u 1 := hSignAbs (u₀ 1) (u 1) (by linarith [le_trans (hSubCoord_le u u₀ 1) hu_norm])
          have h3 : σ₁ * us 1 = σ₁ * u 1 + τ_M * s := by
            change σ₁ * (u 1 + s * ξ 1) = σ₁ * u 1 + τ_M * s
            rw [hξ1]
            calc σ₁ * (u 1 + s * (τ_M * σ₁)) = σ₁ * u 1 + τ_M * s * (σ₁ * σ₁) := by ring
              _ = σ₁ * u 1 + τ_M * s := by rw [hSgn_sq (u₀ 1), mul_one]
          have h4 : M₀ - 2 * δ₀ ≤ |us 1| := by
            have := abs_sub_abs_le_abs_sub (u₀ 1) (us 1); rw [abs_sub_comm] at this; linarith [hus_coord 1]
          have h5 : M₀ - 2 * δ₀ ≤ |u 1| := by
            have := abs_sub_abs_le_abs_sub (u₀ 1) (u 1); rw [abs_sub_comm] at this
            linarith [le_trans (hSubCoord_le u u₀ 1) hu_norm]
          exact ⟨by linarith, h4, h5⟩
        have hM_sh : M_xy us = M_xy u + τ_M * s := by
          rcases lt_or_eq_of_le (le_max_left (|u₀ 0|) (|u₀ 1|) : |u₀ 0| ≤ M₀) with h0lt | h0eq
          · have h1eq : |u₀ 1| = M₀ := by
              rcases max_choice (|u₀ 0|) (|u₀ 1|) with hm | hm <;> linarith [show M₀ = max (|u₀ 0|) (|u₀ 1|) from rfl]
            obtain ⟨hsh1, hlo1_us, hlo1_u⟩ := hCoord1 h1eq
            have hg0 := hGap_0 h0lt
            have hus0_le : |us 0| ≤ |us 1| := by
              have htri : |us 0| ≤ |u₀ 0| + |us 0 - u₀ 0| := by
                simpa only [add_sub_cancel] using abs_add_le (u₀ 0) (us 0 - u₀ 0)
              linarith [hus_coord 0]
            have hu0_le : |u 0| ≤ |u 1| := by
              have htri : |u 0| ≤ |u₀ 0| + |u 0 - u₀ 0| := by
                simpa only [add_sub_cancel] using abs_add_le (u₀ 0) (u 0 - u₀ 0)
              linarith [le_trans (hSubCoord_le u u₀ 0) hu_norm]
            dsimp only [M_xy]
            rw [max_eq_right hus0_le, max_eq_right hu0_le, hsh1]
          · rcases lt_or_eq_of_le (le_max_right (|u₀ 0|) (|u₀ 1|) : |u₀ 1| ≤ M₀) with h1lt | h1eq
            · obtain ⟨hsh0, hlo0_us, hlo0_u⟩ := hCoord0 h0eq
              have hg1 := hGap_1 h1lt
              have hus1_le : |us 1| ≤ |us 0| := by
                have htri : |us 1| ≤ |u₀ 1| + |us 1 - u₀ 1| := by
                  simpa only [add_sub_cancel] using abs_add_le (u₀ 1) (us 1 - u₀ 1)
                linarith [hus_coord 1]
              have hu1_le : |u 1| ≤ |u 0| := by
                have htri : |u 1| ≤ |u₀ 1| + |u 1 - u₀ 1| := by
                  simpa only [add_sub_cancel] using abs_add_le (u₀ 1) (u 1 - u₀ 1)
                linarith [le_trans (hSubCoord_le u u₀ 1) hu_norm]
              dsimp only [M_xy]
              rw [max_eq_left hus1_le, max_eq_left hu1_le, hsh0]
            · obtain ⟨hsh0, _, _⟩ := hCoord0 h0eq
              obtain ⟨hsh1, _, _⟩ := hCoord1 h1eq
              dsimp only [M_xy]
              rw [hsh0, hsh1]
              rcases max_choice (|u 0|) (|u 1|) with hm | hm
              · have hle : |u 1| ≤ |u 0| := by
                  have := le_max_right (|u 0|) (|u 1|); linarith
                rw [hm, max_eq_left (by linarith)]
              · have hle : |u 0| ≤ |u 1| := by
                  have := le_max_left (|u 0|) (|u 1|); linarith
                rw [hm, max_eq_right (by linarith)]
        have hM2_sh : |M_xy us - 2| = |M_xy u - 2| + s ∧ 1 / 2 - 2 * δ₀ ≤ |M_xy us - 2| ∧ 1 / 2 - 2 * δ₀ ≤ |M_xy u - 2| := by
          have hlip_us : |(M_xy us - 2) - (M₀ - 2)| ≤ 2 * δ₀ := by
            have heq : (M_xy us - 2) - (M₀ - 2) = M_xy us - M₀ := by ring
            rw [heq]; exact le_trans (hMLip us u₀) hus_norm
          have hlip_u : |(M_xy u - 2) - (M₀ - 2)| ≤ δ₀ := by
            have heq : (M_xy u - 2) - (M₀ - 2) = M_xy u - M₀ := by ring
            rw [heq]; exact le_trans (hMLip u u₀) hu_norm
          have h1 : |M_xy us - 2| = τ_M * (M_xy us - 2) := hSignAbs (M₀ - 2) (M_xy us - 2) (by linarith)
          have h2 : |M_xy u - 2| = τ_M * (M_xy u - 2) := hSignAbs (M₀ - 2) (M_xy u - 2) (by linarith)
          have h3 : τ_M * (M_xy us - 2) = τ_M * (M_xy u - 2) + s := by
            rw [hM_sh]
            calc τ_M * (M_xy u + τ_M * s - 2) = τ_M * (M_xy u - 2) + s * (τ_M * τ_M) := by ring
              _ = τ_M * (M_xy u - 2) + s := by rw [hSgn_sq (M₀ - 2), mul_one]
          have h4 : 1 / 2 - 2 * δ₀ ≤ |M_xy us - 2| := by
            have := abs_sub_abs_le_abs_sub (M₀ - 2) (M_xy us - 2)
            rw [abs_sub_comm (M₀ - 2) (M_xy us - 2)] at this; linarith
          have h5 : 1 / 2 - 2 * δ₀ ≤ |M_xy u - 2| := by
            have := abs_sub_abs_le_abs_sub (M₀ - 2) (M_xy u - 2)
            rw [abs_sub_comm (M₀ - 2) (M_xy u - 2)] at this; linarith
          exact ⟨by linarith, h4, h5⟩
        rcases lt_or_eq_of_le hu₀2_le with hz_lt | hz_eq
        · have hg2 := hGap_2 hz_lt
          have hzus_le : |us 2| ≤ |M_xy us - 2| := by
            have htri : |us 2| ≤ |u₀ 2| + |us 2 - u₀ 2| := by
              simpa only [add_sub_cancel] using abs_add_le (u₀ 2) (us 2 - u₀ 2)
            linarith [hus_coord 2, hM2_sh.2.1]
          have hzu_le : |u 2| ≤ |M_xy u - 2| := by
            have htri : |u 2| ≤ |u₀ 2| + |u 2 - u₀ 2| := by
              simpa only [add_sub_cancel] using abs_add_le (u₀ 2) (u 2 - u₀ 2)
            linarith [le_trans (hSubCoord_le u u₀ 2) hu_norm, hM2_sh.2.2]
          dsimp only [plTorusDist]
          change max (|M_xy us - 2|) (|us 2|) = max (|M_xy u - 2|) (|u 2|) + s
          rw [max_eq_left hzus_le, max_eq_left hzu_le, hM2_sh.1]
        · obtain ⟨hz_sh, _, _⟩ := hSubZ hz_eq
          dsimp only [plTorusDist]
          change max (|M_xy us - 2|) (|us 2|) = max (|M_xy u - 2|) (|u 2|) + s
          rw [hM2_sh.1, hz_sh]
          rcases max_choice (|M_xy u - 2|) (|u 2|) with hm | hm
          · have hle := le_max_right (|M_xy u - 2|) (|u 2|); rw [hm, max_eq_left (by linarith)]
          · have hle := le_max_left (|M_xy u - 2|) (|u 2|); rw [hm, max_eq_right (by linarith)]
    
    let δ₁ : ℝ := min (δ₀ / 4) (r_u / 4)
    have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by linarith)
    have h4δ₁_δ₀ : 4 * δ₁ ≤ δ₀ := by linarith [min_le_left (δ₀ / 4) (r_u / 4)]
    have h4δ₁_ru : 4 * δ₁ ≤ r_u := by linarith [min_le_right (δ₀ / 4) (r_u / 4)]
    let u_base : ℝ × ℝ → R3 := fun w => u₀ + BraidClosure.mkR3 w.1 w.2 0
    let h_sh : ℝ × ℝ → ℝ := fun w => 1 / 2 - plTorusDist (u_base w)
    let γ_u : ℝ × ℝ → R3 := fun w => u_base w + h_sh w • ξ
    let u_ext : R3 := u₀ + δ₁ • ξ
    have hCont_ubase : Continuous u_base :=
      continuous_const.add (hCont_mkR3 continuous_fst continuous_snd continuous_const)
    have hCont_hsh : Continuous h_sh := continuous_const.sub (hCont_torusDist.comp hCont_ubase)
    have hCont_γu : Continuous γ_u := hCont_ubase.add (hCont_hsh.smul continuous_const)
    have hubase_coords : ∀ w : ℝ × ℝ,
        (u_base w) 0 = u₀ 0 + w.1 ∧ (u_base w) 1 = u₀ 1 + w.2 ∧ (u_base w) 2 = u₀ 2 := by
      intro w; simp [u_base, BraidClosure.mkR3]
    have hubase_norm : ∀ w : ℝ × ℝ, bdryCubeNorm (u_base w - u₀) = max (|w.1|) (|w.2|) := by
      intro w
      have hsub : u_base w - u₀ = BraidClosure.mkR3 w.1 w.2 0 := add_sub_cancel_left _ _
      rw [hsub]
      dsimp only [bdryCubeNorm]
      simp [BraidClosure.mkR3]
    have hu₀_dist : plTorusDist u₀ = 1 / 2 := hu₀
    have hhsh_abs : ∀ w : ℝ × ℝ, |h_sh w| ≤ max (|w.1|) (|w.2|) := by
      intro w
      have heq : h_sh w = plTorusDist u₀ - plTorusDist (u_base w) := by
        dsimp only [h_sh]; rw [hu₀_dist]
      rw [heq, abs_sub_comm, ← hubase_norm w]
      exact hDistLip (u_base w) u₀
    have hγ_zero : γ_u (0, 0) = u₀ := by
      have hub0 : u_base (0, 0) = u₀ := by ext i; fin_cases i <;> simp [u_base, BraidClosure.mkR3]
      have hh0 : h_sh (0, 0) = 0 := by dsimp only [h_sh]; rw [hub0, hu₀_dist]; ring
      dsimp only [γ_u]; rw [hub0, hh0, zero_smul, add_zero]
    have hγ_bdry : ∀ w : ℝ × ℝ, |w.1| ≤ δ₁ → |w.2| ≤ δ₁ → γ_u w ∈ plTorusBdry (1 / 2) := by
      intro w hw1 hw2
      have hbn : bdryCubeNorm (u_base w - u₀) ≤ δ₀ := by
        rw [hubase_norm]; exact le_trans (max_le hw1 hw2) (by linarith)
      have hha : |h_sh w| ≤ δ₀ := le_trans (hhsh_abs w) (le_trans (max_le hw1 hw2) (by linarith))
      change plTorusDist (u_base w + h_sh w • ξ) = 1 / 2
      rw [hShift (u_base w) hbn (h_sh w) hha]
      dsimp only [h_sh]; ring
    have hγ_norm : ∀ w : ℝ × ℝ, |w.1| ≤ δ₁ → |w.2| ≤ δ₁ → bdryCubeNorm (γ_u w - u₀) < r_u := by
      intro w hw1 hw2
      have hha : |h_sh w| ≤ δ₁ := le_trans (hhsh_abs w) (max_le hw1 hw2)
      have hc : ∀ i : Fin 3, |(γ_u w - u₀) i| ≤ 2 * δ₁ := by
        intro i
        have heq : (γ_u w - u₀) i = (BraidClosure.mkR3 w.1 w.2 0) i + h_sh w * ξ i := by
          dsimp only [γ_u, u_base]; simp; ring
        rw [heq]
        have htri := abs_add_le ((BraidClosure.mkR3 w.1 w.2 0) i) (h_sh w * ξ i)
        rw [abs_mul, hξ_abs i, mul_one] at htri
        fin_cases i <;> (simp [BraidClosure.mkR3] at htri ⊢; linarith)
      calc bdryCubeNorm (γ_u w - u₀)
          ≤ 2 * δ₁ := max_le (max_le (hc 0) (hc 1)) (hc 2)
        _ < r_u := by linarith
    
    let ℓ_xy : ℝ × ℝ → ℝ := fun w =>
      if |u₀ 1| < M₀ then σ₀ * w.1
      else if |u₀ 0| < M₀ then σ₁ * w.2
      else max (σ₀ * w.1) (σ₁ * w.2)
    have hhsh_formula : ∀ w : ℝ × ℝ, |w.1| ≤ δ₀ → |w.2| ≤ δ₀ →
        h_sh w =
          if |M₀ - 2| < 1 / 2 then 0
          else if |u₀ 2| < 1 / 2 then -(τ_M * ℓ_xy w)
          else -max (τ_M * ℓ_xy w) 0 := by
      intro w hw1 hw2
      obtain ⟨hub0, hub1, hub2⟩ := hubase_coords w
      have hbn : bdryCubeNorm (u_base w - u₀) ≤ δ₀ := by rw [hubase_norm]; exact max_le hw1 hw2
      split_ifs with hMlt hzlt
      · have hz12 : |u₀ 2| = 1 / 2 := by
          rcases max_choice (|M₀ - 2|) (|u₀ 2|) with hm | hm <;> linarith [hu₀_eq]
        have hgap := hGap_M hMlt
        have hMub_le : |M_xy (u_base w) - 2| ≤ |(u_base w) 2| := by
          have hlip := le_trans (hMLip (u_base w) u₀) hbn
          have htri : |M_xy (u_base w) - 2| ≤ |M₀ - 2| + |M_xy (u_base w) - M₀| := by
            have heq : M_xy (u_base w) - 2 = (M₀ - 2) + (M_xy (u_base w) - M₀) := by ring
            rw [heq]; exact abs_add_le _ _
          rw [hub2, hz12]; linarith
        dsimp only [h_sh, plTorusDist]
        change 1 / 2 - max (|M_xy (u_base w) - 2|) (|(u_base w) 2|) = 0
        rw [max_eq_right hMub_le, hub2, hz12]; ring
      · have hMeq : |M₀ - 2| = 1 / 2 := le_antisymm hM₀_le (not_lt.mp hMlt)
        have hM₀_ge : 3 / 2 ≤ M₀ := by linarith [(abs_le.mp (le_of_eq hMeq)).1]
        have hMub_eq : M_xy (u_base w) = M₀ + ℓ_xy w := by
          dsimp only [ℓ_xy]
          split_ifs with h1lt h0lt
          · have h0eq : |u₀ 0| = M₀ := by
              rcases max_choice (|u₀ 0|) (|u₀ 1|) with hm | hm <;> linarith [show M₀ = max (|u₀ 0|) (|u₀ 1|) from rfl]
            have h0abs : |(u_base w) 0| = M₀ + σ₀ * w.1 := by
              rw [hSignAbs (u₀ 0) ((u_base w) 0) (by rw [hub0, add_sub_cancel_left]; linarith), hub0, mul_add, hSgn_self, h0eq]
            have h1le : |(u_base w) 1| ≤ |(u_base w) 0| := by
              have hg1 := hGap_1 h1lt
              have htri : |(u_base w) 1| ≤ |u₀ 1| + |w.2| := by rw [hub1]; exact abs_add_le _ _
              have hw0_lo : -δ₀ ≤ σ₀ * w.1 := by
                have : |σ₀ * w.1| ≤ δ₀ := by rw [abs_mul, hSgn_abs, one_mul]; exact hw1
                linarith [(abs_le.mp this).1]
              linarith
            dsimp only [M_xy]; rw [max_eq_left h1le, h0abs]
          · have h1eq : |u₀ 1| = M₀ := le_antisymm (le_max_right _ _) (not_lt.mp h1lt)
            have h1abs : |(u_base w) 1| = M₀ + σ₁ * w.2 := by
              rw [hSignAbs (u₀ 1) ((u_base w) 1) (by rw [hub1, add_sub_cancel_left]; linarith), hub1, mul_add, hSgn_self, h1eq]
            have h0le : |(u_base w) 0| ≤ |(u_base w) 1| := by
              have hg0 := hGap_0 h0lt
              have htri : |(u_base w) 0| ≤ |u₀ 0| + |w.1| := by rw [hub0]; exact abs_add_le _ _
              have hw1_lo : -δ₀ ≤ σ₁ * w.2 := by
                have : |σ₁ * w.2| ≤ δ₀ := by rw [abs_mul, hSgn_abs, one_mul]; exact hw2
                linarith [(abs_le.mp this).1]
              linarith
            dsimp only [M_xy]; rw [max_eq_right h0le, h1abs]
          · have h0eq : |u₀ 0| = M₀ := le_antisymm (le_max_left _ _) (not_lt.mp h0lt)
            have h1eq : |u₀ 1| = M₀ := le_antisymm (le_max_right _ _) (not_lt.mp h1lt)
            have h0abs : |(u_base w) 0| = M₀ + σ₀ * w.1 := by
              rw [hSignAbs (u₀ 0) ((u_base w) 0) (by rw [hub0, add_sub_cancel_left]; linarith), hub0, mul_add, hSgn_self, h0eq]
            have h1abs : |(u_base w) 1| = M₀ + σ₁ * w.2 := by
              rw [hSignAbs (u₀ 1) ((u_base w) 1) (by rw [hub1, add_sub_cancel_left]; linarith), hub1, mul_add, hSgn_self, h1eq]
            dsimp only [M_xy]; rw [h0abs, h1abs]
            rcases max_choice (σ₀ * w.1) (σ₁ * w.2) with hm | hm
            · have hle := le_max_right (σ₀ * w.1) (σ₁ * w.2); rw [hm, max_eq_left (by linarith)]
            · have hle := le_max_left (σ₀ * w.1) (σ₁ * w.2); rw [hm, max_eq_right (by linarith)]
        have hℓ_abs : |ℓ_xy w| ≤ δ₀ := by
          have : ℓ_xy w = M_xy (u_base w) - M₀ := by linarith
          rw [this]; exact le_trans (hMLip (u_base w) u₀) hbn
        have hM2_abs : |M_xy (u_base w) - 2| = 1 / 2 + τ_M * ℓ_xy w := by
          have hdiff : |(M_xy (u_base w) - 2) - (M₀ - 2)| ≤ |M₀ - 2| := by
            have heq : (M_xy (u_base w) - 2) - (M₀ - 2) = ℓ_xy w := by linarith
            rw [heq, hMeq]; linarith
          rw [hSignAbs (M₀ - 2) (M_xy (u_base w) - 2) hdiff, hMub_eq]
          calc τ_M * (M₀ + ℓ_xy w - 2) = τ_M * (M₀ - 2) + τ_M * ℓ_xy w := by ring
            _ = 1 / 2 + τ_M * ℓ_xy w := by rw [hSgn_self, hMeq]
        have hg2 := hGap_2 hzlt
        have hzub_le : |(u_base w) 2| ≤ |M_xy (u_base w) - 2| := by
          have hτℓ : -δ₀ ≤ τ_M * ℓ_xy w := by
            have : |τ_M * ℓ_xy w| ≤ δ₀ := by rw [abs_mul, hSgn_abs, one_mul]; exact hℓ_abs
            linarith [(abs_le.mp this).1]
          rw [hub2, hM2_abs]; linarith
        dsimp only [h_sh, plTorusDist]
        change 1 / 2 - max (|M_xy (u_base w) - 2|) (|(u_base w) 2|) = -(τ_M * ℓ_xy w)
        rw [max_eq_left hzub_le, hM2_abs]; ring
      · have hMeq : |M₀ - 2| = 1 / 2 := le_antisymm hM₀_le (not_lt.mp hMlt)
        have hzeq : |u₀ 2| = 1 / 2 := le_antisymm hu₀2_le (not_lt.mp hzlt)
        have hM₀_ge : 3 / 2 ≤ M₀ := by linarith [(abs_le.mp (le_of_eq hMeq)).1]
        have hMub_eq : M_xy (u_base w) = M₀ + ℓ_xy w := by
          dsimp only [ℓ_xy]
          split_ifs with h1lt h0lt
          · have h0eq : |u₀ 0| = M₀ := by
              rcases max_choice (|u₀ 0|) (|u₀ 1|) with hm | hm <;> linarith [show M₀ = max (|u₀ 0|) (|u₀ 1|) from rfl]
            have h0abs : |(u_base w) 0| = M₀ + σ₀ * w.1 := by
              rw [hSignAbs (u₀ 0) ((u_base w) 0) (by rw [hub0, add_sub_cancel_left]; linarith), hub0, mul_add, hSgn_self, h0eq]
            have h1le : |(u_base w) 1| ≤ |(u_base w) 0| := by
              have hg1 := hGap_1 h1lt
              have htri : |(u_base w) 1| ≤ |u₀ 1| + |w.2| := by rw [hub1]; exact abs_add_le _ _
              have hw0_lo : -δ₀ ≤ σ₀ * w.1 := by
                have : |σ₀ * w.1| ≤ δ₀ := by rw [abs_mul, hSgn_abs, one_mul]; exact hw1
                linarith [(abs_le.mp this).1]
              linarith
            dsimp only [M_xy]; rw [max_eq_left h1le, h0abs]
          · have h1eq : |u₀ 1| = M₀ := le_antisymm (le_max_right _ _) (not_lt.mp h1lt)
            have h1abs : |(u_base w) 1| = M₀ + σ₁ * w.2 := by
              rw [hSignAbs (u₀ 1) ((u_base w) 1) (by rw [hub1, add_sub_cancel_left]; linarith), hub1, mul_add, hSgn_self, h1eq]
            have h0le : |(u_base w) 0| ≤ |(u_base w) 1| := by
              have hg0 := hGap_0 h0lt
              have htri : |(u_base w) 0| ≤ |u₀ 0| + |w.1| := by rw [hub0]; exact abs_add_le _ _
              have hw1_lo : -δ₀ ≤ σ₁ * w.2 := by
                have : |σ₁ * w.2| ≤ δ₀ := by rw [abs_mul, hSgn_abs, one_mul]; exact hw2
                linarith [(abs_le.mp this).1]
              linarith
            dsimp only [M_xy]; rw [max_eq_right h0le, h1abs]
          · have h0eq : |u₀ 0| = M₀ := le_antisymm (le_max_left _ _) (not_lt.mp h0lt)
            have h1eq : |u₀ 1| = M₀ := le_antisymm (le_max_right _ _) (not_lt.mp h1lt)
            have h0abs : |(u_base w) 0| = M₀ + σ₀ * w.1 := by
              rw [hSignAbs (u₀ 0) ((u_base w) 0) (by rw [hub0, add_sub_cancel_left]; linarith), hub0, mul_add, hSgn_self, h0eq]
            have h1abs : |(u_base w) 1| = M₀ + σ₁ * w.2 := by
              rw [hSignAbs (u₀ 1) ((u_base w) 1) (by rw [hub1, add_sub_cancel_left]; linarith), hub1, mul_add, hSgn_self, h1eq]
            dsimp only [M_xy]; rw [h0abs, h1abs]
            rcases max_choice (σ₀ * w.1) (σ₁ * w.2) with hm | hm
            · have hle := le_max_right (σ₀ * w.1) (σ₁ * w.2); rw [hm, max_eq_left (by linarith)]
            · have hle := le_max_left (σ₀ * w.1) (σ₁ * w.2); rw [hm, max_eq_right (by linarith)]
        have hℓ_abs : |ℓ_xy w| ≤ δ₀ := by
          have : ℓ_xy w = M_xy (u_base w) - M₀ := by linarith
          rw [this]; exact le_trans (hMLip (u_base w) u₀) hbn
        have hM2_abs : |M_xy (u_base w) - 2| = 1 / 2 + τ_M * ℓ_xy w := by
          have hdiff : |(M_xy (u_base w) - 2) - (M₀ - 2)| ≤ |M₀ - 2| := by
            have heq : (M_xy (u_base w) - 2) - (M₀ - 2) = ℓ_xy w := by linarith
            rw [heq, hMeq]; linarith
          rw [hSignAbs (M₀ - 2) (M_xy (u_base w) - 2) hdiff, hMub_eq]
          calc τ_M * (M₀ + ℓ_xy w - 2) = τ_M * (M₀ - 2) + τ_M * ℓ_xy w := by ring
            _ = 1 / 2 + τ_M * ℓ_xy w := by rw [hSgn_self, hMeq]
        dsimp only [h_sh, plTorusDist]
        change 1 / 2 - max (|M_xy (u_base w) - 2|) (|(u_base w) 2|) = -max (τ_M * ℓ_xy w) 0
        rw [hM2_abs, hub2, hzeq]
        rcases max_choice (τ_M * ℓ_xy w) 0 with hm | hm
        · have hle := le_max_right (τ_M * ℓ_xy w) 0; rw [hm, max_eq_left (by linarith)]; ring
        · have hle := le_max_left (τ_M * ℓ_xy w) 0; rw [hm, max_eq_right (by linarith)]; ring
    have hSectorLinearH : ∀ s₀ s₁ s_dom : ℝ,
        (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s_dom = 1 ∨ s_dom = -1) →
        ∃ a b : ℝ, ∀ w : ℝ × ℝ,
          |w.1| ≤ δ₀ → |w.2| ≤ δ₀ →
          0 ≤ s₀ * w.1 → 0 ≤ s₁ * w.2 → 0 ≤ s_dom * (s₀ * w.1 - s₁ * w.2) →
          h_sh w = a * w.1 + b * w.2 := by
      intro s₀ s₁ s_dom hs₀ hs₁ hsdom
      have hℓ_lin : ∃ (b_coord : Bool) (c : ℝ), ∀ w : ℝ × ℝ,
          0 ≤ s₀ * w.1 → 0 ≤ s₁ * w.2 → 0 ≤ s_dom * (s₀ * w.1 - s₁ * w.2) →
          τ_M * ℓ_xy w = c * (if b_coord then w.1 else w.2) := by
        by_cases h1lt : |u₀ 1| < M₀
        · refine ⟨true, τ_M * σ₀, fun w _ _ _ => ?_⟩
          dsimp only [ℓ_xy]; simp only [h1lt, ↓reduceIte]; ring
        · by_cases h0lt : |u₀ 0| < M₀
          · refine ⟨false, τ_M * σ₁, fun w _ _ _ => ?_⟩
            dsimp only [ℓ_xy]; simp only [h1lt, h0lt, Bool.false_eq_true, ↓reduceIte]; ring
          · rcases hsdom with rfl | rfl
            · by_cases hcs : σ₀ = s₀
              · refine ⟨true, τ_M * σ₀, fun w hw0 hw1 hdom => ?_⟩
                dsimp only [ℓ_xy]; simp only [h1lt, h0lt, ↓reduceIte]
                have hle : σ₁ * w.2 ≤ σ₀ * w.1 := by
                  rw [hcs]; dsimp only [σ₁]
                  rcases hSgn_cases (u₀ 1) with hσ1 | hσ1 <;> rcases hs₁ with rfl | rfl <;>
                    (change _ ≤ _ at *; rw [hσ1]; linarith)
                rw [max_eq_left hle]; ring
              · have hcs' : σ₀ = -s₀ := by
                  rcases hSgn_cases (u₀ 0) with h | h <;> rcases hs₀ with rfl | rfl <;>
                    (try exact False.elim (hcs h)) <;> linarith
                refine ⟨false, τ_M * σ₁, fun w hw0 hw1 hdom => ?_⟩
                dsimp only [ℓ_xy]; simp only [h1lt, h0lt, Bool.false_eq_true, ↓reduceIte]
                have hle : σ₀ * w.1 ≤ σ₁ * w.2 := by
                  rw [hcs']; dsimp only [σ₁]
                  rcases hSgn_cases (u₀ 1) with hσ1 | hσ1 <;> rcases hs₁ with rfl | rfl <;>
                    (change _ ≤ _ at *; rw [hσ1]; linarith)
                rw [max_eq_right hle]; ring
            · by_cases hcs : σ₁ = s₁
              · refine ⟨false, τ_M * σ₁, fun w hw0 hw1 hdom => ?_⟩
                dsimp only [ℓ_xy]; simp only [h1lt, h0lt, Bool.false_eq_true, ↓reduceIte]
                have hle : σ₀ * w.1 ≤ σ₁ * w.2 := by
                  rw [hcs]; dsimp only [σ₀]
                  rcases hSgn_cases (u₀ 0) with hσ0 | hσ0 <;> rcases hs₀ with rfl | rfl <;>
                    (change _ ≤ _ at *; rw [hσ0]; linarith)
                rw [max_eq_right hle]; ring
              · have hcs' : σ₁ = -s₁ := by
                  rcases hSgn_cases (u₀ 1) with h | h <;> rcases hs₁ with rfl | rfl <;>
                    (try exact False.elim (hcs h)) <;> linarith
                refine ⟨true, τ_M * σ₀, fun w hw0 hw1 hdom => ?_⟩
                dsimp only [ℓ_xy]; simp only [h1lt, h0lt, ↓reduceIte]
                have hle : σ₁ * w.2 ≤ σ₀ * w.1 := by
                  rw [hcs']; dsimp only [σ₀]
                  rcases hSgn_cases (u₀ 0) with hσ0 | hσ0 <;> rcases hs₀ with rfl | rfl <;>
                    (change _ ≤ _ at *; rw [hσ0]; linarith)
                rw [max_eq_left hle]; ring
      obtain ⟨b_coord, c, hc_eq⟩ := hℓ_lin
      by_cases hMlt : |M₀ - 2| < 1 / 2
      · refine ⟨0, 0, fun w hw1 hw2 _ _ _ => ?_⟩
        rw [hhsh_formula w hw1 hw2]; simp only [hMlt, ↓reduceIte]; ring
      · by_cases hzlt : |u₀ 2| < 1 / 2
        · cases b_coord
          · refine ⟨0, -c, fun w hw1 hw2 hs0w hs1w hdom => ?_⟩
            rw [hhsh_formula w hw1 hw2]; simp only [hMlt, hzlt, ↓reduceIte]
            rw [hc_eq w hs0w hs1w hdom]; simp
          · refine ⟨-c, 0, fun w hw1 hw2 hs0w hs1w hdom => ?_⟩
            rw [hhsh_formula w hw1 hw2]; simp only [hMlt, hzlt, ↓reduceIte]
            rw [hc_eq w hs0w hs1w hdom]; simp
        · cases b_coord
          · by_cases hpos : 0 ≤ c * s₁
            · refine ⟨0, -c, fun w hw1 hw2 hs0w hs1w hdom => ?_⟩
              have hs1_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
              have hcw : 0 ≤ c * w.2 := by
                have : c * w.2 = (c * s₁) * (s₁ * w.2) := by
                  calc c * w.2 = c * ((s₁ * s₁) * w.2) := by rw [hs1_sq, one_mul]
                    _ = (c * s₁) * (s₁ * w.2) := by ring
                rw [this]; exact mul_nonneg hpos hs1w
              rw [hhsh_formula w hw1 hw2]; simp only [hMlt, hzlt, ↓reduceIte]
              rw [hc_eq w hs0w hs1w hdom]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [max_eq_left hcw]; ring
            · refine ⟨0, 0, fun w hw1 hw2 hs0w hs1w hdom => ?_⟩
              have hs1_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
              have hcw : c * w.2 ≤ 0 := by
                have : c * w.2 = (c * s₁) * (s₁ * w.2) := by
                  calc c * w.2 = c * ((s₁ * s₁) * w.2) := by rw [hs1_sq, one_mul]
                    _ = (c * s₁) * (s₁ * w.2) := by ring
                rw [this]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hs1w
              rw [hhsh_formula w hw1 hw2]; simp only [hMlt, hzlt, ↓reduceIte]
              rw [hc_eq w hs0w hs1w hdom]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [max_eq_right hcw]; ring
          · by_cases hpos : 0 ≤ c * s₀
            · refine ⟨-c, 0, fun w hw1 hw2 hs0w hs1w hdom => ?_⟩
              have hs0_sq : s₀ * s₀ = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
              have hcw : 0 ≤ c * w.1 := by
                have : c * w.1 = (c * s₀) * (s₀ * w.1) := by
                  calc c * w.1 = c * ((s₀ * s₀) * w.1) := by rw [hs0_sq, one_mul]
                    _ = (c * s₀) * (s₀ * w.1) := by ring
                rw [this]; exact mul_nonneg hpos hs0w
              rw [hhsh_formula w hw1 hw2]; simp only [hMlt, hzlt, ↓reduceIte]
              rw [hc_eq w hs0w hs1w hdom]; simp only [↓reduceIte]
              rw [max_eq_left hcw]; ring
            · refine ⟨0, 0, fun w hw1 hw2 hs0w hs1w hdom => ?_⟩
              have hs0_sq : s₀ * s₀ = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
              have hcw : c * w.1 ≤ 0 := by
                have : c * w.1 = (c * s₀) * (s₀ * w.1) := by
                  calc c * w.1 = c * ((s₀ * s₀) * w.1) := by rw [hs0_sq, one_mul]
                    _ = (c * s₀) * (s₀ * w.1) := by ring
                rw [this]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hs0w
              rw [hhsh_formula w hw1 hw2]; simp only [hMlt, hzlt, ↓reduceIte]
              rw [hc_eq w hs0w hs1w hdom]; simp only [↓reduceIte]
              rw [max_eq_right hcw]; ring
    have hγ_sector : ∀ s₀ s₁ s_dom : ℝ,
        (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s_dom = 1 ∨ s_dom = -1) →
        ∀ w₁ w₂ : ℝ × ℝ,
          (|w₁.1| ≤ δ₁ ∧ |w₁.2| ≤ δ₁ ∧ 0 ≤ s₀ * w₁.1 ∧ 0 ≤ s₁ * w₁.2 ∧
            0 ≤ s_dom * (s₀ * w₁.1 - s₁ * w₁.2)) →
          (|w₂.1| ≤ δ₁ ∧ |w₂.2| ≤ δ₁ ∧ 0 ≤ s₀ * w₂.1 ∧ 0 ≤ s₁ * w₂.2 ∧
            0 ≤ s_dom * (s₀ * w₂.1 - s₁ * w₂.2)) →
          ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            γ_u ((1 - θ) • w₁ + θ • w₂) = (1 - θ) • γ_u w₁ + θ • γ_u w₂ := by
      intro s₀ s₁ s_dom hs₀ hs₁ hsdom w₁ w₂ hw₁ hw₂ θ ⟨hθ0, hθ1⟩
      obtain ⟨a, b, hab⟩ := hSectorLinearH s₀ s₁ s_dom hs₀ hs₁ hsdom
      have h1θ0 : 0 ≤ 1 - θ := by linarith
      let wθ : ℝ × ℝ := (1 - θ) • w₁ + θ • w₂
      have hwθ_1 : |wθ.1| ≤ δ₀ := by
        change |(1 - θ) * w₁.1 + θ * w₂.1| ≤ δ₀
        have := abs_add_le ((1 - θ) * w₁.1) (θ * w₂.1)
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0] at this
        nlinarith [hw₁.1, hw₂.1]
      have hwθ_2 : |wθ.2| ≤ δ₀ := by
        change |(1 - θ) * w₁.2 + θ * w₂.2| ≤ δ₀
        have := abs_add_le ((1 - θ) * w₁.2) (θ * w₂.2)
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0] at this
        nlinarith [hw₁.2.1, hw₂.2.1]
      have hs0_θ : 0 ≤ s₀ * wθ.1 := by
        change 0 ≤ s₀ * ((1 - θ) * w₁.1 + θ * w₂.1)
        have : s₀ * ((1 - θ) * w₁.1 + θ * w₂.1) = (1 - θ) * (s₀ * w₁.1) + θ * (s₀ * w₂.1) := by ring
        rw [this]; nlinarith [hw₁.2.2.1, hw₂.2.2.1]
      have hs1_θ : 0 ≤ s₁ * wθ.2 := by
        change 0 ≤ s₁ * ((1 - θ) * w₁.2 + θ * w₂.2)
        have : s₁ * ((1 - θ) * w₁.2 + θ * w₂.2) = (1 - θ) * (s₁ * w₁.2) + θ * (s₁ * w₂.2) := by ring
        rw [this]; nlinarith [hw₁.2.2.2.1, hw₂.2.2.2.1]
      have hdom_θ : 0 ≤ s_dom * (s₀ * wθ.1 - s₁ * wθ.2) := by
        change 0 ≤ s_dom * (s₀ * ((1 - θ) * w₁.1 + θ * w₂.1) - s₁ * ((1 - θ) * w₁.2 + θ * w₂.2))
        have : s_dom * (s₀ * ((1 - θ) * w₁.1 + θ * w₂.1) - s₁ * ((1 - θ) * w₁.2 + θ * w₂.2)) =
            (1 - θ) * (s_dom * (s₀ * w₁.1 - s₁ * w₁.2)) + θ * (s_dom * (s₀ * w₂.1 - s₁ * w₂.2)) := by ring
        rw [this]; nlinarith [hw₁.2.2.2.2, hw₂.2.2.2.2]
      have hh1 := hab w₁ (by linarith [hw₁.1]) (by linarith [hw₁.2.1]) hw₁.2.2.1 hw₁.2.2.2.1 hw₁.2.2.2.2
      have hh2 := hab w₂ (by linarith [hw₂.1]) (by linarith [hw₂.2.1]) hw₂.2.2.1 hw₂.2.2.2.1 hw₂.2.2.2.2
      have hhθ := hab wθ hwθ_1 hwθ_2 hs0_θ hs1_θ hdom_θ
      have hh_comb : h_sh wθ = (1 - θ) * h_sh w₁ + θ * h_sh w₂ := by
        rw [hhθ, hh1, hh2]; dsimp only [wθ]; simp; ring
      change u_base wθ + h_sh wθ • ξ = (1 - θ) • (u_base w₁ + h_sh w₁ • ξ) + θ • (u_base w₂ + h_sh w₂ • ξ)
      rw [hh_comb]
      ext i; fin_cases i <;> (simp [u_base, wθ, BraidClosure.mkR3]; ring)
    have hγ_ray : ∀ w : ℝ × ℝ, |w.1| ≤ δ₁ → |w.2| ≤ δ₁ → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        γ_u (lam • w) = u₀ + lam • (γ_u w - u₀) := by
      intro w hw1 hw2 lam hlam
      let s₀ := sgnOf w.1
      let s₁ := sgnOf w.2
      let s_dom := sgnOf (|w.1| - |w.2|)
      have hw_sec : |w.1| ≤ δ₁ ∧ |w.2| ≤ δ₁ ∧ 0 ≤ s₀ * w.1 ∧ 0 ≤ s₁ * w.2 ∧
          0 ≤ s_dom * (s₀ * w.1 - s₁ * w.2) := by
        refine ⟨hw1, hw2, ?_, ?_, ?_⟩
        · rw [hSgn_self]; exact abs_nonneg _
        · rw [hSgn_self]; exact abs_nonneg _
        · rw [hSgn_self, hSgn_self]; dsimp only [s_dom]; rw [hSgn_self]; exact abs_nonneg _
      have h0_sec : |(0 : ℝ × ℝ).1| ≤ δ₁ ∧ |(0 : ℝ × ℝ).2| ≤ δ₁ ∧
          0 ≤ s₀ * (0 : ℝ × ℝ).1 ∧ 0 ≤ s₁ * (0 : ℝ × ℝ).2 ∧
          0 ≤ s_dom * (s₀ * (0 : ℝ × ℝ).1 - s₁ * (0 : ℝ × ℝ).2) := by
        simp [le_of_lt hδ₁_pos]
      have hcomb := hγ_sector s₀ s₁ s_dom (hSgn_cases _) (hSgn_cases _) (hSgn_cases _)
        (0, 0) w h0_sec hw_sec lam hlam
      have h0smul : (1 - lam) • ((0, 0) : ℝ × ℝ) + lam • w = lam • w := by ext <;> simp
      rw [h0smul, hγ_zero] at hcomb
      rw [hcomb]; ext i; simp; ring
    
    let s_rec : R3 → ℝ := fun u => τ_z * (u 2 - u₀ 2)
    let w₀_rec : R3 → ℝ := fun u => (u 0 - u₀ 0) - s_rec u * ξ 0
    let w₁_rec : R3 → ℝ := fun u => (u 1 - u₀ 1) - s_rec u * ξ 1
    let t_rec : R3 → ℝ := fun u => plTorusDist u - 1 / 2
    let W_open : Set R3 :=
      {u : R3 | |w₀_rec u| < δ₁ ∧ |w₁_rec u| < δ₁ ∧ t_rec u < δ₁ ∧ |s_rec u| < δ₀}
    have hCont_srec : Continuous s_rec := continuous_const.mul ((hCont_coord 2).sub continuous_const)
    have hCont_w0 : Continuous w₀_rec := ((hCont_coord 0).sub continuous_const).sub (hCont_srec.mul continuous_const)
    have hCont_w1 : Continuous w₁_rec := ((hCont_coord 1).sub continuous_const).sub (hCont_srec.mul continuous_const)
    have hCont_trec : Continuous t_rec := hCont_torusDist.sub continuous_const
    have hOpen_W : IsOpen W_open := by
      have hEqW : W_open =
          (({u : R3 | |w₀_rec u| < δ₁} ∩ {u : R3 | |w₁_rec u| < δ₁}) ∩
            {u : R3 | t_rec u < δ₁}) ∩ {u : R3 | |s_rec u| < δ₀} := by
        ext u; simp only [W_open, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
      rw [hEqW]
      exact (((isOpen_lt hCont_w0.abs continuous_const).inter
        (isOpen_lt hCont_w1.abs continuous_const)).inter
        (isOpen_lt hCont_trec continuous_const)).inter
        (isOpen_lt hCont_srec.abs continuous_const)
    have hu₀_W : u₀ ∈ W_open := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [w₀_rec, s_rec]; simp [hδ₁_pos]
      · dsimp only [w₁_rec, s_rec]; simp [hδ₁_pos]
      · dsimp only [t_rec]; rw [hu₀_dist]; simp [hδ₁_pos]
      · dsimp only [s_rec]; simp [hδ₀_pos]
    have hRec_left : ∀ w : ℝ × ℝ, w₀_rec (γ_u w) = w.1 ∧ w₁_rec (γ_u w) = w.2 := by
      intro w
      have hs : s_rec (γ_u w) = h_sh w := by
        dsimp only [s_rec, γ_u]
        have h2 : (u_base w + h_sh w • ξ) 2 = u₀ 2 + h_sh w * τ_z := by
          simp [u_base, BraidClosure.mkR3, hξ2]
        rw [h2]
        calc τ_z * (u₀ 2 + h_sh w * τ_z - u₀ 2) = h_sh w * (τ_z * τ_z) := by ring
          _ = h_sh w := by rw [hSgn_sq (u₀ 2), mul_one]
      refine ⟨?_, ?_⟩
      · dsimp only [w₀_rec]; rw [hs]; dsimp only [γ_u]; simp [u_base, BraidClosure.mkR3]; ring
      · dsimp only [w₁_rec]; rw [hs]; dsimp only [γ_u]; simp [u_base, BraidClosure.mkR3]; ring
    have hγ_inj : Function.Injective γ_u := by
      intro w₁ w₂ hEq
      have h1 : w₀_rec (γ_u w₁) = w₀_rec (γ_u w₂) := congrArg w₀_rec hEq
      have h2 : w₁_rec (γ_u w₁) = w₁_rec (γ_u w₂) := congrArg w₁_rec hEq
      rw [(hRec_left w₁).1, (hRec_left w₂).1] at h1
      rw [(hRec_left w₁).2, (hRec_left w₂).2] at h2
      exact Prod.ext h1 h2
    have hu_ext_shell : ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
        u₀ + lam • (u_ext - u₀) ∈ plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2) := by
      intro lam ⟨hlam0, hlam1⟩
      have heq : u₀ + lam • (u_ext - u₀) = u₀ + (lam * δ₁) • ξ := by
        dsimp only [u_ext]; rw [add_sub_cancel_left, smul_smul]
      rw [heq]
      have hbn0 : bdryCubeNorm (u₀ - u₀) ≤ δ₀ := by rw [sub_self, (hNorm_eq_zero_iff 0).mpr rfl]; exact le_of_lt hδ₀_pos
      have hs_le : |lam * δ₁| ≤ δ₀ := by
        rw [abs_of_pos (mul_pos hlam0 hδ₁_pos)]
        nlinarith
      have hdist := hShift u₀ hbn0 (lam * δ₁) hs_le
      rw [hu₀_dist] at hdist
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hdist]; nlinarith [mul_pos hlam0 hδ₁_pos]
      · rw [hdist]; nlinarith [hδ₀_le18]
      · intro h
        have hd : plTorusDist (u₀ + (lam * δ₁) • ξ) = 1 / 2 := h
        rw [hdist] at hd; nlinarith [mul_pos hlam0 hδ₁_pos]
    have hu_ext_norm : bdryCubeNorm (u_ext - u₀) < r_u := by
      dsimp only [u_ext]; rw [add_sub_cancel_left, hNorm_smul, abs_of_pos hδ₁_pos]
      have hξn : bdryCubeNorm ξ = 1 := by
        dsimp only [bdryCubeNorm]; rw [hξ_abs 0, hξ_abs 1, hξ_abs 2]; norm_num
      rw [hξn, mul_one]; linarith
    have hW_cone : ∀ u ∈ plTorusBdry (1 / 2) ∩ W_open, u ≠ u₀ →
        ∃ w_rim : ℝ × ℝ, max (|w_rim.1|) (|w_rim.2|) = δ₁ ∧
          ∃ lam ∈ Set.Ioo (0 : ℝ) 1, u = u₀ + lam • (γ_u w_rim - u₀) := by
      intro u ⟨hu_bdry, hw0_lt, hw1_lt, _, hs_lt⟩ hu_ne
      let w : ℝ × ℝ := (w₀_rec u, w₁_rec u)
      have hub_sum : u_base w + s_rec u • ξ = u := by
        ext i; fin_cases i
        · change (u_base w) 0 + s_rec u * ξ 0 = u 0
          rw [(hubase_coords w).1]; dsimp only [w, w₀_rec]; ring
        · change (u_base w) 1 + s_rec u * ξ 1 = u 1
          rw [(hubase_coords w).2.1]; dsimp only [w, w₁_rec]; ring
        · change (u_base w) 2 + s_rec u * ξ 2 = u 2
          rw [(hubase_coords w).2.2, hξ2]; dsimp only [s_rec]
          calc u₀ 2 + τ_z * (u 2 - u₀ 2) * τ_z = u₀ 2 + (u 2 - u₀ 2) * (τ_z * τ_z) := by ring
            _ = u 2 := by rw [hSgn_sq (u₀ 2), mul_one]; ring
      have hbn : bdryCubeNorm (u_base w - u₀) ≤ δ₀ := by
        rw [hubase_norm]; exact le_trans (max_le (le_of_lt hw0_lt) (le_of_lt hw1_lt)) (by linarith)
      have hdist := hShift (u_base w) hbn (s_rec u) (le_of_lt hs_lt)
      rw [hub_sum] at hdist
      have hu_d : plTorusDist u = 1 / 2 := hu_bdry
      have hs_eq : s_rec u = h_sh w := by dsimp only [h_sh]; linarith
      have hu_γ : γ_u w = u := by dsimp only [γ_u]; rw [← hs_eq, hub_sum]
      have hw_ne0 : w ≠ (0, 0) := by
        intro h0; rw [h0, hγ_zero] at hu_γ; exact hu_ne hu_γ.symm
      let rw_val : ℝ := max (|w.1|) (|w.2|)
      have hrw_pos : 0 < rw_val := by
        rcases lt_or_eq_of_le (le_trans (abs_nonneg w.1) (le_max_left _ _) : 0 ≤ rw_val) with hp | hz
        · exact hp
        · exfalso; apply hw_ne0; ext
          · exact abs_nonpos_iff.mp (le_trans (le_max_left _ _) (le_of_eq hz.symm))
          · exact abs_nonpos_iff.mp (le_trans (le_max_right _ _) (le_of_eq hz.symm))
      have hrw_lt : rw_val < δ₁ := max_lt hw0_lt hw1_lt
      let w_rim : ℝ × ℝ := (δ₁ / rw_val) • w
      let lam : ℝ := rw_val / δ₁
      have hscale_pos : 0 < δ₁ / rw_val := div_pos hδ₁_pos hrw_pos
      have hw_rim_max : max (|w_rim.1|) (|w_rim.2|) = δ₁ := by
        dsimp only [w_rim]
        change max (|(δ₁ / rw_val) * w.1|) (|(δ₁ / rw_val) * w.2|) = δ₁
        rw [abs_mul, abs_mul, abs_of_pos hscale_pos, ← mul_max_of_nonneg _ _ (le_of_lt hscale_pos)]
        exact div_mul_cancel₀ δ₁ hrw_pos.ne'
      have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hrw_pos hδ₁_pos, (div_lt_one hδ₁_pos).mpr hrw_lt⟩
      have hlam_w : lam • w_rim = w := by
        dsimp only [lam, w_rim]
        have hmul1 : rw_val / δ₁ * (δ₁ / rw_val) = 1 := by
          field_simp [hrw_pos.ne', hδ₁_pos.ne']
        rw [smul_smul, hmul1, one_smul]
      refine ⟨w_rim, hw_rim_max, lam, hlam_mem, ?_⟩
      rw [← hγ_ray w_rim (le_trans (le_max_left _ _) (le_of_eq hw_rim_max))
        (le_trans (le_max_right _ _) (le_of_eq hw_rim_max)) lam ⟨le_of_lt hlam_mem.1, le_of_lt hlam_mem.2⟩,
        hlam_w, hu_γ]
    exact ⟨δ₁, γ_u, u_ext, W_open, hδ₁_pos, hCont_γu, hγ_zero, hγ_bdry, hγ_norm,
      hγ_ray, hγ_sector, hγ_inj, hu_ext_shell, hu_ext_norm, hOpen_W, hu₀_W, hW_cone⟩

  
  let β_U : ℝ → R3 := fun s => γ_u (δ₁ • p_perim s)
  let F : R3 → R3 := fun u => b_ext u - y₀
  let π_cube : R3 → R3 := fun z => (bdryCubeNorm z)⁻¹ • z
  let ψ : ℝ → R3 := fun s => π_cube (F (β_U s))
  have hβU_seg : ∀ m : Fin 8, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      β_U ((m.val : ℝ) + θ) = (1 - θ) • β_U (m.val : ℝ) + θ • β_U ((m.val : ℝ) + 1) := by
    intro m θ hθ
    obtain ⟨s₀, s₁, s_dom, hs₀, hs₁, hsdom, hsec_r, hseg_m⟩ := hPerim_seg m
    have hm_le7 : (m.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    have hm_nonneg : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
    have h_end_sec : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 8 → r ∈ Set.Icc (m.val : ℝ) ((m.val : ℝ) + 1) →
        |(δ₁ • p_perim r).1| ≤ δ₁ ∧ |(δ₁ • p_perim r).2| ≤ δ₁ ∧
        0 ≤ s₀ * (δ₁ • p_perim r).1 ∧ 0 ≤ s₁ * (δ₁ • p_perim r).2 ∧
        0 ≤ s_dom * (s₀ * (δ₁ • p_perim r).1 - s₁ * (δ₁ • p_perim r).2) := by
      intro r hr8 hrm
      have hmax := hPerim_max r hr8
      obtain ⟨hs0r, hs1r, hdomr⟩ := hsec_r r hrm
      have hp1 : |(p_perim r).1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
      have hp2 : |(p_perim r).2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change |δ₁ * (p_perim r).1| ≤ δ₁
        rw [abs_mul, abs_of_pos hδ₁_pos]; nlinarith
      · change |δ₁ * (p_perim r).2| ≤ δ₁
        rw [abs_mul, abs_of_pos hδ₁_pos]; nlinarith
      · change 0 ≤ s₀ * (δ₁ * (p_perim r).1)
        have : s₀ * (δ₁ * (p_perim r).1) = δ₁ * (s₀ * (p_perim r).1) := by ring
        rw [this]; exact mul_nonneg (le_of_lt hδ₁_pos) hs0r
      · change 0 ≤ s₁ * (δ₁ * (p_perim r).2)
        have : s₁ * (δ₁ * (p_perim r).2) = δ₁ * (s₁ * (p_perim r).2) := by ring
        rw [this]; exact mul_nonneg (le_of_lt hδ₁_pos) hs1r
      · change 0 ≤ s_dom * (s₀ * (δ₁ * (p_perim r).1) - s₁ * (δ₁ * (p_perim r).2))
        have : s_dom * (s₀ * (δ₁ * (p_perim r).1) - s₁ * (δ₁ * (p_perim r).2)) =
            δ₁ * (s_dom * (s₀ * (p_perim r).1 - s₁ * (p_perim r).2)) := by ring
        rw [this]; exact mul_nonneg (le_of_lt hδ₁_pos) hdomr
    have h0_sec := h_end_sec (m.val : ℝ) ⟨hm_nonneg, by linarith⟩ ⟨le_rfl, by linarith⟩
    have h1_sec := h_end_sec ((m.val : ℝ) + 1) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    dsimp only [β_U]
    rw [hseg_m θ hθ]
    have hsmul : δ₁ • ((1 - θ) • p_perim (m.val : ℝ) + θ • p_perim ((m.val : ℝ) + 1)) =
        (1 - θ) • (δ₁ • p_perim (m.val : ℝ)) + θ • (δ₁ • p_perim ((m.val : ℝ) + 1)) := by
      ext <;> simp <;> ring
    rw [hsmul]
    exact hγ_sector s₀ s₁ s_dom hs₀ hs₁ hsdom _ _ h0_sec h1_sec θ hθ

  obtain ⟨r_col, q_ext, hr_col_pos, hβU_shell, hNormF_ge, hψ_8, hψ_eq,
      hCollar_bdry_iff, hq_ext_bdry, hExt_ray⟩ :
      ∃ (r_col : ℝ) (q_ext : R3),
        0 < r_col ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 8, β_U s ∈ plTorusShell (1 / 2) (5 / 8)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 8, r_col ≤ bdryCubeNorm (F (β_U s))) ∧
        ψ 8 = ψ 0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 8, ∀ t ∈ Set.Icc (0 : ℝ) 8,
          ψ s = ψ t ↔ s = t ∨ (s = 0 ∧ t = 8) ∨ (s = 8 ∧ t = 0)) ∧
        (∀ ρ ∈ Set.Ioo (0 : ℝ) r_col, ∀ q ∈ plCubeBdry 1,
          y₀ + ρ • q ∈ b_ext '' plTorusBdry (1 / 2) ↔ q ∈ ψ '' Set.Icc (0 : ℝ) 8) ∧
        q_ext ∈ plCubeBdry 1 ∧
        (∀ ρ ∈ Set.Ioo (0 : ℝ) r_col,
          y₀ + ρ • q_ext ∈ b_ext '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2))) := by
    have hCont_βU : Continuous β_U := hCont_γu.comp ((continuous_const (y := δ₁)).smul hCont_perim)
    have hβU_8 : β_U 8 = β_U 0 := by dsimp only [β_U]; rw [hPerim_8, hPerim_0]
    have hψ_8 : ψ 8 = ψ 0 := by dsimp only [ψ]; rw [hβU_8]
    have hPerim_δ₁ : ∀ s ∈ Set.Icc (0 : ℝ) 8,
        max (|(δ₁ • p_perim s).1|) (|(δ₁ • p_perim s).2|) = δ₁ := by
      intro s hs
      change max (|δ₁ * (p_perim s).1|) (|δ₁ * (p_perim s).2|) = δ₁
      rw [abs_mul, abs_mul, abs_of_pos hδ₁_pos, ← mul_max_of_nonneg _ _ (le_of_lt hδ₁_pos),
        hPerim_max s hs, mul_one]
    have hβU_bdry : ∀ s ∈ Set.Icc (0 : ℝ) 8, β_U s ∈ plTorusBdry (1 / 2) := by
      intro s hs
      have hm := hPerim_δ₁ s hs
      exact hγ_bdry _ (le_trans (le_max_left _ _) (le_of_eq hm))
        (le_trans (le_max_right _ _) (le_of_eq hm))
    have hSub_bdry_shell : plTorusBdry (1 / 2) ⊆ plTorusShell (1 / 2) (5 / 8) := by
      intro u hu; have hd : plTorusDist u = 1 / 2 := hu; exact ⟨le_of_eq hd.symm, by linarith⟩
    have hβU_shell : ∀ s ∈ Set.Icc (0 : ℝ) 8, β_U s ∈ plTorusShell (1 / 2) (5 / 8) :=
      fun s hs => hSub_bdry_shell (hβU_bdry s hs)
    have hβU_norm : ∀ s ∈ Set.Icc (0 : ℝ) 8, bdryCubeNorm (β_U s - u₀) < r_u := by
      intro s hs
      have hm := hPerim_δ₁ s hs
      exact hγ_norm _ (le_trans (le_max_left _ _) (le_of_eq hm))
        (le_trans (le_max_right _ _) (le_of_eq hm))
    have hβU_ne : ∀ s ∈ Set.Icc (0 : ℝ) 8, β_U s ≠ u₀ := by
      intro s hs hEq
      rw [← hγ_zero] at hEq
      have hw0 : δ₁ • p_perim s = (0, 0) := hγ_inj hEq
      have hm := hPerim_δ₁ s hs
      rw [hw0] at hm; simp at hm; linarith
    have hu₀_shell : u₀ ∈ plTorusShell (1 / 2) (5 / 8) := hSub_bdry_shell hu₀
    have hNormF_pos_of_ne : ∀ u ∈ plTorusShell (1 / 2) (5 / 8), u ≠ u₀ → 0 < bdryCubeNorm (F u) := by
      intro u hu hne
      have hFne : F u ≠ 0 := by
        intro h0
        have hbeq : b_ext u = b_ext u₀ := by rw [hbu₀]; exact sub_eq_zero.mp h0
        exact hne (hInj_ext hu hu₀_shell hbeq)
      exact lt_of_le_of_ne (hNorm_nonneg _)
        (Ne.symm (fun hz => hFne ((hNorm_eq_zero_iff _).mp hz)))
    have hContOn_normF : ContinuousOn (fun u => bdryCubeNorm (F u)) (plTorusShell (1 / 2) (5 / 8)) :=
      hCont_cubeNorm.comp_continuousOn (hCont_ext.sub continuousOn_const)
    
    let rimSet : Set R3 := β_U '' Set.Icc (0 : ℝ) 8
    have hComp_rim : IsCompact rimSet := isCompact_Icc.image hCont_βU
    have hNe_rim : rimSet.Nonempty := ⟨β_U 0, Set.mem_image_of_mem _ ⟨by norm_num, by norm_num⟩⟩
    have hSub_rim : rimSet ⊆ plTorusShell (1 / 2) (5 / 8) := by
      rintro _ ⟨s, hs, rfl⟩; exact hβU_shell s hs
    obtain ⟨u_min, hu_min_mem, hMin_rim⟩ :=
      hComp_rim.exists_isMinOn hNe_rim (hContOn_normF.mono hSub_rim)
    have hMin_rim' : ∀ u ∈ rimSet, bdryCubeNorm (F u_min) ≤ bdryCubeNorm (F u) :=
      isMinOn_iff.mp hMin_rim
    rcases hu_min_mem with ⟨s_min, hs_min, rfl⟩
    let m_rim : ℝ := bdryCubeNorm (F (β_U s_min))
    have hm_rim_pos : 0 < m_rim := hNormF_pos_of_ne _ (hβU_shell s_min hs_min) (hβU_ne s_min hs_min)
    
    have hu_ext_mem : u_ext ∈ plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2) := by
      have h1 := hu_ext_shell 1 ⟨by norm_num, le_rfl⟩
      rwa [one_smul, add_sub_cancel] at h1
    have hu_ext_ne : u_ext ≠ u₀ := fun h => hu_ext_mem.2 (h ▸ hu₀)
    let r_ext : ℝ := bdryCubeNorm (F u_ext)
    have hr_ext_pos : 0 < r_ext := hNormF_pos_of_ne u_ext hu_ext_mem.1 hu_ext_ne
    let q_ext : R3 := π_cube (F u_ext)
    have hq_ext_bdry : q_ext ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff]; dsimp only [q_ext, π_cube]
      rw [hNorm_smul, abs_of_pos (inv_pos.mpr hr_ext_pos)]
      exact inv_mul_cancel₀ hr_ext_pos.ne'
    
    have hComp_bdry : IsCompact (plTorusBdry (1 / 2)) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5)
        (isClosed_eq hCont_torusDist continuous_const) ?_
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) = 1 / 2 := hu
      have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) (le_of_eq hd)
      have h2 : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) (le_of_eq hd)
      have hm : max (|u 0|) (|u 1|) ≤ 5 / 2 := by linarith [(abs_le.mp h1).2]
      have hbn : bdryCubeNorm u ≤ 5 / 2 := max_le hm (by linarith)
      linarith [hL2_le_two_norm u]
    let K_far : Set R3 := plTorusBdry (1 / 2) \ W_open
    have hComp_far : IsCompact K_far := hComp_bdry.diff hOpen_W
    have hSub_far : K_far ⊆ plTorusShell (1 / 2) (5 / 8) :=
      fun u hu => hSub_bdry_shell hu.1
    have hex_far : ∃ m_far : ℝ, 0 < m_far ∧ ∀ u ∈ K_far, m_far ≤ bdryCubeNorm (F u) := by
      by_cases hne : K_far.Nonempty
      · obtain ⟨u_f, hu_f, hMin_f⟩ := hComp_far.exists_isMinOn hne (hContOn_normF.mono hSub_far)
        have hu_f_ne : u_f ≠ u₀ := fun h => hu_f.2 (h ▸ hu₀_W)
        exact ⟨bdryCubeNorm (F u_f), hNormF_pos_of_ne u_f (hSub_far hu_f) hu_f_ne,
          isMinOn_iff.mp hMin_f⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, by norm_num, fun u hu => by rw [hne] at hu; exact False.elim hu⟩
    obtain ⟨m_far, hm_far_pos, hm_far_bound⟩ := hex_far
    let r_col : ℝ := min (min m_rim r_ext) m_far
    have hr_col_pos : 0 < r_col := lt_min (lt_min hm_rim_pos hr_ext_pos) hm_far_pos
    have hrc_rim : r_col ≤ m_rim := le_trans (min_le_left _ _) (min_le_left _ _)
    have hrc_ext : r_col ≤ r_ext := le_trans (min_le_left _ _) (min_le_right _ _)
    have hrc_far : r_col ≤ m_far := min_le_right _ _
    have hNormF_ge : ∀ s ∈ Set.Icc (0 : ℝ) 8, r_col ≤ bdryCubeNorm (F (β_U s)) :=
      fun s hs => le_trans hrc_rim (hMin_rim' (β_U s) (Set.mem_image_of_mem _ hs))
    
    have hψ_inj : Set.InjOn ψ (Set.Ico (0 : ℝ) 8) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have hs₁_c : s₁ ∈ Set.Icc (0 : ℝ) 8 := ⟨hs₁.1, le_of_lt hs₁.2⟩
      have hs₂_c : s₂ ∈ Set.Icc (0 : ℝ) 8 := ⟨hs₂.1, le_of_lt hs₂.2⟩
      let r₁ := bdryCubeNorm (F (β_U s₁))
      let r₂ := bdryCubeNorm (F (β_U s₂))
      have hr₁_ge : r_col ≤ r₁ := hNormF_ge s₁ hs₁_c
      have hr₂_ge : r_col ≤ r₂ := hNormF_ge s₂ hs₂_c
      have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr_col_pos hr₁_ge
      have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr_col_pos hr₂_ge
      let ρ₀ : ℝ := r_col / 2
      have hρ₀_pos : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
      let lam₁ : ℝ := ρ₀ / r₁
      let lam₂ : ℝ := ρ₀ / r₂
      have hlam₁_mem : lam₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (div_pos hρ₀_pos hr₁_pos), (div_le_one hr₁_pos).mpr (by dsimp only [ρ₀]; linarith)⟩
      have hlam₂_mem : lam₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (div_pos hρ₀_pos hr₂_pos), (div_le_one hr₂_pos).mpr (by dsimp only [ρ₀]; linarith)⟩
      have hlam₁_pos : 0 < lam₁ := div_pos hρ₀_pos hr₁_pos
      have hlam₂_pos : 0 < lam₂ := div_pos hρ₀_pos hr₂_pos
      let u₁ := u₀ + lam₁ • (β_U s₁ - u₀)
      let u₂ := u₀ + lam₂ • (β_U s₂ - u₀)
      have hb₁ : b_ext u₁ = y₀ + ρ₀ • ψ s₁ := by
        have hray := hRay_bext (β_U s₁) (hβU_shell s₁ hs₁_c) (hβU_norm s₁ hs₁_c) lam₁ hlam₁_mem
        have hlin : b_ext u₁ = y₀ + lam₁ • F (β_U s₁) := eq_add_of_sub_eq' hray
        rw [hlin]; dsimp only [ψ, π_cube, lam₁]
        rw [smul_smul, div_eq_mul_inv]
      have hb₂ : b_ext u₂ = y₀ + ρ₀ • ψ s₂ := by
        have hray := hRay_bext (β_U s₂) (hβU_shell s₂ hs₂_c) (hβU_norm s₂ hs₂_c) lam₂ hlam₂_mem
        have hlin : b_ext u₂ = y₀ + lam₂ • F (β_U s₂) := eq_add_of_sub_eq' hray
        rw [hlin]; dsimp only [ψ, π_cube, lam₂]
        rw [smul_smul, div_eq_mul_inv]
      have hbu_eq : b_ext u₁ = b_ext u₂ := by rw [hb₁, hb₂, hEq]
      have hu₁_γ : u₁ = γ_u (lam₁ • (δ₁ • p_perim s₁)) := by
        have hm := hPerim_δ₁ s₁ hs₁_c
        exact (hγ_ray _ (le_trans (le_max_left _ _) (le_of_eq hm))
          (le_trans (le_max_right _ _) (le_of_eq hm)) lam₁ hlam₁_mem).symm
      have hu₂_γ : u₂ = γ_u (lam₂ • (δ₁ • p_perim s₂)) := by
        have hm := hPerim_δ₁ s₂ hs₂_c
        exact (hγ_ray _ (le_trans (le_max_left _ _) (le_of_eq hm))
          (le_trans (le_max_right _ _) (le_of_eq hm)) lam₂ hlam₂_mem).symm
      have hu₁_sh : u₁ ∈ plTorusShell (1 / 2) (5 / 8) := by
        rw [hu₁_γ]; apply hSub_bdry_shell
        have hm := hPerim_δ₁ s₁ hs₁_c
        have h1 : |(lam₁ • (δ₁ • p_perim s₁)).1| ≤ δ₁ := by
          change |lam₁ * (δ₁ • p_perim s₁).1| ≤ δ₁
          rw [abs_mul, abs_of_pos hlam₁_pos]
          nlinarith [hlam₁_mem.2, le_trans (le_max_left _ _) (le_of_eq hm), abs_nonneg ((δ₁ • p_perim s₁).1)]
        have h2 : |(lam₁ • (δ₁ • p_perim s₁)).2| ≤ δ₁ := by
          change |lam₁ * (δ₁ • p_perim s₁).2| ≤ δ₁
          rw [abs_mul, abs_of_pos hlam₁_pos]
          nlinarith [hlam₁_mem.2, le_trans (le_max_right _ _) (le_of_eq hm), abs_nonneg ((δ₁ • p_perim s₁).2)]
        exact hγ_bdry _ h1 h2
      have hu₂_sh : u₂ ∈ plTorusShell (1 / 2) (5 / 8) := by
        rw [hu₂_γ]; apply hSub_bdry_shell
        have hm := hPerim_δ₁ s₂ hs₂_c
        have h1 : |(lam₂ • (δ₁ • p_perim s₂)).1| ≤ δ₁ := by
          change |lam₂ * (δ₁ • p_perim s₂).1| ≤ δ₁
          rw [abs_mul, abs_of_pos hlam₂_pos]
          nlinarith [hlam₂_mem.2, le_trans (le_max_left _ _) (le_of_eq hm), abs_nonneg ((δ₁ • p_perim s₂).1)]
        have h2 : |(lam₂ • (δ₁ • p_perim s₂)).2| ≤ δ₁ := by
          change |lam₂ * (δ₁ • p_perim s₂).2| ≤ δ₁
          rw [abs_mul, abs_of_pos hlam₂_pos]
          nlinarith [hlam₂_mem.2, le_trans (le_max_right _ _) (le_of_eq hm), abs_nonneg ((δ₁ • p_perim s₂).2)]
        exact hγ_bdry _ h1 h2
      have hu_eq : u₁ = u₂ := hInj_ext hu₁_sh hu₂_sh hbu_eq
      rw [hu₁_γ, hu₂_γ] at hu_eq
      have hw_eq : (lam₁ * δ₁) • p_perim s₁ = (lam₂ * δ₁) • p_perim s₂ := by
        simpa only [smul_smul] using hγ_inj hu_eq
      have hmax_eq : lam₁ * δ₁ = lam₂ * δ₁ := by
        have h1 : max (|((lam₁ * δ₁) • p_perim s₁).1|) (|((lam₁ * δ₁) • p_perim s₁).2|) = lam₁ * δ₁ := by
          change max (|(lam₁ * δ₁) * (p_perim s₁).1|) (|(lam₁ * δ₁) * (p_perim s₁).2|) = lam₁ * δ₁
          rw [abs_mul (lam₁ * δ₁), abs_mul (lam₁ * δ₁), abs_of_pos (mul_pos hlam₁_pos hδ₁_pos),
            ← mul_max_of_nonneg _ _ (le_of_lt (mul_pos hlam₁_pos hδ₁_pos)), hPerim_max s₁ hs₁_c, mul_one]
        have h2 : max (|((lam₂ * δ₁) • p_perim s₂).1|) (|((lam₂ * δ₁) • p_perim s₂).2|) = lam₂ * δ₁ := by
          change max (|(lam₂ * δ₁) * (p_perim s₂).1|) (|(lam₂ * δ₁) * (p_perim s₂).2|) = lam₂ * δ₁
          rw [abs_mul (lam₂ * δ₁), abs_mul (lam₂ * δ₁), abs_of_pos (mul_pos hlam₂_pos hδ₁_pos),
            ← mul_max_of_nonneg _ _ (le_of_lt (mul_pos hlam₂_pos hδ₁_pos)), hPerim_max s₂ hs₂_c, mul_one]
        rw [← h1, hw_eq, h2]
      rw [hmax_eq] at hw_eq
      have hp_eq : p_perim s₁ = p_perim s₂ :=
        (smul_right_inj (mul_pos hlam₂_pos hδ₁_pos).ne').mp hw_eq
      exact hPerim_inj hs₁ hs₂ hp_eq
    have hψ_eq : ∀ s ∈ Set.Icc (0 : ℝ) 8, ∀ t ∈ Set.Icc (0 : ℝ) 8,
        ψ s = ψ t ↔ s = t ∨ (s = 0 ∧ t = 8) ∨ (s = 8 ∧ t = 0) := by
      intro s hs t ht
      constructor
      · intro h
        by_cases hs8 : s = 8
        · subst hs8
          by_cases ht8 : t = 8
          · exact Or.inl ht8.symm
          · rw [hψ_8] at h
            have ht0 : 0 = t := hψ_inj ⟨by norm_num, by norm_num⟩ ⟨ht.1, lt_of_le_of_ne ht.2 ht8⟩ h
            exact Or.inr (Or.inr ⟨rfl, ht0.symm⟩)
        · by_cases ht8 : t = 8
          · subst ht8; rw [hψ_8] at h
            have hs0 : s = 0 := hψ_inj ⟨hs.1, lt_of_le_of_ne hs.2 hs8⟩ ⟨by norm_num, by norm_num⟩ h
            exact Or.inr (Or.inl ⟨hs0, rfl⟩)
          · exact Or.inl (hψ_inj ⟨hs.1, lt_of_le_of_ne hs.2 hs8⟩ ⟨ht.1, lt_of_le_of_ne ht.2 ht8⟩ h)
      · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact hψ_8.symm
        · exact hψ_8
    
    have hCollar_bdry_iff : ∀ ρ ∈ Set.Ioo (0 : ℝ) r_col, ∀ q ∈ plCubeBdry 1,
        y₀ + ρ • q ∈ b_ext '' plTorusBdry (1 / 2) ↔ q ∈ ψ '' Set.Icc (0 : ℝ) 8 := by
      intro ρ ⟨hρ_pos, hρ_lt⟩ q hq_bdry
      constructor
      · rintro ⟨u, hu_bdry, hbu⟩
        have hFu : F u = ρ • q := by dsimp only [F]; rw [hbu, add_sub_cancel_left]
        have hNormFu : bdryCubeNorm (F u) = ρ := by
          rw [hFu, hNorm_smul, abs_of_pos hρ_pos, (hBdryCube_iff 1 q).mp hq_bdry, mul_one]
        have hu_W : u ∈ W_open := by
          by_contra hnotW
          have hle := hm_far_bound u ⟨hu_bdry, hnotW⟩
          linarith
        have hu_ne : u ≠ u₀ := by
          intro heq; rw [heq] at hNormFu
          have : F u₀ = 0 := by dsimp only [F]; rw [hbu₀, sub_self]
          rw [this, (hNorm_eq_zero_iff 0).mpr rfl] at hNormFu; linarith
        obtain ⟨w_rim, hw_rim_max, lam, hlam, hu_cone⟩ := hW_cone u ⟨hu_bdry, hu_W⟩ hu_ne
        have hwinv_max : max (|(δ₁⁻¹ • w_rim).1|) (|(δ₁⁻¹ • w_rim).2|) = 1 := by
          change max (|δ₁⁻¹ * w_rim.1|) (|δ₁⁻¹ * w_rim.2|) = 1
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ₁_pos),
            ← mul_max_of_nonneg _ _ (le_of_lt (inv_pos.mpr hδ₁_pos)), hw_rim_max]
          exact inv_mul_cancel₀ hδ₁_pos.ne'
        obtain ⟨s, hs_ico, hps⟩ := hPerim_surj (δ₁⁻¹ • w_rim) hwinv_max
        have hs_icc : s ∈ Set.Icc (0 : ℝ) 8 := ⟨hs_ico.1, le_of_lt hs_ico.2⟩
        have hw_eq : δ₁ • p_perim s = w_rim := by
          rw [hps, smul_smul, mul_inv_cancel₀ hδ₁_pos.ne', one_smul]
        have hβs : β_U s = γ_u w_rim := by dsimp only [β_U]; rw [hw_eq]
        rw [← hβs] at hu_cone
        have hray := hRay_bext (β_U s) (hβU_shell s hs_icc) (hβU_norm s hs_icc)
          lam ⟨le_of_lt hlam.1, le_of_lt hlam.2⟩
        rw [← hu_cone] at hray
        change F u = lam • F (β_U s) at hray
        rw [hFu] at hray
        have hnorm_eq : ρ = lam * bdryCubeNorm (F (β_U s)) := by
          have := congrArg bdryCubeNorm hray
          rw [hNorm_smul, hNorm_smul, abs_of_pos hρ_pos, abs_of_pos hlam.1,
            (hBdryCube_iff 1 q).mp hq_bdry, mul_one] at this
          exact this
        refine ⟨s, hs_icc, ?_⟩
        dsimp only [ψ, π_cube]
        have hsm : ρ • q = ρ • ((bdryCubeNorm (F (β_U s)))⁻¹ • F (β_U s)) := by
          have hpos_Fs : 0 < bdryCubeNorm (F (β_U s)) := lt_of_lt_of_le hr_col_pos (hNormF_ge s hs_icc)
          conv_rhs => rw [smul_smul, hnorm_eq, mul_assoc, mul_inv_cancel₀ hpos_Fs.ne', mul_one]
          exact hray
        exact ((smul_right_inj hρ_pos.ne').mp hsm).symm
      · rintro ⟨s, hs, rfl⟩
        let r_s := bdryCubeNorm (F (β_U s))
        have hrs_ge : r_col ≤ r_s := hNormF_ge s hs
        have hrs_pos : 0 < r_s := lt_of_lt_of_le hr_col_pos hrs_ge
        let lam : ℝ := ρ / r_s
        have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt (div_pos hρ_pos hrs_pos), (div_le_one hrs_pos).mpr (le_of_lt (lt_of_lt_of_le hρ_lt hrs_ge))⟩
        have hlam_pos : 0 < lam := div_pos hρ_pos hrs_pos
        let u_lam := u₀ + lam • (β_U s - u₀)
        refine ⟨u_lam, ?_, ?_⟩
        · have hm := hPerim_δ₁ s hs
          have hγeq := (hγ_ray _ (le_trans (le_max_left _ _) (le_of_eq hm))
            (le_trans (le_max_right _ _) (le_of_eq hm)) lam hlam_mem).symm
          dsimp only [u_lam, β_U]; rw [hγeq]
          have h1 : |(lam • (δ₁ • p_perim s)).1| ≤ δ₁ := by
            change |lam * (δ₁ • p_perim s).1| ≤ δ₁
            rw [abs_mul, abs_of_pos hlam_pos]
            nlinarith [hlam_mem.2, le_trans (le_max_left _ _) (le_of_eq hm), abs_nonneg ((δ₁ • p_perim s).1)]
          have h2 : |(lam • (δ₁ • p_perim s)).2| ≤ δ₁ := by
            change |lam * (δ₁ • p_perim s).2| ≤ δ₁
            rw [abs_mul, abs_of_pos hlam_pos]
            nlinarith [hlam_mem.2, le_trans (le_max_right _ _) (le_of_eq hm), abs_nonneg ((δ₁ • p_perim s).2)]
          exact hγ_bdry _ h1 h2
        · have hray := hRay_bext (β_U s) (hβU_shell s hs) (hβU_norm s hs) lam hlam_mem
          have hlin : b_ext u_lam = y₀ + lam • F (β_U s) := eq_add_of_sub_eq' hray
          rw [hlin]; dsimp only [ψ, π_cube, lam]
          rw [smul_smul, div_eq_mul_inv]
    have hExt_ray : ∀ ρ ∈ Set.Ioo (0 : ℝ) r_col,
        y₀ + ρ • q_ext ∈ b_ext '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2)) := by
      intro ρ ⟨hρ_pos, hρ_lt⟩
      let lam : ℝ := ρ / r_ext
      have hlam_pos : 0 < lam := div_pos hρ_pos hr_ext_pos
      have hlam_le1 : lam ≤ 1 := (div_le_one hr_ext_pos).mpr (le_of_lt (lt_of_lt_of_le hρ_lt hrc_ext))
      refine ⟨u₀ + lam • (u_ext - u₀), hu_ext_shell lam ⟨hlam_pos, hlam_le1⟩, ?_⟩
      have hray := hRay_bext u_ext hu_ext_mem.1 hu_ext_norm lam ⟨le_of_lt hlam_pos, hlam_le1⟩
      have hlin : b_ext (u₀ + lam • (u_ext - u₀)) = y₀ + lam • F u_ext := eq_add_of_sub_eq' hray
      rw [hlin]; dsimp only [q_ext, π_cube, lam]
      rw [smul_smul, div_eq_mul_inv]
    exact ⟨r_col, q_ext, hr_col_pos, hβU_shell, hNormF_ge, hψ_8, hψ_eq,
      hCollar_bdry_iff, hq_ext_bdry, hExt_ray⟩

  
  obtain ⟨L_verts, hLoopSimp, hLoopImg⟩ :
      ∃ L_verts : List R3,
        bdryIsFaceSimpleLoop3D L_verts ∧
        bdryLoopSet3D L_verts = ψ '' Set.Icc (0 : ℝ) 8 := by
    let chooseAff : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if hH : H ∈ cells_ext then Classical.choose (hAff_ext H hH)
      else AffineMap.const ℝ R3 0
    have hChooseAff_eq : ∀ H ∈ cells_ext, Set.EqOn b_ext (chooseAff H) (polyCellSet H) := by
      intro H hH
      dsimp only [chooseAff]
      simp only [hH, ↓reduceDIte]
      exact Classical.choose_spec (hAff_ext H hH)
    let evalOct : Fin 9 → R3 → ℝ := fun r z =>
      if r.val = 0 then z 0
      else if r.val = 1 then z 1
      else if r.val = 2 then z 2
      else if r.val = 3 then z 0 - z 1
      else if r.val = 4 then z 0 + z 1
      else if r.val = 5 then z 0 - z 2
      else if r.val = 6 then z 0 + z 2
      else if r.val = 7 then z 1 - z 2
      else z 1 + z 2
    have hEvalOct_lin : ∀ (r : Fin 9) (v₀ v₁ : R3) (θ : ℝ),
        evalOct r ((1 - θ) • v₀ + θ • v₁) = (1 - θ) * evalOct r v₀ + θ * evalOct r v₁ := by
      intro r v₀ v₁ θ
      have h0 : ((1 - θ) • v₀ + θ • v₁) 0 = (1 - θ) * v₀ 0 + θ * v₁ 0 := by simp
      have h1 : ((1 - θ) • v₀ + θ • v₁) 1 = (1 - θ) * v₀ 1 + θ * v₁ 1 := by simp
      have h2 : ((1 - θ) • v₀ + θ • v₁) 2 = (1 - θ) * v₀ 2 + θ * v₁ 2 := by simp
      dsimp only [evalOct]
      split_ifs <;> linarith
    have hEvalOct_dom : ∀ (z_m z : R3) (k : Fin 3) (σ : ℝ),
        (σ = 1 ∨ σ = -1) →
        (∀ r : Fin 9,
          (evalOct r z_m ≤ 0 → evalOct r z ≤ 0) ∧
          (0 ≤ evalOct r z_m → 0 ≤ evalOct r z)) →
        (∀ j : Fin 3, |z_m j| ≤ σ * z_m k) →
        ∀ j : Fin 3, |z j| ≤ σ * z k := by
      intro z_m z k σ hσ hSign hMid
      have hs0 : (z_m 0 ≤ 0 → z 0 ≤ 0) ∧ (0 ≤ z_m 0 → 0 ≤ z 0) := hSign ⟨0, by decide⟩
      have hs1 : (z_m 1 ≤ 0 → z 1 ≤ 0) ∧ (0 ≤ z_m 1 → 0 ≤ z 1) := hSign ⟨1, by decide⟩
      have hs2 : (z_m 2 ≤ 0 → z 2 ≤ 0) ∧ (0 ≤ z_m 2 → 0 ≤ z 2) := hSign ⟨2, by decide⟩
      have hs3 : (z_m 0 - z_m 1 ≤ 0 → z 0 - z 1 ≤ 0) ∧ (0 ≤ z_m 0 - z_m 1 → 0 ≤ z 0 - z 1) := hSign ⟨3, by decide⟩
      have hs4 : (z_m 0 + z_m 1 ≤ 0 → z 0 + z 1 ≤ 0) ∧ (0 ≤ z_m 0 + z_m 1 → 0 ≤ z 0 + z 1) := hSign ⟨4, by decide⟩
      have hs5 : (z_m 0 - z_m 2 ≤ 0 → z 0 - z 2 ≤ 0) ∧ (0 ≤ z_m 0 - z_m 2 → 0 ≤ z 0 - z 2) := hSign ⟨5, by decide⟩
      have hs6 : (z_m 0 + z_m 2 ≤ 0 → z 0 + z 2 ≤ 0) ∧ (0 ≤ z_m 0 + z_m 2 → 0 ≤ z 0 + z 2) := hSign ⟨6, by decide⟩
      have hs7 : (z_m 1 - z_m 2 ≤ 0 → z 1 - z 2 ≤ 0) ∧ (0 ≤ z_m 1 - z_m 2 → 0 ≤ z 1 - z 2) := hSign ⟨7, by decide⟩
      have hs8 : (z_m 1 + z_m 2 ≤ 0 → z 1 + z 2 ≤ 0) ∧ (0 ≤ z_m 1 + z_m 2 → 0 ≤ z 1 + z 2) := hSign ⟨8, by decide⟩
      fin_cases k <;> rcases hσ with rfl | rfl
      · have hm0 : -(1 * z_m 0) ≤ z_m 0 ∧ z_m 0 ≤ 1 * z_m 0 := abs_le.mp (hMid 0)
        have hm1 : -(1 * z_m 0) ≤ z_m 1 ∧ z_m 1 ≤ 1 * z_m 0 := abs_le.mp (hMid 1)
        have hm2 : -(1 * z_m 0) ≤ z_m 2 ∧ z_m 2 ≤ 1 * z_m 0 := abs_le.mp (hMid 2)
        have a0 : 0 ≤ z 0 := hs0.2 (by linarith)
        have a3 : 0 ≤ z 0 - z 1 := hs3.2 (by linarith)
        have a4 : 0 ≤ z 0 + z 1 := hs4.2 (by linarith)
        have a5 : 0 ≤ z 0 - z 2 := hs5.2 (by linarith)
        have a6 : 0 ≤ z 0 + z 2 := hs6.2 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ 1 * z 0
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 : -(-1 * z_m 0) ≤ z_m 0 ∧ z_m 0 ≤ -1 * z_m 0 := abs_le.mp (hMid 0)
        have hm1 : -(-1 * z_m 0) ≤ z_m 1 ∧ z_m 1 ≤ -1 * z_m 0 := abs_le.mp (hMid 1)
        have hm2 : -(-1 * z_m 0) ≤ z_m 2 ∧ z_m 2 ≤ -1 * z_m 0 := abs_le.mp (hMid 2)
        have a0 : z 0 ≤ 0 := hs0.1 (by linarith)
        have a3 : z 0 - z 1 ≤ 0 := hs3.1 (by linarith)
        have a4 : z 0 + z 1 ≤ 0 := hs4.1 (by linarith)
        have a5 : z 0 - z 2 ≤ 0 := hs5.1 (by linarith)
        have a6 : z 0 + z 2 ≤ 0 := hs6.1 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ -1 * z 0
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 : -(1 * z_m 1) ≤ z_m 0 ∧ z_m 0 ≤ 1 * z_m 1 := abs_le.mp (hMid 0)
        have hm1 : -(1 * z_m 1) ≤ z_m 1 ∧ z_m 1 ≤ 1 * z_m 1 := abs_le.mp (hMid 1)
        have hm2 : -(1 * z_m 1) ≤ z_m 2 ∧ z_m 2 ≤ 1 * z_m 1 := abs_le.mp (hMid 2)
        have a1 : 0 ≤ z 1 := hs1.2 (by linarith)
        have a3 : z 0 - z 1 ≤ 0 := hs3.1 (by linarith)
        have a4 : 0 ≤ z 0 + z 1 := hs4.2 (by linarith)
        have a7 : 0 ≤ z 1 - z 2 := hs7.2 (by linarith)
        have a8 : 0 ≤ z 1 + z 2 := hs8.2 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ 1 * z 1
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 : -(-1 * z_m 1) ≤ z_m 0 ∧ z_m 0 ≤ -1 * z_m 1 := abs_le.mp (hMid 0)
        have hm1 : -(-1 * z_m 1) ≤ z_m 1 ∧ z_m 1 ≤ -1 * z_m 1 := abs_le.mp (hMid 1)
        have hm2 : -(-1 * z_m 1) ≤ z_m 2 ∧ z_m 2 ≤ -1 * z_m 1 := abs_le.mp (hMid 2)
        have a1 : z 1 ≤ 0 := hs1.1 (by linarith)
        have a3 : 0 ≤ z 0 - z 1 := hs3.2 (by linarith)
        have a4 : z 0 + z 1 ≤ 0 := hs4.1 (by linarith)
        have a7 : z 1 - z 2 ≤ 0 := hs7.1 (by linarith)
        have a8 : z 1 + z 2 ≤ 0 := hs8.1 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ -1 * z 1
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 : -(1 * z_m 2) ≤ z_m 0 ∧ z_m 0 ≤ 1 * z_m 2 := abs_le.mp (hMid 0)
        have hm1 : -(1 * z_m 2) ≤ z_m 1 ∧ z_m 1 ≤ 1 * z_m 2 := abs_le.mp (hMid 1)
        have hm2 : -(1 * z_m 2) ≤ z_m 2 ∧ z_m 2 ≤ 1 * z_m 2 := abs_le.mp (hMid 2)
        have a2 : 0 ≤ z 2 := hs2.2 (by linarith)
        have a5 : z 0 - z 2 ≤ 0 := hs5.1 (by linarith)
        have a6 : 0 ≤ z 0 + z 2 := hs6.2 (by linarith)
        have a7 : z 1 - z 2 ≤ 0 := hs7.1 (by linarith)
        have a8 : 0 ≤ z 1 + z 2 := hs8.2 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ 1 * z 2
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 : -(-1 * z_m 2) ≤ z_m 0 ∧ z_m 0 ≤ -1 * z_m 2 := abs_le.mp (hMid 0)
        have hm1 : -(-1 * z_m 2) ≤ z_m 1 ∧ z_m 1 ≤ -1 * z_m 2 := abs_le.mp (hMid 1)
        have hm2 : -(-1 * z_m 2) ≤ z_m 2 ∧ z_m 2 ≤ -1 * z_m 2 := abs_le.mp (hMid 2)
        have a2 : z 2 ≤ 0 := hs2.1 (by linarith)
        have a5 : 0 ≤ z 0 - z 2 := hs5.2 (by linarith)
        have a6 : z 0 + z 2 ≤ 0 := hs6.1 (by linarith)
        have a7 : 0 ≤ z 1 - z 2 := hs7.2 (by linarith)
        have a8 : z 1 + z 2 ≤ 0 := hs8.1 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ -1 * z 2
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    
    have hRootFreeSign : ∀ (v₀ v₁ θ_a θ_b : ℝ),
        0 ≤ θ_a → θ_a < θ_b → θ_b ≤ 1 →
        (v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
          ¬ (θ_a < -v₀ / (v₁ - v₀) ∧ -v₀ / (v₁ - v₀) < θ_b)) →
        (1 - (θ_a + θ_b) / 2) * v₀ + ((θ_a + θ_b) / 2) * v₁ ≤ 0 →
        ∀ θ ∈ Set.Icc θ_a θ_b, (1 - θ) * v₀ + θ * v₁ ≤ 0 := by
      intro v₀ v₁ θ_a θ_b hθa0 hθab hθb1 hno_root hmid θ ⟨hθlo, hθhi⟩
      by_cases hveq : v₁ = v₀
      · rw [hveq] at hmid ⊢
        linarith
      · let d : ℝ := v₁ - v₀
        have hd : d ≠ 0 := sub_ne_zero.mpr hveq
        let r : ℝ := -v₀ / d
        have hrd : r * d = -v₀ := div_mul_cancel₀ (-v₀) hd
        let θ_m : ℝ := (θ_a + θ_b) / 2
        let fm : ℝ := v₀ + θ_m * d
        have hmid' : fm ≤ 0 := by dsimp only [fm, θ_m, d]; linarith
        have hm_ne0 : fm ≠ 0 := by
          intro hz
          have hr_eq : -v₀ / (v₁ - v₀) = θ_m := by
            apply mul_right_cancel₀ hd
            change r * d = θ_m * d
            rw [hrd]; dsimp only [fm] at hz; linarith
          exact hno_root hveq (by rw [hr_eq]; dsimp only [θ_m]; linarith)
            (by rw [hr_eq]; dsimp only [θ_m]; linarith)
            ⟨by rw [hr_eq]; dsimp only [θ_m]; linarith,
             by rw [hr_eq]; dsimp only [θ_m]; linarith⟩
        have hm_neg : fm < 0 := lt_of_le_of_ne hmid' hm_ne0
        by_contra hpos_not
        let ft : ℝ := v₀ + θ * d
        have hft_pos : 0 < ft := by dsimp only [ft, d]; linarith
        have hrel : (ft - fm) * r = ft * θ_m - fm * θ := by
          apply mul_right_cancel₀ hd
          calc ((ft - fm) * r) * d = (ft - fm) * (r * d) := by ring
            _ = (ft - fm) * (-v₀) := by rw [hrd]
            _ = (ft * θ_m - fm * θ) * d := by dsimp only [ft, fm]; ring
        have hden_pos : 0 < ft - fm := by linarith
        have hr_gt_a : θ_a < r := by
          have : (ft - fm) * θ_a < (ft - fm) * r := by
            rw [hrel]; dsimp only [θ_m]; nlinarith [hft_pos, hm_neg, hθab, hθlo, hθhi]
          exact lt_of_mul_lt_mul_left this (le_of_lt hden_pos)
        have hr_lt_b : r < θ_b := by
          have : (ft - fm) * r < (ft - fm) * θ_b := by
            rw [hrel]; dsimp only [θ_m]; nlinarith [hft_pos, hm_neg, hθab, hθlo, hθhi]
          exact lt_of_mul_lt_mul_left this (le_of_lt hden_pos)
        exact hno_root hveq (by change 0 < r; linarith) (by change r < 1; linarith) ⟨hr_gt_a, hr_lt_b⟩
    
    let addRoot : ℕ → ℝ → ℝ → List ℝ := fun m v₀ v₁ =>
      if v₁ ≠ v₀ ∧ 0 < -v₀ / (v₁ - v₀) ∧ -v₀ / (v₁ - v₀) < 1 then
        [(m : ℝ) + (-v₀ / (v₁ - v₀))]
      else []
    have hAddRoot_sub : ∀ (m : ℕ), m < 8 → ∀ v₀ v₁ : ℝ, ∀ x ∈ addRoot m v₀ v₁, x ∈ Set.Icc (0 : ℝ) 8 := by
      intro m hm v₀ v₁ x hx
      have hm_le7 : (m : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hm
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      dsimp only [addRoot] at hx
      split_ifs at hx with hc
      · simp only [List.mem_singleton] at hx
        rw [hx]
        exact ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩
      · simp at hx
    have hAddRoot_mem : ∀ (m : ℕ) (v₀ v₁ : ℝ),
        v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
        (m : ℝ) + (-v₀ / (v₁ - v₀)) ∈ addRoot m v₀ v₁ := by
      intro m v₀ v₁ hne h0 h1
      dsimp only [addRoot]
      split_ifs with hc
      · exact List.mem_singleton.mpr rfl
      · exact False.elim (hc ⟨hne, h0, h1⟩)
    let rawPts : List ℝ :=
      ((List.range 9).map (fun k : ℕ => (k : ℝ))) ++
      (List.finRange 8).flatMap (fun m =>
        let u0 := β_U (m.val : ℝ)
        let u1 := β_U ((m.val : ℝ) + 1)
        cells_ext.flatMap (fun H =>
          (H.flatMap (fun p =>
            addRoot m.val (inner ℝ p.1 u0 - p.2) (inner ℝ p.1 u1 - p.2))) ++
          (List.finRange 9).flatMap (fun r =>
            addRoot m.val (evalOct r (chooseAff H u0 - y₀)) (evalOct r (chooseAff H u1 - y₀)))))
    let S : Finset ℝ := rawPts.toFinset
    have hS_int : ∀ (k : ℕ), k ≤ 8 → (k : ℝ) ∈ S := by
      intro k hk
      rw [List.mem_toFinset]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
    have hS_bounds : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 8 := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rcases List.mem_append.mp hx with hint | hroots
      · rcases List.mem_map.mp hint with ⟨k, hk, rfl⟩
        have hk8 : k ≤ 8 := by have := List.mem_range.mp hk; omega
        exact ⟨Nat.cast_nonneg k, by exact_mod_cast hk8⟩
      · rcases List.mem_flatMap.mp hroots with ⟨m, _, hm_mem⟩
        rcases List.mem_flatMap.mp hm_mem with ⟨H, _, hH_mem⟩
        rcases List.mem_append.mp hH_mem with hp_mem | hr_mem
        · rcases List.mem_flatMap.mp hp_mem with ⟨p, _, hp_root⟩
          exact hAddRoot_sub m.val m.isLt _ _ x hp_root
        · rcases List.mem_flatMap.mp hr_mem with ⟨r, _, hr_root⟩
          exact hAddRoot_sub m.val m.isLt _ _ x hr_root
    have hS_cell : ∀ (m : Fin 8), ∀ H ∈ cells_ext, ∀ p ∈ H,
        let v₀ := inner ℝ p.1 (β_U (m.val : ℝ)) - p.2
        let v₁ := inner ℝ p.1 (β_U ((m.val : ℝ) + 1)) - p.2
        v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
        (m.val : ℝ) + (-v₀ / (v₁ - v₀)) ∈ S := by
      intro m H hH p hp v₀ v₁ hne h0 h1
      rw [List.mem_toFinset]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩)
      refine List.mem_flatMap.mpr ⟨H, hH, List.mem_append_left _ ?_⟩
      exact List.mem_flatMap.mpr ⟨p, hp, hAddRoot_mem m.val v₀ v₁ hne h0 h1⟩
    have hS_oct : ∀ (m : Fin 8), ∀ H ∈ cells_ext, ∀ r : Fin 9,
        let v₀ := evalOct r (chooseAff H (β_U (m.val : ℝ)) - y₀)
        let v₁ := evalOct r (chooseAff H (β_U ((m.val : ℝ) + 1)) - y₀)
        v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
        (m.val : ℝ) + (-v₀ / (v₁ - v₀)) ∈ S := by
      intro m H hH r v₀ v₁ hne h0 h1
      rw [List.mem_toFinset]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩)
      refine List.mem_flatMap.mpr ⟨H, hH, List.mem_append_right _ ?_⟩
      exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hAddRoot_mem m.val v₀ v₁ hne h0 h1⟩
    
    obtain ⟨ts, N, hts_len5, hN_ge3, hts_len_N, hts_lt, hts_le_idx, hts_bounds,
        hts_0_eq, hts_N_eq, hts_1_le, hts_N1_ge, hts_no_between⟩ :
        ∃ (ts : List ℝ) (N : ℕ),
          5 ≤ ts.length ∧
          3 ≤ N ∧
          ts.length = N + 1 ∧
          (∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i]'hi < ts[j]'hj) ∧
          (∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i ≤ j → ts[i]'hi ≤ ts[j]'hj) ∧
          (∀ (k : ℕ) (hk : k < ts.length), ts[k]'hk ∈ Set.Icc (0 : ℝ) 8) ∧
          (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
          (∀ hN : N < ts.length, ts[N]'hN = 8) ∧
          (∀ h1 : 1 < ts.length, ts[1]'h1 ≤ 1) ∧
          (∀ hN1 : N - 1 < ts.length, 7 ≤ ts[N - 1]'hN1) ∧
          (∀ (i : ℕ) (hi1 : i + 1 < ts.length) (x : ℝ),
            x ∈ S → ¬ (ts[i]'(Nat.lt_of_succ_lt hi1) < x ∧ x < ts[i + 1]'hi1)) := by
      let ts : List ℝ := S.sort (· ≤ ·)
      have hts_mem : ∀ x : ℝ, x ∈ ts ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
      have hts_le : List.Pairwise (· ≤ ·) ts := Finset.pairwise_sort S (· ≤ ·)
      have hts_ne : List.Pairwise (· ≠ ·) ts :=
        List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·))
      have hts_lt : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
          i < j → ts[i]'hi < ts[j]'hj :=
        fun i j hi hj hij =>
          lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hts_le) i j hi hj hij)
            ((List.pairwise_iff_getElem.mp hts_ne) i j hi hj hij)
      have hts_le_idx : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
          i ≤ j → ts[i]'hi ≤ ts[j]'hj := by
        intro i j hi hj hij
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact le_of_lt (hts_lt i j hi hj hlt)
        · exact le_rfl
      have hts_bounds : ∀ (k : ℕ) (hk : k < ts.length), ts[k]'hk ∈ Set.Icc (0 : ℝ) 8 := by
        intro k hk
        have hmem : ts[k]'hk ∈ ts := List.getElem_mem hk
        exact hS_bounds _ ((hts_mem _).mp hmem)
      obtain ⟨idx0, hidx0_lt, hidx0_eq⟩ := List.mem_iff_getElem.mp ((hts_mem 0).mpr (by simpa using hS_int 0 (by decide)))
      obtain ⟨idx1, hidx1_lt, hidx1_eq⟩ := List.mem_iff_getElem.mp ((hts_mem 1).mpr (by simpa using hS_int 1 (by decide)))
      obtain ⟨idx2, hidx2_lt, hidx2_eq⟩ := List.mem_iff_getElem.mp ((hts_mem 2).mpr (by simpa using hS_int 2 (by decide)))
      obtain ⟨idx7, hidx7_lt, hidx7_eq⟩ := List.mem_iff_getElem.mp ((hts_mem 7).mpr (by simpa using hS_int 7 (by decide)))
      obtain ⟨idx8, hidx8_lt, hidx8_eq⟩ := List.mem_iff_getElem.mp ((hts_mem 8).mpr (by simpa using hS_int 8 (by decide)))
      have h01 : idx0 < idx1 := by
        by_contra h; have := hts_le_idx idx1 idx0 hidx1_lt hidx0_lt (by omega); linarith
      have h12 : idx1 < idx2 := by
        by_contra h; have := hts_le_idx idx2 idx1 hidx2_lt hidx1_lt (by omega); linarith
      have h27 : idx2 < idx7 := by
        by_contra h; have := hts_le_idx idx7 idx2 hidx7_lt hidx2_lt (by omega); linarith
      have h78 : idx7 < idx8 := by
        by_contra h; have := hts_le_idx idx8 idx7 hidx8_lt hidx7_lt (by omega); linarith
      have hts_len5 : 5 ≤ ts.length := by omega
      let N : ℕ := ts.length - 1
      have hN_ge3 : 3 ≤ N := by dsimp only [N]; omega
      have hts_len_N : ts.length = N + 1 := by dsimp only [N]; omega
      have h0_eq : ∀ h0 : 0 < ts.length, ts[0]'h0 = 0 := by
        intro h0
        linarith [(hts_bounds 0 h0).1, hts_le_idx 0 idx0 h0 hidx0_lt (by omega)]
      have hN_eq : ∀ hN : N < ts.length, ts[N]'hN = 8 := by
        intro hN
        linarith [(hts_bounds N hN).2, hts_le_idx idx8 N hidx8_lt hN (by omega)]
      have h1_le : ∀ h1 : 1 < ts.length, ts[1]'h1 ≤ 1 := by
        intro h1
        have hp1 : 1 ≤ idx1 := by
          by_contra h; have hz : idx1 = 0 := by omega
          subst hz; linarith [h0_eq hidx1_lt, hidx1_eq]
        linarith [hts_le_idx 1 idx1 h1 hidx1_lt hp1, hidx1_eq]
      have hN1_ge : ∀ hN1 : N - 1 < ts.length, 7 ≤ ts[N - 1]'hN1 := by
        intro hN1
        have hp7 : idx7 ≤ N - 1 := by
          by_contra h; have heq : idx7 = N := by omega
          subst heq; linarith [hN_eq hidx7_lt, hidx7_eq]
        linarith [hts_le_idx idx7 (N - 1) hidx7_lt hN1 hp7, hidx7_eq]
      have hts_no_between : ∀ (i : ℕ) (hi1 : i + 1 < ts.length) (x : ℝ),
          x ∈ S → ¬ (ts[i]'(Nat.lt_of_succ_lt hi1) < x ∧ x < ts[i + 1]'hi1) := by
        intro i hi1 x hxS ⟨hlo, hhi⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ((hts_mem x).mpr hxS)
        rcases lt_trichotomy p i with hpi | rfl | hip
        · linarith [hts_lt p i hp (Nat.lt_of_succ_lt hi1) hpi]
        · linarith
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hip) with hp1 | hp1
          · linarith [hts_lt (i + 1) p hi1 hp hp1]
          · subst hp1; linarith
      exact ⟨ts, N, hts_len5, hN_ge3, hts_len_N, hts_lt, hts_le_idx, hts_bounds,
        h0_eq, hN_eq, h1_le, hN1_ge, hts_no_between⟩

    
    obtain ⟨L_verts, hL_len, hL_get, hL_next⟩ :
        ∃ (L_verts : List R3) (_hL_len : L_verts.length = N),
          (∀ i : Fin N, L_verts[i.val]'(by omega) = ψ (ts[i.val]'(by omega))) ∧
          (∀ i : Fin N,
            L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega)) =
              ψ (ts[i.val + 1]'(by omega))) := by
      let L_v : List R3 := List.ofFn (fun i : Fin N => ψ (ts[i.val]'(by omega)))
      have hlen : L_v.length = N := List.length_ofFn
      have hget : ∀ i : Fin N, L_v[i.val]'(by rw [hlen]; exact i.isLt) = ψ (ts[i.val]'(by omega)) := by
        intro i; simp [L_v]
      refine ⟨L_v, hlen, hget, ?_⟩
      intro i
      by_cases hlast : i.val + 1 < N
      · have hmod : (i.val + 1) % L_v.length = i.val + 1 := by
          rw [hlen]; exact Nat.mod_eq_of_lt hlast
        have hg := hget ⟨i.val + 1, hlast⟩
        simpa only [hmod] using hg
      · have heqN : i.val + 1 = N := by omega
        have hmod : (i.val + 1) % L_v.length = 0 := by rw [hlen, heqN, Nat.mod_self]
        have hg0 := hget ⟨0, by omega⟩
        simp only [hmod]
        rw [hg0]
        simp only [heqN, hts_0_eq (by omega), hts_N_eq (by omega), hψ_8]

    have hSeg_prop : ∀ i : Fin N,
        let a_i := ts[i.val]'(by omega)
        let b_i := ts[i.val + 1]'(by omega)
        let u_lo := L_verts[i.val]'(by rw [hL_len]; exact i.isLt)
        let u_hi := L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (by rw [hL_len]; omega))
        segment ℝ u_lo u_hi = ψ '' Set.Icc a_i b_i ∧
        ∃ (k : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
          ∀ q ∈ segment ℝ u_lo u_hi, q ∈ closedCube3 1 ∧ q k = σ := by
      intro i
      have hi1 : i.val + 1 < ts.length := by omega
      let a_i : ℝ := ts[i.val]'(by omega)
      let b_i : ℝ := ts[i.val + 1]'hi1
      have hab_lt : a_i < b_i := hts_lt i.val (i.val + 1) (by omega) hi1 (by omega)
      have ha_0 : 0 ≤ a_i := (hts_bounds i.val (by omega)).1
      have hb_8 : b_i ≤ 8 := (hts_bounds (i.val + 1) hi1).2
      have ha_lt8 : a_i < 8 := lt_of_lt_of_le hab_lt hb_8
      
      have hex_m : ∃ m : Fin 8, (m.val : ℝ) ≤ a_i ∧ b_i ≤ (m.val : ℝ) + 1 := by
        have hex_nat : ∃ (m : ℕ), m < 8 ∧ (m : ℝ) ≤ a_i ∧ a_i < ((m + 1 : ℕ) : ℝ) := by
          by_contra hall
          have h_ind : ∀ (k : ℕ), k ≤ 8 → (k : ℝ) ≤ a_i := by
            intro k hk
            induction k with
            | zero => simpa using ha_0
            | succ k ih =>
              by_contra hlt
              exact hall ⟨k, by omega, ih (by omega), lt_of_not_ge hlt⟩
          have h8 := h_ind 8 le_rfl
          norm_num at h8; linarith
        obtain ⟨m, hm8, hma, ham1⟩ := hex_nat
        refine ⟨⟨m, hm8⟩, hma, ?_⟩
        by_contra hb_gt
        have hm1_S : ((m + 1 : ℕ) : ℝ) ∈ S := hS_int (m + 1) (by omega)
        have hlt_b : ((m + 1 : ℕ) : ℝ) < b_i := by
          push_cast at *; linarith
        exact hts_no_between i.val hi1 ((m + 1 : ℕ) : ℝ) hm1_S ⟨ham1, hlt_b⟩
      obtain ⟨m, hma, hbm⟩ := hex_m
      let θ_a : ℝ := a_i - (m.val : ℝ)
      let θ_b : ℝ := b_i - (m.val : ℝ)
      have hθa0 : 0 ≤ θ_a := by dsimp only [θ_a]; linarith
      have hθab : θ_a < θ_b := by dsimp only [θ_a, θ_b]; linarith
      have hθb1 : θ_b ≤ 1 := by dsimp only [θ_b]; linarith
      let s_mid : ℝ := (a_i + b_i) / 2
      let θ_mid : ℝ := (θ_a + θ_b) / 2
      have hsmid_icc : s_mid ∈ Set.Icc (0 : ℝ) 8 := by dsimp only [s_mid]; exact ⟨by linarith, by linarith⟩
      have hsmid_eq : s_mid = (m.val : ℝ) + θ_mid := by dsimp only [s_mid, θ_mid, θ_a, θ_b]; ring
      
      have hmid_part : β_U s_mid ∈ {x : R3 | ∃ H ∈ cells_ext, x ∈ polyCellSet H} := by
        rw [← hPart_ext.2.2]; exact hβU_shell s_mid hsmid_icc
      obtain ⟨H_star, hH_star, hmid_Hstar⟩ := hmid_part
      let u_m0 : R3 := β_U (m.val : ℝ)
      let u_m1 : R3 := β_U ((m.val : ℝ) + 1)
      have hSub_Hstar : ∀ θ ∈ Set.Icc θ_a θ_b, β_U ((m.val : ℝ) + θ) ∈ polyCellSet H_star := by
        intro θ hθ p hp
        have hθ_01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hθa0 hθ.1, le_trans hθ.2 hθb1⟩
        have hθm_01 : θ_mid ∈ Set.Icc (0 : ℝ) 1 := by dsimp only [θ_mid]; exact ⟨by linarith, by linarith⟩
        let v₀ : ℝ := inner ℝ p.1 u_m0 - p.2
        let v₁ : ℝ := inner ℝ p.1 u_m1 - p.2
        have hno_r : v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
            ¬ (θ_a < -v₀ / (v₁ - v₀) ∧ -v₀ / (v₁ - v₀) < θ_b) := by
          intro hne h0 h1 ⟨hlo, hhi⟩
          have hmemS := hS_cell m H_star hH_star p hp hne h0 h1
          exact hts_no_between i.val hi1 ((m.val : ℝ) + (-v₀ / (v₁ - v₀))) hmemS
            ⟨by dsimp only [θ_a] at hlo; linarith, by dsimp only [θ_b] at hhi; linarith⟩
        have hmid_val : (1 - θ_mid) * v₀ + θ_mid * v₁ ≤ 0 := by
          have hseg := hβU_seg m θ_mid hθm_01
          have hle := hmid_Hstar p hp
          rw [hsmid_eq, hseg, inner_add_right, inner_smul_right, inner_smul_right] at hle
          dsimp only [v₀, v₁, u_m0, u_m1]; linarith
        have hθ_val := hRootFreeSign v₀ v₁ θ_a θ_b hθa0 hθab hθb1 hno_r hmid_val θ hθ
        rw [hβU_seg m θ hθ_01, inner_add_right, inner_smul_right, inner_smul_right]
        dsimp only [v₀, v₁, u_m0, u_m1] at hθ_val; linarith
      
      let A_star := chooseAff H_star
      let w_m0 : R3 := A_star u_m0 - y₀
      let w_m1 : R3 := A_star u_m1 - y₀
      have hF_lin_θ : ∀ θ ∈ Set.Icc θ_a θ_b,
          F (β_U ((m.val : ℝ) + θ)) = (1 - θ) • w_m0 + θ • w_m1 := by
        intro θ hθ
        have hθ_01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hθa0 hθ.1, le_trans hθ.2 hθb1⟩
        have hmem := hSub_Hstar θ hθ
        have heq_b : b_ext (β_U ((m.val : ℝ) + θ)) = A_star (β_U ((m.val : ℝ) + θ)) :=
          hChooseAff_eq H_star hH_star hmem
        have haff : A_star ((1 - θ) • u_m0 + θ • u_m1) = (1 - θ) • A_star u_m0 + θ • A_star u_m1 := by
          rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        dsimp only [F, w_m0, w_m1]
        rw [heq_b, hβU_seg m θ hθ_01, haff]
        ext j; simp; ring
      
      let z_mid : R3 := F (β_U s_mid)
      have hex_dom_mid : ∃ (k : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
          ∀ j : Fin 3, |z_mid j| ≤ σ * z_mid k := by
        have hmax_achieve : ∃ k : Fin 3, bdryCubeNorm z_mid = |z_mid k| := by
          dsimp only [bdryCubeNorm]
          rcases max_choice (max (|z_mid 0|) (|z_mid 1|)) (|z_mid 2|) with h01 | h2
          · rw [h01]
            rcases max_choice (|z_mid 0|) (|z_mid 1|) with h0 | h1
            · exact ⟨0, h0⟩
            · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
        obtain ⟨k, hk⟩ := hmax_achieve
        by_cases hzk : 0 ≤ z_mid k
        · refine ⟨k, 1, Or.inl rfl, fun j => ?_⟩
          rw [one_mul, ← abs_of_nonneg hzk, ← hk]; exact hCoord_le_norm z_mid j
        · refine ⟨k, -1, Or.inr rfl, fun j => ?_⟩
          rw [neg_one_mul, ← abs_of_neg (lt_of_not_ge hzk), ← hk]; exact hCoord_le_norm z_mid j
      obtain ⟨k_i, σ_i, hσ_i, hDom_mid⟩ := hex_dom_mid
      have hOct_sign : ∀ θ ∈ Set.Icc θ_a θ_b, ∀ r : Fin 9,
          (evalOct r z_mid ≤ 0 → evalOct r (F (β_U ((m.val : ℝ) + θ))) ≤ 0) ∧
          (0 ≤ evalOct r z_mid → 0 ≤ evalOct r (F (β_U ((m.val : ℝ) + θ)))) := by
        intro θ hθ r
        let v₀ : ℝ := evalOct r w_m0
        let v₁ : ℝ := evalOct r w_m1
        have hmid_mem : θ_mid ∈ Set.Icc θ_a θ_b := by dsimp only [θ_mid]; exact ⟨by linarith, by linarith⟩
        have h_ev_mid : evalOct r z_mid = (1 - θ_mid) * v₀ + θ_mid * v₁ := by
          dsimp only [z_mid]; rw [hsmid_eq, hF_lin_θ θ_mid hmid_mem, hEvalOct_lin]
        have h_ev_θ : evalOct r (F (β_U ((m.val : ℝ) + θ))) = (1 - θ) * v₀ + θ * v₁ := by
          rw [hF_lin_θ θ hθ, hEvalOct_lin]
        have hno_r : v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
            ¬ (θ_a < -v₀ / (v₁ - v₀) ∧ -v₀ / (v₁ - v₀) < θ_b) := by
          intro hne h0 h1 ⟨hlo, hhi⟩
          have hmemS := hS_oct m H_star hH_star r hne h0 h1
          exact hts_no_between i.val hi1 ((m.val : ℝ) + (-v₀ / (v₁ - v₀))) hmemS
            ⟨by dsimp only [θ_a] at hlo; linarith, by dsimp only [θ_b] at hhi; linarith⟩
        refine ⟨?_, ?_⟩
        · intro hm_le
          rw [h_ev_θ]
          rw [h_ev_mid] at hm_le
          exact hRootFreeSign v₀ v₁ θ_a θ_b hθa0 hθab hθb1 hno_r hm_le θ hθ
        · intro hm_ge
          have hno_neg : (-v₁) ≠ (-v₀) → 0 < -(-v₀) / ((-v₁) - (-v₀)) → -(-v₀) / ((-v₁) - (-v₀)) < 1 →
              ¬ (θ_a < -(-v₀) / ((-v₁) - (-v₀)) ∧ -(-v₀) / ((-v₁) - (-v₀)) < θ_b) := by
            have hdiv_eq : -(-v₀) / ((-v₁) - (-v₀)) = -v₀ / (v₁ - v₀) := by
              rw [neg_neg, show (-v₁) - (-v₀) = -(v₁ - v₀) by ring, div_neg, neg_div]
            rw [hdiv_eq]
            intro hne' h0 h1
            exact hno_r (fun h => hne' (neg_inj.mpr h)) h0 h1
          have hm_neg_le : (1 - θ_mid) * (-v₀) + θ_mid * (-v₁) ≤ 0 := by linarith [h_ev_mid]
          have hres := hRootFreeSign (-v₀) (-v₁) θ_a θ_b hθa0 hθab hθb1 hno_neg hm_neg_le θ hθ
          linarith [h_ev_θ]
      have hDom_all : ∀ θ ∈ Set.Icc θ_a θ_b,
          bdryCubeNorm (F (β_U ((m.val : ℝ) + θ))) = σ_i * (F (β_U ((m.val : ℝ) + θ))) k_i := by
        intro θ hθ
        let z := F (β_U ((m.val : ℝ) + θ))
        have hdom_j : ∀ j : Fin 3, |z j| ≤ σ_i * z k_i :=
          hEvalOct_dom z_mid z k_i σ_i hσ_i (hOct_sign θ hθ) hDom_mid
        have hle1 : bdryCubeNorm z ≤ σ_i * z k_i :=
          max_le (max_le (hdom_j 0) (hdom_j 1)) (hdom_j 2)
        have hle2 : σ_i * z k_i ≤ bdryCubeNorm z := by
          have habs : σ_i * z k_i ≤ |z k_i| := by
            rcases hσ_i with rfl | rfl
            · rw [one_mul]; exact le_abs_self _
            · rw [neg_one_mul]; exact neg_le_abs _
          exact le_trans habs (hCoord_le_norm z k_i)
        exact le_antisymm hle1 hle2
      
      let v_a : R3 := F (β_U a_i)
      let v_b : R3 := F (β_U b_i)
      have hai_eq : a_i = (m.val : ℝ) + θ_a := by dsimp only [θ_a]; ring
      have hbi_eq : b_i = (m.val : ℝ) + θ_b := by dsimp only [θ_b]; ring
      have hva_lin : v_a = (1 - θ_a) • w_m0 + θ_a • w_m1 := by
        dsimp only [v_a]; rw [hai_eq]; exact hF_lin_θ θ_a ⟨le_rfl, le_of_lt hθab⟩
      have hvb_lin : v_b = (1 - θ_b) • w_m0 + θ_b • w_m1 := by
        dsimp only [v_b]; rw [hbi_eq]; exact hF_lin_θ θ_b ⟨le_of_lt hθab, le_rfl⟩
      have hF_tau : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          F (β_U ((1 - τ) * a_i + τ * b_i)) = (1 - τ) • v_a + τ • v_b := by
        intro τ ⟨hτ0, hτ1⟩
        let θ_τ : ℝ := (1 - τ) * θ_a + τ * θ_b
        have hθτ_mem : θ_τ ∈ Set.Icc θ_a θ_b := by
          dsimp only [θ_τ]; exact ⟨by nlinarith, by nlinarith⟩
        have hs_eq : (1 - τ) * a_i + τ * b_i = (m.val : ℝ) + θ_τ := by
          dsimp only [θ_τ, θ_a, θ_b]; ring
        rw [hs_eq, hF_lin_θ θ_τ hθτ_mem, hva_lin, hvb_lin]
        ext j; dsimp only [θ_τ]; simp; ring
      let r_a : ℝ := bdryCubeNorm v_a
      let r_b : ℝ := bdryCubeNorm v_b
      have hra_pos : 0 < r_a := lt_of_lt_of_le hr_col_pos (hNormF_ge a_i ⟨ha_0, le_of_lt ha_lt8⟩)
      have hrb_pos : 0 < r_b := lt_of_lt_of_le hr_col_pos (hNormF_ge b_i ⟨by linarith, hb_8⟩)
      have hra_dom : r_a = σ_i * v_a k_i := by
        dsimp only [r_a, v_a]; rw [hai_eq]; exact hDom_all θ_a ⟨le_rfl, le_of_lt hθab⟩
      have hrb_dom : r_b = σ_i * v_b k_i := by
        dsimp only [r_b, v_b]; rw [hbi_eq]; exact hDom_all θ_b ⟨le_of_lt hθab, le_rfl⟩
      have hNorm_tau : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          bdryCubeNorm (F (β_U ((1 - τ) * a_i + τ * b_i))) = (1 - τ) * r_a + τ * r_b := by
        intro τ ⟨hτ0, hτ1⟩
        let θ_τ : ℝ := (1 - τ) * θ_a + τ * θ_b
        have hθτ_mem : θ_τ ∈ Set.Icc θ_a θ_b := ⟨by dsimp only [θ_τ]; nlinarith, by dsimp only [θ_τ]; nlinarith⟩
        have hs_eq : (1 - τ) * a_i + τ * b_i = (m.val : ℝ) + θ_τ := by dsimp only [θ_τ, θ_a, θ_b]; ring
        have hdom := hDom_all θ_τ hθτ_mem
        rw [← hs_eq, hF_tau τ ⟨hτ0, hτ1⟩] at hdom
        rw [hF_tau τ ⟨hτ0, hτ1⟩, hdom]
        change σ_i * (((1 - τ) • v_a + τ • v_b) k_i) = (1 - τ) * r_a + τ * r_b
        rw [hra_dom, hrb_dom]; simp; ring
      have hψ_tau : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          let D := (1 - τ) * r_a + τ * r_b
          let μ := (τ * r_b) / D
          ψ ((1 - τ) * a_i + τ * b_i) = (1 - μ) • ψ a_i + μ • ψ b_i := by
        intro τ hτ D μ
        have hD_pos : 0 < D := hConvPos hτ.1 hτ.2 hra_pos hrb_pos
        have hva_ψ : v_a = r_a • ψ a_i := by
          dsimp only [ψ, π_cube]; rw [smul_smul, mul_inv_cancel₀ hra_pos.ne', one_smul]
        have hvb_ψ : v_b = r_b • ψ b_i := by
          dsimp only [ψ, π_cube]; rw [smul_smul, mul_inv_cancel₀ hrb_pos.ne', one_smul]
        have h1μ : 1 - μ = ((1 - τ) * r_a) / D := by
          refine (eq_div_iff hD_pos.ne').mpr ?_
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hD_pos.ne']
          dsimp only [D]; ring
        change (bdryCubeNorm (F (β_U ((1 - τ) * a_i + τ * b_i))))⁻¹ • F (β_U ((1 - τ) * a_i + τ * b_i)) =
          (1 - μ) • ψ a_i + μ • ψ b_i
        rw [hNorm_tau τ hτ, hF_tau τ hτ, hva_ψ, hvb_ψ, h1μ]
        change D⁻¹ • ((1 - τ) • (r_a • ψ a_i) + τ • (r_b • ψ b_i)) =
          (((1 - τ) * r_a) / D) • ψ a_i + ((τ * r_b) / D) • ψ b_i
        ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
      have hSeg_eq : segment ℝ (ψ a_i) (ψ b_i) = ψ '' Set.Icc a_i b_i := by
        rw [segment_eq_image]
        ext q
        constructor
        · rintro ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩
          let D' : ℝ := (1 - μ) * r_b + μ * r_a
          have hD'_pos : 0 < D' := hConvPos hμ0 hμ1 hrb_pos hra_pos
          let τ : ℝ := (μ * r_a) / D'
          have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨div_nonneg (mul_nonneg hμ0 (le_of_lt hra_pos)) (le_of_lt hD'_pos), ?_⟩
            rw [div_le_one hD'_pos]; dsimp only [D']; nlinarith [hμ0, hμ1, hrb_pos]
          let s_τ : ℝ := (1 - τ) * a_i + τ * b_i
          have hsτ_mem : s_τ ∈ Set.Icc a_i b_i :=
            ⟨by dsimp only [s_τ]; nlinarith [hτ_mem.1, hτ_mem.2, hab_lt],
             by dsimp only [s_τ]; nlinarith [hτ_mem.1, hτ_mem.2, hab_lt]⟩
          refine ⟨s_τ, hsτ_mem, ?_⟩
          have hψ_eq_μ := hψ_tau τ hτ_mem
          have hμ_inv : (τ * r_b) / ((1 - τ) * r_a + τ * r_b) = μ := by
            have hDτ_pos : 0 < (1 - τ) * r_a + τ * r_b := hConvPos hτ_mem.1 hτ_mem.2 hra_pos hrb_pos
            refine (div_eq_iff hDτ_pos.ne').mpr ?_
            apply mul_right_cancel₀ hD'_pos.ne'
            have hτD' : τ * D' = μ * r_a := div_mul_cancel₀ (μ * r_a) hD'_pos.ne'
            calc (τ * r_b) * D' = (τ * D') * r_b := by ring
              _ = (μ * r_a) * r_b := by rw [hτD']
              _ = μ * ((D' - μ * r_a) * r_a + (μ * r_a) * r_b) := by dsimp only [D']; ring
              _ = μ * ((D' - τ * D') * r_a + (τ * D') * r_b) := by rw [hτD']
              _ = (μ * ((1 - τ) * r_a + τ * r_b)) * D' := by ring
          dsimp only [s_τ]; rw [hψ_eq_μ, hμ_inv]
        · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
          let τ : ℝ := (s - a_i) / (b_i - a_i)
          have hba_pos : 0 < b_i - a_i := sub_pos.mpr hab_lt
          have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hba_pos), (div_le_one hba_pos).mpr (by linarith)⟩
          have hs_eq : (1 - τ) * a_i + τ * b_i = s := by
            apply mul_right_cancel₀ hba_pos.ne'
            have hτba : τ * (b_i - a_i) = s - a_i := div_mul_cancel₀ (s - a_i) hba_pos.ne'
            calc ((1 - τ) * a_i + τ * b_i) * (b_i - a_i)
                = a_i * (b_i - a_i) + (τ * (b_i - a_i)) * (b_i - a_i) := by ring
              _ = a_i * (b_i - a_i) + (s - a_i) * (b_i - a_i) := by rw [hτba]
              _ = s * (b_i - a_i) := by ring
          let D : ℝ := (1 - τ) * r_a + τ * r_b
          have hD_pos : 0 < D := hConvPos hτ_mem.1 hτ_mem.2 hra_pos hrb_pos
          let μ : ℝ := (τ * r_b) / D
          have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (mul_nonneg hτ_mem.1 (le_of_lt hrb_pos)) (le_of_lt hD_pos),
             (div_le_one hD_pos).mpr (by dsimp only [D]; nlinarith [hτ_mem.2, hra_pos])⟩
          refine ⟨μ, hμ_mem, ?_⟩
          rw [← hs_eq, hψ_tau τ hτ_mem]
      
      change segment ℝ (L_verts[i.val]'(by omega))
          (L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega))) =
            ψ '' Set.Icc a_i b_i ∧ _
      rw [hL_get i, hL_next i]
      refine ⟨hSeg_eq, k_i, σ_i, hσ_i, ?_⟩
      intro q hq
      rw [hSeg_eq] at hq
      rcases hq with ⟨s, ⟨hsa, hsb⟩, rfl⟩
      have hs_icc : s ∈ Set.Icc (0 : ℝ) 8 := ⟨le_trans ha_0 hsa, le_trans hsb hb_8⟩
      have hFs_pos : 0 < bdryCubeNorm (F (β_U s)) := lt_of_lt_of_le hr_col_pos (hNormF_ge s hs_icc)
      refine ⟨?_, ?_⟩
      · rw [hCube_iff]; dsimp only [ψ, π_cube]
        rw [hNorm_smul, abs_of_pos (inv_pos.mpr hFs_pos), inv_mul_cancel₀ hFs_pos.ne']
      · let θ_s : ℝ := s - (m.val : ℝ)
        have hθs_mem : θ_s ∈ Set.Icc θ_a θ_b := ⟨by dsimp only [θ_s, θ_a]; linarith, by dsimp only [θ_s, θ_b]; linarith⟩
        have hs_m : s = (m.val : ℝ) + θ_s := by dsimp only [θ_s]; ring
        have hdom_s := hDom_all θ_s hθs_mem
        rw [← hs_m] at hdom_s
        have hσ_sq : σ_i * σ_i = 1 := by rcases hσ_i with rfl | rfl <;> norm_num
        dsimp only [ψ, π_cube]
        change (bdryCubeNorm (F (β_U s)))⁻¹ * (F (β_U s)) k_i = σ_i
        have hfk : (F (β_U s)) k_i = σ_i * bdryCubeNorm (F (β_U s)) := by
          rw [hdom_s]
          calc (F (β_U s)) k_i = (σ_i * σ_i) * (F (β_U s)) k_i := by rw [hσ_sq, one_mul]
            _ = σ_i * (σ_i * (F (β_U s)) k_i) := by ring
        rw [hfk]
        calc (bdryCubeNorm (F (β_U s)))⁻¹ * (σ_i * bdryCubeNorm (F (β_U s)))
            = σ_i * ((bdryCubeNorm (F (β_U s)))⁻¹ * bdryCubeNorm (F (β_U s))) := by ring
          _ = σ_i := by rw [inv_mul_cancel₀ hFs_pos.ne', mul_one]
    
    have hSubIcc : ∀ i : Fin N, Set.Icc (ts[i.val]'(by omega)) (ts[i.val + 1]'(by omega)) ⊆ Set.Icc (0 : ℝ) 8 := by
      intro i s ⟨hsa, hsb⟩
      exact ⟨le_trans (hts_bounds i.val (by omega)).1 hsa,
        le_trans hsb (hts_bounds (i.val + 1) (by omega)).2⟩
    subst N
    refine ⟨L_verts, ⟨hN_ge3, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      change L_verts[i.val]'i.isLt ≠
        L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega))
      rw [hL_get i, hL_next i]
      intro hEq
      have ha_mem := hSubIcc i ⟨le_rfl, le_of_lt (hts_lt i.val (i.val + 1) (by omega) (by omega) (by omega))⟩
      have hb_mem := hSubIcc i ⟨le_of_lt (hts_lt i.val (i.val + 1) (by omega) (by omega) (by omega)), le_rfl⟩
      rcases (hψ_eq _ ha_mem _ hb_mem).mp hEq with heq | ⟨ha0, hb8⟩ | ⟨ha8, _⟩
      · linarith [hts_lt i.val (i.val + 1) (by omega) (by omega) (by omega)]
      · have hi0 : i.val = 0 := by
          by_contra hne0
          have := hts_lt 0 i.val (by omega) (by omega) (by omega)
          linarith [hts_0_eq (by omega)]
        have hb_eq1 : ts[i.val + 1]'(by omega) = ts[1]'(by omega) := by simp [hi0]
        linarith [hts_1_le (by omega)]
      · linarith [hb_mem.2, hts_lt i.val (i.val + 1) (by omega) (by omega) (by omega)]
    · intro i
      let M_len : ℕ := L_verts.length
      let j' : Fin L_verts.length := ⟨(i.val + 1) % L_verts.length, Nat.mod_lt _ (by omega)⟩
      have hj1_val : (i.val + 2) % L_verts.length = (j'.val + 1) % L_verts.length := by
        dsimp only [j']
        change ((i.val + 1) + 1) % L_verts.length = ((i.val + 1) % L_verts.length + 1) % L_verts.length
        rw [Nat.add_mod (i.val + 1) 1, Nat.add_mod ((i.val + 1) % L_verts.length) 1, Nat.mod_mod]
      intro q ⟨hq1, hq2⟩
      have hseg1 := (hSeg_prop i).1
      have hseg2 := (hSeg_prop j').1
      have hq1' : q ∈ ψ '' Set.Icc (ts[i.val]'(by omega)) (ts[i.val + 1]'(by omega)) := by
        rwa [← hseg1]
      have hq2' : q ∈ ψ '' Set.Icc (ts[j'.val]'(by omega)) (ts[j'.val + 1]'(by omega)) := by
        rw [← hseg2]
        have heq_s :
            segment ℝ (L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (L_verts[(i.val + 2) % L_verts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (L_verts[j'.val]'j'.isLt)
              (L_verts[(j'.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega))) := by
          simp only [hj1_val]; rfl
        rwa [← heq_s]
      rcases hq1' with ⟨s, hs, rfl⟩
      rcases hq2' with ⟨t, ht, hts_ψ⟩
      rw [Set.mem_singleton_iff]
      have htarget : L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          ψ (ts[j'.val]'(by omega)) := hL_get j'
      rw [htarget]
      by_cases hlast : i.val + 1 < L_verts.length
      · have hj_eq : j'.val = i.val + 1 := Nat.mod_eq_of_lt hlast
        rcases (hψ_eq t (hSubIcc j' ht) s (hSubIcc i hs)).mp hts_ψ with rfl | ⟨ht0, hs8⟩ | ⟨ht8, hs0⟩
        · have hts_eq : ts[j'.val]'(by omega) = ts[i.val + 1]'(by omega) := by simp only [hj_eq]
          exact congrArg ψ (by linarith [hs.2, ht.1, hts_eq])
        · exfalso
          have : ts[1]'(by omega) ≤ ts[j'.val]'(by omega) := hts_le_idx 1 j'.val (by omega) (by omega) (by omega)
          linarith [hts_lt 0 1 (by omega) (by omega) (by omega), hts_0_eq (by omega), ht.1]
        · exfalso
          have h1 : i.val = 0 := by
            by_contra hne0
            linarith [hts_lt 0 i.val (by omega) (by omega) (by omega), hts_0_eq (by omega), hs.1]
          have h2 : j'.val + 1 = L_verts.length := by
            by_contra hneN
            linarith [hts_lt (j'.val + 1) L_verts.length (by omega) (by omega) (by omega), hts_N_eq (by omega), ht.2]
          omega
      · have hi_last : i.val = L_verts.length - 1 := by omega
        have hj0 : j'.val = 0 := by
          dsimp only [j']
          have : i.val + 1 = L_verts.length := by omega
          rw [this, Nat.mod_self]
        have hs_ge7 : 7 ≤ s := by
          have : ts[L_verts.length - 1]'(by omega) ≤ s := by simpa only [hi_last] using hs.1
          linarith [hts_N1_ge (by omega)]
        have ht_le1 : t ≤ 1 := by
          have : t ≤ ts[1]'(by omega) := by simpa only [hj0] using ht.2
          linarith [hts_1_le (by omega)]
        rcases (hψ_eq t (hSubIcc j' ht) s (hSubIcc i hs)).mp hts_ψ with rfl | ⟨ht0, hs8⟩ | ⟨ht8, _⟩
        · linarith
        · simp only [hj0, hts_0_eq (by omega)]; rw [hs8, hψ_8]
        · linarith
    · intro i j hij hij1 hji1
      rw [Set.disjoint_left]
      intro q hq1 hq2
      rw [(hSeg_prop i).1] at hq1
      rw [(hSeg_prop j).1] at hq2
      rcases hq1 with ⟨s, hs, rfl⟩
      rcases hq2 with ⟨t, ht, hts_ψ⟩
      rcases (hψ_eq t (hSubIcc j ht) s (hSubIcc i hs)).mp hts_ψ with rfl | ⟨ht0, hs8⟩ | ⟨ht8, hs0⟩
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hij_lt : i.val + 1 < j.val := by
            have hmod : (i.val + 1) % L_verts.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hij1; omega
          linarith [hts_lt (i.val + 1) j.val (by omega) (by omega) hij_lt, hs.2, ht.1]
        · have hji_lt : j.val + 1 < i.val := by
            have hmod : (j.val + 1) % L_verts.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hji1; omega
          linarith [hts_lt (j.val + 1) i.val (by omega) (by omega) hji_lt, ht.2, hs.1]
      · have hj0 : j.val = 0 := by
          by_contra hne0
          linarith [hts_lt 0 j.val (by omega) (by omega) (by omega), hts_0_eq (by omega), ht.1]
        have hiN : i.val + 1 = L_verts.length := by
          by_contra hneN
          linarith [hts_lt (i.val + 1) L_verts.length (by omega) (by omega) (by omega), hts_N_eq (by omega), hs.2]
        exact hij1 (by rw [hiN, Nat.mod_self, hj0])
      · have hi0 : i.val = 0 := by
          by_contra hne0
          linarith [hts_lt 0 i.val (by omega) (by omega) (by omega), hts_0_eq (by omega), hs.1]
        have hjN : j.val + 1 = L_verts.length := by
          by_contra hneN
          linarith [hts_lt (j.val + 1) L_verts.length (by omega) (by omega) (by omega), hts_N_eq (by omega), ht.2]
        exact hji1 (by rw [hjN, Nat.mod_self, hi0])
    · intro i
      exact (hSeg_prop i).2
    · 
      ext q
      simp only [bdryLoopSet3D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hqi⟩
        rw [(hSeg_prop i).1] at hqi
        exact Set.image_mono (hSubIcc i) hqi
      · rintro ⟨s, ⟨hs0, hs8⟩, rfl⟩
        by_cases hs_eq8 : s = 8
        · let i' : Fin L_verts.length := ⟨L_verts.length - 1, by omega⟩
          refine ⟨i', ?_⟩
          change ψ s ∈ segment ℝ (L_verts[i'.val]'i'.isLt)
            (L_verts[(i'.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega)))
          rw [(hSeg_prop i').1]
          refine ⟨8, ⟨?_, ?_⟩, by rw [hs_eq8]⟩
          · exact (hts_bounds (L_verts.length - 1) (by omega)).2
          · have hidx_eq : i'.val + 1 = L_verts.length := by dsimp only [i']; omega
            simp only [hidx_eq, hts_N_eq (by omega), le_rfl]
        · have hs_lt8 : s < 8 := lt_of_le_of_ne hs8 hs_eq8
          have hex_i : ∃ (k : ℕ) (hk : k < L_verts.length), ts[k]'(by omega) ≤ s ∧ s < ts[k + 1]'(by omega) := by
            by_contra hall
            have h_ind : ∀ k : ℕ, (hk : k ≤ L_verts.length) → ts[k]'(by omega) ≤ s := by
              intro k hk
              induction k with
              | zero => rw [hts_0_eq (by omega)]; exact hs0
              | succ k ih =>
                by_contra hlt
                exact hall ⟨k, by omega, ih (by omega), lt_of_not_ge hlt⟩
            have hN_le := h_ind L_verts.length le_rfl
            linarith [hts_N_eq (by omega)]
          obtain ⟨k, hkN, hk_lo, hk_hi⟩ := hex_i
          let i' : Fin L_verts.length := ⟨k, hkN⟩
          refine ⟨i', ?_⟩
          change ψ s ∈ segment ℝ (L_verts[i'.val]'i'.isLt)
            (L_verts[(i'.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega)))
          rw [(hSeg_prop i').1]
          exact ⟨s, ⟨hk_lo, le_of_lt hk_hi⟩, rfl⟩

  
  let r_min : ℝ := min (min R₀ r_sup) (min r_cone r_col)
  have hr_min_pos : 0 < r_min :=
    lt_min (lt_min hR₀ hr_sup_pos) (lt_min hr_cone_pos hr_col_pos)
  let ρ : ℝ := r_min / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt_min : ρ < r_min := by dsimp only [ρ]; linarith
  have hρ_lt_R₀ : ρ < R₀ := lt_of_lt_of_le hρ_lt_min (le_trans (min_le_left _ _) (min_le_left _ _))
  have hρ_le_sup : ρ ≤ r_sup := le_of_lt (lt_of_lt_of_le hρ_lt_min (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hρ_lt_cone : ρ < r_cone := lt_of_lt_of_le hρ_lt_min (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ_lt_col : ρ < r_col := lt_of_lt_of_le hρ_lt_min (le_trans (min_le_right _ _) (min_le_right _ _))

  have hU_sub_Osup : {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} ⊆ O_sup := by
    intro y hy
    apply hBall_sup
    rw [Metric.mem_ball, dist_eq_norm]
    have hbn : bdryCubeNorm (y - y₀) ≤ ρ := max_le (max_le (hy 0) (hy 1)) (hy 2)
    have hnorm := hL2_le_two_norm (y - y₀)
    dsimp only [r_sup] at hρ_le_sup
    linarith

  obtain ⟨hq_int_M, hRayCone_M⟩ := hCone_M ρ ⟨hρ_pos, hρ_lt_cone⟩

  have hLoop_eq_bdryM : bdryLoopSet3D L_verts =
      {q : R3 | q ∈ plCubeBdry 1 ∧ y₀ + ρ • q ∈ M \ interior M} := by
    rw [hLoopImg]
    ext q
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hFs_pos : 0 < bdryCubeNorm (F (β_U s)) := lt_of_lt_of_le hr_col_pos (hNormF_ge s hs)
      have hq_bdry : ψ s ∈ plCubeBdry 1 := by
        rw [hBdryCube_iff]; dsimp only [ψ, π_cube]
        rw [hNorm_smul, abs_of_pos (inv_pos.mpr hFs_pos), inv_mul_cancel₀ hFs_pos.ne']
      refine ⟨hq_bdry, ?_⟩
      have hmem_img : y₀ + ρ • ψ s ∈ b_ext '' plTorusBdry (1 / 2) :=
        (hCollar_bdry_iff ρ ⟨hρ_pos, hρ_lt_col⟩ (ψ s) hq_bdry).mpr ⟨s, hs, rfl⟩
      rw [← hBdry_ext] at hmem_img
      exact hmem_img.2
    · rintro ⟨hq_bdry, hq_bdryM⟩
      have hq_in_U : y₀ + ρ • q ∈ O_sup := by
        apply hU_sub_Osup
        intro i
        change |(y₀ i + ρ * q i) - y₀ i| ≤ ρ
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_pos]
        exact mul_le_of_le_one_right (le_of_lt hρ_pos) (hq_bdry.1 i)
      have hmem_img : y₀ + ρ • q ∈ b_ext '' plTorusBdry (1 / 2) := by
        rw [← hBdry_ext]; exact ⟨hq_in_U, hq_bdryM⟩
      exact (hCollar_bdry_iff ρ ⟨hρ_pos, hρ_lt_col⟩ q hq_bdry).mp hmem_img

  
  have hq_ext_not_M : y₀ + ρ • q_ext ∉ M :=
    Set.disjoint_right.mp hDisj_ext (hExt_ray ρ ⟨hρ_pos, hρ_lt_col⟩)
  have hOpen_extM : IsOpen {q : R3 | y₀ + ρ • q ∉ M} :=
    hComp_M.isClosed.isOpen_compl.preimage
      ((continuous_const (y := y₀)).add ((continuous_const (y := ρ)).smul continuous_id))
  obtain ⟨ε_M, hε_M_pos, hBall_M⟩ := Metric.isOpen_iff.mp hOpen_extM q_ext hq_ext_not_M
  let η_p : ℝ := min (1 / 2) (ε_M / 3)
  have hη_p_pos : 0 < η_p := lt_min (by norm_num) (by linarith)
  have hη_p_le12 : η_p ≤ 1 / 2 := min_le_left _ _
  have hη_p_le_ε : η_p ≤ ε_M / 3 := min_le_right _ _
  have hex_kpole : ∃ k_pole : Fin 3, |q_ext k_pole| = 1 := by
    have h1 : bdryCubeNorm q_ext = 1 := (hBdryCube_iff 1 q_ext).mp hq_ext_bdry
    dsimp only [bdryCubeNorm] at h1
    rcases max_choice (max (|q_ext 0|) (|q_ext 1|)) (|q_ext 2|) with h01 | h2
    · rw [h01] at h1
      rcases max_choice (|q_ext 0|) (|q_ext 1|) with h0 | h1'
      · exact ⟨0, h0.symm.trans h1⟩
      · exact ⟨1, h1'.symm.trans h1⟩
    · exact ⟨2, h2.symm.trans h1⟩
  obtain ⟨k_pole, hkpole_abs⟩ := hex_kpole
  let σ_pole : ℝ := q_ext k_pole
  have hσ_pole : σ_pole = 1 ∨ σ_pole = -1 := eq_or_eq_neg_of_abs_eq hkpole_abs
  let scale_p : ℝ := 1 - η_p / 2
  have hscale_pos : 0 < scale_p := by dsimp only [scale_p]; linarith
  let q_pole : R3 :=
    WithLp.toLp 2 (fun i : Fin 3 => if i = k_pole then σ_pole else scale_p * q_ext i)
  let c₀ : ℝ := (bdryFaceProj k_pole q_pole).1
  let c₁ : ℝ := (bdryFaceProj k_pole q_pole).2
  let r_p : ℝ := η_p / 4
  have hr_p_pos : 0 < r_p := by dsimp only [r_p]; linarith
  have hq_ext_le1 : ∀ i : Fin 3, |q_ext i| ≤ 1 := hq_ext_bdry.1
  have hc₀_lt1 : |c₀| + r_p < 1 := by
    have hbound : ∀ j : Fin 3, |scale_p * q_ext j| + r_p < 1 := by
      intro j
      rw [abs_mul, abs_of_pos hscale_pos]
      have hj := hq_ext_le1 j
      dsimp only [scale_p, r_p]
      nlinarith
    fin_cases k_pole
    · have hc : c₀ = scale_p * q_ext 1 := by dsimp only [c₀, bdryFaceProj, q_pole]; simp
      rw [hc]; exact hbound 1
    · have hc : c₀ = scale_p * q_ext 0 := by dsimp only [c₀, bdryFaceProj, q_pole]; simp
      rw [hc]; exact hbound 0
    · have hc : c₀ = scale_p * q_ext 0 := by dsimp only [c₀, bdryFaceProj, q_pole]; simp
      rw [hc]; exact hbound 0
  have hc₁_lt1 : |c₁| + r_p < 1 := by
    have hbound : ∀ j : Fin 3, |scale_p * q_ext j| + r_p < 1 := by
      intro j
      rw [abs_mul, abs_of_pos hscale_pos]
      have hj := hq_ext_le1 j
      dsimp only [scale_p, r_p]
      nlinarith
    fin_cases k_pole
    · have hc : c₁ = scale_p * q_ext 2 := by dsimp only [c₁, bdryFaceProj, q_pole]; simp
      rw [hc]; exact hbound 2
    · have hc : c₁ = scale_p * q_ext 2 := by dsimp only [c₁, bdryFaceProj, q_pole]; simp
      rw [hc]; exact hbound 2
    · have hc : c₁ = scale_p * q_ext 1 := by dsimp only [c₁, bdryFaceProj, q_pole]; simp
      rw [hc]; exact hbound 1
  have hPole_disj : ∀ q ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p, y₀ + ρ • q ∉ M := by
    intro q ⟨_, hqk, hproj1, hproj2⟩
    apply hBall_M
    rw [Metric.mem_ball, dist_eq_norm]
    have hcoord_diff : ∀ i : Fin 3, |q i - q_ext i| ≤ (3 / 4) * η_p := by
      have hshr : ∀ j : Fin 3, |q j - scale_p * q_ext j| ≤ r_p → |q j - q_ext j| ≤ (3 / 4) * η_p := by
        intro j hj
        have htri : |q j - q_ext j| ≤ |q j - scale_p * q_ext j| + |(scale_p - 1) * q_ext j| := by
          have heq : (q j - scale_p * q_ext j) + (scale_p - 1) * q_ext j = q j - q_ext j := by ring
          simpa only [heq] using abs_add_le (q j - scale_p * q_ext j) ((scale_p - 1) * q_ext j)
        have h2 : |(scale_p - 1) * q_ext j| ≤ (η_p / 2) * 1 := by
          rw [abs_mul]
          have : |scale_p - 1| = η_p / 2 := by
            rw [show scale_p - 1 = -(η_p / 2) by dsimp only [scale_p]; ring, abs_neg,
              abs_of_pos (by linarith)]
          rw [this]
          exact mul_le_mul_of_nonneg_left (hq_ext_le1 j) (by linarith)
        dsimp only [r_p] at hj
        linarith
      intro i
      fin_cases k_pole
      · dsimp only [bdryFaceProj, c₀, c₁, q_pole] at hproj1 hproj2
        simp at hproj1 hproj2
        have hqk' : q 0 = q_ext 0 := hqk
        fin_cases i
        · change |q 0 - q_ext 0| ≤ _; rw [hqk', sub_self, abs_zero]; linarith
        · exact hshr 1 hproj1
        · exact hshr 2 hproj2
      · dsimp only [bdryFaceProj, c₀, c₁, q_pole] at hproj1 hproj2
        simp at hproj1 hproj2
        have hqk' : q 1 = q_ext 1 := hqk
        fin_cases i
        · exact hshr 0 hproj1
        · change |q 1 - q_ext 1| ≤ _; rw [hqk', sub_self, abs_zero]; linarith
        · exact hshr 2 hproj2
      · dsimp only [bdryFaceProj, c₀, c₁, q_pole] at hproj1 hproj2
        simp at hproj1 hproj2
        have hqk' : q 2 = q_ext 2 := hqk
        fin_cases i
        · exact hshr 0 hproj1
        · exact hshr 1 hproj2
        · change |q 2 - q_ext 2| ≤ _; rw [hqk', sub_self, abs_zero]; linarith
    have hbn : bdryCubeNorm (q - q_ext) ≤ (3 / 4) * η_p :=
      max_le (max_le (hcoord_diff 0) (hcoord_diff 1)) (hcoord_diff 2)
    have hnorm := hL2_le_two_norm (q - q_ext)
    linarith

  exact ⟨ρ, L_verts, k_pole, σ_pole, c₀, c₁, r_p,
    hρ_pos, hρ_lt_R₀, hU_sub_Osup, hy₀_M, hRayCone_M,
    hLoopSimp, hLoop_eq_bdryM, ⟨q_int, hq_int_bdry, hq_int_M⟩,
    hσ_pole, hr_p_pos, hc₀_lt1, hc₁_lt1, hPole_disj⟩


theorem external_collared_torus_bdry_charts (M O_sup : Set R3)
    (cells_M : List PolyCell3) (b_ext : R3 → R3)
    (hComp_M : IsCompact M)
    (hOpen_Osup : IsOpen O_sup)
    (hPart_M : IsPolyCellPartition M cells_M)
    (hPA_ext : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) b_ext)
    (hInj_ext : Set.InjOn b_ext (plTorusShell (1 / 2) (5 / 8)))
    (hBdry_ext : O_sup ∩ (M \ interior M) = b_ext '' plTorusBdry (1 / 2))
    (hDisj_ext : Disjoint M (b_ext '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2)))) :
    HasSmallCubeBdryChartsOn M O_sup (b_ext '' plTorusBdry (1 / 2)) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCube_iff : ∀ (R : ℝ) (z : R3), z ∈ closedCube3 R ↔ bdryCubeNorm z ≤ R := by
    intro R z
    constructor
    · intro hz
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) h
  have hOpenCube_iff : ∀ (R : ℝ) (z : R3), z ∈ openCube3 R ↔ bdryCubeNorm z < R := by
    intro R z
    constructor
    · intro hz
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_max_right _ _) h
  have hBdryCube_iff : ∀ (R : ℝ) (z : R3), z ∈ plCubeBdry R ↔ bdryCubeNorm z = R := by
    intro R z
    rw [plCubeBdry, Set.mem_sdiff, hCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hNorm_nonneg : ∀ z : R3, 0 ≤ bdryCubeNorm z :=
    fun z => le_trans (abs_nonneg (z 2)) (le_max_right _ _)
  have hNorm_eq_zero_iff : ∀ z : R3, bdryCubeNorm z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have hle : z ∈ closedCube3 0 := (hCube_iff 0 z).mpr (le_of_eq h)
      ext i
      exact abs_nonpos_iff.mp (hle i)
    · rintro rfl
      simp [bdryCubeNorm]
  have hNorm_smul : ∀ (r : ℝ), 0 ≤ r → ∀ z : R3,
      bdryCubeNorm (r • z) = r * bdryCubeNorm z := by
    intro r hr z
    have hcoord : ∀ i : Fin 3, |(r • z) i| = r * |z i| := by
      intro i
      change |r * z i| = r * |z i|
      rw [abs_mul, abs_of_nonneg hr]
    dsimp only [bdryCubeNorm]
    rw [hcoord 0, hcoord 1, hcoord 2,
      ← mul_max_of_nonneg (|z 0|) (|z 1|) hr,
      ← mul_max_of_nonneg (max (|z 0|) (|z 1|)) (|z 2|) hr]
  have hLiftTop_coords : ∀ p : ℝ × ℝ,
      (bdryLiftTop3 p) 0 = p.1 ∧ (bdryLiftTop3 p) 1 = p.2 ∧ (bdryLiftTop3 p) 2 = 3 := by
    intro p
    simp [bdryLiftTop3, BraidClosure.mkR3]
  have hLiftTop_inj : Function.Injective bdryLiftTop3 := by
    intro p₁ p₂ hEq
    have h0 : (bdryLiftTop3 p₁) 0 = (bdryLiftTop3 p₂) 0 := congrArg (fun v : R3 => v 0) hEq
    have h1 : (bdryLiftTop3 p₁) 1 = (bdryLiftTop3 p₂) 1 := congrArg (fun v : R3 => v 1) hEq
    rw [(hLiftTop_coords p₁).1, (hLiftTop_coords p₂).1] at h0
    rw [(hLiftTop_coords p₁).2.1, (hLiftTop_coords p₂).2.1] at h1
    exact Prod.ext h0 h1
  have hLiftTop_bdry : ∀ p ∈ closedSquare2 3, bdryLiftTop3 p ∈ plCubeBdry 3 := by
    intro p hp
    rw [hBdryCube_iff]
    dsimp only [bdryCubeNorm]
    rw [(hLiftTop_coords p).1, (hLiftTop_coords p).2.1, (hLiftTop_coords p).2.2]
    have h3 : |(3 : ℝ)| = 3 := by norm_num
    rw [h3]
    exact max_eq_right (max_le hp.1 hp.2)
  have hCont_lift : Continuous bdryLiftTop3 := by
    change Continuous (fun p : ℝ × ℝ =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        if i.val = 0 then p.1 else if i.val = 1 then p.2 else (3 : ℝ)))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [continuous_fst, continuous_snd, continuous_const]
  have hComp_Cube1 : IsCompact (closedCube3 1) := by
    have hClosed : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq0 : |x 0| ^ 2 ≤ 1 := by nlinarith [hx 0, abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ 1 := by nlinarith [hx 1, abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ 1 := by nlinarith [hx 2, abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  
  have hPAComp := piecewise_affine_and_global_pl_homeo_comp.1
  have hCollarInv := farkas_pa_extension_and_collar_inverse.1
  obtain ⟨hUnfold, hTopCone⟩ := punctured_cube_unfolding_and_top_cone
  obtain ⟨Υ_std, Υ_std_inv, hPL_std, hNorm_std, hRay_std, _, _, hHemi_std_raw, _⟩ :=
    hUnfold 2 (-1) 0 0 (1 / 2) (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num)
  have hHemi_std : ∀ x ∈ plCubeBdry 1,
      0 ≤ x 2 ↔ ∃ p ∈ closedSquare2 (3 / 2), Υ_std x = bdryLiftTop3 p :=
    hHemi_std_raw ⟨rfl, rfl, rfl, rfl, rfl⟩

  
  intro y₀ hy₀ R₀ hR₀
  obtain ⟨ρ, L_verts, k_pole, σ_pole, c₀, c₁, r_p,
      hρ_pos, hρ_lt, hU_sub_Osup, hy₀_M, hCone_M,
      hLoopSimp, hLoopEq, ⟨q_int, hq_int_bdry, hq_int_M⟩,
      hσ_pole, hr_p, hc₀, hc₁, hPoleDisjM⟩ :=
    local_collared_torus_cone_and_link_loop M O_sup cells_M b_ext
      hComp_M hOpen_Osup hPart_M hPA_ext hInj_ext hBdry_ext hDisj_ext y₀ hy₀ R₀ hR₀

  obtain ⟨Υ_pole, Υ_pole_inv, hPL_pole, hNorm_pole, hRay_pole,
      hPunc_pole, ⟨q_rim, hq_rim_mem, hq_rim_img⟩, _, hUnfoldLoop⟩ :=
    hUnfold k_pole σ_pole c₀ c₁ r_p hσ_pole hr_p hc₀ hc₁

  have hDisjLoopPole :
      Disjoint (bdryLoopSet3D L_verts) (bdryPoleSquare k_pole σ_pole c₀ c₁ r_p) := by
    rw [Set.disjoint_left]
    intro q hqL hqP
    rw [hLoopEq] at hqL
    exact hPoleDisjM q hqP hqL.2.1

  obtain ⟨P_2D, hSimp_P2D, hInSq_P2D, hImgL⟩ :=
    hUnfoldLoop L_verts hLoopSimp hDisjLoopPole

  obtain ⟨D_int, Ψ_2D, goodCells,
      hEdgeSubD, hDSubOpen, hPreconnInt, _, hPreconnExt, hCornerExt,
      hCont_Ψ2D, hBij_Ψ2D, hImgSq_Ψ2D, hIdBdry_Ψ2D,
      hGoodProps, hGoodDisj, hGoodCov⟩ :=
    square_interior_polygon_rel_homeo_and_separation
      w_ray_engine_and_triangle
      (meisters_polygon_triangulation_and_parabola_homeo w_ray_engine_and_triangle)
      P_2D hSimp_P2D hInSq_P2D

  obtain ⟨Ψ_hat, hPA_hat, hInj_hat, hImg_hat, hNorm_hat, hRay_hat, hLift_hat, hLow_hat⟩ :=
    hTopCone Ψ_2D goodCells hCont_Ψ2D hBij_Ψ2D hIdBdry_Ψ2D hGoodProps hGoodDisj hGoodCov

  have hDSubSq3 : D_int ⊆ closedSquare2 3 :=
    fun _ hp => ⟨le_of_lt (hDSubOpen hp).1, le_of_lt (hDSubOpen hp).2⟩

  
  let clampSq3 : ℝ × ℝ → ℝ × ℝ :=
    fun p => (max (-3) (min 3 p.1), max (-3) (min 3 p.2))
  have hCont_clamp : Continuous clampSq3 :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hMaps_clamp : ∀ p : ℝ × ℝ, clampSq3 p ∈ closedSquare2 3 := by
    intro p
    refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hId_clamp : ∀ p ∈ closedSquare2 3, clampSq3 p = p := by
    intro p hp
    rcases abs_le.mp hp.1 with ⟨h1a, h1b⟩
    rcases abs_le.mp hp.2 with ⟨h2a, h2b⟩
    dsimp only [clampSq3]
    exact Prod.ext (by rw [min_eq_right h1b, max_eq_right h1a])
      (by rw [min_eq_right h2b, max_eq_right h2a])

  let F_top_glob : ℝ × ℝ → R3 := fun p => Υ_pole_inv (bdryLiftTop3 (clampSq3 p))
  have hCont_Fglob : Continuous F_top_glob := by
    change Continuous (Υ_pole_inv ∘ (bdryLiftTop3 ∘ clampSq3))
    exact hPL_pole.2.1.1.comp_continuous (hCont_lift.comp hCont_clamp)
      (fun p => (hLiftTop_bdry _ (hMaps_clamp p)).1)
  let G_glob : ℝ × ℝ → R3 := fun p => y₀ + ρ • F_top_glob p
  have hCont_Gglob : Continuous G_glob :=
    (continuous_const (y := y₀)).add ((continuous_const (y := ρ)).smul hCont_Fglob)

  have hFglob_sq : ∀ p ∈ closedSquare2 3,
      F_top_glob p = Υ_pole_inv (bdryLiftTop3 p) ∧
      F_top_glob p ∈ plCubeBdry 1 ∧
      Υ_pole (F_top_glob p) = bdryLiftTop3 p := by
    intro p hp
    have hEq : F_top_glob p = Υ_pole_inv (bdryLiftTop3 p) := by
      dsimp only [F_top_glob]
      rw [hId_clamp p hp]
    have hLift3 : bdryLiftTop3 p ∈ plCubeBdry 3 := hLiftTop_bdry p hp
    have hMem1 : Υ_pole_inv (bdryLiftTop3 p) ∈ closedCube3 1 := hPL_pole.2.2.2.1 hLift3.1
    have hRight : Υ_pole (Υ_pole_inv (bdryLiftTop3 p)) = bdryLiftTop3 p :=
      hPL_pole.2.2.2.2.2 _ hLift3.1
    have hBdry1 : Υ_pole_inv (bdryLiftTop3 p) ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff]
      have hN := hNorm_pole _ hMem1
      rw [hRight, (hBdryCube_iff 3 _).mp hLift3] at hN
      linarith
    rw [hEq]
    exact ⟨rfl, hBdry1, hRight⟩

  have hEdge_iff_bdryM : ∀ p ∈ closedSquare2 3,
      p ∈ polyEdgeSet2D P_2D ↔ G_glob p ∈ M \ interior M := by
    intro p hp
    obtain ⟨_, hFb, hΥF⟩ := hFglob_sq p hp
    have hLoopMem : F_top_glob p ∈ bdryLoopSet3D L_verts ↔ p ∈ polyEdgeSet2D P_2D := by
      constructor
      · intro hFL
        have hImgMem : bdryLiftTop3 p ∈ Υ_pole '' bdryLoopSet3D L_verts :=
          ⟨F_top_glob p, hFL, hΥF⟩
        rw [hImgL] at hImgMem
        rcases hImgMem with ⟨p', hp', hp'_eq⟩
        rwa [← hLiftTop_inj hp'_eq]
      · intro hp_edge
        have hImgMem : bdryLiftTop3 p ∈ bdryLiftTop3 '' polyEdgeSet2D P_2D :=
          Set.mem_image_of_mem _ hp_edge
        rw [← hImgL] at hImgMem
        rcases hImgMem with ⟨q, hqL, hq_eq⟩
        have hq1 : q ∈ closedCube3 1 := by
          have hqL' := hqL
          rw [hLoopEq] at hqL'
          exact hqL'.1.1
        have hFq : F_top_glob p = q := by
          calc F_top_glob p = Υ_pole_inv (Υ_pole (F_top_glob p)) :=
                (hPL_pole.2.2.2.2.1 _ hFb.1).symm
            _ = Υ_pole_inv (Υ_pole q) := by rw [hΥF, hq_eq]
            _ = q := hPL_pole.2.2.2.2.1 q hq1
        rwa [hFq]
    rw [← hLoopMem, hLoopEq]
    exact ⟨fun h => h.2, fun h => ⟨hFb, h⟩⟩

  let U_pos : Set (ℝ × ℝ) := G_glob ⁻¹' interior M
  let U_neg : Set (ℝ × ℝ) := G_glob ⁻¹' (Mᶜ)
  have hOpen_Upos : IsOpen U_pos := isOpen_interior.preimage hCont_Gglob
  have hOpen_Uneg : IsOpen U_neg := hComp_M.isClosed.isOpen_compl.preimage hCont_Gglob
  have hDisj_U : Disjoint U_pos U_neg :=
    Set.disjoint_left.mpr (fun _ hp_pos hp_neg => hp_neg (interior_subset hp_pos))
  have hSubUnion : closedSquare2 3 \ polyEdgeSet2D P_2D ⊆ U_pos ∪ U_neg := by
    rintro p ⟨hp_sq, hp_not_edge⟩
    have hNotFr : G_glob p ∉ M \ interior M :=
      fun hFr => hp_not_edge ((hEdge_iff_bdryM p hp_sq).mpr hFr)
    by_cases hM : G_glob p ∈ M
    · left
      change G_glob p ∈ interior M
      by_contra hNotInt
      exact hNotFr ⟨hM, hNotInt⟩
    · exact Or.inr hM

  have hExt_sub_Uneg : closedSquare2 3 \ D_int ⊆ U_neg := by
    have hSubExt : closedSquare2 3 \ D_int ⊆ U_pos ∪ U_neg :=
      fun p ⟨hp_sq, hp_not_D⟩ => hSubUnion ⟨hp_sq, fun he => hp_not_D (hEdgeSubD he)⟩
    have hCornerSq : ((-3 : ℝ), (-3 : ℝ)) ∈ closedSquare2 3 :=
      ⟨by norm_num, by norm_num⟩
    have hF_corner : F_top_glob (-3, -3) = q_rim := by
      rw [(hFglob_sq (-3, -3) hCornerSq).1, ← hq_rim_img]
      exact hPL_pole.2.2.2.2.1 q_rim hq_rim_mem.1.1.1
    have hCornerNeg : ((-3 : ℝ), (-3 : ℝ)) ∈ U_neg := by
      change y₀ + ρ • F_top_glob (-3, -3) ∉ M
      rw [hF_corner]
      exact hPoleDisjM q_rim hq_rim_mem.1
    exact hPreconnExt.subset_right_of_subset_union hOpen_Upos hOpen_Uneg hDisj_U
      hSubExt ⟨(-3, -3), hCornerExt, hCornerNeg⟩

  have hInt_sub_Upos : D_int \ polyEdgeSet2D P_2D ⊆ U_pos := by
    have hSubInt : D_int \ polyEdgeSet2D P_2D ⊆ U_pos ∪ U_neg :=
      fun p ⟨hp_D, hp_ne⟩ => hSubUnion ⟨hDSubSq3 hp_D, hp_ne⟩
    have hq_int_not_open : q_int ∉ bdryOpenPoleSquare k_pole σ_pole c₀ c₁ r_p := by
      intro hq_open
      have hq_pole : q_int ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p :=
        ⟨hq_open.1, hq_open.2.1, le_of_lt hq_open.2.2.1, le_of_lt hq_open.2.2.2⟩
      exact hPoleDisjM q_int hq_pole (interior_subset hq_int_M)
    obtain ⟨p_int, hp_int_sq, hp_int_eq⟩ := (hPunc_pole q_int hq_int_bdry).mp hq_int_not_open
    have hF_pint : F_top_glob p_int = q_int := by
      rw [(hFglob_sq p_int hp_int_sq).1, ← hp_int_eq]
      exact hPL_pole.2.2.2.2.1 q_int hq_int_bdry.1
    have hp_int_pos : p_int ∈ U_pos := by
      change y₀ + ρ • F_top_glob p_int ∈ interior M
      rwa [hF_pint]
    have hp_int_not_edge : p_int ∉ polyEdgeSet2D P_2D := by
      intro he
      have hFr := (hEdge_iff_bdryM p_int hp_int_sq).mp he
      exact hFr.2 hp_int_pos
    have hp_int_D : p_int ∈ D_int := by
      by_contra hNotD
      exact Set.disjoint_left.mp hDisj_U hp_int_pos (hExt_sub_Uneg ⟨hp_int_sq, hNotD⟩)
    exact hPreconnInt.subset_left_of_subset_union hOpen_Upos hOpen_Uneg hDisj_U
      hSubInt ⟨p_int, ⟨hp_int_D, hp_int_not_edge⟩, hp_int_pos⟩

  have hBdryM_iff : ∀ q ∈ plCubeBdry 1,
      y₀ + ρ • q ∈ M ↔ ∃ p ∈ D_int, Υ_pole q = bdryLiftTop3 p := by
    intro q hq
    constructor
    · intro hqM
      have hq_not_open : q ∉ bdryOpenPoleSquare k_pole σ_pole c₀ c₁ r_p := by
        intro hq_open
        exact hPoleDisjM q
          ⟨hq_open.1, hq_open.2.1, le_of_lt hq_open.2.2.1, le_of_lt hq_open.2.2.2⟩ hqM
      obtain ⟨p, hp_sq, hp_eq⟩ := (hPunc_pole q hq).mp hq_not_open
      have hFq : F_top_glob p = q := by
        rw [(hFglob_sq p hp_sq).1, ← hp_eq]
        exact hPL_pole.2.2.2.2.1 q hq.1
      have hp_D : p ∈ D_int := by
        by_contra hNotD
        have hNeg : y₀ + ρ • F_top_glob p ∉ M := hExt_sub_Uneg ⟨hp_sq, hNotD⟩
        rw [hFq] at hNeg
        exact hNeg hqM
      exact ⟨p, hp_D, hp_eq⟩
    · rintro ⟨p, hp_D, hp_eq⟩
      have hp_sq : p ∈ closedSquare2 3 := hDSubSq3 hp_D
      have hFq : F_top_glob p = q := by
        rw [(hFglob_sq p hp_sq).1, ← hp_eq]
        exact hPL_pole.2.2.2.2.1 q hq.1
      rw [← hFq]
      by_cases he : p ∈ polyEdgeSet2D P_2D
      · exact ((hEdge_iff_bdryM p hp_sq).mp he).1
      · exact interior_subset (hInt_sub_Upos ⟨hp_D, he⟩)

  
  let α_hat : R3 → R3 := fun x => Υ_pole_inv (Ψ_hat (Υ_std x))
  let A_ρ : R3 → R3 := fun z => y₀ + ρ • z
  let φ : R3 → R3 := A_ρ ∘ α_hat
  let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}

  have hInj_std : Set.InjOn Υ_std (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = Υ_std_inv (Υ_std x₁) := (hPL_std.2.2.2.2.1 x₁ hx₁).symm
      _ = Υ_std_inv (Υ_std x₂) := by rw [hEq]
      _ = x₂ := hPL_std.2.2.2.2.1 x₂ hx₂
  have hInj_pole_inv : Set.InjOn Υ_pole_inv (closedCube3 3) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = Υ_pole (Υ_pole_inv w₁) := (hPL_pole.2.2.2.2.2 w₁ hw₁).symm
      _ = Υ_pole (Υ_pole_inv w₂) := by rw [hEq]
      _ = w₂ := hPL_pole.2.2.2.2.2 w₂ hw₂

  have hMaps_hat : Set.MapsTo Ψ_hat (closedCube3 3) (closedCube3 3) := by
    intro w hw
    rw [← hImg_hat]
    exact Set.mem_image_of_mem _ hw
  have hMaps_2 : Set.MapsTo (Ψ_hat ∘ Υ_std) (closedCube3 1) (closedCube3 3) :=
    hMaps_hat.comp hPL_std.2.2.1
  have hInj_2 : Set.InjOn (Ψ_hat ∘ Υ_std) (closedCube3 1) :=
    hInj_hat.comp hInj_std hPL_std.2.2.1
  have hMaps_α : Set.MapsTo α_hat (closedCube3 1) (closedCube3 1) :=
    hPL_pole.2.2.2.1.comp hMaps_2
  have hInj_α : Set.InjOn α_hat (closedCube3 1) :=
    hInj_pole_inv.comp hInj_2 hMaps_2

  have hPA_Aρ : IsPiecewiseAffineMapOn (closedCube3 1) A_ρ := by
    obtain ⟨cells_1, hPart_1, _⟩ := hPL_std.1.2
    let A_aff : R3 →ᵃ[ℝ] R3 :=
      (ρ • LinearMap.id (R := ℝ) (M := R3)).toAffineMap + AffineMap.const ℝ R3 y₀
    refine ⟨((continuous_const (y := y₀)).add ((continuous_const (y := ρ)).smul continuous_id)).continuousOn,
      cells_1, hPart_1, ?_⟩
    intro H _
    refine ⟨A_aff, ?_⟩
    intro z _
    change y₀ + ρ • z = ρ • z + y₀
    exact add_comm _ _

  have hPA_2 : IsPiecewiseAffineMapOn (closedCube3 1) (Ψ_hat ∘ Υ_std) :=
    hPAComp (closedCube3 1) (closedCube3 3) Υ_std Ψ_hat
      hPL_std.1 hInj_std hPL_std.2.2.1 hPA_hat
  have hPA_α : IsPiecewiseAffineMapOn (closedCube3 1) α_hat :=
    hPAComp (closedCube3 1) (closedCube3 3) (Ψ_hat ∘ Υ_std) Υ_pole_inv
      hPA_2 hInj_2 hMaps_2 hPL_pole.2.1
  have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
    hPAComp (closedCube3 1) (closedCube3 1) α_hat A_ρ
      hPA_α hInj_α hMaps_α hPA_Aρ

  have hInj_φ : Set.InjOn φ (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hsmul : ρ • α_hat x₁ = ρ • α_hat x₂ := add_left_cancel hEq
    have hα_eq : α_hat x₁ = α_hat x₂ := (smul_right_inj hρ_pos.ne').mp hsmul
    exact hInj_α hx₁ hx₂ hα_eq

  have hImg_α : α_hat '' closedCube3 1 = closedCube3 1 := by
    refine Set.Subset.antisymm (Set.mapsTo_iff_image_subset.mp hMaps_α) ?_
    intro z hz
    have hΥz : Υ_pole z ∈ closedCube3 3 := hPL_pole.2.2.1 hz
    rw [← hImg_hat] at hΥz
    rcases hΥz with ⟨w, hw, hw_eq⟩
    refine ⟨Υ_std_inv w, hPL_std.2.2.2.1 hw, ?_⟩
    dsimp only [α_hat]
    rw [hPL_std.2.2.2.2.2 w hw, hw_eq, hPL_pole.2.2.2.2.1 z hz]

  have hImg_φ : φ '' closedCube3 1 = U := by
    dsimp only [φ]
    rw [Set.image_comp, hImg_α]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      intro i
      change |(y₀ i + ρ * z i) - y₀ i| ≤ ρ
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_pos]
      exact mul_le_of_le_one_right (le_of_lt hρ_pos) (hz i)
    · intro hy
      let z : R3 := ρ⁻¹ • (y - y₀)
      have hz : z ∈ closedCube3 1 := by
        intro i
        change |ρ⁻¹ * (y i - y₀ i)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
        exact (inv_mul_le_iff₀ hρ_pos).mpr (by linarith [hy i])
      refine ⟨z, hz, ?_⟩
      dsimp only [A_ρ, z]
      rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]

  obtain ⟨φ_inv, hPA_φinv_raw, hLeft_φ, hRight_φ_raw⟩ :=
    hCollarInv (closedCube3 1) φ hComp_Cube1 hPA_φ hInj_φ
  have hPA_φinv : IsPiecewiseAffineMapOn U φ_inv := by
    rwa [hImg_φ] at hPA_φinv_raw
  have hRight_φ : ∀ y ∈ U, φ (φ_inv y) = y := by
    rwa [hImg_φ] at hRight_φ_raw
  have hMaps_φ : Set.MapsTo φ (closedCube3 1) U := by
    intro x hx
    rw [← hImg_φ]
    exact Set.mem_image_of_mem φ hx
  have hMaps_φinv : Set.MapsTo φ_inv U (closedCube3 1) := by
    intro y hy
    rw [← hImg_φ] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hLeft_φ x hx]
    exact hx
  have hPL_φ : IsPLHomeoOn (closedCube3 1) U φ φ_inv :=
    ⟨hPA_φ, hPA_φinv, hMaps_φ, hMaps_φinv, hLeft_φ, hRight_φ⟩

  have hNorm_α : ∀ x ∈ closedCube3 1, bdryCubeNorm (α_hat x) = bdryCubeNorm x := by
    intro x hx
    have h1 := hNorm_pole (α_hat x) (hMaps_α hx)
    have h2 : Υ_pole (α_hat x) = Ψ_hat (Υ_std x) :=
      hPL_pole.2.2.2.2.2 _ (hMaps_2 hx)
    rw [h2, hNorm_hat _ (hPL_std.2.2.1 hx), hNorm_std x hx] at h1
    linarith

  have hα0 : α_hat 0 = 0 := by
    have h0_mem : (0 : R3) ∈ closedCube3 1 := fun _ => by simp
    have hN0 : bdryCubeNorm (α_hat 0) = 0 := by
      rw [hNorm_α 0 h0_mem, (hNorm_eq_zero_iff 0).mpr rfl]
    exact (hNorm_eq_zero_iff _).mp hN0

  have hφ0 : φ 0 = y₀ := by
    change y₀ + ρ • α_hat 0 = y₀
    rw [hα0, smul_zero, add_zero]

  have hImg_open_α : α_hat '' openCube3 1 = openCube3 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_closed : x ∈ closedCube3 1 := fun i => le_of_lt (hx i)
      rw [hOpenCube_iff, hNorm_α x hx_closed]
      exact (hOpenCube_iff 1 x).mp hx
    · intro hz
      have hz_closed : z ∈ closedCube3 1 := fun i => le_of_lt (hz i)
      rw [← hImg_α] at hz_closed
      rcases hz_closed with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [hOpenCube_iff, ← hNorm_α x hx]
      exact (hOpenCube_iff 1 (α_hat x)).mp hz

  have hφ_open : φ '' openCube3 1 = {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ} := by
    dsimp only [φ]
    rw [Set.image_comp, hImg_open_α]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      intro i
      change |(y₀ i + ρ * z i) - y₀ i| < ρ
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_pos]
      exact mul_lt_of_lt_one_right hρ_pos (hz i)
    · intro hy
      let z : R3 := ρ⁻¹ • (y - y₀)
      have hz : z ∈ openCube3 1 := by
        intro i
        change |ρ⁻¹ * (y i - y₀ i)| < 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
        exact (inv_mul_lt_iff₀ hρ_pos).mpr (by linarith [hy i])
      refine ⟨z, hz, ?_⟩
      dsimp only [A_ρ, z]
      rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]

  have hΥ_α : ∀ x ∈ closedCube3 1, Υ_pole (α_hat x) = Ψ_hat (Υ_std x) :=
    fun x hx => hPL_pole.2.2.2.2.2 (Ψ_hat (Υ_std x)) (hMaps_2 hx)

  have hRay_α : ∀ x' ∈ plCubeBdry 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      α_hat (r • x') = r • α_hat x' := by
    intro x' hx' r hr
    have hαx'_bdry : α_hat x' ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, hNorm_α x' hx'.1]
      exact (hBdryCube_iff 1 x').mp hx'
    have hrα_mem : r • α_hat x' ∈ closedCube3 1 := by
      rw [hCube_iff, hNorm_smul r hr.1, (hBdryCube_iff 1 _).mp hαx'_bdry, mul_one]
      exact hr.2
    have hΥx'_bdry3 : Υ_std x' ∈ plCubeBdry 3 := by
      rw [hBdryCube_iff, hNorm_std x' hx'.1, (hBdryCube_iff 1 x').mp hx', mul_one]
    have hEqPole : Υ_pole (r • α_hat x') = Ψ_hat (Υ_std (r • x')) := by
      calc Υ_pole (r • α_hat x')
          = r • Υ_pole (α_hat x') := hRay_pole (α_hat x') hαx'_bdry r hr
        _ = r • Ψ_hat (Υ_std x') := by rw [hΥ_α x' hx'.1]
        _ = Ψ_hat (r • Υ_std x') := (hRay_hat (Υ_std x') hΥx'_bdry3 r hr).symm
        _ = Ψ_hat (Υ_std (r • x')) := by rw [hRay_std x' hx' r hr]
    calc α_hat (r • x')
        = Υ_pole_inv (Ψ_hat (Υ_std (r • x'))) := rfl
      _ = Υ_pole_inv (Υ_pole (r • α_hat x')) := by rw [← hEqPole]
      _ = r • α_hat x' := hPL_pole.2.2.2.2.1 _ hrα_mem

  have hBdryHemi : ∀ x' ∈ plCubeBdry 1, y₀ + ρ • α_hat x' ∈ M ↔ 0 ≤ x' 2 := by
    intro x' hx'
    have hαx'_bdry : α_hat x' ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, hNorm_α x' hx'.1]
      exact (hBdryCube_iff 1 x').mp hx'
    rw [hBdryM_iff (α_hat x') hαx'_bdry, hΥ_α x' hx'.1]
    constructor
    · rintro ⟨p, hp_D, hΨeq⟩
      let z : R3 := Υ_std x'
      have hz_bdry3 : z ∈ plCubeBdry 3 := by
        rw [hBdryCube_iff, hNorm_std x' hx'.1, (hBdryCube_iff 1 x').mp hx', mul_one]
      have hz2_eq : z 2 = 3 := by
        have hz2_le : z 2 ≤ 3 := (abs_le.mp (hz_bdry3.1 2)).2
        rcases lt_or_eq_of_le hz2_le with hlt | heq
        · exfalso
          have hFix : Ψ_hat z = z := hLow_hat z hz_bdry3 hlt
          have hEq2 : (Ψ_hat z) 2 = (bdryLiftTop3 p) 2 := congrArg (fun v : R3 => v 2) hΨeq
          rw [hFix, (hLiftTop_coords p).2.2] at hEq2
          linarith
        · exact heq
      let p₀ : ℝ × ℝ := (z 0, z 1)
      have hp₀_sq3 : p₀ ∈ closedSquare2 3 := ⟨hz_bdry3.1 0, hz_bdry3.1 1⟩
      have hz_lift : z = bdryLiftTop3 p₀ := by
        ext i
        fin_cases i
        · exact (hLiftTop_coords p₀).1.symm
        · exact (hLiftTop_coords p₀).2.1.symm
        · exact hz2_eq.trans (hLiftTop_coords p₀).2.2.symm
      have hΨp₀ : Ψ_2D p₀ = p := by
        apply hLiftTop_inj
        rw [← hLift_hat p₀ hp₀_sq3, ← hz_lift]
        exact hΨeq
      have hp₀_in_img : Ψ_2D p₀ ∈ Ψ_2D '' closedSquare2 (3 / 2) := by
        rw [hImgSq_Ψ2D, hΨp₀]
        exact hp_D
      rcases hp₀_in_img with ⟨p₁, hp₁_32, hp₁_eq⟩
      have hp₁_sq3 : p₁ ∈ closedSquare2 3 :=
        ⟨le_trans hp₁_32.1 (by norm_num), le_trans hp₁_32.2 (by norm_num)⟩
      have hp₀_eq_p₁ : p₀ = p₁ := hBij_Ψ2D.injOn hp₀_sq3 hp₁_sq3 hp₁_eq.symm
      rw [hHemi_std x' hx']
      exact ⟨p₀, hp₀_eq_p₁ ▸ hp₁_32, hz_lift⟩
    · intro hx'2
      obtain ⟨p₀, hp₀_32, hz_eq⟩ := (hHemi_std x' hx').mp hx'2
      have hp₀_sq3 : p₀ ∈ closedSquare2 3 :=
        ⟨le_trans hp₀_32.1 (by norm_num), le_trans hp₀_32.2 (by norm_num)⟩
      refine ⟨Ψ_2D p₀, ?_, ?_⟩
      · rw [← hImgSq_Ψ2D]
        exact Set.mem_image_of_mem _ hp₀_32
      · rw [hz_eq, hLift_hat p₀ hp₀_sq3]

  have hCubeM_iff : ∀ x ∈ closedCube3 1, φ x ∈ M ↔ 0 ≤ x 2 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [hφ0]
      exact ⟨fun _ => by simp, fun _ => hy₀_M⟩
    · let r : ℝ := bdryCubeNorm x
      have hr_pos : 0 < r :=
        lt_of_le_of_ne (hNorm_nonneg x)
          (Ne.symm (fun hr0 => hx0 ((hNorm_eq_zero_iff x).mp hr0)))
      have hr_le : r ≤ 1 := (hCube_iff 1 x).mp hx
      let x' : R3 := r⁻¹ • x
      have hx'_bdry : x' ∈ plCubeBdry 1 := by
        rw [hBdryCube_iff, hNorm_smul r⁻¹ (le_of_lt (inv_pos.mpr hr_pos))]
        exact inv_mul_cancel₀ hr_pos.ne'
      have hrx' : r • x' = x := by
        dsimp only [x']
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      have hα_ray : α_hat x = r • α_hat x' := by
        conv_lhs => rw [← hrx']
        exact hRay_α x' hx'_bdry r ⟨le_of_lt hr_pos, hr_le⟩
      have hαx'_norm : bdryCubeNorm (α_hat x') = 1 := by
        rw [hNorm_α x' hx'_bdry.1]
        exact (hBdryCube_iff 1 x').mp hx'_bdry
      have hrα_norm : bdryCubeNorm (r • α_hat x') = r := by
        rw [hNorm_smul r (le_of_lt hr_pos), hαx'_norm, mul_one]
      have hrα_mem : r • α_hat x' ∈ closedCube3 1 := by
        rw [hCube_iff, hrα_norm]
        exact hr_le
      have hrα_ne : r • α_hat x' ≠ 0 := by
        intro h0
        have hN0 : bdryCubeNorm (r • α_hat x') = 0 := (hNorm_eq_zero_iff _).mpr h0
        rw [hrα_norm] at hN0
        exact hr_pos.ne' hN0
      have hrα_unit : (bdryCubeNorm (r • α_hat x'))⁻¹ • (r • α_hat x') = α_hat x' := by
        rw [hrα_norm, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      change y₀ + ρ • α_hat x ∈ M ↔ 0 ≤ x 2
      rw [hα_ray, hCone_M (r • α_hat x') hrα_mem hrα_ne, hrα_unit, hBdryHemi x' hx'_bdry]
      change 0 ≤ r⁻¹ * x 2 ↔ 0 ≤ x 2
      exact mul_nonneg_iff_of_pos_left (inv_pos.mpr hr_pos)

  have hInter_M : U ∩ M = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    ext y
    constructor
    · rintro ⟨hyU, hyM⟩
      rw [← hImg_φ] at hyU
      rcases hyU with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, (hCubeM_iff x hx).mp hyM⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
      exact ⟨hMaps_φ hx, (hCubeM_iff x hx).mpr hx2⟩

  exact ⟨ρ, φ, φ_inv, hρ_pos, hρ_lt, hU_sub_Osup, hPL_φ, hφ0, hφ_open, hInter_M⟩


theorem collar_column_chart_cover_exists (hTK : OrientedPAShellToolkitProp)
    (hGPA : GlobalPAExtAndClampProp)
    (M O_sup : Set R3)
    (b_ext b_ext_inv π_base : R3 → R3)
    (η_ht : R3 → ℝ)
    (P_ext : R3 × ℝ → R3)
    (hComp_M : IsCompact M)
    (hPA_ext : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) b_ext)
    (hInj_ext : Set.InjOn b_ext (plTorusShell (1 / 2) (5 / 8)))
    (hPA_inv : IsPiecewiseAffineMapOn (b_ext '' plTorusShell (1 / 2) (5 / 8)) b_ext_inv)
    (hMaps_inv : Set.MapsTo b_ext_inv (b_ext '' plTorusShell (1 / 2) (5 / 8))
      (plTorusShell (1 / 2) (5 / 8)))
    (hLeft_ext : ∀ u ∈ plTorusShell (1 / 2) (5 / 8), b_ext_inv (b_ext u) = u)
    (hRight_ext : ∀ y ∈ b_ext '' plTorusShell (1 / 2) (5 / 8), b_ext (b_ext_inv y) = y)
    (hBdry_ext : O_sup ∩ (M \ interior M) = b_ext '' plTorusBdry (1 / 2))
    (hDisj_ext : Disjoint M (b_ext '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2))))
    (hCharts : HasSmallCubeBdryChartsOn M O_sup (b_ext '' plTorusBdry (1 / 2)))
    (hPA_π : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) π_base)
    (hMaps_π : Set.MapsTo π_base (plTorusShell (1 / 2) (5 / 8)) (plTorusBdry (1 / 2)))
    (hCont_η : ContinuousOn η_ht (plTorusShell (1 / 2) (5 / 8)))
    (hMaps_η : Set.MapsTo η_ht (plTorusShell (1 / 2) (5 / 8)) (Set.Icc (0 : ℝ) (1 / 2)))
    (hZero_η : ∀ w ∈ plTorusShell (1 / 2) (5 / 8), η_ht w = 0 ↔ w ∈ plTorusBdry (1 / 2))
    (hPext_props : ∀ u ∈ plTorusBdry (1 / 2), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      P_ext (u, s) ∈ plTorusShell (1 / 2) (5 / 8) ∧
      π_base (P_ext (u, s)) = u ∧
      η_ht (P_ext (u, s)) = s)
    (hPext_id : ∀ w ∈ plTorusShell (1 / 2) (5 / 8), P_ext (π_base w, η_ht w) = w)
    (hPext_zero : ∀ u ∈ plTorusBdry (1 / 2), P_ext (u, 0) = u)
    (hPext_pull : ∀ α : R3 → R3,
      IsGlobalPAVec α →
      Set.MapsTo α {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} (plTorusBdry (1 / 2)) →
      IsPiecewiseAffineMapOn {z : R3 | |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1 / 2}
        (fun z => P_ext (α (BraidClosure.mkR3 (z 0) (z 1) 0), z 2))) :
    ∃ charts : List CollarColumnChart,
      (∀ ch ∈ charts,
        ValidCollarColumnChart M O_sup (b_ext '' plTorusShell (1 / 2) (5 / 8))
          (b_ext '' plTorusBdry (1 / 2)) b_ext b_ext_inv P_ext ch) ∧
      (∀ b ∈ b_ext '' plTorusBdry (1 / 2), ∃ ch ∈ charts, ch.hat b = 1 / 2) :=
by
  classical
  let S_ext : Set R3 := plTorusShell (1 / 2) (5 / 8)
  let B_half : Set R3 := plTorusBdry (1 / 2)
  let C_ext : Set R3 := b_ext '' S_ext
  let T : Set R3 := b_ext '' B_half

  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk_eq : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hMk_eq0 : ∀ (x : R3), x 2 = 0 → BraidClosure.mkR3 (x 0) (x 1) 0 = x := by
    intro x hx2
    have h := hMk_eq x
    rwa [hx2] at h

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  
  have hClosedBoxAt : ∀ (c : R3) (B : ℝ), IsClosed {y : R3 | ∀ i : Fin 3, |y i - c i| ≤ B} := by
    intro c B
    have hEq : {y : R3 | ∀ i : Fin 3, |y i - c i| ≤ B} =
        ⋂ i : Fin 3, {y : R3 | |y i - c i| ≤ B} := by
      ext y; simp
    rw [hEq]
    exact isClosed_iInter fun i =>
      isClosed_le ((hCont_coord i).sub continuous_const).abs continuous_const
  have hOpenBoxAt : ∀ (c : R3) (B : ℝ), IsOpen {y : R3 | ∀ i : Fin 3, |y i - c i| < B} := by
    intro c B
    have hEq : {y : R3 | ∀ i : Fin 3, |y i - c i| < B} =
        ⋂ i : Fin 3, {y : R3 | |y i - c i| < B} := by
      ext y; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
  have hCompBoxAt : ∀ (c : R3) (B : ℝ), IsCompact {y : R3 | ∀ i : Fin 3, |y i - c i| ≤ B} := by
    intro c B
    let K : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall c (2 * K))
      (hClosedBoxAt c B) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hK0 : 0 ≤ K := le_max_right B 0
    have hBK : B ≤ K := le_max_left B 0
    have h0 : |y 0 - c 0| ≤ K := le_trans (hy 0) hBK
    have h1 : |y 1 - c 1| ≤ K := le_trans (hy 1) hBK
    have h2 : |y 2 - c 2| ≤ K := le_trans (hy 2) hBK
    have hsq0 : |y 0 - c 0| ^ 2 ≤ K ^ 2 := by nlinarith [abs_nonneg (y 0 - c 0)]
    have hsq1 : |y 1 - c 1| ^ 2 ≤ K ^ 2 := by nlinarith [abs_nonneg (y 1 - c 1)]
    have hsq2 : |y 2 - c 2| ^ 2 ≤ K ^ 2 := by nlinarith [abs_nonneg (y 2 - c 2)]
    have hnorm_sq : ‖y - c‖ ^ 2 = ∑ i : Fin 3, ‖(y - c).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - c)
    rw [Fin.sum_univ_three] at hnorm_sq
    have hd0 : ‖(y - c).ofLp 0‖ ^ 2 = |y 0 - c 0| ^ 2 := by simp [Real.norm_eq_abs]
    have hd1 : ‖(y - c).ofLp 1‖ ^ 2 = |y 1 - c 1| ^ 2 := by simp [Real.norm_eq_abs]
    have hd2 : ‖(y - c).ofLp 2‖ ^ 2 = |y 2 - c 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (y - c)]
  have hCubeEq : ∀ B : ℝ, closedCube3 B = {y : R3 | ∀ i : Fin 3, |y i - (0 : R3) i| ≤ B} := by
    intro B; ext y; simp [closedCube3]
  have hOpenCubeEq : ∀ B : ℝ, openCube3 B = {y : R3 | ∀ i : Fin 3, |y i - (0 : R3) i| < B} := by
    intro B; ext y; simp [openCube3]
  have hCompCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B; rw [hCubeEq B]; exact hCompBoxAt 0 B
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B; rw [hOpenCubeEq B]; exact hOpenBoxAt 0 B
  have hOpenSubClosed1 : openCube3 1 ⊆ closedCube3 1 := fun _ hx i => le_of_lt (hx i)

  
  have hSub_bdry_ext : B_half ⊆ S_ext := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨le_of_eq hd.symm, by linarith⟩
  have hComp_Sext : IsCompact S_ext := by
    have hCl : IsClosed S_ext :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    refine IsCompact.of_isClosed_subset (hCompCube (21 / 8)) hCl ?_
    intro u hu i
    have hd : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 5 / 8 := hu.2
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 5 / 8 := le_trans (le_max_left _ _) hd
    have h2 : |u 2| ≤ 5 / 8 := le_trans (le_max_right _ _) hd
    have hm : max (|u 0|) (|u 1|) ≤ 21 / 8 := by linarith [(abs_le.mp h1).2]
    fin_cases i
    · change |u 0| ≤ 21 / 8; exact le_trans (le_max_left _ _) hm
    · change |u 1| ≤ 21 / 8; exact le_trans (le_max_right _ _) hm
    · change |u 2| ≤ 21 / 8; linarith
  have hComp_Bhalf : IsCompact B_half :=
    IsCompact.of_isClosed_subset hComp_Sext (isClosed_eq hCont_dist continuous_const) hSub_bdry_ext
  have hComp_Cext : IsCompact C_ext := hComp_Sext.image_of_continuousOn hPA_ext.1
  have hClosed_Cext : IsClosed C_ext := hComp_Cext.isClosed
  have hComp_T : IsCompact T :=
    hComp_Bhalf.image_of_continuousOn (hPA_ext.1.mono hSub_bdry_ext)
  have hClosed_T : IsClosed T := hComp_T.isClosed
  have hComp_ColBox : IsCompact collarColBox := by
    have hCl : IsClosed collarColBox :=
      (isClosed_le (hCont_coord 0).abs continuous_const).inter
        ((isClosed_le (hCont_coord 1).abs continuous_const).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (hCont_coord 2) continuous_const)))
    refine IsCompact.of_isClosed_subset (hCompCube 1) hCl ?_
    intro z ⟨hz0, hz1, hz2a, hz2b⟩ i
    fin_cases i
    · exact hz0
    · exact hz1
    · change |z 2| ≤ 1; exact abs_le.mpr ⟨hz2a, by linarith⟩

  
  have hT_sub_MO : T ⊆ M ∩ O_sup := by
    intro y hy
    dsimp only [T, B_half] at hy
    rw [← hBdry_ext] at hy
    exact ⟨hy.2.1, hy.1⟩
  have hT_sub_bdryM : T ⊆ M \ interior M := by
    intro y hy
    dsimp only [T, B_half] at hy
    rw [← hBdry_ext] at hy
    exact hy.2
  have hMC_eq_T : M ∩ C_ext = T := by
    ext y
    constructor
    · rintro ⟨hyM, u, huS, rfl⟩
      by_cases huB : u ∈ B_half
      · exact Set.mem_image_of_mem _ huB
      · exfalso
        exact Set.disjoint_left.mp hDisj_ext hyM (Set.mem_image_of_mem _ ⟨huS, huB⟩)
    · intro hyT
      exact ⟨(hT_sub_MO hyT).1, Set.image_mono hSub_bdry_ext hyT⟩

  let π_Cext : R3 → R3 := fun y => b_ext (π_base (b_ext_inv y))
  have hCont_πC : ContinuousOn π_Cext C_ext :=
    hPA_ext.1.comp (hPA_π.1.comp hPA_inv.1 hMaps_inv)
      (fun _ hy => hSub_bdry_ext (hMaps_π (hMaps_inv hy)))
  have hπ_id_T : ∀ y ∈ T, π_Cext y = y := by
    rintro _ ⟨u, huB, rfl⟩
    have hπu : π_base u = u := by
      have h0 := (hPext_props u huB 0 ⟨le_rfl, by norm_num⟩).2.1
      rwa [hPext_zero u huB] at h0
    dsimp only [π_Cext]
    rw [hLeft_ext u (hSub_bdry_ext huB), hπu]

  
  obtain ⟨hGPA_aff, hGPA_scale, hGPA_bin, hGPA_toPA, _⟩ := global_pa_lattice_and_mcshane_approx
  have hPAComp := piecewise_affine_and_global_pl_homeo_comp.1

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInner_e : ∀ x : R3,
      inner ℝ e₀ x = x 0 ∧ inner ℝ e₁ x = x 1 ∧ inner ℝ e₂ x = x 2 := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e₀, e₁, e₂, BraidClosure.mkR3]
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    have h0 := hGPA_aff 0 c
    have hEq : (fun x : R3 => inner ℝ (0 : R3) x + c) = (fun _ : R3 => c) := by
      funext x; simp
    rwa [hEq] at h0
  have hGPA_id : IsGlobalPAVec (fun x : R3 => x) := by
    intro i
    fin_cases i
    · have h := hGPA_aff e₀ 0
      have hEq : (fun x : R3 => inner ℝ e₀ x + 0) = (fun x : R3 => x 0) := by
        funext x; rw [(hInner_e x).1, add_zero]
      rwa [hEq] at h
    · have h := hGPA_aff e₁ 0
      have hEq : (fun x : R3 => inner ℝ e₁ x + 0) = (fun x : R3 => x 1) := by
        funext x; rw [(hInner_e x).2.1, add_zero]
      rwa [hEq] at h
    · have h := hGPA_aff e₂ 0
      have hEq : (fun x : R3 => inner ℝ e₂ x + 0) = (fun x : R3 => x 2) := by
        funext x; rw [(hInner_e x).2.2, add_zero]
      rwa [hEq] at h
  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hNeg : IsGlobalPA (fun x => (-1 : ℝ) * f x) := hGPA_scale (-1) f hf
    have hMax : IsGlobalPA (fun x => max (f x) ((-1 : ℝ) * f x)) :=
      (hGPA_bin f (fun x => (-1 : ℝ) * f x) hf hNeg).2.2.1
    have hEq : (fun x : R3 => max (f x) ((-1 : ℝ) * f x)) = (fun x => |f x|) := by
      funext x
      rw [neg_one_mul, ← abs_eq_max_neg]
    rwa [hEq] at hMax

  have hNe_Cext : C_ext.Nonempty := by
    let u_base : R3 := BraidClosure.mkR3 (5 / 2) 0 0
    have hu_base : u_base ∈ B_half := by
      change max (|max (|u_base 0|) (|u_base 1|) - 2|) (|u_base 2|) = 1 / 2
      simp [u_base, BraidClosure.mkR3]
      norm_num
    exact ⟨b_ext u_base, Set.mem_image_of_mem _ (hSub_bdry_ext hu_base)⟩
  obtain ⟨b_inv_ext, hEq_binv, hPull_binv⟩ := hGPA.1 C_ext b_ext_inv hComp_Cext hNe_Cext hPA_inv

  
  let Z_minus : Set R3 := {z : R3 | |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ -1 ≤ z 2 ∧ z 2 ≤ 0}
  let Z_plus : Set R3 := {z : R3 | |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1 / 2}
  have hCl_Zminus : IsClosed Z_minus :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le (hCont_coord 1).abs continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (hCont_coord 2) continuous_const)))
  have hCl_Zplus : IsClosed Z_plus :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le (hCont_coord 1).abs continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (hCont_coord 2) continuous_const)))
  have hBox_union : collarColBox = Z_minus ∪ Z_plus := by
    ext z
    simp only [collarColBox, Z_minus, Z_plus, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨h0, h1, h2a, h2b⟩
      rcases le_total (z 2) 0 with hle | hge
      · exact Or.inl ⟨h0, h1, h2a, hle⟩
      · exact Or.inr ⟨h0, h1, hge, h2b⟩
    · rintro (⟨h0, h1, h2a, h2b⟩ | ⟨h0, h1, h2a, h2b⟩)
      · exact ⟨h0, h1, h2a, by linarith⟩
      · exact ⟨h0, h1, by linarith, h2b⟩
  have hDisj_intZ : Disjoint (interior Z_minus) (interior Z_plus) := by
    rw [Set.disjoint_left]
    intro z hz_m hz_p
    have hz2_nonneg : 0 ≤ z 2 := (interior_subset hz_p).2.2.1
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_m
    let z' : R3 := z + (ε / 2) • e₂
    have hz'_ball : z' ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - z = (ε / 2) • e₂ := add_sub_cancel_left z _
      rw [hsub]
      have hnorm_sq : ‖(ε / 2) • e₂‖ ^ 2 = ∑ i : Fin 3, ‖((ε / 2) • e₂).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) ((ε / 2) • e₂)
      rw [Fin.sum_univ_three] at hnorm_sq
      have hd0 : ‖((ε / 2) • e₂).ofLp 0‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
      have hd1 : ‖((ε / 2) • e₂).ofLp 1‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
      have hd2 : ‖((ε / 2) • e₂).ofLp 2‖ ^ 2 = (ε / 2) ^ 2 := by
        simp [e₂, BraidClosure.mkR3, Real.norm_eq_abs, abs_of_pos hε_pos]
      nlinarith [norm_nonneg ((ε / 2) • e₂)]
    have hz'_m : z' ∈ Z_minus := interior_subset (hBall hz'_ball)
    have hz'2_le : z' 2 ≤ 0 := hz'_m.2.2.2
    have hz'2_eq : z' 2 = z 2 + ε / 2 := by
      dsimp only [z']
      simp [e₂, BraidClosure.mkR3]
    linarith

  let F_minus : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) (-z 2)
  have hPA_Fminus : IsPiecewiseAffineMapOn Z_minus F_minus := by
    let cellZm : PolyCell3 := [(e₀, 1), (-e₀, 1), (e₁, 1), (-e₁, 1), (e₂, 0), (-e₂, 1)]
    have hCellEq : polyCellSet cellZm = Z_minus := by
      ext z
      simp only [polyCellSet, cellZm, Z_minus, Set.mem_setOf_eq, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, inner_neg_left,
        (hInner_e z).1, (hInner_e z).2.1, (hInner_e z).2.2]
      constructor
      · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩
        exact ⟨abs_le.mpr ⟨by linarith, h0p⟩, abs_le.mpr ⟨by linarith, h1p⟩, by linarith, h2p⟩
      · rintro ⟨h0, h1, h2a, h2b⟩
        rcases abs_le.mp h0 with ⟨h0a, h0b⟩
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        exact ⟨h0b, by linarith, h1b, by linarith, h2b, by linarith⟩
    have hPart_Zm : IsPolyCellPartition Z_minus [cellZm] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_singleton.mp hH with rfl
        rw [hCellEq]
        let O_m : Set R3 := {z : R3 | |z 0| < 1 ∧ |z 1| < 1 ∧ -1 < z 2 ∧ z 2 < 0}
        have hOpen_Om : IsOpen O_m :=
          (isOpen_lt (hCont_coord 0).abs continuous_const).inter
            ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
              ((isOpen_lt continuous_const (hCont_coord 2)).inter
                (isOpen_lt (hCont_coord 2) continuous_const)))
        have hSub_Om : O_m ⊆ Z_minus := fun z ⟨h0, h1, h2a, h2b⟩ =>
          ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2a, le_of_lt h2b⟩
        refine ⟨BraidClosure.mkR3 0 0 (-1 / 2), interior_maximal hSub_Om hOpen_Om ?_⟩
        simp [O_m, BraidClosure.mkR3]
        norm_num
      · intro i j hij
        have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
      · ext z
        simp [hCellEq]
    have hNegZ2 : IsGlobalPA (fun z : R3 => -z 2) := by
      have hRaw := hGPA_scale (-1) (fun z => z 2) (hGPA_id 2)
      have hEq : (fun z : R3 => (-1 : ℝ) * z 2) = (fun z : R3 => -z 2) := by
        funext z; ring
      rwa [hEq] at hRaw
    exact hGPA_toPA Z_minus [cellZm] (fun z => z 0) (fun z => z 1) (fun z => -z 2)
      hPart_Zm (hGPA_id 0) (hGPA_id 1) hNegZ2
  have hInv_Fminus : ∀ z : R3, F_minus (F_minus z) = z := by
    intro z
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [F_minus, BraidClosure.mkR3]
  have hInj_Fminus : Set.InjOn F_minus Z_minus := by
    intro z₁ _ z₂ _ hEq
    calc z₁ = F_minus (F_minus z₁) := (hInv_Fminus z₁).symm
      _ = F_minus (F_minus z₂) := by rw [hEq]
      _ = z₂ := hInv_Fminus z₂
  have hMaps_Fminus : Set.MapsTo F_minus Z_minus (closedCube3 1) := by
    intro z ⟨h0, h1, h2a, h2b⟩ i
    fin_cases i
    · change |(F_minus z) 0| ≤ 1; rw [hMk0]; exact h0
    · change |(F_minus z) 1| ≤ 1; rw [hMk1]; exact h1
    · change |(F_minus z) 2| ≤ 1; rw [hMk2]; exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hPastePA : ∀ (X₁ X₂ : Set R3) (F F₁ F₂ : R3 → R3),
      IsClosed X₁ → IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisjInt hPA₁ hPA₂ hEq₁ hEq₂
    rcases hPA₁ with ⟨hCont₁, cells₁, ⟨hNe₁, hDisj₁, hCar₁⟩, hAff₁⟩
    rcases hPA₂ with ⟨hCont₂, cells₂, ⟨hNe₂, hDisj₂, hCar₂⟩, hAff₂⟩
    have hSub₁ : ∀ H ∈ cells₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hCar₁]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ cells₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hCar₂]; exact ⟨H, hH, hx⟩
    refine ⟨(hCont₁.congr hEq₁).union_of_isClosed (hCont₂.congr hEq₂) hCl₁ hCl₂,
      cells₁ ++ cells₂, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hNe₁ H h1
      · exact hNe₂ H h2
    · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
      have hij_val : iv ≠ jv := fun h => hij (Fin.ext h)
      have hiv_len : iv < cells₁.length + cells₂.length := by
        rwa [List.length_append] at hiv
      have hjv_len : jv < cells₁.length + cells₂.length := by
        rwa [List.length_append] at hjv
      by_cases hi1 : iv < cells₁.length
      · have hgi : (cells₁ ++ cells₂)[(⟨iv, hiv⟩ : Fin (cells₁ ++ cells₂).length)] =
            cells₁[iv]'hi1 := by
          change (cells₁ ++ cells₂)[iv] = cells₁[iv]
          exact List.getElem_append_left hi1
        by_cases hj1 : jv < cells₁.length
        · have hgj : (cells₁ ++ cells₂)[(⟨jv, hjv⟩ : Fin (cells₁ ++ cells₂).length)] =
              cells₁[jv]'hj1 := by
            change (cells₁ ++ cells₂)[jv] = cells₁[jv]
            exact List.getElem_append_left hj1
          rw [hgi, hgj]
          exact hDisj₁ ⟨iv, hi1⟩ ⟨jv, hj1⟩ (fun h => hij_val (Fin.mk.inj_iff.mp h))
        · have hj2_le : cells₁.length ≤ jv := Nat.le_of_not_lt hj1
          have hj2_lt : jv - cells₁.length < cells₂.length := by omega
          have hgj : (cells₁ ++ cells₂)[(⟨jv, hjv⟩ : Fin (cells₁ ++ cells₂).length)] =
              cells₂[jv - cells₁.length]'hj2_lt := by
            change (cells₁ ++ cells₂)[jv] = cells₂[jv - cells₁.length]
            exact List.getElem_append_right hj2_le
          rw [hgi, hgj]
          exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
            (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · have hi2_le : cells₁.length ≤ iv := Nat.le_of_not_lt hi1
        have hi2_lt : iv - cells₁.length < cells₂.length := by omega
        have hgi : (cells₁ ++ cells₂)[(⟨iv, hiv⟩ : Fin (cells₁ ++ cells₂).length)] =
            cells₂[iv - cells₁.length]'hi2_lt := by
          change (cells₁ ++ cells₂)[iv] = cells₂[iv - cells₁.length]
          exact List.getElem_append_right hi2_le
        by_cases hj1 : jv < cells₁.length
        · have hgj : (cells₁ ++ cells₂)[(⟨jv, hjv⟩ : Fin (cells₁ ++ cells₂).length)] =
              cells₁[jv]'hj1 := by
            change (cells₁ ++ cells₂)[jv] = cells₁[jv]
            exact List.getElem_append_left hj1
          rw [hgi, hgj]
          exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
            (interior_mono (hSub₁ _ (List.getElem_mem _)))
        · have hj2_le : cells₁.length ≤ jv := Nat.le_of_not_lt hj1
          have hj2_lt : jv - cells₁.length < cells₂.length := by omega
          have hgj : (cells₁ ++ cells₂)[(⟨jv, hjv⟩ : Fin (cells₁ ++ cells₂).length)] =
              cells₂[jv - cells₁.length]'hj2_lt := by
            change (cells₁ ++ cells₂)[jv] = cells₂[jv - cells₁.length]
            exact List.getElem_append_right hj2_le
          rw [hgi, hgj]
          refine hDisj₂ ⟨iv - cells₁.length, hi2_lt⟩ ⟨jv - cells₁.length, hj2_lt⟩ ?_
          intro hEqFin
          have hEqSub : iv - cells₁.length = jv - cells₁.length := Fin.mk.inj_iff.mp hEqFin
          omega
    · ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append]
      constructor
      · rintro (hx1 | hx2)
        · rw [hCar₁] at hx1
          rcases hx1 with ⟨H, hH, hxH⟩
          exact ⟨H, Or.inl hH, hxH⟩
        · rw [hCar₂] at hx2
          rcases hx2 with ⟨H, hH, hxH⟩
          exact ⟨H, Or.inr hH, hxH⟩
      · rintro ⟨H, hH1 | hH2, hxH⟩
        · exact Or.inl (hSub₁ H hH1 hxH)
        · exact Or.inr (hSub₂ H hH2 hxH)
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · obtain ⟨A, hA⟩ := hAff₁ H h1
        exact ⟨A, (hEq₁.mono (hSub₁ H h1)).trans hA⟩
      · obtain ⟨A, hA⟩ := hAff₂ H h2
        exact ⟨A, (hEq₂.mono (hSub₂ H h2)).trans hA⟩

  
  have hPointChart : ∀ p : T, ∃ (ch : CollarColumnChart) (W₀ : Set R3),
      ValidCollarColumnChart M O_sup C_ext T b_ext b_ext_inv P_ext ch ∧
      IsOpen W₀ ∧ p.1 ∈ W₀ ∧ (∀ y ∈ W₀, ch.hat y = 1 / 2) := by
    rintro ⟨y₀, hy₀⟩
    obtain ⟨ρ, φ, φ_inv, hρ_pos, _, hU_sub, hPL_φ, hφ0, hφ_open, hInter⟩ :=
      hCharts y₀ hy₀ 1 zero_lt_one
    let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}
    let V : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
    have hφ_open' : φ '' openCube3 1 = V := hφ_open
    have hComp_U : IsCompact U := hCompBoxAt y₀ ρ
    have hOpen_V : IsOpen V := hOpenBoxAt y₀ ρ
    have hVU : V ⊆ U := fun _ hy i => le_of_lt (hy i)
    have hy₀_V : y₀ ∈ V := by intro i; simp [hρ_pos]
    have hInj_φ : Set.InjOn φ (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = φ_inv (φ x₁) := (hPL_φ.2.2.2.2.1 x₁ hx₁).symm
        _ = φ_inv (φ x₂) := by rw [hEq]
        _ = x₂ := hPL_φ.2.2.2.2.1 x₂ hx₂

    
    have hUpper_MO : ∀ x ∈ closedCube3 1, 0 ≤ x 2 → φ x ∈ M ∩ O_sup := by
      intro x hx_cl hx2
      have hInUM : φ x ∈ U ∩ M := by
        rw [hInter]
        exact Set.mem_image_of_mem _ ⟨hx_cl, hx2⟩
      exact ⟨hInUM.2, hU_sub hInUM.1⟩

    have hInt_pos : ∀ x ∈ openCube3 1, 0 < x 2 → φ x ∈ interior M := by
      let V_pos : Set R3 := V ∩ (fun y : R3 => φ_inv y 2) ⁻¹' Set.Ioi (0 : ℝ)
      have hCont_inv2 : ContinuousOn (fun y : R3 => φ_inv y 2) V :=
        (hCont_coord 2).comp_continuousOn (hPL_φ.2.1.1.mono hVU)
      have hOpen_Vpos : IsOpen V_pos :=
        hCont_inv2.isOpen_inter_preimage hOpen_V isOpen_Ioi
      have hSub_Vpos : V_pos ⊆ M := by
        rintro y ⟨hyV, hy_pos⟩
        have hyU : y ∈ U := hVU hyV
        have hx' : φ_inv y ∈ closedCube3 1 := hPL_φ.2.2.2.1 hyU
        have hφx' : φ (φ_inv y) = y := hPL_φ.2.2.2.2.2 y hyU
        rw [← hφx']
        exact (hUpper_MO (φ_inv y) hx' (le_of_lt hy_pos)).1
      have hVpos_int : V_pos ⊆ interior M := interior_maximal hSub_Vpos hOpen_Vpos
      intro x hx_open hx2_pos
      apply hVpos_int
      refine ⟨?_, ?_⟩
      · rw [← hφ_open']; exact Set.mem_image_of_mem _ hx_open
      · change 0 < (φ_inv (φ x)) 2
        rw [hPL_φ.2.2.2.2.1 x (hOpenSubClosed1 hx_open)]
        exact hx2_pos

    have hMV_pre : ∀ y ∈ M ∩ V, ∃ x ∈ openCube3 1, 0 ≤ x 2 ∧ φ x = y := by
      rintro y ⟨hyM, hyV⟩
      have hy_img : y ∈ φ '' openCube3 1 := by rwa [hφ_open]
      rcases hy_img with ⟨x, hx_open, rfl⟩
      have hInUM : φ x ∈ U ∩ M := ⟨hVU hyV, hyM⟩
      rw [hInter] at hInUM
      rcases hInUM with ⟨w, ⟨hw_cl, hw2⟩, hw_eq⟩
      have hwx : w = x := hInj_φ hw_cl (hOpenSubClosed1 hx_open) hw_eq
      rw [hwx] at hw2
      exact ⟨x, hx_open, hw2, rfl⟩

    have hTV_pre : ∀ b ∈ T ∩ V, ∃ x ∈ openCube3 1, x 2 = 0 ∧ φ x = b := by
      rintro b ⟨hbT, hbV⟩
      obtain ⟨x, hx_open, hx2_nonneg, hφx⟩ := hMV_pre b ⟨(hT_sub_MO hbT).1, hbV⟩
      refine ⟨x, hx_open, ?_, hφx⟩
      by_contra hx2_ne
      have hx2_pos : 0 < x 2 := lt_of_le_of_ne hx2_nonneg (Ne.symm hx2_ne)
      have hb_int : b ∈ interior M := by
        rw [← hφx]
        exact hInt_pos x hx_open hx2_pos
      exact (hT_sub_bdryM hbT).2 hb_int

    have hOpenEq_T : ∀ x ∈ openCube3 1, x 2 = 0 → φ x ∈ T := by
      intro x hx_open hx2
      have hx_cl : x ∈ closedCube3 1 := hOpenSubClosed1 hx_open
      have hMO : φ x ∈ M ∩ O_sup := hUpper_MO x hx_cl (le_of_eq hx2.symm)
      dsimp only [T, B_half]
      rw [← hBdry_ext]
      refine ⟨hMO.2, hMO.1, ?_⟩
      intro hInInt
      obtain ⟨ε, hε_pos, hBall_M⟩ := Metric.isOpen_iff.mp isOpen_interior (φ x) hInInt
      obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousOn_iff.mp hPL_φ.1.1 x hx_cl ε hε_pos
      let t₀ : ℝ := -min (δ / 2) (1 / 2)
      have ht₀_neg : t₀ < 0 := by
        dsimp only [t₀]
        linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 2)]
      have ht₀_lo1 : -1 / 2 ≤ t₀ := by
        dsimp only [t₀]; linarith [min_le_right (δ / 2) (1 / 2)]
      have ht₀_loδ : -δ / 2 ≤ t₀ := by
        dsimp only [t₀]; linarith [min_le_left (δ / 2) (1 / 2)]
      let x' : R3 := BraidClosure.mkR3 (x 0) (x 1) t₀
      have hx'_cl : x' ∈ closedCube3 1 := by
        intro i
        fin_cases i
        · change |x' 0| ≤ 1; rw [hMk0]; exact hx_cl 0
        · change |x' 1| ≤ 1; rw [hMk1]; exact hx_cl 1
        · change |x' 2| ≤ 1; rw [hMk2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdist : dist x' x < δ := by
        rw [dist_eq_norm]
        have hnorm_sq : ‖x' - x‖ ^ 2 = ∑ i : Fin 3, ‖(x' - x).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x' - x)
        rw [Fin.sum_univ_three] at hnorm_sq
        have hd0 : ‖(x' - x).ofLp 0‖ ^ 2 = 0 := by simp [x', BraidClosure.mkR3]
        have hd1 : ‖(x' - x).ofLp 1‖ ^ 2 = 0 := by simp [x', BraidClosure.mkR3]
        have hd2 : ‖(x' - x).ofLp 2‖ ^ 2 = t₀ ^ 2 := by
          simp [x', BraidClosure.mkR3, hx2, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (x' - x)]
      have hφx'_M : φ x' ∈ M := interior_subset (hBall_M (hδ_cont x' hx'_cl hdist))
      have hφx'_UM : φ x' ∈ U ∩ M := ⟨hPL_φ.2.2.1 hx'_cl, hφx'_M⟩
      rw [hInter] at hφx'_UM
      rcases hφx'_UM with ⟨w, ⟨hw_cl, hw2⟩, hw_eq⟩
      have hwx' : w = x' := hInj_φ hw_cl hx'_cl hw_eq
      rw [hwx', hMk2] at hw2
      linarith

    have hClosedEq_T : ∀ x ∈ closedCube3 1, x 2 = 0 → φ x ∈ T := by
      intro x hx_cl hx2
      by_contra hNotT
      obtain ⟨ε, hε_pos, hBall_Tc⟩ :=
        Metric.isOpen_iff.mp hClosed_T.isOpen_compl (φ x) hNotT
      obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousOn_iff.mp hPL_φ.1.1 x hx_cl ε hε_pos
      let s : ℝ := min (δ / 4) (1 / 2)
      have hs_pos : 0 < s := lt_min (by linarith) (by norm_num)
      have hs_δ : s ≤ δ / 4 := min_le_left _ _
      have hs_half : s ≤ 1 / 2 := min_le_right _ _
      let lam : ℝ := 1 - s
      have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
      have hlam_lt1 : lam < 1 := by dsimp only [lam]; linarith
      let x' : R3 := lam • x
      have hx'_open : x' ∈ openCube3 1 := by
        intro i
        change |(lam • x) i| < 1
        have hval : (lam • x) i = lam * x i := rfl
        rw [hval, abs_mul, abs_of_pos hlam_pos]
        have hxi : |x i| ≤ 1 := hx_cl i
        nlinarith
      have hx'2 : x' 2 = 0 := by
        change lam * x 2 = 0
        rw [hx2, mul_zero]
      have hnorm_x : ‖x‖ ≤ 2 := by
        have h0 : |x 0| ^ 2 ≤ 1 := by nlinarith [hx_cl 0, abs_nonneg (x 0)]
        have h1 : |x 1| ^ 2 ≤ 1 := by nlinarith [hx_cl 1, abs_nonneg (x 1)]
        have h2 : |x 2| ^ 2 ≤ 1 := by nlinarith [hx_cl 2, abs_nonneg (x 2)]
        have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
        rw [Fin.sum_univ_three] at hnorm_sq
        have hd0 : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
        have hd1 : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
        have hd2 : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg x]
      have hdist : dist x' x < δ := by
        rw [dist_eq_norm]
        have hsub : x' - x = (-s) • x := by
          dsimp only [x', lam]
          module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
        nlinarith [norm_nonneg x]
      have hφx'_Tc : φ x' ∈ Tᶜ :=
        hBall_Tc (hδ_cont x' (hOpenSubClosed1 hx'_open) hdist)
      exact hφx'_Tc (hOpenEq_T x' hx'_open hx'2)

    
    obtain ⟨φ_inv_ext, hEq_φinv, hPull_φinv⟩ :=
      hGPA.1 U φ_inv hComp_U ⟨y₀, hVU hy₀_V⟩ hPL_φ.2.1
    have hGPA_φinv : IsGlobalPAVec φ_inv_ext := hPull_φinv (fun x => x) hGPA_id
    let h_hat : R3 → ℝ := fun x =>
      max 0 (min (1 / 2) (2 * (3 / 4 - max (|x 0|) (max (|x 1|) (|x 2|)))))
    let f_raw : R3 → ℝ := fun y => h_hat (φ_inv_ext y)
    have hGPA_fraw : IsGlobalPA f_raw := by
      have ha0 : IsGlobalPA (fun y => |φ_inv_ext y 0|) := hGPA_abs (hGPA_φinv 0)
      have ha1 : IsGlobalPA (fun y => |φ_inv_ext y 1|) := hGPA_abs (hGPA_φinv 1)
      have ha2 : IsGlobalPA (fun y => |φ_inv_ext y 2|) := hGPA_abs (hGPA_φinv 2)
      have hm12 : IsGlobalPA (fun y => max (|φ_inv_ext y 1|) (|φ_inv_ext y 2|)) :=
        (hGPA_bin _ _ ha1 ha2).2.2.1
      have hm012 : IsGlobalPA (fun y => max (|φ_inv_ext y 0|)
          (max (|φ_inv_ext y 1|) (|φ_inv_ext y 2|))) :=
        (hGPA_bin _ _ ha0 hm12).2.2.1
      have hsub : IsGlobalPA (fun y => 3 / 4 - max (|φ_inv_ext y 0|)
          (max (|φ_inv_ext y 1|) (|φ_inv_ext y 2|))) :=
        (hGPA_bin _ _ (hGPA_const (3 / 4)) hm012).2.1
      have hlin : IsGlobalPA (fun y => 2 * (3 / 4 - max (|φ_inv_ext y 0|)
          (max (|φ_inv_ext y 1|) (|φ_inv_ext y 2|)))) :=
        hGPA_scale 2 _ hsub
      have hmin : IsGlobalPA (fun y => min (1 / 2) (2 * (3 / 4 - max (|φ_inv_ext y 0|)
          (max (|φ_inv_ext y 1|) (|φ_inv_ext y 2|))))) :=
        (hGPA_bin _ _ (hGPA_const (1 / 2)) hlin).2.2.2
      exact (hGPA_bin _ _ (hGPA_const 0) hmin).2.2.1
    have hBd_fraw : ∀ y : R3, 0 ≤ f_raw y ∧ f_raw y ≤ 1 / 2 := fun _ =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

    let K₁ : Set R3 := φ '' closedCube3 (3 / 4)
    have hSub34_open : closedCube3 (3 / 4) ⊆ openCube3 1 :=
      fun _ hx i => lt_of_le_of_lt (hx i) (by norm_num)
    have hSub34_cl : closedCube3 (3 / 4) ⊆ closedCube3 1 :=
      fun _ hx => hOpenSubClosed1 (hSub34_open hx)
    have hComp_K₁ : IsCompact K₁ :=
      (hCompCube (3 / 4)).image_of_continuousOn (hPL_φ.1.1.mono hSub34_cl)
    have hDisj_K₁_Vc : Disjoint K₁ (Vᶜ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx34, rfl⟩ hyVc
      apply hyVc
      rw [← hφ_open']
      exact Set.mem_image_of_mem _ (hSub34_open hx34)
    obtain ⟨hat, hGPA_hat, hHat_K₁, hHat_zero, hHat_Vc, hHat_bd_gen⟩ :=
      hGPA.2.2.2 K₁ (Vᶜ) f_raw hComp_K₁ hOpen_V.isClosed_compl hDisj_K₁_Vc hGPA_fraw
    have hBd_hat : ∀ y : R3, 0 ≤ hat y ∧ hat y ≤ 1 / 2 :=
      hHat_bd_gen 0 (1 / 2) le_rfl (by norm_num) hBd_fraw

    have hSupp_hat : ∀ b ∈ T, 0 < hat b →
        ∃ x₀ x₁ : ℝ, |x₀| < 3 / 4 ∧ |x₁| < 3 / 4 ∧ φ (BraidClosure.mkR3 x₀ x₁ 0) = b := by
      intro b hbT hpos
      have hbV : b ∈ V := by
        by_contra hbNotV
        have h0 : hat b = 0 := hHat_Vc b hbNotV
        linarith
      obtain ⟨x, hx_open, hx2, hφx⟩ := hTV_pre b ⟨hbT, hbV⟩
      have hinv_b : φ_inv_ext b = x := by
        rw [hEq_φinv (hVU hbV), ← hφx, hPL_φ.2.2.2.2.1 x (hOpenSubClosed1 hx_open)]
      have hfraw_ne : f_raw b ≠ 0 := fun hf0 => by
        have h0 := hHat_zero b hf0
        linarith
      have hMaxLt : max (|x 0|) (max (|x 1|) (|x 2|)) < 3 / 4 := by
        by_contra hge
        have hle : 3 / 4 ≤ max (|x 0|) (max (|x 1|) (|x 2|)) := not_lt.mp hge
        have hf0 : f_raw b = 0 := by
          dsimp only [f_raw, h_hat]
          rw [hinv_b]
          have hmin_le : min (1 / 2) (2 * (3 / 4 - max (|x 0|) (max (|x 1|) (|x 2|)))) ≤ 0 :=
            le_trans (min_le_right _ _) (by linarith)
          exact max_eq_left hmin_le
        exact hfraw_ne hf0
      have hx0_lt : |x 0| < 3 / 4 := lt_of_le_of_lt (le_max_left _ _) hMaxLt
      have hx1_lt : |x 1| < 3 / 4 :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMaxLt
      refine ⟨x 0, x 1, hx0_lt, hx1_lt, ?_⟩
      rw [hMk_eq0 x hx2]
      exact hφx

    let W₀ : Set R3 := V ∩ φ_inv ⁻¹' openCube3 (1 / 2)
    have hOpen_W₀ : IsOpen W₀ :=
      (hPL_φ.2.1.1.mono hVU).isOpen_inter_preimage hOpen_V (hOpenCube (1 / 2))
    have hy₀_W₀ : y₀ ∈ W₀ := by
      refine ⟨hy₀_V, ?_⟩
      change φ_inv y₀ ∈ openCube3 (1 / 2)
      have h0_cl : (0 : R3) ∈ closedCube3 1 := by intro i; simp
      rw [← hφ0, hPL_φ.2.2.2.2.1 0 h0_cl]
      intro i
      change |(0 : R3) i| < 1 / 2
      simp
    have hHat_W₀ : ∀ y ∈ W₀, hat y = 1 / 2 := by
      rintro y ⟨hyV, hy_half⟩
      have hyU : y ∈ U := hVU hyV
      let x : R3 := φ_inv y
      have hx_half : x ∈ openCube3 (1 / 2) := hy_half
      have hx34 : x ∈ closedCube3 (3 / 4) :=
        fun i => le_trans (le_of_lt (hx_half i)) (by norm_num)
      have hyK₁ : y ∈ K₁ := ⟨x, hx34, hPL_φ.2.2.2.2.2 y hyU⟩
      rw [hHat_K₁ y hyK₁]
      dsimp only [f_raw, h_hat]
      rw [hEq_φinv hyU]
      change max 0 (min (1 / 2) (2 * (3 / 4 - max (|x 0|) (max (|x 1|) (|x 2|))))) = 1 / 2
      have hmax_lt : max (|x 0|) (max (|x 1|) (|x 2|)) < 1 / 2 :=
        max_lt (hx_half 0) (max_lt (hx_half 1) (hx_half 2))
      have hmin_eq :
          min (1 / 2) (2 * (3 / 4 - max (|x 0|) (max (|x 1|) (|x 2|)))) = 1 / 2 :=
        min_eq_left (by linarith)
      rw [hmin_eq]
      exact max_eq_right (by norm_num)

    
    let P_minus : R3 → R3 := φ ∘ F_minus
    have hPA_Pminus : IsPiecewiseAffineMapOn Z_minus P_minus :=
      hPAComp Z_minus (closedCube3 1) F_minus φ hPA_Fminus hInj_Fminus hMaps_Fminus hPL_φ.1

    have h0_cl : (0 : R3) ∈ closedCube3 1 := by intro i; simp [closedCube3]
    obtain ⟨φ_ext, hEq_φext, hPull_φext⟩ :=
      hGPA.1 (closedCube3 1) φ (hCompCube 1) ⟨0, h0_cl⟩ hPL_φ.1
    have hGPA_φext : IsGlobalPAVec φ_ext := hPull_φext (fun x => x) hGPA_id
    let α : R3 → R3 := fun x => b_inv_ext (φ_ext x)
    have hGPA_α : IsGlobalPAVec α := hPull_binv φ_ext hGPA_φext
    have hα_eq : ∀ x ∈ closedCube3 1, x 2 = 0 →
        α x = b_ext_inv (φ x) ∧ α x ∈ B_half := by
      intro x hx_cl hx2
      have hφT : φ x ∈ T := hClosedEq_T x hx_cl hx2
      rcases hφT with ⟨u, huB, hbu⟩
      have hφC : φ x ∈ C_ext := ⟨u, hSub_bdry_ext huB, hbu⟩
      have hα_val : α x = b_ext_inv (φ x) := by
        dsimp only [α]
        rw [hEq_φext hx_cl, hEq_binv hφC]
      refine ⟨hα_val, ?_⟩
      rw [hα_val, ← hbu, hLeft_ext u (hSub_bdry_ext huB)]
      exact huB
    have hMaps_α : Set.MapsTo α {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} B_half :=
      fun x ⟨hx_cl, hx2⟩ => (hα_eq x hx_cl hx2).2

    let Q_plus : R3 → R3 := fun z => P_ext (α (BraidClosure.mkR3 (z 0) (z 1) 0), z 2)
    have hPA_Qplus : IsPiecewiseAffineMapOn Z_plus Q_plus := hPext_pull α hGPA_α hMaps_α
    have hXz_cl : ∀ z : R3, |z 0| ≤ 1 → |z 1| ≤ 1 →
        BraidClosure.mkR3 (z 0) (z 1) 0 ∈ closedCube3 1 := by
      intro z hz0 hz1 i
      fin_cases i
      · change |(BraidClosure.mkR3 (z 0) (z 1) 0) 0| ≤ 1; rw [hMk0]; exact hz0
      · change |(BraidClosure.mkR3 (z 0) (z 1) 0) 1| ≤ 1; rw [hMk1]; exact hz1
      · change |(BraidClosure.mkR3 (z 0) (z 1) 0) 2| ≤ 1; rw [hMk2]; norm_num
    have hQplus_props : ∀ z ∈ Z_plus,
        Q_plus z ∈ S_ext ∧
        π_base (Q_plus z) = b_ext_inv (φ (BraidClosure.mkR3 (z 0) (z 1) 0)) ∧
        η_ht (Q_plus z) = z 2 := by
      rintro z ⟨hz0, hz1, hz2a, hz2b⟩
      let xz : R3 := BraidClosure.mkR3 (z 0) (z 1) 0
      have hα_xz := hα_eq xz (hXz_cl z hz0 hz1) (hMk2 _ _ _)
      have hPr := hPext_props (α xz) hα_xz.2 (z 2) ⟨hz2a, hz2b⟩
      exact ⟨hPr.1, hPr.2.1.trans hα_xz.1, hPr.2.2⟩
    have hMaps_Qplus : Set.MapsTo Q_plus Z_plus S_ext :=
      fun z hz => (hQplus_props z hz).1
    have hInj_Qplus : Set.InjOn Q_plus Z_plus := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hp₁ := hQplus_props z₁ hz₁
      have hp₂ := hQplus_props z₂ hz₂
      have hz2_eq : z₁ 2 = z₂ 2 := by rw [← hp₁.2.2, hEq, hp₂.2.2]
      let x₁ : R3 := BraidClosure.mkR3 (z₁ 0) (z₁ 1) 0
      let x₂ : R3 := BraidClosure.mkR3 (z₂ 0) (z₂ 1) 0
      have hx₁_cl : x₁ ∈ closedCube3 1 := hXz_cl z₁ hz₁.1 hz₁.2.1
      have hx₂_cl : x₂ ∈ closedCube3 1 := hXz_cl z₂ hz₂.1 hz₂.2.1
      have hφ₁C : φ x₁ ∈ C_ext :=
        Set.image_mono hSub_bdry_ext (hClosedEq_T x₁ hx₁_cl (hMk2 _ _ _))
      have hφ₂C : φ x₂ ∈ C_ext :=
        Set.image_mono hSub_bdry_ext (hClosedEq_T x₂ hx₂_cl (hMk2 _ _ _))
      have hbinv_eq : b_ext_inv (φ x₁) = b_ext_inv (φ x₂) := by
        rw [← hp₁.2.1, hEq, hp₂.2.1]
      have hφ_eq : φ x₁ = φ x₂ := by
        calc φ x₁ = b_ext (b_ext_inv (φ x₁)) := (hRight_ext _ hφ₁C).symm
          _ = b_ext (b_ext_inv (φ x₂)) := by rw [hbinv_eq]
          _ = φ x₂ := hRight_ext _ hφ₂C
      have hx_eq : x₁ = x₂ := hInj_φ hx₁_cl hx₂_cl hφ_eq
      have hz0_eq : z₁ 0 = z₂ 0 := by
        calc z₁ 0 = x₁ 0 := (hMk0 _ _ _).symm
          _ = x₂ 0 := by rw [hx_eq]
          _ = z₂ 0 := hMk0 _ _ _
      have hz1_eq : z₁ 1 = z₂ 1 := by
        calc z₁ 1 = x₁ 1 := (hMk1 _ _ _).symm
          _ = x₂ 1 := by rw [hx_eq]
          _ = z₂ 1 := hMk1 _ _ _
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact hz0_eq
      · exact hz1_eq
      · exact hz2_eq
    have hPA_Pplus : IsPiecewiseAffineMapOn Z_plus (b_ext ∘ Q_plus) :=
      hPAComp Z_plus S_ext Q_plus b_ext hPA_Qplus hInj_Qplus hMaps_Qplus hPA_ext

    let P : R3 → R3 := fun z =>
      if z 2 ≤ 0 then φ (BraidClosure.mkR3 (z 0) (z 1) (-z 2))
      else b_ext (P_ext (b_ext_inv (φ (BraidClosure.mkR3 (z 0) (z 1) 0)), z 2))

    have hEq_Pminus : Set.EqOn P P_minus Z_minus := by
      intro z hz
      dsimp only [P, P_minus, Function.comp_apply, F_minus]
      exact if_pos hz.2.2.2

    have hP_upper_Zplus : ∀ z ∈ Z_plus,
        P z = b_ext (P_ext (b_ext_inv (φ (BraidClosure.mkR3 (z 0) (z 1) 0)), z 2)) := by
      rintro z ⟨hz0, hz1, hz2a, _⟩
      let xz : R3 := BraidClosure.mkR3 (z 0) (z 1) 0
      have hxz_cl : xz ∈ closedCube3 1 := hXz_cl z hz0 hz1
      by_cases hz2_le : z 2 ≤ 0
      · have hz2_zero : z 2 = 0 := le_antisymm hz2_le hz2a
        dsimp only [P]
        rw [if_pos hz2_le, hz2_zero, neg_zero]
        have hα_xz := hα_eq xz hxz_cl (hMk2 _ _ _)
        have huB : b_ext_inv (φ xz) ∈ B_half := by
          rw [← hα_xz.1]; exact hα_xz.2
        have hφC : φ xz ∈ C_ext :=
          Set.image_mono hSub_bdry_ext (hClosedEq_T xz hxz_cl (hMk2 _ _ _))
        rw [hPext_zero _ huB, hRight_ext _ hφC]
      · dsimp only [P]
        exact if_neg hz2_le

    have hEq_Pplus : Set.EqOn P (b_ext ∘ Q_plus) Z_plus := by
      intro z hz
      rw [hP_upper_Zplus z hz]
      dsimp only [Function.comp_apply, Q_plus]
      have hα_xz := hα_eq (BraidClosure.mkR3 (z 0) (z 1) 0) (hXz_cl z hz.1 hz.2.1) (hMk2 _ _ _)
      rw [hα_xz.1]

    have hPA_P : IsPiecewiseAffineMapOn collarColBox P := by
      rw [hBox_union]
      exact hPastePA Z_minus Z_plus P P_minus (b_ext ∘ Q_plus)
        hCl_Zminus hCl_Zplus hDisj_intZ hPA_Pminus hPA_Pplus hEq_Pminus hEq_Pplus

    have hP_lower_MO : ∀ z ∈ collarColBox, z 2 ≤ 0 → P z ∈ M ∩ O_sup := by
      rintro z ⟨hz0, hz1, hz2a, _⟩ hz2_le
      have hz_m : z ∈ Z_minus := ⟨hz0, hz1, hz2a, hz2_le⟩
      rw [hEq_Pminus hz_m]
      refine hUpper_MO (F_minus z) (hMaps_Fminus hz_m) ?_
      dsimp only [F_minus]
      rw [hMk2]
      linarith

    have hP_pos_notM : ∀ z ∈ collarColBox, 0 < z 2 → P z ∉ M := by
      rintro z ⟨hz0, hz1, _, hz2b⟩ hz2_pos
      have hz_p : z ∈ Z_plus := ⟨hz0, hz1, le_of_lt hz2_pos, hz2b⟩
      rw [hEq_Pplus hz_p]
      dsimp only [Function.comp_apply]
      have hp := hQplus_props z hz_p
      have hNotB : Q_plus z ∉ B_half := by
        intro hB
        have h0 : η_ht (Q_plus z) = 0 := (hZero_η (Q_plus z) hp.1).mpr hB
        rw [hp.2.2] at h0
        linarith
      intro hyM
      exact Set.disjoint_left.mp hDisj_ext hyM (Set.mem_image_of_mem _ ⟨hp.1, hNotB⟩)

    have hDisj_P_MO : Disjoint (P '' collarColBox) (M \ O_sup) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨hyM, hyNotO⟩
      rcases le_or_gt (z 2) 0 with hz2_le | hz2_pos
      · exact hyNotO (hP_lower_MO z hz hz2_le).2
      · exact hP_pos_notM z hz hz2_pos hyM

    have hInj_P : Set.InjOn P collarColBox := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rcases le_or_gt (z₁ 2) 0 with h1_le | h1_pos
      · rcases le_or_gt (z₂ 2) 0 with h2_le | h2_pos
        · have hz₁_m : z₁ ∈ Z_minus := ⟨hz₁.1, hz₁.2.1, hz₁.2.2.1, h1_le⟩
          have hz₂_m : z₂ ∈ Z_minus := ⟨hz₂.1, hz₂.2.1, hz₂.2.2.1, h2_le⟩
          rw [hEq_Pminus hz₁_m, hEq_Pminus hz₂_m] at hEq
          exact hInj_Fminus hz₁_m hz₂_m
            (hInj_φ (hMaps_Fminus hz₁_m) (hMaps_Fminus hz₂_m) hEq)
        · exfalso
          have hM1 : P z₁ ∈ M := (hP_lower_MO z₁ hz₁ h1_le).1
          rw [hEq] at hM1
          exact hP_pos_notM z₂ hz₂ h2_pos hM1
      · rcases le_or_gt (z₂ 2) 0 with h2_le | h2_pos
        · exfalso
          have hM2 : P z₂ ∈ M := (hP_lower_MO z₂ hz₂ h2_le).1
          rw [← hEq] at hM2
          exact hP_pos_notM z₁ hz₁ h1_pos hM2
        · have hz₁_p : z₁ ∈ Z_plus := ⟨hz₁.1, hz₁.2.1, le_of_lt h1_pos, hz₁.2.2.2⟩
          have hz₂_p : z₂ ∈ Z_plus := ⟨hz₂.1, hz₂.2.1, le_of_lt h2_pos, hz₂.2.2.2⟩
          rw [hEq_Pplus hz₁_p, hEq_Pplus hz₂_p] at hEq
          exact hInj_Qplus hz₁_p hz₂_p
            (hInj_ext (hMaps_Qplus hz₁_p) (hMaps_Qplus hz₂_p) hEq)

    obtain ⟨P_inv, hPA_Pinv, hLeft_P, hRight_P⟩ :=
      farkas_pa_extension_and_collar_inverse.1 collarColBox P hComp_ColBox hPA_P hInj_P
    have hPL_P : IsPLHomeoOn collarColBox (P '' collarColBox) P P_inv :=
      ⟨hPA_P, hPA_Pinv, Set.mapsTo_image P collarColBox,
        (by rintro _ ⟨z, hz, rfl⟩; rw [hLeft_P z hz]; exact hz),
        hLeft_P, hRight_P⟩

    
    have hInter_ColOpen :
        (M ∪ C_ext) ∩ (P '' collarColOpen) =
          (M ∩ V) ∪ {y : R3 | y ∈ C_ext ∧ π_Cext y ∈ V} := by
      ext y
      constructor
      · rintro ⟨_, z, ⟨hz0, hz1, hz2a, hz2b⟩, rfl⟩
        by_cases hz2_le : z 2 ≤ 0
        · left
          let x : R3 := BraidClosure.mkR3 (z 0) (z 1) (-z 2)
          have hx_open : x ∈ openCube3 1 := by
            intro i
            fin_cases i
            · change |x 0| < 1; rw [hMk0]; exact hz0
            · change |x 1| < 1; rw [hMk1]; exact hz1
            · change |x 2| < 1; rw [hMk2]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
          have hx2_nonneg : 0 ≤ x 2 := by rw [hMk2]; linarith
          have hPz : P z = φ x := by dsimp only [P]; exact if_pos hz2_le
          rw [hPz]
          refine ⟨(hUpper_MO x (hOpenSubClosed1 hx_open) hx2_nonneg).1, ?_⟩
          rw [← hφ_open']
          exact Set.mem_image_of_mem _ hx_open
        · right
          have hz2_pos : 0 < z 2 := not_le.mp hz2_le
          let x₀ : R3 := BraidClosure.mkR3 (z 0) (z 1) 0
          have hx₀_open : x₀ ∈ openCube3 1 := by
            intro i
            fin_cases i
            · change |x₀ 0| < 1; rw [hMk0]; exact hz0
            · change |x₀ 1| < 1; rw [hMk1]; exact hz1
            · change |x₀ 2| < 1; rw [hMk2]; norm_num
          have hbV : φ x₀ ∈ V := by rw [← hφ_open']; exact Set.mem_image_of_mem _ hx₀_open
          have hbT : φ x₀ ∈ T := hOpenEq_T x₀ hx₀_open (hMk2 _ _ _)
          rcases hbT with ⟨u, huB, hbu⟩
          have huS : u ∈ S_ext := hSub_bdry_ext huB
          have hbinv_b : b_ext_inv (φ x₀) = u := by rw [← hbu, hLeft_ext u huS]
          have hPr := hPext_props u huB (z 2) ⟨le_of_lt hz2_pos, hz2b⟩
          have hPz : P z = b_ext (P_ext (u, z 2)) := by
            dsimp only [P]
            rw [if_neg hz2_le, hbinv_b]
          rw [hPz]
          refine ⟨Set.mem_image_of_mem _ hPr.1, ?_⟩
          dsimp only [π_Cext]
          rw [hLeft_ext _ hPr.1, hPr.2.1, hbu]
          exact hbV
      · rintro (⟨hyM, hyV⟩ | ⟨hyC, hyπV⟩)
        · obtain ⟨x, hx_open, hx2_nonneg, rfl⟩ := hMV_pre y ⟨hyM, hyV⟩
          let z : R3 := BraidClosure.mkR3 (x 0) (x 1) (-x 2)
          have hx2_abs : |x 2| < 1 := hx_open 2
          have hz_open : z ∈ collarColOpen :=
            ⟨by rw [hMk0]; exact hx_open 0,
             by rw [hMk1]; exact hx_open 1,
             by rw [hMk2]; linarith [(abs_lt.mp hx2_abs).2],
             by rw [hMk2]; linarith⟩
          have hPz : P z = φ x := by
            dsimp only [P]
            have hz2_le : z 2 ≤ 0 := by rw [hMk2]; linarith
            rw [if_pos hz2_le, hMk0, hMk1, hMk2, neg_neg, hMk_eq x]
          exact ⟨Or.inl hyM, z, hz_open, hPz⟩
        · let w : R3 := b_ext_inv y
          have hwS : w ∈ S_ext := hMaps_inv hyC
          have hbw : b_ext w = y := hRight_ext y hyC
          let u : R3 := π_base w
          let s : ℝ := η_ht w
          have huB : u ∈ B_half := hMaps_π hwS
          have hs_bd : s ∈ Set.Icc (0 : ℝ) (1 / 2) := hMaps_η hwS
          have hbu_T : b_ext u ∈ T := Set.mem_image_of_mem _ huB
          have hbu_V : b_ext u ∈ V := hyπV
          obtain ⟨x₀, hx₀_open, hx₀2, hφx₀⟩ := hTV_pre (b_ext u) ⟨hbu_T, hbu_V⟩
          let z : R3 := BraidClosure.mkR3 (x₀ 0) (x₀ 1) s
          have hz_open : z ∈ collarColOpen :=
            ⟨by rw [hMk0]; exact hx₀_open 0,
             by rw [hMk1]; exact hx₀_open 1,
             by rw [hMk2]; linarith [hs_bd.1],
             by rw [hMk2]; exact hs_bd.2⟩
          have hPw : P_ext (u, s) = w := hPext_id w hwS
          have hPz : P z = y := by
            dsimp only [P]
            rw [hMk0, hMk1, hMk2, hMk_eq0 x₀ hx₀2]
            by_cases hs_le : s ≤ 0
            · have hs_zero : s = 0 := le_antisymm hs_le hs_bd.1
              rw [if_pos hs_le, hs_zero, neg_zero, hMk_eq0 x₀ hx₀2, hφx₀]
              have hw_eq_u : u = w := by
                rw [← hPw, hs_zero, hPext_zero u huB]
              rw [hw_eq_u, hbw]
            · rw [if_neg hs_le, hφx₀, hLeft_ext u (hSub_bdry_ext huB), hPw, hbw]
          exact ⟨Or.inr hyC, z, hz_open, hPz⟩

    have hCompl_eq :
        (M ∪ C_ext) \ (P '' collarColOpen) =
          (M \ V) ∪ (C_ext ∩ π_Cext ⁻¹' (Vᶜ)) := by
      ext y
      constructor
      · rintro ⟨hyMC, hyNotImg⟩
        have hyNotInter : y ∉ (M ∪ C_ext) ∩ (P '' collarColOpen) :=
          fun h => hyNotImg h.2
        rw [hInter_ColOpen] at hyNotInter
        rcases hyMC with hyM | hyC
        · exact Or.inl ⟨hyM, fun hyV => hyNotInter (Or.inl ⟨hyM, hyV⟩)⟩
        · exact Or.inr ⟨hyC, fun hyπV => hyNotInter (Or.inr ⟨hyC, hyπV⟩)⟩
      · rintro (⟨hyM, hyNotV⟩ | ⟨hyC, hyNotπV⟩)
        · refine ⟨Or.inl hyM, fun hyImg => ?_⟩
          have hyInter : y ∈ (M ∪ C_ext) ∩ (P '' collarColOpen) := ⟨Or.inl hyM, hyImg⟩
          rw [hInter_ColOpen] at hyInter
          rcases hyInter with ⟨_, hyV⟩ | ⟨hyC, hyπV⟩
          · exact hyNotV hyV
          · have hyT : y ∈ T := by rw [← hMC_eq_T]; exact ⟨hyM, hyC⟩
            rw [hπ_id_T y hyT] at hyπV
            exact hyNotV hyπV
        · refine ⟨Or.inr hyC, fun hyImg => ?_⟩
          have hyInter : y ∈ (M ∪ C_ext) ∩ (P '' collarColOpen) := ⟨Or.inr hyC, hyImg⟩
          rw [hInter_ColOpen] at hyInter
          rcases hyInter with ⟨hyM, hyV⟩ | ⟨_, hyπV⟩
          · have hyT : y ∈ T := by rw [← hMC_eq_T]; exact ⟨hyM, hyC⟩
            apply hyNotπV
            change π_Cext y ∈ V
            rw [hπ_id_T y hyT]
            exact hyV
          · exact hyNotπV hyπV

    have hClosed_Compl : IsClosed ((M ∪ C_ext) \ (P '' collarColOpen)) := by
      rw [hCompl_eq]
      exact (hComp_M.diff hOpen_V).isClosed.union
        (hCont_πC.preimage_isClosed_of_isClosed hClosed_Cext hOpen_V.isClosed_compl)

    
    let ch : CollarColumnChart := { φ := φ, P := P, P_inv := P_inv, hat := hat }
    refine ⟨ch, W₀, ?_, hOpen_W₀, hy₀_W₀, hHat_W₀⟩
    refine ⟨hPL_φ.1, hInj_φ, hPL_P, hGPA_hat, hBd_hat, hSupp_hat, hP_lower_MO, ?_, ?_,
      hDisj_P_MO, hClosed_Compl⟩
    · rintro z ⟨hz0, hz1, hz2a, _⟩ hz2_neg
      dsimp only [ch, P]
      rw [if_pos (le_of_lt hz2_neg)]
      let x : R3 := BraidClosure.mkR3 (z 0) (z 1) (-z 2)
      have hx_open : x ∈ openCube3 1 := by
        intro i
        fin_cases i
        · change |x 0| < 1; rw [hMk0]; exact hz0
        · change |x 1| < 1; rw [hMk1]; exact hz1
        · change |x 2| < 1; rw [hMk2]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      exact hInt_pos x hx_open (by rw [hMk2]; linarith)
    · rintro z ⟨hz0, hz1, _, hz2b⟩ hz2_nonneg
      have hz_p : z ∈ Z_plus := ⟨hz0, hz1, hz2_nonneg, hz2b⟩
      exact ⟨hP_upper_Zplus z hz_p, hClosedEq_T _ (hXz_cl z hz0 hz1) (hMk2 _ _ _)⟩

  
  let ch_fn : T → CollarColumnChart := fun p => Classical.choose (hPointChart p)
  let W_fn : T → Set R3 := fun p => Classical.choose (Classical.choose_spec (hPointChart p))
  have hSpec : ∀ p : T,
      ValidCollarColumnChart M O_sup C_ext T b_ext b_ext_inv P_ext (ch_fn p) ∧
      IsOpen (W_fn p) ∧ p.1 ∈ W_fn p ∧ (∀ y ∈ W_fn p, (ch_fn p).hat y = 1 / 2) :=
    fun p => Classical.choose_spec (Classical.choose_spec (hPointChart p))
  have hCover_T : T ⊆ ⋃ p : T, W_fn p := by
    intro b hb
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, (hSpec ⟨b, hb⟩).2.2.1⟩
  obtain ⟨s, hs_cover⟩ :=
    hComp_T.elim_finite_subcover W_fn (fun p => (hSpec p).2.1) hCover_T
  refine ⟨s.toList.map ch_fn, ?_, ?_⟩
  · intro ch hch
    rcases List.mem_map.mp hch with ⟨p, _, rfl⟩
    exact (hSpec p).1
  · intro b hb
    have hbU := hs_cover hb
    simp only [Set.mem_iUnion] at hbU
    rcases hbU with ⟨p, hp_mem, hbW⟩
    exact ⟨ch_fn p, List.mem_map_of_mem (Finset.mem_toList.mpr hp_mem),
      (hSpec p).2.2.2 b hbW⟩


theorem connelly_single_step_column_push (hGPA : GlobalPAExtAndClampProp)
    (M O_sup : Set R3)
    (b_ext b_ext_inv π_base : R3 → R3)
    (η_ht Φ_prev : R3 → ℝ)
    (P_ext : R3 × ℝ → R3)
    (ch : CollarColumnChart)
    (hComp_M : IsCompact M)
    (hCont_ext : ContinuousOn b_ext (plTorusShell (1 / 2) (5 / 8)))
    (hInj_ext : Set.InjOn b_ext (plTorusShell (1 / 2) (5 / 8)))
    (hMaps_inv : Set.MapsTo b_ext_inv (b_ext '' plTorusShell (1 / 2) (5 / 8))
      (plTorusShell (1 / 2) (5 / 8)))
    (hLeft_ext : ∀ u ∈ plTorusShell (1 / 2) (5 / 8), b_ext_inv (b_ext u) = u)
    (hRight_ext : ∀ y ∈ b_ext '' plTorusShell (1 / 2) (5 / 8), b_ext (b_ext_inv y) = y)
    (hBdry_ext : O_sup ∩ (M \ interior M) = b_ext '' plTorusBdry (1 / 2))
    (hDisj_ext : Disjoint M (b_ext '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2))))
    (hMaps_π : Set.MapsTo π_base (plTorusShell (1 / 2) (5 / 8)) (plTorusBdry (1 / 2)))
    (hMaps_η : Set.MapsTo η_ht (plTorusShell (1 / 2) (5 / 8)) (Set.Icc (0 : ℝ) (1 / 2)))
    (hZero_η : ∀ w ∈ plTorusShell (1 / 2) (5 / 8), η_ht w = 0 ↔ w ∈ plTorusBdry (1 / 2))
    (hPext_props : ∀ u ∈ plTorusBdry (1 / 2), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      P_ext (u, s) ∈ plTorusShell (1 / 2) (5 / 8) ∧
      π_base (P_ext (u, s)) = u ∧
      η_ht (P_ext (u, s)) = s)
    (hPext_id : ∀ w ∈ plTorusShell (1 / 2) (5 / 8), P_ext (π_base w, η_ht w) = w)
    (hValid : ValidCollarColumnChart M O_sup (b_ext '' plTorusShell (1 / 2) (5 / 8))
      (b_ext '' plTorusBdry (1 / 2)) b_ext b_ext_inv P_ext ch)
    (hPA_Φ : IsGlobalPA Φ_prev)
    (hBound_Φ : ∀ y : R3, 0 ≤ Φ_prev y ∧ Φ_prev y ≤ 1 / 2) :
    ∃ G_hat G_hat_inv : R3 → R3,
      IsGlobalPAVec G_hat ∧
      IsGlobalPAVec G_hat_inv ∧
      Set.BijOn G_hat
        (collarBlisterSet M b_ext π_base η_ht Φ_prev)
        (collarBlisterSet M b_ext π_base η_ht (fun y => max (Φ_prev y) (ch.hat y))) ∧
      (∀ y ∈ collarBlisterSet M b_ext π_base η_ht Φ_prev, G_hat_inv (G_hat y) = y) ∧
      (∀ y ∈ collarBlisterSet M b_ext π_base η_ht (fun y => max (Φ_prev y) (ch.hat y)),
        G_hat (G_hat_inv y) = y) ∧
      (∀ y ∈ M \ O_sup, G_hat y = y) ∧
      (∀ b ∈ b_ext '' plTorusBdry (1 / 2),
        G_hat (b_ext (P_ext (b_ext_inv b, Φ_prev b))) =
          b_ext (P_ext (b_ext_inv b, max (Φ_prev b) (ch.hat b)))) :=
by
  classical
  
  have ext_R3 : ∀ {x y : R3}, (∀ i : Fin 3, x i = y i) → x = y :=
    fun h => PiLp.ext h
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have mkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have mkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have mkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun p : R3 => BraidClosure.mkR3 (f₀ p) (f₁ p) (f₂ p)) := by
    intro f₀ f₁ f₂ hf₀ hf₁ hf₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hf₀
    · exact hf₁
    · exact hf₂
  have hInner_mkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInner_e : ∀ x : R3,
      inner ℝ e₀ x = x 0 ∧ inner ℝ e₁ x = x 1 ∧ inner ℝ e₂ x = x 2 := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [e₀]; rw [hInner_mkR3]; ring
    · dsimp only [e₁]; rw [hInner_mkR3]; ring
    · dsimp only [e₂]; rw [hInner_mkR3]; ring

  let S_ext : Set R3 := plTorusShell (1 / 2) (5 / 8)
  let B_half : Set R3 := plTorusBdry (1 / 2)
  let C_ext : Set R3 := b_ext '' S_ext
  let T : Set R3 := b_ext '' B_half
  let Φ_next : R3 → ℝ := fun y => max (Φ_prev y) (ch.hat y)
  let X_prev : Set R3 := collarBlisterSet M b_ext π_base η_ht Φ_prev
  let X_next : Set R3 := collarBlisterSet M b_ext π_base η_ht Φ_next
  let A : Set R3 := ch.P '' collarColBox
  let K_act_dom : Set R3 :=
    {z : R3 | |z 0| ≤ 3 / 4 ∧ |z 1| ≤ 3 / 4 ∧ -1 / 2 ≤ z 2 ∧ z 2 ≤ 1 / 2}
  let K_act : Set R3 := ch.P '' K_act_dom
  let B_comp : Set R3 := (M ∪ C_ext) \ (ch.P '' collarColOpen)
  let proj_xy : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) 0

  have hSub_bdry_ext : B_half ⊆ S_ext := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨le_of_eq hd.symm, by linarith⟩

  obtain ⟨hGPA_ext, hGPA_comp, hGPA_vclamp, _⟩ := id hGPA
  obtain ⟨hPA_φ, hInj_φ, hPL_P, hPA_hat, hBound_hat, hSupp_hat,
      hP_neg, hP_open_neg, hP_nonneg, hDisj_PMO, hClosed_Bcomp⟩ := id hValid
  obtain ⟨hPA_P, hPA_Pinv, hMaps_P, hMaps_Pinv, hLeft_P, hRight_P⟩ := id hPL_P

  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosed_Cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hComp_Cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_Cube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |x 0| ^ 2 ≤ 1 := by nlinarith [hx 0, abs_nonneg (x 0)]
    have h1 : |x 1| ^ 2 ≤ 1 := by nlinarith [hx 1, abs_nonneg (x 1)]
    have h2 : |x 2| ^ 2 ≤ 1 := by nlinarith [hx 2, abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]
  have h0_Cube1 : (0 : R3) ∈ closedCube3 1 := by
    intro i; simp
  have hSub_Box_Cube1 : collarColBox ⊆ closedCube3 1 := by
    intro z hz i
    rcases hz with ⟨hz0, hz1, hz2a, hz2b⟩
    fin_cases i
    · exact hz0
    · exact hz1
    · change |z 2| ≤ 1; exact abs_le.mpr ⟨hz2a, by linarith⟩
  have hClosed_Box : IsClosed collarColBox := by
    have hEq : collarColBox =
        ({z : R3 | |z 0| ≤ 1} ∩ {z : R3 | |z 1| ≤ 1}) ∩
        ({z : R3 | -1 ≤ z 2} ∩ {z : R3 | z 2 ≤ 1 / 2}) := by
      ext z; simp [collarColBox, and_assoc]
    rw [hEq]
    exact ((isClosed_le (hCont_coord 0).abs continuous_const).inter
      (isClosed_le (hCont_coord 1).abs continuous_const)).inter
      ((isClosed_le continuous_const (hCont_coord 2)).inter
        (isClosed_le (hCont_coord 2) continuous_const))
  have hComp_Box : IsCompact collarColBox :=
    IsCompact.of_isClosed_subset hComp_Cube1 hClosed_Box hSub_Box_Cube1
  have h0_Box : (0 : R3) ∈ collarColBox := by
    simp [collarColBox]
  have hComp_A : IsCompact A := hComp_Box.image_of_continuousOn hPA_P.1
  have hNe_A : A.Nonempty := ⟨ch.P 0, Set.mem_image_of_mem _ h0_Box⟩

  have hSub_Kdom_Open : K_act_dom ⊆ collarColOpen := by
    rintro z ⟨hz0, hz1, hz2a, hz2b⟩
    exact ⟨by linarith, by linarith, by linarith, hz2b⟩
  have hSub_Open_Box : collarColOpen ⊆ collarColBox := by
    rintro z ⟨hz0, hz1, hz2a, hz2b⟩
    exact ⟨le_of_lt hz0, le_of_lt hz1, le_of_lt hz2a, hz2b⟩
  have hSub_Kdom_Box : K_act_dom ⊆ collarColBox :=
    Set.Subset.trans hSub_Kdom_Open hSub_Open_Box
  have hClosed_Kdom : IsClosed K_act_dom := by
    have hEq : K_act_dom =
        ({z : R3 | |z 0| ≤ 3 / 4} ∩ {z : R3 | |z 1| ≤ 3 / 4}) ∩
        ({z : R3 | -1 / 2 ≤ z 2} ∩ {z : R3 | z 2 ≤ 1 / 2}) := by
      ext z; simp [K_act_dom, and_assoc]
    rw [hEq]
    exact ((isClosed_le (hCont_coord 0).abs continuous_const).inter
      (isClosed_le (hCont_coord 1).abs continuous_const)).inter
      ((isClosed_le continuous_const (hCont_coord 2)).inter
        (isClosed_le (hCont_coord 2) continuous_const))
  have hComp_Kdom : IsCompact K_act_dom :=
    IsCompact.of_isClosed_subset hComp_Box hClosed_Kdom hSub_Kdom_Box
  have hComp_Kact : IsCompact K_act :=
    hComp_Kdom.image_of_continuousOn (hPA_P.1.mono hSub_Kdom_Box)
  have hDisj_Kact_Bcomp : Disjoint K_act B_comp := by
    rw [Set.disjoint_left]
    intro y hyK hyB
    exact hyB.2 (Set.image_mono hSub_Kdom_Open hyK)

  
  have hGPA_aff : ∀ (w : R3) (c : ℝ), IsGlobalPA (fun x : R3 => inner ℝ w x + c) := by
    intro w c
    refine ⟨(continuous_const.inner continuous_id).add continuous_const, [[]], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_singleton.mp hH with rfl
        have hUniv : polyCellSet ([] : PolyCell3) = Set.univ := by
          ext x; simp [polyCellSet]
        rw [hUniv, interior_univ]
        exact ⟨0, trivial⟩
      · intro i j hij
        have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
      · ext x
        simp [polyCellSet]
    · intro H _
      exact ⟨w, c, fun _ _ => rfl⟩
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c
  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i
    fin_cases i
    · have h := hGPA_aff e₀ 0
      have hEq : (fun x : R3 => inner ℝ e₀ x + 0) = (fun x : R3 => x 0) := by
        funext x; rw [(hInner_e x).1, add_zero]
      rwa [hEq] at h
    · have h := hGPA_aff e₁ 0
      have hEq : (fun x : R3 => inner ℝ e₁ x + 0) = (fun x : R3 => x 1) := by
        funext x; rw [(hInner_e x).2.1, add_zero]
      rwa [hEq] at h
    · have h := hGPA_aff e₂ 0
      have hEq : (fun x : R3 => inner ℝ e₂ x + 0) = (fun x : R3 => x 2) := by
        funext x; rw [(hInner_e x).2.2, add_zero]
      rwa [hEq] at h
  have hGPA_id : IsGlobalPAVec (fun x : R3 => x) := fun i => hGPA_coord i
  have hMkPAVec : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsGlobalPAVec (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hf₀ hf₁ hf₂ i
    fin_cases i
    · change IsGlobalPA (fun x : R3 => (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) 0)
      have hEq : (fun x : R3 => (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) 0) = f₀ := by
        funext x; exact mkR3_0 _ _ _
      rwa [hEq]
    · change IsGlobalPA (fun x : R3 => (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) 1)
      have hEq : (fun x : R3 => (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) 1) = f₁ := by
        funext x; exact mkR3_1 _ _ _
      rwa [hEq]
    · change IsGlobalPA (fun x : R3 => (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) 2)
      have hEq : (fun x : R3 => (BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) 2) = f₂ := by
        funext x; exact mkR3_2 _ _ _
      rwa [hEq]
  have hGPA_proj_xy : IsGlobalPAVec proj_xy :=
    hMkPAVec (hGPA_coord 0) (hGPA_coord 1) (hGPA_const 0)

  let cubeCell1 : PolyCell3 :=
    [(e₀, 1), (-e₀, 1), (e₁, 1), (-e₁, 1), (e₂, 1), (-e₂, 1)]
  have hCubeCell1Set : polyCellSet cubeCell1 = closedCube3 1 := by
    ext x
    simp only [polyCellSet, cubeCell1, closedCube3, Set.mem_setOf_eq, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, inner_neg_left,
      (hInner_e x).1, (hInner_e x).2.1, (hInner_e x).2.2]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
      fin_cases i
      · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, h0p⟩
      · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, h1p⟩
      · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, h2p⟩
    · intro hx
      rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
      rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
      exact ⟨h0b, by linarith, h1b, by linarith, h2b, by linarith⟩

  let mkLin : R3 → R3 → R3 → (R3 →ₗ[ℝ] R3) := fun w₀ w₁ w₂ =>
    { toFun := fun p => BraidClosure.mkR3 (inner ℝ w₀ p) (inner ℝ w₁ p) (inner ℝ w₂ p)
      map_add' := fun p q => ext_R3 fun i => by
        fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r p => ext_R3 fun i => by
        fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right] }

  have hTwoCellCubePA : ∀ (F : R3 → R3) (n p_neg p_pos : R3)
      (w₀_neg w₁_neg w₂_neg w₀_pos w₁_pos w₂_pos : R3),
      Continuous F →
      (p_neg ∈ openCube3 1 ∧ inner ℝ n p_neg < 0) →
      (p_pos ∈ openCube3 1 ∧ 0 < inner ℝ n p_pos) →
      (∀ p ∈ closedCube3 1, inner ℝ n p ≤ 0 →
        F p = BraidClosure.mkR3 (inner ℝ w₀_neg p) (inner ℝ w₁_neg p) (inner ℝ w₂_neg p)) →
      (∀ p ∈ closedCube3 1, 0 ≤ inner ℝ n p →
        F p = BraidClosure.mkR3 (inner ℝ w₀_pos p) (inner ℝ w₁_pos p) (inner ℝ w₂_pos p)) →
      IsPiecewiseAffineMapOn (closedCube3 1) F := by
    intro F n p_neg p_pos w₀_neg w₁_neg w₂_neg w₀_pos w₁_pos w₂_pos
      hContF hp_neg hp_pos hEq_neg hEq_pos
    let H_neg : PolyCell3 := (n, 0) :: cubeCell1
    let H_pos : PolyCell3 := (-n, 0) :: cubeCell1
    have hHneg_set : polyCellSet H_neg = {p : R3 | p ∈ closedCube3 1 ∧ inner ℝ n p ≤ 0} := by
      ext p
      have hmem : p ∈ polyCellSet H_neg ↔ inner ℝ n p ≤ 0 ∧ p ∈ polyCellSet cubeCell1 := by
        simp only [polyCellSet, H_neg, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp]
      rw [hmem, hCubeCell1Set]
      exact and_comm
    have hHpos_set : polyCellSet H_pos = {p : R3 | p ∈ closedCube3 1 ∧ 0 ≤ inner ℝ n p} := by
      ext p
      have hmem : p ∈ polyCellSet H_pos ↔ inner ℝ (-n) p ≤ 0 ∧ p ∈ polyCellSet cubeCell1 := by
        simp only [polyCellSet, H_pos, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp]
      rw [hmem, hCubeCell1Set, inner_neg_left]
      change (-inner ℝ n p ≤ 0 ∧ p ∈ closedCube3 1) ↔ (p ∈ closedCube3 1 ∧ 0 ≤ inner ℝ n p)
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
    have hn_ne : n ≠ 0 := by
      rintro rfl
      have hz : inner ℝ (0 : R3) p_pos = 0 := inner_zero_left p_pos
      linarith [hp_pos.2]
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
    have hDisj_NP : Disjoint (interior (polyCellSet H_neg)) (interior (polyCellSet H_pos)) := by
      rw [Set.disjoint_left]
      intro x hx_neg hx_pos
      have hx_pos_mem : x ∈ polyCellSet H_pos := interior_subset hx_pos
      rw [hHpos_set] at hx_pos_mem
      obtain ⟨ε₁, hε₁, hBall₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_neg
      let t : ℝ := ε₁ / (2 * ‖n‖)
      have ht_pos : 0 < t := div_pos hε₁ (by linarith)
      have hInBall : x + t • n ∈ Metric.ball x ε₁ := by
        have hsub : x + t • n - x = t • n := add_sub_cancel_left x (t • n)
        rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hmul : t * ‖n‖ = ε₁ / 2 := by
          dsimp only [t]
          calc (ε₁ / (2 * ‖n‖)) * ‖n‖ = (ε₁ / 2) / ‖n‖ * ‖n‖ := by ring
            _ = ε₁ / 2 := div_mul_cancel₀ (ε₁ / 2) (ne_of_gt hn_pos)
        linarith
      have hxtn_mem : x + t • n ∈ polyCellSet H_neg := interior_subset (hBall₁ hInBall)
      rw [hHneg_set] at hxtn_mem
      have hIn_le : inner ℝ n (x + t • n) ≤ 0 := hxtn_mem.2
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hIn_le
      have ht_sq_pos : 0 < t * ‖n‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hn_pos)
      linarith [hx_pos_mem.2]
    refine ⟨hContF.continuousOn, [H_neg, H_pos], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl
        · let U_neg : Set R3 := openCube3 1 ∩ {p : R3 | inner ℝ n p < 0}
          have hp_Uneg : p_neg ∈ U_neg := ⟨hp_neg.1, hp_neg.2⟩
          refine ⟨p_neg, interior_maximal ?_ ?_ hp_Uneg⟩
          · intro p hp
            rw [hHneg_set]
            exact ⟨fun i => le_of_lt (hp.1 i), le_of_lt hp.2⟩
          · exact hOpenCube1.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
        · let U_pos : Set R3 := openCube3 1 ∩ {p : R3 | 0 < inner ℝ n p}
          have hp_Upos : p_pos ∈ U_pos := ⟨hp_pos.1, hp_pos.2⟩
          refine ⟨p_pos, interior_maximal ?_ ?_ hp_Upos⟩
          · intro p hp
            rw [hHpos_set]
            exact ⟨fun i => le_of_lt (hp.1 i), le_of_lt hp.2⟩
          · exact hOpenCube1.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
      · intro i j hij
        rcases i with ⟨iv, hi_lt⟩
        rcases j with ⟨jv, hj_lt⟩
        have hiv : iv = 0 ∨ iv = 1 := by simp at hi_lt; omega
        have hjv : jv = 0 ∨ jv = 1 := by simp at hj_lt; omega
        rcases hiv with rfl | rfl <;> rcases hjv with rfl | rfl
        · exact absurd rfl hij
        · exact hDisj_NP
        · exact hDisj_NP.symm
        · exact absurd rfl hij
      · ext p
        simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, hHneg_set, hHpos_set]
        constructor
        · intro hp
          rcases le_total (inner ℝ n p) 0 with hle | hge
          · exact Or.inl ⟨hp, hle⟩
          · exact Or.inr ⟨hp, hge⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro H hH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl
      · refine ⟨(mkLin w₀_neg w₁_neg w₂_neg).toAffineMap, ?_⟩
        intro p hp
        rw [hHneg_set] at hp
        exact hEq_neg p hp.1 hp.2
      · refine ⟨(mkLin w₀_pos w₁_pos w₂_pos).toAffineMap, ?_⟩
        intro p hp
        rw [hHpos_set] at hp
        exact hEq_pos p hp.1 hp.2

  
  let max2_model : R3 → R3 := fun p => BraidClosure.mkR3 (max (p 0) (p 1)) 0 0
  have hPA_max2 : IsPiecewiseAffineMapOn (closedCube3 1) max2_model := by
    refine hTwoCellCubePA max2_model (BraidClosure.mkR3 1 (-1) 0)
      (BraidClosure.mkR3 (-1 / 2) (1 / 2) 0) (BraidClosure.mkR3 (1 / 2) (-1 / 2) 0)
      e₁ 0 0 e₀ 0 0
      (hCont_mkR3 ((hCont_coord 0).max (hCont_coord 1)) continuous_const continuous_const)
      ?_ ?_ ?_ ?_
    · refine ⟨?_, ?_⟩
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · rw [hInner_mkR3, mkR3_0, mkR3_1, mkR3_2]; norm_num
    · refine ⟨?_, ?_⟩
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · rw [hInner_mkR3, mkR3_0, mkR3_1, mkR3_2]; norm_num
    · intro p _ hle
      rw [hInner_mkR3] at hle
      have hp01 : p 0 ≤ p 1 := by linarith
      dsimp only [max2_model]
      rw [max_eq_right hp01, (hInner_e p).2.1, inner_zero_left]
    · intro p _ hge
      rw [hInner_mkR3] at hge
      have hp10 : p 1 ≤ p 0 := by linarith
      dsimp only [max2_model]
      rw [max_eq_left hp10, (hInner_e p).1, inner_zero_left]
  obtain ⟨max2_ext, hEq_max2, hPull_max2⟩ :=
    hGPA_ext (closedCube3 1) max2_model hComp_Cube1 ⟨0, h0_Cube1⟩ hPA_max2
  have hPA_Φnext : IsGlobalPA Φ_next := by
    have hVec : IsGlobalPAVec (fun y : R3 =>
        max2_ext (BraidClosure.mkR3 (Φ_prev y) (ch.hat y) 0)) :=
      hPull_max2 _ (hMkPAVec hPA_Φ hPA_hat (hGPA_const 0))
    have h0 := hVec 0
    have hEq : (fun y : R3 => (max2_ext (BraidClosure.mkR3 (Φ_prev y) (ch.hat y) 0)) 0) =
        Φ_next := by
      funext y
      have hInCube : BraidClosure.mkR3 (Φ_prev y) (ch.hat y) 0 ∈ closedCube3 1 := by
        intro i
        rcases hBound_Φ y with ⟨ha0, ha1⟩
        rcases hBound_hat y with ⟨hb0, hb1⟩
        fin_cases i
        · change |(BraidClosure.mkR3 (Φ_prev y) (ch.hat y) 0) 0| ≤ 1
          rw [mkR3_0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |(BraidClosure.mkR3 (Φ_prev y) (ch.hat y) 0) 1| ≤ 1
          rw [mkR3_1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |(BraidClosure.mkR3 (Φ_prev y) (ch.hat y) 0) 2| ≤ 1
          rw [mkR3_2]; norm_num
      rw [hEq_max2 hInCube]
      dsimp only [max2_model, Φ_next]
      rw [mkR3_0, mkR3_0, mkR3_1]
    rwa [hEq] at h0
  have hBound_Φnext : ∀ y : R3, 0 ≤ Φ_next y ∧ Φ_next y ≤ 1 / 2 := fun y =>
    ⟨le_trans (hBound_Φ y).1 (le_max_left _ _), max_le (hBound_Φ y).2 (hBound_hat y).2⟩
  have hLe_Φ : ∀ y : R3, Φ_prev y ≤ Φ_next y := fun y => le_max_left _ _

  
  let g_fwd : ℝ → ℝ → ℝ → ℝ := fun u₁ u₂ s => max s (2 * s + u₂ - 2 * u₁)
  let g_inv : ℝ → ℝ → ℝ → ℝ := fun u₁ u₂ w => min w ((1 / 2) * (w - u₂ + 2 * u₁))
  let shear_model : R3 → R3 := fun p =>
    BraidClosure.mkR3 (g_fwd (p 0) (p 1) (p 2)) (g_inv (p 0) (p 1) (p 2)) 0
  have hPA_shear : IsPiecewiseAffineMapOn (closedCube3 1) shear_model := by
    have hCont_gfwd : Continuous (fun p : R3 => g_fwd (p 0) (p 1) (p 2)) :=
      (hCont_coord 2).max
        (((continuous_const.mul (hCont_coord 2)).add (hCont_coord 1)).sub
          (continuous_const.mul (hCont_coord 0)))
    have hCont_ginv : Continuous (fun p : R3 => g_inv (p 0) (p 1) (p 2)) :=
      (hCont_coord 2).min
        (continuous_const.mul
          (((hCont_coord 2).sub (hCont_coord 1)).add
            (continuous_const.mul (hCont_coord 0))))
    refine hTwoCellCubePA shear_model (BraidClosure.mkR3 (-2) 1 1)
      (BraidClosure.mkR3 (1 / 2) 0 0) (BraidClosure.mkR3 (-1 / 2) 0 0)
      e₂ e₂ 0
      (BraidClosure.mkR3 (-2) 1 2) (BraidClosure.mkR3 1 (-1 / 2) (1 / 2)) 0
      (hCont_mkR3 hCont_gfwd hCont_ginv continuous_const)
      ?_ ?_ ?_ ?_
    · refine ⟨?_, ?_⟩
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · rw [hInner_mkR3, mkR3_0, mkR3_1, mkR3_2]; norm_num
    · refine ⟨?_, ?_⟩
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · rw [hInner_mkR3, mkR3_0, mkR3_1, mkR3_2]; norm_num
    · intro p _ hle
      rw [hInner_mkR3] at hle
      dsimp only [shear_model, g_fwd, g_inv]
      rw [max_eq_left (by linarith), min_eq_left (by linarith), (hInner_e p).2.2, inner_zero_left]
    · intro p _ hge
      rw [hInner_mkR3] at hge
      dsimp only [shear_model, g_fwd, g_inv]
      rw [max_eq_right (by linarith), min_eq_right (by linarith),
        hInner_mkR3 (-2) 1 2 p, hInner_mkR3 1 (-1 / 2) (1 / 2) p, inner_zero_left]
      congr 1 <;> ring
  obtain ⟨shear_ext, hEq_shear, hPull_shear⟩ :=
    hGPA_ext (closedCube3 1) shear_model hComp_Cube1 ⟨0, h0_Cube1⟩ hPA_shear

  
  have hShearLeft : ∀ u₁ u₂ s : ℝ, g_inv u₁ u₂ (g_fwd u₁ u₂ s) = s := by
    intro u₁ u₂ s
    dsimp only [g_fwd, g_inv]
    rcases le_total s (2 * u₁ - u₂) with hle | hge
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
  have hShearRight : ∀ u₁ u₂ w : ℝ, g_fwd u₁ u₂ (g_inv u₁ u₂ w) = w := by
    intro u₁ u₂ w
    dsimp only [g_fwd, g_inv]
    rcases le_total w (2 * u₁ - u₂) with hle | hge
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  have hShearFloor : ∀ {u₁ u₂ s : ℝ}, 0 ≤ u₁ → u₂ ≤ 1 / 2 → s ≤ -1 / 2 →
      g_fwd u₁ u₂ s = s ∧ g_inv u₁ u₂ s = s := by
    intro u₁ u₂ s hu₁ hu₂ hs
    dsimp only [g_fwd, g_inv]
    exact ⟨max_eq_left (by linarith), min_eq_left (by linarith)⟩
  have hShearGeHalf : ∀ {u₁ u₂ s : ℝ}, 0 ≤ u₁ → u₂ ≤ 1 / 2 →
      (-1 / 2 ≤ g_fwd u₁ u₂ s ↔ -1 / 2 ≤ s) ∧ (-1 / 2 ≤ g_inv u₁ u₂ s ↔ -1 / 2 ≤ s) := by
    intro u₁ u₂ s hu₁ hu₂
    have hFwd : ∀ r : ℝ, -1 / 2 ≤ g_fwd u₁ u₂ r ↔ -1 / 2 ≤ r := by
      intro r
      constructor
      · intro hge
        by_contra hlt
        have hr_lt : r < -1 / 2 := not_le.mp hlt
        rw [(hShearFloor hu₁ hu₂ (le_of_lt hr_lt)).1] at hge
        linarith
      · intro hr
        exact le_trans hr (le_max_left _ _)
    refine ⟨hFwd s, ?_⟩
    have hSub := hFwd (g_inv u₁ u₂ s)
    rw [hShearRight] at hSub
    exact hSub.symm
  have hShearCeil : ∀ {u₁ u₂ s : ℝ}, u₁ ≤ u₂ →
      (g_fwd u₁ u₂ s ≤ u₂ ↔ s ≤ u₁) ∧ (g_inv u₁ u₂ s ≤ u₁ ↔ s ≤ u₂) := by
    intro u₁ u₂ s hu₁₂
    have hFwd : ∀ r : ℝ, g_fwd u₁ u₂ r ≤ u₂ ↔ r ≤ u₁ := by
      intro r
      dsimp only [g_fwd]
      constructor
      · intro hle
        have h2 : 2 * r + u₂ - 2 * u₁ ≤ u₂ := le_trans (le_max_right _ _) hle
        linarith
      · intro hr
        exact max_le (le_trans hr hu₁₂) (by linarith)
    refine ⟨hFwd s, ?_⟩
    have hSub := hFwd (g_inv u₁ u₂ s)
    rw [hShearRight] at hSub
    exact hSub.symm
  have hShearAtCeil : ∀ {u₁ u₂ : ℝ}, u₁ ≤ u₂ → g_fwd u₁ u₂ u₁ = u₂ := by
    intro u₁ u₂ hu₁₂
    dsimp only [g_fwd]
    exact (max_eq_right (by linarith)).trans (by ring)
  have hShearEqFix : ∀ {u s : ℝ}, s ≤ u → g_fwd u u s = s ∧ g_inv u u s = s := by
    intro u s hs
    dsimp only [g_fwd, g_inv]
    exact ⟨max_eq_left (by linarith), min_eq_left (by linarith)⟩

  
  obtain ⟨φ_ext, hEq_φ, hPull_φ⟩ :=
    hGPA_ext (closedCube3 1) ch.φ hComp_Cube1 ⟨0, h0_Cube1⟩ hPA_φ
  obtain ⟨P_col_ext, hEq_Pcol, hPull_Pcol⟩ :=
    hGPA_ext collarColBox ch.P hComp_Box ⟨0, h0_Box⟩ hPA_P
  obtain ⟨P_inv_ext, hEq_Pinv, hPull_Pinv⟩ :=
    hGPA_ext A ch.P_inv hComp_A hNe_A hPA_Pinv
  have hGPA_Pinv : IsGlobalPAVec P_inv_ext := hPull_Pinv (fun x => x) hGPA_id

  let F₁ : R3 → R3 := fun z => φ_ext (proj_xy z)
  let F₂ : R3 → R3 := fun y => BraidClosure.mkR3 (Φ_prev y) (Φ_next y) 0
  have hGPA_F₁ : IsGlobalPAVec F₁ := hPull_φ proj_xy hGPA_proj_xy
  have hGPA_F₂ : IsGlobalPAVec F₂ := hMkPAVec hPA_Φ hPA_Φnext (hGPA_const 0)
  obtain ⟨U_pair, hGPA_U, hEq_U⟩ := hGPA_comp collarColBox F₁ F₂ hComp_Box hGPA_F₁ hGPA_F₂

  let u₁_box : R3 → ℝ := fun z => Φ_prev (ch.φ (proj_xy z))
  let u₂_box : R3 → ℝ := fun z => Φ_next (ch.φ (proj_xy z))
  have hProj_Cube1 : ∀ z ∈ collarColBox, proj_xy z ∈ closedCube3 1 := by
    rintro z ⟨hz0, hz1, _, _⟩ i
    fin_cases i
    · change |(BraidClosure.mkR3 (z 0) (z 1) 0) 0| ≤ 1; rwa [mkR3_0]
    · change |(BraidClosure.mkR3 (z 0) (z 1) 0) 1| ≤ 1; rwa [mkR3_1]
    · change |(BraidClosure.mkR3 (z 0) (z 1) 0) 2| ≤ 1; rw [mkR3_2]; norm_num
  have hUpair_box : ∀ z ∈ collarColBox, U_pair z 0 = u₁_box z ∧ U_pair z 1 = u₂_box z := by
    intro z hz
    have hFz : F₁ z = ch.φ (proj_xy z) := hEq_φ (hProj_Cube1 z hz)
    rw [hEq_U z hz]
    dsimp only [F₂, u₁_box, u₂_box]
    rw [hFz, mkR3_0, mkR3_1]
    exact ⟨rfl, rfl⟩

  let Q : R3 → R3 := fun z => BraidClosure.mkR3 (U_pair z 0) (U_pair z 1) (z 2)
  have hGPA_Q : IsGlobalPAVec Q := hMkPAVec (hGPA_U 0) (hGPA_U 1) (hGPA_coord 2)
  let S_pair : R3 → R3 := fun z => shear_ext (Q z)
  have hGPA_S : IsGlobalPAVec S_pair := hPull_shear Q hGPA_Q
  let G_tilde : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) (S_pair z 0)
  let G_tilde_inv : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) (S_pair z 1)
  have hGPA_Gtilde : IsGlobalPAVec G_tilde :=
    hMkPAVec (hGPA_coord 0) (hGPA_coord 1) (hGPA_S 0)
  have hGPA_Gtilde_inv : IsGlobalPAVec G_tilde_inv :=
    hMkPAVec (hGPA_coord 0) (hGPA_coord 1) (hGPA_S 1)

  have hGtilde_box : ∀ z ∈ collarColBox,
      G_tilde z = BraidClosure.mkR3 (z 0) (z 1) (g_fwd (u₁_box z) (u₂_box z) (z 2)) ∧
      G_tilde_inv z = BraidClosure.mkR3 (z 0) (z 1) (g_inv (u₁_box z) (u₂_box z) (z 2)) := by
    intro z hz
    obtain ⟨hU0, hU1⟩ := hUpair_box z hz
    have hQ_Cube1 : Q z ∈ closedCube3 1 := by
      intro i
      rcases hBound_Φ (ch.φ (proj_xy z)) with ⟨h1a, h1b⟩
      rcases hBound_Φnext (ch.φ (proj_xy z)) with ⟨h2a, h2b⟩
      rcases hz with ⟨_, _, hz2a, hz2b⟩
      fin_cases i
      · change |(BraidClosure.mkR3 (U_pair z 0) (U_pair z 1) (z 2)) 0| ≤ 1
        rw [mkR3_0, hU0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |(BraidClosure.mkR3 (U_pair z 0) (U_pair z 1) (z 2)) 1| ≤ 1
        rw [mkR3_1, hU1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |(BraidClosure.mkR3 (U_pair z 0) (U_pair z 1) (z 2)) 2| ≤ 1
        rw [mkR3_2]; exact abs_le.mpr ⟨hz2a, by linarith⟩
    have hS : S_pair z = shear_model (Q z) := hEq_shear hQ_Cube1
    refine ⟨?_, ?_⟩
    · dsimp only [G_tilde]
      rw [hS]
      dsimp only [shear_model, Q]
      rw [mkR3_0, mkR3_0, mkR3_1, mkR3_2, hU0, hU1]
    · dsimp only [G_tilde_inv]
      rw [hS]
      dsimp only [shear_model, Q]
      rw [mkR3_1, mkR3_0, mkR3_1, mkR3_2, hU0, hU1]

  obtain ⟨H_fwd, hGPA_Hfwd, hEq_Hfwd⟩ :=
    hGPA_comp A P_inv_ext G_tilde hComp_A hGPA_Pinv hGPA_Gtilde
  obtain ⟨H_inv, hGPA_Hinv, hEq_Hinv⟩ :=
    hGPA_comp A P_inv_ext G_tilde_inv hComp_A hGPA_Pinv hGPA_Gtilde_inv

  let F_raw : R3 → R3 := fun y => P_col_ext (H_fwd y)
  let F_inv_raw : R3 → R3 := fun y => P_col_ext (H_inv y)
  have hGPA_Fraw : IsGlobalPAVec F_raw := hPull_Pcol H_fwd hGPA_Hfwd
  have hGPA_Finv_raw : IsGlobalPAVec F_inv_raw := hPull_Pcol H_inv hGPA_Hinv

  obtain ⟨G_hat, hGPA_Ghat, hGhat_Kact, hGhat_fix, hGhat_Bcomp⟩ :=
    hGPA_vclamp K_act B_comp F_raw hComp_Kact hClosed_Bcomp hDisj_Kact_Bcomp hGPA_Fraw
  obtain ⟨G_hat_inv, hGPA_Ghat_inv, hGhat_inv_Kact, hGhat_inv_fix, hGhat_inv_Bcomp⟩ :=
    hGPA_vclamp K_act B_comp F_inv_raw hComp_Kact hClosed_Bcomp hDisj_Kact_Bcomp hGPA_Finv_raw

  have hEval_Fraw : ∀ {y : R3}, y ∈ A →
      G_tilde (ch.P_inv y) ∈ collarColBox → F_raw y = ch.P (G_tilde (ch.P_inv y)) := by
    intro y hyA hGz
    dsimp only [F_raw]
    rw [hEq_Hfwd y hyA, hEq_Pinv hyA, hEq_Pcol hGz]
  have hEval_Finv_raw : ∀ {y : R3}, y ∈ A →
      G_tilde_inv (ch.P_inv y) ∈ collarColBox →
      F_inv_raw y = ch.P (G_tilde_inv (ch.P_inv y)) := by
    intro y hyA hGz
    dsimp only [F_inv_raw]
    rw [hEq_Hinv y hyA, hEq_Pinv hyA, hEq_Pcol hGz]

  
  have hColBlisterIff : ∀ (Φ : R3 → ℝ), (∀ y : R3, 0 ≤ Φ y) →
      ∀ z ∈ collarColBox,
        ch.P z ∈ collarBlisterSet M b_ext π_base η_ht Φ ↔ z 2 ≤ Φ (ch.φ (proj_xy z)) := by
    intro Φ hΦ0 z hz
    constructor
    · intro hy_bl
      rcases le_or_gt (z 2) 0 with hz_le | hz_pos
      · exact le_trans hz_le (hΦ0 _)
      · obtain ⟨hPz, hb_z⟩ := hP_nonneg z hz (le_of_lt hz_pos)
        rcases hb_z with ⟨u, huB, hb_z_eq⟩
        have hbinv : b_ext_inv (ch.φ (proj_xy z)) = u := by
          dsimp only [proj_xy]
          rw [← hb_z_eq]
          exact hLeft_ext u (hSub_bdry_ext huB)
        obtain ⟨hw_zS, hπ_wz, hη_wz⟩ :=
          hPext_props u huB (z 2) ⟨le_of_lt hz_pos, hz.2.2.2⟩
        let w_z : R3 := P_ext (u, z 2)
        have hPz_wz : ch.P z = b_ext w_z := by
          rw [hPz]
          dsimp only [proj_xy] at hbinv
          rw [hbinv]
        have hw_z_notB : w_z ∉ B_half := by
          intro hwB
          have h0 : η_ht w_z = 0 := (hZero_η w_z hw_zS).mpr hwB
          linarith [hη_wz]
        have hPz_notM : ch.P z ∉ M := by
          intro hyM
          exact Set.disjoint_left.mp hDisj_ext hyM
            (hPz_wz ▸ Set.mem_image_of_mem _ ⟨hw_zS, hw_z_notB⟩)
        rcases hy_bl with hyM | ⟨w', hw'S, hη'_le, hb'_eq⟩
        · exact absurd hyM hPz_notM
        · have hww' : w' = w_z := hInj_ext hw'S hw_zS (hb'_eq.trans hPz_wz)
          rw [hww', hη_wz, hπ_wz] at hη'_le
          dsimp only [proj_xy]
          rwa [← hb_z_eq]
    · intro hz2_le
      rcases le_total (z 2) 0 with hz_neg | hz_nonneg
      · exact Or.inl (hP_neg z hz hz_neg).1
      · obtain ⟨hPz, hb_z⟩ := hP_nonneg z hz hz_nonneg
        rcases hb_z with ⟨u, huB, hb_z_eq⟩
        have hbinv : b_ext_inv (ch.φ (BraidClosure.mkR3 (z 0) (z 1) 0)) = u := by
          rw [← hb_z_eq]
          exact hLeft_ext u (hSub_bdry_ext huB)
        obtain ⟨hwS, hπ_w, hη_w⟩ :=
          hPext_props u huB (z 2) ⟨hz_nonneg, hz.2.2.2⟩
        refine Or.inr ⟨P_ext (u, z 2), hwS, ?_, ?_⟩
        · rw [hη_w, hπ_w, hb_z_eq]
          exact hz2_le
        · rw [hPz, hbinv]

  have hBlisterSubMC : ∀ Φ : R3 → ℝ,
      collarBlisterSet M b_ext π_base η_ht Φ ⊆ M ∪ C_ext := by
    rintro Φ y (hyM | ⟨w, hwS, _, rfl⟩)
    · exact Or.inl hyM
    · exact Or.inr (Set.mem_image_of_mem _ hwS)

  have hSub_X : X_prev ⊆ X_next := by
    rintro y (hyM | ⟨w, hwS, hle, rfl⟩)
    · exact Or.inl hyM
    · exact Or.inr ⟨w, hwS, le_trans hle (hLe_Φ _), rfl⟩

  have hDiff_in_Kact : X_next \ X_prev ⊆ K_act := by
    rintro y ⟨hy_next, hy_not_prev⟩
    rcases hy_next with hyM | ⟨w, hwS, hle_next, rfl⟩
    · exact absurd (Or.inl hyM) hy_not_prev
    · let u : R3 := π_base w
      have huB : u ∈ B_half := hMaps_π hwS
      let b : R3 := b_ext u
      have hbT : b ∈ T := Set.mem_image_of_mem _ huB
      have hnot_le_prev : ¬ (η_ht w ≤ Φ_prev b) := fun hle =>
        hy_not_prev (Or.inr ⟨w, hwS, hle, rfl⟩)
      have hlt_prev : Φ_prev b < η_ht w := not_le.mp hnot_le_prev
      have hle_hat : η_ht w ≤ ch.hat b := by
        rcases le_max_iff.mp hle_next with h1 | h2
        · exact absurd h1 hnot_le_prev
        · exact h2
      have hhat_pos : 0 < ch.hat b :=
        lt_of_le_of_lt (hBound_Φ b).1 (lt_of_lt_of_le hlt_prev hle_hat)
      obtain ⟨x₀, x₁, hx₀, hx₁, hφ_eq⟩ := hSupp_hat b hbT hhat_pos
      rcases hMaps_η hwS with ⟨hη0, hη1⟩
      let z : R3 := BraidClosure.mkR3 x₀ x₁ (η_ht w)
      have hz_dom : z ∈ K_act_dom := by
        simp only [K_act_dom, z, Set.mem_setOf_eq]
        rw [mkR3_0, mkR3_1, mkR3_2]
        exact ⟨le_of_lt hx₀, le_of_lt hx₁, by linarith, hη1⟩
      have hz2_nonneg : 0 ≤ z 2 := by
        dsimp only [z]; rwa [mkR3_2]
      have hPz : ch.P z = b_ext w := by
        rw [(hP_nonneg z (hSub_Kdom_Box hz_dom) hz2_nonneg).1]
        have hproj_z : BraidClosure.mkR3 (z 0) (z 1) 0 = BraidClosure.mkR3 x₀ x₁ 0 := by
          dsimp only [z]; rw [mkR3_0, mkR3_1]
        have hz2_eq : z 2 = η_ht w := mkR3_2 _ _ _
        rw [hproj_z, hφ_eq, hz2_eq, hLeft_ext u (hSub_bdry_ext huB), hPext_id w hwS]
      exact ⟨z, hz_dom, hPz⟩

  have hInactEq : X_next \ K_act = X_prev \ K_act := by
    refine Set.Subset.antisymm ?_ (fun y hy => ⟨hSub_X hy.1, hy.2⟩)
    intro y hy
    refine ⟨?_, hy.2⟩
    by_contra hnot_prev
    exact hy.2 (hDiff_in_Kact ⟨hy.1, hnot_prev⟩)

  have hInactFix : ∀ {y : R3}, y ∈ X_prev \ K_act →
      G_hat y = y ∧ G_hat_inv y = y := by
    intro y hy
    by_cases hyA : y ∈ A
    · let z : R3 := ch.P_inv y
      have hz_box : z ∈ collarColBox := hMaps_Pinv hyA
      have hPz : ch.P z = y := hRight_P y hyA
      have hz_not_dom : z ∉ K_act_dom := fun hz_dom => hy.2 ⟨z, hz_dom, hPz⟩
      have hz2_le_u1 : z 2 ≤ u₁_box z :=
        (hColBlisterIff Φ_prev (fun q => (hBound_Φ q).1) z hz_box).mp (hPz ▸ hy.1)
      have hShearId : g_fwd (u₁_box z) (u₂_box z) (z 2) = z 2 ∧
          g_inv (u₁_box z) (u₂_box z) (z 2) = z 2 := by
        rcases lt_or_ge (z 2) (-1 / 2) with hz2_lt | hz2_ge
        · exact hShearFloor (hBound_Φ _).1 (hBound_Φnext _).2 (le_of_lt hz2_lt)
        · have hNotXY : ¬ (|z 0| ≤ 3 / 4 ∧ |z 1| ≤ 3 / 4) := fun hxy =>
            hz_not_dom ⟨hxy.1, hxy.2, hz2_ge, hz_box.2.2.2⟩
          have hproj_box : proj_xy z ∈ collarColBox := by
            simp only [collarColBox, proj_xy, Set.mem_setOf_eq]
            rw [mkR3_0, mkR3_1, mkR3_2]
            exact ⟨hz_box.1, hz_box.2.1, by norm_num, by norm_num⟩
          have hproj_z2 : 0 ≤ (proj_xy z) 2 := by
            dsimp only [proj_xy]; rw [mkR3_2]
          have hproj_idem : BraidClosure.mkR3 ((proj_xy z) 0) ((proj_xy z) 1) 0 = proj_xy z := by
            dsimp only [proj_xy]; rw [mkR3_0, mkR3_1]
          have hb_z : ch.φ (proj_xy z) ∈ T := by
            have hraw := (hP_nonneg (proj_xy z) hproj_box hproj_z2).2
            rwa [hproj_idem] at hraw
          have hhat_zero : ch.hat (ch.φ (proj_xy z)) = 0 := by
            rcases eq_or_lt_of_le (hBound_hat (ch.φ (proj_xy z))).1 with h0 | hpos
            · exact h0.symm
            · exfalso
              obtain ⟨x₀, x₁, hx₀, hx₁, hφ_eq⟩ := hSupp_hat _ hb_z hpos
              have hx_cube : BraidClosure.mkR3 x₀ x₁ 0 ∈ closedCube3 1 := by
                intro i
                fin_cases i
                · change |(BraidClosure.mkR3 x₀ x₁ 0) 0| ≤ 1; rw [mkR3_0]; linarith [ hx₀ ]
                · change |(BraidClosure.mkR3 x₀ x₁ 0) 1| ≤ 1; rw [mkR3_1]; linarith [ hx₁ ]
                · change |(BraidClosure.mkR3 x₀ x₁ 0) 2| ≤ 1; rw [mkR3_2]; norm_num
              have hEq_pt : BraidClosure.mkR3 x₀ x₁ 0 = proj_xy z :=
                hInj_φ hx_cube (hProj_Cube1 z hz_box) hφ_eq
              have hx0_eq : x₀ = z 0 := by
                have h := congrArg (fun v : R3 => v 0) hEq_pt
                dsimp only [proj_xy] at h
                rwa [mkR3_0, mkR3_0] at h
              have hx1_eq : x₁ = z 1 := by
                have h := congrArg (fun v : R3 => v 1) hEq_pt
                dsimp only [proj_xy] at h
                rwa [mkR3_1, mkR3_1] at h
              exact hNotXY ⟨le_of_lt (hx0_eq ▸ hx₀), le_of_lt (hx1_eq ▸ hx₁)⟩
          have hu_eq : u₂_box z = u₁_box z := by
            dsimp only [u₂_box, u₁_box, Φ_next]
            rw [hhat_zero, max_eq_left (hBound_Φ _).1]
          rw [hu_eq]
          exact hShearEqFix hz2_le_u1
      have hGtilde_id : G_tilde z = z := by
        rw [(hGtilde_box z hz_box).1, hShearId.1]
        exact ext_R3 fun i => by fin_cases i <;> simp [BraidClosure.mkR3]
      have hGtilde_inv_id : G_tilde_inv z = z := by
        rw [(hGtilde_box z hz_box).2, hShearId.2]
        exact ext_R3 fun i => by fin_cases i <;> simp [BraidClosure.mkR3]
      have hFraw_y : F_raw y = y := by
        rw [hEval_Fraw hyA (hGtilde_id.symm ▸ hz_box), hGtilde_id, hPz]
      have hFinv_y : F_inv_raw y = y := by
        rw [hEval_Finv_raw hyA (hGtilde_inv_id.symm ▸ hz_box), hGtilde_inv_id, hPz]
      exact ⟨hGhat_fix y hFraw_y, hGhat_inv_fix y hFinv_y⟩
    · have hyB : y ∈ B_comp :=
        ⟨hBlisterSubMC Φ_prev hy.1, fun hyOpen => hyA (Set.image_mono hSub_Open_Box hyOpen)⟩
      exact ⟨hGhat_Bcomp y hyB, hGhat_inv_Bcomp y hyB⟩

  
  have hActFwd : ∀ {y : R3}, y ∈ X_prev ∩ K_act →
      G_hat y ∈ X_next ∩ K_act ∧ G_hat_inv (G_hat y) = y := by
    rintro y ⟨hy_prev, ⟨z₀, hz₀_dom, rfl⟩⟩
    have hz₀_box : z₀ ∈ collarColBox := hSub_Kdom_Box hz₀_dom
    have hyA : ch.P z₀ ∈ A := Set.mem_image_of_mem _ hz₀_box
    have hPinv_z₀ : ch.P_inv (ch.P z₀) = z₀ := hLeft_P z₀ hz₀_box
    have hz₀_le_u1 : z₀ 2 ≤ u₁_box z₀ :=
      (hColBlisterIff Φ_prev (fun q => (hBound_Φ q).1) z₀ hz₀_box).mp hy_prev
    let z' : R3 := G_tilde z₀
    have hz'_eq : z' = BraidClosure.mkR3 (z₀ 0) (z₀ 1) (g_fwd (u₁_box z₀) (u₂_box z₀) (z₀ 2)) :=
      (hGtilde_box z₀ hz₀_box).1
    have hz'2_ge : -1 / 2 ≤ g_fwd (u₁_box z₀) (u₂_box z₀) (z₀ 2) :=
      (hShearGeHalf (hBound_Φ _).1 (hBound_Φnext _).2).1.mpr hz₀_dom.2.2.1
    have hz'2_le_u2 : g_fwd (u₁_box z₀) (u₂_box z₀) (z₀ 2) ≤ u₂_box z₀ :=
      (hShearCeil (hLe_Φ _)).1.mpr hz₀_le_u1
    have hz'_dom : z' ∈ K_act_dom := by
      simp only [K_act_dom, Set.mem_setOf_eq]
      rw [hz'_eq, mkR3_0, mkR3_1, mkR3_2]
      exact ⟨hz₀_dom.1, hz₀_dom.2.1, hz'2_ge,
        le_trans hz'2_le_u2 (hBound_Φnext _).2⟩
    have hz'_box : z' ∈ collarColBox := hSub_Kdom_Box hz'_dom
    have hGhat_eq : G_hat (ch.P z₀) = ch.P z' := by
      rw [hGhat_Kact (ch.P z₀) ⟨z₀, hz₀_dom, rfl⟩,
        hEval_Fraw hyA (hPinv_z₀.symm ▸ hz'_box), hPinv_z₀]
    have hproj_eq : proj_xy z' = proj_xy z₀ := by
      dsimp only [proj_xy]; rw [hz'_eq, mkR3_0, mkR3_1]
    have hu₁_eq : u₁_box z' = u₁_box z₀ := by dsimp only [u₁_box]; rw [hproj_eq]
    have hu₂_eq : u₂_box z' = u₂_box z₀ := by dsimp only [u₂_box]; rw [hproj_eq]
    have hz'_next : ch.P z' ∈ X_next := by
      refine (hColBlisterIff Φ_next (fun q => (hBound_Φnext q).1) z' hz'_box).mpr ?_
      change z' 2 ≤ u₂_box z'
      rw [hu₂_eq, hz'_eq, mkR3_2]
      exact hz'2_le_u2
    have hGy_Kact : ch.P z' ∈ K_act := ⟨z', hz'_dom, rfl⟩
    have hGy_A : ch.P z' ∈ A := Set.mem_image_of_mem _ hz'_box
    have hPinv_z' : ch.P_inv (ch.P z') = z' := hLeft_P z' hz'_box
    have hGinv_z' : G_tilde_inv z' = z₀ := by
      rw [(hGtilde_box z' hz'_box).2, hu₁_eq, hu₂_eq, hz'_eq, mkR3_0, mkR3_1, mkR3_2, hShearLeft]
      exact ext_R3 fun i => by fin_cases i <;> simp [BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · rw [hGhat_eq]
      exact ⟨hz'_next, hGy_Kact⟩
    · rw [hGhat_eq, hGhat_inv_Kact (ch.P z') hGy_Kact,
        hEval_Finv_raw hGy_A (by rw [hPinv_z', hGinv_z']; exact hz₀_box),
        hPinv_z', hGinv_z']

  have hActInv : ∀ {w : R3}, w ∈ X_next ∩ K_act →
      G_hat_inv w ∈ X_prev ∩ K_act ∧ G_hat (G_hat_inv w) = w := by
    rintro w ⟨hw_next, ⟨z₀, hz₀_dom, rfl⟩⟩
    have hz₀_box : z₀ ∈ collarColBox := hSub_Kdom_Box hz₀_dom
    have hwA : ch.P z₀ ∈ A := Set.mem_image_of_mem _ hz₀_box
    have hPinv_z₀ : ch.P_inv (ch.P z₀) = z₀ := hLeft_P z₀ hz₀_box
    have hz₀_le_u2 : z₀ 2 ≤ u₂_box z₀ :=
      (hColBlisterIff Φ_next (fun q => (hBound_Φnext q).1) z₀ hz₀_box).mp hw_next
    let z_prev : R3 := G_tilde_inv z₀
    have hz_prev_eq : z_prev =
        BraidClosure.mkR3 (z₀ 0) (z₀ 1) (g_inv (u₁_box z₀) (u₂_box z₀) (z₀ 2)) :=
      (hGtilde_box z₀ hz₀_box).2
    have hzp2_ge : -1 / 2 ≤ g_inv (u₁_box z₀) (u₂_box z₀) (z₀ 2) :=
      (hShearGeHalf (hBound_Φ _).1 (hBound_Φnext _).2).2.mpr hz₀_dom.2.2.1
    have hzp2_le_u1 : g_inv (u₁_box z₀) (u₂_box z₀) (z₀ 2) ≤ u₁_box z₀ :=
      (hShearCeil (hLe_Φ _)).2.mpr hz₀_le_u2
    have hzp_dom : z_prev ∈ K_act_dom := by
      simp only [K_act_dom, Set.mem_setOf_eq]
      rw [hz_prev_eq, mkR3_0, mkR3_1, mkR3_2]
      exact ⟨hz₀_dom.1, hz₀_dom.2.1, hzp2_ge,
        le_trans hzp2_le_u1 (hBound_Φ _).2⟩
    have hzp_box : z_prev ∈ collarColBox := hSub_Kdom_Box hzp_dom
    have hGhat_inv_eq : G_hat_inv (ch.P z₀) = ch.P z_prev := by
      rw [hGhat_inv_Kact (ch.P z₀) ⟨z₀, hz₀_dom, rfl⟩,
        hEval_Finv_raw hwA (hPinv_z₀.symm ▸ hzp_box), hPinv_z₀]
    have hproj_eq : proj_xy z_prev = proj_xy z₀ := by
      dsimp only [proj_xy]; rw [hz_prev_eq, mkR3_0, mkR3_1]
    have hu₁_eq : u₁_box z_prev = u₁_box z₀ := by dsimp only [u₁_box]; rw [hproj_eq]
    have hu₂_eq : u₂_box z_prev = u₂_box z₀ := by dsimp only [u₂_box]; rw [hproj_eq]
    have hzp_prev : ch.P z_prev ∈ X_prev := by
      refine (hColBlisterIff Φ_prev (fun q => (hBound_Φ q).1) z_prev hzp_box).mpr ?_
      change z_prev 2 ≤ u₁_box z_prev
      rw [hu₁_eq, hz_prev_eq, mkR3_2]
      exact hzp2_le_u1
    have hGinv_Kact : ch.P z_prev ∈ K_act := ⟨z_prev, hzp_dom, rfl⟩
    have hGinv_A : ch.P z_prev ∈ A := Set.mem_image_of_mem _ hzp_box
    have hPinv_zp : ch.P_inv (ch.P z_prev) = z_prev := hLeft_P z_prev hzp_box
    have hGfwd_zp : G_tilde z_prev = z₀ := by
      rw [(hGtilde_box z_prev hzp_box).1, hu₁_eq, hu₂_eq, hz_prev_eq, mkR3_0, mkR3_1, mkR3_2,
        hShearRight]
      exact ext_R3 fun i => by fin_cases i <;> simp [BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · rw [hGhat_inv_eq]
      exact ⟨hzp_prev, hGinv_Kact⟩
    · rw [hGhat_inv_eq, hGhat_Kact (ch.P z_prev) hGinv_Kact,
        hEval_Fraw hGinv_A (by rw [hPinv_zp, hGfwd_zp]; exact hz₀_box),
        hPinv_zp, hGfwd_zp]

  have hMaps_fwd : Set.MapsTo G_hat X_prev X_next := by
    intro y hy
    by_cases hyK : y ∈ K_act
    · exact (hActFwd ⟨hy, hyK⟩).1.1
    · rw [(hInactFix ⟨hy, hyK⟩).1]
      exact hSub_X hy
  have hMaps_inv_bl : Set.MapsTo G_hat_inv X_next X_prev := by
    intro w hw
    by_cases hwK : w ∈ K_act
    · exact (hActInv ⟨hw, hwK⟩).1.1
    · have hw_inact : w ∈ X_prev \ K_act := by
        rw [← hInactEq]
        exact ⟨hw, hwK⟩
      rw [(hInactFix hw_inact).2]
      exact hw_inact.1
  have hLeft_bl : ∀ y ∈ X_prev, G_hat_inv (G_hat y) = y := by
    intro y hy
    by_cases hyK : y ∈ K_act
    · exact (hActFwd ⟨hy, hyK⟩).2
    · rw [(hInactFix ⟨hy, hyK⟩).1, (hInactFix ⟨hy, hyK⟩).2]
  have hRight_bl : ∀ w ∈ X_next, G_hat (G_hat_inv w) = w := by
    intro w hw
    by_cases hwK : w ∈ K_act
    · exact (hActInv ⟨hw, hwK⟩).2
    · have hw_inact : w ∈ X_prev \ K_act := by
        rw [← hInactEq]
        exact ⟨hw, hwK⟩
      rw [(hInactFix hw_inact).2, (hInactFix hw_inact).1]
  have hBij_bl : Set.BijOn G_hat X_prev X_next := by
    refine ⟨hMaps_fwd, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hEq
      calc y₁ = G_hat_inv (G_hat y₁) := (hLeft_bl y₁ hy₁).symm
        _ = G_hat_inv (G_hat y₂) := by rw [hEq]
        _ = y₂ := hLeft_bl y₂ hy₂
    · intro w hw
      exact ⟨G_hat_inv w, hMaps_inv_bl hw, hRight_bl w hw⟩

  refine ⟨G_hat, G_hat_inv, hGPA_Ghat, hGPA_Ghat_inv, hBij_bl, hLeft_bl, hRight_bl, ?_, ?_⟩
  · 
    intro y hyMO
    have hyB : y ∈ B_comp := by
      refine ⟨Or.inl hyMO.1, ?_⟩
      intro hyOpen
      exact Set.disjoint_right.mp hDisj_PMO hyMO (Set.image_mono hSub_Open_Box hyOpen)
    exact hGhat_Bcomp y hyB
  · 
    rintro b ⟨u, huB, rfl⟩
    have hbinv_u : b_ext_inv (b_ext u) = u := hLeft_ext u (hSub_bdry_ext huB)
    rw [hbinv_u]
    let s₁ : ℝ := Φ_prev (b_ext u)
    let s₂ : ℝ := Φ_next (b_ext u)
    have hs₁ : s₁ ∈ Set.Icc (0 : ℝ) (1 / 2) := hBound_Φ (b_ext u)
    have hs₂ : s₂ ∈ Set.Icc (0 : ℝ) (1 / 2) := hBound_Φnext (b_ext u)
    let w₁ : R3 := P_ext (u, s₁)
    let y₁ : R3 := b_ext w₁
    obtain ⟨hw₁S, hπ₁, hη₁⟩ := hPext_props u huB s₁ hs₁
    have hy₁_prev : y₁ ∈ X_prev :=
      Or.inr ⟨w₁, hw₁S, by rw [hη₁, hπ₁], rfl⟩
    change G_hat y₁ = b_ext (P_ext (u, s₂))
    by_cases hy₁_act : y₁ ∈ K_act
    · rcases hy₁_act with ⟨z, hz_dom, hPz⟩
      have hz_open : z ∈ collarColOpen := hSub_Kdom_Open hz_dom
      have hz_box : z ∈ collarColBox := hSub_Kdom_Box hz_dom
      have hz2_nonneg : 0 ≤ z 2 := by
        by_contra hz2_lt
        have hz2_neg : z 2 < 0 := not_le.mp hz2_lt
        have hy₁_int : y₁ ∈ interior M := hPz ▸ hP_open_neg z hz_open hz2_neg
        rcases eq_or_lt_of_le hs₁.1 with hs₁_zero | hs₁_pos
        · have hw₁B : w₁ ∈ B_half :=
            (hZero_η w₁ hw₁S).mp (hη₁.trans hs₁_zero.symm)
          have hy₁_bdry : y₁ ∈ O_sup ∩ (M \ interior M) := by
            rw [hBdry_ext]
            exact Set.mem_image_of_mem _ hw₁B
          exact hy₁_bdry.2.2 hy₁_int
        · have hw₁_notB : w₁ ∉ B_half := by
            intro hwB
            have h0 : η_ht w₁ = 0 := (hZero_η w₁ hw₁S).mpr hwB
            linarith [hη₁]
          exact Set.disjoint_left.mp hDisj_ext (interior_subset hy₁_int)
            (Set.mem_image_of_mem _ ⟨hw₁S, hw₁_notB⟩)
      obtain ⟨hPz_ext, hb_z⟩ := hP_nonneg z hz_box hz2_nonneg
      rcases hb_z with ⟨u_z, hu_zB, hb_z_eq⟩
      have hbinv_z : b_ext_inv (ch.φ (BraidClosure.mkR3 (z 0) (z 1) 0)) = u_z := by
        rw [← hb_z_eq]
        exact hLeft_ext u_z (hSub_bdry_ext hu_zB)
      obtain ⟨hw_zS, hπ_wz, hη_wz⟩ :=
        hPext_props u_z hu_zB (z 2) ⟨hz2_nonneg, hz_dom.2.2.2⟩
      have hbw_eq : b_ext (P_ext (u_z, z 2)) = b_ext w₁ := by
        rw [← hbinv_z, ← hPz_ext, hPz]
      have hwz_eq : P_ext (u_z, z 2) = w₁ := hInj_ext hw_zS hw₁S hbw_eq
      have huz_eq : u_z = u := by
        calc u_z = π_base (P_ext (u_z, z 2)) := hπ_wz.symm
          _ = π_base w₁ := by rw [hwz_eq]
          _ = u := hπ₁
      have hz2_eq : z 2 = s₁ := by
        calc z 2 = η_ht (P_ext (u_z, z 2)) := hη_wz.symm
          _ = η_ht w₁ := by rw [hwz_eq]
          _ = s₁ := hη₁
      have hφz_eq : ch.φ (proj_xy z) = b_ext u := by
        dsimp only [proj_xy]
        rw [← hb_z_eq, huz_eq]
      have hu₁z : u₁_box z = s₁ := by dsimp only [u₁_box, s₁]; rw [hφz_eq]
      have hu₂z : u₂_box z = s₂ := by dsimp only [u₂_box, s₂]; rw [hφz_eq]
      have hg_ceil : g_fwd (u₁_box z) (u₂_box z) (z 2) = s₂ := by
        rw [hu₁z, hu₂z, hz2_eq]
        exact hShearAtCeil (hLe_Φ (b_ext u))
      let z' : R3 := G_tilde z
      have hz'_eq : z' = BraidClosure.mkR3 (z 0) (z 1) s₂ := by
        dsimp only [z']
        rw [(hGtilde_box z hz_box).1, hg_ceil]
      have hz'_box : z' ∈ collarColBox := by
        simp only [collarColBox, Set.mem_setOf_eq]
        rw [hz'_eq, mkR3_0, mkR3_1, mkR3_2]
        exact ⟨hz_box.1, hz_box.2.1, by linarith [hs₂.1], hs₂.2⟩
      have hz'2_nonneg : 0 ≤ z' 2 := by
        rw [hz'_eq, mkR3_2]; exact hs₂.1
      have hy₁_A : y₁ ∈ A := hPz ▸ Set.mem_image_of_mem _ hz_box
      have hPinv_y₁ : ch.P_inv y₁ = z := by
        rw [← hPz]
        exact hLeft_P z hz_box
      have hGhat_y₁ : G_hat y₁ = ch.P z' := by
        rw [hGhat_Kact y₁ ⟨z, hz_dom, hPz⟩,
          hEval_Fraw hy₁_A (hPinv_y₁.symm ▸ hz'_box), hPinv_y₁]
      rw [hGhat_y₁, (hP_nonneg z' hz'_box hz'2_nonneg).1]
      have hproj_z' : BraidClosure.mkR3 (z' 0) (z' 1) 0 = proj_xy z := by
        rw [hz'_eq, mkR3_0, mkR3_1]
      have hz'2_s2 : z' 2 = s₂ := by rw [hz'_eq, mkR3_2]
      rw [hproj_z', hφz_eq, hbinv_u, hz'2_s2]
    · rw [(hInactFix ⟨hy₁_prev, hy₁_act⟩).1]
      have hhat_zero : ch.hat (b_ext u) = 0 := by
        rcases eq_or_lt_of_le (hBound_hat (b_ext u)).1 with h0 | hpos
        · exact h0.symm
        · exfalso
          obtain ⟨x₀, x₁, hx₀, hx₁, hφ_eq⟩ :=
            hSupp_hat (b_ext u) (Set.mem_image_of_mem _ huB) hpos
          let z_star : R3 := BraidClosure.mkR3 x₀ x₁ s₁
          have hz_star_dom : z_star ∈ K_act_dom := by
            simp only [K_act_dom, z_star, Set.mem_setOf_eq]
            rw [mkR3_0, mkR3_1, mkR3_2]
            exact ⟨le_of_lt hx₀, le_of_lt hx₁, by linarith [hs₁.1], hs₁.2⟩
          have hz_star_z2 : 0 ≤ z_star 2 := by
            dsimp only [z_star]; rw [mkR3_2]; exact hs₁.1
          have hPz_star : ch.P z_star = y₁ := by
            rw [(hP_nonneg z_star (hSub_Kdom_Box hz_star_dom) hz_star_z2).1]
            have hproj_star : BraidClosure.mkR3 (z_star 0) (z_star 1) 0 =
                BraidClosure.mkR3 x₀ x₁ 0 := by
              dsimp only [z_star]; rw [mkR3_0, mkR3_1]
            have hz_star_2 : z_star 2 = s₁ := mkR3_2 _ _ _
            rw [hproj_star, hφ_eq, hbinv_u, hz_star_2]
          exact hy₁_act ⟨z_star, hz_star_dom, hPz_star⟩
      have hs₂_eq : s₂ = s₁ := by
        dsimp only [s₂, s₁, Φ_next]
        rw [hhat_zero, max_eq_left hs₁.1]
      rw [hs₂_eq]

