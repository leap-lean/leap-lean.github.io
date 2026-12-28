import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part85
import Submission.ConwayDiagram.SharedPL.Part91
import Submission.ConwayDiagram.TorusShell.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem arrangement_slice_oriented_surface_and_bdry (hStar : SlicePolygonStarProp)
    (V_out O_in N_in O_sub : Set R3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col : R3 → R3)
    (R_box : ℝ) (planes : List (R3 × ℝ)) (sigs_W sigs_mid : List (List Bool))
    (c : ℝ)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hCont_βout : ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hCont_βin : ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hCont_Φcol : ContinuousOn Φ_col (V_out \ O_sub))
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hArr : IsAdaptedSubShellArrangement V_out O_sub σ_ori Φ_col R_box planes sigs_W sigs_mid)
    (hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hc_gen : ∀ v ∈ pullbackArrVerts R_box planes, (Φ_col v) 1 ≠ c) :
    ∃ K_all : List AnnTri3,
      IsOrientedTriSurf2 K_all ∧
      annSurfCarrier K_all =
        {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c} ∧
      annBdryCarrier K_all =
        (β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
        (β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}) ∧
      (∀ t ∈ K_all, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t)) ∧
      (∀ t ∈ K_all,
        ((∀ y ∈ annTriSet t, 57 / 128 ≤ plTorusDist (Φ_col y)) ∨
         (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ 39 / 128)) →
        0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
            ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0)) :=
by
  classical
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hx_decomp : ∀ x : R3, x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
    intro x
    ext i
    fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
  have hL_apply : ∀ (L : R3 →ₗ[ℝ] R3) (x : R3) (i : Fin 3),
      (L x) i = x 0 * (L e₀) i + x 1 * (L e₁) i + x 2 * (L e₂) i := by
    intro L x i
    conv_lhs => rw [hx_decomp x]
    simp [map_add, map_smul]
  have hGrad0 : ∀ L : R3 →ₗ[ℝ] R3, (gradCoord1 L) 0 = (L e₀) 1 := by
    intro L; simp [gradCoord1, e₀, BraidClosure.mkR3]
  have hGrad1 : ∀ L : R3 →ₗ[ℝ] R3, (gradCoord1 L) 1 = (L e₁) 1 := by
    intro L; simp [gradCoord1, e₁, BraidClosure.mkR3]
  have hGrad2 : ∀ L : R3 →ₗ[ℝ] R3, (gradCoord1 L) 2 = (L e₂) 1 := by
    intro L; simp [gradCoord1, e₂, BraidClosure.mkR3]
  have hGrad_inner : ∀ (L : R3 →ₗ[ℝ] R3) (x : R3),
      inner ℝ (gradCoord1 L) x = (L x) 1 := by
    intro L x
    rw [PiLp.inner_apply, Fin.sum_univ_three, hL_apply L x 1]
    change x 0 * (gradCoord1 L) 0 + x 1 * (gradCoord1 L) 1 + x 2 * (gradCoord1 L) 2 = _
    rw [hGrad0 L, hGrad1 L, hGrad2 L]
  have hAff_sub : ∀ (A : R3 →ᵃ[ℝ] R3) (x y : R3), A x - A y = A.linear (x - y) :=
    fun A x y => (AffineMap.linear_apply_vsub A x y).symm

  
  have hCollarDet2 : ∀ (A : R3 →ᵃ[ℝ] R3) (t : AnnTri3),
      0 < σ_ori * LinearMap.det A.linear →
      ((A t.1) 1 = c ∧ (A t.2.1) 1 = c ∧ (A t.2.2) 1 = c) →
      (∀ w_pos : R3, c - (A 0) 1 < inner ℝ (gradCoord1 A.linear) w_pos →
        0 < σ_ori * det3Vec (t.2.1 - t.1) (w_pos - t.1) (t.2.2 - t.1)) →
      0 < ((A t.2.1) 0 - (A t.1) 0) * ((A t.2.2) 2 - (A t.1) 2) -
          ((A t.2.1) 2 - (A t.1) 2) * ((A t.2.2) 0 - (A t.1) 0) := by
    intro A t hDetA hAt hStarDet
    let b_std : Module.Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hb0 : b_std 0 = e₀ := by
      ext i; fin_cases i <;> simp [b_std, e₀, BraidClosure.mkR3, EuclideanSpace.basisFun_apply]
    have hb1 : b_std 1 = e₁ := by
      ext i; fin_cases i <;> simp [b_std, e₁, BraidClosure.mkR3, EuclideanSpace.basisFun_apply]
    have hb2 : b_std 2 = e₂ := by
      ext i; fin_cases i <;> simp [b_std, e₂, BraidClosure.mkR3, EuclideanSpace.basisFun_apply]
    have hrepr : ∀ (v : R3) (i : Fin 3), (b_std.repr v) i = v i := by
      intro v i
      have hv : v = v 0 • b_std 0 + v 1 • b_std 1 + v 2 • b_std 2 := by
        rw [hb0, hb1, hb2]; exact hx_decomp v
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Module.Basis.repr_self]
      fin_cases i <;> simp
    have hDet_eq : ∀ L : R3 →ₗ[ℝ] R3, LinearMap.det L = det3Vec (L e₀) (L e₁) (L e₂) := by
      intro L
      rw [← LinearMap.det_toMatrix b_std L, Matrix.det_fin_three]
      simp only [LinearMap.toMatrix_apply, hrepr, hb0, hb1, hb2, det3Vec]
      ring
    have hDet3_map : ∀ (L : R3 →ₗ[ℝ] R3) (u v w : R3),
        det3Vec (L u) (L v) (L w) = LinearMap.det L * det3Vec u v w := by
      intro L u v w
      rw [hDet_eq L]
      dsimp only [det3Vec]
      rw [hL_apply L u 0, hL_apply L u 1, hL_apply L u 2,
          hL_apply L v 0, hL_apply L v 1, hL_apply L v 2,
          hL_apply L w 0, hL_apply L w 1, hL_apply L w 2]
      ring
    let g : R3 := gradCoord1 A.linear
    have hg_sq : inner ℝ g g = (g 0) ^ 2 + (g 1) ^ 2 + (g 2) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change g 0 * g 0 + g 1 * g 1 + g 2 * g 2 = _
      ring
    have hg_pos : 0 < inner ℝ g g := by
      have hnonneg : 0 ≤ inner ℝ g g := by rw [hg_sq]; positivity
      rcases lt_or_eq_of_le hnonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hsum0 : (g 0) ^ 2 + (g 1) ^ 2 + (g 2) ^ 2 = 0 := by linarith [hg_sq]
        have hg0 : g 0 = 0 := by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)]
        have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 2)]
        have hg2 : g 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
        have hLe0 : (A.linear e₀) 1 = 0 := (hGrad0 A.linear).symm.trans hg0
        have hLe1 : (A.linear e₁) 1 = 0 := (hGrad1 A.linear).symm.trans hg1
        have hLe2 : (A.linear e₂) 1 = 0 := (hGrad2 A.linear).symm.trans hg2
        have hDet0 : LinearMap.det A.linear = 0 := by
          rw [hDet_eq A.linear, det3Vec, hLe0, hLe1, hLe2]
          ring
        rw [hDet0, mul_zero] at hDetA
        exact lt_irrefl 0 hDetA
    have hgt1 : inner ℝ g t.1 = c - (A 0) 1 := by
      rw [hGrad_inner A.linear t.1]
      have hsub := congrArg (fun v : R3 => v 1) (hAff_sub A t.1 0)
      simp only [sub_zero] at hsub
      change (A t.1) 1 - (A 0) 1 = (A.linear t.1) 1 at hsub
      linarith [hAt.1]
    have hw_gt : c - (A 0) 1 < inner ℝ g (t.1 + g) := by
      rw [inner_add_right, hgt1]
      linarith
    have hPos3 : 0 < σ_ori * det3Vec (t.2.1 - t.1) g (t.2.2 - t.1) := by
      simpa only [add_sub_cancel_left] using hStarDet (t.1 + g) hw_gt
    have hσ_sq : σ_ori * σ_ori = 1 := by rcases hσ_ori with rfl | rfl <;> norm_num
    have hProd : 0 < det3Vec (A t.2.1 - A t.1) (A.linear g) (A t.2.2 - A t.1) := by
      rw [hAff_sub A t.2.1 t.1, hAff_sub A t.2.2 t.1, hDet3_map A.linear]
      have hm : 0 < (σ_ori * LinearMap.det A.linear) *
          (σ_ori * det3Vec (t.2.1 - t.1) g (t.2.2 - t.1)) := mul_pos hDetA hPos3
      have hid : (σ_ori * LinearMap.det A.linear) *
          (σ_ori * det3Vec (t.2.1 - t.1) g (t.2.2 - t.1)) =
          LinearMap.det A.linear * det3Vec (t.2.1 - t.1) g (t.2.2 - t.1) := by
        calc (σ_ori * LinearMap.det A.linear) * (σ_ori * det3Vec (t.2.1 - t.1) g (t.2.2 - t.1))
            = (σ_ori * σ_ori) * (LinearMap.det A.linear * det3Vec (t.2.1 - t.1) g (t.2.2 - t.1)) := by ring
          _ = LinearMap.det A.linear * det3Vec (t.2.1 - t.1) g (t.2.2 - t.1) := by rw [hσ_sq, one_mul]
      linarith
    have hu1 : (A t.2.1 - A t.1) 1 = 0 := by
      change (A t.2.1) 1 - (A t.1) 1 = 0
      linarith [hAt.1, hAt.2.1]
    have hw1 : (A t.2.2 - A t.1) 1 = 0 := by
      change (A t.2.2) 1 - (A t.1) 1 = 0
      linarith [hAt.1, hAt.2.2]
    have hv1 : (A.linear g) 1 = inner ℝ g g := (hGrad_inner A.linear g).symm
    have hFactor : det3Vec (A t.2.1 - A t.1) (A.linear g) (A t.2.2 - A t.1) =
        inner ℝ g g * (((A t.2.1) 0 - (A t.1) 0) * ((A t.2.2) 2 - (A t.1) 2) -
          ((A t.2.1) 2 - (A t.1) 2) * ((A t.2.2) 0 - (A t.1) 0)) := by
      dsimp only [det3Vec]
      rw [hu1, hw1, hv1]
      change ((A t.2.1) 0 - (A t.1) 0) * (inner ℝ g g * ((A t.2.2) 2 - (A t.1) 2) - (A.linear g) 2 * 0) -
        0 * ((A.linear g) 0 * ((A t.2.2) 2 - (A t.1) 2) - (A.linear g) 2 * ((A t.2.2) 0 - (A t.1) 0)) +
        ((A t.2.1) 2 - (A t.1) 2) * ((A.linear g) 0 * 0 - inner ℝ g g * ((A t.2.2) 0 - (A t.1) 0)) = _
      ring
    rw [hFactor] at hProd
    nlinarith

  
  have hValidFanOfDegLe1 : ∀ (arrows : List (R3 × R3)) (v : R3),
      arrows ≠ [] →
      arrows.Nodup →
      (∀ e ∈ arrows, e.1 ≠ v ∧ e.2 ≠ v) →
      (∀ e ∈ arrows, e.1 ≠ e.2) →
      (∀ e ∈ arrows, (e.2, e.1) ∉ arrows) →
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.1 = e₂.1 → e₁ = e₂) →
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.2 = e₂.2 → e₁ = e₂) →
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows,
        Relation.ReflTransGen
          (fun x y => x ∈ arrows ∧ y ∈ arrows ∧ (x.2 = y.1 ∨ y.2 = x.1)) e₁ e₂) →
      IsValidVertexFan arrows v := by
    intro arrows v hNe hNodup hAvoid hNoLoop hNoTwo hOutLe1 hInLe1 hConn
    let pathEdges : List R3 → List (R3 × R3) := fun us =>
      (List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by omega), us[i.val + 1]'(by omega))
    let cycEdges : List R3 → List (R3 × R3) := fun us =>
      (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    have hPath_cons2 : ∀ (a b : R3) (rest : List R3),
        pathEdges (a :: b :: rest) = (a, b) :: pathEdges (b :: rest) := by
      intro a b rest
      dsimp only [pathEdges]
      change (List.finRange (rest.length + 1)).map _ =
        (a, b) :: (List.finRange rest.length).map _
      rw [List.finRange_succ, List.map_cons, List.map_map]
      rfl
    have hPath_nodup : ∀ {us : List R3}, us.Nodup → (pathEdges us).Nodup := by
      intro us hus
      refine (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr ?_
      intro i _ j _ hEq
      have hfst : us[i.val]'(by omega) = us[j.val]'(by omega) := congrArg Prod.fst hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hus).mp hfst)
    have hCyc_nodup : ∀ {us : List R3}, us.Nodup → (cycEdges us).Nodup := by
      intro us hus
      refine (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr ?_
      intro i _ j _ hEq
      have hfst : us[i.val]'i.isLt = us[j.val]'j.isLt := congrArg Prod.fst hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hus).mp hfst)
    let walkFrom : R3 → ℕ → R3 → List R3 := fun u₀ fuel =>
      Nat.rec (fun u => [u])
        (fun _ rec u =>
          match arrows.find? (fun e => decide (e.1 = u)) with
          | none => [u]
          | some e => if e.2 = u₀ then [u] else u :: rec e.2)
        fuel
    have hWalk_zero : ∀ (u₀ w : R3), walkFrom u₀ 0 w = [w] := fun _ _ => rfl
    have hWalk_succ : ∀ (u₀ : R3) (n : ℕ) (w : R3),
        walkFrom u₀ (n + 1) w =
          match arrows.find? (fun e => decide (e.1 = w)) with
          | none => [w]
          | some e => if e.2 = u₀ then [w] else w :: walkFrom u₀ n e.2 := fun _ _ _ => rfl
    have hWalk_head : ∀ (u₀ : R3) (fuel : ℕ) (w : R3),
        ∃ tail : List R3, walkFrom u₀ fuel w = w :: tail := by
      intro u₀ fuel w
      cases fuel with
      | zero => exact ⟨[], rfl⟩
      | succ n =>
        rw [hWalk_succ]
        cases arrows.find? (fun e => decide (e.1 = w)) with
        | none => exact ⟨[], rfl⟩
        | some e =>
          by_cases he : e.2 = u₀ <;> simp [he]
    have hWalk_ne : ∀ (u₀ : R3) (fuel : ℕ) (w : R3), walkFrom u₀ fuel w ≠ [] := by
      intro u₀ fuel w
      obtain ⟨tail, hEq⟩ := hWalk_head u₀ fuel w
      rw [hEq]
      exact List.cons_ne_nil _ _
    have hWalk_edges : ∀ (u₀ : R3) (fuel : ℕ) (w : R3),
        ∀ e ∈ pathEdges (walkFrom u₀ fuel w), e ∈ arrows := by
      intro u₀ fuel
      induction fuel with
      | zero =>
        intro w e he
        rw [hWalk_zero] at he
        simp [pathEdges] at he
      | succ n ih =>
        intro w e he
        rw [hWalk_succ] at he
        cases hfind : arrows.find? (fun x => decide (x.1 = w)) with
        | none =>
          rw [hfind] at he
          simp [pathEdges] at he
        | some x =>
          rw [hfind] at he
          have hx_mem : x ∈ arrows := List.mem_of_find?_eq_some hfind
          have hx_fst : x.1 = w :=
            of_decide_eq_true (List.find?_some (p := fun e : R3 × R3 => decide (e.1 = w)) hfind)
          by_cases hx2 : x.2 = u₀
          · simp [hx2, pathEdges] at he
          · simp only [hx2, ↓reduceIte] at he
            obtain ⟨tail, htail⟩ := hWalk_head u₀ n x.2
            have he' : e ∈ pathEdges (w :: x.2 :: tail) := by rwa [← htail]
            rw [hPath_cons2, ← htail] at he'
            rcases List.mem_cons.mp he' with rfl | hrest
            · rwa [← hx_fst]
            · exact ih x.2 e hrest
    have hWalk_verts : ∀ (u₀ : R3) (fuel : ℕ) (w : R3),
        ∀ z ∈ walkFrom u₀ fuel w, z = w ∨ ∃ e ∈ arrows, e.2 = z := by
      intro u₀ fuel
      induction fuel with
      | zero =>
        intro w z hz
        rw [hWalk_zero] at hz
        exact Or.inl (List.mem_singleton.mp hz)
      | succ n ih =>
        intro w z hz
        rw [hWalk_succ] at hz
        cases hfind : arrows.find? (fun x => decide (x.1 = w)) with
        | none =>
          rw [hfind] at hz
          exact Or.inl (List.mem_singleton.mp hz)
        | some x =>
          rw [hfind] at hz
          have hx_mem : x ∈ arrows := List.mem_of_find?_eq_some hfind
          by_cases hx2 : x.2 = u₀
          · simp only [hx2, ↓reduceIte] at hz
            exact Or.inl (List.mem_singleton.mp hz)
          · simp only [hx2, ↓reduceIte, List.mem_cons] at hz
            rcases hz with rfl | hrest
            · exact Or.inl rfl
            · rcases ih x.2 z hrest with rfl | ⟨e', he', rfl⟩
              · exact Or.inr ⟨x, hx_mem, rfl⟩
              · exact Or.inr ⟨e', he', rfl⟩
    have hWalk_nodup_aux : ∀ (u₀ : R3) (fuel : ℕ) (visited : List R3) (w : R3),
        visited.Nodup →
        u₀ ∈ visited →
        w ∉ visited →
        (∃ p ∈ visited, (p, w) ∈ arrows) →
        (∀ x ∈ visited, x = u₀ ∨ ∃ y ∈ visited, (y, x) ∈ arrows) →
        (visited ++ walkFrom u₀ fuel w).Nodup := by
      intro u₀ fuel
      induction fuel with
      | zero =>
        intro visited w hVis _ hw_not _ _
        rw [hWalk_zero]
        refine List.nodup_append.mpr ⟨hVis, List.nodup_singleton w, ?_⟩
        intro a ha b hb hEq
        subst hEq
        rw [List.mem_singleton.mp hb] at ha
        exact hw_not ha
      | succ n ih =>
        intro visited w hVis hu0 hw_not hPrev hInVis
        rw [hWalk_succ]
        cases hfind : arrows.find? (fun x => decide (x.1 = w)) with
        | none =>
          refine List.nodup_append.mpr ⟨hVis, List.nodup_singleton w, ?_⟩
          intro a ha b hb hEq
          subst hEq
          rw [List.mem_singleton.mp hb] at ha
          exact hw_not ha
        | some x =>
          have hx_mem : x ∈ arrows := List.mem_of_find?_eq_some hfind
          have hx_fst : x.1 = w :=
            of_decide_eq_true (List.find?_some (p := fun e : R3 × R3 => decide (e.1 = w)) hfind)
          have hwx_mem : (w, x.2) ∈ arrows := by rwa [← hx_fst]
          by_cases hx2 : x.2 = u₀
          · simp only [hx2, ↓reduceIte]
            refine List.nodup_append.mpr ⟨hVis, List.nodup_singleton w, ?_⟩
            intro a ha b hb hEq
            subst hEq
            rw [List.mem_singleton.mp hb] at ha
            exact hw_not ha
          · simp only [hx2, ↓reduceIte]
            have hVis' : (visited ++ [w]).Nodup := by
              refine List.nodup_append.mpr ⟨hVis, List.nodup_singleton w, ?_⟩
              intro a ha b hb hEq
              subst hEq
              rw [List.mem_singleton.mp hb] at ha
              exact hw_not ha
            have hx2_ne_w : x.2 ≠ w := fun hEq => hNoLoop x hx_mem (hx_fst.trans hEq.symm)
            have hx2_not_vis : x.2 ∉ visited := by
              intro hmem
              rcases hInVis x.2 hmem with hEq0 | ⟨y, hy_vis, hy_arr⟩
              · exact hx2 hEq0
              · have hyw : (y, x.2) = (w, x.2) := hInLe1 _ hy_arr _ hwx_mem rfl
                have hyw' : y = w := (Prod.mk.inj hyw).1
                rw [hyw'] at hy_vis
                exact hw_not hy_vis
            have hx2_not_vis' : x.2 ∉ visited ++ [w] := by
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨hx2_not_vis, hx2_ne_w⟩
            have hSimp : visited ++ (w :: walkFrom u₀ n x.2) =
                (visited ++ [w]) ++ walkFrom u₀ n x.2 := by simp
            rw [hSimp]
            refine ih (visited ++ [w]) x.2 hVis' (List.mem_append_left _ hu0) hx2_not_vis'
              ⟨w, List.mem_append_right _ (List.mem_singleton_self w), hwx_mem⟩ ?_
            intro z hz
            rcases List.mem_append.mp hz with hz_old | hz_w
            · rcases hInVis z hz_old with hEq0 | ⟨y, hy_vis, hy_arr⟩
              · exact Or.inl hEq0
              · exact Or.inr ⟨y, List.mem_append_left _ hy_vis, hy_arr⟩
            · rw [List.mem_singleton.mp hz_w]
              rcases hPrev with ⟨p, hp_vis, hpw⟩
              exact Or.inr ⟨p, List.mem_append_left _ hp_vis, hpw⟩
    have hWalk_end : ∀ (u₀ : R3) (fuel : ℕ) (w : R3),
        let L := walkFrom u₀ fuel w
        let u_last := L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (hWalk_ne u₀ fuel w)) Nat.zero_lt_one)
        L.length = fuel + 1 ∨
        (∀ e ∈ arrows, e.1 ≠ u_last) ∨
        (u_last, u₀) ∈ arrows := by
      intro u₀ fuel
      induction fuel with
      | zero =>
        intro w
        exact Or.inl rfl
      | succ n ih =>
        intro w
        dsimp only
        cases hfind : arrows.find? (fun x => decide (x.1 = w)) with
        | none =>
          have hL : walkFrom u₀ (n + 1) w = [w] := by rw [hWalk_succ]; simp [hfind]
          right; left
          intro e he hEq
          have hnone := List.find?_eq_none.mp hfind e he
          simp only [hL, List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hEq
          exact hnone (decide_eq_true hEq)
        | some x =>
          have hx_mem : x ∈ arrows := List.mem_of_find?_eq_some hfind
          have hx_fst : x.1 = w :=
            of_decide_eq_true (List.find?_some (p := fun e : R3 × R3 => decide (e.1 = w)) hfind)
          by_cases hx2 : x.2 = u₀
          · have hL : walkFrom u₀ (n + 1) w = [w] := by rw [hWalk_succ]; simp [hfind, hx2]
            right; right
            simp only [hL, List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
            rwa [← hx_fst, ← hx2]
          · have hL : walkFrom u₀ (n + 1) w = w :: walkFrom u₀ n x.2 := by
              rw [hWalk_succ]; simp [hfind, hx2]
            let M := walkFrom u₀ n x.2
            have hM_pos : 0 < M.length := List.length_pos_of_ne_nil (hWalk_ne u₀ n x.2)
            have hLast_eq : (walkFrom u₀ (n + 1) w)[(walkFrom u₀ (n + 1) w).length - 1]'(by rw [hL]; simp) =
                M[M.length - 1]'(Nat.sub_lt hM_pos Nat.zero_lt_one) := by
              have hcons_idx : ∀ (L : List R3) (a : R3) (K : List R3) (hEq : L = a :: K)
                  (hL0 : L.length - 1 < L.length) (hK0 : K.length - 1 < K.length),
                  L[L.length - 1]'hL0 = K[K.length - 1]'hK0 := by
                rintro _ a K rfl _ hK0
                cases K with
                | nil => cases hK0
                | cons b bs => rfl
              exact hcons_idx _ w M hL _ _
            rw [hLast_eq]
            rcases ih x.2 with hlen | hnone | hcyc
            · left; rw [hL, List.length_cons, hlen]
            · exact Or.inr (Or.inl hnone)
            · exact Or.inr (Or.inr hcyc)
    have hFromEdge : ∀ e₀ ∈ arrows,
        let u₀ := e₀.1
        let us := walkFrom u₀ (arrows.length + 1) u₀
        2 ≤ us.length ∧
        us.Nodup ∧
        v ∉ us ∧
        us[0]'(by
          have := List.length_pos_of_ne_nil (hWalk_ne u₀ (arrows.length + 1) u₀)
          omega) = u₀ ∧
        e₀ ∈ pathEdges us ∧
        (∀ e ∈ pathEdges us, e ∈ arrows) ∧
        ((∀ e ∈ arrows, e.1 ≠ us[us.length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil (hWalk_ne u₀ (arrows.length + 1) u₀)) Nat.zero_lt_one)) ∨
         (us[us.length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil (hWalk_ne u₀ (arrows.length + 1) u₀)) Nat.zero_lt_one), u₀) ∈ arrows) := by
      intro e₀ he₀
      let u₀ := e₀.1
      have hfind0 : arrows.find? (fun x => decide (x.1 = u₀)) = some e₀ := by
        cases hf : arrows.find? (fun x => decide (x.1 = u₀)) with
        | none =>
          exfalso
          exact List.find?_eq_none.mp hf e₀ he₀ (decide_eq_true rfl)
        | some x =>
          have hx_mem : x ∈ arrows := List.mem_of_find?_eq_some hf
          have hx_fst : x.1 = u₀ :=
            of_decide_eq_true (List.find?_some (p := fun e : R3 × R3 => decide (e.1 = u₀)) hf)
          exact congrArg some (hOutLe1 x hx_mem e₀ he₀ hx_fst)
      have he0_ne : e₀.2 ≠ u₀ := fun hEq => hNoLoop e₀ he₀ hEq.symm
      have hus_eq : walkFrom u₀ (arrows.length + 1) u₀ = u₀ :: walkFrom u₀ arrows.length e₀.2 := by
        rw [hWalk_succ]; simp [hfind0, he0_ne]
      obtain ⟨tail, hM_eq⟩ := hWalk_head u₀ arrows.length e₀.2
      have hus_len2 : 2 ≤ (walkFrom u₀ (arrows.length + 1) u₀).length := by
        rw [hus_eq, hM_eq]; simp
      have hus_nodup : (walkFrom u₀ (arrows.length + 1) u₀).Nodup := by
        rw [hus_eq]
        change ([u₀] ++ walkFrom u₀ arrows.length e₀.2).Nodup
        exact hWalk_nodup_aux u₀ arrows.length [u₀] e₀.2
          (List.nodup_singleton u₀) (List.mem_singleton_self u₀)
          (by simpa using he0_ne)
          ⟨u₀, List.mem_singleton_self u₀, he₀⟩
          (fun x hx => Or.inl (List.mem_singleton.mp hx))
      have hv_not_us : v ∉ walkFrom u₀ (arrows.length + 1) u₀ := by
        intro hv_mem
        rcases hWalk_verts u₀ (arrows.length + 1) u₀ v hv_mem with hv_eq | ⟨e', he', hv_eq⟩
        · exact (hAvoid e₀ he₀).1 hv_eq.symm
        · exact (hAvoid e' he').2 hv_eq
      have he0_in_path : e₀ ∈ pathEdges (walkFrom u₀ (arrows.length + 1) u₀) := by
        rw [hus_eq, hM_eq, hPath_cons2]
        exact List.mem_cons_self
      have hSub_path : ∀ e ∈ pathEdges (walkFrom u₀ (arrows.length + 1) u₀), e ∈ arrows :=
        hWalk_edges u₀ (arrows.length + 1) u₀
      refine ⟨hus_len2, hus_nodup, hv_not_us, ?_, he0_in_path, hSub_path, ?_⟩
      · have h0_eq : ∀ (L : List R3) (a : R3) (K : List R3), L = a :: K → ∀ h0 : 0 < L.length, L[0]'h0 = a := by
          rintro _ a K rfl _; rfl
        exact h0_eq _ u₀ _ hus_eq _
      · rcases hWalk_end u₀ (arrows.length + 1) u₀ with hlen | hEnd
        · exfalso
          have hPath_nodup_us : (pathEdges (walkFrom u₀ (arrows.length + 1) u₀)).Nodup :=
            hPath_nodup hus_nodup
          have hSubperm : (pathEdges (walkFrom u₀ (arrows.length + 1) u₀)).Subperm arrows :=
            hPath_nodup_us.subperm hSub_path
          have hle := hSubperm.length_le
          have hplen : (pathEdges (walkFrom u₀ (arrows.length + 1) u₀)).length = arrows.length + 1 := by
            simp [pathEdges, hlen]
          omega
        · exact hEnd
    by_cases hHasSrc : ∃ e₀ ∈ arrows, ∀ e ∈ arrows, e.2 ≠ e₀.1
    · obtain ⟨e₀, he₀, hSrc⟩ := hHasSrc
      set us := walkFrom e₀.1 (arrows.length + 1) e₀.1
      obtain ⟨hlen2, hus_nodup, hv_not, hus0, he0_in, hSub_path, hEnd⟩ := hFromEdge e₀ he₀
      change 2 ≤ us.length at hlen2
      have hSink : ∀ e ∈ arrows, e.1 ≠ us[us.length - 1]'(by omega) := by
        rcases hEnd with h1 | h2
        · exact h1
        · exfalso; exact hSrc _ h2 rfl
      have hClosed : ∀ x y : R3 × R3,
          x ∈ pathEdges us →
          (x ∈ arrows ∧ y ∈ arrows ∧ (x.2 = y.1 ∨ y.2 = x.1)) →
          y ∈ pathEdges us := by
        intro x y hx ⟨_, hy_arr, hAdj⟩
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        have hi_lt : i.val + 1 < us.length := by omega
        rcases hAdj with hxy | hyx
        · dsimp only at hxy
          by_cases hlast : i.val + 1 = us.length - 1
          · exfalso
            have hEq : us[i.val + 1]'hi_lt = us[us.length - 1]'(by omega) := by simp [hlast]
            exact hSink y hy_arr (hxy.symm.trans hEq)
          · have hi2 : i.val + 1 < us.length - 1 := by omega
            let j : Fin (us.length - 1) := ⟨i.val + 1, hi2⟩
            have hj_mem : (us[j.val]'(by omega), us[j.val + 1]'(by omega)) ∈ pathEdges us :=
              List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
            have hj_arr : (us[j.val]'(by omega), us[j.val + 1]'(by omega)) ∈ arrows :=
              hSub_path _ hj_mem
            have hy_eq := hOutLe1 y hy_arr _ hj_arr hxy.symm
            rwa [hy_eq]
        · dsimp only at hyx
          by_cases hzero : i.val = 0
          · exfalso
            have hEq : us[i.val]'(by omega) = e₀.1 := by simpa [hzero] using hus0
            exact hSrc y hy_arr (hyx.trans hEq)
          · have hi0 : i.val - 1 < us.length - 1 := by omega
            let j : Fin (us.length - 1) := ⟨i.val - 1, hi0⟩
            have hj1 : j.val + 1 = i.val := by dsimp [j]; omega
            have hj_mem : (us[j.val]'(by omega), us[j.val + 1]'(by omega)) ∈ pathEdges us :=
              List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
            have hj_arr : (us[j.val]'(by omega), us[j.val + 1]'(by omega)) ∈ arrows :=
              hSub_path _ hj_mem
            have hsnd : y.2 = us[j.val + 1]'(by omega) := by simp [hyx, hj1]
            have hy_eq := hInLe1 y hy_arr _ hj_arr hsnd
            rwa [hy_eq]
      have hAll_in : ∀ e ∈ arrows, e ∈ pathEdges us := by
        intro e he
        have hRT := hConn e₀ he₀ e he
        clear he
        induction hRT with
        | refl => exact he0_in
        | tail _ hstep ih => exact hClosed _ _ ih hstep
      refine ⟨us, hus_nodup, hv_not, Or.inr ⟨hlen2, ?_⟩⟩
      exact (List.perm_ext_iff_of_nodup hNodup (hPath_nodup hus_nodup)).mpr
        (fun e => ⟨hAll_in e, hSub_path e⟩)
    · have hNoSrc : ∀ e₀ ∈ arrows, ∃ prev ∈ arrows, prev.2 = e₀.1 := by
        intro e₀ he₀
        by_contra hnone
        exact hHasSrc ⟨e₀, he₀, fun e he hEq => hnone ⟨e, he, hEq⟩⟩
      have hFst_nodup : (arrows.map Prod.fst).Nodup :=
        (List.nodup_map_iff_inj_on hNodup).mpr (fun a ha b hb h => hOutLe1 a ha b hb h)
      have hSnd_nodup : (arrows.map Prod.snd).Nodup :=
        (List.nodup_map_iff_inj_on hNodup).mpr (fun a ha b hb h => hInLe1 a ha b hb h)
      have hSub_fin : (arrows.map Prod.fst).toFinset ⊆ (arrows.map Prod.snd).toFinset := by
        intro u hu
        rcases List.mem_map.mp (List.mem_toFinset.mp hu) with ⟨e, he, rfl⟩
        obtain ⟨prev, hprev, hEq⟩ := hNoSrc e he
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨prev, hprev, hEq⟩)
      have hCard_eq : (arrows.map Prod.snd).toFinset.card ≤ (arrows.map Prod.fst).toFinset.card := by
        rw [List.toFinset_card_of_nodup hFst_nodup, List.toFinset_card_of_nodup hSnd_nodup,
          List.length_map, List.length_map]
      have hFin_eq : (arrows.map Prod.fst).toFinset = (arrows.map Prod.snd).toFinset :=
        Finset.eq_of_subset_of_card_le hSub_fin hCard_eq
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil arrows hNe
      set us := walkFrom e₀.1 (arrows.length + 1) e₀.1
      obtain ⟨hlen2, hus_nodup, hv_not, hus0, he0_in, hSub_path, hEnd⟩ := hFromEdge e₀ he₀
      change 2 ≤ us.length at hlen2
      change us[0]'(by omega) = e₀.1 at hus0
      have hClose_arr : (us[us.length - 1]'(by omega), e₀.1) ∈ arrows := by
        rcases hEnd with hSink | hCyc
        · exfalso
          let j_last : Fin (us.length - 1) := ⟨us.length - 2, by omega⟩
          have hj_mem : (us[j_last.val]'(by omega), us[j_last.val + 1]'(by omega)) ∈ pathEdges us :=
            List.mem_map.mpr ⟨j_last, List.mem_finRange j_last, rfl⟩
          have hj_arr : (us[j_last.val]'(by omega), us[j_last.val + 1]'(by omega)) ∈ arrows :=
            hSub_path _ hj_mem
          have hj1 : j_last.val + 1 = us.length - 1 := by dsimp [j_last]; omega
          have hIn_snd : us[us.length - 1]'(by omega) ∈ (arrows.map Prod.snd).toFinset := by
            refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hj_arr, ?_⟩)
            dsimp only
            simp [hj1]
          rw [← hFin_eq] at hIn_snd
          rcases List.mem_map.mp (List.mem_toFinset.mp hIn_snd) with ⟨e_next, he_next, hEq_fst⟩
          exact hSink e_next he_next hEq_fst
        · exact hCyc
      have hlen3 : 3 ≤ us.length := by
        by_contra hlt3
        have hlen_eq2 : us.length = 2 := by omega
        let j0 : Fin (us.length - 1) := ⟨0, by omega⟩
        have hj0_mem : (us[0]'(by omega), us[1]'(by omega)) ∈ pathEdges us :=
          List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩
        have hj0_arr : (us[0]'(by omega), us[1]'(by omega)) ∈ arrows := hSub_path _ hj0_mem
        have hClose' : (us[1]'(by omega), us[0]'(by omega)) ∈ arrows := by
          have h1 : us[us.length - 1]'(by omega) = us[1]'(by omega) := by
            have hidx : us.length - 1 = 1 := by omega
            simp [hidx]
          rw [← h1, hus0]
          exact hClose_arr
        exact hNoTwo _ hj0_arr hClose'
      have hSub_cyc : ∀ e ∈ cycEdges us, e ∈ arrows := by
        intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        by_cases hlt : i.val + 1 < us.length
        · have hmod : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt hlt
          let j : Fin (us.length - 1) := ⟨i.val, by omega⟩
          have hj_mem : (us[j.val]'(by omega), us[j.val + 1]'(by omega)) ∈ pathEdges us :=
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
          simpa [j, hmod] using hSub_path _ hj_mem
        · have hi_last : i.val = us.length - 1 := by omega
          have hmod : (i.val + 1) % us.length = 0 := by
            have h1 : i.val + 1 = us.length := by omega
            rw [h1, Nat.mod_self]
          have hf1 : us[i.val]'i.isLt = us[us.length - 1]'(by omega) := by simp [hi_last]
          have hf2 : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = e₀.1 := by
            rw [← hus0]
            simp [hmod]
          rw [hf1, hf2]
          exact hClose_arr
      have he0_cyc : e₀ ∈ cycEdges us := by
        change e₀ ∈ pathEdges us at he0_in
        rcases List.mem_map.mp he0_in with ⟨i, _, hi_eq⟩
        have hi_lt_sub : i.val < us.length - 1 := i.isLt
        let i' : Fin us.length := ⟨i.val, by omega⟩
        have hmod : (i'.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt (by dsimp [i']; omega)
        refine List.mem_map.mpr ⟨i', List.mem_finRange i', ?_⟩
        simpa [i', hmod] using hi_eq
      have hClosed_cyc : ∀ x y : R3 × R3,
          x ∈ cycEdges us →
          (x ∈ arrows ∧ y ∈ arrows ∧ (x.2 = y.1 ∨ y.2 = x.1)) →
          y ∈ cycEdges us := by
        intro x y hx ⟨_, hy_arr, hAdj⟩
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        have hk_pos : 0 < us.length := by omega
        rcases hAdj with hxy | hyx
        · dsimp only at hxy
          let j : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ hk_pos⟩
          have hj_mem : (us[j.val]'j.isLt, us[(j.val + 1) % us.length]'(Nat.mod_lt _ hk_pos)) ∈ cycEdges us :=
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
          have hj_arr := hSub_cyc _ hj_mem
          have hy_eq := hOutLe1 y hy_arr _ hj_arr hxy.symm
          rwa [hy_eq]
        · dsimp only at hyx
          let j : Fin us.length := ⟨(i.val + us.length - 1) % us.length, Nat.mod_lt _ hk_pos⟩
          have hj_next : (j.val + 1) % us.length = i.val := by
            dsimp [j]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum : i.val + us.length - 1 + 1 = i.val + us.length := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          have hj_mem : (us[j.val]'j.isLt, us[(j.val + 1) % us.length]'(Nat.mod_lt _ hk_pos)) ∈ cycEdges us :=
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
          have hj_arr := hSub_cyc _ hj_mem
          have hsnd : y.2 = us[(j.val + 1) % us.length]'(Nat.mod_lt _ hk_pos) := by
            simp [hyx, hj_next]
          have hy_eq := hInLe1 y hy_arr _ hj_arr hsnd
          rwa [hy_eq]
      have hAll_cyc : ∀ e ∈ arrows, e ∈ cycEdges us := by
        intro e he
        have hRT := hConn e₀ he₀ e he
        clear he
        induction hRT with
        | refl => exact he0_cyc
        | tail _ hstep ih => exact hClosed_cyc _ _ ih hstep
      refine ⟨us, hus_nodup, hv_not, Or.inl ⟨hlen3, ?_⟩⟩
      exact (List.perm_ext_iff_of_nodup hNodup (hCyc_nodup hus_nodup)).mpr
        (fun e => ⟨hAll_cyc e, hSub_cyc e⟩)

  
  obtain ⟨stars, hBundle⟩ :=
    active_arrangement_stars_simplicial_and_orientation hStar V_out O_sub σ_ori Φ_col
      R_box planes sigs_W sigs_mid c hσ_ori hCont_Φcol hMaps_Φcol hArr hc_Ioo hc_gen
  have hLinkAll :=
    slice_vertex_link_arrows_connected_deg_le_one V_out O_sub σ_ori β_out β_in Φ_col
      R_box planes sigs_W sigs_mid c stars hσ_ori
      hCont_βout hInj_βout hMaps_βout hCont_βin hInj_βin hMaps_βin
      hCont_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
      hArr hc_Ioo hc_gen hBundle
  let ch := pullbackSignChamber R_box planes
  let K_all := starsTriList stars
  rcases hBundle with ⟨_, hAct_iff, hStars_prop, hCarrier, hNodup_K,
    hNodup_E, hNonCol, hSimp, _, _, _, hMidEdge⟩
  rcases hArr with ⟨_, _, _, _, _, hMid_sub_W, _, _, _, hCh_props⟩

  refine ⟨K_all, ?_, hCarrier, ?_, ?_, ?_⟩
  · 
    refine ⟨hNodup_K, hNodup_E, hNonCol, hSimp, ?_⟩
    intro v hv
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hLinkAll v hv
    exact hValidFanOfDegLe1 (annLinkArrows K_all v) v h1 h2 h3 h4 h5 h6 h7 h8
  · 
    refine collar_slice_radial_and_bdry_carrier_eq V_out O_sub β_out β_in Φ_col c K_all
      hCont_βout hInj_βout hMaps_βout hCont_βin hInj_βin hMaps_βin
      hCont_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol hc_Ioo hCarrier ?_
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨s, hs, ht_s⟩
    rcases List.mem_map.mp ht_s with ⟨j, _, rfl⟩
    have hs_fst : s.1 ∈ stars.map Prod.fst := List.mem_map_of_mem hs
    have hs_mid : s.1 ∈ sigs_mid := (hAct_iff s.1).mp hs_fst |>.1
    have hs_W : s.1 ∈ sigs_W := hMid_sub_W s.1 hs_mid
    obtain ⟨_, A, _, _, hStar_s⟩ := hStars_prop s hs
    rcases hStar_s with ⟨hk3, _, hb_int, _, _, hPH_eq, _, _, _, _, _, _, _⟩
    obtain ⟨_, ⟨r_aff, hr_aff⟩, _, _, hMid_int⟩ := hCh_props s.1 hs_W
    have hSub_cell : annTriSet
        (s.2.1, s.2.2[j.val]'j.isLt,
         s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
        polyCellSet (ch s.1) := by
      intro y hy
      have hy_carr : y ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := ⟨_, ht_s, hy⟩
      rw [← hPH_eq] at hy_carr
      exact hy_carr.1
    have hb_bounds := (hMid_int hs_mid).1 s.2.1 hb_int
    let k := s.2.2.length
    have hk_pos : 0 < k := by omega
    let j_prev : Fin k := ⟨(j.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
    have hj_prev_next : (j_prev.val + 1) % k = j.val := by
      dsimp [j_prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : j.val + k - 1 + 1 = j.val + k := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    let t_prev : AnnTri3 :=
      (s.2.1, s.2.2[j_prev.val]'j_prev.isLt,
       s.2.2[(j_prev.val + 1) % k]'(Nat.mod_lt _ hk_pos))
    have ht_prev_K : t_prev ∈ K_all :=
      List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨j_prev, List.mem_finRange j_prev, rfl⟩⟩
    have hEdge_in1 : (s.2.2[j.val]'j.isLt, s.2.1) ∈ annDirEdges K_all := by
      have hmem : (t_prev.2.2, t_prev.1) ∈ annDirEdges K_all :=
        List.mem_flatMap.mpr ⟨t_prev, ht_prev_K, by simp⟩
      have hEq : (t_prev.2.2, t_prev.1) = (s.2.2[j.val]'j.isLt, s.2.1) := by
        dsimp [t_prev]
        simp [hj_prev_next]
      rwa [← hEq]
    let j_next : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
    let t_next : AnnTri3 :=
      (s.2.1, s.2.2[j_next.val]'j_next.isLt,
       s.2.2[(j_next.val + 1) % k]'(Nat.mod_lt _ hk_pos))
    have ht_next_K : t_next ∈ K_all :=
      List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨j_next, List.mem_finRange j_next, rfl⟩⟩
    have hEdge_in2 : (s.2.1, s.2.2[(j.val + 1) % k]'(Nat.mod_lt _ hk_pos)) ∈ annDirEdges K_all := by
      have hmem : (t_next.1, t_next.2.1) ∈ annDirEdges K_all :=
        List.mem_flatMap.mpr ⟨t_next, ht_next_K, by simp⟩
      exact hmem
    exact ⟨⟨r_aff, hr_aff.mono hSub_cell⟩, hb_bounds.1, hb_bounds.2.1,
      hEdge_in1, hEdge_in2, hMidEdge s hs j⟩
  · 
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨s, hs, ht_s⟩
    obtain ⟨_, A, hEqOn_A, _, hStar_s⟩ := hStars_prop s hs
    have hPH_eq := hStar_s.2.2.2.2.2.1
    refine ⟨A, hEqOn_A.mono ?_⟩
    intro y hy
    have hy_carr : y ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := ⟨t, ht_s, hy⟩
    rw [← hPH_eq] at hy_carr
    exact hy_carr.1
  · 
    intro t ht hColTri
    rcases List.mem_flatMap.mp ht with ⟨s, hs, ht_s⟩
    obtain ⟨_, A, hEqOn_A, hDetImp_A, hStar_s⟩ := hStars_prop s hs
    rcases hStar_s with ⟨_, _, hb_int, _, _, hPH_eq, _, _, _, _, _, hStar_det, _⟩
    rcases List.mem_map.mp ht_s with ⟨j, _, ht_eq⟩
    have ht1_eq : t.1 = s.2.1 := congrArg Prod.fst ht_eq.symm
    have hSub_PH : annTriSet t ⊆
        {y : R3 | y ∈ polyCellSet (ch s.1) ∧ inner ℝ (gradCoord1 A.linear) y = c - (A 0) 1} := by
      intro y hy
      have hy_carr : y ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := ⟨t, ht_s, hy⟩
      rwa [← hPH_eq] at hy_carr
    have ht1_tri : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (Set.mem_insert _ _)
    have ht21_tri : t.2.1 ∈ annTriSet t :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have ht22_tri : t.2.2 ∈ annTriSet t :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have ht1_int : t.1 ∈ interior (polyCellSet (ch s.1)) := ht1_eq ▸ hb_int
    have hDetA_pos : 0 < σ_ori * LinearMap.det A.linear := by
      apply hDetImp_A
      refine ⟨t.1, ht1_int, ?_⟩
      rcases hColTri with hOut | hIn
      · left; linarith [hOut t.1 ht1_tri]
      · right; linarith [hIn t.1 ht1_tri]
    have hVertexEq : ∀ w ∈ annTriSet t, Φ_col w = A w ∧ (A w) 1 = c := by
      intro w hw
      have hw_PH := hSub_PH hw
      refine ⟨hEqOn_A hw_PH.1, ?_⟩
      have hinner := hw_PH.2
      rw [hGrad_inner A.linear w] at hinner
      have hsub := congrArg (fun v : R3 => v 1) (hAff_sub A w 0)
      simp only [sub_zero] at hsub
      change (A w) 1 - (A 0) 1 = (A.linear w) 1 at hsub
      linarith
    obtain ⟨hΦ1, hA1⟩ := hVertexEq t.1 ht1_tri
    obtain ⟨hΦ21, hA21⟩ := hVertexEq t.2.1 ht21_tri
    obtain ⟨hΦ22, hA22⟩ := hVertexEq t.2.2 ht22_tri
    rw [hΦ1, hΦ21, hΦ22]
    exact hCollarDet2 A t hDetA_pos ⟨hA1, hA21, hA22⟩ (hStar_det t ht_s)


theorem oriented_surf_component_extraction_and_winding_span (V_out O_sub : Set R3)
    (β_out β_in Φ_col : R3 → R3)
    (c : ℝ)
    (K_all : List AnnTri3)
    (hCont_βout : ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hCont_βin : ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hSurf_all : IsOrientedTriSurf2 K_all)
    (hCarrier_all : annSurfCarrier K_all =
      {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c})
    (hBdry_all : annBdryCarrier K_all =
      (β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
      (β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}))
    (hAff_all : ∀ t ∈ K_all, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t))
    (hColDet_all : ∀ t ∈ K_all,
      ((∀ y ∈ annTriSet t, 57 / 128 ≤ plTorusDist (Φ_col y)) ∨
       (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ 39 / 128)) →
      0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
          ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0)) :
    ∃ K₀ : List AnnTri3,
      IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K₀ :=
by
  classical
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc_Ioo.1, hc_Ioo.2⟩
  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    simp [BraidClosure.mkR3]

  have hEastPt : ∀ (r z : ℝ), 0 ≤ r → |z| ≤ r →
      let u := BraidClosure.mkR3 (2 + r) c z
      u 0 = 2 + r ∧ u 1 = c ∧ u 2 = z ∧ plTorusDist u = r := by
    intro r z hr hz
    dsimp only
    set u := BraidClosure.mkR3 (2 + r) c z
    obtain ⟨hu0, hu1, hu2⟩ := hMkR3 (2 + r) c z
    have h_abs0 : |u 0| = 2 + r := by rw [hu0]; exact abs_of_nonneg (by linarith)
    have h_max01 : max (|u 0|) (|u 1|) = 2 + r := by
      rw [h_abs0, hu1]
      exact max_eq_left (by linarith)
    have h_dist : plTorusDist u = r := by
      unfold plTorusDist
      rw [h_max01, hu2, show (2 + r) - 2 = r by ring, abs_of_nonneg hr]
      exact max_eq_left hz
    exact ⟨hu0, hu1, hu2, h_dist⟩

  have hSlicePreconn : ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
      IsPreconnected {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    have hConvLo : ∀ {α β a d₁ d₂ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ d₁ → a ≤ d₂ →
        a ≤ α * d₁ + β * d₂ := by
      intro α β a d₁ d₂ hα hβ hαβ hd₁ hd₂
      calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ ≤ α * d₁ + β * d₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
    have hConvHi : ∀ {α β b d₁ d₂ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → d₁ ≤ b → d₂ ≤ b →
        α * d₁ + β * d₂ ≤ b := by
      intro α β b d₁ d₂ hα hβ hαβ hd₁ hd₂
      calc α * d₁ + β * d₂
          ≤ α * b + β * b :=
            add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
    have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
        Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
      rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
      rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
      exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
        hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
        hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩
    let B_E : Set R3 := {x | 2 + r₁ ≤ x 0 ∧ x 0 ≤ 2 + r₂ ∧ c ≤ x 1 ∧ x 1 ≤ c ∧ -r₂ ≤ x 2 ∧ x 2 ≤ r₂}
    let B_N : Set R3 := {x | 2 - r₂ ≤ x 0 ∧ x 0 ≤ 2 + r₂ ∧ c ≤ x 1 ∧ x 1 ≤ c ∧ r₁ ≤ x 2 ∧ x 2 ≤ r₂}
    let B_W : Set R3 := {x | 2 - r₂ ≤ x 0 ∧ x 0 ≤ 2 - r₁ ∧ c ≤ x 1 ∧ x 1 ≤ c ∧ -r₂ ≤ x 2 ∧ x 2 ≤ r₂}
    let B_S : Set R3 := {x | 2 - r₂ ≤ x 0 ∧ x 0 ≤ 2 + r₂ ∧ c ≤ x 1 ∧ x 1 ≤ c ∧ -r₂ ≤ x 2 ∧ x 2 ≤ -r₁}
    have hPE : IsPreconnected B_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected B_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected B_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected B_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (B_E ∪ B_N) := by
      refine hPE.union (BraidClosure.mkR3 (2 + r₂) c r₂) ?_ ?_ hPN
      · dsimp [B_E]; rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]
        exact ⟨by linarith, le_rfl, le_rfl, le_rfl, by linarith, le_rfl⟩
      · dsimp [B_N]; rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]
        exact ⟨by linarith, le_rfl, le_rfl, le_rfl, hr₁₂, le_rfl⟩
    have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) := by
      refine hEN.union (BraidClosure.mkR3 (2 - r₂) c r₂) ?_ ?_ hPW
      · right; dsimp [B_N]; rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]
        exact ⟨le_rfl, by linarith, le_rfl, le_rfl, hr₁₂, le_rfl⟩
      · dsimp [B_W]; rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]
        exact ⟨le_rfl, by linarith, le_rfl, le_rfl, by linarith, le_rfl⟩
    have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      refine hENW.union (BraidClosure.mkR3 (2 - r₂) c (-r₂)) ?_ ?_ hPS
      · right; dsimp [B_W]; rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]
        exact ⟨le_rfl, by linarith, le_rfl, le_rfl, le_rfl, by linarith⟩
      · dsimp [B_S]; rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]
        exact ⟨le_rfl, by linarith, le_rfl, le_rfl, le_rfl, by linarith⟩
    have hEqBoxes : {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} =
        (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext x
      simp only [plTorusShell, plTorusDist, B_E, B_N, B_W, B_S, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hx0_nn, hx1⟩
        have h_rad_hi : |max (|x 0|) (|x 1|) - 2| ≤ r₂ := le_trans (le_max_left _ _) hhi
        have h_z_hi : |x 2| ≤ r₂ := le_trans (le_max_right _ _) hhi
        have hm_lo : 3 / 2 ≤ max (|x 0|) (|x 1|) := by linarith [(abs_le.mp h_rad_hi).1]
        have hx0_ge : 3 / 2 ≤ |x 0| := by
          rcases le_max_iff.mp hm_lo with h0 | h1
          · exact h0
          · exfalso; rw [hx1] at h1; linarith
        have h_max_eq : max (|x 0|) (|x 1|) = x 0 := by
          rw [max_eq_left (by rw [hx1]; linarith), abs_of_nonneg hx0_nn]
        rw [h_max_eq] at hlo h_rad_hi
        rcases abs_le.mp h_rad_hi with ⟨hx0_lo, hx0_hi⟩
        rcases abs_le.mp h_z_hi with ⟨hx2_lo, hx2_hi⟩
        have hx0_a : 2 - r₂ ≤ x 0 := by linarith
        have hx0_b : x 0 ≤ 2 + r₂ := by linarith
        have hc_le : c ≤ x 1 ∧ x 1 ≤ c := ⟨by linarith, by linarith⟩
        rcases le_max_iff.mp hlo with h_x | h_z
        · rcases le_abs.mp h_x with hp | hn
          · left; left; left; exact ⟨by linarith, hx0_b, hc_le.1, hc_le.2, hx2_lo, hx2_hi⟩
          · left; right; exact ⟨hx0_a, by linarith, hc_le.1, hc_le.2, hx2_lo, hx2_hi⟩
        · rcases le_abs.mp h_z with hp | hn
          · left; left; right; exact ⟨hx0_a, hx0_b, hc_le.1, hc_le.2, hp, hx2_hi⟩
          · right; exact ⟨hx0_a, hx0_b, hc_le.1, hc_le.2, hx2_lo, by linarith⟩
      · intro hx
        have hBounds : 2 - r₂ ≤ x 0 ∧ x 0 ≤ 2 + r₂ ∧ x 1 = c ∧
            |x 2| ≤ r₂ ∧ r₁ ≤ max (|x 0 - 2|) (|x 2|) := by
          rcases hx with ((hE | hN) | hW) | hS
          · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨by linarith, h0b, le_antisymm h1b h1a, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [le_abs_self (x 0 - 2)]) (le_max_left _ _)⟩
          · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_antisymm h1b h1a, abs_le.mpr ⟨by linarith, h2b⟩,
              le_trans (by linarith [le_abs_self (x 2)]) (le_max_right _ _)⟩
          · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, by linarith, le_antisymm h1b h1a, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [neg_le_abs (x 0 - 2)]) (le_max_left _ _)⟩
          · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_antisymm h1b h1a, abs_le.mpr ⟨h2a, by linarith⟩,
              le_trans (by linarith [neg_le_abs (x 2)]) (le_max_right _ _)⟩
        rcases hBounds with ⟨hx0_lo, hx0_hi, hx1, hx2_abs, hlo_dist⟩
        have hx0_nn : 0 ≤ x 0 := by linarith
        have h_max_eq : max (|x 0|) (|x 1|) = x 0 := by
          rw [abs_of_nonneg hx0_nn, hx1]
          exact max_eq_left (by linarith)
        rw [h_max_eq]
        exact ⟨⟨hlo_dist, max_le (abs_le.mpr ⟨by linarith, by linarith⟩) hx2_abs⟩, hx0_nn, hx1⟩
    rw [hEqBoxes]
    exact hENWS

  have hInvOut_strict : ∀ y ∈ V_out \ O_sub, 7 / 16 < plTorusDist (Φ_col y) →
      β_out (Φ_col y) = y := by
    intro y hyW hgt
    have hy_not_in : y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      rintro ⟨v, ⟨hv_sh, hv_lt⟩, rfl⟩
      rw [hInv_βin v hv_sh] at hgt
      linarith
    have hy_in_out : y ∈ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      by_contra hnot
      have hmid := hMid_Φcol y hyW hnot hy_not_in
      have hle : plTorusDist (Φ_col y) ≤ 7 / 16 := hmid.2
      linarith
    rcases hy_in_out with ⟨u, ⟨hu_sh, _⟩, rfl⟩
    rw [hInv_βout u hu_sh]

  have hInvIn_strict : ∀ y ∈ V_out \ O_sub, plTorusDist (Φ_col y) < 5 / 16 →
      β_in (Φ_col y) = y := by
    intro y hyW hlt
    have hy_not_out : y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      rintro ⟨u, ⟨hu_sh, hu_gt⟩, rfl⟩
      rw [hInv_βout u hu_sh] at hlt
      linarith
    have hy_in_in : y ∈ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      by_contra hnot
      have hmid := hMid_Φcol y hyW hy_not_out hnot
      have hge : 5 / 16 ≤ plTorusDist (Φ_col y) := hmid.1
      linarith
    rcases hy_in_in with ⟨v, ⟨hv_sh, _⟩, rfl⟩
    rw [hInv_βin v hv_sh]

  
  let C_out : Set R3 := β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}
  let C_in : Set R3 := β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}
  let triVerts : AnnTri3 → Set R3 := fun t => ({t.1, t.2.1, t.2.2} : Set R3)

  have hEdgeVerts : ∀ {t : AnnTri3} {e : R3 × R3},
      e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      e.1 ∈ triVerts t ∧ e.2 ∈ triVerts t := by
    intro t e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [triVerts]

  have hEdgeSegSub : ∀ {t : AnnTri3} {e : R3 × R3},
      e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      segment ℝ e.1 e.2 ⊆ annTriSet t := by
    intro t e he
    obtain ⟨h1, h2⟩ := hEdgeVerts he
    exact (convex_convexHull ℝ (triVerts t)).segment_subset
      (subset_convexHull ℝ (triVerts t) h1) (subset_convexHull ℝ (triVerts t) h2)

  have hBdrySubSurf : ∀ L : List AnnTri3, annBdryCarrier L ⊆ annSurfCarrier L := by
    rintro L y ⟨e, he_bdry, hy_seg⟩
    have he_dir : e ∈ annDirEdges L := List.mem_of_mem_filter he_bdry
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht, he_t⟩
    exact ⟨t, ht, hEdgeSegSub he_t hy_seg⟩

  let u_base : R3 := BraidClosure.mkR3 (2 + 29 / 64) c 0
  have hu_base_props := hEastPt (29 / 64) 0 (by norm_num) (by norm_num)
  have hu_base_mem : u_base ∈ {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    refine ⟨hu_base_props.2.2.2, ?_, hu_base_props.2.1⟩
    rw [hu_base_props.1]; norm_num
  let y_base : R3 := β_out u_base
  have hy_base_Cout : y_base ∈ C_out := Set.mem_image_of_mem β_out hu_base_mem
  have hy_base_bdry : y_base ∈ annBdryCarrier K_all := by
    rw [hBdry_all]; exact Or.inl hy_base_Cout
  obtain ⟨t₀, ht₀_all, hy_base_t₀⟩ := hBdrySubSurf K_all hy_base_bdry

  
  have hVertSplit : ∀ (K_in : List AnnTri3) (t_seed : AnnTri3),
      IsOrientedTriSurf2 K_in → t_seed ∈ K_in →
      ∃ K₀ K_rest : List AnnTri3,
        t_seed ∈ K₀ ∧
        (∀ t ∈ K₀, t ∈ K_in) ∧
        IsOrientedTriSurf2 K₀ ∧
        IsPreconnected (annSurfCarrier K₀) ∧
        IsClosed (annSurfCarrier K₀) ∧
        IsClosed (annSurfCarrier K_rest) ∧
        Disjoint (annSurfCarrier K₀) (annSurfCarrier K_rest) ∧
        annSurfCarrier K_in = annSurfCarrier K₀ ∪ annSurfCarrier K_rest ∧
        annBdryCarrier K₀ = annBdryCarrier K_in ∩ annSurfCarrier K₀ := by
    clear * - hEdgeVerts hEdgeSegSub hBdrySubSurf
    intro K_in t_seed hSurf_in ht_seed_in
    let R : AnnTri3 → AnnTri3 → Prop :=
      fun t₁ t₂ => t₁ ∈ K_in ∧ t₂ ∈ K_in ∧ (triVerts t₁ ∩ triVerts t₂).Nonempty
    let p₀ : AnnTri3 → Bool := fun t => decide (Relation.ReflTransGen R t_seed t)
    let K₀ : List AnnTri3 := K_in.filter p₀
    let K_rest : List AnnTri3 := K_in.filter (fun t => !p₀ t)
    have ht₀_K₀ : t_seed ∈ K₀ :=
      List.mem_filter.mpr ⟨ht_seed_in, decide_eq_true Relation.ReflTransGen.refl⟩
    have hSub_K₀ : ∀ t ∈ K₀, t ∈ K_in := fun _ ht => (List.mem_filter.mp ht).1
    have hSub_Krest : ∀ t ∈ K_rest, t ∈ K_in := fun _ ht => (List.mem_filter.mp ht).1
    have hMemSplit : ∀ t ∈ K_in, t ∈ K₀ ∨ t ∈ K_rest := by
      intro t ht
      cases hp : p₀ t
      · exact Or.inr (List.mem_filter.mpr ⟨ht, by rw [hp]; rfl⟩)
      · exact Or.inl (List.mem_filter.mpr ⟨ht, hp⟩)
    have hNoShare : ∀ t₁ ∈ K₀, ∀ t₂ ∈ K_rest, Disjoint (triVerts t₁) (triVerts t₂) := by
      intro t₁ ht₁ t₂ ht₂
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      have ⟨ht₁_all, hp₁⟩ := List.mem_filter.mp ht₁
      have ⟨ht₂_all, hp₂⟩ := List.mem_filter.mp ht₂
      have hRT₁ : Relation.ReflTransGen R t_seed t₁ := of_decide_eq_true hp₁
      have hRT₂ : Relation.ReflTransGen R t_seed t₂ :=
        Relation.ReflTransGen.tail hRT₁ ⟨ht₁_all, ht₂_all, ⟨v, hv₁, hv₂⟩⟩
      have hp₂_true : p₀ t₂ = true := decide_eq_true hRT₂
      rw [hp₂_true] at hp₂
      exact Bool.noConfusion hp₂
    have hFilterFilterMap : ∀ {α β : Type} (L : List α) (p : α → Bool) (f : α → Option β),
        (∀ x ∈ L, p x = false → f x = none) →
        (L.filter p).filterMap f = L.filterMap f := by
      intro α β L p f hNone
      induction L with
      | nil => rfl
      | cons x xs ih =>
        have ih' := ih (fun y hy => hNone y (List.mem_cons_of_mem x hy))
        cases hx : p x
        · dsimp only [List.filter, List.filterMap]
          rw [hx, hNone x List.mem_cons_self hx]
          exact ih'
        · simp only [List.filter_cons_of_pos hx, List.filterMap_cons]
          cases f x <;> simp only [ih']
    have hSurf₀ : IsOrientedTriSurf2 K₀ := by
      refine ⟨hSurf_in.1.filter p₀, ?_, ?_, ?_, ?_⟩
      · exact hSurf_in.2.1.sublist ((List.filter_sublist).flatMap _)
      · exact fun t ht => hSurf_in.2.2.1 t (hSub_K₀ t ht)
      · exact fun t₁ ht₁ t₂ ht₂ => hSurf_in.2.2.2.1 t₁ (hSub_K₀ t₁ ht₁) t₂ (hSub_K₀ t₂ ht₂)
      · intro v hv
        have hv_flat : v ∈ K₀.flatMap (fun t => [t.1, t.2.1, t.2.2]) := by
          unfold annSurfVerts at hv
          exact (@List.mem_dedup R3 (Classical.decEq R3) _ _).mp hv
        rcases List.mem_flatMap.mp hv_flat with ⟨t₁, ht₁_K₀, hv_t₁_list⟩
        have hv_t₁ : v ∈ triVerts t₁ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t₁_list
          simpa only [triVerts, Set.mem_insert_iff, Set.mem_singleton_iff] using hv_t₁_list
        have hv_all : v ∈ annSurfVerts K_in := by
          unfold annSurfVerts
          exact (@List.mem_dedup R3 (Classical.decEq R3) _ _).mpr
            (List.mem_flatMap.mpr ⟨t₁, hSub_K₀ t₁ ht₁_K₀, hv_t₁_list⟩)
        have hArrowsEq : annLinkArrows K₀ v = annLinkArrows K_in v := by
          unfold annLinkArrows
          dsimp only [K₀]
          refine hFilterFilterMap K_in p₀ _ (fun t ht_all hp_false => ?_)
          have ht_rest : t ∈ K_rest := List.mem_filter.mpr ⟨ht_all, by rw [hp_false]; rfl⟩
          have hv_not_t : v ∉ triVerts t :=
            Set.disjoint_left.mp (hNoShare t₁ ht₁_K₀ t ht_rest) hv_t₁
          have hv1 : v ≠ t.1 := fun h => hv_not_t (h ▸ Set.mem_insert _ _)
          have hv2 : v ≠ t.2.1 := fun h =>
            hv_not_t (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          have hv3 : v ≠ t.2.2 := fun h =>
            hv_not_t (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          split_ifs with c1 c2 c3
          · exact absurd (@of_decide_eq_true _ (Classical.propDecidable _) c1) hv1
          · exact absurd (@of_decide_eq_true _ (Classical.propDecidable _) c2) hv2
          · exact absurd (@of_decide_eq_true _ (Classical.propDecidable _) c3) hv3
          · rfl
        rw [hArrowsEq]
        exact hSurf_in.2.2.2.2 v hv_all
    have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
      intro L
      induction L with
      | nil =>
        have hEmp : annSurfCarrier [] = ∅ := by
          ext y; simp only [annSurfCarrier, List.not_mem_nil, false_and, exists_false,
            Set.mem_setOf_eq, Set.mem_empty_iff_false]
        rw [hEmp]; exact isClosed_empty
      | cons t ts ih =>
        have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y
          simp only [annSurfCarrier, List.mem_cons, Set.mem_setOf_eq, Set.mem_union]
          exact ⟨fun ⟨t', h, hy⟩ => h.elim (fun e => Or.inl (e ▸ hy)) (fun m => Or.inr ⟨t', m, hy⟩),
            fun h => h.elim (fun hy => ⟨t, Or.inl rfl, hy⟩) (fun ⟨t', m, hy⟩ => ⟨t', Or.inr m, hy⟩)⟩
        have hComp_t : IsCompact (annTriSet t) :=
          Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({t.1, t.2.1, t.2.2} : Set R3))
        rw [hCons]
        exact hComp_t.isClosed.union ih
    have hUnion_car : annSurfCarrier K_in = annSurfCarrier K₀ ∪ annSurfCarrier K_rest := by
      ext y
      simp only [annSurfCarrier, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨t, ht, hy⟩
        rcases hMemSplit t ht with h0 | hr
        · exact Or.inl ⟨t, h0, hy⟩
        · exact Or.inr ⟨t, hr, hy⟩
      · rintro (⟨t, ht, hy⟩ | ⟨t, ht, hy⟩)
        · exact ⟨t, hSub_K₀ t ht, hy⟩
        · exact ⟨t, hSub_Krest t ht, hy⟩
    have hDisj_car : Disjoint (annSurfCarrier K₀) (annSurfCarrier K_rest) := by
      rw [Set.disjoint_left]
      rintro y ⟨t₁, ht₁, hy₁⟩ ⟨t₂, ht₂, hy₂⟩
      have hInter : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁, hy₂⟩
      rw [hSurf_in.2.2.2.1 t₁ (hSub_K₀ t₁ ht₁) t₂ (hSub_Krest t₂ ht₂)] at hInter
      have hEmp : triVerts t₁ ∩ triVerts t₂ = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (hNoShare t₁ ht₁ t₂ ht₂)
      change y ∈ convexHull ℝ (triVerts t₁ ∩ triVerts t₂) at hInter
      rw [hEmp, convexHull_empty] at hInter
      exact hInter
    have hPre₀ : IsPreconnected (annSurfCarrier K₀) := by
      intro U V hOpenU hOpenV hSubUV hNeU hNeV
      by_contra hDisjUV
      rw [Set.not_nonempty_iff_eq_empty] at hDisjUV
      have hTriDichot : ∀ t ∈ K₀, annTriSet t ⊆ U ∨ annTriSet t ⊆ V := by
        intro t ht
        have hTriSub : annTriSet t ⊆ U ∪ V := fun y hy => hSubUV ⟨t, ht, hy⟩
        by_cases htU : (annTriSet t ∩ U).Nonempty
        · left
          intro y hy
          by_contra hy_notU
          have hyV : y ∈ V := by
            rcases hTriSub hy with hU | hV
            · exact absurd hU hy_notU
            · exact hV
          obtain ⟨w, hw_tri, hw_UV⟩ :=
            (convex_convexHull ℝ (triVerts t)).isPreconnected U V hOpenU hOpenV
              hTriSub htU ⟨y, hy, hyV⟩
          have hw_mem : w ∈ annSurfCarrier K₀ ∩ (U ∩ V) := ⟨⟨t, ht, hw_tri⟩, hw_UV⟩
          rw [hDisjUV] at hw_mem
          exact hw_mem
        · right
          intro y hy
          rcases hTriSub hy with hU | hV
          · exact absurd ⟨y, hy, hU⟩ htU
          · exact hV
      have hPropChain : ∀ (A B : Set R3),
          annSurfCarrier K₀ ∩ (A ∩ B) = ∅ →
          (∀ t ∈ K₀, annTriSet t ⊆ A ∨ annTriSet t ⊆ B) →
          annTriSet t_seed ⊆ A →
          ∀ t, Relation.ReflTransGen R t_seed t → t ∈ K_in → annTriSet t ⊆ A := by
        intro A B hAB_emp hDich ht₀A t hRT
        induction hRT with
        | refl => intro _; exact ht₀A
        | tail h_prev hR ih =>
          intro hc_all
          rcases hR with ⟨hb_all, _, ⟨v, hv_b, hv_c⟩⟩
          have hbA : annTriSet _ ⊆ A := ih hb_all
          have hc_K₀ : _ ∈ K₀ :=
            List.mem_filter.mpr ⟨hc_all,
              decide_eq_true (Relation.ReflTransGen.tail h_prev ⟨hb_all, hc_all, ⟨v, hv_b, hv_c⟩⟩)⟩
          rcases hDich _ hc_K₀ with hcA | hcB
          · exact hcA
          · exfalso
            have hv_in_b : v ∈ annTriSet _ := subset_convexHull ℝ _ hv_b
            have hv_in_c : v ∈ annTriSet _ := subset_convexHull ℝ _ hv_c
            have hv_mem : v ∈ annSurfCarrier K₀ ∩ (A ∩ B) :=
              ⟨⟨_, hc_K₀, hv_in_c⟩, hbA hv_in_b, hcB hv_in_c⟩
            rw [hAB_emp] at hv_mem
            exact hv_mem
      rcases hTriDichot t_seed ht₀_K₀ with ht₀U | ht₀V
      · rcases hNeV with ⟨z, ⟨t, ht_K₀, hz_t⟩, hzV⟩
        have htU : annTriSet t ⊆ U :=
          hPropChain U V hDisjUV hTriDichot ht₀U t
            (of_decide_eq_true (List.mem_filter.mp ht_K₀).2) (hSub_K₀ t ht_K₀)
        have hz_mem : z ∈ annSurfCarrier K₀ ∩ (U ∩ V) := ⟨⟨t, ht_K₀, hz_t⟩, htU hz_t, hzV⟩
        rw [hDisjUV] at hz_mem
        exact hz_mem
      · have hDisjVU : annSurfCarrier K₀ ∩ (V ∩ U) = ∅ := by
          rw [Set.inter_comm V U]; exact hDisjUV
        have hDichVU : ∀ t ∈ K₀, annTriSet t ⊆ V ∨ annTriSet t ⊆ U :=
          fun t ht => (hTriDichot t ht).symm
        rcases hNeU with ⟨z, ⟨t, ht_K₀, hz_t⟩, hzU⟩
        have htV : annTriSet t ⊆ V :=
          hPropChain V U hDisjVU hDichVU ht₀V t
            (of_decide_eq_true (List.mem_filter.mp ht_K₀).2) (hSub_K₀ t ht_K₀)
        have hz_mem : z ∈ annSurfCarrier K₀ ∩ (U ∩ V) := ⟨⟨t, ht_K₀, hz_t⟩, hzU, htV hz_t⟩
        rw [hDisjUV] at hz_mem
        exact hz_mem
    have hBdryEdge_iff : ∀ e : R3 × R3,
        e ∈ annBdryEdges K₀ ↔ e ∈ annDirEdges K₀ ∧ e ∈ annBdryEdges K_in := by
      intro e
      simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨he_K₀, hrev_not_K₀⟩
        have he_all : e ∈ annDirEdges K_in := by
          rcases List.mem_flatMap.mp he_K₀ with ⟨t, ht, he_t⟩
          exact List.mem_flatMap.mpr ⟨t, hSub_K₀ t ht, he_t⟩
        refine ⟨he_K₀, he_all, ?_⟩
        intro hrev_all
        rcases List.mem_flatMap.mp he_K₀ with ⟨t₁, ht₁_K₀, he_t₁⟩
        rcases List.mem_flatMap.mp hrev_all with ⟨t₂, ht₂_all, hrev_t₂⟩
        have he1_t₁ : e.1 ∈ triVerts t₁ := (hEdgeVerts he_t₁).1
        have he1_t₂ : e.1 ∈ triVerts t₂ := (hEdgeVerts hrev_t₂).2
        rcases hMemSplit t₂ ht₂_all with ht₂_K₀ | ht₂_rest
        · exact hrev_not_K₀ (List.mem_flatMap.mpr ⟨t₂, ht₂_K₀, hrev_t₂⟩)
        · exact Set.disjoint_left.mp (hNoShare t₁ ht₁_K₀ t₂ ht₂_rest) he1_t₁ he1_t₂
      · rintro ⟨he_K₀, _, hrev_not_all⟩
        refine ⟨he_K₀, fun hrev_K₀ => hrev_not_all ?_⟩
        rcases List.mem_flatMap.mp hrev_K₀ with ⟨t, ht, hrev_t⟩
        exact List.mem_flatMap.mpr ⟨t, hSub_K₀ t ht, hrev_t⟩
    have hBdry_K₀ : annBdryCarrier K₀ = annBdryCarrier K_in ∩ annSurfCarrier K₀ := by
      ext y
      constructor
      · intro hy
        have hy_K₀ : y ∈ annSurfCarrier K₀ := hBdrySubSurf K₀ hy
        rcases hy with ⟨e, he_bdry₀, hy_seg⟩
        exact ⟨⟨e, (hBdryEdge_iff e).mp he_bdry₀ |>.2, hy_seg⟩, hy_K₀⟩
      · rintro ⟨⟨e, he_bdry_all, hy_seg⟩, hy_K₀⟩
        have he_dir_all : e ∈ annDirEdges K_in := List.mem_of_mem_filter he_bdry_all
        rcases List.mem_flatMap.mp he_dir_all with ⟨t, ht_all, he_t⟩
        have hy_t : y ∈ annTriSet t := hEdgeSegSub he_t hy_seg
        rcases hMemSplit t ht_all with ht_K₀ | ht_rest
        · have he_dir₀ : e ∈ annDirEdges K₀ := List.mem_flatMap.mpr ⟨t, ht_K₀, he_t⟩
          exact ⟨e, (hBdryEdge_iff e).mpr ⟨he_dir₀, he_bdry_all⟩, hy_seg⟩
        · exfalso
          exact Set.disjoint_left.mp hDisj_car hy_K₀ ⟨t, ht_rest, hy_t⟩
    exact ⟨K₀, K_rest, ht₀_K₀, hSub_K₀, hSurf₀, hPre₀,
      hClosedCarrier K₀, hClosedCarrier K_rest, hDisj_car, hUnion_car, hBdry_K₀⟩

  obtain ⟨K₀, K_rest, ht₀_K₀, hSub_K₀, hSurf₀, hPre₀,
    hCl₀, hCl_rest, hDisj_car, hUnion_car, hBdry_K₀⟩ :=
    hVertSplit K_all t₀ hSurf_all ht₀_all
  clear hVertSplit

  
  have hRayObstruction : ∀ (K_s : List AnnTri3) (F₂ : R3 → ℝ × ℝ) (z_ray : ℝ) (p_hit : R3),
      IsOrientedTriSurf2 K_s →
      (∀ t ∈ K_s, ∃ L : R3 →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn F₂ L (annTriSet t)) →
      (∀ t ∈ K_s, ∀ v ∈ triVerts t, (F₂ v).2 ≠ z_ray) →
      (∀ y ∈ annSurfCarrier K_s, (F₂ y).2 = z_ray → (F₂ y).1 ≠ 2) →
      p_hit ∈ annBdryCarrier K_s →
      (F₂ p_hit).2 = z_ray →
      (2 : ℝ) < (F₂ p_hit).1 →
      (∀ y ∈ annBdryCarrier K_s, (F₂ y).2 = z_ray → (2 : ℝ) < (F₂ y).1 → y = p_hit) →
      False := by
    clear * - hEdgeVerts hEdgeSegSub
    intro K_s F₂ z_ray p_hit hSurf_s hAff_F₂ hVertAvoidZ hSurfAvoidOrigin
      hp_hit_bdry hp_hit_z hp_hit_x hHitUnique
    let p_star : ℝ × ℝ := ((2 : ℝ), z_ray)
    have hAnti : ∀ a b x : ℝ × ℝ, edgeCrossInt b a x = -edgeCrossInt a b x := by
      intro a b x
      unfold edgeCrossInt
      by_cases hab : a.2 ≤ x.2 ∧ x.2 < b.2
      · have hnba : ¬ (b.2 ≤ x.2 ∧ x.2 < a.2) := by
          rintro ⟨h1, h2⟩; linarith [hab.1, hab.2]
        simp only [hab, hnba, ↓reduceIte]
        split_ifs <;> rfl
      · by_cases hba : b.2 ≤ x.2 ∧ x.2 < a.2
        · simp only [hab, hba, ↓reduceIte]
          split_ifs <;> rfl
        · simp only [hab, hba, ↓reduceIte, neg_zero]
    have hEdgeSame : ∀ u v : ℝ × ℝ,
        ((u.2 < z_ray ∧ v.2 < z_ray) ∨ (z_ray < u.2 ∧ z_ray < v.2)) →
        edgeCrossInt u v p_star = 0 := by
      intro u v h
      dsimp only [p_star]
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> (unfold edgeCrossInt; split_ifs <;> linarith)
    have hEdgeUp : ∀ u v : ℝ × ℝ, u.2 < z_ray → z_ray < v.2 →
        let θ := (z_ray - u.2) / (v.2 - u.2)
        let q := (1 - θ) • u + θ • v
        0 < θ ∧ θ < 1 ∧ q.2 = z_ray ∧
        edgeCrossInt u v p_star = if (2 : ℝ) < q.1 then 1 else 0 := by
      intro u v hu hv
      dsimp only [p_star]
      set θ : ℝ := (z_ray - u.2) / (v.2 - u.2)
      set q : ℝ × ℝ := (1 - θ) • u + θ • v
      have hvu_pos : 0 < v.2 - u.2 := by linarith
      have hvu_ne : v.2 - u.2 ≠ 0 := ne_of_gt hvu_pos
      have hθ_pos : 0 < θ := div_pos (by linarith) hvu_pos
      have hθ_lt1 : θ < 1 := (div_lt_one hvu_pos).mpr (by linarith)
      have hq2 : q.2 = z_ray := by
        change (1 - θ) * u.2 + θ * v.2 = z_ray
        have hmul : θ * (v.2 - u.2) = z_ray - u.2 := div_mul_cancel₀ (z_ray - u.2) hvu_ne
        linarith
      have hq1_iff : (((2 : ℝ) - u.1) * (v.2 - u.2) < (v.1 - u.1) * (z_ray - u.2)) ↔
          (2 : ℝ) < q.1 := by
        have hq1_eq : (q.1 - 2) * (v.2 - u.2) =
            (v.1 - u.1) * (z_ray - u.2) - (2 - u.1) * (v.2 - u.2) := by
          change ((1 - θ) * u.1 + θ * v.1 - 2) * (v.2 - u.2) = _
          have hmul : θ * (v.2 - u.2) = z_ray - u.2 := div_mul_cancel₀ (z_ray - u.2) hvu_ne
          calc ((1 - θ) * u.1 + θ * v.1 - 2) * (v.2 - u.2)
              = (u.1 - 2) * (v.2 - u.2) + (v.1 - u.1) * (θ * (v.2 - u.2)) := by ring
            _ = (u.1 - 2) * (v.2 - u.2) + (v.1 - u.1) * (z_ray - u.2) := by rw [hmul]
            _ = (v.1 - u.1) * (z_ray - u.2) - (2 - u.1) * (v.2 - u.2) := by ring
        constructor
        · intro hlt
          have hpos : 0 < (q.1 - 2) * (v.2 - u.2) := by linarith [hq1_eq]
          have hqx : 0 < q.1 - 2 := (mul_pos_iff_of_pos_right hvu_pos).mp hpos
          linarith
        · intro hlt
          have hpos : 0 < (q.1 - 2) * (v.2 - u.2) := mul_pos (by linarith) hvu_pos
          linarith [hq1_eq]
      refine ⟨hθ_pos, hθ_lt1, hq2, ?_⟩
      unfold edgeCrossInt
      simp only [le_of_lt hu, hv, and_self, ↓reduceIte]
      by_cases hxq : (2 : ℝ) < q.1
      · have hx' := hq1_iff.mpr hxq
        simp only [hxq, hx', ↓reduceIte]
      · have hnx : ¬ (((2 : ℝ) - u.1) * (v.2 - u.2) < (v.1 - u.1) * (z_ray - u.2)) :=
          fun h => hxq (hq1_iff.mp h)
        simp only [hxq, hnx, ↓reduceIte]
    have hEdgeDown : ∀ u v : ℝ × ℝ, v.2 < z_ray → z_ray < u.2 →
        let θ := (z_ray - u.2) / (v.2 - u.2)
        let q := (1 - θ) • u + θ • v
        0 < θ ∧ θ < 1 ∧ q.2 = z_ray ∧
        edgeCrossInt u v p_star = if (2 : ℝ) < q.1 then -1 else 0 := by
      intro u v hv hu
      dsimp only
      obtain ⟨hθ_vu_pos, hθ_vu_lt1, hq_vu2, hCross_vu⟩ := hEdgeUp v u hv hu
      set θ_vu : ℝ := (z_ray - v.2) / (u.2 - v.2)
      set θ : ℝ := (z_ray - u.2) / (v.2 - u.2)
      have h_sum1 : θ + θ_vu = 1 := by
        have h1 : u.2 - v.2 ≠ 0 := by linarith
        have h2 : v.2 - u.2 ≠ 0 := by linarith
        dsimp only [θ, θ_vu]
        field_simp
        ring
      have hq_eq : (1 - θ) • u + θ • v = (1 - θ_vu) • v + θ_vu • u := by
        have h1 : 1 - θ = θ_vu := by linarith
        have h2 : θ = 1 - θ_vu := by linarith
        rw [h1, h2, add_comm]
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · rw [hq_eq]; exact hq_vu2
      · rw [hAnti v u p_star, hCross_vu, hq_eq]
        split_ifs <;> rfl
    have hSameSide : ∀ {S : Set (ℝ × ℝ)}, Convex ℝ S → p_star ∉ S →
        ∀ {q₁ q₂ : ℝ × ℝ}, q₁ ∈ S → q₂ ∈ S → q₁.2 = z_ray → q₂.2 = z_ray →
        (2 : ℝ) < q₁.1 → (2 : ℝ) < q₂.1 := by
      intro S hConv hNotMem q₁ q₂ hq₁ hq₂ hq₁2 hq₂2 hx₁
      by_contra hnx₂
      have hle₂ : q₂.1 ≤ 2 := not_lt.mp hnx₂
      rcases eq_or_lt_of_le hle₂ with heq₂ | hlt₂
      · have hq_eq : q₂ = p_star := Prod.ext heq₂ hq₂2
        rw [hq_eq] at hq₂
        exact hNotMem hq₂
      · let s : ℝ := (q₁.1 - 2) / (q₁.1 - q₂.1)
        have hdiff_pos : 0 < q₁.1 - q₂.1 := by linarith
        have hdiff_ne : q₁.1 - q₂.1 ≠ 0 := ne_of_gt hdiff_pos
        have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hdiff_pos)
        have h1s0 : 0 ≤ 1 - s := by
          have hs1 : s ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
          linarith
        have hmem : (1 - s) • q₁ + s • q₂ ∈ S := hConv hq₁ hq₂ h1s0 hs0 (by ring)
        have hp_eq : (1 - s) • q₁ + s • q₂ = p_star := by
          ext
          · change (1 - s) * q₁.1 + s * q₂.1 = 2
            have hmul : s * (q₁.1 - q₂.1) = q₁.1 - 2 := div_mul_cancel₀ _ hdiff_ne
            linarith
          · change (1 - s) * q₁.2 + s * q₂.2 = z_ray
            rw [hq₁2, hq₂2]; ring
        rw [hp_eq] at hmem
        exact hNotMem hmem
    have hOneBelow : ∀ U M₁ M₂ : ℝ × ℝ,
        p_star ∉ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) →
        U.2 < z_ray → z_ray < M₁.2 → z_ray < M₂.2 →
        edgeCrossInt U M₁ p_star + edgeCrossInt M₁ M₂ p_star + edgeCrossInt M₂ U p_star = 0 := by
      intro U M₁ M₂ hAvoid hU hM₁ hM₂
      have hConv := convex_convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ))
      have hU_mem : U ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (Set.mem_insert _ _)
      have hM₁_mem : M₁ ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hM₂_mem : M₂ ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      obtain ⟨hθ₁0, _, hq₁2, hE1⟩ := hEdgeUp U M₁ hU hM₁
      have hE2 : edgeCrossInt M₁ M₂ p_star = 0 := hEdgeSame M₁ M₂ (Or.inr ⟨hM₁, hM₂⟩)
      obtain ⟨hθ₂0, _, hq₂2, hE3⟩ := hEdgeDown M₂ U hU hM₂
      set q₁ := (1 - (z_ray - U.2) / (M₁.2 - U.2)) • U + ((z_ray - U.2) / (M₁.2 - U.2)) • M₁
      set q₂ := (1 - (z_ray - M₂.2) / (U.2 - M₂.2)) • M₂ + ((z_ray - M₂.2) / (U.2 - M₂.2)) • U
      have hq₁_in : q₁ ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        hConv hU_mem hM₁_mem (by linarith) (le_of_lt hθ₁0) (by ring)
      have hq₂_in : q₂ ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        hConv hM₂_mem hU_mem (by linarith) (le_of_lt hθ₂0) (by ring)
      rw [hE1, hE2, hE3]
      by_cases hxq₁ : (2 : ℝ) < q₁.1
      · have hxq₂ : (2 : ℝ) < q₂.1 := hSameSide hConv hAvoid hq₁_in hq₂_in hq₁2 hq₂2 hxq₁
        simp only [hxq₁, hxq₂, ↓reduceIte]; rfl
      · have hnxq₂ : ¬ ((2 : ℝ) < q₂.1) := fun hxq₂ =>
          hxq₁ (hSameSide hConv hAvoid hq₂_in hq₁_in hq₂2 hq₁2 hxq₂)
        simp only [hxq₁, hnxq₂, ↓reduceIte]; rfl
    have hOneAbove : ∀ U M₁ M₂ : ℝ × ℝ,
        p_star ∉ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) →
        z_ray < U.2 → M₁.2 < z_ray → M₂.2 < z_ray →
        edgeCrossInt U M₁ p_star + edgeCrossInt M₁ M₂ p_star + edgeCrossInt M₂ U p_star = 0 := by
      intro U M₁ M₂ hAvoid hU hM₁ hM₂
      have hConv := convex_convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ))
      have hU_mem : U ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (Set.mem_insert _ _)
      have hM₁_mem : M₁ ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hM₂_mem : M₂ ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      obtain ⟨hθ₁0, _, hq₁2, hE1⟩ := hEdgeDown U M₁ hM₁ hU
      have hE2 : edgeCrossInt M₁ M₂ p_star = 0 := hEdgeSame M₁ M₂ (Or.inl ⟨hM₁, hM₂⟩)
      obtain ⟨hθ₂0, _, hq₂2, hE3⟩ := hEdgeUp M₂ U hM₂ hU
      set q₁ := (1 - (z_ray - U.2) / (M₁.2 - U.2)) • U + ((z_ray - U.2) / (M₁.2 - U.2)) • M₁
      set q₂ := (1 - (z_ray - M₂.2) / (U.2 - M₂.2)) • M₂ + ((z_ray - M₂.2) / (U.2 - M₂.2)) • U
      have hq₁_in : q₁ ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        hConv hU_mem hM₁_mem (by linarith) (le_of_lt hθ₁0) (by ring)
      have hq₂_in : q₂ ∈ convexHull ℝ ({U, M₁, M₂} : Set (ℝ × ℝ)) :=
        hConv hM₂_mem hU_mem (by linarith) (le_of_lt hθ₂0) (by ring)
      rw [hE1, hE2, hE3]
      by_cases hxq₁ : (2 : ℝ) < q₁.1
      · have hxq₂ : (2 : ℝ) < q₂.1 := hSameSide hConv hAvoid hq₁_in hq₂_in hq₁2 hq₂2 hxq₁
        simp only [hxq₁, hxq₂, ↓reduceIte]; rfl
      · have hnxq₂ : ¬ ((2 : ℝ) < q₂.1) := fun hxq₂ =>
          hxq₁ (hSameSide hConv hAvoid hq₂_in hq₁_in hq₂2 hq₁2 hxq₂)
        simp only [hxq₁, hnxq₂, ↓reduceIte]; rfl
    let g : R3 × R3 → ℤ := fun e => edgeCrossInt (F₂ e.1) (F₂ e.2) p_star
    have hTriZero : ∀ t ∈ K_s, g (t.1, t.2.1) + g (t.2.1, t.2.2) + g (t.2.2, t.1) = 0 := by
      intro t ht
      obtain ⟨L, hL⟩ := hAff_F₂ t ht
      let A := F₂ t.1
      let B := F₂ t.2.1
      let C := F₂ t.2.2
      have hv1 : t.1 ∈ triVerts t := Set.mem_insert _ _
      have hv2 : t.2.1 ∈ triVerts t := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hv3 : t.2.2 ∈ triVerts t :=
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hHullSub : convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) ⊆ F₂ '' annTriSet t := by
        rw [hL.image_eq]
        refine convexHull_min ?_ ((convex_convexHull ℝ (triVerts t)).affine_image L)
        rintro q (rfl | rfl | rfl)
        · exact ⟨t.1, subset_convexHull ℝ (triVerts t) hv1,
            (hL (subset_convexHull ℝ (triVerts t) hv1)).symm⟩
        · exact ⟨t.2.1, subset_convexHull ℝ (triVerts t) hv2,
            (hL (subset_convexHull ℝ (triVerts t) hv2)).symm⟩
        · exact ⟨t.2.2, subset_convexHull ℝ (triVerts t) hv3,
            (hL (subset_convexHull ℝ (triVerts t) hv3)).symm⟩
      have hAvoid : p_star ∉ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
        intro hp
        rcases hHullSub hp with ⟨y, hy_t, hy_eq⟩
        exact hSurfAvoidOrigin y ⟨t, ht, hy_t⟩ (congrArg Prod.snd hy_eq) (congrArg Prod.fst hy_eq)
      have hA2 : A.2 ≠ z_ray := hVertAvoidZ t ht t.1 hv1
      have hB2 : B.2 ≠ z_ray := hVertAvoidZ t ht t.2.1 hv2
      have hC2 : C.2 ≠ z_ray := hVertAvoidZ t ht t.2.2 hv3
      have hSetBCA : ({B, C, A} : Set (ℝ × ℝ)) = {A, B, C} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hSetCAB : ({C, A, B} : Set (ℝ × ℝ)) = {A, B, C} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      change edgeCrossInt A B p_star + edgeCrossInt B C p_star + edgeCrossInt C A p_star = 0
      rcases lt_or_gt_of_ne hA2 with hAl | hAg <;>
        rcases lt_or_gt_of_ne hB2 with hBl | hBg <;>
        rcases lt_or_gt_of_ne hC2 with hCl | hCg
      · rw [hEdgeSame A B (Or.inl ⟨hAl, hBl⟩), hEdgeSame B C (Or.inl ⟨hBl, hCl⟩),
            hEdgeSame C A (Or.inl ⟨hCl, hAl⟩)]; rfl
      · have h := hOneAbove C A B (hSetCAB.symm ▸ hAvoid) hCg hAl hBl; omega
      · have h := hOneAbove B C A (hSetBCA.symm ▸ hAvoid) hBg hCl hAl; omega
      · exact hOneBelow A B C hAvoid hAl hBg hCg
      · exact hOneAbove A B C hAvoid hAg hBl hCl
      · have h := hOneBelow B C A (hSetBCA.symm ▸ hAvoid) hBl hCg hAg; omega
      · have h := hOneBelow C A B (hSetCAB.symm ▸ hAvoid) hCl hAg hBg; omega
      · rw [hEdgeSame A B (Or.inr ⟨hAg, hBg⟩), hEdgeSame B C (Or.inr ⟨hBg, hCg⟩),
            hEdgeSame C A (Or.inr ⟨hCg, hAg⟩)]; rfl
    have hDirSumZero : ((annDirEdges K_s).map g).sum = 0 := by
      have hListZero : ∀ L : List AnnTri3,
          (∀ t ∈ L, g (t.1, t.2.1) + g (t.2.1, t.2.2) + g (t.2.2, t.1) = 0) →
          ((annDirEdges L).map g).sum = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons t ts ih =>
          have h0 := hL t List.mem_cons_self
          have hts := ih (fun t' ht' => hL t' (List.mem_cons_of_mem t ht'))
          have hCons : annDirEdges (t :: ts) =
              [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ++ annDirEdges ts := rfl
          rw [hCons, List.map_append, List.sum_append, hts]
          simp only [List.map, List.sum_cons, List.sum_nil]
          omega
      exact hListZero K_s hTriZero
    let E_fin : Finset (R3 × R3) := (annDirEdges K_s).toFinset
    let B_fin : Finset (R3 × R3) := E_fin.filter (fun e => (e.2, e.1) ∉ E_fin)
    let I_fin : Finset (R3 × R3) := E_fin.filter (fun e => ¬ ((e.2, e.1) ∉ E_fin))
    have hFinSumZero : ∑ e ∈ E_fin, g e = 0 := by
      dsimp only [E_fin]
      rw [List.sum_toFinset g hSurf_s.2.1]
      exact hDirSumZero
    have hSplitSum : (∑ e ∈ B_fin, g e) + (∑ e ∈ I_fin, g e) = ∑ e ∈ E_fin, g e :=
      Finset.sum_filter_add_sum_filter_not E_fin (fun e => (e.2, e.1) ∉ E_fin) g
    have hIntNeg : ∑ e ∈ I_fin, g e = -(∑ e ∈ I_fin, g e) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_equiv (Equiv.prodComm R3 R3) (fun e => ?_) (fun e _ => ?_)
      · simp only [I_fin, Finset.mem_filter, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
          not_not]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      · exact hAnti (F₂ e.2) (F₂ e.1) p_star
    have hBdrySumZero : ∑ e ∈ B_fin, g e = 0 := by omega
    have hBfin_iff : ∀ e : R3 × R3, e ∈ B_fin ↔ e ∈ annBdryEdges K_s := by
      intro e
      simp only [B_fin, E_fin, annBdryEdges, Finset.mem_filter, List.mem_toFinset,
        List.mem_filter, decide_eq_true_eq]
    have hF₂_conv : ∀ {t : AnnTri3}, t ∈ K_s → ∀ {a b : R3}, a ∈ annTriSet t → b ∈ annTriSet t →
        ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
        F₂ ((1 - θ) • a + θ • b) = (1 - θ) • F₂ a + θ • F₂ b := by
      intro t ht a b ha hb θ hθ0 hθ1
      obtain ⟨L, hL⟩ := hAff_F₂ t ht
      have hcomb : (1 - θ) • a + θ • b ∈ annTriSet t :=
        (convex_convexHull ℝ (triVerts t)) ha hb (by linarith) hθ0 (by ring)
      rw [hL hcomb, hL ha, hL hb]
      have hlm : (1 - θ) • a + θ • b = AffineMap.lineMap a b θ :=
        (AffineMap.lineMap_apply_module a b θ).symm
      rw [hlm, L.apply_lineMap, AffineMap.lineMap_apply_module]
    have hPinLeft : ∀ {a b d p : R3} {S : Set R3},
        ¬ Collinear ℝ ({a, b, d} : Set R3) →
        S ⊆ ({a, b, d} : Set R3) →
        p ∈ openSegment ℝ a b →
        p ∈ convexHull ℝ S →
        a ∈ S := by
      intro a b d p S hNC hSub hp_seg hp_hull
      by_contra ha
      have hS_bd : S ⊆ ({b, d} : Set R3) := by
        intro x hx
        rcases hSub hx with rfl | hbd
        · exact absurd hx ha
        · exact hbd
      have hp_bd : p ∈ segment ℝ b d := by
        rw [← convexHull_pair b d]
        exact convexHull_mono hS_bd hp_hull
      rcases hp_seg with ⟨α, β, hα, hβ, hαβ, hp1⟩
      rcases hp_bd with ⟨γ, δ, hγ, hδ, hγδ, hp2⟩
      have hα_ne : α ≠ 0 := ne_of_gt hα
      have h_eq : α • a = α • b + δ • (d - b) := by
        have h1 : α • a + β • b = γ • b + δ • d := hp1.trans hp2.symm
        have h2 : γ = α + β - δ := by linarith
        rw [h2] at h1
        calc α • a = (α • a + β • b) - β • b := by abel
          _ = ((α + β - δ) • b + δ • d) - β • b := by rw [h1]
          _ = α • b + δ • (d - b) := by
              rw [sub_smul, add_smul, smul_sub]
              abel
      have ha_lin : a = (α⁻¹ * δ) • (d - b) + b := by
        calc a = α⁻¹ • (α • a) := (inv_smul_smul₀ hα_ne a).symm
          _ = α⁻¹ • (α • b + δ • (d - b)) := by rw [h_eq]
          _ = b + (α⁻¹ * δ) • (d - b) := by
              rw [smul_add, inv_smul_smul₀ hα_ne, smul_smul]
          _ = (α⁻¹ * δ) • (d - b) + b := add_comm _ _
      apply hNC
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem a (Set.mem_insert b {d}))]
      refine ⟨d - b, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | hx_d
      · exact ⟨α⁻¹ * δ, ha_lin⟩
      · exact ⟨0, by simp only [zero_smul, zero_vadd]⟩
      · rw [Set.mem_singleton_iff.mp hx_d]
        exact ⟨1, by simp only [one_smul, vadd_eq_add, sub_add_cancel]⟩
    have hPinEdge : ∀ {t : AnnTri3} {e : R3 × R3} {p : R3} {S : Set R3},
        t ∈ K_s →
        e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
        S ⊆ triVerts t →
        p ∈ openSegment ℝ e.1 e.2 →
        p ∈ convexHull ℝ S →
        e.1 ∈ S ∧ e.2 ∈ S := by
      intro t e p S ht he hSub hp_seg hp_hull
      have hNC : ¬ Collinear ℝ (triVerts t) := hSurf_s.2.2.1 t ht
      have hBoth : ∀ {a b d : R3}, ({a, b, d} : Set R3) = triVerts t →
          p ∈ openSegment ℝ a b → a ∈ S ∧ b ∈ S := by
        intro a b d hEq hp_ab
        have hNC1 : ¬ Collinear ℝ ({a, b, d} : Set R3) := by rw [hEq]; exact hNC
        have hSub1 : S ⊆ ({a, b, d} : Set R3) := by rw [hEq]; exact hSub
        have hEqSwap : ({b, a, d} : Set R3) = {a, b, d} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
                 fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr))⟩
        have hNC2 : ¬ Collinear ℝ ({b, a, d} : Set R3) := by rw [hEqSwap]; exact hNC1
        have hSub2 : S ⊆ ({b, a, d} : Set R3) := by rw [hEqSwap]; exact hSub1
        have hp_ba : p ∈ openSegment ℝ b a := by rw [openSegment_symm]; exact hp_ab
        exact ⟨hPinLeft hNC1 hSub1 hp_ab hp_hull, hPinLeft hNC2 hSub2 hp_ba hp_hull⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hBoth rfl hp_seg
      · have hRot1 : ({t.2.1, t.2.2, t.1} : Set R3) = triVerts t := by
          ext x; simp only [triVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim (Or.inr ∘ Or.inr) Or.inl),
                 fun h => h.elim (Or.inr ∘ Or.inr) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inl))⟩
        exact hBoth hRot1 hp_seg
      · have hRot2 : ({t.2.2, t.1, t.2.1} : Set R3) = triVerts t := by
          ext x; simp only [triVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.elim (Or.inr ∘ Or.inr) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inl)),
                 fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim (Or.inr ∘ Or.inr) Or.inl)⟩
        exact hBoth hRot2 hp_seg
    rcases hp_hit_bdry with ⟨e_star, he_star_bdry, hp_hit_seg⟩
    have he_star_Bfin : e_star ∈ B_fin := (hBfin_iff e_star).mpr he_star_bdry
    have he_star_dir : e_star ∈ annDirEdges K_s := List.mem_of_mem_filter he_star_bdry
    rcases List.mem_flatMap.mp he_star_dir with ⟨t_star, ht_star_K₀, he_star_t⟩
    obtain ⟨he_star1_v, he_star2_v⟩ := hEdgeVerts he_star_t
    have he_star1_z : (F₂ e_star.1).2 ≠ z_ray := hVertAvoidZ t_star ht_star_K₀ e_star.1 he_star1_v
    have he_star2_z : (F₂ e_star.2).2 ≠ z_ray := hVertAvoidZ t_star ht_star_K₀ e_star.2 he_star2_v
    have hp_hit_open : p_hit ∈ openSegment ℝ e_star.1 e_star.2 :=
      mem_openSegment_of_ne_left_right
        (fun h => he_star1_z (by rw [h]; exact hp_hit_z))
        (fun h => he_star2_z (by rw [h]; exact hp_hit_z))
        hp_hit_seg
    have hg_star_ne : g e_star ≠ 0 := by
      rcases hp_hit_open with ⟨α, β, hα, hβ, hαβ, hp_comb⟩
      have hα_eq : α = 1 - β := by linarith
      rw [hα_eq] at hp_comb
      have hF₂_comb : F₂ p_hit = (1 - β) • F₂ e_star.1 + β • F₂ e_star.2 := by
        rw [← hp_comb]
        exact hF₂_conv ht_star_K₀
          (subset_convexHull ℝ (triVerts t_star) he_star1_v)
          (subset_convexHull ℝ (triVerts t_star) he_star2_v)
          (le_of_lt hβ) (by linarith)
      have hz_comb : (1 - β) * (F₂ e_star.1).2 + β * (F₂ e_star.2).2 = z_ray := by
        have := congrArg Prod.snd hF₂_comb
        rw [hp_hit_z] at this
        exact this.symm
      have h_ne12 : (F₂ e_star.1).2 ≠ (F₂ e_star.2).2 := by
        intro hEq
        rw [hEq] at hz_comb
        have : (F₂ e_star.2).2 = z_ray := by linarith
        exact he_star2_z this
      have hβ_eq : β = (z_ray - (F₂ e_star.1).2) / ((F₂ e_star.2).2 - (F₂ e_star.1).2) := by
        have hsub_ne : (F₂ e_star.2).2 - (F₂ e_star.1).2 ≠ 0 := sub_ne_zero.mpr h_ne12.symm
        apply eq_div_of_mul_eq hsub_ne
        linarith
      dsimp only [g]
      rcases lt_or_gt_of_ne h_ne12 with hlt | hgt
      · have hp1 : 0 < β * ((F₂ e_star.2).2 - (F₂ e_star.1).2) := mul_pos hβ (by linarith)
        have hp2 : 0 < (1 - β) * ((F₂ e_star.2).2 - (F₂ e_star.1).2) :=
          mul_pos (by linarith) (by linarith)
        have hu_lt : (F₂ e_star.1).2 < z_ray := by linarith
        have hv_gt : z_ray < (F₂ e_star.2).2 := by linarith
        obtain ⟨_, _, _, hCross⟩ := hEdgeUp (F₂ e_star.1) (F₂ e_star.2) hu_lt hv_gt
        rw [hCross, ← hβ_eq, ← hF₂_comb]
        simp only [hp_hit_x, ↓reduceIte]; decide
      · have hp1 : 0 < β * ((F₂ e_star.1).2 - (F₂ e_star.2).2) := mul_pos hβ (by linarith)
        have hp2 : 0 < (1 - β) * ((F₂ e_star.1).2 - (F₂ e_star.2).2) :=
          mul_pos (by linarith) (by linarith)
        have hv_lt : (F₂ e_star.2).2 < z_ray := by linarith
        have hu_gt : z_ray < (F₂ e_star.1).2 := by linarith
        obtain ⟨_, _, _, hCross⟩ := hEdgeDown (F₂ e_star.1) (F₂ e_star.2) hv_lt hu_gt
        rw [hCross, ← hβ_eq, ← hF₂_comb]
        simp only [hp_hit_x, ↓reduceIte]; decide
    have hg_other_zero : ∀ e' ∈ B_fin, e' ≠ e_star → g e' = 0 := by
      intro e' he'_Bfin hne_e'
      by_contra hg_ne
      have he'_bdry : e' ∈ annBdryEdges K_s := (hBfin_iff e').mp he'_Bfin
      have he'_dir : e' ∈ annDirEdges K_s := List.mem_of_mem_filter he'_bdry
      rcases List.mem_flatMap.mp he'_dir with ⟨t', ht'_K₀, he'_t⟩
      obtain ⟨he'1_v, he'2_v⟩ := hEdgeVerts he'_t
      have he'1_z : (F₂ e'.1).2 ≠ z_ray := hVertAvoidZ t' ht'_K₀ e'.1 he'1_v
      have he'2_z : (F₂ e'.2).2 ≠ z_ray := hVertAvoidZ t' ht'_K₀ e'.2 he'2_v
      have hStrad : ((F₂ e'.1).2 < z_ray ∧ z_ray < (F₂ e'.2).2) ∨
          ((F₂ e'.2).2 < z_ray ∧ z_ray < (F₂ e'.1).2) := by
        rcases lt_or_gt_of_ne he'1_z with h1l | h1g <;>
          rcases lt_or_gt_of_ne he'2_z with h2l | h2g
        · exact False.elim (hg_ne (hEdgeSame _ _ (Or.inl ⟨h1l, h2l⟩)))
        · exact Or.inl ⟨h1l, h2g⟩
        · exact Or.inr ⟨h2l, h1g⟩
        · exact False.elim (hg_ne (hEdgeSame _ _ (Or.inr ⟨h1g, h2g⟩)))
      let θ' : ℝ := (z_ray - (F₂ e'.1).2) / ((F₂ e'.2).2 - (F₂ e'.1).2)
      let y' : R3 := (1 - θ') • e'.1 + θ' • e'.2
      have hθ'_props : 0 < θ' ∧ θ' < 1 ∧ ((1 - θ') • F₂ e'.1 + θ' • F₂ e'.2).2 = z_ray ∧
          (2 : ℝ) < ((1 - θ') • F₂ e'.1 + θ' • F₂ e'.2).1 := by
        rcases hStrad with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨hp, hlt1, hq2, hCross⟩ := hEdgeUp (F₂ e'.1) (F₂ e'.2) h1 h2
          refine ⟨hp, hlt1, hq2, ?_⟩
          by_contra hnx
          dsimp only [θ'] at hnx
          exact hg_ne (by dsimp only [g]; rw [hCross]; simp only [hnx, ↓reduceIte])
        · obtain ⟨hp, hlt1, hq2, hCross⟩ := hEdgeDown (F₂ e'.1) (F₂ e'.2) h1 h2
          refine ⟨hp, hlt1, hq2, ?_⟩
          by_contra hnx
          dsimp only [θ'] at hnx
          exact hg_ne (by dsimp only [g]; rw [hCross]; simp only [hnx, ↓reduceIte])
      rcases hθ'_props with ⟨hθ'_pos, hθ'_lt1, hq'_z, hq'_x⟩
      have hy'_open : y' ∈ openSegment ℝ e'.1 e'.2 :=
        ⟨1 - θ', θ', by linarith, hθ'_pos, by ring, rfl⟩
      have hy'_bdry : y' ∈ annBdryCarrier K_s :=
        ⟨e', he'_bdry, openSegment_subset_segment ℝ e'.1 e'.2 hy'_open⟩
      have hy'_F₂ : F₂ y' = (1 - θ') • F₂ e'.1 + θ' • F₂ e'.2 :=
        hF₂_conv ht'_K₀
          (subset_convexHull ℝ (triVerts t') he'1_v)
          (subset_convexHull ℝ (triVerts t') he'2_v)
          (le_of_lt hθ'_pos) (le_of_lt hθ'_lt1)
      have hy'_eq_hit : y' = p_hit :=
        hHitUnique y' hy'_bdry (by rw [hy'_F₂]; exact hq'_z) (by rw [hy'_F₂]; exact hq'_x)
      have hp_in_both : p_hit ∈ annTriSet t_star ∩ annTriSet t' :=
        ⟨hEdgeSegSub he_star_t hp_hit_seg,
         by rw [← hy'_eq_hit]; exact hEdgeSegSub he'_t (openSegment_subset_segment ℝ e'.1 e'.2 hy'_open)⟩
      rw [hSurf_s.2.2.2.1 t_star ht_star_K₀ t' ht'_K₀] at hp_in_both
      have hp_open_e' : p_hit ∈ openSegment ℝ e'.1 e'.2 := by
        rw [← hy'_eq_hit]; exact hy'_open
      obtain ⟨he'1_inter, he'2_inter⟩ :=
        hPinEdge ht'_K₀ he'_t Set.inter_subset_right hp_open_e' hp_in_both
      have hSub_e' : ({e'.1, e'.2} : Set R3) ⊆ triVerts t_star := by
        rintro x (rfl | hsingle)
        · exact he'1_inter.1
        · rw [Set.mem_singleton_iff.mp hsingle]; exact he'2_inter.1
      have hp_in_pair : p_hit ∈ convexHull ℝ ({e'.1, e'.2} : Set R3) := by
        rw [convexHull_pair e'.1 e'.2]
        exact openSegment_subset_segment ℝ e'.1 e'.2 hp_open_e'
      obtain ⟨hstar1_in, hstar2_in⟩ :=
        hPinEdge ht_star_K₀ he_star_t hSub_e' hp_hit_open hp_in_pair
      have hstar_ne : e_star.1 ≠ e_star.2 := by
        intro hEq
        have hp_single : p_hit ∈ ({e_star.1} : Set R3) := by
          have hseg : segment ℝ e_star.1 e_star.2 = {e_star.1} := by
            rw [hEq, segment_same]
          rwa [hseg] at hp_hit_seg
        rw [Set.mem_singleton_iff.mp hp_single] at hp_hit_z
        exact he_star1_z hp_hit_z
      rcases hstar1_in with h1a | h1b <;> rcases hstar2_in with h2a | h2b
      · exact hstar_ne (h1a.trans h2a.symm)
      · rw [Set.mem_singleton_iff] at h2b
        exact hne_e' (Prod.ext h1a.symm h2b.symm)
      · rw [Set.mem_singleton_iff] at h1b
        have hrev_eq : e' = (e_star.2, e_star.1) := Prod.ext h2a.symm h1b.symm
        have he_star_not_rev : (e_star.2, e_star.1) ∉ annDirEdges K_s := by
          have := (List.mem_filter.mp he_star_bdry).2
          exact @of_decide_eq_true _ (Classical.propDecidable _) this
        rw [hrev_eq] at he'_dir
        exact he_star_not_rev he'_dir
      · rw [Set.mem_singleton_iff] at h1b h2b
        exact hstar_ne (h1b.trans h2b.symm)
    have hSingleSum : ∑ e ∈ B_fin, g e = g e_star :=
      Finset.sum_eq_single e_star hg_other_zero
        (fun hnot => absurd he_star_Bfin hnot)
    rw [hSingleSum] at hBdrySumZero
    exact hg_star_ne hBdrySumZero

  
  obtain ⟨U_sep, V_sep, hOpen_Usep, hOpen_Vsep, hSub_Usep, hSub_Vsep, hDisj_UVsep⟩ :=
    normal_separation hCl₀ hCl_rest hDisj_car

  have hAbsorb : ∀ (Z : Set R3), IsPreconnected Z → Z ⊆ annSurfCarrier K_all →
      (Z ∩ annSurfCarrier K₀).Nonempty → Z ⊆ annSurfCarrier K₀ := by
    intro Z hPreZ hZ_all hZ_ne
    have hZ_UV : Z ⊆ U_sep ∪ V_sep := by
      rw [hUnion_car] at hZ_all
      exact Set.Subset.trans hZ_all (Set.union_subset_union hSub_Usep hSub_Vsep)
    have hZ_Usep : Z ⊆ U_sep :=
      hPreZ.subset_left_of_subset_union hOpen_Usep hOpen_Vsep hDisj_UVsep hZ_UV
        (hZ_ne.mono (Set.inter_subset_inter_right Z hSub_Usep))
    intro z hz
    have hz_all := hZ_all hz
    rw [hUnion_car] at hz_all
    rcases hz_all with hz₀ | hzr
    · exact hz₀
    · exfalso
      exact Set.disjoint_left.mp hDisj_UVsep (hZ_Usep hz) (hSub_Vsep hzr)

  
  let S_out : Set R3 := {u : R3 | u ∈ plTorusShell (57 / 128 - 1 / 256) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}
  let Z_out : Set R3 := β_out '' S_out
  let S_in : Set R3 := {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + 1 / 256) ∧ 0 ≤ v 0 ∧ v 1 = c}
  let Z_in : Set R3 := β_in '' S_in

  have hSout_sub_shell : S_out ⊆ plTorusShell (7 / 16) (1 / 2) := by
    rintro u ⟨⟨hlo, hhi⟩, _, _⟩
    exact ⟨by linarith, by linarith⟩
  have hSin_sub_shell : S_in ⊆ plTorusShell (1 / 4) (5 / 16) := by
    rintro v ⟨⟨hlo, hhi⟩, _, _⟩
    exact ⟨by linarith, by linarith⟩

  have hZout_in_all : Z_out ⊆ annSurfCarrier K_all := by
    rintro y ⟨u, hu, rfl⟩
    have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := hSout_sub_shell hu
    rw [hCarrier_all]
    refine ⟨⟨hMaps_βout hu_sh, ?_, ?_⟩, ?_, ?_⟩
    · rw [hInv_βout u hu_sh]; linarith [hu.1.1]
    · rw [hInv_βout u hu_sh]; exact hu.1.2
    · rw [hInv_βout u hu_sh]; exact hu.2.1
    · rw [hInv_βout u hu_sh]; exact hu.2.2

  have hZin_in_all : Z_in ⊆ annSurfCarrier K_all := by
    rintro y ⟨v, hv, rfl⟩
    have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := hSin_sub_shell hv
    rw [hCarrier_all]
    refine ⟨⟨hMaps_βin hv_sh, ?_, ?_⟩, ?_, ?_⟩
    · rw [hInv_βin v hv_sh]; exact hv.1.1
    · rw [hInv_βin v hv_sh]; linarith [hv.1.2]
    · rw [hInv_βin v hv_sh]; exact hv.2.1
    · rw [hInv_βin v hv_sh]; exact hv.2.2

  have hCout_sub_Zout : C_out ⊆ Z_out := by
    refine Set.image_mono ?_
    rintro u ⟨hu_bdry, hu0, hu1⟩
    have hd : plTorusDist u = 29 / 64 := hu_bdry
    exact ⟨⟨by linarith, le_of_eq hd⟩, hu0, hu1⟩

  have hCin_sub_Zin : C_in ⊆ Z_in := by
    refine Set.image_mono ?_
    rintro v ⟨hv_bdry, hv0, hv1⟩
    have hd : plTorusDist v = 19 / 64 := hv_bdry
    exact ⟨⟨le_of_eq hd.symm, by linarith⟩, hv0, hv1⟩

  have hPre_Zout : IsPreconnected Z_out :=
    (hSlicePreconn (57 / 128 - 1 / 256) (29 / 64) (by norm_num) (by norm_num) (by norm_num)).image
      β_out (hCont_βout.mono hSout_sub_shell)

  have hPre_Zin : IsPreconnected Z_in :=
    (hSlicePreconn (19 / 64) (39 / 128 + 1 / 256) (by norm_num) (by norm_num) (by norm_num)).image
      β_in (hCont_βin.mono hSin_sub_shell)

  have hZout_sub_K₀ : Z_out ⊆ annSurfCarrier K₀ :=
    hAbsorb Z_out hPre_Zout hZout_in_all
      ⟨y_base, hCout_sub_Zout hy_base_Cout, ⟨t₀, ht₀_K₀, hy_base_t₀⟩⟩
  have hCout_sub_K₀ : C_out ⊆ annSurfCarrier K₀ :=
    Set.Subset.trans hCout_sub_Zout hZout_sub_K₀

  have hSurf₀_sub_all : annSurfCarrier K₀ ⊆ annSurfCarrier K_all := by
    rintro y ⟨t, ht, hy⟩
    exact ⟨t, hSub_K₀ t ht, hy⟩

  
  have hCin_meets_K₀ : (C_in ∩ annSurfCarrier K₀).Nonempty := by
    by_contra hCin_disj
    rw [Set.not_nonempty_iff_eq_empty] at hCin_disj
    have hBdry_only_out : annBdryCarrier K₀ = C_out := by
      rw [hBdry_K₀, hBdry_all, Set.union_inter_distrib_right,
        Set.inter_eq_left.mpr hCout_sub_K₀, hCin_disj, Set.union_empty]
    let badZ : List ℝ := (K₀.flatMap fun t => [t.1, t.2.1, t.2.2]).map fun v => (Φ_col v) 2
    obtain ⟨z_ray, hz_Ioo, hz_not_bad⟩ :=
      ((Set.Ioo_infinite (show (-(1 / 64 : ℝ)) < 1 / 64 by norm_num)).sdiff
        (List.finite_toSet badZ)).nonempty
    have hz_abs : |z_ray| < 1 / 64 := abs_lt.mpr ⟨hz_Ioo.1, hz_Ioo.2⟩
    let F₂ : R3 → ℝ × ℝ := fun y => ((Φ_col y) 0, (Φ_col y) 2)
    let pi02 : R3 →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun u => (u 0, u 2)
      map_add' := fun u v => by ext <;> simp only [Prod.mk_add_mk, PiLp.add_apply]
      map_smul' := fun r u => by ext <;> simp only [Prod.smul_mk, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    }
    have hAff_F₂ : ∀ t ∈ K₀, ∃ L : R3 →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn F₂ L (annTriSet t) := by
      intro t ht
      obtain ⟨A, hA⟩ := hAff_all t (hSub_K₀ t ht)
      refine ⟨pi02.toAffineMap.comp A, fun y hy => ?_⟩
      change ((Φ_col y) 0, (Φ_col y) 2) = pi02 (A y)
      rw [hA hy]
      rfl
    have hVertAvoidZ : ∀ t ∈ K₀, ∀ v ∈ triVerts t, (F₂ v).2 ≠ z_ray := by
      intro t ht v hv hEq
      have hv_list : v ∈ [t.1, t.2.1, t.2.2] := by
        simpa only [triVerts, Set.mem_insert_iff, Set.mem_singleton_iff,
          List.mem_cons, List.not_mem_nil, or_false] using hv
      exact hz_not_bad (List.mem_map.mpr
        ⟨v, List.mem_flatMap.mpr ⟨t, ht, hv_list⟩, hEq⟩)
    have hSurfAvoidOrigin : ∀ y ∈ annSurfCarrier K₀, (F₂ y).2 = z_ray → (F₂ y).1 ≠ 2 := by
      intro y hy₀ hy_z h_eq2
      have hy_all := hSurf₀_sub_all hy₀
      rw [hCarrier_all] at hy_all
      rcases hy_all with ⟨⟨_, h_dist_lo, _⟩, _, hy1_c⟩
      have hu0 : (Φ_col y) 0 = 2 := h_eq2
      have hu2 : (Φ_col y) 2 = z_ray := hy_z
      have h_max01 : max (|(Φ_col y) 0|) (|(Φ_col y) 1|) = 2 := by
        rw [hu0, hy1_c, show |(2 : ℝ)| = 2 by norm_num]
        exact max_eq_left (by linarith)
      have h_dist_eq : plTorusDist (Φ_col y) = |z_ray| := by
        unfold plTorusDist
        rw [h_max01, hu2, sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      rw [h_dist_eq] at h_dist_lo
      linarith
    let u_east : R3 := BraidClosure.mkR3 (2 + 29 / 64) c z_ray
    have hu_east_props := hEastPt (29 / 64) z_ray (by norm_num) (by linarith)
    have hu_east_Cout_dom : u_east ∈ {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} := by
      refine ⟨hu_east_props.2.2.2, ?_, hu_east_props.2.1⟩
      rw [hu_east_props.1]; norm_num
    have hu_east_sh : u_east ∈ plTorusShell (7 / 16) (1 / 2) :=
      ⟨by rw [hu_east_props.2.2.2]; norm_num, by rw [hu_east_props.2.2.2]; norm_num⟩
    let p_hit : R3 := β_out u_east
    have hp_hit_bdry : p_hit ∈ annBdryCarrier K₀ := by
      rw [hBdry_only_out]
      exact Set.mem_image_of_mem β_out hu_east_Cout_dom
    have hp_hit_F₂ : F₂ p_hit = (2 + 29 / 64, z_ray) := by
      dsimp only [F₂, p_hit]
      rw [hInv_βout u_east hu_east_sh, hu_east_props.1, hu_east_props.2.2.1]
    have hHitUnique : ∀ y ∈ annBdryCarrier K₀, (F₂ y).2 = z_ray → (2 : ℝ) < (F₂ y).1 →
        y = p_hit := by
      intro y hy_bdry hy_z hy_x
      rw [hBdry_only_out] at hy_bdry
      rcases hy_bdry with ⟨u, ⟨hu_bdry, hu0, hu1⟩, rfl⟩
      have hd_u : plTorusDist u = 29 / 64 := hu_bdry
      have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
      dsimp only [F₂] at hy_z hy_x
      rw [hInv_βout u hu_sh] at hy_z hy_x
      have h_max01 : max (|u 0|) (|u 1|) = u 0 := by
        rw [abs_of_nonneg hu0, hu1]
        exact max_eq_left (by linarith)
      have hu0_eq : u 0 = 2 + 29 / 64 := by
        unfold plTorusDist at hd_u
        rw [h_max01, hy_z, abs_of_pos (by linarith : 0 < u 0 - 2)] at hd_u
        have h_gt : |z_ray| < 29 / 64 := by linarith
        rcases le_total (u 0 - 2) |z_ray| with hle | hge
        · rw [max_eq_right hle] at hd_u; linarith
        · rw [max_eq_left hge] at hd_u; linarith
      have hu_eq : u = u_east := by
        ext i
        fin_cases i
        · change u 0 = u_east 0; rw [hu0_eq, hu_east_props.1]
        · change u 1 = u_east 1; rw [hu1, hu_east_props.2.1]
        · change u 2 = u_east 2; rw [hy_z, hu_east_props.2.2.1]
      rw [hu_eq]
    exact hRayObstruction K₀ F₂ z_ray p_hit hSurf₀ hAff_F₂ hVertAvoidZ hSurfAvoidOrigin
      hp_hit_bdry (by rw [hp_hit_F₂]) (by rw [hp_hit_F₂]; norm_num) hHitUnique

  
  have hZin_sub_K₀ : Z_in ⊆ annSurfCarrier K₀ :=
    hAbsorb Z_in hPre_Zin hZin_in_all
      (hCin_meets_K₀.mono (Set.inter_subset_inter_left _ hCin_sub_Zin))
  have hCin_sub_K₀ : C_in ⊆ annSurfCarrier K₀ :=
    Set.Subset.trans hCin_sub_Zin hZin_sub_K₀

  refine ⟨K₀, hc_Ioo, ?_, hSurf₀, hPre₀, ?_, ?_, ?_, ?_⟩
  · intro hNil
    rw [hNil] at ht₀_K₀
    exact List.not_mem_nil ht₀_K₀
  · intro y hy₀
    have hy_all := hSurf₀_sub_all hy₀
    rw [hCarrier_all] at hy_all
    exact hy_all.1
  · rw [hBdry_K₀, hBdry_all]
    exact Set.inter_eq_left.mpr (Set.union_subset hCout_sub_K₀ hCin_sub_K₀)
  · refine ⟨1 / 256, by norm_num, le_rfl, ?_, ?_⟩
    · ext y
      constructor
      · rintro ⟨hy₀, hlo⟩
        have hy_all := hSurf₀_sub_all hy₀
        rw [hCarrier_all] at hy_all
        rcases hy_all with ⟨⟨hyW, _, hhi⟩, hu0, hu1⟩
        have h_inv : β_out (Φ_col y) = y := hInvOut_strict y hyW (by linarith)
        exact ⟨Φ_col y, ⟨⟨hlo, hhi⟩, hu0, hu1⟩, h_inv⟩
      · rintro ⟨u, hu, rfl⟩
        have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := hSout_sub_shell hu
        refine ⟨hZout_sub_K₀ (Set.mem_image_of_mem β_out hu), ?_⟩
        rw [hInv_βout u hu_sh]
        exact hu.1.1
    · ext y
      constructor
      · rintro ⟨hy₀, hhi⟩
        have hy_all := hSurf₀_sub_all hy₀
        rw [hCarrier_all] at hy_all
        rcases hy_all with ⟨⟨hyW, hlo, _⟩, hv0, hv1⟩
        have h_inv : β_in (Φ_col y) = y := hInvIn_strict y hyW (by linarith)
        exact ⟨Φ_col y, ⟨⟨hlo, hhi⟩, hv0, hv1⟩, h_inv⟩
      · rintro ⟨v, hv, rfl⟩
        have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := hSin_sub_shell hv
        refine ⟨hZin_sub_K₀ (Set.mem_image_of_mem β_in hv), ?_⟩
        rw [hInv_βin v hv_sh]
        exact hv.1.2
  · exact fun t ht => hColDet_all t (hSub_K₀ t ht)


theorem transverse_meridional_pullback_surface (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col : R3 → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hPreconn_W : IsPreconnected (V_out \ O_sub))
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16)) :
    ∃ (c : ℝ) (K₀ : List AnnTri3),
      IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K₀ :=
by
  obtain ⟨R_box, planes, sigs_W, sigs_mid, hArr⟩ :=
    subshell_collar_adapted_chamber_partition V_out O_in N_in O_sub cells_W σ_ori β_out β_in Φ_col
      hComp_V hOpen_Osub hSub_Osub hSub_Nin hSub_Oin hInt_W hSub_mid hPart_W hσ_ori
      hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
  let badVals : List ℝ := (pullbackArrVerts R_box planes).map fun v => (Φ_col v) 1
  have hInf_Ioo : (Set.Ioo (-(1 / 64 : ℝ)) (1 / 64)).Infinite :=
    Set.Ioo_infinite (by norm_num)
  have hFin_bad : {t : ℝ | t ∈ badVals}.Finite :=
    List.finite_toSet badVals
  obtain ⟨c, hc_mem⟩ := (hInf_Ioo.sdiff hFin_bad).nonempty
  rcases hc_mem with ⟨hc_Ioo, hc_not_bad⟩
  have hc_gen : ∀ v ∈ pullbackArrVerts R_box planes, (Φ_col v) 1 ≠ c := by
    intro v hv hEq
    exact hc_not_bad (List.mem_map.mpr ⟨v, hv, hEq⟩)
  obtain ⟨K_all, hSurf_all, hCarrier_all, hBdry_all, hAff_all, hColDet_all⟩ :=
    arrangement_slice_oriented_surface_and_bdry convex_slice_polygon_centroid_triangulation
      V_out O_in N_in O_sub σ_ori β_out β_in Φ_col R_box planes sigs_W sigs_mid c
      hInt_W hSub_mid hσ_ori
      hOri_βout.1 hInj_βout hMaps_βout
      hOri_βin.1 hInj_βin hMaps_βin
      hPA_Φcol.1 hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
      hArr hc_Ioo hc_gen
  obtain ⟨K₀, hK₀⟩ :=
    oriented_surf_component_extraction_and_winding_span V_out O_sub β_out β_in Φ_col c K_all
      hOri_βout.1 hMaps_βout hOri_βin.1 hMaps_βin hDisj_β
      hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
      hc_Ioo hSurf_all hCarrier_all hBdry_all hAff_all hColDet_all
  exact ⟨c, K₀, hK₀⟩


theorem planar_frame_collar_sectors_and_ray_germs : (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      (∀ r₁ r₂ : ℝ, 1 / 4 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c r₁ r₂ ∧
        ∀ u ∈ planarFrame c r₁ r₂, plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
      (∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrameBdry c r)) ∧
    (∀ (p₀ p₁ p₂ : R3) (c r_c : ℝ),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      (let U := convexHull ℝ ({p₀, p₁, p₂} : Set R3)
       (∀ u ∈ U, u 1 = c) →
       ((∀ u ∈ U, u 0 ≤ 2) ∨ (∀ u ∈ U, 2 ≤ u 0)) →
       ((∀ u ∈ U, u 2 ≤ 0) ∨ (∀ u ∈ U, 0 ≤ u 2)) →
       ((∀ u ∈ U, u 0 - 2 ≤ u 2) ∨ (∀ u ∈ U, u 2 ≤ u 0 - 2)) →
       ((∀ u ∈ U, u 0 - 2 ≤ -(u 2)) ∨ (∀ u ∈ U, -(u 2) ≤ u 0 - 2)) →
       ¬ (∀ u ∈ U, max (|u 0 - 2|) (|u 2|) = r_c))) ∧
    (∀ c r : ℝ, 0 < r →
      ∀ u_v ∈ planarFrameBdry c r,
        ∃ d₁ d₂ : R3, ∀ w : R3, w ≠ u_v →
          segment ℝ u_v w ⊆ planarFrameBdry c r →
          ∃ s : ℝ, 0 < s ∧ (w - u_v = s • d₁ ∨ w - u_v = s • d₂)) :=
by
  let e_x : R3 := BraidClosure.mkR3 1 0 0
  let e_z : R3 := BraidClosure.mkR3 0 0 1
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩
    have hShellToFrame : ∀ u : R3, plTorusDist u ≤ 1 / 2 → 0 ≤ u 0 → u 1 = c →
        plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      intro u hd hu0 hu1
      have hd' : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 1 / 2 := hd
      have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 :=
        le_trans (le_max_left _ _) hd'
      have h2 : (3 / 2 : ℝ) ≤ max (|u 0|) (|u 1|) := by
        linarith [(abs_le.mp h1).1]
      have hu1_abs : |u 1| < 1 / 64 := by
        rw [hu1]
        exact hc_abs
      rcases max_choice (|u 0|) (|u 1|) with hmax | hmax
      · unfold plTorusDist
        rw [hmax, abs_of_nonneg hu0]
      · exfalso
        linarith
    have hFrameToShell : ∀ u : R3, max (|u 0 - 2|) (|u 2|) ≤ 1 / 2 → u 1 = c →
        0 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      intro u hf hu1
      have h1 : |u 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hf
      have hu0_ge : (3 / 2 : ℝ) ≤ u 0 := by linarith [(abs_le.mp h1).1]
      have hu0 : 0 ≤ u 0 := by linarith
      have hu1_abs : |u 1| < 1 / 64 := by
        rw [hu1]
        exact hc_abs
      have hu0_abs : |u 0| = u 0 := abs_of_nonneg hu0
      have hmax : max (|u 0|) (|u 1|) = u 0 := by
        rw [hu0_abs]
        exact max_eq_left (by linarith)
      refine ⟨hu0, ?_⟩
      unfold plTorusDist
      rw [hmax]
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ _hr₁ _hr₁₂ hr₂
      refine ⟨?_, ?_⟩
      · refine Set.Subset.antisymm ?_ ?_
        · rintro u ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩
          have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
            hShellToFrame u (le_trans hu_hi hr₂) hu0 hu1
          rw [hd] at hu_lo hu_hi
          exact ⟨hu_lo, hu_hi, hu1⟩
        · rintro u ⟨hf_lo, hf_hi, hu1⟩
          obtain ⟨hu0, hd⟩ := hFrameToShell u (le_trans hf_hi hr₂) hu1
          refine ⟨⟨?_, ?_⟩, hu0, hu1⟩
          · rw [hd]; exact hf_lo
          · rw [hd]; exact hf_hi
      · intro u hu
        exact (hFrameToShell u (le_trans hu.2.1 hr₂) hu.2.2).2
    · intro r _hr_lo hr_hi
      refine Set.Subset.antisymm ?_ ?_
      · rintro u ⟨hu_eq, hu0, hu1⟩
        have hu_dist : plTorusDist u = r := hu_eq
        have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
          hShellToFrame u (by linarith) hu0 hu1
        exact ⟨hd.symm.trans hu_dist, hu1⟩
      · rintro u ⟨hf_eq, hu1⟩
        obtain ⟨hu0, hd⟩ := hFrameToShell u (by linarith) hu1
        exact ⟨hd.trans hf_eq, hu0, hu1⟩
  · intro p₀ p₁ p₂ c r_c hNC
    dsimp only
    intro hU1 hSec0 hSec2 hSecM1 hSecM2 hConst
    let U : Set R3 := convexHull ℝ ({p₀, p₁, p₂} : Set R3)
    have hCoordConst : (∃ a : ℝ, ∀ u ∈ U, u 0 = a) ∨ (∃ b : ℝ, ∀ u ∈ U, u 2 = b) := by
      rcases hSec0 with h0_le | h0_ge <;> rcases hSec2 with h2_le | h2_ge
      · rcases hSecM1 with hm1 | hm1
        · left
          refine ⟨2 - r_c, fun u hu => ?_⟩
          have hx : |u 0 - 2| = -(u 0 - 2) := abs_of_nonpos (by linarith [h0_le u hu])
          have hz : |u 2| = -(u 2) := abs_of_nonpos (h2_le u hu)
          have hmax : max (|u 0 - 2|) (|u 2|) = -(u 0 - 2) := by
            rw [hx, hz]
            exact max_eq_left (by linarith [hm1 u hu])
          linarith [hConst u hu]
        · right
          refine ⟨-r_c, fun u hu => ?_⟩
          have hx : |u 0 - 2| = -(u 0 - 2) := abs_of_nonpos (by linarith [h0_le u hu])
          have hz : |u 2| = -(u 2) := abs_of_nonpos (h2_le u hu)
          have hmax : max (|u 0 - 2|) (|u 2|) = -(u 2) := by
            rw [hx, hz]
            exact max_eq_right (by linarith [hm1 u hu])
          linarith [hConst u hu]
      · rcases hSecM2 with hm2 | hm2
        · left
          refine ⟨2 - r_c, fun u hu => ?_⟩
          have hx : |u 0 - 2| = -(u 0 - 2) := abs_of_nonpos (by linarith [h0_le u hu])
          have hz : |u 2| = u 2 := abs_of_nonneg (h2_ge u hu)
          have hmax : max (|u 0 - 2|) (|u 2|) = -(u 0 - 2) := by
            rw [hx, hz]
            exact max_eq_left (by linarith [hm2 u hu])
          linarith [hConst u hu]
        · right
          refine ⟨r_c, fun u hu => ?_⟩
          have hx : |u 0 - 2| = -(u 0 - 2) := abs_of_nonpos (by linarith [h0_le u hu])
          have hz : |u 2| = u 2 := abs_of_nonneg (h2_ge u hu)
          have hmax : max (|u 0 - 2|) (|u 2|) = u 2 := by
            rw [hx, hz]
            exact max_eq_right (by linarith [hm2 u hu])
          linarith [hConst u hu]
      · rcases hSecM2 with hm2 | hm2
        · right
          refine ⟨-r_c, fun u hu => ?_⟩
          have hx : |u 0 - 2| = u 0 - 2 := abs_of_nonneg (by linarith [h0_ge u hu])
          have hz : |u 2| = -(u 2) := abs_of_nonpos (h2_le u hu)
          have hmax : max (|u 0 - 2|) (|u 2|) = -(u 2) := by
            rw [hx, hz]
            exact max_eq_right (by linarith [hm2 u hu])
          linarith [hConst u hu]
        · left
          refine ⟨2 + r_c, fun u hu => ?_⟩
          have hx : |u 0 - 2| = u 0 - 2 := abs_of_nonneg (by linarith [h0_ge u hu])
          have hz : |u 2| = -(u 2) := abs_of_nonpos (h2_le u hu)
          have hmax : max (|u 0 - 2|) (|u 2|) = u 0 - 2 := by
            rw [hx, hz]
            exact max_eq_left (by linarith [hm2 u hu])
          linarith [hConst u hu]
      · rcases hSecM1 with hm1 | hm1
        · right
          refine ⟨r_c, fun u hu => ?_⟩
          have hx : |u 0 - 2| = u 0 - 2 := abs_of_nonneg (by linarith [h0_ge u hu])
          have hz : |u 2| = u 2 := abs_of_nonneg (h2_ge u hu)
          have hmax : max (|u 0 - 2|) (|u 2|) = u 2 := by
            rw [hx, hz]
            exact max_eq_right (hm1 u hu)
          linarith [hConst u hu]
        · left
          refine ⟨2 + r_c, fun u hu => ?_⟩
          have hx : |u 0 - 2| = u 0 - 2 := abs_of_nonneg (by linarith [h0_ge u hu])
          have hz : |u 2| = u 2 := abs_of_nonneg (h2_ge u hu)
          have hmax : max (|u 0 - 2|) (|u 2|) = u 0 - 2 := by
            rw [hx, hz]
            exact max_eq_left (hm1 u hu)
          linarith [hConst u hu]
    rcases hCoordConst with ⟨a, ha⟩ | ⟨b, hb⟩
    · apply hNC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      let q₀ : R3 := BraidClosure.mkR3 a c 0
      refine ⟨q₀, e_z, fun p hp => ⟨p 2, ?_⟩⟩
      have hpU : p ∈ U := subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) hp
      have hp0 : p 0 = a := ha p hpU
      have hp1 : p 1 = c := hU1 p hpU
      rw [vadd_eq_add]
      ext i
      fin_cases i
      · change p 0 = (p 2 • e_z + q₀) 0
        simp [e_z, q₀, BraidClosure.mkR3, hp0]
      · change p 1 = (p 2 • e_z + q₀) 1
        simp [e_z, q₀, BraidClosure.mkR3, hp1]
      · change p 2 = (p 2 • e_z + q₀) 2
        simp [e_z, q₀, BraidClosure.mkR3]
    · apply hNC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      let q₀ : R3 := BraidClosure.mkR3 0 c b
      refine ⟨q₀, e_x, fun p hp => ⟨p 0, ?_⟩⟩
      have hpU : p ∈ U := subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) hp
      have hp1 : p 1 = c := hU1 p hpU
      have hp2 : p 2 = b := hb p hpU
      rw [vadd_eq_add]
      ext i
      fin_cases i
      · change p 0 = (p 0 • e_x + q₀) 0
        simp [e_x, q₀, BraidClosure.mkR3]
      · change p 1 = (p 0 • e_x + q₀) 1
        simp [e_x, q₀, BraidClosure.mkR3, hp1]
      · change p 2 = (p 0 • e_x + q₀) 2
        simp [e_x, q₀, BraidClosure.mkR3, hp2]
  · intro c r hr u_v huv
    have huv_max : max (|u_v 0 - 2|) (|u_v 2|) = r := huv.1
    have huv_1 : u_v 1 = c := huv.2
    let x_v : ℝ := u_v 0 - 2
    let z_v : ℝ := u_v 2
    have hxv_le : |x_v| ≤ r := by
      dsimp only [x_v]
      linarith [le_max_left (|u_v 0 - 2|) (|u_v 2|)]
    have hzv_le : |z_v| ≤ r := by
      dsimp only [z_v]
      linarith [le_max_right (|u_v 0 - 2|) (|u_v 2|)]
    have hMidExtreme : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r →
        |(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b| = r → b = a ∧ |a| = r := by
      intro a b ha hb hmid
      rcases abs_le.mp ha with ⟨ha_lo, ha_hi⟩
      rcases abs_le.mp hb with ⟨hb_lo, hb_hi⟩
      rcases eq_or_eq_neg_of_abs_eq hmid with hpos | hneg
      · have ha_eq : a = r := by linarith
        have hb_eq : b = r := by linarith
        refine ⟨by linarith, ?_⟩
        rw [ha_eq, abs_of_pos hr]
      · have ha_eq : a = -r := by linarith
        have hb_eq : b = -r := by linarith
        refine ⟨by linarith, ?_⟩
        rw [ha_eq, abs_neg, abs_of_pos hr]
    have hSegAxis : ∀ w : R3, w ≠ u_v → segment ℝ u_v w ⊆ planarFrameBdry c r →
        (|x_v + (w 0 - u_v 0)| ≤ r ∧ |z_v + (w 2 - u_v 2)| ≤ r) ∧
        (((w 0 - u_v 0) = 0 ∧ (w 2 - u_v 2) ≠ 0 ∧ |x_v| = r ∧ w - u_v = (w 2 - u_v 2) • e_z) ∨
         ((w 2 - u_v 2) = 0 ∧ (w 0 - u_v 0) ≠ 0 ∧ |z_v| = r ∧ w - u_v = (w 0 - u_v 0) • e_x)) := by
      intro w hw_ne hseg
      let dx : ℝ := w 0 - u_v 0
      let dz : ℝ := w 2 - u_v 2
      have hw : w ∈ planarFrameBdry c r := hseg (right_mem_segment ℝ u_v w)
      have hw_max : max (|w 0 - 2|) (|w 2|) = r := hw.1
      have hw_1 : w 1 = c := hw.2
      have hw0_le : |w 0 - 2| ≤ r := by linarith [le_max_left (|w 0 - 2|) (|w 2|)]
      have hw2_le : |w 2| ≤ r := by linarith [le_max_right (|w 0 - 2|) (|w 2|)]
      have hx_sum : x_v + dx = w 0 - 2 := by dsimp only [x_v, dx]; ring
      have hz_sum : z_v + dz = w 2 := by dsimp only [z_v, dz]; ring
      have hbd_x : |x_v + dx| ≤ r := by rwa [hx_sum]
      have hbd_z : |z_v + dz| ≤ r := by rwa [hz_sum]
      have hw_sub : w - u_v = dx • e_x + dz • e_z := by
        ext i
        fin_cases i
        · change (w - u_v) 0 = (dx • e_x + dz • e_z) 0
          simp [dx, e_x, e_z, BraidClosure.mkR3]
        · change (w - u_v) 1 = (dx • e_x + dz • e_z) 1
          simp [e_x, e_z, BraidClosure.mkR3, hw_1, huv_1]
        · change (w - u_v) 2 = (dx • e_x + dz • e_z) 2
          simp [dz, e_x, e_z, BraidClosure.mkR3]
      have hnot_both_zero : ¬ (dx = 0 ∧ dz = 0) := by
        rintro ⟨hdx0, hdz0⟩
        apply sub_ne_zero.mpr hw_ne
        rw [hw_sub, hdx0, hdz0, zero_smul, zero_smul, add_zero]
      let m : R3 := (1 / 2 : ℝ) • u_v + (1 / 2 : ℝ) • w
      have hm_seg : m ∈ segment ℝ u_v w := by
        rw [segment_eq_image₂]
        exact ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
      have hm_max : max (|m 0 - 2|) (|m 2|) = r := (hseg hm_seg).1
      have hm0 : m 0 - 2 = (1 / 2 : ℝ) * x_v + (1 / 2 : ℝ) * (w 0 - 2) := by
        have h : m 0 = (1 / 2 : ℝ) * u_v 0 + (1 / 2 : ℝ) * w 0 := by
          simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h]
        dsimp only [x_v]
        ring
      have hm2 : m 2 = (1 / 2 : ℝ) * z_v + (1 / 2 : ℝ) * w 2 := by
        simp only [m, z_v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨⟨hbd_x, hbd_z⟩, ?_⟩
      rcases max_choice (|m 0 - 2|) (|m 2|) with hmc | hmc
      · left
        have hm0_abs : |(1 / 2 : ℝ) * x_v + (1 / 2 : ℝ) * (w 0 - 2)| = r := by
          rw [← hm0, ← hmc, hm_max]
        obtain ⟨hbx_eq, hxv_abs⟩ := hMidExtreme x_v (w 0 - 2) hxv_le hw0_le hm0_abs
        have hdx0 : dx = 0 := by
          dsimp only [dx, x_v] at hbx_eq ⊢
          linarith
        have hdz_ne : dz ≠ 0 := fun hdz0 => hnot_both_zero ⟨hdx0, hdz0⟩
        refine ⟨hdx0, hdz_ne, hxv_abs, ?_⟩
        rw [hw_sub, hdx0, zero_smul, zero_add]
      · right
        have hm2_abs : |(1 / 2 : ℝ) * z_v + (1 / 2 : ℝ) * w 2| = r := by
          rw [← hm2, ← hmc, hm_max]
        obtain ⟨hbz_eq, hzv_abs⟩ := hMidExtreme z_v (w 2) hzv_le hw2_le hm2_abs
        have hdz0 : dz = 0 := by
          dsimp only [dz, z_v] at hbz_eq ⊢
          linarith
        have hdx_ne : dx ≠ 0 := fun hdx0 => hnot_both_zero ⟨hdx0, hdz0⟩
        refine ⟨hdz0, hdx_ne, hzv_abs, ?_⟩
        rw [hw_sub, hdz0, zero_smul, add_zero]
    have hBiRay : ∀ (v : R3) (δ : ℝ), δ ≠ 0 →
        ∃ s : ℝ, 0 < s ∧ (δ • v = s • v ∨ δ • v = s • (-v)) := by
      intro v δ hδ
      rcases lt_or_gt_of_ne hδ with hneg | hpos
      · refine ⟨-δ, by linarith, Or.inr ?_⟩
        simp only [smul_neg, neg_smul, neg_neg]
      · exact ⟨δ, hpos, Or.inl rfl⟩
    have hPosRay : ∀ (v : R3) (a δ : ℝ), a = r → |a + δ| ≤ r → δ ≠ 0 →
        ∃ s : ℝ, 0 < s ∧ δ • v = s • (-v) := by
      intro v a δ ha hbd hδ
      have hle : δ ≤ 0 := by linarith [(abs_le.mp hbd).2]
      have hlt : δ < 0 := lt_of_le_of_ne hle hδ
      refine ⟨-δ, by linarith, ?_⟩
      simp only [smul_neg, neg_smul, neg_neg]
    have hNegRay : ∀ (v : R3) (a δ : ℝ), a = -r → |a + δ| ≤ r → δ ≠ 0 →
        ∃ s : ℝ, 0 < s ∧ δ • v = s • v := by
      intro v a δ ha hbd hδ
      have hge : 0 ≤ δ := by linarith [(abs_le.mp hbd).1]
      have hgt : 0 < δ := lt_of_le_of_ne hge hδ.symm
      exact ⟨δ, hgt, rfl⟩
    rcases lt_or_eq_of_le hxv_le with hxv_lt | hxv_eq <;>
      rcases lt_or_eq_of_le hzv_le with hzv_lt | hzv_eq
    · exfalso
      have hlt : max (|x_v|) (|z_v|) < r := max_lt hxv_lt hzv_lt
      dsimp only [x_v, z_v] at hlt
      linarith
    · refine ⟨e_x, -e_x, fun w hw_ne hseg => ?_⟩
      obtain ⟨_, ⟨_, _, hxv_abs, _⟩ | ⟨_, hdx_ne, _, hw_eq⟩⟩ := hSegAxis w hw_ne hseg
      · exfalso; linarith
      · rw [hw_eq]
        exact hBiRay e_x (w 0 - u_v 0) hdx_ne
    · refine ⟨e_z, -e_z, fun w hw_ne hseg => ?_⟩
      obtain ⟨_, ⟨_, hdz_ne, _, hw_eq⟩ | ⟨_, _, hzv_abs, _⟩⟩ := hSegAxis w hw_ne hseg
      · rw [hw_eq]
        exact hBiRay e_z (w 2 - u_v 2) hdz_ne
      · exfalso; linarith
    · rcases eq_or_eq_neg_of_abs_eq hxv_eq with hxv | hxv <;>
        rcases eq_or_eq_neg_of_abs_eq hzv_eq with hzv | hzv
      · refine ⟨-e_z, -e_x, fun w hw_ne hseg => ?_⟩
        obtain ⟨⟨hbd_x, hbd_z⟩, ⟨_, hdz_ne, _, hw_eq⟩ | ⟨_, hdx_ne, _, hw_eq⟩⟩ :=
          hSegAxis w hw_ne hseg
        · obtain ⟨s, hs, hray⟩ := hPosRay e_z z_v (w 2 - u_v 2) hzv hbd_z hdz_ne
          exact ⟨s, hs, Or.inl (hw_eq.trans hray)⟩
        · obtain ⟨s, hs, hray⟩ := hPosRay e_x x_v (w 0 - u_v 0) hxv hbd_x hdx_ne
          exact ⟨s, hs, Or.inr (hw_eq.trans hray)⟩
      · refine ⟨e_z, -e_x, fun w hw_ne hseg => ?_⟩
        obtain ⟨⟨hbd_x, hbd_z⟩, ⟨_, hdz_ne, _, hw_eq⟩ | ⟨_, hdx_ne, _, hw_eq⟩⟩ :=
          hSegAxis w hw_ne hseg
        · obtain ⟨s, hs, hray⟩ := hNegRay e_z z_v (w 2 - u_v 2) hzv hbd_z hdz_ne
          exact ⟨s, hs, Or.inl (hw_eq.trans hray)⟩
        · obtain ⟨s, hs, hray⟩ := hPosRay e_x x_v (w 0 - u_v 0) hxv hbd_x hdx_ne
          exact ⟨s, hs, Or.inr (hw_eq.trans hray)⟩
      · refine ⟨-e_z, e_x, fun w hw_ne hseg => ?_⟩
        obtain ⟨⟨hbd_x, hbd_z⟩, ⟨_, hdz_ne, _, hw_eq⟩ | ⟨_, hdx_ne, _, hw_eq⟩⟩ :=
          hSegAxis w hw_ne hseg
        · obtain ⟨s, hs, hray⟩ := hPosRay e_z z_v (w 2 - u_v 2) hzv hbd_z hdz_ne
          exact ⟨s, hs, Or.inl (hw_eq.trans hray)⟩
        · obtain ⟨s, hs, hray⟩ := hNegRay e_x x_v (w 0 - u_v 0) hxv hbd_x hdx_ne
          exact ⟨s, hs, Or.inr (hw_eq.trans hray)⟩
      · refine ⟨e_z, e_x, fun w hw_ne hseg => ?_⟩
        obtain ⟨⟨hbd_x, hbd_z⟩, ⟨_, hdz_ne, _, hw_eq⟩ | ⟨_, hdx_ne, _, hw_eq⟩⟩ :=
          hSegAxis w hw_ne hseg
        · obtain ⟨s, hs, hray⟩ := hNegRay e_z z_v (w 2 - u_v 2) hzv hbd_z hdz_ne
          exact ⟨s, hs, Or.inl (hw_eq.trans hray)⟩
        · obtain ⟨s, hs, hray⟩ := hNegRay e_x x_v (w 0 - u_v 0) hxv hbd_x hdx_ne
          exact ⟨s, hs, Or.inr (hw_eq.trans hray)⟩


theorem slice_clamp_continuity_and_band_retraction : (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      Continuous (fun p : ℝ × R3 => sliceClamp p.1 c p.2) ∧
      ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
          0 ≤ u 0 → u 1 = c →
          0 ≤ (sliceClamp r_tgt c u) 0 ∧
          (sliceClamp r_tgt c u) 1 = c ∧
          sliceClamp r_tgt c u ∈ planarFrameBdry c r_tgt ∧
          plTorusDist (sliceClamp r_tgt c u) = r_tgt ∧
          (plTorusDist u = r_tgt → sliceClamp r_tgt c u = u)) ∧
    (∀ (V_out O_sub X : Set R3) (β_out β_in Φ_col : R3 → R3) (c δ_col r_a r_b : ℝ),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 ≤ r_a →
      r_a ≤ 39 / 128 + δ_col / 2 →
      57 / 128 - δ_col / 2 ≤ r_b →
      r_b ≤ 57 / 128 →
      X.Nonempty →
      IsClosed X →
      IsPreconnected X →
      X ⊆ V_out \ O_sub →
      {y : R3 | y ∈ X ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ X ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      {y : R3 | y ∈ X ∧ r_a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_b}.Nonempty ∧
      IsPreconnected {y : R3 | y ∈ X ∧ r_a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_b}) :=
by
  classical
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  have hPart1 : ∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      Continuous (fun p : ℝ × R3 => sliceClamp p.1 c p.2) ∧
      ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
          0 ≤ u 0 → u 1 = c →
          0 ≤ (sliceClamp r_tgt c u) 0 ∧
          (sliceClamp r_tgt c u) 1 = c ∧
          sliceClamp r_tgt c u ∈ planarFrameBdry c r_tgt ∧
          plTorusDist (sliceClamp r_tgt c u) = r_tgt ∧
          (plTorusDist u = r_tgt → sliceClamp r_tgt c u = u) := by
    intro c hc
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩
    refine ⟨?_, ?_⟩
    · have hCont_r : Continuous (fun p : ℝ × R3 => max (plTorusDist p.2) (1 / 4)) :=
        (hCont_dist.comp continuous_snd).max continuous_const
      have hNe_r : ∀ p : ℝ × R3, max (plTorusDist p.2) (1 / 4) ≠ 0 :=
        fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      have hCont_lam : Continuous (fun p : ℝ × R3 => p.1 / max (plTorusDist p.2) (1 / 4)) :=
        continuous_fst.div hCont_r hNe_r
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [sliceClamp, BraidClosure.mkR3]
      · exact continuous_const.add
          (hCont_lam.mul (((hCont_coord 0).comp continuous_snd).sub continuous_const))
      · exact continuous_const
      · exact hCont_lam.mul ((hCont_coord 2).comp continuous_snd)
    · intro r_tgt ⟨hr_lo_t, hr_hi_t⟩ u ⟨hu_lo, hu_hi⟩ hu0 hu1
      have hM_sub : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu_hi
      have hM_lo : 3 / 2 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hM_sub).1]
      have hu1_lt : |u 1| < 1 / 64 := by rw [hu1]; exact hc_abs
      have hmax_u0 : max (|u 0|) (|u 1|) = u 0 := by
        rcases max_choice (|u 0|) (|u 1|) with h | h
        · rw [h, abs_of_nonneg hu0]
        · exfalso; linarith
      have hdist_u : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        dsimp only [plTorusDist]
        rw [hmax_u0]
      have hr_pos : 0 < plTorusDist u := by linarith
      have hr_ne : plTorusDist u ≠ 0 := ne_of_gt hr_pos
      have hr_safe : max (plTorusDist u) (1 / 4) = plTorusDist u := max_eq_left hu_lo
      let lam : ℝ := r_tgt / plTorusDist u
      have hlam_pos : 0 < lam := div_pos (by linarith) hr_pos
      have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
      have hw0 : (sliceClamp r_tgt c u) 0 = 2 + lam * (u 0 - 2) := by
        dsimp only [sliceClamp, lam]
        rw [hr_safe]
        rfl
      have hw1 : (sliceClamp r_tgt c u) 1 = c := rfl
      have hw2 : (sliceClamp r_tgt c u) 2 = lam * u 2 := by
        dsimp only [sliceClamp, lam]
        rw [hr_safe]
        rfl
      have hw_dist_raw : max (|(sliceClamp r_tgt c u) 0 - 2|) (|(sliceClamp r_tgt c u) 2|) = r_tgt := by
        rw [hw0, hw2, show 2 + lam * (u 0 - 2) - 2 = lam * (u 0 - 2) by ring,
          abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
          ← mul_max_of_nonneg _ _ hlam_nonneg, ← hdist_u]
        dsimp only [lam]
        exact div_mul_cancel₀ _ hr_ne
      have hw0_sub : |(sliceClamp r_tgt c u) 0 - 2| ≤ r_tgt := by
        linarith [le_max_left (|(sliceClamp r_tgt c u) 0 - 2|) (|(sliceClamp r_tgt c u) 2|)]
      have hw0_lo : 3 / 2 ≤ (sliceClamp r_tgt c u) 0 := by
        linarith [(abs_le.mp hw0_sub).1]
      have hw0_nonneg : 0 ≤ (sliceClamp r_tgt c u) 0 := by linarith
      have hmax_w0 : max (|(sliceClamp r_tgt c u) 0|) (|(sliceClamp r_tgt c u) 1|) =
          (sliceClamp r_tgt c u) 0 := by
        rw [abs_of_nonneg hw0_nonneg, hw1]
        exact max_eq_left (by linarith [le_of_lt hc_abs])
      refine ⟨hw0_nonneg, hw1, ⟨hw_dist_raw, hw1⟩, ?_, ?_⟩
      · dsimp only [plTorusDist]
        rw [hmax_w0]
        exact hw_dist_raw
      · intro hEq_r
        have hlam1 : lam = 1 := by
          dsimp only [lam]
          rw [← hEq_r, div_self hr_ne]
        ext i
        fin_cases i
        · change (sliceClamp r_tgt c u) 0 = u 0
          rw [hw0, hlam1]
          ring
        · change (sliceClamp r_tgt c u) 1 = u 1
          rw [hw1, hu1]
        · change (sliceClamp r_tgt c u) 2 = u 2
          rw [hw2, hlam1, one_mul]

  refine ⟨hPart1, ?_⟩
  intro V_out O_sub X β_out β_in Φ_col c δ_col r_a r_b
    hc hδ_pos hδ_le hr_a_lo hr_a_hi hr_b_lo hr_b_hi
    hX_ne hClosed_X hConn_X hX_sub_W
    hCol_out hCol_in
    hCont_βout hCont_βin hCont_Φcol _hMaps_Φcol
    hInv_βout hInv_βin

  obtain ⟨hCont_clamp_joint, hClamp_props⟩ := hPart1 c hc
  have hCont_sliceClamp : ∀ r_tgt : ℝ, Continuous (sliceClamp r_tgt c) := by
    intro r_tgt
    exact hCont_clamp_joint.comp (continuous_const.prodMk continuous_id)

  have hr_a_Icc : r_a ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hr_b_Icc : r_b ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩

  let ρ_sub : R3 → R3 := fun y =>
    if r_b < plTorusDist (Φ_col y) then
      β_out (sliceClamp r_b c (Φ_col y))
    else if plTorusDist (Φ_col y) < r_a then
      β_in (sliceClamp r_a c (Φ_col y))
    else
      y

  let X_mid : Set R3 := {y : R3 | y ∈ X ∧ r_a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_b}
  let X_out : Set R3 := {y : R3 | y ∈ X ∧ r_b ≤ plTorusDist (Φ_col y)}
  let X_in : Set R3 := {y : R3 | y ∈ X ∧ plTorusDist (Φ_col y) ≤ r_a}

  have hCont_rΦ_X : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) X :=
    hCont_dist.comp_continuousOn (hCont_Φcol.mono hX_sub_W)

  have hClosed_Xmid : IsClosed X_mid := by
    have hEq : X_mid = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r_a r_b := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Icc
  have hClosed_Xout : IsClosed X_out := by
    have hEq : X_out = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ici r_b := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Ici
  have hClosed_Xin : IsClosed X_in := by
    have hEq : X_in = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Iic r_a := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Iic

  have hX_union : X = (X_mid ∪ X_out) ∪ X_in := by
    ext y
    constructor
    · intro hy
      rcases le_total r_b (plTorusDist (Φ_col y)) with h_hi | h_hi
      · exact Or.inl (Or.inr ⟨hy, h_hi⟩)
      · rcases le_total (plTorusDist (Φ_col y)) r_a with h_lo | h_lo
        · exact Or.inr ⟨hy, h_lo⟩
        · exact Or.inl (Or.inl ⟨hy, h_lo, h_hi⟩)
    · rintro ((hmid | hout) | hin)
      · exact hmid.1
      · exact hout.1
      · exact hin.1

  have hXout_collar : ∀ y ∈ X_out,
      Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) ∧
      0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c ∧ β_out (Φ_col y) = y := by
    rintro y ⟨hyX, hy_hi⟩
    have hy_col : y ∈ {z : R3 | z ∈ X ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} :=
      ⟨hyX, by linarith⟩
    rw [hCol_out] at hy_col
    rcases hy_col with ⟨u, ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩, rfl⟩
    have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
    rw [hInv_βout u hu_sh]
    exact ⟨⟨by linarith, by linarith⟩, hu0, hu1, rfl⟩

  have hXin_collar : ∀ y ∈ X_in,
      Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) ∧
      0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c ∧ β_in (Φ_col y) = y := by
    rintro y ⟨hyX, hy_lo⟩
    have hy_col : y ∈ {z : R3 | z ∈ X ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} :=
      ⟨hyX, by linarith⟩
    rw [hCol_in] at hy_col
    rcases hy_col with ⟨v, ⟨⟨hv_lo, hv_hi⟩, hv0, hv1⟩, rfl⟩
    have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
    rw [hInv_βin v hv_sh]
    exact ⟨⟨by linarith, by linarith⟩, hv0, hv1, rfl⟩

  have hEqOn_ρ_mid : Set.EqOn ρ_sub (fun y => y) X_mid := by
    rintro y ⟨_, hlo, hhi⟩
    have hn1 : ¬ (r_b < plTorusDist (Φ_col y)) := not_lt.mpr hhi
    have hn2 : ¬ (plTorusDist (Φ_col y) < r_a) := not_lt.mpr hlo
    dsimp only [ρ_sub]
    simp only [hn1, hn2, ↓reduceIte]

  have hEqOn_ρ_out : Set.EqOn ρ_sub (fun y => β_out (sliceClamp r_b c (Φ_col y))) X_out := by
    intro y hy
    obtain ⟨hu_sh, hu0, hu1, hβ_id⟩ := hXout_collar y hy
    rcases lt_or_eq_of_le hy.2 with hgt | heq
    · dsimp only [ρ_sub]
      simp only [hgt, ↓reduceIte]
    · have hn1 : ¬ (r_b < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < r_a) := by linarith
      dsimp only [ρ_sub]
      simp only [hn1, hn2, ↓reduceIte]
      have hsc_id := (hClamp_props r_b hr_b_Icc (Φ_col y) hu_sh hu0 hu1).2.2.2.2 heq.symm
      rw [hsc_id, hβ_id]

  have hEqOn_ρ_in : Set.EqOn ρ_sub (fun y => β_in (sliceClamp r_a c (Φ_col y))) X_in := by
    intro y hy
    obtain ⟨hv_sh, hv0, hv1, hβ_id⟩ := hXin_collar y hy
    rcases lt_or_eq_of_le hy.2 with hlt | heq
    · have hn1 : ¬ (r_b < plTorusDist (Φ_col y)) := by linarith
      dsimp only [ρ_sub]
      simp only [hn1, hlt, ↓reduceIte]
    · have hn1 : ¬ (r_b < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < r_a) := by linarith
      dsimp only [ρ_sub]
      simp only [hn1, hn2, ↓reduceIte]
      have hsc_id := (hClamp_props r_a hr_a_Icc (Φ_col y) hv_sh hv0 hv1).2.2.2.2 heq
      rw [hsc_id, hβ_id]

  have hMaps_sc_out : Set.MapsTo (fun y => sliceClamp r_b c (Φ_col y))
      X_out (plTorusShell (7 / 16) (1 / 2)) := by
    intro y hy
    obtain ⟨hu_sh, hu0, hu1, _⟩ := hXout_collar y hy
    have hd := (hClamp_props r_b hr_b_Icc (Φ_col y) hu_sh hu0 hu1).2.2.2.1
    exact ⟨by linarith, by linarith⟩

  have hMaps_sc_in : Set.MapsTo (fun y => sliceClamp r_a c (Φ_col y))
      X_in (plTorusShell (1 / 4) (5 / 16)) := by
    intro y hy
    obtain ⟨hv_sh, hv0, hv1, _⟩ := hXin_collar y hy
    have hd := (hClamp_props r_a hr_a_Icc (Φ_col y) hv_sh hv0 hv1).2.2.2.1
    exact ⟨by linarith, by linarith⟩

  have hCont_ρ_X : ContinuousOn ρ_sub X := by
    have hCont_mid : ContinuousOn ρ_sub X_mid :=
      continuousOn_id.congr hEqOn_ρ_mid
    have hCont_out : ContinuousOn ρ_sub X_out :=
      (hCont_βout.comp
        ((hCont_sliceClamp r_b).comp_continuousOn
          (hCont_Φcol.mono (fun _ hy => hX_sub_W hy.1)))
        hMaps_sc_out).congr hEqOn_ρ_out
    have hCont_in : ContinuousOn ρ_sub X_in :=
      (hCont_βin.comp
        ((hCont_sliceClamp r_a).comp_continuousOn
          (hCont_Φcol.mono (fun _ hy => hX_sub_W hy.1)))
        hMaps_sc_in).congr hEqOn_ρ_in
    rw [hX_union]
    exact (hCont_mid.union_of_isClosed hCont_out hClosed_Xmid hClosed_Xout).union_of_isClosed
      hCont_in (hClosed_Xmid.union hClosed_Xout) hClosed_Xin

  have hMaps_ρ_X : Set.MapsTo ρ_sub X X_mid := by
    intro y hy
    rw [hX_union] at hy
    rcases hy with (hmid | hout) | hin
    · rw [hEqOn_ρ_mid hmid]
      exact hmid
    · rw [hEqOn_ρ_out hout]
      obtain ⟨hu_sh, hu0, hu1, _⟩ := hXout_collar y hout
      let w : R3 := sliceClamp r_b c (Φ_col y)
      have hw_props := hClamp_props r_b hr_b_Icc (Φ_col y) hu_sh hu0 hu1
      have hw0 : 0 ≤ w 0 := hw_props.1
      have hw1 : w 1 = c := hw_props.2.1
      have hw_dist : plTorusDist w = r_b := hw_props.2.2.2.1
      have hw_col : β_out w ∈ {z : R3 | z ∈ X ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} := by
        rw [hCol_out]
        refine ⟨w, ⟨⟨?_, ?_⟩, hw0, hw1⟩, rfl⟩
        · change 57 / 128 - δ_col ≤ plTorusDist w; rw [hw_dist]; linarith
        · change plTorusDist w ≤ 29 / 64; rw [hw_dist]; linarith
      have hw_sh : w ∈ plTorusShell (7 / 16) (1 / 2) := hMaps_sc_out hout
      refine ⟨hw_col.1, ?_, ?_⟩
      · rw [hInv_βout w hw_sh, hw_dist]
        linarith
      · rw [hInv_βout w hw_sh, hw_dist]
    · rw [hEqOn_ρ_in hin]
      obtain ⟨hv_sh, hv0, hv1, _⟩ := hXin_collar y hin
      let w : R3 := sliceClamp r_a c (Φ_col y)
      have hw_props := hClamp_props r_a hr_a_Icc (Φ_col y) hv_sh hv0 hv1
      have hw0 : 0 ≤ w 0 := hw_props.1
      have hw1 : w 1 = c := hw_props.2.1
      have hw_dist : plTorusDist w = r_a := hw_props.2.2.2.1
      have hw_col : β_in w ∈ {z : R3 | z ∈ X ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} := by
        rw [hCol_in]
        refine ⟨w, ⟨⟨?_, ?_⟩, hw0, hw1⟩, rfl⟩
        · change 19 / 64 ≤ plTorusDist w; rw [hw_dist]; linarith
        · change plTorusDist w ≤ 39 / 128 + δ_col; rw [hw_dist]; linarith
      have hw_sh : w ∈ plTorusShell (1 / 4) (5 / 16) := hMaps_sc_in hin
      refine ⟨hw_col.1, ?_, ?_⟩
      · rw [hInv_βin w hw_sh, hw_dist]
      · rw [hInv_βin w hw_sh, hw_dist]
        linarith

  have hImg_eq : ρ_sub '' X = X_mid := by
    refine Set.Subset.antisymm hMaps_ρ_X.image_subset ?_
    intro y hy
    exact ⟨y, hy.1, hEqOn_ρ_mid hy⟩

  change X_mid.Nonempty ∧ IsPreconnected X_mid
  rw [← hImg_eq]
  exact ⟨hX_ne.image ρ_sub, hConn_X.image ρ_sub hCont_ρ_X⟩


theorem two_sided_collar_slice_subsurf_and_caps : ∀ (V_out O_sub : Set R3) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r_a r_b : ℝ) (K₂ : List AnnTri3),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 ≤ r_a →
      r_a ≤ 39 / 128 + δ_col / 2 →
      57 / 128 - δ_col / 2 ≤ r_b →
      r_b ≤ 57 / 128 →
      K₂ ≠ [] →
      IsOrientedTriSurf2 K₂ →
      IsPreconnected (annSurfCarrier K₂) →
      annSurfCarrier K₂ ⊆ annSubShell V_out O_sub Φ_col →
      annBdryCarrier K₂ =
        (β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
        (β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}) →
      {y : R3 | y ∈ annSurfCarrier K₂ ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K₂ ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)) →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      (∀ t ∈ K₂, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t)) →
      (∀ t ∈ K₂, ∃ ℓ : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) ℓ (annTriSet t)) →
      (∀ t ∈ K₂,
        ((∀ y ∈ annTriSet t, (Φ_col y) 0 ≤ 2) ∨ (∀ y ∈ annTriSet t, 2 ≤ (Φ_col y) 0)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ 0) ∨ (∀ y ∈ annTriSet t, 0 ≤ (Φ_col y) 2)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
          (∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ -(Φ_col y) 2) ∨
          (∀ y ∈ annTriSet t, -(Φ_col y) 2 ≤ (Φ_col y) 0 - 2))) →
      (∀ t ∈ K₂, ∀ r_c ∈ ([r_a, 39 / 128 + (3 / 4) * δ_col, 57 / 128 - (3 / 4) * δ_col, r_b] : List ℝ),
        (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_c) ∨
        (∀ y ∈ annTriSet t, r_c ≤ plTorusDist (Φ_col y))) →
      ∃ (K_sub T_cap_in T_cap_out : List AnnTri3),
        K_sub ≠ [] ∧
        IsOrientedTriSurf2 K_sub ∧
        IsPreconnected (annSurfCarrier K_sub) ∧
        annSurfCarrier K_sub =
          {y : R3 | y ∈ annSurfCarrier K₂ ∧
            r_a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_b} ∧
        annBdryCarrier K_sub =
          (β_out '' {u : R3 | u ∈ plTorusBdry r_b ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
          (β_in '' {v : R3 | v ∈ plTorusBdry r_a ∧ 0 ≤ v 0 ∧ v 1 = c}) ∧
        IsOrientedTriSurf2 T_cap_in ∧
        annSurfCarrier T_cap_in = planarFrame c (19 / 64) r_a ∧
        annBdryCarrier T_cap_in = planarFrameBdry c (19 / 64) ∪ planarFrameBdry c r_a ∧
        IsOrientedTriSurf2 T_cap_out ∧
        annSurfCarrier T_cap_out = planarFrame c r_b (29 / 64) ∧
        annBdryCarrier T_cap_out = planarFrameBdry c r_b ∪ planarFrameBdry c (29 / 64) ∧
        annNegTwoChi K₂ = annNegTwoChi T_cap_in + annNegTwoChi K_sub + annNegTwoChi T_cap_out :=
by
  intro V_out O_sub β_out β_in Φ_col c δ_col r_a r_b K₂
    hc hδ_pos hδ_le hr_a_lo hr_a_hi hr_b_lo hr_b_hi
    hK₂_ne hK₂_surf2 hK₂_conn hK₂_sub hK₂_bdry hCol_out hCol_in
    hCont_βout _hMaps_βout hCont_βin _hMaps_βin _hDisj_β
    hCont_Φcol hMaps_Φcol hInv_βout hInv_βin
    hAff_Φ hAff_r hSec hCut
  classical

  obtain ⟨hAffNonColl, hPushSurf⟩ := inj_affine_map_preserves_tri_surf_and_chi
  obtain ⟨hFrameEquiv, hOctNonConst, hRayGerms⟩ := planar_frame_collar_sectors_and_ray_germs
  obtain ⟨hShellEqFrame, hBdryEqFrame⟩ := hFrameEquiv c hc
  obtain ⟨hClampBase, hBandRet⟩ := slice_clamp_continuity_and_band_retraction
  obtain ⟨hCont_clamp, hClamp_props⟩ := hClampBase c hc

  
  have hThreeSub : ∀ {α : Type} {a b d v x x' : α},
      x ≠ v → x' ≠ v → x ≠ x' →
      v ∈ ({a, b, d} : Set α) →
      x ∈ ({a, b, d} : Set α) →
      x' ∈ ({a, b, d} : Set α) →
      ({a, b, d} : Set α) ⊆ ({x, v, x'} : Set α) := by
    intro α a b d v x x' hxv hx'v hxx' hv hx hx' z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hx hx' hz ⊢
    rcases hv with hv1 | hv2 | hv3 <;>
      rcases hx with hx1 | hx2 | hx3 <;>
      rcases hx' with hx'1 | hx'2 | hx'3 <;>
      rcases hz with hz1 | hz2 | hz3 <;>
      subst_vars <;> tauto

  have hClosed_carrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
        have hEmpty : annSurfCarrier [] = ∅ := by
          ext y
          simp [annSurfCarrier]
        rw [hEmpty]
        exact isClosed_empty
    | cons t ts ih =>
        have hUnion : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y
          simp [annSurfCarrier]
        rw [hUnion]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
        exact ((hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed).union ih

  have hCentroid_mem : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro t
    have ha : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hb : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hd : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hab : (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 ∈ annTriSet t :=
      (convex_convexHull ℝ _) ha hb (by norm_num) (by norm_num) (by norm_num)
    have habd : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) +
        (1 / 3 : ℝ) • t.2.2 ∈ annTriSet t :=
      (convex_convexHull ℝ _) hab hd (by norm_num) (by norm_num) (by norm_num)
    have hEq : triCentroid t =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) + (1 / 3 : ℝ) • t.2.2 := by
      dsimp only [triCentroid]
      ext i
      simp
      ring
    rwa [hEq]

  have hMemSurfVerts : ∀ {L : List AnnTri3} {v : R3},
      v ∈ annSurfVerts L ↔ ∃ t ∈ L, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro L v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]

  have hVertInTri : ∀ {S : List AnnTri3} {v : R3} {t : AnnTri3},
      IsOrientedTriSurf2 S → v ∈ annSurfVerts S → t ∈ S →
      v ∈ annTriSet t → v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro S v t hS hvS ht hv_tri
    obtain ⟨t₀, ht₀, hv_t₀⟩ := hMemSurfVerts.mp hvS
    have hv_inter : v ∈ annTriSet t₀ ∩ annTriSet t :=
      ⟨subset_convexHull ℝ _ hv_t₀, hv_tri⟩
    rw [hS.2.2.2.1 t₀ ht₀ t ht] at hv_inter
    by_contra hv_not
    have hNotColl : ¬ Collinear ℝ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := hS.2.2.1 t₀ ht₀
    rcases hv_t₀ with rfl | rfl | rfl
    · have hSub : (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2}) ⊆
          ({t₀.2.1, t₀.2.2} : Set R3) := by
        rintro z ⟨hz₀, hzt⟩
        rcases hz₀ with rfl | h2 | h3
        · exact False.elim (hv_not hzt)
        · exact Or.inl h2
        · exact Or.inr h3
      have hSpan : t₀.1 ∈ affineSpan ℝ ({t₀.2.1, t₀.2.2} : Set R3) :=
        convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
      exact hNotColl ((collinear_insert_iff_of_mem_affineSpan hSpan).mpr
        (collinear_pair ℝ t₀.2.1 t₀.2.2))
    · have hSub : (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2}) ⊆
          ({t₀.1, t₀.2.2} : Set R3) := by
        rintro z ⟨hz₀, hzt⟩
        rcases hz₀ with h1 | rfl | h3
        · exact Or.inl h1
        · exact False.elim (hv_not hzt)
        · exact Or.inr h3
      have hSpan : t₀.2.1 ∈ affineSpan ℝ ({t₀.1, t₀.2.2} : Set R3) :=
        convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
      have hColl' : Collinear ℝ (insert t₀.2.1 ({t₀.1, t₀.2.2} : Set R3)) :=
        (collinear_insert_iff_of_mem_affineSpan hSpan).mpr (collinear_pair ℝ t₀.1 t₀.2.2)
      exact hNotColl (hColl'.subset (by intro z hz; simp at hz ⊢; tauto))
    · have hSub : (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2}) ⊆
          ({t₀.1, t₀.2.1} : Set R3) := by
        rintro z ⟨hz₀, hzt⟩
        rcases hz₀ with h1 | h2 | rfl
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hv_not hzt)
      have hSpan : t₀.2.2 ∈ affineSpan ℝ ({t₀.1, t₀.2.1} : Set R3) :=
        convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
      have hColl' : Collinear ℝ (insert t₀.2.2 ({t₀.1, t₀.2.1} : Set R3)) :=
        (collinear_insert_iff_of_mem_affineSpan hSpan).mpr (collinear_pair ℝ t₀.1 t₀.2.1)
      exact hNotColl (hColl'.subset (by intro z hz; simp at hz ⊢; tauto))

  have hDisjDirFilter : ∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
      (annDirEdges S).Nodup →
      ∀ e : R3 × R3, e ∈ annDirEdges (S.filter (fun t => P t)) →
        e ∉ annDirEdges (S.filter (fun t => !P t)) := by
    intro S P
    induction S with
    | nil =>
        intro _ e he
        simp [annDirEdges] at he
    | cons t ts ih =>
        intro hNodup e he_lo he_hi
        have hSub_lo : ∀ x ∈ annDirEdges (ts.filter (fun τ => P τ)), x ∈ annDirEdges ts := by
          intro x hx
          rcases List.mem_flatMap.mp hx with ⟨τ, hτ, hxτ⟩
          exact List.mem_flatMap.mpr ⟨τ, (List.mem_filter.mp hτ).1, hxτ⟩
        have hSub_hi : ∀ x ∈ annDirEdges (ts.filter (fun τ => !P τ)), x ∈ annDirEdges ts := by
          intro x hx
          rcases List.mem_flatMap.mp hx with ⟨τ, hτ, hxτ⟩
          exact List.mem_flatMap.mpr ⟨τ, (List.mem_filter.mp hτ).1, hxτ⟩
        simp only [annDirEdges, List.flatMap_cons] at hNodup
        obtain ⟨_, hNodup_ts, hDisj_head⟩ := List.nodup_append.mp hNodup
        cases hPt : P t
        · simp only [List.filter_cons, hPt, Bool.not_false, ↓reduceIte,
            annDirEdges, List.flatMap_cons, List.mem_append] at he_lo he_hi
          rcases he_hi with he_t | he_ts_hi
          · exact hDisj_head e he_t e (hSub_lo e he_lo) rfl
          · exact ih hNodup_ts e he_lo he_ts_hi
        · simp only [List.filter_cons, hPt, Bool.not_true, ↓reduceIte,
            annDirEdges, List.flatMap_cons, List.mem_append] at he_lo he_hi
          rcases he_lo with he_t | he_ts_lo
          · exact hDisj_head e he_t e (hSub_hi e he_hi) rfl
          · exact ih hNodup_ts e he_ts_lo he_hi

  have hSeg_sub_tri : ∀ {t : AnnTri3} {p q : R3},
      p ∈ annTriSet t → q ∈ annTriSet t → segment ℝ p q ⊆ annTriSet t := by
    intro t p q hp hq
    rw [← convexHull_pair]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption

  have hDirEdge_sub_carrier : ∀ {L : List AnnTri3} {e : R3 × R3},
      e ∈ annDirEdges L → segment ℝ e.1 e.2 ⊆ annSurfCarrier L := by
    intro L e he y hy
    rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    have ha : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hb : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hd : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    rcases het with rfl | rfl | rfl
    · exact ⟨t, ht, hSeg_sub_tri ha hb hy⟩
    · exact ⟨t, ht, hSeg_sub_tri hb hd hy⟩
    · exact ⟨t, ht, hSeg_sub_tri hd ha hy⟩

  have hAffR_decomp : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (y : R3), ℓ y = ℓ.linear y + ℓ 0 := by
    intro ℓ y
    simpa [vadd_eq_add, add_comm] using ℓ.map_vadd 0 y

  have hAffR_centroid : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (t : AnnTri3),
      ℓ (triCentroid t) = (1 / 3 : ℝ) * (ℓ t.1 + ℓ t.2.1 + ℓ t.2.2) := by
    intro ℓ t
    dsimp only [triCentroid]
    rw [hAffR_decomp, hAffR_decomp _ t.1, hAffR_decomp _ t.2.1, hAffR_decomp _ t.2.2,
      map_smul, map_add, map_add]
    simp only [smul_eq_mul]
    ring

  have hAffR_comb : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (x y : R3) (α β : ℝ),
      α + β = 1 → ℓ (α • x + β • y) = α * ℓ x + β * ℓ y := by
    intro ℓ x y α β hαβ
    rw [hAffR_decomp, hAffR_decomp _ x, hAffR_decomp _ y, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    calc α * ℓ.linear x + β * ℓ.linear y + ℓ 0
        = α * ℓ.linear x + β * ℓ.linear y + (α + β) * ℓ 0 := by rw [hαβ, one_mul]
      _ = α * (ℓ.linear x + ℓ 0) + β * (ℓ.linear y + ℓ 0) := by ring

  have hAff3_decomp : ∀ (A : R3 →ᵃ[ℝ] R3) (y : R3), A y = A.linear y + A 0 := by
    intro A y
    simpa [vadd_eq_add, add_comm] using A.map_vadd 0 y

  have hAff3_comb : ∀ (A : R3 →ᵃ[ℝ] R3) (x y : R3) (α β : ℝ),
      α + β = 1 → A (α • x + β • y) = α • A x + β • A y := by
    intro A x y α β hαβ
    rw [hAff3_decomp, hAff3_decomp _ x, hAff3_decomp _ y, map_add, map_smul, map_smul]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc α * (A.linear x) i + β * (A.linear y) i + (A 0) i
        = α * (A.linear x) i + β * (A.linear y) i + (α + β) * (A 0) i := by rw [hαβ, one_mul]
      _ = α * ((A.linear x) i + (A 0) i) + β * ((A.linear y) i + (A 0) i) := by ring

  
  have hSingleCut : ∀ (S : List AnnTri3) (r_sh1 r_sh2 r₁ r_cut r₂ : ℝ) (β : R3 → R3),
      IsOrientedTriSurf2 S →
      (∀ t ∈ S, t ∈ K₂) →
      1 / 4 ≤ r_sh1 → r_sh1 ≤ r₁ → r₁ < r_cut → r_cut < r₂ → r₂ ≤ r_sh2 → r_sh2 ≤ 1 / 2 →
      ContinuousOn β (plTorusShell r_sh1 r_sh2) →
      (∀ u ∈ plTorusShell r_sh1 r_sh2, Φ_col (β u) = u) →
      {y : R3 | y ∈ annSurfCarrier S ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} =
        β '' planarFrame c r₁ r₂ →
      (∀ t ∈ S, (∃ y ∈ annTriSet t, plTorusDist (Φ_col y) = r_cut) →
        ∀ y ∈ annTriSet t, r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂) →
      (∀ y ∈ annBdryCarrier S, plTorusDist (Φ_col y) ≠ r_cut) →
      (∀ t ∈ S,
        (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_cut) ∨
        (∀ y ∈ annTriSet t, r_cut ≤ plTorusDist (Φ_col y))) →
      ∃ S_lo S_hi : List AnnTri3,
        (∀ t ∈ S_lo, t ∈ S) ∧
        (∀ t ∈ S_hi, t ∈ S) ∧
        IsOrientedTriSurf2 S_lo ∧
        IsOrientedTriSurf2 S_hi ∧
        annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
        annSurfCarrier S_lo =
          {y : R3 | y ∈ annSurfCarrier S ∧ plTorusDist (Φ_col y) ≤ r_cut} ∧
        annSurfCarrier S_hi =
          {y : R3 | y ∈ annSurfCarrier S ∧ r_cut ≤ plTorusDist (Φ_col y)} ∧
        annBdryCarrier S_lo =
          {y : R3 | y ∈ annBdryCarrier S ∧ plTorusDist (Φ_col y) < r_cut} ∪
          (β '' planarFrameBdry c r_cut) ∧
        annBdryCarrier S_hi =
          {y : R3 | y ∈ annBdryCarrier S ∧ r_cut < plTorusDist (Φ_col y)} ∪
          (β '' planarFrameBdry c r_cut) := by
    intro S r_sh1 r_sh2 r₁ r_cut r₂ β
      hS hS_in_K₂ hr_sh1 hr1_lo hrcut_lo hrcut_hi hr2_hi hr_sh2
      hCont_β hInv_β hStrip_eq hBuf_conf hBdry_ne hCut_S

    have hr₁_ge14 : 1 / 4 ≤ r₁ := le_trans hr_sh1 hr1_lo
    have hr₁_le_r₂ : r₁ ≤ r₂ := le_of_lt (lt_trans hrcut_lo hrcut_hi)
    have hr₂_le12 : r₂ ≤ 1 / 2 := le_trans hr2_hi hr_sh2
    obtain ⟨hFrame_r12, hDist_r12⟩ := hShellEqFrame r₁ r₂ hr₁_ge14 hr₁_le_r₂ hr₂_le12

    have hFrame_sub_sh : planarFrame c r₁ r₂ ⊆ plTorusShell r_sh1 r_sh2 := by
      intro u hu
      rw [← hFrame_r12] at hu
      exact ⟨le_trans hr1_lo hu.1.1, le_trans hu.1.2 hr2_hi⟩

    have hCollarPt : ∀ y ∈ annSurfCarrier S,
        r₁ ≤ plTorusDist (Φ_col y) → plTorusDist (Φ_col y) ≤ r₂ →
        Φ_col y ∈ planarFrame c r₁ r₂ ∧ β (Φ_col y) = y := by
      intro y hyS hlo hhi
      have hy_mem : y ∈ {z : R3 | z ∈ annSurfCarrier S ∧
          r₁ ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ r₂} := ⟨hyS, hlo, hhi⟩
      rw [hStrip_eq] at hy_mem
      rcases hy_mem with ⟨u, hu, rfl⟩
      rw [hInv_β u (hFrame_sub_sh hu)]
      exact ⟨hu, rfl⟩

    
    have hCentNe : ∀ t ∈ S, plTorusDist (Φ_col (triCentroid t)) ≠ r_cut := by
      intro t ht hEq_cent
      have htK₂ : t ∈ K₂ := hS_in_K₂ t ht
      obtain ⟨ℓ, hℓ⟩ := hAff_r t htK₂
      have ha : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hb : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hd : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hc_mem : triCentroid t ∈ annTriSet t := hCentroid_mem t
      have hℓ_cent : (1 / 3 : ℝ) * (ℓ t.1 + ℓ t.2.1 + ℓ t.2.2) = r_cut := by
        rw [← hAffR_centroid]
        exact (hℓ hc_mem).symm.trans hEq_cent
      have hVerts_eq : ℓ t.1 = r_cut ∧ ℓ t.2.1 = r_cut ∧ ℓ t.2.2 = r_cut := by
        have hℓa : plTorusDist (Φ_col t.1) = ℓ t.1 := hℓ ha
        have hℓb : plTorusDist (Φ_col t.2.1) = ℓ t.2.1 := hℓ hb
        have hℓd : plTorusDist (Φ_col t.2.2) = ℓ t.2.2 := hℓ hd
        rcases hCut_S t ht with hLe | hGe
        · have h1 := hLe t.1 ha
          have h2 := hLe t.2.1 hb
          have h3 := hLe t.2.2 hd
          exact ⟨by linarith, by linarith, by linarith⟩
        · have h1 := hGe t.1 ha
          have h2 := hGe t.2.1 hb
          have h3 := hGe t.2.2 hd
          exact ⟨by linarith, by linarith, by linarith⟩
      have hConv_eq : Convex ℝ {y : R3 | ℓ y = r_cut} := by
        intro x hx y hy α γ _ _ hαγ
        change ℓ (α • x + γ • y) = r_cut
        have hx' : ℓ x = r_cut := hx
        have hy' : ℓ y = r_cut := hy
        calc ℓ (α • x + γ • y)
            = α * ℓ x + γ * ℓ y := hAffR_comb ℓ x y α γ hαγ
          _ = (α + γ) * r_cut := by rw [hx', hy']; ring
          _ = r_cut := by rw [hαγ, one_mul]
      have hSub_eq : annTriSet t ⊆ {y : R3 | ℓ y = r_cut} := by
        refine convexHull_min ?_ hConv_eq
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hVerts_eq.1
        · exact hVerts_eq.2.1
        · exact hVerts_eq.2.2
      have hConst_t : ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) = r_cut :=
        fun y hy => (hℓ hy).trans (hSub_eq hy)
      have hIn_strip : ∀ y ∈ annTriSet t,
          Φ_col y ∈ planarFrame c r₁ r₂ ∧ β (Φ_col y) = y := by
        intro y hy
        have hbd := hBuf_conf t ht ⟨triCentroid t, hc_mem, hEq_cent⟩ y hy
        exact hCollarPt y ⟨t, ht, hy⟩ hbd.1 hbd.2
      obtain ⟨A_t, hA_t⟩ := hAff_Φ t htK₂
      have hInj_At : Set.InjOn A_t (annTriSet t) := by
        intro y₁ hy₁ y₂ hy₂ hAeq
        have hΦeq : Φ_col y₁ = Φ_col y₂ := by
          have h1 : Φ_col y₁ = A_t y₁ := hA_t hy₁
          have h2 : Φ_col y₂ = A_t y₂ := hA_t hy₂
          rw [h1, h2, hAeq]
        calc y₁ = β (Φ_col y₁) := (hIn_strip y₁ hy₁).2.symm
          _ = β (Φ_col y₂) := by rw [hΦeq]
          _ = y₂ := (hIn_strip y₂ hy₂).2
      have hNonColl_U : ¬ Collinear ℝ ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3) :=
        hAffNonColl t.1 t.2.1 t.2.2 A_t (hS.2.2.1 t ht) hInj_At
      have hU_eq : convexHull ℝ ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3) =
          Φ_col '' annTriSet t := by
        have hSetImg : ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3) =
            A_t '' ({t.1, t.2.1, t.2.2} : Set R3) := by
          ext z; simp
        rw [hSetImg, ← AffineMap.image_convexHull]
        change A_t '' annTriSet t = Φ_col '' annTriSet t
        exact hA_t.image_eq.symm
      obtain ⟨hSec0, hSec2, hSecM1, hSecM2⟩ := hSec t htK₂
      let U : Set R3 := convexHull ℝ ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3)
      have hU1 : ∀ u ∈ U, u 1 = c := by
        intro u hu
        dsimp only [U] at hu
        rw [hU_eq] at hu
        rcases hu with ⟨y, hy, rfl⟩
        exact (hIn_strip y hy).1.2.2
      have hUSec0 : (∀ u ∈ U, u 0 ≤ 2) ∨ (∀ u ∈ U, 2 ≤ u 0) := by
        rcases hSec0 with h | h
        · left; intro u hu; dsimp only [U] at hu; rw [hU_eq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h y hy
        · right; intro u hu; dsimp only [U] at hu; rw [hU_eq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h y hy
      have hUSec2 : (∀ u ∈ U, u 2 ≤ 0) ∨ (∀ u ∈ U, 0 ≤ u 2) := by
        rcases hSec2 with h | h
        · left; intro u hu; dsimp only [U] at hu; rw [hU_eq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h y hy
        · right; intro u hu; dsimp only [U] at hu; rw [hU_eq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h y hy
      have hUSecM1 : (∀ u ∈ U, u 0 - 2 ≤ u 2) ∨ (∀ u ∈ U, u 2 ≤ u 0 - 2) := by
        rcases hSecM1 with h | h
        · left; intro u hu; dsimp only [U] at hu; rw [hU_eq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h y hy
        · right; intro u hu; dsimp only [U] at hu; rw [hU_eq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h y hy
      have hUSecM2 : (∀ u ∈ U, u 0 - 2 ≤ -(u 2)) ∨ (∀ u ∈ U, -(u 2) ≤ u 0 - 2) := by
        rcases hSecM2 with h | h
        · left; intro u hu; dsimp only [U] at hu; rw [hU_eq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h y hy
        · right; intro u hu; dsimp only [U] at hu; rw [hU_eq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h y hy
      have hUMax : ∀ u ∈ U, max (|u 0 - 2|) (|u 2|) = r_cut := by
        intro u hu
        dsimp only [U] at hu
        rw [hU_eq] at hu
        rcases hu with ⟨y, hy, rfl⟩
        rw [← hDist_r12 (Φ_col y) (hIn_strip y hy).1]
        exact hConst_t y hy
      exact hOctNonConst (A_t t.1) (A_t t.2.1) (A_t t.2.2) c r_cut
        hNonColl_U hU1 hUSec0 hUSec2 hUSecM1 hUSecM2 hUMax

    have hCentLt_iff : ∀ t ∈ S,
        plTorusDist (Φ_col (triCentroid t)) < r_cut ↔
        ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_cut := by
      intro t ht
      constructor
      · intro hlt
        rcases hCut_S t ht with hLe | hGe
        · exact hLe
        · exfalso
          linarith [hGe (triCentroid t) (hCentroid_mem t)]
      · intro hLe
        exact lt_of_le_of_ne (hLe (triCentroid t) (hCentroid_mem t)) (hCentNe t ht)

    have hCentGt_iff : ∀ t ∈ S,
        r_cut < plTorusDist (Φ_col (triCentroid t)) ↔
        ∀ y ∈ annTriSet t, r_cut ≤ plTorusDist (Φ_col y) := by
      intro t ht
      constructor
      · intro hgt
        rcases hCut_S t ht with hLe | hGe
        · exfalso
          linarith [hLe (triCentroid t) (hCentroid_mem t)]
        · exact hGe
      · intro hGe
        exact lt_of_le_of_ne (hGe (triCentroid t) (hCentroid_mem t)) (hCentNe t ht).symm

    let P : AnnTri3 → Bool := fun t =>
      @decide (plTorusDist (Φ_col (triCentroid t)) < r_cut) (Classical.propDecidable _)
    let S_lo : List AnnTri3 := S.filter (fun t => P t)
    let S_hi : List AnnTri3 := S.filter (fun t => !P t)

    have hP_true : ∀ t ∈ S, P t = true ↔ ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_cut := by
      intro t ht
      dsimp only [P]
      rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
      exact hCentLt_iff t ht

    have hP_false : ∀ t ∈ S, P t = false ↔ ∀ y ∈ annTriSet t, r_cut ≤ plTorusDist (Φ_col y) := by
      intro t ht
      dsimp only [P]
      rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), not_lt]
      constructor
      · intro hge
        exact (hCentGt_iff t ht).mp (lt_of_le_of_ne hge (hCentNe t ht).symm)
      · intro hGe
        exact le_of_lt ((hCentGt_iff t ht).mpr hGe)

    
    have hMixedHyp : ∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂) := by
      intro v _hvS ⟨t₁, ht₁, hvt₁, hPt₁⟩ ⟨t₂, ht₂, hvt₂, hPt₂⟩
      have hv_le : plTorusDist (Φ_col v) ≤ r_cut :=
        (hP_true t₁ ht₁).mp hPt₁ v (subset_convexHull ℝ _ hvt₁)
      have hv_ge : r_cut ≤ plTorusDist (Φ_col v) :=
        (hP_false t₂ ht₂).mp hPt₂ v (subset_convexHull ℝ _ hvt₂)
      have hv_eq : plTorusDist (Φ_col v) = r_cut := le_antisymm hv_le hv_ge
      refine ⟨?_, ?_⟩
      · intro w hvw
        exact hBdry_ne v ⟨(v, w), hvw, left_mem_segment ℝ v w⟩ hv_eq
      · have hbd_v := hBuf_conf t₁ ht₁ ⟨v, subset_convexHull ℝ _ hvt₁, hv_eq⟩ v
          (subset_convexHull ℝ _ hvt₁)
        obtain ⟨huv_frame, hβ_v⟩ := hCollarPt v ⟨t₁, ht₁, subset_convexHull ℝ _ hvt₁⟩ hbd_v.1 hbd_v.2
        let u_v : R3 := Φ_col v
        have huv_bdry : u_v ∈ planarFrameBdry c r_cut :=
          ⟨(hDist_r12 u_v huv_frame).symm.trans hv_eq, huv_frame.2.2⟩
        have hr_cut_pos : 0 < r_cut := by linarith
        obtain ⟨d₁, d₂, hRays⟩ := hRayGerms c r_cut hr_cut_pos u_v huv_bdry

        let IsMixedNbr : R3 → Prop := fun x =>
          x ≠ v ∧
          (∃ τ₁ ∈ S, v ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∧
            x ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∧ P τ₁ = true) ∧
          (∃ τ₂ ∈ S, v ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∧
            x ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∧ P τ₂ = false)

        have hNbrRay : ∀ x : R3, IsMixedNbr x →
            β (Φ_col x) = x ∧
            ∃ s : ℝ, 0 < s ∧ (Φ_col x - u_v = s • d₁ ∨ Φ_col x - u_v = s • d₂) := by
          rintro x ⟨hxv, ⟨τ₁, hτ₁, hvτ₁, hxτ₁, hPτ₁⟩, ⟨τ₂, hτ₂, _, hxτ₂, hPτ₂⟩⟩
          have hx_le : plTorusDist (Φ_col x) ≤ r_cut :=
            (hP_true τ₁ hτ₁).mp hPτ₁ x (subset_convexHull ℝ _ hxτ₁)
          have hx_ge : r_cut ≤ plTorusDist (Φ_col x) :=
            (hP_false τ₂ hτ₂).mp hPτ₂ x (subset_convexHull ℝ _ hxτ₂)
          have hx_eq : plTorusDist (Φ_col x) = r_cut := le_antisymm hx_le hx_ge
          have hv_tri₁ : v ∈ annTriSet τ₁ := subset_convexHull ℝ _ hvτ₁
          have hx_tri₁ : x ∈ annTriSet τ₁ := subset_convexHull ℝ _ hxτ₁
          have hIn_τ₁ : ∀ y ∈ annTriSet τ₁,
              Φ_col y ∈ planarFrame c r₁ r₂ ∧ β (Φ_col y) = y := by
            intro y hy
            have hbd := hBuf_conf τ₁ hτ₁ ⟨v, hv_tri₁, hv_eq⟩ y hy
            exact hCollarPt y ⟨τ₁, hτ₁, hy⟩ hbd.1 hbd.2
          have hβ_x : β (Φ_col x) = x := (hIn_τ₁ x hx_tri₁).2
          have hux_ne : Φ_col x ≠ u_v := by
            intro hEq_u
            apply hxv
            calc x = β (Φ_col x) := hβ_x.symm
              _ = β u_v := by rw [hEq_u]
              _ = v := hβ_v
          have hτ₁_K₂ : τ₁ ∈ K₂ := hS_in_K₂ τ₁ hτ₁
          obtain ⟨A_τ, hA_τ⟩ := hAff_Φ τ₁ hτ₁_K₂
          obtain ⟨ℓ_τ, hℓ_τ⟩ := hAff_r τ₁ hτ₁_K₂
          have hSeg_sub : segment ℝ u_v (Φ_col x) ⊆ planarFrameBdry c r_cut := by
            have hSeg_img : segment ℝ u_v (Φ_col x) = Φ_col '' segment ℝ v x := by
              rw [← convexHull_pair u_v (Φ_col x)]
              have hPairImg : ({u_v, Φ_col x} : Set R3) = A_τ '' ({v, x} : Set R3) := by
                ext z
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
                constructor
                · rintro (rfl | rfl)
                  · exact ⟨v, Or.inl rfl, (hA_τ hv_tri₁).symm⟩
                  · exact ⟨x, Or.inr rfl, (hA_τ hx_tri₁).symm⟩
                · rintro ⟨y, rfl | rfl, rfl⟩
                  · exact Or.inl (hA_τ hv_tri₁).symm
                  · exact Or.inr (hA_τ hx_tri₁).symm
              rw [hPairImg, ← AffineMap.image_convexHull, convexHull_pair]
              exact ((hA_τ.mono (hSeg_sub_tri hv_tri₁ hx_tri₁)).image_eq).symm
            have hConv_ℓ : Convex ℝ {y : R3 | ℓ_τ y = r_cut} := by
              intro z₁ hz₁ z₂ hz₂ α γ _ _ hαγ
              change ℓ_τ (α • z₁ + γ • z₂) = r_cut
              have h1 : ℓ_τ z₁ = r_cut := hz₁
              have h2 : ℓ_τ z₂ = r_cut := hz₂
              calc ℓ_τ (α • z₁ + γ • z₂)
                  = α * ℓ_τ z₁ + γ * ℓ_τ z₂ := hAffR_comb ℓ_τ z₁ z₂ α γ hαγ
                _ = (α + γ) * r_cut := by rw [h1, h2]; ring
                _ = r_cut := by rw [hαγ, one_mul]
            have hSeg_ℓ : segment ℝ v x ⊆ {y : R3 | ℓ_τ y = r_cut} := by
              rw [← convexHull_pair]
              refine convexHull_min ?_ hConv_ℓ
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl
              · exact (hℓ_τ hv_tri₁).symm.trans hv_eq
              · exact (hℓ_τ hx_tri₁).symm.trans hx_eq
            rw [hSeg_img]
            rintro _ ⟨y, hy_seg, rfl⟩
            have hy_tri₁ : y ∈ annTriSet τ₁ := hSeg_sub_tri hv_tri₁ hx_tri₁ hy_seg
            have hy_frame : Φ_col y ∈ planarFrame c r₁ r₂ := (hIn_τ₁ y hy_tri₁).1
            have hy_rcut : plTorusDist (Φ_col y) = r_cut :=
              (hℓ_τ hy_tri₁).trans (hSeg_ℓ hy_seg)
            exact ⟨(hDist_r12 _ hy_frame).symm.trans hy_rcut, hy_frame.2.2⟩
          exact ⟨hβ_x, hRays (Φ_col x) hux_ne hSeg_sub⟩

        have hSameRayLe : ∀ (d : R3) {x x' : R3} {s s' : ℝ},
            IsMixedNbr x → IsMixedNbr x' →
            0 < s → s ≤ s' →
            Φ_col x - u_v = s • d → Φ_col x' - u_v = s' • d → x = x' := by
          intro d x x' s s' hx hx' hs hss' hdx hdx'
          have hs'_pos : 0 < s' := lt_of_lt_of_le hs hss'
          have hs'_ne : s' ≠ 0 := ne_of_gt hs'_pos
          let α : ℝ := s / s'
          have hα0 : 0 ≤ α := div_nonneg (le_of_lt hs) (le_of_lt hs'_pos)
          have hα1 : α ≤ 1 := (div_le_one hs'_pos).mpr hss'
          have h1α0 : 0 ≤ 1 - α := by linarith
          have hx'v : x' ≠ v := hx'.1
          obtain ⟨τ', hτ', hvτ', hx'τ', _⟩ := hx'.2.1
          have hv_tri' : v ∈ annTriSet τ' := subset_convexHull ℝ _ hvτ'
          have hx'_tri' : x' ∈ annTriSet τ' := subset_convexHull ℝ _ hx'τ'
          let y₀ : R3 := (1 - α) • v + α • x'
          have hy₀_tri' : y₀ ∈ annTriSet τ' :=
            (convex_convexHull ℝ _) hv_tri' hx'_tri' h1α0 hα0 (by ring)
          obtain ⟨A', hA'⟩ := hAff_Φ τ' (hS_in_K₂ τ' hτ')
          have hΦ_y₀ : Φ_col y₀ = Φ_col x := by
            have h1 : Φ_col y₀ = (1 - α) • u_v + α • Φ_col x' := by
              have hAy₀ : Φ_col y₀ = A' y₀ := hA' hy₀_tri'
              have hAv : Φ_col v = A' v := hA' hv_tri'
              have hAx' : Φ_col x' = A' x' := hA' hx'_tri'
              rw [hAy₀]
              dsimp only [y₀, u_v]
              rw [hAff3_comb A' v x' (1 - α) α (by ring), ← hAv, ← hAx']
            have hαs' : α * s' = s := div_mul_cancel₀ s hs'_ne
            have hux' : Φ_col x' = u_v + s' • d := by rw [← hdx', add_sub_cancel]
            have hux : Φ_col x = u_v + s • d := by rw [← hdx, add_sub_cancel]
            rw [h1, hux', hux]
            ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc (1 - α) * u_v i + α * (u_v i + s' * d i)
                = u_v i + (α * s') * d i := by ring
              _ = u_v i + s * d i := by rw [hαs']
          have hbd_y₀ := hBuf_conf τ' hτ' ⟨v, hv_tri', hv_eq⟩ y₀ hy₀_tri'
          have hβ_y₀ : β (Φ_col y₀) = y₀ := (hCollarPt y₀ ⟨τ', hτ', hy₀_tri'⟩ hbd_y₀.1 hbd_y₀.2).2
          have hβ_x : β (Φ_col x) = x := (hNbrRay x hx).1
          have hy₀_eq_x : y₀ = x := by
            calc y₀ = β (Φ_col y₀) := hβ_y₀.symm
              _ = β (Φ_col x) := by rw [hΦ_y₀]
              _ = x := hβ_x
          have hx_in_S : x ∈ annSurfVerts S := by
            obtain ⟨τ_x, hτ_x, _, hxτ_x, _⟩ := hx.2.1
            exact hMemSurfVerts.mpr ⟨τ_x, hτ_x, hxτ_x⟩
          have hx_in_τ' : x ∈ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) :=
            hVertInTri hS hx_in_S hτ' (hy₀_eq_x ▸ hy₀_tri')
          by_contra hxx'
          have hxv : x ≠ v := hx.1
          have hSub_verts : ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) ⊆ ({x, v, x'} : Set R3) :=
            hThreeSub hxv hx'v hxx' hvτ' hx_in_τ' hx'τ'
          have hx_hull : x ∈ convexHull ℝ ({v, x'} : Set R3) := by
            rw [← hy₀_eq_x]
            exact (convex_convexHull ℝ _)
              (subset_convexHull ℝ _ (by simp))
              (subset_convexHull ℝ _ (by simp))
              h1α0 hα0 (by ring)
          have hx_span : x ∈ affineSpan ℝ ({v, x'} : Set R3) :=
            convexHull_subset_affineSpan _ hx_hull
          have hColl_xvx' : Collinear ℝ ({x, v, x'} : Set R3) :=
            (collinear_insert_iff_of_mem_affineSpan hx_span).mpr (collinear_pair ℝ v x')
          exact hS.2.2.1 τ' hτ' (hColl_xvx'.subset hSub_verts)

        have hSameRay : ∀ (d : R3) {x x' : R3} {s s' : ℝ},
            IsMixedNbr x → IsMixedNbr x' →
            0 < s → 0 < s' →
            Φ_col x - u_v = s • d → Φ_col x' - u_v = s' • d → x = x' := by
          intro d x x' s s' hx hx' hs hs' hdx hdx'
          rcases le_total s s' with hle | hge
          · exact hSameRayLe d hx hx' hs hle hdx hdx'
          · exact (hSameRayLe d hx' hx hs' hge hdx' hdx).symm

        let u₁ : R3 :=
          if h₁ : ∃ x : R3, IsMixedNbr x ∧ ∃ s : ℝ, 0 < s ∧ Φ_col x - u_v = s • d₁
          then Classical.choose h₁ else v
        let u₂ : R3 :=
          if h₂ : ∃ x : R3, IsMixedNbr x ∧ ∃ s : ℝ, 0 < s ∧ Φ_col x - u_v = s • d₂
          then Classical.choose h₂ else v
        refine ⟨u₁, u₂, ?_⟩
        intro x hxv hx_lo hx_hi
        have hxM : IsMixedNbr x := ⟨hxv, hx_lo, hx_hi⟩
        obtain ⟨_, s, hs, hRay_or⟩ := hNbrRay x hxM
        rcases hRay_or with hd₁ | hd₂
        · left
          have h₁ : ∃ z : R3, IsMixedNbr z ∧ ∃ s' : ℝ, 0 < s' ∧ Φ_col z - u_v = s' • d₁ :=
            ⟨x, hxM, s, hs, hd₁⟩
          dsimp only [u₁]
          simp only [h₁, ↓reduceDIte]
          obtain ⟨hzM, s', hs', hd₁'⟩ := Classical.choose_spec h₁
          exact hSameRay d₁ hxM hzM hs hs' hd₁ hd₁'
        · right
          have h₂ : ∃ z : R3, IsMixedNbr z ∧ ∃ s' : ℝ, 0 < s' ∧ Φ_col z - u_v = s' • d₂ :=
            ⟨x, hxM, s, hs, hd₂⟩
          dsimp only [u₂]
          simp only [h₂, ↓reduceDIte]
          obtain ⟨hzM, s', hs', hd₂'⟩ := Classical.choose_spec h₂
          exact hSameRay d₂ hxM hzM hs hs' hd₂ hd₂'

    obtain ⟨hSurf_lo, hSurf_hi, hChi_add, hSeamOut, hBdryLo, hBdryHi⟩ :=
      tri_surf_partition_valid_fans_and_chi_add S P hS hMixedHyp

    have hSub_lo_S : ∀ t ∈ S_lo, t ∈ S := fun _ ht => (List.mem_filter.mp ht).1
    have hSub_hi_S : ∀ t ∈ S_hi, t ∈ S := fun _ ht => (List.mem_filter.mp ht).1

    
    have hStrictLo_mem : ∀ {y : R3}, y ∈ annSurfCarrier S →
        plTorusDist (Φ_col y) < r_cut → y ∈ annSurfCarrier S_lo := by
      rintro y ⟨t, ht, hyt⟩ hlt
      refine ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, hyt⟩
      cases hPt : P t
      · exfalso
        linarith [(hP_false t ht).mp hPt y hyt]
      · rfl

    have hStrictHi_mem : ∀ {y : R3}, y ∈ annSurfCarrier S →
        r_cut < plTorusDist (Φ_col y) → y ∈ annSurfCarrier S_hi := by
      rintro y ⟨t, ht, hyt⟩ hgt
      refine ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, hyt⟩
      cases hPt : P t
      · rfl
      · exfalso
        linarith [(hP_true t ht).mp hPt y hyt]

    have hSeamBdry_in_both : ∀ y ∈ β '' planarFrameBdry c r_cut,
        y ∈ annSurfCarrier S_lo ∧ y ∈ annSurfCarrier S_hi := by
      rintro _ ⟨u, hu_bdry, rfl⟩
      have hu_frame : u ∈ planarFrame c r₁ r₂ :=
        ⟨by linarith [hu_bdry.1], by linarith [hu_bdry.1], hu_bdry.2⟩
      have hu_sh12 : u ∈ plTorusShell (1 / 4) (1 / 2) := by
        have hu_sh_r12 : u ∈ {z : R3 | z ∈ plTorusShell r₁ r₂ ∧ 0 ≤ z 0 ∧ z 1 = c} := by
          rwa [hFrame_r12]
        exact ⟨le_trans hr₁_ge14 hu_sh_r12.1.1, le_trans hu_sh_r12.1.2 hr₂_le12⟩
      have hu0 : 0 ≤ u 0 := by
        have hu_sh_r12 : u ∈ {z : R3 | z ∈ plTorusShell r₁ r₂ ∧ 0 ≤ z 0 ∧ z 1 = c} := by
          rwa [hFrame_r12]
        exact hu_sh_r12.2.1
      have hu1 : u 1 = c := hu_bdry.2
      have hu_dist : plTorusDist u = r_cut :=
        (hDist_r12 u hu_frame).trans hu_bdry.1
      let γ : ℝ → R3 := fun r => β (sliceClamp r c u)
      have hMaps_sc : Set.MapsTo (fun r : ℝ => sliceClamp r c u)
          (Set.Icc r₁ r₂) (planarFrame c r₁ r₂) := by
        intro r ⟨hr_lo, hr_hi⟩
        have hr_14_12 : r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
          ⟨le_trans hr₁_ge14 hr_lo, le_trans hr_hi hr₂_le12⟩
        have hsc_bdry := (hClamp_props r hr_14_12 u hu_sh12 hu0 hu1).2.2.1
        exact ⟨by linarith [hsc_bdry.1], by linarith [hsc_bdry.1], hsc_bdry.2⟩
      have hCont_γ : ContinuousOn γ (Set.Icc r₁ r₂) := by
        have hCont_sc : Continuous (fun r : ℝ => sliceClamp r c u) :=
          hCont_clamp.comp (continuous_id.prodMk continuous_const)
        exact hCont_β.comp hCont_sc.continuousOn (hMaps_sc.mono_right hFrame_sub_sh)
      have hrcut_Icc : r_cut ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
        ⟨le_trans hr₁_ge14 (le_of_lt hrcut_lo), le_trans (le_of_lt hrcut_hi) hr₂_le12⟩
      have hγ_cut : γ r_cut = β u := by
        dsimp only [γ]
        rw [(hClamp_props r_cut hrcut_Icc u hu_sh12 hu0 hu1).2.2.2.2 hu_dist]
      have hγ_mem_S : ∀ r ∈ Set.Icc r₁ r₂,
          γ r ∈ annSurfCarrier S ∧ plTorusDist (Φ_col (γ r)) = r := by
        intro r hr
        have hr_14_12 : r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
          ⟨le_trans hr₁_ge14 hr.1, le_trans hr.2 hr₂_le12⟩
        have hw_frame : sliceClamp r c u ∈ planarFrame c r₁ r₂ := hMaps_sc hr
        have hw_dist : plTorusDist (sliceClamp r c u) = r :=
          (hClamp_props r hr_14_12 u hu_sh12 hu0 hu1).2.2.2.1
        have hγ_strip : γ r ∈
            {z : R3 | z ∈ annSurfCarrier S ∧ r₁ ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ r₂} := by
          rw [hStrip_eq]
          exact ⟨sliceClamp r c u, hw_frame, rfl⟩
        refine ⟨hγ_strip.1, ?_⟩
        dsimp only [γ]
        rw [hInv_β _ (hFrame_sub_sh hw_frame), hw_dist]
      refine ⟨?_, ?_⟩
      · by_contra hnot_lo
        rw [← hγ_cut] at hnot_lo
        have hOpen_compl : IsOpen (annSurfCarrier S_lo)ᶜ := (hClosed_carrier S_lo).isOpen_compl
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_compl (γ r_cut) hnot_lo
        obtain ⟨δ, hδ, hCont_δ⟩ := Metric.continuousOn_iff.mp hCont_γ
          r_cut ⟨le_of_lt hrcut_lo, le_of_lt hrcut_hi⟩ ε hε
        let r' : ℝ := max r₁ (r_cut - δ / 2)
        have hr'_lo : r₁ ≤ r' := le_max_left _ _
        have hr'_lt : r' < r_cut := max_lt hrcut_lo (by linarith)
        have hr'_Icc : r' ∈ Set.Icc r₁ r₂ := ⟨hr'_lo, le_of_lt (lt_trans hr'_lt hrcut_hi)⟩
        have hdist_lt : dist r' r_cut < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have hge : r_cut - δ / 2 ≤ r' := le_max_right _ _
          linarith
        have hInBall : γ r' ∈ Metric.ball (γ r_cut) ε := hCont_δ r' hr'_Icc hdist_lt
        obtain ⟨hγ_S, hγ_r⟩ := hγ_mem_S r' hr'_Icc
        exact hBall hInBall (hStrictLo_mem hγ_S (by linarith))
      · by_contra hnot_hi
        rw [← hγ_cut] at hnot_hi
        have hOpen_compl : IsOpen (annSurfCarrier S_hi)ᶜ := (hClosed_carrier S_hi).isOpen_compl
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_compl (γ r_cut) hnot_hi
        obtain ⟨δ, hδ, hCont_δ⟩ := Metric.continuousOn_iff.mp hCont_γ
          r_cut ⟨le_of_lt hrcut_lo, le_of_lt hrcut_hi⟩ ε hε
        let r' : ℝ := min r₂ (r_cut + δ / 2)
        have hr'_hi : r' ≤ r₂ := min_le_left _ _
        have hr'_gt : r_cut < r' := lt_min hrcut_hi (by linarith)
        have hr'_Icc : r' ∈ Set.Icc r₁ r₂ := ⟨le_of_lt (lt_trans hrcut_lo hr'_gt), hr'_hi⟩
        have hdist_lt : dist r' r_cut < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have hle : r' ≤ r_cut + δ / 2 := min_le_right _ _
          linarith
        have hInBall : γ r' ∈ Metric.ball (γ r_cut) ε := hCont_δ r' hr'_Icc hdist_lt
        obtain ⟨hγ_S, hγ_r⟩ := hγ_mem_S r' hr'_Icc
        exact hBall hInBall (hStrictHi_mem hγ_S (by linarith))

    have hCar_lo : annSurfCarrier S_lo =
        {y : R3 | y ∈ annSurfCarrier S ∧ plTorusDist (Φ_col y) ≤ r_cut} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨t, ht_lo, hyt⟩
        obtain ⟨ht, hPt⟩ := List.mem_filter.mp ht_lo
        exact ⟨⟨t, ht, hyt⟩, (hP_true t ht).mp hPt y hyt⟩
      · rintro y ⟨hyS, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hStrictLo_mem hyS hlt
        · obtain ⟨hu_frame, hβ_y⟩ := hCollarPt y hyS (by linarith) (by linarith)
          have hu_bdry : Φ_col y ∈ planarFrameBdry c r_cut :=
            ⟨(hDist_r12 (Φ_col y) hu_frame).symm.trans heq, hu_frame.2.2⟩
          exact (hSeamBdry_in_both y ⟨Φ_col y, hu_bdry, hβ_y⟩).1

    have hCar_hi : annSurfCarrier S_hi =
        {y : R3 | y ∈ annSurfCarrier S ∧ r_cut ≤ plTorusDist (Φ_col y)} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨t, ht_hi, hyt⟩
        obtain ⟨ht, hPt⟩ := List.mem_filter.mp ht_hi
        have hPf : P t = false := by simpa using hPt
        exact ⟨⟨t, ht, hyt⟩, (hP_false t ht).mp hPf y hyt⟩
      · rintro y ⟨hyS, hge⟩
        rcases lt_or_eq_of_le hge with hgt | heq
        · exact hStrictHi_mem hyS hgt
        · obtain ⟨hu_frame, hβ_y⟩ := hCollarPt y hyS (by linarith) (by linarith)
          have hu_bdry : Φ_col y ∈ planarFrameBdry c r_cut :=
            ⟨(hDist_r12 (Φ_col y) hu_frame).symm.trans heq.symm, hu_frame.2.2⟩
          exact (hSeamBdry_in_both y ⟨Φ_col y, hu_bdry, hβ_y⟩).2

    
    have hSeamBdry_in_bdry : ∀ y ∈ β '' planarFrameBdry c r_cut,
        y ∈ annBdryCarrier S_lo ∧ y ∈ annBdryCarrier S_hi := by
      intro y hy_seam
      obtain ⟨⟨t₁, ht₁_lo, hyt₁⟩, ⟨t₂, ht₂_hi, hyt₂⟩⟩ := hSeamBdry_in_both y hy_seam
      obtain ⟨ht₁, hPt₁⟩ := List.mem_filter.mp ht₁_lo
      obtain ⟨ht₂, hPt₂_not⟩ := List.mem_filter.mp ht₂_hi
      have hPt₂ : P t₂ = false := by simpa using hPt₂_not
      let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
      let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
      let I : Set R3 := V₁ ∩ V₂
      have hy_I : y ∈ convexHull ℝ I := by
        have hInt : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hyt₁, hyt₂⟩
        rwa [hS.2.2.2.1 t₁ ht₁ t₂ ht₂] at hInt
      have hI_rcut : ∀ w ∈ I, plTorusDist (Φ_col w) = r_cut := by
        rintro w ⟨hw₁, hw₂⟩
        exact le_antisymm
          ((hP_true t₁ ht₁).mp hPt₁ w (subset_convexHull ℝ _ hw₁))
          ((hP_false t₂ ht₂).mp hPt₂ w (subset_convexHull ℝ _ hw₂))
      have hNotAll3 : ¬ (t₁.1 ∈ I ∧ t₁.2.1 ∈ I ∧ t₁.2.2 ∈ I) := by
        rintro ⟨h1, h2, h3⟩
        obtain ⟨ℓ₁, hℓ₁⟩ := hAff_r t₁ (hS_in_K₂ t₁ ht₁)
        have ha : t₁.1 ∈ annTriSet t₁ := subset_convexHull ℝ _ (by simp)
        have hb : t₁.2.1 ∈ annTriSet t₁ := subset_convexHull ℝ _ (by simp)
        have hd : t₁.2.2 ∈ annTriSet t₁ := subset_convexHull ℝ _ (by simp)
        have h0 : plTorusDist (Φ_col (triCentroid t₁)) = ℓ₁ (triCentroid t₁) :=
          hℓ₁ (hCentroid_mem t₁)
        have ha' : plTorusDist (Φ_col t₁.1) = ℓ₁ t₁.1 := hℓ₁ ha
        have hb' : plTorusDist (Φ_col t₁.2.1) = ℓ₁ t₁.2.1 := hℓ₁ hb
        have hd' : plTorusDist (Φ_col t₁.2.2) = ℓ₁ t₁.2.2 := hℓ₁ hd
        have hCent_eq : plTorusDist (Φ_col (triCentroid t₁)) = r_cut := by
          rw [h0, hAffR_centroid, ← ha', ← hb', ← hd',
            hI_rcut t₁.1 h1, hI_rcut t₁.2.1 h2, hI_rcut t₁.2.2 h3]
          ring
        exact hCentNe t₁ ht₁ hCent_eq

      have hT₁_distinct : t₁.1 ≠ t₁.2.1 ∧ t₁.2.1 ≠ t₁.2.2 ∧ t₁.2.2 ≠ t₁.1 := by
        have hNC := hS.2.2.1 t₁ ht₁
        refine ⟨?_, ?_, ?_⟩
        · intro h; apply hNC; rw [h]; exact (collinear_pair ℝ t₁.2.1 t₁.2.2).subset (by intro z hz; simp at hz ⊢; tauto)
        · intro h; apply hNC; rw [h]; exact (collinear_pair ℝ t₁.1 t₁.2.2).subset (by intro z hz; simp at hz ⊢; tauto)
        · intro h; apply hNC; rw [h]; exact (collinear_pair ℝ t₁.1 t₁.2.1).subset (by intro z hz; simp at hz ⊢; tauto)

      have hSingleCase : ∀ v : R3, I = {v} →
          y ∈ annBdryCarrier S_lo ∧ y ∈ annBdryCarrier S_hi := by
        intro v hI_eq
        have hy_eq : y = v := by
          rw [hI_eq, convexHull_singleton] at hy_I
          exact hy_I
        have hv_mem : v ∈ I := by rw [hI_eq]; exact rfl
        have hv_lo : v ∈ annSurfVerts S_lo := hMemSurfVerts.mpr ⟨t₁, ht₁_lo, hv_mem.1⟩
        have hv_hi : v ∈ annSurfVerts S_hi := hMemSurfVerts.mpr ⟨t₂, ht₂_hi, hv_mem.2⟩
        obtain ⟨x, hvx_lo, hxv_hi⟩ := hSeamOut v hv_lo hv_hi
        have hvx_bdry : (v, x) ∈ annBdryEdges S_lo :=
          (hBdryLo (v, x)).mpr (Or.inr ⟨hvx_lo, hxv_hi⟩)
        have hxv_bdry : (x, v) ∈ annBdryEdges S_hi :=
          (hBdryHi (x, v)).mpr (Or.inr ⟨hxv_hi, hvx_lo⟩)
        rw [hy_eq]
        exact ⟨⟨(v, x), hvx_bdry, left_mem_segment ℝ v x⟩,
               ⟨(x, v), hxv_bdry, right_mem_segment ℝ x v⟩⟩

      have hPairCase : ∀ p q : R3, p ≠ q → I = {p, q} →
          (p, q) ∈ annDirEdges S_lo →
          y ∈ annBdryCarrier S_lo ∧ y ∈ annBdryCarrier S_hi := by
        intro p q hpq hI_eq hpq_lo
        have hp_V₂ : p ∈ V₂ := (show p ∈ I by rw [hI_eq]; simp).2
        have hq_V₂ : q ∈ V₂ := (show q ∈ I by rw [hI_eq]; simp).2
        have hpq_or_qp : (p, q) ∈ annDirEdges S_hi ∨ (q, p) ∈ annDirEdges S_hi := by
          simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp_V₂ hq_V₂
          rcases hp_V₂ with rfl | rfl | rfl <;> rcases hq_V₂ with hq1 | hq2 | hq3
          · exact False.elim (hpq hq1.symm)
          · left; rw [hq2]; exact List.mem_flatMap.mpr ⟨t₂, ht₂_hi, by simp⟩
          · right; rw [hq3]; exact List.mem_flatMap.mpr ⟨t₂, ht₂_hi, by simp⟩
          · right; rw [hq1]; exact List.mem_flatMap.mpr ⟨t₂, ht₂_hi, by simp⟩
          · exact False.elim (hpq hq2.symm)
          · left; rw [hq3]; exact List.mem_flatMap.mpr ⟨t₂, ht₂_hi, by simp⟩
          · left; rw [hq1]; exact List.mem_flatMap.mpr ⟨t₂, ht₂_hi, by simp⟩
          · right; rw [hq2]; exact List.mem_flatMap.mpr ⟨t₂, ht₂_hi, by simp⟩
          · exact False.elim (hpq hq3.symm)
        have hqp_hi : (q, p) ∈ annDirEdges S_hi := by
          rcases hpq_or_qp with hpq_hi | hqp_hi
          · exact False.elim (hDisjDirFilter S P hS.2.1 (p, q) hpq_lo hpq_hi)
          · exact hqp_hi
        have hpq_bdry : (p, q) ∈ annBdryEdges S_lo :=
          (hBdryLo (p, q)).mpr (Or.inr ⟨hpq_lo, hqp_hi⟩)
        have hqp_bdry : (q, p) ∈ annBdryEdges S_hi :=
          (hBdryHi (q, p)).mpr (Or.inr ⟨hqp_hi, hpq_lo⟩)
        have hy_seg : y ∈ segment ℝ p q := by
          rwa [hI_eq, convexHull_pair] at hy_I
        have hy_seg' : y ∈ segment ℝ q p := by
          rwa [segment_symm ℝ]
        exact ⟨⟨(p, q), hpq_bdry, hy_seg⟩, ⟨(q, p), hqp_bdry, hy_seg'⟩⟩

      by_cases h1 : t₁.1 ∈ I <;> by_cases h2 : t₁.2.1 ∈ I <;> by_cases h3 : t₁.2.2 ∈ I
      · exact False.elim (hNotAll3 ⟨h1, h2, h3⟩)
      · refine hPairCase t₁.1 t₁.2.1 hT₁_distinct.1 ?_
          (List.mem_flatMap.mpr ⟨t₁, ht₁_lo, by simp⟩)
        ext z
        constructor
        · intro hz; rcases hz.1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (h3 hz)
        · rintro (rfl | rfl) <;> assumption
      · refine hPairCase t₁.2.2 t₁.1 hT₁_distinct.2.2 ?_
          (List.mem_flatMap.mpr ⟨t₁, ht₁_lo, by simp⟩)
        ext z
        constructor
        · intro hz; rcases hz.1 with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact False.elim (h2 hz)
          · exact Or.inl rfl
        · rintro (rfl | rfl) <;> assumption
      · refine hSingleCase t₁.1 ?_
        ext z
        constructor
        · intro hz; rcases hz.1 with rfl | rfl | rfl
          · rfl
          · exact False.elim (h2 hz)
          · exact False.elim (h3 hz)
        · rintro rfl; exact h1
      · refine hPairCase t₁.2.1 t₁.2.2 hT₁_distinct.2.1 ?_
          (List.mem_flatMap.mpr ⟨t₁, ht₁_lo, by simp⟩)
        ext z
        constructor
        · intro hz; rcases hz.1 with rfl | rfl | rfl
          · exact False.elim (h1 hz)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> assumption
      · refine hSingleCase t₁.2.1 ?_
        ext z
        constructor
        · intro hz; rcases hz.1 with rfl | rfl | rfl
          · exact False.elim (h1 hz)
          · rfl
          · exact False.elim (h3 hz)
        · rintro rfl; exact h2
      · refine hSingleCase t₁.2.2 ?_
        ext z
        constructor
        · intro hz; rcases hz.1 with rfl | rfl | rfl
          · exact False.elim (h1 hz)
          · exact False.elim (h2 hz)
          · rfl
        · rintro rfl; exact h3
      · exfalso
        have hI_empty : I = ∅ := by
          ext z
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hz
          rcases hz.1 with rfl | rfl | rfl
          · exact h1 hz
          · exact h2 hz
          · exact h3 hz
        rw [hI_empty, convexHull_empty] at hy_I
        exact hy_I

    have hBdryCar_lo : annBdryCarrier S_lo =
        {y : R3 | y ∈ annBdryCarrier S ∧ plTorusDist (Φ_col y) < r_cut} ∪
        (β '' planarFrameBdry c r_cut) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨e, he_lo, hye⟩
        rcases (hBdryLo e).mp he_lo with ⟨he_S, he_dir_lo⟩ | ⟨he_dir_lo, hswap_hi⟩
        · left
          have hy_S : y ∈ annBdryCarrier S := ⟨e, he_S, hye⟩
          have hy_car_lo : y ∈ annSurfCarrier S_lo := hDirEdge_sub_carrier he_dir_lo hye
          rw [hCar_lo] at hy_car_lo
          exact ⟨hy_S, lt_of_le_of_ne hy_car_lo.2 (hBdry_ne y hy_S)⟩
        · right
          have hy_car_lo : y ∈ annSurfCarrier S_lo := hDirEdge_sub_carrier he_dir_lo hye
          have hy_car_hi : y ∈ annSurfCarrier S_hi :=
            hDirEdge_sub_carrier hswap_hi (by rwa [segment_symm ℝ])
          rw [hCar_lo] at hy_car_lo
          rw [hCar_hi] at hy_car_hi
          have hy_eq : plTorusDist (Φ_col y) = r_cut := le_antisymm hy_car_lo.2 hy_car_hi.2
          obtain ⟨hu_frame, hβ_y⟩ := hCollarPt y hy_car_lo.1 (by linarith) (by linarith)
          exact ⟨Φ_col y, ⟨(hDist_r12 _ hu_frame).symm.trans hy_eq, hu_frame.2.2⟩, hβ_y⟩
      · rintro y (⟨⟨e, he_S, hye⟩, hlt⟩ | hy_seam)
        · have he_dir_S : e ∈ annDirEdges S := (List.mem_filter.mp he_S).1
          rcases List.mem_flatMap.mp he_dir_S with ⟨t, ht, het⟩
          have ht_lo : t ∈ S_lo := by
            refine List.mem_filter.mpr ⟨ht, ?_⟩
            cases hPt : P t
            · exfalso
              have ht_hi : t ∈ S_hi := List.mem_filter.mpr ⟨ht, by simp [hPt]⟩
              have he_dir_hi : e ∈ annDirEdges S_hi := List.mem_flatMap.mpr ⟨t, ht_hi, het⟩
              have hy_car_hi : y ∈ annSurfCarrier S_hi := hDirEdge_sub_carrier he_dir_hi hye
              rw [hCar_hi] at hy_car_hi
              linarith [hy_car_hi.2]
            · rfl
          have he_dir_lo : e ∈ annDirEdges S_lo := List.mem_flatMap.mpr ⟨t, ht_lo, het⟩
          exact ⟨e, (hBdryLo e).mpr (Or.inl ⟨he_S, he_dir_lo⟩), hye⟩
        · exact (hSeamBdry_in_bdry y hy_seam).1

    have hBdryCar_hi : annBdryCarrier S_hi =
        {y : R3 | y ∈ annBdryCarrier S ∧ r_cut < plTorusDist (Φ_col y)} ∪
        (β '' planarFrameBdry c r_cut) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨e, he_hi, hye⟩
        rcases (hBdryHi e).mp he_hi with ⟨he_S, he_dir_hi⟩ | ⟨he_dir_hi, hswap_lo⟩
        · left
          have hy_S : y ∈ annBdryCarrier S := ⟨e, he_S, hye⟩
          have hy_car_hi : y ∈ annSurfCarrier S_hi := hDirEdge_sub_carrier he_dir_hi hye
          rw [hCar_hi] at hy_car_hi
          exact ⟨hy_S, lt_of_le_of_ne hy_car_hi.2 (hBdry_ne y hy_S).symm⟩
        · right
          have hy_car_hi : y ∈ annSurfCarrier S_hi := hDirEdge_sub_carrier he_dir_hi hye
          have hy_car_lo : y ∈ annSurfCarrier S_lo :=
            hDirEdge_sub_carrier hswap_lo (by rwa [segment_symm ℝ])
          rw [hCar_lo] at hy_car_lo
          rw [hCar_hi] at hy_car_hi
          have hy_eq : plTorusDist (Φ_col y) = r_cut := le_antisymm hy_car_lo.2 hy_car_hi.2
          obtain ⟨hu_frame, hβ_y⟩ := hCollarPt y hy_car_lo.1 (by linarith) (by linarith)
          exact ⟨Φ_col y, ⟨(hDist_r12 _ hu_frame).symm.trans hy_eq, hu_frame.2.2⟩, hβ_y⟩
      · rintro y (⟨⟨e, he_S, hye⟩, hgt⟩ | hy_seam)
        · have he_dir_S : e ∈ annDirEdges S := (List.mem_filter.mp he_S).1
          rcases List.mem_flatMap.mp he_dir_S with ⟨t, ht, het⟩
          have ht_hi : t ∈ S_hi := by
            refine List.mem_filter.mpr ⟨ht, ?_⟩
            cases hPt : P t
            · rfl
            · exfalso
              have ht_lo : t ∈ S_lo := List.mem_filter.mpr ⟨ht, hPt⟩
              have he_dir_lo : e ∈ annDirEdges S_lo := List.mem_flatMap.mpr ⟨t, ht_lo, het⟩
              have hy_car_lo : y ∈ annSurfCarrier S_lo := hDirEdge_sub_carrier he_dir_lo hye
              rw [hCar_lo] at hy_car_lo
              linarith [hy_car_lo.2]
          have he_dir_hi : e ∈ annDirEdges S_hi := List.mem_flatMap.mpr ⟨t, ht_hi, het⟩
          exact ⟨e, (hBdryHi e).mpr (Or.inl ⟨he_S, he_dir_hi⟩), hye⟩
        · exact (hSeamBdry_in_bdry y hy_seam).2

    exact ⟨S_lo, S_hi, hSub_lo_S, hSub_hi_S, hSurf_lo, hSurf_hi, hChi_add,
      hCar_lo, hCar_hi, hBdryCar_lo, hBdryCar_hi⟩

  
  have hBdry29_eq : {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} =
      planarFrameBdry c (29 / 64) := hBdryEqFrame (29 / 64) (by norm_num) (by norm_num)
  have hBdry19_eq : {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c} =
      planarFrameBdry c (19 / 64) := hBdryEqFrame (19 / 64) (by norm_num) (by norm_num)
  have hBdry_rb_eq : {u : R3 | u ∈ plTorusBdry r_b ∧ 0 ≤ u 0 ∧ u 1 = c} =
      planarFrameBdry c r_b := hBdryEqFrame r_b (by linarith) (by linarith)
  have hBdry_ra_eq : {v : R3 | v ∈ plTorusBdry r_a ∧ 0 ≤ v 0 ∧ v 1 = c} =
      planarFrameBdry c r_a := hBdryEqFrame r_a (by linarith) (by linarith)

  have hDist_βout_bdry : ∀ r : ℝ, 7 / 16 ≤ r → r ≤ 1 / 2 →
      ∀ y ∈ β_out '' planarFrameBdry c r, plTorusDist (Φ_col y) = r := by
    rintro r hr_lo hr_hi _ ⟨u, hu, rfl⟩
    have hu_b : u ∈ {z : R3 | z ∈ plTorusBdry r ∧ 0 ≤ z 0 ∧ z 1 = c} := by
      rwa [hBdryEqFrame r (by linarith) hr_hi]
    have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := by
      have hd : plTorusDist u = r := hu_b.1
      exact ⟨by linarith, by linarith⟩
    rw [hInv_βout u hu_sh]
    exact hu_b.1

  have hDist_βin_bdry : ∀ r : ℝ, 1 / 4 ≤ r → r ≤ 5 / 16 →
      ∀ y ∈ β_in '' planarFrameBdry c r, plTorusDist (Φ_col y) = r := by
    rintro r hr_lo hr_hi _ ⟨v, hv, rfl⟩
    have hv_b : v ∈ {z : R3 | z ∈ plTorusBdry r ∧ 0 ≤ z 0 ∧ z 1 = c} := by
      rwa [hBdryEqFrame r hr_lo (by linarith)]
    have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := by
      have hd : plTorusDist v = r := hv_b.1
      exact ⟨by linarith, by linarith⟩
    rw [hInv_βin v hv_sh]
    exact hv_b.1

  
  have hStrip_out_K₂ :
      {y : R3 | y ∈ annSurfCarrier K₂ ∧
        57 / 128 - δ_col ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64} =
      β_out '' planarFrame c (57 / 128 - δ_col) (29 / 64) := by
    have hLhs : {y : R3 | y ∈ annSurfCarrier K₂ ∧
        57 / 128 - δ_col ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64} =
        {y : R3 | y ∈ annSurfCarrier K₂ ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} := by
      ext y
      constructor
      · intro hy; exact ⟨hy.1, hy.2.1⟩
      · intro hy; exact ⟨hy.1, hy.2, (hK₂_sub hy.1).2.2⟩
    rw [hLhs, hCol_out, (hShellEqFrame (57 / 128 - δ_col) (29 / 64)
      (by linarith) (by linarith) (by norm_num)).1]

  have hBuf_out_K₂ : ∀ t ∈ K₂, (∃ y ∈ annTriSet t, plTorusDist (Φ_col y) = r_b) →
      ∀ y ∈ annTriSet t,
        57 / 128 - δ_col ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64 := by
    rintro t ht ⟨y₀, hy₀, hy₀_eq⟩ y hy
    rcases hCut t ht (57 / 128 - (3 / 4) * δ_col) (by simp) with hLe | hGe
    · exfalso
      linarith [hLe y₀ hy₀]
    · exact ⟨by linarith [hGe y hy], (hK₂_sub ⟨t, ht, hy⟩).2.2⟩

  have hBdry_K₂_frame : annBdryCarrier K₂ =
      (β_out '' planarFrameBdry c (29 / 64)) ∪ (β_in '' planarFrameBdry c (19 / 64)) := by
    rw [hK₂_bdry, hBdry29_eq, hBdry19_eq]

  have hBdry_ne_rb : ∀ y ∈ annBdryCarrier K₂, plTorusDist (Φ_col y) ≠ r_b := by
    intro y hy
    rw [hBdry_K₂_frame] at hy
    rcases hy with hy29 | hy19
    · have hd := hDist_βout_bdry (29 / 64) (by norm_num) (by norm_num) y hy29
      linarith
    · have hd := hDist_βin_bdry (19 / 64) (by norm_num) (by norm_num) y hy19
      linarith

  obtain ⟨K_le_b, K_cap_out, hSub_leb_K₂, hSub_capout_K₂,
      hSurf_leb, hSurf_capout, hChi_out, hCar_leb, hCar_capout,
      hBdry_leb_raw, hBdry_capout_raw⟩ :=
    hSingleCut K₂ (7 / 16) (1 / 2) (57 / 128 - δ_col) r_b (29 / 64) β_out
      hK₂_surf2 (fun _ ht => ht)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) le_rfl
      hCont_βout hInv_βout hStrip_out_K₂ hBuf_out_K₂ hBdry_ne_rb
      (fun t ht => hCut t ht r_b (by simp))

  have hBdry_leb : annBdryCarrier K_le_b =
      (β_in '' planarFrameBdry c (19 / 64)) ∪ (β_out '' planarFrameBdry c r_b) := by
    rw [hBdry_leb_raw]
    have hFilt : {y : R3 | y ∈ annBdryCarrier K₂ ∧ plTorusDist (Φ_col y) < r_b} =
        β_in '' planarFrameBdry c (19 / 64) := by
      ext y
      rw [Set.mem_ofPred_eq, hBdry_K₂_frame]
      constructor
      · rintro ⟨hy29 | hy19, hlt⟩
        · exfalso
          linarith [hDist_βout_bdry (29 / 64) (by norm_num) (by norm_num) y hy29]
        · exact hy19
      · intro hy19
        exact ⟨Or.inr hy19, by linarith [hDist_βin_bdry (19 / 64) (by norm_num) (by norm_num) y hy19]⟩
    rw [hFilt]

  have hBdry_capout : annBdryCarrier K_cap_out =
      (β_out '' planarFrameBdry c (29 / 64)) ∪ (β_out '' planarFrameBdry c r_b) := by
    rw [hBdry_capout_raw]
    have hFilt : {y : R3 | y ∈ annBdryCarrier K₂ ∧ r_b < plTorusDist (Φ_col y)} =
        β_out '' planarFrameBdry c (29 / 64) := by
      ext y
      rw [Set.mem_ofPred_eq, hBdry_K₂_frame]
      constructor
      · rintro ⟨hy29 | hy19, hgt⟩
        · exact hy29
        · exfalso
          linarith [hDist_βin_bdry (19 / 64) (by norm_num) (by norm_num) y hy19]
      · intro hy29
        exact ⟨Or.inl hy29, by linarith [hDist_βout_bdry (29 / 64) (by norm_num) (by norm_num) y hy29]⟩
    rw [hFilt]

  
  have hStrip_in_leb :
      {y : R3 | y ∈ annSurfCarrier K_le_b ∧
        19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
      β_in '' planarFrame c (19 / 64) (39 / 128 + δ_col) := by
    have hLhs : {y : R3 | y ∈ annSurfCarrier K_le_b ∧
        19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        {y : R3 | y ∈ annSurfCarrier K₂ ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} := by
      ext y
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hCar_leb, Set.mem_ofPred_eq]
      constructor
      · intro hy; exact ⟨hy.1.1, hy.2.2⟩
      · intro hy; exact ⟨⟨hy.1, by linarith⟩, (hK₂_sub hy.1).2.1, hy.2⟩
    rw [hLhs, hCol_in, (hShellEqFrame (19 / 64) (39 / 128 + δ_col)
      (by norm_num) (by linarith) (by linarith)).1]

  have hBuf_in_leb : ∀ t ∈ K_le_b, (∃ y ∈ annTriSet t, plTorusDist (Φ_col y) = r_a) →
      ∀ y ∈ annTriSet t,
        19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col := by
    rintro t ht ⟨y₀, hy₀, hy₀_eq⟩ y hy
    have htK₂ : t ∈ K₂ := hSub_leb_K₂ t ht
    rcases hCut t htK₂ (39 / 128 + (3 / 4) * δ_col) (by simp) with hLe | hGe
    · exact ⟨(hK₂_sub ⟨t, htK₂, hy⟩).2.1, by linarith [hLe y hy]⟩
    · exfalso
      linarith [hGe y₀ hy₀]

  have hBdry_ne_ra : ∀ y ∈ annBdryCarrier K_le_b, plTorusDist (Φ_col y) ≠ r_a := by
    intro y hy
    rw [hBdry_leb] at hy
    rcases hy with hy19 | hyrb
    · have hd := hDist_βin_bdry (19 / 64) (by norm_num) (by norm_num) y hy19
      linarith
    · have hd := hDist_βout_bdry r_b (by linarith) (by linarith) y hyrb
      linarith

  obtain ⟨K_cap_in, K_sub, hSub_capin_leb, _hSub_sub_leb,
      hSurf_capin, hSurf_sub, hChi_in, hCar_capin, hCar_sub_raw,
      hBdry_capin_raw, hBdry_sub_raw⟩ :=
    hSingleCut K_le_b (1 / 4) (5 / 16) (19 / 64) r_a (39 / 128 + δ_col) β_in
      hSurf_leb hSub_leb_K₂
      le_rfl (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
      hCont_βin hInv_βin hStrip_in_leb hBuf_in_leb hBdry_ne_ra
      (fun t ht => hCut t (hSub_leb_K₂ t ht) r_a (by simp))

  have hCar_sub : annSurfCarrier K_sub =
      {y : R3 | y ∈ annSurfCarrier K₂ ∧
        r_a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_b} := by
    ext y
    rw [hCar_sub_raw, Set.mem_ofPred_eq, hCar_leb, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    tauto

  have hBdry_sub : annBdryCarrier K_sub =
      (β_out '' {u : R3 | u ∈ plTorusBdry r_b ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
      (β_in '' {v : R3 | v ∈ plTorusBdry r_a ∧ 0 ≤ v 0 ∧ v 1 = c}) := by
    rw [hBdry_sub_raw, hBdry_rb_eq, hBdry_ra_eq]
    have hFilt : {y : R3 | y ∈ annBdryCarrier K_le_b ∧ r_a < plTorusDist (Φ_col y)} =
        β_out '' planarFrameBdry c r_b := by
      ext y
      rw [Set.mem_ofPred_eq, hBdry_leb]
      constructor
      · rintro ⟨hy19 | hyrb, hgt⟩
        · exfalso
          linarith [hDist_βin_bdry (19 / 64) (by norm_num) (by norm_num) y hy19]
        · exact hyrb
      · intro hyrb
        exact ⟨Or.inr hyrb, by linarith [hDist_βout_bdry r_b (by linarith) (by linarith) y hyrb]⟩
    rw [hFilt]

  have hBdry_capin : annBdryCarrier K_cap_in =
      (β_in '' planarFrameBdry c (19 / 64)) ∪ (β_in '' planarFrameBdry c r_a) := by
    rw [hBdry_capin_raw]
    have hFilt : {y : R3 | y ∈ annBdryCarrier K_le_b ∧ plTorusDist (Φ_col y) < r_a} =
        β_in '' planarFrameBdry c (19 / 64) := by
      ext y
      rw [Set.mem_ofPred_eq, hBdry_leb]
      constructor
      · rintro ⟨hy19 | hyrb, hlt⟩
        · exact hy19
        · exfalso
          linarith [hDist_βout_bdry r_b (by linarith) (by linarith) y hyrb]
      · intro hy19
        exact ⟨Or.inl hy19, by linarith [hDist_βin_bdry (19 / 64) (by norm_num) (by norm_num) y hy19]⟩
    rw [hFilt]

  
  obtain ⟨hFrame_out, hDist_out⟩ :=
    hShellEqFrame r_b (29 / 64) (by linarith) (by linarith) (by norm_num)
  obtain ⟨hFrame_in, hDist_in⟩ :=
    hShellEqFrame (19 / 64) r_a (by norm_num) (by linarith) (by linarith)

  have hFrameOut_sub_sh : planarFrame c r_b (29 / 64) ⊆ plTorusShell (7 / 16) (1 / 2) := by
    intro u hu
    rw [← hFrame_out] at hu
    exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩

  have hFrameIn_sub_sh : planarFrame c (19 / 64) r_a ⊆ plTorusShell (1 / 4) (5 / 16) := by
    intro v hv
    rw [← hFrame_in] at hv
    exact ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩

  have hCar_capout_img : annSurfCarrier K_cap_out = β_out '' planarFrame c r_b (29 / 64) := by
    rw [hCar_capout]
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hyK₂, hge_rb⟩
      have hy_col : y ∈ β_out '' planarFrame c (57 / 128 - δ_col) (29 / 64) := by
        rw [← hStrip_out_K₂]
        exact ⟨hyK₂, by linarith, (hK₂_sub hyK₂).2.2⟩
      rcases hy_col with ⟨u, hu, rfl⟩
      have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := by
        have hu' : u ∈ {z : R3 | z ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ z 0 ∧ z 1 = c} := by
          rwa [(hShellEqFrame (57 / 128 - δ_col) (29 / 64) (by linarith) (by linarith) (by norm_num)).1]
        exact ⟨by linarith [hu'.1.1], by linarith [hu'.1.2]⟩
      rw [hInv_βout u hu_sh] at hge_rb
      have hu_dist := (hShellEqFrame (57 / 128 - δ_col) (29 / 64)
        (by linarith) (by linarith) (by norm_num)).2 u hu
      exact ⟨u, ⟨by linarith, hu.2.1, hu.2.2⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hu_wide : u ∈ planarFrame c (57 / 128 - δ_col) (29 / 64) :=
        ⟨by linarith [hu.1], hu.2.1, hu.2.2⟩
      have hy_strip : β_out u ∈
          {z : R3 | z ∈ annSurfCarrier K₂ ∧
            57 / 128 - δ_col ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ 29 / 64} := by
        rw [hStrip_out_K₂]
        exact ⟨u, hu_wide, rfl⟩
      refine ⟨hy_strip.1, ?_⟩
      rw [hInv_βout u (hFrameOut_sub_sh hu), hDist_out u hu]
      exact hu.1

  have hCar_capin_img : annSurfCarrier K_cap_in = β_in '' planarFrame c (19 / 64) r_a := by
    rw [hCar_capin]
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hy_leb, hle_ra⟩
      have hy_col : y ∈ β_in '' planarFrame c (19 / 64) (39 / 128 + δ_col) := by
        rw [← hStrip_in_leb]
        rw [hCar_leb] at hy_leb
        exact ⟨by rwa [hCar_leb], (hK₂_sub hy_leb.1).2.1, by linarith⟩
      rcases hy_col with ⟨v, hv, rfl⟩
      have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := by
        have hv' : v ∈ {z : R3 | z ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ z 0 ∧ z 1 = c} := by
          rwa [(hShellEqFrame (19 / 64) (39 / 128 + δ_col) (by norm_num) (by linarith) (by linarith)).1]
        exact ⟨by linarith [hv'.1.1], by linarith [hv'.1.2]⟩
      rw [hInv_βin v hv_sh] at hle_ra
      have hv_dist := (hShellEqFrame (19 / 64) (39 / 128 + δ_col)
        (by norm_num) (by linarith) (by linarith)).2 v hv
      exact ⟨v, ⟨hv.1, by linarith, hv.2.2⟩, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hv_wide : v ∈ planarFrame c (19 / 64) (39 / 128 + δ_col) :=
        ⟨hv.1, by linarith [hv.2.1], hv.2.2⟩
      have hy_strip : β_in v ∈
          {z : R3 | z ∈ annSurfCarrier K_le_b ∧
            19 / 64 ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} := by
        rw [hStrip_in_leb]
        exact ⟨v, hv_wide, rfl⟩
      refine ⟨hy_strip.1, ?_⟩
      rw [hInv_βin v (hFrameIn_sub_sh hv), hDist_in v hv]
      exact hv.2.1

  
  have hInj_Φ_out : Set.InjOn Φ_col (annSurfCarrier K_cap_out) := by
    rw [hCar_capout_img]
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
    rw [hInv_βout u₁ (hFrameOut_sub_sh hu₁), hInv_βout u₂ (hFrameOut_sub_sh hu₂)] at hEq
    rw [hEq]

  have hInj_Φ_in : Set.InjOn Φ_col (annSurfCarrier K_cap_in) := by
    rw [hCar_capin_img]
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hEq
    rw [hInv_βin v₁ (hFrameIn_sub_sh hv₁), hInv_βin v₂ (hFrameIn_sub_sh hv₂)] at hEq
    rw [hEq]

  let T_cap_out : List AnnTri3 := K_cap_out.map (fun t => (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2))
  let T_cap_in : List AnnTri3 := K_cap_in.map (fun t => (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2))

  obtain ⟨hSurf_Tout, hCar_Tout_raw, hBdry_Tout_raw, hChi_Tout⟩ :=
    hPushSurf K_cap_out Φ_col hSurf_capout hInj_Φ_out
      (fun t ht => hAff_Φ t (hSub_capout_K₂ t ht))

  obtain ⟨hSurf_Tin, hCar_Tin_raw, hBdry_Tin_raw, hChi_Tin⟩ :=
    hPushSurf K_cap_in Φ_col hSurf_capin hInj_Φ_in
      (fun t ht => hAff_Φ t (hSub_leb_K₂ t (hSub_capin_leb t ht)))

  have hImg_βout_id : ∀ A : Set R3, A ⊆ plTorusShell (7 / 16) (1 / 2) →
      Φ_col '' (β_out '' A) = A := by
    intro A hA
    rw [Set.image_image]
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      dsimp only
      rwa [hInv_βout w (hA hw)]
    · intro hu
      exact ⟨u, hu, hInv_βout u (hA hu)⟩

  have hImg_βin_id : ∀ A : Set R3, A ⊆ plTorusShell (1 / 4) (5 / 16) →
      Φ_col '' (β_in '' A) = A := by
    intro A hA
    rw [Set.image_image]
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      dsimp only
      rwa [hInv_βin w (hA hw)]
    · intro hv
      exact ⟨v, hv, hInv_βin v (hA hv)⟩

  have hCar_Tout : annSurfCarrier T_cap_out = planarFrame c r_b (29 / 64) := by
    rw [hCar_Tout_raw, hCar_capout_img, hImg_βout_id _ hFrameOut_sub_sh]

  have hBdry_Tout : annBdryCarrier T_cap_out =
      planarFrameBdry c r_b ∪ planarFrameBdry c (29 / 64) := by
    rw [hBdry_Tout_raw, hBdry_capout, Set.image_union,
      hImg_βout_id _ (by intro u hu; exact hFrameOut_sub_sh ⟨by linarith [hu.1], le_of_eq hu.1, hu.2⟩),
      hImg_βout_id _ (by intro u hu; exact hFrameOut_sub_sh ⟨le_of_eq hu.1.symm, by linarith [hu.1], hu.2⟩),
      Set.union_comm]

  have hCar_Tin : annSurfCarrier T_cap_in = planarFrame c (19 / 64) r_a := by
    rw [hCar_Tin_raw, hCar_capin_img, hImg_βin_id _ hFrameIn_sub_sh]

  have hBdry_Tin : annBdryCarrier T_cap_in =
      planarFrameBdry c (19 / 64) ∪ planarFrameBdry c r_a := by
    rw [hBdry_Tin_raw, hBdry_capin, Set.image_union,
      hImg_βin_id _ (by intro v hv; exact hFrameIn_sub_sh ⟨le_of_eq hv.1.symm, by linarith [hv.1], hv.2⟩),
      hImg_βin_id _ (by intro v hv; exact hFrameIn_sub_sh ⟨by linarith [hv.1], le_of_eq hv.1, hv.2⟩)]

  have hChi_total : annNegTwoChi K₂ =
      annNegTwoChi T_cap_in + annNegTwoChi K_sub + annNegTwoChi T_cap_out := by
    linarith [hChi_out, hChi_in, hChi_Tin, hChi_Tout]

  
  have hK₂_car_ne : (annSurfCarrier K₂).Nonempty := by
    cases hK₂ : K₂ with
    | nil => exact absurd hK₂ hK₂_ne
    | cons t₀ ts₀ =>
        exact ⟨triCentroid t₀, t₀, List.mem_cons_self, hCentroid_mem t₀⟩

  obtain ⟨hSub_car_ne, hSub_conn⟩ :=
    hBandRet V_out O_sub (annSurfCarrier K₂) β_out β_in Φ_col c δ_col r_a r_b
      hc hδ_pos hδ_le hr_a_lo hr_a_hi hr_b_lo hr_b_hi
      hK₂_car_ne (hClosed_carrier K₂) hK₂_conn
      (fun _ hy => (hK₂_sub hy).1)
      hCol_out hCol_in hCont_βout hCont_βin hCont_Φcol hMaps_Φcol hInv_βout hInv_βin

  rw [← hCar_sub] at hSub_car_ne hSub_conn

  have hSub_ne : K_sub ≠ [] := by
    rintro rfl
    rcases hSub_car_ne with ⟨_, _, ⟨⟩, _⟩

  exact ⟨K_sub, T_cap_in, T_cap_out,
    hSub_ne, hSurf_sub, hSub_conn, hCar_sub, hBdry_sub,
    hSurf_Tin, hCar_Tin, hBdry_Tin,
    hSurf_Tout, hCar_Tout, hBdry_Tout,
    hChi_total⟩


theorem collar_model_zone_pa_tri_surf : (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      IsOrientedTriSurf2 (cutSurfByPlanes planes S) ∧
      annSurfCarrier (cutSurfByPlanes planes S) = annSurfCarrier S ∧
      ∀ t' ∈ cutSurfByPlanes planes S, ∀ p ∈ planes,
        (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)) →
    ∀ (r_sh1 r_sh2 r₁ r₂ c : ℝ) (β : R3 → R3),
      0 < r_sh1 →
      r_sh1 ≤ r₁ →
      1 / 4 ≤ r₁ →
      r₁ < r₂ →
      r₂ ≤ r_sh2 →
      r_sh2 ≤ 1 / 2 →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      IsPiecewiseAffineMapOn (plTorusShell r_sh1 r_sh2) β →
      ∃ domTris : List AnnTri3,
        IsPAOnTriSurf domTris (annModelZone r₁ r₂)
          (fun u => β (BraidClosure.mkR3 (u 0) c (u 2))) :=
by
  intro hCut r_sh1 r_sh2 r₁ r₂ c β hr_sh1_pos hr_sh1_le hr₁_ge hr₁₂ hr₂_le hr_sh2_le hc hPA_β
  classical
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hdr_pos : 0 < r₂ - r₁ := by linarith
  have hr₂_half : r₂ ≤ 1 / 2 := by linarith
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩

  have hMk0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d := fun _ _ _ => rfl

  have hInnerEq : ∀ w y : R3, inner ℝ w y = w 0 * y 0 + w 1 * y 1 + w 2 * y 2 := by
    intro w y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have hInnerMk : ∀ (a b d : ℝ) (u : R3),
      inner ℝ (BraidClosure.mkR3 a b d) u = a * u 0 + b * u 1 + d * u 2 := by
    intro a b d u
    rw [hInnerEq, hMk0, hMk1, hMk2]

  
  have hHalfLe : ∀ (w : R3) (b : ℝ), Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
    intro w b x hx y hy α γ hα hγ hαγ
    change inner ℝ w (α • x + γ • y) ≤ b
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : inner ℝ w x ≤ b := hx
    have hy' : inner ℝ w y ≤ b := hy
    calc α * inner ℝ w x + γ * inner ℝ w y
        ≤ α * b + γ * b := add_le_add (mul_le_mul_of_nonneg_left hx' hα)
            (mul_le_mul_of_nonneg_left hy' hγ)
      _ = (α + γ) * b := by ring
      _ = b := by rw [hαγ, one_mul]

  have hHalfGe : ∀ (w : R3) (b : ℝ), Convex ℝ {y : R3 | b ≤ inner ℝ w y} := by
    intro w b x hx y hy α γ hα hγ hαγ
    change b ≤ inner ℝ w (α • x + γ • y)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : b ≤ inner ℝ w x := hx
    have hy' : b ≤ inner ℝ w y := hy
    calc b = (α + γ) * b := by rw [hαγ, one_mul]
      _ = α * b + γ * b := by ring
      _ ≤ α * inner ℝ w x + γ * inner ℝ w y := add_le_add
            (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hy' hγ)

  have hTriLe : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      inner ℝ w t.1 ≤ b → inner ℝ w t.2.1 ≤ b → inner ℝ w t.2.2 ≤ b →
      ∀ z ∈ annTriSet t, inner ℝ w z ≤ b := by
    intro t w b h1 h2 h3
    refine convexHull_min ?_ (hHalfLe w b)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

  have hTriGe : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      b ≤ inner ℝ w t.1 → b ≤ inner ℝ w t.2.1 → b ≤ inner ℝ w t.2.2 →
      ∀ z ∈ annTriSet t, b ≤ inner ℝ w z := by
    intro t w b h1 h2 h3
    refine convexHull_min ?_ (hHalfGe w b)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

  
  let cent : AnnTri3 → R3 := fun t =>
    (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
  have hV1 : ∀ t : AnnTri3, t.1 ∈ annTriSet t :=
    fun _ => subset_convexHull ℝ _ (by simp)
  have hV2 : ∀ t : AnnTri3, t.2.1 ∈ annTriSet t :=
    fun _ => subset_convexHull ℝ _ (by simp)
  have hV3 : ∀ t : AnnTri3, t.2.2 ∈ annTriSet t :=
    fun _ => subset_convexHull ℝ _ (by simp)
  have hCentMem : ∀ t : AnnTri3, cent t ∈ annTriSet t := by
    intro t
    have hConv := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
    have hm : (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 ∈ annTriSet t :=
      hConv (hV1 t) (hV2 t) (by norm_num) (by norm_num) (by norm_num)
    have hg : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) +
        (1 / 3 : ℝ) • t.2.2 ∈ annTriSet t :=
      hConv hm (hV3 t) (by norm_num) (by norm_num) (by norm_num)
    have hEq : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) +
        (1 / 3 : ℝ) • t.2.2 = cent t := by
      ext i
      simp only [cent, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [← hEq]

  have hSignAtCent : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
      inner ℝ w (cent t) ≤ b →
      ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
    intro t w b hOr hLe
    rcases hOr with hL | hR
    · exact hL
    · have h1 : b ≤ inner ℝ w t.1 := hR t.1 (hV1 t)
      have h2 : b ≤ inner ℝ w t.2.1 := hR t.2.1 (hV2 t)
      have h3 : b ≤ inner ℝ w t.2.2 := hR t.2.2 (hV3 t)
      have hc_eq : inner ℝ w (cent t) =
          (1 / 3 : ℝ) * inner ℝ w t.1 + (1 / 3 : ℝ) * inner ℝ w t.2.1 +
          (1 / 3 : ℝ) * inner ℝ w t.2.2 := by
        dsimp only [cent]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
      rw [hc_eq] at hLe
      exact hTriLe t w b (by linarith) (by linarith) (by linarith)

  have hZoneIff : ∀ u : R3,
      u ∈ annModelZone r₁ r₂ ↔
        r₁ ≤ max (|u 0 - 2|) (|u 2|) ∧ max (|u 0 - 2|) (|u 2|) ≤ r₂ ∧ u 1 = 0 := by
    intro u
    constructor
    · rintro ⟨⟨_, hu0, _⟩, hlo, hhi, hu1⟩
      have hmax0 : max (|u 0|) (|u 1|) = u 0 := by
        rw [hu1, abs_zero, abs_of_nonneg hu0]
        exact max_eq_left hu0
      have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        dsimp only [plTorusDist]
        rw [hmax0]
      rw [hd] at hlo hhi
      exact ⟨hlo, hhi, hu1⟩
    · rintro ⟨hlo, hhi, hu1⟩
      have hu0_abs : |u 0 - 2| ≤ r₂ := le_trans (le_max_left _ _) hhi
      have hu0_ge : 3 / 2 ≤ u 0 := by linarith [(abs_le.mp hu0_abs).1]
      have hu0_nonneg : 0 ≤ u 0 := by linarith
      have hmax0 : max (|u 0|) (|u 1|) = u 0 := by
        rw [hu1, abs_zero, abs_of_nonneg hu0_nonneg]
        exact max_eq_left hu0_nonneg
      have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        dsimp only [plTorusDist]
        rw [hmax0]
      refine ⟨⟨⟨?_, ?_⟩, hu0_nonneg, ?_⟩, ?_, ?_, hu1⟩
      · rw [hd]; linarith
      · rw [hd]; linarith
      · rw [hu1, abs_zero]; norm_num
      · rw [hd]; exact hlo
      · rw [hd]; exact hhi

  
  have hBase : ∃ S₀ : List AnnTri3,
      IsOrientedTriSurf2 S₀ ∧ annSurfCarrier S₀ = annModelZone r₁ r₂ := by
    
    have hBaryIff : ∀ (A B C y : R3),
        y ∈ convexHull ℝ ({A, B, C} : Set R3) ↔
          ∃ α γ δ : ℝ, 0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + γ + δ = 1 ∧
            y = α • A + γ • B + δ • C := by
      intro A B C y
      constructor
      · intro hy
        let S_bary : Set R3 := {z : R3 | ∃ α γ δ : ℝ, 0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ δ ∧
          α + γ + δ = 1 ∧ z = α • A + γ • B + δ • C}
        have hSub : ({A, B, C} : Set R3) ⊆ S_bary := by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        have hConv : Convex ℝ S_bary := by
          rintro z₁ ⟨α₁, γ₁, δ₁, hα₁, hγ₁, hδ₁, hsum₁, rfl⟩
                 z₂ ⟨α₂, γ₂, δ₂, hα₂, hγ₂, hδ₂, hsum₂, rfl⟩ u v hu hv huv
          refine ⟨u * α₁ + v * α₂, u * γ₁ + v * γ₂, u * δ₁ + v * δ₂,
            by nlinarith, by nlinarith, by nlinarith,
            by linear_combination u * hsum₁ + v * hsum₂ + huv, ?_⟩
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        exact convexHull_min hSub hConv hy
      · rintro ⟨α, γ, δ, hα, hγ, hδ, hsum, rfl⟩
        have hConv := convex_convexHull ℝ ({A, B, C} : Set R3)
        have hA : A ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hB : B ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hC : C ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
        rcases eq_or_lt_of_le (add_nonneg hγ hδ) with h0 | hpos
        · have hγ0 : γ = 0 := by linarith
          have hδ0 : δ = 0 := by linarith
          have hα1 : α = 1 := by linarith
          subst hγ0; subst hδ0; subst hα1
          simpa using hA
        · let s : ℝ := γ + δ
          have hs_pos : 0 < s := hpos
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hq : (γ / s) • B + (δ / s) • C ∈ convexHull ℝ ({A, B, C} : Set R3) :=
            hConv hB hC (div_nonneg hγ (le_of_lt hs_pos)) (div_nonneg hδ (le_of_lt hs_pos))
              (by dsimp [s]; field_simp)
          have hp : α • A + s • ((γ / s) • B + (δ / s) • C) ∈
              convexHull ℝ ({A, B, C} : Set R3) :=
            hConv hA hq hα (le_of_lt hs_pos) (by dsimp [s]; linarith)
          have hEq : α • A + s • ((γ / s) • B + (δ / s) • C) = α • A + γ • B + δ • C := by
            ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hs_ne]
            ring
          rwa [← hEq]

    
    have hExposedZero : ∀ (A B C w z : R3) (b : ℝ),
        z ∈ convexHull ℝ ({A, B, C} : Set R3) →
        inner ℝ w z = b →
        inner ℝ w A < b → inner ℝ w B < b → inner ℝ w C < b → False := by
      intro A B C w z b hz hzb hA hB hC
      obtain ⟨α, γ, δ, hα, hγ, hδ, hsum, rfl⟩ := (hBaryIff A B C z).mp hz
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right] at hzb
      let m : ℝ := max (inner ℝ w A) (max (inner ℝ w B) (inner ℝ w C))
      have hm_lt : m < b := max_lt hA (max_lt hB hC)
      have hAm : inner ℝ w A ≤ m := le_max_left _ _
      have hBm : inner ℝ w B ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have hCm : inner ℝ w C ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : α * inner ℝ w A ≤ α * m := mul_le_mul_of_nonneg_left hAm hα
      have h2 : γ * inner ℝ w B ≤ γ * m := mul_le_mul_of_nonneg_left hBm hγ
      have h3 : δ * inner ℝ w C ≤ δ * m := mul_le_mul_of_nonneg_left hCm hδ
      have hle : b ≤ m := by
        calc b = α * inner ℝ w A + γ * inner ℝ w B + δ * inner ℝ w C := hzb.symm
          _ ≤ α * m + γ * m + δ * m := by linarith
          _ = (α + γ + δ) * m := by ring
          _ = m := by rw [hsum, one_mul]
      linarith

    have hExposedOne : ∀ (A B C w z : R3) (b : ℝ),
        z ∈ convexHull ℝ ({A, B, C} : Set R3) →
        inner ℝ w z = b →
        inner ℝ w A = b → inner ℝ w B < b → inner ℝ w C < b → z = A := by
      intro A B C w z b hz hzb hA hB hC
      obtain ⟨α, γ, δ, hα, hγ, hδ, hsum, rfl⟩ := (hBaryIff A B C z).mp hz
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right] at hzb
      have hγ0 : γ = 0 := by
        rcases eq_or_lt_of_le hγ with h0 | hpos
        · exact h0.symm
        · exfalso
          have h1 : α * inner ℝ w A = α * b := by rw [hA]
          have h2 : γ * inner ℝ w B < γ * b := mul_lt_mul_of_pos_left hB hpos
          have h3 : δ * inner ℝ w C ≤ δ * b := mul_le_mul_of_nonneg_left (le_of_lt hC) hδ
          have hsum_b : α * b + γ * b + δ * b = b := by linear_combination b * hsum
          linarith
      have hδ0 : δ = 0 := by
        rcases eq_or_lt_of_le hδ with h0 | hpos
        · exact h0.symm
        · exfalso
          have h1 : α * inner ℝ w A = α * b := by rw [hA]
          have h2 : γ * inner ℝ w B ≤ γ * b := mul_le_mul_of_nonneg_left (le_of_lt hB) hγ
          have h3 : δ * inner ℝ w C < δ * b := mul_lt_mul_of_pos_left hC hpos
          have hsum_b : α * b + γ * b + δ * b = b := by linear_combination b * hsum
          linarith
      have hα1 : α = 1 := by linarith
      subst hγ0; subst hδ0; subst hα1
      simp

    have hExposedTwo : ∀ (A B C w z : R3) (b : ℝ),
        z ∈ convexHull ℝ ({A, B, C} : Set R3) →
        inner ℝ w z = b →
        inner ℝ w A = b → inner ℝ w B = b → inner ℝ w C < b →
        z ∈ convexHull ℝ ({A, B} : Set R3) := by
      intro A B C w z b hz hzb hA hB hC
      obtain ⟨α, γ, δ, hα, hγ, hδ, hsum, rfl⟩ := (hBaryIff A B C z).mp hz
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right] at hzb
      have hδ0 : δ = 0 := by
        rcases eq_or_lt_of_le hδ with h0 | hpos
        · exact h0.symm
        · exfalso
          have h1 : α * inner ℝ w A = α * b := by rw [hA]
          have h2 : γ * inner ℝ w B = γ * b := by rw [hB]
          have h3 : δ * inner ℝ w C < δ * b := mul_lt_mul_of_pos_left hC hpos
          have hsum_b : α * b + γ * b + δ * b = b := by linear_combination b * hsum
          linarith
      have hαγ : α + γ = 1 := by linarith
      subst hδ0
      simp only [zero_smul, add_zero]
      exact (convex_convexHull ℝ ({A, B} : Set R3))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hα hγ hαγ

    
    let ρ : R3 →ᵃ[ℝ] R3 := {
      toFun := fun u => BraidClosure.mkR3 (2 - u 2) (u 1) (u 0 - 2)
      linear := {
        toFun := fun v => BraidClosure.mkR3 (-(v 2)) (v 1) (v 0)
        map_add' := fun x y => by ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; try ring)
        map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      }
      map_vadd' := fun p v => by ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; try ring)
    }
    let ρ₂ : R3 →ᵃ[ℝ] R3 := {
      toFun := fun u => BraidClosure.mkR3 (4 - u 0) (u 1) (-(u 2))
      linear := {
        toFun := fun v => BraidClosure.mkR3 (-(v 0)) (v 1) (-(v 2))
        map_add' := fun x y => by ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; try ring)
        map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      }
      map_vadd' := fun p v => by ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; try ring)
    }
    let ρ₃ : R3 →ᵃ[ℝ] R3 := {
      toFun := fun u => BraidClosure.mkR3 (2 + u 2) (u 1) (2 - u 0)
      linear := {
        toFun := fun v => BraidClosure.mkR3 (v 2) (v 1) (-(v 0))
        map_add' := fun x y => by ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; try ring)
        map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      }
      map_vadd' := fun p v => by ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; try ring)
    }
    have hρ_eval : ∀ u : R3, ρ u = BraidClosure.mkR3 (2 - u 2) (u 1) (u 0 - 2) := fun _ => rfl
    have hρ2_eval : ∀ u : R3, ρ₂ u = BraidClosure.mkR3 (4 - u 0) (u 1) (-(u 2)) := fun _ => rfl
    have hρ3_eval : ∀ u : R3, ρ₃ u = BraidClosure.mkR3 (2 + u 2) (u 1) (2 - u 0) := fun _ => rfl

    have hLeft_ρ : ∀ u : R3, ρ₃ (ρ u) = u := by
      intro u; ext i; fin_cases i <;> simp [ρ, ρ₃, BraidClosure.mkR3]
    have hRight_ρ : ∀ u : R3, ρ (ρ₃ u) = u := by
      intro u; ext i; fin_cases i <;> simp [ρ, ρ₃, BraidClosure.mkR3]
    have hInv_ρ2 : ∀ u : R3, ρ₂ (ρ₂ u) = u := by
      intro u; ext i; fin_cases i <;> simp [ρ₂, BraidClosure.mkR3]

    have hInj_ρ : Function.Injective ρ := Function.LeftInverse.injective hLeft_ρ
    have hInj_ρ3 : Function.Injective ρ₃ := Function.LeftInverse.injective hRight_ρ

    let mapTri : (R3 → R3) → AnnTri3 → AnnTri3 := fun f t => (f t.1, f t.2.1, f t.2.2)
    have hTriSet_map : ∀ (f : R3 →ᵃ[ℝ] R3) (t : AnnTri3),
        annTriSet (mapTri f t) = f '' annTriSet t := by
      intro f t
      dsimp only [annTriSet, mapTri]
      rw [f.image_convexHull]
      simp only [Set.image_insert_eq, Set.image_singleton]

    let P_inter : AnnTri3 → AnnTri3 → Prop := fun t₁ t₂ =>
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))

    have hInter_self : ∀ t : AnnTri3, P_inter t t := by
      intro t
      dsimp only [P_inter, annTriSet]
      simp

    have hInter_symm : ∀ {t₁ t₂ : AnnTri3}, P_inter t₁ t₂ → P_inter t₂ t₁ := by
      intro t₁ t₂ h
      dsimp only [P_inter] at h ⊢
      rw [Set.inter_comm, h, Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]

    have hInter_of_sub : ∀ {t₁ t₂ : AnnTri3},
        (∀ z, z ∈ annTriSet t₁ → z ∈ annTriSet t₂ →
          z ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩
            ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
        P_inter t₁ t₂ := by
      intro t₁ t₂ hSub
      apply Set.Subset.antisymm
      · rintro z ⟨hz1, hz2⟩
        exact hSub z hz1 hz2
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)

    have hInter_map : ∀ (f : R3 →ᵃ[ℝ] R3), Function.Injective f →
        ∀ {t₁ t₂ : AnnTri3}, P_inter t₁ t₂ → P_inter (mapTri f t₁) (mapTri f t₂) := by
      intro f hf t₁ t₂ h
      dsimp only [P_inter] at h ⊢
      rw [hTriSet_map, hTriSet_map, ← Set.image_inter hf, h, f.image_convexHull]
      dsimp only [mapTri]
      congr 1
      rw [Set.image_inter hf]
      simp only [Set.image_insert_eq, Set.image_singleton]

    
    have hNC_det2 : ∀ (t : AnnTri3),
        (t.2.1 0 - t.1 0) * (t.2.2 2 - t.1 2) - (t.2.1 2 - t.1 2) * (t.2.2 0 - t.1 0) ≠ 0 →
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t hdet hCol
      obtain ⟨v, hv⟩ :=
        (collinear_iff_of_mem (by simp : t.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3))).mp hCol
      obtain ⟨rb, hrb⟩ := hv t.2.1 (by simp)
      obtain ⟨rd, hrd⟩ := hv t.2.2 (by simp)
      have hb0 : t.2.1 0 = rb * v 0 + t.1 0 := by
        have := congrArg (fun x : R3 => x 0) hrb
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        linarith
      have hb2 : t.2.1 2 = rb * v 2 + t.1 2 := by
        have := congrArg (fun x : R3 => x 2) hrb
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        linarith
      have hd0 : t.2.2 0 = rd * v 0 + t.1 0 := by
        have := congrArg (fun x : R3 => x 0) hrd
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        linarith
      have hd2 : t.2.2 2 = rd * v 2 + t.1 2 := by
        have := congrArg (fun x : R3 => x 2) hrd
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        linarith
      apply hdet
      rw [hb0, hb2, hd0, hd2]
      ring

    have hNC_ρ : ∀ {t : AnnTri3},
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        ¬ Collinear ℝ ({(mapTri ρ t).1, (mapTri ρ t).2.1, (mapTri ρ t).2.2} : Set R3) := by
      intro t hNC hCol
      apply hNC
      rw [collinear_iff_of_mem (by simp : t.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3))]
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem
        (by simp : (mapTri ρ t).1 ∈ ({(mapTri ρ t).1, (mapTri ρ t).2.1, (mapTri ρ t).2.2} : Set R3))).mp hCol
      refine ⟨ρ₃.linear v, fun p hp => ?_⟩
      have hp' : ρ p ∈ ({(mapTri ρ t).1, (mapTri ρ t).2.1, (mapTri ρ t).2.2} : Set R3) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
        rcases hp with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      obtain ⟨r, hr⟩ := hv (ρ p) hp'
      refine ⟨r, ?_⟩
      have h1 := congrArg ρ₃ hr
      rw [ρ₃.map_vadd, ρ₃.linear.map_smul, hLeft_ρ t.1, hLeft_ρ p] at h1
      exact h1

    
    obtain ⟨v₀, hv₀⟩ : ∃ v : R3, v = BraidClosure.mkR3 (2 + r₁) 0 (-r₁) := ⟨_, rfl⟩
    obtain ⟨v₁, hv₁⟩ : ∃ v : R3, v = BraidClosure.mkR3 (2 + r₁) 0 r₁ := ⟨_, rfl⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v : R3, v = BraidClosure.mkR3 (2 - r₁) 0 r₁ := ⟨_, rfl⟩
    obtain ⟨v₃, hv₃⟩ : ∃ v : R3, v = BraidClosure.mkR3 (2 - r₁) 0 (-r₁) := ⟨_, rfl⟩
    obtain ⟨v₄, hv₄⟩ : ∃ v : R3, v = BraidClosure.mkR3 (2 + r₂) 0 (-r₂) := ⟨_, rfl⟩
    obtain ⟨v₅, hv₅⟩ : ∃ v : R3, v = BraidClosure.mkR3 (2 + r₂) 0 r₂ := ⟨_, rfl⟩
    obtain ⟨v₆, hv₆⟩ : ∃ v : R3, v = BraidClosure.mkR3 (2 - r₂) 0 r₂ := ⟨_, rfl⟩
    obtain ⟨v₇, hv₇⟩ : ∃ v : R3, v = BraidClosure.mkR3 (2 - r₂) 0 (-r₂) := ⟨_, rfl⟩

    have hρ_v0 : ρ v₀ = v₁ := by rw [hv₀, hv₁]; ext i; fin_cases i <;> simp [ρ, BraidClosure.mkR3]
    have hρ_v1 : ρ v₁ = v₂ := by rw [hv₁, hv₂]; ext i; fin_cases i <;> simp [ρ, BraidClosure.mkR3]
    have hρ_v2 : ρ v₂ = v₃ := by rw [hv₂, hv₃]; ext i; fin_cases i <;> simp [ρ, BraidClosure.mkR3]
    have hρ_v3 : ρ v₃ = v₀ := by rw [hv₃, hv₀]; ext i; fin_cases i <;> simp [ρ, BraidClosure.mkR3]
    have hρ_v4 : ρ v₄ = v₅ := by rw [hv₄, hv₅]; ext i; fin_cases i <;> simp [ρ, BraidClosure.mkR3]
    have hρ_v5 : ρ v₅ = v₆ := by rw [hv₅, hv₆]; ext i; fin_cases i <;> simp [ρ, BraidClosure.mkR3]
    have hρ_v6 : ρ v₆ = v₇ := by rw [hv₆, hv₇]; ext i; fin_cases i <;> simp [ρ, BraidClosure.mkR3]
    have hρ_v7 : ρ v₇ = v₄ := by rw [hv₇, hv₄]; ext i; fin_cases i <;> simp [ρ, BraidClosure.mkR3]

    have hρ3_v0 : ρ₃ v₀ = v₃ := by rw [← hρ_v3, hLeft_ρ]
    have hρ3_v1 : ρ₃ v₁ = v₀ := by rw [← hρ_v0, hLeft_ρ]
    have hρ3_v2 : ρ₃ v₂ = v₁ := by rw [← hρ_v1, hLeft_ρ]
    have hρ3_v3 : ρ₃ v₃ = v₂ := by rw [← hρ_v2, hLeft_ρ]
    have hρ3_v4 : ρ₃ v₄ = v₇ := by rw [← hρ_v7, hLeft_ρ]
    have hρ3_v5 : ρ₃ v₅ = v₄ := by rw [← hρ_v4, hLeft_ρ]
    have hρ3_v6 : ρ₃ v₆ = v₅ := by rw [← hρ_v5, hLeft_ρ]
    have hρ3_v7 : ρ₃ v₇ = v₆ := by rw [← hρ_v6, hLeft_ρ]

    have hρ2_v0 : ρ₂ v₀ = v₂ := by
      rw [hv₀, hv₂]; ext i; fin_cases i <;> (simp [ρ₂, BraidClosure.mkR3]; try ring)
    have hρ2_v1 : ρ₂ v₁ = v₃ := by
      rw [hv₁, hv₃]; ext i; fin_cases i <;> (simp [ρ₂, BraidClosure.mkR3]; try ring)
    have hρ2_v4 : ρ₂ v₄ = v₆ := by
      rw [hv₄, hv₆]; ext i; fin_cases i <;> (simp [ρ₂, BraidClosure.mkR3]; try ring)
    have hρ2_v5 : ρ₂ v₅ = v₇ := by
      rw [hv₅, hv₇]; ext i; fin_cases i <;> (simp [ρ₂, BraidClosure.mkR3]; try ring)

    let T₀ : AnnTri3 := (v₀, v₄, v₅)
    let T₁ : AnnTri3 := (v₀, v₅, v₁)
    let T₂ : AnnTri3 := (v₁, v₅, v₆)
    let T₃ : AnnTri3 := (v₁, v₆, v₂)
    let T₄ : AnnTri3 := (v₂, v₆, v₇)
    let T₅ : AnnTri3 := (v₂, v₇, v₃)
    let T₆ : AnnTri3 := (v₃, v₇, v₄)
    let T₇ : AnnTri3 := (v₃, v₄, v₀)
    let S₀ : List AnnTri3 := [T₀, T₁, T₂, T₃, T₄, T₅, T₆, T₇]

    have hρ_T0 : mapTri ρ T₀ = T₂ := by dsimp [mapTri, T₀, T₂]; rw [hρ_v0, hρ_v4, hρ_v5]
    have hρ_T1 : mapTri ρ T₁ = T₃ := by dsimp [mapTri, T₁, T₃]; rw [hρ_v0, hρ_v5, hρ_v1]
    have hρ_T2 : mapTri ρ T₂ = T₄ := by dsimp [mapTri, T₂, T₄]; rw [hρ_v1, hρ_v5, hρ_v6]
    have hρ_T3 : mapTri ρ T₃ = T₅ := by dsimp [mapTri, T₃, T₅]; rw [hρ_v1, hρ_v6, hρ_v2]
    have hρ_T4 : mapTri ρ T₄ = T₆ := by dsimp [mapTri, T₄, T₆]; rw [hρ_v2, hρ_v6, hρ_v7]
    have hρ_T5 : mapTri ρ T₅ = T₇ := by dsimp [mapTri, T₅, T₇]; rw [hρ_v2, hρ_v7, hρ_v3]
    have hρ_T6 : mapTri ρ T₆ = T₀ := by dsimp [mapTri, T₆, T₀]; rw [hρ_v3, hρ_v7, hρ_v4]
    have hρ_T7 : mapTri ρ T₇ = T₁ := by dsimp [mapTri, T₇, T₁]; rw [hρ_v3, hρ_v4, hρ_v0]

    have hρ3_T0 : mapTri ρ₃ T₀ = T₆ := by dsimp [mapTri, T₀, T₆]; rw [hρ3_v0, hρ3_v4, hρ3_v5]
    have hρ3_T1 : mapTri ρ₃ T₁ = T₇ := by dsimp [mapTri, T₁, T₇]; rw [hρ3_v0, hρ3_v5, hρ3_v1]
    have hρ3_T2 : mapTri ρ₃ T₂ = T₀ := by dsimp [mapTri, T₂, T₀]; rw [hρ3_v1, hρ3_v5, hρ3_v6]
    have hρ3_T3 : mapTri ρ₃ T₃ = T₁ := by dsimp [mapTri, T₃, T₁]; rw [hρ3_v1, hρ3_v6, hρ3_v2]
    have hρ3_T4 : mapTri ρ₃ T₄ = T₂ := by dsimp [mapTri, T₄, T₂]; rw [hρ3_v2, hρ3_v6, hρ3_v7]
    have hρ3_T5 : mapTri ρ₃ T₅ = T₃ := by dsimp [mapTri, T₅, T₃]; rw [hρ3_v2, hρ3_v7, hρ3_v3]
    have hρ3_T6 : mapTri ρ₃ T₆ = T₄ := by dsimp [mapTri, T₆, T₄]; rw [hρ3_v3, hρ3_v7, hρ3_v4]
    have hρ3_T7 : mapTri ρ₃ T₇ = T₅ := by dsimp [mapTri, T₇, T₅]; rw [hρ3_v3, hρ3_v4, hρ3_v0]

    have hρ2_T0 : mapTri ρ₂ T₀ = T₄ := by dsimp [mapTri, T₀, T₄]; rw [hρ2_v0, hρ2_v4, hρ2_v5]
    have hρ2_T1 : mapTri ρ₂ T₁ = T₅ := by dsimp [mapTri, T₁, T₅]; rw [hρ2_v0, hρ2_v5, hρ2_v1]

    
    let r_mid : ℝ := (r₁ + r₂) / 2
    let vCode : R3 → ℕ := fun v =>
      (if 2 ≤ v 0 then 1 else 0) +
      (if 0 ≤ v 2 then 2 else 0) +
      (if r_mid ≤ |v 0 - 2| then 4 else 0)

    have habs_r1 : |r₁| = r₁ := abs_of_pos hr₁_pos
    have habs_nr1 : |-r₁| = r₁ := by rw [abs_neg, habs_r1]
    have habs_r2 : |r₂| = r₂ := abs_of_pos hr₂_pos
    have habs_nr2 : |-r₂| = r₂ := by rw [abs_neg, habs_r2]

    have hc0 : vCode v₀ = 1 := by
      dsimp only [vCode, r_mid]
      rw [hv₀, hMk0, hMk2, show 2 + r₁ - 2 = r₁ by ring, habs_r1]
      simp only [show 2 ≤ 2 + r₁ by linarith, show ¬ (0 ≤ -r₁) by linarith,
        show ¬ ((r₁ + r₂) / 2 ≤ r₁) by linarith, ↓reduceIte]
    have hc1 : vCode v₁ = 3 := by
      dsimp only [vCode, r_mid]
      rw [hv₁, hMk0, hMk2, show 2 + r₁ - 2 = r₁ by ring, habs_r1]
      simp only [show 2 ≤ 2 + r₁ by linarith, show 0 ≤ r₁ by linarith,
        show ¬ ((r₁ + r₂) / 2 ≤ r₁) by linarith, ↓reduceIte]
    have hc2 : vCode v₂ = 2 := by
      dsimp only [vCode, r_mid]
      rw [hv₂, hMk0, hMk2, show 2 - r₁ - 2 = -r₁ by ring, habs_nr1]
      simp only [show ¬ (2 ≤ 2 - r₁) by linarith, show 0 ≤ r₁ by linarith,
        show ¬ ((r₁ + r₂) / 2 ≤ r₁) by linarith, ↓reduceIte]
    have hc3 : vCode v₃ = 0 := by
      dsimp only [vCode, r_mid]
      rw [hv₃, hMk0, hMk2, show 2 - r₁ - 2 = -r₁ by ring, habs_nr1]
      simp only [show ¬ (2 ≤ 2 - r₁) by linarith, show ¬ (0 ≤ -r₁) by linarith,
        show ¬ ((r₁ + r₂) / 2 ≤ r₁) by linarith, ↓reduceIte]
    have hc4 : vCode v₄ = 5 := by
      dsimp only [vCode, r_mid]
      rw [hv₄, hMk0, hMk2, show 2 + r₂ - 2 = r₂ by ring, habs_r2]
      simp only [show 2 ≤ 2 + r₂ by linarith, show ¬ (0 ≤ -r₂) by linarith,
        show (r₁ + r₂) / 2 ≤ r₂ by linarith, ↓reduceIte]
    have hc5 : vCode v₅ = 7 := by
      dsimp only [vCode, r_mid]
      rw [hv₅, hMk0, hMk2, show 2 + r₂ - 2 = r₂ by ring, habs_r2]
      simp only [show 2 ≤ 2 + r₂ by linarith, show 0 ≤ r₂ by linarith,
        show (r₁ + r₂) / 2 ≤ r₂ by linarith, ↓reduceIte]
    have hc6 : vCode v₆ = 6 := by
      dsimp only [vCode, r_mid]
      rw [hv₆, hMk0, hMk2, show 2 - r₂ - 2 = -r₂ by ring, habs_nr2]
      simp only [show ¬ (2 ≤ 2 - r₂) by linarith, show 0 ≤ r₂ by linarith,
        show (r₁ + r₂) / 2 ≤ r₂ by linarith, ↓reduceIte]
    have hc7 : vCode v₇ = 4 := by
      dsimp only [vCode, r_mid]
      rw [hv₇, hMk0, hMk2, show 2 - r₂ - 2 = -r₂ by ring, habs_nr2]
      simp only [show ¬ (2 ≤ 2 - r₂) by linarith, show ¬ (0 ≤ -r₂) by linarith,
        show (r₁ + r₂) / 2 ≤ r₂ by linarith, ↓reduceIte]

    have hNodup_S₀ : S₀.Nodup := by
      refine List.Nodup.of_map (fun t : AnnTri3 => (vCode t.1, vCode t.2.1, vCode t.2.2)) ?_
      have hEq : S₀.map (fun t : AnnTri3 => (vCode t.1, vCode t.2.1, vCode t.2.2)) =
          [(1, 5, 7), (1, 7, 3), (3, 7, 6), (3, 6, 2),
           (2, 6, 4), (2, 4, 0), (0, 4, 5), (0, 5, 1)] := by
        simp only [S₀, T₀, T₁, T₂, T₃, T₄, T₅, T₆, T₇, List.map_cons, List.map_nil,
          hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      rw [hEq]
      decide

    have hNodup_edges : (annDirEdges S₀).Nodup := by
      refine List.Nodup.of_map (fun e : R3 × R3 => (vCode e.1, vCode e.2)) ?_
      have hEq : (annDirEdges S₀).map (fun e : R3 × R3 => (vCode e.1, vCode e.2)) =
          [(1, 5), (5, 7), (7, 1), (1, 7), (7, 3), (3, 1),
           (3, 7), (7, 6), (6, 3), (3, 6), (6, 2), (2, 3),
           (2, 6), (6, 4), (4, 2), (2, 4), (4, 0), (0, 2),
           (0, 4), (4, 5), (5, 0), (0, 5), (5, 1), (1, 0)] := by
        simp only [annDirEdges, S₀, T₀, T₁, T₂, T₃, T₄, T₅, T₆, T₇,
          List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      rw [hEq]
      decide

    
    have hNC0 : ¬ Collinear ℝ ({T₀.1, T₀.2.1, T₀.2.2} : Set R3) := by
      apply hNC_det2 T₀
      dsimp only [T₀]
      rw [hv₀, hv₄, hv₅, hMk0, hMk0, hMk0, hMk2, hMk2, hMk2]
      have : (2 + r₂ - (2 + r₁)) * (r₂ - -r₁) - (-r₂ - -r₁) * (2 + r₂ - (2 + r₁)) =
          2 * r₂ * (r₂ - r₁) := by ring
      rw [this]
      nlinarith

    have hNC1 : ¬ Collinear ℝ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) := by
      apply hNC_det2 T₁
      dsimp only [T₁]
      rw [hv₀, hv₅, hv₁, hMk0, hMk0, hMk0, hMk2, hMk2, hMk2]
      have : (2 + r₂ - (2 + r₁)) * (r₁ - -r₁) - (r₂ - -r₁) * (2 + r₁ - (2 + r₁)) =
          2 * r₁ * (r₂ - r₁) := by ring
      rw [this]
      nlinarith

    have hNC2 : ¬ Collinear ℝ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) := by rw [← hρ_T0]; exact hNC_ρ hNC0
    have hNC3 : ¬ Collinear ℝ ({T₃.1, T₃.2.1, T₃.2.2} : Set R3) := by rw [← hρ_T1]; exact hNC_ρ hNC1
    have hNC4 : ¬ Collinear ℝ ({T₄.1, T₄.2.1, T₄.2.2} : Set R3) := by rw [← hρ_T2]; exact hNC_ρ hNC2
    have hNC5 : ¬ Collinear ℝ ({T₅.1, T₅.2.1, T₅.2.2} : Set R3) := by rw [← hρ_T3]; exact hNC_ρ hNC3
    have hNC6 : ¬ Collinear ℝ ({T₆.1, T₆.2.1, T₆.2.2} : Set R3) := by rw [← hρ_T4]; exact hNC_ρ hNC4
    have hNC7 : ¬ Collinear ℝ ({T₇.1, T₇.2.1, T₇.2.2} : Set R3) := by rw [← hρ_T5]; exact hNC_ρ hNC5

    have hNC_S₀ : ∀ t ∈ S₀, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t ht
      simp only [S₀, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hNC0
      · exact hNC1
      · exact hNC2
      · exact hNC3
      · exact hNC4
      · exact hNC5
      · exact hNC6
      · exact hNC7

    
    let w_diag : R3 := BraidClosure.mkR3 (r₂ + r₁) 0 (-(r₂ - r₁))
    let b_diag : ℝ := 2 * (r₂ + r₁ + r₁ * r₂)
    have hDiag_v0 : inner ℝ w_diag v₀ = b_diag := by
      dsimp only [w_diag, b_diag]; rw [hv₀, hInnerMk, hMk0, hMk1, hMk2]; ring
    have hDiag_v5 : inner ℝ w_diag v₅ = b_diag := by
      dsimp only [w_diag, b_diag]; rw [hv₅, hInnerMk, hMk0, hMk1, hMk2]; ring
    have hDiag_v1 : inner ℝ w_diag v₁ < b_diag := by
      dsimp only [w_diag, b_diag]; rw [hv₁, hInnerMk, hMk0, hMk1, hMk2]
      have : (r₂ + r₁) * (2 + r₁) + 0 * 0 + -(r₂ - r₁) * r₁ =
          2 * (r₂ + r₁ + r₁ * r₂) - 2 * r₁ * (r₂ - r₁) := by ring
      nlinarith
    have hDiag_v4 : b_diag < inner ℝ w_diag v₄ := by
      dsimp only [w_diag, b_diag]; rw [hv₄, hInnerMk, hMk0, hMk1, hMk2]
      have : (r₂ + r₁) * (2 + r₂) + 0 * 0 + -(r₂ - r₁) * (-r₂) =
          2 * (r₂ + r₁ + r₁ * r₂) + 2 * r₂ * (r₂ - r₁) := by ring
      nlinarith

    have hI_10 : P_inter T₁ T₀ := by
      refine hInter_of_sub fun z hz1 hz0 => ?_
      have hz_le : inner ℝ w_diag z ≤ b_diag :=
        hTriLe T₁ w_diag b_diag (le_of_eq hDiag_v0) (le_of_eq hDiag_v5) (le_of_lt hDiag_v1) z hz1
      have hz_ge : b_diag ≤ inner ℝ w_diag z :=
        hTriGe T₀ w_diag b_diag (le_of_eq hDiag_v0.symm) (le_of_lt hDiag_v4)
          (le_of_eq hDiag_v5.symm) z hz0
      have hz_eq : inner ℝ w_diag z = b_diag := le_antisymm hz_le hz_ge
      have hz_pair : z ∈ convexHull ℝ ({v₀, v₅} : Set R3) :=
        hExposedTwo v₀ v₅ v₁ w_diag z b_diag hz1 hz_eq hDiag_v0 hDiag_v5 hDiag_v1
      refine convexHull_mono ?_ hz_pair
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [T₁, T₀]
    have hI_01 : P_inter T₀ T₁ := hInter_symm hI_10

    
    let w_mit : R3 := BraidClosure.mkR3 1 0 (-1)
    have hMit_v0 : 2 < inner ℝ w_mit v₀ := by
      dsimp only [w_mit]; rw [hv₀, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hMit_v4 : 2 < inner ℝ w_mit v₄ := by
      dsimp only [w_mit]; rw [hv₄, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hMit_v5 : inner ℝ w_mit v₅ = 2 := by
      dsimp only [w_mit]; rw [hv₅, hInnerMk, hMk0, hMk1, hMk2]; ring
    have hMit_v1 : inner ℝ w_mit v₁ = 2 := by
      dsimp only [w_mit]; rw [hv₁, hInnerMk, hMk0, hMk1, hMk2]; ring
    have hMit_v6 : inner ℝ w_mit v₆ < 2 := by
      dsimp only [w_mit]; rw [hv₆, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hMit_v2 : inner ℝ w_mit v₂ < 2 := by
      dsimp only [w_mit]; rw [hv₂, hInnerMk, hMk0, hMk1, hMk2]; linarith

    have hT0_on_mit : ∀ z ∈ annTriSet T₀, inner ℝ w_mit z = 2 → z = v₅ := by
      intro z hz hEq
      have hSetEq : ({v₀, v₄, v₅} : Set R3) = {v₅, v₀, v₄} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hz' : z ∈ convexHull ℝ ({v₅, v₀, v₄} : Set R3) := by
        simpa only [annTriSet, T₀, hSetEq] using hz
      refine hExposedOne v₅ v₀ v₄ (-w_mit) z (-2) hz' ?_ ?_ ?_ ?_
      · rw [inner_neg_left, hEq]
      · rw [inner_neg_left, hMit_v5]
      · rw [inner_neg_left]; linarith [hMit_v0]
      · rw [inner_neg_left]; linarith [hMit_v4]

    have hI_02 : P_inter T₀ T₂ := by
      refine hInter_of_sub fun z hz0 hz2 => ?_
      have hz_ge : 2 ≤ inner ℝ w_mit z :=
        hTriGe T₀ w_mit 2 (le_of_lt hMit_v0) (le_of_lt hMit_v4) (le_of_eq hMit_v5.symm) z hz0
      have hz_le : inner ℝ w_mit z ≤ 2 :=
        hTriLe T₂ w_mit 2 (le_of_eq hMit_v1) (le_of_eq hMit_v5) (le_of_lt hMit_v6) z hz2
      have hzv5 : z = v₅ := hT0_on_mit z hz0 (le_antisymm hz_le hz_ge)
      rw [hzv5]
      exact subset_convexHull ℝ _ (by simp [T₀, T₂])

    have hI_03 : P_inter T₀ T₃ := by
      refine hInter_of_sub fun z hz0 hz3 => ?_
      have hz_ge : 2 ≤ inner ℝ w_mit z :=
        hTriGe T₀ w_mit 2 (le_of_lt hMit_v0) (le_of_lt hMit_v4) (le_of_eq hMit_v5.symm) z hz0
      have hz_le : inner ℝ w_mit z ≤ 2 :=
        hTriLe T₃ w_mit 2 (le_of_eq hMit_v1) (le_of_lt hMit_v6) (le_of_lt hMit_v2) z hz3
      have hz_eq : inner ℝ w_mit z = 2 := le_antisymm hz_le hz_ge
      have hzv5 : z = v₅ := hT0_on_mit z hz0 hz_eq
      have hzv1 : z = v₁ := hExposedOne v₁ v₆ v₂ w_mit z 2 hz3 hz_eq hMit_v1 hMit_v6 hMit_v2
      exfalso
      have hc_eq : vCode v₅ = vCode v₁ := congrArg vCode (hzv5.symm.trans hzv1)
      rw [hc5, hc1] at hc_eq
      omega

    have hI_12 : P_inter T₁ T₂ := by
      refine hInter_of_sub fun z hz1 hz2 => ?_
      have hz_ge : 2 ≤ inner ℝ w_mit z :=
        hTriGe T₁ w_mit 2 (le_of_lt hMit_v0) (le_of_eq hMit_v5.symm) (le_of_eq hMit_v1.symm) z hz1
      have hz_le : inner ℝ w_mit z ≤ 2 :=
        hTriLe T₂ w_mit 2 (le_of_eq hMit_v1) (le_of_eq hMit_v5) (le_of_lt hMit_v6) z hz2
      have hz_pair : z ∈ convexHull ℝ ({v₁, v₅} : Set R3) :=
        hExposedTwo v₁ v₅ v₆ w_mit z 2 hz2 (le_antisymm hz_le hz_ge) hMit_v1 hMit_v5 hMit_v6
      refine convexHull_mono ?_ hz_pair
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [T₁, T₂]

    have hI_13 : P_inter T₁ T₃ := by
      refine hInter_of_sub fun z hz1 hz3 => ?_
      have hz_ge : 2 ≤ inner ℝ w_mit z :=
        hTriGe T₁ w_mit 2 (le_of_lt hMit_v0) (le_of_eq hMit_v5.symm) (le_of_eq hMit_v1.symm) z hz1
      have hz_le : inner ℝ w_mit z ≤ 2 :=
        hTriLe T₃ w_mit 2 (le_of_eq hMit_v1) (le_of_lt hMit_v6) (le_of_lt hMit_v2) z hz3
      have hzv1 : z = v₁ :=
        hExposedOne v₁ v₆ v₂ w_mit z 2 hz3 (le_antisymm hz_le hz_ge) hMit_v1 hMit_v6 hMit_v2
      rw [hzv1]
      exact subset_convexHull ℝ _ (by simp [T₁, T₃])

    
    let w_x : R3 := BraidClosure.mkR3 1 0 0
    have hx_v0 : 2 < inner ℝ w_x v₀ := by dsimp [w_x]; rw [hv₀, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hx_v1 : 2 < inner ℝ w_x v₁ := by dsimp [w_x]; rw [hv₁, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hx_v4 : 2 < inner ℝ w_x v₄ := by dsimp [w_x]; rw [hv₄, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hx_v5 : 2 < inner ℝ w_x v₅ := by dsimp [w_x]; rw [hv₅, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hx_v2 : inner ℝ w_x v₂ < 2 := by dsimp [w_x]; rw [hv₂, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hx_v3 : inner ℝ w_x v₃ < 2 := by dsimp [w_x]; rw [hv₃, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hx_v6 : inner ℝ w_x v₆ < 2 := by dsimp [w_x]; rw [hv₆, hInnerMk, hMk0, hMk1, hMk2]; linarith
    have hx_v7 : inner ℝ w_x v₇ < 2 := by dsimp [w_x]; rw [hv₇, hInnerMk, hMk0, hMk1, hMk2]; linarith

    have hDisjEW : ∀ {tE tW : AnnTri3},
        (2 < inner ℝ w_x tE.1 ∧ 2 < inner ℝ w_x tE.2.1 ∧ 2 < inner ℝ w_x tE.2.2) →
        (inner ℝ w_x tW.1 < 2 ∧ inner ℝ w_x tW.2.1 < 2 ∧ inner ℝ w_x tW.2.2 < 2) →
        P_inter tE tW := by
      intro tE tW hE hW
      refine hInter_of_sub fun z hzE hzW => ?_
      have hz_ge : 2 ≤ inner ℝ w_x z :=
        hTriGe tE w_x 2 (le_of_lt hE.1) (le_of_lt hE.2.1) (le_of_lt hE.2.2) z hzE
      have hz_le : inner ℝ w_x z ≤ 2 :=
        hTriLe tW w_x 2 (le_of_lt hW.1) (le_of_lt hW.2.1) (le_of_lt hW.2.2) z hzW
      exact False.elim (hExposedZero tW.1 tW.2.1 tW.2.2 w_x z 2 hzW
        (le_antisymm hz_le hz_ge) hW.1 hW.2.1 hW.2.2)

    have hI_04 : P_inter T₀ T₄ := hDisjEW ⟨hx_v0, hx_v4, hx_v5⟩ ⟨hx_v2, hx_v6, hx_v7⟩
    have hI_05 : P_inter T₀ T₅ := hDisjEW ⟨hx_v0, hx_v4, hx_v5⟩ ⟨hx_v2, hx_v7, hx_v3⟩
    have hI_14 : P_inter T₁ T₄ := hDisjEW ⟨hx_v0, hx_v5, hx_v1⟩ ⟨hx_v2, hx_v6, hx_v7⟩
    have hI_15 : P_inter T₁ T₅ := hDisjEW ⟨hx_v0, hx_v5, hx_v1⟩ ⟨hx_v2, hx_v7, hx_v3⟩

    
    have hI_06 : P_inter T₀ T₆ := by
      have h := hInter_map ρ₃ hInj_ρ3 hI_02
      rw [hρ3_T0, hρ3_T2] at h
      exact hInter_symm h
    have hI_07 : P_inter T₀ T₇ := by
      have h := hInter_map ρ₃ hInj_ρ3 hI_12
      rw [hρ3_T1, hρ3_T2] at h
      exact hInter_symm h
    have hI_16 : P_inter T₁ T₆ := by
      have h := hInter_map ρ₃ hInj_ρ3 hI_03
      rw [hρ3_T0, hρ3_T3] at h
      exact hInter_symm h
    have hI_17 : P_inter T₁ T₇ := by
      have h := hInter_map ρ₃ hInj_ρ3 hI_13
      rw [hρ3_T1, hρ3_T3] at h
      exact hInter_symm h

    have hEastAll : ∀ t₂ ∈ S₀, P_inter T₀ t₂ ∧ P_inter T₁ t₂ := by
      intro t₂ ht₂
      simp only [S₀, List.mem_cons, List.not_mem_nil, or_false] at ht₂
      rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hInter_self T₀, hI_10⟩
      · exact ⟨hI_01, hInter_self T₁⟩
      · exact ⟨hI_02, hI_12⟩
      · exact ⟨hI_03, hI_13⟩
      · exact ⟨hI_04, hI_14⟩
      · exact ⟨hI_05, hI_15⟩
      · exact ⟨hI_06, hI_16⟩
      · exact ⟨hI_07, hI_17⟩

    have hρ3_mem : ∀ t ∈ S₀, mapTri ρ₃ t ∈ S₀ ∧ mapTri ρ (mapTri ρ₃ t) = t := by
      intro t ht
      have hInv : mapTri ρ (mapTri ρ₃ t) = t := by
        dsimp only [mapTri]
        rw [hRight_ρ, hRight_ρ, hRight_ρ]
      refine ⟨?_, hInv⟩
      simp only [S₀, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hρ3_T0]; simp
      · rw [hρ3_T1]; simp
      · rw [hρ3_T2]; simp
      · rw [hρ3_T3]; simp
      · rw [hρ3_T4]; simp
      · rw [hρ3_T5]; simp
      · rw [hρ3_T6]; simp
      · rw [hρ3_T7]; simp

    have hNorthAll : ∀ t₂ ∈ S₀, P_inter T₂ t₂ ∧ P_inter T₃ t₂ := by
      intro t₂ ht₂
      obtain ⟨hmem, hinv⟩ := hρ3_mem t₂ ht₂
      obtain ⟨h0, h1⟩ := hEastAll (mapTri ρ₃ t₂) hmem
      have h2 := hInter_map ρ hInj_ρ h0
      have h3 := hInter_map ρ hInj_ρ h1
      rw [hρ_T0, hinv] at h2
      rw [hρ_T1, hinv] at h3
      exact ⟨h2, h3⟩

    have hWestAll : ∀ t₂ ∈ S₀, P_inter T₄ t₂ ∧ P_inter T₅ t₂ := by
      intro t₂ ht₂
      obtain ⟨hmem, hinv⟩ := hρ3_mem t₂ ht₂
      obtain ⟨h2, h3⟩ := hNorthAll (mapTri ρ₃ t₂) hmem
      have h4 := hInter_map ρ hInj_ρ h2
      have h5 := hInter_map ρ hInj_ρ h3
      rw [hρ_T2, hinv] at h4
      rw [hρ_T3, hinv] at h5
      exact ⟨h4, h5⟩

    have hSouthAll : ∀ t₂ ∈ S₀, P_inter T₆ t₂ ∧ P_inter T₇ t₂ := by
      intro t₂ ht₂
      obtain ⟨hmem, hinv⟩ := hρ3_mem t₂ ht₂
      obtain ⟨h4, h5⟩ := hWestAll (mapTri ρ₃ t₂) hmem
      have h6 := hInter_map ρ hInj_ρ h4
      have h7 := hInter_map ρ hInj_ρ h5
      rw [hρ_T4, hinv] at h6
      rw [hρ_T5, hinv] at h7
      exact ⟨h6, h7⟩

    have hInter_S₀ : ∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀, P_inter t₁ t₂ := by
      intro t₁ ht₁ t₂ ht₂
      simp only [S₀, List.mem_cons, List.not_mem_nil, or_false] at ht₁
      rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hEastAll t₂ ht₂).1
      · exact (hEastAll t₂ ht₂).2
      · exact (hNorthAll t₂ ht₂).1
      · exact (hNorthAll t₂ ht₂).2
      · exact (hWestAll t₂ ht₂).1
      · exact (hWestAll t₂ ht₂).2
      · exact (hSouthAll t₂ ht₂).1
      · exact (hSouthAll t₂ ht₂).2

    
    let linkFn : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
      if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none

    have hDecEq : ∀ x : R3, @decide (x = x) (Classical.propDecidable _) = true :=
      fun x => @decide_eq_true (x = x) (Classical.propDecidable _) rfl
    have hDecNe : ∀ {x y : R3}, vCode x ≠ vCode y →
        @decide (x = y) (Classical.propDecidable _) = false :=
      fun {x y} hne => @decide_eq_false (x = y) (Classical.propDecidable _)
        (fun hEq => hne (congrArg vCode hEq))

    have hLF1 : ∀ (v b d : R3), linkFn v (v, b, d) = some (b, d) := by
      intro v b d
      dsimp only [linkFn]
      rw [hDecEq v]
      rfl
    have hLF2 : ∀ (v a d : R3), vCode v ≠ vCode a → linkFn v (a, v, d) = some (d, a) := by
      intro v a d h1
      dsimp only [linkFn]
      rw [hDecNe h1, hDecEq v]
      rfl
    have hLF3 : ∀ (v a b : R3), vCode v ≠ vCode a → vCode v ≠ vCode b →
        linkFn v (a, b, v) = some (a, b) := by
      intro v a b h1 h2
      dsimp only [linkFn]
      rw [hDecNe h1, hDecNe h2, hDecEq v]
      rfl
    have hLF0 : ∀ (v a b d : R3),
        vCode v ≠ vCode a → vCode v ≠ vCode b → vCode v ≠ vCode d →
        linkFn v (a, b, d) = none := by
      intro v a b d h1 h2 h3
      dsimp only [linkFn]
      rw [hDecNe h1, hDecNe h2, hDecNe h3]
      rfl

    have hLinkFn_ρ : ∀ (v : R3) (t : AnnTri3),
        linkFn (ρ v) (mapTri ρ t) = (linkFn v t).map (fun e => (ρ e.1, ρ e.2)) := by
      intro v t
      have hEq_iff : ∀ x : R3,
          @decide (ρ v = ρ x) (Classical.propDecidable _) =
          @decide (v = x) (Classical.propDecidable _) := by
        intro x
        by_cases h : v = x
        · rw [@decide_eq_true (ρ v = ρ x) (Classical.propDecidable _) (congrArg ρ h),
              @decide_eq_true (v = x) (Classical.propDecidable _) h]
        · rw [@decide_eq_false (ρ v = ρ x) (Classical.propDecidable _) (fun hρ => h (hInj_ρ hρ)),
              @decide_eq_false (v = x) (Classical.propDecidable _) h]
      dsimp only [linkFn, mapTri]
      rw [hEq_iff t.1, hEq_iff t.2.1, hEq_iff t.2.2]
      split_ifs <;> rfl

    have hLink_map : ∀ (L : List AnnTri3) (v : R3),
        annLinkArrows (L.map (mapTri ρ)) (ρ v) =
          (annLinkArrows L v).map (fun e => (ρ e.1, ρ e.2)) := by
      intro L v
      induction L with
      | nil => rfl
      | cons t ts ih =>
          change List.filterMap (linkFn (ρ v)) (mapTri ρ t :: ts.map (mapTri ρ)) =
            (List.filterMap (linkFn v) (t :: ts)).map (fun e => (ρ e.1, ρ e.2))
          rw [List.filterMap_cons, List.filterMap_cons, hLinkFn_ρ]
          cases linkFn v t with
          | none => exact ih
          | some e => exact congrArg (List.cons (ρ e.1, ρ e.2)) ih

    have hPerm_S₀ : S₀.Perm (S₀.map (mapTri ρ)) := by
      have hMap : S₀.map (mapTri ρ) = [T₂, T₃, T₄, T₅, T₆, T₇] ++ [T₀, T₁] := by
        simp only [S₀, List.map_cons, List.map_nil,
          hρ_T0, hρ_T1, hρ_T2, hρ_T3, hρ_T4, hρ_T5, hρ_T6, hρ_T7]
        rfl
      rw [hMap]
      exact @List.perm_append_comm _ [T₀, T₁] [T₂, T₃, T₄, T₅, T₆, T₇]

    have hLinkPerm_ρ : ∀ v : R3,
        (annLinkArrows S₀ (ρ v)).Perm ((annLinkArrows S₀ v).map (fun e => (ρ e.1, ρ e.2))) := by
      intro v
      have hp := hPerm_S₀.filterMap (linkFn (ρ v))
      change (annLinkArrows S₀ (ρ v)).Perm (annLinkArrows (S₀.map (mapTri ρ)) (ρ v)) at hp
      rwa [hLink_map] at hp

    let HasFan4 : R3 → R3 → R3 → R3 → R3 → Prop := fun v a b d e =>
      ([a, b, d, e] : List R3).Nodup ∧
      v ∉ ([a, b, d, e] : List R3) ∧
      (annLinkArrows S₀ v).Perm [(a, b), (b, d), (d, e)]

    have hFanOf4 : ∀ {v a b d e : R3}, HasFan4 v a b d e →
        IsValidVertexFan (annLinkArrows S₀ v) v := by
      rintro v a b d e ⟨hNodup, hNotMem, hPerm⟩
      exact ⟨[a, b, d, e], hNodup, hNotMem, Or.inr ⟨Nat.le_add_left 2 2, hPerm⟩⟩

    have hFan4_ρ : ∀ {v a b d e : R3}, HasFan4 v a b d e →
        HasFan4 (ρ v) (ρ a) (ρ b) (ρ d) (ρ e) := by
      rintro v a b d e ⟨hNodup, hNotMem, hPerm⟩
      refine ⟨?_, ?_, ?_⟩
      · change ([a, b, d, e].map ρ).Nodup
        exact hNodup.map hInj_ρ
      · intro hm
        change ρ v ∈ [a, b, d, e].map ρ at hm
        rcases List.mem_map.mp hm with ⟨x, hx, hEq⟩
        exact hNotMem (hInj_ρ hEq ▸ hx)
      · exact (hLinkPerm_ρ v).trans (hPerm.map (fun p => (ρ p.1, ρ p.2)))

    have hArrows_v0 : annLinkArrows S₀ v₀ = [(v₄, v₅), (v₅, v₁), (v₃, v₄)] := by
      change List.filterMap (linkFn v₀) [T₀, T₁, T₂, T₃, T₄, T₅, T₆, T₇] = _
      simp only [T₀, T₁, T₂, T₃, T₄, T₅, T₆, T₇, List.filterMap_cons, List.filterMap_nil,
        hLF1 v₀ v₄ v₅, hLF1 v₀ v₅ v₁,
        hLF0 v₀ v₁ v₅ v₆ (by rw [hc0, hc1]; decide) (by rw [hc0, hc5]; decide) (by rw [hc0, hc6]; decide),
        hLF0 v₀ v₁ v₆ v₂ (by rw [hc0, hc1]; decide) (by rw [hc0, hc6]; decide) (by rw [hc0, hc2]; decide),
        hLF0 v₀ v₂ v₆ v₇ (by rw [hc0, hc2]; decide) (by rw [hc0, hc6]; decide) (by rw [hc0, hc7]; decide),
        hLF0 v₀ v₂ v₇ v₃ (by rw [hc0, hc2]; decide) (by rw [hc0, hc7]; decide) (by rw [hc0, hc3]; decide),
        hLF0 v₀ v₃ v₇ v₄ (by rw [hc0, hc3]; decide) (by rw [hc0, hc7]; decide) (by rw [hc0, hc4]; decide),
        hLF3 v₀ v₃ v₄ (by rw [hc0, hc3]; decide) (by rw [hc0, hc4]; decide)]

    have hArrows_v4 : annLinkArrows S₀ v₄ = [(v₅, v₀), (v₃, v₇), (v₀, v₃)] := by
      change List.filterMap (linkFn v₄) [T₀, T₁, T₂, T₃, T₄, T₅, T₆, T₇] = _
      simp only [T₀, T₁, T₂, T₃, T₄, T₅, T₆, T₇, List.filterMap_cons, List.filterMap_nil,
        hLF2 v₄ v₀ v₅ (by rw [hc4, hc0]; decide),
        hLF0 v₄ v₀ v₅ v₁ (by rw [hc4, hc0]; decide) (by rw [hc4, hc5]; decide) (by rw [hc4, hc1]; decide),
        hLF0 v₄ v₁ v₅ v₆ (by rw [hc4, hc1]; decide) (by rw [hc4, hc5]; decide) (by rw [hc4, hc6]; decide),
        hLF0 v₄ v₁ v₆ v₂ (by rw [hc4, hc1]; decide) (by rw [hc4, hc6]; decide) (by rw [hc4, hc2]; decide),
        hLF0 v₄ v₂ v₆ v₇ (by rw [hc4, hc2]; decide) (by rw [hc4, hc6]; decide) (by rw [hc4, hc7]; decide),
        hLF0 v₄ v₂ v₇ v₃ (by rw [hc4, hc2]; decide) (by rw [hc4, hc7]; decide) (by rw [hc4, hc3]; decide),
        hLF3 v₄ v₃ v₇ (by rw [hc4, hc3]; decide) (by rw [hc4, hc7]; decide),
        hLF2 v₄ v₃ v₀ (by rw [hc4, hc3]; decide)]

    have hF0 : HasFan4 v₀ v₃ v₄ v₅ v₁ := by
      refine ⟨?_, ?_, ?_⟩
      · refine List.Nodup.of_map vCode ?_
        rw [show [v₃, v₄, v₅, v₁].map vCode = [0, 5, 7, 3] by simp [hc3, hc4, hc5, hc1]]
        decide
      · intro hm
        have hc_mem : vCode v₀ ∈ [v₃, v₄, v₅, v₁].map vCode := List.mem_map_of_mem hm
        rw [hc0, show [v₃, v₄, v₅, v₁].map vCode = [0, 5, 7, 3] by simp [hc3, hc4, hc5, hc1]] at hc_mem
        exact absurd hc_mem (by decide)
      · rw [hArrows_v0]
        exact @List.perm_append_comm _ [(v₄, v₅), (v₅, v₁)] [(v₃, v₄)]

    have hF4 : HasFan4 v₄ v₅ v₀ v₃ v₇ := by
      refine ⟨?_, ?_, ?_⟩
      · refine List.Nodup.of_map vCode ?_
        rw [show [v₅, v₀, v₃, v₇].map vCode = [7, 1, 0, 4] by simp [hc5, hc0, hc3, hc7]]
        decide
      · intro hm
        have hc_mem : vCode v₄ ∈ [v₅, v₀, v₃, v₇].map vCode := List.mem_map_of_mem hm
        rw [hc4, show [v₅, v₀, v₃, v₇].map vCode = [7, 1, 0, 4] by simp [hc5, hc0, hc3, hc7]] at hc_mem
        exact absurd hc_mem (by decide)
      · rw [hArrows_v4]
        exact List.Perm.cons (v₅, v₀) (List.Perm.swap (v₀, v₃) (v₃, v₇) [])

    have hF1 : HasFan4 v₁ v₀ v₅ v₆ v₂ := by
      have h := hFan4_ρ hF0; rwa [hρ_v0, hρ_v3, hρ_v4, hρ_v5, hρ_v1] at h
    have hF2 : HasFan4 v₂ v₁ v₆ v₇ v₃ := by
      have h := hFan4_ρ hF1; rwa [hρ_v1, hρ_v0, hρ_v5, hρ_v6, hρ_v2] at h
    have hF3 : HasFan4 v₃ v₂ v₇ v₄ v₀ := by
      have h := hFan4_ρ hF2; rwa [hρ_v2, hρ_v1, hρ_v6, hρ_v7, hρ_v3] at h
    have hF5 : HasFan4 v₅ v₆ v₁ v₀ v₄ := by
      have h := hFan4_ρ hF4; rwa [hρ_v4, hρ_v5, hρ_v0, hρ_v3, hρ_v7] at h
    have hF6 : HasFan4 v₆ v₇ v₂ v₁ v₅ := by
      have h := hFan4_ρ hF5; rwa [hρ_v5, hρ_v6, hρ_v1, hρ_v0, hρ_v4] at h
    have hF7 : HasFan4 v₇ v₄ v₃ v₂ v₆ := by
      have h := hFan4_ρ hF6; rwa [hρ_v6, hρ_v7, hρ_v2, hρ_v1, hρ_v5] at h

    have hFan0 : IsValidVertexFan (annLinkArrows S₀ v₀) v₀ := hFanOf4 hF0
    have hFan1 : IsValidVertexFan (annLinkArrows S₀ v₁) v₁ := hFanOf4 hF1
    have hFan2 : IsValidVertexFan (annLinkArrows S₀ v₂) v₂ := hFanOf4 hF2
    have hFan3 : IsValidVertexFan (annLinkArrows S₀ v₃) v₃ := hFanOf4 hF3
    have hFan4 : IsValidVertexFan (annLinkArrows S₀ v₄) v₄ := hFanOf4 hF4
    have hFan5 : IsValidVertexFan (annLinkArrows S₀ v₅) v₅ := hFanOf4 hF5
    have hFan6 : IsValidVertexFan (annLinkArrows S₀ v₆) v₆ := hFanOf4 hF6
    have hFan7 : IsValidVertexFan (annLinkArrows S₀ v₇) v₇ := hFanOf4 hF7

    have hFans_S₀ : ∀ v ∈ annSurfVerts S₀, IsValidVertexFan (annLinkArrows S₀ v) v := by
      intro v hv
      dsimp only [annSurfVerts] at hv
      rw [@List.mem_dedup _ (Classical.decEq R3), List.mem_flatMap] at hv
      rcases hv with ⟨t, ht, hvt⟩
      simp only [S₀, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [T₀, T₁, T₂, T₃, T₄, T₅, T₆, T₇, List.mem_cons, List.not_mem_nil, or_false] at hvt
        rcases hvt with rfl | rfl | rfl <;> assumption

    have hSurf₀ : IsOrientedTriSurf2 S₀ :=
      ⟨hNodup_S₀, hNodup_edges, hNC_S₀, hInter_S₀, hFans_S₀⟩

    
    have hZone_ρ : ∀ {u : R3}, u ∈ annModelZone r₁ r₂ → ρ u ∈ annModelZone r₁ r₂ := by
      intro u hu
      rw [hZoneIff] at hu ⊢
      have h0 : |(ρ u) 0 - 2| = |u 2| := by
        rw [hρ_eval, hMk0, show 2 - u 2 - 2 = -(u 2) by ring, abs_neg]
      have h1 : (ρ u) 1 = u 1 := rfl
      have h2 : |(ρ u) 2| = |u 0 - 2| := rfl
      rw [h0, h2, max_comm, h1]
      exact hu

    let E_trap : Set R3 :=
      {u : R3 | u 1 = 0 ∧ r₁ ≤ u 0 - 2 ∧ u 0 - 2 ≤ r₂ ∧ |u 2| ≤ u 0 - 2}

    have hConv_E : Convex ℝ E_trap := by
      intro x hx y hy α γ hα hγ hαγ
      rcases hx with ⟨hx1, hxlo, hxhi, hx2⟩
      rcases hy with ⟨hy1, hylo, hyhi, hy2⟩
      rcases abs_le.mp hx2 with ⟨hx2a, hx2b⟩
      rcases abs_le.mp hy2 with ⟨hy2a, hy2b⟩
      have h0 : (α • x + γ • y) 0 = α * x 0 + γ * y 0 := rfl
      have h1 : (α • x + γ • y) 1 = α * x 1 + γ * y 1 := rfl
      have h2 : (α • x + γ • y) 2 = α * x 2 + γ * y 2 := rfl
      refine ⟨?_, ?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · rw [h1, hx1, hy1]; ring
      · rw [h0]
        have hEq0 : α * x 0 + γ * y 0 - 2 = α * (x 0 - 2) + γ * (y 0 - 2) := by linarith
        rw [hEq0]
        calc r₁ = (α + γ) * r₁ := by rw [hαγ, one_mul]
          _ = α * r₁ + γ * r₁ := by ring
          _ ≤ α * (x 0 - 2) + γ * (y 0 - 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hxlo hα) (mul_le_mul_of_nonneg_left hylo hγ)
      · rw [h0]
        have hEq0 : α * x 0 + γ * y 0 - 2 = α * (x 0 - 2) + γ * (y 0 - 2) := by linarith
        rw [hEq0]
        calc α * (x 0 - 2) + γ * (y 0 - 2)
            ≤ α * r₂ + γ * r₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hxhi hα) (mul_le_mul_of_nonneg_left hyhi hγ)
          _ = (α + γ) * r₂ := by ring
          _ = r₂ := by rw [hαγ, one_mul]
      · rw [h0, h2]
        have hEq0 : -(α * x 0 + γ * y 0 - 2) = α * -(x 0 - 2) + γ * -(y 0 - 2) := by linarith
        rw [hEq0]
        exact add_le_add (mul_le_mul_of_nonneg_left hx2a hα) (mul_le_mul_of_nonneg_left hy2a hγ)
      · rw [h0, h2]
        have hEq0 : α * x 0 + γ * y 0 - 2 = α * (x 0 - 2) + γ * (y 0 - 2) := by linarith
        rw [hEq0]
        exact add_le_add (mul_le_mul_of_nonneg_left hx2b hα) (mul_le_mul_of_nonneg_left hy2b hγ)

    have hE_sub_zone : E_trap ⊆ annModelZone r₁ r₂ := by
      rintro u ⟨hu1, hlo, hhi, h2⟩
      rw [hZoneIff]
      have hu0_pos : 0 ≤ u 0 - 2 := by linarith
      have hm : max (|u 0 - 2|) (|u 2|) = u 0 - 2 := by
        rw [abs_of_nonneg hu0_pos]
        exact max_eq_left h2
      rw [hm]
      exact ⟨hlo, hhi, hu1⟩

    have hv0_E : v₀ ∈ E_trap := by
      rw [hv₀]; refine ⟨rfl, ?_, ?_, ?_⟩ <;> rw [hMk0]
      · linarith
      · linarith
      · rw [hMk2, show 2 + r₁ - 2 = r₁ by ring, habs_nr1]
    have hv1_E : v₁ ∈ E_trap := by
      rw [hv₁]; refine ⟨rfl, ?_, ?_, ?_⟩ <;> rw [hMk0]
      · linarith
      · linarith
      · rw [hMk2, show 2 + r₁ - 2 = r₁ by ring, habs_r1]
    have hv4_E : v₄ ∈ E_trap := by
      rw [hv₄]; refine ⟨rfl, ?_, ?_, ?_⟩ <;> rw [hMk0]
      · linarith
      · linarith
      · rw [hMk2, show 2 + r₂ - 2 = r₂ by ring, habs_nr2]
    have hv5_E : v₅ ∈ E_trap := by
      rw [hv₅]; refine ⟨rfl, ?_, ?_, ?_⟩ <;> rw [hMk0]
      · linarith
      · linarith
      · rw [hMk2, show 2 + r₂ - 2 = r₂ by ring, habs_r2]

    have hT0_zone : annTriSet T₀ ⊆ annModelZone r₁ r₂ := by
      refine Set.Subset.trans (convexHull_min ?_ hConv_E) hE_sub_zone
      intro z hz
      simp only [T₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv0_E
      · exact hv4_E
      · exact hv5_E

    have hT1_zone : annTriSet T₁ ⊆ annModelZone r₁ r₂ := by
      refine Set.Subset.trans (convexHull_min ?_ hConv_E) hE_sub_zone
      intro z hz
      simp only [T₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv0_E
      · exact hv5_E
      · exact hv1_E

    have hTri_ρ_zone : ∀ {t : AnnTri3}, annTriSet t ⊆ annModelZone r₁ r₂ →
        annTriSet (mapTri ρ t) ⊆ annModelZone r₁ r₂ := by
      intro t hSub y hy
      rw [hTriSet_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hZone_ρ (hSub hx)

    have hT2_zone : annTriSet T₂ ⊆ annModelZone r₁ r₂ := by rw [← hρ_T0]; exact hTri_ρ_zone hT0_zone
    have hT3_zone : annTriSet T₃ ⊆ annModelZone r₁ r₂ := by rw [← hρ_T1]; exact hTri_ρ_zone hT1_zone
    have hT4_zone : annTriSet T₄ ⊆ annModelZone r₁ r₂ := by rw [← hρ_T2]; exact hTri_ρ_zone hT2_zone
    have hT5_zone : annTriSet T₅ ⊆ annModelZone r₁ r₂ := by rw [← hρ_T3]; exact hTri_ρ_zone hT3_zone
    have hT6_zone : annTriSet T₆ ⊆ annModelZone r₁ r₂ := by rw [← hρ_T4]; exact hTri_ρ_zone hT4_zone
    have hT7_zone : annTriSet T₇ ⊆ annModelZone r₁ r₂ := by rw [← hρ_T5]; exact hTri_ρ_zone hT5_zone

    have hE_cover : ∀ u ∈ E_trap, u ∈ annTriSet T₀ ∨ u ∈ annTriSet T₁ := by
      rintro u ⟨hu1, hxlo, hxhi, hzabs⟩
      rcases abs_le.mp hzabs with ⟨hzlo, hzhi⟩
      let x : ℝ := u 0 - 2
      let z : ℝ := u 2
      let Δ : ℝ := (r₂ + r₁) * x - (r₂ - r₁) * z - 2 * r₁ * r₂
      have hr1_ne : r₁ ≠ 0 := ne_of_gt hr₁_pos
      have hr2_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
      have hdr_ne : r₂ - r₁ ≠ 0 := ne_of_gt hdr_pos
      rcases le_total 0 Δ with hΔ_pos | hΔ_neg
      · left
        rw [annTriSet, hBaryIff]
        refine ⟨(r₂ - x) / (r₂ - r₁), Δ / (2 * r₂ * (r₂ - r₁)), (x + z) / (2 * r₂),
          div_nonneg (by dsimp [x]; linarith) (le_of_lt hdr_pos),
          div_nonneg hΔ_pos (by nlinarith),
          div_nonneg (by dsimp [x, z]; linarith) (by linarith),
          ?_, ?_⟩
        · dsimp only [Δ]; field_simp; ring
        · ext i
          fin_cases i
          · change u 0 = ((r₂ - x) / (r₂ - r₁)) * v₀ 0 +
                (Δ / (2 * r₂ * (r₂ - r₁))) * v₄ 0 + ((x + z) / (2 * r₂)) * v₅ 0
            dsimp only [Δ, x, z]
            rw [hv₀, hv₄, hv₅, hMk0, hMk0, hMk0]
            field_simp
            ring
          · change u 1 = ((r₂ - x) / (r₂ - r₁)) * v₀ 1 +
                (Δ / (2 * r₂ * (r₂ - r₁))) * v₄ 1 + ((x + z) / (2 * r₂)) * v₅ 1
            rw [hu1, hv₀, hv₄, hv₅, hMk1, hMk1, hMk1]
            ring
          · change u 2 = ((r₂ - x) / (r₂ - r₁)) * v₀ 2 +
                (Δ / (2 * r₂ * (r₂ - r₁))) * v₄ 2 + ((x + z) / (2 * r₂)) * v₅ 2
            dsimp only [Δ, x, z]
            rw [hv₀, hv₄, hv₅, hMk2, hMk2, hMk2]
            field_simp
            ring
      · right
        rw [annTriSet, hBaryIff]
        refine ⟨(x - z) / (2 * r₁), (x - r₁) / (r₂ - r₁), (-Δ) / (2 * r₁ * (r₂ - r₁)),
          div_nonneg (by dsimp [x, z]; linarith) (by linarith),
          div_nonneg (by dsimp [x]; linarith) (le_of_lt hdr_pos),
          div_nonneg (by linarith) (by nlinarith),
          ?_, ?_⟩
        · dsimp only [Δ]; field_simp; ring
        · ext i
          fin_cases i
          · change u 0 = ((x - z) / (2 * r₁)) * v₀ 0 +
                ((x - r₁) / (r₂ - r₁)) * v₅ 0 + ((-Δ) / (2 * r₁ * (r₂ - r₁))) * v₁ 0
            dsimp only [Δ, x, z]
            rw [hv₀, hv₅, hv₁, hMk0, hMk0, hMk0]
            field_simp
            ring
          · change u 1 = ((x - z) / (2 * r₁)) * v₀ 1 +
                ((x - r₁) / (r₂ - r₁)) * v₅ 1 + ((-Δ) / (2 * r₁ * (r₂ - r₁))) * v₁ 1
            rw [hu1, hv₀, hv₅, hv₁, hMk1, hMk1, hMk1]
            ring
          · change u 2 = ((x - z) / (2 * r₁)) * v₀ 2 +
                ((x - r₁) / (r₂ - r₁)) * v₅ 2 + ((-Δ) / (2 * r₁ * (r₂ - r₁))) * v₁ 2
            dsimp only [Δ, x, z]
            rw [hv₀, hv₅, hv₁, hMk2, hMk2, hMk2]
            field_simp
            ring

    have hCarrier₀ : annSurfCarrier S₀ = annModelZone r₁ r₂ := by
      apply Set.Subset.antisymm
      · rintro y ⟨t, ht, hyt⟩
        simp only [S₀, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hT0_zone hyt
        · exact hT1_zone hyt
        · exact hT2_zone hyt
        · exact hT3_zone hyt
        · exact hT4_zone hyt
        · exact hT5_zone hyt
        · exact hT6_zone hyt
        · exact hT7_zone hyt
      · intro u hu
        rw [hZoneIff] at hu
        rcases hu with ⟨hlo, hhi, hu1⟩
        rcases le_total (|u 2|) (|u 0 - 2|) with h_ew | h_ns
        · have hm : max (|u 0 - 2|) (|u 2|) = |u 0 - 2| := max_eq_left h_ew
          rw [hm] at hlo hhi
          rcases le_total 0 (u 0 - 2) with hx_pos | hx_neg
          · have habs : |u 0 - 2| = u 0 - 2 := abs_of_nonneg hx_pos
            rw [habs] at hlo hhi h_ew
            rcases hE_cover u ⟨hu1, hlo, hhi, h_ew⟩ with h0 | h1
            · exact ⟨T₀, by simp [S₀], h0⟩
            · exact ⟨T₁, by simp [S₀], h1⟩
          · have habs : |u 0 - 2| = 2 - u 0 := by
              rw [← abs_neg, show -(u 0 - 2) = 2 - u 0 by ring]
              exact abs_of_nonneg (by linarith)
            rw [habs] at hlo hhi h_ew
            have hw_E : ρ₂ u ∈ E_trap := by
              refine ⟨by rw [hρ2_eval, hMk1, hu1], ?_, ?_, ?_⟩
              · rw [hρ2_eval, hMk0]; linarith
              · rw [hρ2_eval, hMk0]; linarith
              · rw [hρ2_eval, hMk0, hMk2, abs_neg]; linarith
            rcases hE_cover (ρ₂ u) hw_E with h0 | h1
            · refine ⟨T₄, by simp [S₀], ?_⟩
              rw [← hρ2_T0, hTriSet_map]
              exact ⟨ρ₂ u, h0, hInv_ρ2 u⟩
            · refine ⟨T₅, by simp [S₀], ?_⟩
              rw [← hρ2_T1, hTriSet_map]
              exact ⟨ρ₂ u, h1, hInv_ρ2 u⟩
        · have hm : max (|u 0 - 2|) (|u 2|) = |u 2| := max_eq_right h_ns
          rw [hm] at hlo hhi
          rcases le_total 0 (u 2) with hz_pos | hz_neg
          · have habs : |u 2| = u 2 := abs_of_nonneg hz_pos
            rw [habs] at hlo hhi h_ns
            have hw_E : ρ₃ u ∈ E_trap := by
              refine ⟨by rw [hρ3_eval, hMk1, hu1], ?_, ?_, ?_⟩
              · rw [hρ3_eval, hMk0]; linarith
              · rw [hρ3_eval, hMk0]; linarith
              · rw [hρ3_eval, hMk0, hMk2, show 2 - u 0 = -(u 0 - 2) by ring, abs_neg]
                linarith
            rcases hE_cover (ρ₃ u) hw_E with h0 | h1
            · refine ⟨T₂, by simp [S₀], ?_⟩
              rw [← hρ_T0, hTriSet_map]
              exact ⟨ρ₃ u, h0, hRight_ρ u⟩
            · refine ⟨T₃, by simp [S₀], ?_⟩
              rw [← hρ_T1, hTriSet_map]
              exact ⟨ρ₃ u, h1, hRight_ρ u⟩
          · have habs : |u 2| = -(u 2) := abs_of_nonpos hz_neg
            rw [habs] at hlo hhi h_ns
            have hw_E : ρ u ∈ E_trap := by
              refine ⟨by rw [hρ_eval, hMk1, hu1], ?_, ?_, ?_⟩
              · rw [hρ_eval, hMk0]; linarith
              · rw [hρ_eval, hMk0]; linarith
              · rw [hρ_eval, hMk0, hMk2]; linarith
            rcases hE_cover (ρ u) hw_E with h0 | h1
            · refine ⟨T₆, by simp [S₀], ?_⟩
              rw [← hρ3_T0, hTriSet_map]
              exact ⟨ρ u, h0, hLeft_ρ u⟩
            · refine ⟨T₇, by simp [S₀], ?_⟩
              rw [← hρ3_T1, hTriSet_map]
              exact ⟨ρ u, h1, hLeft_ρ u⟩

    exact ⟨S₀, hSurf₀, hCarrier₀⟩

  obtain ⟨S₀, hSurf₀, hCarrier₀⟩ := hBase

  
  let ι_c : R3 →ᵃ[ℝ] R3 := {
    toFun := fun u => BraidClosure.mkR3 (u 0) c (u 2)
    linear := {
      toFun := fun v => BraidClosure.mkR3 (v 0) 0 (v 2)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    }
    map_vadd' := fun p v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  }
  have hι_eval : ∀ u : R3, ι_c u = BraidClosure.mkR3 (u 0) c (u 2) := fun _ => rfl

  have hMaps_ι : Set.MapsTo ι_c (annModelZone r₁ r₂) (plTorusShell r_sh1 r_sh2) := by
    intro u hu
    rw [hZoneIff] at hu
    rcases hu with ⟨hlo, hhi, _⟩
    have hu0_abs : |u 0 - 2| ≤ r₂ := le_trans (le_max_left _ _) hhi
    have hu0_ge : 3 / 2 ≤ u 0 := by linarith [(abs_le.mp hu0_abs).1]
    have hu0_nonneg : 0 ≤ u 0 := by linarith
    have hmax_ι : max (|(ι_c u) 0|) (|(ι_c u) 1|) = u 0 := by
      rw [hι_eval, hMk0, hMk1, abs_of_nonneg hu0_nonneg]
      exact max_eq_left (by linarith)
    have hd_ι : plTorusDist (ι_c u) = max (|u 0 - 2|) (|u 2|) := by
      dsimp only [plTorusDist]
      rw [hmax_ι, hι_eval, hMk2]
    exact ⟨by rw [hd_ι]; linarith, by rw [hd_ι]; linarith⟩

  obtain ⟨hCont_β, cells_β, hPart_β, hAff_β⟩ := hPA_β
  have hCont_ι : Continuous ι_c := ι_c.continuous_of_finiteDimensional
  have hCont_f :
      ContinuousOn (fun u => β (BraidClosure.mkR3 (u 0) c (u 2))) (annModelZone r₁ r₂) :=
    hCont_β.comp hCont_ι.continuousOn hMaps_ι

  
  let pbPlane : R3 × ℝ → R3 × ℝ := fun p =>
    (BraidClosure.mkR3 (p.1 0) 0 (p.1 2), p.2 - p.1 1 * c)

  have hPbEval : ∀ (p : R3 × ℝ) (u : R3),
      inner ℝ (pbPlane p).1 u - (pbPlane p).2 = inner ℝ p.1 (ι_c u) - p.2 := by
    intro p u
    dsimp only [pbPlane]
    rw [hι_eval, hInnerMk, hInnerEq, hMk0, hMk1, hMk2]
    ring

  let planes_β : List (R3 × ℝ) := cells_β.flatMap (fun H => H.map pbPlane)
  let domTris : List AnnTri3 := cutSurfByPlanes planes_β S₀

  obtain ⟨hDom_surf, hDom_car, hDom_sign⟩ := hCut planes_β S₀ hSurf₀
  have hDom_car_zone : annSurfCarrier domTris = annModelZone r₁ r₂ :=
    hDom_car.trans hCarrier₀

  refine ⟨domTris, hDom_surf, hDom_car_zone, hCont_f, ?_⟩
  intro d hd
  have hCent_zone : cent d ∈ annModelZone r₁ r₂ := by
    rw [← hDom_car_zone]
    exact ⟨d, hd, hCentMem d⟩
  have hCent_shell : ι_c (cent d) ∈ plTorusShell r_sh1 r_sh2 :=
    hMaps_ι hCent_zone
  rw [hPart_β.2.2] at hCent_shell
  rcases hCent_shell with ⟨H₀, hH₀, hyc_H₀⟩
  obtain ⟨A₀, hA₀⟩ := hAff_β H₀ hH₀
  refine ⟨A₀.comp ι_c, ?_⟩
  intro u hu
  have hu_H₀ : ι_c u ∈ polyCellSet H₀ := by
    intro p hp
    have hpb_mem : pbPlane p ∈ planes_β :=
      List.mem_flatMap.mpr ⟨H₀, hH₀, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    have hOr := hDom_sign d hd (pbPlane p) hpb_mem
    have hc_le : inner ℝ (pbPlane p).1 (cent d) ≤ (pbPlane p).2 := by
      have hp_cent : inner ℝ p.1 (ι_c (cent d)) ≤ p.2 := hyc_H₀ p hp
      linarith [hPbEval p (cent d)]
    have hu_le : inner ℝ (pbPlane p).1 u ≤ (pbPlane p).2 :=
      hSignAtCent d (pbPlane p).1 (pbPlane p).2 hOr hc_le u hu
    linarith [hPbEval p u]
  exact hA₀ hu_H₀


theorem collar_aligned_surf_radial_slice_and_trim : ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3) (c : ℝ) (K : List AnnTri3),
      IsCompact V_out →
      IsOpen O_sub →
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K →
      ∃ (K_trim K_core domTris_in domTris_out : List AnnTri3) (ρ_trim : R3 → R3),
        K_trim ≠ [] ∧
        IsOrientedTriSurf2 K_trim ∧
        annBdryEdges K_trim ≠ [] ∧
        IsPreconnected (annSurfCarrier K_trim) ∧
        annSurfCarrier K_trim ⊆ annSurfCoreInt Φ_col K ∧
        annNegTwoChi K_trim = annNegTwoChi K ∧
        ContinuousOn ρ_trim (annSurfCoreInt Φ_col K) ∧
        Set.MapsTo ρ_trim (annSurfCoreInt Φ_col K) (annSurfCarrier K_trim) ∧
        (∀ y ∈ annSurfCarrier K_trim, ρ_trim y = y) ∧
        K_core ≠ [] ∧
        IsOrientedTriSurf2 K_core ∧
        IsPreconnected (annSurfCarrier K_core) ∧
        annNegTwoChi K_core = annNegTwoChi K ∧
        annSurfCarrier K_core =
          {y : R3 | y ∈ annSurfCarrier K ∧
            39 / 128 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 57 / 128} ∧
        annBdryCarrier K_core =
          (β_out '' {u : R3 | u ∈ plTorusBdry (57 / 128) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
          (β_in '' {v : R3 | v ∈ plTorusBdry (39 / 128) ∧ 0 ≤ v 0 ∧ v 1 = c}) ∧
        IsPAOnTriSurf domTris_in annModelIn
          (fun v => β_in (BraidClosure.mkR3 (v 0) c (v 2))) ∧
        IsPAOnTriSurf domTris_out annModelOut
          (fun u => β_out (BraidClosure.mkR3 (u 0) c (u 2))) :=
by
  intro V_out O_sub σ_ori β_out β_in Φ_col c K
    _hComp_V _hOpen_Osub _hσ_ori
    hOri_βout _hInj_βout hMaps_βout
    hOri_βin _hInj_βin hMaps_βin
    hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hSurf
  classical
  obtain ⟨hc, hK_ne, hK_surf2, hK_conn, hK_sub, hK_bdry,
    ⟨δ_col, hδ_pos, hδ_le, hCol_out_K, hCol_in_K⟩, _⟩ := hSurf
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩

  obtain ⟨hCont_Φcol, cells_Φ, hPart_Φ, hAff_Φ⟩ := hPA_Φcol
  let A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
    if h : H ∈ cells_Φ then Classical.choose (hAff_Φ H h) else AffineMap.id ℝ R3
  have hA_of_eq : ∀ H ∈ cells_Φ, Set.EqOn Φ_col (A_of H) (polyCellSet H) := by
    intro H hH
    dsimp only [A_of]
    simp only [hH, ↓reduceDIte]
    exact Classical.choose_spec (hAff_Φ H hH)

  let r_lo : ℝ := 39 / 128 + δ_col / 2
  let r_lo_buf : ℝ := 39 / 128 + (3 / 4) * δ_col
  let r_hi_buf : ℝ := 57 / 128 - (3 / 4) * δ_col
  let r_hi : ℝ := 57 / 128 - δ_col / 2

  
  have hMkR3_0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d := fun _ _ _ => rfl
  have hInner_eq : ∀ w y : R3, inner ℝ w y = w 0 * y 0 + w 1 * y 1 + w 2 * y 2 := by
    intro w y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hDecomp_R3 : ∀ y : R3, y = (y 0) • e₀ + (y 1) • e₁ + (y 2) • e₂ := by
    intro y
    ext i
    fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]

  let pullbackPlane : (R3 →ᵃ[ℝ] R3) → R3 × ℝ → R3 × ℝ := fun A p =>
    (BraidClosure.mkR3 (inner ℝ p.1 (A.linear e₀))
                       (inner ℝ p.1 (A.linear e₁))
                       (inner ℝ p.1 (A.linear e₂)),
     p.2 - inner ℝ p.1 (A 0))

  have hPullback_eval : ∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (y : R3),
      inner ℝ (pullbackPlane A p).1 y - (pullbackPlane A p).2 =
        inner ℝ p.1 (A y) - p.2 := by
    intro A p y
    have hAy : A y = A.linear y + A 0 := by
      simpa [vadd_eq_add, add_comm] using A.map_vadd 0 y
    have hAly : A.linear y =
        (y 0) • A.linear e₀ + (y 1) • A.linear e₁ + (y 2) • A.linear e₂ := by
      conv_lhs => rw [hDecomp_R3 y]
      simp [map_add, map_smul]
    rw [hAy, hAly, inner_add_right, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]
    dsimp only [pullbackPlane]
    rw [hInner_eq]
    simp only [hMkR3_0, hMkR3_1, hMkR3_2]
    ring

  
  let modelDomPlanes : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 0 0, 0),
     (BraidClosure.mkR3 0 1 0, 0),
     (BraidClosure.mkR3 0 0 1, 0),
     (BraidClosure.mkR3 1 (-1) 0, 0),
     (BraidClosure.mkR3 1 1 0, 0),
     (BraidClosure.mkR3 1 0 0, 2),
     (BraidClosure.mkR3 1 0 0, -2),
     (BraidClosure.mkR3 0 1 0, 2),
     (BraidClosure.mkR3 0 1 0, -2),
     (BraidClosure.mkR3 1 0 (-1), 2),
     (BraidClosure.mkR3 1 0 1, 2),
     (BraidClosure.mkR3 1 0 1, -2),
     (BraidClosure.mkR3 1 0 (-1), -2),
     (BraidClosure.mkR3 0 1 (-1), 2),
     (BraidClosure.mkR3 0 1 1, 2),
     (BraidClosure.mkR3 0 1 1, -2),
     (BraidClosure.mkR3 0 1 (-1), -2)]

  let torusDistBranches : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 0 0, -2),
     (BraidClosure.mkR3 (-1) 0 0, 2),
     (BraidClosure.mkR3 (-1) 0 0, -2),
     (BraidClosure.mkR3 1 0 0, 2),
     (BraidClosure.mkR3 0 1 0, -2),
     (BraidClosure.mkR3 0 (-1) 0, 2),
     (BraidClosure.mkR3 0 (-1) 0, -2),
     (BraidClosure.mkR3 0 1 0, 2),
     (BraidClosure.mkR3 0 0 1, 0),
     (BraidClosure.mkR3 0 0 (-1), 0)]

  have hInner_mk : ∀ (a b d : ℝ) (u : R3),
      inner ℝ (BraidClosure.mkR3 a b d) u = a * u 0 + b * u 1 + d * u 2 := by
    intro a b d u
    rw [hInner_eq, hMkR3_0, hMkR3_1, hMkR3_2]

  have hUSpaceResolve : ∀ U : Set R3,
      (∀ p ∈ modelDomPlanes,
        (∀ u ∈ U, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ U, p.2 ≤ inner ℝ p.1 u)) →
      (((∀ u ∈ U, u 0 ≤ 2) ∨ (∀ u ∈ U, 2 ≤ u 0)) ∧
       ((∀ u ∈ U, u 2 ≤ 0) ∨ (∀ u ∈ U, 0 ≤ u 2)) ∧
       ((∀ u ∈ U, u 0 - 2 ≤ u 2) ∨ (∀ u ∈ U, u 2 ≤ u 0 - 2)) ∧
       ((∀ u ∈ U, u 0 - 2 ≤ -u 2) ∨ (∀ u ∈ U, -u 2 ≤ u 0 - 2))) ∧
      (∃ bd ∈ torusDistBranches, ∀ u ∈ U, plTorusDist u = inner ℝ bd.1 u + bd.2) := by
    intro U hSD
    have hP : ∀ (a b d rhs : ℝ), (BraidClosure.mkR3 a b d, rhs) ∈ modelDomPlanes →
        (∀ u ∈ U, a * u 0 + b * u 1 + d * u 2 ≤ rhs) ∨
        (∀ u ∈ U, rhs ≤ a * u 0 + b * u 1 + d * u 2) := by
      intro a b d rhs hmem
      rcases hSD (BraidClosure.mkR3 a b d, rhs) hmem with hL | hR
      · left; intro u hu; simpa only [hInner_mk] using hL u hu
      · right; intro u hu; simpa only [hInner_mk] using hR u hu
    have hSecU :
        ((∀ u ∈ U, u 0 ≤ 2) ∨ (∀ u ∈ U, 2 ≤ u 0)) ∧
        ((∀ u ∈ U, u 2 ≤ 0) ∨ (∀ u ∈ U, 0 ≤ u 2)) ∧
        ((∀ u ∈ U, u 0 - 2 ≤ u 2) ∨ (∀ u ∈ U, u 2 ≤ u 0 - 2)) ∧
        ((∀ u ∈ U, u 0 - 2 ≤ -u 2) ∨ (∀ u ∈ U, -u 2 ≤ u 0 - 2)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hP 1 0 0 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · rcases hP 0 0 1 0 (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · rcases hP 1 0 (-1) 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · rcases hP 1 0 1 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
    refine ⟨hSecU, ?_⟩
    have hAbs0 : (∀ u ∈ U, |u 0| = -u 0) ∨ (∀ u ∈ U, |u 0| = u 0) := by
      rcases hP 1 0 0 0 (by simp [modelDomPlanes]) with h | h
      · exact Or.inl fun u hu => abs_of_nonpos (by linarith [h u hu])
      · exact Or.inr fun u hu => abs_of_nonneg (by linarith [h u hu])
    have hAbs1 : (∀ u ∈ U, |u 1| = -u 1) ∨ (∀ u ∈ U, |u 1| = u 1) := by
      rcases hP 0 1 0 0 (by simp [modelDomPlanes]) with h | h
      · exact Or.inl fun u hu => abs_of_nonpos (by linarith [h u hu])
      · exact Or.inr fun u hu => abs_of_nonneg (by linarith [h u hu])
    have hAbs2 : (∀ u ∈ U, |u 2| = -u 2) ∨ (∀ u ∈ U, |u 2| = u 2) := by
      rcases hP 0 0 1 0 (by simp [modelDomPlanes]) with h | h
      · exact Or.inl fun u hu => abs_of_nonpos (by linarith [h u hu])
      · exact Or.inr fun u hu => abs_of_nonneg (by linarith [h u hu])
    have hMax01 :
        (∀ u ∈ U, max (|u 0|) (|u 1|) = u 0) ∨
        (∀ u ∈ U, max (|u 0|) (|u 1|) = -u 0) ∨
        (∀ u ∈ U, max (|u 0|) (|u 1|) = u 1) ∨
        (∀ u ∈ U, max (|u 0|) (|u 1|) = -u 1) := by
      rcases hAbs0 with h0n | h0p <;> rcases hAbs1 with h1n | h1p
      · rcases hP 1 (-1) 0 0 (by simp [modelDomPlanes]) with h | h
        · exact Or.inr (Or.inl fun u hu => by
            rw [h0n u hu, h1n u hu]; exact max_eq_left (by linarith [h u hu]))
        · exact Or.inr (Or.inr (Or.inr fun u hu => by
            rw [h0n u hu, h1n u hu]; exact max_eq_right (by linarith [h u hu])))
      · rcases hP 1 1 0 0 (by simp [modelDomPlanes]) with h | h
        · exact Or.inr (Or.inl fun u hu => by
            rw [h0n u hu, h1p u hu]; exact max_eq_left (by linarith [h u hu]))
        · exact Or.inr (Or.inr (Or.inl fun u hu => by
            rw [h0n u hu, h1p u hu]; exact max_eq_right (by linarith [h u hu])))
      · rcases hP 1 1 0 0 (by simp [modelDomPlanes]) with h | h
        · exact Or.inr (Or.inr (Or.inr fun u hu => by
            rw [h0p u hu, h1n u hu]; exact max_eq_right (by linarith [h u hu])))
        · exact Or.inl fun u hu => by
            rw [h0p u hu, h1n u hu]; exact max_eq_left (by linarith [h u hu])
      · rcases hP 1 (-1) 0 0 (by simp [modelDomPlanes]) with h | h
        · exact Or.inr (Or.inr (Or.inl fun u hu => by
            rw [h0p u hu, h1p u hu]; exact max_eq_right (by linarith [h u hu])))
        · exact Or.inl fun u hu => by
            rw [h0p u hu, h1p u hu]; exact max_eq_left (by linarith [h u hu])
    have hRad8 :
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = u 0 - 2) ∨
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = 2 - u 0) ∨
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = -u 0 - 2) ∨
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = 2 + u 0) ∨
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = u 1 - 2) ∨
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = 2 - u 1) ∨
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = -u 1 - 2) ∨
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = 2 + u 1) := by
      rcases hMax01 with hm | hm | hm | hm
      · rcases hP 1 0 0 2 (by simp [modelDomPlanes]) with h | h
        · right; left; intro u hu; rw [hm u hu, abs_of_nonpos (by linarith [h u hu])]; ring
        · left; intro u hu; rw [hm u hu, abs_of_nonneg (by linarith [h u hu])]
      · rcases hP 1 0 0 (-2) (by simp [modelDomPlanes]) with h | h
        · right; right; left; intro u hu; rw [hm u hu, abs_of_nonneg (by linarith [h u hu])]
        · right; right; right; left; intro u hu
          rw [hm u hu, abs_of_nonpos (by linarith [h u hu])]; ring
      · rcases hP 0 1 0 2 (by simp [modelDomPlanes]) with h | h
        · right; right; right; right; right; left; intro u hu
          rw [hm u hu, abs_of_nonpos (by linarith [h u hu])]; ring
        · right; right; right; right; left; intro u hu
          rw [hm u hu, abs_of_nonneg (by linarith [h u hu])]
      · rcases hP 0 1 0 (-2) (by simp [modelDomPlanes]) with h | h
        · right; right; right; right; right; right; left; intro u hu
          rw [hm u hu, abs_of_nonneg (by linarith [h u hu])]
        · right; right; right; right; right; right; right; intro u hu
          rw [hm u hu, abs_of_nonpos (by linarith [h u hu])]; ring
    have hFinish : ∀ (a b d : ℝ),
        (BraidClosure.mkR3 a b 0, d) ∈ torusDistBranches →
        (∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = a * u 0 + b * u 1 + d) →
        ∀ s₂ : ℝ, (s₂ = -1 ∨ s₂ = 1) →
        (∀ u ∈ U, |u 2| = s₂ * u 2) →
        ((∀ u ∈ U, a * u 0 + b * u 1 + d ≤ s₂ * u 2) ∨
         (∀ u ∈ U, s₂ * u 2 ≤ a * u 0 + b * u 1 + d)) →
        ∃ bd ∈ torusDistBranches, ∀ u ∈ U, plTorusDist u = inner ℝ bd.1 u + bd.2 := by
      intro a b d hMemBr hR s₂ hs₂ hZ hCmp
      rcases hCmp with hLe | hGe
      · rcases hs₂ with rfl | rfl
        · refine ⟨(BraidClosure.mkR3 0 0 (-1), 0), by simp [torusDistBranches], ?_⟩
          intro u hu
          dsimp only [plTorusDist]
          rw [hR u hu, hZ u hu, max_eq_right (hLe u hu), hInner_mk]
          ring
        · refine ⟨(BraidClosure.mkR3 0 0 1, 0), by simp [torusDistBranches], ?_⟩
          intro u hu
          dsimp only [plTorusDist]
          rw [hR u hu, hZ u hu, max_eq_right (hLe u hu), hInner_mk]
          ring
      · refine ⟨(BraidClosure.mkR3 a b 0, d), hMemBr, ?_⟩
        intro u hu
        dsimp only [plTorusDist]
        rw [hR u hu, hZ u hu, max_eq_left (hGe u hu), hInner_mk]
        ring
    rcases hAbs2 with h2n | h2p
    · have h2n' : ∀ u ∈ U, |u 2| = (-1 : ℝ) * u 2 := fun u hu => by rw [h2n u hu]; ring
      rcases hRad8 with hr | hr | hr | hr | hr | hr | hr | hr
      · refine hFinish 1 0 (-2) (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) (-1) (Or.inl rfl) h2n' ?_
        rcases hP 1 0 1 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · refine hFinish (-1) 0 2 (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) (-1) (Or.inl rfl) h2n' ?_
        rcases hP 1 0 (-1) 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inr fun u hu => by linarith [h u hu]
        · exact Or.inl fun u hu => by linarith [h u hu]
      · refine hFinish (-1) 0 (-2) (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) (-1) (Or.inl rfl) h2n' ?_
        rcases hP 1 0 (-1) (-2) (by simp [modelDomPlanes]) with h | h
        · exact Or.inr fun u hu => by linarith [h u hu]
        · exact Or.inl fun u hu => by linarith [h u hu]
      · refine hFinish 1 0 2 (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) (-1) (Or.inl rfl) h2n' ?_
        rcases hP 1 0 1 (-2) (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · refine hFinish 0 1 (-2) (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) (-1) (Or.inl rfl) h2n' ?_
        rcases hP 0 1 1 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · refine hFinish 0 (-1) 2 (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) (-1) (Or.inl rfl) h2n' ?_
        rcases hP 0 1 (-1) 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inr fun u hu => by linarith [h u hu]
        · exact Or.inl fun u hu => by linarith [h u hu]
      · refine hFinish 0 (-1) (-2) (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) (-1) (Or.inl rfl) h2n' ?_
        rcases hP 0 1 (-1) (-2) (by simp [modelDomPlanes]) with h | h
        · exact Or.inr fun u hu => by linarith [h u hu]
        · exact Or.inl fun u hu => by linarith [h u hu]
      · refine hFinish 0 1 2 (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) (-1) (Or.inl rfl) h2n' ?_
        rcases hP 0 1 1 (-2) (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
    · have h2p' : ∀ u ∈ U, |u 2| = (1 : ℝ) * u 2 := fun u hu => by rw [h2p u hu]; ring
      rcases hRad8 with hr | hr | hr | hr | hr | hr | hr | hr
      · refine hFinish 1 0 (-2) (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) 1 (Or.inr rfl) h2p' ?_
        rcases hP 1 0 (-1) 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · refine hFinish (-1) 0 2 (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) 1 (Or.inr rfl) h2p' ?_
        rcases hP 1 0 1 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inr fun u hu => by linarith [h u hu]
        · exact Or.inl fun u hu => by linarith [h u hu]
      · refine hFinish (-1) 0 (-2) (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) 1 (Or.inr rfl) h2p' ?_
        rcases hP 1 0 1 (-2) (by simp [modelDomPlanes]) with h | h
        · exact Or.inr fun u hu => by linarith [h u hu]
        · exact Or.inl fun u hu => by linarith [h u hu]
      · refine hFinish 1 0 2 (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) 1 (Or.inr rfl) h2p' ?_
        rcases hP 1 0 (-1) (-2) (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · refine hFinish 0 1 (-2) (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) 1 (Or.inr rfl) h2p' ?_
        rcases hP 0 1 (-1) 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]
      · refine hFinish 0 (-1) 2 (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) 1 (Or.inr rfl) h2p' ?_
        rcases hP 0 1 1 2 (by simp [modelDomPlanes]) with h | h
        · exact Or.inr fun u hu => by linarith [h u hu]
        · exact Or.inl fun u hu => by linarith [h u hu]
      · refine hFinish 0 (-1) (-2) (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) 1 (Or.inr rfl) h2p' ?_
        rcases hP 0 1 1 (-2) (by simp [modelDomPlanes]) with h | h
        · exact Or.inr fun u hu => by linarith [h u hu]
        · exact Or.inl fun u hu => by linarith [h u hu]
      · refine hFinish 0 1 2 (by simp [torusDistBranches])
          (fun u hu => by rw [hr u hu]; ring) 1 (Or.inr rfl) h2p' ?_
        rcases hP 0 1 (-1) (-2) (by simp [modelDomPlanes]) with h | h
        · exact Or.inl fun u hu => by linarith [h u hu]
        · exact Or.inr fun u hu => by linarith [h u hu]

  
  let cutoffList : List ℝ := [39 / 128, r_lo, r_lo_buf, r_hi_buf, r_hi, 57 / 128]
  let levelPlanes : ℝ → List (R3 × ℝ) := fun r_c =>
    torusDistBranches.map (fun bd => (bd.1, r_c - bd.2))
  let uPlanes : List (R3 × ℝ) :=
    modelDomPlanes ++ cutoffList.flatMap levelPlanes
  let planes_all : List (R3 × ℝ) :=
    cells_Φ.flatMap (fun H => H ++ uPlanes.map (pullbackPlane (A_of H)))

  let K₂ : List AnnTri3 := cutSurfByPlanes planes_all K
  obtain ⟨hK₂_ne_imp, hK₂_surf2, hK₂_carrier, hK₂_bdry, hK₂_chi, _hK₂_sub_tri, hK₂_sign⟩ :=
    cut_surf_by_planes_preserves_surf_and_chi planes_all K hK_surf2
  have hK₂_ne : K₂ ≠ [] := hK₂_ne_imp hK_ne
  have hK₂_conn : IsPreconnected (annSurfCarrier K₂) := by rwa [hK₂_carrier]
  have hK₂_sub : annSurfCarrier K₂ ⊆ annSubShell V_out O_sub Φ_col := by rwa [hK₂_carrier]
  have hK₂_bdry_eq : annBdryCarrier K₂ =
      (β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
      (β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}) := by
    rwa [hK₂_bdry]
  have hK₂_car_eq : annSurfCarrier K₂ = annSurfCarrier K := hK₂_carrier
  have hK₂_col_out :
      {y : R3 | y ∈ annSurfCarrier K₂ ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    rw [hK₂_car_eq]
    exact hCol_out_K
  have hK₂_col_in :
      {y : R3 | y ∈ annSurfCarrier K₂ ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} := by
    rw [hK₂_car_eq]
    exact hCol_in_K

  have hCentroid_mem : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro t
    have ha : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hb : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hd : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hab : (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 ∈ annTriSet t :=
      (convex_convexHull ℝ _) ha hb (by norm_num) (by norm_num) (by norm_num)
    have habd : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) +
        (1 / 3 : ℝ) • t.2.2 ∈ annTriSet t :=
      (convex_convexHull ℝ _) hab hd (by norm_num) (by norm_num) (by norm_num)
    have hEq : triCentroid t =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) + (1 / 3 : ℝ) • t.2.2 := by
      dsimp only [triCentroid]
      ext i
      simp
      ring
    rwa [hEq]

  have hHalfspace_convex : ∀ (w : R3) (b : ℝ), Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
    intro w b x hx y hy α β hα hβ hαβ
    change inner ℝ w (α • x + β • y) ≤ b
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc α * inner ℝ w x + β * inner ℝ w y
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]

  have hSign_at_centroid : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
      inner ℝ w (triCentroid t) ≤ b →
      ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
    rintro t w b (hLe | hGe) hCent
    · exact hLe
    · have h1 : b ≤ inner ℝ w t.1 := hGe t.1 (subset_convexHull ℝ _ (by simp))
      have h2 : b ≤ inner ℝ w t.2.1 := hGe t.2.1 (subset_convexHull ℝ _ (by simp))
      have h3 : b ≤ inner ℝ w t.2.2 := hGe t.2.2 (subset_convexHull ℝ _ (by simp))
      have hCent' : (1 / 3 : ℝ) * (inner ℝ w t.1 + inner ℝ w t.2.1 + inner ℝ w t.2.2) ≤ b := by
        simpa only [triCentroid, inner_smul_right, inner_add_right, add_assoc] using hCent
      refine convexHull_min ?_ (hHalfspace_convex w b)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> change inner ℝ w _ ≤ b <;> linarith

  have hTriCellAndUSign : ∀ t ∈ K₂,
      ∃ H₀ ∈ cells_Φ,
        Set.EqOn Φ_col (A_of H₀) (annTriSet t) ∧
        ∀ q ∈ uPlanes,
          (∀ u ∈ Φ_col '' annTriSet t, inner ℝ q.1 u ≤ q.2) ∨
          (∀ u ∈ Φ_col '' annTriSet t, q.2 ≤ inner ℝ q.1 u) := by
    intro t ht
    have hyc_W : triCentroid t ∈ V_out \ O_sub :=
      (hK₂_sub ⟨t, ht, hCentroid_mem t⟩).1
    rw [hPart_Φ.2.2] at hyc_W
    obtain ⟨H₀, hH₀_mem, hyc_H₀⟩ := hyc_W
    have hSub_H₀ : annTriSet t ⊆ polyCellSet H₀ := by
      intro y hy p hp
      have hp_all : p ∈ planes_all := by
        dsimp only [planes_all]
        exact List.mem_flatMap.mpr ⟨H₀, hH₀_mem, List.mem_append_left _ hp⟩
      exact hSign_at_centroid t p.1 p.2 (hK₂_sign t ht p hp_all) (hyc_H₀ p hp) y hy
    have hEq_t : Set.EqOn Φ_col (A_of H₀) (annTriSet t) :=
      (hA_of_eq H₀ hH₀_mem).mono hSub_H₀
    refine ⟨H₀, hH₀_mem, hEq_t, ?_⟩
    intro q hq
    have hpb_all : pullbackPlane (A_of H₀) q ∈ planes_all := by
      dsimp only [planes_all]
      exact List.mem_flatMap.mpr ⟨H₀, hH₀_mem,
        List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
    rcases hK₂_sign t ht (pullbackPlane (A_of H₀) q) hpb_all with hLe | hGe
    · left
      rintro _ ⟨y, hy, rfl⟩
      rw [hEq_t hy]
      linarith [hLe y hy, hPullback_eval (A_of H₀) q y]
    · right
      rintro _ ⟨y, hy, rfl⟩
      rw [hEq_t hy]
      linarith [hGe y hy, hPullback_eval (A_of H₀) q y]

  have hAff_Φ_K₂ : ∀ t ∈ K₂, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t) := by
    intro t ht
    obtain ⟨H₀, _, hEq_t, _⟩ := hTriCellAndUSign t ht
    exact ⟨A_of H₀, hEq_t⟩

  have hAff_r_K₂ : ∀ t ∈ K₂,
      ∃ ℓ : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) ℓ (annTriSet t) := by
    intro t ht
    obtain ⟨H₀, _, hEq_t, hUSign⟩ := hTriCellAndUSign t ht
    have hDomSign : ∀ p ∈ modelDomPlanes,
        (∀ u ∈ Φ_col '' annTriSet t, inner ℝ p.1 u ≤ p.2) ∨
        (∀ u ∈ Φ_col '' annTriSet t, p.2 ≤ inner ℝ p.1 u) :=
      fun p hp => hUSign p (List.mem_append_left _ hp)
    obtain ⟨_, bd, _, hbd_eq⟩ := hUSpaceResolve (Φ_col '' annTriSet t) hDomSign
    let ℓ : R3 →ᵃ[ℝ] ℝ :=
      ((innerSL ℝ bd.1).toLinearMap.toAffineMap).comp (A_of H₀) +
        AffineMap.const ℝ R3 bd.2
    refine ⟨ℓ, ?_⟩
    intro y hy
    change plTorusDist (Φ_col y) = ℓ y
    have h1 : plTorusDist (Φ_col y) = inner ℝ bd.1 (Φ_col y) + bd.2 :=
      hbd_eq (Φ_col y) (Set.mem_image_of_mem _ hy)
    rw [h1, hEq_t hy]
    simp [ℓ]

  have hSec_K₂ : ∀ t ∈ K₂,
      ((∀ y ∈ annTriSet t, (Φ_col y) 0 ≤ 2) ∨ (∀ y ∈ annTriSet t, 2 ≤ (Φ_col y) 0)) ∧
      ((∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ 0) ∨ (∀ y ∈ annTriSet t, 0 ≤ (Φ_col y) 2)) ∧
      ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
        (∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
      ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ -(Φ_col y) 2) ∨
        (∀ y ∈ annTriSet t, -(Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) := by
    intro t ht
    obtain ⟨_, _, _, hUSign⟩ := hTriCellAndUSign t ht
    have hDomSign : ∀ p ∈ modelDomPlanes,
        (∀ u ∈ Φ_col '' annTriSet t, inner ℝ p.1 u ≤ p.2) ∨
        (∀ u ∈ Φ_col '' annTriSet t, p.2 ≤ inner ℝ p.1 u) :=
      fun p hp => hUSign p (List.mem_append_left _ hp)
    obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := hUSpaceResolve (Φ_col '' annTriSet t) hDomSign
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl fun y hy => h _ (Set.mem_image_of_mem _ hy)
      · exact Or.inr fun y hy => h _ (Set.mem_image_of_mem _ hy)
    · rcases h2 with h | h
      · exact Or.inl fun y hy => h _ (Set.mem_image_of_mem _ hy)
      · exact Or.inr fun y hy => h _ (Set.mem_image_of_mem _ hy)
    · rcases h3 with h | h
      · exact Or.inl fun y hy => h _ (Set.mem_image_of_mem _ hy)
      · exact Or.inr fun y hy => h _ (Set.mem_image_of_mem _ hy)
    · rcases h4 with h | h
      · exact Or.inl fun y hy => h _ (Set.mem_image_of_mem _ hy)
      · exact Or.inr fun y hy => h _ (Set.mem_image_of_mem _ hy)

  have hCut_all : ∀ t ∈ K₂, ∀ r_c ∈ cutoffList,
      (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_c) ∨
      (∀ y ∈ annTriSet t, r_c ≤ plTorusDist (Φ_col y)) := by
    intro t ht r_c hrc
    obtain ⟨_, _, _, hUSign⟩ := hTriCellAndUSign t ht
    have hDomSign : ∀ p ∈ modelDomPlanes,
        (∀ u ∈ Φ_col '' annTriSet t, inner ℝ p.1 u ≤ p.2) ∨
        (∀ u ∈ Φ_col '' annTriSet t, p.2 ≤ inner ℝ p.1 u) :=
      fun p hp => hUSign p (List.mem_append_left _ hp)
    obtain ⟨_, bd, hbd_mem, hbd_eq⟩ := hUSpaceResolve (Φ_col '' annTriSet t) hDomSign
    have hLev_mem : (bd.1, r_c - bd.2) ∈ uPlanes := by
      dsimp only [uPlanes]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r_c, hrc, ?_⟩)
      exact List.mem_map.mpr ⟨bd, hbd_mem, rfl⟩
    rcases hUSign (bd.1, r_c - bd.2) hLev_mem with hLe | hGe
    · left
      intro y hy
      have hu := Set.mem_image_of_mem Φ_col hy
      linarith [hbd_eq (Φ_col y) hu, hLe (Φ_col y) hu]
    · right
      intro y hy
      have hu := Set.mem_image_of_mem Φ_col hy
      linarith [hbd_eq (Φ_col y) hu, hGe (Φ_col y) hu]

  
  have hCut_core : ∀ t ∈ K₂,
      ∀ r_c ∈ ([39 / 128, 39 / 128 + (3 / 4) * δ_col, 57 / 128 - (3 / 4) * δ_col, 57 / 128] : List ℝ),
        (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_c) ∨
        (∀ y ∈ annTriSet t, r_c ≤ plTorusDist (Φ_col y)) := by
    intro t ht r_c hrc
    refine hCut_all t ht r_c ?_
    simp only [cutoffList, r_lo_buf, r_hi_buf, List.mem_cons, List.not_mem_nil, or_false] at hrc ⊢
    rcases hrc with rfl | rfl | rfl | rfl <;> simp

  obtain ⟨K_core, T_core_in, T_core_out,
      hNe_core, hSurf2_core, hConn_core, hCarrier_core_K₂, hBdry_core,
      hSurf2_Tcore_in, hCarrier_Tcore_in, hBdry_Tcore_in,
      hSurf2_Tcore_out, hCarrier_Tcore_out, hBdry_Tcore_out,
      hChi_split_core⟩ :=
    two_sided_collar_slice_subsurf_and_caps V_out O_sub β_out β_in Φ_col
      c δ_col (39 / 128) (57 / 128) K₂
      hc hδ_pos hδ_le le_rfl (by linarith) (by linarith) le_rfl
      hK₂_ne hK₂_surf2 hK₂_conn hK₂_sub hK₂_bdry_eq hK₂_col_out hK₂_col_in
      hOri_βout.1 hMaps_βout hOri_βin.1 hMaps_βin hDisj_β
      hCont_Φcol hMaps_Φcol hInv_βout hInv_βin
      hAff_Φ_K₂ hAff_r_K₂ hSec_K₂ hCut_core

  have hChi_Tcore_in : annNegTwoChi T_core_in = 0 :=
    planar_square_frame_tri_surf_zero_chi c (19 / 64) (39 / 128) T_core_in
      (by norm_num) (by norm_num) hSurf2_Tcore_in hCarrier_Tcore_in hBdry_Tcore_in
  have hChi_Tcore_out : annNegTwoChi T_core_out = 0 :=
    planar_square_frame_tri_surf_zero_chi c (57 / 128) (29 / 64) T_core_out
      (by norm_num) (by norm_num) hSurf2_Tcore_out hCarrier_Tcore_out hBdry_Tcore_out
  have hChi_core : annNegTwoChi K_core = annNegTwoChi K := by
    linarith [hChi_split_core, hChi_Tcore_in, hChi_Tcore_out, hK₂_chi]
  have hCarrier_core : annSurfCarrier K_core =
      {y : R3 | y ∈ annSurfCarrier K ∧
        39 / 128 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 57 / 128} := by
    rw [hCarrier_core_K₂, hK₂_car_eq]

  have hCut_trim : ∀ t ∈ K₂,
      ∀ r_c ∈ ([r_lo, 39 / 128 + (3 / 4) * δ_col, 57 / 128 - (3 / 4) * δ_col, r_hi] : List ℝ),
        (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_c) ∨
        (∀ y ∈ annTriSet t, r_c ≤ plTorusDist (Φ_col y)) := by
    intro t ht r_c hrc
    refine hCut_all t ht r_c ?_
    simp only [cutoffList, r_lo_buf, r_hi_buf, List.mem_cons, List.not_mem_nil, or_false] at hrc ⊢
    rcases hrc with rfl | rfl | rfl | rfl <;> simp

  obtain ⟨K_trim, T_trim_in, T_trim_out,
      hNe_trim, hSurf2_trim, hConn_trim, hCarrier_trim_K₂, hBdry_trim,
      hSurf2_Ttrim_in, hCarrier_Ttrim_in, hBdry_Ttrim_in,
      hSurf2_Ttrim_out, hCarrier_Ttrim_out, hBdry_Ttrim_out,
      hChi_split_trim⟩ :=
    two_sided_collar_slice_subsurf_and_caps V_out O_sub β_out β_in Φ_col
      c δ_col r_lo r_hi K₂
      hc hδ_pos hδ_le (by dsimp [r_lo]; linarith) le_rfl le_rfl (by dsimp [r_hi]; linarith)
      hK₂_ne hK₂_surf2 hK₂_conn hK₂_sub hK₂_bdry_eq hK₂_col_out hK₂_col_in
      hOri_βout.1 hMaps_βout hOri_βin.1 hMaps_βin hDisj_β
      hCont_Φcol hMaps_Φcol hInv_βout hInv_βin
      hAff_Φ_K₂ hAff_r_K₂ hSec_K₂ hCut_trim

  have hChi_Ttrim_in : annNegTwoChi T_trim_in = 0 :=
    planar_square_frame_tri_surf_zero_chi c (19 / 64) r_lo T_trim_in
      (by norm_num) (by dsimp [r_lo]; linarith) hSurf2_Ttrim_in hCarrier_Ttrim_in hBdry_Ttrim_in
  have hChi_Ttrim_out : annNegTwoChi T_trim_out = 0 :=
    planar_square_frame_tri_surf_zero_chi c r_hi (29 / 64) T_trim_out
      (by dsimp [r_hi]; linarith) (by dsimp [r_hi]; linarith)
      hSurf2_Ttrim_out hCarrier_Ttrim_out hBdry_Ttrim_out
  have hChi_trim : annNegTwoChi K_trim = annNegTwoChi K := by
    linarith [hChi_split_trim, hChi_Ttrim_in, hChi_Ttrim_out, hK₂_chi]
  have hCarrier_trim : annSurfCarrier K_trim =
      {y : R3 | y ∈ annSurfCarrier K ∧
        r_lo ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_hi} := by
    rw [hCarrier_trim_K₂, hK₂_car_eq]

  have hSub_trim : annSurfCarrier K_trim ⊆ annSurfCoreInt Φ_col K := by
    intro y hy
    rw [hCarrier_trim] at hy
    exact ⟨hy.1, by dsimp [r_lo] at hy; linarith [hy.2.1],
      by dsimp [r_hi] at hy; linarith [hy.2.2]⟩

  have hBdryNe_trim : annBdryEdges K_trim ≠ [] := by
    intro hEmpty
    let u_hi : R3 := BraidClosure.mkR3 (2 + r_hi) c r_hi
    have hr_hi_pos : 0 < r_hi := by dsimp [r_hi]; linarith
    have hu_hi_mem : u_hi ∈ {u : R3 | u ∈ plTorusBdry r_hi ∧ 0 ≤ u 0 ∧ u 1 = c} := by
      have hu0 : u_hi 0 = 2 + r_hi := rfl
      have hu1 : u_hi 1 = c := rfl
      have hu2 : u_hi 2 = r_hi := rfl
      have hmax01 : max (|u_hi 0|) (|u_hi 1|) = 2 + r_hi := by
        rw [hu0, hu1, abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
      refine ⟨?_, by rw [hu0]; linarith, hu1⟩
      change max (|max (|u_hi 0|) (|u_hi 1|) - 2|) (|u_hi 2|) = r_hi
      rw [hmax01, hu2, show 2 + r_hi - 2 = r_hi by ring, abs_of_pos hr_hi_pos, max_self]
    have hInBdry : β_out u_hi ∈ annBdryCarrier K_trim := by
      rw [hBdry_trim]
      exact Or.inl (Set.mem_image_of_mem _ hu_hi_mem)
    dsimp only [annBdryCarrier] at hInBdry
    rw [hEmpty] at hInBdry
    rcases hInBdry with ⟨_, hMemNil, _⟩
    exact List.not_mem_nil hMemNil

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  have hCont_sliceClamp : ∀ r_tgt : ℝ, Continuous (sliceClamp r_tgt c) := by
    intro r_tgt
    have hCont_r : Continuous (fun u : R3 => max (plTorusDist u) (1 / 4)) :=
      hCont_dist.max continuous_const
    have hNe_r : ∀ u : R3, max (plTorusDist u) (1 / 4) ≠ 0 :=
      fun u => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hCont_lam : Continuous (fun u : R3 => r_tgt / max (plTorusDist u) (1 / 4)) :=
      continuous_const.div hCont_r hNe_r
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [sliceClamp, BraidClosure.mkR3]
    · exact continuous_const.add (hCont_lam.mul ((hCont_coord 0).sub continuous_const))
    · exact continuous_const
    · exact hCont_lam.mul (hCont_coord 2)

  have hSliceClamp_props : ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
        0 ≤ u 0 → u 1 = c →
        0 ≤ (sliceClamp r_tgt c u) 0 ∧
        (sliceClamp r_tgt c u) 1 = c ∧
        plTorusDist (sliceClamp r_tgt c u) = r_tgt ∧
        (plTorusDist u = r_tgt → sliceClamp r_tgt c u = u) := by
    intro r_tgt ⟨hr_lo_t, hr_hi_t⟩ u ⟨hu_lo, hu_hi⟩ hu0 hu1
    have hM_sub : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu_hi
    have hM_lo : 3 / 2 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hM_sub).1]
    have hu1_lt : |u 1| < 1 / 64 := by rw [hu1]; exact hc_abs
    have hmax_u0 : max (|u 0|) (|u 1|) = u 0 := by
      rcases max_choice (|u 0|) (|u 1|) with h | h
      · rw [h, abs_of_nonneg hu0]
      · exfalso; linarith
    have hdist_u : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      dsimp only [plTorusDist]
      rw [hmax_u0]
    have hr_pos : 0 < plTorusDist u := by linarith
    have hr_ne : plTorusDist u ≠ 0 := ne_of_gt hr_pos
    have hr_safe : max (plTorusDist u) (1 / 4) = plTorusDist u := max_eq_left hu_lo
    let lam : ℝ := r_tgt / plTorusDist u
    have hlam_pos : 0 < lam := div_pos (by linarith) hr_pos
    have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
    have hw0 : (sliceClamp r_tgt c u) 0 = 2 + lam * (u 0 - 2) := by
      dsimp only [sliceClamp, lam]
      rw [hr_safe]
      rfl
    have hw1 : (sliceClamp r_tgt c u) 1 = c := rfl
    have hw2 : (sliceClamp r_tgt c u) 2 = lam * u 2 := by
      dsimp only [sliceClamp, lam]
      rw [hr_safe]
      rfl
    have hw_dist_raw : max (|(sliceClamp r_tgt c u) 0 - 2|) (|(sliceClamp r_tgt c u) 2|) = r_tgt := by
      rw [hw0, hw2, show 2 + lam * (u 0 - 2) - 2 = lam * (u 0 - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
        ← mul_max_of_nonneg _ _ hlam_nonneg, ← hdist_u]
      dsimp only [lam]
      exact div_mul_cancel₀ _ hr_ne
    have hw0_sub : |(sliceClamp r_tgt c u) 0 - 2| ≤ r_tgt := by
      linarith [le_max_left (|(sliceClamp r_tgt c u) 0 - 2|) (|(sliceClamp r_tgt c u) 2|)]
    have hw0_lo : 3 / 2 ≤ (sliceClamp r_tgt c u) 0 := by
      linarith [(abs_le.mp hw0_sub).1]
    have hw0_nonneg : 0 ≤ (sliceClamp r_tgt c u) 0 := by linarith
    have hmax_w0 : max (|(sliceClamp r_tgt c u) 0|) (|(sliceClamp r_tgt c u) 1|) =
        (sliceClamp r_tgt c u) 0 := by
      rw [abs_of_nonneg hw0_nonneg, hw1]
      exact max_eq_left (by linarith [le_of_lt hc_abs])
    refine ⟨hw0_nonneg, hw1, ?_, ?_⟩
    · dsimp only [plTorusDist]
      rw [hmax_w0]
      exact hw_dist_raw
    · intro hEq_r
      have hlam1 : lam = 1 := by
        dsimp only [lam]
        rw [← hEq_r, div_self hr_ne]
      ext i
      fin_cases i
      · change (sliceClamp r_tgt c u) 0 = u 0
        rw [hw0, hlam1]
        ring
      · change (sliceClamp r_tgt c u) 1 = u 1
        rw [hw1, hu1]
      · change (sliceClamp r_tgt c u) 2 = u 2
        rw [hw2, hlam1, one_mul]

  have hClosed_carrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
        have hEmpty : annSurfCarrier [] = ∅ := by
          ext y
          simp [annSurfCarrier]
        rw [hEmpty]
        exact isClosed_empty
    | cons t ts ih =>
        have hUnion : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y
          simp [annSurfCarrier]
        rw [hUnion]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
        exact ((hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed).union ih

  let ρ_trim : R3 → R3 := fun y =>
    if r_hi < plTorusDist (Φ_col y) then
      β_out (sliceClamp r_hi c (Φ_col y))
    else if plTorusDist (Φ_col y) < r_lo then
      β_in (sliceClamp r_lo c (Φ_col y))
    else
      y

  let X : Set R3 := annSurfCarrier K
  let X_mid : Set R3 := {y : R3 | y ∈ X ∧ r_lo ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_hi}
  let X_out : Set R3 := {y : R3 | y ∈ X ∧ r_hi ≤ plTorusDist (Φ_col y)}
  let X_in : Set R3 := {y : R3 | y ∈ X ∧ plTorusDist (Φ_col y) ≤ r_lo}

  have hX_sub_W : X ⊆ V_out \ O_sub := fun _ hy => (hK_sub hy).1
  have hClosed_X : IsClosed X := hClosed_carrier K
  have hCont_rΦ_X : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) X :=
    hCont_dist.comp_continuousOn (hCont_Φcol.mono hX_sub_W)

  have hClosed_Xmid : IsClosed X_mid := by
    have hEq : X_mid = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r_lo r_hi := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Icc
  have hClosed_Xout : IsClosed X_out := by
    have hEq : X_out = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ici r_hi := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Ici
  have hClosed_Xin : IsClosed X_in := by
    have hEq : X_in = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Iic r_lo := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Iic

  have hX_union : X = (X_mid ∪ X_out) ∪ X_in := by
    ext y
    constructor
    · intro hy
      rcases le_total r_hi (plTorusDist (Φ_col y)) with h_hi | h_hi
      · exact Or.inl (Or.inr ⟨hy, h_hi⟩)
      · rcases le_total (plTorusDist (Φ_col y)) r_lo with h_lo | h_lo
        · exact Or.inr ⟨hy, h_lo⟩
        · exact Or.inl (Or.inl ⟨hy, h_lo, h_hi⟩)
    · rintro ((hmid | hout) | hin)
      · exact hmid.1
      · exact hout.1
      · exact hin.1

  have hXout_collar : ∀ y ∈ X_out,
      Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) ∧
      0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c ∧ β_out (Φ_col y) = y := by
    rintro y ⟨hyX, hy_hi⟩
    have hy_col : y ∈ {z : R3 | z ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} :=
      ⟨hyX, by dsimp [r_hi] at hy_hi; linarith⟩
    rw [hCol_out_K] at hy_col
    rcases hy_col with ⟨u, ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩, rfl⟩
    have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
    rw [hInv_βout u hu_sh]
    exact ⟨⟨by linarith, by linarith⟩, hu0, hu1, rfl⟩

  have hXin_collar : ∀ y ∈ X_in,
      Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) ∧
      0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c ∧ β_in (Φ_col y) = y := by
    rintro y ⟨hyX, hy_lo⟩
    have hy_col : y ∈ {z : R3 | z ∈ annSurfCarrier K ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} :=
      ⟨hyX, by dsimp [r_lo] at hy_lo; linarith⟩
    rw [hCol_in_K] at hy_col
    rcases hy_col with ⟨v, ⟨⟨hv_lo, hv_hi⟩, hv0, hv1⟩, rfl⟩
    have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
    rw [hInv_βin v hv_sh]
    exact ⟨⟨by linarith, by linarith⟩, hv0, hv1, rfl⟩

  have hr_hi_Icc : r_hi ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
    ⟨by dsimp [r_hi]; linarith, by dsimp [r_hi]; linarith⟩
  have hr_lo_Icc : r_lo ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
    ⟨by dsimp [r_lo]; linarith, by dsimp [r_lo]; linarith⟩

  have hEqOn_ρ_mid : Set.EqOn ρ_trim (fun y => y) X_mid := by
    rintro y ⟨_, hlo, hhi⟩
    have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := not_lt.mpr hhi
    have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := not_lt.mpr hlo
    dsimp only [ρ_trim]
    simp only [hn1, hn2, ↓reduceIte]

  have hId_ρ : ∀ y ∈ annSurfCarrier K_trim, ρ_trim y = y := by
    intro y hy
    rw [hCarrier_trim] at hy
    exact hEqOn_ρ_mid hy

  have hEqOn_ρ_out : Set.EqOn ρ_trim (fun y => β_out (sliceClamp r_hi c (Φ_col y))) X_out := by
    intro y hy
    obtain ⟨hu_sh, hu0, hu1, hβ_id⟩ := hXout_collar y hy
    rcases lt_or_eq_of_le hy.2 with hgt | heq
    · dsimp only [ρ_trim]
      simp only [hgt, ↓reduceIte]
    · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := by
        dsimp [r_lo, r_hi] at heq ⊢
        linarith
      dsimp only [ρ_trim]
      simp only [hn1, hn2, ↓reduceIte]
      have hsc_id := (hSliceClamp_props r_hi hr_hi_Icc (Φ_col y) hu_sh hu0 hu1).2.2.2 heq.symm
      rw [hsc_id, hβ_id]

  have hEqOn_ρ_in : Set.EqOn ρ_trim (fun y => β_in (sliceClamp r_lo c (Φ_col y))) X_in := by
    intro y hy
    obtain ⟨hv_sh, hv0, hv1, hβ_id⟩ := hXin_collar y hy
    rcases lt_or_eq_of_le hy.2 with hlt | heq
    · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by
        dsimp [r_lo, r_hi] at hlt ⊢
        linarith
      dsimp only [ρ_trim]
      simp only [hn1, hlt, ↓reduceIte]
    · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by
        dsimp [r_lo, r_hi] at heq ⊢
        linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := by linarith
      dsimp only [ρ_trim]
      simp only [hn1, hn2, ↓reduceIte]
      have hsc_id := (hSliceClamp_props r_lo hr_lo_Icc (Φ_col y) hv_sh hv0 hv1).2.2.2 heq
      rw [hsc_id, hβ_id]

  have hMaps_sc_out : Set.MapsTo (fun y => sliceClamp r_hi c (Φ_col y))
      X_out (plTorusShell (7 / 16) (1 / 2)) := by
    intro y hy
    obtain ⟨hu_sh, hu0, hu1, _⟩ := hXout_collar y hy
    have hd := (hSliceClamp_props r_hi hr_hi_Icc (Φ_col y) hu_sh hu0 hu1).2.2.1
    exact ⟨by dsimp [r_hi] at hd; linarith, by dsimp [r_hi] at hd; linarith⟩

  have hMaps_sc_in : Set.MapsTo (fun y => sliceClamp r_lo c (Φ_col y))
      X_in (plTorusShell (1 / 4) (5 / 16)) := by
    intro y hy
    obtain ⟨hv_sh, hv0, hv1, _⟩ := hXin_collar y hy
    have hd := (hSliceClamp_props r_lo hr_lo_Icc (Φ_col y) hv_sh hv0 hv1).2.2.1
    exact ⟨by dsimp [r_lo] at hd; linarith, by dsimp [r_lo] at hd; linarith⟩

  have hCont_ρ_X : ContinuousOn ρ_trim X := by
    have hCont_mid : ContinuousOn ρ_trim X_mid :=
      continuousOn_id.congr hEqOn_ρ_mid
    have hCont_out : ContinuousOn ρ_trim X_out :=
      (hOri_βout.1.comp
        ((hCont_sliceClamp r_hi).comp_continuousOn
          (hCont_Φcol.mono (fun _ hy => hX_sub_W hy.1)))
        hMaps_sc_out).congr hEqOn_ρ_out
    have hCont_in : ContinuousOn ρ_trim X_in :=
      (hOri_βin.1.comp
        ((hCont_sliceClamp r_lo).comp_continuousOn
          (hCont_Φcol.mono (fun _ hy => hX_sub_W hy.1)))
        hMaps_sc_in).congr hEqOn_ρ_in
    rw [hX_union]
    exact (hCont_mid.union_of_isClosed hCont_out hClosed_Xmid hClosed_Xout).union_of_isClosed
      hCont_in (hClosed_Xmid.union hClosed_Xout) hClosed_Xin

  have hMaps_ρ_X : Set.MapsTo ρ_trim X (annSurfCarrier K_trim) := by
    intro y hy
    rw [hX_union] at hy
    rw [hCarrier_trim]
    rcases hy with (hmid | hout) | hin
    · rw [hEqOn_ρ_mid hmid]
      exact hmid
    · rw [hEqOn_ρ_out hout]
      obtain ⟨hu_sh, hu0, hu1, _⟩ := hXout_collar y hout
      obtain ⟨hw0, hw1, hw_dist, _⟩ := hSliceClamp_props r_hi hr_hi_Icc (Φ_col y) hu_sh hu0 hu1
      let w := sliceClamp r_hi c (Φ_col y)
      have hw_col : β_out w ∈ {z : R3 | z ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} := by
        rw [hCol_out_K]
        exact ⟨w, ⟨⟨by dsimp [r_hi] at hw_dist; linarith, by dsimp [r_hi] at hw_dist; linarith⟩, hw0, hw1⟩, rfl⟩
      have hw_sh : w ∈ plTorusShell (7 / 16) (1 / 2) := hMaps_sc_out hout
      refine ⟨hw_col.1, ?_, ?_⟩
      · rw [hInv_βout w hw_sh, hw_dist]
        dsimp [r_lo, r_hi]
        linarith
      · rw [hInv_βout w hw_sh, hw_dist]
    · rw [hEqOn_ρ_in hin]
      obtain ⟨hv_sh, hv0, hv1, _⟩ := hXin_collar y hin
      obtain ⟨hw0, hw1, hw_dist, _⟩ := hSliceClamp_props r_lo hr_lo_Icc (Φ_col y) hv_sh hv0 hv1
      let w := sliceClamp r_lo c (Φ_col y)
      have hw_col : β_in w ∈ {z : R3 | z ∈ annSurfCarrier K ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} := by
        rw [hCol_in_K]
        exact ⟨w, ⟨⟨by dsimp [r_lo] at hw_dist; linarith, by dsimp [r_lo] at hw_dist; linarith⟩, hw0, hw1⟩, rfl⟩
      have hw_sh : w ∈ plTorusShell (1 / 4) (5 / 16) := hMaps_sc_in hin
      refine ⟨hw_col.1, ?_, ?_⟩
      · rw [hInv_βin w hw_sh, hw_dist]
      · rw [hInv_βin w hw_sh, hw_dist]
        dsimp [r_lo, r_hi]
        linarith

  have hCoreInt_sub_X : annSurfCoreInt Φ_col K ⊆ X := fun _ hy => hy.1
  have hCont_ρ : ContinuousOn ρ_trim (annSurfCoreInt Φ_col K) :=
    hCont_ρ_X.mono hCoreInt_sub_X
  have hMaps_ρ : Set.MapsTo ρ_trim (annSurfCoreInt Φ_col K) (annSurfCarrier K_trim) :=
    hMaps_ρ_X.mono_left hCoreInt_sub_X

  
  have hCut_prop : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      IsOrientedTriSurf2 (cutSurfByPlanes planes S) ∧
      annSurfCarrier (cutSurfByPlanes planes S) = annSurfCarrier S ∧
      ∀ t' ∈ cutSurfByPlanes planes S, ∀ p ∈ planes,
        (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y) := by
    intro planes S hS
    obtain ⟨_, hSurf2', hCar', _, _, _, hSign'⟩ :=
      cut_surf_by_planes_preserves_surf_and_chi planes S hS
    exact ⟨hSurf2', hCar', hSign'⟩

  have hPA_βin : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (5 / 16)) β_in := by
    obtain ⟨hCont_in, cells_in, hPart_in, hAff_in⟩ := hOri_βin
    refine ⟨hCont_in, cells_in, hPart_in, fun H hH => ?_⟩
    obtain ⟨A, _, hEq⟩ := hAff_in H hH
    exact ⟨A, hEq⟩

  have hPA_βout : IsPiecewiseAffineMapOn (plTorusShell (7 / 16) (1 / 2)) β_out := by
    obtain ⟨hCont_out, cells_out, hPart_out, hAff_out⟩ := hOri_βout
    refine ⟨hCont_out, cells_out, hPart_out, fun H hH => ?_⟩
    obtain ⟨A, _, hEq⟩ := hAff_out H hH
    exact ⟨A, hEq⟩

  obtain ⟨domTris_in, hPA_dom_in⟩ :=
    collar_model_zone_pa_tri_surf hCut_prop (1 / 4) (5 / 16) (19 / 64) (39 / 128) c β_in
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hc hPA_βin

  obtain ⟨domTris_out, hPA_dom_out⟩ :=
    collar_model_zone_pa_tri_surf hCut_prop (7 / 16) (1 / 2) (57 / 128) (29 / 64) c β_out
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hc hPA_βout

  have hZone_in_eq : annModelZone (19 / 64) (39 / 128) = annModelIn := by
    ext v
    simp only [annModelZone, annModelIn, annModelMid, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hSh, h19, h39, hv1⟩
      exact ⟨⟨hSh, h19, by linarith, hv1⟩, h39⟩
    · rintro ⟨⟨hSh, h19, _, hv1⟩, h39⟩
      exact ⟨hSh, h19, h39, hv1⟩

  have hZone_out_eq : annModelZone (57 / 128) (29 / 64) = annModelOut := by
    ext u
    simp only [annModelZone, annModelOut, annModelMid, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hSh, h57, h29, hu1⟩
      exact ⟨⟨hSh, by linarith, h29, hu1⟩, h57⟩
    · rintro ⟨⟨hSh, _, h29, hu1⟩, h57⟩
      exact ⟨hSh, h57, h29, hu1⟩

  rw [hZone_in_eq] at hPA_dom_in
  rw [hZone_out_eq] at hPA_dom_out

  exact ⟨K_trim, K_core, domTris_in, domTris_out, ρ_trim,
    hNe_trim, hSurf2_trim, hBdryNe_trim, hConn_trim, hSub_trim, hChi_trim,
    hCont_ρ, hMaps_ρ, hId_ρ,
    hNe_core, hSurf2_core, hConn_core, hChi_core, hCarrier_core, hBdry_core,
    hPA_dom_in, hPA_dom_out⟩

