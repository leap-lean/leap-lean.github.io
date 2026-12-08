import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part83
import Submission.ConwayDiagram.SharedPL.Part99

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slab_clamped_pa_regular_slice_manifold (_hPAOpen : PAOpenAndSubPartitionProp)
    (_hTK : PAOrientedToolkitProp)
    (hLat : scddGlobalPALatticeSpec)
    (hRestr : ∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
      IsPolyCellPartition X cells_X → X ⊆ Y →
      IsPiecewiseAffineMapOn Y F → IsPiecewiseAffineMapOn X F)
    (hMcShane : ∀ (W : Set R3) (Φ : R3 → R3) (ε : ℝ),
      IsCompact W → ContinuousOn Φ W → 0 < ε →
      ∃ ψ₀ ψ₁ ψ₂ : R3 → ℝ,
        IsGlobalPA ψ₀ ∧ IsGlobalPA ψ₁ ∧ IsGlobalPA ψ₂ ∧
        ∀ y ∈ W, ∀ i : Fin 3,
          |(BraidClosure.mkR3 (ψ₀ y) (ψ₁ y) (ψ₂ y)) i - Φ y i| < ε)
    (hFarkas :
      (∀ (X : Set R3) (b : R3 → R3),
        IsCompact X → IsPiecewiseAffineMapOn X b → Set.InjOn b X →
        ∃ b_inv : R3 → R3,
          IsPiecewiseAffineMapOn (b '' X) b_inv ∧
          (∀ u ∈ X, b_inv (b u) = u) ∧
          (∀ y ∈ b '' X, b (b_inv y) = y)) ∧
      (∀ (K : Set R3) (F : R3 → R3),
        IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
        ∃ (cells_b : List PolyCell3) (M_pen : ℝ) (w : Fin 3 → PolyCell3 → R3)
          (c : Fin 3 → PolyCell3 → ℝ),
          cells_b ≠ [] ∧
          0 ≤ M_pen ∧
          K = {x : R3 | ∃ H ∈ cells_b, x ∈ polyCellSet H} ∧
          ∀ i : Fin 3, ∀ y ∈ K,
            (∀ H ∈ cells_b, F y i ≤ inner ℝ (w i H) y + c i H + M_pen * cellDist H y) ∧
            (∃ H₀ ∈ cells_b, cellDist H₀ y = 0 ∧ F y i = inner ℝ (w i H₀) y + c i H₀)))
    (hArr : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f f_inv : R3 → R3)
    (hCont_f : Continuous f) (hCont_finv : Continuous f_inv)
    (hLeft_f : ∀ x : R3, f_inv (f x) = x)
    (hRight_f : ∀ y : R3, f (f_inv y) = y)
    (hPA_f : IsPiecewiseAffineMapOn (twoHandleRimCollar η 1) f) :
    ∃ (M : Set R3) (cells_M : List PolyCell3),
      IsSCDDRegularSliceManifold η f f_inv M cells_M :=
by
  classical
  have hη_pos : 0 < η := hη.1
  have hη_hi : η < 1 / 2 := hη.2
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hFin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hFin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hFin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hNormSq : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hCoordLeNorm : ∀ (x : R3) (i : Fin 3), |x i| ≤ ‖x‖ :=
    fun x i => by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hNormLeTwoSup : ∀ (x : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |x i| ≤ B) → ‖x‖ ≤ 2 * B := by
    intro x B hB hx
    have hsq : ∀ i : Fin 3, x i ^ 2 ≤ B ^ 2 := fun i => by
      rcases abs_le.mp (hx i) with ⟨h1, h2⟩
      nlinarith
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
    nlinarith [hNormSq x, norm_nonneg x]
  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContInner : ∀ v z : R3, Continuous (fun y : R3 => inner ℝ v (y - z)) :=
    fun v z => continuous_const.inner (continuous_id.sub continuous_const)
  have hContMkR3 : ∀ (g₀ g₁ g₂ : R3 → ℝ),
      Continuous g₀ → Continuous g₁ → Continuous g₂ →
      Continuous (fun a => BraidClosure.mkR3 (g₀ a) (g₁ a) (g₂ a)) := by
    intro g₀ g₁ g₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hAffAdd : ∀ (A : R3 →ᵃ[ℝ] R3) (p w : R3), A (p + w) = A.linear w + A p := by
    intro A p w
    have h := A.map_vadd p w
    simpa only [vadd_eq_add, add_comm w p] using h
  have hPA0 : IsGlobalPA (fun _ : R3 => (0 : ℝ)) := by
    simpa only [inner_zero_left, add_zero] using hLat.1 0 0
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hContCoord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hContCoord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M_b : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M_b))
      (hClosedCube B) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNormLeTwoSup x M_b (le_max_right B 0) fun i => le_trans (hx i) (le_max_left B 0)
  have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X F → Set.EqOn G F X → IsPiecewiseAffineMapOn X G := by
    rintro X F G ⟨hContF, cells, hPart, hAff⟩ hEq
    refine ⟨hContF.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hAF⟩ := hAff H hH
    have hSub : polyCellSet H ⊆ X := fun x hx => by
      rw [hPart.2.2]; exact ⟨H, hH, hx⟩
    exact ⟨A, (hEq.mono hSub).trans hAF⟩
  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, closedBox3, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      hInner, hMk0, hMk1, hMk2]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> exact ⟨by linarith, by linarith⟩
    · intro hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, {x : R3 | a i < x i ∧ x i < b i} := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hContCoord i)).inter (isOpen_lt (hContCoord i) continuous_const)
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    have hSub : openBox3 a b ⊆ interior (closedBox3 a b) :=
      interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    have hSup : interior (closedBox3 a b) ⊆ openBox3 a b := by
      intro x hx i
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
      have hv_norm : ‖v‖ < ε := by
        have hv_le : ‖v‖ ≤ 2 * (ε / 4) := hNormLeTwoSup v (ε / 4) (by linarith) fun j => by
          change |if j = i then ε / 4 else 0| ≤ ε / 4
          split_ifs
          · rw [abs_of_pos (by linarith)]
          · rw [abs_zero]; linarith
        linarith
      have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
      have hp := hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm) i
      have hm := hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm) i
      have hp_eq : (x + v) i = x i + ε / 4 := by change x i + v i = _; rw [hvi]
      have hm_eq : (x - v) i = x i - ε / 4 := by change x i - v i = _; rw [hvi]
      rw [hp_eq] at hp; rw [hm_eq] at hm
      exact ⟨by linarith [hm.1], by linarith [hp.2]⟩
    refine ⟨Set.Subset.antisymm hSup hSub,
      ⟨BraidClosure.mkR3 ((a 0 + b 0) / 2) ((a 1 + b 1) / 2) ((a 2 + b 2) / 2), fun i => ?_⟩⟩
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] <;>
      [exact ⟨by linarith [hab 0], by linarith [hab 0]⟩;
       exact ⟨by linarith [hab 1], by linarith [hab 1]⟩;
       exact ⟨by linarith [hab 2], by linarith [hab 2]⟩]
  have hBoxListPart : ∀ {ι : Type} (L : List ι) (lo hi : ι → R3),
      L.Nodup →
      (∀ k ∈ L, ∀ i : Fin 3, lo k i < hi k i) →
      (∀ k₁ ∈ L, ∀ k₂ ∈ L, k₁ ≠ k₂ →
        Disjoint (openBox3 (lo k₁) (hi k₁)) (openBox3 (lo k₂) (hi k₂))) →
      IsPolyCellPartition {x : R3 | ∃ k ∈ L, x ∈ closedBox3 (lo k) (hi k)}
        (L.map fun k => boxPolyCell (lo k) (hi k)) := by
    intro ι L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨k, hk, rfl⟩
      rw [hBoxCellSet, (hIntBox (lo k) (hi k) (hLt k hk)).1]
      exact (hIntBox (lo k) (hi k) (hLt k hk)).2
    · intro i j hij
      have hi_lt : i.val < L.length := by simpa using i.isLt
      have hj_lt : j.val < L.length := by simpa using j.isLt
      have hne_k : L[i.val]'hi_lt ≠ L[j.val]'hj_lt := fun hEq =>
        hij (Fin.ext (hNodup.getElem_inj_iff.mp hEq))
      have hgi : (L.map fun k => boxPolyCell (lo k) (hi k))[i] = boxPolyCell (lo (L[i.val]'hi_lt)) (hi (L[i.val]'hi_lt)) := by
        simp
      have hgj : (L.map fun k => boxPolyCell (lo k) (hi k))[j] = boxPolyCell (lo (L[j.val]'hj_lt)) (hi (L[j.val]'hj_lt)) := by
        simp
      rw [hgi, hgj, hBoxCellSet, hBoxCellSet,
          (hIntBox _ _ (hLt _ (List.getElem_mem hi_lt))).1,
          (hIntBox _ _ (hLt _ (List.getElem_mem hj_lt))).1]
      exact hDisj _ (List.getElem_mem hi_lt) _ (List.getElem_mem hj_lt) hne_k
    · ext x
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨k, hk, hx⟩
        exact ⟨boxPolyCell (lo k) (hi k), ⟨k, hk, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, hx⟩
        exact ⟨k, hk, by rwa [hBoxCellSet] at hx⟩
  have hSingleCubePart : ∀ R : ℝ, 0 < R →
      IsPolyCellPartition (closedCube3 R)
        [boxPolyCell (BraidClosure.mkR3 (-R) (-R) (-R)) (BraidClosure.mkR3 R R R)] := by
    intro R hR
    have hP := hBoxListPart [0] (fun _ => BraidClosure.mkR3 (-R) (-R) (-R))
      (fun _ => BraidClosure.mkR3 R R R) (List.nodup_singleton 0)
      (fun _ _ i => by fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] <;> linarith)
      (fun _ h1 _ h2 hne => absurd ((List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm) hne)
    have hEq : {x : R3 | ∃ k ∈ ([0] : List ℕ),
        x ∈ closedBox3 (BraidClosure.mkR3 (-R) (-R) (-R)) (BraidClosure.mkR3 R R R)} =
        closedCube3 R := by
      ext x; simp only [Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left, closedBox3, closedCube3]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2, abs_le]
    simpa only [hEq, List.map_singleton] using hP
  let annSlab : ℝ → ℝ → ℝ → Set R3 := fun a b H =>
    {u : R3 | a ≤ max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) ≤ b ∧ |u 2| ≤ H}
  have hAnnPart : ∀ (a b H : ℝ), 0 < a → a < b → 0 < H →
      IsCompact (annSlab a b H) ∧
      ∃ cells_A : List PolyCell3, IsPolyCellPartition (annSlab a b H) cells_A := by
    intro a b H ha hab hH
    have hClosedA : IsClosed (annSlab a b H) :=
      (isClosed_le continuous_const ((hContCoord 0).abs.max (hContCoord 1).abs)).inter
        ((isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
          (isClosed_le (hContCoord 2).abs continuous_const))
    have hCompA : IsCompact (annSlab a b H) := by
      refine IsCompact.of_isClosed_subset (hCompactCube (max b H)) hClosedA fun u hu i => ?_
      fin_cases i <;> simp only [hFin0, hFin1, hFin2]
      · exact le_trans (le_trans (le_max_left _ _) hu.2.1) (le_max_left b H)
      · exact le_trans (le_trans (le_max_right _ _) hu.2.1) (le_max_left b H)
      · exact le_trans hu.2.2 (le_max_right b H)
    let loA : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 a (-b) (-H)
      | 1 => BraidClosure.mkR3 (-b) (-b) (-H)
      | 2 => BraidClosure.mkR3 (-a) a (-H)
      | _ => BraidClosure.mkR3 (-a) (-b) (-H)
    let hiA : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 b b H
      | 1 => BraidClosure.mkR3 (-a) b H
      | 2 => BraidClosure.mkR3 a b H
      | _ => BraidClosure.mkR3 a (-a) H
    have hPart4 := hBoxListPart (List.finRange 4) loA hiA (List.nodup_finRange 4)
      (fun k _ i => by
        fin_cases k <;> fin_cases i <;>
          simp only [hFin0, hFin1, hFin2, loA, hiA, hMk0, hMk1, hMk2] <;> linarith)
      (fun k₁ _ k₂ _ hne => by
        rw [Set.disjoint_left]
        intro u hu₁ hu₂
        have h10 := hu₁ 0; have h11 := hu₁ 1
        have h20 := hu₂ 0; have h21 := hu₂ 1
        fin_cases k₁ <;> fin_cases k₂ <;> (try exact absurd rfl hne) <;>
          simp only [loA, hiA, hMk0, hMk1] at h10 h11 h20 h21 <;> linarith)
    have hSetEq : {u : R3 | ∃ k ∈ List.finRange 4, u ∈ closedBox3 (loA k) (hiA k)} =
        annSlab a b H := by
      ext u
      simp only [Set.mem_ofPred_eq, List.mem_finRange, true_and, closedBox3, annSlab]
      constructor
      · rintro ⟨k, hk⟩
        have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
        fin_cases k <;> simp only [loA, hiA, hMk0, hMk1, hMk2] at h0 h1 h2
        · exact ⟨le_trans h0.1 (le_trans (le_abs_self _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, h0.2⟩) (abs_le.mpr h1), abs_le.mpr h2⟩
        · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨h0.1, by linarith⟩) (abs_le.mpr h1), abs_le.mpr h2⟩
        · exact ⟨le_trans h1.1 (le_trans (le_abs_self _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h1.2⟩),
            abs_le.mpr h2⟩
        · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h1.1, by linarith⟩),
            abs_le.mpr h2⟩
      · rintro ⟨hlo, hhi, hz⟩
        rcases abs_le.mp (le_trans (le_max_left _ _) hhi) with ⟨hu0_lo, hu0_hi⟩
        rcases abs_le.mp (le_trans (le_max_right _ _) hhi) with ⟨hu1_lo, hu1_hi⟩
        rcases abs_le.mp hz with ⟨hu2_lo, hu2_hi⟩
        by_cases hE : a ≤ u 0
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, loA, hiA, hMk0, hMk1, hMk2] <;>
            exact ⟨by linarith, by linarith⟩
        · by_cases hW : u 0 ≤ -a
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, loA, hiA, hMk0, hMk1, hMk2] <;>
              exact ⟨by linarith, by linarith⟩
          · have hu0_lt : |u 0| < a := abs_lt.mpr ⟨by linarith, by linarith⟩
            have hu1_ge : a ≤ |u 1| := by
              rcases le_max_iff.mp hlo with h0 | h1
              · linarith
              · exact h1
            rcases le_abs.mp hu1_ge with hN | hS
            · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, loA, hiA, hMk0, hMk1, hMk2] <;>
                exact ⟨by linarith, by linarith⟩
            · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, loA, hiA, hMk0, hMk1, hMk2] <;>
                exact ⟨by linarith, by linarith⟩
    rw [hSetEq] at hPart4
    exact ⟨hCompA, _, hPart4⟩

  let homeo_f : R3 ≃ₜ R3 := {
    toFun := f
    invFun := f_inv
    left_inv := hLeft_f
    right_inv := hRight_f
    continuous_toFun := hCont_f
    continuous_invFun := hCont_finv
  }
  have hInj_f : Function.Injective f := Function.LeftInverse.injective hLeft_f

  
  
  
  let C_sub : Set R3 := annSlab (1 - 15 * η / 16) (1 - 9 * η / 16) (1 / 2)
  obtain ⟨hComp_Csub, cells_Csub, hPart_Csub⟩ :=
    hAnnPart (1 - 15 * η / 16) (1 - 9 * η / 16) (1 / 2) (by linarith) (by linarith) (by norm_num)
  have hSub_Csub_rim : C_sub ⊆ twoHandleRimCollar η 1 := fun u hu =>
    ⟨le_trans (by linarith) hu.1, le_trans hu.2.1 (by linarith), le_trans hu.2.2 (by norm_num)⟩
  have hPA_f_Csub : IsPiecewiseAffineMapOn C_sub f :=
    hRestr C_sub (twoHandleRimCollar η 1) cells_Csub f hPart_Csub hSub_Csub_rim hPA_f

  have h_s1 : ∃ R_box : ℝ, ∃ Pi0 Pi1 Pi2 : R3 → ℝ,
      0 < R_box ∧
      f '' twoHandleBox 1 1 ⊆ openCube3 R_box ∧
      IsGlobalPA Pi0 ∧
      IsGlobalPA Pi1 ∧
      IsGlobalPA Pi2 ∧
      (∀ u ∈ C_sub, Pi0 (f u) = u 0 ∧ Pi1 (f u) = u 1 ∧ Pi2 (f u) = u 2) ∧
      (∀ y ∈ closedCube3 R_box,
        let δ := min (η / 64) (1 / 64)
        |Pi0 y - f_inv y 0| < δ ∧ |Pi1 y - f_inv y 1| < δ ∧ |Pi2 y - f_inv y 2| < δ) := by
    have hBox11_eq : twoHandleBox 1 1 = closedCube3 1 := by
      ext u; simp only [twoHandleBox, closedCube3, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption,
             fun h => ⟨h 0, h 1, h 2⟩⟩
    let K₁ : Set R3 := f '' twoHandleBox 1 1
    have hComp_K₁ : IsCompact K₁ := by
      dsimp [K₁]; rw [hBox11_eq]; exact (hCompactCube 1).image hCont_f
    have hNe_K₁ : K₁.Nonempty := ⟨f 0, 0, by simp [twoHandleBox], rfl⟩
    obtain ⟨y_max, _, hy_max⟩ := hComp_K₁.exists_isMaxOn hNe_K₁ continuous_norm.continuousOn
    have hy_max' : ∀ y ∈ K₁, ‖y‖ ≤ ‖y_max‖ := isMaxOn_iff.mp hy_max
    let R_box : ℝ := ‖y_max‖ + 2
    have hR_box : 0 < R_box := by dsimp [R_box]; linarith [norm_nonneg y_max]
    have hInCube : K₁ ⊆ openCube3 R_box := fun y hy i => by
      dsimp [R_box]; linarith [hCoordLeNorm y i, hy_max' y hy]

    let X_mid : Set R3 := annSlab (1 - 31 * η / 32) (1 - η / 2) (5 / 8)
    obtain ⟨hComp_Xmid, cells_Xmid, hPart_Xmid⟩ :=
      hAnnPart (1 - 31 * η / 32) (1 - η / 2) (5 / 8) (by linarith) (by linarith) (by norm_num)
    have hSub_Xmid_rim : X_mid ⊆ twoHandleRimCollar η 1 := fun u hu =>
      ⟨le_trans (by linarith) hu.1, le_trans hu.2.1 (by linarith), le_trans hu.2.2 (by norm_num)⟩
    have hPA_f_Xmid : IsPiecewiseAffineMapOn X_mid f :=
      hRestr X_mid (twoHandleRimCollar η 1) cells_Xmid f hPart_Xmid hSub_Xmid_rim hPA_f

    let Y_mid : Set R3 := f '' X_mid
    let Y_sub : Set R3 := f '' C_sub
    have hComp_Ymid : IsCompact Y_mid := hComp_Xmid.image hCont_f
    let u_sample : R3 := BraidClosure.mkR3 (1 - 7 * η / 8) 0 0
    have hu_sample_sub : u_sample ∈ C_sub := by
      have hm : max (|u_sample 0|) (|u_sample 1|) = 1 - 7 * η / 8 := by
        dsimp [u_sample]
        rw [hMk0, hMk1, abs_zero, abs_of_pos (by linarith : 0 < 1 - 7 * η / 8)]
        exact max_eq_left (by linarith)
      exact ⟨by rw [hm]; linarith, by rw [hm]; linarith,
        by dsimp [u_sample]; rw [hMk2, abs_zero]; norm_num⟩
    have hSub_C_X : C_sub ⊆ X_mid := fun u hu =>
      ⟨le_trans (by linarith) hu.1, le_trans hu.2.1 (by linarith), le_trans hu.2.2 (by norm_num)⟩
    have hNe_Ymid : Y_mid.Nonempty := ⟨f u_sample, u_sample, hSub_C_X hu_sample_sub, rfl⟩
    have hNe_Ysub : Y_sub.Nonempty := ⟨f u_sample, u_sample, hu_sample_sub, rfl⟩

    obtain ⟨b_mid_inv, hPA_bmid, hLeft_bmid, _⟩ :=
      hFarkas.1 X_mid f hComp_Xmid hPA_f_Xmid hInj_f.injOn
    have hPA_finv_Ymid : IsPiecewiseAffineMapOn Y_mid f_inv := by
      refine hPA_congr hPA_bmid ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [hLeft_f u, hLeft_bmid u hu]
    obtain ⟨b_sub_inv, hPA_bsub, _, _⟩ :=
      hFarkas.1 C_sub f hComp_Csub hPA_f_Csub hInj_f.injOn
    obtain ⟨_, cells_sub, hPart_Ysub, _⟩ := hPA_bsub
    have hCells_sub_ne : cells_sub ≠ [] := by
      intro hNil
      rcases hNe_Ysub with ⟨y, hy⟩
      dsimp only [Y_sub] at hy
      rw [hPart_Ysub.2.2, hNil] at hy
      rcases hy with ⟨_, hMem, _⟩
      exact List.not_mem_nil hMem

    obtain ⟨cells_mid, M_pen, w_pen, c_pen, hCells_mid_ne, hM_pen, _, hEnv⟩ :=
      hFarkas.2 Y_mid f_inv hComp_Ymid hNe_Ymid hPA_finv_Ymid

    have hCellDistProps : ∀ H : PolyCell3,
        IsGlobalPA (cellDist H) ∧
        (∀ x : R3, 0 ≤ cellDist H x) ∧
        (∀ x : R3, cellDist H x = 0 ↔ x ∈ polyCellSet H) := by
      intro H
      induction H with
      | nil =>
          refine ⟨hPA0, fun _ => le_rfl, fun x => ?_⟩
          simp [cellDist, polyCellSet]
      | cons p rest ih =>
          have hAff_p : IsGlobalPA (fun x => inner ℝ p.1 x - p.2) := by
            simpa only [sub_eq_add_neg] using hLat.1 p.1 (-p.2)
          have hPA_c : IsGlobalPA (cellDist (p :: rest)) :=
            (hLat.2.2.1 _ _ hAff_p ih.1).2.2.1
          have hNonneg_c : ∀ x : R3, 0 ≤ cellDist (p :: rest) x := fun x =>
            le_trans (ih.2.1 x) (le_max_right _ _)
          refine ⟨hPA_c, hNonneg_c, fun x => ?_⟩
          change max (inner ℝ p.1 x - p.2) (cellDist rest x) = 0 ↔
            (∀ q ∈ p :: rest, inner ℝ q.1 x ≤ q.2)
          rw [List.forall_mem_cons]
          change max (inner ℝ p.1 x - p.2) (cellDist rest x) = 0 ↔
            inner ℝ p.1 x ≤ p.2 ∧ x ∈ polyCellSet rest
          rw [← ih.2.2 x]
          constructor
          · intro h0
            have hle1 : inner ℝ p.1 x - p.2 ≤ 0 := by
              linarith [le_max_left (inner ℝ p.1 x - p.2) (cellDist rest x)]
            have hle2 : cellDist rest x ≤ 0 := by
              linarith [le_max_right (inner ℝ p.1 x - p.2) (cellDist rest x)]
            exact ⟨by linarith, le_antisymm hle2 (ih.2.1 x)⟩
          · rintro ⟨hp, hrest⟩
            rw [hrest]
            exact max_eq_right (by linarith)

    have hFoldMinAux : ∀ (g : PolyCell3 → R3 → ℝ) (rest : List PolyCell3) (base : R3 → ℝ),
        IsGlobalPA base →
        (∀ b ∈ rest, IsGlobalPA (g b)) →
        let F : R3 → ℝ := rest.foldr (fun b acc y => min (g b y) (acc y)) base
        IsGlobalPA F ∧
        (∀ y : R3, F y ≤ base y ∧ (∀ b ∈ rest, F y ≤ g b y) ∧
          (F y = base y ∨ ∃ b ∈ rest, F y = g b y)) := by
      intro g rest base hBase hg
      induction rest with
      | nil =>
          exact ⟨hBase, fun y => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩⟩
      | cons b tail ih =>
          obtain ⟨hPA_t, hProp_t⟩ := ih fun c hc => hg c (List.mem_cons_of_mem b hc)
          refine ⟨(hLat.2.2.1 (g b) _ (hg b List.mem_cons_self) hPA_t).2.2.2, fun y => ?_⟩
          obtain ⟨hle_base, hle_tail, heq_tail⟩ := hProp_t y
          refine ⟨le_trans (min_le_right _ _) hle_base, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hct
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (hle_tail c hct)
          · rcases min_choice (g b y) (tail.foldr (fun b acc y => min (g b y) (acc y)) base y) with hmin | hmin
            · exact Or.inr ⟨b, List.mem_cons_self, hmin⟩
            · rcases heq_tail with h1 | ⟨c, hc, h2⟩
              · exact Or.inl (hmin.trans h1)
              · exact Or.inr ⟨c, List.mem_cons_of_mem b hc, hmin.trans h2⟩

    let foldMin1 : (PolyCell3 → R3 → ℝ) → List PolyCell3 → R3 → ℝ := fun g L =>
      match L with
      | [] => fun _ => 0
      | a :: rest => rest.foldr (fun b acc y => min (g b y) (acc y)) (g a)

    have hFoldMin1 : ∀ (g : PolyCell3 → R3 → ℝ) (L : List PolyCell3),
        L ≠ [] → (∀ a ∈ L, IsGlobalPA (g a)) →
        IsGlobalPA (foldMin1 g L) ∧
        ∀ y : R3, (∀ a ∈ L, foldMin1 g L y ≤ g a y) ∧ (∃ a ∈ L, foldMin1 g L y = g a y) := by
      intro g L hne hg
      match L with
      | [] => exact absurd rfl hne
      | a :: rest =>
          obtain ⟨hPA_F, hProp_F⟩ := hFoldMinAux g rest (g a) (hg a List.mem_cons_self)
            (fun b hb => hg b (List.mem_cons_of_mem a hb))
          refine ⟨hPA_F, fun y => ?_⟩
          obtain ⟨hle_a, hle_rest, heq_F⟩ := hProp_F y
          refine ⟨fun b hb => ?_, ?_⟩
          · rcases List.mem_cons.mp hb with rfl | hbr
            · exact hle_a
            · exact hle_rest b hbr
          · rcases heq_F with ha_eq | ⟨b, hb, hb_eq⟩
            · exact ⟨a, List.mem_cons_self, ha_eq⟩
            · exact ⟨b, List.mem_cons_of_mem a hb, hb_eq⟩

    let g_mid : Fin 3 → PolyCell3 → R3 → ℝ := fun i H y =>
      inner ℝ (w_pen i H) y + c_pen i H + M_pen * cellDist H y
    have hPA_gmid : ∀ (i : Fin 3) (H : PolyCell3), IsGlobalPA (g_mid i H) := fun i H =>
      (hLat.2.2.1 _ _ (hLat.1 (w_pen i H) (c_pen i H))
        (hLat.2.1 M_pen _ (hCellDistProps H).1)).1
    let B_hat : Fin 3 → R3 → ℝ := fun i => foldMin1 (g_mid i) cells_mid
    have hB_hat_props : ∀ i : Fin 3,
        IsGlobalPA (B_hat i) ∧ ∀ y ∈ Y_mid, B_hat i y = f_inv y i := by
      intro i
      obtain ⟨hPA_Bi, hMin_Bi⟩ := hFoldMin1 (g_mid i) cells_mid hCells_mid_ne (fun H _ => hPA_gmid i H)
      refine ⟨hPA_Bi, fun y hy => ?_⟩
      obtain ⟨hUpper, ⟨H₀, hH₀, hd₀, hEq₀⟩⟩ := hEnv i y hy
      obtain ⟨hLeAll, ⟨H₁, hH₁, hEq₁⟩⟩ := hMin_Bi y
      have h1 : B_hat i y ≤ f_inv y i := by
        calc B_hat i y ≤ g_mid i H₀ y := hLeAll H₀ hH₀
          _ = inner ℝ (w_pen i H₀) y + c_pen i H₀ + M_pen * 0 := by dsimp [g_mid]; rw [hd₀]
          _ = f_inv y i := by rw [mul_zero, add_zero, hEq₀]
      have h2 : f_inv y i ≤ B_hat i y := by
        dsimp only [B_hat]; rw [hEq₁]; exact hUpper H₁ hH₁
      exact le_antisymm h1 h2

    let d_sub : R3 → ℝ := foldMin1 cellDist cells_sub
    obtain ⟨hPA_dsub, hMin_dsub⟩ :=
      hFoldMin1 cellDist cells_sub hCells_sub_ne (fun H _ => (hCellDistProps H).1)
    have hd_sub_nonneg : ∀ y : R3, 0 ≤ d_sub y := fun y => by
      obtain ⟨_, ⟨H₁, _, hEq₁⟩⟩ := hMin_dsub y
      dsimp only [d_sub]; rw [hEq₁]; exact (hCellDistProps H₁).2.1 y
    have hd_sub_zero : ∀ y : R3, d_sub y = 0 ↔ y ∈ Y_sub := by
      intro y
      obtain ⟨hLeAll, ⟨H₁, hH₁, hEq₁⟩⟩ := hMin_dsub y
      constructor
      · intro h0
        dsimp only [Y_sub]; rw [hPart_Ysub.2.2]
        refine ⟨H₁, hH₁, (hCellDistProps H₁).2.2 y |>.mp ?_⟩
        rw [← hEq₁]; exact h0
      · intro hy
        dsimp only [Y_sub] at hy; rw [hPart_Ysub.2.2] at hy
        rcases hy with ⟨H₀, hH₀, hx₀⟩
        have hle0 : d_sub y ≤ 0 := by
          calc d_sub y ≤ cellDist H₀ y := hLeAll H₀ hH₀
            _ = 0 := (hCellDistProps H₀).2.2 y |>.mpr hx₀
        exact le_antisymm hle0 (hd_sub_nonneg y)

    let δ : ℝ := min (η / 64) (1 / 64)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    obtain ⟨ψ₀, ψ₁, ψ₂, hPA_ψ₀, hPA_ψ₁, hPA_ψ₂, hApprox_ψ⟩ :=
      hMcShane (closedCube3 R_box) f_inv δ (hCompactCube R_box) hCont_finv.continuousOn hδ_pos
    let ψ_fn : Fin 3 → R3 → ℝ := fun i =>
      match i.val with | 0 => ψ₀ | 1 => ψ₁ | _ => ψ₂
    have hPA_ψ : ∀ i : Fin 3, IsGlobalPA (ψ_fn i) := fun i => by
      fin_cases i <;> [exact hPA_ψ₀; exact hPA_ψ₁; exact hPA_ψ₂]
    have hClose_ψ : ∀ y ∈ closedCube3 R_box, ∀ i : Fin 3, |ψ_fn i y - f_inv y i| < δ := by
      intro y hy i
      fin_cases i <;> [exact hApprox_ψ y hy 0; exact hApprox_ψ y hy 1; exact hApprox_ψ y hy 2]

    let O_col_mid : Set R3 :=
      {u : R3 | 1 - 31 * η / 32 < max (|u 0|) (|u 1|) ∧
        max (|u 0|) (|u 1|) < 1 - η / 2 ∧ |u 2| < 5 / 8}
    have hOpen_Ocol : IsOpen O_col_mid :=
      (isOpen_lt continuous_const ((hContCoord 0).abs.max (hContCoord 1).abs)).inter
        ((isOpen_lt ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
          (isOpen_lt (hContCoord 2).abs continuous_const))
    let V_mid : Set R3 := f '' O_col_mid
    have hOpen_Vmid : IsOpen V_mid := homeo_f.isOpenMap O_col_mid hOpen_Ocol
    have hYsub_in_Vmid : Y_sub ⊆ V_mid := Set.image_mono fun u hu =>
      ⟨lt_of_lt_of_le (by linarith) hu.1, lt_of_le_of_lt hu.2.1 (by linarith),
       lt_of_le_of_lt hu.2.2 (by norm_num)⟩
    have hVmid_in_Ymid : V_mid ⊆ Y_mid := Set.image_mono fun u hu =>
      ⟨le_of_lt hu.1, le_of_lt hu.2.1, le_of_lt hu.2.2⟩
    let K_out : Set R3 := closedCube3 R_box \ V_mid
    have hComp_Kout : IsCompact K_out := (hCompactCube R_box).diff hOpen_Vmid

    have hEx_Cpen : ∃ C_pen : ℝ, 0 ≤ C_pen ∧
        ∀ y ∈ K_out, ∀ i : Fin 3, |B_hat i y - ψ_fn i y| ≤ C_pen * d_sub y := by
      by_cases hNe_out : K_out.Nonempty
      · obtain ⟨y_min, hy_min, hMin_d⟩ :=
          hComp_Kout.exists_isMinOn hNe_out hPA_dsub.1.continuousOn
        have hMin_d' : ∀ y ∈ K_out, d_sub y_min ≤ d_sub y := isMinOn_iff.mp hMin_d
        have hμ_pos : 0 < d_sub y_min := by
          rcases lt_or_eq_of_le (hd_sub_nonneg y_min) with hpos | hzero
          · exact hpos
          · exfalso
            exact hy_min.2 (hYsub_in_Vmid ((hd_sub_zero y_min).mp hzero.symm))
        let errFn : R3 → ℝ := fun y =>
          max (|B_hat 0 y - ψ_fn 0 y|)
            (max (|B_hat 1 y - ψ_fn 1 y|) (|B_hat 2 y - ψ_fn 2 y|))
        have hCont_err : Continuous errFn :=
          (((hB_hat_props 0).1.1.sub (hPA_ψ 0).1).abs).max
            ((((hB_hat_props 1).1.1.sub (hPA_ψ 1).1).abs).max
              (((hB_hat_props 2).1.1.sub (hPA_ψ 2).1).abs))
        obtain ⟨y_emax, _, hMax_e⟩ :=
          hComp_Kout.exists_isMaxOn hNe_out hCont_err.continuousOn
        have hMax_e' : ∀ y ∈ K_out, errFn y ≤ errFn y_emax := isMaxOn_iff.mp hMax_e
        have hE_nonneg : 0 ≤ errFn y_emax :=
          le_trans (abs_nonneg _) (le_max_left _ _)
        let C_pen : ℝ := errFn y_emax / d_sub y_min
        refine ⟨C_pen, div_nonneg hE_nonneg (le_of_lt hμ_pos), fun y hy i => ?_⟩
        have hi_le : |B_hat i y - ψ_fn i y| ≤ errFn y := by
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, errFn]
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        calc |B_hat i y - ψ_fn i y|
            ≤ errFn y_emax := le_trans hi_le (hMax_e' y hy)
          _ = C_pen * d_sub y_min := by dsimp [C_pen]; exact (div_mul_cancel₀ _ (ne_of_gt hμ_pos)).symm
          _ ≤ C_pen * d_sub y :=
              mul_le_mul_of_nonneg_left (hMin_d' y hy) (div_nonneg hE_nonneg (le_of_lt hμ_pos))
      · refine ⟨0, le_rfl, fun y hy _ => ?_⟩
        exfalso; exact hNe_out ⟨y, hy⟩
    obtain ⟨C_pen, hCpen_nonneg, hCpen_bound⟩ := hEx_Cpen

    let Pi_fn : Fin 3 → R3 → ℝ := fun i y =>
      max (B_hat i y - C_pen * d_sub y) (min (B_hat i y + C_pen * d_sub y) (ψ_fn i y))
    have hPA_Pi : ∀ i : Fin 3, IsGlobalPA (Pi_fn i) := fun i => by
      have hPen : IsGlobalPA (fun y => C_pen * d_sub y) := hLat.2.1 C_pen d_sub hPA_dsub
      have hLo : IsGlobalPA (fun y => B_hat i y - C_pen * d_sub y) :=
        (hLat.2.2.1 _ _ (hB_hat_props i).1 hPen).2.1
      have hHi : IsGlobalPA (fun y => B_hat i y + C_pen * d_sub y) :=
        (hLat.2.2.1 _ _ (hB_hat_props i).1 hPen).1
      exact (hLat.2.2.1 _ _ hLo ((hLat.2.2.1 _ _ hHi (hPA_ψ i)).2.2.2)).2.2.1

    have hPi_id : ∀ u ∈ C_sub, ∀ i : Fin 3, Pi_fn i (f u) = u i := by
      intro u hu i
      have hy_sub : f u ∈ Y_sub := ⟨u, hu, rfl⟩
      have hy_mid : f u ∈ Y_mid := ⟨u, hSub_C_X hu, rfl⟩
      have hd0 : d_sub (f u) = 0 := (hd_sub_zero (f u)).mpr hy_sub
      have hB : B_hat i (f u) = u i := by
        rw [(hB_hat_props i).2 (f u) hy_mid, hLeft_f u]
      dsimp only [Pi_fn]
      rw [hd0, mul_zero, sub_zero, add_zero, hB]
      exact max_eq_left (min_le_left _ _)

    have hPi_approx : ∀ y ∈ closedCube3 R_box, ∀ i : Fin 3, |Pi_fn i y - f_inv y i| < δ := by
      intro y hy i
      have hψ_bd := abs_lt.mp (hClose_ψ y hy i)
      by_cases hyV : y ∈ V_mid
      · have hB : B_hat i y = f_inv y i := (hB_hat_props i).2 y (hVmid_in_Ymid hyV)
        have hr : 0 ≤ C_pen * d_sub y := mul_nonneg hCpen_nonneg (hd_sub_nonneg y)
        dsimp only [Pi_fn]
        rw [hB, abs_lt]
        constructor
        · rcases le_total (f_inv y i + C_pen * d_sub y) (ψ_fn i y) with hle | hle
          · rw [min_eq_left hle]; linarith [le_max_right (f_inv y i - C_pen * d_sub y) (f_inv y i + C_pen * d_sub y)]
          · rw [min_eq_right hle]; linarith [le_max_right (f_inv y i - C_pen * d_sub y) (ψ_fn i y), hψ_bd.1]
        · have hlt_hi : max (f_inv y i - C_pen * d_sub y)
              (min (f_inv y i + C_pen * d_sub y) (ψ_fn i y)) < f_inv y i + δ :=
            max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith [hψ_bd.2]))
          linarith
      · have hy_out : y ∈ K_out := ⟨hy, hyV⟩
        rcases abs_le.mp (hCpen_bound y hy_out i) with ⟨h1, h2⟩
        have hEqψ : Pi_fn i y = ψ_fn i y := by
          dsimp only [Pi_fn]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [hEqψ]
        exact hClose_ψ y hy i

    exact ⟨R_box, Pi_fn 0, Pi_fn 1, Pi_fn 2, hR_box, hInCube,
      hPA_Pi 0, hPA_Pi 1, hPA_Pi 2,
      fun u hu => ⟨hPi_id u hu 0, hPi_id u hu 1, hPi_id u hu 2⟩,
      fun y hy => ⟨hPi_approx y hy 0, hPi_approx y hy 1, hPi_approx y hy 2⟩⟩

  
  
  
  have h_s2 : ∀ (g : R3 → ℝ), IsGlobalPA g →
      ∀ (z₀ u_dir : R3), u_dir ≠ 0 →
      ∀ (t_star ε : ℝ), 0 < ε → g z₀ = t_star →
      ∀ (O_valid : Set R3), Metric.ball z₀ (3 * ε) ⊆ O_valid →
      (∀ z ∈ Metric.ball z₀ ε, ∀ s : ℝ, ‖s • u_dir‖ < 2 * ε → g (z + s • u_dir) = g z - s) →
      ∃ (U : Set R3) (φ φ_inv : R3 → R3),
        U ⊆ O_valid ∧
        z₀ ∈ interior U ∧
        IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
        U ∩ {z : R3 | g z ≤ t_star} = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    intro g hg z₀ u_dir hu_ne t_star ε hε hg_z₀ O_valid hSub_O hSlope
    have hu_norm_pos : 0 < ‖u_dir‖ := norm_pos_iff.mpr hu_ne
    have hu_norm_ne : ‖u_dir‖ ≠ 0 := ne_of_gt hu_norm_pos
    let u_hat : R3 := (‖u_dir‖⁻¹) • u_dir
    have hu_hat_norm : ‖u_hat‖ = 1 := by
      dsimp [u_hat]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_norm_pos)),
        inv_mul_cancel₀ hu_norm_ne]
    have hu_hat_sq : u_hat 0 ^ 2 + u_hat 1 ^ 2 + u_hat 2 ^ 2 = 1 := by
      have h := hNormSq u_hat; rw [hu_hat_norm] at h; linarith
    let b₀ : R3 :=
      if |u_hat 0| ≤ 3 / 4 then BraidClosure.mkR3 1 0 0 else BraidClosure.mkR3 0 1 0
    have hb₀_sq : b₀ 0 ^ 2 + b₀ 1 ^ 2 + b₀ 2 ^ 2 = 1 := by
      dsimp [b₀]; split_ifs <;> simp [hMk0, hMk1, hMk2]
    have hb₀_dot_sq : (inner ℝ u_hat b₀) ^ 2 ≤ 9 / 16 := by
      dsimp [b₀]; split_ifs with hle
      · rw [hInner, hMk0, hMk1, hMk2]
        rcases abs_le.mp hle with ⟨h1, h2⟩; nlinarith
      · rw [hInner, hMk0, hMk1, hMk2]
        have hgt : 3 / 4 < |u_hat 0| := not_le.mp hle
        have h0_sq : (3 / 4 : ℝ) ^ 2 < u_hat 0 ^ 2 := by
          rcases lt_abs.mp hgt with hp | hn <;> nlinarith
        nlinarith [hu_hat_sq, sq_nonneg (u_hat 2)]
    let w_p : R3 := b₀ - (inner ℝ u_hat b₀) • u_hat
    have hwp_orth : inner ℝ u_hat w_p = 0 := by
      dsimp [w_p]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_hat_norm]
      ring
    have hwp_norm_sq : 7 / 16 ≤ ‖w_p‖ ^ 2 := by
      have h1 : ‖w_p‖ ^ 2 = w_p 0 ^ 2 + w_p 1 ^ 2 + w_p 2 ^ 2 := hNormSq w_p
      have h2 : w_p 0 = b₀ 0 - inner ℝ u_hat b₀ * u_hat 0 := rfl
      have h3 : w_p 1 = b₀ 1 - inner ℝ u_hat b₀ * u_hat 1 := rfl
      have h4 : w_p 2 = b₀ 2 - inner ℝ u_hat b₀ * u_hat 2 := rfl
      have h5 : inner ℝ u_hat b₀ = u_hat 0 * b₀ 0 + u_hat 1 * b₀ 1 + u_hat 2 * b₀ 2 := hInner u_hat b₀
      rw [h1, h2, h3, h4]
      have hid : (b₀ 0 - inner ℝ u_hat b₀ * u_hat 0) ^ 2 +
          (b₀ 1 - inner ℝ u_hat b₀ * u_hat 1) ^ 2 +
          (b₀ 2 - inner ℝ u_hat b₀ * u_hat 2) ^ 2 =
          (b₀ 0 ^ 2 + b₀ 1 ^ 2 + b₀ 2 ^ 2) -
          2 * inner ℝ u_hat b₀ * (u_hat 0 * b₀ 0 + u_hat 1 * b₀ 1 + u_hat 2 * b₀ 2) +
          (inner ℝ u_hat b₀) ^ 2 * (u_hat 0 ^ 2 + u_hat 1 ^ 2 + u_hat 2 ^ 2) := by ring
      rw [hid, hb₀_sq, ← h5, hu_hat_sq]
      linarith [hb₀_dot_sq]
    have hwp_pos : 0 < ‖w_p‖ := by
      by_contra hle
      have h0 : ‖w_p‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w_p)
      rw [h0] at hwp_norm_sq; norm_num at hwp_norm_sq
    let e₁_raw : R3 := (‖w_p‖⁻¹) • w_p
    have he₁_norm_raw : ‖e₁_raw‖ = 1 := by
      dsimp [e₁_raw]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hwp_pos)),
        inv_mul_cancel₀ (ne_of_gt hwp_pos)]
    have he₁_sq : e₁_raw 0 ^ 2 + e₁_raw 1 ^ 2 + e₁_raw 2 ^ 2 = 1 := by
      have h := hNormSq e₁_raw; rw [he₁_norm_raw] at h; linarith
    have hu_e₁_orth : inner ℝ u_hat e₁_raw = 0 := by
      dsimp [e₁_raw]; rw [inner_smul_right, hwp_orth, mul_zero]
    have hu_e₁_coord : u_hat 0 * e₁_raw 0 + u_hat 1 * e₁_raw 1 + u_hat 2 * e₁_raw 2 = 0 := by
      rw [← hInner u_hat e₁_raw]; exact hu_e₁_orth
    let e₂_raw : R3 := crossR3 u_hat e₁_raw
    have he₂_sq : e₂_raw 0 ^ 2 + e₂_raw 1 ^ 2 + e₂_raw 2 ^ 2 = 1 := by
      change (u_hat 1 * e₁_raw 2 - u_hat 2 * e₁_raw 1) ^ 2 +
             (u_hat 2 * e₁_raw 0 - u_hat 0 * e₁_raw 2) ^ 2 +
             (u_hat 0 * e₁_raw 1 - u_hat 1 * e₁_raw 0) ^ 2 = 1
      linear_combination
        (e₁_raw 0 ^ 2 + e₁_raw 1 ^ 2 + e₁_raw 2 ^ 2) * hu_hat_sq +
        he₁_sq -
        (u_hat 0 * e₁_raw 0 + u_hat 1 * e₁_raw 1 + u_hat 2 * e₁_raw 2) * hu_e₁_coord
    have he₂_norm_raw : ‖e₂_raw‖ = 1 := by
      have h : ‖e₂_raw‖ ^ 2 = 1 := by rw [hNormSq e₂_raw, he₂_sq]
      nlinarith [norm_nonneg e₂_raw]
    have he₁_e₂_orth_raw : inner ℝ e₁_raw e₂_raw = 0 := by
      rw [hInner]; dsimp [e₂_raw, crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hu_e₂_orth : inner ℝ u_hat e₂_raw = 0 := by
      rw [hInner]; dsimp [e₂_raw, crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hudir_e₁_raw : inner ℝ e₁_raw u_dir = 0 := by
      have h : u_dir = ‖u_dir‖ • u_hat := by
        dsimp [u_hat]; rw [smul_smul, mul_inv_cancel₀ hu_norm_ne, one_smul]
      rw [h, inner_smul_right, real_inner_comm, hu_e₁_orth, mul_zero]
    have hudir_e₂_raw : inner ℝ e₂_raw u_dir = 0 := by
      have h : u_dir = ‖u_dir‖ • u_hat := by
        dsimp [u_hat]; rw [smul_smul, mul_inv_cancel₀ hu_norm_ne, one_smul]
      rw [h, inner_smul_right, real_inner_comm, hu_e₂_orth, mul_zero]
    have hParseval_raw : ∀ w : R3,
        (inner ℝ e₁_raw w) • e₁_raw + (inner ℝ e₂_raw w) • e₂_raw +
          ((‖u_dir‖ ^ 2)⁻¹ * inner ℝ u_dir w) • u_dir = w := by
      intro w
      have h_u_term : ((‖u_dir‖ ^ 2)⁻¹ * inner ℝ u_dir w) • u_dir = (inner ℝ u_hat w) • u_hat := by
        dsimp [u_hat]
        rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
        congr 1; field_simp [hu_norm_ne]
      rw [h_u_term]
      have h1 : inner ℝ e₁_raw w = e₁_raw 0 * w 0 + e₁_raw 1 * w 1 + e₁_raw 2 * w 2 := hInner e₁_raw w
      have h2 : inner ℝ e₂_raw w = e₂_raw 0 * w 0 + e₂_raw 1 * w 1 + e₂_raw 2 * w 2 := hInner e₂_raw w
      have h3 : inner ℝ u_hat w = u_hat 0 * w 0 + u_hat 1 * w 1 + u_hat 2 * w 2 := hInner u_hat w
      have he2_0 : e₂_raw 0 = u_hat 1 * e₁_raw 2 - u_hat 2 * e₁_raw 1 := rfl
      have he2_1 : e₂_raw 1 = u_hat 2 * e₁_raw 0 - u_hat 0 * e₁_raw 2 := rfl
      have he2_2 : e₂_raw 2 = u_hat 0 * e₁_raw 1 - u_hat 1 * e₁_raw 0 := rfl
      ext i
      fin_cases i
      · change (inner ℝ e₁_raw w) * e₁_raw 0 + (inner ℝ e₂_raw w) * e₂_raw 0 + (inner ℝ u_hat w) * u_hat 0 = w 0
        rw [h1, h2, h3, he2_0, he2_1, he2_2]
        linear_combination
          w 0 * (e₁_raw 1 ^ 2 + e₁_raw 2 ^ 2) * hu_hat_sq + w 0 * (1 - u_hat 0 ^ 2) * he₁_sq -
          w 0 * (u_hat 1 * e₁_raw 1 + u_hat 2 * e₁_raw 2 - u_hat 0 * e₁_raw 0) * hu_e₁_coord -
          w 1 * e₁_raw 0 * e₁_raw 1 * hu_hat_sq - w 1 * u_hat 0 * u_hat 1 * he₁_sq +
          w 1 * (u_hat 1 * e₁_raw 0 + u_hat 0 * e₁_raw 1) * hu_e₁_coord -
          w 2 * e₁_raw 0 * e₁_raw 2 * hu_hat_sq - w 2 * u_hat 0 * u_hat 2 * he₁_sq +
          w 2 * (u_hat 2 * e₁_raw 0 + u_hat 0 * e₁_raw 2) * hu_e₁_coord
      · change (inner ℝ e₁_raw w) * e₁_raw 1 + (inner ℝ e₂_raw w) * e₂_raw 1 + (inner ℝ u_hat w) * u_hat 1 = w 1
        rw [h1, h2, h3, he2_0, he2_1, he2_2]
        linear_combination
          w 1 * (e₁_raw 2 ^ 2 + e₁_raw 0 ^ 2) * hu_hat_sq + w 1 * (1 - u_hat 1 ^ 2) * he₁_sq -
          w 1 * (u_hat 2 * e₁_raw 2 + u_hat 0 * e₁_raw 0 - u_hat 1 * e₁_raw 1) * hu_e₁_coord -
          w 2 * e₁_raw 1 * e₁_raw 2 * hu_hat_sq - w 2 * u_hat 1 * u_hat 2 * he₁_sq +
          w 2 * (u_hat 2 * e₁_raw 1 + u_hat 1 * e₁_raw 2) * hu_e₁_coord -
          w 0 * e₁_raw 1 * e₁_raw 0 * hu_hat_sq - w 0 * u_hat 1 * u_hat 0 * he₁_sq +
          w 0 * (u_hat 0 * e₁_raw 1 + u_hat 1 * e₁_raw 0) * hu_e₁_coord
      · change (inner ℝ e₁_raw w) * e₁_raw 2 + (inner ℝ e₂_raw w) * e₂_raw 2 + (inner ℝ u_hat w) * u_hat 2 = w 2
        rw [h1, h2, h3, he2_0, he2_1, he2_2]
        linear_combination
          w 2 * (e₁_raw 0 ^ 2 + e₁_raw 1 ^ 2) * hu_hat_sq + w 2 * (1 - u_hat 2 ^ 2) * he₁_sq -
          w 2 * (u_hat 0 * e₁_raw 0 + u_hat 1 * e₁_raw 1 - u_hat 2 * e₁_raw 2) * hu_e₁_coord -
          w 0 * e₁_raw 2 * e₁_raw 0 * hu_hat_sq - w 0 * u_hat 2 * u_hat 0 * he₁_sq +
          w 0 * (u_hat 0 * e₁_raw 2 + u_hat 2 * e₁_raw 0) * hu_e₁_coord -
          w 1 * e₁_raw 2 * e₁_raw 1 * hu_hat_sq - w 1 * u_hat 2 * u_hat 1 * he₁_sq +
          w 1 * (u_hat 1 * e₁_raw 2 + u_hat 2 * e₁_raw 1) * hu_e₁_coord

    obtain ⟨e₁, e₂, he₁_norm, he₂_norm, he₁_e₂_orth, hudir_e₁, hudir_e₂, hParseval⟩ :
        ∃ e₁ e₂ : R3,
          ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
          inner ℝ e₁ e₂ = 0 ∧ inner ℝ e₁ u_dir = 0 ∧ inner ℝ e₂ u_dir = 0 ∧
          ∀ w : R3, (inner ℝ e₁ w) • e₁ + (inner ℝ e₂ w) • e₂ +
            ((‖u_dir‖ ^ 2)⁻¹ * inner ℝ u_dir w) • u_dir = w :=
      ⟨e₁_raw, e₂_raw, he₁_norm_raw, he₂_norm_raw, he₁_e₂_orth_raw, hudir_e₁_raw, hudir_e₂_raw, hParseval_raw⟩
    clear hParseval_raw hudir_e₂_raw hudir_e₁_raw hu_e₂_orth he₁_e₂_orth_raw he₂_norm_raw he₂_sq e₂_raw
      hu_e₁_coord hu_e₁_orth he₁_sq he₁_norm_raw e₁_raw hwp_pos hwp_norm_sq hwp_orth w_p
      hb₀_dot_sq hb₀_sq b₀ hu_hat_sq hu_hat_norm u_hat

    have hOpen_g : IsOpen {z : R3 | |g z - t_star| * ‖u_dir‖ < ε} :=
      isOpen_lt (((hg.1.sub continuous_const).abs).mul continuous_const) continuous_const
    have hz₀_in_g : z₀ ∈ {z : R3 | |g z - t_star| * ‖u_dir‖ < ε} := by
      change |g z₀ - t_star| * ‖u_dir‖ < ε
      rw [hg_z₀, sub_self, abs_zero, zero_mul]; exact hε
    obtain ⟨η₁, hη₁_pos, hBall_η₁⟩ := Metric.isOpen_iff.mp hOpen_g z₀ hz₀_in_g

    let δ_s : ℝ := min (min (ε / 3) (η₁ / 3)) (ε / (2 * ‖u_dir‖))
    have hδs_pos : 0 < δ_s :=
      lt_min (lt_min (by linarith) (by linarith)) (div_pos hε (by linarith))
    have hδs_ne : δ_s ≠ 0 := ne_of_gt hδs_pos
    have hδs_le1 : δ_s ≤ ε / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδs_le2 : δ_s ≤ η₁ / 3 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδs_le3 : δ_s * ‖u_dir‖ ≤ ε / 2 := by
      have h : δ_s ≤ ε / (2 * ‖u_dir‖) := min_le_right _ _
      calc δ_s * ‖u_dir‖ ≤ (ε / (2 * ‖u_dir‖)) * ‖u_dir‖ :=
          mul_le_mul_of_nonneg_right h (le_of_lt hu_norm_pos)
        _ = ε / 2 := by field_simp [hu_norm_ne]

    let p_perp : R3 → R3 := fun x => z₀ + (δ_s * x 0) • e₁ + (δ_s * x 1) • e₂
    let s_sh : R3 → ℝ := fun x => (g (p_perp x) - t_star) + δ_s * x 2
    let φ : R3 → R3 := fun x => p_perp x + (s_sh x) • u_dir
    let q_perp : R3 → R3 := fun y =>
      z₀ + (inner ℝ e₁ (y - z₀)) • e₁ + (inner ℝ e₂ (y - z₀)) • e₂
    let φ_inv : R3 → R3 := fun y =>
      BraidClosure.mkR3
        (δ_s⁻¹ * inner ℝ e₁ (y - z₀))
        (δ_s⁻¹ * inner ℝ e₂ (y - z₀))
        (δ_s⁻¹ * ((‖u_dir‖ ^ 2)⁻¹ * inner ℝ u_dir (y - z₀) - (g (q_perp y) - t_star)))

    have hCont_pperp : Continuous p_perp :=
      (continuous_const.add ((continuous_const.mul (hContCoord 0)).smul continuous_const)).add
        ((continuous_const.mul (hContCoord 1)).smul continuous_const)
    have hCont_φ : Continuous φ :=
      hCont_pperp.add
        ((((hg.1.comp hCont_pperp).sub continuous_const).add
          (continuous_const.mul (hContCoord 2))).smul continuous_const)
    have hCont_qperp : Continuous q_perp :=
      (continuous_const.add ((hContInner e₁ z₀).smul continuous_const)).add
        ((hContInner e₂ z₀).smul continuous_const)
    have hCont_φinv : Continuous φ_inv :=
      hContMkR3 _ _ _
        (continuous_const.mul (hContInner e₁ z₀))
        (continuous_const.mul (hContInner e₂ z₀))
        (continuous_const.mul
          ((continuous_const.mul (hContInner u_dir z₀)).sub
            ((hg.1.comp hCont_qperp).sub continuous_const)))

    have hLeft_φ : ∀ x : R3, φ_inv (φ x) = x := by
      intro x
      have hdiff : φ x - z₀ = (δ_s * x 0) • e₁ + (δ_s * x 1) • e₂ + (s_sh x) • u_dir := by
        dsimp [φ, p_perp]; abel
      have hd1 : inner ℝ e₁ (φ x - z₀) = δ_s * x 0 := by
        rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, he₁_e₂_orth, hudir_e₁]
        ring
      have hd2 : inner ℝ e₂ (φ x - z₀) = δ_s * x 1 := by
        rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, real_inner_comm e₁ e₂, he₁_e₂_orth, real_inner_self_eq_norm_sq,
          he₂_norm, hudir_e₂]
        ring
      have hd3 : inner ℝ u_dir (φ x - z₀) = s_sh x * ‖u_dir‖ ^ 2 := by
        rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, real_inner_comm e₁ u_dir, hudir_e₁, real_inner_comm e₂ u_dir,
          hudir_e₂, real_inner_self_eq_norm_sq]
        ring
      have hqp : q_perp (φ x) = p_perp x := by
        dsimp [q_perp, p_perp]; rw [hd1, hd2]
      ext i
      fin_cases i
      · simp only [hFin0, φ_inv, hMk0, hd1]; field_simp [hδs_ne]
      · simp only [hFin1, φ_inv, hMk1, hd2]; field_simp [hδs_ne]
      · simp only [hFin2, φ_inv, hMk2, hd3, hqp]; dsimp [s_sh]; field_simp [hδs_ne, hu_norm_ne]; ring

    have hRight_φ : ∀ y : R3, φ (φ_inv y) = y := by
      intro y
      have hpq : p_perp (φ_inv y) = q_perp y := by
        dsimp [p_perp, q_perp, φ_inv]
        rw [hMk0, hMk1, mul_inv_cancel_left₀ hδs_ne, mul_inv_cancel_left₀ hδs_ne]
      have hs_eq : s_sh (φ_inv y) = (‖u_dir‖ ^ 2)⁻¹ * inner ℝ u_dir (y - z₀) := by
        dsimp [s_sh]
        rw [hpq]
        change (g (q_perp y) - t_star) + δ_s * (φ_inv y 2) = _
        dsimp [φ_inv]; rw [hMk2, mul_inv_cancel_left₀ hδs_ne]; ring
      dsimp [φ]
      rw [hpq, hs_eq]
      dsimp [q_perp]
      calc z₀ + (inner ℝ e₁ (y - z₀)) • e₁ + (inner ℝ e₂ (y - z₀)) • e₂ +
            ((‖u_dir‖ ^ 2)⁻¹ * inner ℝ u_dir (y - z₀)) • u_dir
          = z₀ + ((inner ℝ e₁ (y - z₀)) • e₁ + (inner ℝ e₂ (y - z₀)) • e₂ +
              ((‖u_dir‖ ^ 2)⁻¹ * inner ℝ u_dir (y - z₀)) • u_dir) := by abel
        _ = z₀ + (y - z₀) := by rw [hParseval (y - z₀)]
        _ = y := add_sub_cancel _ _

    let homeo_φ : R3 ≃ₜ R3 := {
      toFun := φ
      invFun := φ_inv
      left_inv := hLeft_φ
      right_inv := hRight_φ
      continuous_toFun := hCont_φ
      continuous_invFun := hCont_φinv
    }
    let U : Set R3 := φ '' closedCube3 1
    have hφ0 : φ 0 = z₀ := by
      dsimp [φ, p_perp, s_sh]
      simp [hg_z₀]
    have hz₀_intU : z₀ ∈ interior U := by
      have h0_open : (0 : R3) ∈ openCube3 1 := fun _ => by simp
      have hOpenImg : IsOpen (φ '' openCube3 1) := homeo_φ.isOpenMap _ (hOpenCube 1)
      have hSubImg : φ '' openCube3 1 ⊆ U := Set.image_mono fun x hx i => le_of_lt (hx i)
      exact interior_maximal hSubImg hOpenImg ⟨0, h0_open, hφ0⟩

    have hCubeBounds : ∀ x ∈ closedCube3 1,
        φ x ∈ Metric.ball z₀ (3 * ε) ∧ g (φ x) = t_star - δ_s * x 2 := by
      intro x hx
      have hp_norm : ‖p_perp x - z₀‖ ≤ 2 * δ_s := by
        have hdiff : p_perp x - z₀ = (δ_s * x 0) • e₁ + (δ_s * x 1) • e₂ := by
          dsimp [p_perp]; abel
        rw [hdiff]
        calc ‖(δ_s * x 0) • e₁ + (δ_s * x 1) • e₂‖
            ≤ ‖(δ_s * x 0) • e₁‖ + ‖(δ_s * x 1) • e₂‖ := norm_add_le _ _
          _ = |δ_s * x 0| * 1 + |δ_s * x 1| * 1 := by
              rw [norm_smul, norm_smul, he₁_norm, he₂_norm, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = δ_s * |x 0| + δ_s * |x 1| := by
              rw [abs_mul, abs_mul, abs_of_pos hδs_pos]; ring
          _ ≤ δ_s * 1 + δ_s * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (hx 0) (le_of_lt hδs_pos))
              (mul_le_mul_of_nonneg_left (hx 1) (le_of_lt hδs_pos))
          _ = 2 * δ_s := by ring
      have hp_ε : p_perp x ∈ Metric.ball z₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hp_η₁ : p_perp x ∈ Metric.ball z₀ η₁ := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hg_lt : |g (p_perp x) - t_star| * ‖u_dir‖ < ε := hBall_η₁ hp_η₁
      have hs_lt : ‖(s_sh x) • u_dir‖ < 2 * ε := by
        rw [norm_smul, Real.norm_eq_abs]
        have htri : |s_sh x| ≤ |g (p_perp x) - t_star| + δ_s * |x 2| := by
          dsimp [s_sh]
          calc |(g (p_perp x) - t_star) + δ_s * x 2|
              ≤ |g (p_perp x) - t_star| + |δ_s * x 2| := abs_add_le _ _
            _ = |g (p_perp x) - t_star| + δ_s * |x 2| := by
                rw [abs_mul, abs_of_pos hδs_pos]
        have hx2_u : δ_s * |x 2| * ‖u_dir‖ ≤ ε / 2 := by
          calc δ_s * |x 2| * ‖u_dir‖ ≤ δ_s * 1 * ‖u_dir‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hx 2) (le_of_lt hδs_pos)) (le_of_lt hu_norm_pos)
            _ = δ_s * ‖u_dir‖ := by ring
            _ ≤ ε / 2 := hδs_le3
        calc |s_sh x| * ‖u_dir‖
            ≤ (|g (p_perp x) - t_star| + δ_s * |x 2|) * ‖u_dir‖ :=
              mul_le_mul_of_nonneg_right htri (le_of_lt hu_norm_pos)
          _ = |g (p_perp x) - t_star| * ‖u_dir‖ + δ_s * |x 2| * ‖u_dir‖ := by ring
          _ < ε + ε / 2 := by linarith
          _ < 2 * ε := by linarith
      have hφ_ball : φ x ∈ Metric.ball z₀ (3 * ε) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsplit : φ x - z₀ = (p_perp x - z₀) + (s_sh x) • u_dir := by dsimp [φ]; abel
        rw [hsplit]
        calc ‖(p_perp x - z₀) + (s_sh x) • u_dir‖
            ≤ ‖p_perp x - z₀‖ + ‖(s_sh x) • u_dir‖ := norm_add_le _ _
          _ < ε + 2 * ε := by linarith
          _ = 3 * ε := by ring
      have hg_φ : g (φ x) = t_star - δ_s * x 2 := by
        dsimp [φ]
        rw [hSlope (p_perp x) hp_ε (s_sh x) hs_lt]
        dsimp [s_sh]; ring
      exact ⟨hφ_ball, hg_φ⟩

    have hU_sub_O : U ⊆ O_valid := by
      rintro _ ⟨x, hx, rfl⟩
      exact hSub_O (hCubeBounds x hx).1

    have hSublvl : U ∩ {z : R3 | g z ≤ t_star} = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hle⟩
        change g (φ x) ≤ t_star at hle
        rw [(hCubeBounds x hx).2] at hle
        have hx2 : 0 ≤ x 2 := by nlinarith
        exact ⟨x, ⟨hx, hx2⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        change g (φ x) ≤ t_star
        rw [(hCubeBounds x hx).2]
        nlinarith

    let L_lin : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => (δ_s * x 0) • e₁ + (δ_s * x 1) • e₂
      map_add' := fun x y => by
        change (δ_s * (x 0 + y 0)) • e₁ + (δ_s * (x 1 + y 1)) • e₂ = _
        rw [mul_add, mul_add, add_smul, add_smul]; abel
      map_smul' := fun r x => by
        change (δ_s * (r * x 0)) • e₁ + (δ_s * (r * x 1)) • e₂ = _
        simp only [RingHom.id_apply, smul_add, smul_smul]; congr 2 <;> ring
    }
    let L_perp : R3 →ᵃ[ℝ] R3 := L_lin.toAffineMap + AffineMap.const ℝ R3 z₀
    have hLperp_eq : ∀ x : R3, L_perp x = p_perp x := fun x => by
      change L_lin x + z₀ = z₀ + (δ_s * x 0) • e₁ + (δ_s * x 1) • e₂
      dsimp [L_lin]; abel
    have hPA_Lperp : IsPiecewiseAffineMapOn (closedCube3 1) L_perp :=
      ⟨(hCont_pperp.congr fun x => (hLperp_eq x).symm).continuousOn,
       [boxPolyCell (BraidClosure.mkR3 (-1) (-1) (-1)) (BraidClosure.mkR3 1 1 1)],
       hSingleCubePart 1 zero_lt_one,
       fun H hH => ⟨L_perp, fun _ _ => rfl⟩⟩
    let R_p : ℝ := ‖z₀‖ + 2 * δ_s + 1
    have hRp_pos : 0 < R_p := by dsimp [R_p]; linarith [norm_nonneg z₀]
    have hMaps_Lperp : Set.MapsTo L_perp (closedCube3 1) (closedCube3 R_p) := by
      intro x hx i
      rw [hLperp_eq x]
      have hp_norm : ‖p_perp x - z₀‖ ≤ 2 * δ_s := by
        have hdiff : p_perp x - z₀ = (δ_s * x 0) • e₁ + (δ_s * x 1) • e₂ := by
          dsimp [p_perp]; abel
        rw [hdiff]
        calc ‖(δ_s * x 0) • e₁ + (δ_s * x 1) • e₂‖
            ≤ ‖(δ_s * x 0) • e₁‖ + ‖(δ_s * x 1) • e₂‖ := norm_add_le _ _
          _ = δ_s * |x 0| + δ_s * |x 1| := by
              rw [norm_smul, norm_smul, he₁_norm, he₂_norm, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_mul, abs_mul, abs_of_pos hδs_pos]; ring
          _ ≤ δ_s * 1 + δ_s * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (hx 0) (le_of_lt hδs_pos))
              (mul_le_mul_of_nonneg_left (hx 1) (le_of_lt hδs_pos))
          _ = 2 * δ_s := by ring
      have hp_tot : ‖p_perp x‖ ≤ ‖z₀‖ + 2 * δ_s := by
        calc ‖p_perp x‖ = ‖z₀ + (p_perp x - z₀)‖ := by congr 1; abel
          _ ≤ ‖z₀‖ + ‖p_perp x - z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 2 * δ_s := by linarith
      dsimp [R_p]; linarith [hCoordLeNorm (p_perp x) i]
    let G_g : R3 → R3 := fun z => BraidClosure.mkR3 (g z) 0 0
    have hPA_Gg : IsPiecewiseAffineMapOn (closedCube3 R_p) G_g :=
      hLat.2.2.2 (closedCube3 R_p) _ g _ _ (hSingleCubePart R_p hRp_pos) hg hPA0 hPA0
    obtain ⟨_, cells_1, hPart_1, hAff_1⟩ :=
      _hTK.1 (closedCube3 1) (closedCube3 R_p) L_perp G_g hPA_Lperp hMaps_Lperp hPA_Gg
    have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ := by
      refine ⟨hCont_φ.continuousOn, cells_1, hPart_1, fun Q hQ => ?_⟩
      obtain ⟨B_Q, hBQ⟩ := hAff_1 Q hQ
      let C_lin : R3 →ₗ[ℝ] R3 := {
        toFun := fun x =>
          (δ_s * x 0) • e₁ + (δ_s * x 1) • e₂ + ((B_Q.linear x) 0 + δ_s * x 2) • u_dir
        map_add' := fun x y => by
          rw [map_add]
          change (δ_s * (x 0 + y 0)) • e₁ + (δ_s * (x 1 + y 1)) • e₂ +
            ((B_Q.linear x) 0 + (B_Q.linear y) 0 + δ_s * (x 2 + y 2)) • u_dir = _
          rw [mul_add, mul_add, mul_add, add_smul, add_smul]
          have h3 : ((B_Q.linear x) 0 + (B_Q.linear y) 0 + (δ_s * x 2 + δ_s * y 2)) • u_dir =
              ((B_Q.linear x) 0 + δ_s * x 2) • u_dir + ((B_Q.linear y) 0 + δ_s * y 2) • u_dir := by
            rw [← add_smul]; congr 1; ring
          rw [h3]; abel
        map_smul' := fun r x => by
          rw [map_smul]
          change (δ_s * (r * x 0)) • e₁ + (δ_s * (r * x 1)) • e₂ +
            (r * (B_Q.linear x) 0 + δ_s * (r * x 2)) • u_dir = _
          simp only [RingHom.id_apply, smul_add, smul_smul]; congr 2 <;> ring
      }
      let c_const : R3 := z₀ + ((B_Q 0) 0 - t_star) • u_dir
      refine ⟨C_lin.toAffineMap + AffineMap.const ℝ R3 c_const, fun x hx => ?_⟩
      have hg_x : g (p_perp x) = (B_Q.linear x) 0 + (B_Q 0) 0 := by
        have h1 : G_g (L_perp x) = B_Q x := hBQ hx
        have h2 : (G_g (L_perp x)) 0 = g (p_perp x) := by
          dsimp [G_g]; rw [hMk0, hLperp_eq]
        have h3 : B_Q x = B_Q.linear x + B_Q 0 := by
          simpa only [zero_add] using hAffAdd B_Q 0 x
        rw [← h2, h1, h3]; rfl
      change p_perp x + ((g (p_perp x) - t_star) + δ_s * x 2) • u_dir = C_lin x + c_const
      rw [hg_x]
      dsimp [p_perp, C_lin, c_const]
      have h4 : ((B_Q.linear x) 0 + (B_Q 0) 0 - t_star + δ_s * x 2) • u_dir =
          ((B_Q.linear x) 0 + δ_s * x 2) • u_dir + ((B_Q 0) 0 - t_star) • u_dir := by
        rw [← add_smul]; congr 1; ring
      rw [h4]; abel

    obtain ⟨_, φ_inv', hPL_φ'⟩ :=
      _hPAOpen.1 (closedCube3 1) φ (hCompactCube 1) hPA_φ
        (Function.LeftInverse.injective hLeft_φ).injOn
    have hPA_φinv_U : IsPiecewiseAffineMapOn U φ_inv := by
      refine hPA_congr hPL_φ'.2.1 ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hLeft_φ x, hPL_φ'.2.2.2.2.1 x hx]
    have hPL_φ : IsPLHomeoOn (closedCube3 1) U φ φ_inv :=
      ⟨hPA_φ, hPA_φinv_U,
       fun x hx => ⟨x, hx, rfl⟩,
       by rintro _ ⟨x, hx, rfl⟩; rw [hLeft_φ x]; exact hx,
       fun x _ => hLeft_φ x,
       fun y _ => hRight_φ y⟩
    exact ⟨U, φ, φ_inv, hU_sub_O, hz₀_intU, hPL_φ, hSublvl⟩

  
  
  
  obtain ⟨R_box, Pi0, Pi1, Pi2, hR_box, hBoxInCube, hPA_Pi0, hPA_Pi1, hPA_Pi2,
      hPi_id, hPi_approx⟩ := h_s1

  let r_in : ℝ := 1 - 15 * η / 16
  let r_mid : ℝ := 1 - 29 * η / 32
  let r_cut : ℝ := 1 - 7 * η / 8
  let c_in : ℝ := 1 - 13 * η / 16
  let c_fat : ℝ := 1 - 9 * η / 16
  let δ : ℝ := min (η / 64) (1 / 64)
  have hr_cut_pos : 0 < r_cut := by dsimp [r_cut]; linarith
  have hδ_le_η : δ ≤ η / 64 := min_le_left _ _
  have hδ_le_num : δ ≤ 1 / 64 := min_le_right _ _

  have h_s3 : ∃ (t_neg t_pos : ℝ),
      t_neg ∈ Set.Ioo (-(3 / 8 : ℝ)) (-(5 / 16)) ∧
      t_pos ∈ Set.Ioo (5 / 16 : ℝ) (3 / 8) ∧
      (∀ y₀ ∈ openCube3 R_box, Pi2 y₀ = t_pos →
        ∃ (u_dir : R3) (ε : ℝ),
          u_dir ≠ 0 ∧ 0 < ε ∧ Metric.ball y₀ (3 * ε) ⊆ openCube3 R_box ∧
          ∀ z ∈ Metric.ball y₀ ε, ∀ s : ℝ, ‖s • u_dir‖ < 2 * ε →
            Pi2 (z + s • u_dir) = Pi2 z - s) ∧
      (∀ y₀ ∈ openCube3 R_box, Pi2 y₀ = t_neg →
        ∃ (u_dir : R3) (ε : ℝ),
          u_dir ≠ 0 ∧ 0 < ε ∧ Metric.ball y₀ (3 * ε) ⊆ openCube3 R_box ∧
          ∀ z ∈ Metric.ball y₀ ε, ∀ s : ℝ, ‖s • u_dir‖ < 2 * ε →
            (-Pi2 (z + s • u_dir)) = (-Pi2 z) - s) ∧
      (let M := {y : R3 | y ∈ closedCube3 R_box ∧
          max (|Pi0 y|) (|Pi1 y|) ≤ r_cut ∧ t_neg ≤ Pi2 y ∧ Pi2 y ≤ t_pos}
       let U_M := {y : R3 | y ∈ openCube3 R_box ∧
          max (|Pi0 y|) (|Pi1 y|) < r_cut ∧ t_neg < Pi2 y ∧ Pi2 y < t_pos}
       M ⊆ openCube3 R_box →
       (∀ y₀ ∈ M, max (|Pi0 y₀|) (|Pi1 y₀|) = r_cut →
         y₀ ∈ closure U_M ∧ y₀ ∉ interior M) →
       interior M = U_M ∧
       closure (interior M) = M ∧
       ∃ cells_M : List PolyCell3, IsPolyCellPartition M cells_M) := by
    let Pi_vec : R3 → R3 := fun y => BraidClosure.mkR3 (Pi0 y) (Pi1 y) (Pi2 y)
    obtain ⟨_, cells_Pi, hPart_Pi, hAff_Pi⟩ :=
      hLat.2.2.2 (closedCube3 R_box) _ Pi0 Pi1 Pi2
        (hSingleCubePart R_box hR_box) hPA_Pi0 hPA_Pi1 hPA_Pi2
    let planes_Pi : List (R3 × ℝ) :=
      (cells_Pi.flatten).filter (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))
    let planes : List (R3 × ℝ) := arrGridPlanes R_box 1 ++ planes_Pi
    have hGrid : HasCubeGridPlanes planes R_box 1 := by
      refine ⟨hR_box, le_rfl, ?_, fun p hp => List.mem_append_left _ hp⟩
      intro p hp
      rcases List.mem_append.mp hp with hg | hf
      · simp only [arrGridPlanes, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hg
        rcases hg with ⟨j, k, _, rfl⟩
        intro h0
        have hj : (arrAxisVec j) j = (0 : R3) j := congrArg (fun v : R3 => v j) h0
        fin_cases j <;> simp [arrAxisVec, hMk0, hMk1, hMk2] at hj
      · have hd := (List.mem_filter.mp hf).2
        by_contra h0
        simp [h0] at hd

    have hSpec := hArr planes R_box 1 hGrid
    have hArr1 := hSpec.1
    have hArr4 := hSpec.2.2.2.1
    have hArr5 := hSpec.2.2.2.2.1
    have hArr6 := hSpec.2.2.2.2.2.1
    have hArr9 := hSpec.2.2.2.2.2.2.2.2.1
    have hArr10 := hSpec.2.2.2.2.2.2.2.2.2.1
    clear hSpec

    have hRelSubClosed : ∀ τ ∈ arrRealizable planes R_box,
        arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := fun τ hτ x hx =>
      (hArr5 τ hτ x hx.1).mpr (hx.2 ▸ hArr1 τ)

    have hFaceAff : ∀ τ ∈ arrRealizable planes R_box,
        ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Pi_vec A (arrClosedFace planes R_box τ) := by
      intro τ hτ
      have hNe : (arrRelInt planes R_box τ).Nonempty := by
        by_contra hE
        rw [Set.not_nonempty_iff_eq_empty] at hE
        simp [arrRealizable, hE] at hτ
      obtain ⟨z_τ, hz_cube, hz_sign⟩ := hNe
      have hz_mem := hz_cube
      rw [hPart_Pi.2.2] at hz_mem
      rcases hz_mem with ⟨H_τ, hH_τ, hz_H⟩
      obtain ⟨A, hA⟩ := hAff_Pi H_τ hH_τ
      have hSub_H : arrClosedFace planes R_box τ ⊆ polyCellSet H_τ := by
        intro x hx p hp
        by_cases hp0 : p.1 = 0
        · have hz_p := hz_H p hp
          rw [hp0, inner_zero_left] at hz_p ⊢
          exact hz_p
        · have hp_mem : p ∈ planes :=
            List.mem_append_right _
              (List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H_τ, hH_τ, hp⟩, by simp [hp0]⟩)
          obtain ⟨idx, hidx, hp_eq⟩ := List.mem_iff_getElem.mp hp_mem
          let i : Fin planes.length := ⟨idx, hidx⟩
          have hz_le : inner ℝ (planes[i.val]'i.isLt).1 z_τ ≤ (planes[i.val]'i.isLt).2 := by
            change inner ℝ (planes[idx]'hidx).1 z_τ ≤ (planes[idx]'hidx).2
            rw [hp_eq]; exact hz_H p hp
          have hτ_ne2 : τ i ≠ 2 := by
            rw [← hz_sign]
            dsimp [arrPtSign]
            split_ifs with hlt heq
            · decide
            · decide
            · exfalso; exact heq (le_antisymm hz_le (not_lt.mp hlt))
          have hx_le := (hx.2 i).1 hτ_ne2
          change inner ℝ (planes[idx]'hidx).1 x ≤ (planes[idx]'hidx).2 at hx_le
          rwa [hp_eq] at hx_le
      exact ⟨A, hA.mono hSub_H⟩

    let S_vals : Finset ℝ :=
      (arrRealizable planes R_box).image (fun τ => Pi2 (arrBary planes R_box τ))
    obtain ⟨t_neg, ht_neg, ht_neg_not⟩ :=
      (Set.Ioo_infinite (by norm_num : -(3 / 8 : ℝ) < -(5 / 16))).exists_notMem_finset S_vals
    obtain ⟨t_pos, ht_pos, ht_pos_not⟩ :=
      (Set.Ioo_infinite (by norm_num : (5 / 16 : ℝ) < 3 / 8)).exists_notMem_finset S_vals

    have hArrSlope : ∀ (t_star σ : ℝ),
        t_star ∉ S_vals → (σ = 1 ∨ σ = -1) →
        ∀ y₀ ∈ openCube3 R_box, Pi2 y₀ = t_star →
        ∃ (u_dir : R3) (ε : ℝ),
          u_dir ≠ 0 ∧ 0 < ε ∧ Metric.ball y₀ (3 * ε) ⊆ openCube3 R_box ∧
          ∀ z ∈ Metric.ball y₀ ε, ∀ s : ℝ, ‖s • u_dir‖ < 2 * ε →
            Pi2 (z + s • u_dir) = Pi2 z + σ * s := by
      intro t_star σ ht_not hσ y₀ hy₀ hPi_y₀
      have hy₀_cl : y₀ ∈ closedCube3 R_box := fun i => le_of_lt (hy₀ i)
      let τ₀ := arrPtSign planes y₀
      obtain ⟨hτ₀, hy₀_rel⟩ := hArr4 y₀ hy₀_cl
      let b₀ := arrBary planes R_box τ₀
      have hb₀_rel : b₀ ∈ arrRelInt planes R_box τ₀ := (hArr10 τ₀ hτ₀).2.2.1
      have hb₀_in_S : Pi2 b₀ ∈ S_vals := Finset.mem_image_of_mem _ hτ₀
      let Δ : ℝ := Pi2 b₀ - Pi2 y₀
      have hΔ_ne : Δ ≠ 0 := by
        intro h0
        have heq : Pi2 b₀ = t_star := by dsimp [Δ] at h0; linarith
        exact ht_not (heq ▸ hb₀_in_S)
      let v₀ : R3 := b₀ - y₀
      have hv₀_ne : v₀ ≠ 0 := fun h0 => hΔ_ne (by
        have hb : b₀ = y₀ := sub_eq_zero.mp h0
        dsimp [Δ]; rw [hb, sub_self])
      have hv₀_dir : v₀ ∈ arrDirSubmod planes τ₀ := by
        intro i hi
        have hy_eq : inner ℝ (planes[i.val]'i.isLt).1 y₀ = (planes[i.val]'i.isLt).2 := by
          have hs : arrPtSign planes y₀ i = 1 := hi
          dsimp [arrPtSign] at hs
          split_ifs at hs with h1 h2
          · exact absurd hs (by decide)
          · exact h2
          · exact absurd hs (by decide)
        have hb_eq : inner ℝ (planes[i.val]'i.isLt).1 b₀ = (planes[i.val]'i.isLt).2 := by
          have hs : arrPtSign planes b₀ i = 1 := by rw [hb₀_rel.2]; exact hi
          dsimp [arrPtSign] at hs
          split_ifs at hs with h1 h2
          · exact absurd hs (by decide)
          · exact h2
          · exact absurd hs (by decide)
        dsimp [v₀]; rw [inner_sub_right, hb_eq, hy_eq, sub_self]
      let u_dir : R3 := (σ * Δ⁻¹) • v₀
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hu_ne : u_dir ≠ 0 :=
        smul_ne_zero (mul_ne_zero hσ_ne (inv_ne_zero hΔ_ne)) hv₀_ne
      have hu_dir_sub : u_dir ∈ arrDirSubmod planes τ₀ := Submodule.smul_mem _ _ hv₀_dir
      obtain ⟨ε₀, hε₀_pos, hBall_sign, _⟩ := hArr9 τ₀ hτ₀ y₀ hy₀_rel
      obtain ⟨r_cube, hr_cube_pos, hBall_cube⟩ :=
        Metric.isOpen_iff.mp (hOpenCube R_box) y₀ hy₀
      let ε : ℝ := (1 / 3) * min ε₀ r_cube
      have hε_pos : 0 < ε := mul_pos (by norm_num) (lt_min hε₀_pos hr_cube_pos)
      have h3ε_le_ε₀ : 3 * ε ≤ ε₀ := by
        dsimp [ε]; linarith [min_le_left ε₀ r_cube]
      have h3ε_le_rcube : 3 * ε ≤ r_cube := by
        dsimp [ε]; linarith [min_le_right ε₀ r_cube]
      have hBall3_sub : Metric.ball y₀ (3 * ε) ⊆ openCube3 R_box :=
        fun y hy => hBall_cube (Metric.ball_subset_ball h3ε_le_rcube hy)
      refine ⟨u_dir, ε, hu_ne, hε_pos, hBall3_sub, fun z hz s hs => ?_⟩
      let z' : R3 := z + s • u_dir
      have hz_3ε : z ∈ Metric.ball y₀ (3 * ε) :=
        Metric.ball_subset_ball (by linarith) hz
      have hz'_3ε : z' ∈ Metric.ball y₀ (3 * ε) := by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have hsplit : z' - y₀ = (z - y₀) + s • u_dir := by dsimp [z']; abel
        rw [hsplit]
        calc ‖(z - y₀) + s • u_dir‖ ≤ ‖z - y₀‖ + ‖s • u_dir‖ := norm_add_le _ _
          _ < ε + 2 * ε := add_lt_add hz hs
          _ = 3 * ε := by ring
      have hz_cl : z ∈ closedCube3 R_box := fun i => le_of_lt (hBall3_sub hz_3ε i)
      have hz'_cl : z' ∈ closedCube3 R_box := fun i => le_of_lt (hBall3_sub hz'_3ε i)
      have hz_ε₀ : z ∈ Metric.ball y₀ ε₀ := Metric.ball_subset_ball h3ε_le_ε₀ hz_3ε
      have hz'_ε₀ : z' ∈ Metric.ball y₀ ε₀ := Metric.ball_subset_ball h3ε_le_ε₀ hz'_3ε
      have hle_z := hBall_sign z ⟨hz_ε₀, hz_cl⟩
      have hle_z' := hBall_sign z' ⟨hz'_ε₀, hz'_cl⟩
      have hSign_eq : arrPtSign planes z' = arrPtSign planes z := by
        funext i
        by_cases hτi : τ₀ i = 1
        · have h0 : inner ℝ (planes[i.val]'i.isLt).1 u_dir = 0 := hu_dir_sub i hτi
          have hin : inner ℝ (planes[i.val]'i.isLt).1 z' = inner ℝ (planes[i.val]'i.isLt).1 z := by
            dsimp [z']; rw [inner_add_right, inner_smul_right, h0, mul_zero, add_zero]
          dsimp [arrPtSign]; rw [hin]
        · rcases hle_z i with h1 | h1
          · rcases hle_z' i with h2 | h2
            · rw [← h1, ← h2]
            · exact absurd h2 hτi
          · exact absurd h1 hτi
      let τ_z := arrPtSign planes z
      obtain ⟨hτ_z, hz_rel⟩ := hArr4 z hz_cl
      have hz'_rel : z' ∈ arrRelInt planes R_box τ_z := ⟨hz'_cl, hSign_eq⟩
      have hSub_face : arrClosedFace planes R_box τ₀ ⊆ arrClosedFace planes R_box τ_z :=
        (hArr6 τ₀ hτ₀ τ_z hτ_z).mpr hle_z
      have hy₀_f : y₀ ∈ arrClosedFace planes R_box τ_z :=
        hSub_face (hRelSubClosed τ₀ hτ₀ hy₀_rel)
      have hb₀_f : b₀ ∈ arrClosedFace planes R_box τ_z :=
        hSub_face (hRelSubClosed τ₀ hτ₀ hb₀_rel)
      have hz_f : z ∈ arrClosedFace planes R_box τ_z := hRelSubClosed τ_z hτ_z hz_rel
      have hz'_f : z' ∈ arrClosedFace planes R_box τ_z := hRelSubClosed τ_z hτ_z hz'_rel
      obtain ⟨A, hA⟩ := hFaceAff τ_z hτ_z
      have hPi2_A : ∀ w ∈ arrClosedFace planes R_box τ_z, Pi2 w = (A w) 2 := fun w hw => by
        have h := congrArg (fun q : R3 => q 2) (hA hw)
        simpa only [Pi_vec, hMk2] using h
      have hLin_v₀ : (A.linear v₀) 2 = Δ := by
        have hb_sum : b₀ = y₀ + v₀ := by dsimp [v₀]; abel
        have h1 : Pi2 b₀ = (A (y₀ + v₀)) 2 := by rw [← hb_sum]; exact hPi2_A b₀ hb₀_f
        rw [hAffAdd A y₀ v₀] at h1
        have h2 : (A.linear v₀ + A y₀) 2 = (A.linear v₀) 2 + (A y₀) 2 := rfl
        rw [h2, ← hPi2_A y₀ hy₀_f] at h1
        dsimp [Δ]; linarith
      have hLin_udir : (A.linear u_dir) 2 = σ := by
        dsimp [u_dir]; rw [map_smul]
        change (σ * Δ⁻¹) * (A.linear v₀) 2 = σ
        rw [hLin_v₀, inv_mul_cancel_right₀ hΔ_ne]
      have hz'_A := hPi2_A z' hz'_f
      dsimp [z'] at hz'_A
      rw [hAffAdd A z (s • u_dir), map_smul] at hz'_A
      have h3 : (s • A.linear u_dir + A z) 2 = s * (A.linear u_dir) 2 + (A z) 2 := rfl
      rw [h3, hLin_udir, ← hPi2_A z hz_f] at hz'_A
      linarith

    have hSlopePos : ∀ y₀ ∈ openCube3 R_box, Pi2 y₀ = t_pos →
        ∃ (u_dir : R3) (ε : ℝ),
          u_dir ≠ 0 ∧ 0 < ε ∧ Metric.ball y₀ (3 * ε) ⊆ openCube3 R_box ∧
          ∀ z ∈ Metric.ball y₀ ε, ∀ s : ℝ, ‖s • u_dir‖ < 2 * ε →
            Pi2 (z + s • u_dir) = Pi2 z - s := by
      intro y₀ hy₀ hEq
      obtain ⟨u_dir, ε, hu, hε, hB, hS⟩ := hArrSlope t_pos (-1) ht_pos_not (Or.inr rfl) y₀ hy₀ hEq
      exact ⟨u_dir, ε, hu, hε, hB, fun z hz s hs => by linarith [hS z hz s hs]⟩

    have hSlopeNeg : ∀ y₀ ∈ openCube3 R_box, Pi2 y₀ = t_neg →
        ∃ (u_dir : R3) (ε : ℝ),
          u_dir ≠ 0 ∧ 0 < ε ∧ Metric.ball y₀ (3 * ε) ⊆ openCube3 R_box ∧
          ∀ z ∈ Metric.ball y₀ ε, ∀ s : ℝ, ‖s • u_dir‖ < 2 * ε →
            (-Pi2 (z + s • u_dir)) = (-Pi2 z) - s := by
      intro y₀ hy₀ hEq
      obtain ⟨u_dir, ε, hu, hε, hB, hS⟩ := hArrSlope t_neg 1 ht_neg_not (Or.inl rfl) y₀ hy₀ hEq
      exact ⟨u_dir, ε, hu, hε, hB, fun z hz s hs => by linarith [hS z hz s hs]⟩

    refine ⟨t_neg, t_pos, ht_neg, ht_pos, hSlopePos, hSlopeNeg, ?_⟩
    intro M U_M hM_in_cube hRim
    have hOpen_UM : IsOpen U_M :=
      (hOpenCube R_box).inter
        ((isOpen_lt (hPA_Pi0.1.abs.max hPA_Pi1.1.abs) continuous_const).inter
          ((isOpen_lt continuous_const hPA_Pi2.1).inter (isOpen_lt hPA_Pi2.1 continuous_const)))
    have hClosed_M : IsClosed M :=
      (hClosedCube R_box).inter
        ((isClosed_le (hPA_Pi0.1.abs.max hPA_Pi1.1.abs) continuous_const).inter
          ((isClosed_le continuous_const hPA_Pi2.1).inter (isClosed_le hPA_Pi2.1 continuous_const)))
    have hUM_sub_M : U_M ⊆ M := fun y hy =>
      ⟨fun i => le_of_lt (hy.1 i), le_of_lt hy.2.1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2⟩
    have hUM_sub_int : U_M ⊆ interior M := interior_maximal hUM_sub_M hOpen_UM
    have hGap_t : 0 < t_pos - t_neg := by linarith [ht_neg.2, ht_pos.1]

    have hBdryAnalysis : ∀ y₀ ∈ M,
        y₀ ∈ closure U_M ∧ (y₀ ∈ interior M → y₀ ∈ U_M) := by
      intro y₀ hy₀
      have hy₀_open : y₀ ∈ openCube3 R_box := hM_in_cube hy₀
      rcases lt_or_eq_of_le hy₀.2.1 with hlat_lt | hlat_eq
      · rcases lt_or_eq_of_le hy₀.2.2.2 with hhi_lt | hhi_eq
        · rcases lt_or_eq_of_le hy₀.2.2.1 with hlo_lt | hlo_eq
          · have hy₀_UM : y₀ ∈ U_M := ⟨hy₀_open, hlat_lt, hlo_lt, hhi_lt⟩
            exact ⟨subset_closure hy₀_UM, fun _ => hy₀_UM⟩
          · obtain ⟨u_dir, ε, hu_ne, hε, _, hS⟩ := hSlopeNeg y₀ hy₀_open hlo_eq.symm
            have hu_pos : 0 < ‖u_dir‖ := norm_pos_iff.mpr hu_ne
            let O_lat : Set R3 := {y : R3 | y ∈ openCube3 R_box ∧ max (|Pi0 y|) (|Pi1 y|) < r_cut}
            have hOpen_lat : IsOpen O_lat :=
              (hOpenCube R_box).inter (isOpen_lt (hPA_Pi0.1.abs.max hPA_Pi1.1.abs) continuous_const)
            obtain ⟨r_lat, hr_lat, hBall_lat⟩ := Metric.isOpen_iff.mp hOpen_lat y₀ ⟨hy₀_open, hlat_lt⟩
            refine ⟨Metric.mem_closure_iff.mpr fun r hr => ?_, fun hint => ?_⟩
            · let B_s : ℝ := min (min r r_lat) (2 * ε)
              have hBs_pos : 0 < B_s := lt_min (lt_min hr hr_lat) (by linarith)
              let s : ℝ := min ((t_pos - t_neg) / 2) (B_s / (2 * ‖u_dir‖))
              have hs_pos : 0 < s := lt_min (by linarith) (div_pos hBs_pos (by linarith))
              have hs_norm : ‖s • u_dir‖ < B_s := by
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
                have hle : s ≤ B_s / (2 * ‖u_dir‖) := min_le_right _ _
                calc s * ‖u_dir‖ ≤ (B_s / (2 * ‖u_dir‖)) * ‖u_dir‖ :=
                    mul_le_mul_of_nonneg_right hle (le_of_lt hu_pos)
                  _ = B_s / 2 := by field_simp [ne_of_gt hu_pos]
                  _ < B_s := by linarith
              have hs_gap : s < t_pos - t_neg :=
                lt_of_le_of_lt (min_le_left _ _) (by linarith)
              let z' : R3 := y₀ + s • u_dir
              have hdist : dist y₀ z' < r := by
                rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
                exact lt_of_lt_of_le hs_norm (le_trans (min_le_left _ _) (min_le_left _ _))
              have hz'_lat : z' ∈ O_lat := hBall_lat (by
                rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
                exact lt_of_lt_of_le hs_norm (le_trans (min_le_left _ _) (min_le_right _ _)))
              have hPi_z' : Pi2 z' = t_neg + s := by
                have h := hS y₀ (Metric.mem_ball_self hε) s
                  (lt_of_lt_of_le hs_norm (min_le_right _ _))
                rw [← hlo_eq] at h; dsimp [z']; linarith
              exact ⟨z', ⟨hz'_lat.1, hz'_lat.2, by linarith, by linarith⟩, hdist⟩
            · exfalso
              obtain ⟨r_inM, hr_inM, hBall_M⟩ :=
                Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
              let B_s : ℝ := min r_inM (2 * ε)
              have hBs_pos : 0 < B_s := lt_min hr_inM (by linarith)
              let s₀ : ℝ := B_s / (2 * ‖u_dir‖)
              have hs₀_pos : 0 < s₀ := div_pos hBs_pos (by linarith)
              have hs₀_norm : ‖(-s₀) • u_dir‖ < B_s := by
                rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs₀_pos]
                dsimp [s₀]; field_simp [ne_of_gt hu_pos]; linarith
              let z' : R3 := y₀ + (-s₀) • u_dir
              have hz'_M : z' ∈ M := hBall_M (by
                rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
                exact lt_of_lt_of_le hs₀_norm (min_le_left _ _))
              have hPi_z' : Pi2 z' = t_neg - s₀ := by
                have h := hS y₀ (Metric.mem_ball_self hε) (-s₀)
                  (lt_of_lt_of_le hs₀_norm (min_le_right _ _))
                rw [← hlo_eq] at h; dsimp [z']; linarith
              linarith [hz'_M.2.2.1]
        · obtain ⟨u_dir, ε, hu_ne, hε, _, hS⟩ := hSlopePos y₀ hy₀_open hhi_eq
          have hu_pos : 0 < ‖u_dir‖ := norm_pos_iff.mpr hu_ne
          let O_lat : Set R3 := {y : R3 | y ∈ openCube3 R_box ∧ max (|Pi0 y|) (|Pi1 y|) < r_cut}
          have hOpen_lat : IsOpen O_lat :=
            (hOpenCube R_box).inter (isOpen_lt (hPA_Pi0.1.abs.max hPA_Pi1.1.abs) continuous_const)
          obtain ⟨r_lat, hr_lat, hBall_lat⟩ := Metric.isOpen_iff.mp hOpen_lat y₀ ⟨hy₀_open, hlat_lt⟩
          refine ⟨Metric.mem_closure_iff.mpr fun r hr => ?_, fun hint => ?_⟩
          · let B_s : ℝ := min (min r r_lat) (2 * ε)
            have hBs_pos : 0 < B_s := lt_min (lt_min hr hr_lat) (by linarith)
            let s : ℝ := min ((t_pos - t_neg) / 2) (B_s / (2 * ‖u_dir‖))
            have hs_pos : 0 < s := lt_min (by linarith) (div_pos hBs_pos (by linarith))
            have hs_norm : ‖s • u_dir‖ < B_s := by
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
              have hle : s ≤ B_s / (2 * ‖u_dir‖) := min_le_right _ _
              calc s * ‖u_dir‖ ≤ (B_s / (2 * ‖u_dir‖)) * ‖u_dir‖ :=
                  mul_le_mul_of_nonneg_right hle (le_of_lt hu_pos)
                _ = B_s / 2 := by field_simp [ne_of_gt hu_pos]
                _ < B_s := by linarith
            have hs_gap : s < t_pos - t_neg :=
              lt_of_le_of_lt (min_le_left _ _) (by linarith)
            let z' : R3 := y₀ + s • u_dir
            have hdist : dist y₀ z' < r := by
              rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
              exact lt_of_lt_of_le hs_norm (le_trans (min_le_left _ _) (min_le_left _ _))
            have hz'_lat : z' ∈ O_lat := hBall_lat (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
              exact lt_of_lt_of_le hs_norm (le_trans (min_le_left _ _) (min_le_right _ _)))
            have hPi_z' : Pi2 z' = t_pos - s := by
              have h := hS y₀ (Metric.mem_ball_self hε) s
                (lt_of_lt_of_le hs_norm (min_le_right _ _))
              rw [hhi_eq] at h; exact h
            exact ⟨z', ⟨hz'_lat.1, hz'_lat.2, by linarith, by linarith⟩, hdist⟩
          · exfalso
            obtain ⟨r_inM, hr_inM, hBall_M⟩ :=
              Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
            let B_s : ℝ := min r_inM (2 * ε)
            have hBs_pos : 0 < B_s := lt_min hr_inM (by linarith)
            let s₀ : ℝ := B_s / (2 * ‖u_dir‖)
            have hs₀_pos : 0 < s₀ := div_pos hBs_pos (by linarith)
            have hs₀_norm : ‖(-s₀) • u_dir‖ < B_s := by
              rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs₀_pos]
              dsimp [s₀]; field_simp [ne_of_gt hu_pos]; linarith
            let z' : R3 := y₀ + (-s₀) • u_dir
            have hz'_M : z' ∈ M := hBall_M (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
              exact lt_of_lt_of_le hs₀_norm (min_le_left _ _))
            have hPi_z' : Pi2 z' = t_pos + s₀ := by
              have h := hS y₀ (Metric.mem_ball_self hε) (-s₀)
                (lt_of_lt_of_le hs₀_norm (min_le_right _ _))
              rw [hhi_eq] at h; dsimp [z']; linarith
            linarith [hz'_M.2.2.2]
      · obtain ⟨hCl, hNotInt⟩ := hRim y₀ hy₀ hlat_eq
        exact ⟨hCl, fun hint => absurd hint hNotInt⟩

    have hInt_eq : interior M = U_M :=
      Set.Subset.antisymm (fun y hy => (hBdryAnalysis y (interior_subset hy)).2 hy) hUM_sub_int
    have hClos_eq : closure (interior M) = M := by
      rw [hInt_eq]
      exact Set.Subset.antisymm (closure_minimal hUM_sub_M hClosed_M)
        (fun y hy => (hBdryAnalysis y hy).1)

    let e₀_std : R3 := BraidClosure.mkR3 1 0 0
    let e₁_std : R3 := BraidClosure.mkR3 0 1 0
    let e₂_std : R3 := BraidClosure.mkR3 0 0 1
    let w_aff : (R3 →ᵃ[ℝ] R3) → Fin 3 → R3 := fun A i =>
      BraidClosure.mkR3 ((A.linear e₀_std) i) ((A.linear e₁_std) i) ((A.linear e₂_std) i)
    let c_aff : (R3 →ᵃ[ℝ] R3) → Fin 3 → ℝ := fun A i => (A 0) i
    have hAffCoord : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3) (i : Fin 3),
        (A x) i = inner ℝ (w_aff A i) x + c_aff A i := by
      intro A x i
      have hx_decomp : x = (x 0) • e₀_std + (x 1) • e₁_std + (x 2) • e₂_std := by
        ext j; fin_cases j <;> simp [e₀_std, e₁_std, e₂_std, hMk0, hMk1, hMk2]
      have hAx : A x = A.linear x + A 0 := by simpa only [zero_add] using hAffAdd A 0 x
      have hLin : A.linear x =
          (x 0) • A.linear e₀_std + (x 1) • A.linear e₁_std + (x 2) • A.linear e₂_std := by
        conv_lhs => rw [hx_decomp]
        rw [map_add, map_add, map_smul, map_smul, map_smul]
      change (A x) i = inner ℝ (w_aff A i) x + (A 0) i
      rw [hAx]
      have h1 : (A.linear x + A 0) i = (A.linear x) i + (A 0) i := rfl
      have h2 : ((x 0) • A.linear e₀_std + (x 1) • A.linear e₁_std + (x 2) • A.linear e₂_std) i =
          x 0 * (A.linear e₀_std) i + x 1 * (A.linear e₁_std) i + x 2 * (A.linear e₂_std) i := rfl
      rw [h1, hLin, h2, hInner]; dsimp [w_aff]; rw [hMk0, hMk1, hMk2]; ring

    let cutCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 := fun A =>
      [(w_aff A 0, r_cut - c_aff A 0), (-w_aff A 0, r_cut + c_aff A 0),
       (w_aff A 1, r_cut - c_aff A 1), (-w_aff A 1, r_cut + c_aff A 1),
       (w_aff A 2, t_pos - c_aff A 2), (-w_aff A 2, -t_neg + c_aff A 2)]
    let seedCells : List PolyCell3 :=
      cells_Pi ++ cells_Pi.attach.map (fun H => cutCell (Classical.choose (hAff_Pi H.1 H.2)))

    obtain ⟨cells_M, hPart_M⟩ := _hTK.2.2.2.2 M R_box seedCells hR_box hClosed_M
      (fun y hy => hy.1) hClos_eq fun Q _ hQ_cube hQ_sign hQ_inter => by
        rw [hInt_eq] at hQ_inter ⊢
        rcases hQ_inter with ⟨z₀, hz₀_intQ, hz₀_UM⟩
        have hz₀_Q : z₀ ∈ polyCellSet Q := interior_subset hz₀_intQ
        have hz₀_cube : z₀ ∈ closedCube3 R_box := hQ_cube hz₀_Q
        rw [hPart_Pi.2.2] at hz₀_cube
        rcases hz₀_cube with ⟨H₀, hH₀, hz₀_H₀⟩
        have hQ_sub_H₀ : polyCellSet Q ⊆ polyCellSet H₀ := by
          intro x hx p hp
          by_cases hp0 : p.1 = 0
          · have h := hz₀_H₀ p hp; rw [hp0, inner_zero_left] at h ⊢; exact h
          · rcases hQ_sign H₀ (List.mem_append_left _ hH₀) p hp hp0 with hle | hge
            · exact hle x hx
            · exfalso
              obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀_intQ)
              have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
              let t : ℝ := r / (2 * ‖p.1‖)
              have ht_pos : 0 < t := div_pos hr (by linarith)
              have hy_in : z₀ - t • p.1 ∈ polyCellSet Q := hBall (by
                rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
                  norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
                dsimp [t]; field_simp [ne_of_gt hp_pos]; linarith)
              have h1 := hge (z₀ - t • p.1) hy_in
              rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
              have h2 := hz₀_H₀ p hp
              have h3 : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hp_pos)
              linarith
        let A₀ : R3 →ᵃ[ℝ] R3 := Classical.choose (hAff_Pi H₀ hH₀)
        have hA₀_eq : Set.EqOn Pi_vec A₀ (polyCellSet H₀) := Classical.choose_spec (hAff_Pi H₀ hH₀)
        have hCut_mem : cutCell A₀ ∈ seedCells :=
          List.mem_append_right _ (List.mem_map.mpr ⟨⟨H₀, hH₀⟩, List.mem_attach _ _, rfl⟩)
        have hStrictProp : ∀ q ∈ cutCell A₀, inner ℝ q.1 z₀ < q.2 →
            ∀ x ∈ interior (polyCellSet Q), inner ℝ q.1 x < q.2 := by
          intro q hq hz₀_lt x hx_int
          by_cases hq0 : q.1 = 0
          · rw [hq0, inner_zero_left] at hz₀_lt ⊢; exact hz₀_lt
          · rcases hQ_sign (cutCell A₀) hCut_mem q hq hq0 with hle | hge
            · obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
              have hq_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq0
              let t : ℝ := r / (2 * ‖q.1‖)
              have ht_pos : 0 < t := div_pos hr (by linarith)
              have hy_in : x + t • q.1 ∈ polyCellSet Q := hBall (by
                rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
                  norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
                dsimp [t]; field_simp [ne_of_gt hq_pos]; linarith)
              have h1 := hle (x + t • q.1) hy_in
              rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
              have h2 : 0 < t * ‖q.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hq_pos)
              linarith
            · exfalso
              linarith [hge z₀ hz₀_Q]
        have hPi_on_Q : ∀ y ∈ polyCellSet Q,
            Pi0 y = inner ℝ (w_aff A₀ 0) y + c_aff A₀ 0 ∧
            Pi1 y = inner ℝ (w_aff A₀ 1) y + c_aff A₀ 1 ∧
            Pi2 y = inner ℝ (w_aff A₀ 2) y + c_aff A₀ 2 := by
          intro y hy
          have hEq := hA₀_eq (hQ_sub_H₀ hy)
          have h0 : Pi0 y = (A₀ y) 0 := by simpa only [Pi_vec, hMk0] using congrArg (fun v : R3 => v 0) hEq
          have h1 : Pi1 y = (A₀ y) 1 := by simpa only [Pi_vec, hMk1] using congrArg (fun v : R3 => v 1) hEq
          have h2 : Pi2 y = (A₀ y) 2 := by simpa only [Pi_vec, hMk2] using congrArg (fun v : R3 => v 2) hEq
          exact ⟨h0.trans (hAffCoord A₀ y 0), h1.trans (hAffCoord A₀ y 1), h2.trans (hAffCoord A₀ y 2)⟩
        obtain ⟨hz₀_0, hz₀_1, hz₀_2⟩ := hPi_on_Q z₀ hz₀_Q
        rcases abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hz₀_UM.2.1) with ⟨hz₀_0a, hz₀_0b⟩
        rcases abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hz₀_UM.2.1) with ⟨hz₀_1a, hz₀_1b⟩
        intro x hx_int
        have hx_Q : x ∈ polyCellSet Q := interior_subset hx_int
        obtain ⟨hx_0, hx_1, hx_2⟩ := hPi_on_Q x hx_Q
        have hx_openCube : x ∈ openCube3 R_box := by
          have hSubInt : interior (polyCellSet Q) ⊆ interior (closedCube3 R_box) := interior_mono hQ_cube
          have hBoxEq : closedCube3 R_box =
              closedBox3 (BraidClosure.mkR3 (-R_box) (-R_box) (-R_box)) (BraidClosure.mkR3 R_box R_box R_box) := by
            ext w; simp only [closedCube3, closedBox3, Set.mem_ofPred_eq]
            refine forall_congr' fun i => ?_
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2, abs_le]
          have hIntCube := hSubInt hx_int
          rw [hBoxEq, (hIntBox _ _ (fun i => by fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] <;> linarith)).1] at hIntCube
          intro i
          have hi := hIntCube i
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] at hi <;> exact abs_lt.mpr hi
        have hc1 := hStrictProp (w_aff A₀ 0, r_cut - c_aff A₀ 0) (by simp [cutCell]) (by linarith) x hx_int
        have hc2 := hStrictProp (-w_aff A₀ 0, r_cut + c_aff A₀ 0) (by simp [cutCell])
          (by rw [inner_neg_left]; linarith) x hx_int
        have hc3 := hStrictProp (w_aff A₀ 1, r_cut - c_aff A₀ 1) (by simp [cutCell]) (by linarith) x hx_int
        have hc4 := hStrictProp (-w_aff A₀ 1, r_cut + c_aff A₀ 1) (by simp [cutCell])
          (by rw [inner_neg_left]; linarith) x hx_int
        have hc5 := hStrictProp (w_aff A₀ 2, t_pos - c_aff A₀ 2) (by simp [cutCell])
          (by linarith [hz₀_UM.2.2.2]) x hx_int
        have hc6 := hStrictProp (-w_aff A₀ 2, -t_neg + c_aff A₀ 2) (by simp [cutCell])
          (by rw [inner_neg_left]; linarith [hz₀_UM.2.2.1]) x hx_int
        rw [inner_neg_left] at hc2 hc4 hc6
        exact ⟨hx_openCube,
          max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩),
          by linarith, by linarith⟩
    exact ⟨hInt_eq, hClos_eq, cells_M, hPart_M⟩

  obtain ⟨t_neg, t_pos, ht_neg, ht_pos, hSlopePos, hSlopeNeg, hRegPart⟩ := h_s3

  let M : Set R3 :=
    {y : R3 | y ∈ closedCube3 R_box ∧ max (|Pi0 y|) (|Pi1 y|) ≤ r_cut ∧
      t_neg ≤ Pi2 y ∧ Pi2 y ≤ t_pos}
  let U_M : Set R3 :=
    {y : R3 | y ∈ openCube3 R_box ∧ max (|Pi0 y|) (|Pi1 y|) < r_cut ∧
      t_neg < Pi2 y ∧ Pi2 y < t_pos}
  let O_sub : Set R3 :=
    {u : R3 | r_in < max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) < c_fat ∧ |u 2| < 1 / 2}
  let B_mod : Set R3 :=
    {u : R3 | |u 0| ≤ r_cut ∧ |u 1| ≤ r_cut ∧ t_neg ≤ u 2 ∧ u 2 ≤ t_pos}

  have hOsub_in_Csub : O_sub ⊆ C_sub := fun u hu =>
    ⟨le_of_lt hu.1, le_of_lt hu.2.1, le_of_lt hu.2.2⟩
  have hOsub_in_Box11 : O_sub ⊆ twoHandleBox 1 1 := fun u hu =>
    ⟨le_trans (le_max_left _ _) (le_trans (le_of_lt hu.2.1) (by dsimp [c_fat]; linarith)),
     le_trans (le_max_right _ _) (le_trans (le_of_lt hu.2.1) (by dsimp [c_fat]; linarith)),
     le_trans (le_of_lt hu.2.2) (by norm_num)⟩

  have hCollarIff : ∀ u ∈ O_sub,
      (f u ∈ M ↔ u ∈ B_mod) ∧
      (f u ∈ U_M ↔ |u 0| < r_cut ∧ |u 1| < r_cut ∧ t_neg < u 2 ∧ u 2 < t_pos) := by
    intro u hu
    have hfu_open : f u ∈ openCube3 R_box := hBoxInCube ⟨u, hOsub_in_Box11 hu, rfl⟩
    have hfu_closed : f u ∈ closedCube3 R_box := fun i => le_of_lt (hfu_open i)
    obtain ⟨h0, h1, h2⟩ := hPi_id u (hOsub_in_Csub hu)
    constructor
    · simp only [M, B_mod, Set.mem_ofPred_eq, h0, h1, h2, max_le_iff]
      exact ⟨fun ⟨_, ⟨ha, hb⟩, hc, hd⟩ => ⟨ha, hb, hc, hd⟩,
             fun ⟨ha, hb, hc, hd⟩ => ⟨hfu_closed, ⟨ha, hb⟩, hc, hd⟩⟩
    · simp only [U_M, Set.mem_ofPred_eq, h0, h1, h2, max_lt_iff]
      exact ⟨fun ⟨_, ⟨ha, hb⟩, hc, hd⟩ => ⟨ha, hb, hc, hd⟩,
             fun ⟨ha, hb, hc, hd⟩ => ⟨hfu_open, ⟨ha, hb⟩, hc, hd⟩⟩

  
  
  
  have hOpen_Osub : IsOpen O_sub :=
    (isOpen_lt continuous_const ((hContCoord 0).abs.max (hContCoord 1).abs)).inter
      ((isOpen_lt ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isOpen_lt (hContCoord 2).abs continuous_const))

  have h_s4 : ∀ u₀ : R3, max (|u₀ 0|) (|u₀ 1|) = r_cut → t_neg ≤ u₀ 2 → u₀ 2 ≤ t_pos →
      (f u₀ ∈ closure U_M ∧ f u₀ ∉ interior M) ∧
      (∃ (g_box : R3 → ℝ) (u_dir : R3) (ε : ℝ),
        IsGlobalPA g_box ∧
        u_dir ≠ 0 ∧
        0 < ε ∧
        g_box u₀ = 1 ∧
        {u : R3 | g_box u ≤ 1} = B_mod ∧
        Metric.ball u₀ (3 * ε) ⊆ O_sub ∧
        ∀ z ∈ Metric.ball u₀ ε, ∀ s : ℝ, ‖s • u_dir‖ < 2 * ε →
          g_box (z + s • u_dir) = g_box z - s) ∧
      (∀ (U_u : Set R3) (φ_u φ_u_inv : R3 → R3),
        U_u ⊆ O_sub →
        u₀ ∈ interior U_u →
        IsPLHomeoOn (closedCube3 1) U_u φ_u φ_u_inv →
        U_u ∩ B_mod = φ_u '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} →
        ∃ (U : Set R3) (φ φ_inv : R3 → R3),
          f u₀ ∈ interior U ∧
          IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
          U ∩ M = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}) := by
    intro u₀ hu₀_max hu₀_lo hu₀_hi
    have hu₀_Osub : u₀ ∈ O_sub := by
      refine ⟨by rw [hu₀_max]; dsimp [r_in, r_cut]; linarith,
              by rw [hu₀_max]; dsimp [r_cut, c_fat]; linarith,
              abs_lt.mpr ⟨by linarith [ht_neg.1], by linarith [ht_pos.2]⟩⟩
    let z_mid : ℝ := (t_pos + t_neg) / 2
    let z_rad : ℝ := (t_pos - t_neg) / 2
    have hz_rad_pos : 0 < z_rad := by dsimp [z_rad]; linarith [ht_neg.2, ht_pos.1]

    have hRimReg : f u₀ ∈ closure U_M ∧ f u₀ ∉ interior M := by
      refine ⟨mem_closure_iff.mpr fun V hOpenV hfuV => ?_, fun hint => ?_⟩
      · have hOpenW : IsOpen (f ⁻¹' V ∩ O_sub) := (hOpenV.preimage hCont_f).inter hOpen_Osub
        obtain ⟨ρ, hρ_pos, hBallW⟩ := Metric.isOpen_iff.mp hOpenW u₀ ⟨hfuV, hu₀_Osub⟩
        let c_ctr : R3 := BraidClosure.mkR3 0 0 z_mid
        have hden_pos : 0 < ‖c_ctr - u₀‖ + 1 := by linarith [norm_nonneg (c_ctr - u₀)]
        let θ : ℝ := min (1 / 2) (ρ / (2 * (‖c_ctr - u₀‖ + 1)))
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hρ_pos (by linarith))
        have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let u_θ : R3 := u₀ + θ • (c_ctr - u₀)
        have hu_θ_W : u_θ ∈ f ⁻¹' V ∩ O_sub := hBallW (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
          have hle : θ ≤ ρ / (2 * (‖c_ctr - u₀‖ + 1)) := min_le_right _ _
          calc θ * ‖c_ctr - u₀‖ < θ * (‖c_ctr - u₀‖ + 1) := by nlinarith
            _ ≤ (ρ / (2 * (‖c_ctr - u₀‖ + 1))) * (‖c_ctr - u₀‖ + 1) :=
                mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
            _ = ρ / 2 := by field_simp [ne_of_gt hden_pos]
            _ < ρ := by linarith)
        have hu_θ_0 : |u_θ 0| < r_cut := by
          have hval : u_θ 0 = (1 - θ) * u₀ 0 := by
            change u₀ 0 + θ * (c_ctr 0 - u₀ 0) = _; dsimp [c_ctr]; rw [hMk0]; ring
          have hu0_le : |u₀ 0| ≤ r_cut := by rw [← hu₀_max]; exact le_max_left _ _
          rw [hval, abs_mul, abs_of_pos (by linarith : 0 < 1 - θ)]
          nlinarith
        have hu_θ_1 : |u_θ 1| < r_cut := by
          have hval : u_θ 1 = (1 - θ) * u₀ 1 := by
            change u₀ 1 + θ * (c_ctr 1 - u₀ 1) = _; dsimp [c_ctr]; rw [hMk1]; ring
          have hu1_le : |u₀ 1| ≤ r_cut := by rw [← hu₀_max]; exact le_max_right _ _
          rw [hval, abs_mul, abs_of_pos (by linarith : 0 < 1 - θ)]
          nlinarith
        have hu_θ_2 : t_neg < u_θ 2 ∧ u_θ 2 < t_pos := by
          have hval : u_θ 2 = (1 - θ) * u₀ 2 + θ * z_mid := by
            change u₀ 2 + θ * (c_ctr 2 - u₀ 2) = _; dsimp [c_ctr]; rw [hMk2]; ring
          rw [hval]; dsimp [z_mid]
          exact ⟨by nlinarith [ht_neg.2, ht_pos.1], by nlinarith [ht_neg.2, ht_pos.1]⟩
        exact ⟨f u_θ, hu_θ_W.1, (hCollarIff u_θ hu_θ_W.2).2.mpr ⟨hu_θ_0, hu_θ_1, hu_θ_2⟩⟩
      · have hOpenW : IsOpen (f ⁻¹' (interior M) ∩ O_sub) :=
          (isOpen_interior.preimage hCont_f).inter hOpen_Osub
        obtain ⟨ρ, hρ_pos, hBallW⟩ := Metric.isOpen_iff.mp hOpenW u₀ ⟨hint, hu₀_Osub⟩
        have hden_pos : 0 < ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
        let θ : ℝ := ρ / (2 * (‖u₀‖ + 1))
        have hθ_pos : 0 < θ := div_pos hρ_pos (by linarith)
        let u_out : R3 := u₀ + θ • u₀
        have hu_out_W : u_out ∈ f ⁻¹' (interior M) ∩ O_sub := hBallW (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
          calc θ * ‖u₀‖ < θ * (‖u₀‖ + 1) := by nlinarith
            _ = ρ / 2 := by dsimp [θ]; field_simp [ne_of_gt hden_pos]
            _ < ρ := by linarith)
        have hBmod := (hCollarIff u_out hu_out_W.2).1.mp (interior_subset hu_out_W.1)
        have h0_eq : |u_out 0| = (1 + θ) * |u₀ 0| := by
          have hv : u_out 0 = (1 + θ) * u₀ 0 := by change u₀ 0 + θ * u₀ 0 = _; ring
          rw [hv, abs_mul, abs_of_pos (by linarith)]
        have h1_eq : |u_out 1| = (1 + θ) * |u₀ 1| := by
          have hv : u_out 1 = (1 + θ) * u₀ 1 := by change u₀ 1 + θ * u₀ 1 = _; ring
          rw [hv, abs_mul, abs_of_pos (by linarith)]
        rcases le_max_iff.mp (le_of_eq hu₀_max.symm) with h0_big | h1_big
        · have : r_cut < |u_out 0| := by rw [h0_eq]; nlinarith
          linarith [hBmod.1]
        · have : r_cut < |u_out 1| := by rw [h1_eq]; nlinarith
          linarith [hBmod.2.1]

    have hGaugeEx : ∃ (g_box : R3 → ℝ) (u_dir : R3) (ε : ℝ),
        IsGlobalPA g_box ∧
        u_dir ≠ 0 ∧
        0 < ε ∧
        g_box u₀ = 1 ∧
        {u : R3 | g_box u ≤ 1} = B_mod ∧
        Metric.ball u₀ (3 * ε) ⊆ O_sub ∧
        ∀ z ∈ Metric.ball u₀ ε, ∀ s : ℝ, ‖s • u_dir‖ < 2 * ε →
          g_box (z + s • u_dir) = g_box z - s := by
      let g_box : R3 → ℝ := fun u =>
        max (|u 0| / r_cut) (max (|u 1| / r_cut) (|u 2 - z_mid| / z_rad))
      have hAbsPA : ∀ (w : R3) (c R : ℝ),
          IsGlobalPA (fun u => |inner ℝ w u + c| / R) := by
        intro w c R
        have hAff : IsGlobalPA (fun u => inner ℝ w u + c) := hLat.1 w c
        have hNeg : IsGlobalPA (fun u => -(inner ℝ w u + c)) := by
          simpa only [neg_one_mul] using hLat.2.1 (-1) _ hAff
        have hAbs : IsGlobalPA (fun u => |inner ℝ w u + c|) := by
          have hEq : (fun u => |inner ℝ w u + c|) =
              (fun u => max (inner ℝ w u + c) (-(inner ℝ w u + c))) := by
            funext u; exact abs_eq_max_neg
          rw [hEq]; exact (hLat.2.2.1 _ _ hAff hNeg).2.2.1
        simpa only [div_eq_inv_mul] using hLat.2.1 (R⁻¹) _ hAbs
      have hPA_t0 : IsGlobalPA (fun u => |u 0| / r_cut) := by
        have h := hAbsPA (BraidClosure.mkR3 1 0 0) 0 r_cut
        have hEq : (fun u : R3 => |inner ℝ (BraidClosure.mkR3 1 0 0) u + 0| / r_cut) =
            (fun u : R3 => |u 0| / r_cut) := by
          funext u; rw [hInner, hMk0, hMk1, hMk2]; ring_nf
        rwa [hEq] at h
      have hPA_t1 : IsGlobalPA (fun u => |u 1| / r_cut) := by
        have h := hAbsPA (BraidClosure.mkR3 0 1 0) 0 r_cut
        have hEq : (fun u : R3 => |inner ℝ (BraidClosure.mkR3 0 1 0) u + 0| / r_cut) =
            (fun u : R3 => |u 1| / r_cut) := by
          funext u; rw [hInner, hMk0, hMk1, hMk2]; ring_nf
        rwa [hEq] at h
      have hPA_t2 : IsGlobalPA (fun u => |u 2 - z_mid| / z_rad) := by
        have h := hAbsPA (BraidClosure.mkR3 0 0 1) (-z_mid) z_rad
        have hEq : (fun u : R3 => |inner ℝ (BraidClosure.mkR3 0 0 1) u + (-z_mid)| / z_rad) =
            (fun u : R3 => |u 2 - z_mid| / z_rad) := by
          funext u; rw [hInner, hMk0, hMk1, hMk2]; ring_nf
        rwa [hEq] at h
      have hPA_gbox : IsGlobalPA g_box :=
        (hLat.2.2.1 _ _ hPA_t0 ((hLat.2.2.1 _ _ hPA_t1 hPA_t2).2.2.1)).2.2.1

      have hSublvl_g : {u : R3 | g_box u ≤ 1} = B_mod := by
        ext u
        simp only [g_box, B_mod, Set.mem_ofPred_eq, max_le_iff,
          div_le_one hr_cut_pos, div_le_one hz_rad_pos]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [abs_le]
        dsimp [z_mid, z_rad]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
               fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

      have hg_u₀ : g_box u₀ = 1 := by
        have hle1 : g_box u₀ ≤ 1 := by
          have hmem : u₀ ∈ B_mod :=
            ⟨by rw [← hu₀_max]; exact le_max_left _ _,
             by rw [← hu₀_max]; exact le_max_right _ _,
             hu₀_lo, hu₀_hi⟩
          rw [← hSublvl_g] at hmem; exact hmem
        have hge1 : 1 ≤ g_box u₀ := by
          rcases le_max_iff.mp (le_of_eq hu₀_max.symm) with h0 | h1
          · have h0_eq : |u₀ 0| = r_cut := le_antisymm (by rw [← hu₀_max]; exact le_max_left _ _) h0
            have ht0 : |u₀ 0| / r_cut = 1 := by rw [h0_eq, div_self (ne_of_gt hr_cut_pos)]
            dsimp [g_box]; linarith [le_max_left (|u₀ 0| / r_cut) (max (|u₀ 1| / r_cut) (|u₀ 2 - z_mid| / z_rad))]
          · have h1_eq : |u₀ 1| = r_cut := le_antisymm (by rw [← hu₀_max]; exact le_max_right _ _) h1
            have ht1 : |u₀ 1| / r_cut = 1 := by rw [h1_eq, div_self (ne_of_gt hr_cut_pos)]
            dsimp [g_box]
            have hm1 := le_max_left (|u₀ 1| / r_cut) (|u₀ 2 - z_mid| / z_rad)
            have hm2 := le_max_right (|u₀ 0| / r_cut) (max (|u₀ 1| / r_cut) (|u₀ 2 - z_mid| / z_rad))
            linarith
        exact le_antisymm hle1 hge1

      let actDir : ℝ → ℝ → ℝ := fun v R =>
        if v = R then -R else if v = -R then R else 0
      let actGap : ℝ → ℝ → ℝ := fun v R =>
        if |v| < R then (1 - |v| / R) / 4 else 1 / 4

      have h1D : ∀ (v₀ R : ℝ), 0 < R → |v₀| ≤ R →
          let d := actDir v₀ R
          let g0 := actGap v₀ R
          0 < g0 ∧ g0 ≤ 1 / 4 ∧
          (|v₀| = R → |d| = R) ∧
          (∀ (δ₀ v s : ℝ), 0 < δ₀ → δ₀ ≤ g0 → |v - v₀| < δ₀ * R → |s| < δ₀ →
            (|v₀| = R → 1 - δ₀ < |v| / R ∧ |v + s * d| / R = |v| / R - s ∧ 1 - 2 * δ₀ < |v + s * d| / R) ∧
            (|v₀| < R → |v| / R < 1 - 3 * δ₀ ∧ |v + s * d| / R < 1 - 3 * δ₀)) := by
        intro v₀ R hR hv₀
        have hR_ne : R ≠ 0 := ne_of_gt hR
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [actGap]; split_ifs with hlt
          · have : |v₀| / R < 1 := (div_lt_one hR).mpr hlt
            linarith
          · norm_num
        · dsimp [actGap]; split_ifs with hlt
          · have : 0 ≤ |v₀| / R := div_nonneg (abs_nonneg _) (le_of_lt hR)
            linarith
          · norm_num
        · intro hEq
          rcases eq_or_eq_neg_of_abs_eq hEq with hv_eq | hv_eq
          · rw [hv_eq]; simp only [actDir, ↓reduceIte, abs_neg, abs_of_pos hR]
          · have hn : -R ≠ R := by linarith
            rw [hv_eq]; simp only [actDir, hn, ↓reduceIte, abs_of_pos hR]
        · intro δ₀ v s hδ₀ hδ₀_le hv_diff hs_lt
          have hδ₀_q : δ₀ ≤ 1 / 4 := by
            dsimp [actGap] at hδ₀_le; split_ifs at hδ₀_le with hlt
            · have : 0 ≤ |v₀| / R := div_nonneg (abs_nonneg _) (le_of_lt hR)
              linarith
            · exact hδ₀_le
          rcases abs_lt.mp hv_diff with ⟨hv_lo, hv_hi⟩
          rcases abs_lt.mp hs_lt with ⟨hs_lo, hs_hi⟩
          constructor
          · intro hEq
            rcases eq_or_eq_neg_of_abs_eq hEq with hv_eq | hv_eq
            · rw [hv_eq] at hv_lo hv_hi ⊢
              have hd : actDir R R = -R := by simp [actDir]
              rw [hd]
              have hv_pos : 0 < v := by nlinarith
              have hvs_pos : 0 < v + s * (-R) := by nlinarith
              rw [abs_of_pos hv_pos, abs_of_pos hvs_pos]
              have h1 : 1 - δ₀ < v / R := by
                rw [lt_div_iff₀ hR]; nlinarith
              have h2 : (v + s * (-R)) / R = v / R - s := by field_simp [hR_ne]; ring
              exact ⟨h1, h2, by linarith⟩
            · rw [hv_eq] at hv_lo hv_hi ⊢
              have hn : -R ≠ R := by linarith
              have hd : actDir (-R) R = R := by simp [actDir, hn]
              rw [hd]
              have hv_neg : v < 0 := by nlinarith
              have hvs_neg : v + s * R < 0 := by nlinarith
              rw [abs_of_neg hv_neg, abs_of_neg hvs_neg]
              have h1 : 1 - δ₀ < (-v) / R := by
                rw [lt_div_iff₀ hR]; nlinarith
              have h2 : -(v + s * R) / R = (-v) / R - s := by field_simp [hR_ne]; ring
              exact ⟨h1, h2, by linarith⟩
          · intro hlt
            have hn1 : v₀ ≠ R := fun h => by rw [h, abs_of_pos hR] at hlt; exact lt_irrefl R hlt
            have hn2 : v₀ ≠ -R := fun h => by rw [h, abs_neg, abs_of_pos hR] at hlt; exact lt_irrefl R hlt
            have hd0 : actDir v₀ R = 0 := by simp [actDir, hn1, hn2]
            rw [hd0, mul_zero, add_zero]
            have hgap_eq : actGap v₀ R = (1 - |v₀| / R) / 4 := by simp [actGap, hlt]
            rw [hgap_eq] at hδ₀_le
            have hv_abs : |v| < |v₀| + δ₀ * R := by
              have htri : |v| - |v₀| ≤ |v - v₀| := abs_sub_abs_le_abs_sub v v₀
              linarith
            have hdiv : |v| / R < 1 - 3 * δ₀ := by
              rw [div_lt_iff₀ hR]
              have hmul : |v₀| ≤ (1 - 4 * δ₀) * R := by
                have hle' : |v₀| / R ≤ 1 - 4 * δ₀ := by linarith
                rwa [div_le_iff₀ hR] at hle'
              linarith
            exact ⟨hdiv, hdiv⟩

      have hu0_le : |u₀ 0| ≤ r_cut := by rw [← hu₀_max]; exact le_max_left _ _
      have hu1_le : |u₀ 1| ≤ r_cut := by rw [← hu₀_max]; exact le_max_right _ _
      have hu2_le : |u₀ 2 - z_mid| ≤ z_rad :=
        abs_le.mpr ⟨by dsimp [z_mid, z_rad]; linarith, by dsimp [z_mid, z_rad]; linarith⟩
      obtain ⟨hg0_pos, _, hd0_act, h1D_0⟩ := h1D (u₀ 0) r_cut hr_cut_pos hu0_le
      obtain ⟨hg1_pos, _, hd1_act, h1D_1⟩ := h1D (u₀ 1) r_cut hr_cut_pos hu1_le
      obtain ⟨hg2_pos, _, _, h1D_2⟩ := h1D (u₀ 2 - z_mid) z_rad hz_rad_pos hu2_le

      let u_dir : R3 := BraidClosure.mkR3
        (actDir (u₀ 0) r_cut) (actDir (u₀ 1) r_cut) (actDir (u₀ 2 - z_mid) z_rad)
      have hu_dir_ne : u_dir ≠ 0 := by
        intro h0
        rcases le_max_iff.mp (le_of_eq hu₀_max.symm) with h0_big | h1_big
        · have hEq : |u₀ 0| = r_cut := le_antisymm hu0_le h0_big
          have hval : |u_dir 0| = r_cut := by dsimp [u_dir]; rw [hMk0]; exact hd0_act hEq
          rw [h0] at hval; simp at hval; linarith
        · have hEq : |u₀ 1| = r_cut := le_antisymm hu1_le h1_big
          have hval : |u_dir 1| = r_cut := by dsimp [u_dir]; rw [hMk1]; exact hd1_act hEq
          rw [h0] at hval; simp at hval; linarith
      have hu_norm_pos : 0 < ‖u_dir‖ := norm_pos_iff.mpr hu_dir_ne

      let δ₀ : ℝ := min (actGap (u₀ 0) r_cut)
        (min (actGap (u₀ 1) r_cut) (actGap (u₀ 2 - z_mid) z_rad))
      have hδ₀_pos : 0 < δ₀ := lt_min hg0_pos (lt_min hg1_pos hg2_pos)
      obtain ⟨r_O, hr_O_pos, hBall_O⟩ := Metric.isOpen_iff.mp hOpen_Osub u₀ hu₀_Osub
      let ε : ℝ := (1 / 4) * min (min r_O (δ₀ * min r_cut z_rad)) (δ₀ * ‖u_dir‖)
      have hε_pos : 0 < ε := mul_pos (by norm_num)
        (lt_min (lt_min hr_O_pos (mul_pos hδ₀_pos (lt_min hr_cut_pos hz_rad_pos)))
          (mul_pos hδ₀_pos hu_norm_pos))
      have hBall3_O : Metric.ball u₀ (3 * ε) ⊆ O_sub := by
        intro u hu
        apply hBall_O
        refine Metric.ball_subset_ball ?_ hu
        have hle : min (min r_O (δ₀ * min r_cut z_rad)) (δ₀ * ‖u_dir‖) ≤ r_O :=
          le_trans (min_le_left _ _) (min_le_left _ _)
        dsimp [ε]; linarith

      refine ⟨g_box, u_dir, ε, hPA_gbox, hu_dir_ne, hε_pos, hg_u₀, hSublvl_g, hBall3_O, ?_⟩
      intro z hz s hs
      have hε_lt_rcut : ε < δ₀ * r_cut := by
        have hle : min (min r_O (δ₀ * min r_cut z_rad)) (δ₀ * ‖u_dir‖) ≤ δ₀ * min r_cut z_rad :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        have hle2 : δ₀ * min r_cut z_rad ≤ δ₀ * r_cut :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hδ₀_pos)
        dsimp [ε]; nlinarith [mul_pos hδ₀_pos hr_cut_pos]
      have hε_lt_zrad : ε < δ₀ * z_rad := by
        have hle : min (min r_O (δ₀ * min r_cut z_rad)) (δ₀ * ‖u_dir‖) ≤ δ₀ * min r_cut z_rad :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        have hle2 : δ₀ * min r_cut z_rad ≤ δ₀ * z_rad :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hδ₀_pos)
        dsimp [ε]; nlinarith [mul_pos hδ₀_pos hz_rad_pos]
      have hs_abs : |s| < δ₀ := by
        rw [norm_smul, Real.norm_eq_abs] at hs
        have hle : min (min r_O (δ₀ * min r_cut z_rad)) (δ₀ * ‖u_dir‖) ≤ δ₀ * ‖u_dir‖ :=
          min_le_right _ _
        have h2ε : 2 * ε < δ₀ * ‖u_dir‖ := by
          dsimp [ε]; nlinarith [mul_pos hδ₀_pos hu_norm_pos]
        have hmul : |s| * ‖u_dir‖ < δ₀ * ‖u_dir‖ := lt_trans hs h2ε
        exact lt_of_mul_lt_mul_right hmul (le_of_lt hu_norm_pos)

      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz0_d : |z 0 - u₀ 0| < δ₀ * r_cut :=
        lt_trans (lt_of_le_of_lt (hCoordLeNorm (z - u₀) 0) hz) hε_lt_rcut
      have hz1_d : |z 1 - u₀ 1| < δ₀ * r_cut :=
        lt_trans (lt_of_le_of_lt (hCoordLeNorm (z - u₀) 1) hz) hε_lt_rcut
      have hz2_d : |(z 2 - z_mid) - (u₀ 2 - z_mid)| < δ₀ * z_rad := by
        have hsub : (z 2 - z_mid) - (u₀ 2 - z_mid) = (z - u₀) 2 := by
          change (z 2 - z_mid) - (u₀ 2 - z_mid) = z 2 - u₀ 2; ring
        rw [hsub]; exact lt_trans (lt_of_le_of_lt (hCoordLeNorm (z - u₀) 2) hz) hε_lt_zrad

      obtain ⟨h0_act, h0_inact⟩ := h1D_0 δ₀ (z 0) s hδ₀_pos (min_le_left _ _) hz0_d hs_abs
      obtain ⟨h1_act, h1_inact⟩ := h1D_1 δ₀ (z 1) s hδ₀_pos
        (le_trans (min_le_right _ _) (min_le_left _ _)) hz1_d hs_abs
      obtain ⟨h2_act, h2_inact⟩ := h1D_2 δ₀ (z 2 - z_mid) s hδ₀_pos
        (le_trans (min_le_right _ _) (min_le_right _ _)) hz2_d hs_abs

      let z' : R3 := z + s • u_dir
      have hz'0 : z' 0 = z 0 + s * actDir (u₀ 0) r_cut := by
        change z 0 + s * (u_dir 0) = _; dsimp [u_dir]; rw [hMk0]
      have hz'1 : z' 1 = z 1 + s * actDir (u₀ 1) r_cut := by
        change z 1 + s * (u_dir 1) = _; dsimp [u_dir]; rw [hMk1]
      have hz'2 : z' 2 - z_mid = (z 2 - z_mid) + s * actDir (u₀ 2 - z_mid) z_rad := by
        change z 2 + s * (u_dir 2) - z_mid = _; dsimp [u_dir]; rw [hMk2]; ring

      have hg_bounds : 1 - δ₀ < g_box z ∧ 1 - 2 * δ₀ < g_box z' := by
        rcases le_max_iff.mp (le_of_eq hu₀_max.symm) with h0_big | h1_big
        · obtain ⟨ha, _, hc⟩ := h0_act (le_antisymm hu0_le h0_big)
          refine ⟨lt_of_lt_of_le ha (le_max_left _ _), ?_⟩
          dsimp [g_box]; rw [hz'0]
          exact lt_of_lt_of_le hc (le_max_left _ _)
        · obtain ⟨ha, _, hc⟩ := h1_act (le_antisymm hu1_le h1_big)
          refine ⟨lt_of_lt_of_le ha (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
          dsimp [g_box]; rw [hz'1]
          exact lt_of_lt_of_le hc (le_trans (le_max_left _ _) (le_max_right _ _))

      rcases abs_lt.mp hs_abs with ⟨hs_lo, hs_hi⟩
      have h_le1 : g_box z' ≤ g_box z - s := by
        dsimp [g_box]; rw [hz'0, hz'1, hz'2]
        refine max_le ?_ (max_le ?_ ?_)
        · rcases lt_or_eq_of_le hu0_le with hlt | heq
          · linarith [(h0_inact hlt).2, hg_bounds.1]
          · rw [(h0_act heq).2.1]; linarith [le_max_left (|z 0| / r_cut) (max (|z 1| / r_cut) (|z 2 - z_mid| / z_rad))]
        · rcases lt_or_eq_of_le hu1_le with hlt | heq
          · linarith [(h1_inact hlt).2, hg_bounds.1]
          · rw [(h1_act heq).2.1]
            have hm1 := le_max_left (|z 1| / r_cut) (|z 2 - z_mid| / z_rad)
            have hm2 := le_max_right (|z 0| / r_cut) (max (|z 1| / r_cut) (|z 2 - z_mid| / z_rad))
            linarith
        · rcases lt_or_eq_of_le hu2_le with hlt | heq
          · linarith [(h2_inact hlt).2, hg_bounds.1]
          · rw [(h2_act heq).2.1]
            have hm1 := le_max_right (|z 1| / r_cut) (|z 2 - z_mid| / z_rad)
            have hm2 := le_max_right (|z 0| / r_cut) (max (|z 1| / r_cut) (|z 2 - z_mid| / z_rad))
            linarith

      have h_le2 : g_box z - s ≤ g_box z' := by
        have h_add : g_box z ≤ g_box z' + s := by
          dsimp [g_box]
          refine max_le ?_ (max_le ?_ ?_)
          · rcases lt_or_eq_of_le hu0_le with hlt | heq
            · linarith [(h0_inact hlt).1, hg_bounds.2]
            · have heq_s := (h0_act heq).2.1
              have hm : |z' 0| / r_cut ≤ g_box z' := le_max_left _ _
              rw [hz'0] at hm; linarith
          · rcases lt_or_eq_of_le hu1_le with hlt | heq
            · linarith [(h1_inact hlt).1, hg_bounds.2]
            · have heq_s := (h1_act heq).2.1
              have hm : |z' 1| / r_cut ≤ g_box z' := le_trans (le_max_left _ _) (le_max_right _ _)
              rw [hz'1] at hm; linarith
          · rcases lt_or_eq_of_le hu2_le with hlt | heq
            · linarith [(h2_inact hlt).1, hg_bounds.2]
            · have heq_s := (h2_act heq).2.1
              have hm : |z' 2 - z_mid| / z_rad ≤ g_box z' := le_trans (le_max_right _ _) (le_max_right _ _)
              rw [hz'2] at hm; linarith
        linarith

      exact le_antisymm h_le1 h_le2

    refine ⟨hRimReg, hGaugeEx, ?_⟩
    intro U_u φ_u φ_u_inv hUu_sub hu₀_int hPL_u hSublvl_u
    let U : Set R3 := f '' U_u
    let φ : R3 → R3 := fun x => f (φ_u x)
    let φ_inv : R3 → R3 := fun y => φ_u_inv (f_inv y)
    have hfu₀_intU : f u₀ ∈ interior U := by
      have hOpenImg : IsOpen (f '' interior U_u) := homeo_f.isOpenMap _ isOpen_interior
      exact interior_maximal (Set.image_mono interior_subset) hOpenImg ⟨u₀, hu₀_int, rfl⟩
    have hMaps_Csub : Set.MapsTo φ_u (closedCube3 1) C_sub :=
      fun x hx => hOsub_in_Csub (hUu_sub (hPL_u.2.2.1 hx))
    have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
      _hTK.1 (closedCube3 1) C_sub φ_u f hPL_u.1 hMaps_Csub hPA_f_Csub
    have hImg_eq : φ '' closedCube3 1 = U := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨φ_u x, hPL_u.2.2.1 hx, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨φ_u_inv u, hPL_u.2.2.2.1 hu, congrArg f (hPL_u.2.2.2.2.2 u hu)⟩
    have hInj_φ : Set.InjOn φ (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hφu_eq : φ_u x₁ = φ_u x₂ := hInj_f hEq
      calc x₁ = φ_u_inv (φ_u x₁) := (hPL_u.2.2.2.2.1 x₁ hx₁).symm
        _ = φ_u_inv (φ_u x₂) := by rw [hφu_eq]
        _ = x₂ := hPL_u.2.2.2.2.1 x₂ hx₂
    obtain ⟨b_inv, hPA_binv, hLeft_binv, _⟩ :=
      hFarkas.1 (closedCube3 1) φ (hCompactCube 1) hPA_φ hInj_φ
    rw [hImg_eq] at hPA_binv
    have hPA_φinv : IsPiecewiseAffineMapOn U φ_inv := by
      refine hPA_congr hPA_binv ?_
      intro y hy
      rw [← hImg_eq] at hy
      rcases hy with ⟨x, hx, rfl⟩
      dsimp [φ_inv, φ]
      rw [hLeft_f (φ_u x), hPL_u.2.2.2.2.1 x hx, hLeft_binv x hx]
    have hPL_φ : IsPLHomeoOn (closedCube3 1) U φ φ_inv :=
      ⟨hPA_φ, hPA_φinv,
       fun x hx => ⟨φ_u x, hPL_u.2.2.1 hx, rfl⟩,
       by rintro _ ⟨u, hu, rfl⟩; dsimp [φ_inv]; rw [hLeft_f u]; exact hPL_u.2.2.2.1 hu,
       fun x hx => by dsimp [φ_inv, φ]; rw [hLeft_f (φ_u x)]; exact hPL_u.2.2.2.2.1 x hx,
       by rintro _ ⟨u, hu, rfl⟩; dsimp [φ, φ_inv]; rw [hLeft_f u, hPL_u.2.2.2.2.2 u hu]⟩
    have hUM_eq : U ∩ M = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
      ext y; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hfu_M⟩
        have hu_B : u ∈ B_mod := (hCollarIff u (hUu_sub hu)).1.mp hfu_M
        have hu_inter : u ∈ U_u ∩ B_mod := ⟨hu, hu_B⟩
        rw [hSublvl_u] at hu_inter
        rcases hu_inter with ⟨x, hx, hux⟩
        exact ⟨x, hx, congrArg f hux⟩
      · rintro ⟨x, hx, rfl⟩
        have hu_inter : φ_u x ∈ U_u ∩ B_mod := by rw [hSublvl_u]; exact ⟨x, hx, rfl⟩
        exact ⟨⟨φ_u x, hu_inter.1, rfl⟩,
          (hCollarIff (φ_u x) (hUu_sub hu_inter.1)).1.mpr hu_inter.2⟩
    exact ⟨U, φ, φ_inv, hfu₀_intU, hPL_φ, hUM_eq⟩

  
  
  
  have hClosed_M : IsClosed M :=
    (hClosedCube R_box).inter
      ((isClosed_le (hPA_Pi0.1.abs.max hPA_Pi1.1.abs) continuous_const).inter
        ((isClosed_le continuous_const hPA_Pi2.1).inter (isClosed_le hPA_Pi2.1 continuous_const)))
  have hComp_M : IsCompact M :=
    IsCompact.of_isClosed_subset (hCompactCube R_box) hClosed_M fun y hy => hy.1

  have hConj4 : ∀ y ∈ M, f_inv y ∈ twoHandleOpen c_in (1 / 2) := by
    intro y hy
    obtain ⟨hd0, hd1, hd2⟩ := hPi_approx y hy.1
    rcases abs_lt.mp hd0 with ⟨h0a, h0b⟩
    rcases abs_lt.mp hd1 with ⟨h1a, h1b⟩
    rcases abs_lt.mp hd2 with ⟨h2a, h2b⟩
    rcases abs_le.mp (le_trans (le_max_left _ _) hy.2.1) with ⟨hp0a, hp0b⟩
    rcases abs_le.mp (le_trans (le_max_right _ _) hy.2.1) with ⟨hp1a, hp1b⟩
    refine ⟨abs_lt.mpr ⟨by dsimp [r_cut, c_in] at *; linarith, by dsimp [r_cut, c_in] at *; linarith⟩,
            abs_lt.mpr ⟨by dsimp [r_cut, c_in] at *; linarith, by dsimp [r_cut, c_in] at *; linarith⟩,
            abs_lt.mpr ⟨by linarith [hy.2.2.1, ht_neg.1], by linarith [hy.2.2.2, ht_pos.2]⟩⟩

  have hM_in_cube : M ⊆ openCube3 R_box := by
    intro y hy
    have hfinv := hConj4 y hy
    have hbox11 : f_inv y ∈ twoHandleBox 1 1 :=
      ⟨le_trans (le_of_lt hfinv.1) (by dsimp [c_in]; linarith),
       le_trans (le_of_lt hfinv.2.1) (by dsimp [c_in]; linarith),
       le_trans (le_of_lt hfinv.2.2) (by norm_num)⟩
    have hy_eq : f (f_inv y) = y := hRight_f y
    rw [← hy_eq]
    exact hBoxInCube ⟨f_inv y, hbox11, rfl⟩

  have hRimPreimage : ∀ y₀ ∈ M, max (|Pi0 y₀|) (|Pi1 y₀|) = r_cut →
      f_inv y₀ ∈ O_sub ∧
      max (|(f_inv y₀) 0|) (|(f_inv y₀) 1|) = r_cut ∧
      t_neg ≤ (f_inv y₀) 2 ∧ (f_inv y₀) 2 ≤ t_pos := by
    intro y₀ hy₀ hmax
    let u₀ : R3 := f_inv y₀
    have hu₀_open := hConj4 y₀ hy₀
    obtain ⟨hd0, hd1, _⟩ := hPi_approx y₀ hy₀.1
    have h0_lt : |Pi0 y₀| < |u₀ 0| + δ := by
      have htri : |Pi0 y₀| - |u₀ 0| ≤ |Pi0 y₀ - u₀ 0| := abs_sub_abs_le_abs_sub _ _
      linarith
    have h1_lt : |Pi1 y₀| < |u₀ 1| + δ := by
      have htri : |Pi1 y₀| - |u₀ 1| ≤ |Pi1 y₀ - u₀ 1| := abs_sub_abs_le_abs_sub _ _
      linarith
    have hmax_u₀_gt : r_in < max (|u₀ 0|) (|u₀ 1|) := by
      rcases le_max_iff.mp (le_of_eq hmax.symm) with hp0 | hp1
      · have : r_in < |u₀ 0| := by dsimp [r_in, r_cut] at *; linarith
        exact lt_of_lt_of_le this (le_max_left _ _)
      · have : r_in < |u₀ 1| := by dsimp [r_in, r_cut] at *; linarith
        exact lt_of_lt_of_le this (le_max_right _ _)
    have hu₀_Osub : u₀ ∈ O_sub :=
      ⟨hmax_u₀_gt,
       max_lt (lt_trans hu₀_open.1 (by dsimp [c_in, c_fat]; linarith))
              (lt_trans hu₀_open.2.1 (by dsimp [c_in, c_fat]; linarith)),
       hu₀_open.2.2⟩
    obtain ⟨hi0, hi1, hi2⟩ := hPi_id u₀ (hOsub_in_Csub hu₀_Osub)
    dsimp [u₀] at hi0 hi1 hi2
    rw [hRight_f y₀] at hi0 hi1 hi2
    exact ⟨hu₀_Osub, by rw [← hi0, ← hi1, hmax],
      by rw [← hi2]; exact hy₀.2.2.1,
      by rw [← hi2]; exact hy₀.2.2.2⟩

  obtain ⟨hInt_eq, _, cells_M, hPart_M⟩ := hRegPart hM_in_cube fun y₀ hy₀ hmax => by
    obtain ⟨_, hu_max, hu_lo, hu_hi⟩ := hRimPreimage y₀ hy₀ hmax
    have h := (h_s4 (f_inv y₀) hu_max hu_lo hu_hi).1
    rwa [hRight_f y₀] at h

  have hConj5 : ∀ u : R3, max (|u 0|) (|u 1|) ≤ r_cut → u 2 = 0 → f u ∈ M := by
    intro u hu_max hu2
    have hu_box : u ∈ twoHandleBox 1 1 :=
      ⟨le_trans (le_trans (le_max_left _ _) hu_max) (by dsimp [r_cut]; linarith),
       le_trans (le_trans (le_max_right _ _) hu_max) (by dsimp [r_cut]; linarith),
       by rw [hu2]; norm_num⟩
    have hfu_cl : f u ∈ closedCube3 R_box := fun i => le_of_lt (hBoxInCube ⟨u, hu_box, rfl⟩ i)
    by_cases hge : r_in ≤ max (|u 0|) (|u 1|)
    · have hu_Csub : u ∈ C_sub :=
        ⟨hge, le_trans hu_max (by dsimp [r_cut, c_fat]; linarith), by rw [hu2]; norm_num⟩
      obtain ⟨h0, h1, h2⟩ := hPi_id u hu_Csub
      exact ⟨hfu_cl, by rw [h0, h1]; exact hu_max,
        by rw [h2, hu2]; linarith [ht_neg.2],
        by rw [h2, hu2]; linarith [ht_pos.1]⟩
    · have hlt : max (|u 0|) (|u 1|) < r_in := not_le.mp hge
      obtain ⟨hd0, hd1, hd2⟩ := hPi_approx (f u) hfu_cl
      rw [hLeft_f u] at hd0 hd1 hd2
      have hp0 : |Pi0 (f u)| ≤ r_cut := by
        have htri : |Pi0 (f u)| - |u 0| ≤ |Pi0 (f u) - u 0| := abs_sub_abs_le_abs_sub _ _
        have hu0 : |u 0| < r_in := lt_of_le_of_lt (le_max_left _ _) hlt
        dsimp [r_in, r_cut] at *; linarith
      have hp1 : |Pi1 (f u)| ≤ r_cut := by
        have htri : |Pi1 (f u)| - |u 1| ≤ |Pi1 (f u) - u 1| := abs_sub_abs_le_abs_sub _ _
        have hu1 : |u 1| < r_in := lt_of_le_of_lt (le_max_right _ _) hlt
        dsimp [r_in, r_cut] at *; linarith
      rw [hu2, sub_zero] at hd2
      rcases abs_lt.mp hd2 with ⟨hp2a, hp2b⟩
      exact ⟨hfu_cl, max_le hp0 hp1, by linarith [ht_neg.2], by linarith [ht_pos.1]⟩

  have hConj6 : ∀ u : R3, r_cut < max (|u 0|) (|u 1|) → max (|u 0|) (|u 1|) ≤ c_fat →
      |u 2| ≤ 1 / 2 → f u ∉ M := by
    intro u hgt hle hz hfu_M
    have hu_Csub : u ∈ C_sub := ⟨le_trans (by dsimp [r_in, r_cut]; linarith) (le_of_lt hgt), hle, hz⟩
    obtain ⟨h0, h1, _⟩ := hPi_id u hu_Csub
    have hle_cut := hfu_M.2.1
    rw [h0, h1] at hle_cut
    linarith

  have hConj7 : scddOpenRimStrip η f ∩ (M \ interior M) =
      f '' {u : R3 | max (|u 0|) (|u 1|) = r_cut ∧ |u 2| < 1 / 8} := by
    rw [hInt_eq]
    ext y; constructor
    · rintro ⟨⟨u, ⟨hu_lo, hu_hi, hu_z⟩, rfl⟩, hfu_M, hfu_notUM⟩
      have hu_Osub : u ∈ O_sub :=
        ⟨lt_of_lt_of_le (by dsimp [r_in]; linarith) (le_of_lt hu_lo),
         lt_of_le_of_lt (le_of_lt hu_hi) (by dsimp [c_fat]; linarith),
         lt_trans hu_z (by norm_num)⟩
      have hu_B := (hCollarIff u hu_Osub).1.mp hfu_M
      have hmax_le : max (|u 0|) (|u 1|) ≤ r_cut := max_le hu_B.1 hu_B.2.1
      have hmax_eq : max (|u 0|) (|u 1|) = r_cut := by
        rcases lt_or_eq_of_le hmax_le with hlt | heq
        · exfalso
          rcases abs_lt.mp hu_z with ⟨hza, hzb⟩
          exact hfu_notUM ((hCollarIff u hu_Osub).2.mpr
            ⟨lt_of_le_of_lt (le_max_left _ _) hlt,
             lt_of_le_of_lt (le_max_right _ _) hlt,
             by linarith [ht_neg.2], by linarith [ht_pos.1]⟩)
        · exact heq
      exact ⟨u, ⟨hmax_eq, hu_z⟩, rfl⟩
    · rintro ⟨u, ⟨hmax_eq, hu_z⟩, rfl⟩
      have hu_strip : 1 - 29 * η / 32 < max (|u 0|) (|u 1|) ∧
          max (|u 0|) (|u 1|) < 1 - 13 * η / 16 ∧ |u 2| < 1 / 8 :=
        ⟨by rw [hmax_eq]; dsimp [r_cut]; linarith,
         by rw [hmax_eq]; dsimp [r_cut]; linarith,
         hu_z⟩
      have hu_Osub : u ∈ O_sub :=
        ⟨by rw [hmax_eq]; dsimp [r_in, r_cut]; linarith,
         by rw [hmax_eq]; dsimp [r_cut, c_fat]; linarith,
         lt_trans hu_z (by norm_num)⟩
      rcases abs_lt.mp hu_z with ⟨hza, hzb⟩
      have hfu_M : f u ∈ M := (hCollarIff u hu_Osub).1.mpr
        ⟨by rw [← hmax_eq]; exact le_max_left _ _,
         by rw [← hmax_eq]; exact le_max_right _ _,
         by linarith [ht_neg.2], by linarith [ht_pos.1]⟩
      have hfu_notUM : f u ∉ U_M := fun hUM => by
        have hlt := (hCollarIff u hu_Osub).2.mp hUM
        have : max (|u 0|) (|u 1|) < r_cut := max_lt hlt.1 hlt.2.1
        linarith
      exact ⟨⟨u, hu_strip, rfl⟩, hfu_M, hfu_notUM⟩

  have hManBdry : IsPLManifoldWithBdry3 M := by
    rintro y₀ ⟨hy₀_M, hy₀_notInt⟩
    rw [hInt_eq] at hy₀_notInt
    have hy₀_open : y₀ ∈ openCube3 R_box := hM_in_cube hy₀_M
    rcases lt_or_eq_of_le hy₀_M.2.1 with hlat_lt | hlat_eq
    · rcases lt_or_eq_of_le hy₀_M.2.2.2 with hhi_lt | hhi_eq
      · rcases lt_or_eq_of_le hy₀_M.2.2.1 with hlo_lt | hlo_eq
        · exact absurd ⟨hy₀_open, hlat_lt, hlo_lt, hhi_lt⟩ hy₀_notInt
        · let O_neg : Set R3 :=
            {y : R3 | y ∈ openCube3 R_box ∧ max (|Pi0 y|) (|Pi1 y|) < r_cut ∧ Pi2 y < t_pos}
          have hOpen_Oneg : IsOpen O_neg :=
            (hOpenCube R_box).inter
              ((isOpen_lt (hPA_Pi0.1.abs.max hPA_Pi1.1.abs) continuous_const).inter
                (isOpen_lt hPA_Pi2.1 continuous_const))
          obtain ⟨r_neg, hr_neg, hBall_Oneg⟩ :=
            Metric.isOpen_iff.mp hOpen_Oneg y₀ ⟨hy₀_open, hlat_lt, hhi_lt⟩
          obtain ⟨u_dir, ε₀, hu_ne, hε₀, _, hS₀⟩ := hSlopeNeg y₀ hy₀_open hlo_eq.symm
          let ε : ℝ := min ε₀ (r_neg / 3)
          have hε : 0 < ε := lt_min hε₀ (by linarith)
          have hBall3 : Metric.ball y₀ (3 * ε) ⊆ O_neg := fun y hy =>
            hBall_Oneg (Metric.ball_subset_ball
              (by dsimp [ε]; linarith [min_le_right ε₀ (r_neg / 3)]) hy)
          have hPA_negPi2 : IsGlobalPA (fun z => -Pi2 z) := by
            have h := hLat.2.1 (-1) Pi2 hPA_Pi2
            simpa only [neg_one_mul] using h
          obtain ⟨U, φ, φ_inv, hU_sub, hy₀_intU, hPL, hSublvl⟩ :=
            h_s2 (fun z => -Pi2 z) hPA_negPi2 y₀ u_dir hu_ne (-t_neg) ε hε
              (by rw [← hlo_eq]) O_neg hBall3 fun z hz s hs =>
              hS₀ z (Metric.ball_subset_ball (min_le_left _ _) hz) s
                (lt_of_lt_of_le hs (by dsimp [ε]; linarith [min_le_left ε₀ (r_neg / 3)]))
          refine ⟨U, φ, φ_inv, hy₀_intU, hPL, ?_⟩
          have hEqInter : U ∩ M = U ∩ {z : R3 | -Pi2 z ≤ -t_neg} := by
            ext z; constructor
            · rintro ⟨hzU, hzM⟩
              refine ⟨hzU, ?_⟩
              change -Pi2 z ≤ -t_neg
              linarith [hzM.2.2.1]
            · rintro ⟨hzU, hle⟩
              change -Pi2 z ≤ -t_neg at hle
              have hzO := hU_sub hzU
              exact ⟨hzU, fun i => le_of_lt (hzO.1 i), le_of_lt hzO.2.1,
                by linarith, le_of_lt hzO.2.2⟩
          rw [hEqInter, hSublvl]
      · let O_pos : Set R3 :=
          {y : R3 | y ∈ openCube3 R_box ∧ max (|Pi0 y|) (|Pi1 y|) < r_cut ∧ t_neg < Pi2 y}
        have hOpen_Opos : IsOpen O_pos :=
          (hOpenCube R_box).inter
            ((isOpen_lt (hPA_Pi0.1.abs.max hPA_Pi1.1.abs) continuous_const).inter
              (isOpen_lt continuous_const hPA_Pi2.1))
        obtain ⟨r_pos, hr_pos, hBall_Opos⟩ :=
          Metric.isOpen_iff.mp hOpen_Opos y₀
            ⟨hy₀_open, hlat_lt, by rw [hhi_eq]; linarith [ht_neg.2, ht_pos.1]⟩
        obtain ⟨u_dir, ε₀, hu_ne, hε₀, _, hS₀⟩ := hSlopePos y₀ hy₀_open hhi_eq
        let ε : ℝ := min ε₀ (r_pos / 3)
        have hε : 0 < ε := lt_min hε₀ (by linarith)
        have hBall3 : Metric.ball y₀ (3 * ε) ⊆ O_pos := fun y hy =>
          hBall_Opos (Metric.ball_subset_ball
            (by dsimp [ε]; linarith [min_le_right ε₀ (r_pos / 3)]) hy)
        obtain ⟨U, φ, φ_inv, hU_sub, hy₀_intU, hPL, hSublvl⟩ :=
          h_s2 Pi2 hPA_Pi2 y₀ u_dir hu_ne t_pos ε hε hhi_eq O_pos hBall3 fun z hz s hs =>
            hS₀ z (Metric.ball_subset_ball (min_le_left _ _) hz) s
              (lt_of_lt_of_le hs (by dsimp [ε]; linarith [min_le_left ε₀ (r_pos / 3)]))
        refine ⟨U, φ, φ_inv, hy₀_intU, hPL, ?_⟩
        have hEqInter : U ∩ M = U ∩ {z : R3 | Pi2 z ≤ t_pos} := by
          ext z; constructor
          · rintro ⟨hzU, hzM⟩; exact ⟨hzU, hzM.2.2.2⟩
          · rintro ⟨hzU, hle⟩
            have hzO := hU_sub hzU
            exact ⟨hzU, fun i => le_of_lt (hzO.1 i), le_of_lt hzO.2.1,
              le_of_lt hzO.2.2, hle⟩
        rw [hEqInter, hSublvl]
    · obtain ⟨_, hu_max, hu_lo, hu_hi⟩ := hRimPreimage y₀ hy₀_M hlat_eq
      obtain ⟨_, ⟨g_box, u_dir, ε, hg_PA, hu_ne, hε, hg_u₀, hSublvl_g, hBall3, hSlope_g⟩, hPush⟩ :=
        h_s4 (f_inv y₀) hu_max hu_lo hu_hi
      obtain ⟨U_u, φ_u, φ_u_inv, hUu_sub, hu₀_int, hPL_u, hSublvl_u⟩ :=
        h_s2 g_box hg_PA (f_inv y₀) u_dir hu_ne 1 ε hε hg_u₀ O_sub hBall3 hSlope_g
      rw [hSublvl_g] at hSublvl_u
      obtain ⟨U, φ, φ_inv, hfu₀_int, hPL, hUM_eq⟩ :=
        hPush U_u φ_u φ_u_inv hUu_sub hu₀_int hPL_u hSublvl_u
      rw [hRight_f y₀] at hfu₀_int
      exact ⟨U, φ, φ_inv, hfu₀_int, hPL, hUM_eq⟩

  exact ⟨M, cells_M, hComp_M, hPart_M, hManBdry, hConj4, hConj5, hConj6, hConj7⟩


theorem rim_strip_loop_essential_and_nullhomotopic (hCont_param : Continuous (Function.uncurry modelTorusParam))
    (hCont_proj : ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare))
    (hProj_param : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2,
      modelTorusProj (modelTorusParam r z) = z)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f f_inv : R3 → R3) (M : Set R3)
    (hCont_f : Continuous f) (hCont_finv : Continuous f_inv)
    (hLeft_f : ∀ x : R3, f_inv (f x) = x)
    (hRight_f : ∀ y : R3, f (f_inv y) = y)
    (hDiskInM : ∀ u : R3, max (|u 0|) (|u 1|) ≤ 1 - 7 * η / 8 → u 2 = 0 → f u ∈ M)
    (hStripEq : scddOpenRimStrip η f ∩ (M \ interior M) =
      f '' {u : R3 | max (|u 0|) (|u 1|) = 1 - 7 * η / 8 ∧ |u 2| < 1 / 8}) :
    let O_B := scddOpenRimStrip η f
    let γ₀ := scddRimLoop η f
    IsOpen O_B ∧
    ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
    γ₀ 0 = γ₀ 1 ∧
    Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ (M \ interior M)) ∧
    IsNullhomotopicLoopIn M γ₀ ∧
    ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M)) γ₀ ∧
    (∀ E_Δ : R3 → R3,
      ContinuousOn E_Δ (closedCube3 1) →
      (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_Δ x ∈ O_B ∩ (M \ interior M)) →
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M)) (cubeRimLoop E_Δ) →
      Set.MapsTo (scddAlphaRim η f_inv E_Δ) cubeRim cylStrip116 ∧
      ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop (scddAlphaRim η f_inv E_Δ))) :=
by
  intro O_B γ₀
  have hFin0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have hFin1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hFin2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMkEq : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}, x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ := by
    intro _ _ _ _ _ _ hx hy hz; rw [hx, hy, hz]
  have hMkId : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  have hCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContMk : ∀ {α : Type} [TopologicalSpace α] {g₀ g₁ g₂ : α → ℝ},
      Continuous g₀ → Continuous g₁ → Continuous g₂ →
      Continuous (fun w => BraidClosure.mkR3 (g₀ w) (g₁ w) (g₂ w)) := by
    intro α _ g₀ g₁ g₂ hg₀ hg₁ hg₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa [hFin0] using hg₀
    · simpa [hFin1] using hg₁
    · simpa [hFin2] using hg₂

  let r_cut : ℝ := 1 - 7 * η / 8
  have hr_pos : 0 < r_cut := by dsimp [r_cut]; linarith [hη.1, hη.2]
  have hr_nonneg : 0 ≤ r_cut := le_of_lt hr_pos
  have hr_ne : r_cut ≠ 0 := ne_of_gt hr_pos

  
  let U_raw : Set R3 :=
    {u : R3 | 1 - 29 * η / 32 < max (|u 0|) (|u 1|) ∧
      max (|u 0|) (|u 1|) < 1 - 13 * η / 16 ∧ |u 2| < 1 / 8}
  have hCont_max : Continuous (fun u : R3 => max (|u 0|) (|u 1|)) :=
    ((hCoord 0).abs).max ((hCoord 1).abs)
  have hOpen_Uraw : IsOpen U_raw :=
    (isOpen_lt continuous_const hCont_max).inter
      ((isOpen_lt hCont_max continuous_const).inter
        (isOpen_lt (hCoord 2).abs continuous_const))
  have hOB_eq : O_B = f_inv ⁻¹' U_raw := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      change f_inv (f u) ∈ U_raw
      rwa [hLeft_f u]
    · intro hy
      exact ⟨f_inv y, hy, hRight_f y⟩
  have hOpen_OB : IsOpen O_B := by
    rw [hOB_eq]
    exact hOpen_Uraw.preimage hCont_finv

  
  have hPerimMax : ∀ s : ℝ, max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hu0 : 0 ≤ u := by
      have := Int.floor_le (s / 8)
      dsimp only [u]; linarith
    have hu8 : u < 8 := by
      have := Int.lt_floor_add_one (s / 8)
      dsimp only [u]; linarith
    have hUnfold : sqPerimParam 1 s =
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
      dsimp only [sqPerimParam, u]
      simp only [h1, ↓reduceIte]
      norm_num
    rw [hUnfold]
    by_cases h2 : u < 2
    · simp only [h2, ↓reduceIte]
      have habs : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      simp [max_eq_left habs]
    · simp only [h2, ↓reduceIte]
      by_cases h4 : u < 4
      · simp only [h4, ↓reduceIte]
        have habs : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        simp [max_eq_right habs]
      · simp only [h4, ↓reduceIte]
        by_cases h6 : u < 6
        · simp only [h6, ↓reduceIte]
          have habs : |5 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          simp [max_eq_left habs]
        · simp only [h6, ↓reduceIte]
          have habs : |-7 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          simp [max_eq_right habs]
  have hPerim0 : sqPerimParam 1 0 = (1, -1) := by
    dsimp only [sqPerimParam]
    have hf : Int.floor ((0 : ℝ) / (8 * 1)) = 0 := by norm_num
    rw [hf]; norm_num
  have hPerim8 : sqPerimParam 1 8 = (1, -1) := by
    dsimp only [sqPerimParam]
    have hf : Int.floor ((8 : ℝ) / (8 * 1)) = 1 := by norm_num
    rw [hf]; norm_num
  have hPerim1 : sqPerimParam 1 1 = (1, 0) := by
    dsimp only [sqPerimParam]
    have hf : Int.floor ((1 : ℝ) / (8 * 1)) = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [hf]; norm_num

  have _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hSqCircle : ∀ t : ℝ,
      sqCircleMap ((t : ℝ) : AddCircle (1 : ℝ)) = sqPerimParam 1 (8 * t) := by
    intro t
    let m : ℤ := Int.floor t
    let s₀ : ℝ := t - (m : ℝ)
    have hs₀_lo : 0 ≤ s₀ := by
      have := Int.floor_le t
      dsimp only [s₀, m]; linarith
    have hs₀_hi : s₀ < 1 := by
      have := Int.lt_floor_add_one t
      dsimp only [s₀, m]; linarith
    have hCoeEq : ((t : ℝ) : AddCircle (1 : ℝ)) = ((s₀ : ℝ) : AddCircle (1 : ℝ)) := by
      apply sub_eq_zero.mp
      rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨m, ?_⟩
      dsimp only [s₀]
      simp [zsmul_eq_mul]
    rw [hCoeEq]
    have hLift : sqCircleMap ((s₀ : ℝ) : AddCircle (1 : ℝ)) = sqPerimParam 1 (8 * s₀) := by
      unfold sqCircleMap
      exact AddCircle.liftIco_zero_coe_apply ⟨hs₀_lo, by linarith⟩
    rw [hLift]
    have hf_s₀ : Int.floor ((8 * s₀) / (8 * 1)) = 0 := by
      rw [show (8 * s₀) / (8 * (1 : ℝ)) = s₀ by ring, Int.floor_eq_iff]
      norm_num
      exact ⟨hs₀_lo, hs₀_hi⟩
    have hf_t : Int.floor ((8 * t) / (8 * 1)) = m := by
      rw [show (8 * t) / (8 * (1 : ℝ)) = t by ring]
    have hRemEq : 8 * s₀ - (8 * 1) * (Int.floor ((8 * s₀) / (8 * 1)) : ℝ) =
        8 * t - (8 * 1) * (Int.floor ((8 * t) / (8 * 1)) : ℝ) := by
      rw [hf_s₀, hf_t]
      dsimp only [s₀]
      ring
    dsimp only [sqPerimParam]
    rw [hRemEq]

  let Φ_perim : ℝ → R3 := fun t =>
    modelTorusParam (1 / 4) (((t : ℝ) : AddCircle (1 : ℝ)), (((1 / 8 : ℝ)) : AddCircle (1 : ℝ)))
  have hΦ_eq : ∀ t : ℝ, Φ_perim t =
      BraidClosure.mkR3 ((9 / 4 : ℝ) * (sqPerimParam 1 (8 * t)).1)
        ((9 / 4 : ℝ) * (sqPerimParam 1 (8 * t)).2) 0 := by
    intro t
    have hq : sqCircleMap (((1 / 8 : ℝ) : AddCircle (1 : ℝ))) = (1, 0) := by
      rw [hSqCircle (1 / 8)]
      norm_num [hPerim1]
    dsimp only [Φ_perim, modelTorusParam]
    rw [hSqCircle t, hq]
    exact hMkEq (by ring) (by ring) (by ring)
  have hCont_Φ : Continuous Φ_perim := by
    have harg : Continuous (fun t : ℝ =>
        ((1 / 4 : ℝ), (((t : ℝ) : AddCircle (1 : ℝ)), (((1 / 8 : ℝ)) : AddCircle (1 : ℝ))))) :=
      continuous_const.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_const)
    exact hCont_param.comp harg
  have hCont_perim : Continuous (fun t : ℝ => sqPerimParam 1 (8 * t)) := by
    have hEqFn : (fun t : ℝ => sqPerimParam 1 (8 * t)) =
        fun t : ℝ => ((4 / 9 : ℝ) * (Φ_perim t) 0, (4 / 9 : ℝ) * (Φ_perim t) 1) := by
      funext t
      rw [hΦ_eq t, hMk0, hMk1]
      ext <;> dsimp <;> ring
    rw [hEqFn]
    exact (continuous_const.mul ((hCoord 0).comp hCont_Φ)).prodMk
      (continuous_const.mul ((hCoord 1).comp hCont_Φ))

  
  have hCont_γ₀ : ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) := by
    have hCont_glob : Continuous γ₀ :=
      hCont_f.comp (hContMk
        (continuous_const.mul (continuous_fst.comp hCont_perim))
        (continuous_const.mul (continuous_snd.comp hCont_perim))
        continuous_const)
    exact hCont_glob.continuousOn
  have hClosed_γ₀ : γ₀ 0 = γ₀ 1 := by
    dsimp only [γ₀, scddRimLoop]
    norm_num [hPerim0, hPerim8]
  have hMaps_γ₀ : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ (M \ interior M)) := by
    intro t _
    dsimp only [O_B]
    rw [hStripEq]
    let p := sqPerimParam 1 (8 * t)
    refine ⟨BraidClosure.mkR3 (r_cut * p.1) (r_cut * p.2) 0, ⟨?_, ?_⟩, rfl⟩
    · rw [hMk0, hMk1, abs_mul, abs_mul, abs_of_nonneg hr_nonneg,
        ← mul_max_of_nonneg _ _ hr_nonneg, hPerimMax (8 * t), mul_one]
    · rw [hMk2]
      norm_num
  have hNull_M : IsNullhomotopicLoopIn M γ₀ := by
    let p₀ : ℝ × ℝ := sqPerimParam 1 0
    let H_M : ℝ × ℝ → R3 := fun q =>
      let p := sqPerimParam 1 (8 * q.2)
      f (BraidClosure.mkR3
        (r_cut * ((1 - q.1) * p.1 + q.1 * p₀.1))
        (r_cut * ((1 - q.1) * p.2 + q.1 * p₀.2)) 0)
    have hCont_p_snd : Continuous (fun q : ℝ × ℝ => sqPerimParam 1 (8 * q.2)) :=
      hCont_perim.comp continuous_snd
    have hCont_HM : Continuous H_M :=
      hCont_f.comp (hContMk
        (continuous_const.mul
          (((continuous_const.sub continuous_fst).mul (continuous_fst.comp hCont_p_snd)).add
            (continuous_fst.mul continuous_const)))
        (continuous_const.mul
          (((continuous_const.sub continuous_fst).mul (continuous_snd.comp hCont_p_snd)).add
            (continuous_fst.mul continuous_const)))
        continuous_const)
    refine ⟨H_M, hCont_HM.continuousOn, ?_, ?_, ?_⟩
    · intro s hs t _
      apply hDiskInM _ _ (hMk2 _ _ _)
      rw [hMk0, hMk1]
      have hs0 : 0 ≤ s := hs.1
      have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
      have hp_max := hPerimMax (8 * t)
      have hp1 : |(sqPerimParam 1 (8 * t)).1| ≤ 1 := by
        linarith [le_max_left (|(sqPerimParam 1 (8 * t)).1|) (|(sqPerimParam 1 (8 * t)).2|)]
      have hp2 : |(sqPerimParam 1 (8 * t)).2| ≤ 1 := by
        linarith [le_max_right (|(sqPerimParam 1 (8 * t)).1|) (|(sqPerimParam 1 (8 * t)).2|)]
      have hp0_1 : |p₀.1| ≤ 1 := by dsimp only [p₀]; rw [hPerim0]; norm_num
      have hp0_2 : |p₀.2| ≤ 1 := by dsimp only [p₀]; rw [hPerim0]; norm_num
      have hConv1 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 →
          |r_cut * ((1 - s) * a + s * b)| ≤ r_cut := by
        intro a b ha hb
        rcases abs_le.mp ha with ⟨ha_lo, ha_hi⟩
        rcases abs_le.mp hb with ⟨hb_lo, hb_hi⟩
        have hlin_lo : -1 ≤ (1 - s) * a + s * b := by nlinarith
        have hlin_hi : (1 - s) * a + s * b ≤ 1 := by nlinarith
        have habs_le : |(1 - s) * a + s * b| ≤ 1 := abs_le.mpr ⟨hlin_lo, hlin_hi⟩
        rw [abs_mul, abs_of_nonneg hr_nonneg]
        nlinarith
      exact max_le (hConv1 hp1 hp0_1) (hConv1 hp2 hp0_2)
    · intro t _
      constructor
      · dsimp only [H_M, γ₀, scddRimLoop, r_cut]
        exact congrArg f (hMkEq (by ring) (by ring) rfl)
      · dsimp only [H_M, γ₀, scddRimLoop, r_cut, p₀]
        have h80 : (8 : ℝ) * 0 = 0 := by ring
        rw [h80]
        exact congrArg f (hMkEq (by ring) (by ring) rfl)
    · intro s _
      dsimp only [H_M]
      norm_num [hPerim0, hPerim8]

  
  have hNotNull_id : ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop id) := by
    rintro ⟨H₀, hCH₀, hMem₀, hEnd₀, hPer₀⟩
    let ι_tor : R3 → R3 := fun z =>
      BraidClosure.mkR3 ((9 / 4 : ℝ) * z 0) ((9 / 4 : ℝ) * z 1) 0
    have hCont_ι : Continuous ι_tor :=
      hContMk (continuous_const.mul (hCoord 0)) (continuous_const.mul (hCoord 1)) continuous_const
    have hMaps_tor : Set.MapsTo ι_tor cylStrip116 (plSolidTorus (1 / 2) \ plCoreSquare) := by
      intro z hz
      have hM : max (|(ι_tor z) 0|) (|(ι_tor z) 1|) = 9 / 4 := by
        dsimp only [ι_tor]
        rw [hMk0, hMk1, abs_mul, abs_mul, show |(9 / 4 : ℝ)| = 9 / 4 by norm_num,
          ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9 / 4), hz.1, mul_one]
      have hz2 : (ι_tor z) 2 = 0 := hMk2 _ _ _
      refine ⟨?_, ?_⟩
      · change max (|max (|(ι_tor z) 0|) (|(ι_tor z) 1|) - 2|) (|(ι_tor z) 2|) ≤ 1 / 2
        rw [hM, hz2]
        norm_num
      · intro hCore
        have hEq2 : max (|(ι_tor z) 0|) (|(ι_tor z) 1|) = 2 := hCore.1
        linarith
    let θ_proj : R3 → AddCircle (1 : ℝ) := fun z => (modelTorusProj (ι_tor z)).1
    have hCont_θ : ContinuousOn θ_proj cylStrip116 :=
      continuous_fst.comp_continuousOn (hCont_proj.comp hCont_ι.continuousOn hMaps_tor)
    have hθ_loop : ∀ t : ℝ, θ_proj (cubeRimLoop id t) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
      intro t
      have hι_eq : ι_tor (cubeRimLoop id t) = Φ_perim t := by
        rw [hΦ_eq t]
        dsimp only [ι_tor, cubeRimLoop, id]
        exact hMkEq (by rw [hMk0]) (by rw [hMk1]) rfl
      dsimp only [θ_proj]
      rw [hι_eq]
      exact congrArg Prod.fst
        (hProj_param (1 / 4) ⟨by norm_num, by norm_num⟩
          (((t : ℝ) : AddCircle (1 : ℝ)), (((1 / 8 : ℝ)) : AddCircle (1 : ℝ))))
    have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
    let pairVal : unitInterval × unitInterval → ℝ × ℝ := fun st => (st.1.1, st.2.1)
    have hCont_pair : Continuous pairVal :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hCont_Hpair : Continuous (fun st : unitInterval × unitInterval => H₀ (pairVal st)) :=
      hCH₀.comp_continuous hCont_pair (fun st => ⟨st.1.2, st.2.2⟩)
    let H_map : C(unitInterval × unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun st => θ_proj (H₀ (pairVal st)),
        hCont_θ.comp_continuous hCont_Hpair (fun st => hMem₀ st.1.1 st.1.2 st.2.1 st.2.2)⟩
    let f_init : C(unitInterval, ℝ) := ⟨fun t => t.1, continuous_subtype_val⟩
    have hH_init : ∀ t : unitInterval, H_map (0, t) = ((f_init t : ℝ) : AddCircle (1 : ℝ)) := by
      intro t
      change θ_proj (H₀ (0, t.1)) = ((t.1 : ℝ) : AddCircle (1 : ℝ))
      rw [(hEnd₀ t.1 t.2).1, hθ_loop t.1]
    let H_tilde := cov.liftHomotopy H_map f_init hH_init
    have hLifts : ∀ s t : unitInterval,
        ((H_tilde (s, t) : ℝ) : AddCircle (1 : ℝ)) = θ_proj (H₀ (s.1, t.1)) :=
      fun s t => congr_fun (cov.liftHomotopy_lifts H_map f_init hH_init) (s, t)
    have hZero : ∀ t : unitInterval, H_tilde (0, t) = t.1 :=
      fun t => cov.liftHomotopy_zero H_map f_init hH_init t
    let g₁ : unitInterval → ℝ := fun s => H_tilde (s, 1)
    let g₂ : unitInterval → ℝ := fun s => H_tilde (s, 0) + 1
    have hg_eq : g₁ = g₂ := by
      refine cov.eq_of_comp_eq (H_tilde.continuous.comp (continuous_id.prodMk continuous_const))
        ((H_tilde.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const)
        ?_ (0 : unitInterval) ?_
      · funext s
        simp only [Function.comp_apply, g₁, g₂]
        rw [AddCircle.coe_add, hLifts s 1, hLifts s 0, AddCircle.coe_period, add_zero]
        exact congrArg θ_proj (hPer₀ s.1 s.2).symm
      · simp only [g₁, g₂, hZero]
        change (1 : ℝ) = (0 : ℝ) + 1
        ring
    have hEdge1 : H_tilde (1, 1) = H_tilde (1, 0) + 1 := congr_fun hg_eq 1
    let k₁ : unitInterval → ℝ := fun t => H_tilde (1, t)
    let k₂ : unitInterval → ℝ := fun _ => H_tilde (1, 0)
    have hk_eq : k₁ = k₂ := by
      refine cov.eq_of_comp_eq (H_tilde.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const ?_ (0 : unitInterval) rfl
      funext t
      simp only [Function.comp_apply, k₁, k₂]
      rw [hLifts 1 t, hLifts 1 0]
      change θ_proj (H₀ (1, t.1)) = θ_proj (H₀ (1, 0))
      rw [(hEnd₀ t.1 t.2).2, (hEnd₀ 0 ⟨le_rfl, zero_le_one⟩).2]
    have hEdge2 : H_tilde (1, 1) = H_tilde (1, 0) := congr_fun hk_eq 1
    linarith

  
  let T_B : Set R3 := O_B ∩ (M \ interior M)
  let ι_strip : R3 → R3 := fun z =>
    f (BraidClosure.mkR3 (r_cut * z 0) (r_cut * z 1) (2 * z 2))
  let ι_strip_inv : R3 → R3 := fun y =>
    let u := f_inv y
    BraidClosure.mkR3 (u 0 / r_cut) (u 1 / r_cut) (u 2 / 2)
  have hCont_strip : Continuous ι_strip :=
    hCont_f.comp (hContMk (continuous_const.mul (hCoord 0))
      (continuous_const.mul (hCoord 1)) (continuous_const.mul (hCoord 2)))
  have hCont_strip_inv : Continuous ι_strip_inv :=
    hContMk (((hCoord 0).comp hCont_finv).div_const r_cut)
      (((hCoord 1).comp hCont_finv).div_const r_cut)
      (((hCoord 2).comp hCont_finv).div_const 2)
  have hLeft_strip : ∀ z : R3, ι_strip_inv (ι_strip z) = z := by
    intro z
    dsimp only [ι_strip, ι_strip_inv]
    rw [hLeft_f, hMk0, hMk1, hMk2,
      mul_div_cancel_left₀ (z 0) hr_ne,
      mul_div_cancel_left₀ (z 1) hr_ne,
      mul_div_cancel_left₀ (z 2) two_ne_zero,
      hMkId z]
  have hRight_strip : ∀ y : R3, ι_strip (ι_strip_inv y) = y := by
    intro y
    dsimp only [ι_strip, ι_strip_inv]
    rw [hMk0, hMk1, hMk2,
      mul_div_cancel₀ ((f_inv y) 0) hr_ne,
      mul_div_cancel₀ ((f_inv y) 1) hr_ne,
      mul_div_cancel₀ ((f_inv y) 2) two_ne_zero,
      hMkId (f_inv y), hRight_f y]
  have hMaps_strip : Set.MapsTo ι_strip cylStrip116 T_B := by
    intro z hz
    dsimp only [T_B, O_B]
    rw [hStripEq]
    refine ⟨BraidClosure.mkR3 (r_cut * z 0) (r_cut * z 1) (2 * z 2), ⟨?_, ?_⟩, rfl⟩
    · rw [hMk0, hMk1, abs_mul, abs_mul, abs_of_nonneg hr_nonneg,
        ← mul_max_of_nonneg _ _ hr_nonneg, hz.1, mul_one]
    · rw [hMk2, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith [hz.2]
  have hMaps_strip_inv : Set.MapsTo ι_strip_inv T_B cylStrip116 := by
    intro y hy
    dsimp only [T_B, O_B] at hy
    rw [hStripEq] at hy
    rcases hy with ⟨u, ⟨hu_max, hu_z⟩, rfl⟩
    dsimp only [ι_strip_inv]
    rw [hLeft_f u]
    have hr_inv_nonneg : 0 ≤ r_cut⁻¹ := inv_nonneg.mpr hr_nonneg
    refine ⟨?_, ?_⟩
    · rw [hMk0, hMk1, div_eq_inv_mul, div_eq_inv_mul, abs_mul, abs_mul,
        abs_of_nonneg hr_inv_nonneg, ← mul_max_of_nonneg _ _ hr_inv_nonneg,
        hu_max, inv_mul_cancel₀ hr_ne]
    · rw [hMk2, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith
  have hPushNull : ∀ {X Y : Set R3} {φ : R3 → R3} {γ₁ γ₂ : ℝ → R3},
      Continuous φ → Set.MapsTo φ X Y →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, φ (γ₁ t) = γ₂ t) →
      IsNullhomotopicLoopIn X γ₁ → IsNullhomotopicLoopIn Y γ₂ := by
    intro X Y φ γ₁ γ₂ hCont_φ hMaps_φ hEq ⟨H, hCH, hMem, hEnd, hPer⟩
    refine ⟨fun q => φ (H q), hCont_φ.comp_continuousOn hCH,
      fun s hs t ht => hMaps_φ (hMem s hs t ht), ?_,
      fun s hs => congrArg φ (hPer s hs)⟩
    intro t ht
    exact ⟨by dsimp; rw [(hEnd t ht).1, hEq t ht],
      by dsimp; rw [(hEnd t ht).2, hEq 0 ⟨le_rfl, zero_le_one⟩]⟩

  have hEss_OB : ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M)) γ₀ := by
    intro hNull
    apply hNotNull_id
    refine hPushNull hCont_strip_inv hMaps_strip_inv (fun t _ => ?_) hNull
    have hFwd : ι_strip (cubeRimLoop id t) = γ₀ t := by
      dsimp only [ι_strip, cubeRimLoop, id, γ₀, scddRimLoop, r_cut]
      exact congrArg f (hMkEq (by rw [hMk0]) (by rw [hMk1]) (by rw [hMk2]; ring))
    rw [← hFwd, hLeft_strip]

  refine ⟨hOpen_OB, hCont_γ₀, hClosed_γ₀, hMaps_γ₀, hNull_M, hEss_OB, ?_⟩
  intro E_Δ _hCont_E hRim_E hEss_E
  refine ⟨?_, ?_⟩
  · intro x hx
    exact hMaps_strip_inv (hRim_E x hx.1 hx.2)
  · intro hNull_α
    apply hEss_E
    refine hPushNull hCont_strip hMaps_strip (fun t _ => ?_) hNull_α
    change ι_strip (ι_strip_inv (E_Δ (BraidClosure.mkR3 (sqPerimParam 1 (8 * t)).1
      (sqPerimParam 1 (8 * t)).2 0))) = cubeRimLoop E_Δ t
    rw [hRight_strip]
    rfl


theorem concordance_annulus_flare_and_slab_assembly (_hPAOpen : PAOpenAndSubPartitionProp)
    (_hTK : PAOrientedToolkitProp)
    (hLat : scddGlobalPALatticeSpec)
    (hRestr : ∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
      IsPolyCellPartition X cells_X → X ⊆ Y →
      IsPiecewiseAffineMapOn Y F → IsPiecewiseAffineMapOn X F)
    (hBandConc : ∀ (η_rim : ℝ) (α_rim : R3 → R3),
      η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      IsPiecewiseAffineMapOn (cubeRimShell η_rim) α_rim →
      Set.InjOn α_rim (cubeRimShell η_rim) →
      Set.MapsTo α_rim cubeRim cylStrip116 →
      ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop α_rim) →
      ∃ (ε₀ ε₂ : ℝ) (Ψ_frame Ψ_frame_inv : R3 → R3),
        (ε₀ = 1 ∨ ε₀ = -1) ∧
        (ε₂ = 1 ∨ ε₂ = -1) ∧
        IsPLHomeoOn cubeFrame316 cubeFrame316 Ψ_frame Ψ_frame_inv ∧
        IsPiecewiseAffineMapOn (cubeFrame316 ∩ cubeBox532) Ψ_frame ∧
        (∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 → Ψ_frame w = w) ∧
        (∀ w ∈ cubeFrame316, |w 2| = 3 / 16 → Ψ_frame w = w) ∧
        (∀ w ∈ cubeFrame316,
          max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 / 2 ↔ max (|w 0|) (|w 1|) = 1 / 2) ∧
        (∀ w ∈ cubeFrame316,
          max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 ↔ max (|w 0|) (|w 1|) = 1) ∧
        (∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 / 2 → |w 2| ≤ 5 / 32 →
          Ψ_frame w =
            let q := α_rim (BraidClosure.mkR3 (ε₀ * 2 * w 0) (2 * w 1) (ε₂ * (32 / 5) * w 2))
            BraidClosure.mkR3 (q 0 / 2) (q 1 / 2) (q 2)))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f f_inv : R3 → R3) (M : Set R3) (cells_M : List PolyCell3) (E_Δ : R3 → R3)
    (hCont_f : Continuous f) (hCont_finv : Continuous f_inv)
    (hLeft_f : ∀ x : R3, f_inv (f x) = x)
    (hRight_f : ∀ y : R3, f (f_inv y) = y)
    (hPA_f : IsPiecewiseAffineMapOn (twoHandleRimCollar η 1) f)
    (hMan : IsSCDDRegularSliceManifold η f f_inv M cells_M)
    (hPA_E : IsPiecewiseAffineMapOn (closedCube3 1) E_Δ)
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hSub_E : E_Δ '' closedCube3 1 ⊆ M)
    (hRim_E : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      E_Δ x ∈ scddOpenRimStrip η f ∩ (M \ interior M))
    (hMaps_α : Set.MapsTo (scddAlphaRim η f_inv E_Δ) cubeRim cylStrip116)
    (hEss_α : ¬ IsNullhomotopicLoopIn cylStrip116
      (cubeRimLoop (scddAlphaRim η f_inv E_Δ))) :
    ∃ Φ : R3 → R3,
      IsPiecewiseAffineMapOn (twoHandleBox (1 - 5 * η / 8) (1 / 4)) Φ ∧
      Set.InjOn Φ (twoHandleBox (1 - 5 * η / 8) (1 / 4)) ∧
      IsOpen (Φ '' twoHandleOpen (1 - 5 * η / 8) (1 / 4)) ∧
      (∀ u ∈ twoHandleBox (1 - 5 * η / 8) (1 / 4),
        1 - 13 * η / 16 ≤ max (|u 0|) (|u 1|) → Φ u = f u) ∧
      (∀ u ∈ twoHandleBox (1 - 13 * η / 16) (1 / 4),
        max (|u 0|) (|u 1|) < 1 - 13 * η / 16 →
        f_inv (Φ u) ∈ twoHandleOpen (1 - 13 * η / 16) (3 / 4)) :=
by
  classical
  let _ := hCont_f
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2

  let r_cut : ℝ := 1 - 7 * η / 8
  let c_in : ℝ := 1 - 13 * η / 16
  let c_mid : ℝ := 1 - 5 * η / 8
  let c_fat : ℝ := 1 - 9 * η / 16
  have hr_cut_pos : 0 < r_cut := by dsimp [r_cut]; linarith
  have hr_cut_ne : r_cut ≠ 0 := ne_of_gt hr_cut_pos
  have hrc_lt : r_cut < c_in := by dsimp [r_cut, c_in]; linarith
  have hc_in_pos : 0 < c_in := lt_trans hr_cut_pos hrc_lt
  have hc_in_ne : c_in ≠ 0 := ne_of_gt hc_in_pos
  have h2rc_pos : 0 < 2 * r_cut - c_in := by dsimp [r_cut, c_in]; linarith
  have hc_in_lt_mid : c_in < c_mid := by dsimp [c_in, c_mid]; linarith
  have hc_mid_lt_fat : c_mid < c_fat := by dsimp [c_mid, c_fat]; linarith
  have hc_fat_lt1 : c_fat < 1 := by dsimp [c_fat]; linarith
  have hc_mid_pos : 0 < c_mid := lt_trans hc_in_pos hc_in_lt_mid
  have hc_fat_pos : 0 < c_fat := lt_trans hc_mid_pos hc_mid_lt_fat

  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hFin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hFin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hFin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_max01 : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    ((hCont_coord 0).abs).max ((hCont_coord 1).abs)

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using hNorm_le_two_sup x 1 (by norm_num) hx

  have hInner : ∀ (c₀ c₁ c₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
    intro c₀ c₁ c₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
    ring

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq, hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> exact ⟨by linarith, by linarith⟩
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)

  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)

  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩

  have hBoxListPart : ∀ {α : Type} (L : List α) (lo hi : α → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (hi b |> fun _ => lo b) (hi b))) →
      IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        (L.map (fun a => boxPolyCell (lo a) (hi a))) := by
    intro α L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      rw [hBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha)
      rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1,
          (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      refine hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) ?_
      intro hEq
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
    · ext x
      simp only [Set.mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ha, by rwa [← hBoxCellSet]⟩

  have hSingleBoxPart : ∀ lo hi : R3, (∀ i : Fin 3, lo i < hi i) →
      IsPolyCellPartition (closedBox3 lo hi) [boxPolyCell lo hi] := by
    intro lo hi hLt
    have hPart1 := hBoxListPart [()] (fun _ => lo) (fun _ => hi) (by decide)
      (fun _ _ => hLt) (fun _ _ _ _ hne => absurd rfl hne)
    simpa using hPart1

  let frameSet (a b H : ℝ) : Set R3 :=
    {x : R3 | a ≤ max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) ≤ b ∧ |x 2| ≤ H}

  have hClosedFrame : ∀ a b H : ℝ, IsClosed (frameSet a b H) := by
    intro a b H
    exact (isClosed_le continuous_const hCont_max01).inter
      ((isClosed_le hCont_max01 continuous_const).inter
        (isClosed_le (hCont_coord 2).abs continuous_const))

  have hFramePart : ∀ a b H : ℝ, 0 < a → a < b → 0 < H →
      ∃ cells : List PolyCell3, IsPolyCellPartition (frameSet a b H) cells := by
    intro a b H ha hab hH
    let loF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 a (-b) (-H)
      | 1 => BraidClosure.mkR3 (-b) (-b) (-H)
      | 2 => BraidClosure.mkR3 (-a) a (-H)
      | _ => BraidClosure.mkR3 (-a) (-b) (-H)
    let hiF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 b b H
      | 1 => BraidClosure.mkR3 (-a) b H
      | 2 => BraidClosure.mkR3 a b H
      | _ => BraidClosure.mkR3 a (-a) H
    have hPart4 := hBoxListPart (List.finRange 4) loF hiF (List.nodup_finRange 4)
      (by
        intro k _ i
        fin_cases k <;> fin_cases i <;>
          simp only [hFin0, hFin1, hFin2, loF, hiF, hMk0, hMk1, hMk2] <;> linarith)
      (by
        intro k₁ _ k₂ _ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have h10 := hx₁ 0; have h11 := hx₁ 1
        have h20 := hx₂ 0; have h21 := hx₂ 1
        fin_cases k₁ <;> fin_cases k₂ <;> (try exact absurd rfl hne) <;>
          simp only [loF, hiF, hMk0, hMk1] at h10 h11 h20 h21 <;> linarith)
    have hSetEq : {x : R3 | ∃ k ∈ List.finRange 4, x ∈ closedBox3 (loF k) (hiF k)} =
        frameSet a b H := by
      ext x
      simp only [Set.mem_setOf_eq, List.mem_finRange, true_and, frameSet]
      constructor
      · rintro ⟨k, hk⟩
        have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
        fin_cases k <;> simp only [loF, hiF, hMk0, hMk1, hMk2] at h0 h1 h2
        · exact ⟨le_trans (by linarith [le_abs_self (x 0)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, h0.2⟩) (abs_le.mpr h1), abs_le.mpr h2⟩
        · exact ⟨le_trans (by linarith [neg_le_abs (x 0)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨h0.1, by linarith⟩) (abs_le.mpr h1), abs_le.mpr h2⟩
        · exact ⟨le_trans (by linarith [le_abs_self (x 1)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h1.2⟩),
            abs_le.mpr h2⟩
        · exact ⟨le_trans (by linarith [neg_le_abs (x 1)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h1.1, by linarith⟩),
            abs_le.mpr h2⟩
      · rintro ⟨hlo, hhi, hz2⟩
        have hx0 : |x 0| ≤ b := le_trans (le_max_left _ _) hhi
        have hx1 : |x 1| ≤ b := le_trans (le_max_right _ _) hhi
        rcases abs_le.mp hx0 with ⟨h0a, h0b⟩
        rcases abs_le.mp hx1 with ⟨h1a, h1b⟩
        rcases abs_le.mp hz2 with ⟨h2a, h2b⟩
        by_cases hE : a ≤ x 0
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, loF, hiF, hMk0, hMk1, hMk2] <;>
            exact ⟨by linarith, by linarith⟩
        · by_cases hW : x 0 ≤ -a
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, loF, hiF, hMk0, hMk1, hMk2] <;>
              exact ⟨by linarith, by linarith⟩
          · have hx0_lt : |x 0| < a := abs_lt.mpr ⟨by linarith, by linarith⟩
            have hx1_ge : a ≤ |x 1| := by
              rcases le_max_iff.mp hlo with h0 | h1
              · linarith
              · exact h1
            rcases le_abs.mp hx1_ge with hN | hS
            · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, loF, hiF, hMk0, hMk1, hMk2] <;>
                exact ⟨by linarith, by linarith⟩
            · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, loF, hiF, hMk0, hMk1, hMk2] <;>
                exact ⟨by linarith, by linarith⟩
    rw [hSetEq] at hPart4
    exact ⟨_, hPart4⟩

  have hTwoHandleBoxEq : ∀ r H : ℝ,
      twoHandleBox r H =
        closedBox3 (BraidClosure.mkR3 (-r) (-r) (-H)) (BraidClosure.mkR3 r r H) := by
    intro r H
    ext u
    simp only [twoHandleBox, closedBox3, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2]
      · exact abs_le.mp h0
      · exact abs_le.mp h1
      · exact abs_le.mp h2
    · intro h
      exact ⟨abs_le.mpr (h 0), abs_le.mpr (h 1), abs_le.mpr (h 2)⟩

  have hTwoHandleOpenEq : ∀ r H : ℝ,
      twoHandleOpen r H =
        openBox3 (BraidClosure.mkR3 (-r) (-r) (-H)) (BraidClosure.mkR3 r r H) := by
    intro r H
    ext u
    simp only [twoHandleOpen, openBox3, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2]
      · exact abs_lt.mp h0
      · exact abs_lt.mp h1
      · exact abs_lt.mp h2
    · intro h
      exact ⟨abs_lt.mpr (h 0), abs_lt.mpr (h 1), abs_lt.mpr (h 2)⟩

  
  have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X G → Set.EqOn F G X → IsPiecewiseAffineMapOn X F := by
    rintro X F G ⟨hCont, cells, hPart, hAff⟩ hEq
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx; rw [hPart.2.2]; exact ⟨H, hH, hx⟩

  let diagLin (s₀ s₁ s₂ : ℝ) : R3 →ₗ[ℝ] R3 :=
    { toFun := fun u => BraidClosure.mkR3 (s₀ * u 0) (s₁ * u 1) (s₂ * u 2)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
        · change s₀ * (u 0 + v 0) = s₀ * u 0 + s₀ * v 0; ring
        · change s₁ * (u 1 + v 1) = s₁ * u 1 + s₁ * v 1; ring
        · change s₂ * (u 2 + v 2) = s₂ * u 2 + s₂ * v 2; ring
      map_smul' := fun r u => by
        ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
        · change s₀ * (r * u 0) = r * (s₀ * u 0); ring
        · change s₁ * (r * u 1) = r * (s₁ * u 1); ring
        · change s₂ * (r * u 2) = r * (s₂ * u 2); ring }

  have hDiag_apply : ∀ (s₀ s₁ s₂ : ℝ) (u : R3),
      (diagLin s₀ s₁ s₂).toAffineMap u = BraidClosure.mkR3 (s₀ * u 0) (s₁ * u 1) (s₂ * u 2) :=
    fun _ _ _ _ => rfl

  have hAffPA : ∀ {X : Set R3} {cells_X : List PolyCell3} (B : R3 →ᵃ[ℝ] R3),
      IsPolyCellPartition X cells_X → IsPiecewiseAffineMapOn X B := by
    intro X cells_X B hPart
    exact ⟨B.continuous_of_finiteDimensional.continuousOn, cells_X, hPart,
      fun _ _ => ⟨B, fun _ _ => rfl⟩⟩

  have hPostAffPA : ∀ {X : Set R3} {G : R3 → R3} (B : R3 →ᵃ[ℝ] R3),
      IsPiecewiseAffineMapOn X G → IsPiecewiseAffineMapOn X (fun x => B (G x)) := by
    rintro X G B ⟨hCG, cells, hPart, hAff⟩
    refine ⟨B.continuous_of_finiteDimensional.comp_continuousOn hCG, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    exact ⟨B.comp A, fun x hx => congrArg B (hA hx)⟩

  
  have hComp_col : IsCompact (twoHandleRimCollar η 1) := by
    have hCl : IsClosed (twoHandleRimCollar η 1) := hClosedFrame (1 - η) 1 1
    refine IsCompact.of_isClosed_subset hCompactCube1 hCl ?_
    rintro x ⟨_, hhi, hz2⟩ i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2]
    · exact le_trans (le_max_left _ _) hhi
    · exact le_trans (le_max_right _ _) hhi
    · exact hz2

  have hInj_f : Function.Injective f := Function.LeftInverse.injective hLeft_f
  obtain ⟨F_inv_col, hPL_col⟩ :=
    (_hPAOpen.1 (twoHandleRimCollar η 1) f hComp_col hPA_f hInj_f.injOn).2
  have hPA_finv_col : IsPiecewiseAffineMapOn (f '' twoHandleRimCollar η 1) f_inv := by
    refine hPA_congr hPL_col.2.1 ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [hLeft_f u, hPL_col.2.2.2.2.1 u hu]

  let U_col_int : Set R3 :=
    {u : R3 | 1 - η < max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) < 1 ∧ |u 2| < 1}
  have hOpen_Ucol : IsOpen U_col_int :=
    (isOpen_lt continuous_const hCont_max01).inter
      ((isOpen_lt hCont_max01 continuous_const).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const))
  let V_open : Set R3 := f_inv ⁻¹' U_col_int
  have hOpen_V : IsOpen V_open := hOpen_Ucol.preimage hCont_finv
  have hV_sub_img : V_open ⊆ f '' twoHandleRimCollar η 1 := by
    intro y hy
    exact ⟨f_inv y, ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2⟩, hRight_f y⟩

  have hRim_in_V : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_Δ x ∈ V_open := by
    intro x hx hmax
    rcases (hRim_E x hx hmax).1 with ⟨u, ⟨hu_lo, hu_hi, hu2⟩, hEq⟩
    change f_inv (E_Δ x) ∈ U_col_int
    rw [← hEq, hLeft_f u]
    exact ⟨by linarith, by linarith, by linarith⟩

  let K_bad : Set R3 := closedCube3 1 ∩ E_Δ ⁻¹' V_openᶜ
  have hClosed_Kbad : IsClosed K_bad :=
    hPA_E.1.preimage_isClosed_of_isClosed hClosedCube1 (isClosed_compl_iff.mpr hOpen_V)
  have hComp_Kbad : IsCompact K_bad :=
    IsCompact.of_isClosed_subset hCompactCube1 hClosed_Kbad Set.inter_subset_left

  have hExists_η_rim : ∃ η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Set.MapsTo E_Δ (cubeRimShell η_rim) (f '' twoHandleRimCollar η 1) := by
    by_cases hNe : K_bad.Nonempty
    · obtain ⟨x_max, hx_max, hMax⟩ :=
        hComp_Kbad.exists_isMaxOn hNe hCont_max01.continuousOn
      have hMax' : ∀ x ∈ K_bad, max (|x 0|) (|x 1|) ≤ max (|x_max 0|) (|x_max 1|) :=
        isMaxOn_iff.mp hMax
      have hg_le1 : max (|x_max 0|) (|x_max 1|) ≤ 1 :=
        max_le (hx_max.1 0) (hx_max.1 1)
      have hg_lt1 : max (|x_max 0|) (|x_max 1|) < 1 := by
        rcases lt_or_eq_of_le hg_le1 with hlt | heq
        · exact hlt
        · exfalso; exact hx_max.2 (hRim_in_V x_max hx_max.1 heq)
      let η_rim : ℝ := min (1 / 4) ((1 - max (|x_max 0|) (|x_max 1|)) / 2)
      have hη_rim_pos : 0 < η_rim := lt_min (by norm_num) (by linarith)
      have hη_rim_lt : η_rim < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨η_rim, ⟨hη_rim_pos, hη_rim_lt⟩, ?_⟩
      intro x hx
      apply hV_sub_img
      by_contra hnotV
      have hx_bad : x ∈ K_bad := ⟨hx.1, hnotV⟩
      have hle := hMax' x hx_bad
      have hge : 1 - (1 - max (|x_max 0|) (|x_max 1|)) / 2 ≤ max (|x 0|) (|x 1|) :=
        le_trans (by linarith [min_le_right (1 / 4 : ℝ) ((1 - max (|x_max 0|) (|x_max 1|)) / 2)]) hx.2
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hNe
      refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro x hx
      apply hV_sub_img
      by_contra hnotV
      have hx_bad : x ∈ K_bad := ⟨hx.1, hnotV⟩
      rw [hNe] at hx_bad
      exact hx_bad

  obtain ⟨η_rim, hη_rim, hMaps_E_rim⟩ := hExists_η_rim
  have hRimShellEq : cubeRimShell η_rim = frameSet (1 - η_rim) 1 1 := by
    ext x
    simp only [cubeRimShell, closedCube3, frameSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hxc, hlo⟩
      exact ⟨hlo, max_le (hxc 0) (hxc 1), hxc 2⟩
    · rintro ⟨hlo, hhi, hz2⟩
      refine ⟨fun i => ?_, hlo⟩
      fin_cases i <;> simp only [hFin0, hFin1, hFin2]
      · exact le_trans (le_max_left _ _) hhi
      · exact le_trans (le_max_right _ _) hhi
      · exact hz2

  obtain ⟨cells_rim, hPart_rim⟩ :=
    hFramePart (1 - η_rim) 1 1 (by linarith [hη_rim.2]) (by linarith [hη_rim.1]) (by norm_num)
  rw [← hRimShellEq] at hPart_rim
  have hPA_E_rim : IsPiecewiseAffineMapOn (cubeRimShell η_rim) E_Δ :=
    hRestr (cubeRimShell η_rim) (closedCube3 1) cells_rim E_Δ hPart_rim
      (fun _ hx => hx.1) hPA_E
  have hPA_finvE_rim : IsPiecewiseAffineMapOn (cubeRimShell η_rim) (fun x => f_inv (E_Δ x)) :=
    _hTK.1 (cubeRimShell η_rim) (f '' twoHandleRimCollar η 1) E_Δ f_inv
      hPA_E_rim hMaps_E_rim hPA_finv_col
  let B_scale : R3 →ᵃ[ℝ] R3 := (diagLin r_cut⁻¹ r_cut⁻¹ 2⁻¹).toAffineMap
  have hPA_α : IsPiecewiseAffineMapOn (cubeRimShell η_rim) (scddAlphaRim η f_inv E_Δ) := by
    refine hPA_congr (hPostAffPA B_scale hPA_finvE_rim) ?_
    intro x _
    ext i
    fin_cases i <;>
      simp only [hFin0, hFin1, hFin2, scddAlphaRim, B_scale, hDiag_apply, hMk0, hMk1, hMk2]
    · exact div_eq_inv_mul _ r_cut
    · exact div_eq_inv_mul _ r_cut
    · ring

  have hInj_α : Set.InjOn (scddAlphaRim η f_inv E_Δ) (cubeRimShell η_rim) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have h0 : (f_inv (E_Δ x₁)) 0 / r_cut = (f_inv (E_Δ x₂)) 0 / r_cut :=
      congrArg (fun q : R3 => q 0) hEq
    have h1 : (f_inv (E_Δ x₁)) 1 / r_cut = (f_inv (E_Δ x₂)) 1 / r_cut :=
      congrArg (fun q : R3 => q 1) hEq
    have h2 : (f_inv (E_Δ x₁)) 2 / 2 = (f_inv (E_Δ x₂)) 2 / 2 :=
      congrArg (fun q : R3 => q 2) hEq
    have hfinv_eq : f_inv (E_Δ x₁) = f_inv (E_Δ x₂) := by
      ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
      · exact (div_left_inj' hr_cut_ne).mp h0
      · exact (div_left_inj' hr_cut_ne).mp h1
      · linarith
    have hE_eq : E_Δ x₁ = E_Δ x₂ := by
      calc E_Δ x₁ = f (f_inv (E_Δ x₁)) := (hRight_f _).symm
        _ = f (f_inv (E_Δ x₂)) := by rw [hfinv_eq]
        _ = E_Δ x₂ := hRight_f _
    exact hInj_E hx₁.1 hx₂.1 hE_eq

  obtain ⟨ε₀, ε₂, Ψ_frame, Ψ_frame_inv, hε₀, hε₂, hPL_Ψ, _, hΨ_out_id, _,
      hΨ_in_iff, hΨ_out_iff, hΨ_waist⟩ :=
    hBandConc η_rim (scddAlphaRim η f_inv E_Δ) hη_rim hPA_α hInj_α hMaps_α hEss_α

  
  let A_ann : R3 → R3 := scddAnnFwd r_cut c_in
  have hPA_ann : IsPiecewiseAffineMapOn cubeFrame316 A_ann := by
    have hGPAConst : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
      intro c
      have h := hLat.1 0 c
      have hEq : (fun x : R3 => inner ℝ (0 : R3) x + c) = fun _ => c := by
        funext x; simp
      rwa [hEq] at h
    have hGPACoord0 : IsGlobalPA (fun x : R3 => x 0) := by
      have h := hLat.1 (BraidClosure.mkR3 1 0 0) 0
      have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) = fun x => x 0 := by
        funext x; rw [hInner]; ring
      rwa [hEq] at h
    have hGPACoord1 : IsGlobalPA (fun x : R3 => x 1) := by
      have h := hLat.1 (BraidClosure.mkR3 0 1 0) 0
      have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) = fun x => x 1 := by
        funext x; rw [hInner]; ring
      rwa [hEq] at h
    have hGPACoord2 : IsGlobalPA (fun x : R3 => x 2) := by
      have h := hLat.1 (BraidClosure.mkR3 0 0 1) 0
      have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) = fun x => x 2 := by
        funext x; rw [hInner]; ring
      rwa [hEq] at h
    have hGPANeg : ∀ g : R3 → ℝ, IsGlobalPA g → IsGlobalPA (fun x => -g x) := by
      intro g hg
      have h := hLat.2.1 (-1) g hg
      have hEq : (fun x : R3 => (-1 : ℝ) * g x) = fun x => -g x := by funext x; ring
      rwa [hEq] at h
    have hGPAAbs : ∀ g : R3 → ℝ, IsGlobalPA g → IsGlobalPA (fun x => |g x|) := by
      intro g hg
      have h := (hLat.2.2.1 g (fun x => -g x) hg (hGPANeg g hg)).2.2.1
      have hEq : (fun x : R3 => max (g x) (-g x)) = fun x => |g x| := by
        funext x; exact abs_eq_max_neg.symm
      rwa [hEq] at h
    have hGPARho : IsGlobalPA (fun w : R3 => max (|w 0|) (|w 1|)) :=
      (hLat.2.2.1 _ _ (hGPAAbs _ hGPACoord0) (hGPAAbs _ hGPACoord1)).2.2.1
    have hGPAAnnPos : ∀ T : R3 → ℝ, IsGlobalPA T →
        IsGlobalPA (fun w : R3 => scddAnnPos r_cut c_in (max (|w 0|) (|w 1|)) (T w)) := by
      intro T hT
      have hBranch1 : IsGlobalPA (fun w : R3 => 2 * r_cut * T w) := by
        have h := hLat.2.1 (2 * r_cut) T hT
        simpa [mul_assoc] using h
      have hOmr : IsGlobalPA (fun w : R3 => 1 - max (|w 0|) (|w 1|)) :=
        (hLat.2.2.1 _ _ (hGPAConst 1) hGPARho).2.1
      have hBranch2 : IsGlobalPA (fun w : R3 =>
          c_in * T w + (2 * r_cut - c_in) * (1 - max (|w 0|) (|w 1|))) :=
        (hLat.2.2.1 _ _ (hLat.2.1 c_in T hT) (hLat.2.1 (2 * r_cut - c_in) _ hOmr)).1
      exact (hLat.2.2.1 _ _ (hGPAConst 0)
        ((hLat.2.2.1 _ _ hBranch1 hBranch2).2.2.2)).2.2.1
    have hGPA0 : IsGlobalPA (fun w : R3 =>
        scddAnnPos r_cut c_in (max (|w 0|) (|w 1|)) (max 0 (w 0)) -
          scddAnnPos r_cut c_in (max (|w 0|) (|w 1|)) (max 0 (-w 0))) :=
      (hLat.2.2.1 _ _
        (hGPAAnnPos _ ((hLat.2.2.1 _ _ (hGPAConst 0) hGPACoord0).2.2.1))
        (hGPAAnnPos _ ((hLat.2.2.1 _ _ (hGPAConst 0) (hGPANeg _ hGPACoord0)).2.2.1))).2.1
    have hGPA1 : IsGlobalPA (fun w : R3 =>
        scddAnnPos r_cut c_in (max (|w 0|) (|w 1|)) (max 0 (w 1)) -
          scddAnnPos r_cut c_in (max (|w 0|) (|w 1|)) (max 0 (-w 1))) :=
      (hLat.2.2.1 _ _
        (hGPAAnnPos _ ((hLat.2.2.1 _ _ (hGPAConst 0) hGPACoord1).2.2.1))
        (hGPAAnnPos _ ((hLat.2.2.1 _ _ (hGPAConst 0) (hGPANeg _ hGPACoord1)).2.2.1))).2.1
    have hGPA2 : IsGlobalPA (fun w : R3 => 2 * w 2) := hLat.2.1 2 _ hGPACoord2
    obtain ⟨cells_316, hPart_316⟩ := hFramePart (1 / 2) 1 (3 / 16) (by norm_num) (by norm_num) (by norm_num)
    exact hLat.2.2.2 cubeFrame316 cells_316 _ _ _ hPart_316 hGPA0 hGPA1 hGPA2

  let annOdd (rho s : ℝ) : ℝ :=
    scddAnnPos r_cut c_in rho (max 0 s) - scddAnnPos r_cut c_in rho (max 0 (-s))

  have hAnnPos_nonneg : ∀ rho ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
      scddAnnPos r_cut c_in rho t =
        min (2 * r_cut * t) (c_in * t + (2 * r_cut - c_in) * (1 - rho)) := by
    intro rho hrho t ht
    dsimp [scddAnnPos]
    have h1 : 0 ≤ 2 * r_cut * t := by nlinarith
    have h2 : 0 ≤ c_in * t + (2 * r_cut - c_in) * (1 - rho) := by nlinarith [hrho.2]
    exact max_eq_right (le_min h1 h2)

  have hAnnPos_zero : ∀ rho ∈ Set.Icc (1 / 2 : ℝ) 1, scddAnnPos r_cut c_in rho 0 = 0 := by
    intro rho hrho
    rw [hAnnPos_nonneg rho hrho 0 le_rfl]
    simp only [mul_zero, zero_add]
    exact min_eq_left (by nlinarith [hrho.2])

  have hAnnPos_strict : ∀ rho ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
      scddAnnPos r_cut c_in rho t₁ < scddAnnPos r_cut c_in rho t₂ := by
    intro rho hrho t₁ t₂ ht₁ hlt
    rw [hAnnPos_nonneg rho hrho t₁ ht₁, hAnnPos_nonneg rho hrho t₂ (by linarith)]
    refine lt_min ?_ ?_
    · exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)

  have hAnnPos_mono : ∀ rho ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      scddAnnPos r_cut c_in rho t₁ ≤ scddAnnPos r_cut c_in rho t₂ := by
    intro rho hrho t₁ t₂ ht₁ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hAnnPos_strict rho hrho t₁ t₂ ht₁ hlt)

  have hAnnOdd_eval : ∀ rho ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ s : ℝ,
      (0 ≤ s → annOdd rho s = scddAnnPos r_cut c_in rho s ∧ 0 ≤ annOdd rho s) ∧
      (s < 0 → annOdd rho s = -scddAnnPos r_cut c_in rho (-s) ∧ annOdd rho s < 0) ∧
      |annOdd rho s| = scddAnnPos r_cut c_in rho |s| := by
    intro rho hrho s
    by_cases hs : 0 ≤ s
    · have hm1 : max 0 s = s := max_eq_right hs
      have hm2 : max 0 (-s) = 0 := max_eq_left (by linarith)
      have hval : annOdd rho s = scddAnnPos r_cut c_in rho s := by
        dsimp [annOdd]; rw [hm1, hm2, hAnnPos_zero rho hrho, sub_zero]
      have hnonneg : 0 ≤ scddAnnPos r_cut c_in rho s := by
        rw [← hAnnPos_zero rho hrho]; exact hAnnPos_mono rho hrho 0 s le_rfl hs
      refine ⟨fun _ => ⟨hval, hval ▸ hnonneg⟩, fun hlt => absurd hs (not_le.mpr hlt), ?_⟩
      rw [hval, abs_of_nonneg hnonneg, abs_of_nonneg hs]
    · push_neg at hs
      have hm1 : max 0 s = 0 := max_eq_left (le_of_lt hs)
      have hm2 : max 0 (-s) = -s := max_eq_right (by linarith)
      have hval : annOdd rho s = -scddAnnPos r_cut c_in rho (-s) := by
        dsimp [annOdd]; rw [hm1, hm2, hAnnPos_zero rho hrho, zero_sub]
      have hpos : 0 < scddAnnPos r_cut c_in rho (-s) := by
        rw [← hAnnPos_zero rho hrho]; exact hAnnPos_strict rho hrho 0 (-s) le_rfl (by linarith)
      refine ⟨fun hge => absurd hge (not_le.mpr hs), fun _ => ⟨hval, by linarith⟩, ?_⟩
      rw [hval, abs_neg, abs_of_pos hpos, abs_of_neg hs]

  have hAnnOdd_strict : ∀ rho ∈ Set.Icc (1 / 2 : ℝ) 1, StrictMono (annOdd rho) := by
    intro rho hrho s₁ s₂ hlt
    by_cases hs₁ : 0 ≤ s₁
    · have hs₂ : 0 ≤ s₂ := by linarith
      rw [((hAnnOdd_eval rho hrho s₁).1 hs₁).1, ((hAnnOdd_eval rho hrho s₂).1 hs₂).1]
      exact hAnnPos_strict rho hrho s₁ s₂ hs₁ hlt
    · push_neg at hs₁
      by_cases hs₂ : 0 ≤ s₂
      · exact lt_of_lt_of_le ((hAnnOdd_eval rho hrho s₁).2.1 hs₁).2
          ((hAnnOdd_eval rho hrho s₂).1 hs₂).2
      · push_neg at hs₂
        rw [((hAnnOdd_eval rho hrho s₁).2.1 hs₁).1, ((hAnnOdd_eval rho hrho s₂).2.1 hs₂).1]
        have := hAnnPos_strict rho hrho (-s₂) (-s₁) (by linarith) (by linarith)
        linarith

  have hRad_ann : ∀ w ∈ cubeFrame316,
      max (|(A_ann w) 0|) (|(A_ann w) 1|) =
        r_cut + 2 * (c_in - r_cut) * (max (|w 0|) (|w 1|) - 1 / 2) ∧
      (A_ann w) 2 = 2 * w 2 := by
    intro w hw
    let rho : ℝ := max (|w 0|) (|w 1|)
    have hrho : rho ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hw.1, hw.2.1⟩
    have hv0 : |(A_ann w) 0| = scddAnnPos r_cut c_in rho |w 0| :=
      (hAnnOdd_eval rho hrho (w 0)).2.2
    have hv1 : |(A_ann w) 1| = scddAnnPos r_cut c_in rho |w 1| :=
      (hAnnOdd_eval rho hrho (w 1)).2.2
    have hmax_eq : max (|(A_ann w) 0|) (|(A_ann w) 1|) = scddAnnPos r_cut c_in rho rho := by
      rw [hv0, hv1]
      rcases max_choice (|w 0|) (|w 1|) with h0 | h1
      · change max (scddAnnPos r_cut c_in rho |w 0|) (scddAnnPos r_cut c_in rho |w 1|) =
          scddAnnPos r_cut c_in rho (max (|w 0|) (|w 1|))
        rw [h0]
        exact max_eq_left (hAnnPos_mono rho hrho |w 1| |w 0| (abs_nonneg _)
          (h0 ▸ le_max_right _ _))
      · change max (scddAnnPos r_cut c_in rho |w 0|) (scddAnnPos r_cut c_in rho |w 1|) =
          scddAnnPos r_cut c_in rho (max (|w 0|) (|w 1|))
        rw [h1]
        exact max_eq_right (hAnnPos_mono rho hrho |w 0| |w 1| (abs_nonneg _)
          (h1 ▸ le_max_left _ _))
    have hdiag : scddAnnPos r_cut c_in rho rho = r_cut + 2 * (c_in - r_cut) * (rho - 1 / 2) := by
      rw [hAnnPos_nonneg rho hrho rho (by linarith [hrho.1])]
      have hle : c_in * rho + (2 * r_cut - c_in) * (1 - rho) ≤ 2 * r_cut * rho := by
        nlinarith [hrho.1]
      rw [min_eq_right hle]
      ring
    exact ⟨hmax_eq.trans hdiag, rfl⟩

  have hInj_ann : Set.InjOn A_ann cubeFrame316 := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hrad₁ := (hRad_ann w₁ hw₁).1
    have hrad₂ := (hRad_ann w₂ hw₂).1
    rw [hEq] at hrad₁
    have hrho_eq : max (|w₁ 0|) (|w₁ 1|) = max (|w₂ 0|) (|w₂ 1|) := by
      nlinarith [hrad₁.symm.trans hrad₂]
    let rho : ℝ := max (|w₁ 0|) (|w₁ 1|)
    have hrho : rho ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hw₁.1, hw₁.2.1⟩
    have h0 : annOdd rho (w₁ 0) = annOdd rho (w₂ 0) := by
      have hc := congrArg (fun v : R3 => v 0) hEq
      dsimp [A_ann, scddAnnFwd] at hc
      rw [hMk0, hMk0, ← hrho_eq] at hc
      exact hc
    have h1 : annOdd rho (w₁ 1) = annOdd rho (w₂ 1) := by
      have hc := congrArg (fun v : R3 => v 1) hEq
      dsimp [A_ann, scddAnnFwd] at hc
      rw [hMk1, hMk1, ← hrho_eq] at hc
      exact hc
    have h2 : 2 * w₁ 2 = 2 * w₂ 2 := congrArg (fun v : R3 => v 2) hEq
    ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
    · exact (hAnnOdd_strict rho hrho).injective h0
    · exact (hAnnOdd_strict rho hrho).injective h1
    · linarith

  have hIn_ann : ∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 / 2 →
      A_ann w = BraidClosure.mkR3 (2 * r_cut * w 0) (2 * r_cut * w 1) (2 * w 2) := by
    intro w _ hmax
    have hPos12 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        scddAnnPos r_cut c_in (1 / 2) t = 2 * r_cut * t := by
      intro t ht0 ht12
      rw [hAnnPos_nonneg (1 / 2) ⟨le_rfl, by norm_num⟩ t ht0]
      exact min_eq_left (by nlinarith)
    have hOdd12 : ∀ s : ℝ, |s| ≤ 1 / 2 → annOdd (1 / 2) s = 2 * r_cut * s := by
      intro s hs
      by_cases h0 : 0 ≤ s
      · rw [((hAnnOdd_eval (1 / 2) ⟨le_rfl, by norm_num⟩ s).1 h0).1,
          hPos12 s h0 (abs_le.mp hs).2]
      · push_neg at h0
        rw [((hAnnOdd_eval (1 / 2) ⟨le_rfl, by norm_num⟩ s).2.1 h0).1,
          hPos12 (-s) (by linarith) (by linarith [(abs_le.mp hs).1])]
        ring
    have hw0 : |w 0| ≤ 1 / 2 := hmax ▸ le_max_left _ _
    have hw1 : |w 1| ≤ 1 / 2 := hmax ▸ le_max_right _ _
    ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, A_ann, scddAnnFwd, hMk0, hMk1, hMk2]
    · change annOdd (max (|w 0|) (|w 1|)) (w 0) = 2 * r_cut * w 0
      rw [hmax, hOdd12 (w 0) hw0]
    · change annOdd (max (|w 0|) (|w 1|)) (w 1) = 2 * r_cut * w 1
      rw [hmax, hOdd12 (w 1) hw1]

  have hOut_ann : ∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 →
      A_ann w = BraidClosure.mkR3 (c_in * w 0) (c_in * w 1) (2 * w 2) := by
    intro w _ hmax
    have hPos1 : ∀ t : ℝ, 0 ≤ t → scddAnnPos r_cut c_in 1 t = c_in * t := by
      intro t ht0
      rw [hAnnPos_nonneg 1 ⟨by norm_num, le_rfl⟩ t ht0]
      have hle : c_in * t + (2 * r_cut - c_in) * (1 - 1) ≤ 2 * r_cut * t := by nlinarith
      rw [min_eq_right hle]; ring
    have hOdd1 : ∀ s : ℝ, annOdd 1 s = c_in * s := by
      intro s
      by_cases h0 : 0 ≤ s
      · rw [((hAnnOdd_eval 1 ⟨by norm_num, le_rfl⟩ s).1 h0).1, hPos1 s h0]
      · push_neg at h0
        rw [((hAnnOdd_eval 1 ⟨by norm_num, le_rfl⟩ s).2.1 h0).1, hPos1 (-s) (by linarith)]
        ring
    ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, A_ann, scddAnnFwd, hMk0, hMk1, hMk2]
    · change annOdd (max (|w 0|) (|w 1|)) (w 0) = c_in * w 0
      rw [hmax, hOdd1 (w 0)]
    · change annOdd (max (|w 0|) (|w 1|)) (w 1) = c_in * w 1
      rw [hmax, hOdd1 (w 1)]

  
  have hε₀_abs : |ε₀| = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
  have hε₂_abs : |ε₂| = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have hε₀_ne : ε₀ ≠ 0 := by rcases hε₀ with rfl | rfl <;> norm_num
  have hε₂_ne : ε₂ ≠ 0 := by rcases hε₂ with rfl | rfl <;> norm_num

  let B_fat : Set R3 := twoHandleBox c_fat (9 / 32)
  let D₁ : Set R3 := twoHandleBox (c_in / 2) (9 / 32)
  let D₂ : Set R3 := frameSet (c_in / 2) c_in (9 / 32)
  let D₃ : Set R3 := frameSet c_in c_fat (9 / 32)

  have hD12_eq : D₁ ∪ D₂ = twoHandleBox c_in (9 / 32) := by
    ext u
    simp only [D₁, D₂, twoHandleBox, frameSet, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h0, h1, h2⟩ | ⟨_, hhi, h2⟩)
      · exact ⟨by linarith, by linarith, h2⟩
      · exact ⟨le_trans (le_max_left _ _) hhi, le_trans (le_max_right _ _) hhi, h2⟩
    · rintro ⟨h0, h1, h2⟩
      rcases le_total (max (|u 0|) (|u 1|)) (c_in / 2) with hle | hge
      · exact Or.inl ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle, h2⟩
      · exact Or.inr ⟨hge, max_le h0 h1, h2⟩

  have hBfat_eq : (D₁ ∪ D₂) ∪ D₃ = B_fat := by
    rw [hD12_eq]
    ext u
    simp only [B_fat, D₃, twoHandleBox, frameSet, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h0, h1, h2⟩ | ⟨_, hhi, h2⟩)
      · exact ⟨by linarith, by linarith, h2⟩
      · exact ⟨le_trans (le_max_left _ _) hhi, le_trans (le_max_right _ _) hhi, h2⟩
    · rintro ⟨h0, h1, h2⟩
      rcases le_total (max (|u 0|) (|u 1|)) c_in with hle | hge
      · exact Or.inl ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle, h2⟩
      · exact Or.inr ⟨hge, max_le h0 h1, h2⟩

  have hClosed_TwoHandle : ∀ r H : ℝ, IsClosed (twoHandleBox r H) := by
    intro r H; rw [hTwoHandleBoxEq r H]; exact hClosedBox _ _

  have hInt_TwoHandle : ∀ r H : ℝ, 0 < r → 0 < H →
      interior (twoHandleBox r H) = twoHandleOpen r H := by
    intro r H hr hH
    rw [hTwoHandleBoxEq r H, hTwoHandleOpenEq r H]
    refine (hIntBox _ _ (fun i => ?_)).1
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] <;> linarith

  have hDisj_D1_D2 : Disjoint (interior D₁) (interior D₂) := by
    rw [Set.disjoint_left, hInt_TwoHandle (c_in / 2) (9 / 32) (by linarith) (by norm_num)]
    intro u hu₁ hu₂
    have hlt : max (|u 0|) (|u 1|) < c_in / 2 := max_lt hu₁.1 hu₁.2.1
    have hge : c_in / 2 ≤ max (|u 0|) (|u 1|) := (interior_subset hu₂).1
    linarith

  have hDisj_D12_D3 : Disjoint (interior (D₁ ∪ D₂)) (interior D₃) := by
    rw [Set.disjoint_left, hD12_eq, hInt_TwoHandle c_in (9 / 32) hc_in_pos (by norm_num)]
    intro u hu₁₂ hu₃
    have hlt : max (|u 0|) (|u 1|) < c_in := max_lt hu₁₂.1 hu₁₂.2.1
    have hge : c_in ≤ max (|u 0|) (|u 1|) := (interior_subset hu₃).1
    linarith

  let A_core : R3 →ᵃ[ℝ] R3 :=
    (diagLin (ε₀ * (2 / c_in)) (2 / c_in) (ε₂ * (16 / 5))).toAffineMap
  let L_in : R3 →ᵃ[ℝ] R3 := (diagLin c_in⁻¹ c_in⁻¹ 2⁻¹).toAffineMap
  let Φ₁ : R3 → R3 := fun u => E_Δ (A_core u)
  let Φ₂ : R3 → R3 := fun u => f (A_ann (Ψ_frame (L_in u)))
  let Φ : R3 → R3 := fun u =>
    if max (|u 0|) (|u 1|) ≤ c_in / 2 then Φ₁ u
    else if max (|u 0|) (|u 1|) ≤ c_in then Φ₂ u
    else f u

  have hAcore_max : ∀ u : R3,
      max (|(A_core u) 0|) (|(A_core u) 1|) = (2 / c_in) * max (|u 0|) (|u 1|) := by
    intro u
    have hpos : 0 ≤ 2 / c_in := div_nonneg (by norm_num) (le_of_lt hc_in_pos)
    have h0 : |(A_core u) 0| = (2 / c_in) * |u 0| := by
      change |ε₀ * (2 / c_in) * u 0| = (2 / c_in) * |u 0|
      rw [mul_assoc, abs_mul, hε₀_abs, one_mul, abs_mul, abs_of_nonneg hpos]
    have h1 : |(A_core u) 1| = (2 / c_in) * |u 1| := by
      change |(2 / c_in) * u 1| = (2 / c_in) * |u 1|
      rw [abs_mul, abs_of_nonneg hpos]
    rw [h0, h1, ← mul_max_of_nonneg (|u 0|) (|u 1|) hpos]

  have hAcore_z : ∀ u : R3, |(A_core u) 2| = (16 / 5) * |u 2| := by
    intro u
    change |ε₂ * (16 / 5) * u 2| = (16 / 5) * |u 2|
    rw [mul_assoc, abs_mul, hε₂_abs, one_mul, abs_mul, abs_of_nonneg (by norm_num)]

  have hLin_max : ∀ u : R3,
      max (|(L_in u) 0|) (|(L_in u) 1|) = c_in⁻¹ * max (|u 0|) (|u 1|) := by
    intro u
    have hpos : 0 ≤ c_in⁻¹ := inv_nonneg.mpr (le_of_lt hc_in_pos)
    have h0 : |(L_in u) 0| = c_in⁻¹ * |u 0| := by
      change |c_in⁻¹ * u 0| = c_in⁻¹ * |u 0|
      rw [abs_mul, abs_of_nonneg hpos]
    have h1 : |(L_in u) 1| = c_in⁻¹ * |u 1| := by
      change |c_in⁻¹ * u 1| = c_in⁻¹ * |u 1|
      rw [abs_mul, abs_of_nonneg hpos]
    rw [h0, h1, ← mul_max_of_nonneg (|u 0|) (|u 1|) hpos]

  have hLin_z : ∀ u : R3, |(L_in u) 2| = 2⁻¹ * |u 2| := by
    intro u
    change |2⁻¹ * u 2| = 2⁻¹ * |u 2|
    rw [abs_mul, abs_of_nonneg (by norm_num)]

  have hMaps_Acore : Set.MapsTo A_core D₁ (closedCube3 1) := by
    intro u hu i
    have hmax_le : (2 / c_in) * max (|u 0|) (|u 1|) ≤ 1 := by
      have hle : max (|u 0|) (|u 1|) ≤ c_in / 2 := max_le hu.1 hu.2.1
      have hpos : 0 ≤ 2 / c_in := div_nonneg (by norm_num) (le_of_lt hc_in_pos)
      calc (2 / c_in) * max (|u 0|) (|u 1|) ≤ (2 / c_in) * (c_in / 2) :=
            mul_le_mul_of_nonneg_left hle hpos
        _ = 1 := by field_simp [hc_in_ne]
    fin_cases i <;> simp only [hFin0, hFin1, hFin2]
    · exact le_trans (le_max_left _ _) ((hAcore_max u).trans_le hmax_le)
    · exact le_trans (le_max_right _ _) ((hAcore_max u).trans_le hmax_le)
    · rw [hAcore_z u]; linarith [hu.2.2]

  have hPart_D1 : IsPolyCellPartition D₁
      [boxPolyCell (BraidClosure.mkR3 (-(c_in / 2)) (-(c_in / 2)) (-(9 / 32)))
                   (BraidClosure.mkR3 (c_in / 2) (c_in / 2) (9 / 32))] := by
    dsimp [D₁]; rw [hTwoHandleBoxEq]
    refine hSingleBoxPart _ _ (fun i => ?_)
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] <;> linarith

  have hPA_D1 : IsPiecewiseAffineMapOn D₁ Φ₁ :=
    _hTK.1 D₁ (closedCube3 1) A_core E_Δ (hAffPA A_core hPart_D1) hMaps_Acore hPA_E

  have hMaps_Lin : Set.MapsTo L_in D₂ cubeFrame316 := by
    rintro u ⟨hlo, hhi, hz2⟩
    have hpos : 0 ≤ c_in⁻¹ := inv_nonneg.mpr (le_of_lt hc_in_pos)
    refine ⟨?_, ?_, ?_⟩
    · rw [hLin_max u]
      calc (1 / 2 : ℝ) = c_in⁻¹ * (c_in / 2) := by field_simp [hc_in_ne]
        _ ≤ c_in⁻¹ * max (|u 0|) (|u 1|) := mul_le_mul_of_nonneg_left hlo hpos
    · rw [hLin_max u]
      calc c_in⁻¹ * max (|u 0|) (|u 1|) ≤ c_in⁻¹ * c_in := mul_le_mul_of_nonneg_left hhi hpos
        _ = 1 := inv_mul_cancel₀ hc_in_ne
    · rw [hLin_z u]; linarith

  have hMaps_ann : Set.MapsTo A_ann cubeFrame316 (twoHandleRimCollar η 1) := by
    intro w hw
    obtain ⟨hrad, hz⟩ := hRad_ann w hw
    refine ⟨?_, ?_, ?_⟩
    · rw [hrad]; nlinarith [hw.1, hrc_lt, show 1 - η < r_cut by dsimp [r_cut]; linarith]
    · rw [hrad]; nlinarith [hw.2.1, hrc_lt, hc_in_lt_mid, hc_mid_lt_fat, hc_fat_lt1]
    · change |2 * w 2| ≤ 1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hw.2.2]

  obtain ⟨cells_D2, hPart_D2⟩ := hFramePart (c_in / 2) c_in (9 / 32)
    (by linarith) (by linarith) (by norm_num)
  have hPA_D2 : IsPiecewiseAffineMapOn D₂ Φ₂ := by
    have h1 := _hTK.1 D₂ cubeFrame316 L_in Ψ_frame (hAffPA L_in hPart_D2) hMaps_Lin hPL_Ψ.1
    have h2 := _hTK.1 D₂ cubeFrame316 (fun u => Ψ_frame (L_in u)) A_ann h1
      (fun u hu => hPL_Ψ.2.2.1 (hMaps_Lin hu)) hPA_ann
    exact _hTK.1 D₂ (twoHandleRimCollar η 1) (fun u => A_ann (Ψ_frame (L_in u))) f h2
      (fun u hu => hMaps_ann (hPL_Ψ.2.2.1 (hMaps_Lin hu))) hPA_f

  obtain ⟨cells_D3, hPart_D3⟩ := hFramePart c_in c_fat (9 / 32)
    hc_in_pos (lt_trans hc_in_lt_mid hc_mid_lt_fat) (by norm_num)
  have hPA_D3 : IsPiecewiseAffineMapOn D₃ f :=
    hRestr D₃ (twoHandleRimCollar η 1) cells_D3 f hPart_D3
      (fun _ ⟨hlo, hhi, hz2⟩ =>
        ⟨by linarith [show 1 - η < r_cut by dsimp [r_cut]; linarith, hrc_lt],
         le_trans hhi (le_of_lt hc_fat_lt1), by linarith⟩) hPA_f

  have hEqOn_D1 : Set.EqOn Φ Φ₁ D₁ := by
    intro u hu
    have hle : max (|u 0|) (|u 1|) ≤ c_in / 2 := max_le hu.1 hu.2.1
    dsimp [Φ]; rw [if_pos hle]

  have hEqOn_D2 : Set.EqOn Φ Φ₂ D₂ := by
    intro u hu
    rcases lt_or_eq_of_le hu.1 with hgt | heq
    · dsimp [Φ]; rw [if_neg (not_le.mpr hgt), if_pos hu.2.1]
    · have hmax_eq : max (|u 0|) (|u 1|) = c_in / 2 := heq.symm
      dsimp [Φ]; rw [if_pos (le_of_eq hmax_eq)]
      let w : R3 := L_in u
      have hw_316 : w ∈ cubeFrame316 := hMaps_Lin hu
      have hw_max : max (|w 0|) (|w 1|) = 1 / 2 := by
        dsimp [w]; rw [hLin_max u, hmax_eq]; field_simp [hc_in_ne]
      have hw_z532 : |w 2| ≤ 5 / 32 := by
        dsimp [w]; rw [hLin_z u]; linarith [hu.2.2]
      have hArg_eq :
          BraidClosure.mkR3 (ε₀ * 2 * w 0) (2 * w 1) (ε₂ * (32 / 5) * w 2) = A_core u := by
        ext i; fin_cases i <;>
          simp only [hFin0, hFin1, hFin2, w, L_in, A_core, hDiag_apply, hMk0, hMk1, hMk2]
        · field_simp [hc_in_ne]
        · field_simp [hc_in_ne]
        · ring
      have hx_rim : A_core u ∈ cubeRim := by
        refine ⟨hMaps_Acore ⟨le_trans (le_max_left _ _) (le_of_eq hmax_eq),
          le_trans (le_max_right _ _) (le_of_eq hmax_eq), hu.2.2⟩, ?_⟩
        rw [hAcore_max u, hmax_eq]; field_simp [hc_in_ne]
      let q : R3 := scddAlphaRim η f_inv E_Δ (A_core u)
      have hq_strip : q ∈ cylStrip116 := hMaps_α hx_rim
      have hΨw_eq : Ψ_frame w = BraidClosure.mkR3 (q 0 / 2) (q 1 / 2) (q 2) := by
        rw [hΨ_waist w hw_316 hw_max hw_z532, hArg_eq]
      let w_til : R3 := BraidClosure.mkR3 (q 0 / 2) (q 1 / 2) (q 2)
      have hw_til_max : max (|w_til 0|) (|w_til 1|) = 1 / 2 := by
        dsimp [w_til]; simp only [hMk0, hMk1]
        have hq0 : |q 0 / 2| = (1 / 2 : ℝ) * |q 0| := by
          rw [show q 0 / 2 = (1 / 2 : ℝ) * q 0 by ring, abs_mul, abs_of_nonneg (by norm_num)]
        have hq1 : |q 1 / 2| = (1 / 2 : ℝ) * |q 1| := by
          rw [show q 1 / 2 = (1 / 2 : ℝ) * q 1 by ring, abs_mul, abs_of_nonneg (by norm_num)]
        rw [hq0, hq1, ← mul_max_of_nonneg (|q 0|) (|q 1|) (by norm_num), hq_strip.1]
        norm_num
      have hw_til_316 : w_til ∈ cubeFrame316 :=
        ⟨by linarith [hw_til_max], by linarith [hw_til_max],
         by dsimp [w_til]; simp only [hMk2]; linarith [hq_strip.2]⟩
      have hA_eq : A_ann (Ψ_frame w) = f_inv (E_Δ (A_core u)) := by
        rw [hΨw_eq, show BraidClosure.mkR3 (q 0 / 2) (q 1 / 2) (q 2) = w_til from rfl,
          hIn_ann w_til hw_til_316 hw_til_max]
        ext i; fin_cases i <;>
          simp only [hFin0, hFin1, hFin2, w_til, q, scddAlphaRim, hMk0, hMk1, hMk2]
        · change 2 * r_cut * ((f_inv (E_Δ (A_core u))) 0 / r_cut / 2) =
            (f_inv (E_Δ (A_core u))) 0
          field_simp [hr_cut_ne]
        · change 2 * r_cut * ((f_inv (E_Δ (A_core u))) 1 / r_cut / 2) =
            (f_inv (E_Δ (A_core u))) 1
          field_simp [hr_cut_ne]
        · ring
      change E_Δ (A_core u) = f (A_ann (Ψ_frame w))
      rw [hA_eq, hRight_f]

  have hEqOn_D3 : Set.EqOn Φ f D₃ := by
    intro u hu
    have hnot1 : ¬ (max (|u 0|) (|u 1|) ≤ c_in / 2) := by linarith [hu.1]
    rcases lt_or_eq_of_le hu.1 with hgt | heq
    · dsimp [Φ]; rw [if_neg hnot1, if_neg (not_le.mpr hgt)]
    · have hmax_eq : max (|u 0|) (|u 1|) = c_in := heq.symm
      dsimp [Φ]; rw [if_neg hnot1, if_pos (le_of_eq hmax_eq)]
      let w : R3 := L_in u
      have hw_max : max (|w 0|) (|w 1|) = 1 := by
        dsimp [w]; rw [hLin_max u, hmax_eq]; exact inv_mul_cancel₀ hc_in_ne
      have hw_316 : w ∈ cubeFrame316 :=
        ⟨by linarith [hw_max], le_of_eq hw_max,
         by dsimp [w]; rw [hLin_z u]; linarith [hu.2.2]⟩
      change f (A_ann (Ψ_frame w)) = f u
      rw [hΨ_out_id w hw_316 hw_max, hOut_ann w hw_316 hw_max]
      congr 1
      ext i; fin_cases i <;>
        simp only [hFin0, hFin1, hFin2, w, L_in, hDiag_apply, hMk0, hMk1, hMk2]
      · field_simp [hc_in_ne]
      · field_simp [hc_in_ne]
      · ring

  have hPA_D12 : IsPiecewiseAffineMapOn (D₁ ∪ D₂) Φ :=
    _hTK.2.1 D₁ D₂ Φ Φ₁ Φ₂ (hClosed_TwoHandle _ _) (hClosedFrame _ _ _)
      hDisj_D1_D2 hPA_D1 hPA_D2 hEqOn_D1 hEqOn_D2
  have hPA_Bfat : IsPiecewiseAffineMapOn B_fat Φ := by
    rw [← hBfat_eq]
    exact _hTK.2.1 (D₁ ∪ D₂) D₃ Φ Φ f
      ((hClosed_TwoHandle _ _).union (hClosedFrame _ _ _)) (hClosedFrame _ _ _)
      hDisj_D12_D3 hPA_D12 hPA_D3 (fun _ _ => rfl) hEqOn_D3

  
  have hReg1 : ∀ u ∈ B_fat, max (|u 0|) (|u 1|) ≤ c_in / 2 →
      Φ u ∈ M ∧
      f_inv (Φ u) ∈ twoHandleOpen c_in (3 / 4) ∧
      max (|(f_inv (Φ u)) 0|) (|(f_inv (Φ u)) 1|) ≤ c_in := by
    intro u hu hle
    have hu_D1 : u ∈ D₁ :=
      ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle, hu.2.2⟩
    have hΦ_eq : Φ u = E_Δ (A_core u) := by dsimp [Φ, Φ₁]; rw [if_pos hle]
    have hInM : Φ u ∈ M := by
      rw [hΦ_eq]; exact hSub_E ⟨A_core u, hMaps_Acore hu_D1, rfl⟩
    have hOpen12 : f_inv (Φ u) ∈ twoHandleOpen c_in (1 / 2) := hMan.2.2.2.1 (Φ u) hInM
    exact ⟨hInM,
      ⟨hOpen12.1, hOpen12.2.1, lt_trans hOpen12.2.2 (by norm_num)⟩,
      max_le (le_of_lt hOpen12.1) (le_of_lt hOpen12.2.1)⟩

  have hReg2 : ∀ u ∈ B_fat, c_in / 2 < max (|u 0|) (|u 1|) → max (|u 0|) (|u 1|) ≤ c_in →
      Φ u ∉ M ∧
      max (|(f_inv (Φ u)) 0|) (|(f_inv (Φ u)) 1|) ≤ c_in ∧
      (max (|u 0|) (|u 1|) < c_in → f_inv (Φ u) ∈ twoHandleOpen c_in (3 / 4)) := by
    intro u hu hgt hle
    have hΦ_eq : Φ u = f (A_ann (Ψ_frame (L_in u))) := by
      dsimp [Φ, Φ₂]; rw [if_neg (not_le.mpr hgt), if_pos hle]
    have hu_D2 : u ∈ D₂ := ⟨le_of_lt hgt, hle, hu.2.2⟩
    have hw : L_in u ∈ cubeFrame316 := hMaps_Lin hu_D2
    have hw_gt : 1 / 2 < max (|(L_in u) 0|) (|(L_in u) 1|) := by
      rw [hLin_max u]
      calc (1 / 2 : ℝ) = c_in⁻¹ * (c_in / 2) := by field_simp [hc_in_ne]
        _ < c_in⁻¹ * max (|u 0|) (|u 1|) := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hc_in_pos)
    have hw_til : Ψ_frame (L_in u) ∈ cubeFrame316 := hPL_Ψ.2.2.1 hw
    have hw_til_ne : max (|(Ψ_frame (L_in u)) 0|) (|(Ψ_frame (L_in u)) 1|) ≠ 1 / 2 := by
      intro h
      have := (hΨ_in_iff (L_in u) hw).mp h
      linarith
    have hw_til_gt : 1 / 2 < max (|(Ψ_frame (L_in u)) 0|) (|(Ψ_frame (L_in u)) 1|) :=
      lt_of_le_of_ne hw_til.1 hw_til_ne.symm
    let v : R3 := A_ann (Ψ_frame (L_in u))
    obtain ⟨hv_rad, hv_z_eq⟩ := hRad_ann (Ψ_frame (L_in u)) hw_til
    have hv_gt : r_cut < max (|v 0|) (|v 1|) := by
      dsimp [v]; rw [hv_rad]; nlinarith [hrc_lt, hw_til_gt]
    have hv_le : max (|v 0|) (|v 1|) ≤ c_in := by
      dsimp [v]; rw [hv_rad]; nlinarith [hrc_lt, hw_til.2.1]
    have hv_z : |v 2| ≤ 3 / 8 := by
      dsimp [v]; rw [hv_z_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hw_til.2.2]
    have hnotM : Φ u ∉ M := by
      rw [hΦ_eq]
      exact hMan.2.2.2.2.2.1 v hv_gt
        (le_trans hv_le (le_of_lt (lt_trans hc_in_lt_mid hc_mid_lt_fat))) (by linarith)
    have hfinv_eq : f_inv (Φ u) = v := by rw [hΦ_eq, hLeft_f v]
    refine ⟨hnotM, hfinv_eq ▸ hv_le, fun hlt_cin => ?_⟩
    have hw_lt1 : max (|(L_in u) 0|) (|(L_in u) 1|) < 1 := by
      rw [hLin_max u]
      calc c_in⁻¹ * max (|u 0|) (|u 1|)
          < c_in⁻¹ * c_in := mul_lt_mul_of_pos_left hlt_cin (inv_pos.mpr hc_in_pos)
        _ = 1 := inv_mul_cancel₀ hc_in_ne
    have hw_til_ne1 : max (|(Ψ_frame (L_in u)) 0|) (|(Ψ_frame (L_in u)) 1|) ≠ 1 := by
      intro h
      have := (hΨ_out_iff (L_in u) hw).mp h
      linarith
    have hw_til_lt1 : max (|(Ψ_frame (L_in u)) 0|) (|(Ψ_frame (L_in u)) 1|) < 1 :=
      lt_of_le_of_ne hw_til.2.1 hw_til_ne1
    have hv_lt_cin : max (|v 0|) (|v 1|) < c_in := by
      dsimp [v]; rw [hv_rad]; nlinarith [hrc_lt, hw_til_lt1]
    rw [hfinv_eq]
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hv_lt_cin,
           lt_of_le_of_lt (le_max_right _ _) hv_lt_cin,
           by linarith [hv_z]⟩

  have hReg3 : ∀ u ∈ B_fat, c_in < max (|u 0|) (|u 1|) →
      Φ u = f u ∧ c_in < max (|(f_inv (Φ u)) 0|) (|(f_inv (Φ u)) 1|) := by
    intro u _ hgt
    have hΦ_eq : Φ u = f u := by
      dsimp [Φ]; rw [if_neg (by linarith), if_neg (not_le.mpr hgt)]
    refine ⟨hΦ_eq, ?_⟩
    rw [hΦ_eq, hLeft_f u]
    exact hgt

  have hInj_Bfat : Set.InjOn Φ B_fat := by
    intro u₁ hu₁ u₂ hu₂ hEq
    by_cases hr₁_1 : max (|u₁ 0|) (|u₁ 1|) ≤ c_in / 2
    · obtain ⟨hM₁, _, hle₁⟩ := hReg1 u₁ hu₁ hr₁_1
      by_cases hr₂_1 : max (|u₂ 0|) (|u₂ 1|) ≤ c_in / 2
      · have hΦ₁ : Φ u₁ = E_Δ (A_core u₁) := by dsimp [Φ, Φ₁]; rw [if_pos hr₁_1]
        have hΦ₂ : Φ u₂ = E_Δ (A_core u₂) := by dsimp [Φ, Φ₁]; rw [if_pos hr₂_1]
        rw [hΦ₁, hΦ₂] at hEq
        have hu₁_D1 : u₁ ∈ D₁ :=
          ⟨le_trans (le_max_left _ _) hr₁_1, le_trans (le_max_right _ _) hr₁_1, hu₁.2.2⟩
        have hu₂_D1 : u₂ ∈ D₁ :=
          ⟨le_trans (le_max_left _ _) hr₂_1, le_trans (le_max_right _ _) hr₂_1, hu₂.2.2⟩
        have hAc_eq : A_core u₁ = A_core u₂ :=
          hInj_E (hMaps_Acore hu₁_D1) (hMaps_Acore hu₂_D1) hEq
        have hc0 := congrArg (fun x : R3 => x 0) hAc_eq
        have hc1 := congrArg (fun x : R3 => x 1) hAc_eq
        have hc2 := congrArg (fun x : R3 => x 2) hAc_eq
        dsimp [A_core, diagLin] at hc0 hc1 hc2
        rw [hMk0, hMk0] at hc0; rw [hMk1, hMk1] at hc1; rw [hMk2, hMk2] at hc2
        ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
        · exact mul_left_cancel₀
            (mul_ne_zero hε₀_ne (div_ne_zero (by norm_num) hc_in_ne)) hc0
        · exact mul_left_cancel₀ (div_ne_zero (by norm_num) hc_in_ne) hc1
        · exact mul_left_cancel₀ (mul_ne_zero hε₂_ne (by norm_num)) hc2
      · exfalso
        push_neg at hr₂_1
        by_cases hr₂_2 : max (|u₂ 0|) (|u₂ 1|) ≤ c_in
        · exact (hReg2 u₂ hu₂ hr₂_1 hr₂_2).1 (hEq ▸ hM₁)
        · have hgt₂ := (hReg3 u₂ hu₂ (not_le.mp hr₂_2)).2
          rw [← hEq] at hgt₂; linarith
    · push_neg at hr₁_1
      by_cases hr₁_2 : max (|u₁ 0|) (|u₁ 1|) ≤ c_in
      · obtain ⟨hnM₁, hle₁, _⟩ := hReg2 u₁ hu₁ hr₁_1 hr₁_2
        by_cases hr₂_1 : max (|u₂ 0|) (|u₂ 1|) ≤ c_in / 2
        · exfalso; exact hnM₁ (hEq.symm ▸ (hReg1 u₂ hu₂ hr₂_1).1)
        · push_neg at hr₂_1
          by_cases hr₂_2 : max (|u₂ 0|) (|u₂ 1|) ≤ c_in
          · have hΦ₁ : Φ u₁ = f (A_ann (Ψ_frame (L_in u₁))) := by
              dsimp [Φ, Φ₂]; rw [if_neg (not_le.mpr hr₁_1), if_pos hr₁_2]
            have hΦ₂ : Φ u₂ = f (A_ann (Ψ_frame (L_in u₂))) := by
              dsimp [Φ, Φ₂]; rw [if_neg (not_le.mpr hr₂_1), if_pos hr₂_2]
            rw [hΦ₁, hΦ₂] at hEq
            have hw₁ : L_in u₁ ∈ cubeFrame316 := hMaps_Lin ⟨le_of_lt hr₁_1, hr₁_2, hu₁.2.2⟩
            have hw₂ : L_in u₂ ∈ cubeFrame316 := hMaps_Lin ⟨le_of_lt hr₂_1, hr₂_2, hu₂.2.2⟩
            have hΨ_eq : Ψ_frame (L_in u₁) = Ψ_frame (L_in u₂) :=
              hInj_ann (hPL_Ψ.2.2.1 hw₁) (hPL_Ψ.2.2.1 hw₂) (hInj_f hEq)
            have hL_eq : L_in u₁ = L_in u₂ := by
              calc L_in u₁ = Ψ_frame_inv (Ψ_frame (L_in u₁)) := (hPL_Ψ.2.2.2.2.1 _ hw₁).symm
                _ = Ψ_frame_inv (Ψ_frame (L_in u₂)) := by rw [hΨ_eq]
                _ = L_in u₂ := hPL_Ψ.2.2.2.2.1 _ hw₂
            have hc0 := congrArg (fun x : R3 => x 0) hL_eq
            have hc1 := congrArg (fun x : R3 => x 1) hL_eq
            have hc2 := congrArg (fun x : R3 => x 2) hL_eq
            dsimp [L_in, diagLin] at hc0 hc1 hc2
            rw [hMk0, hMk0] at hc0; rw [hMk1, hMk1] at hc1; rw [hMk2, hMk2] at hc2
            ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
            · exact mul_left_cancel₀ (inv_ne_zero hc_in_ne) hc0
            · exact mul_left_cancel₀ (inv_ne_zero hc_in_ne) hc1
            · linarith
          · exfalso
            have hgt₂ := (hReg3 u₂ hu₂ (not_le.mp hr₂_2)).2
            rw [← hEq] at hgt₂; linarith
      · obtain ⟨hΦ₁, hgt₁⟩ := hReg3 u₁ hu₁ (not_le.mp hr₁_2)
        by_cases hr₂_1 : max (|u₂ 0|) (|u₂ 1|) ≤ c_in / 2
        · exfalso
          have hle₂ := (hReg1 u₂ hu₂ hr₂_1).2.2
          rw [← hEq] at hle₂; linarith
        · push_neg at hr₂_1
          by_cases hr₂_2 : max (|u₂ 0|) (|u₂ 1|) ≤ c_in
          · exfalso
            have hle₂ := (hReg2 u₂ hu₂ hr₂_1 hr₂_2).2.1
            rw [← hEq] at hle₂; linarith
          · obtain ⟨hΦ₂, _⟩ := hReg3 u₂ hu₂ (not_le.mp hr₂_2)
            rw [hΦ₁, hΦ₂] at hEq
            exact hInj_f hEq

  
  have hSub_targ : twoHandleBox c_mid (1 / 4) ⊆ B_fat := by
    rintro u ⟨h0, h1, h2⟩
    exact ⟨le_trans h0 (le_of_lt hc_mid_lt_fat),
           le_trans h1 (le_of_lt hc_mid_lt_fat),
           le_trans h2 (by norm_num)⟩

  have hPart_targ : IsPolyCellPartition (twoHandleBox c_mid (1 / 4))
      [boxPolyCell (BraidClosure.mkR3 (-c_mid) (-c_mid) (-(1 / 4)))
                   (BraidClosure.mkR3 c_mid c_mid (1 / 4))] := by
    rw [hTwoHandleBoxEq]
    refine hSingleBoxPart _ _ (fun i => ?_)
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] <;> linarith

  have hComp_Bfat : IsCompact B_fat := by
    refine IsCompact.of_isClosed_subset hCompactCube1 (hClosed_TwoHandle _ _) ?_
    rintro u ⟨h0, h1, h2⟩ i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> linarith

  have hOpen_targ : IsOpen (twoHandleOpen c_mid (1 / 4)) := by
    rw [hTwoHandleOpenEq]; exact hOpenBox _ _

  have hSub_int_Bfat : twoHandleOpen c_mid (1 / 4) ⊆ interior B_fat := by
    dsimp [B_fat]
    rw [hInt_TwoHandle c_fat (9 / 32) hc_fat_pos (by norm_num)]
    rintro u ⟨h0, h1, h2⟩
    exact ⟨lt_trans h0 hc_mid_lt_fat, lt_trans h1 hc_mid_lt_fat, lt_trans h2 (by norm_num)⟩

  refine ⟨Φ,
    hRestr (twoHandleBox c_mid (1 / 4)) B_fat _ Φ hPart_targ hSub_targ hPA_Bfat,
    hInj_Bfat.mono hSub_targ,
    _hTK.2.2.1 B_fat (twoHandleOpen c_mid (1 / 4)) Φ hComp_Bfat hPA_Bfat hInj_Bfat
      hOpen_targ hSub_int_Bfat,
    ?_, ?_⟩
  · intro u hu hge
    exact hEqOn_D3 ⟨hge, le_trans (max_le hu.1 hu.2.1) (le_of_lt hc_mid_lt_fat),
      le_trans hu.2.2 (by norm_num)⟩
  · intro u hu hlt
    have hu_fat : u ∈ B_fat :=
      ⟨le_trans hu.1 (le_of_lt (lt_trans hc_in_lt_mid hc_mid_lt_fat)),
       le_trans hu.2.1 (le_of_lt (lt_trans hc_in_lt_mid hc_mid_lt_fat)),
       le_trans hu.2.2 (by norm_num)⟩
    by_cases hle : max (|u 0|) (|u 1|) ≤ c_in / 2
    · exact (hReg1 u hu_fat hle).2.1
    · exact (hReg2 u hu_fat (not_le.mp hle) (le_of_lt hlt)).2.2 hlt


theorem slab_collar_pl_dehn_disk : ∀ (η : ℝ), η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
    ∀ (f f_inv : R3 → R3),
      Continuous f →
      Continuous f_inv →
      (∀ x : R3, f_inv (f x) = x) →
      (∀ y : R3, f (f_inv y) = y) →
      IsPiecewiseAffineMapOn (twoHandleRimCollar η 1) f →
      ∃ Φ : R3 → R3,
        IsPiecewiseAffineMapOn (twoHandleBox (1 - 5 * η / 8) (1 / 4)) Φ ∧
        Set.InjOn Φ (twoHandleBox (1 - 5 * η / 8) (1 / 4)) ∧
        IsOpen (Φ '' twoHandleOpen (1 - 5 * η / 8) (1 / 4)) ∧
        (∀ u ∈ twoHandleBox (1 - 5 * η / 8) (1 / 4),
          1 - 13 * η / 16 ≤ max (|u 0|) (|u 1|) → Φ u = f u) ∧
        (∀ u ∈ twoHandleBox (1 - 13 * η / 16) (1 / 4),
          max (|u 0|) (|u 1|) < 1 - 13 * η / 16 →
          f_inv (Φ u) ∈ twoHandleOpen (1 - 13 * η / 16) (3 / 4)) :=
by
  intro η hη f f_inv hCont_f hCont_finv hLeft_f hRight_f hPA_f
  obtain ⟨hAffPA, hSmulPA, hLatPA, hMkPA, hMcShane⟩ := global_pa_lattice_and_mcshane_approx
  have hLat : scddGlobalPALatticeSpec := ⟨hAffPA, hSmulPA, hLatPA, hMkPA⟩
  have hRestr := poly_cell_partition_restriction_and_pullback.1
  have hPAOpen : PAOpenAndSubPartitionProp := pa_open_image_and_sub_partition
  have hTK : PAOrientedToolkitProp := pa_oriented_open_map_and_chamber_toolkit
  obtain ⟨hCont_param, _, hCont_proj, _, hProj_param, _, _, _⟩ :=
    model_torus_polar_coords_and_core_noncontractible
  obtain ⟨M, cells_M, hMan⟩ :=
    slab_clamped_pa_regular_slice_manifold hPAOpen hTK hLat hRestr hMcShane
      farkas_pa_extension_and_collar_inverse arrangement_face_poset_barycenters_and_carrier_bij
      η hη f f_inv hCont_f hCont_finv hLeft_f hRight_f hPA_f
  obtain ⟨hOpen_OB, hCont_γ₀, hClosed_γ₀, hMaps_γ₀, hNull_M, hEss_OB, hTransfer⟩ :=
    rim_strip_loop_essential_and_nullhomotopic hCont_param hCont_proj hProj_param
      η hη f f_inv M hCont_f hCont_finv hLeft_f hRight_f
      hMan.2.2.2.2.1 hMan.2.2.2.2.2.2
  obtain ⟨E_Δ, hPA_E, hInj_E, hSub_E, _, hRim_E, hEss_E⟩ :=
    stallings_pl_loop_thickened_disk M cells_M (scddOpenRimStrip η f) (scddRimLoop η f)
      hMan.1 hMan.2.1 hMan.2.2.1 hOpen_OB hCont_γ₀ hClosed_γ₀ hMaps_γ₀ hNull_M hEss_OB
  obtain ⟨hMaps_α, hEss_α⟩ := hTransfer E_Δ hPA_E.1 hRim_E hEss_E
  exact concordance_annulus_flare_and_slab_assembly hPAOpen hTK hLat hRestr
    (cylinder_essential_band_pl_concordance hPAOpen)
    η hη f f_inv M cells_M E_Δ hCont_f hCont_finv hLeft_f hRight_f hPA_f hMan
    hPA_E hInj_E hSub_E hRim_E hMaps_α hEss_α


theorem bicollared_poly_sphere_enclosed_region : ∀ (b_bi : R3 → R3),
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 (15 / 16)) b_bi →
      Set.InjOn b_bi (closedCube3 (9 / 8) \ openCube3 (15 / 16)) →
      IsOpen (b_bi '' (openCube3 (9 / 8) \ closedCube3 (15 / 16))) →
      (∃ γ : ℝ → R3,
        Continuous γ ∧
        (∀ t : ℝ, 0 ≤ t → γ t ∉ b_bi '' plCubeBdry 1) ∧
        γ 0 ∈ b_bi '' (openCube3 (9 / 8) \ closedCube3 1) ∧
        ∀ R : ℝ, ∃ t : ℝ, 0 ≤ t ∧ R ≤ ‖γ t‖) →
      ∃ (W_ball : Set R3) (cells_B : List PolyCell3),
        IsCompact W_ball ∧
        IsPolyCellPartition W_ball cells_B ∧
        W_ball \ interior W_ball = b_bi '' plCubeBdry 1 ∧
        b_bi '' (openCube3 1 \ closedCube3 (15 / 16)) ⊆ interior W_ball ∧
        Disjoint W_ball (b_bi '' (openCube3 (9 / 8) \ closedCube3 1)) ∧
        (∀ E : Set R3,
          IsPreconnected E →
          Disjoint E (b_bi '' plCubeBdry 1) →
          (∀ R : ℝ, ∃ y ∈ E, R ≤ ‖y‖) →
          Disjoint E W_ball) :=
by
  classical
  intro b_bi hPA hInj hOpen hRay
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hFin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hFin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hFin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  have hInnerEq : ∀ u w : R3, inner ℝ u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    intro u w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = u 0 * w 0 + u 1 * w 1 + u 2 * w 2
    ring
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))

  let locClosedBox : R3 → R3 → Set R3 := fun a b => {x : R3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i}
  let locOpenBox : R3 → R3 → Set R3 := fun a b => {x : R3 | ∀ i : Fin 3, a i < x i ∧ x i < b i}
  let locBoxCell : R3 → R3 → PolyCell3 := fun a b =>
    [(BraidClosure.mkR3 1 0 0, b 0),
     (BraidClosure.mkR3 (-1) 0 0, -a 0),
     (BraidClosure.mkR3 0 1 0, b 1),
     (BraidClosure.mkR3 0 (-1) 0, -a 1),
     (BraidClosure.mkR3 0 0 1, b 2),
     (BraidClosure.mkR3 0 0 (-1), -a 2)]
  have hLocBoxCellSet : ∀ a b : R3, polyCellSet (locBoxCell a b) = locClosedBox a b := by
    intro a b
    ext x
    simp only [polyCellSet, locBoxCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, locClosedBox, Set.mem_ofPred_eq, hInnerEq, hMk0, hMk1, hMk2]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> exact ⟨by linarith, by linarith⟩
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hOpenLocBox : ∀ a b : R3, IsOpen (locOpenBox a b) := by
    intro a b
    have hEq : locOpenBox a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [locOpenBox]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hConvLocOpenBox : ∀ a b : R3, Convex ℝ (locOpenBox a b) := by
    intro a b x hx y hy α β hα hβ hαβ i
    have hxi := hx i; have hyi := hy i
    change a i < α * x i + β * y i ∧ α * x i + β * y i < b i
    rcases lt_or_eq_of_le hα with hα_pos | rfl
    · have hβ_le : β * y i ≤ β * b i := mul_le_mul_of_nonneg_left (le_of_lt hyi.2) hβ
      have hβ_ge : β * a i ≤ β * y i := mul_le_mul_of_nonneg_left (le_of_lt hyi.1) hβ
      have hα_lt : α * x i < α * b i := mul_lt_mul_of_pos_left hxi.2 hα_pos
      have hα_gt : α * a i < α * x i := mul_lt_mul_of_pos_left hxi.1 hα_pos
      have h1 : α * a i + β * a i = a i := by linear_combination a i * hαβ
      have h2 : α * b i + β * b i = b i := by linear_combination b i * hαβ
      exact ⟨by linarith, by linarith⟩
    · have hβ1 : β = 1 := by linarith
      subst hβ1; simp [hyi]
  have hIntLocBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (locClosedBox a b) = locOpenBox a b ∧ (locOpenBox a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ locClosedBox a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ locClosedBox a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenLocBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
  have hIntCube1 : interior (closedCube3 1) = openCube3 1 ∧ IsPreconnected (openCube3 1) := by
    let neg1 : R3 := BraidClosure.mkR3 (-1) (-1) (-1)
    let pos1 : R3 := BraidClosure.mkR3 1 1 1
    have hEqC : closedCube3 1 = locClosedBox neg1 pos1 := by
      ext x; simp only [closedCube3, locClosedBox, Set.mem_ofPred_eq]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp [neg1, pos1, BraidClosure.mkR3, abs_le]
    have hEqO : openCube3 1 = locOpenBox neg1 pos1 := by
      ext x; simp only [openCube3, locOpenBox, Set.mem_ofPred_eq]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp [neg1, pos1, BraidClosure.mkR3, abs_lt]
    refine ⟨?_, ?_⟩
    · rw [hEqC, hEqO]
      exact (hIntLocBox neg1 pos1 (fun i => by fin_cases i <;> simp [neg1, pos1, BraidClosure.mkR3])).1
    · rw [hEqO]
      exact (hConvLocOpenBox neg1 pos1).isPreconnected

  have hPre_CubeCompl : IsPreconnected ((closedCube3 1)ᶜ) := by
    let H0p : Set R3 := {x | 1 < x 0}
    let H1p : Set R3 := {x | 1 < x 1}
    let H0m : Set R3 := {x | x 0 < -1}
    let H1m : Set R3 := {x | x 1 < -1}
    let H2p : Set R3 := {x | 1 < x 2}
    let H2m : Set R3 := {x | x 2 < -1}
    have hConvGt : ∀ (i : Fin 3) (c : ℝ), Convex ℝ {x : R3 | c < x i} := by
      intro i c x hx y hy α β hα hβ hαβ
      change c < α * x i + β * y i
      rcases lt_or_eq_of_le hα with hα_pos | rfl
      · have h1 : α * c < α * x i := mul_lt_mul_of_pos_left hx hα_pos
        have h2 : β * c ≤ β * y i := mul_le_mul_of_nonneg_left (le_of_lt hy) hβ
        have h3 : α * c + β * c = c := by linear_combination c * hαβ
        linarith
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp; exact hy
    have hConvLt : ∀ (i : Fin 3) (c : ℝ), Convex ℝ {x : R3 | x i < c} := by
      intro i c x hx y hy α β hα hβ hαβ
      change α * x i + β * y i < c
      rcases lt_or_eq_of_le hα with hα_pos | rfl
      · have h1 : α * x i < α * c := mul_lt_mul_of_pos_left hx hα_pos
        have h2 : β * y i ≤ β * c := mul_le_mul_of_nonneg_left (le_of_lt hy) hβ
        have h3 : α * c + β * c = c := by linear_combination c * hαβ
        linarith
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp; exact hy
    have hP1 : IsPreconnected (H0p ∪ H1p) :=
      (hConvGt 0 1).isPreconnected.union (BraidClosure.mkR3 2 2 2)
        (by simp [H0p, hMk0]) (by simp [H1p, hMk1]) (hConvGt 1 1).isPreconnected
    have hP2 : IsPreconnected ((H0p ∪ H1p) ∪ H0m) :=
      hP1.union (BraidClosure.mkR3 (-2) 2 2)
        (Or.inr (by simp [H1p, hMk1])) (by simp [H0m, hMk0]) (hConvLt 0 (-1)).isPreconnected
    have hP3 : IsPreconnected (((H0p ∪ H1p) ∪ H0m) ∪ H1m) :=
      hP2.union (BraidClosure.mkR3 (-2) (-2) 2)
        (Or.inr (by simp [H0m, hMk0])) (by simp [H1m, hMk1]) (hConvLt 1 (-1)).isPreconnected
    have hP4 : IsPreconnected ((((H0p ∪ H1p) ∪ H0m) ∪ H1m) ∪ H2p) :=
      hP3.union (BraidClosure.mkR3 2 0 2)
        (Or.inl (Or.inl (Or.inl (by simp [H0p, hMk0])))) (by simp [H2p, hMk2])
        (hConvGt 2 1).isPreconnected
    have hP5 : IsPreconnected (((((H0p ∪ H1p) ∪ H0m) ∪ H1m) ∪ H2p) ∪ H2m) :=
      hP4.union (BraidClosure.mkR3 2 0 (-2))
        (Or.inl (Or.inl (Or.inl (Or.inl (by simp [H0p, hMk0]))))) (by simp [H2m, hMk2])
        (hConvLt 2 (-1)).isPreconnected
    have hEqCompl : (closedCube3 1)ᶜ = (((((H0p ∪ H1p) ∪ H0m) ∪ H1m) ∪ H2p) ∪ H2m) := by
      ext x
      simp only [closedCube3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
        H0p, H1p, H0m, H1m, H2p, H2m, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> simp only [hFin0, hFin1, hFin2, lt_abs] at hi
        · rcases hi with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (by linarith))))
        · rcases hi with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inr (by linarith)))
        · rcases hi with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (by linarith)
      · rintro (((((h | h) | h) | h) | h) | h)
        · exact ⟨0, lt_of_lt_of_le h (le_abs_self _)⟩
        · exact ⟨1, lt_of_lt_of_le h (le_abs_self _)⟩
        · exact ⟨0, lt_of_lt_of_le (by linarith : (1 : ℝ) < -x 0) (neg_le_abs _)⟩
        · exact ⟨1, lt_of_lt_of_le (by linarith : (1 : ℝ) < -x 1) (neg_le_abs _)⟩
        · exact ⟨2, lt_of_lt_of_le h (le_abs_self _)⟩
        · exact ⟨2, lt_of_lt_of_le (by linarith : (1 : ℝ) < -x 2) (neg_le_abs _)⟩
    rwa [hEqCompl]

  have hPre_OpenShell : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      IsPreconnected (openCube3 r₂ \ closedCube3 r₁) := by
    intro r₁ r₂ hr₁ hr₁₂
    let B0p := locOpenBox (BraidClosure.mkR3 r₁ (-r₂) (-r₂)) (BraidClosure.mkR3 r₂ r₂ r₂)
    let B1p := locOpenBox (BraidClosure.mkR3 (-r₂) r₁ (-r₂)) (BraidClosure.mkR3 r₂ r₂ r₂)
    let B0m := locOpenBox (BraidClosure.mkR3 (-r₂) (-r₂) (-r₂)) (BraidClosure.mkR3 (-r₁) r₂ r₂)
    let B1m := locOpenBox (BraidClosure.mkR3 (-r₂) (-r₂) (-r₂)) (BraidClosure.mkR3 r₂ (-r₁) r₂)
    let B2p := locOpenBox (BraidClosure.mkR3 (-r₂) (-r₂) r₁) (BraidClosure.mkR3 r₂ r₂ r₂)
    let B2m := locOpenBox (BraidClosure.mkR3 (-r₂) (-r₂) (-r₂)) (BraidClosure.mkR3 r₂ r₂ (-r₁))
    let m : ℝ := (r₁ + r₂) / 2
    have hm_check : ∀ a b p : R3,
        (a 0 < p 0 ∧ p 0 < b 0) ∧ (a 1 < p 1 ∧ p 1 < b 1) ∧ (a 2 < p 2 ∧ p 2 < b 2) →
        p ∈ locOpenBox a b := by
      rintro a b p ⟨h0, h1, h2⟩ i
      fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> assumption
    have hU1 : IsPreconnected (B0p ∪ B1p) :=
      (hConvLocOpenBox _ _).isPreconnected.union (BraidClosure.mkR3 m m 0)
        (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))
        (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))
        (hConvLocOpenBox _ _).isPreconnected
    have hU2 : IsPreconnected ((B0p ∪ B1p) ∪ B0m) :=
      hU1.union (BraidClosure.mkR3 (-m) m 0)
        (Or.inr (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)))
        (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))
        (hConvLocOpenBox _ _).isPreconnected
    have hU3 : IsPreconnected (((B0p ∪ B1p) ∪ B0m) ∪ B1m) :=
      hU2.union (BraidClosure.mkR3 (-m) (-m) 0)
        (Or.inr (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)))
        (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))
        (hConvLocOpenBox _ _).isPreconnected
    have hU4 : IsPreconnected ((((B0p ∪ B1p) ∪ B0m) ∪ B1m) ∪ B2p) :=
      hU3.union (BraidClosure.mkR3 m 0 m)
        (Or.inl (Or.inl (Or.inl (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)))))
        (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))
        (hConvLocOpenBox _ _).isPreconnected
    have hU5 : IsPreconnected (((((B0p ∪ B1p) ∪ B0m) ∪ B1m) ∪ B2p) ∪ B2m) :=
      hU4.union (BraidClosure.mkR3 m 0 (-m))
        (Or.inl (Or.inl (Or.inl (Or.inl (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))))))
        (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; dsimp [m]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))
        (hConvLocOpenBox _ _).isPreconnected
    have hEqShell : openCube3 r₂ \ closedCube3 r₁ = (((((B0p ∪ B1p) ∪ B0m) ∪ B1m) ∪ B2p) ∪ B2m) := by
      ext x
      constructor
      · rintro ⟨h_in, h_not⟩
        simp only [closedCube3, Set.mem_ofPred_eq, not_forall, not_le] at h_not
        have h0 := abs_lt.mp (h_in 0); have h1 := abs_lt.mp (h_in 1); have h2 := abs_lt.mp (h_in 2)
        rcases h_not with ⟨k, hk⟩
        fin_cases k <;> simp only [hFin0, hFin1, hFin2, lt_abs] at hk
        · rcases hk with hk | hk
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; exact ⟨⟨hk, h0.2⟩, h1, h2⟩))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; exact ⟨⟨h0.1, by linarith⟩, h1, h2⟩)))))
        · rcases hk with hk | hk
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; exact ⟨h0, ⟨hk, h1.2⟩, h2⟩))))))
          · exact Or.inl (Or.inl (Or.inr (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; exact ⟨h0, ⟨h1.1, by linarith⟩, h2⟩))))
        · rcases hk with hk | hk
          · exact Or.inl (Or.inr (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; exact ⟨h0, h1, ⟨hk, h2.2⟩⟩)))
          · exact Or.inr (hm_check _ _ _ (by simp only [hMk0, hMk1, hMk2]; exact ⟨h0, h1, ⟨h2.1, by linarith⟩⟩))
      · rintro (((((h | h) | h) | h) | h) | h) <;>
        · have h0 := h 0; have h1 := h 1; have h2 := h 2
          simp only [hMk0, hMk1, hMk2] at h0 h1 h2
          refine ⟨fun i => ?_, fun hcl => ?_⟩
          · fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
          · have hc0 := (abs_le.mp (hcl 0)); have hc1 := (abs_le.mp (hcl 1)); have hc2 := (abs_le.mp (hcl 2))
            linarith
    rwa [hEqShell]

  
  let lo6 : Fin 6 → R3 := fun k =>
    match k.val with
    | 0 => BraidClosure.mkR3 1 (-9 / 8) (-9 / 8)
    | 1 => BraidClosure.mkR3 (-9 / 8) (-9 / 8) (-9 / 8)
    | 2 => BraidClosure.mkR3 (-1) 1 (-9 / 8)
    | 3 => BraidClosure.mkR3 (-1) (-9 / 8) (-9 / 8)
    | 4 => BraidClosure.mkR3 (-1) (-1) 1
    | _ => BraidClosure.mkR3 (-1) (-1) (-9 / 8)
  let hi6 : Fin 6 → R3 := fun k =>
    match k.val with
    | 0 => BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8)
    | 1 => BraidClosure.mkR3 (-1) (9 / 8) (9 / 8)
    | 2 => BraidClosure.mkR3 1 (9 / 8) (9 / 8)
    | 3 => BraidClosure.mkR3 1 (-1) (9 / 8)
    | 4 => BraidClosure.mkR3 1 1 (9 / 8)
    | _ => BraidClosure.mkR3 1 1 (-1)
  have hLt6 : ∀ k : Fin 6, ∀ i : Fin 3, lo6 k i < hi6 k i := by
    intro k i; fin_cases k <;> fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo6, hi6, hMk0, hMk1, hMk2] <;> norm_num
  have hDisj6 : ∀ k₁ k₂ : Fin 6, k₁ ≠ k₂ → Disjoint (locOpenBox (lo6 k₁) (hi6 k₁)) (locOpenBox (lo6 k₂) (hi6 k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h10 := hx₁ 0; have h11 := hx₁ 1; have h12 := hx₁ 2
    have h20 := hx₂ 0; have h21 := hx₂ 1; have h22 := hx₂ 2
    fin_cases k₁ <;> fin_cases k₂ <;> (try exact hne rfl) <;>
      simp only [lo6, hi6, hMk0, hMk1, hMk2] at h10 h11 h12 h20 h21 h22 <;> linarith
  let cells_Cout : List PolyCell3 := (List.finRange 6).map (fun k => locBoxCell (lo6 k) (hi6 k))
  have hPart_Cout : IsPolyCellPartition (closedCube3 (9 / 8) \ openCube3 1) cells_Cout := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨k, _, rfl⟩
      rw [hLocBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntLocBox (lo6 k) (hi6 k) (hLt6 k)
      rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < (List.finRange 6).length := by simpa [cells_Cout] using i.isLt
      have hjL : j.val < (List.finRange 6).length := by simpa [cells_Cout] using j.isLt
      change Disjoint (interior (polyCellSet (cells_Cout[i.val]'i.isLt)))
        (interior (polyCellSet (cells_Cout[j.val]'j.isLt)))
      dsimp only [cells_Cout]
      rw [List.getElem_map, List.getElem_map, hLocBoxCellSet, hLocBoxCellSet]
      rw [(hIntLocBox _ _ (hLt6 _)).1, (hIntLocBox _ _ (hLt6 _)).1]
      refine hDisj6 _ _ ?_
      intro hEq
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_finRange 6)).mp hEq))
    · ext x
      simp only [cells_Cout, Set.mem_ofPred_eq, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨hx_cl, hx_not_op⟩
        have h0 := abs_le.mp (hx_cl 0); have h1 := abs_le.mp (hx_cl 1); have h2 := abs_le.mp (hx_cl 2)
        by_cases hx0p : 1 ≤ x 0
        · refine ⟨locBoxCell (lo6 0) (hi6 0), ⟨0, rfl⟩, ?_⟩
          rw [hLocBoxCellSet]; intro i; fin_cases i <;> dsimp [lo6, hi6] <;> simp only [hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hx0m : x 0 ≤ -1
          · refine ⟨locBoxCell (lo6 1) (hi6 1), ⟨1, rfl⟩, ?_⟩
            rw [hLocBoxCellSet]; intro i; fin_cases i <;> dsimp [lo6, hi6] <;> simp only [hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
          · by_cases hx1p : 1 ≤ x 1
            · refine ⟨locBoxCell (lo6 2) (hi6 2), ⟨2, rfl⟩, ?_⟩
              rw [hLocBoxCellSet]; intro i; fin_cases i <;> dsimp [lo6, hi6] <;> simp only [hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
            · by_cases hx1m : x 1 ≤ -1
              · refine ⟨locBoxCell (lo6 3) (hi6 3), ⟨3, rfl⟩, ?_⟩
                rw [hLocBoxCellSet]; intro i; fin_cases i <;> dsimp [lo6, hi6] <;> simp only [hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
              · by_cases hx2p : 1 ≤ x 2
                · refine ⟨locBoxCell (lo6 4) (hi6 4), ⟨4, rfl⟩, ?_⟩
                  rw [hLocBoxCellSet]; intro i; fin_cases i <;> dsimp [lo6, hi6] <;> simp only [hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
                · have hx2m : x 2 ≤ -1 := by
                    by_contra hlt
                    apply hx_not_op
                    intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
                  refine ⟨locBoxCell (lo6 5) (hi6 5), ⟨5, rfl⟩, ?_⟩
                  rw [hLocBoxCellSet]; intro i; fin_cases i <;> dsimp [lo6, hi6] <;> simp only [hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨_, ⟨k, rfl⟩, hx⟩
        rw [hLocBoxCellSet] at hx
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        fin_cases k <;> simp only [lo6, hi6, hMk0, hMk1, hMk2] at h0 h1 h2 <;>
          refine ⟨fun i => ?_, fun hop => ?_⟩
        all_goals
          first
          | (fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩)
          | (have ho0 := abs_lt.mp (hop 0); have ho1 := abs_lt.mp (hop 1); have ho2 := abs_lt.mp (hop 2); linarith)

  have hCout_sub_Cbi : closedCube3 (9 / 8) \ openCube3 1 ⊆ closedCube3 (9 / 8) \ openCube3 (15 / 16) := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨hx1, fun hin => hx2 (fun i => lt_trans (hin i) (by norm_num))⟩
  have hBdry_sub_Cbi : plCubeBdry 1 ⊆ closedCube3 (9 / 8) \ openCube3 (15 / 16) := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨fun i => le_trans (hx1 i) (by norm_num), fun hin => hx2 (fun i => lt_trans (hin i) (by norm_num))⟩
  have hPA_collar : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_bi :=
    poly_cell_partition_restriction_and_pullback.1 _ _ cells_Cout b_bi hPart_Cout hCout_sub_Cbi hPA
  have hInj_bdry : Set.InjOn b_bi (plCubeBdry 1) := hInj.mono hBdry_sub_Cbi

  
  obtain ⟨K₀, hSphere₀, hCarrier₀⟩ :=
    (collar_boundary_triangulation_and_cone_matching.2 b_bi hPA_collar hInj_bdry).1
  let L_verts : List R3 := K₀.flatMap surfTriVertList
  let rootBound : R3 → ℝ := fun d =>
    if d 2 ≠ 0 then (|d 0| + |d 1|) / |d 2| + 1
    else if d 1 ≠ 0 then |d 0| / |d 1| + 1
    else 1
  have hRoot_nonneg : ∀ d : R3, 0 ≤ rootBound d := by
    intro d; dsimp [rootBound]
    by_cases h2 : d 2 ≠ 0
    · simp only [h2, not_false_eq_true, ↓reduceIte]
      have hdiv : 0 ≤ (|d 0| + |d 1|) / |d 2| :=
        div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      linarith
    · simp only [h2, ↓reduceIte]
      by_cases h1 : d 1 ≠ 0
      · simp only [h1, not_false_eq_true, ↓reduceIte]
        have hdiv : 0 ≤ |d 0| / |d 1| := div_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
      · simp only [h1, ↓reduceIte]; norm_num
  let allDiffs : List R3 := L_verts.flatMap (fun u => L_verts.map (fun w => u - w))
  let T_star : ℝ := 1 + (allDiffs.map rootBound).sum
  have hSum_nonneg : 0 ≤ (allDiffs.map rootBound).sum :=
    List.sum_nonneg (fun x hx => by rcases List.mem_map.mp hx with ⟨d, _, rfl⟩; exact hRoot_nonneg d)
  have hT_ge1 : 1 ≤ T_star := by dsimp [T_star]; linarith
  have hT_pos : 0 < T_star := by linarith
  let p_star : R3 := BraidClosure.mkR3 1 T_star (T_star ^ 2)
  have hp_norm_ge1 : 1 ≤ ‖p_star‖ := by
    have h0 := hCoord_le_norm p_star 0
    simp only [p_star, hMk0, abs_one] at h0
    exact h0
  have hp_norm_pos : 0 < ‖p_star‖ := lt_of_lt_of_le zero_lt_one hp_norm_ge1
  let e_dir : R3 := (‖p_star‖)⁻¹ • p_star
  have hGen₀ : IsGenericHeightDir K₀ e_dir := by
    refine ⟨?_, ?_⟩
    · dsimp [e_dir]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_norm_pos),
        inv_mul_cancel₀ (ne_of_gt hp_norm_pos)]
    · intro u hu w hw h_in
      by_contra huw
      have h_sub : inner ℝ e_dir (u - w) = 0 := by rw [inner_sub_right, h_in, sub_self]
      dsimp [e_dir] at h_sub
      rw [real_inner_smul_left] at h_sub
      have hp_in : inner ℝ p_star (u - w) = 0 :=
        (mul_eq_zero.mp h_sub).resolve_left (inv_ne_zero (ne_of_gt hp_norm_pos))
      let d : R3 := u - w
      have hd_mem : d ∈ allDiffs :=
        List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
      have hd_le_sum : rootBound d ≤ (allDiffs.map rootBound).sum :=
        List.single_le_sum (fun x hx => by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; exact hRoot_nonneg q)
          (rootBound d) (List.mem_map.mpr ⟨d, hd_mem, rfl⟩)
      have hd_lt_T : rootBound d < T_star := by dsimp [T_star]; linarith
      have hd_poly : d 0 + T_star * d 1 + T_star ^ 2 * d 2 = 0 := by
        have h := hp_in
        rw [hInnerEq] at h
        simp only [p_star, hMk0, hMk1, hMk2] at h
        change 1 * d 0 + T_star * d 1 + T_star ^ 2 * d 2 = 0 at h
        linarith
      by_cases hd2 : d 2 ≠ 0
      · have hrb : rootBound d = (|d 0| + |d 1|) / |d 2| + 1 := by
          dsimp [rootBound]; simp only [hd2, not_false_eq_true, ↓reduceIte]
        rw [hrb] at hd_lt_T
        have hd2_pos : 0 < |d 2| := abs_pos.mpr hd2
        have h1 : |d 0| + |d 1| + |d 2| < T_star * |d 2| := by
          have hdiv : (|d 0| + |d 1|) / |d 2| < T_star - 1 := by linarith
          have hmul := (div_lt_iff₀ hd2_pos).mp hdiv
          linarith
        have h2 : T_star * (|d 0| + |d 1| + |d 2|) < T_star ^ 2 * |d 2| := by nlinarith
        have h3 : |d 0 + T_star * d 1| ≤ |d 0| + T_star * |d 1| := by
          calc |d 0 + T_star * d 1| ≤ |d 0| + |T_star * d 1| := abs_add_le _ _
            _ = |d 0| + T_star * |d 1| := by rw [abs_mul, abs_of_pos hT_pos]
        have h4 : |d 0| ≤ T_star * |d 0| := le_mul_of_one_le_left (abs_nonneg _) hT_ge1
        have h5 : |T_star ^ 2 * d 2| = T_star ^ 2 * |d 2| := by
          rw [abs_mul, abs_of_pos (pow_pos hT_pos 2)]
        have h6 : d 0 + T_star * d 1 = -(T_star ^ 2 * d 2) := by linarith
        have h7 : |d 0 + T_star * d 1| = T_star ^ 2 * |d 2| := by rw [h6, abs_neg, h5]
        nlinarith
      · have hd2' : d 2 = 0 := not_not.mp hd2
        by_cases hd1 : d 1 ≠ 0
        · have hrb : rootBound d = |d 0| / |d 1| + 1 := by
            dsimp [rootBound]; simp only [hd2, hd1, not_false_eq_true, ↓reduceIte]
          rw [hrb] at hd_lt_T
          have hd1_pos : 0 < |d 1| := abs_pos.mpr hd1
          have h1 : |d 0| + |d 1| < T_star * |d 1| := by
            have hdiv : |d 0| / |d 1| < T_star - 1 := by linarith
            have hmul := (div_lt_iff₀ hd1_pos).mp hdiv
            linarith
          have h2 : d 0 = -(T_star * d 1) := by rw [hd2'] at hd_poly; linarith
          have h3 : |d 0| = T_star * |d 1| := by rw [h2, abs_neg, abs_mul, abs_of_pos hT_pos]
          linarith
        · have hd1' : d 1 = 0 := not_not.mp hd1
          have hd0 : d 0 = 0 := by rw [hd1', hd2'] at hd_poly; linarith
          apply huw
          have hd_zero : d = 0 := by
            ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, PiLp.zero_apply] <;> assumption
          exact sub_eq_zero.mp hd_zero

  have hCarrierAppend : ∀ A B : List (R3 × R3 × R3),
      surfCarrier (A ++ B) = surfCarrier A ∪ surfCarrier B := by
    intro A B; ext y; simp [surfCarrier, List.mem_append, or_and_right, exists_or]
  have hGlobalSymm : ∀ {F F_inv : R3 → R3}, IsGlobalPLHomeoR3 F F_inv → IsGlobalPLHomeoR3 F_inv F := by
    rintro F F_inv ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h4, h3, fun R hR => ⟨(h5 R hR).2, (h5 R hR).1⟩⟩
  have hNoOpenNormMax : ∀ (U : Set R3) (q₀ y : R3),
      IsOpen U → y ∈ U → ∃ y' ∈ U, ‖y - q₀‖ < ‖y' - q₀‖ := by
    intro U q₀ y hOpenU hyU
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenU y hyU
    by_cases hyq : y = q₀
    · subst hyq
      let e₀ : R3 := BraidClosure.mkR3 1 0 0
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = ∑ i : Fin 3, ‖e₀.ofLp i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₀
        rw [Fin.sum_univ_three] at hsq
        have h0' : ‖e₀.ofLp 0‖ = 1 := by change ‖(1 : ℝ)‖ = 1; norm_num
        have h1' : ‖e₀.ofLp 1‖ = 0 := by change ‖(0 : ℝ)‖ = 0; norm_num
        have h2' : ‖e₀.ofLp 2‖ = 0 := by change ‖(0 : ℝ)‖ = 0; norm_num
        rw [h0', h1', h2'] at hsq
        have hnn : 0 ≤ ‖e₀‖ := norm_nonneg e₀
        nlinarith
      let y' : R3 := y + (ε / 2) • e₀
      have hy'_mem : y' ∈ U := hBall (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm,
          Real.norm_of_nonneg (by linarith)]
        linarith)
      refine ⟨y', hy'_mem, ?_⟩
      dsimp [y']
      rw [sub_self, norm_zero, add_sub_cancel_left, norm_smul, he₀_norm,
        Real.norm_of_nonneg (by linarith)]
      linarith
    · have hd_pos : 0 < ‖y - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyq)
      have hd_ne : ‖y - q₀‖ ≠ 0 := ne_of_gt hd_pos
      let c : ℝ := ε / (2 * ‖y - q₀‖)
      have hc_pos : 0 < c := div_pos hε (mul_pos zero_lt_two hd_pos)
      let y' : R3 := y + c • (y - q₀)
      have hy'_mem : y' ∈ U := hBall (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hc_pos)]
        dsimp [c]
        have hmul : ε / (2 * ‖y - q₀‖) * ‖y - q₀‖ = ε / 2 := by field_simp [hd_ne]
        linarith)
      refine ⟨y', hy'_mem, ?_⟩
      have hsub : y' - q₀ = (1 + c) • (y - q₀) := by
        dsimp [y']; rw [add_smul, one_smul]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith

  have hStraightenAll : ∀ K : List (R3 × R3 × R3),
      IsPoly2Sphere K →
      IsGenericHeightDir K e_dir →
      ∃ Ψ Ψ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Ψ Ψ_inv ∧
        Ψ '' surfCarrier K = plCubeBdry 1 := by
    let rel := InvImage (Prod.Lex (· < ·) (· < ·)) (fun K : List (R3 × R3 × R3) => sphereComplexity K e_dir)
    have hWF : WellFounded rel := InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
    intro K
    refine @WellFounded.induction _ rel hWF
      (fun K => IsPoly2Sphere K → IsGenericHeightDir K e_dir →
        ∃ Ψ Ψ_inv : R3 → R3, IsGlobalPLHomeoR3 Ψ Ψ_inv ∧ Ψ '' surfCarrier K = plCubeBdry 1) K ?_
    intro K ih hSph hGen
    by_cases hZero : sphereSaddleMult K e_dir = 0
    · exact zero_saddle_sphere_global_pl_straightening K e_dir hSph hGen hZero
    · have hPos : 0 < sphereSaddleMult K e_dir := Nat.pos_of_ne_zero hZero
      obtain ⟨U₁_plus, U₂_plus, U₁_trim, U₂_trim, D_elev, D_dep, V_γ_hi, V_γ_lo,
        Φ₁, Φ₁_inv, Φ₂, Φ₂_inv, q₀,
        hSph1, hGen1, hLex1, hSph2, hGen2, hLex2,
        hCarK1, hCarK2,
        hSph_1p_2t, hSph_1p_dep, hSimp_lo, hInt_lo_12, hInt_lo_1d, hInt_lo_d2,
        hNe_1p, hPre_1p, hPre_2t, hNe_dep, hPre_dep,
        hSph_2p_1t, hSph_2p_elev, hSimp_hi, hInt_hi_21, hInt_hi_2e, hInt_hi_e1,
        hNe_2p, hPre_2p, hPre_1t, hNe_elev, hPre_elev,
        hPL_Φ1, hImg_Φ1, hPL_Φ2, hImg_Φ2, hGuard⟩ :=
          saddle_level_innermost_cycle_ear_surgery K e_dir hSph hGen hPos
      obtain ⟨Ψ₁, Ψ₁_inv, hPL_Ψ1, hImg_Ψ1⟩ := ih (U₁_trim ++ D_elev) hLex1 hSph1 hGen1
      obtain ⟨Ψ₂, Ψ₂_inv, hPL_Ψ2, hImg_Ψ2⟩ := ih (U₂_trim ++ D_dep) hLex2 hSph2 hGen2
      let Ψ₁_p : R3 → R3 := Ψ₁ ∘ Φ₁_inv
      let Ψ₁_p_inv : R3 → R3 := Φ₁ ∘ Ψ₁_inv
      have hPL_Ψ1p : IsGlobalPLHomeoR3 Ψ₁_p Ψ₁_p_inv :=
        collar_boundary_triangulation_and_cone_matching.1 _ _ _ _ (hGlobalSymm hPL_Φ1) hPL_Ψ1
      have hImg_Ψ1p : Ψ₁_p '' surfCarrier (U₁_plus ++ D_dep) = plCubeBdry 1 := by
        rw [← hImg_Ψ1]
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          rw [← hImg_Φ1] at hx
          rcases hx with ⟨z, hz, rfl⟩
          refine ⟨z, hz, ?_⟩
          dsimp [Ψ₁_p]
          rw [hPL_Φ1.2.2.1 z]
        · rintro ⟨z, hz, rfl⟩
          refine ⟨Φ₁ z, ?_, ?_⟩
          · rw [← hImg_Φ1]; exact ⟨z, hz, rfl⟩
          · dsimp [Ψ₁_p]; rw [hPL_Φ1.2.2.1 z]
      let Ψ₂_p : R3 → R3 := Ψ₂ ∘ Φ₂_inv
      let Ψ₂_p_inv : R3 → R3 := Φ₂ ∘ Ψ₂_inv
      have hPL_Ψ2p : IsGlobalPLHomeoR3 Ψ₂_p Ψ₂_p_inv :=
        collar_boundary_triangulation_and_cone_matching.1 _ _ _ _ (hGlobalSymm hPL_Φ2) hPL_Ψ2
      have hImg_Ψ2p : Ψ₂_p '' surfCarrier (U₂_plus ++ D_elev) = plCubeBdry 1 := by
        rw [← hImg_Ψ2]
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          rw [← hImg_Φ2] at hx
          rcases hx with ⟨z, hz, rfl⟩
          refine ⟨z, hz, ?_⟩
          dsimp [Ψ₂_p]
          rw [hPL_Φ2.2.2.1 z]
        · rintro ⟨z, hz, rfl⟩
          refine ⟨Φ₂ z, ?_, ?_⟩
          · rw [← hImg_Φ2]; exact ⟨z, hz, rfl⟩
          · dsimp [Ψ₂_p]; rw [hPL_Φ2.2.2.1 z]
      let hHom1 : R3 ≃ₜ R3 := {
        toFun := Ψ₁_p_inv, invFun := Ψ₁_p,
        left_inv := hPL_Ψ1p.2.2.2.1, right_inv := hPL_Ψ1p.2.2.1,
        continuous_toFun := hPL_Ψ1p.2.1, continuous_invFun := hPL_Ψ1p.1 }
      let hHom2 : R3 ≃ₜ R3 := {
        toFun := Ψ₂_p_inv, invFun := Ψ₂_p,
        left_inv := hPL_Ψ2p.2.2.2.1, right_inv := hPL_Ψ2p.2.2.1,
        continuous_toFun := hPL_Ψ2p.2.1, continuous_invFun := hPL_Ψ2p.1 }
      let B₁ : Set R3 := Ψ₁_p_inv '' closedCube3 1
      let B₂ : Set R3 := Ψ₂_p_inv '' closedCube3 1
      have hInt_B1 : interior B₁ = Ψ₁_p_inv '' openCube3 1 := by
        change interior (hHom1 '' closedCube3 1) = hHom1 '' openCube3 1
        rw [← hHom1.image_interior, hIntCube1.1]
      have hInt_B2 : interior B₂ = Ψ₂_p_inv '' openCube3 1 := by
        change interior (hHom2 '' closedCube3 1) = hHom2 '' openCube3 1
        rw [← hHom2.image_interior, hIntCube1.1]
      have hBdry_B1 : B₁ \ interior B₁ = surfCarrier (U₁_plus ++ D_dep) := by
        rw [hInt_B1]
        dsimp only [B₁]
        rw [← Set.image_sdiff (Function.LeftInverse.injective hPL_Ψ1p.2.2.2.1)]
        change Ψ₁_p_inv '' plCubeBdry 1 = surfCarrier (U₁_plus ++ D_dep)
        rw [← hImg_Ψ1p, Set.image_image]
        simp [hPL_Ψ1p.2.2.1]
      have hBdry_B2 : B₂ \ interior B₂ = surfCarrier (U₂_plus ++ D_elev) := by
        rw [hInt_B2]
        dsimp only [B₂]
        rw [← Set.image_sdiff (Function.LeftInverse.injective hPL_Ψ2p.2.2.2.1)]
        change Ψ₂_p_inv '' plCubeBdry 1 = surfCarrier (U₂_plus ++ D_elev)
        rw [← hImg_Ψ2p, Set.image_image]
        simp [hPL_Ψ2p.2.2.1]
      have hComp_B1 : IsCompact B₁ := (hCompactCube 1).image hPL_Ψ1p.2.1
      have hComp_B2 : IsCompact B₂ := (hCompactCube 1).image hPL_Ψ2p.2.1
      let U₂_open : Set R3 := surfCarrier U₂_trim \ plEdgeUnion V_γ_lo
      let U₁_open : Set R3 := surfCarrier U₁_trim \ plEdgeUnion V_γ_hi
      have hDisj_U2_bdry1 : Disjoint U₂_open (B₁ \ interior B₁) := by
        rw [hBdry_B1, hCarrierAppend, Set.disjoint_left]
        intro y hy hbd
        rcases hbd with h1 | hd
        · exact hy.2 (by rw [← hInt_lo_12]; exact ⟨h1, hy.1⟩)
        · exact hy.2 (by rw [← hInt_lo_d2]; exact ⟨hd, hy.1⟩)
      have hDisj_U1_bdry2 : Disjoint U₁_open (B₂ \ interior B₂) := by
        rw [hBdry_B2, hCarrierAppend, Set.disjoint_left]
        intro y hy hbd
        rcases hbd with h2 | he
        · exact hy.2 (by rw [← hInt_hi_21]; exact ⟨h2, hy.1⟩)
        · exact hy.2 (by rw [← hInt_hi_e1]; exact ⟨he, hy.1⟩)
      have hDichotomy : U₂_open ⊆ B₁ᶜ ∨ U₁_open ⊆ B₂ᶜ := by
        by_contra hNotOr
        rcases not_or.mp hNotOr with ⟨hNot1, hNot2⟩
        rw [Set.not_subset] at hNot1 hNot2
        rcases hNot1 with ⟨z₂, hz₂_U, hz₂_not_c⟩
        rcases hNot2 with ⟨z₁, hz₁_U, hz₁_not_c⟩
        rw [Set.mem_compl_iff, not_not] at hz₂_not_c hz₁_not_c
        have hz₂_int : z₂ ∈ interior B₁ := by
          by_contra hni
          exact Set.disjoint_left.mp hDisj_U2_bdry1 hz₂_U ⟨hz₂_not_c, hni⟩
        have hz₁_int : z₁ ∈ interior B₂ := by
          by_contra hni
          exact Set.disjoint_left.mp hDisj_U1_bdry2 hz₁_U ⟨hz₁_not_c, hni⟩
        have hU2_sub_union : U₂_open ⊆ interior B₁ ∪ B₁ᶜ := by
          intro y hy
          by_cases hyB : y ∈ B₁
          · left; by_contra hni; exact Set.disjoint_left.mp hDisj_U2_bdry1 hy ⟨hyB, hni⟩
          · exact Or.inr hyB
        have hU1_sub_union : U₁_open ⊆ interior B₂ ∪ B₂ᶜ := by
          intro y hy
          by_cases hyB : y ∈ B₂
          · left; by_contra hni; exact Set.disjoint_left.mp hDisj_U1_bdry2 hy ⟨hyB, hni⟩
          · exact Or.inr hyB
        have hDisj_int_c1 : Disjoint (interior B₁) B₁ᶜ :=
          Set.disjoint_left.mpr (fun _ hy hc => hc (interior_subset hy))
        have hDisj_int_c2 : Disjoint (interior B₂) B₂ᶜ :=
          Set.disjoint_left.mpr (fun _ hy hc => hc (interior_subset hy))
        have hU2_in_int : U₂_open ⊆ interior B₁ :=
          hPre_2t.subset_left_of_subset_union isOpen_interior hComp_B1.isClosed.isOpen_compl
            hDisj_int_c1 hU2_sub_union ⟨z₂, hz₂_U, hz₂_int⟩
        have hU1_in_int : U₁_open ⊆ interior B₂ :=
          hPre_1t.subset_left_of_subset_union isOpen_interior hComp_B2.isClosed.isOpen_compl
            hDisj_int_c2 hU1_sub_union ⟨z₁, hz₁_U, hz₁_int⟩
        let M_union : Set R3 := B₁ ∪ B₂
        have hComp_M : IsCompact M_union := hComp_B1.union hComp_B2
        have hZero_in_int1 : Ψ₁_p_inv 0 ∈ interior B₁ := by
          rw [hInt_B1]
          exact ⟨0, fun i => by simp [PiLp.zero_apply], rfl⟩
        have hNe_M : M_union.Nonempty := ⟨Ψ₁_p_inv 0, Or.inl (interior_subset hZero_in_int1)⟩
        obtain ⟨y_max, hy_max_M, hMax⟩ :=
          hComp_M.exists_isMaxOn hNe_M (continuous_id.sub continuous_const).norm.continuousOn
        have hMax' : ∀ y ∈ M_union, ‖y - q₀‖ ≤ ‖y_max - q₀‖ := isMaxOn_iff.mp hMax
        have hy_max_not_int1 : y_max ∉ interior B₁ := by
          intro hy_in
          obtain ⟨y', hy'_in, hlt⟩ := hNoOpenNormMax (interior B₁) q₀ y_max isOpen_interior hy_in
          linarith [hMax' y' (Or.inl (interior_subset hy'_in))]
        have hy_max_not_int2 : y_max ∉ interior B₂ := by
          intro hy_in
          obtain ⟨y', hy'_in, hlt⟩ := hNoOpenNormMax (interior B₂) q₀ y_max isOpen_interior hy_in
          linarith [hMax' y' (Or.inr (interior_subset hy'_in))]
        have hy_max_ne_q0 : y_max ≠ q₀ := by
          intro heq
          obtain ⟨y', hy'_in, hlt⟩ := hNoOpenNormMax (interior B₁) q₀ (Ψ₁_p_inv 0) isOpen_interior hZero_in_int1
          have hle := hMax' y' (Or.inl (interior_subset hy'_in))
          rw [heq, sub_self, norm_zero] at hle
          linarith [norm_nonneg (Ψ₁_p_inv 0 - q₀)]
        have hy_max_not_open : y_max ∉ U₁_open ∪ U₂_open := by
          rintro (h1 | h2)
          · exact hy_max_not_int2 (hU1_in_int h1)
          · exact hy_max_not_int1 (hU2_in_int h2)
        have hy_max_guard_dom :
            y_max ∈ (surfCarrier K \ (U₁_open ∪ U₂_open)) ∪ surfCarrier D_elev ∪ surfCarrier D_dep := by
          rcases hy_max_M with hb1 | hb2
          · have hbd1 : y_max ∈ B₁ \ interior B₁ := ⟨hb1, hy_max_not_int1⟩
            rw [hBdry_B1, hCarrierAppend] at hbd1
            rcases hbd1 with h1p | hdep
            · left; left; refine ⟨?_, hy_max_not_open⟩; rw [hCarK1]; exact Or.inl h1p
            · exact Or.inr hdep
          · have hbd2 : y_max ∈ B₂ \ interior B₂ := ⟨hb2, hy_max_not_int2⟩
            rw [hBdry_B2, hCarrierAppend] at hbd2
            rcases hbd2 with h2p | helev
            · left; left; refine ⟨?_, hy_max_not_open⟩; rw [hCarK2]; exact Or.inl h2p
            · left; right; exact helev
        rcases hGuard y_max hy_max_guard_dom with rfl | ⟨z, hz_open, hlt_z⟩
        · exact hy_max_ne_q0 rfl
        · have hz_M : z ∈ M_union := by
            rcases hz_open with hz1 | hz2
            · exact Or.inr (interior_subset (hU1_in_int hz1))
            · exact Or.inl (interior_subset (hU2_in_int hz2))
          linarith [hMax' z hz_M]
      rcases hDichotomy with hExt2 | hExt1
      · obtain ⟨Θ, Θ_inv, hPL_Θ, hImg_Θ⟩ :=
          ball_disk_replacement_global_pl_push U₁_plus U₂_trim D_dep V_γ_lo Ψ₁_p Ψ₁_p_inv
            hSph_1p_2t hSph_1p_dep hSimp_lo hInt_lo_12 hInt_lo_1d hInt_lo_d2
            hNe_1p hPre_1p hNe_dep hPre_dep hPL_Ψ1p hImg_Ψ1p hExt2
        refine ⟨Ψ₂ ∘ Θ, Θ_inv ∘ Ψ₂_inv,
          collar_boundary_triangulation_and_cone_matching.1 _ _ _ _ hPL_Θ hPL_Ψ2, ?_⟩
        rw [Set.image_comp, hCarK1, ← hCarrierAppend, hImg_Θ,
          hCarrierAppend, Set.union_comm, ← hCarrierAppend, hImg_Ψ2]
      · obtain ⟨Θ, Θ_inv, hPL_Θ, hImg_Θ⟩ :=
          ball_disk_replacement_global_pl_push U₂_plus U₁_trim D_elev V_γ_hi Ψ₂_p Ψ₂_p_inv
            hSph_2p_1t hSph_2p_elev hSimp_hi hInt_hi_21 hInt_hi_2e hInt_hi_e1
            hNe_2p hPre_2p hNe_elev hPre_elev hPL_Ψ2p hImg_Ψ2p hExt1
        refine ⟨Ψ₁ ∘ Θ, Θ_inv ∘ Ψ₁_inv,
          collar_boundary_triangulation_and_cone_matching.1 _ _ _ _ hPL_Θ hPL_Ψ1, ?_⟩
        rw [Set.image_comp, hCarK2, ← hCarrierAppend, hImg_Θ,
          hCarrierAppend, Set.union_comm, ← hCarrierAppend, hImg_Ψ1]

  obtain ⟨Ψ, Ψ_inv, hPL_Ψ, hImg_Ψ⟩ := hStraightenAll K₀ hSphere₀ hGen₀
  rw [hCarrier₀] at hImg_Ψ

  
  let hHomeo : R3 ≃ₜ R3 := {
    toFun := Ψ_inv, invFun := Ψ,
    left_inv := hPL_Ψ.2.2.2.1, right_inv := hPL_Ψ.2.2.1,
    continuous_toFun := hPL_Ψ.2.1, continuous_invFun := hPL_Ψ.1 }
  let S : Set R3 := b_bi '' plCubeBdry 1
  let W_ball : Set R3 := Ψ_inv '' closedCube3 1
  let O_in : Set R3 := Ψ_inv '' openCube3 1
  let O_ext : Set R3 := W_ballᶜ

  have hComp_W : IsCompact W_ball := (hCompactCube 1).image hPL_Ψ.2.1
  have hInt_W : interior W_ball = O_in := by
    change interior (hHomeo '' closedCube3 1) = hHomeo '' openCube3 1
    rw [← hHomeo.image_interior, hIntCube1.1]
  have hBdry_W : W_ball \ interior W_ball = S := by
    rw [hInt_W]
    dsimp only [W_ball, O_in]
    rw [← Set.image_sdiff (Function.LeftInverse.injective hPL_Ψ.2.2.2.1)]
    change Ψ_inv '' plCubeBdry 1 = S
    rw [← hImg_Ψ, Set.image_image]
    simp [hPL_Ψ.2.2.1]
    rfl
  have hOpen_Oin : IsOpen O_in := by rw [← hInt_W]; exact isOpen_interior
  have hOpen_Oext : IsOpen O_ext := hComp_W.isClosed.isOpen_compl
  have hDisj_ext_in : Disjoint O_ext O_in := by
    rw [Set.disjoint_left]
    intro y hy_ext hy_in
    rw [← hInt_W] at hy_in
    exact hy_ext (interior_subset hy_in)
  have hSc_sub : Sᶜ ⊆ O_ext ∪ O_in := by
    intro y hy_not_S
    by_cases hyW : y ∈ W_ball
    · right
      rw [← hInt_W]
      by_contra hni
      have hbd : y ∈ W_ball \ interior W_ball := ⟨hyW, hni⟩
      rw [hBdry_W] at hbd
      exact hy_not_S hbd
    · exact Or.inl hyW

  
  obtain ⟨_, cells_dom, hPart_dom, hAff_dom⟩ := (hPL_Ψ.2.2.2.2 1 zero_lt_one).2
  have hPushCellExists : ∀ H ∈ cells_dom, ∃ C : PolyCell3, polyCellSet C = Ψ_inv '' polyCellSet H := by
    intro H hH
    obtain ⟨A, hEq⟩ := hAff_dom H hH
    have hIntH : (interior (polyCellSet H)).Nonempty := hPart_dom.1 H hH
    have hAffEq : ∀ x : R3, A x = A.linear x + A 0 := fun x => by
      have h := A.map_vadd (0 : R3) x
      simpa using h
    have hInj_lin : Function.Injective A.linear := by
      intro u₁ u₂ hlin
      by_contra hne
      have hw_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
      have hw_pos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr hw_ne
      obtain ⟨x₀, hx₀⟩ := hIntH
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
      let t : ℝ := ε / (2 * ‖u₁ - u₂‖)
      have ht_pos : 0 < t := div_pos hε (mul_pos zero_lt_two hw_pos)
      have hx₀_mem : x₀ ∈ polyCellSet H := interior_subset hx₀
      have hxt_ball : x₀ + t • (u₁ - u₂) ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        dsimp [t]
        have hne_norm : ‖u₁ - u₂‖ ≠ 0 := ne_of_gt hw_pos
        have h1 : ε / (2 * ‖u₁ - u₂‖) * ‖u₁ - u₂‖ = ε / 2 := by field_simp [hne_norm]
        linarith
      have hxt_mem : x₀ + t • (u₁ - u₂) ∈ polyCellSet H := interior_subset (hBall hxt_ball)
      have hA_eq : A (x₀ + t • (u₁ - u₂)) = A x₀ := by
        rw [hAffEq (x₀ + t • (u₁ - u₂)), hAffEq x₀, map_add, map_smul, map_sub, hlin, sub_self,
          smul_zero, add_zero]
      have hH_eq : Ψ_inv (x₀ + t • (u₁ - u₂)) = Ψ_inv x₀ := by
        rw [hEq hxt_mem, hEq hx₀_mem, hA_eq]
      have hadd_eq : x₀ + t • (u₁ - u₂) = x₀ := hHomeo.injective hH_eq
      have hsmul_zero : t • (u₁ - u₂) = 0 := by
        calc t • (u₁ - u₂) = (x₀ + t • (u₁ - u₂)) - x₀ := (add_sub_cancel_left _ _).symm
          _ = x₀ - x₀ := by rw [hadd_eq]
          _ = 0 := sub_self x₀
      rcases smul_eq_zero.mp hsmul_zero with ht0 | hw0
      · linarith
      · exact hw_ne hw0
    let e_A : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInj_lin
    let C : PolyCell3 := H.map (fun p =>
      let n' := LinearMap.adjoint e_A.symm.toLinearMap p.1
      (n', p.2 + inner ℝ n' (A 0)))
    refine ⟨C, ?_⟩
    ext y
    constructor
    · intro hy
      let x : R3 := e_A.symm (y - A 0)
      have hx_mem : x ∈ polyCellSet H := by
        intro p hp
        let n' : R3 := LinearMap.adjoint e_A.symm.toLinearMap p.1
        have hq_mem : (n', p.2 + inner ℝ n' (A 0)) ∈ C := List.mem_map_of_mem hp
        have hineq : inner ℝ n' y ≤ p.2 + inner ℝ n' (A 0) := hy _ hq_mem
        have hadj : inner ℝ p.1 x = inner ℝ n' (y - A 0) := by
          dsimp [x, n']
          rw [LinearMap.adjoint_inner_left]
          rfl
        rw [hadj, inner_sub_right]
        linarith
      refine ⟨x, hx_mem, ?_⟩
      rw [hEq hx_mem, hAffEq x]
      have heA : A.linear x = y - A 0 := e_A.apply_symm_apply (y - A 0)
      rw [heA, sub_add_cancel]
    · rintro ⟨x, hx_mem, rfl⟩
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      dsimp only
      let n' : R3 := LinearMap.adjoint e_A.symm.toLinearMap p.1
      change inner ℝ n' (Ψ_inv x) ≤ p.2 + inner ℝ n' (A 0)
      rw [hEq hx_mem, hAffEq x]
      have hsub : A.linear x + A 0 - A 0 = e_A x := by simp [e_A]
      have hadj : inner ℝ n' (A.linear x + A 0 - A 0) = inner ℝ p.1 x := by
        rw [hsub]
        dsimp [n']
        rw [LinearMap.adjoint_inner_left]
        simp
      rw [inner_sub_right] at hadj
      linarith [hx_mem p hp]

  let pushOf : {H : PolyCell3 // H ∈ cells_dom} → PolyCell3 :=
    fun h => Classical.choose (hPushCellExists h.1 h.2)
  have hPushSpec : ∀ h : {H : PolyCell3 // H ∈ cells_dom},
      polyCellSet (pushOf h) = hHomeo '' polyCellSet h.1 :=
    fun h => Classical.choose_spec (hPushCellExists h.1 h.2)
  let cells_B : List PolyCell3 := cells_dom.attach.map pushOf
  have hPart_B : IsPolyCellPartition W_ball cells_B := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨⟨H, hH⟩, _, rfl⟩
      rw [hPushSpec ⟨H, hH⟩, ← hHomeo.image_interior]
      exact (hPart_dom.1 H hH).image hHomeo
    · intro i j hij
      have hi_att : i.val < cells_dom.attach.length := by simpa [cells_B] using i.isLt
      have hj_att : j.val < cells_dom.attach.length := by simpa [cells_B] using j.isLt
      have hi_dom : i.val < cells_dom.length := by simpa using hi_att
      have hj_dom : j.val < cells_dom.length := by simpa using hj_att
      change Disjoint (interior (polyCellSet (cells_B[i.val]'i.isLt)))
        (interior (polyCellSet (cells_B[j.val]'j.isLt)))
      dsimp only [cells_B]
      rw [List.getElem_map, List.getElem_map, hPushSpec, hPushSpec,
        List.getElem_attach, List.getElem_attach,
        ← hHomeo.image_interior, ← hHomeo.image_interior]
      exact Set.disjoint_image_of_injective hHomeo.injective
        (hPart_dom.2.1 ⟨i.val, hi_dom⟩ ⟨j.val, hj_dom⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))))
    · ext y
      simp only [cells_B, Set.mem_ofPred_eq, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hx_cube, rfl⟩
        rw [hPart_dom.2.2] at hx_cube
        rcases hx_cube with ⟨H, hH, hxH⟩
        refine ⟨pushOf ⟨H, hH⟩, ⟨H, hH, rfl⟩, ?_⟩
        rw [hPushSpec ⟨H, hH⟩]
        exact ⟨x, hxH, rfl⟩
      · rintro ⟨_, ⟨H, hH, rfl⟩, hyC⟩
        rw [hPushSpec ⟨H, hH⟩] at hyC
        rcases hyC with ⟨x, hxH, rfl⟩
        refine ⟨x, ?_, rfl⟩
        rw [hPart_dom.2.2]
        exact ⟨H, hH, hxH⟩

  
  have hNe_W : W_ball.Nonempty :=
    ⟨Ψ_inv 0, 0, fun i => by simp [PiLp.zero_apply], rfl⟩
  obtain ⟨y_wmax, _, hWmax⟩ := hComp_W.exists_isMaxOn hNe_W continuous_norm.continuousOn
  have hWmax' : ∀ y ∈ W_ball, ‖y‖ ≤ ‖y_wmax‖ := isMaxOn_iff.mp hWmax
  have hUnbdDisj : ∀ E : Set R3,
      IsPreconnected E →
      Disjoint E S →
      (∀ R : ℝ, ∃ y ∈ E, R ≤ ‖y‖) →
      Disjoint E W_ball := by
    intro E hPreE hDisjES hUnbdE
    obtain ⟨y_E, hy_E, hnorm_E⟩ := hUnbdE (‖y_wmax‖ + 1)
    have hy_ext : y_E ∈ O_ext := by
      intro hy_W
      linarith [hWmax' y_E hy_W]
    have hE_sub : E ⊆ O_ext ∪ O_in :=
      fun y hy => hSc_sub (Set.disjoint_left.mp hDisjES hy)
    have hE_in_ext : E ⊆ O_ext :=
      hPreE.subset_left_of_subset_union hOpen_Oext hOpen_Oin hDisj_ext_in hE_sub ⟨y_E, hy_E, hy_ext⟩
    exact Set.disjoint_left.mpr (fun y hy hyW => hE_in_ext hy hyW)

  
  let U_out : Set R3 := openCube3 (9 / 8) \ closedCube3 1
  let B_out : Set R3 := b_bi '' U_out
  have hUout_sub_Cbi : U_out ⊆ closedCube3 (9 / 8) \ openCube3 (15 / 16) := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨fun i => le_of_lt (hx1 i), fun hin => hx2 (fun i => le_of_lt (lt_trans (hin i) (by norm_num)))⟩
  have hPre_Bout : IsPreconnected B_out :=
    (hPre_OpenShell 1 (9 / 8) zero_lt_one (by norm_num)).image b_bi (hPA.1.mono hUout_sub_Cbi)
  have hDisj_Bout_S : Disjoint B_out S := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
    have huv : u = v := hInj (hUout_sub_Cbi hu) (hBdry_sub_Cbi hv) hEq.symm
    exact hu.2 (huv ▸ hv.1)
  obtain ⟨γ, hCont_γ, hAvoid_γ, hγ0, hUnbd_γ⟩ := hRay
  let E_γ : Set R3 := γ '' Set.Ici (0 : ℝ)
  have hPre_Eγ : IsPreconnected E_γ := isPreconnected_Ici.image γ hCont_γ.continuousOn
  have hDisj_Eγ_S : Disjoint E_γ S := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hS
    exact hAvoid_γ t ht hS
  have hUnbd_Eγ : ∀ R : ℝ, ∃ y ∈ E_γ, R ≤ ‖y‖ := by
    intro R
    obtain ⟨t, ht, hR⟩ := hUnbd_γ R
    exact ⟨γ t, ⟨t, ht, rfl⟩, hR⟩
  have hDisj_Eγ_W : Disjoint E_γ W_ball := hUnbdDisj E_γ hPre_Eγ hDisj_Eγ_S hUnbd_Eγ
  have hγ0_ext : γ 0 ∈ O_ext :=
    fun hyW => Set.disjoint_left.mp hDisj_Eγ_W ⟨(0 : ℝ), Set.mem_Ici.mpr (le_refl (0 : ℝ)), rfl⟩ hyW
  have hBout_sub_ext : B_out ⊆ O_ext :=
    hPre_Bout.subset_left_of_subset_union hOpen_Oext hOpen_Oin hDisj_ext_in
      (fun y hy => hSc_sub (Set.disjoint_left.mp hDisj_Bout_S hy))
      ⟨γ 0, hγ0, hγ0_ext⟩
  have hDisj_W_Bout : Disjoint W_ball B_out :=
    Set.disjoint_right.mpr (fun y hy hyW => hBout_sub_ext hy hyW)

  
  let U_in : Set R3 := openCube3 1 \ closedCube3 (15 / 16)
  let B_in : Set R3 := b_bi '' U_in
  let U_bi : Set R3 := openCube3 (9 / 8) \ closedCube3 (15 / 16)
  let V_bi : Set R3 := b_bi '' U_bi
  have hUin_sub_Cbi : U_in ⊆ closedCube3 (9 / 8) \ openCube3 (15 / 16) := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨fun i => le_of_lt (lt_trans (hx1 i) (by norm_num)),
      fun hin => hx2 (fun i => le_of_lt (hin i))⟩
  have hPre_Bin : IsPreconnected B_in :=
    (hPre_OpenShell (15 / 16) 1 (by norm_num) (by norm_num)).image b_bi (hPA.1.mono hUin_sub_Cbi)
  have hDisj_Bin_S : Disjoint B_in S := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
    have huv : u = v := hInj (hUin_sub_Cbi hu) (hBdry_sub_Cbi hv) hEq.symm
    exact hv.2 (huv ▸ hu.1)
  let z₀ : R3 := BraidClosure.mkR3 1 0 0
  have hz₀_bdry : z₀ ∈ plCubeBdry 1 := by
    refine ⟨fun i => ?_, fun hop => ?_⟩
    · fin_cases i <;> simp [z₀, BraidClosure.mkR3]
    · have h0 := hop 0; simp [z₀, hMk0] at h0
  have hz₀_Ubi : z₀ ∈ U_bi := by
    refine ⟨fun i => ?_, fun hcl => ?_⟩
    · fin_cases i <;> (simp [z₀, BraidClosure.mkR3]; try norm_num)
    · have h0 := hcl 0; simp [z₀, hMk0] at h0; linarith
  have hy₀_S : b_bi z₀ ∈ S := ⟨z₀, hz₀_bdry, rfl⟩
  have hy₀_Vbi : b_bi z₀ ∈ V_bi := ⟨z₀, hz₀_Ubi, rfl⟩
  let x₀ : R3 := Ψ (b_bi z₀)
  have hx₀_bdry : x₀ ∈ plCubeBdry 1 := by
    rw [← hImg_Ψ]
    exact ⟨b_bi z₀, hy₀_S, rfl⟩
  have hx₀_inv : Ψ_inv x₀ = b_bi z₀ := hPL_Ψ.2.2.1 (b_bi z₀)
  let f_in : ℝ → R3 := fun t => Ψ_inv ((1 - t) • x₀)
  have hCont_fin : Continuous f_in :=
    hPL_Ψ.2.1.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hf_in_0 : f_in 0 ∈ V_bi := by
    dsimp [f_in]; rw [sub_zero, one_smul, hx₀_inv]; exact hy₀_Vbi
  have hNhds_0 : f_in ⁻¹' V_bi ∈ nhds (0 : ℝ) := hCont_fin.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hf_in_0)
  obtain ⟨δ_in, hδ_in, hBall_in⟩ := Metric.mem_nhds_iff.mp hNhds_0
  let t_in : ℝ := min (δ_in / 2) (1 / 2)
  have ht_in_pos : 0 < t_in := lt_min (by linarith) (by norm_num)
  have ht_in_lt1 : t_in < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_in_ball : t_in ∈ Metric.ball (0 : ℝ) δ_in := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_in_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hw_Vbi : f_in t_in ∈ V_bi := hBall_in ht_in_ball
  have hw_Oin : f_in t_in ∈ O_in := by
    refine ⟨(1 - t_in) • x₀, fun i => ?_, rfl⟩
    change |(1 - t_in) * x₀ i| < 1
    rw [abs_mul, abs_of_pos (by linarith)]
    have hxi : |x₀ i| ≤ 1 := hx₀_bdry.1 i
    nlinarith [abs_nonneg (x₀ i)]
  have hw_Bin : f_in t_in ∈ B_in := by
    rcases hw_Vbi with ⟨u, hu_Ubi, hu_eq⟩
    refine ⟨u, ⟨?_, hu_Ubi.2⟩, hu_eq⟩
    by_contra hu_not_op1
    by_cases hu_cl1 : u ∈ closedCube3 1
    · have hu_bdry : u ∈ plCubeBdry 1 := ⟨hu_cl1, hu_not_op1⟩
      have hw_S : f_in t_in ∈ S := hu_eq ▸ ⟨u, hu_bdry, rfl⟩
      rw [← hBdry_W] at hw_S
      rw [← hInt_W] at hw_Oin
      exact hw_S.2 hw_Oin
    · have hu_Uout : u ∈ U_out := ⟨hu_Ubi.1, hu_cl1⟩
      have hw_Bout : f_in t_in ∈ B_out := hu_eq ▸ ⟨u, hu_Uout, rfl⟩
      have hw_W : f_in t_in ∈ W_ball := interior_subset (by rwa [hInt_W])
      exact hBout_sub_ext hw_Bout hw_W
  have hBin_sub_Oin : B_in ⊆ O_in :=
    hPre_Bin.subset_left_of_subset_union hOpen_Oin hOpen_Oext hDisj_ext_in.symm
      (fun y hy => (hSc_sub (Set.disjoint_left.mp hDisj_Bin_S hy)).symm)
      ⟨f_in t_in, hw_Bin, hw_Oin⟩
  have hBin_sub_intW : B_in ⊆ interior W_ball := by rwa [hInt_W]

  exact ⟨W_ball, cells_B, hComp_W, hPart_B, hBdry_W, hBin_sub_intW, hDisj_W_Bout, hUnbdDisj⟩

