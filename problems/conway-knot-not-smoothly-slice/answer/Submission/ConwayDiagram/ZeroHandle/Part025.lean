import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part32
import Submission.ConwayDiagram.ZeroHandle.Part008
import Submission.ConwayDiagram.ZeroHandle.Part013
import Submission.ConwayDiagram.ZeroHandle.Part017
import Submission.ConwayDiagram.ZeroHandle.Part024

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_dual_star_cone_prism_bicollar_assembly : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (cupTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_cup : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ValidZHDualCupFamily K₁ DVerts qPos dTris g₁ cupTris Ψ_cup →
      ∃ (cells : List PolyCell3) (B₁ : R3 → (Fin K₁.n → ℝ)),
        ContinuousOn B₁ (closedCube3 1) ∧
        Set.InjOn B₁ (closedCube3 1) ∧
        Set.MapsTo B₁ (closedCube3 1) K₁.carrier ∧
        IsPolyCellPartition (closedCube3 1) cells ∧
        (∀ H ∈ cells,
          (∃ A₁ : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn B₁ A₁ (polyCellSet H)) ∧
          (∃ u ∈ DVerts, ∃ t₁ ∈ K₁.tets,
            u ∈ tetFinset t₁ ∧ B₁ '' (polyCellSet H) ⊆ simplexCarrier K₁.n (tetFinset t₁))) ∧
        (∀ x ∈ closedCube3 1, B₁ x ∈ K₁.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
        (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
          ∃ u ∈ DVerts, max (|(qPos u).1|) (|(qPos u).2|) = 1 ∧ B₁ x ∈ K₁.closedStar u) ∧
        (∀ p ∈ closedSquare2 1, B₁ (BraidClosure.mkR3 p.1 p.2 0) = g₁ p) :=
by
  classical
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ cupTris Ψ_cup hConf hCup
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hR3_eta : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x; ext i; fin_cases i <;> rfl

  rcases hConf with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _,
     hSq, hInjQ, hDVerts, hTriG₁_raw, _, _, _, _, hVertBdry, _, _, _⟩
  have hTriG₁ : ∀ τ ∈ dTris, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
        α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
          γ • simpBarycenter K₁.n {τ.2.2} :=
    fun τ hτ => (hTriG₁_raw τ hτ).2.2

  obtain ⟨_, hStarProps, hStarSeam, hStarRim, hCubeCover, hPrismDisj, hCupRay⟩ :=
    dual_star_ray_cup_and_half_prism_cover K₁.n DVerts qPos dTris g₁ hSq hInjQ hDVerts hTriG₁

  let K₁_comb : CombMan3 := { n := K₁.n, pos := fun _ => 0, tets := K₁.tets, oldBdry := K₁.oldBdry }
  have hS3 := link_flag_cone_inversion_and_bdry_equiv K₁_comb
  have hBaryBdry : ∀ u : Fin K₁.n,
      simpBarycenter K₁.n {u} ∈ K₁.bdryCarrier ↔
        ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f := hS3.1
  have hCrossSeam : ∀ (u v : Fin K₁.n) (s : ℝ) (z : Fin K₁.n → ℝ),
      v ≠ u → s ∈ Set.Icc (0 : ℝ) 1 →
      z ∈ zhDualStarCarrier3D K₁ u →
      (1 - s) • simpBarycenter K₁.n {u} + s • z ∈ zhDualStarCarrier3D K₁ v →
      s = 1 ∧ z ∈ zhDualStarCarrier3D K₁ v := hS3.2.1
  have hLinkFlag : ∀ (u : Fin K₁.n) (s₁ s₂ : Finset (Fin K₁.n))
      (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t₁ ∈ K₁.tets →
      ({u} : Finset (Fin K₁.n)) ⊂ s₁ →
      s₁ ⊂ s₂ →
      s₂ ⊂ tetFinset t₁ →
      u ∈ tetFinset t₁ ∧
      convexHull ℝ ({simpBarycenter K₁.n {u}, simpBarycenter K₁.n s₁,
        simpBarycenter K₁.n s₂, simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆
          simplexCarrier K₁.n (tetFinset t₁) ∩ zhDualStarCarrier3D K₁ u ∧
      (Finset.univ.erase u).Nonempty ∧
      ∀ z ∈ convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)),
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          let w := (1 - s) • simpBarycenter K₁.n {u} + s • z
          (∀ h_ne : (Finset.univ.erase u).Nonempty,
            (1 - w u) + (Finset.univ.erase u).sup' h_ne w = s) ∧
          (0 < s → (w ∈ K₁.bdryCarrier ↔ z ∈ K₁.bdryCarrier)) := hS3.2.2

  let apexOf : Fin K₁.n → R3 := fun u => BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  let tetOf : Fin K₁.n × Bool × (R3 × R3 × R3) → Tet3 :=
    fun item => (apexOf item.1, item.2.2.1, item.2.2.2.1, item.2.2.2.2)
  let cellOf : Fin K₁.n × Bool × (R3 × R3 × R3) → PolyCell3 :=
    fun item => tetCell (tetOf item)
  let evalItem : Fin K₁.n × Bool × (R3 × R3 × R3) → R3 → (Fin K₁.n → ℝ) :=
    fun item x => coneTetEval K₁.n item.1 (apexOf item.1) item.2.2 (Ψ_cup item.1 item.2.1) x
  let uList : List (Fin K₁.n) := (List.finRange K₁.n).filter (fun u => decide (u ∈ DVerts))
  let L : List (Fin K₁.n × Bool × (R3 × R3 × R3)) := bicollarCupTriples K₁.n DVerts cupTris
  let cells : List PolyCell3 := bicollarConeCells K₁.n DVerts qPos cupTris
  let B₁ : R3 → (Fin K₁.n → ℝ) := evalConeTriples K₁.n qPos Ψ_cup L

  have huList_mem : ∀ u : Fin K₁.n, u ∈ uList ↔ u ∈ DVerts := by
    intro u
    simp [uList, List.mem_filter, List.mem_finRange]
  have huList_nodup : uList.Nodup := (List.nodup_finRange K₁.n).filter _
  have hCells_eq : cells = L.map cellOf := rfl

  have hMemL : ∀ item : Fin K₁.n × Bool × (R3 × R3 × R3),
      item ∈ L ↔ item.1 ∈ DVerts ∧ item.2.2 ∈ cupTris item.1 item.2.1 := by
    rintro ⟨u, b, F⟩
    dsimp only [L, bicollarCupTriples]
    simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨u', hu', b', _, F', hF', rfl, rfl, rfl⟩
      exact ⟨hu', hF'⟩
    · rintro ⟨hu, hF⟩
      exact ⟨u, hu, b, by cases b <;> simp, F, hF, rfl, rfl, rfl⟩

  have hEval_pos : ∀ (head : Fin K₁.n × Bool × (R3 × R3 × R3))
      (tail : List (Fin K₁.n × Bool × (R3 × R3 × R3))) (x : R3),
      x ∈ polyCellSet (cellOf head) →
      evalConeTriples K₁.n qPos Ψ_cup (head :: tail) x = evalItem head x := by
    rintro ⟨u, b, F⟩ tail x hx
    dsimp only [evalConeTriples]
    exact if_pos hx
  have hEval_neg : ∀ (head : Fin K₁.n × Bool × (R3 × R3 × R3))
      (tail : List (Fin K₁.n × Bool × (R3 × R3 × R3))) (x : R3),
      x ∉ polyCellSet (cellOf head) →
      evalConeTriples K₁.n qPos Ψ_cup (head :: tail) x =
        evalConeTriples K₁.n qPos Ψ_cup tail x := by
    rintro ⟨u, b, F⟩ tail x hnx
    dsimp only [evalConeTriples]
    exact if_neg hnx

  
  have hItemGeom : ∀ item ∈ L,
      polyCellSet (cellOf item) =
        convexHull ℝ ({apexOf item.1, item.2.2.1, item.2.2.2.1, item.2.2.2.2} : Set R3) ∧
      IsClosed (polyCellSet (cellOf item)) ∧
      (interior (polyCellSet (cellOf item))).Nonempty ∧
      surfTriHull item.2.2 ⊆ polyCellSet (cellOf item) ∧
      surfTriHull item.2.2 ⊆ dualCup3D qPos dTris item.1 item.2.1 ∧
      polyCellSet (cellOf item) ⊆ dualHalfPrism3D qPos dTris item.1 item.2.1 ∧
      evalItem item (apexOf item.1) = simpBarycenter K₁.n {item.1} ∧
      (∃ A₁ : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), ∀ x : R3, evalItem item x = A₁ x) ∧
      evalItem item '' (polyCellSet (cellOf item)) ⊆
        convexHull ℝ ({simpBarycenter K₁.n {item.1}, Ψ_cup item.1 item.2.1 item.2.2.1,
          Ψ_cup item.1 item.2.1 item.2.2.2.1, Ψ_cup item.1 item.2.1 item.2.2.2.2} :
          Set (Fin K₁.n → ℝ)) ∧
      (∀ x ∈ polyCellSet (cellOf item), x ≠ apexOf item.1 →
        ∃ s ∈ Set.Ioc (0 : ℝ) 1, ∃ y ∈ surfTriHull item.2.2,
          x = (1 - s) • apexOf item.1 + s • y ∧
          evalItem item x =
            (1 - s) • simpBarycenter K₁.n {item.1} + s • Ψ_cup item.1 item.2.1 y) := by
    rintro ⟨u, b, F⟩ hitem
    obtain ⟨hu, hF⟩ := (hMemL (u, b, F)).mp hitem
    have hCup_ub := hCup u hu b
    have hCup_cov := hCup_ub.1
    have hDet : 0 < tetDet (tetOf (u, b, F)) := hCup_ub.2.1 F hF
    obtain ⟨_, hHull, hClosed, hIntNe, hCone_all⟩ :=
      tet_cell_hull_and_bary_cone_affine (tetOf (u, b, F)) hDet
    obtain ⟨hApexEval, hAff, hImgSub, hRay_imp⟩ :=
      hCone_all K₁.n u F (Ψ_cup u b) rfl
    have hSurf_cell : surfTriHull F ⊆ polyCellSet (cellOf (u, b, F)) := by
      rw [hHull]
      exact convexHull_mono (by
        intro z hz
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto)
    have hSurf_cup : surfTriHull F ⊆ dualCup3D qPos dTris u b := by
      rw [hCup_cov]
      exact Set.subset_biUnion_of_mem hF
    have hCell_prism : polyCellSet (cellOf (u, b, F)) ⊆ dualHalfPrism3D qPos dTris u b := by
      intro x hx
      rw [hHull] at hx
      rw [(hCupRay u hu b).1 (cupTris u b) hCup_cov]
      exact Set.mem_iUnion₂.mpr ⟨F, hF, hx⟩
    exact ⟨hHull, hClosed, hIntNe, hSurf_cell, hSurf_cup, hCell_prism,
      hApexEval, hAff, hImgSub, hRay_imp (hCup_ub.2.2.2.2.2.1 F hF).1⟩

  have hBiUnion_cons : ∀ {α β : Type} (a : α) (l : List α) (f : α → Set β),
      (⋃ x ∈ a :: l, f x) = f a ∪ (⋃ x ∈ l, f x) := by
    intro α β a l f
    ext y
    simp only [List.mem_cons, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨x, rfl | hx, hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨x, hx, hy⟩
    · rintro (hy | ⟨x, hx, hy⟩)
      · exact ⟨a, Or.inl rfl, hy⟩
      · exact ⟨x, Or.inr hx, hy⟩

  
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {C₁ C₂ : List PolyCell3},
      IsPolyCellPartition X₁ C₁ →
      IsPolyCellPartition X₂ C₂ →
      (∀ H₁ ∈ C₁, ∀ H₂ ∈ C₂,
        Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      IsPolyCellPartition (X₁ ∪ X₂) (C₁ ++ C₂) := by
    intro X₁ X₂ C₁ C₂ hP₁ hP₂ hCross
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      have hSubLt : ∀ (k : Fin (C₁ ++ C₂).length),
          ¬ k.val < C₁.length → k.val - C₁.length < C₂.length := by
        intro k hnk
        have h1 : k.val < (C₁ ++ C₂).length := k.isLt
        have h2 : (C₁ ++ C₂).length = C₁.length + C₂.length := List.length_append
        omega
      have hGetLeft : ∀ (k : Fin (C₁ ++ C₂).length) (hk : k.val < C₁.length),
          (C₁ ++ C₂)[k] = C₁[k.val]'hk := by
        intro k hk
        change (C₁ ++ C₂)[k.val]'k.isLt = C₁[k.val]'hk
        exact List.getElem_append_left hk
      have hGetRight : ∀ (k : Fin (C₁ ++ C₂).length) (hnk : ¬ k.val < C₁.length),
          (C₁ ++ C₂)[k] = C₂[k.val - C₁.length]'(hSubLt k hnk) := by
        intro k hnk
        change (C₁ ++ C₂)[k.val]'k.isLt = _
        exact List.getElem_append_right (Nat.le_of_not_lt hnk)
      by_cases hi : i.val < C₁.length <;> by_cases hj : j.val < C₁.length
      · rw [hGetLeft i hi, hGetLeft j hj]
        have hij' : (⟨i.val, hi⟩ : Fin C₁.length) ≠ ⟨j.val, hj⟩ :=
          fun hEq => hij (Fin.ext (Fin.mk.inj hEq))
        exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij'
      · rw [hGetLeft i hi, hGetRight j hj]
        exact hCross _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [hGetRight i hi, hGetLeft j hj]
        exact (hCross _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
      · rw [hGetRight i hi, hGetRight j hj]
        let i₂ : Fin C₂.length := ⟨i.val - C₁.length, hSubLt i hi⟩
        let j₂ : Fin C₂.length := ⟨j.val - C₁.length, hSubLt j hj⟩
        have hij₂ : i₂ ≠ j₂ := by
          intro hEq
          have hval : i.val - C₁.length = j.val - C₁.length := Fin.mk.inj hEq
          apply hij; apply Fin.ext; omega
        exact hP₂.2.1 i₂ j₂ hij₂
    · rw [hP₁.2.2, hP₂.2.2]
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  
  let triples_ub : Fin K₁.n → Bool → List (Fin K₁.n × Bool × (R3 × R3 × R3)) :=
    fun u b => (cupTris u b).map (fun F => (u, b, F))
  have hPart_ub : ∀ u ∈ DVerts, ∀ b : Bool,
      IsPolyCellPartition (dualHalfPrism3D qPos dTris u b) ((triples_ub u b).map cellOf) := by
    intro u hu b
    have hCup_ub := hCup u hu b
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨item, hitem_ub, rfl⟩
      rcases List.mem_map.mp hitem_ub with ⟨F, hF, rfl⟩
      exact (hItemGeom (u, b, F) ((hMemL (u, b, F)).mpr ⟨hu, hF⟩)).2.2.1
    · intro i j hij
      have hi_len : i.val < (cupTris u b).length := by
        simpa [triples_ub, List.length_map] using i.isLt
      have hj_len : j.val < (cupTris u b).length := by
        simpa [triples_ub, List.length_map] using j.isLt
      have hGet_i : ((triples_ub u b).map cellOf)[i] =
          tetCell (apexOf u, ((cupTris u b)[i.val]'hi_len).1,
            ((cupTris u b)[i.val]'hi_len).2.1, ((cupTris u b)[i.val]'hi_len).2.2) := by
        change ((triples_ub u b).map cellOf)[i.val]'i.isLt = _
        simp [triples_ub, cellOf, tetOf]
      have hGet_j : ((triples_ub u b).map cellOf)[j] =
          tetCell (apexOf u, ((cupTris u b)[j.val]'hj_len).1,
            ((cupTris u b)[j.val]'hj_len).2.1, ((cupTris u b)[j.val]'hj_len).2.2) := by
        change ((triples_ub u b).map cellOf)[j.val]'j.isLt = _
        simp [triples_ub, cellOf, tetOf]
      rw [hGet_i, hGet_j]
      have hij' : (⟨i.val, hi_len⟩ : Fin (cupTris u b).length) ≠ ⟨j.val, hj_len⟩ :=
        fun hEq => hij (Fin.ext (Fin.mk.inj hEq))
      exact hCup_ub.2.2.1 ⟨i.val, hi_len⟩ ⟨j.val, hj_len⟩ hij'
    · rw [(hCupRay u hu b).1 (cupTris u b) hCup_ub.1]
      ext x
      simp only [triples_ub, List.map_map, List.mem_map, Set.mem_iUnion, exists_prop,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨F, hF, hx⟩
        refine ⟨cellOf (u, b, F), ⟨F, hF, rfl⟩, ?_⟩
        rwa [(hItemGeom (u, b, F) ((hMemL (u, b, F)).mpr ⟨hu, hF⟩)).1]
      · rintro ⟨_, ⟨F, hF, rfl⟩, hx⟩
        refine ⟨F, hF, ?_⟩
        rwa [← (hItemGeom (u, b, F) ((hMemL (u, b, F)).mpr ⟨hu, hF⟩)).1]

  
  let triples_u : Fin K₁.n → List (Fin K₁.n × Bool × (R3 × R3 × R3)) :=
    fun u => [true, false].flatMap (fun b => triples_ub u b)
  let prism_u : Fin K₁.n → Set R3 :=
    fun u => dualHalfPrism3D qPos dTris u true ∪ dualHalfPrism3D qPos dTris u false
  have hTriples_u_eq : ∀ u : Fin K₁.n, triples_u u = triples_ub u true ++ triples_ub u false := by
    intro u; simp [triples_u]
  have hPart_u : ∀ u ∈ DVerts, IsPolyCellPartition (prism_u u) ((triples_u u).map cellOf) := by
    intro u hu
    rw [hTriples_u_eq u, List.map_append]
    refine hAppendPart (hPart_ub u hu true) (hPart_ub u hu false) ?_
    intro H₁ hH₁ H₂ hH₂
    rcases List.mem_map.mp hH₁ with ⟨_, h1, rfl⟩
    rcases List.mem_map.mp h1 with ⟨F₁, hF₁, rfl⟩
    rcases List.mem_map.mp hH₂ with ⟨_, h2, rfl⟩
    rcases List.mem_map.mp h2 with ⟨F₂, hF₂, rfl⟩
    have hSub₁ := (hItemGeom (u, true, F₁) ((hMemL (u, true, F₁)).mpr ⟨hu, hF₁⟩)).2.2.2.2.2.1
    have hSub₂ := (hItemGeom (u, false, F₂) ((hMemL (u, false, F₂)).mpr ⟨hu, hF₂⟩)).2.2.2.2.2.1
    have hTF_ne : (u, true) ≠ (u, false) := fun h => Bool.noConfusion (Prod.mk.inj h).2
    exact (hPrismDisj u hu u hu true false hTF_ne).mono
      (interior_mono hSub₁) (interior_mono hSub₂)

  
  have hPart_list : ∀ (us : List (Fin K₁.n)),
      us.Nodup → (∀ u ∈ us, u ∈ DVerts) →
      IsPolyCellPartition (⋃ u ∈ us, prism_u u) ((us.flatMap triples_u).map cellOf) := by
    intro us
    induction us with
    | nil =>
      intro _ _
      simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, List.flatMap_nil,
        List.map_nil]
      refine ⟨fun _ h => False.elim (List.not_mem_nil h),
        fun i => False.elim (Nat.not_lt_zero i.val i.isLt), ?_⟩
      ext x; simp
    | cons u rest ih =>
      intro hnd hsub
      obtain ⟨hu_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
      have hu : u ∈ DVerts := hsub u List.mem_cons_self
      have hsub_rest : ∀ v ∈ rest, v ∈ DVerts :=
        fun v hv => hsub v (List.mem_cons_of_mem _ hv)
      rw [hBiUnion_cons, List.flatMap_cons, List.map_append]
      refine hAppendPart (hPart_u u hu) (ih hnd_rest hsub_rest) ?_
      intro H₁ hH₁ H₂ hH₂
      rcases List.mem_map.mp hH₁ with ⟨item₁, hitem₁, rfl⟩
      rcases List.mem_flatMap.mp hitem₁ with ⟨b₁, _, hitem₁_b⟩
      rcases List.mem_map.mp hitem₁_b with ⟨F₁, hF₁, rfl⟩
      rcases List.mem_map.mp hH₂ with ⟨item₂, hitem₂, rfl⟩
      rcases List.mem_flatMap.mp hitem₂ with ⟨v, hv_rest, hitem₂_v⟩
      rcases List.mem_flatMap.mp hitem₂_v with ⟨b₂, _, hitem₂_b⟩
      rcases List.mem_map.mp hitem₂_b with ⟨F₂, hF₂, rfl⟩
      have hv : v ∈ DVerts := hsub_rest v hv_rest
      have huv_ne : u ≠ v := fun hEq => hu_not_mem (hEq ▸ hv_rest)
      have hPair_ne : (u, b₁) ≠ (v, b₂) := fun hEq => huv_ne (congrArg Prod.fst hEq)
      have hSub₁ := (hItemGeom (u, b₁, F₁) ((hMemL (u, b₁, F₁)).mpr ⟨hu, hF₁⟩)).2.2.2.2.2.1
      have hSub₂ := (hItemGeom (v, b₂, F₂) ((hMemL (v, b₂, F₂)).mpr ⟨hv, hF₂⟩)).2.2.2.2.2.1
      exact (hPrismDisj u hu v hv b₁ b₂ hPair_ne).mono
        (interior_mono hSub₁) (interior_mono hSub₂)

  have hUnion_uList : (⋃ u ∈ uList, prism_u u) = closedCube3 1 := by
    rw [hCubeCover]
    ext x
    simp only [Set.mem_iUnion, huList_mem, prism_u]
  have hPart : IsPolyCellPartition (closedCube3 1) cells := by
    rw [← hUnion_uList, hCells_eq]
    exact hPart_list uList huList_nodup (fun u hu => (huList_mem u).mp hu)

  have hCube_mem_L : ∀ x ∈ closedCube3 1, ∃ item ∈ L, x ∈ polyCellSet (cellOf item) := by
    intro x hx
    have hx' : x ∈ {z : R3 | ∃ H ∈ cells, z ∈ polyCellSet H} := hPart.2.2 ▸ hx
    rcases hx' with ⟨_, hH, hxH⟩
    rw [hCells_eq] at hH
    rcases List.mem_map.mp hH with ⟨item, hitem, rfl⟩
    exact ⟨item, hitem, hxH⟩

  
  have hEquat : ∀ item ∈ L, ∀ x ∈ polyCellSet (cellOf item),
      x 2 = 0 → evalItem item x = g₁ (x 0, x 1) := by
    rintro ⟨u, b, F⟩ hitem x hx hx2
    obtain ⟨hu, hF⟩ := (hMemL (u, b, F)).mp hitem
    have hIG := hItemGeom (u, b, F) hitem
    have hx_prism : x ∈ dualHalfPrism3D qPos dTris u b := hIG.2.2.2.2.2.1 hx
    let p : ℝ × ℝ := (x 0, x 1)
    have hp_star : p ∈ dualStar2D qPos dTris u := hx_prism.1
    have hx_mk : BraidClosure.mkR3 p.1 p.2 0 = x := by
      dsimp only [p]
      rw [← hx2]
      exact hR3_eta x
    by_cases hp_eq : p = qPos u
    · have hx_apex : x = apexOf u := by
        rw [← hx_mk, hp_eq]
      calc evalItem (u, b, F) x
          = evalItem (u, b, F) (apexOf u) := by rw [hx_apex]
        _ = simpBarycenter K₁.n {u} := hIG.2.2.2.2.2.2.1
        _ = g₁ (qPos u) := ((hStarProps u hu).2.2.2.2).symm
        _ = g₁ (x 0, x 1) := by rw [← hp_eq]
    · have hx_ne_apex : x ≠ apexOf u := by
        intro hEq
        apply hp_eq
        dsimp only [p]
        rw [hEq]
        exact Prod.ext (hMkR3_0 (qPos u).1 (qPos u).2 0) (hMkR3_1 (qPos u).1 (qPos u).2 0)
      obtain ⟨s, hs, y, hy_F, hx_s, heval_s⟩ := hIG.2.2.2.2.2.2.2.2.2 x hx hx_ne_apex
      have hy_cup : y ∈ dualCup3D qPos dTris u b := hIG.2.2.2.2.1 hy_F
      obtain ⟨r, hr, q, hq_gam, hx_r, hq_cup, hg_r⟩ :=
        (hCupRay u hu b).2.2 p hp_star hp_eq
      have hRay_eq : (1 - s) • apexOf u + s • y =
          (1 - r) • apexOf u + r • BraidClosure.mkR3 q.1 q.2 0 := by
        rw [← hx_s, ← hx_r, hx_mk]
      obtain ⟨hsr, hyq⟩ :=
        (hCupRay u hu b).2.1 s hs r hr y hy_cup (BraidClosure.mkR3 q.1 q.2 0) hq_cup hRay_eq
      rw [heval_s, hsr, hyq, (hCup u hu b).2.2.2.2.2.2.1 q hq_gam, hg_r]

  
  have hSeamAgree : ∀ item₁ ∈ L, ∀ item₂ ∈ L,
      ∀ x ∈ polyCellSet (cellOf item₁) ∩ polyCellSet (cellOf item₂),
      evalItem item₁ x = evalItem item₂ x := by
    rintro ⟨u₁, b₁, F₁⟩ hitem₁ ⟨u₂, b₂, F₂⟩ hitem₂ x ⟨hx₁, hx₂⟩
    obtain ⟨hu₁, hF₁⟩ := (hMemL (u₁, b₁, F₁)).mp hitem₁
    obtain ⟨hu₂, hF₂⟩ := (hMemL (u₂, b₂, F₂)).mp hitem₂
    have hIG₁ := hItemGeom (u₁, b₁, F₁) hitem₁
    have hIG₂ := hItemGeom (u₂, b₂, F₂) hitem₂
    have hx_p₁ : x ∈ dualHalfPrism3D qPos dTris u₁ b₁ := hIG₁.2.2.2.2.2.1 hx₁
    have hx_p₂ : x ∈ dualHalfPrism3D qPos dTris u₂ b₂ := hIG₂.2.2.2.2.2.1 hx₂
    by_cases hb : b₁ = b₂
    · subst hb
      by_cases hu : u₁ = u₂
      · subst hu
        by_cases hx_ap : x = apexOf u₁
        · rw [hx_ap, hIG₁.2.2.2.2.2.2.1, hIG₂.2.2.2.2.2.2.1]
        · obtain ⟨s₁, hs₁, y₁, hy₁_F, hx_s₁, heval₁⟩ :=
            hIG₁.2.2.2.2.2.2.2.2.2 x hx₁ hx_ap
          obtain ⟨s₂, hs₂, y₂, hy₂_F, hx_s₂, heval₂⟩ :=
            hIG₂.2.2.2.2.2.2.2.2.2 x hx₂ hx_ap
          have hy₁_cup : y₁ ∈ dualCup3D qPos dTris u₁ b₁ := hIG₁.2.2.2.2.1 hy₁_F
          have hy₂_cup : y₂ ∈ dualCup3D qPos dTris u₁ b₁ := hIG₂.2.2.2.2.1 hy₂_F
          obtain ⟨hs_eq, hy_eq⟩ := (hCupRay u₁ hu₁ b₁).2.1 s₁ hs₁ s₂ hs₂ y₁ hy₁_cup y₂ hy₂_cup
            (hx_s₁.symm.trans hx_s₂)
          rw [heval₁, heval₂, hs_eq, hy_eq]
      · have hp_inter : (x 0, x 1) ∈ dualStar2D qPos dTris u₁ ∩ dualStar2D qPos dTris u₂ :=
          ⟨hx_p₁.1, hx_p₂.1⟩
        rw [hStarSeam u₁ hu₁ u₂ hu₂ hu] at hp_inter
        obtain ⟨hp_gam₁, hp_gam₂⟩ := hp_inter
        have hx_cup₁ : x ∈ dualCup3D qPos dTris u₁ b₁ := Or.inr ⟨hp_gam₁, hx_p₁.2⟩
        have hx_cup₂ : x ∈ dualCup3D qPos dTris u₂ b₁ := Or.inr ⟨hp_gam₂, hx_p₂.2⟩
        have hx_ne₁ : x ≠ apexOf u₁ := by
          intro hEq
          have hp_eq : (x 0, x 1) = qPos u₁ := by
            rw [hEq]
            exact Prod.ext (hMkR3_0 (qPos u₁).1 (qPos u₁).2 0) (hMkR3_1 (qPos u₁).1 (qPos u₁).2 0)
          rw [hp_eq] at hp_gam₁
          exact (hStarProps u₁ hu₁).2.1 hp_gam₁
        have hx_ne₂ : x ≠ apexOf u₂ := by
          intro hEq
          have hp_eq : (x 0, x 1) = qPos u₂ := by
            rw [hEq]
            exact Prod.ext (hMkR3_0 (qPos u₂).1 (qPos u₂).2 0) (hMkR3_1 (qPos u₂).1 (qPos u₂).2 0)
          rw [hp_eq] at hp_gam₂
          exact (hStarProps u₂ hu₂).2.1 hp_gam₂
        have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
        obtain ⟨s₁, hs₁, y₁, hy₁_F, hx_s₁, heval₁⟩ :=
          hIG₁.2.2.2.2.2.2.2.2.2 x hx₁ hx_ne₁
        have hy₁_cup : y₁ ∈ dualCup3D qPos dTris u₁ b₁ := hIG₁.2.2.2.2.1 hy₁_F
        have hRay₁ : (1 - s₁) • apexOf u₁ + s₁ • y₁ = (1 - (1 : ℝ)) • apexOf u₁ + (1 : ℝ) • x := by
          rw [← hx_s₁, sub_self, zero_smul, zero_add, one_smul]
        obtain ⟨hs₁_one, hy₁_x⟩ :=
          (hCupRay u₁ hu₁ b₁).2.1 s₁ hs₁ 1 h1_Ioc y₁ hy₁_cup x hx_cup₁ hRay₁
        obtain ⟨s₂, hs₂, y₂, hy₂_F, hx_s₂, heval₂⟩ :=
          hIG₂.2.2.2.2.2.2.2.2.2 x hx₂ hx_ne₂
        have hy₂_cup : y₂ ∈ dualCup3D qPos dTris u₂ b₁ := hIG₂.2.2.2.2.1 hy₂_F
        have hRay₂ : (1 - s₂) • apexOf u₂ + s₂ • y₂ = (1 - (1 : ℝ)) • apexOf u₂ + (1 : ℝ) • x := by
          rw [← hx_s₂, sub_self, zero_smul, zero_add, one_smul]
        obtain ⟨hs₂_one, hy₂_x⟩ :=
          (hCupRay u₂ hu₂ b₁).2.1 s₂ hs₂ 1 h1_Ioc y₂ hy₂_cup x hx_cup₂ hRay₂
        rw [heval₁, hs₁_one, hy₁_x, sub_self, zero_smul, zero_add, one_smul,
            heval₂, hs₂_one, hy₂_x, sub_self, zero_smul, zero_add, one_smul]
        exact ((hCup u₁ hu₁ b₁).2.2.2.2.2.2.2.2.1 u₂ hu₂ (Ne.symm hu)).2 x ⟨hx_cup₁, hx_cup₂⟩
    · have hx2_zero : x 2 = 0 := by
        have h1 := hx_p₁.2
        have h2 := hx_p₂.2
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · simp only [↓reduceIte, Bool.false_eq_true] at h1 h2; linarith
        · simp only [↓reduceIte, Bool.false_eq_true] at h1 h2; linarith
        · exact absurd rfl hb
      rw [hEquat (u₁, b₁, F₁) hitem₁ x hx₁ hx2_zero,
          hEquat (u₂, b₂, F₂) hitem₂ x hx₂ hx2_zero]

  
  have hPasteList : ∀ (M : List (Fin K₁.n × Bool × (R3 × R3 × R3))),
      (∀ item ∈ M, item ∈ L) →
      IsClosed (⋃ item ∈ M, polyCellSet (cellOf item)) ∧
      (∀ item ∈ M,
        Set.EqOn (evalConeTriples K₁.n qPos Ψ_cup M) (evalItem item) (polyCellSet (cellOf item))) ∧
      ContinuousOn (evalConeTriples K₁.n qPos Ψ_cup M) (⋃ item ∈ M, polyCellSet (cellOf item)) := by
    intro M
    induction M with
    | nil =>
      intro _
      simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty]
      exact ⟨isClosed_empty, fun _ h => False.elim h, continuousOn_empty _⟩
    | cons head tail ih =>
      intro hSub
      have hHeadL : head ∈ L := hSub head List.mem_cons_self
      have hTailSub : ∀ item ∈ tail, item ∈ L :=
        fun item h => hSub item (List.mem_cons_of_mem _ h)
      obtain ⟨hCl_tail, hEq_tail, hCont_tail⟩ := ih hTailSub
      have hIG_head := hItemGeom head hHeadL
      have hCl_head : IsClosed (polyCellSet (cellOf head)) := hIG_head.2.1
      have hEq_cons : ∀ item ∈ head :: tail,
          Set.EqOn (evalConeTriples K₁.n qPos Ψ_cup (head :: tail))
            (evalItem item) (polyCellSet (cellOf item)) := by
        intro item hitem x hx
        rcases List.mem_cons.mp hitem with rfl | hitem_tail
        · exact hEval_pos item tail x hx
        · by_cases hx_head : x ∈ polyCellSet (cellOf head)
          · rw [hEval_pos head tail x hx_head]
            exact hSeamAgree head hHeadL item (hTailSub item hitem_tail) x ⟨hx_head, hx⟩
          · rw [hEval_neg head tail x hx_head]
            exact hEq_tail item hitem_tail hx
      rw [hBiUnion_cons]
      refine ⟨hCl_head.union hCl_tail, hEq_cons, ?_⟩
      obtain ⟨A_head, hA_head⟩ := hIG_head.2.2.2.2.2.2.2.1
      have hCont_eval_head : ContinuousOn (evalItem head) (polyCellSet (cellOf head)) := by
        refine A_head.continuous_of_finiteDimensional.continuousOn.congr ?_
        intro x _; exact hA_head x
      have hCont_on_head : ContinuousOn (evalConeTriples K₁.n qPos Ψ_cup (head :: tail))
          (polyCellSet (cellOf head)) :=
        hCont_eval_head.congr (hEq_cons head List.mem_cons_self)
      have hCont_on_tail : ContinuousOn (evalConeTriples K₁.n qPos Ψ_cup (head :: tail))
          (⋃ item ∈ tail, polyCellSet (cellOf item)) := by
        refine hCont_tail.congr ?_
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨item, hitem_tail, hx_item⟩
        rw [hEq_cons item (List.mem_cons_of_mem _ hitem_tail) hx_item,
            hEq_tail item hitem_tail hx_item]
      exact hCont_on_head.union_of_isClosed hCont_on_tail hCl_head hCl_tail

  obtain ⟨_, hEqOn_B₁_raw, hCont_union⟩ := hPasteList L (fun _ h => h)
  have hEqOn_B₁ : ∀ item ∈ L, Set.EqOn B₁ (evalItem item) (polyCellSet (cellOf item)) :=
    hEqOn_B₁_raw
  have hUnion_L : (⋃ item ∈ L, polyCellSet (cellOf item)) = closedCube3 1 := by
    rw [hPart.2.2, hCells_eq]
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_setOf_eq, List.mem_map]
    constructor
    · rintro ⟨item, hitem, hx⟩
      exact ⟨cellOf item, ⟨item, hitem, rfl⟩, hx⟩
    · rintro ⟨_, ⟨item, hitem, rfl⟩, hx⟩
      exact ⟨item, hitem, hx⟩
  have hCont_B₁ : ContinuousOn B₁ (closedCube3 1) := by
    rwa [← hUnion_L]

  
  have hItemSimpStar : ∀ item ∈ L,
      ∃ t₁ ∈ K₁.tets,
        item.1 ∈ tetFinset t₁ ∧
        B₁ '' (polyCellSet (cellOf item)) ⊆
          simplexCarrier K₁.n (tetFinset t₁) ∩ zhDualStarCarrier3D K₁ item.1 := by
    rintro ⟨u, b, F⟩ hitem
    obtain ⟨hu, hF⟩ := (hMemL (u, b, F)).mp hitem
    have hIG := hItemGeom (u, b, F) hitem
    obtain ⟨s₁, s₂, t₁, ht₁, hs₁, hs₂, hs₃, hΨ_sub⟩ :=
      (hCup u hu b).2.2.2.2.2.1 F hF |>.2
    obtain ⟨hu_in_t₁, hHull_sub, _, _⟩ := hLinkFlag u s₁ s₂ t₁ ht₁ hs₁ hs₂ hs₃
    refine ⟨t₁, ht₁, hu_in_t₁, ?_⟩
    rw [(hEqOn_B₁ (u, b, F) hitem).image_eq]
    refine Set.Subset.trans hIG.2.2.2.2.2.2.2.2.1 (Set.Subset.trans ?_ hHull_sub)
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    have hLink_mono : convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆
        convexHull ℝ ({simpBarycenter K₁.n {u}, simpBarycenter K₁.n s₁,
          simpBarycenter K₁.n s₂, simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) :=
      convexHull_mono (by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto)
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact hLink_mono (hΨ_sub (Set.mem_image_of_mem _
        (subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts]))))
    · exact hLink_mono (hΨ_sub (Set.mem_image_of_mem _
        (subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts]))))
    · exact hLink_mono (hΨ_sub (Set.mem_image_of_mem _
        (subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts]))))

  have hConeRep : ∀ item ∈ L, ∀ x ∈ polyCellSet (cellOf item),
      (Finset.univ.erase item.1).Nonempty ∧
      B₁ x ∈ zhDualStarCarrier3D K₁ item.1 ∧
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ zhDualStarCarrier3D K₁ item.1,
        B₁ x = (1 - s) • simpBarycenter K₁.n {item.1} + s • z ∧
        (∀ h_ne : (Finset.univ.erase item.1).Nonempty,
          (1 - B₁ x item.1) + (Finset.univ.erase item.1).sup' h_ne (B₁ x) = s) ∧
        (s = 0 ↔ x = apexOf item.1) ∧
        (0 < s → ∃ y ∈ surfTriHull item.2.2,
          x = (1 - s) • apexOf item.1 + s • y ∧
          z = Ψ_cup item.1 item.2.1 y ∧
          (B₁ x ∈ K₁.bdryCarrier ↔ Ψ_cup item.1 item.2.1 y ∈ K₁.bdryCarrier)) := by
    rintro ⟨u, b, F⟩ hitem x hx
    obtain ⟨hu, hF⟩ := (hMemL (u, b, F)).mp hitem
    have hIG := hItemGeom (u, b, F) hitem
    obtain ⟨_, _, _, hBx_sub⟩ := hItemSimpStar (u, b, F) hitem
    have hBx_star : B₁ x ∈ zhDualStarCarrier3D K₁ u :=
      (hBx_sub (Set.mem_image_of_mem _ hx)).2
    obtain ⟨s₁, s₂, t₁, ht₁, hs₁, hs₂, hs₃, hΨ_sub⟩ :=
      (hCup u hu b).2.2.2.2.2.1 F hF |>.2
    obtain ⟨_, hHull_sub, hEraseNe, hFlagInv⟩ := hLinkFlag u s₁ s₂ t₁ ht₁ hs₁ hs₂ hs₃
    have hLink_star : convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆
        zhDualStarCarrier3D K₁ u := by
      intro w hw
      exact (hHull_sub (convexHull_mono (by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        tauto) hw)).2
    refine ⟨hEraseNe, hBx_star, ?_⟩
    by_cases hx_ap : x = apexOf u
    · let z₀ : Fin K₁.n → ℝ := simpBarycenter K₁.n s₁
      have hz₀_link : z₀ ∈ convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) :=
        subset_convexHull ℝ _ (by simp [z₀])
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hBx_eq : B₁ x = (1 - (0 : ℝ)) • simpBarycenter K₁.n {u} + (0 : ℝ) • z₀ := by
        rw [hEqOn_B₁ (u, b, F) hitem hx, hx_ap, hIG.2.2.2.2.2.2.1,
            sub_zero, one_smul, zero_smul, add_zero]
      have hInv0 := (hFlagInv z₀ hz₀_link 0 h0_Icc).1
      refine ⟨0, h0_Icc, z₀, hLink_star hz₀_link, hBx_eq, ?_, iff_of_true rfl hx_ap,
        fun hlt => absurd hlt (lt_irrefl 0)⟩
      intro h_ne
      rw [hBx_eq]
      exact hInv0 h_ne
    · obtain ⟨s, hs_Ioc, y, hy_F, hx_ray, heval_ray⟩ :=
        hIG.2.2.2.2.2.2.2.2.2 x hx hx_ap
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs_Ioc.1, hs_Ioc.2⟩
      let z : Fin K₁.n → ℝ := Ψ_cup u b y
      have hz_link : z ∈ convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) :=
        hΨ_sub (Set.mem_image_of_mem _ hy_F)
      have hBx_eq : B₁ x = (1 - s) • simpBarycenter K₁.n {u} + s • z := by
        rw [hEqOn_B₁ (u, b, F) hitem hx, heval_ray]
      obtain ⟨hInv_s, hBdry_s⟩ := hFlagInv z hz_link s hs_Icc
      refine ⟨s, hs_Icc, z, hLink_star hz_link, hBx_eq, ?_,
        iff_of_false (ne_of_gt hs_Ioc.1) hx_ap, ?_⟩
      · intro h_ne
        rw [hBx_eq]
        exact hInv_s h_ne
      · intro _
        refine ⟨y, hy_F, hx_ray, rfl, ?_⟩
        rw [hBx_eq]
        exact hBdry_s hs_Ioc.1

  
  have hInjSameU : ∀ (u : Fin K₁.n) (b₁ b₂ : Bool) (F₁ F₂ : R3 × R3 × R3),
      (u, b₁, F₁) ∈ L → (u, b₂, F₂) ∈ L →
      ∀ x₁ ∈ polyCellSet (cellOf (u, b₁, F₁)),
      ∀ x₂ ∈ polyCellSet (cellOf (u, b₂, F₂)),
      B₁ x₁ = B₁ x₂ → x₁ = x₂ := by
    intro u b₁ b₂ F₁ F₂ hitem₁ hitem₂ x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨hu, _⟩ := (hMemL (u, b₁, F₁)).mp hitem₁
    obtain ⟨hEraseNe, _, s₁, hs₁_Icc, z₁, _, hBx₁, hInv₁, hs₁_zero, hPos₁⟩ :=
      hConeRep (u, b₁, F₁) hitem₁ x₁ hx₁
    obtain ⟨_, _, s₂, hs₂_Icc, z₂, _, hBx₂, hInv₂, hs₂_zero, hPos₂⟩ :=
      hConeRep (u, b₂, F₂) hitem₂ x₂ hx₂
    have hs_eq : s₁ = s₂ := by
      rw [← hInv₁ hEraseNe, ← hInv₂ hEraseNe, hEq]
    rcases eq_or_lt_of_le hs₁_Icc.1 with hs₁_0 | hs₁_pos
    · have hs₁_0' : s₁ = 0 := hs₁_0.symm
      have hs₂_0' : s₂ = 0 := hs_eq.symm.trans hs₁_0'
      rw [hs₁_zero.mp hs₁_0', hs₂_zero.mp hs₂_0']
    · have hs₂_pos : 0 < s₂ := hs_eq ▸ hs₁_pos
      obtain ⟨y₁, hy₁_F, hx₁_ray, hz₁_eq, _⟩ := hPos₁ hs₁_pos
      obtain ⟨y₂, hy₂_F, hx₂_ray, hz₂_eq, _⟩ := hPos₂ hs₂_pos
      have hy₁_cup : y₁ ∈ dualCup3D qPos dTris u b₁ :=
        (hItemGeom (u, b₁, F₁) hitem₁).2.2.2.2.1 hy₁_F
      have hy₂_cup : y₂ ∈ dualCup3D qPos dTris u b₂ :=
        (hItemGeom (u, b₂, F₂) hitem₂).2.2.2.2.1 hy₂_F
      have hComb_eq : (1 - s₁) • simpBarycenter K₁.n {u} + s₁ • z₁ =
          (1 - s₁) • simpBarycenter K₁.n {u} + s₁ • z₂ := by
        calc (1 - s₁) • simpBarycenter K₁.n {u} + s₁ • z₁
            = B₁ x₁ := hBx₁.symm
          _ = B₁ x₂ := hEq
          _ = (1 - s₂) • simpBarycenter K₁.n {u} + s₂ • z₂ := hBx₂
          _ = (1 - s₁) • simpBarycenter K₁.n {u} + s₁ • z₂ := by rw [hs_eq]
      have hz_eq : z₁ = z₂ :=
        smul_right_injective _ (ne_of_gt hs₁_pos) (add_left_cancel hComb_eq)
      have hΨ_eq : Ψ_cup u b₁ y₁ = Ψ_cup u b₂ y₂ := by
        rwa [← hz₁_eq, ← hz₂_eq]
      have hy_eq : y₁ = y₂ := by
        by_cases hb : b₁ = b₂
        · subst hb
          exact (hCup u hu b₁).2.2.2.2.1 hy₁_cup hy₂_cup hΨ_eq
        · cases b₁ <;> cases b₂
          · exact absurd rfl hb
          · obtain ⟨_, hy₁_z⟩ :=
              (hCup u hu true).2.2.2.2.2.2.2.1 y₂ hy₂_cup y₁ hy₁_cup hΨ_eq.symm
            have hp₁_gam : (y₁ 0, y₁ 1) ∈ dualGammaInt2D qPos dTris u := by
              rcases hy₁_cup with ⟨_, hbad⟩ | ⟨hgam, _⟩
              · simp only [Bool.false_eq_true, ↓reduceIte] at hbad; linarith
              · exact hgam
            have hy₁_mk : BraidClosure.mkR3 (y₁ 0) (y₁ 1) 0 = y₁ := by
              rw [← hy₁_z]; exact hR3_eta y₁
            have hy₁_true : y₁ ∈ dualCup3D qPos dTris u true :=
              Or.inr ⟨hp₁_gam, by simp [hy₁_z]⟩
            have hΨ_y₁ : Ψ_cup u false y₁ = Ψ_cup u true y₁ := by
              rw [← hy₁_mk,
                  (hCup u hu false).2.2.2.2.2.2.1 (y₁ 0, y₁ 1) hp₁_gam,
                  (hCup u hu true).2.2.2.2.2.2.1 (y₁ 0, y₁ 1) hp₁_gam]
            exact (hCup u hu true).2.2.2.2.1 hy₁_true hy₂_cup (hΨ_y₁.symm.trans hΨ_eq)
          · obtain ⟨_, hy₂_z⟩ :=
              (hCup u hu true).2.2.2.2.2.2.2.1 y₁ hy₁_cup y₂ hy₂_cup hΨ_eq
            have hp₂_gam : (y₂ 0, y₂ 1) ∈ dualGammaInt2D qPos dTris u := by
              rcases hy₂_cup with ⟨_, hbad⟩ | ⟨hgam, _⟩
              · simp only [Bool.false_eq_true, ↓reduceIte] at hbad; linarith
              · exact hgam
            have hy₂_mk : BraidClosure.mkR3 (y₂ 0) (y₂ 1) 0 = y₂ := by
              rw [← hy₂_z]; exact hR3_eta y₂
            have hy₂_true : y₂ ∈ dualCup3D qPos dTris u true :=
              Or.inr ⟨hp₂_gam, by simp [hy₂_z]⟩
            have hΨ_y₂ : Ψ_cup u false y₂ = Ψ_cup u true y₂ := by
              rw [← hy₂_mk,
                  (hCup u hu false).2.2.2.2.2.2.1 (y₂ 0, y₂ 1) hp₂_gam,
                  (hCup u hu true).2.2.2.2.2.2.1 (y₂ 0, y₂ 1) hp₂_gam]
            exact (hCup u hu true).2.2.2.2.1 hy₁_cup hy₂_true (hΨ_eq.trans hΨ_y₂)
          · exact absurd rfl hb
      rw [hx₁_ray, hx₂_ray, hs_eq, hy_eq]

  
  refine ⟨cells, B₁, hCont_B₁, ?_, ?_, hPart, ?_, ?_, ?_, ?_⟩
  · 
    intro x₁ hx₁_cube x₂ hx₂_cube hEq
    obtain ⟨⟨u₁, b₁, F₁⟩, hitem₁, hx₁⟩ := hCube_mem_L x₁ hx₁_cube
    obtain ⟨⟨u₂, b₂, F₂⟩, hitem₂, hx₂⟩ := hCube_mem_L x₂ hx₂_cube
    by_cases hu : u₁ = u₂
    · subst hu
      exact hInjSameU u₁ b₁ b₂ F₁ F₂ hitem₁ hitem₂ x₁ hx₁ x₂ hx₂ hEq
    · obtain ⟨hu₁, _⟩ := (hMemL (u₁, b₁, F₁)).mp hitem₁
      obtain ⟨hu₂, _⟩ := (hMemL (u₂, b₂, F₂)).mp hitem₂
      obtain ⟨_, _, s₁, hs₁_Icc, z₁, hz₁_star, hBx₁, _, _, hPos₁⟩ :=
        hConeRep (u₁, b₁, F₁) hitem₁ x₁ hx₁
      obtain ⟨_, hBx₂_star, _⟩ := hConeRep (u₂, b₂, F₂) hitem₂ x₂ hx₂
      have hComb_u₂ : (1 - s₁) • simpBarycenter K₁.n {u₁} + s₁ • z₁ ∈
          zhDualStarCarrier3D K₁ u₂ := by
        rw [← hBx₁, hEq]
        exact hBx₂_star
      obtain ⟨hs₁_one, hz₁_u₂⟩ :=
        hCrossSeam u₁ u₂ s₁ z₁ (Ne.symm hu) hs₁_Icc hz₁_star hComb_u₂
      obtain ⟨y₁, hy₁_F, hx₁_ray, hz₁_eq, _⟩ := hPos₁ (hs₁_one ▸ zero_lt_one)
      have hx₁_eq_y₁ : x₁ = y₁ := by
        rw [hx₁_ray, hs₁_one, sub_self, zero_smul, zero_add, one_smul]
      have hx₁_cup₁ : x₁ ∈ dualCup3D qPos dTris u₁ b₁ := by
        rw [hx₁_eq_y₁]
        exact (hItemGeom (u₁, b₁, F₁) hitem₁).2.2.2.2.1 hy₁_F
      have hΨ_u₂ : Ψ_cup u₁ b₁ x₁ ∈ zhDualStarCarrier3D K₁ u₂ := by
        rwa [hx₁_eq_y₁, ← hz₁_eq]
      have hp_inter : (x₁ 0, x₁ 1) ∈
          dualGammaInt2D qPos dTris u₁ ∩ dualGammaInt2D qPos dTris u₂ :=
        ((hCup u₁ hu₁ b₁).2.2.2.2.2.2.2.2.1 u₂ hu₂ (Ne.symm hu)).1 x₁ hx₁_cup₁ hΨ_u₂
      have hx₁_prism₁ : x₁ ∈ dualHalfPrism3D qPos dTris u₁ b₁ :=
        (hItemGeom (u₁, b₁, F₁) hitem₁).2.2.2.2.2.1 hx₁
      have hx₁_cup₂ : x₁ ∈ dualCup3D qPos dTris u₂ b₁ :=
        Or.inr ⟨hp_inter.2, hx₁_prism₁.2⟩
      rw [(hCup u₂ hu₂ b₁).1] at hx₁_cup₂
      rcases Set.mem_iUnion₂.mp hx₁_cup₂ with ⟨F', hF', hx₁_F'⟩
      have hitem' : (u₂, b₁, F') ∈ L := (hMemL (u₂, b₁, F')).mpr ⟨hu₂, hF'⟩
      have hx₁_cell' : x₁ ∈ polyCellSet (cellOf (u₂, b₁, F')) :=
        (hItemGeom (u₂, b₁, F') hitem').2.2.2.1 hx₁_F'
      exact hInjSameU u₂ b₁ b₂ F' F₂ hitem' hitem₂ x₁ hx₁_cell' x₂ hx₂ hEq
  · 
    intro x hx_cube
    obtain ⟨item, hitem, hx⟩ := hCube_mem_L x hx_cube
    obtain ⟨t₁, ht₁, _, hSub⟩ := hItemSimpStar item hitem
    exact ⟨t₁, ht₁, (hSub (Set.mem_image_of_mem _ hx)).1⟩
  · 
    intro H hH
    rw [hCells_eq] at hH
    rcases List.mem_map.mp hH with ⟨item, hitem, rfl⟩
    obtain ⟨hu, _⟩ := (hMemL item).mp hitem
    obtain ⟨A₁, hA₁⟩ := (hItemGeom item hitem).2.2.2.2.2.2.2.1
    obtain ⟨t₁, ht₁, hu_in_t₁, hSub⟩ := hItemSimpStar item hitem
    refine ⟨⟨A₁, fun x hx => (hEqOn_B₁ item hitem hx).trans (hA₁ x)⟩,
      ⟨item.1, hu, t₁, ht₁, hu_in_t₁, fun w hw => (hSub hw).1⟩⟩
  · 
    intro x hx_cube
    obtain ⟨⟨u, b, F⟩, hitem, hx⟩ := hCube_mem_L x hx_cube
    obtain ⟨hu, _⟩ := (hMemL (u, b, F)).mp hitem
    obtain ⟨_, _, s, hs_Icc, z, _, hBx, _, hs_zero, hPos⟩ :=
      hConeRep (u, b, F) hitem x hx
    rcases eq_or_lt_of_le hs_Icc.1 with hs0 | hs_pos
    · have hs0' : s = 0 := hs0.symm
      have hx_ap : x = apexOf u := hs_zero.mp hs0'
      have hBx_u : B₁ x = simpBarycenter K₁.n {u} := by
        rw [hBx, hs0', sub_zero, one_smul, zero_smul, add_zero]
      have hx0 : x 0 = (qPos u).1 := by rw [hx_ap]; exact hMkR3_0 (qPos u).1 (qPos u).2 0
      have hx1 : x 1 = (qPos u).2 := by rw [hx_ap]; exact hMkR3_1 (qPos u).1 (qPos u).2 0
      rw [hBx_u, hBaryBdry u, hVertBdry u hu, hx0, hx1]
    · obtain ⟨y, hy_F, hx_ray, _, hBdry_iff⟩ := hPos hs_pos
      have hIG := hItemGeom (u, b, F) hitem
      have hy_cup : y ∈ dualCup3D qPos dTris u b := hIG.2.2.2.2.1 hy_F
      have hy_star : (y 0, y 1) ∈ dualStar2D qPos dTris u :=
        (hIG.2.2.2.2.2.1 (hIG.2.2.2.1 hy_F)).1
      have hx0 : x 0 = (1 - s) * (qPos u).1 + s * y 0 := by
        have h0 := congrArg (fun v : R3 => v 0) hx_ray
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, apexOf, hMkR3_0] using h0
      have hx1 : x 1 = (1 - s) * (qPos u).2 + s * y 1 := by
        have h1 := congrArg (fun v : R3 => v 1) hx_ray
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, apexOf, hMkR3_1] using h1
      rw [hBdry_iff, (hCup u hu b).2.2.2.2.2.2.2.2.2 y hy_cup, hx0, hx1]
      exact ((hStarRim u hu (y 0, y 1) hy_star).2 s ⟨hs_pos, hs_Icc.2⟩).symm
  · 
    intro x hx_cube hmax
    obtain ⟨⟨u, b, F⟩, hitem, hx⟩ := hCube_mem_L x hx_cube
    obtain ⟨hu, _⟩ := (hMemL (u, b, F)).mp hitem
    have hx_star : (x 0, x 1) ∈ dualStar2D qPos dTris u :=
      ((hItemGeom (u, b, F) hitem).2.2.2.2.2.1 hx).1
    have hu_max : max (|(qPos u).1|) (|(qPos u).2|) = 1 :=
      (hStarRim u hu (x 0, x 1) hx_star).1 hmax
    obtain ⟨t₁, ht₁, hu_in_t₁, hSub⟩ := hItemSimpStar (u, b, F) hitem
    exact ⟨u, hu, hu_max, ⟨t₁, ht₁, hu_in_t₁, (hSub (Set.mem_image_of_mem _ hx)).1⟩⟩
  · 
    intro p hp
    let x : R3 := BraidClosure.mkR3 p.1 p.2 0
    have hx_cube : x ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · change |x 0| ≤ 1; rw [hMkR3_0]; exact hp.1
      · change |x 1| ≤ 1; rw [hMkR3_1]; exact hp.2
      · change |x 2| ≤ 1; rw [hMkR3_2]; norm_num
    obtain ⟨item, hitem, hx⟩ := hCube_mem_L x hx_cube
    have hx_eq : (x 0, x 1) = p := Prod.ext (hMkR3_0 p.1 p.2 0) (hMkR3_1 p.1 p.2 0)
    rw [hEqOn_B₁ item hitem hx, hEquat item hitem x hx (hMkR3_2 p.1 p.2 0), hx_eq]


theorem zh_embedded_disk_cube_bicollar_thickening : ZHProperDiskBicollarProp :=
by
  intro N_base M_carr M_bdry O_B K hValid hOpen hDisk
  have hSqPerim : ∀ s : ℝ, sqPerimParam 1 s ∈ closedSquare2 1 := by
    intro s
    have hnot : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hu_lo : 0 ≤ u := by
      dsimp only [u]
      have hfl := Int.floor_le (s / 8)
      linarith
    have hu_hi : u < 8 := by
      dsimp only [u]
      have hfl := Int.lt_floor_add_one (s / 8)
      linarith
    have hEq : sqPerimParam 1 s =
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
      unfold sqPerimParam
      simp only [hnot, ↓reduceIte]
      norm_num [u]
    rw [hEq]
    split_ifs with h1 h2 h3
    · exact ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
    · exact ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
  have hRimEq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      zhSqRim t = BraidClosure.mkR3 (sqPerimParam 1 (8 * t)).1 (sqPerimParam 1 (8 * t)).2 0 := by
    intro t ht
    rcases ht with ⟨ht0, ht1⟩
    have hnot : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    rcases lt_or_eq_of_le ht1 with hlt1 | rfl
    · have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
      have hfl : Int.floor ((8 * t) / (8 * (1 : ℝ))) = 0 := by
        rw [hdiv, Int.floor_eq_iff]
        exact ⟨by norm_num; exact ht0, by norm_num; exact hlt1⟩
      have hSqEq : sqPerimParam 1 (8 * t) =
          if 8 * t < 2 then (1, -1 + 8 * t)
          else if 8 * t < 4 then (3 - 8 * t, 1)
          else if 8 * t < 6 then (-1, 5 - 8 * t)
          else (-7 + 8 * t, -1) := by
        unfold sqPerimParam
        simp only [hnot, ↓reduceIte, hfl]
        norm_num
      unfold zhSqRim
      split_ifs at hSqEq ⊢ <;>
        (rw [hSqEq] <;> (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith))
    · have hdiv1 : (8 * (1 : ℝ)) / (8 * (1 : ℝ)) = 1 := by norm_num
      have hSq1 : sqPerimParam 1 (8 * (1 : ℝ)) = (1, -1) := by
        unfold sqPerimParam
        simp only [hnot, ↓reduceIte, hdiv1, Int.floor_one]
        norm_num
      rw [hSq1]
      unfold zhSqRim
      ext i
      fin_cases i <;> norm_num [BraidClosure.mkR3]
  obtain ⟨tris, g, hTri, hCont_g, hInj_g, hMaps_g, hAff_g, hProp_g, hRim_g, hEss_g⟩ := hDisk
  obtain ⟨K₁, ι₁, DVerts, qPos, dTris, g₁, hConf⟩ :=
    zh_conforming_full_disk_subdivision N_base M_carr M_bdry O_B K hValid hOpen tris g
      hTri hCont_g hInj_g hMaps_g hAff_g hProp_g hRim_g
  obtain ⟨cupTris, Ψ_cup, hCup⟩ :=
    zh_conformed_disk_link_collar_and_residual_caps planar_subdivided_polygon_pl_homeo
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨cells, B₁, hCont_B₁, hInj_B₁, hMaps_B₁, hPart, hAff_B₁, hProp_B₁, hStar_B₁,
      hSlice_B₁⟩ :=
    zh_dual_star_cone_prism_bicollar_assembly N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁
      cupTris Ψ_cup hConf hCup
  rcases hConf with
    ⟨hMaps_ι, hInj_ι, _, hSimp_ι, hBdry_ι, _, _, _, _, _, _, _, _, _, _, _, hLift_g,
      _, _, _, _, _, hRimSafe_ι, _⟩
  let B : R3 → (Fin K.n → ℝ) := fun x => ι₁ (B₁ x)
  refine ⟨cells, B, ?_, ?_, ?_, hPart, ?_, ?_, ?_, ?_⟩
  · exact ι₁.continuous_of_finiteDimensional.comp_continuousOn hCont_B₁
  · intro x₁ hx₁ x₂ hx₂ heq
    exact hInj_B₁ hx₁ hx₂ (hInj_ι (hMaps_B₁ hx₁) (hMaps_B₁ hx₂) heq)
  · intro x hx
    exact hMaps_ι (hMaps_B₁ hx)
  · intro H hH
    obtain ⟨⟨A₁, hEq₁⟩, ⟨_, _, t₁, ht₁, _, hSub₁⟩⟩ := hAff_B₁ H hH
    obtain ⟨t, ht, hSub_t⟩ := hSimp_ι t₁ ht₁
    refine ⟨⟨ι₁.toAffineMap.comp A₁, ?_⟩, ⟨t, ht, ?_⟩⟩
    · intro x hx
      change ι₁ (B₁ x) = ι₁ (A₁ x)
      rw [hEq₁ hx]
    · rintro z ⟨x, hx, rfl⟩
      exact hSub_t (Set.mem_image_of_mem _ (hSub₁ (Set.mem_image_of_mem _ hx)))
  · intro x hx
    exact (hBdry_ι (B₁ x) (hMaps_B₁ hx)).trans (hProp_B₁ x hx)
  · intro x hx hmax
    obtain ⟨u, huD, huMax, hBx_star⟩ := hStar_B₁ x hx hmax
    exact hRimSafe_ι u huD huMax (B₁ x) hBx_star
  · rintro ⟨H_null, p₀, hp₀, hCH, hMapsH, hPerH, hEndH⟩
    refine hEss_g ⟨H_null, p₀, hp₀, hCH, hMapsH, hPerH, fun t ht => ⟨?_, (hEndH t ht).2⟩⟩
    refine (hEndH t ht).1.trans ?_
    let p := sqPerimParam 1 (8 * t)
    have hp : p ∈ closedSquare2 1 := hSqPerim (8 * t)
    have hBp : B (zhSqRim t) = g p := by
      rw [hRimEq t ht]
      change ι₁ (B₁ (BraidClosure.mkR3 p.1 p.2 0)) = g p
      rw [hSlice_B₁ p hp, hLift_g p hp]
    exact congrArg K.baseMap hBp


theorem comb_man3_stallings_loop_disk : ZHCombLoopDiskProp :=
by
  let baseMapLin : ∀ {N_base : ℕ} (K : ZHLoopMan3 N_base),
      (Fin K.n → ℝ) →ₗ[ℝ] (Fin N_base → ℝ) := fun K =>
    { toFun := K.baseMap
      map_add' := fun x y => by
        ext j
        simp only [ZHLoopMan3.baseMap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext j
        simp only [ZHLoopMan3.baseMap, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hPushInc : ∀ {N_base : ℕ} {O_B M_bdry : Set (Fin N_base → ℝ)}
      {V K : ZHLoopMan3 N_base} {ι : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)},
      IsZHSubmanifoldInclusion V K ι →
      ZHProperEmbeddedDisk O_B M_bdry V →
      ZHProperEmbeddedDisk O_B M_bdry K := by
    rintro N_base O_B M_bdry V K ι
      ⟨hMaps_ι, hInj_ι, hBase_ι, hTet_ι, hBdryBack_ι, hOldFwd_ι⟩
      ⟨tris, g, hSq, hCont_g, hInj_g, hMaps_g, hAff_g, hProp_g, hRim_g, hEss_g⟩
    let g' : ℝ × ℝ → (Fin K.n → ℝ) := fun p => ι (g p)
    refine ⟨tris, g', hSq,
      ι.continuous_of_finiteDimensional.comp_continuousOn hCont_g,
      fun p₁ hp₁ p₂ hp₂ hEq => hInj_g hp₁ hp₂ (hInj_ι (hMaps_g hp₁) (hMaps_g hp₂) hEq),
      fun p hp => hMaps_ι (hMaps_g hp),
      ?_, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨⟨A_T, hEq_T⟩, ⟨t_V, ht_V, hSub_T⟩⟩ := hAff_g T hT
      obtain ⟨t_K, ht_K, hTet_sub⟩ := hTet_ι t_V ht_V
      refine ⟨⟨ι.toAffineMap.comp A_T, fun p hp => congrArg ι (hEq_T hp)⟩, ⟨t_K, ht_K, ?_⟩⟩
      rintro w ⟨p, hp, rfl⟩
      exact hTet_sub ⟨g p, hSub_T ⟨p, hp, rfl⟩, rfl⟩
    · intro p hp
      constructor
      · intro hg'
        exact (hProp_g p hp).mp (hBdryBack_ι (g p) (hMaps_g hp) hg')
      · intro hmax
        have hg_bdry : g p ∈ V.bdryCarrier := (hProp_g p hp).mpr hmax
        have hg_not_new : g p ∉ V.newBdryCarrier := (hRim_g p hp hmax).1
        exact (hOldFwd_ι (g p) hg_bdry hg_not_new).1
    · intro p hp hmax
      have hg_bdry : g p ∈ V.bdryCarrier := (hProp_g p hp).mpr hmax
      obtain ⟨hg_not_new, hg_OB⟩ := hRim_g p hp hmax
      refine ⟨(hOldFwd_ι (g p) hg_bdry hg_not_new).2, ?_⟩
      dsimp [g']
      rwa [hBase_ι (g p)]
    · have hLoopEq : (fun t => K.baseMap (g' (sqPerimParam 1 (8 * t)))) =
          (fun t => V.baseMap (g (sqPerimParam 1 (8 * t)))) := by
        funext t
        exact hBase_ι (g (sqPerimParam 1 (8 * t)))
      rwa [hLoopEq]
  intro M O_B γ₀ hMan hOpen hContγ hCloseγ hMapsγ hNull hEss
  have hBic : ZHProperDiskBicollarProp := zh_embedded_disk_cube_bicollar_thickening
  have hTower : ∀ c : ℕ, ∀ (K : ZHLoopMan3 M.n) (m : ℕ) (f : GridVert m → Fin K.n),
      gridSingComplexity m f = c →
      IsValidZHLoopMan3 M.carrier M.bdryCarrier K →
      IsValidZHGridDiskMap O_B M.bdryCarrier m K f →
      ZHProperEmbeddedDisk O_B M.bdryCarrier K := by
    intro c
    refine @Nat.strongRecOn
      (fun c => ∀ (K : ZHLoopMan3 M.n) (m : ℕ) (f : GridVert m → Fin K.n),
        gridSingComplexity m f = c →
        IsValidZHLoopMan3 M.carrier M.bdryCarrier K →
        IsValidZHGridDiskMap O_B M.bdryCarrier m K f →
        ZHProperEmbeddedDisk O_B M.bdryCarrier K)
      c (fun c ih K m f hc hVal_K hGrid_f => ?_)
    obtain ⟨V, ι_V, f_V, hVal_V, hInc_V, hGrid_V, _, hBranch⟩ :=
      zh_unsubdivided_derived_nhd_and_zmod2_cover_step M.n M.carrier M.bdryCarrier O_B
        m K f hVal_K hGrid_f
    rcases hBranch with hTriv | ⟨V_tilde, p_cov, τ_cov, f_tilde, hVal_til, hCov, hGrid_til, hSing_lt⟩
    · have hEmb_V : ZHProperEmbeddedDisk O_B M.bdryCarrier V :=
        zh_f2_half_lives_and_top_tower_disk M.n M.carrier M.bdryCarrier O_B
          m V f_V hOpen hVal_V hGrid_V hTriv
      exact hPushInc hInc_V hEmb_V
    · have hLt_c : gridSingComplexity m f_tilde < c := by omega
      have hEmb_til : ZHProperEmbeddedDisk O_B M.bdryCarrier V_tilde :=
        ih (gridSingComplexity m f_tilde) hLt_c V_tilde m f_tilde rfl hVal_til hGrid_til
      have hEmb_V : ZHProperEmbeddedDisk O_B M.bdryCarrier V :=
        zh_double_cover_disk_surgery_descent hBic M.n M.carrier M.bdryCarrier O_B
          V V_tilde p_cov τ_cov hOpen hVal_V hVal_til hCov hEmb_til
      exact hPushInc hInc_V hEmb_V
  obtain ⟨K₀, m, f₀, hVal₀, hInj_base₀, hBdryIff₀, hGrid₀⟩ :=
    zh_manifold_component_subdiv_and_grid_disk M O_B γ₀
      hMan hOpen hContγ hCloseγ hMapsγ hNull hEss
  have hEmb₀ : ZHProperEmbeddedDisk O_B M.bdryCarrier K₀ :=
    hTower (gridSingComplexity m f₀) K₀ m f₀ rfl hVal₀ hGrid₀
  obtain ⟨cells, B, hContB, hInjB, hMapsB, hPart, hAffB, hPropB, hRimB, hEssB⟩ :=
    hBic M.n M.carrier M.bdryCarrier O_B K₀ hVal₀ hOpen hEmb₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMaps_base₀, _⟩ := hVal₀
  let E_Δ : R3 → (Fin M.n → ℝ) := fun x => K₀.baseMap (B x)
  have hCont_base₀ : Continuous K₀.baseMap :=
    (baseMapLin K₀).continuous_of_finiteDimensional
  refine ⟨E_Δ, ?_, ?_, ?_, ?_, ?_, hEssB⟩
  · refine ⟨hCont_base₀.comp_continuousOn hContB, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A_H, hEq_H⟩ := (hAffB H hH).1
    refine ⟨(baseMapLin K₀).toAffineMap.comp A_H, fun x hx => congrArg K₀.baseMap (hEq_H hx)⟩
  · exact fun x₁ hx₁ x₂ hx₂ hEq =>
      hInjB hx₁ hx₂ (hInj_base₀ (hMapsB hx₁) (hMapsB hx₂) hEq)
  · rintro y ⟨x, hx, rfl⟩
    exact hMaps_base₀ (hMapsB hx)
  · intro x hx
    exact (hBdryIff₀ (B x) (hMapsB hx)).trans (hPropB x hx)
  · intro x hx hmax
    exact ⟨(hRimB x hx hmax).2, (hBdryIff₀ (B x) (hMapsB hx)).mpr ((hPropB x hx).mpr hmax)⟩


theorem kuhn_grid_partition_and_buffer_chart : (∀ (c₀ : R3) (ε : ℝ), 0 < ε →
      ((1 / 4 : ℝ) • ∑ j : Fin 4, pkstGridPt c₀ ε (pkstIdTetVert j) = c₀) ∧
      (∀ y : R3, ∃ (m : PKSTZ3) (k : Fin 6), y ∈ pkstTetHull c₀ ε (pkstKuhnTet m k)) ∧
      (∀ (m₁ m₂ : PKSTZ3) (k₁ k₂ : Fin 6) (lam₁ lam₂ : Fin 4 → ℝ),
        (∀ j, 0 ≤ lam₁ j) → (∑ j, lam₁ j = 1) →
        (∀ j, 0 ≤ lam₂ j) → (∑ j, lam₂ j = 1) →
        (let qt₁ := pkstKuhnTet m₁ k₁
         let qt₂ := pkstKuhnTet m₂ k₂
         lam₁ 0 • pkstGridPt c₀ ε qt₁.1 + lam₁ 1 • pkstGridPt c₀ ε qt₁.2.1 +
           lam₁ 2 • pkstGridPt c₀ ε qt₁.2.2.1 + lam₁ 3 • pkstGridPt c₀ ε qt₁.2.2.2 =
         lam₂ 0 • pkstGridPt c₀ ε qt₂.1 + lam₂ 1 • pkstGridPt c₀ ε qt₂.2.1 +
           lam₂ 2 • pkstGridPt c₀ ε qt₂.2.2.1 + lam₂ 3 • pkstGridPt c₀ ε qt₂.2.2.2 →
         (pkstTetZFinset qt₁ = pkstTetZFinset qt₂ → m₁ = m₂ ∧ k₁ = k₂ ∧ lam₁ = lam₂) ∧
         (∀ j₁ : Fin 4, 0 < lam₁ j₁ →
           (![qt₁.1, qt₁.2.1, qt₁.2.2.1, qt₁.2.2.2] j₁) ∈ pkstTetZFinset qt₂)))) ∧
    (∃ (K_col : ZHCombMan3)
       (m_col : Fin K_col.n → PKSTZ3)
       (Q_col : List (Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n))
       (t₀_col : Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n)
       (ψ_col : R3 → (Fin K_col.n → ℝ))
       (φ_col : (Fin K_col.n → ℝ) → R3)
       (A_t0 : R3 →ᵃ[ℝ] R3),
      let B_col := {w : Fin K_col.n → ℝ | ∃ t ∈ Q_col, w ∈ zhSimplexCarrier K_col.n (zhTetFinset t)}
      let E_col := {w : Fin K_col.n → ℝ | ∃ t ∈ K_col.tets, t ∉ Q_col ∧ w ∈ zhSimplexCarrier K_col.n (zhTetFinset t)}
      Function.Injective m_col ∧
      (K_col.tets.map zhTetFinset).Nodup ∧
      (∀ v : Fin K_col.n, ∃ t ∈ K_col.tets, v ∈ zhTetFinset t) ∧
      (∀ v : Fin K_col.n,
        -2 ≤ (m_col v).1 ∧ (m_col v).1 ≤ 3 ∧
        -2 ≤ (m_col v).2.1 ∧ (m_col v).2.1 ≤ 3 ∧
        -2 ≤ (m_col v).2.2 ∧ (m_col v).2.2 ≤ 3) ∧
      (∀ t ∈ K_col.tets, ∃ (m : PKSTZ3) (k : Fin 6), pkstMapTet m_col t = pkstKuhnTet m k) ∧
      (∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        ∃ t ∈ K_col.tets, pkstMapTet m_col t = pkstKuhnTet m k) ∧
      (∀ t ∈ Q_col, t ∈ K_col.tets ∧
        ∀ v ∈ zhTetFinset t,
          -1 ≤ (m_col v).1 ∧ (m_col v).1 ≤ 2 ∧
          -1 ≤ (m_col v).2.1 ∧ (m_col v).2.1 ≤ 2 ∧
          -1 ≤ (m_col v).2.2 ∧ (m_col v).2.2 ≤ 2) ∧
      t₀_col ∈ Q_col ∧
      pkstMapTet m_col t₀_col = pkstKuhnTet (0, 0, 0) 0 ∧
      IsZHChartPAOn (closedCube3 1) ψ_col ∧
      ContinuousOn φ_col B_col ∧
      Set.MapsTo ψ_col (closedCube3 1) B_col ∧
      Set.MapsTo φ_col B_col (closedCube3 1) ∧
      (∀ x ∈ closedCube3 1, φ_col (ψ_col x) = x) ∧
      (∀ w ∈ B_col, ψ_col (φ_col w) = w) ∧
      B_col ∩ E_col = ψ_col '' (closedCube3 1 \ openCube3 1) ∧
      Function.Injective A_t0 ∧
      A_t0 '' stdTetSet3 ⊆ openCube3 (1 / 2) ∧
      (∀ u ∈ stdTetSet3, ψ_col (A_t0 u) = zhStdTetEmbed K_col.n t₀_col u)) :=
by
  classical
  
  let zCoord : PKSTZ3 → Fin 3 → ℤ := fun m i =>
    if i.val = 0 then m.1 else if i.val = 1 then m.2.1 else m.2.2
  have hzCoord_ext : ∀ {m₁ m₂ : PKSTZ3}, (∀ i : Fin 3, zCoord m₁ i = zCoord m₂ i) → m₁ = m₂ := by
    rintro ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    dsimp [zCoord] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  let zPt : PKSTZ3 → R3 := fun m => BraidClosure.mkR3 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)
  have hzPt_apply : ∀ (m : PKSTZ3) (i : Fin 3), zPt m i = (zCoord m i : ℝ) := by
    intro m i; fin_cases i <;> rfl
  have hCont_coord : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  let mnVec : (Fin 3 → ℝ) → ℝ := fun d => min 0 (min (d 0) (min (d 1) (d 2)))
  let mxVec : (Fin 3 → ℝ) → ℝ := fun d => max 0 (max (d 0) (max (d 1) (d 2)))
  let hatVec : (Fin 3 → ℝ) → ℝ := fun d => max 0 (1 + mnVec d - mxVec d)
  let pkstHat : PKSTZ3 → R3 → ℝ := fun q z => hatVec (fun i => z i - (zCoord q i : ℝ))

  have hCont_hat : ∀ q : PKSTZ3, Continuous (pkstHat q) := by
    intro q
    have hd : ∀ i : Fin 3, Continuous (fun z : R3 => z i - (zCoord q i : ℝ)) :=
      fun i => (hCont_coord i).sub continuous_const
    have hmn : Continuous (fun z : R3 => mnVec (fun i => z i - (zCoord q i : ℝ))) :=
      continuous_const.min ((hd 0).min ((hd 1).min (hd 2)))
    have hmx : Continuous (fun z : R3 => mxVec (fun i => z i - (zCoord q i : ℝ))) :=
      continuous_const.max ((hd 0).max ((hd 1).max (hd 2)))
    exact continuous_const.max ((continuous_const.add hmn).sub hmx)

  have hMn_le0 : ∀ d : Fin 3 → ℝ, mnVec d ≤ 0 := fun _ => min_le_left _ _
  have hMn_le : ∀ (d : Fin 3 → ℝ) (i : Fin 3), mnVec d ≤ d i := by
    intro d i
    fin_cases i
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have h0_le_mx : ∀ d : Fin 3 → ℝ, 0 ≤ mxVec d := fun _ => le_max_left _ _
  have hLe_mx : ∀ (d : Fin 3 → ℝ) (i : Fin 3), d i ≤ mxVec d := by
    intro d i
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

  have hMn_eq : ∀ (d : Fin 3 → ℝ) (u : ℝ),
      u ≤ 0 → (∀ i : Fin 3, u ≤ d i) → (u = 0 ∨ ∃ i : Fin 3, u = d i) → mnVec d = u := by
    intro d u hu0 hui hex
    apply le_antisymm
    · rcases hex with rfl | ⟨i, rfl⟩
      · exact hMn_le0 d
      · exact hMn_le d i
    · exact le_min hu0 (le_min (hui 0) (le_min (hui 1) (hui 2)))

  have hMx_eq : ∀ (d : Fin 3 → ℝ) (v : ℝ),
      0 ≤ v → (∀ i : Fin 3, d i ≤ v) → (v = 0 ∨ ∃ i : Fin 3, v = d i) → mxVec d = v := by
    intro d v hv0 hvi hex
    apply le_antisymm
    · exact max_le hv0 (max_le (hvi 0) (max_le (hvi 1) (hvi 2)))
    · rcases hex with rfl | ⟨i, rfl⟩
      · exact h0_le_mx d
      · exact hLe_mx d i

  have hHat_zero_ge1 : ∀ (d : Fin 3 → ℝ) (i : Fin 3), 1 ≤ d i → hatVec d = 0 := by
    intro d i h; have := hMn_le0 d; have := hLe_mx d i; exact max_eq_left (by linarith)
  have hHat_zero_le_neg1 : ∀ (d : Fin 3 → ℝ) (i : Fin 3), d i ≤ -1 → hatVec d = 0 := by
    intro d i h; have := hMn_le d i; have := h0_le_mx d; exact max_eq_left (by linarith)
  have hHat_zero_diff : ∀ (d : Fin 3 → ℝ) (i₁ i₂ : Fin 3), 1 + d i₁ - d i₂ ≤ 0 → hatVec d = 0 := by
    intro d i₁ i₂ h; have := hMn_le d i₁; have := hLe_mx d i₂; exact max_eq_left (by linarith)

  have hChainHat : ∀ (a b c : Fin 3),
      (∀ i : Fin 3, i = a ∨ i = b ∨ i = c) →
      ∀ (f : Fin 3 → ℝ), 0 ≤ f c → f c ≤ f b → f b ≤ f a → f a ≤ 1 →
      ∀ (δ : Fin 3 → ℤ),
        let d : Fin 3 → ℝ := fun i => f i - (δ i : ℝ)
        ((δ a = 0 ∧ δ b = 0 ∧ δ c = 0) → hatVec d = 1 - f a) ∧
        ((δ a = 1 ∧ δ b = 0 ∧ δ c = 0) → hatVec d = f a - f b) ∧
        ((δ a = 1 ∧ δ b = 1 ∧ δ c = 0) → hatVec d = f b - f c) ∧
        ((δ a = 1 ∧ δ b = 1 ∧ δ c = 1) → hatVec d = f c) ∧
        (¬ ((δ a = 0 ∧ δ b = 0 ∧ δ c = 0) ∨
            (δ a = 1 ∧ δ b = 0 ∧ δ c = 0) ∨
            (δ a = 1 ∧ δ b = 1 ∧ δ c = 0) ∨
            (δ a = 1 ∧ δ b = 1 ∧ δ c = 1)) → hatVec d = 0) := by
    intro a b c habc f hfc0 hfcb hfba hfa1 δ d
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hda, hdb, hdc⟩
      have hmn : mnVec d = 0 := by
        refine hMn_eq d 0 le_rfl (fun i => ?_) (Or.inl rfl)
        rcases habc i with rfl | rfl | rfl <;> dsimp [d]
        · rw [hda]; push_cast; linarith
        · rw [hdb]; push_cast; linarith
        · rw [hdc]; push_cast; linarith
      have hmx : mxVec d = f a := by
        refine hMx_eq d (f a) (by linarith) (fun i => ?_) (Or.inr ⟨a, by dsimp [d]; rw [hda]; simp⟩)
        rcases habc i with rfl | rfl | rfl <;> dsimp [d]
        · rw [hda]; push_cast; linarith
        · rw [hdb]; push_cast; linarith
        · rw [hdc]; push_cast; linarith
      dsimp [hatVec]; rw [hmn, hmx]
      exact (max_eq_right (by linarith)).trans (by ring)
    · rintro ⟨hda, hdb, hdc⟩
      have hmn : mnVec d = f a - 1 := by
        refine hMn_eq d (f a - 1) (by linarith) (fun i => ?_)
          (Or.inr ⟨a, by dsimp [d]; rw [hda]; push_cast; ring⟩)
        rcases habc i with rfl | rfl | rfl <;> dsimp [d]
        · rw [hda]; push_cast; linarith
        · rw [hdb]; push_cast; linarith
        · rw [hdc]; push_cast; linarith
      have hmx : mxVec d = f b := by
        refine hMx_eq d (f b) (by linarith) (fun i => ?_) (Or.inr ⟨b, by dsimp [d]; rw [hdb]; simp⟩)
        rcases habc i with rfl | rfl | rfl <;> dsimp [d]
        · rw [hda]; push_cast; linarith
        · rw [hdb]; push_cast; linarith
        · rw [hdc]; push_cast; linarith
      dsimp [hatVec]; rw [hmn, hmx]
      exact (max_eq_right (by linarith)).trans (by ring)
    · rintro ⟨hda, hdb, hdc⟩
      have hmn : mnVec d = f b - 1 := by
        refine hMn_eq d (f b - 1) (by linarith) (fun i => ?_)
          (Or.inr ⟨b, by dsimp [d]; rw [hdb]; push_cast; ring⟩)
        rcases habc i with rfl | rfl | rfl <;> dsimp [d]
        · rw [hda]; push_cast; linarith
        · rw [hdb]; push_cast; linarith
        · rw [hdc]; push_cast; linarith
      have hmx : mxVec d = f c := by
        refine hMx_eq d (f c) hfc0 (fun i => ?_) (Or.inr ⟨c, by dsimp [d]; rw [hdc]; simp⟩)
        rcases habc i with rfl | rfl | rfl <;> dsimp [d]
        · rw [hda]; push_cast; linarith
        · rw [hdb]; push_cast; linarith
        · rw [hdc]; push_cast; linarith
      dsimp [hatVec]; rw [hmn, hmx]
      exact (max_eq_right (by linarith)).trans (by ring)
    · rintro ⟨hda, hdb, hdc⟩
      have hmn : mnVec d = f c - 1 := by
        refine hMn_eq d (f c - 1) (by linarith) (fun i => ?_)
          (Or.inr ⟨c, by dsimp [d]; rw [hdc]; push_cast; ring⟩)
        rcases habc i with rfl | rfl | rfl <;> dsimp [d]
        · rw [hda]; push_cast; linarith
        · rw [hdb]; push_cast; linarith
        · rw [hdc]; push_cast; linarith
      have hmx : mxVec d = 0 := by
        refine hMx_eq d 0 le_rfl (fun i => ?_) (Or.inl rfl)
        rcases habc i with rfl | rfl | rfl <;> dsimp [d]
        · rw [hda]; push_cast; linarith
        · rw [hdb]; push_cast; linarith
        · rw [hdc]; push_cast; linarith
      dsimp [hatVec]; rw [hmn, hmx]
      exact (max_eq_right (by linarith)).trans (by ring)
    · intro hnot
      by_cases hneg : ∃ i : Fin 3, δ i ≤ -1
      · rcases hneg with ⟨i, hi⟩
        have hi_r : (δ i : ℝ) ≤ -1 := by exact_mod_cast hi
        have hfi0 : 0 ≤ f i := by rcases habc i with rfl | rfl | rfl <;> linarith
        exact hHat_zero_ge1 d i (by dsimp [d]; linarith)
      · by_cases hbig : ∃ i : Fin 3, 2 ≤ δ i
        · rcases hbig with ⟨i, hi⟩
          have hi_r : (2 : ℝ) ≤ (δ i : ℝ) := by exact_mod_cast hi
          have hfi1 : f i ≤ 1 := by rcases habc i with rfl | rfl | rfl <;> linarith
          exact hHat_zero_le_neg1 d i (by dsimp [d]; linarith)
        · push Not at hneg hbig
          have ha0 : -1 < δ a := hneg a; have ha2 : δ a < 2 := hbig a
          have hb0 : -1 < δ b := hneg b; have hb2 : δ b < 2 := hbig b
          have hc0 : -1 < δ c := hneg c; have hc2 : δ c < 2 := hbig c
          have hbad : (δ b = 1 ∧ δ a = 0) ∨ (δ c = 1 ∧ δ b = 0) := by omega
          rcases hbad with ⟨hdb, hda⟩ | ⟨hdc, hdb⟩
          · refine hHat_zero_diff d b a ?_
            dsimp [d]; rw [hdb, hda]; push_cast; linarith
          · refine hHat_zero_diff d c b ?_
            dsimp [d]; rw [hdc, hdb]; push_cast; linarith

  let chamberAxes : Fin 6 → Fin 3 × Fin 3 × Fin 3 := fun k =>
    match k.val with
    | 0 => (0, 1, 2)
    | 1 => (1, 2, 0)
    | 2 => (2, 0, 1)
    | 3 => (0, 2, 1)
    | 4 => (2, 1, 0)
    | _ => (1, 0, 2)

  let chamberBary : Fin 6 → R3 → Fin 4 → ℝ := fun k f =>
    match k.val with
    | 0 => ![1 - f 0, f 0 - f 1, f 1 - f 2, f 2]
    | 1 => ![1 - f 1, f 1 - f 2, f 2 - f 0, f 0]
    | 2 => ![1 - f 2, f 2 - f 0, f 0 - f 1, f 1]
    | 3 => ![1 - f 0, f 0 - f 2, f 1, f 2 - f 1]
    | 4 => ![1 - f 2, f 2 - f 1, f 0, f 1 - f 0]
    | _ => ![1 - f 1, f 1 - f 0, f 2, f 0 - f 2]

  have hAxes_perm : ∀ k : Fin 6,
      let ax := chamberAxes k
      (∀ i : Fin 3, i = ax.1 ∨ i = ax.2.1 ∨ i = ax.2.2) ∧
      ax.1 ≠ ax.2.1 ∧ ax.1 ≠ ax.2.2 ∧ ax.2.1 ≠ ax.2.2 := by
    intro k; fin_cases k <;> decide

  have hKuhnTet_nodup : ∀ (m : PKSTZ3) (k : Fin 6),
      let qt := pkstKuhnTet m k
      [qt.1, qt.2.1, qt.2.2.1, qt.2.2.2].Nodup := by
    rintro ⟨m₀, m₁, m₂⟩ k
    fin_cases k <;> simp [pkstKuhnTet, pkstZAdd]

  have hKuhnTet_bounds : ∀ (m : PKSTZ3) (k : Fin 6),
      m ∈ pkstTetZFinset (pkstKuhnTet m k) ∧
      pkstZAdd m (1, 1, 1) ∈ pkstTetZFinset (pkstKuhnTet m k) ∧
      ∀ q ∈ pkstTetZFinset (pkstKuhnTet m k), ∀ i : Fin 3,
        zCoord m i ≤ zCoord q i ∧ zCoord q i ≤ zCoord m i + 1 := by
    rintro ⟨m₀, m₁, m₂⟩ k
    refine ⟨by fin_cases k <;> simp [pkstTetZFinset, pkstKuhnTet],
            by fin_cases k <;> simp [pkstTetZFinset, pkstKuhnTet], ?_⟩
    intro q hq i
    fin_cases k <;> simp only [pkstTetZFinset, pkstKuhnTet, pkstZAdd,
      Finset.mem_insert, Finset.mem_singleton] at hq <;>
      rcases hq with rfl | rfl | rfl | rfl <;> fin_cases i <;> dsimp [zCoord] <;> omega

  have hZFinset_inj : ∀ (m₁ m₂ : PKSTZ3) (k₁ k₂ : Fin 6),
      pkstTetZFinset (pkstKuhnTet m₁ k₁) = pkstTetZFinset (pkstKuhnTet m₂ k₂) →
      m₁ = m₂ ∧ k₁ = k₂ := by
    intro m₁ m₂ k₁ k₂ hEq
    have hm₁_in₂ : m₁ ∈ pkstTetZFinset (pkstKuhnTet m₂ k₂) :=
      hEq ▸ (hKuhnTet_bounds m₁ k₁).1
    have hm₂_in₁ : m₂ ∈ pkstTetZFinset (pkstKuhnTet m₁ k₁) :=
      hEq.symm ▸ (hKuhnTet_bounds m₂ k₂).1
    have hm_eq : m₁ = m₂ := by
      apply hzCoord_ext; intro i
      have h1 := ((hKuhnTet_bounds m₂ k₂).2.2 m₁ hm₁_in₂ i).1
      have h2 := ((hKuhnTet_bounds m₁ k₁).2.2 m₂ hm₂_in₁ i).1
      omega
    subst hm_eq
    refine ⟨rfl, ?_⟩
    rcases m₁ with ⟨a, b, c⟩
    have hmem_iff := Finset.ext_iff.mp hEq
    have h100 := hmem_iff (a + 1, b, c)
    have h010 := hmem_iff (a, b + 1, c)
    have h001 := hmem_iff (a, b, c + 1)
    have h110 := hmem_iff (a + 1, b + 1, c)
    have h011 := hmem_iff (a, b + 1, c + 1)
    have h101 := hmem_iff (a + 1, b, c + 1)
    fin_cases k₁ <;> fin_cases k₂ <;>
      simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd] at h100 h010 h001 h110 h011 h101 ⊢

  have hHat_on_tet : ∀ (m : PKSTZ3) (k : Fin 6) (lam : Fin 4 → ℝ),
      (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
      let qt := pkstKuhnTet m k
      let verts : Fin 4 → PKSTZ3 := ![qt.1, qt.2.1, qt.2.2.1, qt.2.2.2]
      let z := lam 0 • zPt qt.1 + lam 1 • zPt qt.2.1 +
               lam 2 • zPt qt.2.2.1 + lam 3 • zPt qt.2.2.2
      (∀ j : Fin 4, pkstHat (verts j) z = lam j) ∧
      (∀ q : PKSTZ3, q ∉ pkstTetZFinset qt → pkstHat q z = 0) := by
    intro m k lam hlam0 hlam1 qt verts z
    have hsum4 : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hlam1
    have hl0 := hlam0 0; have hl1 := hlam0 1; have hl2 := hlam0 2; have hl3 := hlam0 3
    let f : Fin 3 → ℝ := fun i => z i - (zCoord m i : ℝ)
    let δ : PKSTZ3 → Fin 3 → ℤ := fun q i => zCoord q i - zCoord m i
    have hHat_eq : ∀ q : PKSTZ3, pkstHat q z = hatVec (fun i => f i - (δ q i : ℝ)) := by
      intro q
      have hfun : (fun i : Fin 3 => z i - (zCoord q i : ℝ)) = (fun i : Fin 3 => f i - (δ q i : ℝ)) := by
        funext i; dsimp [f, δ]; push_cast; ring
      exact congrArg hatVec hfun
    have hf_coord : ∀ i : Fin 3,
        f i = lam 0 * ((zCoord qt.1 i - zCoord m i : ℤ) : ℝ) +
              lam 1 * ((zCoord qt.2.1 i - zCoord m i : ℤ) : ℝ) +
              lam 2 * ((zCoord qt.2.2.1 i - zCoord m i : ℤ) : ℝ) +
              lam 3 * ((zCoord qt.2.2.2 i - zCoord m i : ℤ) : ℝ) := by
      intro i
      dsimp [f, z]
      simp only [hzPt_apply, Int.cast_sub]
      linear_combination (zCoord m i : ℝ) * hsum4
    have hOrd : 0 ≤ f (chamberAxes k).2.2 ∧ f (chamberAxes k).2.2 ≤ f (chamberAxes k).2.1 ∧
        f (chamberAxes k).2.1 ≤ f (chamberAxes k).1 ∧ f (chamberAxes k).1 ≤ 1 := by
      rcases m with ⟨m₀, m₁, m₂⟩
      have hf0 := hf_coord 0; have hf1 := hf_coord 1; have hf2 := hf_coord 2
      fin_cases k <;>
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          chamberAxes, qt, pkstKuhnTet, pkstZAdd, zCoord, ↓reduceIte] at hf0 hf1 hf2 ⊢ <;>
        push_cast at hf0 hf1 hf2 <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hCH := hChainHat (chamberAxes k).1 (chamberAxes k).2.1 (chamberAxes k).2.2
      (hAxes_perm k).1 f hOrd.1 hOrd.2.1 hOrd.2.2.1 hOrd.2.2.2
    refine ⟨?_, ?_⟩
    · have hVerts4 : (∀ j : Fin 4, pkstHat (verts j) z = lam j) ↔
          pkstHat qt.1 z = lam 0 ∧ pkstHat qt.2.1 z = lam 1 ∧
          pkstHat qt.2.2.1 z = lam 2 ∧ pkstHat qt.2.2.2 z = lam 3 := by
        constructor
        · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
        · rintro ⟨h0, h1, h2, h3⟩ j; fin_cases j <;> simp [verts, h0, h1, h2, h3]
      rw [hVerts4, hHat_eq qt.1, hHat_eq qt.2.1, hHat_eq qt.2.2.1, hHat_eq qt.2.2.2]
      rcases m with ⟨m₀, m₁, m₂⟩
      have hf0 := hf_coord 0; have hf1 := hf_coord 1; have hf2 := hf_coord 2
      fin_cases k <;>
        (simp only [chamberAxes] at hCH; simp [qt, pkstKuhnTet, pkstZAdd, zCoord] at hf0 hf1 hf2)
      · exact ⟨((hCH (δ qt.1)).1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.1)).2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.1)).2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.2)).2.2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith)⟩
      · exact ⟨((hCH (δ qt.1)).1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.1)).2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.1)).2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.2)).2.2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith)⟩
      · exact ⟨((hCH (δ qt.1)).1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.1)).2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.1)).2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.2)).2.2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith)⟩
      · exact ⟨((hCH (δ qt.1)).1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.1)).2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.1)).2.2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.2)).2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith)⟩
      · exact ⟨((hCH (δ qt.1)).1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.1)).2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.1)).2.2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.2)).2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith)⟩
      · exact ⟨((hCH (δ qt.1)).1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.1)).2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.1)).2.2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith),
               ((hCH (δ qt.2.2.2)).2.2.1 (by simp [qt, pkstKuhnTet, pkstZAdd, zCoord, δ])).trans (by linarith)⟩
    · intro q hq
      rw [hHat_eq q]
      refine (hCH (δ q)).2.2.2.2 ?_
      intro h4
      apply hq
      rcases m with ⟨m₀, m₁, m₂⟩; rcases q with ⟨q₀, q₁, q₂⟩
      fin_cases k <;>
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          chamberAxes, δ, zCoord, ↓reduceIte] at h4 <;>
        simp only [pkstTetZFinset, qt, pkstKuhnTet, pkstZAdd,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
        omega

  have hBary_recon : ∀ (m : PKSTZ3) (k : Fin 6) (f : R3),
      (∑ j : Fin 4, chamberBary k f j = 1) ∧
      zPt m + f = chamberBary k f 0 • zPt (pkstKuhnTet m k).1 +
                  chamberBary k f 1 • zPt (pkstKuhnTet m k).2.1 +
                  chamberBary k f 2 • zPt (pkstKuhnTet m k).2.2.1 +
                  chamberBary k f 3 • zPt (pkstKuhnTet m k).2.2.2 := by
    rintro ⟨m₀, m₁, m₂⟩ k f
    refine ⟨?_, ?_⟩
    · fin_cases k <;> simp [chamberBary, Fin.sum_univ_four]
    · ext i
      fin_cases k <;> fin_cases i <;>
        simp [zPt, chamberBary, pkstKuhnTet, pkstZAdd, BraidClosure.mkR3] <;> ring

  have hBary_nonneg : ∀ (k : Fin 6) (f : R3),
      0 ≤ f (chamberAxes k).2.2 →
      f (chamberAxes k).2.2 ≤ f (chamberAxes k).2.1 →
      f (chamberAxes k).2.1 ≤ f (chamberAxes k).1 →
      f (chamberAxes k).1 ≤ 1 →
      ∀ j : Fin 4, 0 ≤ chamberBary k f j := by
    intro k f h0 h1 h2 h3 j
    fin_cases k <;> fin_cases j <;>
      simp [chamberAxes, chamberBary] at h0 h1 h2 h3 ⊢ <;>
      linarith

  have hUnitCube_kuhn : ∀ (f : R3), (∀ i : Fin 3, 0 ≤ f i ∧ f i ≤ 1) →
      ∃ k : Fin 6,
        let ax := chamberAxes k
        0 ≤ f ax.2.2 ∧ f ax.2.2 ≤ f ax.2.1 ∧ f ax.2.1 ≤ f ax.1 ∧ f ax.1 ≤ 1 := by
    intro f hf
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
    rcases le_total (f 1) (f 0) with h10 | h01
    · rcases le_total (f 2) (f 1) with h21 | h12
      · exact ⟨0, h2.1, h21, h10, h0.2⟩
      · rcases le_total (f 2) (f 0) with h20 | h02
        · exact ⟨3, h1.1, h12, h20, h0.2⟩
        · exact ⟨2, h1.1, h10, h02, h2.2⟩
    · rcases le_total (f 2) (f 0) with h20 | h02
      · exact ⟨5, h2.1, h20, h01, h1.2⟩
      · rcases le_total (f 2) (f 1) with h21 | h12
        · exact ⟨1, h0.1, h02, h21, h1.2⟩
        · exact ⟨4, h0.1, h01, h12, h2.2⟩

  
  refine ⟨?_, ?_⟩

  
  
  
  · intro c₀ ε hε
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    let s₀ : R3 := BraidClosure.mkR3 (3 / 4) (1 / 2) (1 / 4)
    have hGridPt_eq : ∀ q : PKSTZ3, pkstGridPt c₀ ε q = c₀ + ε • (zPt q - s₀) := by
      intro q; ext i; fin_cases i <;> simp [pkstGridPt, zPt, s₀, BraidClosure.mkR3]
    have hGridComb_eq : ∀ (qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3) (lam : Fin 4 → ℝ),
        (∑ j : Fin 4, lam j = 1) →
        lam 0 • pkstGridPt c₀ ε qt.1 + lam 1 • pkstGridPt c₀ ε qt.2.1 +
          lam 2 • pkstGridPt c₀ ε qt.2.2.1 + lam 3 • pkstGridPt c₀ ε qt.2.2.2 =
        c₀ + ε • ((lam 0 • zPt qt.1 + lam 1 • zPt qt.2.1 +
          lam 2 • zPt qt.2.2.1 + lam 3 • zPt qt.2.2.2) - s₀) := by
      intro qt lam hlam1
      have hsum4 : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
        simpa [Fin.sum_univ_four, add_assoc] using hlam1
      simp only [hGridPt_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (c₀ i - ε * s₀ i) * hsum4

    refine ⟨?_, ?_, ?_⟩
    · ext i
      rw [Fin.sum_univ_four]
      fin_cases i <;> simp [pkstGridPt, pkstIdTetVert, BraidClosure.mkR3] <;> ring
    · intro y
      let z : R3 := ε⁻¹ • (y - c₀) + s₀
      let m : PKSTZ3 := (Int.floor (z 0), Int.floor (z 1), Int.floor (z 2))
      let f : R3 := z - zPt m
      have hf_unit : ∀ i : Fin 3, 0 ≤ f i ∧ f i ≤ 1 := by
        intro i
        rw [PiLp.sub_apply]
        fin_cases i <;> dsimp [m, zPt, BraidClosure.mkR3]
        · exact ⟨sub_nonneg.mpr (Int.floor_le _),
            le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))⟩
        · exact ⟨sub_nonneg.mpr (Int.floor_le _),
            le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))⟩
        · exact ⟨sub_nonneg.mpr (Int.floor_le _),
            le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))⟩
      obtain ⟨k, hk_ord⟩ := hUnitCube_kuhn f hf_unit
      let lam := chamberBary k f
      have hlam0 : ∀ j : Fin 4, 0 ≤ lam j :=
        hBary_nonneg k f hk_ord.1 hk_ord.2.1 hk_ord.2.2.1 hk_ord.2.2.2
      obtain ⟨hlam1, hrec⟩ := hBary_recon m k f
      refine ⟨m, k, lam, hlam0, hlam1, ?_⟩
      rw [hGridComb_eq _ lam hlam1, ← hrec]
      have hmz : zPt m + f - s₀ = ε⁻¹ • (y - c₀) := by dsimp [f, z]; abel
      rw [hmz, smul_inv_smul₀ hε_ne]
      abel
    · intro m₁ m₂ k₁ k₂ lam₁ lam₂ hlam₁0 hlam₁1 hlam₂0 hlam₂1 qt₁ qt₂ hEqGrid
      rw [hGridComb_eq qt₁ lam₁ hlam₁1, hGridComb_eq qt₂ lam₂ hlam₂1] at hEqGrid
      have hEqSmul := add_left_cancel hEqGrid
      have hEqSub := smul_right_injective R3 hε_ne hEqSmul
      have hEqZ :
          lam₁ 0 • zPt qt₁.1 + lam₁ 1 • zPt qt₁.2.1 +
            lam₁ 2 • zPt qt₁.2.2.1 + lam₁ 3 • zPt qt₁.2.2.2 =
          lam₂ 0 • zPt qt₂.1 + lam₂ 1 • zPt qt₂.2.1 +
            lam₂ 2 • zPt qt₂.2.2.1 + lam₂ 3 • zPt qt₂.2.2.2 :=
        sub_left_inj.mp hEqSub
      obtain ⟨hVert₁, _⟩ := hHat_on_tet m₁ k₁ lam₁ hlam₁0 hlam₁1
      obtain ⟨hVert₂, hOut₂⟩ := hHat_on_tet m₂ k₂ lam₂ hlam₂0 hlam₂1
      refine ⟨?_, ?_⟩
      · intro hFinEq
        obtain ⟨hm_eq, hk_eq⟩ := hZFinset_inj m₁ m₂ k₁ k₂ hFinEq
        subst hm_eq; subst hk_eq
        refine ⟨rfl, rfl, funext fun j => ?_⟩
        have h1 := hVert₁ j
        have h2 := hVert₂ j
        rw [← h1, ← h2]
        exact congrArg (pkstHat _) hEqZ
      · intro j₁ hj₁_pos
        by_contra hnot_mem
        have h1 := hVert₁ j₁
        have h0 := hOut₂ (![qt₁.1, qt₁.2.1, qt₁.2.2.1, qt₁.2.2.2] j₁) hnot_mem
        have heq_hat :
            pkstHat (![qt₁.1, qt₁.2.1, qt₁.2.2.1, qt₁.2.2.2] j₁)
              (lam₁ 0 • zPt qt₁.1 + lam₁ 1 • zPt qt₁.2.1 +
                lam₁ 2 • zPt qt₁.2.2.1 + lam₁ 3 • zPt qt₁.2.2.2) =
            pkstHat (![qt₁.1, qt₁.2.1, qt₁.2.2.1, qt₁.2.2.2] j₁)
              (lam₂ 0 • zPt qt₂.1 + lam₂ 1 • zPt qt₂.2.1 +
                lam₂ 2 • zPt qt₂.2.2.1 + lam₂ 3 • zPt qt₂.2.2.2) :=
          congrArg (pkstHat _) hEqZ
        linarith

  
  
  
  · let m_col : Fin 216 → PKSTZ3 := fun v =>
      (-2 + ((v.val / 36 : ℕ) : ℤ),
       -2 + (((v.val / 6) % 6 : ℕ) : ℤ),
       -2 + ((v.val % 6 : ℕ) : ℤ))
    let idx_col : PKSTZ3 → Fin 216 := fun q =>
      let raw := (q.1 + 2).toNat * 36 + (q.2.1 + 2).toNat * 6 + (q.2.2 + 2).toNat
      if h : raw < 216 then ⟨raw, h⟩ else ⟨0, by decide⟩

    have hBounds_col : ∀ v : Fin 216,
        -2 ≤ (m_col v).1 ∧ (m_col v).1 ≤ 3 ∧
        -2 ≤ (m_col v).2.1 ∧ (m_col v).2.1 ≤ 3 ∧
        -2 ≤ (m_col v).2.2 ∧ (m_col v).2.2 ≤ 3 := by
      intro v; have hv := v.isLt; dsimp [m_col]; omega

    have hIdx_left : ∀ v : Fin 216, idx_col (m_col v) = v := by
      intro v; have hv := v.isLt
      dsimp [idx_col, m_col]
      split_ifs with h
      · apply Fin.ext; dsimp only; omega
      · exfalso; omega

    have hInj_mcol : Function.Injective m_col :=
      Function.LeftInverse.injective hIdx_left

    have hIdx_right : ∀ q : PKSTZ3,
        -2 ≤ q.1 ∧ q.1 ≤ 3 ∧ -2 ≤ q.2.1 ∧ q.2.1 ≤ 3 ∧ -2 ≤ q.2.2 ∧ q.2.2 ≤ 3 →
        m_col (idx_col q) = q := by
      rintro ⟨q₀, q₁, q₂⟩ hq
      dsimp only at hq
      dsimp [idx_col]
      split_ifs with h
      · dsimp [m_col]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
      · exfalso; omega

    let makeTet : PKSTZ3 → Fin 6 → Fin 216 × Fin 216 × Fin 216 × Fin 216 := fun m k =>
      let qt := pkstKuhnTet m k
      (idx_col qt.1, idx_col qt.2.1, idx_col qt.2.2.1, idx_col qt.2.2.2)

    have hMakeTet_map : ∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        pkstMapTet m_col (makeTet m k) = pkstKuhnTet m k := by
      intro m k hm
      let qt := pkstKuhnTet m k
      have hqb : ∀ q ∈ pkstTetZFinset qt,
          -2 ≤ q.1 ∧ q.1 ≤ 3 ∧ -2 ≤ q.2.1 ∧ q.2.1 ≤ 3 ∧ -2 ≤ q.2.2 ∧ q.2.2 ≤ 3 := by
        intro q hq
        have hb0 := (hKuhnTet_bounds m k).2.2 q hq 0
        have hb1 := (hKuhnTet_bounds m k).2.2 q hq 1
        have hb2 := (hKuhnTet_bounds m k).2.2 q hq 2
        dsimp [zCoord] at hb0 hb1 hb2
        omega
      dsimp [pkstMapTet, makeTet]
      rw [hIdx_right qt.1 (hqb qt.1 (by simp [pkstTetZFinset])),
          hIdx_right qt.2.1 (hqb qt.2.1 (by simp [pkstTetZFinset])),
          hIdx_right qt.2.2.1 (hqb qt.2.2.1 (by simp [pkstTetZFinset])),
          hIdx_right qt.2.2.2 (hqb qt.2.2.2 (by simp [pkstTetZFinset]))]

    have hMakeTet_verts : ∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        m_col (makeTet m k).1 = (pkstKuhnTet m k).1 ∧
        m_col (makeTet m k).2.1 = (pkstKuhnTet m k).2.1 ∧
        m_col (makeTet m k).2.2.1 = (pkstKuhnTet m k).2.2.1 ∧
        m_col (makeTet m k).2.2.2 = (pkstKuhnTet m k).2.2.2 := by
      intro m k hm
      have hmap := hMakeTet_map m k hm
      exact ⟨congrArg Prod.fst hmap, congrArg (fun p => p.2.1) hmap,
             congrArg (fun p => p.2.2.1) hmap, congrArg (fun p => p.2.2.2) hmap⟩

    have hMakeTet_finset : ∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        (zhTetFinset (makeTet m k)).image m_col = pkstTetZFinset (pkstKuhnTet m k) := by
      intro m k hm
      obtain ⟨h0, h1, h2, h3⟩ := hMakeTet_verts m k hm
      simp [zhTetFinset, pkstTetZFinset, h0, h1, h2, h3]

    have hMakeTet_nodup : ∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        [(makeTet m k).1, (makeTet m k).2.1, (makeTet m k).2.2.1, (makeTet m k).2.2.2].Nodup := by
      intro m k hm
      obtain ⟨h0, h1, h2, h3⟩ := hMakeTet_verts m k hm
      refine List.Nodup.of_map m_col ?_
      simpa [h0, h1, h2, h3] using hKuhnTet_nodup m k

    let decode750 : Fin 750 → PKSTZ3 × Fin 6 := fun r =>
      ((-2 + ((r.val / 150 : ℕ) : ℤ),
        -2 + (((r.val / 30) % 5 : ℕ) : ℤ),
        -2 + (((r.val / 6) % 5 : ℕ) : ℤ)),
       ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩)

    have hDecode750_bounds : ∀ r : Fin 750,
        -2 ≤ (decode750 r).1.1 ∧ (decode750 r).1.1 ≤ 2 ∧
        -2 ≤ (decode750 r).1.2.1 ∧ (decode750 r).1.2.1 ≤ 2 ∧
        -2 ≤ (decode750 r).1.2.2 ∧ (decode750 r).1.2.2 ≤ 2 := by
      intro r; have hr := r.isLt; dsimp [decode750]; omega

    have hDecode750_inj : Function.Injective decode750 := by
      intro r₁ r₂ hEq
      have hr₁ := r₁.isLt; have hr₂ := r₂.isLt
      have h0 := congrArg (fun p => p.1.1) hEq
      have h1 := congrArg (fun p => p.1.2.1) hEq
      have h2 := congrArg (fun p => p.1.2.2) hEq
      have hk := congrArg (fun p => p.2.val) hEq
      dsimp [decode750] at h0 h1 h2 hk
      exact Fin.ext (by omega)

    have hDecode750_surj : ∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        ∃ r : Fin 750, decode750 r = (m, k) := by
      rintro ⟨m₀, m₁, m₂⟩ k hm
      dsimp only at hm
      have hk := k.isLt
      let raw := (m₀ + 2).toNat * 150 + (m₁ + 2).toNat * 30 + (m₂ + 2).toNat * 6 + k.val
      have hlt : raw < 750 := by dsimp [raw]; omega
      refine ⟨⟨raw, hlt⟩, ?_⟩
      dsimp [decode750, raw]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Fin.ext ?_) <;> dsimp only <;> omega

    let K_col : ZHCombMan3 :=
      { n := 216
        tets := (List.finRange 750).map (fun r => makeTet (decode750 r).1 (decode750 r).2) }

    let decode162 : Fin 162 → PKSTZ3 × Fin 6 := fun s =>
      ((-1 + ((s.val / 54 : ℕ) : ℤ),
        -1 + (((s.val / 18) % 3 : ℕ) : ℤ),
        -1 + (((s.val / 6) % 3 : ℕ) : ℤ)),
       ⟨s.val % 6, Nat.mod_lt _ (by decide)⟩)

    have hDecode162_bounds : ∀ s : Fin 162,
        -1 ≤ (decode162 s).1.1 ∧ (decode162 s).1.1 ≤ 1 ∧
        -1 ≤ (decode162 s).1.2.1 ∧ (decode162 s).1.2.1 ≤ 1 ∧
        -1 ≤ (decode162 s).1.2.2 ∧ (decode162 s).1.2.2 ≤ 1 := by
      intro s; have hs := s.isLt; dsimp [decode162]; omega

    have hDecode162_inj : Function.Injective decode162 := by
      intro s₁ s₂ hEq
      have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
      have h0 := congrArg (fun p => p.1.1) hEq
      have h1 := congrArg (fun p => p.1.2.1) hEq
      have h2 := congrArg (fun p => p.1.2.2) hEq
      have hk := congrArg (fun p => p.2.val) hEq
      dsimp [decode162] at h0 h1 h2 hk
      exact Fin.ext (by omega)

    have hDecode162_surj : ∀ (m : PKSTZ3) (k : Fin 6),
        -1 ≤ m.1 ∧ m.1 ≤ 1 ∧ -1 ≤ m.2.1 ∧ m.2.1 ≤ 1 ∧ -1 ≤ m.2.2 ∧ m.2.2 ≤ 1 →
        ∃ s : Fin 162, decode162 s = (m, k) := by
      rintro ⟨m₀, m₁, m₂⟩ k hm
      dsimp only at hm
      have hk := k.isLt
      let raw := (m₀ + 1).toNat * 54 + (m₁ + 1).toNat * 18 + (m₂ + 1).toNat * 6 + k.val
      have hlt : raw < 162 := by dsimp [raw]; omega
      refine ⟨⟨raw, hlt⟩, ?_⟩
      dsimp [decode162, raw]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Fin.ext ?_) <;> dsimp only <;> omega

    let Q_col : List (Fin 216 × Fin 216 × Fin 216 × Fin 216) :=
      (List.finRange 162).map (fun s => makeTet (decode162 s).1 (decode162 s).2)
    let t₀_col : Fin 216 × Fin 216 × Fin 216 × Fin 216 := makeTet (0, 0, 0) 0

    have hMem_Kcol : ∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        makeTet m k ∈ K_col.tets := by
      intro m k hm
      obtain ⟨r, hr⟩ := hDecode750_surj m k hm
      dsimp only [K_col]
      rw [List.mem_map]
      exact ⟨r, List.mem_finRange r, by rw [hr]⟩

    have hMem_Qcol : ∀ (m : PKSTZ3) (k : Fin 6),
        -1 ≤ m.1 ∧ m.1 ≤ 1 ∧ -1 ≤ m.2.1 ∧ m.2.1 ≤ 1 ∧ -1 ≤ m.2.2 ∧ m.2.2 ≤ 1 →
        makeTet m k ∈ Q_col := by
      intro m k hm
      obtain ⟨s, hs⟩ := hDecode162_surj m k hm
      dsimp only [Q_col]
      rw [List.mem_map]
      exact ⟨s, List.mem_finRange s, by rw [hs]⟩

    have hQcol_props : ∀ t ∈ Q_col, t ∈ K_col.tets ∧
        ∀ v ∈ zhTetFinset t,
          -1 ≤ (m_col v).1 ∧ (m_col v).1 ≤ 2 ∧
          -1 ≤ (m_col v).2.1 ∧ (m_col v).2.1 ≤ 2 ∧
          -1 ≤ (m_col v).2.2 ∧ (m_col v).2.2 ≤ 2 := by
      intro t ht
      dsimp only [Q_col] at ht
      rcases List.mem_map.mp ht with ⟨s, _, rfl⟩
      have hm1 := hDecode162_bounds s
      set m := (decode162 s).1
      set k := (decode162 s).2
      have hm2 : -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 := by
        omega
      refine ⟨hMem_Kcol m k hm2, ?_⟩
      intro v hv
      have hmv_mem : m_col v ∈ pkstTetZFinset (pkstKuhnTet m k) := by
        rw [← hMakeTet_finset m k hm2]
        exact Finset.mem_image_of_mem m_col hv
      have hb0 := (hKuhnTet_bounds m k).2.2 (m_col v) hmv_mem 0
      have hb1 := (hKuhnTet_bounds m k).2.2 (m_col v) hmv_mem 1
      have hb2 := (hKuhnTet_bounds m k).2.2 (m_col v) hmv_mem 2
      dsimp [zCoord] at hb0 hb1 hb2
      omega

    have hMakeTet_in_Qcol_iff : ∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        (makeTet m k ∈ Q_col ↔
          (-1 ≤ m.1 ∧ m.1 ≤ 1 ∧ -1 ≤ m.2.1 ∧ m.2.1 ≤ 1 ∧ -1 ≤ m.2.2 ∧ m.2.2 ≤ 1)) := by
      intro m k hm2
      constructor
      · intro hmem
        have hv_bds := (hQcol_props (makeTet m k) hmem).2
        have hm_eq : m_col (makeTet m k).1 = m :=
          (hMakeTet_verts m k hm2).1.trans (by fin_cases k <;> rfl)
        have h111_mem : pkstZAdd m (1, 1, 1) ∈ (zhTetFinset (makeTet m k)).image m_col := by
          rw [hMakeTet_finset m k hm2]
          exact (hKuhnTet_bounds m k).2.1
        rcases Finset.mem_image.mp h111_mem with ⟨v_top, hv_top, hv_top_eq⟩
        have hb_bot := hv_bds (makeTet m k).1 (by simp [zhTetFinset])
        have hb_top := hv_bds v_top hv_top
        rw [hm_eq] at hb_bot
        rw [hv_top_eq] at hb_top
        dsimp [pkstZAdd] at hb_top
        omega
      · exact hMem_Qcol m k

    
    let halfPt : R3 := BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2)
    let Z_buf : R3 → R3 := fun x => halfPt + (3 / 2 : ℝ) • x
    let Z_buf_inv : R3 → R3 := fun z => (2 / 3 : ℝ) • (z - halfPt)

    have hZbuf_apply : ∀ (x : R3) (i : Fin 3), Z_buf x i = 1 / 2 + (3 / 2) * x i := by
      intro x i; fin_cases i <;> simp [Z_buf, halfPt, BraidClosure.mkR3]
    have hZbuf_inv_apply : ∀ (z : R3) (i : Fin 3), Z_buf_inv z i = (2 / 3) * (z i - 1 / 2) := by
      intro z i; fin_cases i <;> simp [Z_buf_inv, halfPt, BraidClosure.mkR3]
    have hZbuf_left : ∀ x : R3, Z_buf_inv (Z_buf x) = x := by
      intro x; ext i; rw [hZbuf_inv_apply, hZbuf_apply]; ring
    have hZbuf_right : ∀ z : R3, Z_buf (Z_buf_inv z) = z := by
      intro z; ext i; rw [hZbuf_apply, hZbuf_inv_apply]; ring

    have hCont_Zbuf : Continuous Z_buf :=
      (continuous_const : Continuous fun _ : R3 => halfPt).add
        ((continuous_const : Continuous fun _ : R3 => (3 / 2 : ℝ)).smul continuous_id)
    have hCont_Zbuf_inv : Continuous Z_buf_inv :=
      ((continuous_const : Continuous fun _ : R3 => (2 / 3 : ℝ)).smul
        (continuous_id.sub (continuous_const : Continuous fun _ : R3 => halfPt)))

    have hCube1_iff_Zbuf : ∀ x : R3,
        (x ∈ closedCube3 1 ↔ ∀ i : Fin 3, -1 ≤ Z_buf x i ∧ Z_buf x i ≤ 2) ∧
        (x ∈ openCube3 1 ↔ ∀ i : Fin 3, -1 < Z_buf x i ∧ Z_buf x i < 2) := by
      intro x
      refine ⟨?_, ?_⟩
      · constructor
        · intro hx i; rw [hZbuf_apply]; rcases abs_le.mp (hx i) with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        · intro hz i; have hzi := hz i; rw [hZbuf_apply] at hzi; rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · constructor
        · intro hx i; rw [hZbuf_apply]; rcases abs_lt.mp (hx i) with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        · intro hz i; have hzi := hz i; rw [hZbuf_apply] at hzi; rw [abs_lt]; exact ⟨by linarith, by linarith⟩

    let ψ_col : R3 → (Fin 216 → ℝ) := fun x v => pkstHat (m_col v) (Z_buf x)
    let φ_col : (Fin 216 → ℝ) → R3 := fun w =>
      Z_buf_inv (∑ v : Fin 216, w v • zPt (m_col v))

    have hCont_ψcol : Continuous ψ_col :=
      continuous_pi fun v => (hCont_hat (m_col v)).comp hCont_Zbuf
    have hCont_φcol : Continuous φ_col :=
      hCont_Zbuf_inv.comp (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)

    have hBary_mem216 : ∀ (t : Fin 216 × Fin 216 × Fin 216 × Fin 216) (lam : Fin 4 → ℝ),
        (∀ j : Fin 4, 0 ≤ lam j) → (∑ j : Fin 4, lam j = 1) →
        zhTetBaryComb 216 t lam ∈ zhSimplexCarrier 216 (zhTetFinset t) := by
      intro t lam hlam0 hlam1
      refine ⟨?_, ?_, ?_⟩
      · intro i
        unfold zhTetBaryComb
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs : ∀ u : Fin 216, 0 ≤ (Pi.single u (1 : ℝ) : Fin 216 → ℝ) i := by
          intro u; simp only [Pi.single_apply]; split_ifs <;> norm_num
        nlinarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hs t.1, hs t.2.1, hs t.2.2.1, hs t.2.2.2]
      · unfold zhTetBaryComb
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs1 : ∀ u : Fin 216, ∑ i : Fin 216, (Pi.single u (1 : ℝ) : Fin 216 → ℝ) i = 1 := by
          intro u; simp
        rw [hs1, hs1, hs1, hs1]
        have h4 := Fin.sum_univ_four lam
        linarith
      · intro i hi
        unfold zhTetBaryComb
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨h1, h2, h3, h4⟩
        simp [h1, h2, h3, h4]

    have hSimp_to_bary216 : ∀ (t : Fin 216 × Fin 216 × Fin 216 × Fin 216) (w : Fin 216 → ℝ),
        [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup →
        w ∈ zhSimplexCarrier 216 (zhTetFinset t) →
        ∃ lam : Fin 4 → ℝ,
          (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ w = zhTetBaryComb 216 t lam := by
      intro t w hnd hw
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd
      rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
      let lam : Fin 4 → ℝ := ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2]
      refine ⟨lam, fun j => by fin_cases j <;> exact hw.1 _, ?_, ?_⟩
      · rw [Fin.sum_univ_four]; dsimp [lam]
        have hcard_eq : ∑ i ∈ zhTetFinset t, w i = 1 := by
          rw [← hw.2.1]
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hw.2.2 i hi
        rw [← hcard_eq]; dsimp [zhTetFinset]
        rw [Finset.sum_insert (by simp [h01, h02, h03]),
            Finset.sum_insert (by simp [h12, h13]),
            Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton]
        ring
      · ext i
        change w i =
          lam 0 * (Pi.single t.1 (1 : ℝ) : Fin 216 → ℝ) i +
          lam 1 * (Pi.single t.2.1 (1 : ℝ) : Fin 216 → ℝ) i +
          lam 2 * (Pi.single t.2.2.1 (1 : ℝ) : Fin 216 → ℝ) i +
          lam 3 * (Pi.single t.2.2.2 (1 : ℝ) : Fin 216 → ℝ) i
        dsimp [lam]; simp only [Pi.single_apply]
        by_cases hi0 : i = t.1
        · subst hi0; simp [h01, h02, h03]
        · by_cases hi1 : i = t.2.1
          · subst hi1; simp [Ne.symm h01, h12, h13]
          · by_cases hi2 : i = t.2.2.1
            · subst hi2; simp [Ne.symm h02, Ne.symm h12, h23]
            · by_cases hi3 : i = t.2.2.2
              · subst hi3; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]
              · rw [hw.2.2 i (by simp [zhTetFinset, hi0, hi1, hi2, hi3])]
                simp [hi0, hi1, hi2, hi3]

    have hSum_bary_zPt : ∀ (t : Fin 216 × Fin 216 × Fin 216 × Fin 216) (lam : Fin 4 → ℝ),
        (∑ v : Fin 216, (zhTetBaryComb 216 t lam v) • zPt (m_col v)) =
          lam 0 • zPt (m_col t.1) + lam 1 • zPt (m_col t.2.1) +
          lam 2 • zPt (m_col t.2.2.1) + lam 3 • zPt (m_col t.2.2.2) := by
      intro t lam
      have hSingle : ∀ u : Fin 216,
          (∑ v : Fin 216, ((Pi.single u (1 : ℝ) : Fin 216 → ℝ) v) • zPt (m_col v)) = zPt (m_col u) := by
        intro u; simp [Pi.single_apply]
      unfold zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, hSingle]

    have hHat_eq_bary216 : ∀ (m : PKSTZ3) (k : Fin 6) (lam : Fin 4 → ℝ),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
        let qt := pkstKuhnTet m k
        let t := makeTet m k
        let z := lam 0 • zPt qt.1 + lam 1 • zPt qt.2.1 +
                 lam 2 • zPt qt.2.2.1 + lam 3 • zPt qt.2.2.2
        (fun v : Fin 216 => pkstHat (m_col v) z) = zhTetBaryComb 216 t lam := by
      intro m k lam hm2 hlam0 hlam1 qt t z
      obtain ⟨h0, h1, h2, h3⟩ := hMakeTet_verts m k hm2
      have hnd := hMakeTet_nodup m k hm2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd
      rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
      obtain ⟨hVert, hOut⟩ := hHat_on_tet m k lam hlam0 hlam1
      funext v
      change pkstHat (m_col v) z =
        lam 0 * (Pi.single t.1 (1 : ℝ) : Fin 216 → ℝ) v +
        lam 1 * (Pi.single t.2.1 (1 : ℝ) : Fin 216 → ℝ) v +
        lam 2 * (Pi.single t.2.2.1 (1 : ℝ) : Fin 216 → ℝ) v +
        lam 3 * (Pi.single t.2.2.2 (1 : ℝ) : Fin 216 → ℝ) v
      dsimp only [qt, t, z] at *
      simp only [Pi.single_apply]
      by_cases hv0 : v = (makeTet m k).1
      · subst hv0; rw [h0]; simpa [h01, h02, h03] using hVert 0
      · by_cases hv1 : v = (makeTet m k).2.1
        · subst hv1; rw [h1]; simpa [Ne.symm h01, h12, h13] using hVert 1
        · by_cases hv2 : v = (makeTet m k).2.2.1
          · subst hv2; rw [h2]; simpa [Ne.symm h02, Ne.symm h12, h23] using hVert 2
          · by_cases hv3 : v = (makeTet m k).2.2.2
            · subst hv3; rw [h3]; simpa [Ne.symm h03, Ne.symm h13, Ne.symm h23] using hVert 3
            · have hnot : m_col v ∉ pkstTetZFinset (pkstKuhnTet m k) := by
                rw [← hMakeTet_finset m k hm2]
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
                have huv : u = v := hInj_mcol hu_eq
                subst huv
                simp [zhTetFinset, hv0, hv1, hv2, hv3] at hu
              simpa [hv0, hv1, hv2, hv3] using hOut (m_col v) hnot

    let clampBuf : ℝ → ℤ := fun r => if r < 0 then -1 else if r < 1 then 0 else 1
    have hClampBuf : ∀ r : ℝ, -1 ≤ r → r ≤ 2 →
        (-1 ≤ clampBuf r ∧ clampBuf r ≤ 1) ∧
        (0 ≤ r - (clampBuf r : ℝ) ∧ r - (clampBuf r : ℝ) ≤ 1) := by
      intro r hlo hhi
      dsimp [clampBuf]
      split_ifs with h0 h1 <;> refine ⟨by decide, ?_⟩ <;> push_cast <;> exact ⟨by linarith, by linarith⟩

    
    let eStd : Fin 3 → R3 := fun i =>
      BraidClosure.mkR3
        (if i.val = 0 then 1 else 0)
        (if i.val = 1 then 1 else 0)
        (if i.val = 2 then 1 else 0)
    have hInner_eStd : ∀ (i : Fin 3) (x : R3), inner ℝ (eStd i) x = x i := by
      intro i x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [eStd, BraidClosure.mkR3]

    let μ_of : PKSTZ3 → Fin 3 → ℝ := fun m i => (2 * (zCoord m i : ℝ) - 1) / 3
    have hZbuf_sub_eq : ∀ (x : R3) (m : PKSTZ3) (i : Fin 3),
        (Z_buf x - zPt m) i = (3 / 2) * (x i - μ_of m i) := by
      intro x m i
      change Z_buf x i - zPt m i = (3 / 2) * (x i - (2 * (zCoord m i : ℝ) - 1) / 3)
      rw [hZbuf_apply, hzPt_apply]; ring

    let cell_of : PKSTZ3 × Fin 6 → PolyCell3 := fun mk =>
      let m := mk.1
      let ax := chamberAxes mk.2
      [(- eStd ax.2.2, - μ_of m ax.2.2),
       (eStd ax.2.2 - eStd ax.2.1, μ_of m ax.2.2 - μ_of m ax.2.1),
       (eStd ax.2.1 - eStd ax.1, μ_of m ax.2.1 - μ_of m ax.1),
       (eStd ax.1, μ_of m ax.1 + 2 / 3)]

    let openPolyCellSet : PolyCell3 → Set R3 := fun H =>
      {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2}

    have hOpenPoly_isOpen : ∀ H : PolyCell3, IsOpen (openPolyCellSet H) := by
      intro H; induction H with
      | nil =>
        have hEq : openPolyCellSet [] = Set.univ := by ext x; simp [openPolyCellSet]
        rw [hEq]; exact isOpen_univ
      | cons p ps ih =>
        have hEq : openPolyCellSet (p :: ps) =
            {x : R3 | inner ℝ p.1 x < p.2} ∩ openPolyCellSet ps := by
          ext x
          change (∀ q ∈ p :: ps, inner ℝ q.1 x < q.2) ↔
            inner ℝ p.1 x < p.2 ∧ ∀ q ∈ ps, inner ℝ q.1 x < q.2
          simp only [List.mem_cons, forall_eq_or_imp]
        rw [hEq]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

    have hIntPoly_eq : ∀ H : PolyCell3, (∀ p ∈ H, p.1 ≠ 0) →
        interior (polyCellSet H) = openPolyCellSet H := by
      intro H hne
      apply Set.Subset.antisymm
      · intro x hx p hp
        obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr (hne p hp)
        have hp_ne0 : ‖p.1‖ ≠ 0 := ne_of_gt hp_pos
        let t : ℝ := r / (2 * ‖p.1‖)
        have ht_pos : 0 < t := div_pos hr (by linarith)
        have hy_ball : x + t • p.1 ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
          dsimp [t]; field_simp [hp_ne0]; linarith
        have hy_cell : x + t • p.1 ∈ polyCellSet H := interior_subset (hBall hy_ball)
        have hle : inner ℝ p.1 (x + t • p.1) ≤ p.2 := hy_cell p hp
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
        have hpos_sq : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hp_pos)
        linarith
      · exact interior_maximal (fun x hx p hp => le_of_lt (hx p hp)) (hOpenPoly_isOpen H)

    have hCell_normals_ne : ∀ (mk : PKSTZ3 × Fin 6) (p : R3 × ℝ),
        p ∈ cell_of mk → p.1 ≠ 0 := by
      rintro ⟨m, k⟩ p hp h0
      have hne := (hAxes_perm k).2
      simp only [cell_of, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · have hc := congrArg (fun v : R3 => v (chamberAxes k).2.2) h0
        fin_cases k <;> simp [chamberAxes, eStd, BraidClosure.mkR3] at hc
      · have hc := congrArg (fun v : R3 => v (chamberAxes k).2.2) h0
        fin_cases k <;> simp [chamberAxes, eStd, BraidClosure.mkR3] at hc
      · have hc := congrArg (fun v : R3 => v (chamberAxes k).2.1) h0
        fin_cases k <;> simp [chamberAxes, eStd, BraidClosure.mkR3] at hc
      · have hc := congrArg (fun v : R3 => v (chamberAxes k).1) h0
        fin_cases k <;> simp [chamberAxes, eStd, BraidClosure.mkR3] at hc

    have hCell_closed_iff : ∀ (m : PKSTZ3) (k : Fin 6) (x : R3),
        let f := Z_buf x - zPt m
        let ax := chamberAxes k
        x ∈ polyCellSet (cell_of (m, k)) ↔
          (0 ≤ f ax.2.2 ∧ f ax.2.2 ≤ f ax.2.1 ∧ f ax.2.1 ≤ f ax.1 ∧ f ax.1 ≤ 1) := by
      intro m k x f ax
      simp only [polyCellSet, cell_of, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, inner_neg_left, inner_sub_left, hInner_eStd]
      have hfc := hZbuf_sub_eq x m ax.2.2
      have hfb := hZbuf_sub_eq x m ax.2.1
      have hfa := hZbuf_sub_eq x m ax.1
      dsimp only [f] at hfc hfb hfa ⊢
      rw [hfc, hfb, hfa]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

    have hCell_open_iff : ∀ (m : PKSTZ3) (k : Fin 6) (x : R3),
        let f := Z_buf x - zPt m
        let ax := chamberAxes k
        x ∈ interior (polyCellSet (cell_of (m, k))) ↔
          (0 < f ax.2.2 ∧ f ax.2.2 < f ax.2.1 ∧ f ax.2.1 < f ax.1 ∧ f ax.1 < 1) := by
      intro m k x f ax
      rw [hIntPoly_eq (cell_of (m, k)) (hCell_normals_ne (m, k))]
      simp only [openPolyCellSet, cell_of, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, inner_neg_left, inner_sub_left, hInner_eStd]
      have hfc := hZbuf_sub_eq x m ax.2.2
      have hfb := hZbuf_sub_eq x m ax.2.1
      have hfa := hZbuf_sub_eq x m ax.1
      dsimp only [f] at hfc hfb hfa ⊢
      rw [hfc, hfb, hfa]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

    let cells_162 : List PolyCell3 := (List.finRange 162).map (fun s => cell_of (decode162 s))

    have hPart_162 : IsPolyCellPartition (closedCube3 1) cells_162 := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨s, _, rfl⟩
        have hWit : ∀ (m : PKSTZ3) (k : Fin 6), (interior (polyCellSet (cell_of (m, k)))).Nonempty := by
          intro m k
          let ax := chamberAxes k
          let fw : R3 := (3 / 4 : ℝ) • eStd ax.1 + (1 / 2 : ℝ) • eStd ax.2.1 + (1 / 4 : ℝ) • eStd ax.2.2
          let xw : R3 := Z_buf_inv (zPt m + fw)
          refine ⟨xw, (hCell_open_iff m k xw).mpr ?_⟩
          have hsub : Z_buf xw - zPt m = fw := by dsimp [xw]; rw [hZbuf_right]; abel
          rw [hsub]
          fin_cases k <;> simp [ax, chamberAxes, fw, eStd, BraidClosure.mkR3] <;> norm_num
        exact hWit (decode162 s).1 (decode162 s).2
      · intro i j hij
        have hiL : i.val < (List.finRange 162).length := by simpa [cells_162] using i.isLt
        have hjL : j.val < (List.finRange 162).length := by simpa [cells_162] using j.isLt
        change Disjoint
          (interior (polyCellSet (((List.finRange 162).map (fun s => cell_of (decode162 s)))[i.val]'i.isLt)))
          (interior (polyCellSet (((List.finRange 162).map (fun s => cell_of (decode162 s)))[j.val]'j.isLt)))
        rw [List.getElem_map, List.getElem_map]
        set s₁ := (List.finRange 162)[i.val]'hiL
        set s₂ := (List.finRange 162)[j.val]'hjL
        have hs_ne : s₁ ≠ s₂ := fun hEq =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_finRange 162)).mp hEq))
        have hmk_ne : decode162 s₁ ≠ decode162 s₂ := fun hEq => hs_ne (hDecode162_inj hEq)
        set m₁ := (decode162 s₁).1; set k₁ := (decode162 s₁).2
        set m₂ := (decode162 s₂).1; set k₂ := (decode162 s₂).2
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have ho₁ := (hCell_open_iff m₁ k₁ x).mp hx₁
        have ho₂ := (hCell_open_iff m₂ k₂ x).mp hx₂
        have hBox₁ : ∀ r : Fin 3, (zCoord m₁ r : ℝ) < Z_buf x r ∧ Z_buf x r < (zCoord m₁ r : ℝ) + 1 := by
          intro r
          rcases (hAxes_perm k₁).1 r with rfl | rfl | rfl
          · have hsub : (Z_buf x - zPt m₁) (chamberAxes k₁).1 =
                Z_buf x (chamberAxes k₁).1 - (zCoord m₁ (chamberAxes k₁).1 : ℝ) := by
              rw [PiLp.sub_apply, hzPt_apply]
            exact ⟨by linarith [ho₁.1, ho₁.2.1, ho₁.2.2.1], by linarith [ho₁.2.2.2]⟩
          · have hsub : (Z_buf x - zPt m₁) (chamberAxes k₁).2.1 =
                Z_buf x (chamberAxes k₁).2.1 - (zCoord m₁ (chamberAxes k₁).2.1 : ℝ) := by
              rw [PiLp.sub_apply, hzPt_apply]
            exact ⟨by linarith [ho₁.1, ho₁.2.1], by linarith [ho₁.2.2.1, ho₁.2.2.2]⟩
          · have hsub : (Z_buf x - zPt m₁) (chamberAxes k₁).2.2 =
                Z_buf x (chamberAxes k₁).2.2 - (zCoord m₁ (chamberAxes k₁).2.2 : ℝ) := by
              rw [PiLp.sub_apply, hzPt_apply]
            exact ⟨by linarith [ho₁.1], by linarith [ho₁.2.1, ho₁.2.2.1, ho₁.2.2.2]⟩
        have hBox₂ : ∀ r : Fin 3, (zCoord m₂ r : ℝ) < Z_buf x r ∧ Z_buf x r < (zCoord m₂ r : ℝ) + 1 := by
          intro r
          rcases (hAxes_perm k₂).1 r with rfl | rfl | rfl
          · have hsub : (Z_buf x - zPt m₂) (chamberAxes k₂).1 =
                Z_buf x (chamberAxes k₂).1 - (zCoord m₂ (chamberAxes k₂).1 : ℝ) := by
              rw [PiLp.sub_apply, hzPt_apply]
            exact ⟨by linarith [ho₂.1, ho₂.2.1, ho₂.2.2.1], by linarith [ho₂.2.2.2]⟩
          · have hsub : (Z_buf x - zPt m₂) (chamberAxes k₂).2.1 =
                Z_buf x (chamberAxes k₂).2.1 - (zCoord m₂ (chamberAxes k₂).2.1 : ℝ) := by
              rw [PiLp.sub_apply, hzPt_apply]
            exact ⟨by linarith [ho₂.1, ho₂.2.1], by linarith [ho₂.2.2.1, ho₂.2.2.2]⟩
          · have hsub : (Z_buf x - zPt m₂) (chamberAxes k₂).2.2 =
                Z_buf x (chamberAxes k₂).2.2 - (zCoord m₂ (chamberAxes k₂).2.2 : ℝ) := by
              rw [PiLp.sub_apply, hzPt_apply]
            exact ⟨by linarith [ho₂.1], by linarith [ho₂.2.1, ho₂.2.2.1, ho₂.2.2.2]⟩
        have hm_eq : m₁ = m₂ := by
          apply hzCoord_ext; intro r
          have h12 : (zCoord m₁ r : ℝ) < (zCoord m₂ r : ℝ) + 1 := lt_trans (hBox₁ r).1 (hBox₂ r).2
          have h21 : (zCoord m₂ r : ℝ) < (zCoord m₁ r : ℝ) + 1 := lt_trans (hBox₂ r).1 (hBox₁ r).2
          have hz12 : zCoord m₁ r < zCoord m₂ r + 1 := by exact_mod_cast h12
          have hz21 : zCoord m₂ r < zCoord m₁ r + 1 := by exact_mod_cast h21
          omega
        have hk_ne : k₁ ≠ k₂ := fun hk_eq => hmk_ne (Prod.ext hm_eq hk_eq)
        rw [hm_eq] at ho₁
        have hOpen_disj : ∀ (f : R3) (ka kb : Fin 6), ka ≠ kb →
            (0 < f (chamberAxes ka).2.2 ∧ f (chamberAxes ka).2.2 < f (chamberAxes ka).2.1 ∧
              f (chamberAxes ka).2.1 < f (chamberAxes ka).1 ∧ f (chamberAxes ka).1 < 1) →
            (0 < f (chamberAxes kb).2.2 ∧ f (chamberAxes kb).2.2 < f (chamberAxes kb).2.1 ∧
              f (chamberAxes kb).2.1 < f (chamberAxes kb).1 ∧ f (chamberAxes kb).1 < 1) →
            False := by
          intro f ka kb hne ha hb
          fin_cases ka <;> fin_cases kb <;>
            simp only [Fin.isValue, chamberAxes] at hne ha hb <;>
            first | exact hne rfl | linarith
        exact hOpen_disj (Z_buf x - zPt m₂) k₁ k₂ hk_ne ho₁ ho₂
      · ext x
        change x ∈ closedCube3 1 ↔ ∃ H ∈ cells_162, x ∈ polyCellSet H
        simp only [cells_162, List.mem_map, List.mem_finRange, true_and]
        constructor
        · intro hx
          have hz := (hCube1_iff_Zbuf x).1.mp hx
          let m : PKSTZ3 := (clampBuf (Z_buf x 0), clampBuf (Z_buf x 1), clampBuf (Z_buf x 2))
          have hc0 := hClampBuf (Z_buf x 0) (hz 0).1 (hz 0).2
          have hc1 := hClampBuf (Z_buf x 1) (hz 1).1 (hz 1).2
          have hc2 := hClampBuf (Z_buf x 2) (hz 2).1 (hz 2).2
          have hf_unit : ∀ r : Fin 3, 0 ≤ (Z_buf x - zPt m) r ∧ (Z_buf x - zPt m) r ≤ 1 := by
            intro r; rw [PiLp.sub_apply, hzPt_apply]
            fin_cases r <;> dsimp [m, zCoord] <;> [exact hc0.2; exact hc1.2; exact hc2.2]
          obtain ⟨k, hk_ord⟩ := hUnitCube_kuhn (Z_buf x - zPt m) hf_unit
          obtain ⟨s, hs⟩ := hDecode162_surj m k ⟨hc0.1.1, hc0.1.2, hc1.1.1, hc1.1.2, hc2.1.1, hc2.1.2⟩
          exact ⟨cell_of (m, k), ⟨s, by rw [hs]⟩, (hCell_closed_iff m k x).mpr hk_ord⟩
        · rintro ⟨_, ⟨s, rfl⟩, hx⟩
          have hm1 := hDecode162_bounds s
          set m := (decode162 s).1; set k := (decode162 s).2
          have hc_ord := (hCell_closed_iff m k x).mp hx
          refine (hCube1_iff_Zbuf x).1.mpr (fun r => ?_)
          have hm_z : -1 ≤ zCoord m r ∧ zCoord m r ≤ 1 := by
            fin_cases r <;> dsimp [zCoord] <;> omega
          have hm_r : (-1 : ℝ) ≤ (zCoord m r : ℝ) ∧ (zCoord m r : ℝ) ≤ 1 :=
            ⟨by exact_mod_cast hm_z.1, by exact_mod_cast hm_z.2⟩
          have hf_r : 0 ≤ Z_buf x r - (zCoord m r : ℝ) ∧ Z_buf x r - (zCoord m r : ℝ) ≤ 1 := by
            rcases (hAxes_perm k).1 r with rfl | rfl | rfl
            · have hsub : (Z_buf x - zPt m) (chamberAxes k).1 =
                  Z_buf x (chamberAxes k).1 - (zCoord m (chamberAxes k).1 : ℝ) := by
                rw [PiLp.sub_apply, hzPt_apply]
              exact ⟨by linarith [hc_ord.1, hc_ord.2.1, hc_ord.2.2.1], by linarith [hc_ord.2.2.2]⟩
            · have hsub : (Z_buf x - zPt m) (chamberAxes k).2.1 =
                  Z_buf x (chamberAxes k).2.1 - (zCoord m (chamberAxes k).2.1 : ℝ) := by
                rw [PiLp.sub_apply, hzPt_apply]
              exact ⟨by linarith [hc_ord.1, hc_ord.2.1], by linarith [hc_ord.2.2.1, hc_ord.2.2.2]⟩
            · have hsub : (Z_buf x - zPt m) (chamberAxes k).2.2 =
                  Z_buf x (chamberAxes k).2.2 - (zCoord m (chamberAxes k).2.2 : ℝ) := by
                rw [PiLp.sub_apply, hzPt_apply]
              exact ⟨by linarith [hc_ord.1], by linarith [hc_ord.2.1, hc_ord.2.2.1, hc_ord.2.2.2]⟩
          exact ⟨by linarith, by linarith⟩

    let chamberLin : Fin 6 → R3 → Fin 4 → ℝ := fun k u =>
      match k.val with
      | 0 => ![- u 0, u 0 - u 1, u 1 - u 2, u 2]
      | 1 => ![- u 1, u 1 - u 2, u 2 - u 0, u 0]
      | 2 => ![- u 2, u 2 - u 0, u 0 - u 1, u 1]
      | 3 => ![- u 0, u 0 - u 2, u 1, u 2 - u 1]
      | 4 => ![- u 2, u 2 - u 1, u 0, u 1 - u 0]
      | _ => ![- u 1, u 1 - u 0, u 2, u 0 - u 2]

    have hChamber_split : ∀ (k : Fin 6) (u c : R3),
        chamberBary k (u + c) = chamberLin k u + chamberBary k c := by
      intro k u c; ext j
      fin_cases k <;> fin_cases j <;> simp [chamberBary, chamberLin] <;> ring

    have hChamberLin_add : ∀ (k : Fin 6) (u₁ u₂ : R3),
        chamberLin k (u₁ + u₂) = chamberLin k u₁ + chamberLin k u₂ := by
      intro k u₁ u₂; ext j
      fin_cases k <;> fin_cases j <;> simp [chamberLin] <;> ring

    have hChamberLin_smul : ∀ (k : Fin 6) (r : ℝ) (u : R3),
        chamberLin k (r • u) = r • chamberLin k u := by
      intro k r u; ext j
      fin_cases k <;> fin_cases j <;> simp [chamberLin] <;> ring

    have hBaryComb_add : ∀ (t : Fin 216 × Fin 216 × Fin 216 × Fin 216) (l₁ l₂ : Fin 4 → ℝ),
        zhTetBaryComb 216 t (l₁ + l₂) = zhTetBaryComb 216 t l₁ + zhTetBaryComb 216 t l₂ := by
      intro t l₁ l₂; ext v; unfold zhTetBaryComb; simp [add_mul]; ring

    have hBaryComb_smul : ∀ (t : Fin 216 × Fin 216 × Fin 216 × Fin 216) (r : ℝ) (l : Fin 4 → ℝ),
        zhTetBaryComb 216 t (r • l) = r • zhTetBaryComb 216 t l := by
      intro t r l; ext v; unfold zhTetBaryComb; simp [mul_add, mul_assoc]

    have hPA_ψcol : IsZHChartPAOn (closedCube3 1) ψ_col := by
      refine ⟨hCont_ψcol.continuousOn, cells_162, hPart_162, ?_⟩
      intro H hH
      dsimp only [cells_162] at hH
      rcases List.mem_map.mp hH with ⟨s, _, rfl⟩
      have hm1 := hDecode162_bounds s
      set m := (decode162 s).1; set k := (decode162 s).2
      have hm2 : -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 := by
        omega
      let t := makeTet m k
      let L_mk : R3 →ₗ[ℝ] (Fin 216 → ℝ) :=
        { toFun := fun x => zhTetBaryComb 216 t (chamberLin k ((3 / 2 : ℝ) • x))
          map_add' := fun x y => by rw [smul_add, hChamberLin_add, hBaryComb_add]
          map_smul' := fun r x => by
            dsimp only [RingHom.id_apply]
            rw [smul_comm (3 / 2 : ℝ) r x, hChamberLin_smul, hBaryComb_smul] }
      let c_mk : Fin 216 → ℝ := zhTetBaryComb 216 t (chamberBary k (halfPt - zPt m))
      let A_mk : R3 →ᵃ[ℝ] (Fin 216 → ℝ) := L_mk.toAffineMap + AffineMap.const ℝ R3 c_mk
      refine ⟨A_mk, fun x hx => ?_⟩
      have hc_ord := (hCell_closed_iff m k x).mp hx
      let f := Z_buf x - zPt m
      let lam := chamberBary k f
      have hlam0 : ∀ j : Fin 4, 0 ≤ lam j :=
        hBary_nonneg k f hc_ord.1 hc_ord.2.1 hc_ord.2.2.1 hc_ord.2.2.2
      obtain ⟨hlam1, hrec⟩ := hBary_recon m k f
      have hz_eq : zPt m + f = Z_buf x := by dsimp [f]; abel
      rw [hz_eq] at hrec
      have hψ_eq : ψ_col x = zhTetBaryComb 216 t lam := by
        change (fun v => pkstHat (m_col v) (Z_buf x)) = zhTetBaryComb 216 t lam
        rw [hrec]
        exact hHat_eq_bary216 m k lam hm2 hlam0 hlam1
      have hf_split : f = (3 / 2 : ℝ) • x + (halfPt - zPt m) := by dsimp [f, Z_buf]; abel
      have hA_eq : A_mk x = zhTetBaryComb 216 t lam := by
        change L_mk x + c_mk = zhTetBaryComb 216 t (chamberBary k f)
        rw [hf_split, hChamber_split, hBaryComb_add]
        rfl
      exact hψ_eq.trans hA_eq.symm

    
    let L_t0 : R3 →ₗ[ℝ] R3 :=
      { toFun := fun u =>
          BraidClosure.mkR3 ((2 / 3) * (u 0 + u 1 + u 2)) ((2 / 3) * (u 1 + u 2)) ((2 / 3) * u 2)
        map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun r u => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    let c_t0 : R3 := BraidClosure.mkR3 (-1 / 3) (-1 / 3) (-1 / 3)
    let A_t0 : R3 →ᵃ[ℝ] R3 := L_t0.toAffineMap + AffineMap.const ℝ R3 c_t0

    have hAt0_apply : ∀ u : R3,
        A_t0 u = BraidClosure.mkR3
          ((2 / 3) * (u 0 + u 1 + u 2) - 1 / 3)
          ((2 / 3) * (u 1 + u 2) - 1 / 3)
          ((2 / 3) * u 2 - 1 / 3) := by
      intro u; ext i
      change L_t0 u i + c_t0 i = _
      fin_cases i <;> simp [L_t0, c_t0, BraidClosure.mkR3] <;> ring

    have hInj_At0 : Function.Injective A_t0 := by
      let inv_At0 : R3 → R3 := fun x =>
        BraidClosure.mkR3 ((3 / 2) * (x 0 - x 1)) ((3 / 2) * (x 1 - x 2)) ((3 / 2) * x 2 + 1 / 2)
      refine Function.LeftInverse.injective (g := inv_At0) (fun u => ?_)
      ext i; rw [hAt0_apply]; fin_cases i <;> simp [inv_At0, BraidClosure.mkR3] <;> ring

    
    refine ⟨K_col, m_col, Q_col, t₀_col, ψ_col, φ_col, A_t0, ?_⟩
    dsimp only
    let B_col := {w : Fin K_col.n → ℝ | ∃ t ∈ Q_col, w ∈ zhSimplexCarrier K_col.n (zhTetFinset t)}
    let E_col := {w : Fin K_col.n → ℝ | ∃ t ∈ K_col.tets, t ∉ Q_col ∧ w ∈ zhSimplexCarrier K_col.n (zhTetFinset t)}

    have hΨ_mem_and_left : ∀ x ∈ closedCube3 1, ψ_col x ∈ B_col ∧ φ_col (ψ_col x) = x := by
      intro x hx
      have hz := (hCube1_iff_Zbuf x).1.mp hx
      let z := Z_buf x
      let m : PKSTZ3 := (clampBuf (z 0), clampBuf (z 1), clampBuf (z 2))
      have hc0 := hClampBuf (z 0) (hz 0).1 (hz 0).2
      have hc1 := hClampBuf (z 1) (hz 1).1 (hz 1).2
      have hc2 := hClampBuf (z 2) (hz 2).1 (hz 2).2
      have hm1 : -1 ≤ m.1 ∧ m.1 ≤ 1 ∧ -1 ≤ m.2.1 ∧ m.2.1 ≤ 1 ∧ -1 ≤ m.2.2 ∧ m.2.2 ≤ 1 :=
        ⟨hc0.1.1, hc0.1.2, hc1.1.1, hc1.1.2, hc2.1.1, hc2.1.2⟩
      have hm2 : -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 := by
        omega
      let f := z - zPt m
      have hf_unit : ∀ r : Fin 3, 0 ≤ f r ∧ f r ≤ 1 := by
        intro r; dsimp [f]; simp only [hzPt_apply]
        fin_cases r <;> dsimp [m, zCoord] <;> [exact hc0.2; exact hc1.2; exact hc2.2]
      obtain ⟨k, hk_ord⟩ := hUnitCube_kuhn f hf_unit
      let lam := chamberBary k f
      have hlam0 : ∀ j : Fin 4, 0 ≤ lam j :=
        hBary_nonneg k f hk_ord.1 hk_ord.2.1 hk_ord.2.2.1 hk_ord.2.2.2
      obtain ⟨hlam1, hrec⟩ := hBary_recon m k f
      have hz_eq : zPt m + f = z := by dsimp [f]; abel
      rw [hz_eq] at hrec
      let t := makeTet m k
      have hψ_eq : ψ_col x = zhTetBaryComb 216 t lam := by
        change (fun v => pkstHat (m_col v) z) = zhTetBaryComb 216 t lam
        rw [hrec]
        exact hHat_eq_bary216 m k lam hm2 hlam0 hlam1
      obtain ⟨h0, h1, h2, h3⟩ := hMakeTet_verts m k hm2
      refine ⟨⟨t, hMem_Qcol m k hm1, by rw [hψ_eq]; exact hBary_mem216 t lam hlam0 hlam1⟩, ?_⟩
      dsimp [φ_col]
      rw [hψ_eq, hSum_bary_zPt, h0, h1, h2, h3, ← hrec]
      exact hZbuf_left x

    have hΦ_mem_and_right : ∀ w ∈ B_col, φ_col w ∈ closedCube3 1 ∧ ψ_col (φ_col w) = w := by
      rintro w ⟨t, htQ, hw⟩
      dsimp only [Q_col] at htQ
      rcases List.mem_map.mp htQ with ⟨s, _, rfl⟩
      have hm1 := hDecode162_bounds s
      set m := (decode162 s).1; set k := (decode162 s).2
      have hm2 : -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 := by
        omega
      obtain ⟨lam, hlam0, hlam1, rfl⟩ := hSimp_to_bary216 (makeTet m k) w (hMakeTet_nodup m k hm2) hw
      have hsum4 : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
        simpa [Fin.sum_univ_four, add_assoc] using hlam1
      obtain ⟨h0, h1, h2, h3⟩ := hMakeTet_verts m k hm2
      let qt := pkstKuhnTet m k
      let z := lam 0 • zPt qt.1 + lam 1 • zPt qt.2.1 + lam 2 • zPt qt.2.2.1 + lam 3 • zPt qt.2.2.2
      have hsum_eq : (∑ v : Fin 216, (zhTetBaryComb 216 (makeTet m k) lam v) • zPt (m_col v)) = z := by
        rw [hSum_bary_zPt, h0, h1, h2, h3]
      have hz_bds : ∀ i : Fin 3, -1 ≤ z i ∧ z i ≤ 2 := by
        intro i
        have hq0 := (hKuhnTet_bounds m k).2.2 qt.1 (by simp [qt, pkstTetZFinset]) i
        have hq1 := (hKuhnTet_bounds m k).2.2 qt.2.1 (by simp [qt, pkstTetZFinset]) i
        have hq2 := (hKuhnTet_bounds m k).2.2 qt.2.2.1 (by simp [qt, pkstTetZFinset]) i
        have hq3 := (hKuhnTet_bounds m k).2.2 qt.2.2.2 (by simp [qt, pkstTetZFinset]) i
        have hm_i : -1 ≤ zCoord m i ∧ zCoord m i ≤ 1 := by
          fin_cases i <;> dsimp [zCoord] <;> omega
        have hr0 : (-1 : ℝ) ≤ (zCoord qt.1 i : ℝ) ∧ (zCoord qt.1 i : ℝ) ≤ 2 :=
          ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ zCoord qt.1 i),
           by exact_mod_cast (by omega : zCoord qt.1 i ≤ 2)⟩
        have hr1 : (-1 : ℝ) ≤ (zCoord qt.2.1 i : ℝ) ∧ (zCoord qt.2.1 i : ℝ) ≤ 2 :=
          ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ zCoord qt.2.1 i),
           by exact_mod_cast (by omega : zCoord qt.2.1 i ≤ 2)⟩
        have hr2 : (-1 : ℝ) ≤ (zCoord qt.2.2.1 i : ℝ) ∧ (zCoord qt.2.2.1 i : ℝ) ≤ 2 :=
          ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ zCoord qt.2.2.1 i),
           by exact_mod_cast (by omega : zCoord qt.2.2.1 i ≤ 2)⟩
        have hr3 : (-1 : ℝ) ≤ (zCoord qt.2.2.2 i : ℝ) ∧ (zCoord qt.2.2.2 i : ℝ) ≤ 2 :=
          ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ zCoord qt.2.2.2 i),
           by exact_mod_cast (by omega : zCoord qt.2.2.2 i ≤ 2)⟩
        dsimp [z]
        simp only [hzPt_apply]
        exact ⟨by nlinarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3],
               by nlinarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3]⟩
      have hφ_eq : φ_col (zhTetBaryComb 216 (makeTet m k) lam) = Z_buf_inv z := by
        dsimp [φ_col]; rw [hsum_eq]
      refine ⟨?_, ?_⟩
      · rw [hφ_eq]
        refine (hCube1_iff_Zbuf (Z_buf_inv z)).1.mpr ?_
        rw [hZbuf_right]; exact hz_bds
      · rw [hφ_eq]
        change (fun v => pkstHat (m_col v) (Z_buf (Z_buf_inv z))) = _
        rw [hZbuf_right]
        exact hHat_eq_bary216 m k lam hm2 hlam0 hlam1

    refine ⟨hInj_mcol, ?_, ?_, hBounds_col, ?_, ?_, hQcol_props, ?_, ?_,
            hPA_ψcol, hCont_φcol.continuousOn,
            fun x hx => (hΨ_mem_and_left x hx).1,
            fun w hw => (hΦ_mem_and_right w hw).1,
            fun x hx => (hΨ_mem_and_left x hx).2,
            fun w hw => (hΦ_mem_and_right w hw).2,
            ?_, hInj_At0, ?_, ?_⟩
    
    · dsimp [K_col]
      rw [List.map_map]
      refine List.Nodup.map ?_ (List.nodup_finRange 750)
      intro r₁ r₂ hEq
      dsimp [Function.comp] at hEq
      have hImgEq := congrArg (Finset.image m_col) hEq
      rw [hMakeTet_finset _ _ (hDecode750_bounds r₁),
          hMakeTet_finset _ _ (hDecode750_bounds r₂)] at hImgEq
      obtain ⟨hm_eq, hk_eq⟩ := hZFinset_inj _ _ _ _ hImgEq
      exact hDecode750_inj (Prod.ext hm_eq hk_eq)
    
    · intro v
      let q := m_col v
      have hq := hBounds_col v
      let m : PKSTZ3 := (min q.1 2, min q.2.1 2, min q.2.2 2)
      have hm2 : -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 := by
        dsimp [m, q] at *; omega
      have hd0 : q.1 = m.1 ∨ q.1 = m.1 + 1 := by dsimp [m, q] at *; omega
      have hd1 : q.2.1 = m.2.1 ∨ q.2.1 = m.2.1 + 1 := by dsimp [m, q] at *; omega
      have hd2 : q.2.2 = m.2.2 ∨ q.2.2 = m.2.2 + 1 := by dsimp [m, q] at *; omega
      obtain ⟨k, hq_in⟩ : ∃ k : Fin 6, q ∈ pkstTetZFinset (pkstKuhnTet m k) := by
        rcases m with ⟨m₀, m₁, m₂⟩; rcases q with ⟨q₀, q₁, q₂⟩
        dsimp only at hd0 hd1 hd2
        rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl
        · exact ⟨0, by simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd]⟩
        · exact ⟨2, by simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd]⟩
        · exact ⟨1, by simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd]⟩
        · exact ⟨1, by simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd]⟩
        · exact ⟨0, by simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd]⟩
        · exact ⟨2, by simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd]⟩
        · exact ⟨0, by simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd]⟩
        · exact ⟨0, by simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd]⟩
      rw [← hMakeTet_finset m k hm2] at hq_in
      rcases Finset.mem_image.mp hq_in with ⟨u, hu, hu_eq⟩
      have huv : u = v := hInj_mcol hu_eq
      subst huv
      exact ⟨makeTet m k, hMem_Kcol m k hm2, hu⟩
    
    · intro t ht
      dsimp only [K_col] at ht
      rcases List.mem_map.mp ht with ⟨r, _, rfl⟩
      exact ⟨(decode750 r).1, (decode750 r).2,
        hMakeTet_map (decode750 r).1 (decode750 r).2 (hDecode750_bounds r)⟩
    
    · intro m k hm2
      exact ⟨makeTet m k, hMem_Kcol m k hm2, hMakeTet_map m k hm2⟩
    
    · exact hMem_Qcol (0, 0, 0) 0 (by dsimp only; omega)
    
    · exact hMakeTet_map (0, 0, 0) 0 (by dsimp only; omega)
    
    · ext w
      constructor
      · rintro ⟨hwB, ⟨t₂, ht₂_K, ht₂_notQ, hw₂⟩⟩
        obtain ⟨hx_c1, hx_right⟩ := hΦ_mem_and_right w hwB
        set x := φ_col w
        refine ⟨x, ⟨hx_c1, ?_⟩, hx_right⟩
        intro hx_o1
        have hz_open := (hCube1_iff_Zbuf x).2.mp hx_o1
        dsimp only [K_col] at ht₂_K
        rcases List.mem_map.mp ht₂_K with ⟨r, _, rfl⟩
        have hm₂ := hDecode750_bounds r
        set m₂ := (decode750 r).1; set k₂ := (decode750 r).2
        have hm₂_out : ¬ (-1 ≤ m₂.1 ∧ m₂.1 ≤ 1 ∧ -1 ≤ m₂.2.1 ∧ m₂.2.1 ≤ 1 ∧ -1 ≤ m₂.2.2 ∧ m₂.2.2 ≤ 1) :=
          fun hm1 => ht₂_notQ (hMem_Qcol m₂ k₂ hm1)
        obtain ⟨lam₂, hlam₂0, hlam₂1, hw_eq₂⟩ :=
          hSimp_to_bary216 (makeTet m₂ k₂) w (hMakeTet_nodup m₂ k₂ hm₂) hw₂
        have hsum4 : lam₂ 0 + lam₂ 1 + lam₂ 2 + lam₂ 3 = 1 := by
          simpa [Fin.sum_univ_four, add_assoc] using hlam₂1
        obtain ⟨h0, h1, h2, h3⟩ := hMakeTet_verts m₂ k₂ hm₂
        let qt₂ := pkstKuhnTet m₂ k₂
        have hz_eq : Z_buf x =
            lam₂ 0 • zPt qt₂.1 + lam₂ 1 • zPt qt₂.2.1 +
            lam₂ 2 • zPt qt₂.2.2.1 + lam₂ 3 • zPt qt₂.2.2.2 := by
          dsimp [x, φ_col]
          rw [hZbuf_right, hw_eq₂, hSum_bary_zPt, h0, h1, h2, h3]
        have hExtreme : ∃ i₀ : Fin 3, zCoord m₂ i₀ = -2 ∨ zCoord m₂ i₀ = 2 := by
          by_cases h_i0 : -1 ≤ m₂.1 ∧ m₂.1 ≤ 1
          · by_cases h_i1 : -1 ≤ m₂.2.1 ∧ m₂.2.1 ≤ 1
            · exact ⟨2, by dsimp [zCoord]; omega⟩
            · exact ⟨1, by dsimp [zCoord]; omega⟩
          · exact ⟨0, by dsimp [zCoord]; omega⟩
        obtain ⟨i₀, hi₀⟩ := hExtreme
        have hq0 := (hKuhnTet_bounds m₂ k₂).2.2 qt₂.1 (by simp [qt₂, pkstTetZFinset]) i₀
        have hq1 := (hKuhnTet_bounds m₂ k₂).2.2 qt₂.2.1 (by simp [qt₂, pkstTetZFinset]) i₀
        have hq2 := (hKuhnTet_bounds m₂ k₂).2.2 qt₂.2.2.1 (by simp [qt₂, pkstTetZFinset]) i₀
        have hq3 := (hKuhnTet_bounds m₂ k₂).2.2 qt₂.2.2.2 (by simp [qt₂, pkstTetZFinset]) i₀
        have hzi₀ := congrArg (fun v : R3 => v i₀) hz_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hzPt_apply] at hzi₀
        rcases hi₀ with hneg2 | hpos2
        · have hr0 : (zCoord qt₂.1 i₀ : ℝ) ≤ -1 := by exact_mod_cast (by omega : zCoord qt₂.1 i₀ ≤ -1)
          have hr1 : (zCoord qt₂.2.1 i₀ : ℝ) ≤ -1 := by exact_mod_cast (by omega : zCoord qt₂.2.1 i₀ ≤ -1)
          have hr2 : (zCoord qt₂.2.2.1 i₀ : ℝ) ≤ -1 := by exact_mod_cast (by omega : zCoord qt₂.2.2.1 i₀ ≤ -1)
          have hr3 : (zCoord qt₂.2.2.2 i₀ : ℝ) ≤ -1 := by exact_mod_cast (by omega : zCoord qt₂.2.2.2 i₀ ≤ -1)
          have hle : Z_buf x i₀ ≤ -1 := by nlinarith [hlam₂0 0, hlam₂0 1, hlam₂0 2, hlam₂0 3]
          linarith [(hz_open i₀).1]
        · have hr0 : (2 : ℝ) ≤ (zCoord qt₂.1 i₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ zCoord qt₂.1 i₀)
          have hr1 : (2 : ℝ) ≤ (zCoord qt₂.2.1 i₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ zCoord qt₂.2.1 i₀)
          have hr2 : (2 : ℝ) ≤ (zCoord qt₂.2.2.1 i₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ zCoord qt₂.2.2.1 i₀)
          have hr3 : (2 : ℝ) ≤ (zCoord qt₂.2.2.2 i₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ zCoord qt₂.2.2.2 i₀)
          have hge : 2 ≤ Z_buf x i₀ := by nlinarith [hlam₂0 0, hlam₂0 1, hlam₂0 2, hlam₂0 3]
          linarith [(hz_open i₀).2]
      · rintro ⟨x, ⟨hx_c1, hx_not_o1⟩, rfl⟩
        refine ⟨(hΨ_mem_and_left x hx_c1).1, ?_⟩
        let z := Z_buf x
        have hz_c := (hCube1_iff_Zbuf x).1.mp hx_c1
        have hz_no : ¬ ∀ i : Fin 3, -1 < z i ∧ z i < 2 :=
          fun ho => hx_not_o1 ((hCube1_iff_Zbuf x).2.mpr ho)
        push Not at hz_no
        obtain ⟨i₀, hi₀_bdry⟩ := hz_no
        let clampExt : ℝ → ℤ := fun r =>
          if r ≤ -1 then -2 else if r < 0 then -1 else if r < 1 then 0 else if r < 2 then 1 else 2
        have hClampExt : ∀ r : ℝ, -1 ≤ r → r ≤ 2 →
            (-2 ≤ clampExt r ∧ clampExt r ≤ 2) ∧
            (0 ≤ r - (clampExt r : ℝ) ∧ r - (clampExt r : ℝ) ≤ 1) ∧
            ((r ≤ -1 ∨ 2 ≤ r) → (clampExt r = -2 ∨ clampExt r = 2)) := by
          intro r hlo hhi
          dsimp [clampExt]
          split_ifs with h1 h2 h3 h4
          · refine ⟨by decide, ?_, fun _ => Or.inl rfl⟩; push_cast; exact ⟨by linarith, by linarith⟩
          · refine ⟨by decide, ?_, fun h => by rcases h with h | h <;> linarith⟩; push_cast; exact ⟨by linarith, by linarith⟩
          · refine ⟨by decide, ?_, fun h => by rcases h with h | h <;> linarith⟩; push_cast; exact ⟨by linarith, by linarith⟩
          · refine ⟨by decide, ?_, fun h => by rcases h with h | h <;> linarith⟩; push_cast; exact ⟨by linarith, by linarith⟩
          · refine ⟨by decide, ?_, fun _ => Or.inr rfl⟩; push_cast; exact ⟨by linarith, by linarith⟩
        let m_ext : PKSTZ3 := (clampExt (z 0), clampExt (z 1), clampExt (z 2))
        have he0 := hClampExt (z 0) (hz_c 0).1 (hz_c 0).2
        have he1 := hClampExt (z 1) (hz_c 1).1 (hz_c 1).2
        have he2 := hClampExt (z 2) (hz_c 2).1 (hz_c 2).2
        have hm_ext2 :
            -2 ≤ m_ext.1 ∧ m_ext.1 ≤ 2 ∧ -2 ≤ m_ext.2.1 ∧ m_ext.2.1 ≤ 2 ∧
            -2 ≤ m_ext.2.2 ∧ m_ext.2.2 ≤ 2 :=
          ⟨he0.1.1, he0.1.2, he1.1.1, he1.1.2, he2.1.1, he2.1.2⟩
        let f_ext := z - zPt m_ext
        have hf_ext_unit : ∀ r : Fin 3, 0 ≤ f_ext r ∧ f_ext r ≤ 1 := by
          intro r; dsimp [f_ext]; simp only [hzPt_apply]
          fin_cases r <;> dsimp [m_ext, zCoord] <;> [exact he0.2.1; exact he1.2.1; exact he2.2.1]
        obtain ⟨k_ext, hk_ext_ord⟩ := hUnitCube_kuhn f_ext hf_ext_unit
        let lam_ext := chamberBary k_ext f_ext
        have hlam_ext0 : ∀ j : Fin 4, 0 ≤ lam_ext j :=
          hBary_nonneg k_ext f_ext hk_ext_ord.1 hk_ext_ord.2.1 hk_ext_ord.2.2.1 hk_ext_ord.2.2.2
        obtain ⟨hlam_ext1, hrec_ext⟩ := hBary_recon m_ext k_ext f_ext
        have hz_ext_eq : zPt m_ext + f_ext = z := by dsimp [f_ext]; abel
        rw [hz_ext_eq] at hrec_ext
        let t_ext := makeTet m_ext k_ext
        have hψ_ext_eq : ψ_col x = zhTetBaryComb 216 t_ext lam_ext := by
          change (fun v => pkstHat (m_col v) z) = zhTetBaryComb 216 t_ext lam_ext
          rw [hrec_ext]
          exact hHat_eq_bary216 m_ext k_ext lam_ext hm_ext2 hlam_ext0 hlam_ext1
        have ht_notQ : t_ext ∉ Q_col := by
          rw [hMakeTet_in_Qcol_iff m_ext k_ext hm_ext2]
          intro hm1
          have hbdry_or : z i₀ ≤ -1 ∨ 2 ≤ z i₀ := by
            by_cases hgt : -1 < z i₀
            · exact Or.inr (hi₀_bdry hgt)
            · exact Or.inl (not_lt.mp hgt)
          fin_cases i₀
          · rcases he0.2.2 hbdry_or with h | h <;> dsimp [m_ext] at hm1 <;> omega
          · rcases he1.2.2 hbdry_or with h | h <;> dsimp [m_ext] at hm1 <;> omega
          · rcases he2.2.2 hbdry_or with h | h <;> dsimp [m_ext] at hm1 <;> omega
        exact ⟨t_ext, hMem_Kcol m_ext k_ext hm_ext2, ht_notQ,
          by rw [hψ_ext_eq]; exact hBary_mem216 t_ext lam_ext hlam_ext0 hlam_ext1⟩
    
    · rintro _ ⟨u, ⟨hu0, hu1, hu2, husum⟩, rfl⟩ i
      rw [hAt0_apply]
      fin_cases i <;> dsimp [BraidClosure.mkR3] <;> rw [abs_lt] <;> exact ⟨by linarith, by linarith⟩
    
    · rintro u ⟨hu0, hu1, hu2, husum⟩
      let lam_u : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
      have hlam_u0 : ∀ j : Fin 4, 0 ≤ lam_u j := by
        intro j; fin_cases j <;> dsimp [lam_u] <;> linarith
      have hlam_u1 : ∑ j : Fin 4, lam_u j = 1 := by
        rw [Fin.sum_univ_four]; dsimp [lam_u]; ring
      let qt₀ := pkstKuhnTet (0, 0, 0) 0
      have hZ_At0 : Z_buf (A_t0 u) =
          lam_u 0 • zPt qt₀.1 + lam_u 1 • zPt qt₀.2.1 +
          lam_u 2 • zPt qt₀.2.2.1 + lam_u 3 • zPt qt₀.2.2.2 := by
        ext i; rw [hZbuf_apply, hAt0_apply]
        fin_cases i <;> simp [lam_u, qt₀, pkstKuhnTet, pkstZAdd, zPt, BraidClosure.mkR3] <;> ring
      change (fun v => pkstHat (m_col v) (Z_buf (A_t0 u))) = zhTetBaryComb 216 t₀_col lam_u
      rw [hZ_At0]
      exact hHat_eq_bary216 (0, 0, 0) 0 lam_u (by dsimp only; omega) hlam_u0 hlam_u1


theorem etale_pullback_kuhn_raw_complex : ∀ (h h_inv : R3 → R3) (ι₃ : Torus3 → R3)
      (K_col : ZHCombMan3) (m_col : Fin K_col.n → PKSTZ3)
      (Q_col : List (Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n)),
      let M_imm := (Metric.closedBall pbtcPunctureCenter (1 / 32))ᶜ
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      ContinuousOn ι₃ M_imm →
      Set.MapsTo ι₃ M_imm (openCube3 2) →
      (∀ x ∈ closedCube3 (1 / 8), ι₃ (torus3Proj x) = x) →
      (∀ x ∈ closedCube3 (1 / 8), 3 / 8 ≤ dist (torus3Proj x) pbtcPunctureCenter) →
      (∀ p ∈ M_imm,
        ∃ (U : Set Torus3) (ψ_loc : R3 → Torus3),
          IsOpen U ∧ p ∈ U ∧ U ⊆ M_imm ∧
          IsOpen (ι₃ '' U) ∧
          ContinuousOn ψ_loc (ι₃ '' U) ∧
          (∀ q ∈ U, ψ_loc (ι₃ q) = q) ∧
          (∀ y ∈ ι₃ '' U, ι₃ (ψ_loc y) = y)) →
      Function.Injective m_col →
      (K_col.tets.map zhTetFinset).Nodup →
      (∀ v : Fin K_col.n, ∃ t ∈ K_col.tets, v ∈ zhTetFinset t) →
      (∀ v : Fin K_col.n,
        -2 ≤ (m_col v).1 ∧ (m_col v).1 ≤ 3 ∧
        -2 ≤ (m_col v).2.1 ∧ (m_col v).2.1 ≤ 3 ∧
        -2 ≤ (m_col v).2.2 ∧ (m_col v).2.2 ≤ 3) →
      (∀ t ∈ K_col.tets, ∃ (m : PKSTZ3) (k : Fin 6), pkstMapTet m_col t = pkstKuhnTet m k) →
      (∀ (m : PKSTZ3) (k : Fin 6),
        -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 →
        ∃ t ∈ K_col.tets, pkstMapTet m_col t = pkstKuhnTet m k) →
      (∀ t ∈ Q_col, t ∈ K_col.tets ∧
        ∀ v ∈ zhTetFinset t,
          -1 ≤ (m_col v).1 ∧ (m_col v).1 ≤ 2 ∧
          -1 ≤ (m_col v).2.1 ∧ (m_col v).2.1 ≤ 2 ∧
          -1 ≤ (m_col v).2.2 ∧ (m_col v).2.2 ≤ 2) →
      (∀ (c₀ : R3) (ε : ℝ), 0 < ε →
        (∀ y : R3, ∃ (m : PKSTZ3) (k : Fin 6), y ∈ pkstTetHull c₀ ε (pkstKuhnTet m k)) ∧
        (∀ (m₁ m₂ : PKSTZ3) (k₁ k₂ : Fin 6) (lam₁ lam₂ : Fin 4 → ℝ),
          (∀ j, 0 ≤ lam₁ j) → (∑ j, lam₁ j = 1) →
          (∀ j, 0 ≤ lam₂ j) → (∑ j, lam₂ j = 1) →
          (let qt₁ := pkstKuhnTet m₁ k₁
           let qt₂ := pkstKuhnTet m₂ k₂
           lam₁ 0 • pkstGridPt c₀ ε qt₁.1 + lam₁ 1 • pkstGridPt c₀ ε qt₁.2.1 +
             lam₁ 2 • pkstGridPt c₀ ε qt₁.2.2.1 + lam₁ 3 • pkstGridPt c₀ ε qt₁.2.2.2 =
           lam₂ 0 • pkstGridPt c₀ ε qt₂.1 + lam₂ 1 • pkstGridPt c₀ ε qt₂.2.1 +
             lam₂ 2 • pkstGridPt c₀ ε qt₂.2.2.1 + lam₂ 3 • pkstGridPt c₀ ε qt₂.2.2.2 →
           (pkstTetZFinset qt₁ = pkstTetZFinset qt₂ → m₁ = m₂ ∧ k₁ = k₂ ∧ lam₁ = lam₂) ∧
           (∀ j₁ : Fin 4, 0 < lam₁ j₁ →
             (![qt₁.1, qt₁.2.1, qt₁.2.2.1, qt₁.2.2.2] j₁) ∈ pkstTetZFinset qt₂)))) →
      ∃ (ε : ℝ)
        (K_raw : ZHCombMan3)
        (m_of : Fin K_raw.n → PKSTZ3)
        (ι_col : Fin K_col.n → Fin K_raw.n)
        (Φ_raw : (Fin K_raw.n → ℝ) → Torus3)
        (Φ_raw_inv : Torus3 → (Fin K_raw.n → ℝ)),
        0 < ε ∧
        (K_raw.tets.map zhTetFinset).Nodup ∧
        (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ zhTetFinset t) ∧
        (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 ∧
          ∃ (m : PKSTZ3) (k : Fin 6), pkstMapTet m_of t = pkstKuhnTet m k) ∧
        (∀ v : Fin K_raw.n,
          13 / 256 < dist (Φ_raw (Pi.single v 1)) pbtcPunctureCenter →
          IsPKSTFullStar24 K_raw m_of v) ∧
        (∀ t ∈ K_raw.tets, ∀ v ∈ zhTetFinset t,
          ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
            |dist (Φ_raw w) pbtcPunctureCenter -
              dist (Φ_raw (Pi.single v 1)) pbtcPunctureCenter| < 1 / 512) ∧
        ContinuousOn Φ_raw K_raw.carrier ∧
        ContinuousOn Φ_raw_inv (Φ_raw '' K_raw.carrier) ∧
        Set.MapsTo Φ_raw_inv (Φ_raw '' K_raw.carrier) K_raw.carrier ∧
        (∀ w ∈ K_raw.carrier, Φ_raw_inv (Φ_raw w) = w) ∧
        (∀ p ∈ Φ_raw '' K_raw.carrier, Φ_raw (Φ_raw_inv p) = p) ∧
        (∀ p : Torus3, 1 / 16 ≤ dist p pbtcPunctureCenter →
          ∃ t ∈ K_raw.tets, ∃ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
            Φ_raw w = p ∧
            ∀ v ∈ zhTetFinset t,
              31 / 512 < dist (Φ_raw (Pi.single v 1)) pbtcPunctureCenter) ∧
        Function.Injective ι_col ∧
        (∀ v : Fin K_col.n,
          m_of (ι_col v) = m_col v ∧
          Φ_raw (Pi.single (ι_col v) 1) ∈ torus3Proj '' openCube3 (1 / 16)) ∧
        (∀ t ∈ K_col.tets, pbtcMapTet ι_col t ∈ K_raw.tets) ∧
        (∀ t_raw ∈ K_raw.tets,
          (∃ t_q ∈ Q_col, ∃ v_q ∈ zhTetFinset t_q, ι_col v_q ∈ zhTetFinset t_raw) →
          ∃ t_c ∈ K_col.tets, t_raw = pbtcMapTet ι_col t_c) ∧
        (∀ (t_c : Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n),
          t_c ∈ K_col.tets →
          ∀ lam : Fin 4 → ℝ, (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
            let y_lam :=
              lam 0 • pkstGridPt (h 0) ε (m_col t_c.1) +
              lam 1 • pkstGridPt (h 0) ε (m_col t_c.2.1) +
              lam 2 • pkstGridPt (h 0) ε (m_col t_c.2.2.1) +
              lam 3 • pkstGridPt (h 0) ε (m_col t_c.2.2.2)
            h_inv y_lam ∈ openCube3 (1 / 16) ∧
            Φ_raw (zhTetBaryComb K_raw.n (pbtcMapTet ι_col t_c) lam) =
              torus3Proj (h_inv y_lam)) :=
by
  classical
  intro h h_inv ι₃ K_col m_col Q_col M_imm
    hCont_h hCont_hinv hLeft_h hRight_h
    hCont_ι₃ hMaps_ι₃ hSec_ι₃ hOrigin_sep hLoc_ι₃
    hInj_mcol _hNodup_col hNoOrph_col hBounds_col hTets_col hCover_col hQcol hKuhn

  
  
  
  let ψ : Torus3 → R3 := fun p => h (ι₃ p)
  let s₀ : R3 → Torus3 := fun y => torus3Proj (h_inv y)

  have hCont_ψ : ContinuousOn ψ M_imm :=
    hCont_h.comp_continuousOn hCont_ι₃

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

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
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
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

  
  have hLoc_ψ : ∀ p ∈ M_imm,
      ∃ (U : Set Torus3) (ξ : R3 → Torus3),
        IsOpen U ∧ p ∈ U ∧ U ⊆ M_imm ∧
        IsOpen (ψ '' U) ∧
        ContinuousOn ξ (ψ '' U) ∧
        (∀ q ∈ U, ξ (ψ q) = q) ∧
        (∀ y ∈ ψ '' U, ξ y ∈ U ∧ ψ (ξ y) = y) := by
    intro p hp
    obtain ⟨U, ψ_loc, hOpenU, hpU, hU_sub, hOpenImg, hContLoc, hLeftLoc, hRightLoc⟩ :=
      hLoc_ι₃ p hp
    let ξ : R3 → Torus3 := fun y => ψ_loc (h_inv y)
    have hImg_eq : ψ '' U = h_inv ⁻¹' (ι₃ '' U) := by
      ext y
      constructor
      · rintro ⟨q, hqU, rfl⟩
        change h_inv (h (ι₃ q)) ∈ ι₃ '' U
        rw [hLeft_h]
        exact Set.mem_image_of_mem ι₃ hqU
      · rintro ⟨q, hqU, hEq⟩
        refine ⟨q, hqU, ?_⟩
        change h (ι₃ q) = y
        rw [hEq, hRight_h]
    have hOpen_ψU : IsOpen (ψ '' U) := by
      rw [hImg_eq]
      exact hOpenImg.preimage hCont_hinv
    have hMaps_hinv : Set.MapsTo h_inv (ψ '' U) (ι₃ '' U) := by
      intro y hy
      rwa [hImg_eq] at hy
    have hCont_ξ : ContinuousOn ξ (ψ '' U) :=
      hContLoc.comp hCont_hinv.continuousOn hMaps_hinv
    refine ⟨U, ξ, hOpenU, hpU, hU_sub, hOpen_ψU, hCont_ξ, ?_, ?_⟩
    · intro q hqU
      dsimp [ξ, ψ]
      rw [hLeft_h]
      exact hLeftLoc q hqU
    · rintro y ⟨q, hqU, rfl⟩
      have hξq : ξ (ψ q) = q := by
        dsimp [ξ, ψ]; rw [hLeft_h]; exact hLeftLoc q hqU
      rw [hξq]
      exact ⟨hqU, rfl⟩

  
  have hSecUniq : ∀ {S : Set R3} {y₀ : R3} {s₁ s₂ : R3 → Torus3},
      IsPreconnected S →
      y₀ ∈ S →
      ContinuousOn s₁ S →
      ContinuousOn s₂ S →
      Set.MapsTo s₁ S M_imm →
      Set.MapsTo s₂ S M_imm →
      (∀ y ∈ S, ψ (s₁ y) = y) →
      (∀ y ∈ S, ψ (s₂ y) = y) →
      s₁ y₀ = s₂ y₀ →
      ∀ y ∈ S, s₁ y = s₂ y := by
    intro S y₀ s₁ s₂ hPreS hy₀ hCont₁ hCont₂ hMaps₁ hMaps₂ hSec₁ hSec₂ hEq₀
    haveI : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp hPreS
    let f₁ : ↥S → Torus3 := fun x => s₁ x.1
    let f₂ : ↥S → Torus3 := fun x => s₂ x.1
    have hf₁ : Continuous f₁ := hCont₁.comp_continuous continuous_subtype_val (fun x => x.2)
    have hf₂ : Continuous f₂ := hCont₂.comp_continuous continuous_subtype_val (fun x => x.2)
    let E : Set ↥S := {x : ↥S | f₁ x = f₂ x}
    have hClosed_E : IsClosed E := isClosed_eq hf₁ hf₂
    have hOpen_E : IsOpen E := by
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      have hx_eq : s₁ x.1 = s₂ x.1 := hx
      have hp_mem : s₁ x.1 ∈ M_imm := hMaps₁ x.2
      obtain ⟨U_p, ξ_p, hOpenUp, hpUp, _, _, _, hLeft_ξp, _⟩ := hLoc_ψ (s₁ x.1) hp_mem
      let W : Set ↥S := f₁ ⁻¹' U_p ∩ f₂ ⁻¹' U_p
      have hOpenW : IsOpen W := (hOpenUp.preimage hf₁).inter (hOpenUp.preimage hf₂)
      have hxW : x ∈ W := ⟨hpUp, by change s₂ x.1 ∈ U_p; rwa [← hx_eq]⟩
      refine ⟨W, ?_, hOpenW, hxW⟩
      rintro z ⟨hz₁, hz₂⟩
      change s₁ z.1 = s₂ z.1
      calc
        s₁ z.1 = ξ_p (ψ (s₁ z.1)) := (hLeft_ξp _ hz₁).symm
        _ = ξ_p z.1 := by rw [hSec₁ z.1 z.2]
        _ = ξ_p (ψ (s₂ z.1)) := by rw [hSec₂ z.1 z.2]
        _ = s₂ z.1 := hLeft_ξp _ hz₂
    have hE_ne : E.Nonempty := ⟨⟨y₀, hy₀⟩, hEq₀⟩
    have hE_univ : E = Set.univ := IsClopen.eq_univ ⟨hClosed_E, hOpen_E⟩ hE_ne
    intro y hy
    have hmem : (⟨y, hy⟩ : ↥S) ∈ E := by rw [hE_univ]; trivial
    exact hmem

  
  have hZeroCube2 : (0 : R3) ∈ closedCube3 2 := by
    intro i; simp
  obtain ⟨x_max, _, hx_max⟩ :=
    (hCompactCube 2).exists_isMaxOn ⟨0, hZeroCube2⟩
      (hCont_h.dist continuous_const).continuousOn
  have hx_max' : ∀ x ∈ closedCube3 2, dist (h x) (h 0) ≤ dist (h x_max) (h 0) :=
    isMaxOn_iff.mp hx_max
  let R_ψ : ℝ := max (dist (h x_max) (h 0)) 1
  have hRψ_pos : 0 < R_ψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBound_ψ : ∀ p ∈ M_imm, dist (ψ p) (h 0) ≤ R_ψ := by
    intro p hp
    have hι_mem : ι₃ p ∈ closedCube3 2 := fun i => le_of_lt (hMaps_ι₃ hp i)
    exact le_trans (hx_max' (ι₃ p) hι_mem) (le_max_left _ _)

  
  let C_amb : Set Torus3 := {p : Torus3 | 9 / 256 ≤ dist p pbtcPunctureCenter}
  have hClosed_Camb : IsClosed C_amb :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hComp_Camb : IsCompact C_amb := hClosed_Camb.isCompact
  have hCamb_sub_M : C_amb ⊆ M_imm := by
    intro p hp
    have hp' : 9 / 256 ≤ dist p pbtcPunctureCenter := hp
    change p ∉ Metric.closedBall pbtcPunctureCenter (1 / 32)
    rw [Metric.mem_closedBall, not_le]
    linarith

  have hChart_i : ∀ i : ↥C_amb,
      ∃ (U' : Set Torus3) (ξ : R3 → Torus3) (r : ℝ),
        0 < r ∧
        IsOpen U' ∧ i.1 ∈ U' ∧ U' ⊆ M_imm ∧
        IsOpen (U' ∩ ψ ⁻¹' Metric.ball (ψ i.1) r) ∧
        ContinuousOn ξ (ψ '' U') ∧
        (∀ q ∈ U', ξ (ψ q) = q) ∧
        (∀ y ∈ ψ '' U', ξ y ∈ U' ∧ ψ (ξ y) = y) ∧
        (∀ q₁ ∈ U', ∀ q₂ ∈ U',
          |dist q₁ pbtcPunctureCenter - dist q₂ pbtcPunctureCenter| < 1 / 1024) ∧
        Metric.ball (ψ i.1) (2 * r) ⊆ ψ '' U' := by
    intro i
    obtain ⟨U, ξ, hOpenU, hiU, hU_sub, hOpenImgU, hContξ, hLeftξ, hRightξ⟩ :=
      hLoc_ψ i.1 (hCamb_sub_M i.2)
    let U' : Set Torus3 :=
      U ∩ {q : Torus3 | |dist q pbtcPunctureCenter - dist i.1 pbtcPunctureCenter| < 1 / 2048}
    have hOpen_osc : IsOpen {q : Torus3 |
        |dist q pbtcPunctureCenter - dist i.1 pbtcPunctureCenter| < 1 / 2048} :=
      isOpen_lt (((continuous_id.dist continuous_const).sub continuous_const).abs) continuous_const
    have hOpenU' : IsOpen U' := hOpenU.inter hOpen_osc
    have hiU' : i.1 ∈ U' := by
      refine ⟨hiU, ?_⟩
      change |dist i.1 pbtcPunctureCenter - dist i.1 pbtcPunctureCenter| < 1 / 2048
      norm_num
    have hU'_sub_U : U' ⊆ U := Set.inter_subset_left
    have hU'_sub_M : U' ⊆ M_imm := hU'_sub_U.trans hU_sub
    have hImgU'_eq : ψ '' U' = (ψ '' U) ∩ ξ ⁻¹' U' := by
      ext y
      constructor
      · rintro ⟨q, hqU', rfl⟩
        exact ⟨Set.mem_image_of_mem ψ (hU'_sub_U hqU'),
          by change ξ (ψ q) ∈ U'; rwa [hLeftξ q (hU'_sub_U hqU')]⟩
      · rintro ⟨hyImg, hyPre⟩
        rcases hRightξ y hyImg with ⟨_, hψξ⟩
        exact ⟨ξ y, hyPre, hψξ⟩
    have hOpenImgU' : IsOpen (ψ '' U') := by
      rw [hImgU'_eq]
      exact hContξ.isOpen_inter_preimage hOpenImgU hOpenU'
    have hψi_mem : ψ i.1 ∈ ψ '' U' := Set.mem_image_of_mem ψ hiU'
    obtain ⟨ρ, hρ_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpenImgU' (ψ i.1) hψi_mem
    let r : ℝ := ρ / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hOpenW : IsOpen (U' ∩ ψ ⁻¹' Metric.ball (ψ i.1) r) :=
      (hCont_ψ.mono hU'_sub_M).isOpen_inter_preimage hOpenU' Metric.isOpen_ball
    refine ⟨U', ξ, r, hr_pos, hOpenU', hiU', hU'_sub_M, hOpenW,
      hContξ.mono (Set.image_mono hU'_sub_U),
      fun q hq => hLeftξ q (hU'_sub_U hq),
      ?_, ?_, ?_⟩
    · rintro y ⟨q, hqU', rfl⟩
      rw [hLeftξ q (hU'_sub_U hqU')]
      exact ⟨hqU', rfl⟩
    · intro q₁ hq₁ q₂ hq₂
      have h1' : |dist q₁ pbtcPunctureCenter - dist i.1 pbtcPunctureCenter| < 1 / 2048 := hq₁.2
      have h2' : |dist q₂ pbtcPunctureCenter - dist i.1 pbtcPunctureCenter| < 1 / 2048 := hq₂.2
      have h1 := abs_lt.mp h1'
      have h2 := abs_lt.mp h2'
      rw [abs_lt]
      constructor <;> linarith
    · have h2r : 2 * r = ρ := by dsimp [r]; ring
      rwa [h2r]

  let chU : ↥C_amb → Set Torus3 := fun i => Classical.choose (hChart_i i)
  let chξ : ↥C_amb → (R3 → Torus3) := fun i => Classical.choose (Classical.choose_spec (hChart_i i))
  let chR : ↥C_amb → ℝ := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hChart_i i)))
  have hCh_spec : ∀ i : ↥C_amb,
      0 < chR i ∧
      IsOpen (chU i) ∧ i.1 ∈ chU i ∧ chU i ⊆ M_imm ∧
      IsOpen (chU i ∩ ψ ⁻¹' Metric.ball (ψ i.1) (chR i)) ∧
      ContinuousOn (chξ i) (ψ '' chU i) ∧
      (∀ q ∈ chU i, chξ i (ψ q) = q) ∧
      (∀ y ∈ ψ '' chU i, chξ i y ∈ chU i ∧ ψ (chξ i y) = y) ∧
      (∀ q₁ ∈ chU i, ∀ q₂ ∈ chU i,
        |dist q₁ pbtcPunctureCenter - dist q₂ pbtcPunctureCenter| < 1 / 1024) ∧
      Metric.ball (ψ i.1) (2 * chR i) ⊆ ψ '' chU i :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hChart_i i)))

  let W_cov : ↥C_amb → Set Torus3 := fun i => chU i ∩ ψ ⁻¹' Metric.ball (ψ i.1) (chR i)
  have hCov_Camb : C_amb ⊆ ⋃ i : ↥C_amb, W_cov i := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    exact ⟨(hCh_spec ⟨p, hp⟩).2.2.1, Metric.mem_ball_self (hCh_spec ⟨p, hp⟩).1⟩

  obtain ⟨I_fin, hSubcov⟩ :=
    hComp_Camb.elim_finite_subcover W_cov (fun i => (hCh_spec i).2.2.2.2.1) hCov_Camb

  let charts : List (Set Torus3 × (R3 → Torus3)) :=
    I_fin.toList.map (fun i => (chU i, chξ i))
  let η_E : ℝ := I_fin.toList.foldr (fun i acc => min (chR i) acc) 1

  have hFold_min : ∀ L : List ↥C_amb,
      0 < L.foldr (fun i acc => min (chR i) acc) 1 ∧
      ∀ i ∈ L, L.foldr (fun i acc => min (chR i) acc) 1 ≤ chR i := by
    intro L
    induction L with
    | nil =>
      refine ⟨zero_lt_one, ?_⟩
      intro _ hi; cases hi
    | cons a as ih =>
      dsimp only [List.foldr_cons]
      refine ⟨lt_min (hCh_spec a).1 ih.1, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih.2 i hmem)

  have hηE_pos : 0 < η_E := (hFold_min I_fin.toList).1
  have hCharts_props : ∀ c ∈ charts,
      c.1 ⊆ M_imm ∧
      ContinuousOn c.2 (ψ '' c.1) ∧
      (∀ q ∈ c.1, c.2 (ψ q) = q) ∧
      (∀ y ∈ ψ '' c.1, c.2 y ∈ c.1 ∧ ψ (c.2 y) = y) ∧
      (∀ q₁ ∈ c.1, ∀ q₂ ∈ c.1,
        |dist q₁ pbtcPunctureCenter - dist q₂ pbtcPunctureCenter| < 1 / 1024) := by
    rintro c hc
    rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
    rcases hCh_spec i with ⟨_, _, _, hSubM, _, hCont, hLeft, hRight, hOsc, _⟩
    exact ⟨hSubM, hCont, hLeft, hRight, hOsc⟩

  have hCharts_cover : ∀ p : Torus3, 9 / 256 ≤ dist p pbtcPunctureCenter →
      ∃ c ∈ charts, p ∈ c.1 ∧ Metric.ball (ψ p) η_E ⊆ ψ '' c.1 := by
    intro p hp
    have hp_union := hSubcov hp
    simp only [Set.mem_iUnion, exists_prop] at hp_union
    obtain ⟨i, hi_fin, hp_Wi⟩ := hp_union
    have hi_list : i ∈ I_fin.toList := Finset.mem_toList.mpr hi_fin
    refine ⟨(chU i, chξ i), List.mem_map.mpr ⟨i, hi_list, rfl⟩, hp_Wi.1, ?_⟩
    intro y hy
    have hy_dist : dist y (ψ p) < η_E := Metric.mem_ball.mp hy
    have hp_dist : dist (ψ p) (ψ i.1) < chR i := Metric.mem_ball.mp hp_Wi.2
    have hη_le : η_E ≤ chR i := (hFold_min I_fin.toList).2 i hi_list
    have hy_2r : y ∈ Metric.ball (ψ i.1) (2 * chR i) := by
      rw [Metric.mem_ball]
      calc
        dist y (ψ i.1) ≤ dist y (ψ p) + dist (ψ p) (ψ i.1) := dist_triangle _ _ _
        _ < η_E + chR i := add_lt_add hy_dist hp_dist
        _ ≤ 2 * chR i := by linarith
    exact (hCh_spec i).2.2.2.2.2.2.2.2.2 hy_2r

  
  have hCont_torusProj : Continuous torus3Proj := by
    have hq : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
      QuotientAddGroup.continuous_mk
    exact (hq.comp (hCont_coord 0)).prodMk
      ((hq.comp (hCont_coord 1)).prodMk (hq.comp (hCont_coord 2)))
  have hCont_s₀ : Continuous s₀ := hCont_torusProj.comp hCont_hinv

  have hOpen_origPre : IsOpen (h_inv ⁻¹' openCube3 (1 / 16)) :=
    (hOpenCube (1 / 16)).preimage hCont_hinv
  have hh0_mem : h 0 ∈ h_inv ⁻¹' openCube3 (1 / 16) := by
    change h_inv (h 0) ∈ openCube3 (1 / 16)
    rw [hLeft_h 0]
    intro i; simp
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hOpen_origPre (h 0) hh0_mem
  let δ_orig : ℝ := δ₁ / 2
  have hδorig_pos : 0 < δ_orig := by dsimp [δ_orig]; linarith
  have hOrig_props : ∀ y ∈ Metric.closedBall (h 0) δ_orig,
      h_inv y ∈ openCube3 (1 / 16) ∧
      3 / 8 ≤ dist (s₀ y) pbtcPunctureCenter ∧
      s₀ y ∈ M_imm ∧
      ψ (s₀ y) = y := by
    intro y hy
    have hy_ball : y ∈ Metric.ball (h 0) δ₁ := by
      rw [Metric.mem_ball]
      have hy' : dist y (h 0) ≤ δ₁ / 2 := Metric.mem_closedBall.mp hy
      linarith
    have hx16 : h_inv y ∈ openCube3 (1 / 16) := hδ₁_ball hy_ball
    have hx8 : h_inv y ∈ closedCube3 (1 / 8) :=
      fun i => le_trans (le_of_lt (hx16 i)) (by norm_num)
    have hsep : 3 / 8 ≤ dist (s₀ y) pbtcPunctureCenter := hOrigin_sep (h_inv y) hx8
    have hmemM : s₀ y ∈ M_imm := by
      change s₀ y ∉ Metric.closedBall pbtcPunctureCenter (1 / 32)
      rw [Metric.mem_closedBall, not_le]
      linarith
    have hψs₀ : ψ (s₀ y) = y := by
      change h (ι₃ (torus3Proj (h_inv y))) = y
      rw [hSec_ι₃ (h_inv y) hx8, hRight_h y]
    exact ⟨hx16, hsep, hmemM, hψs₀⟩

  
  
  
  let ε : ℝ := (1 / 16 : ℝ) * min η_E δ_orig
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hmin : 0 < min η_E δ_orig := lt_min hηE_pos hδorig_pos
    linarith
  have h2ε_lt_ηE : 2 * ε < η_E := by
    have hle : min η_E δ_orig ≤ η_E := min_le_left _ _
    dsimp [ε]; linarith
  have h8ε_le_δorig : 8 * ε ≤ δ_orig := by
    have hle : min η_E δ_orig ≤ δ_orig := min_le_right _ _
    dsimp [ε]; linarith

  let W_ε : PKSTZ3 → R3 := pkstGridPt (h 0) ε
  let qtVert : (PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3) → Fin 4 → PKSTZ3 :=
    fun qt => ![qt.1, qt.2.1, qt.2.2.1, qt.2.2.2]

  have hGridDiff : ∀ m : PKSTZ3,
      (W_ε m - h 0) 0 = ε * ((m.1 : ℝ) - 3 / 4) ∧
      (W_ε m - h 0) 1 = ε * ((m.2.1 : ℝ) - 1 / 2) ∧
      (W_ε m - h 0) 2 = ε * ((m.2.2 : ℝ) - 1 / 4) := by
    intro m
    dsimp [W_ε, pkstGridPt]
    rw [add_sub_cancel_left]
    refine ⟨?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3]

  have hInj_Wε : Function.Injective W_ε := by
    intro m₁ m₂ hEq
    have hSub : W_ε m₁ - h 0 = W_ε m₂ - h 0 := by rw [hEq]
    have h0 : (W_ε m₁ - h 0) 0 = (W_ε m₂ - h 0) 0 := congrArg (fun x : R3 => x 0) hSub
    have h1 : (W_ε m₁ - h 0) 1 = (W_ε m₂ - h 0) 1 := congrArg (fun x : R3 => x 1) hSub
    have h2 : (W_ε m₁ - h 0) 2 = (W_ε m₂ - h 0) 2 := congrArg (fun x : R3 => x 2) hSub
    rw [(hGridDiff m₁).1, (hGridDiff m₂).1] at h0
    rw [(hGridDiff m₁).2.1, (hGridDiff m₂).2.1] at h1
    rw [(hGridDiff m₁).2.2, (hGridDiff m₂).2.2] at h2
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    have hr0 : (m₁.1 : ℝ) = (m₂.1 : ℝ) := by linarith [mul_left_cancel₀ hε_ne h0]
    have hr1 : (m₁.2.1 : ℝ) = (m₂.2.1 : ℝ) := by linarith [mul_left_cancel₀ hε_ne h1]
    have hr2 : (m₁.2.2 : ℝ) = (m₂.2.2 : ℝ) := by linarith [mul_left_cancel₀ hε_ne h2]
    rcases m₁ with ⟨a₁, b₁, d₁⟩
    rcases m₂ with ⟨a₂, b₂, d₂⟩
    exact Prod.ext (Int.cast_inj.mp hr0) (Prod.ext (Int.cast_inj.mp hr1) (Int.cast_inj.mp hr2))

  
  let B_grid : ℤ := ⌈R_ψ / ε⌉ + 2
  let axis_grid : Finset ℤ := Finset.Icc (-B_grid) B_grid
  let M_box : List PKSTZ3 := (axis_grid ×ˢ (axis_grid ×ˢ axis_grid)).toList
  have hMbox_cover : ∀ m : PKSTZ3, dist (W_ε m) (h 0) ≤ R_ψ → m ∈ M_box := by
    intro m hm_dist
    rw [dist_eq_norm] at hm_dist
    have hceil : R_ψ / ε ≤ (⌈R_ψ / ε⌉ : ℝ) := Int.le_ceil (R_ψ / ε)
    have hR_pos : 0 ≤ R_ψ / ε := div_nonneg (le_of_lt hRψ_pos) (le_of_lt hε_pos)
    have hB_cast : (B_grid : ℝ) = (⌈R_ψ / ε⌉ : ℝ) + 2 := by dsimp [B_grid]; push_cast; ring
    have hCoord_le : ∀ i : Fin 3, |(W_ε m - h 0) i| ≤ R_ψ := by
      intro i
      have hi : |(W_ε m - h 0) i| ≤ ‖W_ε m - h 0‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (W_ε m - h 0) i
      exact le_trans hi hm_dist
    have hc0 := hCoord_le 0; rw [(hGridDiff m).1, abs_mul, abs_of_pos hε_pos] at hc0
    have hc1 := hCoord_le 1; rw [(hGridDiff m).2.1, abs_mul, abs_of_pos hε_pos] at hc1
    have hc2 := hCoord_le 2; rw [(hGridDiff m).2.2, abs_mul, abs_of_pos hε_pos] at hc2
    have hd0 : |(m.1 : ℝ) - 3 / 4| ≤ R_ψ / ε := (le_div_iff₀' hε_pos).mpr hc0
    have hd1 : |(m.2.1 : ℝ) - 1 / 2| ≤ R_ψ / ε := (le_div_iff₀' hε_pos).mpr hc1
    have hd2 : |(m.2.2 : ℝ) - 1 / 4| ≤ R_ψ / ε := (le_div_iff₀' hε_pos).mpr hc2
    have hb0 : (-B_grid : ℤ) ≤ m.1 ∧ m.1 ≤ B_grid := by
      constructor <;> (rw [← @Int.cast_le ℝ]; push_cast; rw [hB_cast]; linarith [abs_le.mp hd0])
    have hb1 : (-B_grid : ℤ) ≤ m.2.1 ∧ m.2.1 ≤ B_grid := by
      constructor <;> (rw [← @Int.cast_le ℝ]; push_cast; rw [hB_cast]; linarith [abs_le.mp hd1])
    have hb2 : (-B_grid : ℤ) ≤ m.2.2 ∧ m.2.2 ≤ B_grid := by
      constructor <;> (rw [← @Int.cast_le ℝ]; push_cast; rw [hB_cast]; linarith [abs_le.mp hd2])
    rw [Finset.mem_toList, Finset.mem_product, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨hb0, hb1, hb2⟩

  
  have hKuhn_fst : ∀ (m : PKSTZ3) (k : Fin 6), (pkstKuhnTet m k).1 = m := by
    rintro ⟨m₀, m₁, m₂⟩ k
    fin_cases k <;> rfl

  have hKuhn_nodup : ∀ (m : PKSTZ3) (k : Fin 6),
      let qt := pkstKuhnTet m k
      [qt.1, qt.2.1, qt.2.2.1, qt.2.2.2].Nodup := by
    rintro ⟨m₀, m₁, m₂⟩ k
    dsimp only
    fin_cases k <;> simp [pkstKuhnTet, pkstZAdd]

  have hQtVert_inj_of_nodup : ∀ {α : Type} {qt : α × α × α × α},
      [qt.1, qt.2.1, qt.2.2.1, qt.2.2.2].Nodup →
      Function.Injective (![qt.1, qt.2.1, qt.2.2.1, qt.2.2.2] : Fin 4 → α) := by
    intro α qt hnd i j hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals exfalso
    · exact h01 hij
    · exact h02 hij
    · exact h03 hij
    · exact h01 hij.symm
    · exact h12 hij
    · exact h13 hij
    · exact h02 hij.symm
    · exact h12 hij.symm
    · exact h23 hij
    · exact h03 hij.symm
    · exact h13 hij.symm
    · exact h23 hij.symm

  have hMem_pkstFinset : ∀ (q : PKSTZ3) (qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3),
      q ∈ pkstTetZFinset qt ↔ ∃ j : Fin 4, qtVert qt j = q := by
    intro q qt
    constructor
    · intro hq
      simp only [pkstTetZFinset, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [qtVert, pkstTetZFinset]

  
  have hHull_convex : ∀ qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3,
      Convex ℝ (pkstTetHull (h 0) ε qt) := by
    intro qt y₁ hy₁ y₂ hy₂ a b ha hb hab
    rcases hy₁ with ⟨lam₁, hlam₁0, hlam₁1, rfl⟩
    rcases hy₂ with ⟨lam₂, hlam₂0, hlam₂1, rfl⟩
    refine ⟨fun j => a * lam₁ j + b * lam₂ j,
      fun j => add_nonneg (mul_nonneg ha (hlam₁0 j)) (mul_nonneg hb (hlam₂0 j)), ?_, ?_⟩
    · calc
        ∑ j : Fin 4, (a * lam₁ j + b * lam₂ j)
          = a * (∑ j : Fin 4, lam₁ j) + b * (∑ j : Fin 4, lam₂ j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = a * 1 + b * 1 := by rw [hlam₁1, hlam₂1]
        _ = 1 := by linarith
    · ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hHull_vert : ∀ (qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3) (j : Fin 4),
      W_ε (qtVert qt j) ∈ pkstTetHull (h 0) ε qt := by
    intro qt j
    refine ⟨Pi.single j (1 : ℝ), ?_, ?_, ?_⟩
    · intro r; by_cases hr : r = j <;> simp [Pi.single_apply, hr]
    · simp [Pi.single_apply]
    · fin_cases j <;> simp [qtVert, W_ε, Pi.single_apply]

  have hKuhn_vert_box : ∀ (m : PKSTZ3) (k : Fin 6) (j : Fin 4),
      let q := qtVert (pkstKuhnTet m k) j
      m.1 ≤ q.1 ∧ q.1 ≤ m.1 + 1 ∧
      m.2.1 ≤ q.2.1 ∧ q.2.1 ≤ m.2.1 + 1 ∧
      m.2.2 ≤ q.2.2 ∧ q.2.2 ≤ m.2.2 + 1 := by
    rintro ⟨m₀, m₁, m₂⟩ k j
    fin_cases k <;> fin_cases j <;> simp [qtVert, pkstKuhnTet, pkstZAdd]

  have hHull_coord_bounds : ∀ (m : PKSTZ3) (k : Fin 6)
      (y : R3), y ∈ pkstTetHull (h 0) ε (pkstKuhnTet m k) →
      ∀ i : Fin 3, (W_ε m) i ≤ y i ∧ y i ≤ (W_ε m) i + ε := by
    intro m k y hy i
    let qt := pkstKuhnTet m k
    have hvert_i : ∀ j : Fin 4, (W_ε m) i ≤ (W_ε (qtVert qt j)) i ∧
        (W_ε (qtVert qt j)) i ≤ (W_ε m) i + ε := by
      intro j
      rcases hKuhn_vert_box m k j with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
      have h0a' : (m.1 : ℝ) ≤ ((qtVert qt j).1 : ℝ) := by exact_mod_cast h0a
      have h0b' : ((qtVert qt j).1 : ℝ) ≤ (m.1 : ℝ) + 1 := by exact_mod_cast h0b
      have h1a' : (m.2.1 : ℝ) ≤ ((qtVert qt j).2.1 : ℝ) := by exact_mod_cast h1a
      have h1b' : ((qtVert qt j).2.1 : ℝ) ≤ (m.2.1 : ℝ) + 1 := by exact_mod_cast h1b
      have h2a' : (m.2.2 : ℝ) ≤ ((qtVert qt j).2.2 : ℝ) := by exact_mod_cast h2a
      have h2b' : ((qtVert qt j).2.2 : ℝ) ≤ (m.2.2 : ℝ) + 1 := by exact_mod_cast h2b
      fin_cases i
      · change (W_ε m) 0 ≤ (W_ε (qtVert qt j)) 0 ∧ (W_ε (qtVert qt j)) 0 ≤ (W_ε m) 0 + ε
        have hd : (W_ε (qtVert qt j)) 0 - (W_ε m) 0 =
            ε * (((qtVert qt j).1 : ℝ) - (m.1 : ℝ)) := by
          have := (hGridDiff (qtVert qt j)).1
          have := (hGridDiff m).1
          simp only [PiLp.sub_apply] at *
          linarith
        constructor <;> nlinarith
      · change (W_ε m) 1 ≤ (W_ε (qtVert qt j)) 1 ∧ (W_ε (qtVert qt j)) 1 ≤ (W_ε m) 1 + ε
        have hd : (W_ε (qtVert qt j)) 1 - (W_ε m) 1 =
            ε * (((qtVert qt j).2.1 : ℝ) - (m.2.1 : ℝ)) := by
          have := (hGridDiff (qtVert qt j)).2.1
          have := (hGridDiff m).2.1
          simp only [PiLp.sub_apply] at *
          linarith
        constructor <;> nlinarith
      · change (W_ε m) 2 ≤ (W_ε (qtVert qt j)) 2 ∧ (W_ε (qtVert qt j)) 2 ≤ (W_ε m) 2 + ε
        have hd : (W_ε (qtVert qt j)) 2 - (W_ε m) 2 =
            ε * (((qtVert qt j).2.2 : ℝ) - (m.2.2 : ℝ)) := by
          have := (hGridDiff (qtVert qt j)).2.2
          have := (hGridDiff m).2.2
          simp only [PiLp.sub_apply] at *
          linarith
        constructor <;> nlinarith
    rcases hy with ⟨lam, hlam0, hlam1, rfl⟩
    have hsum4 : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
      rw [← hlam1, Fin.sum_univ_four]
    have hl0 := hlam0 0; have hl1 := hlam0 1; have hl2 := hlam0 2; have hl3 := hlam0 3
    rcases hvert_i 0 with ⟨hv0a, hv0b⟩
    rcases hvert_i 1 with ⟨hv1a, hv1b⟩
    rcases hvert_i 2 with ⟨hv2a, hv2b⟩
    rcases hvert_i 3 with ⟨hv3a, hv3b⟩
    have hyi : (lam 0 • pkstGridPt (h 0) ε qt.1 + lam 1 • pkstGridPt (h 0) ε qt.2.1 +
        lam 2 • pkstGridPt (h 0) ε qt.2.2.1 + lam 3 • pkstGridPt (h 0) ε qt.2.2.2) i =
        lam 0 * (W_ε (qtVert qt 0)) i + lam 1 * (W_ε (qtVert qt 1)) i +
        lam 2 * (W_ε (qtVert qt 2)) i + lam 3 * (W_ε (qtVert qt 3)) i := by
      simp [qtVert, W_ε]
    rw [hyi]
    constructor
    · calc
        (W_ε m) i = (lam 0 + lam 1 + lam 2 + lam 3) * (W_ε m) i := by rw [hsum4, one_mul]
        _ = lam 0 * (W_ε m) i + lam 1 * (W_ε m) i +
            lam 2 * (W_ε m) i + lam 3 * (W_ε m) i := by ring
        _ ≤ lam 0 * (W_ε (qtVert qt 0)) i + lam 1 * (W_ε (qtVert qt 1)) i +
            lam 2 * (W_ε (qtVert qt 2)) i + lam 3 * (W_ε (qtVert qt 3)) i := by
              linarith [mul_le_mul_of_nonneg_left hv0a hl0, mul_le_mul_of_nonneg_left hv1a hl1,
                        mul_le_mul_of_nonneg_left hv2a hl2, mul_le_mul_of_nonneg_left hv3a hl3]
    · calc
        lam 0 * (W_ε (qtVert qt 0)) i + lam 1 * (W_ε (qtVert qt 1)) i +
          lam 2 * (W_ε (qtVert qt 2)) i + lam 3 * (W_ε (qtVert qt 3)) i
          ≤ lam 0 * ((W_ε m) i + ε) + lam 1 * ((W_ε m) i + ε) +
            lam 2 * ((W_ε m) i + ε) + lam 3 * ((W_ε m) i + ε) := by
              linarith [mul_le_mul_of_nonneg_left hv0b hl0, mul_le_mul_of_nonneg_left hv1b hl1,
                        mul_le_mul_of_nonneg_left hv2b hl2, mul_le_mul_of_nonneg_left hv3b hl3]
        _ = (lam 0 + lam 1 + lam 2 + lam 3) * ((W_ε m) i + ε) := by ring
        _ = (W_ε m) i + ε := by rw [hsum4, one_mul]

  have hHull_diam : ∀ (m : PKSTZ3) (k : Fin 6)
      (y₁ y₂ : R3), y₁ ∈ pkstTetHull (h 0) ε (pkstKuhnTet m k) →
      y₂ ∈ pkstTetHull (h 0) ε (pkstKuhnTet m k) → dist y₁ y₂ < 2 * ε := by
    intro m k y₁ y₂ hy₁ hy₂
    rw [dist_eq_norm]
    have hsq : ∀ i : Fin 3, ((y₁ - y₂) i) ^ 2 ≤ ε ^ 2 := by
      intro i
      rcases hHull_coord_bounds m k y₁ hy₁ i with ⟨h1a, h1b⟩
      rcases hHull_coord_bounds m k y₂ hy₂ i with ⟨h2a, h2b⟩
      have hd : |(y₁ - y₂) i| ≤ ε := by
        simp only [PiLp.sub_apply]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h0 : 0 ≤ |(y₁ - y₂) i| := abs_nonneg _
      nlinarith [sq_abs ((y₁ - y₂) i)]
    have hnorm_sq : ‖y₁ - y₂‖ ^ 2 = ∑ i : Fin 3, ‖(y₁ - y₂).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y₁ - y₂)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖(y₁ - y₂).ofLp 0‖ ^ 2 = ((y₁ - y₂) 0) ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖(y₁ - y₂).ofLp 1‖ ^ 2 = ((y₁ - y₂) 1) ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖(y₁ - y₂).ofLp 2‖ ^ 2 = ((y₁ - y₂) 2) ^ 2 := by simp [Real.norm_eq_abs]
    have hs0 := hsq 0; have hs1 := hsq 1; have hs2 := hsq 2
    have hnn : 0 ≤ ‖y₁ - y₂‖ := norm_nonneg _
    nlinarith

  
  have hColVert_ball : ∀ q : PKSTZ3,
      -2 ≤ q.1 ∧ q.1 ≤ 3 ∧ -2 ≤ q.2.1 ∧ q.2.1 ≤ 3 ∧ -2 ≤ q.2.2 ∧ q.2.2 ≤ 3 →
      ‖W_ε q - h 0‖ ≤ 8 * ε := by
    rintro q ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
    have h0a' : (-2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast h0a
    have h0b' : (q.1 : ℝ) ≤ 3 := by exact_mod_cast h0b
    have h1a' : (-2 : ℝ) ≤ (q.2.1 : ℝ) := by exact_mod_cast h1a
    have h1b' : (q.2.1 : ℝ) ≤ 3 := by exact_mod_cast h1b
    have h2a' : (-2 : ℝ) ≤ (q.2.2 : ℝ) := by exact_mod_cast h2a
    have h2b' : (q.2.2 : ℝ) ≤ 3 := by exact_mod_cast h2b
    have hc0 : ((W_ε q - h 0) 0) ^ 2 ≤ (3 * ε) ^ 2 := by
      rw [(hGridDiff q).1, mul_pow, ← sq_abs ((q.1 : ℝ) - 3 / 4)]
      have habs : |(q.1 : ℝ) - 3 / 4| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq_abs : |(q.1 : ℝ) - 3 / 4| ^ 2 ≤ 9 := by nlinarith [abs_nonneg ((q.1 : ℝ) - 3 / 4)]
      have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith
    have hc1 : ((W_ε q - h 0) 1) ^ 2 ≤ (3 * ε) ^ 2 := by
      rw [(hGridDiff q).2.1, mul_pow, ← sq_abs ((q.2.1 : ℝ) - 1 / 2)]
      have habs : |(q.2.1 : ℝ) - 1 / 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq_abs : |(q.2.1 : ℝ) - 1 / 2| ^ 2 ≤ 9 := by nlinarith [abs_nonneg ((q.2.1 : ℝ) - 1 / 2)]
      have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith
    have hc2 : ((W_ε q - h 0) 2) ^ 2 ≤ (3 * ε) ^ 2 := by
      rw [(hGridDiff q).2.2, mul_pow, ← sq_abs ((q.2.2 : ℝ) - 1 / 4)]
      have habs : |(q.2.2 : ℝ) - 1 / 4| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq_abs : |(q.2.2 : ℝ) - 1 / 4| ^ 2 ≤ 9 := by nlinarith [abs_nonneg ((q.2.2 : ℝ) - 1 / 4)]
      have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith
    have hnorm_sq : ‖W_ε q - h 0‖ ^ 2 = ∑ i : Fin 3, ‖(W_ε q - h 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (W_ε q - h 0)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖(W_ε q - h 0).ofLp 0‖ ^ 2 = ((W_ε q - h 0) 0) ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖(W_ε q - h 0).ofLp 1‖ ^ 2 = ((W_ε q - h 0) 1) ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖(W_ε q - h 0).ofLp 2‖ ^ 2 = ((W_ε q - h 0) 2) ^ 2 := by simp [Real.norm_eq_abs]
    have hnn : 0 ≤ ‖W_ε q - h 0‖ := norm_nonneg _
    nlinarith

  have hColHull_ball : ∀ (q₀ q₁ q₂ q₃ : PKSTZ3) (lam : Fin 4 → ℝ),
      (-2 ≤ q₀.1 ∧ q₀.1 ≤ 3 ∧ -2 ≤ q₀.2.1 ∧ q₀.2.1 ≤ 3 ∧ -2 ≤ q₀.2.2 ∧ q₀.2.2 ≤ 3) →
      (-2 ≤ q₁.1 ∧ q₁.1 ≤ 3 ∧ -2 ≤ q₁.2.1 ∧ q₁.2.1 ≤ 3 ∧ -2 ≤ q₁.2.2 ∧ q₁.2.2 ≤ 3) →
      (-2 ≤ q₂.1 ∧ q₂.1 ≤ 3 ∧ -2 ≤ q₂.2.1 ∧ q₂.2.1 ≤ 3 ∧ -2 ≤ q₂.2.2 ∧ q₂.2.2 ≤ 3) →
      (-2 ≤ q₃.1 ∧ q₃.1 ≤ 3 ∧ -2 ≤ q₃.2.1 ∧ q₃.2.1 ≤ 3 ∧ -2 ≤ q₃.2.2 ∧ q₃.2.2 ≤ 3) →
      (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
      lam 0 • W_ε q₀ + lam 1 • W_ε q₁ + lam 2 • W_ε q₂ + lam 3 • W_ε q₃ ∈
        Metric.closedBall (h 0) (8 * ε) := by
    intro q₀ q₁ q₂ q₃ lam hb₀ hb₁ hb₂ hb₃ hlam0 hlam1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsum4 : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
      rw [← hlam1, Fin.sum_univ_four]
    have hdiff_eq : (lam 0 • W_ε q₀ + lam 1 • W_ε q₁ + lam 2 • W_ε q₂ + lam 3 • W_ε q₃) - h 0 =
        lam 0 • (W_ε q₀ - h 0) + lam 1 • (W_ε q₁ - h 0) +
        lam 2 • (W_ε q₂ - h 0) + lam 3 • (W_ε q₃ - h 0) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        lam 0 * (W_ε q₀) i + lam 1 * (W_ε q₁) i + lam 2 * (W_ε q₂) i + lam 3 * (W_ε q₃) i - (h 0) i
          = lam 0 * (W_ε q₀) i + lam 1 * (W_ε q₁) i + lam 2 * (W_ε q₂) i + lam 3 * (W_ε q₃) i -
            (lam 0 + lam 1 + lam 2 + lam 3) * (h 0) i := by rw [hsum4, one_mul]
        _ = _ := by ring
    rw [hdiff_eq]
    have htri : ‖lam 0 • (W_ε q₀ - h 0) + lam 1 • (W_ε q₁ - h 0) +
        lam 2 • (W_ε q₂ - h 0) + lam 3 • (W_ε q₃ - h 0)‖ ≤
        lam 0 * ‖W_ε q₀ - h 0‖ + lam 1 * ‖W_ε q₁ - h 0‖ +
        lam 2 * ‖W_ε q₂ - h 0‖ + lam 3 * ‖W_ε q₃ - h 0‖ := by
      have hn1 := norm_add_le
        (lam 0 • (W_ε q₀ - h 0) + lam 1 • (W_ε q₁ - h 0) + lam 2 • (W_ε q₂ - h 0))
        (lam 3 • (W_ε q₃ - h 0))
      have hn2 := norm_add_le
        (lam 0 • (W_ε q₀ - h 0) + lam 1 • (W_ε q₁ - h 0))
        (lam 2 • (W_ε q₂ - h 0))
      have hn3 := norm_add_le (lam 0 • (W_ε q₀ - h 0)) (lam 1 • (W_ε q₁ - h 0))
      simp only [norm_smul, Real.norm_of_nonneg (hlam0 0), Real.norm_of_nonneg (hlam0 1),
        Real.norm_of_nonneg (hlam0 2), Real.norm_of_nonneg (hlam0 3)] at hn1 hn2 hn3
      linarith
    have hm0 := mul_le_mul_of_nonneg_left (hColVert_ball q₀ hb₀) (hlam0 0)
    have hm1 := mul_le_mul_of_nonneg_left (hColVert_ball q₁ hb₁) (hlam0 1)
    have hm2 := mul_le_mul_of_nonneg_left (hColVert_ball q₂ hb₂) (hlam0 2)
    have hm3 := mul_le_mul_of_nonneg_left (hColVert_ball q₃ hb₃) (hlam0 3)
    have h8 : lam 0 * (8 * ε) + lam 1 * (8 * ε) + lam 2 * (8 * ε) + lam 3 * (8 * ε) = 8 * ε := by
      calc
        lam 0 * (8 * ε) + lam 1 * (8 * ε) + lam 2 * (8 * ε) + lam 3 * (8 * ε)
          = (lam 0 + lam 1 + lam 2 + lam 3) * (8 * ε) := by ring
        _ = 8 * ε := by rw [hsum4, one_mul]
    linarith

  
  have hBuf_base_bounds : ∀ (m q_star : PKSTZ3) (k : Fin 6),
      -1 ≤ q_star.1 ∧ q_star.1 ≤ 2 ∧
      -1 ≤ q_star.2.1 ∧ q_star.2.1 ≤ 2 ∧
      -1 ≤ q_star.2.2 ∧ q_star.2.2 ≤ 2 →
      q_star ∈ pkstTetZFinset (pkstKuhnTet m k) →
      -2 ≤ m.1 ∧ m.1 ≤ 2 ∧ -2 ≤ m.2.1 ∧ m.2.1 ≤ 2 ∧ -2 ≤ m.2.2 ∧ m.2.2 ≤ 2 := by
    rintro ⟨m₀, m₁, m₂⟩ ⟨q₀, q₁, q₂⟩ k hq hmem
    dsimp only at hq
    fin_cases k <;> simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd] at hmem ⊢ <;> omega

  
  have hKuhn_trans : ∀ (a b : PKSTZ3) (k : Fin 6),
      pkstKuhnTet (pkstZAdd a b) k = pkstMapTet (pkstZAdd a) (pkstKuhnTet b k) := by
    rintro ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ k
    fin_cases k <;> simp [pkstKuhnTet, pkstMapTet, pkstZAdd] <;> omega

  have hStar24_to_offset : ∀ (m_v m : PKSTZ3) (k : Fin 6),
      m_v ∈ pkstTetZFinset (pkstKuhnTet m k) →
      ∃ dk ∈ pkstStar24Offsets, pkstKuhnTet m k = pkstKuhnTet (pkstZAdd m_v dk.1) dk.2 := by
    rintro ⟨v₀, v₁, v₂⟩ ⟨m₀, m₁, m₂⟩ k hm
    let d : PKSTZ3 := (m₀ - v₀, m₁ - v₁, m₂ - v₂)
    have hAdd : pkstZAdd (v₀, v₁, v₂) d = (m₀, m₁, m₂) := by
      simp [d, pkstZAdd]
    refine ⟨(d, k), ?_, by rw [hAdd]⟩
    rw [pkstStar24Offsets, List.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_finRange, true_and]
      refine ⟨m₀ - v₀, ?_, m₁ - v₁, ?_, m₂ - v₂, ?_, k, rfl⟩ <;>
        (fin_cases k <;> simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd] at hm <;> omega)
    · rw [decide_eq_true_eq]
      dsimp [d]
      fin_cases k <;> simp [pkstTetZFinset, pkstKuhnTet, pkstZAdd] at hm ⊢ <;> omega

  have hStar24_from_offset : ∀ (m_v : PKSTZ3) (dk : PKSTZ3 × Fin 6),
      dk ∈ pkstStar24Offsets →
      ∃ j_v : Fin 4, qtVert (pkstKuhnTet (pkstZAdd m_v dk.1) dk.2) j_v = m_v := by
    intro m_v dk hdk
    have h0 : (0, 0, 0) ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) := by
      have := (List.mem_filter.mp hdk).2
      rwa [decide_eq_true_eq] at this
    obtain ⟨j_v, hj_v⟩ := (hMem_pkstFinset (0, 0, 0) (pkstKuhnTet dk.1 dk.2)).mp h0
    refine ⟨j_v, ?_⟩
    rw [hKuhn_trans m_v dk.1 dk.2]
    have hAdd0 : pkstZAdd m_v (0, 0, 0) = m_v := by
      rcases m_v with ⟨_, _, _⟩; simp [pkstZAdd]
    fin_cases j_v <;>
      (dsimp [qtVert, pkstMapTet] at hj_v ⊢; rw [hj_v, hAdd0])

  
  have hKuhn_cov := (hKuhn (h 0) ε hε_pos).1
  have hKuhn_uniq := (hKuhn (h 0) ε hε_pos).2

  have hKuhn_set_eq : ∀ (m₁ m₂ : PKSTZ3) (k₁ k₂ : Fin 6),
      pkstTetZFinset (pkstKuhnTet m₁ k₁) = pkstTetZFinset (pkstKuhnTet m₂ k₂) →
      m₁ = m₂ ∧ k₁ = k₂ := by
    intro m₁ m₂ k₁ k₂ hSetEq
    let qt₁ := pkstKuhnTet m₁ k₁
    let qt₂ := pkstKuhnTet m₂ k₂
    have hSumFinset : ∀ qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3,
        [qt.1, qt.2.1, qt.2.2.1, qt.2.2.2].Nodup →
        (1 / 4 : ℝ) • W_ε qt.1 + (1 / 4 : ℝ) • W_ε qt.2.1 +
        (1 / 4 : ℝ) • W_ε qt.2.2.1 + (1 / 4 : ℝ) • W_ε qt.2.2.2 =
        (1 / 4 : ℝ) • ∑ q ∈ pkstTetZFinset qt, W_ε q := by
      intro qt hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd
      rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
      dsimp [pkstTetZFinset]
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    let lam₀ : Fin 4 → ℝ := fun _ => 1 / 4
    have hlam₀_nn : ∀ j, 0 ≤ lam₀ j := fun _ => by dsimp [lam₀]; norm_num
    have hlam₀_sum : ∑ j : Fin 4, lam₀ j = 1 := by
      rw [Fin.sum_univ_four]; dsimp [lam₀]; norm_num
    have hBary_eq :
        lam₀ 0 • W_ε qt₁.1 + lam₀ 1 • W_ε qt₁.2.1 +
        lam₀ 2 • W_ε qt₁.2.2.1 + lam₀ 3 • W_ε qt₁.2.2.2 =
        lam₀ 0 • W_ε qt₂.1 + lam₀ 1 • W_ε qt₂.2.1 +
        lam₀ 2 • W_ε qt₂.2.2.1 + lam₀ 3 • W_ε qt₂.2.2.2 := by
      dsimp [lam₀]
      rw [hSumFinset qt₁ (hKuhn_nodup m₁ k₁), hSumFinset qt₂ (hKuhn_nodup m₂ k₂), hSetEq]
    have hRes := (hKuhn_uniq m₁ m₂ k₁ k₂ lam₀ lam₀ hlam₀_nn hlam₀_sum hlam₀_nn hlam₀_sum
      hBary_eq).1 hSetEq
    exact ⟨hRes.1, hRes.2.1⟩

  have hShared_weights : ∀ (m₁ m₂ : PKSTZ3) (k₁ k₂ : Fin 6) (lam₁ lam₂ : Fin 4 → ℝ),
      (∀ j, 0 ≤ lam₁ j) → (∑ j, lam₁ j = 1) →
      (∀ j, 0 ≤ lam₂ j) → (∑ j, lam₂ j = 1) →
      (let qt₁ := pkstKuhnTet m₁ k₁
       let qt₂ := pkstKuhnTet m₂ k₂
       lam₁ 0 • W_ε qt₁.1 + lam₁ 1 • W_ε qt₁.2.1 +
         lam₁ 2 • W_ε qt₁.2.2.1 + lam₁ 3 • W_ε qt₁.2.2.2 =
       lam₂ 0 • W_ε qt₂.1 + lam₂ 1 • W_ε qt₂.2.1 +
         lam₂ 2 • W_ε qt₂.2.2.1 + lam₂ 3 • W_ε qt₂.2.2.2 →
       ∀ j₁ : Fin 4, 0 < lam₁ j₁ →
         ∃ j₂ : Fin 4, qtVert qt₁ j₁ = qtVert qt₂ j₂ ∧ lam₂ j₂ = lam₁ j₁) := by
    intro m₁ m₂ k₁ k₂ lam₁ lam₂ hlam₁0 hlam₁1 hlam₂0 hlam₂1 qt₁ qt₂ hEq j₁ hj₁_pos
    have hInj₁ : Function.Injective (qtVert qt₁) :=
      hQtVert_inj_of_nodup (hKuhn_nodup m₁ k₁)
    have hInj₂ : Function.Injective (qtVert qt₂) :=
      hQtVert_inj_of_nodup (hKuhn_nodup m₂ k₂)
    have hPos₁_in₂ := (hKuhn_uniq m₁ m₂ k₁ k₂ lam₁ lam₂ hlam₁0 hlam₁1 hlam₂0 hlam₂1 hEq).2
    have hPos₂_in₁ := (hKuhn_uniq m₂ m₁ k₂ k₁ lam₂ lam₁ hlam₂0 hlam₂1 hlam₁0 hlam₁1 hEq.symm).2
    let tilde_lam₂ : Fin 4 → ℝ := fun a =>
      ∑ b : Fin 4, if qtVert qt₂ b = qtVert qt₁ a then lam₂ b else 0
    have htilde_nn : ∀ a : Fin 4, 0 ≤ tilde_lam₂ a :=
      fun a => Finset.sum_nonneg fun b _ => by split_ifs; exact hlam₂0 b; exact le_rfl
    have hCol_sum : ∀ b : Fin 4,
        (∑ a : Fin 4, if qtVert qt₂ b = qtVert qt₁ a then lam₂ b else 0) = lam₂ b := by
      intro b
      rcases lt_or_eq_of_le (hlam₂0 b) with hb_pos | hb_zero
      · obtain ⟨a_star, ha_star⟩ := (hMem_pkstFinset (qtVert qt₂ b) qt₁).mp (hPos₂_in₁ b hb_pos)
        have hiff : ∀ a : Fin 4, (qtVert qt₂ b = qtVert qt₁ a) ↔ a = a_star := by
          intro a
          rw [← ha_star]
          exact ⟨fun h => hInj₁ h.symm, fun h => by rw [h]⟩
        simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [← hb_zero]
    have htilde_sum1 : ∑ a : Fin 4, tilde_lam₂ a = 1 := by
      dsimp [tilde_lam₂]
      rw [Finset.sum_comm]
      simp only [hCol_sum]
      exact hlam₂1
    have htilde_vec :
        tilde_lam₂ 0 • W_ε qt₁.1 + tilde_lam₂ 1 • W_ε qt₁.2.1 +
        tilde_lam₂ 2 • W_ε qt₁.2.2.1 + tilde_lam₂ 3 • W_ε qt₁.2.2.2 =
        lam₁ 0 • W_ε qt₁.1 + lam₁ 1 • W_ε qt₁.2.1 +
        lam₁ 2 • W_ε qt₁.2.2.1 + lam₁ 3 • W_ε qt₁.2.2.2 := by
      have hLHS : tilde_lam₂ 0 • W_ε qt₁.1 + tilde_lam₂ 1 • W_ε qt₁.2.1 +
          tilde_lam₂ 2 • W_ε qt₁.2.2.1 + tilde_lam₂ 3 • W_ε qt₁.2.2.2 =
          ∑ a : Fin 4, tilde_lam₂ a • W_ε (qtVert qt₁ a) := by
        rw [Fin.sum_univ_four]; rfl
      have hRHS₂ : lam₂ 0 • W_ε qt₂.1 + lam₂ 1 • W_ε qt₂.2.1 +
          lam₂ 2 • W_ε qt₂.2.2.1 + lam₂ 3 • W_ε qt₂.2.2.2 =
          ∑ b : Fin 4, lam₂ b • W_ε (qtVert qt₂ b) := by
        rw [Fin.sum_univ_four]; rfl
      rw [hLHS, hEq, hRHS₂]
      dsimp [tilde_lam₂]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hterm : ∀ a : Fin 4,
          (if qtVert qt₂ b = qtVert qt₁ a then lam₂ b else 0) • W_ε (qtVert qt₁ a) =
          (if qtVert qt₂ b = qtVert qt₁ a then lam₂ b else 0) • W_ε (qtVert qt₂ b) := by
        intro a
        split_ifs with hq
        · rw [hq]
        · simp
      simp_rw [hterm, ← Finset.sum_smul, hCol_sum b]
    have hEq_lam : lam₁ = tilde_lam₂ :=
      ((hKuhn_uniq m₁ m₁ k₁ k₁ lam₁ tilde_lam₂ hlam₁0 hlam₁1 htilde_nn htilde_sum1
        htilde_vec.symm).1 rfl).2.2
    obtain ⟨j₂, hj₂_eq⟩ := (hMem_pkstFinset (qtVert qt₁ j₁) qt₂).mp (hPos₁_in₂ j₁ hj₁_pos)
    refine ⟨j₂, hj₂_eq.symm, ?_⟩
    have hval := congrFun hEq_lam j₁
    rw [hval]
    dsimp [tilde_lam₂]
    have hiff : ∀ b : Fin 4, (qtVert qt₂ b = qtVert qt₁ j₁) ↔ b = j₂ := by
      intro b
      rw [← hj₂_eq]
      exact ⟨fun h => hInj₂ h, fun h => by rw [h]⟩
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

  
  
  
  let IsValidLiftedTet : (Torus3 × Torus3 × Torus3 × Torus3) → Prop := fun pt =>
    5 / 128 ≤ dist pt.1 pbtcPunctureCenter ∧
    5 / 128 ≤ dist pt.2.1 pbtcPunctureCenter ∧
    5 / 128 ≤ dist pt.2.2.1 pbtcPunctureCenter ∧
    5 / 128 ≤ dist pt.2.2.2 pbtcPunctureCenter ∧
    ∃ (m : PKSTZ3) (k : Fin 6) (s : R3 → Torus3),
      let qt := pkstKuhnTet m k
      let τ := pkstTetHull (h 0) ε qt
      ContinuousOn s τ ∧
      Set.MapsTo s τ M_imm ∧
      (∀ y ∈ τ, ψ (s y) = y) ∧
      pkstMapTet (s ∘ W_ε) qt = pt

  let allCandTets : List (Torus3 × Torus3 × Torus3 × Torus3) :=
    charts.flatMap fun c =>
      M_box.flatMap fun m =>
        (List.finRange 6).map fun k =>
          pkstMapTet (c.2 ∘ W_ε) (pkstKuhnTet m k)

  let rawPtList : List (Torus3 × Torus3 × Torus3 × Torus3) :=
    (allCandTets.filter (fun pt => decide (IsValidLiftedTet pt))).dedup

  have hNodup_rawPt : rawPtList.Nodup := List.nodup_dedup _

  have hMem_rawPt_iff : ∀ pt : Torus3 × Torus3 × Torus3 × Torus3,
      pt ∈ rawPtList ↔ IsValidLiftedTet pt := by
    intro pt
    dsimp [rawPtList]
    rw [List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hVal
      refine ⟨?_, hVal⟩
      rcases hVal with ⟨hd0, _, _, _, m, k, s, hCont_s, hMaps_s, hSec_s, hMap_pt⟩
      let qt := pkstKuhnTet m k
      let τ := pkstTetHull (h 0) ε qt
      have hp0_9 : 9 / 256 ≤ dist pt.1 pbtcPunctureCenter := by linarith
      obtain ⟨c, hc_mem, hpt0_c, hBall_c⟩ := hCharts_cover pt.1 hp0_9
      rcases hCharts_props c hc_mem with ⟨hc_subM, hc_cont, hc_left, hc_right, _⟩
      have hqt1 : qt.1 = m := hKuhn_fst m k
      have hm_in_τ : W_ε m ∈ τ := by
        have := hHull_vert qt 0
        simpa only [qtVert, Matrix.cons_val_zero, hqt1] using this
      have hs_m : s (W_ε m) = pt.1 := by
        have hfst : s (W_ε qt.1) = pt.1 := congrArg Prod.fst hMap_pt
        rwa [hqt1] at hfst
      have hψ_pt0 : ψ pt.1 = W_ε m := by
        rw [← hs_m]
        exact hSec_s (W_ε m) hm_in_τ
      have hm_in_box : m ∈ M_box := by
        apply hMbox_cover
        rw [← hψ_pt0]
        exact hBound_ψ pt.1 (hc_subM hpt0_c)
      have hτ_sub_img : τ ⊆ ψ '' c.1 := by
        intro y hy
        apply hBall_c
        rw [Metric.mem_ball, hψ_pt0]
        exact lt_trans (hHull_diam m k y (W_ε m) hy hm_in_τ) h2ε_lt_ηE
      have hSec_agree : ∀ y ∈ τ, s y = c.2 y := by
        refine hSecUniq (hHull_convex qt).isPreconnected hm_in_τ hCont_s
          (hc_cont.mono hτ_sub_img) hMaps_s
          (fun y hy => hc_subM (hc_right y (hτ_sub_img hy)).1)
          hSec_s (fun y hy => (hc_right y (hτ_sub_img hy)).2) ?_
        rw [hs_m, ← hψ_pt0, hc_left pt.1 hpt0_c]
      have hMap_eq : pkstMapTet (c.2 ∘ W_ε) qt = pt := by
        rw [← hMap_pt]
        have h0 := hSec_agree _ (hHull_vert qt 0)
        have h1 := hSec_agree _ (hHull_vert qt 1)
        have h2 := hSec_agree _ (hHull_vert qt 2)
        have h3 := hSec_agree _ (hHull_vert qt 3)
        dsimp [qtVert] at h0 h1 h2 h3
        dsimp [pkstMapTet, Function.comp]
        rw [h0, h1, h2, h3]
      dsimp [allCandTets]
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨c, hc_mem, m, hm_in_box, k, hMap_eq⟩

  
  let V_set : Finset Torus3 :=
    rawPtList.toFinset.biUnion (fun pt => {pt.1, pt.2.1, pt.2.2.1, pt.2.2.2})
  let eV : ↥V_set ≃ Fin V_set.card := V_set.equivFin
  let vertOf : Fin V_set.card → Torus3 := fun v => (eV.symm v).1
  have hInj_vertOf : Function.Injective vertOf :=
    Subtype.val_injective.comp eV.symm.injective
  have hInj_mapVertOf : Function.Injective (pkstMapTet vertOf) := by
    intro t₁ t₂ hEq
    have h0 := hInj_vertOf (congrArg Prod.fst hEq)
    have h1 := hInj_vertOf (congrArg (fun q => q.2.1) hEq)
    have h2 := hInj_vertOf (congrArg (fun q => q.2.2.1) hEq)
    have h3 := hInj_vertOf (congrArg (fun q => q.2.2.2) hEq)
    rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

  let mkVert : (p : Torus3) → p ∈ V_set → Fin V_set.card :=
    fun p hp => eV ⟨p, hp⟩
  have hVertOf_mk : ∀ (p : Torus3) (hp : p ∈ V_set), vertOf (mkVert p hp) = p := by
    intro p hp
    dsimp [vertOf, mkVert]
    rw [eV.symm_apply_apply]

  have hPt_in_V : ∀ pt ∈ rawPtList,
      pt.1 ∈ V_set ∧ pt.2.1 ∈ V_set ∧ pt.2.2.1 ∈ V_set ∧ pt.2.2.2 ∈ V_set := by
    intro pt hpt
    have htf : pt ∈ rawPtList.toFinset := List.mem_toFinset.mpr hpt
    refine ⟨Finset.mem_biUnion.mpr ⟨pt, htf, by simp⟩,
            Finset.mem_biUnion.mpr ⟨pt, htf, by simp⟩,
            Finset.mem_biUnion.mpr ⟨pt, htf, by simp⟩,
            Finset.mem_biUnion.mpr ⟨pt, htf, by simp⟩⟩

  let mkRawTet : (pt : Torus3 × Torus3 × Torus3 × Torus3) → pt ∈ rawPtList →
      Fin V_set.card × Fin V_set.card × Fin V_set.card × Fin V_set.card :=
    fun pt hpt =>
      (mkVert pt.1 (hPt_in_V pt hpt).1,
       mkVert pt.2.1 (hPt_in_V pt hpt).2.1,
       mkVert pt.2.2.1 (hPt_in_V pt hpt).2.2.1,
       mkVert pt.2.2.2 (hPt_in_V pt hpt).2.2.2)

  have hMap_mkRawTet : ∀ (pt : Torus3 × Torus3 × Torus3 × Torus3) (hpt : pt ∈ rawPtList),
      pkstMapTet vertOf (mkRawTet pt hpt) = pt := by
    rintro ⟨p₀, p₁, p₂, p₃⟩ hpt
    dsimp [pkstMapTet, mkRawTet]
    rw [hVertOf_mk, hVertOf_mk, hVertOf_mk, hVertOf_mk]

  let K_raw : ZHCombMan3 := {
    n := V_set.card
    tets := rawPtList.attach.map (fun x => mkRawTet x.1 x.2)
  }

  have hTets_in_rawPt : ∀ t ∈ K_raw.tets, pkstMapTet vertOf t ∈ rawPtList := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨⟨pt, hpt⟩, _, rfl⟩
    rw [hMap_mkRawTet pt hpt]
    exact hpt

  have hRawPt_to_tet : ∀ pt ∈ rawPtList, ∃ t ∈ K_raw.tets, pkstMapTet vertOf t = pt := by
    intro pt hpt
    exact ⟨mkRawTet pt hpt,
      List.mem_map.mpr ⟨⟨pt, hpt⟩, List.mem_attach _ _, rfl⟩,
      hMap_mkRawTet pt hpt⟩

  have hNodup_tets_tuple : K_raw.tets.Nodup := by
    have hMap_id : K_raw.tets.map (pkstMapTet vertOf) = rawPtList := by
      dsimp [K_raw]
      rw [List.map_map]
      have hfn : ((pkstMapTet vertOf) ∘ fun x : {x // x ∈ rawPtList} => mkRawTet x.1 x.2) =
          Subtype.val := by
        funext ⟨pt, hpt⟩
        exact hMap_mkRawTet pt hpt
      rw [hfn, List.map_attach_eq_pmap, List.pmap_eq_map]
      simp
    exact List.Nodup.of_map (pkstMapTet vertOf) (by rw [hMap_id]; exact hNodup_rawPt)

  let tetVert : ∀ {n₀ : ℕ}, (Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) → Fin 4 → Fin n₀ :=
    fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]

  have hMem_zhTetFinset : ∀ {n₀ : ℕ} (v : Fin n₀) (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      v ∈ zhTetFinset t ↔ ∃ j : Fin 4, tetVert t j = v := by
    intro n₀ v t
    constructor
    · intro hv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [tetVert, zhTetFinset]

  
  have hNoOrph_raw : ∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ zhTetFinset t := by
    intro v
    have hv_mem : vertOf v ∈ V_set := (eV.symm v).2
    obtain ⟨pt, hpt_fin, hp_in_pt⟩ := Finset.mem_biUnion.mp hv_mem
    have hpt : pt ∈ rawPtList := List.mem_toFinset.mp hpt_fin
    obtain ⟨t, ht_mem, ht_map⟩ := hRawPt_to_tet pt hpt
    refine ⟨t, ht_mem, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in_pt
    rcases hp_in_pt with h0 | h1 | h2 | h3
    · have : vertOf v = vertOf t.1 := by rw [h0, ← ht_map]; rfl
      rw [hInj_vertOf this]; simp [zhTetFinset]
    · have : vertOf v = vertOf t.2.1 := by rw [h1, ← ht_map]; rfl
      rw [hInj_vertOf this]; simp [zhTetFinset]
    · have : vertOf v = vertOf t.2.2.1 := by rw [h2, ← ht_map]; rfl
      rw [hInj_vertOf this]; simp [zhTetFinset]
    · have : vertOf v = vertOf t.2.2.2 := by rw [h3, ← ht_map]; rfl
      rw [hInj_vertOf this]; simp [zhTetFinset]

  
  have hTet_valid : ∀ t ∈ K_raw.tets, IsValidLiftedTet (pkstMapTet vertOf t) :=
    fun t ht => (hMem_rawPt_iff _).mp (hTets_in_rawPt t ht)

  have hVert_dist_raw : ∀ v : Fin K_raw.n, 5 / 128 ≤ dist (vertOf v) pbtcPunctureCenter := by
    intro v
    obtain ⟨t, ht, hv⟩ := hNoOrph_raw v
    rcases hTet_valid t ht with ⟨hd0, hd1, hd2, hd3, _⟩
    obtain ⟨j, rfl⟩ := (hMem_zhTetFinset v t).mp hv
    fin_cases j
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3

  let m_tet : (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) →
      t ∈ K_raw.tets → PKSTZ3 :=
    fun t ht => Classical.choose (hTet_valid t ht).2.2.2.2
  let k_tet : (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) →
      t ∈ K_raw.tets → Fin 6 :=
    fun t ht => Classical.choose (Classical.choose_spec (hTet_valid t ht).2.2.2.2)
  let s_tet : (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) →
      t ∈ K_raw.tets → (R3 → Torus3) :=
    fun t ht =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hTet_valid t ht).2.2.2.2))

  have hs_tet_spec : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (ht : t ∈ K_raw.tets),
      let qt := pkstKuhnTet (m_tet t ht) (k_tet t ht)
      let τ := pkstTetHull (h 0) ε qt
      ContinuousOn (s_tet t ht) τ ∧
      Set.MapsTo (s_tet t ht) τ M_imm ∧
      (∀ y ∈ τ, ψ (s_tet t ht y) = y) ∧
      pkstMapTet (s_tet t ht ∘ W_ε) qt = pkstMapTet vertOf t :=
    fun t ht => Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hTet_valid t ht).2.2.2.2))

  have hs_tet_vert : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (ht : t ∈ K_raw.tets) (j : Fin 4),
      s_tet t ht (W_ε (qtVert (pkstKuhnTet (m_tet t ht) (k_tet t ht)) j)) =
        vertOf (tetVert t j) := by
    intro t ht j
    have hMap := (hs_tet_spec t ht).2.2.2
    fin_cases j
    · exact congrArg Prod.fst hMap
    · exact congrArg (fun q => q.2.1) hMap
    · exact congrArg (fun q => q.2.2.1) hMap
    · exact congrArg (fun q => q.2.2.2) hMap

  have hEx_grid_v : ∀ v : Fin K_raw.n, ∃ q : PKSTZ3, W_ε q = ψ (vertOf v) := by
    intro v
    obtain ⟨t, ht, hv⟩ := hNoOrph_raw v
    obtain ⟨j, rfl⟩ := (hMem_zhTetFinset v t).mp hv
    let qt := pkstKuhnTet (m_tet t ht) (k_tet t ht)
    refine ⟨qtVert qt j, ?_⟩
    rw [← hs_tet_vert t ht j]
    exact ((hs_tet_spec t ht).2.2.1 _ (hHull_vert qt j)).symm

  let m_of : Fin K_raw.n → PKSTZ3 := fun v => Classical.choose (hEx_grid_v v)
  have hm_of_spec : ∀ v : Fin K_raw.n, W_ε (m_of v) = ψ (vertOf v) :=
    fun v => Classical.choose_spec (hEx_grid_v v)

  have hm_of_tetVert : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (ht : t ∈ K_raw.tets) (j : Fin 4),
      m_of (tetVert t j) = qtVert (pkstKuhnTet (m_tet t ht) (k_tet t ht)) j := by
    intro t ht j
    let qt := pkstKuhnTet (m_tet t ht) (k_tet t ht)
    apply hInj_Wε
    rw [hm_of_spec (tetVert t j), ← hs_tet_vert t ht j]
    exact (hs_tet_spec t ht).2.2.1 _ (hHull_vert qt j)

  have hm_of_mapTet : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (ht : t ∈ K_raw.tets),
      pkstMapTet m_of t = pkstKuhnTet (m_tet t ht) (k_tet t ht) := by
    intro t ht
    have h0 := hm_of_tetVert t ht 0
    have h1 := hm_of_tetVert t ht 1
    have h2 := hm_of_tetVert t ht 2
    have h3 := hm_of_tetVert t ht 3
    dsimp [tetVert, qtVert] at h0 h1 h2 h3
    dsimp [pkstMapTet]
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

  have hs_tet_on_vert : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (ht : t ∈ K_raw.tets) (v : Fin K_raw.n), v ∈ zhTetFinset t →
      s_tet t ht (W_ε (m_of v)) = vertOf v ∧
      W_ε (m_of v) ∈ pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t ht) (k_tet t ht)) := by
    intro t ht v hv
    obtain ⟨j, rfl⟩ := (hMem_zhTetFinset v t).mp hv
    rw [hm_of_tetVert t ht j]
    exact ⟨hs_tet_vert t ht j, hHull_vert _ j⟩

  have hTet_nodup4 : ∀ t ∈ K_raw.tets, [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup := by
    intro t ht
    have hMap_eq : [t.1, t.2.1, t.2.2.1, t.2.2.2].map m_of =
        [(pkstKuhnTet (m_tet t ht) (k_tet t ht)).1,
         (pkstKuhnTet (m_tet t ht) (k_tet t ht)).2.1,
         (pkstKuhnTet (m_tet t ht) (k_tet t ht)).2.2.1,
         (pkstKuhnTet (m_tet t ht) (k_tet t ht)).2.2.2] := by
      have := hm_of_mapTet t ht
      dsimp [pkstMapTet] at this
      rw [← this]
      rfl
    exact List.Nodup.of_map m_of (by rw [hMap_eq]; exact hKuhn_nodup _ _)

  
  have hTets_raw_props : ∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 ∧
      ∃ (m : PKSTZ3) (k : Fin 6), pkstMapTet m_of t = pkstKuhnTet m k := by
    intro t ht
    refine ⟨?_, m_tet t ht, k_tet t ht, hm_of_mapTet t ht⟩
    have hnd := hTet_nodup4 t ht
    have htoFin : [t.1, t.2.1, t.2.2.1, t.2.2.2].toFinset = zhTetFinset t := by
      ext x; simp [zhTetFinset]
    rw [← htoFin, List.toFinset_card_of_nodup hnd]
    rfl

  
  have hNodup_raw_finsets : (K_raw.tets.map zhTetFinset).Nodup := by
    refine List.Nodup.map_on ?_ hNodup_tets_tuple
    intro t₁ ht₁ t₂ ht₂ hSetEq
    have hImgEq : (zhTetFinset t₁).image m_of = (zhTetFinset t₂).image m_of := by
      rw [hSetEq]
    have hImg_pkst : ∀ t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n,
        (zhTetFinset t).image m_of = pkstTetZFinset (pkstMapTet m_of t) := by
      intro t; ext q; simp [zhTetFinset, pkstTetZFinset, pkstMapTet]
    rw [hImg_pkst t₁, hImg_pkst t₂, hm_of_mapTet t₁ ht₁, hm_of_mapTet t₂ ht₂] at hImgEq
    obtain ⟨hm_eq, hk_eq⟩ := hKuhn_set_eq _ _ _ _ hImgEq
    have hInj_t₂ : Function.Injective (tetVert t₂) :=
      hQtVert_inj_of_nodup (hTet_nodup4 t₂ ht₂)
    have hInj_qt₂ : Function.Injective (qtVert (pkstKuhnTet (m_tet t₂ ht₂) (k_tet t₂ ht₂))) :=
      hQtVert_inj_of_nodup (hKuhn_nodup _ _)
    have hEntry_eq : ∀ j : Fin 4, tetVert t₁ j = tetVert t₂ j := by
      intro j
      have hv_in₁ : tetVert t₁ j ∈ zhTetFinset t₁ := (hMem_zhTetFinset _ t₁).mpr ⟨j, rfl⟩
      rw [hSetEq] at hv_in₁
      obtain ⟨j', hj'⟩ := (hMem_zhTetFinset _ t₂).mp hv_in₁
      have hq_eq : qtVert (pkstKuhnTet (m_tet t₂ ht₂) (k_tet t₂ ht₂)) j' =
          qtVert (pkstKuhnTet (m_tet t₂ ht₂) (k_tet t₂ ht₂)) j := by
        rw [← hm_of_tetVert t₂ ht₂ j', hj', hm_of_tetVert t₁ ht₁ j, hm_eq, hk_eq]
      rw [← hj', hInj_qt₂ hq_eq]
    have e0 := hEntry_eq 0; have e1 := hEntry_eq 1
    have e2 := hEntry_eq 2; have e3 := hEntry_eq 3
    dsimp [tetVert] at e0 e1 e2 e3
    rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
    exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))

  
  have hComp_simp : ∀ s : Finset (Fin K_raw.n), IsCompact (zhSimplexCarrier K_raw.n s) := by
    intro s
    have hClosed : IsClosed (zhSimplexCarrier K_raw.n s) := by
      have hEq : zhSimplexCarrier K_raw.n s =
          (⋂ i : Fin K_raw.n, {w : Fin K_raw.n → ℝ | 0 ≤ w i}) ∩
          ({w : Fin K_raw.n → ℝ | ∑ i : Fin K_raw.n, w i = 1} ∩
           ⋂ i : Fin K_raw.n, {w : Fin K_raw.n → ℝ | i ∉ s → w i = 0}) := by
        ext w; simp [zhSimplexCarrier]
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
         (isClosed_iInter fun i => ?_))
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin K_raw.n => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
      hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ k : Fin K_raw.n, w k :=
      Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
    linarith [hw.2.1]

  have hComp_Kraw : IsCompact K_raw.carrier := by
    have hEq : K_raw.carrier =
        ⋃ t ∈ K_raw.tets.toFinset, zhSimplexCarrier K_raw.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K_raw.tets.toFinset.finite_toSet.isCompact_biUnion fun t _ =>
      hComp_simp (zhTetFinset t)

  have hSingle_in_simp : ∀ {s : Finset (Fin K_raw.n)} {v : Fin K_raw.n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K_raw.n s := by
    intro s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = v <;> simp [Pi.single_apply, h]
    · simp [Pi.single_apply]
    · intro i hi
      have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [Pi.single_apply, hne]

  have hBary_in_simp : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (lam : Fin 4 → ℝ), (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
      zhTetBaryComb K_raw.n t lam ∈ zhSimplexCarrier K_raw.n (zhTetFinset t) := by
    intro t lam hlam0 hlam1
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change 0 ≤
        lam 0 * (Pi.single t.1 (1 : ℝ) : Fin K_raw.n → ℝ) i +
        lam 1 * (Pi.single t.2.1 (1 : ℝ) : Fin K_raw.n → ℝ) i +
        lam 2 * (Pi.single t.2.2.1 (1 : ℝ) : Fin K_raw.n → ℝ) i +
        lam 3 * (Pi.single t.2.2.2 (1 : ℝ) : Fin K_raw.n → ℝ) i
      have hp : ∀ u : Fin K_raw.n, 0 ≤ (Pi.single u (1 : ℝ) : Fin K_raw.n → ℝ) i := by
        intro u; by_cases h : i = u <;> simp [Pi.single_apply, h]
      linarith [mul_nonneg (hlam0 0) (hp t.1), mul_nonneg (hlam0 1) (hp t.2.1),
                mul_nonneg (hlam0 2) (hp t.2.2.1), mul_nonneg (hlam0 3) (hp t.2.2.2)]
    · dsimp [zhTetBaryComb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have h1 : ∀ u : Fin K_raw.n, (∑ x : Fin K_raw.n, Pi.single u (1 : ℝ) x) = 1 := by
        intro u; simp [Pi.single_apply]
      rw [h1, h1, h1, h1, mul_one, mul_one, mul_one, mul_one]
      rw [← hlam1, Fin.sum_univ_four]
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h0, h1, h2, h3⟩
      dsimp [zhTetBaryComb]
      simp [Pi.single_apply, h0, h1, h2, h3]

  have hSimp_to_bary : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n),
      t ∈ K_raw.tets →
      ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
        (∀ j : Fin 4, 0 ≤ (![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2] : Fin 4 → ℝ) j) ∧
        (∑ j : Fin 4, (![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2] : Fin 4 → ℝ) j = 1) ∧
        w = zhTetBaryComb K_raw.n t ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2] := by
    intro t ht w hw
    have hnd := hTet_nodup4 t ht
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
    refine ⟨fun j => by fin_cases j <;> exact hw.1 _, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      have hcard_eq : ∑ i ∈ zhTetFinset t, w i = 1 := by
        rw [← hw.2.1]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hw.2.2 i hi
      rw [← hcard_eq]
      dsimp [zhTetFinset]
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
      ring
    · ext i
      change w i =
        w t.1 * (Pi.single t.1 (1 : ℝ) : Fin K_raw.n → ℝ) i +
        w t.2.1 * (Pi.single t.2.1 (1 : ℝ) : Fin K_raw.n → ℝ) i +
        w t.2.2.1 * (Pi.single t.2.2.1 (1 : ℝ) : Fin K_raw.n → ℝ) i +
        w t.2.2.2 * (Pi.single t.2.2.2 (1 : ℝ) : Fin K_raw.n → ℝ) i
      simp only [Pi.single_apply]
      by_cases hi0 : i = t.1
      · subst hi0; simp [h01, h02, h03]
      · by_cases hi1 : i = t.2.1
        · subst hi1; simp [Ne.symm h01, h12, h13]
        · by_cases hi2 : i = t.2.2.1
          · subst hi2; simp [Ne.symm h02, Ne.symm h12, h23]
          · by_cases hi3 : i = t.2.2.2
            · subst hi3; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]
            · have hnot : i ∉ zhTetFinset t := by simp [zhTetFinset, hi0, hi1, hi2, hi3]
              rw [hw.2.2 i hnot]
              simp [hi0, hi1, hi2, hi3]

  
  let Y_ε : (Fin K_raw.n → ℝ) → R3 := fun w => ∑ v : Fin K_raw.n, w v • W_ε (m_of v)
  have hCont_Yε : Continuous Y_ε :=
    continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

  have hYε_single : ∀ v : Fin K_raw.n, Y_ε (Pi.single v (1 : ℝ)) = W_ε (m_of v) := by
    intro v
    dsimp [Y_ε]
    simp [Pi.single_apply]

  have hYε_bary : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (lam : Fin 4 → ℝ),
      Y_ε (zhTetBaryComb K_raw.n t lam) =
        lam 0 • W_ε (m_of t.1) + lam 1 • W_ε (m_of t.2.1) +
        lam 2 • W_ε (m_of t.2.2.1) + lam 3 • W_ε (m_of t.2.2.2) := by
    intro t lam
    dsimp [Y_ε, zhTetBaryComb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    have hs : ∀ u : Fin K_raw.n,
        (∑ v : Fin K_raw.n, ((Pi.single u (1 : ℝ) : Fin K_raw.n → ℝ) v) • W_ε (m_of v)) =
        W_ε (m_of u) := by
      intro u; simp [Pi.single_apply]
    rw [hs, hs, hs, hs]

  have hYε_in_hull : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (ht : t ∈ K_raw.tets),
      ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
        Y_ε w ∈ pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t ht) (k_tet t ht)) := by
    intro t ht w hw
    rcases hSimp_to_bary t ht w hw with ⟨hlam0, hlam1, hEq_w⟩
    refine ⟨![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2], hlam0, hlam1, ?_⟩
    conv_lhs => rw [hEq_w]
    rw [hYε_bary]
    have hm := hm_of_mapTet t ht
    have hm0 := congrArg Prod.fst hm
    have hm1 := congrArg (fun q => q.2.1) hm
    have hm2 := congrArg (fun q => q.2.2.1) hm
    have hm3 := congrArg (fun q => q.2.2.2) hm
    dsimp [pkstMapTet] at hm0 hm1 hm2 hm3
    rw [hm0, hm1, hm2, hm3]

  let F_tet : (Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) →
      (Fin K_raw.n → ℝ) → Torus3 :=
    fun t w => if ht : t ∈ K_raw.tets then s_tet t ht (Y_ε w) else 0

  have hF_eq : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (ht : t ∈ K_raw.tets) (w : Fin K_raw.n → ℝ),
      F_tet t w = s_tet t ht (Y_ε w) := by
    intro t ht w; dsimp [F_tet]; rw [dif_pos ht]

  have hCont_F : ∀ t ∈ K_raw.tets,
      ContinuousOn (F_tet t) (zhSimplexCarrier K_raw.n (zhTetFinset t)) := by
    intro t ht
    have hCont_comp : ContinuousOn (fun w => s_tet t ht (Y_ε w))
        (zhSimplexCarrier K_raw.n (zhTetFinset t)) :=
      (hs_tet_spec t ht).1.comp hCont_Yε.continuousOn (hYε_in_hull t ht)
    exact hCont_comp.congr (fun w _ => hF_eq t ht w)

  have hCompat_F : ∀ t₁ ∈ K_raw.tets, ∀ t₂ ∈ K_raw.tets,
      ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t₁) ∩
            zhSimplexCarrier K_raw.n (zhTetFinset t₂),
        F_tet t₁ w = F_tet t₂ w := by
    intro t₁ ht₁ t₂ ht₂ w ⟨hw₁, hw₂⟩
    rw [hF_eq t₁ ht₁ w, hF_eq t₂ ht₂ w]
    have hex_pos : ∃ v : Fin K_raw.n, 0 < w v := by
      by_contra hall0
      have h0 : ∀ v : Fin K_raw.n, w v = 0 :=
        fun v => le_antisymm (le_of_not_gt fun hp => hall0 ⟨v, hp⟩) (hw₁.1 v)
      have hsum0 : ∑ v : Fin K_raw.n, w v = 0 := Finset.sum_eq_zero (fun v _ => h0 v)
      linarith [hw₁.2.1]
    obtain ⟨v_star, hv_pos⟩ := hex_pos
    have hv_in₁ : v_star ∈ zhTetFinset t₁ := by
      by_contra hni; linarith [hw₁.2.2 v_star hni]
    have hv_in₂ : v_star ∈ zhTetFinset t₂ := by
      by_contra hni; linarith [hw₂.2.2 v_star hni]
    rcases hs_tet_on_vert t₁ ht₁ v_star hv_in₁ with ⟨hs₁_v, hy_v₁⟩
    rcases hs_tet_on_vert t₂ ht₂ v_star hv_in₂ with ⟨hs₂_v, hy_v₂⟩
    let τ₁ := pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t₁ ht₁) (k_tet t₁ ht₁))
    let τ₂ := pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t₂ ht₂) (k_tet t₂ ht₂))
    have hConv12 : Convex ℝ (τ₁ ∩ τ₂) := (hHull_convex _).inter (hHull_convex _)
    refine hSecUniq hConv12.isPreconnected ⟨hy_v₁, hy_v₂⟩
      ((hs_tet_spec t₁ ht₁).1.mono Set.inter_subset_left)
      ((hs_tet_spec t₂ ht₂).1.mono Set.inter_subset_right)
      ((hs_tet_spec t₁ ht₁).2.1.mono_left Set.inter_subset_left)
      ((hs_tet_spec t₂ ht₂).2.1.mono_left Set.inter_subset_right)
      (fun y hy => (hs_tet_spec t₁ ht₁).2.2.1 y hy.1)
      (fun y hy => (hs_tet_spec t₂ ht₂).2.2.1 y hy.2)
      (hs₁_v.trans hs₂_v.symm)
      (Y_ε w) ⟨hYε_in_hull t₁ ht₁ w hw₁, hYε_in_hull t₂ ht₂ w hw₂⟩

  have hInj_F : ∀ t₁ ∈ K_raw.tets, ∀ t₂ ∈ K_raw.tets,
      ∀ w₁ ∈ zhSimplexCarrier K_raw.n (zhTetFinset t₁),
      ∀ w₂ ∈ zhSimplexCarrier K_raw.n (zhTetFinset t₂),
        F_tet t₁ w₁ = F_tet t₂ w₂ → w₁ = w₂ := by
    intro t₁ ht₁ t₂ ht₂ w₁ hw₁ w₂ hw₂ hFEq
    rw [hF_eq t₁ ht₁ w₁, hF_eq t₂ ht₂ w₂] at hFEq
    have hy₁_mem := hYε_in_hull t₁ ht₁ w₁ hw₁
    have hy₂_mem := hYε_in_hull t₂ ht₂ w₂ hw₂
    have hY_eq : Y_ε w₁ = Y_ε w₂ := by
      calc
        Y_ε w₁ = ψ (s_tet t₁ ht₁ (Y_ε w₁)) := ((hs_tet_spec t₁ ht₁).2.2.1 _ hy₁_mem).symm
        _ = ψ (s_tet t₂ ht₂ (Y_ε w₂)) := by rw [hFEq]
        _ = Y_ε w₂ := (hs_tet_spec t₂ ht₂).2.2.1 _ hy₂_mem
    let τ₁ := pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t₁ ht₁) (k_tet t₁ ht₁))
    let τ₂ := pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t₂ ht₂) (k_tet t₂ ht₂))
    have hy_inter : Y_ε w₁ ∈ τ₁ ∩ τ₂ := ⟨hy₁_mem, hY_eq ▸ hy₂_mem⟩
    have hs_agree : ∀ y ∈ τ₁ ∩ τ₂, s_tet t₁ ht₁ y = s_tet t₂ ht₂ y :=
      hSecUniq ((hHull_convex _).inter (hHull_convex _)).isPreconnected hy_inter
        ((hs_tet_spec t₁ ht₁).1.mono Set.inter_subset_left)
        ((hs_tet_spec t₂ ht₂).1.mono Set.inter_subset_right)
        ((hs_tet_spec t₁ ht₁).2.1.mono_left Set.inter_subset_left)
        ((hs_tet_spec t₂ ht₂).2.1.mono_left Set.inter_subset_right)
        (fun y hy => (hs_tet_spec t₁ ht₁).2.2.1 y hy.1)
        (fun y hy => (hs_tet_spec t₂ ht₂).2.2.1 y hy.2)
        (by rw [hFEq, hY_eq])
    have hOneDir : ∀ (ta tb : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
        (hta : ta ∈ K_raw.tets) (htb : tb ∈ K_raw.tets)
        (wa wb : Fin K_raw.n → ℝ),
        wa ∈ zhSimplexCarrier K_raw.n (zhTetFinset ta) →
        wb ∈ zhSimplexCarrier K_raw.n (zhTetFinset tb) →
        Y_ε wa = Y_ε wb →
        (∀ y ∈ pkstTetHull (h 0) ε (pkstKuhnTet (m_tet ta hta) (k_tet ta hta)) ∩
               pkstTetHull (h 0) ε (pkstKuhnTet (m_tet tb htb) (k_tet tb htb)),
          s_tet ta hta y = s_tet tb htb y) →
        ∀ v : Fin K_raw.n, 0 < wa v → wa v = wb v := by
      intro ta tb hta htb wa wb hwa hwb hYab hsab v hv_pos
      have hv_ina : v ∈ zhTetFinset ta := by
        by_contra hni; linarith [hwa.2.2 v hni]
      obtain ⟨j_a, hj_a⟩ := (hMem_zhTetFinset v ta).mp hv_ina
      rcases hSimp_to_bary ta hta wa hwa with ⟨hlama0, hlama1, hEqa⟩
      rcases hSimp_to_bary tb htb wb hwb with ⟨hlamb0, hlamb1, hEqb⟩
      let lama : Fin 4 → ℝ := ![wa ta.1, wa ta.2.1, wa ta.2.2.1, wa ta.2.2.2]
      let lamb : Fin 4 → ℝ := ![wb tb.1, wb tb.2.1, wb tb.2.2.1, wb tb.2.2.2]
      have hlama_ja : lama j_a = wa v := by
        rw [← hj_a]; fin_cases j_a <;> rfl
      let qta := pkstKuhnTet (m_tet ta hta) (k_tet ta hta)
      let qtb := pkstKuhnTet (m_tet tb htb) (k_tet tb htb)
      have hCombEq :
          lama 0 • W_ε qta.1 + lama 1 • W_ε qta.2.1 +
          lama 2 • W_ε qta.2.2.1 + lama 3 • W_ε qta.2.2.2 =
          lamb 0 • W_ε qtb.1 + lamb 1 • W_ε qtb.2.1 +
          lamb 2 • W_ε qtb.2.2.1 + lamb 3 • W_ε qtb.2.2.2 := by
        have hma := hm_of_mapTet ta hta
        have hmb := hm_of_mapTet tb htb
        have ya : Y_ε wa = lama 0 • W_ε qta.1 + lama 1 • W_ε qta.2.1 +
            lama 2 • W_ε qta.2.2.1 + lama 3 • W_ε qta.2.2.2 := by
          conv_lhs => rw [hEqa]
          rw [hYε_bary]
          have ha0 : m_of ta.1 = qta.1 := congrArg Prod.fst hma
          have ha1 : m_of ta.2.1 = qta.2.1 := congrArg (fun q => q.2.1) hma
          have ha2 : m_of ta.2.2.1 = qta.2.2.1 := congrArg (fun q => q.2.2.1) hma
          have ha3 : m_of ta.2.2.2 = qta.2.2.2 := congrArg (fun q => q.2.2.2) hma
          rw [ha0, ha1, ha2, ha3]
        have yb : Y_ε wb = lamb 0 • W_ε qtb.1 + lamb 1 • W_ε qtb.2.1 +
            lamb 2 • W_ε qtb.2.2.1 + lamb 3 • W_ε qtb.2.2.2 := by
          conv_lhs => rw [hEqb]
          rw [hYε_bary]
          have hb0 : m_of tb.1 = qtb.1 := congrArg Prod.fst hmb
          have hb1 : m_of tb.2.1 = qtb.2.1 := congrArg (fun q => q.2.1) hmb
          have hb2 : m_of tb.2.2.1 = qtb.2.2.1 := congrArg (fun q => q.2.2.1) hmb
          have hb3 : m_of tb.2.2.2 = qtb.2.2.2 := congrArg (fun q => q.2.2.2) hmb
          rw [hb0, hb1, hb2, hb3]
        rw [← ya, ← yb, hYab]
      obtain ⟨j_b, hq_ab, hlam_ab⟩ :=
        hShared_weights (m_tet ta hta) (m_tet tb htb) (k_tet ta hta) (k_tet tb htb)
          lama lamb hlama0 hlama1 hlamb0 hlamb1 hCombEq j_a (by linarith)
      have hy_in_both : W_ε (qtVert qta j_a) ∈
          pkstTetHull (h 0) ε qta ∩ pkstTetHull (h 0) ε qtb :=
        ⟨hHull_vert qta j_a, hq_ab ▸ hHull_vert qtb j_b⟩
      have hvert_eq : vertOf (tetVert ta j_a) = vertOf (tetVert tb j_b) := by
        rw [← hs_tet_vert ta hta j_a, ← hs_tet_vert tb htb j_b, ← hq_ab]
        exact hsab _ hy_in_both
      have hjb_v : tetVert tb j_b = v := by
        rw [← hj_a]
        exact (hInj_vertOf hvert_eq).symm
      have hlamb_jb : lamb j_b = wb v := by
        rw [← hjb_v]; fin_cases j_b <;> rfl
      linarith
    ext v
    rcases lt_or_eq_of_le (hw₁.1 v) with hv1_pos | hv1_zero
    · exact hOneDir t₁ t₂ ht₁ ht₂ w₁ w₂ hw₁ hw₂ hY_eq hs_agree v hv1_pos
    · rcases lt_or_eq_of_le (hw₂.1 v) with hv2_pos | hv2_zero
      · exact (hOneDir t₂ t₁ ht₂ ht₁ w₂ w₁ hw₂ hw₁ hY_eq.symm
          (fun y hy => (hs_agree y ⟨hy.2, hy.1⟩).symm) v hv2_pos).symm
      · linarith

  
  let piecePhi : List (Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) →
      (Fin K_raw.n → ℝ) → Torus3 :=
    fun L => L.foldr (fun t₀ acc w =>
      if w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t₀) then F_tet t₀ w else acc w) (fun _ => 0)

  have hPiece_props : ∀ L : List (Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n),
      (∀ t ∈ L, t ∈ K_raw.tets) →
      let S_L := {w : Fin K_raw.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t)}
      IsClosed S_L ∧
      (∀ t ∈ L, ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t), piecePhi L w = F_tet t w) ∧
      ContinuousOn (piecePhi L) S_L := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEmpty : {w : Fin K_raw.n → ℝ |
          ∃ t ∈ ([] : List _), w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t)} = ∅ := by
        ext w; simp
      refine ⟨by rw [hEmpty]; exact isClosed_empty, ?_, by rw [hEmpty]; exact continuousOn_empty _⟩
      intro _ ht; cases ht
    | cons t₀ ts ih =>
      intro hSub
      have ht₀ : t₀ ∈ K_raw.tets := hSub t₀ List.mem_cons_self
      have hts : ∀ t ∈ ts, t ∈ K_raw.tets :=
        fun t ht => hSub t (List.mem_cons_of_mem _ ht)
      rcases ih hts with ⟨hClosed_ts, hEval_ts, hCont_ts⟩
      let S_ts := {w : Fin K_raw.n → ℝ | ∃ t ∈ ts, w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t)}
      let S_0 := zhSimplexCarrier K_raw.n (zhTetFinset t₀)
      have hClosed_0 : IsClosed S_0 := (hComp_simp (zhTetFinset t₀)).isClosed
      have hUnion_eq : {w : Fin K_raw.n → ℝ |
          ∃ t ∈ t₀ :: ts, w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t)} = S_0 ∪ S_ts := by
        ext w
        simp only [Set.mem_setOf_eq, List.mem_cons, exists_eq_or_imp, Set.mem_union]
        rfl
      have hEval_cons : ∀ t ∈ t₀ :: ts,
          ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
          piecePhi (t₀ :: ts) w = F_tet t w := by
        intro t ht_mem w hw
        change (if w ∈ S_0 then F_tet t₀ w else piecePhi ts w) = F_tet t w
        by_cases hw0 : w ∈ S_0
        · rw [if_pos hw0]
          exact hCompat_F t₀ ht₀ t (hSub t ht_mem) w ⟨hw0, hw⟩
        · rw [if_neg hw0]
          rcases List.mem_cons.mp ht_mem with rfl | ht_ts
          · exact False.elim (hw0 hw)
          · exact hEval_ts t ht_ts w hw
      refine ⟨by rw [hUnion_eq]; exact hClosed_0.union hClosed_ts, hEval_cons, ?_⟩
      rw [hUnion_eq]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_0 hClosed_ts
      · exact (hCont_F t₀ ht₀).congr
          (fun w hw => hEval_cons t₀ List.mem_cons_self w hw)
      · refine hCont_ts.congr ?_
        rintro w ⟨t, ht_ts, hw_t⟩
        rw [hEval_cons t (List.mem_cons_of_mem _ ht_ts) w hw_t, hEval_ts t ht_ts w hw_t]

  let Φ_raw : (Fin K_raw.n → ℝ) → Torus3 := piecePhi K_raw.tets
  have hΦraw_eval : ∀ t ∈ K_raw.tets, ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
      Φ_raw w = F_tet t w :=
    (hPiece_props K_raw.tets (fun _ ht => ht)).2.1
  have hCont_Φraw : ContinuousOn Φ_raw K_raw.carrier :=
    (hPiece_props K_raw.tets (fun _ ht => ht)).2.2

  have hΦraw_single : ∀ v : Fin K_raw.n, Φ_raw (Pi.single v (1 : ℝ)) = vertOf v := by
    intro v
    obtain ⟨t, ht, hv⟩ := hNoOrph_raw v
    rw [hΦraw_eval t ht _ (hSingle_in_simp hv), hF_eq t ht, hYε_single v]
    exact (hs_tet_on_vert t ht v hv).1

  have hInj_Φraw : Set.InjOn Φ_raw K_raw.carrier := by
    rintro w₁ ⟨t₁, ht₁, hw₁⟩ w₂ ⟨t₂, ht₂, hw₂⟩ hEq
    rw [hΦraw_eval t₁ ht₁ w₁ hw₁, hΦraw_eval t₂ ht₂ w₂ hw₂] at hEq
    exact hInj_F t₁ ht₁ t₂ ht₂ w₁ hw₁ w₂ hw₂ hEq

  let Φ_raw_inv : Torus3 → (Fin K_raw.n → ℝ) := fun p =>
    if hp : ∃ w ∈ K_raw.carrier, Φ_raw w = p then Classical.choose hp else 0

  
  have hLeft_Φraw : ∀ w ∈ K_raw.carrier, Φ_raw_inv (Φ_raw w) = w := by
    intro w hw
    have hex : ∃ w' ∈ K_raw.carrier, Φ_raw w' = Φ_raw w := ⟨w, hw, rfl⟩
    dsimp [Φ_raw_inv]
    simp only [hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨hw', hEq⟩
    exact hInj_Φraw hw' hw hEq

  have hMaps_Φrawinv : Set.MapsTo Φ_raw_inv (Φ_raw '' K_raw.carrier) K_raw.carrier := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hLeft_Φraw w hw]
    exact hw

  have hRight_Φraw : ∀ p ∈ Φ_raw '' K_raw.carrier, Φ_raw (Φ_raw_inv p) = p := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hLeft_Φraw w hw]

  have hCont_Φrawinv : ContinuousOn Φ_raw_inv (Φ_raw '' K_raw.carrier) := by
    rw [continuousOn_iff_isClosed]
    intro F_cl hClosed_F
    have hComp_KF : IsCompact (K_raw.carrier ∩ F_cl) := hComp_Kraw.inter_right hClosed_F
    have hClosed_img : IsClosed (Φ_raw '' (K_raw.carrier ∩ F_cl)) :=
      (hComp_KF.image_of_continuousOn (hCont_Φraw.mono Set.inter_subset_left)).isClosed
    refine ⟨Φ_raw '' (K_raw.carrier ∩ F_cl), hClosed_img, ?_⟩
    ext p
    constructor
    · rintro ⟨hpF, w, hw, rfl⟩
      rw [Set.mem_preimage, hLeft_Φraw w hw] at hpF
      exact ⟨⟨w, ⟨hw, hpF⟩, rfl⟩, Set.mem_image_of_mem Φ_raw hw⟩
    · rintro ⟨⟨w, ⟨hw, hwF⟩, rfl⟩, _⟩
      refine ⟨?_, Set.mem_image_of_mem Φ_raw hw⟩
      rw [Set.mem_preimage, hLeft_Φraw w hw]
      exact hwF

  
  
  
  
  have hChart_tet_agree : ∀ (c : Set Torus3 × (R3 → Torus3)), c ∈ charts →
      ∀ (v : Fin K_raw.n), vertOf v ∈ c.1 → Metric.ball (ψ (vertOf v)) η_E ⊆ ψ '' c.1 →
      ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) (ht : t ∈ K_raw.tets),
        v ∈ zhTetFinset t →
        pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t ht) (k_tet t ht)) ⊆ ψ '' c.1 ∧
        ∀ y ∈ pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t ht) (k_tet t ht)),
          s_tet t ht y = c.2 y := by
    intro c hc v hv_c hBall_c t ht hv_t
    rcases hCharts_props c hc with ⟨hc_subM, hc_cont, hc_left, hc_right, _⟩
    rcases hs_tet_on_vert t ht v hv_t with ⟨hs_v, hy_v⟩
    let τ := pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t ht) (k_tet t ht))
    have hSub : τ ⊆ ψ '' c.1 := by
      intro y hy
      apply hBall_c
      rw [Metric.mem_ball, ← hm_of_spec v]
      exact lt_trans (hHull_diam _ _ y (W_ε (m_of v)) hy hy_v) h2ε_lt_ηE
    refine ⟨hSub, ?_⟩
    refine hSecUniq (hHull_convex _).isPreconnected hy_v
      (hs_tet_spec t ht).1 (hc_cont.mono hSub)
      (hs_tet_spec t ht).2.1 (fun y hy => hc_subM (hc_right y (hSub hy)).1)
      (hs_tet_spec t ht).2.2.1 (fun y hy => (hc_right y (hSub hy)).2) ?_
    rw [hs_v, hm_of_spec v, hc_left (vertOf v) hv_c]

  
  have hOsc_raw : ∀ t ∈ K_raw.tets, ∀ v ∈ zhTetFinset t,
      ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
        |dist (Φ_raw w) pbtcPunctureCenter -
          dist (Φ_raw (Pi.single v 1)) pbtcPunctureCenter| < 1 / 512 := by
    intro t ht v hv w hw
    rw [hΦraw_single v, hΦraw_eval t ht w hw, hF_eq t ht w]
    have hv_9 : 9 / 256 ≤ dist (vertOf v) pbtcPunctureCenter := by
      linarith [hVert_dist_raw v]
    obtain ⟨c, hc, hv_c, hBall_c⟩ := hCharts_cover (vertOf v) hv_9
    rcases hCharts_props c hc with ⟨_, _, _, hc_right, hc_osc⟩
    rcases hChart_tet_agree c hc v hv_c hBall_c t ht hv with ⟨hSub_τ, hs_eq⟩
    have hyw := hYε_in_hull t ht w hw
    rw [hs_eq (Y_ε w) hyw]
    have hcw_mem : c.2 (Y_ε w) ∈ c.1 := (hc_right (Y_ε w) (hSub_τ hyw)).1
    exact lt_trans (hc_osc _ hcw_mem _ hv_c) (by norm_num)

  
  have hStar24_raw : ∀ v : Fin K_raw.n,
      13 / 256 < dist (Φ_raw (Pi.single v 1)) pbtcPunctureCenter →
      IsPKSTFullStar24 K_raw m_of v := by
    intro v hv_13
    rw [hΦraw_single v] at hv_13
    have hv_9 : 9 / 256 ≤ dist (vertOf v) pbtcPunctureCenter := by linarith
    obtain ⟨c, hc, hv_c, hBall_c⟩ := hCharts_cover (vertOf v) hv_9
    rcases hCharts_props c hc with ⟨hc_subM, hc_cont, hc_left, hc_right, hc_osc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u₁ u₂ ⟨t₁, ht₁, hv₁, hu₁⟩ ⟨t₂, ht₂, hv₂, hu₂⟩ hm_eq
      rcases hChart_tet_agree c hc v hv_c hBall_c t₁ ht₁ hv₁ with ⟨_, hs₁_eq⟩
      rcases hChart_tet_agree c hc v hv_c hBall_c t₂ ht₂ hv₂ with ⟨_, hs₂_eq⟩
      rcases hs_tet_on_vert t₁ ht₁ u₁ hu₁ with ⟨hu₁_val, hy₁⟩
      rcases hs_tet_on_vert t₂ ht₂ u₂ hu₂ with ⟨hu₂_val, hy₂⟩
      apply hInj_vertOf
      rw [← hu₁_val, hs₁_eq _ hy₁, hm_eq, ← hs₂_eq _ hy₂, hu₂_val]
    · intro t ht hv_t
      have hm_in : m_of v ∈ pkstTetZFinset (pkstKuhnTet (m_tet t ht) (k_tet t ht)) := by
        obtain ⟨j, rfl⟩ := (hMem_zhTetFinset v t).mp hv_t
        rw [hm_of_tetVert t ht j]
        exact (hMem_pkstFinset _ _).mpr ⟨j, rfl⟩
      obtain ⟨dk, hdk, hEq_qt⟩ := hStar24_to_offset (m_of v) (m_tet t ht) (k_tet t ht) hm_in
      exact ⟨dk, hdk, (hm_of_mapTet t ht).trans hEq_qt⟩
    · intro dk hdk
      let m' := pkstZAdd (m_of v) dk.1
      let k' := dk.2
      let qt' := pkstKuhnTet m' k'
      let τ' := pkstTetHull (h 0) ε qt'
      obtain ⟨j_v, hj_v⟩ := hStar24_from_offset (m_of v) dk hdk
      have hmv_in_τ' : W_ε (m_of v) ∈ τ' := by
        rw [← hj_v]
        exact hHull_vert qt' j_v
      have hτ'_sub : τ' ⊆ ψ '' c.1 := by
        intro y hy
        apply hBall_c
        rw [Metric.mem_ball, ← hm_of_spec v]
        exact lt_trans (hHull_diam m' k' y (W_ε (m_of v)) hy hmv_in_τ') h2ε_lt_ηE
      let pt' := pkstMapTet (c.2 ∘ W_ε) qt'
      have hDist_j : ∀ j : Fin 4,
          5 / 128 ≤ dist (c.2 (W_ε (qtVert qt' j))) pbtcPunctureCenter := by
        intro j
        have hmem_c : c.2 (W_ε (qtVert qt' j)) ∈ c.1 :=
          (hc_right _ (hτ'_sub (hHull_vert qt' j))).1
        have hosc := abs_lt.mp (hc_osc _ hmem_c (vertOf v) hv_c)
        linarith
      have hpt'_valid : IsValidLiftedTet pt' := by
        refine ⟨hDist_j 0, hDist_j 1, hDist_j 2, hDist_j 3, m', k', c.2,
          hc_cont.mono hτ'_sub,
          fun y hy => hc_subM (hc_right y (hτ'_sub hy)).1,
          fun y hy => (hc_right y (hτ'_sub hy)).2, rfl⟩
      obtain ⟨t, ht_mem, ht_map⟩ := hRawPt_to_tet pt' ((hMem_rawPt_iff pt').mpr hpt'_valid)
      have ht_vert_eq : ∀ j : Fin 4, vertOf (tetVert t j) = c.2 (W_ε (qtVert qt' j)) := by
        intro j
        fin_cases j
        · exact congrArg Prod.fst ht_map
        · exact congrArg (fun q => q.2.1) ht_map
        · exact congrArg (fun q => q.2.2.1) ht_map
        · exact congrArg (fun q => q.2.2.2) ht_map
      have hv_in_t : v ∈ zhTetFinset t := by
        refine (hMem_zhTetFinset v t).mpr ⟨j_v, hInj_vertOf ?_⟩
        rw [ht_vert_eq j_v, hj_v, hm_of_spec v, hc_left (vertOf v) hv_c]
      have hm_t_eq : pkstMapTet m_of t = qt' := by
        have hEntry : ∀ j : Fin 4, m_of (tetVert t j) = qtVert qt' j := by
          intro j
          apply hInj_Wε
          rw [hm_of_spec, ht_vert_eq j]
          exact (hc_right _ (hτ'_sub (hHull_vert qt' j))).2
        have e0 := hEntry 0; have e1 := hEntry 1; have e2 := hEntry 2; have e3 := hEntry 3
        dsimp [tetVert, qtVert] at e0 e1 e2 e3
        rcases qt' with ⟨q₀, q₁, q₂, q₃⟩
        exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
      exact ⟨t, ht_mem, hv_in_t, hm_t_eq⟩

  
  have hExtCov_raw : ∀ p : Torus3, 1 / 16 ≤ dist p pbtcPunctureCenter →
      ∃ t ∈ K_raw.tets, ∃ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
        Φ_raw w = p ∧
        ∀ v ∈ zhTetFinset t,
          31 / 512 < dist (Φ_raw (Pi.single v 1)) pbtcPunctureCenter := by
    intro p hp_16
    have hp_9 : 9 / 256 ≤ dist p pbtcPunctureCenter := by linarith
    obtain ⟨c, hc, hp_c, hBall_c⟩ := hCharts_cover p hp_9
    rcases hCharts_props c hc with ⟨hc_subM, hc_cont, hc_left, hc_right, hc_osc⟩
    obtain ⟨m, k, hψp_in_τ⟩ := hKuhn_cov (ψ p)
    let qt := pkstKuhnTet m k
    let τ := pkstTetHull (h 0) ε qt
    have hτ_sub : τ ⊆ ψ '' c.1 := by
      intro y hy
      apply hBall_c
      rw [Metric.mem_ball]
      exact lt_trans (hHull_diam m k y (ψ p) hy hψp_in_τ) h2ε_lt_ηE
    let pt := pkstMapTet (c.2 ∘ W_ε) qt
    have hDist_31 : ∀ j : Fin 4,
        31 / 512 < dist (c.2 (W_ε (qtVert qt j))) pbtcPunctureCenter := by
      intro j
      have hmem_c : c.2 (W_ε (qtVert qt j)) ∈ c.1 :=
        (hc_right _ (hτ_sub (hHull_vert qt j))).1
      have hosc := abs_lt.mp (hc_osc _ hmem_c p hp_c)
      linarith
    have hDist_5 : ∀ j : Fin 4,
        5 / 128 ≤ dist (c.2 (W_ε (qtVert qt j))) pbtcPunctureCenter :=
      fun j => by linarith [hDist_31 j]
    have hpt_valid : IsValidLiftedTet pt := by
      refine ⟨hDist_5 0, hDist_5 1, hDist_5 2, hDist_5 3,
              m, k, c.2, hc_cont.mono hτ_sub,
              fun y hy => hc_subM (hc_right y (hτ_sub hy)).1,
              fun y hy => (hc_right y (hτ_sub hy)).2, rfl⟩
    obtain ⟨t, ht_mem, ht_map⟩ := hRawPt_to_tet pt ((hMem_rawPt_iff pt).mpr hpt_valid)
    have ht_vert_eq : ∀ j : Fin 4, vertOf (tetVert t j) = c.2 (W_ε (qtVert qt j)) := by
      intro j
      fin_cases j
      · exact congrArg Prod.fst ht_map
      · exact congrArg (fun q => q.2.1) ht_map
      · exact congrArg (fun q => q.2.2.1) ht_map
      · exact congrArg (fun q => q.2.2.2) ht_map
    have hm_t_eq : pkstMapTet m_of t = qt := by
      have hEntry : ∀ j : Fin 4, m_of (tetVert t j) = qtVert qt j := by
        intro j
        apply hInj_Wε
        rw [hm_of_spec, ht_vert_eq j]
        exact (hc_right _ (hτ_sub (hHull_vert qt j))).2
      have e0 := hEntry 0; have e1 := hEntry 1; have e2 := hEntry 2; have e3 := hEntry 3
      dsimp [tetVert, qtVert] at e0 e1 e2 e3
      rcases qt with ⟨q₀, q₁, q₂, q₃⟩
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
    rcases hψp_in_τ with ⟨lam, hlam0, hlam1, hψp_eq⟩
    let w := zhTetBaryComb K_raw.n t lam
    have hw_mem : w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t) :=
      hBary_in_simp t lam hlam0 hlam1
    have hm0_t : m_of t.1 = qt.1 := congrArg Prod.fst hm_t_eq
    have hm1_t : m_of t.2.1 = qt.2.1 := congrArg (fun q => q.2.1) hm_t_eq
    have hm2_t : m_of t.2.2.1 = qt.2.2.1 := congrArg (fun q => q.2.2.1) hm_t_eq
    have hm3_t : m_of t.2.2.2 = qt.2.2.2 := congrArg (fun q => q.2.2.2) hm_t_eq
    have hYw_eq : Y_ε w = ψ p := by
      rw [hYε_bary, hψp_eq, hm0_t, hm1_t, hm2_t, hm3_t]
    have hqt_eq' : pkstKuhnTet (m_tet t ht_mem) (k_tet t ht_mem) = qt :=
      (hm_of_mapTet t ht_mem).symm.trans hm_t_eq
    have hs_eq_c2 : s_tet t ht_mem (ψ p) = c.2 (ψ p) := by
      have hψp_in_τt : ψ p ∈ pkstTetHull (h 0) ε
          (pkstKuhnTet (m_tet t ht_mem) (k_tet t ht_mem)) := by
        rw [hqt_eq']
        exact ⟨lam, hlam0, hlam1, hψp_eq⟩
      have hτt_sub : pkstTetHull (h 0) ε
          (pkstKuhnTet (m_tet t ht_mem) (k_tet t ht_mem)) ⊆ ψ '' c.1 := by
        rwa [hqt_eq']
      have hy0_mem : W_ε (m_of t.1) ∈
          pkstTetHull (h 0) ε (pkstKuhnTet (m_tet t ht_mem) (k_tet t ht_mem)) :=
        (hs_tet_on_vert t ht_mem t.1 (by simp [zhTetFinset])).2
      have hy0_agree : s_tet t ht_mem (W_ε (m_of t.1)) = c.2 (W_ε (m_of t.1)) := by
        rw [(hs_tet_on_vert t ht_mem t.1 (by simp [zhTetFinset])).1, hm0_t]
        exact ht_vert_eq 0
      exact hSecUniq (hHull_convex _).isPreconnected hy0_mem
        (hs_tet_spec t ht_mem).1 (hc_cont.mono hτt_sub)
        (hs_tet_spec t ht_mem).2.1 (fun y hy => hc_subM (hc_right y (hτt_sub hy)).1)
        (hs_tet_spec t ht_mem).2.2.1 (fun y hy => (hc_right y (hτt_sub hy)).2)
        hy0_agree (ψ p) hψp_in_τt
    refine ⟨t, ht_mem, w, hw_mem, ?_, ?_⟩
    · rw [hΦraw_eval t ht_mem w hw_mem, hF_eq t ht_mem w, hYw_eq, hs_eq_c2, hc_left p hp_c]
    · intro v hv
      obtain ⟨j, rfl⟩ := (hMem_zhTetFinset v t).mp hv
      rw [hΦraw_single, ht_vert_eq j]
      exact hDist_31 j

  
  have hBorig_sub : Metric.closedBall (h 0) (8 * ε) ⊆ Metric.closedBall (h 0) δ_orig :=
    Metric.closedBall_subset_closedBall h8ε_le_δorig

  have hColVert_in_orig : ∀ v : Fin K_col.n,
      W_ε (m_col v) ∈ Metric.closedBall (h 0) δ_orig := by
    intro v
    apply hBorig_sub
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hColVert_ball (m_col v) (hBounds_col v)

  have hColTet_hull_in_orig : ∀ (t_c : Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n)
      (m : PKSTZ3) (k : Fin 6),
      pkstMapTet m_col t_c = pkstKuhnTet m k →
      pkstTetHull (h 0) ε (pkstKuhnTet m k) ⊆ Metric.closedBall (h 0) δ_orig := by
    intro t_c m k hMap y hy
    rcases hy with ⟨lam, hlam0, hlam1, hy_eq⟩
    rw [hy_eq]
    apply hBorig_sub
    have h0 : (pkstKuhnTet m k).1 = m_col t_c.1 := (congrArg Prod.fst hMap).symm
    have h1 : (pkstKuhnTet m k).2.1 = m_col t_c.2.1 := (congrArg (fun q => q.2.1) hMap).symm
    have h2 : (pkstKuhnTet m k).2.2.1 = m_col t_c.2.2.1 := (congrArg (fun q => q.2.2.1) hMap).symm
    have h3 : (pkstKuhnTet m k).2.2.2 = m_col t_c.2.2.2 := (congrArg (fun q => q.2.2.2) hMap).symm
    change lam 0 • W_ε (pkstKuhnTet m k).1 + lam 1 • W_ε (pkstKuhnTet m k).2.1 +
      lam 2 • W_ε (pkstKuhnTet m k).2.2.1 + lam 3 • W_ε (pkstKuhnTet m k).2.2.2 ∈ _
    rw [h0, h1, h2, h3]
    exact hColHull_ball (m_col t_c.1) (m_col t_c.2.1) (m_col t_c.2.2.1) (m_col t_c.2.2.2)
      lam (hBounds_col t_c.1) (hBounds_col t_c.2.1) (hBounds_col t_c.2.2.1) (hBounds_col t_c.2.2.2)
      hlam0 hlam1

  have hColTet_in_rawPt : ∀ t_c ∈ K_col.tets,
      pkstMapTet (s₀ ∘ W_ε ∘ m_col) t_c ∈ rawPtList := by
    intro t_c ht_c
    obtain ⟨m, k, hMap⟩ := hTets_col t_c ht_c
    have hτ_sub := hColTet_hull_in_orig t_c m k hMap
    rw [hMem_rawPt_iff]
    have hd : ∀ v : Fin K_col.n, 5 / 128 ≤ dist (s₀ (W_ε (m_col v))) pbtcPunctureCenter :=
      fun v => by linarith [(hOrig_props _ (hColVert_in_orig v)).2.1]
    refine ⟨hd t_c.1, hd t_c.2.1, hd t_c.2.2.1, hd t_c.2.2.2,
      m, k, s₀, hCont_s₀.continuousOn,
      fun y hy => (hOrig_props y (hτ_sub hy)).2.2.1,
      fun y hy => (hOrig_props y (hτ_sub hy)).2.2.2, ?_⟩
    have hcomp : pkstMapTet (s₀ ∘ W_ε) (pkstMapTet m_col t_c) =
        pkstMapTet (s₀ ∘ W_ε ∘ m_col) t_c := rfl
    rw [← hMap, hcomp]

  have hColVert_in_V : ∀ v : Fin K_col.n, s₀ (W_ε (m_col v)) ∈ V_set := by
    intro v
    obtain ⟨t_c, ht_c, hv_tc⟩ := hNoOrph_col v
    have hpt := hColTet_in_rawPt t_c ht_c
    rcases hPt_in_V _ hpt with ⟨h0, h1, h2, h3⟩
    obtain ⟨j, rfl⟩ := (hMem_zhTetFinset v t_c).mp hv_tc
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3

  let ι_col : Fin K_col.n → Fin K_raw.n :=
    fun v => mkVert (s₀ (W_ε (m_col v))) (hColVert_in_V v)

  have hVertOf_ιcol : ∀ v : Fin K_col.n, vertOf (ι_col v) = s₀ (W_ε (m_col v)) :=
    fun v => hVertOf_mk _ (hColVert_in_V v)

  
  have hInj_ιcol : Function.Injective ι_col := by
    intro v₁ v₂ hEq
    have hsEq : s₀ (W_ε (m_col v₁)) = s₀ (W_ε (m_col v₂)) := by
      rw [← hVertOf_ιcol v₁, ← hVertOf_ιcol v₂, hEq]
    have hψEq : W_ε (m_col v₁) = W_ε (m_col v₂) := by
      calc
        W_ε (m_col v₁) = ψ (s₀ (W_ε (m_col v₁))) :=
          ((hOrig_props _ (hColVert_in_orig v₁)).2.2.2).symm
        _ = ψ (s₀ (W_ε (m_col v₂))) := by rw [hsEq]
        _ = W_ε (m_col v₂) := (hOrig_props _ (hColVert_in_orig v₂)).2.2.2
    exact hInj_mcol (hInj_Wε hψEq)

  
  have hVert_ιcol : ∀ v : Fin K_col.n,
      m_of (ι_col v) = m_col v ∧
      Φ_raw (Pi.single (ι_col v) 1) ∈ torus3Proj '' openCube3 (1 / 16) := by
    intro v
    refine ⟨?_, ?_⟩
    · apply hInj_Wε
      rw [hm_of_spec (ι_col v), hVertOf_ιcol v]
      exact (hOrig_props _ (hColVert_in_orig v)).2.2.2
    · rw [hΦraw_single (ι_col v), hVertOf_ιcol v]
      exact Set.mem_image_of_mem torus3Proj (hOrig_props _ (hColVert_in_orig v)).1

  
  have hMapTets_col : ∀ t_c ∈ K_col.tets, pbtcMapTet ι_col t_c ∈ K_raw.tets := by
    intro t_c ht_c
    obtain ⟨t_raw, ht_raw, ht_map⟩ := hRawPt_to_tet _ (hColTet_in_rawPt t_c ht_c)
    have hEq_map : pkstMapTet vertOf (pbtcMapTet ι_col t_c) =
        pkstMapTet (s₀ ∘ W_ε ∘ m_col) t_c := by
      dsimp [pkstMapTet, pbtcMapTet, Function.comp]
      rw [hVertOf_ιcol, hVertOf_ιcol, hVertOf_ιcol, hVertOf_ιcol]
    have hEq_tet : pbtcMapTet ι_col t_c = t_raw :=
      hInj_mapVertOf (hEq_map.trans ht_map.symm)
    rwa [hEq_tet]

  
  have hFull_Qcol : ∀ t_raw ∈ K_raw.tets,
      (∃ t_q ∈ Q_col, ∃ v_q ∈ zhTetFinset t_q, ι_col v_q ∈ zhTetFinset t_raw) →
      ∃ t_c ∈ K_col.tets, t_raw = pbtcMapTet ι_col t_c := by
    rintro t_raw ht_raw ⟨t_q, ht_q, v_q, hv_q, hv_in_traw⟩
    have hq_bounds := (hQcol t_q ht_q).2 v_q hv_q
    let m_r := m_tet t_raw ht_raw
    let k_r := k_tet t_raw ht_raw
    have hq_in_qt : m_col v_q ∈ pkstTetZFinset (pkstKuhnTet m_r k_r) := by
      rw [← (hVert_ιcol v_q).1]
      obtain ⟨j, hj⟩ := (hMem_zhTetFinset (ι_col v_q) t_raw).mp hv_in_traw
      rw [← hj, hm_of_tetVert t_raw ht_raw j]
      exact (hMem_pkstFinset _ _).mpr ⟨j, rfl⟩
    have hm_r_bounds := hBuf_base_bounds m_r (m_col v_q) k_r hq_bounds hq_in_qt
    obtain ⟨t_c, ht_c, ht_c_map⟩ := hCover_col m_r k_r hm_r_bounds
    refine ⟨t_c, ht_c, ?_⟩
    have hτ_orig := hColTet_hull_in_orig t_c m_r k_r ht_c_map
    rcases hs_tet_on_vert t_raw ht_raw (ι_col v_q) hv_in_traw with ⟨hs_vq, hy_vq⟩
    have hs_agree : ∀ y ∈ pkstTetHull (h 0) ε (pkstKuhnTet m_r k_r),
        s_tet t_raw ht_raw y = s₀ y := by
      refine hSecUniq (hHull_convex _).isPreconnected hy_vq
        (hs_tet_spec t_raw ht_raw).1 hCont_s₀.continuousOn
        (hs_tet_spec t_raw ht_raw).2.1 (fun y hy => (hOrig_props y (hτ_orig hy)).2.2.1)
        (hs_tet_spec t_raw ht_raw).2.2.1 (fun y hy => (hOrig_props y (hτ_orig hy)).2.2.2) ?_
      rw [hs_vq, hVertOf_ιcol v_q, (hVert_ιcol v_q).1]
    apply hInj_mapVertOf
    rw [← (hs_tet_spec t_raw ht_raw).2.2.2]
    have h0 := hs_agree _ (hHull_vert (pkstKuhnTet m_r k_r) 0)
    have h1 := hs_agree _ (hHull_vert (pkstKuhnTet m_r k_r) 1)
    have h2 := hs_agree _ (hHull_vert (pkstKuhnTet m_r k_r) 2)
    have h3 := hs_agree _ (hHull_vert (pkstKuhnTet m_r k_r) 3)
    dsimp [qtVert] at h0 h1 h2 h3
    have hLHS : pkstMapTet (s_tet t_raw ht_raw ∘ W_ε) (pkstKuhnTet m_r k_r) =
        pkstMapTet (s₀ ∘ W_ε) (pkstKuhnTet m_r k_r) := by
      dsimp [pkstMapTet, Function.comp]
      rw [h0, h1, h2, h3]
    rw [hLHS, ← ht_c_map]
    dsimp [pkstMapTet, pbtcMapTet, Function.comp]
    rw [hVertOf_ιcol, hVertOf_ιcol, hVertOf_ιcol, hVertOf_ιcol]

  
  have hEval_col : ∀ (t_c : Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n),
      t_c ∈ K_col.tets →
      ∀ lam : Fin 4 → ℝ, (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
        let y_lam :=
          lam 0 • pkstGridPt (h 0) ε (m_col t_c.1) +
          lam 1 • pkstGridPt (h 0) ε (m_col t_c.2.1) +
          lam 2 • pkstGridPt (h 0) ε (m_col t_c.2.2.1) +
          lam 3 • pkstGridPt (h 0) ε (m_col t_c.2.2.2)
        h_inv y_lam ∈ openCube3 (1 / 16) ∧
        Φ_raw (zhTetBaryComb K_raw.n (pbtcMapTet ι_col t_c) lam) =
          torus3Proj (h_inv y_lam) := by
    intro t_c ht_c lam hlam0 hlam1
    let y_lam :=
      lam 0 • W_ε (m_col t_c.1) + lam 1 • W_ε (m_col t_c.2.1) +
      lam 2 • W_ε (m_col t_c.2.2.1) + lam 3 • W_ε (m_col t_c.2.2.2)
    have hy_orig : y_lam ∈ Metric.closedBall (h 0) δ_orig :=
      hBorig_sub (hColHull_ball (m_col t_c.1) (m_col t_c.2.1) (m_col t_c.2.2.1) (m_col t_c.2.2.2)
        lam (hBounds_col t_c.1) (hBounds_col t_c.2.1) (hBounds_col t_c.2.2.1) (hBounds_col t_c.2.2.2)
        hlam0 hlam1)
    refine ⟨(hOrig_props y_lam hy_orig).1, ?_⟩
    let t_raw := pbtcMapTet ι_col t_c
    have ht_raw : t_raw ∈ K_raw.tets := hMapTets_col t_c ht_c
    let w := zhTetBaryComb K_raw.n t_raw lam
    have hw_mem : w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw) :=
      hBary_in_simp t_raw lam hlam0 hlam1
    have hYw : Y_ε w = y_lam := by
      rw [hYε_bary]
      dsimp [t_raw, pbtcMapTet, y_lam]
      rw [(hVert_ιcol t_c.1).1, (hVert_ιcol t_c.2.1).1,
          (hVert_ιcol t_c.2.2.1).1, (hVert_ιcol t_c.2.2.2).1]
    have hqt_eq : pkstKuhnTet (m_tet t_raw ht_raw) (k_tet t_raw ht_raw) =
        pkstMapTet m_col t_c := by
      rw [← hm_of_mapTet t_raw ht_raw]
      dsimp [t_raw, pkstMapTet, pbtcMapTet]
      rw [(hVert_ιcol t_c.1).1, (hVert_ιcol t_c.2.1).1,
          (hVert_ιcol t_c.2.2.1).1, (hVert_ιcol t_c.2.2.2).1]
    have hτ_orig : pkstTetHull (h 0) ε
        (pkstKuhnTet (m_tet t_raw ht_raw) (k_tet t_raw ht_raw)) ⊆
        Metric.closedBall (h 0) δ_orig :=
      hColTet_hull_in_orig t_c _ _ hqt_eq.symm
    rcases hs_tet_on_vert t_raw ht_raw t_raw.1 (by simp [zhTetFinset]) with ⟨hs_v0, hy_v0⟩
    have hs_eq_s0 : s_tet t_raw ht_raw y_lam = s₀ y_lam := by
      refine hSecUniq (hHull_convex _).isPreconnected hy_v0
        (hs_tet_spec t_raw ht_raw).1 hCont_s₀.continuousOn
        (hs_tet_spec t_raw ht_raw).2.1 (fun y hy => (hOrig_props y (hτ_orig hy)).2.2.1)
        (hs_tet_spec t_raw ht_raw).2.2.1 (fun y hy => (hOrig_props y (hτ_orig hy)).2.2.2) ?_
        y_lam (hYw ▸ hYε_in_hull t_raw ht_raw w hw_mem)
      rw [hs_v0]
      dsimp [t_raw, pbtcMapTet]
      rw [hVertOf_ιcol t_c.1, (hVert_ιcol t_c.1).1]
    change Φ_raw w = s₀ y_lam
    rw [hΦraw_eval t_raw ht_raw w hw_mem, hF_eq t_raw ht_raw w, hYw, hs_eq_s0]

  exact ⟨ε, K_raw, m_of, ι_col, Φ_raw, Φ_raw_inv,
    hε_pos, hNodup_raw_finsets, hNoOrph_raw, hTets_raw_props,
    hStar24_raw, hOsc_raw,
    hCont_Φraw, hCont_Φrawinv, hMaps_Φrawinv, hLeft_Φraw, hRight_Φraw,
    hExtCov_raw, hInj_ιcol, hVert_ιcol, hMapTets_col, hFull_Qcol, hEval_col⟩

