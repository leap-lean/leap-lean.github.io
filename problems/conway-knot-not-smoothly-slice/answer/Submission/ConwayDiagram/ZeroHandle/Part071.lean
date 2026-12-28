import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05
import Submission.ConwayDiagram.SharedPL.Part34
import Submission.ConwayDiagram.ZeroHandle.Part069
import Submission.ConwayDiagram.ZeroHandle.Part070

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1sc_pa_openness_and_neck_separation : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (M_split : ZHCombMan3)
      (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (emb_neg emb_pos : Fin K₁.n → Fin M_split.n)
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col : ℝ)
      (E_plus : R3 → (Fin M_split.n → ℝ))
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
      FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos →
      IsZHOrientablePLMan3 M_split →
      FC1SCSafePlusChartSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos
        C_star ε_star α₁ η_col E_plus E_safe cells_E t_of_cell →
      ∃ δ_sep : ℝ,
        FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
          α₁ η_col δ_sep E_safe cells_E t_of_cell :=
by
  have h_s1 :
      (∀ (X Y : Set R3) (κ : R3 → R3) (cells_Y : List PolyCell3),
        IsPiecewiseAffineMapOn X κ →
        Set.InjOn κ X →
        Set.MapsTo κ X Y →
        IsPolyCellPartition Y cells_Y →
        ∃ cells_X : List PolyCell3,
          IsPolyCellPartition X cells_X ∧
          ∀ P ∈ cells_X,
            (∃ A_P : R3 →ᵃ[ℝ] R3, Set.EqOn κ A_P (polyCellSet P)) ∧
            (∃ H ∈ cells_Y, κ '' polyCellSet P ⊆ polyCellSet H)) ∧
      (∀ F_plus : R3 → R3,
        let H_plus : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ 0 ≤ u 2}
        IsPiecewiseAffineMapOn H_plus F_plus →
        Set.InjOn F_plus H_plus →
        (∀ u ∈ H_plus, 0 ≤ (F_plus u) 2 ∧ ((F_plus u) 2 = 0 ↔ u 2 = 0)) →
        ∃ F_dbl : R3 → R3,
          F_dbl 0 = F_plus 0 ∧
          (∀ u ∈ H_plus, F_dbl u = F_plus u) ∧
          (∀ u ∈ closedCube3 1, 0 ≤ (F_dbl u) 2 → u ∈ H_plus) ∧
          IsPiecewiseAffineMapOn (closedCube3 1) F_dbl ∧
          Set.InjOn F_dbl (closedCube3 1)) ∧
      (∀ (q₀ : R3) (δ : ℝ),
        q₀ ∈ closedCube3 1 →
        |q₀ 2| < 3 / 4 →
        0 < δ →
        (max (|q₀ 0|) (|q₀ 1|) < 1 →
          ∃ κ : R3 → R3,
            κ 0 = q₀ ∧
            IsPiecewiseAffineMapOn (closedCube3 1) κ ∧
            Set.InjOn κ (closedCube3 1) ∧
            ∀ u ∈ closedCube3 1,
              κ u ∈ closedCube3 1 ∧ |(κ u) 2| < 3 / 4 ∧ ‖κ u - q₀‖ < δ) ∧
        (max (|q₀ 0|) (|q₀ 1|) = 1 →
          let H_plus : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ 0 ≤ u 2}
          ∃ κ : R3 → R3,
            κ 0 = q₀ ∧
            IsPiecewiseAffineMapOn H_plus κ ∧
            Set.InjOn κ H_plus ∧
            ∀ u ∈ H_plus,
              κ u ∈ closedCube3 1 ∧ |(κ u) 2| < 3 / 4 ∧ ‖κ u - q₀‖ < δ ∧
              (max (|(κ u) 0|) (|(κ u) 1|) = 1 ↔ u 2 = 0))) := by
    classical
    have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
      intro P h0 h1 h2 i; fin_cases i; exact h0; exact h1; exact h2
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
      intro u B hB hle
      have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
        intro i; have hi := hle i; have h0 := abs_nonneg (u i); nlinarith
      have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg u
      nlinarith

    have hClosed_cell : ∀ C : PolyCell3, IsClosed (polyCellSet C) := by
      intro C
      have hEq : polyCellSet C = ⋂ p ∈ C, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_biInter fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const

    have hConv_cell : ∀ C : PolyCell3, Convex ℝ (polyCellSet C) := by
      intro C x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hx' := hx p hp
      have hy' := hy p hp
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 := add_le_add (mul_le_mul_of_nonneg_left hx' ha)
              (mul_le_mul_of_nonneg_left hy' hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]

    have hClInt_cell : ∀ C : PolyCell3, (interior (polyCellSet C)).Nonempty →
        closure (interior (polyCellSet C)) = polyCellSet C :=
      fun C hne => ((hConv_cell C).closure_interior_eq_closure_of_nonempty_interior hne).trans
        (hClosed_cell C).closure_eq

    have hAff_decomp : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3), A x = A.linear x + A 0 := by
      intro A x
      have hx : x = x +ᵥ (0 : R3) := (add_zero x).symm
      conv_lhs => rw [hx]
      rw [A.map_vadd]
      rfl

    let DisjInt : PolyCell3 → PolyCell3 → Prop :=
      fun C₁ C₂ => Disjoint (interior (polyCellSet C₁)) (interior (polyCellSet C₂))

    have hPair_to_PartitionDisj : ∀ L : List PolyCell3,
        List.Pairwise DisjInt L →
        ∀ i j : Fin L.length, i ≠ j →
          Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
      intro L hPL i j hij
      rw [List.pairwise_iff_getElem] at hPL
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hPL i.val j.val i.isLt j.isLt hlt
      · exact (hPL j.val i.val j.isLt i.isLt hgt).symm

    refine ⟨?_, ?_, ?_⟩

    · intro X Y κ cells_Y hPA_κ hInj_κ hMaps_κ hPart_Y
      obtain ⟨_hCont_κ, cells_0, hPart_0, hAff_0⟩ := hPA_κ
      let pbHalf : (R3 →ᵃ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ) :=
        fun A p => (LinearMap.adjoint A.linear p.1, p.2 - inner ℝ p.1 (A 0))
      have hpbHalf_iff : ∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
          inner ℝ (pbHalf A p).1 x ≤ (pbHalf A p).2 ↔ inner ℝ p.1 (A x) ≤ p.2 := by
        intro A p x
        dsimp only [pbHalf]
        rw [LinearMap.adjoint_inner_left, hAff_decomp A x, inner_add_right]
        constructor <;> intro h <;> linarith
      have hCell_pb : ∀ (A : R3 →ᵃ[ℝ] R3) (G H : PolyCell3),
          polyCellSet (G ++ H.map (pbHalf A)) = polyCellSet G ∩ A ⁻¹' polyCellSet H := by
        intro A G H
        ext x
        constructor
        · intro hx
          refine ⟨fun p hp => hx p (List.mem_append_left _ hp), fun p hp => ?_⟩
          rw [← hpbHalf_iff A p x]
          exact hx (pbHalf A p) (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
        · rintro ⟨hxG, hxH⟩ p hp
          rcases List.mem_append.mp hp with hpG | hpH
          · exact hxG p hpG
          · rcases List.mem_map.mp hpH with ⟨q, hq, rfl⟩
            exact (hpbHalf_iff A q x).mpr (hxH q hq)

      have hPair_Y : List.Pairwise DisjInt cells_Y := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt
        exact hPart_Y.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hlt)

      have hEachG : ∀ g : {G // G ∈ cells_0},
          ∃ subG : List PolyCell3,
            IsPolyCellPartition (polyCellSet g.1) subG ∧
            ∀ P ∈ subG,
              (∃ A_P : R3 →ᵃ[ℝ] R3, Set.EqOn κ A_P (polyCellSet P)) ∧
              (∃ H ∈ cells_Y, κ '' polyCellSet P ⊆ polyCellSet H) := by
        intro ⟨G, hG⟩
        obtain ⟨A_G, hEq_AG⟩ := hAff_0 G hG
        have hG_sub_X : polyCellSet G ⊆ X := by
          intro x hx; rw [hPart_0.2.2]; exact ⟨G, hG, hx⟩
        have hInj_AG : Set.InjOn A_G (polyCellSet G) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          rw [← hEq_AG hx₁, ← hEq_AG hx₂] at hEq
          exact hInj_κ (hG_sub_X hx₁) (hG_sub_X hx₂) hEq
        obtain ⟨x₀, hx₀_int⟩ := hPart_0.1 G hG
        obtain ⟨r₀, hr₀_pos, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
        have hInj_lin : Function.Injective A_G.linear := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro v hv
          by_contra hv0
          have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let t : ℝ := r₀ / (2 * ‖v‖)
          have ht_pos : 0 < t := div_pos hr₀_pos (by linarith)
          have hx1_ball : x₀ + t • v ∈ Metric.ball x₀ r₀ := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
            dsimp [t]
            have hne : ‖v‖ ≠ 0 := ne_of_gt hnorm
            have : r₀ / (2 * ‖v‖) * ‖v‖ = r₀ / 2 := by field_simp [hne]
            linarith
          have hx1_G : x₀ + t • v ∈ polyCellSet G := interior_subset (hBall_int hx1_ball)
          have hx0_G : x₀ ∈ polyCellSet G := interior_subset hx₀_int
          have hA_eq : A_G (x₀ + t • v) = A_G x₀ := by
            rw [hAff_decomp A_G (x₀ + t • v), hAff_decomp A_G x₀, map_add, map_smul,
              LinearMap.mem_ker.mp hv, smul_zero, add_zero]
          have htv : t • v = 0 := by
            have heq := hInj_AG hx1_G hx0_G hA_eq
            calc t • v = (x₀ + t • v) - x₀ := (add_sub_cancel_left _ _).symm
              _ = x₀ - x₀ := by rw [heq]
              _ = 0 := sub_self _
          exact (smul_eq_zero.mp htv).elim (ne_of_gt ht_pos) hv0
        let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A_G.linear hInj_lin
        let e_G : R3 ≃ₜ R3 :=
          { toFun := A_G
            invFun := fun y => eL.symm (y - A_G 0)
            left_inv := fun x => by
              change eL.symm (A_G x - A_G 0) = x
              rw [hAff_decomp A_G x, add_sub_cancel_right]
              exact eL.symm_apply_apply x
            right_inv := fun y => by
              change A_G (eL.symm (y - A_G 0)) = y
              rw [hAff_decomp A_G]
              change eL (eL.symm (y - A_G 0)) + A_G 0 = y
              rw [eL.apply_symm_apply, sub_add_cancel]
            continuous_toFun := A_G.continuous_of_finiteDimensional
            continuous_invFun := eL.symm.toLinearMap.continuous_of_finiteDimensional.comp
              (continuous_id.sub continuous_const) }
        have hInt_pb : ∀ H : PolyCell3,
            interior (polyCellSet (G ++ H.map (pbHalf A_G))) =
              interior (polyCellSet G) ∩ e_G ⁻¹' interior (polyCellSet H) := by
          intro H
          have hEq_pre : (A_G : R3 → R3) ⁻¹' polyCellSet H = e_G ⁻¹' polyCellSet H := rfl
          rw [hCell_pb A_G G H, hEq_pre, interior_inter, e_G.preimage_interior]

        let subG : List PolyCell3 :=
          (cells_Y.map (fun H => G ++ H.map (pbHalf A_G))).filter
            (fun P => decide (interior (polyCellSet P)).Nonempty)
        have hPair_map : List.Pairwise DisjInt (cells_Y.map (fun H => G ++ H.map (pbHalf A_G))) := by
          rw [List.pairwise_map]
          refine hPair_Y.imp ?_
          intro H₁ H₂ hDisjH
          dsimp only [DisjInt]
          rw [hInt_pb H₁, hInt_pb H₂]
          exact (hDisjH.preimage e_G).mono Set.inter_subset_right Set.inter_subset_right
        have hPair_subG : List.Pairwise DisjInt subG := hPair_map.filter _

        refine ⟨subG, ⟨?_, hPair_to_PartitionDisj subG hPair_subG, ?_⟩, ?_⟩
        · intro P hP
          exact of_decide_eq_true (List.mem_filter.mp hP).2
        · have hSub_dir : {x : R3 | ∃ P ∈ subG, x ∈ polyCellSet P} ⊆ polyCellSet G := by
            rintro x ⟨P, hP, hxP⟩
            rcases List.mem_map.mp (List.mem_filter.mp hP).1 with ⟨H, _, rfl⟩
            rw [hCell_pb] at hxP
            exact hxP.1
          refine Set.Subset.antisymm ?_ hSub_dir
          have hUnionEq : {x : R3 | ∃ P ∈ subG, x ∈ polyCellSet P} =
              ⋃ P ∈ subG.toFinset, polyCellSet P := by ext x; simp
          have hCl_union : IsClosed {x : R3 | ∃ P ∈ subG, x ∈ polyCellSet P} := by
            rw [hUnionEq]
            exact subG.toFinset.finite_toSet.isClosed_biUnion fun P _ => hClosed_cell P
          rw [← hClInt_cell G (hPart_0.1 G hG)]
          refine closure_minimal ?_ hCl_union
          intro z hz_intG
          have hz_Y : e_G z ∈ Y := by
            change A_G z ∈ Y
            rw [← hEq_AG (interior_subset hz_intG)]
            exact hMaps_κ (hG_sub_X (interior_subset hz_intG))
          rw [hPart_Y.2.2] at hz_Y
          rcases hz_Y with ⟨H, hH, hez_H⟩
          rw [← hClInt_cell H (hPart_Y.1 H hH)] at hez_H
          have hz_cl : z ∈ closure (e_G ⁻¹' interior (polyCellSet H)) := by
            rw [← e_G.preimage_closure]
            exact hez_H
          let P := G ++ H.map (pbHalf A_G)
          have hz_clP : z ∈ closure (interior (polyCellSet P)) := by
            rw [hInt_pb H]
            exact isOpen_interior.inter_closure ⟨hz_intG, hz_cl⟩
          have hP_ne : (interior (polyCellSet P)).Nonempty := by
            by_contra hne
            rw [Set.not_nonempty_iff_eq_empty.mp hne, closure_empty] at hz_clP
            exact hz_clP
          have hP_mem : P ∈ subG := List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨H, hH, rfl⟩, decide_eq_true hP_ne⟩
          have hz_P : z ∈ polyCellSet P := by
            rw [← (hClosed_cell P).closure_eq]
            exact closure_mono interior_subset hz_clP
          exact ⟨P, hP_mem, hz_P⟩
        · intro P hP
          rcases List.mem_map.mp (List.mem_filter.mp hP).1 with ⟨H, hH, rfl⟩
          refine ⟨⟨A_G, hEq_AG.mono fun x hx => ?_⟩, ⟨H, hH, ?_⟩⟩
          · rw [hCell_pb] at hx; exact hx.1
          · rintro y ⟨x, hx, rfl⟩
            rw [hCell_pb] at hx
            rw [hEq_AG hx.1]
            exact hx.2

      choose subOf hSubPart hSubProps using hEachG
      let cells_X : List PolyCell3 := cells_0.attach.flatMap subOf
      have hPair_0 : List.Pairwise DisjInt cells_0 := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt
        exact hPart_0.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hlt)
      have hPair_att : List.Pairwise (fun g₁ g₂ : {G // G ∈ cells_0} => DisjInt g₁.1 g₂.1)
          cells_0.attach := by
        have hmap : cells_0.attach.map Subtype.val = cells_0 := List.attach_map_subtype_val cells_0
        exact List.pairwise_map.mp (hmap.symm ▸ hPair_0)
      have hSubMono : ∀ g : {G // G ∈ cells_0}, ∀ P ∈ subOf g, polyCellSet P ⊆ polyCellSet g.1 := by
        intro g P hP x hx; rw [(hSubPart g).2.2]; exact ⟨P, hP, hx⟩
      have hPair_flat : ∀ L : List {G // G ∈ cells_0},
          List.Pairwise (fun g₁ g₂ => DisjInt g₁.1 g₂.1) L →
          List.Pairwise DisjInt (L.flatMap subOf) := by
        intro L hPL
        induction L with
        | nil => exact List.Pairwise.nil
        | cons g gs ih =>
          obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hPL
          have hPair_g : List.Pairwise DisjInt (subOf g) := by
            rw [List.pairwise_iff_getElem]
            intro i j hi hj hlt
            exact (hSubPart g).2.1 ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hlt)
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨hPair_g, ih hTail, fun C₁ hC₁ C₂ hC₂ => ?_⟩
          rcases List.mem_flatMap.mp hC₂ with ⟨g', hg', hC₂'⟩
          exact (hHead g' hg').mono (interior_mono (hSubMono g C₁ hC₁))
            (interior_mono (hSubMono g' C₂ hC₂'))
      refine ⟨cells_X, ⟨?_, hPair_to_PartitionDisj cells_X (hPair_flat _ hPair_att), ?_⟩, ?_⟩
      · intro P hP
        rcases List.mem_flatMap.mp hP with ⟨g, _, hPg⟩
        exact (hSubPart g).1 P hPg
      · ext x
        constructor
        · intro hx
          rw [hPart_0.2.2] at hx
          rcases hx with ⟨G, hG, hxG⟩
          have hxg : x ∈ polyCellSet (⟨G, hG⟩ : {G // G ∈ cells_0}).1 := hxG
          rw [(hSubPart ⟨G, hG⟩).2.2] at hxg
          rcases hxg with ⟨P, hP, hxP⟩
          exact ⟨P, List.mem_flatMap.mpr ⟨⟨G, hG⟩, List.mem_attach _ _, hP⟩, hxP⟩
        · rintro ⟨P, hP, hxP⟩
          rcases List.mem_flatMap.mp hP with ⟨g, _, hPg⟩
          rw [hPart_0.2.2]
          exact ⟨g.1, g.2, hSubMono g P hPg hxP⟩
      · intro P hP
        rcases List.mem_flatMap.mp hP with ⟨g, _, hPg⟩
        exact hSubProps g P hPg

    · intro F_plus H_plus hPA_Fp hInj_Fp hFp_z2
      let reflectZLin : R3 →ₗ[ℝ] R3 :=
        { toFun := reflectZ
          map_add' := fun x y => by ext i; fin_cases i <;> simp [reflectZ, PiLp.add_apply] <;> ring
          map_smul' := fun r x => by ext i; fin_cases i <;> simp [reflectZ, PiLp.smul_apply, smul_eq_mul] }
      have hrefl_inv : ∀ x : R3, reflectZ (reflectZ x) = x := by
        intro x; ext i; fin_cases i <;> simp [reflectZ]
      have hrefl_z2 : ∀ x : R3, (reflectZ x) 2 = -(x 2) := fun _ => rfl
      have hrefl_eq_of_z0 : ∀ x : R3, x 2 = 0 → reflectZ x = x := by
        intro x hx0
        ext i; fin_cases i
        · rfl
        · rfl
        · change -(x 2) = x 2; linarith
      have hrefl_cube : ∀ x ∈ closedCube3 1, reflectZ x ∈ closedCube3 1 := by
        intro x hx i
        fin_cases i
        · exact hx 0
        · exact hx 1
        · change |-(x 2)| ≤ 1; rw [abs_neg]; exact hx 2
      have hrefl_inner : ∀ n x : R3, inner ℝ (reflectZ n) x = inner ℝ n (reflectZ x) := by
        intro n x
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        change x 0 * n 0 + x 1 * n 1 + x 2 * (-n 2) = x 0 * n 0 + x 1 * n 1 + (-x 2) * n 2
        ring
      let reflectZHomeo : R3 ≃ₜ R3 :=
        { toFun := reflectZ
          invFun := reflectZ
          left_inv := hrefl_inv
          right_inv := hrefl_inv
          continuous_toFun := reflectZLin.continuous_of_finiteDimensional
          continuous_invFun := reflectZLin.continuous_of_finiteDimensional }
      have hCell_refl : ∀ H : PolyCell3,
          polyCellSet (reflectZPolyCell H) = reflectZHomeo ⁻¹' polyCellSet H := by
        intro H; ext x
        constructor
        · intro hx p hp
          change inner ℝ p.1 (reflectZ x) ≤ p.2
          rw [← hrefl_inner]
          exact hx (reflectZ p.1, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        · intro hx q hq
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          dsimp only
          rw [hrefl_inner]
          exact hx p hp

      let F_dbl : R3 → R3 := fun u =>
        if 0 ≤ u 2 then F_plus u else reflectZ (F_plus (reflectZ u))

      have hFdbl_0 : F_dbl 0 = F_plus 0 := by
        have h0 : (0 : ℝ) ≤ (0 : R3) 2 := le_rfl
        simp [F_dbl, h0]
      have hFdbl_Hplus : ∀ u ∈ H_plus, F_dbl u = F_plus u := by
        intro u hu; simp [F_dbl, hu.2]
      have hFdbl_neg : ∀ u ∈ closedCube3 1, u 2 < 0 → (F_dbl u) 2 < 0 := by
        intro u hu_cube hu_lt
        have hnot : ¬ (0 ≤ u 2) := not_le.mpr hu_lt
        have hu'_mem : reflectZ u ∈ H_plus := ⟨hrefl_cube u hu_cube, by rw [hrefl_z2]; linarith⟩
        have hu'_ne0 : (reflectZ u) 2 ≠ 0 := by rw [hrefl_z2]; linarith
        have hFp_ge : 0 ≤ (F_plus (reflectZ u)) 2 := (hFp_z2 _ hu'_mem).1
        have hFp_ne : (F_plus (reflectZ u)) 2 ≠ 0 :=
          fun h0 => hu'_ne0 ((hFp_z2 _ hu'_mem).2.mp h0)
        have hFp_pos : 0 < (F_plus (reflectZ u)) 2 := lt_of_le_of_ne hFp_ge hFp_ne.symm
        dsimp [F_dbl]
        rw [if_neg hnot, hrefl_z2]
        linarith
      have hFdbl_pos_imp : ∀ u ∈ closedCube3 1, 0 ≤ (F_dbl u) 2 → u ∈ H_plus := by
        intro u hu_cube hge
        refine ⟨hu_cube, ?_⟩
        by_contra hnot
        have hlt := hFdbl_neg u hu_cube (not_le.mp hnot)
        linarith

      have hInj_Fdbl : Set.InjOn F_dbl (closedCube3 1) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        by_cases hge : 0 ≤ (F_dbl u₁) 2
        · have h1 : u₁ ∈ H_plus := hFdbl_pos_imp u₁ hu₁ hge
          have h2 : u₂ ∈ H_plus := hFdbl_pos_imp u₂ hu₂ (hEq ▸ hge)
          rw [hFdbl_Hplus u₁ h1, hFdbl_Hplus u₂ h2] at hEq
          exact hInj_Fp h1 h2 hEq
        · have hu₁_lt : u₁ 2 < 0 := by
            by_contra h1; exact hge (by rw [hFdbl_Hplus u₁ ⟨hu₁, not_lt.mp h1⟩]; exact (hFp_z2 u₁ ⟨hu₁, not_lt.mp h1⟩).1)
          have hu₂_lt : u₂ 2 < 0 := by
            by_contra h2; apply hge; rw [hEq, hFdbl_Hplus u₂ ⟨hu₂, not_lt.mp h2⟩]; exact (hFp_z2 u₂ ⟨hu₂, not_lt.mp h2⟩).1
          dsimp [F_dbl] at hEq
          rw [if_neg (not_le.mpr hu₁_lt), if_neg (not_le.mpr hu₂_lt)] at hEq
          have hFp_eq : F_plus (reflectZ u₁) = F_plus (reflectZ u₂) := by
            calc F_plus (reflectZ u₁) = reflectZ (reflectZ (F_plus (reflectZ u₁))) := (hrefl_inv _).symm
              _ = reflectZ (reflectZ (F_plus (reflectZ u₂))) := by rw [hEq]
              _ = F_plus (reflectZ u₂) := hrefl_inv _
          have hr_eq : reflectZ u₁ = reflectZ u₂ := hInj_Fp
            ⟨hrefl_cube u₁ hu₁, by rw [hrefl_z2]; linarith⟩
            ⟨hrefl_cube u₂ hu₂, by rw [hrefl_z2]; linarith⟩ hFp_eq
          calc u₁ = reflectZ (reflectZ u₁) := (hrefl_inv u₁).symm
            _ = reflectZ (reflectZ u₂) := by rw [hr_eq]
            _ = u₂ := hrefl_inv u₂

      let H_minus : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ u 2 ≤ 0}
      have hClosed_cube1 : IsClosed (closedCube3 1) := by
        have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
      have hClosed_Hplus : IsClosed H_plus :=
        hClosed_cube1.inter (isClosed_le continuous_const (hCont_coord 2))
      have hClosed_Hminus : IsClosed H_minus :=
        hClosed_cube1.inter (isClosed_le (hCont_coord 2) continuous_const)
      have hEq_Hminus : ∀ u ∈ H_minus, F_dbl u = reflectZ (F_plus (reflectZ u)) := by
        intro u hu
        rcases lt_or_eq_of_le hu.2 with hlt | heq0
        · dsimp [F_dbl]; rw [if_neg (not_le.mpr hlt)]
        · have hu_plus : u ∈ H_plus := ⟨hu.1, le_of_eq heq0.symm⟩
          rw [hFdbl_Hplus u hu_plus, hrefl_eq_of_z0 u heq0,
            hrefl_eq_of_z0 (F_plus u) ((hFp_z2 u hu_plus).2.mpr heq0)]

      obtain ⟨hCont_Fp, cells_p, hPart_p, hAff_p⟩ := hPA_Fp
      have hMaps_minus_plus : Set.MapsTo reflectZ H_minus H_plus :=
        fun u hu => ⟨hrefl_cube u hu.1, by rw [hrefl_z2]; linarith [hu.2]⟩
      have hCont_minus : ContinuousOn F_dbl H_minus := by
        refine (reflectZLin.continuous_of_finiteDimensional.comp_continuousOn
          (hCont_Fp.comp reflectZLin.continuous_of_finiteDimensional.continuousOn
            hMaps_minus_plus)).congr (fun u hu => hEq_Hminus u hu)
      have hUnion_cube : closedCube3 1 = H_plus ∪ H_minus := by
        ext u; constructor
        · intro hu; rcases le_total 0 (u 2) with h1 | h2
          · exact Or.inl ⟨hu, h1⟩
          · exact Or.inr ⟨hu, h2⟩
        · rintro (hu | hu) <;> exact hu.1
      have hCont_Fdbl : ContinuousOn F_dbl (closedCube3 1) := by
        rw [hUnion_cube]
        exact ContinuousOn.union_of_isClosed
          (hCont_Fp.congr fun u hu => hFdbl_Hplus u hu)
          hCont_minus hClosed_Hplus hClosed_Hminus

      have hDisj_HpHm : Disjoint (interior H_plus) (interior H_minus) := by
        rw [Set.disjoint_left]
        intro x hx_p hx_m
        have hx_inter : x ∈ interior (H_plus ∩ H_minus) := by
          rw [interior_inter]; exact ⟨hx_p, hx_m⟩
        obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_inter
        let e₂ : R3 := BraidClosure.mkR3 0 0 1
        have he₂_norm : ‖e₂‖ = 1 := by
          have hsq : ‖e₂‖ ^ 2 = 1 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
            simp [e₂, BraidClosure.mkR3]
          nlinarith [norm_nonneg e₂]
        have hy_ball : x + (r / 2) • e₂ ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₂_norm, mul_one,
            Real.norm_of_nonneg (by linarith)]
          linarith
        have hy_mem := interior_subset (hBall hy_ball)
        have hx_mem := interior_subset hx_inter
        have hx0 : x 2 = 0 := le_antisymm hx_mem.2.2 hx_mem.1.2
        have hy0 : (x + (r / 2) • e₂) 2 = 0 := le_antisymm hy_mem.2.2 hy_mem.1.2
        have hy_eq : (x + (r / 2) • e₂) 2 = x 2 + r / 2 := by
          simp [e₂, BraidClosure.mkR3]
        linarith

      let cells_dbl : List PolyCell3 := cells_p ++ cells_p.map reflectZPolyCell
      have hPair_p : List.Pairwise DisjInt cells_p := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt
        exact hPart_p.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hlt)
      have hPair_m : List.Pairwise DisjInt (cells_p.map reflectZPolyCell) := by
        rw [List.pairwise_map]
        refine hPair_p.imp ?_
        intro C₁ C₂ hDisj
        dsimp only [DisjInt]
        rw [hCell_refl C₁, hCell_refl C₂, ← reflectZHomeo.preimage_interior,
          ← reflectZHomeo.preimage_interior]
        exact hDisj.preimage reflectZHomeo
      have hSub_p_Hp : ∀ P ∈ cells_p, polyCellSet P ⊆ H_plus := by
        intro P hP x hx; rw [hPart_p.2.2]; exact ⟨P, hP, hx⟩
      have hSub_m_Hm : ∀ Q ∈ cells_p.map reflectZPolyCell, polyCellSet Q ⊆ H_minus := by
        intro Q hQ x hx
        rcases List.mem_map.mp hQ with ⟨P, hP, rfl⟩
        rw [hCell_refl P] at hx
        have hrx : reflectZ x ∈ H_plus := hSub_p_Hp P hP hx
        refine ⟨?_, ?_⟩
        · rw [← hrefl_inv x]; exact hrefl_cube _ hrx.1
        · have := hrx.2; rw [hrefl_z2] at this; linarith
      have hPair_dbl : List.Pairwise DisjInt cells_dbl := by
        rw [List.pairwise_append]
        refine ⟨hPair_p, hPair_m, fun P hP Q hQ => ?_⟩
        exact hDisj_HpHm.mono (interior_mono (hSub_p_Hp P hP)) (interior_mono (hSub_m_Hm Q hQ))

      refine ⟨F_dbl, hFdbl_0, hFdbl_Hplus, hFdbl_pos_imp,
        ⟨hCont_Fdbl, cells_dbl, ⟨?_, hPair_to_PartitionDisj cells_dbl hPair_dbl, ?_⟩, ?_⟩,
        hInj_Fdbl⟩
      · intro C hC
        rcases List.mem_append.mp hC with hCp | hCm
        · exact hPart_p.1 C hCp
        · rcases List.mem_map.mp hCm with ⟨P, hP, rfl⟩
          rw [hCell_refl P, ← reflectZHomeo.preimage_interior]
          rcases hPart_p.1 P hP with ⟨x, hx⟩
          refine ⟨reflectZ x, ?_⟩
          show reflectZ (reflectZ x) ∈ interior (polyCellSet P)
          rwa [hrefl_inv]
      · ext x
        rw [hUnion_cube]
        constructor
        · rintro (hxp | hxm)
          · rw [hPart_p.2.2] at hxp
            rcases hxp with ⟨P, hP, hxP⟩
            exact ⟨P, List.mem_append_left _ hP, hxP⟩
          · have hrx : reflectZ x ∈ H_plus := hMaps_minus_plus hxm
            rw [hPart_p.2.2] at hrx
            rcases hrx with ⟨P, hP, hrxP⟩
            refine ⟨reflectZPolyCell P, List.mem_append_right _ (List.mem_map.mpr ⟨P, hP, rfl⟩), ?_⟩
            rw [hCell_refl P]; exact hrxP
        · rintro ⟨C, hC, hxC⟩
          rcases List.mem_append.mp hC with hCp | hCm
          · exact Or.inl (hSub_p_Hp C hCp hxC)
          · exact Or.inr (hSub_m_Hm C hCm hxC)
      · intro C hC
        rcases List.mem_append.mp hC with hCp | hCm
        · obtain ⟨A_C, hEq_AC⟩ := hAff_p C hCp
          refine ⟨A_C, fun u hu => ?_⟩
          rw [hFdbl_Hplus u (hSub_p_Hp C hCp hu), hEq_AC hu]
        · rcases List.mem_map.mp hCm with ⟨P, hP, rfl⟩
          obtain ⟨A_P, hEq_AP⟩ := hAff_p P hP
          let A_refl : R3 →ᵃ[ℝ] R3 :=
            reflectZLin.toAffineMap.comp (A_P.comp reflectZLin.toAffineMap)
          refine ⟨A_refl, fun u hu => ?_⟩
          rw [hEq_Hminus u (hSub_m_Hm _ hCm hu)]
          have hru : reflectZ u ∈ polyCellSet P := by rwa [hCell_refl P] at hu
          change reflectZ (F_plus (reflectZ u)) = reflectZ (A_P (reflectZ u))
          rw [hEq_AP hru]

    · intro q₀ δ hq₀_cube hq₀_z hδ_pos
      have hBoxCell : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
          polyCellSet (boxPolyCell a b) = closedBox3 a b ∧
          (interior (polyCellSet (boxPolyCell a b))).Nonempty := by
        intro a b hab
        have hEq : polyCellSet (boxPolyCell a b) = closedBox3 a b := by
          ext x
          simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq]
          have hInner : ∀ (c₀ c₁ c₂ : ℝ),
              inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
            intro c₀ c₁ c₂
            rw [PiLp.inner_apply, Fin.sum_univ_three]
            change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
            ring
          rw [hInner, hInner, hInner, hInner, hInner, hInner]
          constructor
          · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩
            exact hFin3 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          · intro hx
            have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
            exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        refine ⟨hEq, ?_⟩
        rw [hEq]
        have hOpenBox : IsOpen (openBox3 a b) := by
          have hOEq : openBox3 a b = ⋂ i : Fin 3, {x : R3 | a i < x i ∧ x i < b i} := by
            ext x; simp [openBox3]
          rw [hOEq]
          exact isOpen_iInter_of_finite fun i =>
            (isOpen_lt continuous_const (hCont_coord i)).inter
              (isOpen_lt (hCont_coord i) continuous_const)
        have hSub : openBox3 a b ⊆ closedBox3 a b :=
          fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
        let mid : R3 := (1 / 2 : ℝ) • (a + b)
        refine ⟨mid, interior_maximal hSub hOpenBox fun i => ?_⟩
        have hi := hab i
        change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
        exact ⟨by linarith, by linarith⟩

      have hMkLin3_apply : ∀ (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) (u : R3),
          stdUnfold_mkLin3 a00 a01 a02 a10 a11 a12 a20 a21 a22 u = BraidClosure.mkR3
            (a00 * u 0 + a01 * u 1 + a02 * u 2)
            (a10 * u 0 + a11 * u 1 + a12 * u 2)
            (a20 * u 0 + a21 * u 1 + a22 * u 2) :=
        fun _ _ _ _ _ _ _ _ _ _ => rfl

      refine ⟨?_, ?_⟩
      · intro hlt
        let r : ℝ := min (δ / 4) (min ((1 - max (|q₀ 0|) (|q₀ 1|)) / 2) ((3 / 4 - |q₀ 2|) / 2))
        have hr_pos : 0 < r :=
          lt_min (by linarith) (lt_min (by linarith) (by linarith))
        have hr_δ : r ≤ δ / 4 := min_le_left _ _
        have hr_xy : r ≤ (1 - max (|q₀ 0|) (|q₀ 1|)) / 2 :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hr_z : r ≤ (3 / 4 - |q₀ 2|) / 2 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        let A_κ : R3 →ᵃ[ℝ] R3 :=
          (r • LinearMap.id (R := ℝ) (M := R3)).toAffineMap + AffineMap.const ℝ R3 q₀
        have hA_apply : ∀ u : R3, A_κ u = r • u + q₀ := fun _ => rfl
        let a_c : R3 := BraidClosure.mkR3 (-1) (-1) (-1)
        let b_c : R3 := BraidClosure.mkR3 1 1 1
        have hab_c : ∀ i : Fin 3, a_c i < b_c i := by intro i; fin_cases i <;> simp [a_c, b_c, BraidClosure.mkR3]
        obtain ⟨hCell_c, hNe_c⟩ := hBoxCell a_c b_c hab_c
        have hCube_eq_Box : closedCube3 1 = closedBox3 a_c b_c := by
          ext x; constructor
          · intro hx i; fin_cases i <;> simpa [a_c, b_c, BraidClosure.mkR3, abs_le] using hx _
          · intro hx i; fin_cases i <;> simpa [a_c, b_c, BraidClosure.mkR3, abs_le] using hx _
        have hPart_c : IsPolyCellPartition (closedCube3 1) [boxPolyCell a_c b_c] := by
          refine ⟨fun H hH => ?_, fun i j hij => ?_, ?_⟩
          · rw [List.mem_singleton.mp hH]; exact hNe_c
          · exfalso
            have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
            have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
            exact hij (Fin.ext (hi.trans hj.symm))
          · rw [hCube_eq_Box]; ext x; simp [hCell_c]
        refine ⟨A_κ, ?_, ⟨A_κ.continuous_of_finiteDimensional.continuousOn, [boxPolyCell a_c b_c],
          hPart_c, fun H _ => ⟨A_κ, Set.eqOn_refl _ _⟩⟩, ?_, ?_⟩
        · rw [hA_apply, smul_zero, zero_add]
        · intro u₁ _ u₂ _ hEq
          rw [hA_apply, hA_apply] at hEq
          exact smul_right_injective R3 (ne_of_gt hr_pos) (add_right_cancel hEq)
        · intro u hu
          have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
          have hq0_le : |q₀ 0| ≤ max (|q₀ 0|) (|q₀ 1|) := le_max_left _ _
          have hq1_le : |q₀ 1| ≤ max (|q₀ 0|) (|q₀ 1|) := le_max_right _ _
          have hz_lt : |(A_κ u) 2| < 3 / 4 := by
            change |r * u 2 + q₀ 2| < 3 / 4
            calc |r * u 2 + q₀ 2| ≤ |r * u 2| + |q₀ 2| := abs_add_le _ _
              _ = r * |u 2| + |q₀ 2| := by rw [abs_mul, abs_of_pos hr_pos]
              _ ≤ r * 1 + |q₀ 2| := add_le_add (mul_le_mul_of_nonneg_left hu2 (le_of_lt hr_pos)) le_rfl
              _ < 3 / 4 := by linarith
          refine ⟨?_, hz_lt, ?_⟩
          · intro i
            fin_cases i
            · change |r * u 0 + q₀ 0| ≤ 1
              calc |r * u 0 + q₀ 0| ≤ |r * u 0| + |q₀ 0| := abs_add_le _ _
                _ = r * |u 0| + |q₀ 0| := by rw [abs_mul, abs_of_pos hr_pos]
                _ ≤ r * 1 + |q₀ 0| := add_le_add (mul_le_mul_of_nonneg_left hu0 (le_of_lt hr_pos)) le_rfl
                _ ≤ 1 := by linarith
            · change |r * u 1 + q₀ 1| ≤ 1
              calc |r * u 1 + q₀ 1| ≤ |r * u 1| + |q₀ 1| := abs_add_le _ _
                _ = r * |u 1| + |q₀ 1| := by rw [abs_mul, abs_of_pos hr_pos]
                _ ≤ r * 1 + |q₀ 1| := add_le_add (mul_le_mul_of_nonneg_left hu1 (le_of_lt hr_pos)) le_rfl
                _ ≤ 1 := by linarith
            · exact le_of_lt (lt_trans hz_lt (by norm_num))
          · rw [hA_apply, add_sub_cancel_right]
            have hle : ‖r • u‖ ≤ 2 * r :=
              hNorm_le_two_sup (r • u) r (le_of_lt hr_pos) fun i => by
                change |r * u i| ≤ r
                rw [abs_mul, abs_of_pos hr_pos]
                exact mul_le_of_le_one_right (le_of_lt hr_pos) (hu i)
            linarith

      · intro heq H_plus
        let rotK : Fin 4 → (R3 →ₗ[ℝ] R3) := fun k =>
          match k.val with
          | 0 => stdUnfold_mkLin3 1 0 0 0 1 0 0 0 1
          | 1 => stdUnfold_mkLin3 0 (-1) 0 1 0 0 0 0 1
          | 2 => stdUnfold_mkLin3 (-1) 0 0 0 (-1) 0 0 0 1
          | _ => stdUnfold_mkLin3 0 1 0 (-1) 0 0 0 0 1
        let rotKInv : Fin 4 → (R3 →ₗ[ℝ] R3) := fun k =>
          match k.val with
          | 0 => rotK 0
          | 1 => rotK 3
          | 2 => rotK 2
          | _ => rotK 1
        have hRot_left : ∀ (k : Fin 4) (x : R3), rotK k (rotKInv k x) = x := by
          intro k x
          fin_cases k <;> (ext i; fin_cases i <;> simp [rotK, rotKInv, hMkLin3_apply, BraidClosure.mkR3])
        have hRot_right : ∀ (k : Fin 4) (x : R3), rotKInv k (rotK k x) = x := by
          intro k x
          fin_cases k <;> (ext i; fin_cases i <;> simp [rotK, rotKInv, hMkLin3_apply, BraidClosure.mkR3])
        have hRotInv_z2 : ∀ (k : Fin 4) (x : R3), (rotKInv k x) 2 = x 2 := by
          intro k x; fin_cases k <;> simp [rotKInv, rotK, hMkLin3_apply, BraidClosure.mkR3]
        have hRotInv_max : ∀ (k : Fin 4) (x : R3),
            max (|(rotKInv k x) 0|) (|(rotKInv k x) 1|) = max (|x 0|) (|x 1|) := by
          intro k x; fin_cases k <;>
            simp [rotKInv, rotK, hMkLin3_apply, BraidClosure.mkR3, max_comm]
        have hRotInv_cube : ∀ (k : Fin 4) (x : R3), x ∈ closedCube3 1 → rotKInv k x ∈ closedCube3 1 := by
          intro k x hx i
          have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
          fin_cases k <;> fin_cases i <;>
            simpa [rotKInv, rotK, hMkLin3_apply, BraidClosure.mkR3]
        have hRotInv_norm : ∀ (k : Fin 4) (x : R3), ‖rotKInv k x‖ = ‖x‖ := by
          intro k x
          have hsq : ‖rotKInv k x‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
            fin_cases k <;> simp [rotKInv, rotK, hMkLin3_apply, BraidClosure.mkR3, Real.norm_eq_abs] <;> ring
          nlinarith [norm_nonneg (rotKInv k x), norm_nonneg x]

        by_cases hCorner : |q₀ 0| = 1 ∧ |q₀ 1| = 1
        · have hExK : ∃ k : Fin 4, rotK k q₀ = BraidClosure.mkR3 1 1 (q₀ 2) := by
            rcases eq_or_eq_neg_of_abs_eq hCorner.1 with h0p | h0n <;>
            rcases eq_or_eq_neg_of_abs_eq hCorner.2 with h1p | h1n
            · refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [rotK, hMkLin3_apply, BraidClosure.mkR3, h0p, h1p]
            · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [rotK, hMkLin3_apply, BraidClosure.mkR3, h0p, h1n]
            · refine ⟨3, ?_⟩; ext i; fin_cases i <;> simp [rotK, hMkLin3_apply, BraidClosure.mkR3, h0n, h1p]
            · refine ⟨2, ?_⟩; ext i; fin_cases i <;> simp [rotK, hMkLin3_apply, BraidClosure.mkR3, h0n, h1n]
          obtain ⟨k, hk_rot⟩ := hExK
          let p₀ : R3 := BraidClosure.mkR3 1 1 (q₀ 2)
          have hp₀_inv : rotKInv k p₀ = q₀ := by dsimp only [p₀]; rw [← hk_rot, hRot_right]

          let r : ℝ := min (1 / 8) (min (δ / 8) ((3 / 4 - |q₀ 2|) / 2))
          have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
          have hr_18 : r ≤ 1 / 8 := min_le_left _ _
          have hr_δ : r ≤ δ / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hr_z : r ≤ (3 / 4 - |q₀ 2|) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)

          let A_neg : R3 →ᵃ[ℝ] R3 :=
            (stdUnfold_mkLin3 0 0 (-r) r 0 (-r) 0 r 0).toAffineMap + AffineMap.const ℝ R3 p₀
          let A_pos : R3 →ᵃ[ℝ] R3 :=
            (stdUnfold_mkLin3 (-r) 0 (-r) 0 0 (-r) 0 r 0).toAffineMap + AffineMap.const ℝ R3 p₀
          let κ_cor : R3 → R3 := fun u => if u 0 ≤ 0 then A_neg u else A_pos u
          let κ : R3 → R3 := fun u => rotKInv k (κ_cor u)

          let a_L : R3 := BraidClosure.mkR3 (-1) (-1) 0
          let b_L : R3 := BraidClosure.mkR3 0 1 1
          let a_R : R3 := BraidClosure.mkR3 0 (-1) 0
          let b_R : R3 := BraidClosure.mkR3 1 1 1
          obtain ⟨hCell_L, hNe_L⟩ := hBoxCell a_L b_L (by intro i; fin_cases i <;> simp [a_L, b_L, BraidClosure.mkR3])
          obtain ⟨hCell_R, hNe_R⟩ := hBoxCell a_R b_R (by intro i; fin_cases i <;> simp [a_R, b_R, BraidClosure.mkR3])

          have hDisj_LR : Disjoint (interior (polyCellSet (boxPolyCell a_L b_L)))
              (interior (polyCellSet (boxPolyCell a_R b_R))) := by
            rw [hCell_L, hCell_R, Set.disjoint_left]
            intro x hxL hxR
            have hx_int : x ∈ interior (closedBox3 a_L b_L ∩ closedBox3 a_R b_R) := by
              rw [interior_inter]; exact ⟨hxL, hxR⟩
            obtain ⟨ρ, hρ_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
            let e₀ : R3 := BraidClosure.mkR3 1 0 0
            have he₀_norm : ‖e₀‖ = 1 := by
              have hsq : ‖e₀‖ ^ 2 = 1 := by
                rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [e₀, BraidClosure.mkR3]
              nlinarith [norm_nonneg e₀]
            have hy_ball : x + (ρ / 2) • e₀ ∈ Metric.ball x ρ := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
                Real.norm_of_nonneg (by linarith)]
              linarith
            have hy_mem := interior_subset (hBall hy_ball)
            have hx_mem := interior_subset hx_int
            have hx0 : x 0 = 0 := le_antisymm (hx_mem.1 0).2 (hx_mem.2 0).1
            have hy0 : (x + (ρ / 2) • e₀) 0 = 0 := le_antisymm (hy_mem.1 0).2 (hy_mem.2 0).1
            have hy_eq : (x + (ρ / 2) • e₀) 0 = x 0 + ρ / 2 := by simp [e₀, BraidClosure.mkR3]
            linarith

          have hHplus_union : H_plus = closedBox3 a_L b_L ∪ closedBox3 a_R b_R := by
            ext u; constructor
            · rintro ⟨hu_c, hu2⟩
              rcases abs_le.mp (hu_c 0) with ⟨h0a, h0b⟩
              rcases abs_le.mp (hu_c 1) with ⟨h1a, h1b⟩
              rcases abs_le.mp (hu_c 2) with ⟨_, h2b⟩
              rcases le_total (u 0) 0 with hle | hge
              · left; intro i; fin_cases i <;> simp [a_L, b_L, BraidClosure.mkR3] <;> constructor <;> linarith
              · right; intro i; fin_cases i <;> simp [a_R, b_R, BraidClosure.mkR3] <;> constructor <;> linarith
            · rintro (huL | huR)
              · have h0 := huL 0; have h1 := huL 1; have h2 := huL 2
                simp [a_L, b_L, BraidClosure.mkR3] at h0 h1 h2
                refine ⟨hFin3 ?_ ?_ ?_, h2.1⟩ <;> rw [abs_le] <;> constructor <;> linarith
              · have h0 := huR 0; have h1 := huR 1; have h2 := huR 2
                simp [a_R, b_R, BraidClosure.mkR3] at h0 h1 h2
                refine ⟨hFin3 ?_ ?_ ?_, h2.1⟩ <;> rw [abs_le] <;> constructor <;> linarith

          have hEq_Aneg_L : Set.EqOn κ_cor A_neg (closedBox3 a_L b_L) := by
            intro u hu
            have h0 : u 0 ≤ 0 := (hu 0).2
            simp [κ_cor, h0]
          have hEq_Apos_R : Set.EqOn κ_cor A_pos (closedBox3 a_R b_R) := by
            intro u hu
            have h0 : 0 ≤ u 0 := (hu 0).1
            rcases eq_or_lt_of_le h0 with heq0 | hgt0
            · dsimp [κ_cor]
              rw [if_pos (le_of_eq heq0.symm)]
              ext i; fin_cases i <;> simp [A_neg, A_pos, hMkLin3_apply, p₀, BraidClosure.mkR3, ← heq0]
            · dsimp [κ_cor]; rw [if_neg (not_le.mpr hgt0)]

          have hCont_κcor : ContinuousOn κ_cor H_plus := by
            rw [hHplus_union]
            rw [← hCell_L, ← hCell_R]
            exact ContinuousOn.union_of_isClosed
              (A_neg.continuous_of_finiteDimensional.continuousOn.congr
                (fun u hu => hEq_Aneg_L (hCell_L ▸ hu)))
              (A_pos.continuous_of_finiteDimensional.continuousOn.congr
                (fun u hu => hEq_Apos_R (hCell_R ▸ hu)))
              (hClosed_cell _) (hClosed_cell _)
          have hCont_κ : ContinuousOn κ H_plus :=
            (rotKInv k).continuous_of_finiteDimensional.comp_continuousOn hCont_κcor

          let cells_2 : List PolyCell3 := [boxPolyCell a_L b_L, boxPolyCell a_R b_R]
          have hPart_2 : IsPolyCellPartition H_plus cells_2 := by
            refine ⟨fun H hH => ?_, ?_, ?_⟩
            · simp only [cells_2, List.mem_cons, List.not_mem_nil, or_false] at hH
              rcases hH with rfl | rfl
              · exact hNe_L
              · exact hNe_R
            · refine hPair_to_PartitionDisj cells_2 ?_
              simp [cells_2, DisjInt, hDisj_LR]
            · rw [hHplus_union]
              ext u; simp [cells_2, hCell_L, hCell_R]

          have hPA_κ : IsPiecewiseAffineMapOn H_plus κ := by
            refine ⟨hCont_κ, cells_2, hPart_2, fun H hH => ?_⟩
            simp only [cells_2, List.mem_cons, List.not_mem_nil, or_false] at hH
            rcases hH with rfl | rfl
            · refine ⟨(rotKInv k).toAffineMap.comp A_neg, fun u hu => ?_⟩
              change rotKInv k (κ_cor u) = rotKInv k (A_neg u)
              rw [hEq_Aneg_L (hCell_L ▸ hu)]
            · refine ⟨(rotKInv k).toAffineMap.comp A_pos, fun u hu => ?_⟩
              change rotKInv k (κ_cor u) = rotKInv k (A_pos u)
              rw [hEq_Apos_R (hCell_R ▸ hu)]

          have hCor_inv_formula : ∀ u : R3,
              (κ_cor u) 1 - (κ_cor u) 0 = r * u 0 ∧
              (κ_cor u) 2 - q₀ 2 = r * u 1 ∧
              max ((κ_cor u) 0) ((κ_cor u) 1) = 1 - r * u 2 := by
            intro u
            by_cases h0 : u 0 ≤ 0
            · have hw0 : (κ_cor u) 0 = 1 - r * u 2 := by
                simp [κ_cor, h0, A_neg, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
              have hw1 : (κ_cor u) 1 = 1 - r * u 2 + r * u 0 := by
                simp [κ_cor, h0, A_neg, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
              have hw2 : (κ_cor u) 2 = q₀ 2 + r * u 1 := by
                simp [κ_cor, h0, A_neg, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
              have hle10 : (κ_cor u) 1 ≤ (κ_cor u) 0 := by
                rw [hw0, hw1]; nlinarith
              exact ⟨by linarith, by linarith, by rw [max_eq_left hle10, hw0]⟩
            · have hgt : 0 < u 0 := not_le.mp h0
              have hw0 : (κ_cor u) 0 = 1 - r * u 2 - r * u 0 := by
                simp [κ_cor, h0, A_pos, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
              have hw1 : (κ_cor u) 1 = 1 - r * u 2 := by
                simp [κ_cor, h0, A_pos, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
              have hw2 : (κ_cor u) 2 = q₀ 2 + r * u 1 := by
                simp [κ_cor, h0, A_pos, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
              have hle01 : (κ_cor u) 0 ≤ (κ_cor u) 1 := by
                rw [hw0, hw1]; nlinarith
              exact ⟨by linarith, by linarith, by rw [max_eq_right hle01, hw1]⟩

          have hInj_κ : Set.InjOn κ H_plus := by
            intro u₁ _ u₂ _ hEq
            dsimp only [κ] at hEq
            have hc_eq : κ_cor u₁ = κ_cor u₂ := by
              calc κ_cor u₁ = rotK k (rotKInv k (κ_cor u₁)) := (hRot_left k _).symm
                _ = rotK k (rotKInv k (κ_cor u₂)) := by rw [hEq]
                _ = κ_cor u₂ := hRot_left k _
            obtain ⟨h1a, h1b, h1c⟩ := hCor_inv_formula u₁
            obtain ⟨h2a, h2b, h2c⟩ := hCor_inv_formula u₂
            rw [hc_eq] at h1a h1b h1c
            have hr_ne : r ≠ 0 := ne_of_gt hr_pos
            ext i; revert i; refine hFin3 ?_ ?_ ?_
            · exact mul_left_cancel₀ hr_ne (h1a.symm.trans h2a)
            · exact mul_left_cancel₀ hr_ne (h1b.symm.trans h2b)
            · exact mul_left_cancel₀ hr_ne (by linarith)

          refine ⟨κ, ?_, hPA_κ, hInj_κ, ?_⟩
          · dsimp only [κ, κ_cor]
            rw [if_pos (show (0 : R3) 0 ≤ 0 by simp)]
            have hA0 : A_neg 0 = p₀ := by simp [A_neg]
            rw [hA0, hp₀_inv]
          · intro u ⟨hu_c, hu2⟩
            have hu0 := hu_c 0; have hu1 := hu_c 1; have hu2_le := hu_c 2
            have hu2_le1 : u 2 ≤ 1 := (abs_le.mp hu2_le).2
            have hCor_bds : 0 ≤ (κ_cor u) 0 ∧ (κ_cor u) 0 ≤ 1 ∧
                0 ≤ (κ_cor u) 1 ∧ (κ_cor u) 1 ≤ 1 ∧
                |(κ_cor u) 0 - 1| ≤ 2 * r ∧ |(κ_cor u) 1 - 1| ≤ 2 * r := by
              rcases abs_le.mp hu0 with ⟨hu0a, hu0b⟩
              by_cases h0 : u 0 ≤ 0
              · have hw0 : (κ_cor u) 0 = 1 - r * u 2 := by
                  simp [κ_cor, h0, A_neg, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
                have hw1 : (κ_cor u) 1 = 1 - r * u 2 + r * u 0 := by
                  simp [κ_cor, h0, A_neg, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
                rw [hw0, hw1]
                have hr2_nn : 0 ≤ r * u 2 := mul_nonneg (le_of_lt hr_pos) hu2
                have hr2_le : r * u 2 ≤ r := mul_le_of_le_one_right (le_of_lt hr_pos) hu2_le1
                have hr0_lo : -r ≤ r * u 0 := by nlinarith
                have hr0_hi : r * u 0 ≤ 0 := by nlinarith
                refine ⟨by linarith, by linarith, by linarith, by linarith,
                  abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
              · have hgt : 0 < u 0 := not_le.mp h0
                have hw0 : (κ_cor u) 0 = 1 - r * u 2 - r * u 0 := by
                  simp [κ_cor, h0, A_pos, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
                have hw1 : (κ_cor u) 1 = 1 - r * u 2 := by
                  simp [κ_cor, h0, A_pos, hMkLin3_apply, p₀, BraidClosure.mkR3]; ring
                rw [hw0, hw1]
                have hr2_nn : 0 ≤ r * u 2 := mul_nonneg (le_of_lt hr_pos) hu2
                have hr2_le : r * u 2 ≤ r := mul_le_of_le_one_right (le_of_lt hr_pos) hu2_le1
                have hr0_lo : 0 ≤ r * u 0 := by nlinarith
                have hr0_hi : r * u 0 ≤ r := by nlinarith
                refine ⟨by linarith, by linarith, by linarith, by linarith,
                  abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
            obtain ⟨hw0_nn, hw0_le1, hw1_nn, hw1_le1, hw0_d, hw1_d⟩ := hCor_bds
            obtain ⟨_, hw2_sub, hmax_cor⟩ := hCor_inv_formula u
            have hw2_z : |(κ_cor u) 2| < 3 / 4 := by
              have hw2_eq : (κ_cor u) 2 = r * u 1 + q₀ 2 := by linarith
              rw [hw2_eq]
              calc |r * u 1 + q₀ 2| ≤ |r * u 1| + |q₀ 2| := abs_add_le _ _
                _ = r * |u 1| + |q₀ 2| := by rw [abs_mul, abs_of_pos hr_pos]
                _ ≤ r * 1 + |q₀ 2| := add_le_add (mul_le_mul_of_nonneg_left hu1 (le_of_lt hr_pos)) le_rfl
                _ < 3 / 4 := by linarith
            have hcor_cube : κ_cor u ∈ closedCube3 1 := by
              refine hFin3 ?_ ?_ ?_
              · rw [abs_of_nonneg hw0_nn]; exact hw0_le1
              · rw [abs_of_nonneg hw1_nn]; exact hw1_le1
              · exact le_of_lt (lt_trans hw2_z (by norm_num))
            refine ⟨hRotInv_cube k _ hcor_cube, ?_, ?_, ?_⟩
            · dsimp [κ]; rw [hRotInv_z2]; exact hw2_z
            · dsimp [κ]
              rw [← hp₀_inv, ← map_sub, hRotInv_norm]
              have hle : ‖κ_cor u - p₀‖ ≤ 2 * (2 * r) :=
                hNorm_le_two_sup (κ_cor u - p₀) (2 * r) (by linarith) fun i => by
                  fin_cases i
                  · exact hw0_d
                  · exact hw1_d
                  · change |(κ_cor u) 2 - q₀ 2| ≤ 2 * r
                    rw [hw2_sub, abs_mul, abs_of_pos hr_pos]
                    have : r * |u 1| ≤ r := mul_le_of_le_one_right (le_of_lt hr_pos) hu1
                    linarith
              linarith
            · dsimp [κ]
              rw [hRotInv_max, abs_of_nonneg hw0_nn, abs_of_nonneg hw1_nn, hmax_cor]
              constructor
              · intro h1
                have hmul0 : r * u 2 = 0 := by linarith
                exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hr_pos)
              · intro hu2_0; rw [hu2_0]; ring

        · have hExK : ∃ k : Fin 4, (rotK k q₀) 0 = 1 ∧ |(rotK k q₀) 1| < 1 ∧ (rotK k q₀) 2 = q₀ 2 := by
            rcases max_choice (|q₀ 0|) (|q₀ 1|) with hmax0 | hmax1
            · rw [hmax0] at heq
              have hlt1 : |q₀ 1| < 1 := lt_of_le_of_ne (hq₀_cube 1) fun h1 => hCorner ⟨heq, h1⟩
              rcases eq_or_eq_neg_of_abs_eq heq with h0p | h0n
              · refine ⟨0, ?_, ?_, ?_⟩ <;> simp [rotK, hMkLin3_apply, BraidClosure.mkR3, h0p, hlt1]
              · refine ⟨2, ?_, ?_, ?_⟩ <;> simp [rotK, hMkLin3_apply, BraidClosure.mkR3, h0n, hlt1]
            · rw [hmax1] at heq
              have hlt0 : |q₀ 0| < 1 := lt_of_le_of_ne (hq₀_cube 0) fun h0 => hCorner ⟨h0, heq⟩
              rcases eq_or_eq_neg_of_abs_eq heq with h1p | h1n
              · refine ⟨3, ?_, ?_, ?_⟩ <;> simp [rotK, hMkLin3_apply, BraidClosure.mkR3, h1p, hlt0]
              · refine ⟨1, ?_, ?_, ?_⟩ <;> simp [rotK, hMkLin3_apply, BraidClosure.mkR3, h1n, hlt0]
          obtain ⟨k, hp₀_0, hp₀_1, hp₀_2⟩ := hExK
          let p₀ : R3 := rotK k q₀
          have hp₀_inv : rotKInv k p₀ = q₀ := hRot_right k q₀

          let r : ℝ := min (1 / 4) (min (δ / 4) (min ((1 - |p₀ 1|) / 2) ((3 / 4 - |q₀ 2|) / 2)))
          have hr_pos : 0 < r :=
            lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
          have hr_14 : r ≤ 1 / 4 := min_le_left _ _
          have hr_δ : r ≤ δ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hr_y : r ≤ (1 - |p₀ 1|) / 2 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          have hr_z : r ≤ (3 / 4 - |q₀ 2|) / 2 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

          let A_ed : R3 →ᵃ[ℝ] R3 :=
            (stdUnfold_mkLin3 0 0 (-r) r 0 0 0 r 0).toAffineMap + AffineMap.const ℝ R3 p₀
          let A_κ : R3 →ᵃ[ℝ] R3 := (rotKInv k).toAffineMap.comp A_ed

          let a_H : R3 := BraidClosure.mkR3 (-1) (-1) 0
          let b_H : R3 := BraidClosure.mkR3 1 1 1
          obtain ⟨hCell_H, hNe_H⟩ := hBoxCell a_H b_H (by intro i; fin_cases i <;> simp [a_H, b_H, BraidClosure.mkR3])
          have hHplus_eq : H_plus = closedBox3 a_H b_H := by
            ext u; constructor
            · rintro ⟨hu_c, hu2⟩ i
              rcases abs_le.mp (hu_c 0) with ⟨h0a, h0b⟩
              rcases abs_le.mp (hu_c 1) with ⟨h1a, h1b⟩
              rcases abs_le.mp (hu_c 2) with ⟨_, h2b⟩
              fin_cases i <;> simp [a_H, b_H, BraidClosure.mkR3] <;> constructor <;> linarith
            · intro hu
              have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
              simp [a_H, b_H, BraidClosure.mkR3] at h0 h1 h2
              refine ⟨hFin3 ?_ ?_ ?_, h2.1⟩ <;> rw [abs_le] <;> constructor <;> linarith
          have hPart_H : IsPolyCellPartition H_plus [boxPolyCell a_H b_H] := by
            refine ⟨fun H hH => ?_, fun i j hij => ?_, ?_⟩
            · rw [List.mem_singleton.mp hH]; exact hNe_H
            · exfalso
              have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
              have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
              exact hij (Fin.ext (hi.trans hj.symm))
            · rw [hHplus_eq]; ext u; simp [hCell_H]

          refine ⟨A_κ, ?_, ⟨A_κ.continuous_of_finiteDimensional.continuousOn, [boxPolyCell a_H b_H],
            hPart_H, fun H _ => ⟨A_κ, Set.eqOn_refl _ _⟩⟩, ?_, ?_⟩
          · change rotKInv k (A_ed 0) = q₀
            have hA0 : A_ed 0 = p₀ := by simp [A_ed]
            rw [hA0, hp₀_inv]
          · intro u₁ _ u₂ _ hEq
            have hEq' : rotKInv k (A_ed u₁) = rotKInv k (A_ed u₂) := hEq
            have hEd_eq : A_ed u₁ = A_ed u₂ := by
              calc A_ed u₁ = rotK k (rotKInv k (A_ed u₁)) := (hRot_left k _).symm
                _ = rotK k (rotKInv k (A_ed u₂)) := by rw [hEq']
                _ = A_ed u₂ := hRot_left k _
            have hr_ne : r ≠ 0 := ne_of_gt hr_pos
            have h0_eq : (0 * u₁ 0 + 0 * u₁ 1 + (-r) * u₁ 2) + p₀ 0 =
                (0 * u₂ 0 + 0 * u₂ 1 + (-r) * u₂ 2) + p₀ 0 := congrArg (fun v : R3 => v 0) hEd_eq
            have h1_eq : (r * u₁ 0 + 0 * u₁ 1 + 0 * u₁ 2) + p₀ 1 =
                (r * u₂ 0 + 0 * u₂ 1 + 0 * u₂ 2) + p₀ 1 := congrArg (fun v : R3 => v 1) hEd_eq
            have h2_eq : (0 * u₁ 0 + r * u₁ 1 + 0 * u₁ 2) + p₀ 2 =
                (0 * u₂ 0 + r * u₂ 1 + 0 * u₂ 2) + p₀ 2 := congrArg (fun v : R3 => v 2) hEd_eq
            ext i; revert i; refine hFin3 ?_ ?_ ?_
            · exact mul_left_cancel₀ hr_ne (by linarith)
            · exact mul_left_cancel₀ hr_ne (by linarith)
            · exact mul_left_cancel₀ hr_ne (by linarith)
          · intro u ⟨hu_c, hu2⟩
            have hu0 := hu_c 0; have hu1 := hu_c 1; have hu2_le1 : u 2 ≤ 1 := (abs_le.mp (hu_c 2)).2
            have hw0 : (A_ed u) 0 = 1 - r * u 2 := by
              change (0 * u 0 + 0 * u 1 + (-r) * u 2) + p₀ 0 = 1 - r * u 2
              rw [hp₀_0]; ring
            have hw1 : (A_ed u) 1 = r * u 0 + p₀ 1 := by
              change (r * u 0 + 0 * u 1 + 0 * u 2) + p₀ 1 = r * u 0 + p₀ 1; ring
            have hw2 : (A_ed u) 2 = r * u 1 + q₀ 2 := by
              change (0 * u 0 + r * u 1 + 0 * u 2) + p₀ 2 = r * u 1 + q₀ 2
              rw [hp₀_2]; ring
            have hr2_nn : 0 ≤ r * u 2 := mul_nonneg (le_of_lt hr_pos) hu2
            have hr2_le : r * u 2 ≤ r := mul_le_of_le_one_right (le_of_lt hr_pos) hu2_le1
            have hw0_pos : 0 ≤ (A_ed u) 0 := by rw [hw0]; linarith
            have hw0_le1 : (A_ed u) 0 ≤ 1 := by rw [hw0]; linarith
            have hw1_lt : |(A_ed u) 1| < 1 := by
              rw [hw1]
              calc |r * u 0 + p₀ 1| ≤ |r * u 0| + |p₀ 1| := abs_add_le _ _
                _ = r * |u 0| + |p₀ 1| := by rw [abs_mul, abs_of_pos hr_pos]
                _ ≤ r * 1 + |p₀ 1| := add_le_add (mul_le_mul_of_nonneg_left hu0 (le_of_lt hr_pos)) le_rfl
                _ < 1 := by linarith
            have hw2_lt : |(A_ed u) 2| < 3 / 4 := by
              rw [hw2]
              calc |r * u 1 + q₀ 2| ≤ |r * u 1| + |q₀ 2| := abs_add_le _ _
                _ = r * |u 1| + |q₀ 2| := by rw [abs_mul, abs_of_pos hr_pos]
                _ ≤ r * 1 + |q₀ 2| := add_le_add (mul_le_mul_of_nonneg_left hu1 (le_of_lt hr_pos)) le_rfl
                _ < 3 / 4 := by linarith
            have hEd_cube : A_ed u ∈ closedCube3 1 := by
              refine hFin3 ?_ ?_ ?_
              · rw [abs_of_nonneg hw0_pos]; exact hw0_le1
              · exact le_of_lt hw1_lt
              · exact le_of_lt (lt_trans hw2_lt (by norm_num))
            refine ⟨hRotInv_cube k _ hEd_cube, ?_, ?_, ?_⟩
            · change |(rotKInv k (A_ed u)) 2| < 3 / 4
              rw [hRotInv_z2]; exact hw2_lt
            · change ‖rotKInv k (A_ed u) - q₀‖ < δ
              rw [← hp₀_inv, ← map_sub, hRotInv_norm]
              have hle : ‖A_ed u - p₀‖ ≤ 2 * r :=
                hNorm_le_two_sup (A_ed u - p₀) r (le_of_lt hr_pos) fun i => by
                  fin_cases i
                  · change |(A_ed u) 0 - p₀ 0| ≤ r
                    rw [hw0, hp₀_0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
                  · change |(A_ed u) 1 - p₀ 1| ≤ r
                    rw [hw1, add_sub_cancel_right, abs_mul, abs_of_pos hr_pos]
                    exact mul_le_of_le_one_right (le_of_lt hr_pos) hu0
                  · change |(A_ed u) 2 - p₀ 2| ≤ r
                    rw [hw2, hp₀_2, add_sub_cancel_right, abs_mul, abs_of_pos hr_pos]
                    exact mul_le_of_le_one_right (le_of_lt hr_pos) hu1
              linarith
            · change max (|(rotKInv k (A_ed u)) 0|) (|(rotKInv k (A_ed u)) 1|) = 1 ↔ u 2 = 0
              rw [hRotInv_max, abs_of_nonneg hw0_pos]
              constructor
              · intro hmax1
                rcases max_choice ((A_ed u) 0) (|(A_ed u) 1|) with hm0 | hm1
                · rw [hm0, hw0] at hmax1
                  have hmul0 : r * u 2 = 0 := by linarith
                  exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hr_pos)
                · rw [hm1] at hmax1; linarith
              · intro hu2_0
                have hw0_1 : (A_ed u) 0 = 1 := by rw [hw0, hu2_0]; ring
                rw [hw0_1, max_eq_left (le_of_lt hw1_lt)]

  have h_s2 :
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      ∀ F : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) F →
        Set.InjOn F (closedCube3 1) →
        ∃ ε : ℝ, 0 < ε ∧ Metric.ball (F 0) ε ⊆ F '' closedCube3 1 := by
    clear h_s1
    classical
    intro hArr F hPA hInjF
    obtain ⟨hContF, cells, hPart, hAff⟩ := hPA

    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
      intro u i
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
    have hInner_self_norm_sq : ∀ v : R3, inner ℝ v v = ‖v‖ ^ 2 := by
      intro v
      rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs]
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
    have hCompactCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) (hClosedCube 1) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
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

    have hClosed_cell : ∀ C : PolyCell3, IsClosed (polyCellSet C) := by
      intro C
      have hEq : polyCellSet C = ⋂ p ∈ C, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_biInter fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hConv_cell : ∀ C : PolyCell3, Convex ℝ (polyCellSet C) := by
      intro C x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 := add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hClInt_cell : ∀ C : PolyCell3, (interior (polyCellSet C)).Nonempty →
        closure (interior (polyCellSet C)) = polyCellSet C :=
      fun C hne => ((hConv_cell C).closure_interior_eq_closure_of_nonempty_interior hne).trans
        (hClosed_cell C).closure_eq
    have hAff_decomp : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3), A x = A.linear x + A 0 := by
      intro A x
      have hx : x = x +ᵥ (0 : R3) := (add_zero x).symm
      conv_lhs => rw [hx]
      rw [A.map_vadd]
      rfl

    let pbHalf : (R3 →ᵃ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ) :=
      fun A p => (LinearMap.adjoint A.linear p.1, p.2 - inner ℝ p.1 (A 0))
    have hpbHalf_iff : ∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
        inner ℝ (pbHalf A p).1 x ≤ (pbHalf A p).2 ↔ inner ℝ p.1 (A x) ≤ p.2 := by
      intro A p x
      dsimp only [pbHalf]
      rw [LinearMap.adjoint_inner_left, hAff_decomp A x, inner_add_right]
      constructor <;> intro h <;> linarith

    have hAvoidPlanes : ∀ (L : List (R3 × ℝ)) (U : Set R3),
        (∀ p ∈ L, p.1 ≠ 0) → IsOpen U → U.Nonempty →
        ∃ z ∈ U, ∀ p ∈ L, inner ℝ p.1 z ≠ p.2 := by
      intro L
      induction L with
      | nil =>
        intro U _ _ ⟨z, hz⟩
        exact ⟨z, hz, fun _ hp => False.elim (List.not_mem_nil hp)⟩
      | cons p tl ih =>
        intro U hL hOpenU ⟨x₀, hx₀⟩
        have hp0 : p.1 ≠ 0 := hL p List.mem_cons_self
        let O_p : Set R3 := {x : R3 | inner ℝ p.1 x ≠ p.2}
        have hOpen_Op : IsOpen O_p := by
          have hEq_Op : O_p = {x : R3 | inner ℝ p.1 x = p.2}ᶜ := by ext x; simp [O_p]
          rw [hEq_Op]
          exact isOpen_compl_iff.mpr (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
        have hNe_inter : (U ∩ O_p).Nonempty := by
          by_cases hx0_ne : inner ℝ p.1 x₀ ≠ p.2
          · exact ⟨x₀, hx₀, hx0_ne⟩
          · have hx0_eq : inner ℝ p.1 x₀ = p.2 := not_ne_iff.mp hx0_ne
            obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp hOpenU x₀ hx₀
            have hnorm : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
            let t : ℝ := δ / (2 * ‖p.1‖)
            have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
            let x₁ : R3 := x₀ + t • p.1
            have hx1_U : x₁ ∈ U := by
              apply hBall
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (le_of_lt ht_pos)]
              dsimp [t]
              have hne : ‖p.1‖ ≠ 0 := ne_of_gt hnorm
              have : δ / (2 * ‖p.1‖) * ‖p.1‖ = δ / 2 := by field_simp [hne]
              linarith
            have hx1_Op : x₁ ∈ O_p := by
              change inner ℝ p.1 (x₀ + t • p.1) ≠ p.2
              rw [inner_add_right, inner_smul_right, hx0_eq, hInner_self_norm_sq]
              have hpos_prod : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm)
              linarith
            exact ⟨x₁, hx1_U, hx1_Op⟩
        obtain ⟨z, ⟨hzU, hzOp⟩, hztl⟩ :=
          ih (U ∩ O_p) (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (hOpenU.inter hOpen_Op) hNe_inter
        refine ⟨z, hzU, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · exact hzOp
        · exact hztl q hq_tl

    have hEachCell : ∀ h : {H // H ∈ cells},
        ∃ (A_h A_h_inv : R3 →ᵃ[ℝ] R3) (e_h : R3 ≃ₜ R3),
          Set.EqOn F A_h (polyCellSet h.1) ∧
          (∀ x : R3, A_h_inv (A_h x) = x) ∧
          (∀ y : R3, A_h (A_h_inv y) = y) ∧
          (∀ x : R3, e_h x = A_h x) ∧
          (∀ y : R3, e_h.symm y = A_h_inv y) ∧
          Function.Injective A_h.linear ∧
          Function.Injective A_h_inv.linear := by
      intro ⟨H, hH⟩
      obtain ⟨A_h, hEq_Ah⟩ := hAff H hH
      have hSub_cube : polyCellSet H ⊆ closedCube3 1 := by
        intro x hx; rw [hPart.2.2]; exact ⟨H, hH, hx⟩
      have hInj_Ah : Set.InjOn A_h (polyCellSet H) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        rw [← hEq_Ah hx₁, ← hEq_Ah hx₂] at hEq
        exact hInjF (hSub_cube hx₁) (hSub_cube hx₂) hEq
      obtain ⟨x₀, hx₀_int⟩ := hPart.1 H hH
      obtain ⟨r₀, hr₀_pos, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      have hInj_lin : Function.Injective A_h.linear := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        by_contra hv0
        have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let t : ℝ := r₀ / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hr₀_pos (by linarith)
        have hx1_ball : x₀ + t • v ∈ Metric.ball x₀ r₀ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
          dsimp [t]
          have hne : ‖v‖ ≠ 0 := ne_of_gt hnorm
          have : r₀ / (2 * ‖v‖) * ‖v‖ = r₀ / 2 := by field_simp [hne]
          linarith
        have hx1_H : x₀ + t • v ∈ polyCellSet H := interior_subset (hBall_int hx1_ball)
        have hx0_H : x₀ ∈ polyCellSet H := interior_subset hx₀_int
        have hA_eq : A_h (x₀ + t • v) = A_h x₀ := by
          rw [hAff_decomp A_h (x₀ + t • v), hAff_decomp A_h x₀, map_add, map_smul,
            LinearMap.mem_ker.mp hv, smul_zero, add_zero]
        have htv : t • v = 0 := by
          have heq := hInj_Ah hx1_H hx0_H hA_eq
          calc t • v = (x₀ + t • v) - x₀ := (add_sub_cancel_left _ _).symm
            _ = x₀ - x₀ := by rw [heq]
            _ = 0 := sub_self _
        exact (smul_eq_zero.mp htv).elim (ne_of_gt ht_pos) hv0
      let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A_h.linear hInj_lin
      let A_h_inv : R3 →ᵃ[ℝ] R3 :=
        eL.symm.toLinearMap.toAffineMap + AffineMap.const ℝ R3 (- eL.symm (A_h 0))
      have hLeft : ∀ x : R3, A_h_inv (A_h x) = x := by
        intro x
        change eL.symm (A_h x) + (- eL.symm (A_h 0)) = x
        rw [← sub_eq_add_neg, ← map_sub, hAff_decomp A_h x, add_sub_cancel_right]
        exact eL.symm_apply_apply x
      have hRight : ∀ y : R3, A_h (A_h_inv y) = y := by
        intro y
        rw [hAff_decomp A_h]
        change eL (eL.symm y + (- eL.symm (A_h 0))) + A_h 0 = y
        rw [← sub_eq_add_neg, ← map_sub, eL.apply_symm_apply, sub_add_cancel]
      have hInj_inv_lin : Function.Injective A_h_inv.linear := by
        intro v₁ v₂ hv
        have h1 : A_h_inv v₁ = A_h_inv v₂ := by
          rw [hAff_decomp A_h_inv v₁, hAff_decomp A_h_inv v₂, hv]
        calc v₁ = A_h (A_h_inv v₁) := (hRight v₁).symm
          _ = A_h (A_h_inv v₂) := by rw [h1]
          _ = v₂ := hRight v₂
      let e_h : R3 ≃ₜ R3 :=
        { toFun := A_h
          invFun := A_h_inv
          left_inv := hLeft
          right_inv := hRight
          continuous_toFun := A_h.continuous_of_finiteDimensional
          continuous_invFun := A_h_inv.continuous_of_finiteDimensional }
      exact ⟨A_h, A_h_inv, e_h, hEq_Ah, hLeft, hRight, fun _ => rfl, fun _ => rfl,
        hInj_lin, hInj_inv_lin⟩

    choose A_of A_inv_of e_of hCellProps using hEachCell
    let H_nz : {H // H ∈ cells} → PolyCell3 :=
      fun h => h.1.filter (fun p => decide (p.1 ≠ 0))
    let H_img : {H // H ∈ cells} → PolyCell3 :=
      fun h => (H_nz h).map (pbHalf (A_inv_of h))
    let Y_of : {H // H ∈ cells} → Set R3 :=
      fun h => F '' polyCellSet h.1

    have hY_props : ∀ h : {H // H ∈ cells},
        Y_of h = A_of h '' polyCellSet h.1 ∧
        Y_of h = (e_of h).symm ⁻¹' polyCellSet h.1 ∧
        Y_of h = polyCellSet (H_img h) ∧
        closure (interior (Y_of h)) = Y_of h ∧
        (∀ q ∈ H_img h, q.1 ≠ 0) := by
      intro h
      obtain ⟨hEq_A, hLeft, hRight, he_fwd, he_symm, _, _⟩ := hCellProps h
      have hY_A : Y_of h = A_of h '' polyCellSet h.1 := Set.EqOn.image_eq hEq_A
      have hY_pre : Y_of h = (e_of h).symm ⁻¹' polyCellSet h.1 := by
        rw [hY_A]
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          change (e_of h).symm (A_of h x) ∈ polyCellSet h.1
          rw [he_symm, hLeft]; exact hx
        · intro hy
          change (e_of h).symm y ∈ polyCellSet h.1 at hy
          rw [he_symm] at hy
          exact ⟨A_inv_of h y, hy, hRight y⟩
      have hCell_nz : polyCellSet (H_nz h) = polyCellSet h.1 := by
        obtain ⟨x₀, hx₀_int⟩ := hPart.1 h.1 h.2
        have hx₀ : x₀ ∈ polyCellSet h.1 := interior_subset hx₀_int
        ext x; constructor
        · intro hx p hp
          by_cases hp0 : p.1 = 0
          · have hp_x0 := hx₀ p hp
            rw [hp0, inner_zero_left] at hp_x0 ⊢
            exact hp_x0
          · exact hx p (List.mem_filter.mpr ⟨hp, decide_eq_true hp0⟩)
        · intro hx p hp
          exact hx p (List.mem_filter.mp hp).1
      have hY_img : Y_of h = polyCellSet (H_img h) := by
        rw [hY_pre, ← hCell_nz]
        ext y
        simp only [H_img, polyCellSet, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, hpbHalf_iff]
        change y ∈ (fun z => (e_of h).symm z) ⁻¹' {x | ∀ p ∈ H_nz h, inner ℝ p.1 x ≤ p.2} ↔ _
        simp [he_symm]
      have hClInt_Y : closure (interior (Y_of h)) = Y_of h := by
        rw [hY_pre, ← (e_of h).symm.preimage_interior, ← (e_of h).symm.preimage_closure,
          hClInt_cell h.1 (hPart.1 h.1 h.2)]
      refine ⟨hY_A, hY_pre, hY_img, hClInt_Y, ?_⟩
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have hp0 : p.1 ≠ 0 := of_decide_eq_true (List.mem_filter.mp hp).2
      dsimp only [pbHalf]
      intro hadj0
      have hlin_inv : (A_inv_of h).linear ((A_of h).linear p.1) = p.1 := by
        have h1 := hLeft p.1
        have h0 := hLeft 0
        rw [hAff_decomp (A_inv_of h) (A_of h p.1)] at h1
        rw [hAff_decomp (A_inv_of h) (A_of h 0)] at h0
        have hsub : (A_inv_of h).linear (A_of h p.1 - A_of h 0) = p.1 := by
          calc (A_inv_of h).linear (A_of h p.1 - A_of h 0)
              = ((A_inv_of h).linear (A_of h p.1) + A_inv_of h 0) -
                ((A_inv_of h).linear (A_of h 0) + A_inv_of h 0) := by rw [map_sub]; abel
            _ = p.1 - 0 := by rw [h1, h0]
            _ = p.1 := sub_zero _
        rwa [hAff_decomp (A_of h) p.1, add_sub_cancel_right] at hsub
      have hzero_in : inner ℝ p.1 p.1 = 0 := by
        calc inner ℝ p.1 p.1
            = inner ℝ p.1 ((A_inv_of h).linear ((A_of h).linear p.1)) := by rw [hlin_inv]
          _ = inner ℝ (LinearMap.adjoint (A_inv_of h).linear p.1) ((A_of h).linear p.1) :=
              (LinearMap.adjoint_inner_left _ _ _).symm
          _ = 0 := by rw [hadj0, inner_zero_left]
      rw [hInner_self_norm_sq] at hzero_in
      exact hp0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_in))

    have h0_in_cube1 : (0 : R3) ∈ closedCube3 1 := fun _ => by simp
    have hCompact_Fimg : IsCompact (F '' closedCube3 1) :=
      hCompactCube1.image_of_continuousOn hContF
    obtain ⟨y_max, _, hy_max⟩ :=
      hCompact_Fimg.exists_isMaxOn ⟨F 0, 0, h0_in_cube1, rfl⟩ continuous_norm.continuousOn
    have hy_max' : ∀ y ∈ F '' closedCube3 1, ‖y‖ ≤ ‖y_max‖ := isMaxOn_iff.mp hy_max
    let R_box : ℝ := 2 * ‖y_max‖ + 4
    have hR_box_pos : 0 < R_box := by dsimp [R_box]; linarith [norm_nonneg y_max]
    have hFimg_sub_half : F '' closedCube3 1 ⊆ openCube3 (R_box / 2) := by
      intro y hy j
      have h1 : |y j| ≤ ‖y‖ := hCoord_le_norm y j
      have h2 : ‖y‖ ≤ ‖y_max‖ := hy_max' y hy
      dsimp [R_box]; linarith
    have hFimg_sub_open : F '' closedCube3 1 ⊆ openCube3 R_box :=
      fun y hy j => lt_trans (hFimg_sub_half hy j) (by linarith)
    have hOpenSubClosed_R : openCube3 R_box ⊆ closedCube3 R_box :=
      fun _ hx j => le_of_lt (hx j)

    let planes : List (R3 × ℝ) := arrGridPlanes R_box 1 ++ cells.attach.flatMap H_img
    have hPlanes_nz : ∀ p ∈ planes, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_append.mp hp with hp_grid | hp_img
      · rcases List.mem_flatMap.mp hp_grid with ⟨j, _, hp_k⟩
        rcases List.mem_map.mp hp_k with ⟨k, _, rfl⟩
        intro h0
        have hj : (arrAxisVec j) j = (0 : R3) j := congrArg (fun v : R3 => v j) h0
        fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
      · rcases List.mem_flatMap.mp hp_img with ⟨h, _, hp_h⟩
        exact (hY_props h).2.2.2.2 p hp_h
    have hHasGrid : HasCubeGridPlanes planes R_box 1 :=
      ⟨hR_box_pos, le_rfl, hPlanes_nz, fun p hp => List.mem_append_left _ hp⟩
    obtain ⟨hLe_refl, _hLe_trans, _hLe_antisymm, hPt_real, hMem_closed_iff, hSub_closed_iff,
        hFace_props, hRank_strict, hLoc_ball, hBary_props, _hRank0, hRank3,
        _hBary_open_mono, _hDiam, _hStep_down, _hStep_between, _hCard01, _hCard012,
        _hCard123, hCard23, _hCombMan⟩ := hArr planes R_box 1 hHasGrid

    have hRank3_of_no1 : ∀ τ : ArrSign planes.length,
        (∀ i : Fin planes.length, τ i ≠ 1) → arrRank planes τ = 3 := by
      intro τ hno1
      have hTop : arrDirSubmod planes τ = ⊤ := by
        ext v; simp only [arrDirSubmod, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_setOf_eq, Submodule.mem_top, iff_true]
        intro i hi; exact False.elim (hno1 i hi)
      dsimp [arrRank]
      rw [hTop, finrank_top, finrank_euclideanSpace_fin]

    have hPtSign_ne1 : ∀ z : R3, (∀ p ∈ planes, inner ℝ p.1 z ≠ p.2) →
        ∀ i : Fin planes.length, arrPtSign planes z i ≠ 1 := by
      intro z hz i
      have hne : inner ℝ (planes[i.val]'i.isLt).1 z ≠ (planes[i.val]'i.isLt).2 :=
        hz (planes[i.val]'i.isLt) (List.getElem_mem i.isLt)
      dsimp [arrPtSign]
      split_ifs <;> decide

    let ch_all : Finset (ArrSign planes.length) :=
      (arrRealizable planes R_box).filter (fun τ => arrRank planes τ = 3)
    let ch_of : {H // H ∈ cells} → Finset (ArrSign planes.length) :=
      fun h => ch_all.filter (fun τ => (arrRelInt planes R_box τ ∩ Y_of h).Nonempty)
    let C_img : Finset (ArrSign planes.length) :=
      cells.attach.toFinset.biUnion ch_of

    have hCimg_sub : C_img ⊆ ch_all := by
      intro τ hτ
      rcases Finset.mem_biUnion.mp hτ with ⟨h, _, hτ_h⟩
      exact (Finset.mem_filter.mp hτ_h).1

    have hChOf_sub : ∀ (h : {H // H ∈ cells}) (τ : ArrSign planes.length),
        τ ∈ ch_of h →
        arrClosedFace planes R_box τ ⊆ Y_of h ∧
        arrRelInt planes R_box τ ⊆ interior (Y_of h) := by
      intro h τ hτ
      obtain ⟨hτ_all, y₀, hy₀_rel, hy₀_Y⟩ := Finset.mem_filter.mp hτ
      obtain ⟨hτ_real, hτ_rk3⟩ := Finset.mem_filter.mp hτ_all
      have hSub_face : arrClosedFace planes R_box τ ⊆ Y_of h := by
        rw [(hY_props h).2.2.1] at hy₀_Y ⊢
        intro y hy q hq
        have hq_pl : q ∈ planes :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, List.mem_attach _ _, hq⟩)
        obtain ⟨idx, hidx_lt, hq_eq⟩ := List.mem_iff_getElem.mp hq_pl
        let i : Fin planes.length := ⟨idx, hidx_lt⟩
        have hpi : planes[i.val]'i.isLt = q := hq_eq
        have hy₀_le : inner ℝ (planes[i.val]'i.isLt).1 y₀ ≤ (planes[i.val]'i.isLt).2 := by
          rw [hpi]; exact hy₀_Y q hq
        have hτ_ne2 : τ i ≠ 2 := by
          rw [← hy₀_rel.2]
          dsimp [arrPtSign]
          split_ifs with h1 h2
          · decide
          · decide
          · exact False.elim (h2 (le_antisymm hy₀_le (not_lt.mp h1)))
        have hy_le := (hy.2 i).1 hτ_ne2
        rwa [hpi] at hy_le
      refine ⟨hSub_face, ?_⟩
      have hOpen_rel : IsOpen (arrRelInt planes R_box τ) := (hRank3 τ hτ_real hτ_rk3).2.1
      have hRel_sub_cl : arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := by
        rw [(hBary_props τ hτ_real).2.2.2]
        exact subset_closure
      exact interior_maximal (hRel_sub_cl.trans hSub_face) hOpen_rel

    have hY_eq_ch : ∀ h : {H // H ∈ cells},
        Y_of h = ⋃ τ ∈ ch_of h, arrClosedFace planes R_box τ := by
      intro h
      refine Set.Subset.antisymm ?_ ?_
      · have hCl_rhs : IsClosed (⋃ τ ∈ ch_of h, arrClosedFace planes R_box τ) := by
          refine (ch_of h).finite_toSet.isClosed_biUnion fun τ hτ => ?_
          have hτ_real := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1
          exact (hFace_props τ hτ_real).2.1.isClosed
        rw [← (hY_props h).2.2.2.1]
        refine closure_minimal ?_ hCl_rhs
        intro y hy_int
        rw [← hCl_rhs.closure_eq, Metric.mem_closure_iff]
        intro r hr
        have hOpen_U : IsOpen (Metric.ball y r ∩ interior (Y_of h)) :=
          Metric.isOpen_ball.inter isOpen_interior
        obtain ⟨z, ⟨hz_ball, hz_intY⟩, hz_avoid⟩ :=
          hAvoidPlanes planes _ hPlanes_nz hOpen_U ⟨y, Metric.mem_ball_self hr, hy_int⟩
        have hz_Y : z ∈ Y_of h := interior_subset hz_intY
        have hz_Fimg : z ∈ F '' closedCube3 1 := by
          rcases hz_Y with ⟨x, hx, rfl⟩
          exact ⟨x, by rw [hPart.2.2]; exact ⟨h.1, h.2, hx⟩, rfl⟩
        have hz_cube : z ∈ closedCube3 R_box := hOpenSubClosed_R (hFimg_sub_open hz_Fimg)
        obtain ⟨hτ_real, hz_rel⟩ := hPt_real z hz_cube
        have hτ_rk3 : arrRank planes (arrPtSign planes z) = 3 :=
          hRank3_of_no1 _ (hPtSign_ne1 z hz_avoid)
        have hτ_ch : arrPtSign planes z ∈ ch_of h :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hτ_real, hτ_rk3⟩, ⟨z, hz_rel, hz_Y⟩⟩
        have hz_face : z ∈ arrClosedFace planes R_box (arrPtSign planes z) :=
          (hMem_closed_iff _ hτ_real z hz_cube).mpr (hLe_refl _)
        rw [Metric.mem_ball, dist_comm] at hz_ball
        exact ⟨z, Set.mem_iUnion₂.mpr ⟨arrPtSign planes z, hτ_ch, hz_face⟩, hz_ball⟩
      · intro y hy
        rcases Set.mem_iUnion₂.mp hy with ⟨τ, hτ, hy_face⟩
        exact (hChOf_sub h τ hτ).1 hy_face

    have hFimg_eq_Cimg : F '' closedCube3 1 =
        ⋃ τ ∈ C_img, arrClosedFace planes R_box τ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hPart.2.2] at hx
        rcases hx with ⟨H, hH, hxH⟩
        have hy_Y : F x ∈ Y_of ⟨H, hH⟩ := ⟨x, hxH, rfl⟩
        rw [hY_eq_ch ⟨H, hH⟩] at hy_Y
        rcases Set.mem_iUnion₂.mp hy_Y with ⟨τ, hτ, hy_face⟩
        exact Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_biUnion.mpr
          ⟨⟨H, hH⟩, List.mem_toFinset.mpr (List.mem_attach _ _), hτ⟩, hy_face⟩
      · intro hy
        rcases Set.mem_iUnion₂.mp hy with ⟨τ, hτ, hy_face⟩
        rcases Finset.mem_biUnion.mp hτ with ⟨h, _, hτ_h⟩
        have hy_Y : y ∈ Y_of h := (hChOf_sub h τ hτ_h).1 hy_face
        rcases hy_Y with ⟨x, hx, rfl⟩
        exact ⟨x, by rw [hPart.2.2]; exact ⟨h.1, h.2, hx⟩, rfl⟩

    have hAxis_inner : ∀ (j : Fin 3) (z : R3), inner ℝ (arrAxisVec j) z = z j := by
      intro j z
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3]
    have hRelInt_openCube : ∀ (τ : ArrSign planes.length) (x y : R3),
        x ∈ arrRelInt planes R_box τ →
        y ∈ arrRelInt planes R_box τ →
        x ∈ openCube3 R_box →
        y ∈ openCube3 R_box := by
      intro τ x y hx hy hx_open j
      have hj_mem : j ∈ List.finRange 3 := List.mem_finRange j
      have h_lo_grid : (arrAxisVec j, -R_box) ∈ arrGridPlanes R_box 1 := by
        unfold arrGridPlanes
        refine List.mem_flatMap.mpr ⟨j, hj_mem, ?_⟩
        rw [show List.range (2 * 1 + 1) = [0, 1, 2] from rfl]
        simp
      have h_hi_grid : (arrAxisVec j, R_box) ∈ arrGridPlanes R_box 1 := by
        unfold arrGridPlanes
        refine List.mem_flatMap.mpr ⟨j, hj_mem, ?_⟩
        rw [show List.range (2 * 1 + 1) = [0, 1, 2] from rfl]
        simp
        right; right; ring
      obtain ⟨idx_lo, hlo_lt, hlo_eq⟩ := List.mem_iff_getElem.mp (List.mem_append_left _ h_lo_grid)
      obtain ⟨idx_hi, hhi_lt, hhi_eq⟩ := List.mem_iff_getElem.mp (List.mem_append_left _ h_hi_grid)
      let i_lo : Fin planes.length := ⟨idx_lo, hlo_lt⟩
      let i_hi : Fin planes.length := ⟨idx_hi, hhi_lt⟩
      have hx_abs := abs_lt.mp (hx_open j)
      have hSign_eq_lo : arrPtSign planes x i_lo = arrPtSign planes y i_lo := by
        rw [hx.2, hy.2]
      have hSign_eq_hi : arrPtSign planes x i_hi = arrPtSign planes y i_hi := by
        rw [hx.2, hy.2]
      have hx_lo_2 : arrPtSign planes x i_lo = 2 := by
        dsimp [arrPtSign]
        have hp : planes[i_lo.val]'i_lo.isLt = (arrAxisVec j, -R_box) := hlo_eq
        rw [hp]; dsimp only
        rw [hAxis_inner]
        rw [if_neg (by linarith), if_neg (by linarith)]
      have hx_hi_0 : arrPtSign planes x i_hi = 0 := by
        dsimp [arrPtSign]
        have hp : planes[i_hi.val]'i_hi.isLt = (arrAxisVec j, R_box) := hhi_eq
        rw [hp]; dsimp only
        rw [hAxis_inner]
        exact if_pos hx_abs.2
      rw [hx_lo_2] at hSign_eq_lo
      rw [hx_hi_0] at hSign_eq_hi
      have hy_gt : -R_box < y j := by
        have hsym := hSign_eq_lo.symm
        dsimp [arrPtSign] at hsym
        have hp : planes[i_lo.val]'i_lo.isLt = (arrAxisVec j, -R_box) := hlo_eq
        rw [hp] at hsym; dsimp only at hsym
        rw [hAxis_inner] at hsym
        split_ifs at hsym with h1 h2
        · contradiction
        · contradiction
        · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have hy_lt : y j < R_box := by
        have hsym := hSign_eq_hi.symm
        dsimp [arrPtSign] at hsym
        have hp : planes[i_hi.val]'i_hi.isLt = (arrAxisVec j, R_box) := hhi_eq
        rw [hp] at hsym; dsimp only at hsym
        rw [hAxis_inner] at hsym
        split_ifs at hsym with h1 h2
        · exact h1
        · contradiction
        · contradiction
      exact abs_lt.mpr ⟨hy_gt, hy_lt⟩

    let bdryC : Set R3 := closedCube3 1 \ openCube3 1
    have hCompact_bdryC : IsCompact bdryC := hCompactCube1.diff (hOpenCube 1)
    have hNe_bdryC : bdryC.Nonempty := by
      refine ⟨BraidClosure.mkR3 1 0 0, ⟨fun i => ?_, fun h => ?_⟩⟩
      · fin_cases i <;> simp [BraidClosure.mkR3]
      · have h0 := h 0; simp [BraidClosure.mkR3] at h0
    have hCompact_Fbdry : IsCompact (F '' bdryC) :=
      hCompact_bdryC.image_of_continuousOn (hContF.mono Set.diff_subset)
    obtain ⟨w_min, hw_min_mem, hMin_bdry⟩ :=
      hCompact_Fbdry.exists_isMinOn (hNe_bdryC.image F) (continuous_const.dist continuous_id).continuousOn
    have hMin_bdry' : ∀ w ∈ F '' bdryC, dist (F 0) w_min ≤ dist (F 0) w :=
      isMinOn_iff.mp hMin_bdry
    have hF0_ne_wmin : F 0 ≠ w_min := by
      rcases hw_min_mem with ⟨x_b, ⟨hxb_c, hxb_no⟩, rfl⟩
      intro hEq
      have hx0 : 0 = x_b := hInjF h0_in_cube1 hxb_c hEq
      exact hxb_no (hx0 ▸ fun _ => by simp)
    let d_bdry : ℝ := dist (F 0) w_min
    have hd_bdry_pos : 0 < d_bdry := dist_pos.mpr hF0_ne_wmin
    let ε : ℝ := min (d_bdry / 2) (R_box / 4)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    let B : Set R3 := Metric.ball (F 0) ε

    have hB_sub_open : B ⊆ openCube3 R_box := by
      intro y hy j
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hF0_half : |(F 0) j| < R_box / 2 := hFimg_sub_half ⟨0, h0_in_cube1, rfl⟩ j
      have hdiff : |y j - (F 0) j| ≤ ‖y - F 0‖ := hCoord_le_norm (y - F 0) j
      have hy_eps : ‖y - F 0‖ < R_box / 4 := lt_of_lt_of_le hy (min_le_right _ _)
      calc |y j| = |(y j - (F 0) j) + (F 0) j| := by ring_nf
        _ ≤ |y j - (F 0) j| + |(F 0) j| := abs_add_le _ _
        _ < R_box := by linarith

    have hDisj_B_bdry : Disjoint B (F '' bdryC) := by
      rw [Set.disjoint_left]
      intro y hy hy_bdry
      rw [Metric.mem_ball, dist_comm] at hy
      have h1 : d_bdry ≤ dist (F 0) y := hMin_bdry' y hy_bdry
      have h2 : dist (F 0) y < d_bdry / 2 := lt_of_lt_of_le hy (min_le_left _ _)
      linarith

    have hWallCross : ∀ (τ₂ : ArrSign planes.length),
        τ₂ ∈ arrRealizable planes R_box →
        arrRank planes τ₂ = 2 →
        (arrRelInt planes R_box τ₂ ∩ B).Nonempty →
        ∀ τ_in ∈ C_img, arrSignLe τ₂ τ_in →
        ∀ τ_out ∈ ch_all, arrSignLe τ₂ τ_out →
        τ_out ∈ C_img := by
      intro τ₂ hτ₂_real hτ₂_rk2 ⟨y₂, hy₂_rel, hy₂_B⟩ τ_in hτ_in hLe_in τ_out hτ_out hLe_out
      by_cases hEq_io : τ_out = τ_in
      · rwa [hEq_io]
      have hBary_open : arrBary planes R_box τ₂ ∈ openCube3 R_box :=
        hRelInt_openCube τ₂ y₂ _ hy₂_rel (hBary_props τ₂ hτ₂_real).2.2.1 (hB_sub_open hy₂_B)
      have hCard_two : (ch_all.filter (fun τ₃ => arrSignLe τ₂ τ₃)).card = 2 := by
        have hFiltEq : ch_all.filter (fun τ₃ => arrSignLe τ₂ τ₃) =
            @Finset.filter _ (fun τ₃ : ArrSign planes.length => arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
              (Classical.decPred _) (arrRealizable planes R_box) := by
          ext τ₃; simp only [ch_all, Finset.mem_filter]; tauto
        rw [hFiltEq]
        exact hCard23 τ₂ hτ₂_real hτ₂_rk2 hBary_open

      let W₂ : Submodule ℝ R3 := arrDirSubmod planes τ₂
      have hfin_orth : Module.finrank ℝ ↥W₂ᗮ = 1 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal W₂
        rw [finrank_euclideanSpace_fin] at hsum
        change arrRank planes τ₂ + Module.finrank ℝ ↥W₂ᗮ = 3 at hsum
        omega
      obtain ⟨v_orth, hv_ne0, hv_span⟩ := finrank_eq_one_iff'.mp hfin_orth
      let n₀ : R3 := v_orth.1
      have hn₀_ne0 : n₀ ≠ 0 := fun h0 => hv_ne0 (Subtype.ext h0)
      have hCol_n₀ : ∀ i : Fin planes.length, τ₂ i = 1 →
          ∃ c : ℝ, c ≠ 0 ∧ c • n₀ = (planes[i.val]'i.isLt).1 := by
        intro i hi
        have hmem_orth : (planes[i.val]'i.isLt).1 ∈ W₂ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          rw [real_inner_comm]
          exact hu i hi
        obtain ⟨c, hc⟩ := hv_span ⟨(planes[i.val]'i.isLt).1, hmem_orth⟩
        have hc_val : c • n₀ = (planes[i.val]'i.isLt).1 := congrArg Subtype.val hc
        have hp_ne0 : (planes[i.val]'i.isLt).1 ≠ 0 :=
          hPlanes_nz _ (List.getElem_mem i.isLt)
        refine ⟨c, fun hc0 => hp_ne0 ?_, hc_val⟩
        rw [← hc_val, hc0, zero_smul]
      have hEx_i1 : ∃ i₀ : Fin planes.length, τ₂ i₀ = 1 := by
        by_contra hall
        push_neg at hall
        have hrk3 := hRank3_of_no1 τ₂ hall
        omega

      obtain ⟨ε_loc, hε_loc_pos, hLoc_le, hLoc_dir⟩ := hLoc_ball τ₂ hτ₂_real y₂ hy₂_rel
      obtain ⟨r_B, hr_B_pos, hBall_rB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y₂ hy₂_B
      let r₀ : ℝ := min ε_loc r_B
      have hr₀_pos : 0 < r₀ := lt_min hε_loc_pos hr_B_pos

      have hDirSign : ∀ n_d : R3, (n_d = n₀ ∨ n_d = -n₀) →
          let s₀ : ℝ := r₀ / (2 * ‖n_d‖)
          let τ_p := arrPtSign planes (y₂ + s₀ • n_d)
          let τ_m := arrPtSign planes (y₂ - s₀ • n_d)
          τ_p ∈ ch_all ∧ arrSignLe τ₂ τ_p ∧
          τ_m ∈ ch_all ∧ arrSignLe τ₂ τ_m ∧
          τ_p ≠ τ_m ∧
          (∀ w : R3, ‖w‖ < r₀ →
            (0 < inner ℝ n_d w → y₂ + w ∈ arrRelInt planes R_box τ_p) ∧
            (inner ℝ n_d w < 0 → y₂ + w ∈ arrRelInt planes R_box τ_m) ∧
            (inner ℝ n_d w = 0 → y₂ + w ∈ arrRelInt planes R_box τ₂)) := by
        intro n_d hnd_choice
        have hnd_ne0 : n_d ≠ 0 := by
          rcases hnd_choice with rfl | rfl
          · exact hn₀_ne0
          · exact neg_ne_zero.mpr hn₀_ne0
        have hnd_norm : 0 < ‖n_d‖ := norm_pos_iff.mpr hnd_ne0
        have hCol_nd : ∀ i : Fin planes.length, τ₂ i = 1 →
            ∃ c : ℝ, c ≠ 0 ∧ c • n_d = (planes[i.val]'i.isLt).1 := by
          intro i hi
          obtain ⟨c, hc0, hc⟩ := hCol_n₀ i hi
          rcases hnd_choice with rfl | rfl
          · exact ⟨c, hc0, hc⟩
          · exact ⟨-c, neg_ne_zero.mpr hc0, by rw [smul_neg, neg_smul, neg_neg, hc]⟩
        let s₀ : ℝ := r₀ / (2 * ‖n_d‖)
        have hs₀_pos : 0 < s₀ := div_pos hr₀_pos (by linarith)
        have hs₀_norm : ‖s₀ • n_d‖ < r₀ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
          dsimp [s₀]
          have hne : ‖n_d‖ ≠ 0 := ne_of_gt hnd_norm
          have : r₀ / (2 * ‖n_d‖) * ‖n_d‖ = r₀ / 2 := by field_simp [hne]
          linarith
        have hMem_cube_of_norm : ∀ w : R3, ‖w‖ < r₀ →
            y₂ + w ∈ Metric.ball y₂ ε_loc ∩ closedCube3 R_box := by
          intro w hw
          have hw_ε : y₂ + w ∈ Metric.ball y₂ ε_loc := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact lt_of_lt_of_le hw (min_le_left _ _)
          have hw_B : y₂ + w ∈ B := hBall_rB (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact lt_of_lt_of_le hw (min_le_right _ _))
          exact ⟨hw_ε, hOpenSubClosed_R (hB_sub_open hw_B)⟩

        have hSignAt : ∀ w : R3, ‖w‖ < r₀ → ∀ i : Fin planes.length,
            (τ₂ i ≠ 1 → arrPtSign planes (y₂ + w) i = τ₂ i) ∧
            (τ₂ i = 1 →
              inner ℝ (planes[i.val]'i.isLt).1 y₂ = (planes[i.val]'i.isLt).2) := by
          intro w hw i
          have hle := hLoc_le (y₂ + w) (hMem_cube_of_norm w hw) i
          refine ⟨fun hne1 => (hle.resolve_right hne1).symm, fun heq1 => ?_⟩
          rw [← hy₂_rel.2] at heq1
          dsimp [arrPtSign] at heq1
          split_ifs at heq1 with h1 h2
          · contradiction
          · exact h2
          · contradiction

        have hPosEq : ∀ w : R3, ‖w‖ < r₀ → 0 < inner ℝ n_d w →
            arrPtSign planes (y₂ + w) = arrPtSign planes (y₂ + s₀ • n_d) := by
          intro w hw hpos
          ext i
          by_cases hi1 : τ₂ i = 1
          · have hy2_eq := (hSignAt w hw i).2 hi1
            obtain ⟨c, hc0, hc_eq⟩ := hCol_nd i hi1
            have h_eval : ∀ u : R3,
                inner ℝ (planes[i.val]'i.isLt).1 (y₂ + u) =
                  (planes[i.val]'i.isLt).2 + c * inner ℝ n_d u := by
              intro u
              rw [inner_add_right, hy2_eq, ← hc_eq, real_inner_smul_left]
            have hnd_pos : 0 < inner ℝ n_d (s₀ • n_d) := by
              rw [inner_smul_right, hInner_self_norm_sq]
              exact mul_pos hs₀_pos (sq_pos_of_pos hnd_norm)
            dsimp [arrPtSign]
            rw [h_eval w, h_eval (s₀ • n_d)]
            rcases lt_or_gt_of_ne hc0 with hcn | hcp
            · have h1 : c * inner ℝ n_d w < 0 := mul_neg_of_neg_of_pos hcn hpos
              have h2 : c * inner ℝ n_d (s₀ • n_d) < 0 := mul_neg_of_neg_of_pos hcn hnd_pos
              rw [if_pos (by linarith), if_pos (by linarith)]
            · have h1 : 0 < c * inner ℝ n_d w := mul_pos hcp hpos
              have h2 : 0 < c * inner ℝ n_d (s₀ • n_d) := mul_pos hcp hnd_pos
              rw [if_neg (by linarith), if_neg (by linarith),
                  if_neg (by linarith), if_neg (by linarith)]
          · rw [(hSignAt w hw i).1 hi1, (hSignAt (s₀ • n_d) hs₀_norm i).1 hi1]

        have hNegEq : ∀ w : R3, ‖w‖ < r₀ → inner ℝ n_d w < 0 →
            arrPtSign planes (y₂ + w) = arrPtSign planes (y₂ - s₀ • n_d) := by
          intro w hw hneg
          have hns₀_norm : ‖-(s₀ • n_d)‖ < r₀ := by rwa [norm_neg]
          have hsub_eq : y₂ - s₀ • n_d = y₂ + -(s₀ • n_d) := sub_eq_add_neg _ _
          rw [hsub_eq]
          ext i
          by_cases hi1 : τ₂ i = 1
          · have hy2_eq := (hSignAt w hw i).2 hi1
            obtain ⟨c, hc0, hc_eq⟩ := hCol_nd i hi1
            have h_eval : ∀ u : R3,
                inner ℝ (planes[i.val]'i.isLt).1 (y₂ + u) =
                  (planes[i.val]'i.isLt).2 + c * inner ℝ n_d u := by
              intro u
              rw [inner_add_right, hy2_eq, ← hc_eq, real_inner_smul_left]
            have hnd_neg : inner ℝ n_d (-(s₀ • n_d)) < 0 := by
              rw [inner_neg_right, inner_smul_right, hInner_self_norm_sq]
              have : 0 < s₀ * ‖n_d‖ ^ 2 := mul_pos hs₀_pos (sq_pos_of_pos hnd_norm)
              linarith
            dsimp [arrPtSign]
            rw [h_eval w, h_eval (-(s₀ • n_d))]
            rcases lt_or_gt_of_ne hc0 with hcn | hcp
            · have h1 : 0 < c * inner ℝ n_d w := mul_pos_of_neg_of_neg hcn hneg
              have h2 : 0 < c * inner ℝ n_d (-(s₀ • n_d)) := mul_pos_of_neg_of_neg hcn hnd_neg
              rw [if_neg (by linarith), if_neg (by linarith),
                  if_neg (by linarith), if_neg (by linarith)]
            · have h1 : c * inner ℝ n_d w < 0 := mul_neg_of_pos_of_neg hcp hneg
              have h2 : c * inner ℝ n_d (-(s₀ • n_d)) < 0 := mul_neg_of_pos_of_neg hcp hnd_neg
              rw [if_pos (by linarith), if_pos (by linarith)]
          · rw [(hSignAt w hw i).1 hi1, (hSignAt (-(s₀ • n_d)) hns₀_norm i).1 hi1]

        have hNo1_pm : (∀ i, arrPtSign planes (y₂ + s₀ • n_d) i ≠ 1) ∧
            (∀ i, arrPtSign planes (y₂ - s₀ • n_d) i ≠ 1) := by
          have hns₀_norm : ‖-(s₀ • n_d)‖ < r₀ := by rwa [norm_neg]
          constructor
          · intro i
            by_cases hi1 : τ₂ i = 1
            · have hy2_eq := (hSignAt _ hs₀_norm i).2 hi1
              obtain ⟨c, hc0, hc_eq⟩ := hCol_nd i hi1
              have hne : inner ℝ (planes[i.val]'i.isLt).1 (y₂ + s₀ • n_d) ≠
                  (planes[i.val]'i.isLt).2 := by
                rw [inner_add_right, hy2_eq, ← hc_eq, real_inner_smul_left, inner_smul_right,
                  hInner_self_norm_sq]
                intro hEq
                have hmul0 : c * (s₀ * ‖n_d‖ ^ 2) = 0 := by linarith
                exact (mul_eq_zero.mp hmul0).elim hc0
                  (ne_of_gt (mul_pos hs₀_pos (sq_pos_of_pos hnd_norm)))
              dsimp [arrPtSign]
              split_ifs <;> decide
            · rw [(hSignAt _ hs₀_norm i).1 hi1]; exact hi1
          · intro i
            rw [show y₂ - s₀ • n_d = y₂ + -(s₀ • n_d) from sub_eq_add_neg _ _]
            by_cases hi1 : τ₂ i = 1
            · have hy2_eq := (hSignAt _ hns₀_norm i).2 hi1
              obtain ⟨c, hc0, hc_eq⟩ := hCol_nd i hi1
              have hne : inner ℝ (planes[i.val]'i.isLt).1 (y₂ + -(s₀ • n_d)) ≠
                  (planes[i.val]'i.isLt).2 := by
                rw [inner_add_right, hy2_eq, ← hc_eq, real_inner_smul_left, inner_neg_right,
                  inner_smul_right, hInner_self_norm_sq]
                intro hEq
                have hmul0 : c * (s₀ * ‖n_d‖ ^ 2) = 0 := by linarith
                exact (mul_eq_zero.mp hmul0).elim hc0
                  (ne_of_gt (mul_pos hs₀_pos (sq_pos_of_pos hnd_norm)))
              dsimp [arrPtSign]
              split_ifs <;> decide
            · rw [(hSignAt _ hns₀_norm i).1 hi1]; exact hi1

        have hp_mem := hMem_cube_of_norm (s₀ • n_d) hs₀_norm
        have hm_mem : y₂ - s₀ • n_d ∈ Metric.ball y₂ ε_loc ∩ closedCube3 R_box := by
          rw [sub_eq_add_neg]
          exact hMem_cube_of_norm (-(s₀ • n_d)) (by rwa [norm_neg])
        have hp_all : arrPtSign planes (y₂ + s₀ • n_d) ∈ ch_all :=
          Finset.mem_filter.mpr ⟨(hPt_real _ hp_mem.2).1, hRank3_of_no1 _ hNo1_pm.1⟩
        have hm_all : arrPtSign planes (y₂ - s₀ • n_d) ∈ ch_all :=
          Finset.mem_filter.mpr ⟨(hPt_real _ hm_mem.2).1, hRank3_of_no1 _ hNo1_pm.2⟩
        have hne_pm : arrPtSign planes (y₂ + s₀ • n_d) ≠ arrPtSign planes (y₂ - s₀ • n_d) := by
          obtain ⟨i₀, hi₀⟩ := hEx_i1
          intro hEq_pm
          have hEq_i0 := congrFun hEq_pm i₀
          have hy2_eq := (hSignAt _ hs₀_norm i₀).2 hi₀
          obtain ⟨c, hc0, hc_eq⟩ := hCol_nd i₀ hi₀
          have hpos_prod : 0 < s₀ * ‖n_d‖ ^ 2 := mul_pos hs₀_pos (sq_pos_of_pos hnd_norm)
          have h1 : inner ℝ (planes[i₀.val]'i₀.isLt).1 (y₂ + s₀ • n_d) =
              (planes[i₀.val]'i₀.isLt).2 + c * (s₀ * ‖n_d‖ ^ 2) := by
            rw [inner_add_right, hy2_eq, ← hc_eq, real_inner_smul_left, inner_smul_right,
              hInner_self_norm_sq]
          have h2 : inner ℝ (planes[i₀.val]'i₀.isLt).1 (y₂ - s₀ • n_d) =
              (planes[i₀.val]'i₀.isLt).2 - c * (s₀ * ‖n_d‖ ^ 2) := by
            rw [sub_eq_add_neg, inner_add_right, hy2_eq, ← hc_eq, real_inner_smul_left,
              inner_neg_right, inner_smul_right, hInner_self_norm_sq]
            ring
          dsimp [arrPtSign] at hEq_i0
          rw [h1, h2] at hEq_i0
          rcases lt_or_gt_of_ne hc0 with hcn | hcp
          · have hm_neg : c * (s₀ * ‖n_d‖ ^ 2) < 0 := mul_neg_of_neg_of_pos hcn hpos_prod
            rw [if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)] at hEq_i0
            contradiction
          · have hm_pos : 0 < c * (s₀ * ‖n_d‖ ^ 2) := mul_pos hcp hpos_prod
            rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)] at hEq_i0
            contradiction

        refine ⟨hp_all, hLoc_le _ hp_mem, hm_all, hLoc_le _ hm_mem, hne_pm, ?_⟩
        intro w hw
        refine ⟨fun hpos => ⟨(hMem_cube_of_norm w hw).2, hPosEq w hw hpos⟩,
                fun hneg => ⟨(hMem_cube_of_norm w hw).2, hNegEq w hw hneg⟩,
                fun hzero => ?_⟩
        apply hLoc_dir w _ (lt_of_lt_of_le hw (min_le_left _ _))
        intro i hi
        obtain ⟨c, _, hc_eq⟩ := hCol_nd i hi
        rw [← hc_eq, real_inner_smul_left, hzero, mul_zero]

      obtain ⟨hp0_all, hp0_le, hm0_all, hm0_le, hne0_pm, _⟩ := hDirSign n₀ (Or.inl rfl)
      let τ_p0 := arrPtSign planes (y₂ + (r₀ / (2 * ‖n₀‖)) • n₀)
      let τ_m0 := arrPtSign planes (y₂ - (r₀ / (2 * ‖n₀‖)) • n₀)
      have hPair_eq : ch_all.filter (fun τ₃ => arrSignLe τ₂ τ₃) = {τ_p0, τ_m0} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro τ hτ
          rcases Finset.mem_insert.mp hτ with rfl | hτ'
          · exact Finset.mem_filter.mpr ⟨hp0_all, hp0_le⟩
          · rw [Finset.mem_singleton.mp hτ']
            exact Finset.mem_filter.mpr ⟨hm0_all, hm0_le⟩
        · rw [hCard_two, Finset.card_pair hne0_pm]
      have h_in_pair : τ_in ∈ ({τ_p0, τ_m0} : Finset _) := by
        rw [← hPair_eq]; exact Finset.mem_filter.mpr ⟨hCimg_sub hτ_in, hLe_in⟩
      have h_out_pair : τ_out ∈ ({τ_p0, τ_m0} : Finset _) := by
        rw [← hPair_eq]; exact Finset.mem_filter.mpr ⟨hτ_out, hLe_out⟩

      let n_dir : R3 := if τ_in = τ_p0 then n₀ else -n₀
      have hndir_choice : n_dir = n₀ ∨ n_dir = -n₀ := by
        dsimp [n_dir]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hndir_ne0 : n_dir ≠ 0 := by
        rcases hndir_choice with hnd_eq | hnd_eq <;> rw [hnd_eq]
        · exact hn₀_ne0
        · exact neg_ne_zero.mpr hn₀_ne0
      have hndir_norm : 0 < ‖n_dir‖ := norm_pos_iff.mpr hndir_ne0
      obtain ⟨_, _, _, _, _, hDirW⟩ := hDirSign n_dir hndir_choice
      let s_d : ℝ := r₀ / (2 * ‖n_dir‖)
      have hs_d_pos : 0 < s_d := div_pos hr₀_pos (by linarith)

      have hSign_ndir : arrPtSign planes (y₂ + s_d • n_dir) = τ_in ∧
          arrPtSign planes (y₂ - s_d • n_dir) = τ_out := by
        by_cases h_in_p : τ_in = τ_p0
        · have hnd_eq : n_dir = n₀ := if_pos h_in_p
          have hsd_eq : s_d = r₀ / (2 * ‖n₀‖) := by dsimp [s_d]; rw [hnd_eq]
          have hout_m : τ_out = τ_m0 := by
            rcases Finset.mem_insert.mp h_out_pair with rfl | hout'
            · exact False.elim (hEq_io h_in_p.symm)
            · exact Finset.mem_singleton.mp hout'
          rw [hnd_eq, hsd_eq, h_in_p, hout_m]
          exact ⟨rfl, rfl⟩
        · have hin_m : τ_in = τ_m0 := by
            rcases Finset.mem_insert.mp h_in_pair with hin' | hin'
            · exact False.elim (h_in_p hin')
            · exact Finset.mem_singleton.mp hin'
          have hout_p : τ_out = τ_p0 := by
            rcases Finset.mem_insert.mp h_out_pair with hout' | hout'
            · exact hout'
            · exfalso; apply hEq_io; rw [Finset.mem_singleton.mp hout', hin_m]
          have hnd_eq : n_dir = -n₀ := if_neg h_in_p
          have hsd_eq : s_d = r₀ / (2 * ‖n₀‖) := by dsimp [s_d]; rw [hnd_eq, norm_neg]
          rw [hnd_eq, hsd_eq, hin_m, hout_p, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
          exact ⟨rfl, rfl⟩

      rcases Finset.mem_biUnion.mp hτ_in with ⟨h₁, _, hτ_in_h1⟩
      obtain ⟨hEq_A1, hLeft1, hRight1, he1_fwd, he1_symm, hInj_lin1, hInj_inv1⟩ := hCellProps h₁
      obtain ⟨hFace_in_sub, hRel_in_int⟩ := hChOf_sub h₁ τ_in hτ_in_h1
      have hτ_in_real : τ_in ∈ arrRealizable planes R_box :=
        (Finset.mem_filter.mp (hCimg_sub hτ_in)).1
      have hy₂_face2 : y₂ ∈ arrClosedFace planes R_box τ₂ :=
        (hMem_closed_iff τ₂ hτ₂_real y₂ hy₂_rel.1).mpr (by rw [hy₂_rel.2]; exact hLe_refl _)
      have hy₂_Y1 : y₂ ∈ Y_of h₁ :=
        hFace_in_sub ((hSub_closed_iff τ₂ hτ₂_real τ_in hτ_in_real).mpr hLe_in hy₂_face2)
      let x₂ : R3 := A_inv_of h₁ y₂
      have hx₂_H1 : x₂ ∈ polyCellSet h₁.1 := by
        rw [(hY_props h₁).2.1] at hy₂_Y1
        simpa [he1_symm, x₂] using hy₂_Y1
      have hx₂_cube1 : x₂ ∈ closedCube3 1 := by
        rw [hPart.2.2]; exact ⟨h₁.1, h₁.2, hx₂_H1⟩
      have hFx₂ : F x₂ = y₂ := by
        rw [hEq_A1 hx₂_H1]; exact hRight1 y₂
      have hx₂_open1 : x₂ ∈ openCube3 1 := by
        by_contra hx₂_not_open
        have hmem_bdry : y₂ ∈ F '' bdryC := ⟨x₂, ⟨hx₂_cube1, hx₂_not_open⟩, hFx₂⟩
        exact Set.disjoint_left.mp hDisj_B_bdry hy₂_B hmem_bdry

      by_cases hx₂_int : x₂ ∈ interior (polyCellSet h₁.1)
      · have hy₂_intY1 : y₂ ∈ interior (Y_of h₁) := by
          rw [(hY_props h₁).2.1, ← (e_of h₁).symm.preimage_interior]
          change (e_of h₁).symm y₂ ∈ interior (polyCellSet h₁.1)
          rwa [he1_symm]
        obtain ⟨r₁, hr₁_pos, hBall_Y1⟩ := Metric.isOpen_iff.mp isOpen_interior y₂ hy₂_intY1
        let s : ℝ := min (s_d / 2) (r₁ / (2 * ‖n_dir‖))
        have hs_pos : 0 < s := lt_min (by linarith) (div_pos hr₁_pos (by linarith))
        let w : R3 := -(s • n_dir)
        have hw_norm_r0 : ‖w‖ < r₀ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hs_le : s ≤ s_d / 2 := min_le_left _ _
          have h1 : s * ‖n_dir‖ ≤ (s_d / 2) * ‖n_dir‖ :=
            mul_le_mul_of_nonneg_right hs_le (le_of_lt hndir_norm)
          have h2 : s_d * ‖n_dir‖ = r₀ / 2 := by
            dsimp [s_d]; field_simp [ne_of_gt hndir_norm]
          linarith
        have hw_Y1 : y₂ + w ∈ Y_of h₁ := interior_subset (hBall_Y1 (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hs_le : s ≤ r₁ / (2 * ‖n_dir‖) := min_le_right _ _
          have h1 : s * ‖n_dir‖ ≤ (r₁ / (2 * ‖n_dir‖)) * ‖n_dir‖ :=
            mul_le_mul_of_nonneg_right hs_le (le_of_lt hndir_norm)
          have h2 : (r₁ / (2 * ‖n_dir‖)) * ‖n_dir‖ = r₁ / 2 := by
            field_simp [ne_of_gt hndir_norm]
          linarith))
        have hw_neg : inner ℝ n_dir w < 0 := by
          dsimp [w]
          rw [inner_neg_right, inner_smul_right, hInner_self_norm_sq]
          have : 0 < s * ‖n_dir‖ ^ 2 := mul_pos hs_pos (sq_pos_of_pos hndir_norm)
          linarith
        have hw_rel : y₂ + w ∈ arrRelInt planes R_box τ_out := by
          rw [← hSign_ndir.2]
          exact (hDirW w hw_norm_r0).2.1 hw_neg
        have hτ_out_h1 : τ_out ∈ ch_of h₁ :=
          Finset.mem_filter.mpr ⟨hτ_out, ⟨y₂ + w, hw_rel, hw_Y1⟩⟩
        exact Finset.mem_biUnion.mpr ⟨h₁, List.mem_toFinset.mpr (List.mem_attach _ _), hτ_out_h1⟩

      · let d : R3 := (A_inv_of h₁).linear n_dir
        have hd_ne0 : d ≠ 0 := fun hd0 => hndir_ne0 (hInj_inv1 (by
          change d = (A_inv_of h₁).linear 0; rw [hd0, map_zero]))
        have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne0
        have hA1_d : (A_of h₁).linear d = n_dir := by
          have h1 := hRight1 (y₂ + n_dir)
          have h0 := hRight1 y₂
          have hdiff : A_inv_of h₁ (y₂ + n_dir) = x₂ + d := by
            dsimp only [x₂, d]
            rw [hAff_decomp (A_inv_of h₁) (y₂ + n_dir), hAff_decomp (A_inv_of h₁) y₂, map_add]
            abel
          rw [hdiff, hAff_decomp (A_of h₁) (x₂ + d), map_add] at h1
          rw [hAff_decomp (A_of h₁) x₂] at h0
          calc (A_of h₁).linear d
              = ((A_of h₁).linear x₂ + (A_of h₁).linear d + A_of h₁ 0) -
                ((A_of h₁).linear x₂ + A_of h₁ 0) := by abel
            _ = (y₂ + n_dir) - y₂ := by rw [h1, h0]
            _ = n_dir := add_sub_cancel_left _ _

        let s₁ : ℝ := s_d / 2
        have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith
        have hx_plus_int : x₂ + s₁ • d ∈ interior (polyCellSet h₁.1) := by
          have hw1_norm : ‖s₁ • n_dir‖ < r₀ := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs₁_pos)]
            dsimp [s₁, s_d]
            have : r₀ / (2 * ‖n_dir‖) / 2 * ‖n_dir‖ = r₀ / 4 := by
              field_simp [ne_of_gt hndir_norm]; ring
            linarith
          have hw1_pos : 0 < inner ℝ n_dir (s₁ • n_dir) := by
            rw [inner_smul_right, hInner_self_norm_sq]
            exact mul_pos hs₁_pos (sq_pos_of_pos hndir_norm)
          have hy_in_rel : y₂ + s₁ • n_dir ∈ arrRelInt planes R_box τ_in := by
            rw [← hSign_ndir.1]
            exact (hDirW (s₁ • n_dir) hw1_norm).1 hw1_pos
          have hy_intY1 : y₂ + s₁ • n_dir ∈ interior (Y_of h₁) := hRel_in_int hy_in_rel
          rw [(hY_props h₁).2.1, ← (e_of h₁).symm.preimage_interior] at hy_intY1
          change (e_of h₁).symm (y₂ + s₁ • n_dir) ∈ interior (polyCellSet h₁.1) at hy_intY1
          rw [he1_symm] at hy_intY1
          have hInv_eq : A_inv_of h₁ (y₂ + s₁ • n_dir) = x₂ + s₁ • d := by
            rw [hAff_decomp (A_inv_of h₁) (y₂ + s₁ • n_dir), map_add, map_smul]
            dsimp [x₂, d]
            rw [hAff_decomp (A_inv_of h₁) y₂]; abel
          rwa [← hInv_eq]

        have hx_minus_out : ∀ s : ℝ, 0 < s → x₂ - s • d ∉ polyCellSet h₁.1 := by
          intro s hs hmem_H1
          have hsum_pos : 0 < s + s₁ := by linarith
          let a : ℝ := s / (s + s₁)
          let b : ℝ := s₁ / (s + s₁)
          have ha_pos : 0 < a := div_pos hs hsum_pos
          have hb_nn : 0 ≤ b := div_nonneg (le_of_lt hs₁_pos) (le_of_lt hsum_pos)
          have hab : a + b = 1 := by
            dsimp [a, b]; rw [← add_div, div_self (ne_of_gt hsum_pos)]
          have hcomb : a • (x₂ + s₁ • d) + b • (x₂ - s • d) = x₂ := by
            rw [smul_add, smul_sub, smul_smul, smul_smul]
            have hzero_c : a * s₁ - b * s = 0 := by
              dsimp [a, b]; field_simp [ne_of_gt hsum_pos]; ring
            calc a • x₂ + (a * s₁) • d + (b • x₂ - (b * s) • d)
                = (a + b) • x₂ + (a * s₁ - b * s) • d := by rw [add_smul, sub_smul]; abel
              _ = x₂ := by rw [hab, hzero_c, one_smul, zero_smul, add_zero]
          have hx2_in : x₂ ∈ interior (polyCellSet h₁.1) := by
            rw [← hcomb]
            exact (hConv_cell h₁.1).combo_interior_closure_mem_interior
              hx_plus_int (subset_closure hmem_H1) ha_pos hb_nn hab
          exact hx₂_int hx2_in

        obtain ⟨r_c, hr_c_pos, hBall_c⟩ := Metric.isOpen_iff.mp (hOpenCube 1) x₂ hx₂_open1
        let cells_miss : List {H // H ∈ cells} :=
          cells.attach.filter (fun h => decide (x₂ ∉ polyCellSet h.1))
        let U_near : Set R3 :=
          Metric.ball x₂ r_c \ (⋃ h ∈ cells_miss.toFinset, polyCellSet h.1)
        have hOpen_Unear : IsOpen U_near :=
          Metric.isOpen_ball.sdiff
            (cells_miss.toFinset.finite_toSet.isClosed_biUnion fun h _ => hClosed_cell h.1)
        have hx₂_Unear : x₂ ∈ U_near := by
          refine ⟨Metric.mem_ball_self hr_c_pos, ?_⟩
          intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨h, hh_fin, hx₂_h⟩
          have hh_miss := List.mem_filter.mp (List.mem_toFinset.mp hh_fin)
          exact (of_decide_eq_true hh_miss.2) hx₂_h
        obtain ⟨r_near, hr_near_pos, hBall_near⟩ :=
          Metric.isOpen_iff.mp hOpen_Unear x₂ hx₂_Unear
        let s_ray : ℝ := r_near / (2 * ‖d‖)
        have hs_ray_pos : 0 < s_ray := div_pos hr_near_pos (by linarith)
        have hpt_Unear : x₂ - s_ray • d ∈ U_near := hBall_near (by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs_ray_pos)]
          dsimp [s_ray]
          have : r_near / (2 * ‖d‖) * ‖d‖ = r_near / 2 := by field_simp [ne_of_gt hd_norm]
          linarith)
        have hpt_cube1 : x₂ - s_ray • d ∈ closedCube3 1 :=
          fun j => le_of_lt (hBall_c hpt_Unear.1 j)
        rw [hPart.2.2] at hpt_cube1
        rcases hpt_cube1 with ⟨H₂, hH₂, hpt_H₂⟩
        let h₂ : {H // H ∈ cells} := ⟨H₂, hH₂⟩
        have hx₂_H₂ : x₂ ∈ polyCellSet h₂.1 := by
          by_contra hnot_H₂
          have hh₂_miss : h₂ ∈ cells_miss :=
            List.mem_filter.mpr ⟨List.mem_attach _ _, decide_eq_true hnot_H₂⟩
          exact hpt_Unear.2 (Set.mem_iUnion₂.mpr ⟨h₂, List.mem_toFinset.mpr hh₂_miss, hpt_H₂⟩)

        obtain ⟨hEq_A2, _, _, _, _, hInj_lin2, _⟩ := hCellProps h₂
        let v₂ : R3 := (A_of h₂).linear d
        have hv₂_ne0 : v₂ ≠ 0 := fun hv0 => hd_ne0 (hInj_lin2 (by
          change v₂ = (A_of h₂).linear 0; rw [hv0, map_zero]))
        have hv₂_norm : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne0
        let θ : ℝ := min (1 / 2) (r₀ / (2 * (s_ray * ‖v₂‖)))
        have hθ_pos : 0 < θ :=
          lt_min (by norm_num) (div_pos hr₀_pos (mul_pos (by norm_num) (mul_pos hs_ray_pos hv₂_norm)))
        have hθ_le1 : θ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        let s : ℝ := θ * s_ray
        have hs_pos : 0 < s := mul_pos hθ_pos hs_ray_pos
        let x' : R3 := x₂ - s • d
        have hx'_H₂ : x' ∈ polyCellSet h₂.1 := by
          have hconv_eq : (1 - θ) • x₂ + θ • (x₂ - s_ray • d) = x' := by
            dsimp [x', s]
            rw [smul_sub, smul_smul]
            calc (1 - θ) • x₂ + (θ • x₂ - (θ * s_ray) • d)
                = ((1 - θ) + θ) • x₂ - (θ * s_ray) • d := by rw [add_smul]; abel
              _ = x₂ - (θ * s_ray) • d := by rw [sub_add_cancel, one_smul]
          rw [← hconv_eq]
          exact hConv_cell h₂.1 hx₂_H₂ hpt_H₂ (by linarith) (le_of_lt hθ_pos) (by ring)
        have hx'_cube1 : x' ∈ closedCube3 1 := by
          rw [hPart.2.2]; exact ⟨h₂.1, h₂.2, hx'_H₂⟩
        have hx'_not_H1 : x' ∉ polyCellSet h₁.1 := hx_minus_out s hs_pos
        have hFx' : F x' = y₂ + -(s • v₂) := by
          have hA2_x2 : A_of h₂ x₂ = y₂ := by rw [← hEq_A2 hx₂_H₂, hFx₂]
          rw [hEq_A2 hx'_H₂]
          dsimp [x']
          rw [sub_eq_add_neg, hAff_decomp (A_of h₂) (x₂ + -(s • d)), map_add, map_neg, map_smul]
          rw [hAff_decomp (A_of h₂) x₂] at hA2_x2
          dsimp [v₂]
          calc (A_of h₂).linear x₂ + -((s • (A_of h₂).linear d)) + A_of h₂ 0
              = ((A_of h₂).linear x₂ + A_of h₂ 0) + -(s • (A_of h₂).linear d) := by abel
            _ = y₂ + -(s • (A_of h₂).linear d) := by rw [hA2_x2]
        have hw_norm_r0 : ‖-(s • v₂)‖ < r₀ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hθ_le : θ ≤ r₀ / (2 * (s_ray * ‖v₂‖)) := min_le_right _ _
          have h1 : s * ‖v₂‖ ≤ (r₀ / (2 * (s_ray * ‖v₂‖))) * (s_ray * ‖v₂‖) := by
            dsimp [s]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hθ_le (le_of_lt (mul_pos hs_ray_pos hv₂_norm))
          have h2 : (r₀ / (2 * (s_ray * ‖v₂‖))) * (s_ray * ‖v₂‖) = r₀ / 2 := by
            have hne : s_ray * ‖v₂‖ ≠ 0 := ne_of_gt (mul_pos hs_ray_pos hv₂_norm)
            field_simp [hne]
          linarith

        rcases lt_trichotomy (inner ℝ n_dir (-(s • v₂))) 0 with hneg | hzero | hpos
        · have hy'_rel : F x' ∈ arrRelInt planes R_box τ_out := by
            rw [hFx', ← hSign_ndir.2]
            exact (hDirW _ hw_norm_r0).2.1 hneg
          have hy'_Y2 : F x' ∈ Y_of h₂ := ⟨x', hx'_H₂, rfl⟩
          have hτ_out_h2 : τ_out ∈ ch_of h₂ :=
            Finset.mem_filter.mpr ⟨hτ_out, ⟨F x', hy'_rel, hy'_Y2⟩⟩
          exact Finset.mem_biUnion.mpr ⟨h₂, List.mem_toFinset.mpr (List.mem_attach _ _), hτ_out_h2⟩
        · exfalso
          have hy'_rel2 : F x' ∈ arrRelInt planes R_box τ₂ := by
            rw [hFx']
            exact (hDirW _ hw_norm_r0).2.2 hzero
          have hy'_face2 : F x' ∈ arrClosedFace planes R_box τ₂ :=
            (hMem_closed_iff τ₂ hτ₂_real (F x') hy'_rel2.1).mpr
              (by rw [hy'_rel2.2]; exact hLe_refl _)
          have hy'_Y1 : F x' ∈ Y_of h₁ :=
            hFace_in_sub ((hSub_closed_iff τ₂ hτ₂_real τ_in hτ_in_real).mpr hLe_in hy'_face2)
          rcases hy'_Y1 with ⟨x₁, hx₁_H1, hFx1_eq⟩
          have hx1_cube1 : x₁ ∈ closedCube3 1 := by rw [hPart.2.2]; exact ⟨h₁.1, h₁.2, hx₁_H1⟩
          exact hx'_not_H1 ((hInjF hx'_cube1 hx1_cube1 hFx1_eq.symm) ▸ hx₁_H1)
        · exfalso
          have hy'_rel_in : F x' ∈ arrRelInt planes R_box τ_in := by
            rw [hFx', ← hSign_ndir.1]
            exact (hDirW _ hw_norm_r0).1 hpos
          have hy'_Y1 : F x' ∈ Y_of h₁ := interior_subset (hRel_in_int hy'_rel_in)
          rcases hy'_Y1 with ⟨x₁, hx₁_H1, hFx1_eq⟩
          have hx1_cube1 : x₁ ∈ closedCube3 1 := by rw [hPart.2.2]; exact ⟨h₁.1, h₁.2, hx₁_H1⟩
          exact hx'_not_H1 ((hInjF hx'_cube1 hx1_cube1 hFx1_eq.symm) ▸ hx₁_H1)

    have hRankLe1_twoPlanes : ∀ z ∈ closedCube3 R_box,
        arrRank planes (arrPtSign planes z) ≤ 1 →
        ∃ p₁ ∈ planes, ∃ p₂ ∈ planes,
          inner ℝ p₁.1 z = p₁.2 ∧ inner ℝ p₂.1 z = p₂.2 ∧
          ∀ c : ℝ, p₂.1 ≠ c • p₁.1 := by
      intro z _ hrk1
      let τ := arrPtSign planes z
      have hSign1_iff : ∀ i : Fin planes.length,
          τ i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 z = (planes[i.val]'i.isLt).2 := by
        intro i
        dsimp [τ, arrPtSign]
        split_ifs with h1 h2
        · simp [ne_of_lt h1]
        · simp [h2]
        · have hgt : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 z :=
            lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          simp [ne_of_gt hgt]
      have hEx1 : ∃ i₁ : Fin planes.length, τ i₁ = 1 := by
        by_contra hall
        push_neg at hall
        have hrk3 := hRank3_of_no1 τ hall
        dsimp only [τ] at hrk3
        omega
      obtain ⟨i₁, hi₁⟩ := hEx1
      let p₁ := planes[i₁.val]'i₁.isLt
      have hp₁_mem : p₁ ∈ planes := List.getElem_mem i₁.isLt
      have hp₁_ne0 : p₁.1 ≠ 0 := hPlanes_nz p₁ hp₁_mem
      have hEx2 : ∃ i₂ : Fin planes.length, τ i₂ = 1 ∧
          ∀ c : ℝ, (planes[i₂.val]'i₂.isLt).1 ≠ c • p₁.1 := by
        by_contra hall
        push_neg at hall
        let S₁ : Submodule ℝ R3 := ℝ ∙ p₁.1
        have hfin_S1 : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hp₁_ne0
        have hfin_orth : Module.finrank ℝ ↥S₁ᗮ = 2 := by
          have hsum := Submodule.finrank_add_finrank_orthogonal S₁
          rw [hfin_S1, finrank_euclideanSpace_fin] at hsum
          omega
        have hSub_mod : S₁ᗮ ≤ arrDirSubmod planes τ := by
          intro v hv i hi
          obtain ⟨c, hc⟩ := hall i hi
          have hv0_raw := (S₁.mem_orthogonal' v).mp hv p₁.1 (Submodule.mem_span_singleton_self p₁.1)
          have hv0 : inner ℝ p₁.1 v = 0 := by simpa [real_inner_comm] using hv0_raw
          rw [hc, real_inner_smul_left, hv0, mul_zero]
        have hle2 : 2 ≤ arrRank planes τ := by
          rw [← hfin_orth]
          exact Submodule.finrank_mono hSub_mod
        dsimp only [τ] at hle2
        omega
      obtain ⟨i₂, hi₂, hnot_par⟩ := hEx2
      exact ⟨p₁, hp₁_mem, planes[i₂.val]'i₂.isLt, List.getElem_mem i₂.isLt,
        (hSign1_iff i₁).mp hi₁, (hSign1_iff i₂).mp hi₂, hnot_par⟩

    let avoidPlanes : R3 → List (R3 × ℝ) := fun y₀ =>
      (planes.flatMap (fun p₁ => planes.map (fun p₂ =>
        ((inner ℝ p₁.1 y₀ - p₁.2) • p₂.1 - (inner ℝ p₂.1 y₀ - p₂.2) • p₁.1,
         (inner ℝ p₁.1 y₀ - p₁.2) * p₂.2 - (inner ℝ p₂.1 y₀ - p₂.2) * p₁.2)))).filter
        (fun q => decide (q.1 ≠ 0))

    have hSegRank2 : ∀ (y₀ y_mid : R3),
        y₀ ∈ B → y_mid ∈ B →
        (∀ p ∈ planes, inner ℝ p.1 y₀ ≠ p.2) →
        (∀ q ∈ avoidPlanes y₀, inner ℝ q.1 y_mid ≠ q.2) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          2 ≤ arrRank planes (arrPtSign planes ((1 - t) • y₀ + t • y_mid)) := by
      intro y₀ y_mid hy₀_B hym_B hy₀_av hym_av t ht
      let z := (1 - t) • y₀ + t • y_mid
      have hz_B : z ∈ B := (convex_ball (F 0) ε) hy₀_B hym_B (by linarith [ht.2]) ht.1 (by ring)
      have hz_cube : z ∈ closedCube3 R_box := hOpenSubClosed_R (hB_sub_open hz_B)
      by_contra hlt2
      change ¬ (2 ≤ arrRank planes (arrPtSign planes z)) at hlt2
      have hrk1 : arrRank planes (arrPtSign planes z) ≤ 1 := by omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hz1, hz2, hnot_par⟩ := hRankLe1_twoPlanes z hz_cube hrk1
      let a₁ : ℝ := inner ℝ p₁.1 y₀ - p₁.2
      let a₂ : ℝ := inner ℝ p₂.1 y₀ - p₂.2
      have ha₁_ne0 : a₁ ≠ 0 := sub_ne_zero.mpr (hy₀_av p₁ hp₁)
      let w : R3 := a₁ • p₂.1 - a₂ • p₁.1
      let d : ℝ := a₁ * p₂.2 - a₂ * p₁.2
      have hw_ne0 : w ≠ 0 := by
        intro hw0
        have heq_smul : a₁ • p₂.1 = a₂ • p₁.1 := sub_eq_zero.mp hw0
        have hp₂_eq : p₂.1 = (a₁⁻¹ * a₂) • p₁.1 := by
          calc p₂.1 = (a₁⁻¹ * a₁) • p₂.1 := by rw [inv_mul_cancel₀ ha₁_ne0, one_smul]
            _ = a₁⁻¹ • (a₁ • p₂.1) := mul_smul _ _ _
            _ = a₁⁻¹ • (a₂ • p₁.1) := by rw [heq_smul]
            _ = (a₁⁻¹ * a₂) • p₁.1 := (mul_smul _ _ _).symm
        exact hnot_par (a₁⁻¹ * a₂) hp₂_eq
      have hwd_mem : (w, d) ∈ avoidPlanes y₀ := by
        refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_map.mpr ⟨p₂, hp₂, rfl⟩⟩,
          decide_eq_true hw_ne0⟩
      have ht_ne0 : t ≠ 0 := by
        intro ht0
        have hz_eq : z = y₀ := by dsimp [z]; rw [ht0]; simp
        rw [hz_eq] at hz1
        exact hy₀_av p₁ hp₁ hz1
      have h_wy0 : inner ℝ w y₀ = d := by
        dsimp [w, d, a₁, a₂]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        ring
      have h_wz : inner ℝ w z = d := by
        dsimp [w, d]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hz1, hz2]
      have h_wz_comb : inner ℝ w z = (1 - t) * d + t * inner ℝ w y_mid := by
        dsimp [z]
        rw [inner_add_right, inner_smul_right, inner_smul_right, h_wy0]
      have h_wym : inner ℝ w y_mid = d := by
        apply mul_left_cancel₀ ht_ne0
        linarith
      exact hym_av (w, d) hwd_mem h_wym

    have hSegProp : ∀ (y_a y_b : R3),
        y_a ∈ B → y_b ∈ B →
        (∀ p ∈ planes, inner ℝ p.1 y_a ≠ p.2) →
        (∀ p ∈ planes, inner ℝ p.1 y_b ≠ p.2) →
        arrPtSign planes y_a ∈ C_img →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          2 ≤ arrRank planes (arrPtSign planes ((1 - t) • y_a + t • y_b))) →
        arrPtSign planes y_b ∈ C_img := by
      intro y_a y_b hya_B hyb_B _hy_a_av hy_b_av hya_in hSeg_rk2
      let clamp01 : ℝ → ℝ := fun t => max 0 (min 1 t)
      have hCont_clamp : Continuous clamp01 :=
        continuous_const.max (continuous_const.min continuous_id)
      have hClamp_mem : ∀ t : ℝ, clamp01 t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      let γ_cl : ℝ → R3 := fun t => (1 - clamp01 t) • y_a + (clamp01 t) • y_b
      have hCont_γ : Continuous γ_cl :=
        ((continuous_const.sub hCont_clamp).smul continuous_const).add
          (hCont_clamp.smul continuous_const)
      have hγ_B : ∀ t : ℝ, γ_cl t ∈ B := fun t =>
        (convex_ball (F 0) ε) hya_B hyb_B (by linarith [(hClamp_mem t).2])
          (hClamp_mem t).1 (by ring)

      let C_in : Set ℝ := {t : ℝ | ∃ τ₃ ∈ C_img, γ_cl t ∈ arrClosedFace planes R_box τ₃}
      let C_out : Set ℝ := {t : ℝ | ∃ τ₃ ∈ ch_all \ C_img, γ_cl t ∈ arrClosedFace planes R_box τ₃}
      have hClosed_Cin : IsClosed C_in := by
        have hEq : C_in = ⋃ τ₃ ∈ C_img, γ_cl ⁻¹' arrClosedFace planes R_box τ₃ := by
          ext t; simp [C_in]
        rw [hEq]
        refine C_img.finite_toSet.isClosed_biUnion fun τ₃ hτ₃ => ?_
        have hτ₃_real := (Finset.mem_filter.mp (hCimg_sub hτ₃)).1
        exact (hFace_props τ₃ hτ₃_real).2.1.isClosed.preimage hCont_γ
      have hClosed_Cout : IsClosed C_out := by
        have hEq : C_out = ⋃ τ₃ ∈ ch_all \ C_img, γ_cl ⁻¹' arrClosedFace planes R_box τ₃ := by
          ext t; simp [C_out]
        rw [hEq]
        refine (ch_all \ C_img).finite_toSet.isClosed_biUnion fun τ₃ hτ₃ => ?_
        have hτ₃_real := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hτ₃).1).1
        exact (hFace_props τ₃ hτ₃_real).2.1.isClosed.preimage hCont_γ

      have hCover_R : ∀ t : ℝ, t ∈ C_in ∪ C_out := by
        intro t
        have hx_B : γ_cl t ∈ B := hγ_B t
        have hx_open : γ_cl t ∈ openCube3 R_box := hB_sub_open hx_B
        have hx_cube : γ_cl t ∈ closedCube3 R_box := hOpenSubClosed_R hx_open
        obtain ⟨hσ_real, hx_rel⟩ := hPt_real (γ_cl t) hx_cube
        let σ := arrPtSign planes (γ_cl t)
        have hrk_lo : 2 ≤ arrRank planes σ := hSeg_rk2 (clamp01 t) (hClamp_mem t)
        have hrk_hi : arrRank planes σ ≤ 3 := (hFace_props σ hσ_real).1
        have hrk_23 : arrRank planes σ = 2 ∨ arrRank planes σ = 3 := by omega
        rcases hrk_23 with hrk2 | hrk3
        · have hBary_op : arrBary planes R_box σ ∈ openCube3 R_box :=
            hRelInt_openCube σ (γ_cl t) _ hx_rel (hBary_props σ hσ_real).2.2.1 hx_open
          have hcard2 := hCard23 σ hσ_real hrk2 hBary_op
          have hne_filt : (@Finset.filter _ (fun τ₃ : ArrSign planes.length =>
              arrRank planes τ₃ = 3 ∧ arrSignLe σ τ₃) (Classical.decPred _)
              (arrRealizable planes R_box)).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨τ₃, hτ₃_mem⟩ := hne_filt
          simp only [Finset.mem_filter] at hτ₃_mem
          obtain ⟨hτ₃_real, hτ₃_rk3, hσ_le⟩ := hτ₃_mem
          have hτ₃_all : τ₃ ∈ ch_all := Finset.mem_filter.mpr ⟨hτ₃_real, hτ₃_rk3⟩
          have hx_face : γ_cl t ∈ arrClosedFace planes R_box τ₃ :=
            (hMem_closed_iff τ₃ hτ₃_real (γ_cl t) hx_cube).mpr hσ_le
          by_cases h_in : τ₃ ∈ C_img
          · exact Or.inl ⟨τ₃, h_in, hx_face⟩
          · exact Or.inr ⟨τ₃, Finset.mem_sdiff.mpr ⟨hτ₃_all, h_in⟩, hx_face⟩
        · have hσ_all : σ ∈ ch_all := Finset.mem_filter.mpr ⟨hσ_real, hrk3⟩
          have hx_face : γ_cl t ∈ arrClosedFace planes R_box σ :=
            (hMem_closed_iff σ hσ_real (γ_cl t) hx_cube).mpr (hLe_refl σ)
          by_cases h_in : σ ∈ C_img
          · exact Or.inl ⟨σ, h_in, hx_face⟩
          · exact Or.inr ⟨σ, Finset.mem_sdiff.mpr ⟨hσ_all, h_in⟩, hx_face⟩

      have hDisj_CinCout : Disjoint C_in C_out := by
        rw [Set.disjoint_left]
        rintro t ⟨τ_in, hτ_in, hx_in⟩ ⟨τ_out, hτ_out_diff, hx_out⟩
        obtain ⟨hτ_out_all, hτ_out_not⟩ := Finset.mem_sdiff.mp hτ_out_diff
        obtain ⟨hτ_in_real, hτ_in_rk3⟩ := Finset.mem_filter.mp (hCimg_sub hτ_in)
        obtain ⟨hτ_out_real, hτ_out_rk3⟩ := Finset.mem_filter.mp hτ_out_all
        have hx_B : γ_cl t ∈ B := hγ_B t
        have hx_cube : γ_cl t ∈ closedCube3 R_box := hOpenSubClosed_R (hB_sub_open hx_B)
        obtain ⟨hσ_real, hx_rel⟩ := hPt_real (γ_cl t) hx_cube
        let σ := arrPtSign planes (γ_cl t)
        have hLe1 : arrSignLe σ τ_in := (hMem_closed_iff τ_in hτ_in_real (γ_cl t) hx_cube).mp hx_in
        have hLe2 : arrSignLe σ τ_out := (hMem_closed_iff τ_out hτ_out_real (γ_cl t) hx_cube).mp hx_out
        have hrk_lo : 2 ≤ arrRank planes σ := hSeg_rk2 (clamp01 t) (hClamp_mem t)
        have hrk_hi : arrRank planes σ ≤ 3 := (hFace_props σ hσ_real).1
        have hrk_23 : arrRank planes σ = 2 ∨ arrRank planes σ = 3 := by omega
        rcases hrk_23 with hrk2 | hrk3
        · exact hτ_out_not
            (hWallCross σ hσ_real hrk2 ⟨γ_cl t, hx_rel, hx_B⟩ τ_in hτ_in hLe1 τ_out hτ_out_all hLe2)
        · have hEq1 : σ = τ_in := by
            by_contra hne1
            have hlt := hRank_strict σ hσ_real τ_in hτ_in_real ⟨hLe1, hne1⟩
            omega
          have hEq2 : σ = τ_out := by
            by_contra hne2
            have hlt := hRank_strict σ hσ_real τ_out hτ_out_real ⟨hLe2, hne2⟩
            omega
          exact hτ_out_not (hEq2 ▸ hEq1 ▸ hτ_in)

      have hDisj_compl : Disjoint (C_outᶜ) (C_inᶜ) := by
        rw [Set.disjoint_left]
        intro t hnot_out hnot_in
        exact (hCover_R t).elim hnot_in hnot_out
      have hUnion_compl : (Set.univ : Set ℝ) ⊆ C_outᶜ ∪ C_inᶜ := by
        intro t _
        by_cases hout : t ∈ C_out
        · exact Or.inr (Set.disjoint_right.mp hDisj_CinCout hout)
        · exact Or.inl hout
      have h0_in : (0 : ℝ) ∈ C_in := by
        have hcl0 : clamp01 0 = 0 := by simp [clamp01]
        have hγ0 : γ_cl 0 = y_a := by simp [γ_cl, hcl0]
        have hya_cube : y_a ∈ closedCube3 R_box := hOpenSubClosed_R (hB_sub_open hya_B)
        have hτa_real := (Finset.mem_filter.mp (hCimg_sub hya_in)).1
        refine ⟨arrPtSign planes y_a, hya_in, ?_⟩
        rw [hγ0]
        exact (hMem_closed_iff _ hτa_real y_a hya_cube).mpr (hLe_refl _)
      have h0_compl : ((Set.univ : Set ℝ) ∩ C_outᶜ).Nonempty :=
        ⟨0, Set.mem_univ 0, Set.disjoint_left.mp hDisj_CinCout h0_in⟩

      have hSub_out_compl : (Set.univ : Set ℝ) ⊆ C_outᶜ :=
        isPreconnected_univ.subset_left_of_subset_union
          (isOpen_compl_iff.mpr hClosed_Cout)
          (isOpen_compl_iff.mpr hClosed_Cin)
          hDisj_compl hUnion_compl h0_compl
      have h1_not_out : (1 : ℝ) ∉ C_out := hSub_out_compl (Set.mem_univ 1)
      have h1_in : (1 : ℝ) ∈ C_in := (hCover_R 1).resolve_right h1_not_out
      rcases h1_in with ⟨τ₃, hτ₃_in, hγ1_face⟩
      have hcl1 : clamp01 1 = 1 := by simp [clamp01]
      have hγ1 : γ_cl 1 = y_b := by simp [γ_cl, hcl1]
      rw [hγ1] at hγ1_face
      have hyb_cube : y_b ∈ closedCube3 R_box := hOpenSubClosed_R (hB_sub_open hyb_B)
      obtain ⟨hτb_real, _⟩ := hPt_real y_b hyb_cube
      have hτb_rk3 : arrRank planes (arrPtSign planes y_b) = 3 :=
        hRank3_of_no1 _ (hPtSign_ne1 y_b hy_b_av)
      obtain ⟨hτ₃_real, hτ₃_rk3⟩ := Finset.mem_filter.mp (hCimg_sub hτ₃_in)
      have hLe_b3 : arrSignLe (arrPtSign planes y_b) τ₃ :=
        (hMem_closed_iff τ₃ hτ₃_real y_b hyb_cube).mp hγ1_face
      have hEq_b3 : arrPtSign planes y_b = τ₃ := by
        by_contra hne
        have hlt := hRank_strict _ hτb_real τ₃ hτ₃_real ⟨hLe_b3, hne⟩
        omega
      rwa [hEq_b3]

    have h0_mem_part : (0 : R3) ∈ {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} := by
      rw [← hPart.2.2]; exact h0_in_cube1
    rcases h0_mem_part with ⟨H₀, hH₀, h0_H₀⟩
    let h₀ : {H // H ∈ cells} := ⟨H₀, hH₀⟩
    have hF0_Y₀ : F 0 ∈ Y_of h₀ := ⟨0, h0_H₀, rfl⟩
    rw [← (hY_props h₀).2.2.2.1] at hF0_Y₀
    obtain ⟨w₀, hw₀_intY₀, hw₀_B⟩ := Metric.mem_closure_iff.mp hF0_Y₀ ε hε_pos
    have hw₀_B' : w₀ ∈ B := by rwa [Metric.mem_ball, dist_comm]
    obtain ⟨y_start, ⟨hys_intY₀, hys_B⟩, hys_av⟩ :=
      hAvoidPlanes planes (interior (Y_of h₀) ∩ B) hPlanes_nz
        (isOpen_interior.inter Metric.isOpen_ball) ⟨w₀, hw₀_intY₀, hw₀_B'⟩
    have hys_cube : y_start ∈ closedCube3 R_box := hOpenSubClosed_R (hB_sub_open hys_B)
    obtain ⟨hτs_real, hys_rel⟩ := hPt_real y_start hys_cube
    have hτs_rk3 : arrRank planes (arrPtSign planes y_start) = 3 :=
      hRank3_of_no1 _ (hPtSign_ne1 y_start hys_av)
    have hys_in_Cimg : arrPtSign planes y_start ∈ C_img := by
      refine Finset.mem_biUnion.mpr ⟨h₀, List.mem_toFinset.mpr (List.mem_attach _ _), ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hτs_real, hτs_rk3⟩,
        ⟨y_start, hys_rel, interior_subset hys_intY₀⟩⟩

    refine ⟨ε, hε_pos, ?_⟩
    have hClosed_Fimg : IsClosed (F '' closedCube3 1) := hCompact_Fimg.isClosed
    intro y hy_B
    rw [← hClosed_Fimg.closure_eq, Metric.mem_closure_iff]
    intro r hr
    obtain ⟨y_end, ⟨hye_B, hye_ball⟩, hye_av⟩ :=
      hAvoidPlanes planes (B ∩ Metric.ball y r) hPlanes_nz
        (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨y, hy_B, Metric.mem_ball_self hr⟩
    let L_all : List (R3 × ℝ) := planes ++ avoidPlanes y_start ++ avoidPlanes y_end
    have hLall_nz : ∀ q ∈ L_all, q.1 ≠ 0 := by
      intro q hq
      rcases List.mem_append.mp hq with hq1 | hq_end
      · rcases List.mem_append.mp hq1 with hq_pl | hq_st
        · exact hPlanes_nz q hq_pl
        · exact of_decide_eq_true (List.mem_filter.mp hq_st).2
      · exact of_decide_eq_true (List.mem_filter.mp hq_end).2
    obtain ⟨y_mid, hym_B, hym_av⟩ :=
      hAvoidPlanes L_all B hLall_nz Metric.isOpen_ball ⟨F 0, Metric.mem_ball_self hε_pos⟩
    have hym_av_pl : ∀ p ∈ planes, inner ℝ p.1 y_mid ≠ p.2 :=
      fun p hp => hym_av p (List.mem_append_left _ (List.mem_append_left _ hp))
    have hym_av_st : ∀ q ∈ avoidPlanes y_start, inner ℝ q.1 y_mid ≠ q.2 :=
      fun q hq => hym_av q (List.mem_append_left _ (List.mem_append_right _ hq))
    have hym_av_en : ∀ q ∈ avoidPlanes y_end, inner ℝ q.1 y_mid ≠ q.2 :=
      fun q hq => hym_av q (List.mem_append_right _ hq)

    have hym_in_Cimg : arrPtSign planes y_mid ∈ C_img :=
      hSegProp y_start y_mid hys_B hym_B hys_av hym_av_pl hys_in_Cimg
        (hSegRank2 y_start y_mid hys_B hym_B hys_av hym_av_st)
    have hSeg2_rk2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        2 ≤ arrRank planes (arrPtSign planes ((1 - t) • y_mid + t • y_end)) := by
      intro t ht
      have h1mt : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hswap : (1 - (1 - t)) • y_end + (1 - t) • y_mid = (1 - t) • y_mid + t • y_end := by
        have : 1 - (1 - t) = t := by ring
        rw [this, add_comm]
      rw [← hswap]
      exact hSegRank2 y_end y_mid hye_B hym_B hye_av hym_av_en (1 - t) h1mt
    have hye_in_Cimg : arrPtSign planes y_end ∈ C_img :=
      hSegProp y_mid y_end hym_B hye_B hym_av_pl hye_av hym_in_Cimg hSeg2_rk2

    have hye_cube : y_end ∈ closedCube3 R_box := hOpenSubClosed_R (hB_sub_open hye_B)
    have hτe_real := (Finset.mem_filter.mp (hCimg_sub hye_in_Cimg)).1
    have hye_Fimg : y_end ∈ F '' closedCube3 1 := by
      rw [hFimg_eq_Cimg]
      exact Set.mem_iUnion₂.mpr ⟨arrPtSign planes y_end, hye_in_Cimg,
        (hMem_closed_iff _ hτe_real y_end hye_cube).mpr (hLe_refl _)⟩
    rw [Metric.mem_ball, dist_comm] at hye_ball
    exact ⟨y_end, hye_Fimg, hye_ball⟩

  have h_s3 :
      ((∀ (X Y : Set R3) (κ : R3 → R3) (cells_Y : List PolyCell3),
          IsPiecewiseAffineMapOn X κ →
          Set.InjOn κ X →
          Set.MapsTo κ X Y →
          IsPolyCellPartition Y cells_Y →
          ∃ cells_X : List PolyCell3,
            IsPolyCellPartition X cells_X ∧
            ∀ P ∈ cells_X,
              (∃ A_P : R3 →ᵃ[ℝ] R3, Set.EqOn κ A_P (polyCellSet P)) ∧
              (∃ H ∈ cells_Y, κ '' polyCellSet P ⊆ polyCellSet H)) ∧
       (∀ F_plus : R3 → R3,
          let H_plus : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ 0 ≤ u 2}
          IsPiecewiseAffineMapOn H_plus F_plus →
          Set.InjOn F_plus H_plus →
          (∀ u ∈ H_plus, 0 ≤ (F_plus u) 2 ∧ ((F_plus u) 2 = 0 ↔ u 2 = 0)) →
          ∃ F_dbl : R3 → R3,
            F_dbl 0 = F_plus 0 ∧
            (∀ u ∈ H_plus, F_dbl u = F_plus u) ∧
            (∀ u ∈ closedCube3 1, 0 ≤ (F_dbl u) 2 → u ∈ H_plus) ∧
            IsPiecewiseAffineMapOn (closedCube3 1) F_dbl ∧
            Set.InjOn F_dbl (closedCube3 1)) ∧
       (∀ (q₀ : R3) (δ : ℝ),
          q₀ ∈ closedCube3 1 →
          |q₀ 2| < 3 / 4 →
          0 < δ →
          (max (|q₀ 0|) (|q₀ 1|) < 1 →
            ∃ κ : R3 → R3,
              κ 0 = q₀ ∧
              IsPiecewiseAffineMapOn (closedCube3 1) κ ∧
              Set.InjOn κ (closedCube3 1) ∧
              ∀ u ∈ closedCube3 1,
                κ u ∈ closedCube3 1 ∧ |(κ u) 2| < 3 / 4 ∧ ‖κ u - q₀‖ < δ) ∧
          (max (|q₀ 0|) (|q₀ 1|) = 1 →
            let H_plus : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ 0 ≤ u 2}
            ∃ κ : R3 → R3,
              κ 0 = q₀ ∧
              IsPiecewiseAffineMapOn H_plus κ ∧
              Set.InjOn κ H_plus ∧
              ∀ u ∈ H_plus,
                κ u ∈ closedCube3 1 ∧ |(κ u) 2| < 3 / 4 ∧ ‖κ u - q₀‖ < δ ∧
                (max (|(κ u) 0|) (|(κ u) 1|) = 1 ↔ u 2 = 0)))) →
      (∀ F : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) F →
        Set.InjOn F (closedCube3 1) →
        ∃ ε : ℝ, 0 < ε ∧ Metric.ball (F 0) ε ⊆ F '' closedCube3 1) →
      ∀ (M : ZHCombMan3)
        (E_plus : R3 → (Fin M.n → ℝ))
        (cells_E : List PolyCell3),
        IsZHOrientablePLMan3 M →
        ContinuousOn E_plus (closedCube3 1) →
        Set.InjOn E_plus (closedCube3 1) →
        E_plus '' closedCube3 1 ⊆ M.carrier →
        (∀ q ∈ closedCube3 1, E_plus q ∈ M.bdryCarrier ↔ max (|q 0|) (|q 1|) = 1) →
        IsPolyCellPartition (closedCube3 1) cells_E →
        (∀ H ∈ cells_E,
          ∃ t'_H ∈ M.tets,
            E_plus '' polyCellSet H ⊆ zhSimplexCarrier M.n (zhTetFinset t'_H) ∧
            ∃ A'_H : R3 →ᵃ[ℝ] (Fin M.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H)) →
        ∃ O_U : Set (Fin M.n → ℝ),
          IsOpen O_U ∧
          O_U ∩ M.carrier = E_plus '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4} := by
    clear h_s1 h_s2
    classical
    intro hToolkit hBallOpen M E_plus cells_E hMan hCont_Ep hInj_Ep hSub_Ep hBdry_Ep hPart_E hCells_E
    obtain ⟨_htets_ne, _hnodup, hCard4, _hvert_mem, _hface_cnt, _hori, hStarCharts⟩ := hMan

    let zhTetCoord3 : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → ((Fin M.n → ℝ) →ₗ[ℝ] R3) :=
      fun t =>
        { toFun := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
          map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
          map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }

    have hTetCoord_inv : ∀ t ∈ M.tets, ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
        zhTetCoord3 t w ∈ stdTetSet3 ∧ zhStdTetEmbed M.n t (zhTetCoord3 t w) = w := by
      intro t ht w hw
      have h4 : (zhTetFinset t).card = 4 := hCard4 t ht
      have h1_not : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M.n)) := by
        intro hm
        have heq : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := Finset.insert_eq_of_mem hm
        have hc1 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M.n)).card ≤
            ({t.2.2.1, t.2.2.2} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le _ _
        have hc2 : ({t.2.2.1, t.2.2.2} : Finset (Fin M.n)).card ≤
            ({t.2.2.2} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le _ _
        rw [Finset.card_singleton] at hc2
        rw [heq] at h4
        omega
      have h2_not : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin M.n)) := by
        intro hm
        have heq : zhTetFinset t = insert t.1 {t.2.2.1, t.2.2.2} := by
          dsimp [zhTetFinset]; rw [Finset.insert_eq_of_mem hm]
        have hc1 : (insert t.1 ({t.2.2.1, t.2.2.2} : Finset (Fin M.n))).card ≤
            ({t.2.2.1, t.2.2.2} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le _ _
        have hc2 : ({t.2.2.1, t.2.2.2} : Finset (Fin M.n)).card ≤
            ({t.2.2.2} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le _ _
        rw [Finset.card_singleton] at hc2
        rw [heq] at h4
        omega
      have h3_not : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin M.n)) := by
        intro hm
        have heq : zhTetFinset t = insert t.1 (insert t.2.1 {t.2.2.2}) := by
          dsimp [zhTetFinset]; rw [Finset.insert_eq_of_mem hm]
        have hc1 : (insert t.1 (insert t.2.1 ({t.2.2.2} : Finset (Fin M.n)))).card ≤
            (insert t.2.1 ({t.2.2.2} : Finset (Fin M.n))).card + 1 := Finset.card_insert_le _ _
        have hc2 : (insert t.2.1 ({t.2.2.2} : Finset (Fin M.n))).card ≤
            ({t.2.2.2} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le _ _
        rw [Finset.card_singleton] at hc2
        rw [heq] at h4
        omega
      have hsum_tet : ∑ i ∈ zhTetFinset t, w i = w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 := by
        dsimp [zhTetFinset]
        rw [Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_insert h3_not,
          Finset.sum_singleton]
        ring
      have hsum1 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
        rw [← hsum_tet]
        calc ∑ i ∈ zhTetFinset t, w i = ∑ i : Fin M.n, w i :=
              Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hw.2.2 i hi
          _ = 1 := hw.2.1
      have hu0 : (zhTetCoord3 t w) 0 = w t.2.1 := rfl
      have hu1 : (zhTetCoord3 t w) 1 = w t.2.2.1 := rfl
      have hu2 : (zhTetCoord3 t w) 2 = w t.2.2.2 := rfl
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hu0]; exact hw.1 _
      · rw [hu1]; exact hw.1 _
      · rw [hu2]; exact hw.1 _
      · rw [hu0, hu1, hu2]; linarith [hw.1 t.1]
      · ext i
        simp only [zhStdTetEmbed, zhTetBaryComb, hu0, hu1, hu2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have hne12 : t.1 ≠ t.2.1 := fun h => h1_not (by simp [h])
        have hne13 : t.1 ≠ t.2.2.1 := fun h => h1_not (by simp [h])
        have hne14 : t.1 ≠ t.2.2.2 := fun h => h1_not (by simp [h])
        have hne23 : t.2.1 ≠ t.2.2.1 := fun h => h2_not (by simp [h])
        have hne24 : t.2.1 ≠ t.2.2.2 := fun h => h2_not (by simp [h])
        have hne34 : t.2.2.1 ≠ t.2.2.2 := fun h => h3_not (by simp [h])
        by_cases hi1 : i = t.1
        · subst hi1; simp [hne12, hne13, hne14]; linarith
        · by_cases hi2 : i = t.2.1
          · subst hi2; simp [Ne.symm hne12, hne23, hne24]
          · by_cases hi3 : i = t.2.2.1
            · subst hi3; simp [Ne.symm hne13, Ne.symm hne23, hne34]
            · by_cases hi4 : i = t.2.2.2
              · subst hi4; simp [Ne.symm hne14, Ne.symm hne24, Ne.symm hne34]
              · have hnot : i ∉ zhTetFinset t := by simp [zhTetFinset, hi1, hi2, hi3, hi4]
                simp [hi1, hi2, hi3, hi4, hw.2.2 i hnot]

    have hMemStar_of_pos : ∀ z ∈ M.carrier, ∀ v₀ : Fin M.n, 0 < z v₀ → z ∈ M.closedStar v₀ := by
      rintro z ⟨t, ht, hz_t⟩ v₀ hpos
      refine ⟨t, ht, ?_, hz_t⟩
      by_contra hnot
      linarith [hz_t.2.2 v₀ hnot]

    let DisjInt : PolyCell3 → PolyCell3 → Prop :=
      fun C₁ C₂ => Disjoint (interior (polyCellSet C₁)) (interior (polyCellSet C₂))

    have hFlatMapPart : ∀ (X : Set R3) (L₁ : List PolyCell3)
        (subOf : {P // P ∈ L₁} → List PolyCell3),
        IsPolyCellPartition X L₁ →
        (∀ p : {P // P ∈ L₁}, IsPolyCellPartition (polyCellSet p.1) (subOf p)) →
        IsPolyCellPartition X (L₁.attach.flatMap subOf) := by
      intro X L₁ subOf hPart1 hSub
      have hPair1 : List.Pairwise DisjInt L₁ := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt
        exact hPart1.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hlt)
      have hPairAttach : List.Pairwise (fun p₁ p₂ : {P // P ∈ L₁} => DisjInt p₁.1 p₂.1) L₁.attach := by
        have hmap : L₁.attach.map Subtype.val = L₁ := List.attach_map_subtype_val L₁
        exact List.pairwise_map.mp (hmap.symm ▸ hPair1)
      have hPairSub : ∀ p : {P // P ∈ L₁}, List.Pairwise DisjInt (subOf p) := by
        intro p
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt
        exact (hSub p).2.1 ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hlt)
      have hSubMono : ∀ p : {P // P ∈ L₁}, ∀ C ∈ subOf p, polyCellSet C ⊆ polyCellSet p.1 := by
        intro p C hC x hx
        rw [(hSub p).2.2]
        exact ⟨C, hC, hx⟩
      have hPairFlat : ∀ L : List {P // P ∈ L₁},
          List.Pairwise (fun p₁ p₂ => DisjInt p₁.1 p₂.1) L →
          List.Pairwise DisjInt (L.flatMap subOf) := by
        intro L hPL
        induction L with
        | nil => exact List.Pairwise.nil
        | cons p ps ih =>
          obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hPL
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨hPairSub p, ih hTail, ?_⟩
          intro C₁ hC₁ C₂ hC₂
          rcases List.mem_flatMap.mp hC₂ with ⟨q, hq, hC₂q⟩
          exact (hHead q hq).mono (interior_mono (hSubMono p C₁ hC₁))
            (interior_mono (hSubMono q C₂ hC₂q))
      have hPairAll := hPairFlat L₁.attach hPairAttach
      refine ⟨?_, ?_, ?_⟩
      · intro C hC
        rcases List.mem_flatMap.mp hC with ⟨p, _, hCp⟩
        exact (hSub p).1 C hCp
      · intro i j hij
        rw [List.pairwise_iff_getElem] at hPairAll
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hPairAll i.val j.val i.isLt j.isLt hlt
        · exact (hPairAll j.val i.val j.isLt i.isLt hgt).symm
      · ext x
        constructor
        · intro hx
          rw [hPart1.2.2] at hx
          rcases hx with ⟨P, hP, hxP⟩
          have hxp : x ∈ polyCellSet (⟨P, hP⟩ : {P // P ∈ L₁}).1 := hxP
          rw [(hSub ⟨P, hP⟩).2.2] at hxp
          rcases hxp with ⟨C, hC, hxC⟩
          exact ⟨C, List.mem_flatMap.mpr ⟨⟨P, hP⟩, List.mem_attach _ _, hC⟩, hxC⟩
        · rintro ⟨C, hC, hxC⟩
          rcases List.mem_flatMap.mp hC with ⟨p, _, hCp⟩
          rw [hPart1.2.2]
          exact ⟨p.1, p.2, hSubMono p C hCp hxC⟩

    have hCompPA : ∀ (v₀ : Fin M.n) (φ_v : (Fin M.n → ℝ) → R3) (ψ_v : R3 → (Fin M.n → ℝ))
        (X_dom : Set R3) (κ : R3 → R3),
        ContinuousOn φ_v (M.closedStar v₀) →
        (∀ w ∈ M.closedStar v₀, ψ_v (φ_v w) = w) →
        (∀ t ∈ M.tets, v₀ ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M.n t)) →
        IsPiecewiseAffineMapOn X_dom κ →
        Set.InjOn κ X_dom →
        Set.MapsTo κ X_dom (closedCube3 1) →
        (∀ u ∈ X_dom, 0 < E_plus (κ u) v₀) →
        IsPiecewiseAffineMapOn X_dom (fun u => φ_v (E_plus (κ u))) ∧
        Set.InjOn (fun u => φ_v (E_plus (κ u))) X_dom := by
      intro v₀ φ_v ψ_v X_dom κ hCont_φ hLeft_φ hPA_vt hPA_κ hInj_κ hMaps_κ hPos_v₀
      have hMaps_star : Set.MapsTo (fun u => E_plus (κ u)) X_dom (M.closedStar v₀) := by
        intro u hu
        exact hMemStar_of_pos _ (hSub_Ep ⟨κ u, hMaps_κ hu, rfl⟩) v₀ (hPos_v₀ u hu)
      have hInj_comp : Set.InjOn (fun u => φ_v (E_plus (κ u))) X_dom := by
        intro u₁ hu₁ u₂ hu₂ hEq
        dsimp only at hEq
        have hEp_eq : E_plus (κ u₁) = E_plus (κ u₂) := by
          calc E_plus (κ u₁) = ψ_v (φ_v (E_plus (κ u₁))) := (hLeft_φ _ (hMaps_star hu₁)).symm
            _ = ψ_v (φ_v (E_plus (κ u₂))) := by rw [hEq]
            _ = E_plus (κ u₂) := hLeft_φ _ (hMaps_star hu₂)
        exact hInj_κ hu₁ hu₂ (hInj_Ep (hMaps_κ hu₁) (hMaps_κ hu₂) hEp_eq)
      have hCont_comp : ContinuousOn (fun u => φ_v (E_plus (κ u))) X_dom :=
        hCont_φ.comp (hCont_Ep.comp hPA_κ.1 hMaps_κ) hMaps_star
      obtain ⟨cells_1, hPart_1, hSub_1⟩ :=
        hToolkit.1 X_dom (closedCube3 1) κ cells_E hPA_κ hInj_κ hMaps_κ hPart_E
      have hEachP : ∀ p : {P // P ∈ cells_1},
          ∃ cells_p : List PolyCell3,
            IsPolyCellPartition (polyCellSet p.1) cells_p ∧
            ∀ C ∈ cells_p, ∃ B_C : R3 →ᵃ[ℝ] R3,
              Set.EqOn (fun u => φ_v (E_plus (κ u))) B_C (polyCellSet C) := by
        intro ⟨P, hP⟩
        obtain ⟨⟨κ_P, hEq_κP⟩, ⟨H, hH, hImg_PH⟩⟩ := hSub_1 P hP
        obtain ⟨t'_H, ht'_H, hEp_H, A'_H, hEq_A'⟩ := hCells_E H hH
        have hP_sub_X : polyCellSet P ⊆ X_dom := by
          intro u hu; rw [hPart_1.2.2]; exact ⟨P, hP, hu⟩
        obtain ⟨u_P, hu_P_int⟩ := hPart_1.1 P hP
        have hu_P : u_P ∈ polyCellSet P := interior_subset hu_P_int
        have hv₀_in_t : v₀ ∈ zhTetFinset t'_H := by
          have hpos : 0 < E_plus (κ u_P) v₀ := hPos_v₀ u_P (hP_sub_X hu_P)
          have hmem_s : E_plus (κ u_P) ∈ zhSimplexCarrier M.n (zhTetFinset t'_H) :=
            hEp_H ⟨κ u_P, hImg_PH ⟨u_P, hu_P, rfl⟩, rfl⟩
          by_contra hnot
          linarith [hmem_s.2.2 v₀ hnot]
        let M_P : R3 →ᵃ[ℝ] R3 := (zhTetCoord3 t'_H).toAffineMap.comp (A'_H.comp κ_P)
        have hMP_prop : ∀ u ∈ polyCellSet P,
            M_P u ∈ stdTetSet3 ∧ zhStdTetEmbed M.n t'_H (M_P u) = E_plus (κ u) := by
          intro u hu
          have hku_H : κ u ∈ polyCellSet H := hImg_PH ⟨u, hu, rfl⟩
          have hEq_Ep : A'_H (κ_P u) = E_plus (κ u) := by
            rw [← hEq_κP hu, ← hEq_A' hku_H]
          have hmem_s : E_plus (κ u) ∈ zhSimplexCarrier M.n (zhTetFinset t'_H) :=
            hEp_H ⟨κ u, hku_H, rfl⟩
          change (zhTetCoord3 t'_H) (A'_H (κ_P u)) ∈ stdTetSet3 ∧
            zhStdTetEmbed M.n t'_H ((zhTetCoord3 t'_H) (A'_H (κ_P u))) = E_plus (κ u)
          rw [hEq_Ep]
          exact hTetCoord_inv t'_H ht'_H (E_plus (κ u)) hmem_s
        have hPart_P_single : IsPolyCellPartition (polyCellSet P) [P] := by
          refine ⟨fun Q hQ => ?_, fun i j hij => ?_, ?_⟩
          · rw [List.mem_singleton.mp hQ]; exact hPart_1.1 P hP
          · exfalso
            have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
            have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
            exact hij (Fin.ext (hi.trans hj.symm))
          · ext u; simp
        have hPA_MP : IsPiecewiseAffineMapOn (polyCellSet P) M_P :=
          ⟨M_P.continuous_of_finiteDimensional.continuousOn, [P], hPart_P_single,
            fun Q hQ => ⟨M_P, by rw [List.mem_singleton.mp hQ]; exact Set.eqOn_refl _ _⟩⟩
        have hInj_MP : Set.InjOn M_P (polyCellSet P) := by
          intro u₁ hu₁ u₂ hu₂ hEqM
          have h1 := (hMP_prop u₁ hu₁).2
          have h2 := (hMP_prop u₂ hu₂).2
          rw [hEqM] at h1
          have hEp_eq : E_plus (κ u₁) = E_plus (κ u₂) := h1.symm.trans h2
          exact hInj_κ (hP_sub_X hu₁) (hP_sub_X hu₂)
            (hInj_Ep (hMaps_κ (hP_sub_X hu₁)) (hMaps_κ (hP_sub_X hu₂)) hEp_eq)
        have hMaps_MP : Set.MapsTo M_P (polyCellSet P) stdTetSet3 :=
          fun u hu => (hMP_prop u hu).1
        obtain ⟨_, cells_vt, hPart_vt, hAff_vt⟩ := hPA_vt t'_H ht'_H hv₀_in_t
        obtain ⟨cells_p, hPart_p, hSub_p⟩ :=
          hToolkit.1 (polyCellSet P) stdTetSet3 M_P cells_vt hPA_MP hInj_MP hMaps_MP hPart_vt
        refine ⟨cells_p, hPart_p, fun C hC => ?_⟩
        obtain ⟨_, ⟨V, hV, hImg_CV⟩⟩ := hSub_p C hC
        obtain ⟨A_V, hEq_AV⟩ := hAff_vt V hV
        refine ⟨A_V.comp M_P, fun u hu => ?_⟩
        have huP : u ∈ polyCellSet P := by rw [hPart_p.2.2]; exact ⟨C, hC, hu⟩
        have hMu_V : M_P u ∈ polyCellSet V := hImg_CV ⟨u, hu, rfl⟩
        calc φ_v (E_plus (κ u))
            = (φ_v ∘ zhStdTetEmbed M.n t'_H) (M_P u) := by
                dsimp only [Function.comp_apply]; rw [(hMP_prop u huP).2]
          _ = A_V (M_P u) := hEq_AV hMu_V
          _ = (A_V.comp M_P) u := rfl
      choose subOf hSubPart hSubAff using hEachP
      refine ⟨⟨hCont_comp, cells_1.attach.flatMap subOf,
        hFlatMapPart X_dom cells_1 subOf hPart_1 hSubPart, ?_⟩, hInj_comp⟩
      intro C hC
      rcases List.mem_flatMap.mp hC with ⟨p, _, hCp⟩
      exact hSubAff p C hCp

    let Q_34 : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}
    have hPtOpen : ∀ z₀ ∈ E_plus '' Q_34,
        ∃ δ_z : ℝ, 0 < δ_z ∧ Metric.ball z₀ δ_z ∩ M.carrier ⊆ E_plus '' Q_34 := by
      rintro z₀ ⟨q₀, ⟨hq₀_cube, hq₀_z⟩, rfl⟩
      have hz₀_carr : E_plus q₀ ∈ M.carrier := hSub_Ep ⟨q₀, hq₀_cube, rfl⟩
      obtain ⟨v₀, hv₀_pos⟩ : ∃ v₀ : Fin M.n, 0 < E_plus q₀ v₀ := by
        rcases hz₀_carr with ⟨t, _, hzt⟩
        by_contra hall
        push_neg at hall
        have hle0 : ∑ i : Fin M.n, E_plus q₀ i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith [hzt.2.1]
      have hz₀_star : E_plus q₀ ∈ M.closedStar v₀ := hMemStar_of_pos _ hz₀_carr v₀ hv₀_pos
      have hCont_ev : ContinuousOn (fun q : R3 => E_plus q v₀) (closedCube3 1) :=
        (continuous_apply v₀).comp_continuousOn hCont_Ep
      obtain ⟨δ_q, hδ_q_pos, hδ_q⟩ :=
        Metric.continuousOn_iff.mp hCont_ev q₀ hq₀_cube (E_plus q₀ v₀ / 2) (by linarith)
      have hPos_near : ∀ q ∈ closedCube3 1, ‖q - q₀‖ < δ_q → 0 < E_plus q v₀ := by
        intro q hq hnorm
        have hd : dist (E_plus q v₀) (E_plus q₀ v₀) < E_plus q₀ v₀ / 2 := by
          apply hδ_q q hq
          rwa [dist_eq_norm]
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]

      have hmax_le : max (|q₀ 0|) (|q₀ 1|) ≤ 1 := max_le (hq₀_cube 0) (hq₀_cube 1)
      rcases lt_or_eq_of_le hmax_le with hlt | heq
      · have hExChart : ∃ (φ_v : (Fin M.n → ℝ) → R3) (ψ_v : R3 → (Fin M.n → ℝ)),
            ContinuousOn φ_v (M.closedStar v₀) ∧
            (∀ w ∈ M.closedStar v₀, ψ_v (φ_v w) = w) ∧
            (∀ t ∈ M.tets, v₀ ∈ zhTetFinset t →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M.n t)) := by
          by_cases hBdryV : ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v₀ ∈ f
          · obtain ⟨φ_v, ψ_v, hC, _, hPA, _, _, hL, _⟩ := (hStarCharts v₀).2 hBdryV
            exact ⟨φ_v, ψ_v, hC, hL, hPA⟩
          · have hIntV : ∀ f : Finset (Fin M.n), M.isBdryFace f → v₀ ∉ f :=
              fun f hf hv => hBdryV ⟨f, hf, hv⟩
            obtain ⟨φ_v, ψ_v, hC, _, hPA, _, _, hL, _⟩ := (hStarCharts v₀).1 hIntV
            exact ⟨φ_v, ψ_v, hC, hL, hPA⟩
        obtain ⟨φ_v, ψ_v, hCont_φ, hLeft_φ, hPA_vt⟩ := hExChart
        obtain ⟨κ, hκ0, hPA_κ, hInj_κ, hκ_props⟩ :=
          (hToolkit.2.2 q₀ δ_q hq₀_cube hq₀_z hδ_q_pos).1 hlt
        let F : R3 → R3 := fun u => φ_v (E_plus (κ u))
        obtain ⟨hPA_F, hInj_F⟩ := hCompPA v₀ φ_v ψ_v (closedCube3 1) κ hCont_φ hLeft_φ hPA_vt
          hPA_κ hInj_κ (fun u hu => (hκ_props u hu).1)
          (fun u hu => hPos_near (κ u) (hκ_props u hu).1 (hκ_props u hu).2.2)
        obtain ⟨ε, hε_pos, hBall_F⟩ := hBallOpen F hPA_F hInj_F
        have hF0 : F 0 = φ_v (E_plus q₀) := by dsimp [F]; rw [hκ0]
        rw [hF0] at hBall_F
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
          Metric.continuousOn_iff.mp hCont_φ (E_plus q₀) hz₀_star ε hε_pos
        let δ_z : ℝ := min δ₁ (E_plus q₀ v₀ / 2)
        have hδ_z_pos : 0 < δ_z := lt_min hδ₁_pos (by linarith)
        refine ⟨δ_z, hδ_z_pos, ?_⟩
        rintro z ⟨hz_ball, hz_carr⟩
        rw [Metric.mem_ball] at hz_ball
        have hz_v0_dist : |z v₀ - E_plus q₀ v₀| < E_plus q₀ v₀ / 2 := by
          rw [← Real.dist_eq]
          exact lt_of_le_of_lt (dist_le_pi_dist z (E_plus q₀) v₀)
            (lt_of_lt_of_le hz_ball (min_le_right _ _))
        have hz_pos : 0 < z v₀ := by linarith [(abs_lt.mp hz_v0_dist).1]
        have hz_star : z ∈ M.closedStar v₀ := hMemStar_of_pos z hz_carr v₀ hz_pos
        have hφ_in : φ_v z ∈ F '' closedCube3 1 :=
          hBall_F (hδ₁ z hz_star (lt_of_lt_of_le hz_ball (min_le_left _ _)))
        rcases hφ_in with ⟨u, hu, hFu⟩
        have hκu_star : E_plus (κ u) ∈ M.closedStar v₀ :=
          hMemStar_of_pos _ (hSub_Ep ⟨κ u, (hκ_props u hu).1, rfl⟩) v₀
            (hPos_near (κ u) (hκ_props u hu).1 (hκ_props u hu).2.2)
        have hz_eq : z = E_plus (κ u) := by
          calc z = ψ_v (φ_v z) := (hLeft_φ z hz_star).symm
            _ = ψ_v (F u) := by rw [hFu]
            _ = E_plus (κ u) := hLeft_φ (E_plus (κ u)) hκu_star
        rw [hz_eq]
        exact ⟨κ u, ⟨(hκ_props u hu).1, (hκ_props u hu).2.1⟩, rfl⟩
      · have hz₀_bdry : E_plus q₀ ∈ M.bdryCarrier := (hBdry_Ep q₀ hq₀_cube).mpr heq
        have hBdryV : ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v₀ ∈ f := by
          rcases hz₀_bdry with ⟨f, hf, hz_f⟩
          refine ⟨f, hf, ?_⟩
          by_contra hnot
          linarith [hz_f.2.2 v₀ hnot]
        let H_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
        obtain ⟨φ_v, ψ_v, hCont_φ, _, hPA_vt, hMaps_φ, _, hLeft_φ, _, _, hImg_bdry, _⟩ :=
          (hStarCharts v₀).2 hBdryV
        have hBdry_iff_z2 : ∀ w ∈ M.closedStar v₀, (φ_v w) 2 = 0 ↔ w ∈ M.bdryCarrier := by
          intro w hw
          constructor
          · intro hz2
            have hmem : φ_v w ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} :=
              ⟨(hMaps_φ hw).1, hz2⟩
            rw [← hImg_bdry] at hmem
            rcases hmem with ⟨w', ⟨hw'_star, hw'_bdry⟩, hφ_eq⟩
            have hw_eq : w = w' := by
              calc w = ψ_v (φ_v w) := (hLeft_φ w hw).symm
                _ = ψ_v (φ_v w') := by rw [hφ_eq]
                _ = w' := hLeft_φ w' hw'_star
            rwa [hw_eq]
          · intro hw_bdry
            have hmem : φ_v w ∈ φ_v '' (M.closedStar v₀ ∩ M.bdryCarrier) :=
              ⟨w, ⟨hw, hw_bdry⟩, rfl⟩
            rw [hImg_bdry] at hmem
            exact hmem.2
        obtain ⟨κ, hκ0, hPA_κ, hInj_κ, hκ_props⟩ :=
          (hToolkit.2.2 q₀ δ_q hq₀_cube hq₀_z hδ_q_pos).2 heq
        let F_plus : R3 → R3 := fun u => φ_v (E_plus (κ u))
        obtain ⟨hPA_Fp, hInj_Fp⟩ := hCompPA v₀ φ_v ψ_v H_plus κ hCont_φ hLeft_φ hPA_vt
          hPA_κ hInj_κ (fun u hu => (hκ_props u hu).1)
          (fun u hu => hPos_near (κ u) (hκ_props u hu).1 (hκ_props u hu).2.2.1)
        have hFp_z2 : ∀ u ∈ H_plus, 0 ≤ (F_plus u) 2 ∧ ((F_plus u) 2 = 0 ↔ u 2 = 0) := by
          intro u hu
          have hku_cube : κ u ∈ closedCube3 1 := (hκ_props u hu).1
          have hku_star : E_plus (κ u) ∈ M.closedStar v₀ :=
            hMemStar_of_pos _ (hSub_Ep ⟨κ u, hku_cube, rfl⟩) v₀
              (hPos_near (κ u) hku_cube (hκ_props u hu).2.2.1)
          refine ⟨(hMaps_φ hku_star).2, ?_⟩
          dsimp only [F_plus]
          rw [hBdry_iff_z2 _ hku_star, hBdry_Ep (κ u) hku_cube, (hκ_props u hu).2.2.2]
        obtain ⟨F_dbl, hFdbl0, hFdbl_eq, hFdbl_pos, hPA_Fdbl, hInj_Fdbl⟩ :=
          hToolkit.2.1 F_plus hPA_Fp hInj_Fp hFp_z2
        obtain ⟨ε, hε_pos, hBall_Fdbl⟩ := hBallOpen F_dbl hPA_Fdbl hInj_Fdbl
        have hF0 : F_dbl 0 = φ_v (E_plus q₀) := by rw [hFdbl0]; dsimp [F_plus]; rw [hκ0]
        rw [hF0] at hBall_Fdbl
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
          Metric.continuousOn_iff.mp hCont_φ (E_plus q₀) hz₀_star ε hε_pos
        let δ_z : ℝ := min δ₁ (E_plus q₀ v₀ / 2)
        have hδ_z_pos : 0 < δ_z := lt_min hδ₁_pos (by linarith)
        refine ⟨δ_z, hδ_z_pos, ?_⟩
        rintro z ⟨hz_ball, hz_carr⟩
        rw [Metric.mem_ball] at hz_ball
        have hz_v0_dist : |z v₀ - E_plus q₀ v₀| < E_plus q₀ v₀ / 2 := by
          rw [← Real.dist_eq]
          exact lt_of_le_of_lt (dist_le_pi_dist z (E_plus q₀) v₀)
            (lt_of_lt_of_le hz_ball (min_le_right _ _))
        have hz_pos : 0 < z v₀ := by linarith [(abs_lt.mp hz_v0_dist).1]
        have hz_star : z ∈ M.closedStar v₀ := hMemStar_of_pos z hz_carr v₀ hz_pos
        have hφ_in : φ_v z ∈ F_dbl '' closedCube3 1 :=
          hBall_Fdbl (hδ₁ z hz_star (lt_of_lt_of_le hz_ball (min_le_left _ _)))
        rcases hφ_in with ⟨u, hu_cube, hFu⟩
        have hu_Hplus : u ∈ H_plus := by
          apply hFdbl_pos u hu_cube
          rw [hFu]
          exact (hMaps_φ hz_star).2
        have hFu_plus : F_plus u = φ_v z := by
          rw [← hFdbl_eq u hu_Hplus, hFu]
        have hκu_star : E_plus (κ u) ∈ M.closedStar v₀ :=
          hMemStar_of_pos _ (hSub_Ep ⟨κ u, (hκ_props u hu_Hplus).1, rfl⟩) v₀
            (hPos_near (κ u) (hκ_props u hu_Hplus).1 (hκ_props u hu_Hplus).2.2.1)
        have hz_eq : z = E_plus (κ u) := by
          calc z = ψ_v (φ_v z) := (hLeft_φ z hz_star).symm
            _ = ψ_v (F_plus u) := by rw [hFu_plus]
            _ = E_plus (κ u) := hLeft_φ (E_plus (κ u)) hκu_star
        rw [hz_eq]
        exact ⟨κ u, ⟨(hκ_props u hu_Hplus).1, (hκ_props u hu_Hplus).2.1⟩, rfl⟩

    let O_U : Set (Fin M.n → ℝ) :=
      ⋃ (z₀ : Fin M.n → ℝ) (hz₀ : z₀ ∈ E_plus '' Q_34),
        Metric.ball z₀ (Classical.choose (hPtOpen z₀ hz₀))
    refine ⟨O_U, isOpen_iUnion fun z₀ => isOpen_iUnion fun _ => Metric.isOpen_ball, ?_⟩
    ext z
    constructor
    · rintro ⟨hz_OU, hz_carr⟩
      rcases Set.mem_iUnion₂.mp hz_OU with ⟨z₀, hz₀, hz_ball⟩
      exact (Classical.choose_spec (hPtOpen z₀ hz₀)).2 ⟨hz_ball, hz_carr⟩
    · intro hz
      have hz_carr : z ∈ M.carrier := by
        rcases hz with ⟨q, ⟨hq_cube, _⟩, rfl⟩
        exact hSub_Ep ⟨q, hq_cube, rfl⟩
      refine ⟨Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩, hz_carr⟩
      exact Metric.mem_ball_self (Classical.choose_spec (hPtOpen z hz)).1

  have h_s4 : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (M_split : ZHCombMan3)
      (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (emb_neg emb_pos : Fin K₁.n → Fin M_split.n)
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col : ℝ)
      (E_plus : R3 → (Fin M_split.n → ℝ))
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
      FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos →
      FC1SCSafePlusChartSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos
        C_star ε_star α₁ η_col E_plus E_safe cells_E t_of_cell →
      (∃ O_U : Set (Fin M_split.n → ℝ),
        IsOpen O_U ∧
        O_U ∩ M_split.carrier = E_plus '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}) →
      ∃ δ_sep : ℝ,
        FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
          α₁ η_col δ_sep E_safe cells_E t_of_cell := by
    clear h_s1 h_s2 h_s3
    classical
    intro W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos C_star ε_star α₁ η_col
      E_plus E_safe cells_E t_of_cell hSplit hSafePlus hOpenU
    obtain ⟨O_U, hOpen_OU, hEq_OU⟩ := hOpenU
    obtain ⟨_hFC1_M, hInj_emb_neg, hInj_emb_pos, hDisj_X, _hPi_single, hMu_eq,
        hImg_M, _hImg_bdry, hImg_Sneg, hImg_Spos, hInj_Sneg, hInj_Spos,
        hInj_int, hImg_int, _hTets_split, hBdry_iff, hSide_sigma⟩ := hSplit
    obtain ⟨hCstar, hEps, hα1_lo, hα1_hi, hη_col, hEsafe_eq,
        _hCont_Ep, _hInj_Ep, _hSub_Ep, _hBdry_Ep, hRim_Sside, _hOpp_le,
        hCont_Es, hInj_Es, hSub_Es, hDisj_Es, hPart_E, hCells_E,
        hRim_Sall, hRim_SCstar, hNotNull, hCollar_eps⟩ := hSafePlus

    let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
    let tris_neg : List (Finset (Fin M_split.n)) := (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_neg)
    let tris_pos : List (Finset (Fin M_split.n)) := (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_pos)
    let S_neg_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_neg
    let S_pos_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_pos
    let emb_side : Fin K₁.n → Fin M_split.n := if ε_star = 1 then emb_pos else emb_neg
    let emb_opp : Fin K₁.n → Fin M_split.n := if ε_star = 1 then emb_neg else emb_pos
    let tris_side : List (Finset (Fin M_split.n)) := (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_side)
    let tris_opp : List (Finset (Fin M_split.n)) := (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_opp)
    let S_side_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_side
    let S_opp_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_opp
    let Q_neck : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}
    let Q_34 : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}
    let K_neck : Set (Fin K₁.n → ℝ) := E_safe '' Q_neck
    let U_34 : Set (Fin K₁.n → ℝ) := E_safe '' Q_34
    let μ_opp : (Fin M_split.n → ℝ) → ℝ := fun z => ∑ x ∈ X₀₁, z (emb_opp x)
    let O_opp : Set (Fin M_split.n → ℝ) := {z : Fin M_split.n → ℝ | 1 - η_col < μ_opp z}
    let Z_bad : Set (Fin M_split.n → ℝ) := M_split.carrier \ (O_U ∪ O_opp)
    let K_bad : Set (Fin K₁.n → ℝ) := π_split '' Z_bad

    have hCompact_simp : ∀ s : Finset (Fin M_split.n), IsCompact (zhSimplexCarrier M_split.n s) := by
      intro s
      have hEq : zhSimplexCarrier M_split.n s =
          (⋂ i : Fin M_split.n, {w : Fin M_split.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin M_split.n → ℝ | ∑ i : Fin M_split.n, w i = 1} ∩
          (⋂ i : Fin M_split.n, ⋂ (_ : i ∉ s), {w : Fin M_split.n → ℝ | w i = 0}) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      have hCl : IsClosed (zhSimplexCarrier M_split.n s) := by
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hCl ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin M_split.n, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1

    have hCompact_M : IsCompact M_split.carrier := by
      have hEq : M_split.carrier =
          ⋃ t' ∈ M_split.tets.toFinset, zhSimplexCarrier M_split.n (zhTetFinset t') := by
        ext w
        simp [ZHCombMan3.carrier]
      rw [hEq]
      exact M_split.tets.toFinset.finite_toSet.isCompact_biUnion fun t' _ => hCompact_simp _

    have hCont_μ : Continuous μ_opp :=
      continuous_finset_sum X₀₁ (fun x _ => continuous_apply (emb_opp x))
    have hOpen_Oopp : IsOpen O_opp := isOpen_lt continuous_const hCont_μ
    have hCompact_Zbad : IsCompact Z_bad := hCompact_M.diff (hOpen_OU.union hOpen_Oopp)
    have hCompact_Kbad : IsCompact K_bad :=
      hCompact_Zbad.image π_split.continuous_of_finiteDimensional

    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCompact_Qneck : IsCompact Q_neck := by
      have hCl : IsClosed Q_neck := by
        have hEq : Q_neck = (⋂ i : Fin 3, {x : R3 | |x i| ≤ 1}) ∩ {x : R3 | |x 2| ≤ 1 / 2} := by
          ext x; simp [Q_neck, closedCube3]
        rw [hEq]
        exact (isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const).inter
          (isClosed_le (hCont_coord 2).abs continuous_const)
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
        intro i; have hi := hx.1 i; have h0 := abs_nonneg (x i); nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith

    have hCompact_Kneck : IsCompact K_neck :=
      hCompact_Qneck.image_of_continuousOn (hCont_Es.mono fun q hq => hq.1)
    have hNonempty_Kneck : K_neck.Nonempty := by
      refine ⟨E_safe 0, 0, ⟨fun i => ?_, ?_⟩, rfl⟩
      · simp
      · norm_num

    have hSurf_sub_X : ∀ f ∈ fc1SurfTris K₁ X₀₁, f ⊆ X₀₁ := by
      intro f hf
      have hf1 : f ∈ (X₀₁.powersetCard 3).toList := (List.mem_filter.mp hf).1
      exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf1)).1

    have hImg_Sside : π_split '' S_side_all = S_all := by
      rcases hEps with rfl | rfl
      · have hne : (-1 : ℤ) ≠ 1 := by decide
        simpa [S_side_all, tris_side, emb_side, hne] using hImg_Sneg
      · simpa [S_side_all, tris_side, emb_side] using hImg_Spos

    have hInj_Sside : Set.InjOn π_split S_side_all := by
      rcases hEps with rfl | rfl
      · have hne : (-1 : ℤ) ≠ 1 := by decide
        simpa [S_side_all, tris_side, emb_side, hne] using hInj_Sneg
      · simpa [S_side_all, tris_side, emb_side] using hInj_Spos

    have hUnion_S : S_neg_all ∪ S_pos_all = S_side_all ∪ S_opp_all := by
      rcases hEps with rfl | rfl
      · have hne : (-1 : ℤ) ≠ 1 := by decide
        simp [S_side_all, S_opp_all, tris_side, tris_opp, emb_side, emb_opp, hne,
          S_neg_all, S_pos_all, tris_neg, tris_pos]
      · simp [S_side_all, S_opp_all, tris_side, tris_opp, emb_side, emb_opp,
          S_neg_all, S_pos_all, tris_neg, tris_pos, Set.union_comm]

    have hInj_emb_opp : Set.InjOn emb_opp (X₀₁ : Set (Fin K₁.n)) := by
      rcases hEps with rfl | rfl
      · have hne : (-1 : ℤ) ≠ 1 := by decide
        simpa [emb_opp, hne] using hInj_emb_pos
      · simpa [emb_opp] using hInj_emb_neg

    have hDisj_side_opp : Disjoint (X₀₁.image emb_side) (X₀₁.image emb_opp) := by
      rcases hEps with rfl | rfl
      · have hne : (-1 : ℤ) ≠ 1 := by decide
        simpa [emb_side, emb_opp, hne] using hDisj_X
      · simpa [emb_side, emb_opp] using hDisj_X.symm

    have hSside_sub_M : S_side_all ⊆ M_split.carrier := by
      rintro z ⟨f', hf', hz_f'⟩
      have hBdry_f' : M_split.isBdryFace f' := by
        rw [hBdry_iff]
        rcases hEps with rfl | rfl
        · have hne : (-1 : ℤ) ≠ 1 := by decide
          exact Or.inl (by simpa [tris_side, emb_side, hne] using hf')
        · exact Or.inr (Or.inl (by simpa [tris_side, emb_side] using hf'))
      rcases hBdry_f' with ⟨_, hlen⟩
      cases hfl : M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with
      | nil =>
        rw [hfl] at hlen
        contradiction
      | cons t' rest =>
        have ht'_mem : t' ∈ M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) := by
          rw [hfl]; exact List.mem_cons_self
        obtain ⟨ht'_tets, hf'_sub_dec⟩ := List.mem_filter.mp ht'_mem
        have hf'_sub : f' ⊆ zhTetFinset t' := of_decide_eq_true hf'_sub_dec
        exact ⟨t', ht'_tets, hz_f'.1, hz_f'.2.1, fun i hi => hz_f'.2.2 i (fun hf => hi (hf'_sub hf))⟩

    have hMu_Sside : ∀ z ∈ S_side_all, μ_opp z = 0 := by
      rintro z ⟨f', hf', hz_f'⟩
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      have hf_sub : f ⊆ X₀₁ := hSurf_sub_X f hf
      refine Finset.sum_eq_zero fun x hx => hz_f'.2.2 (emb_opp x) ?_
      intro hmem
      have h1 : emb_opp x ∈ X₀₁.image emb_side := Finset.image_subset_image hf_sub hmem
      have h2 : emb_opp x ∈ X₀₁.image emb_opp := Finset.mem_image_of_mem _ hx
      exact Finset.disjoint_left.mp hDisj_side_opp h1 h2

    have hMu_Sopp : ∀ z ∈ S_opp_all, μ_opp z = 1 := by
      rintro z ⟨f', hf', hz_f'⟩
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      have hf_sub : f ⊆ X₀₁ := hSurf_sub_X f hf
      have hsum_img : ∑ y ∈ X₀₁.image emb_opp, z y = ∑ y : Fin M_split.n, z y :=
        Finset.sum_subset (Finset.subset_univ _) fun y _ hy =>
          hz_f'.2.2 y fun h => hy (Finset.image_subset_image hf_sub h)
      dsimp [μ_opp]
      rw [← Finset.sum_image (fun a ha b hb hab => hInj_emb_opp ha hb hab), hsum_img, hz_f'.2.1]

    have hDisj_neck_bad : Disjoint K_neck K_bad := by
      rw [Set.disjoint_left]
      rintro w_n ⟨q_n, ⟨hq_cube, hq_z⟩, rfl⟩ ⟨z, ⟨hz_carr, hz_not⟩, hz_eq⟩
      have hq_34 : q_n ∈ Q_34 := ⟨hq_cube, by linarith⟩
      have hEp_in : E_plus q_n ∈ O_U ∩ M_split.carrier := by
        rw [hEq_OU]
        exact ⟨q_n, hq_34, rfl⟩
      have hπ_eq : π_split z = π_split (E_plus q_n) := by
        rw [hz_eq, hEsafe_eq q_n hq_cube]
      have hmax_le : max (|q_n 0|) (|q_n 1|) ≤ 1 := max_le (hq_cube 0) (hq_cube 1)
      rcases lt_or_eq_of_le hmax_le with hlt | heq
      · have hnot_Sall : E_safe q_n ∉ S_all := by
          rw [hRim_Sall q_n hq_cube]
          exact ne_of_lt hlt
        have hz_not_S : z ∉ S_neg_all ∪ S_pos_all := by
          rintro (hz_neg | hz_pos)
          · apply hnot_Sall; dsimp only [S_all]; rw [← hImg_Sneg, ← hz_eq]; exact ⟨z, hz_neg, rfl⟩
          · apply hnot_Sall; dsimp only [S_all]; rw [← hImg_Spos, ← hz_eq]; exact ⟨z, hz_pos, rfl⟩
        have hEp_not_S : E_plus q_n ∉ S_neg_all ∪ S_pos_all := by
          rintro (h_neg | h_pos)
          · apply hnot_Sall; dsimp only [S_all]; rw [← hImg_Sneg, hEsafe_eq q_n hq_cube]; exact ⟨E_plus q_n, h_neg, rfl⟩
          · apply hnot_Sall; dsimp only [S_all]; rw [← hImg_Spos, hEsafe_eq q_n hq_cube]; exact ⟨E_plus q_n, h_pos, rfl⟩
        have hz_eq_Ep : z = E_plus q_n :=
          hInj_int ⟨hz_carr, hz_not_S⟩ ⟨hEp_in.2, hEp_not_S⟩ hπ_eq
        exact hz_not (Or.inl (hz_eq_Ep ▸ hEp_in.1))
      · have h_in_Sall : E_safe q_n ∈ S_all := (hRim_Sall q_n hq_cube).mpr heq
        have hEp_Sside : E_plus q_n ∈ S_side_all := hRim_Sside q_n hq_cube heq
        have hz_in_S : z ∈ S_side_all ∪ S_opp_all := by
          rw [← hUnion_S]
          by_contra hz_not_S
          have hmem_diff : π_split z ∈ K₁.carrier \ S_all := by
            rw [← hImg_int]
            exact ⟨z, ⟨hz_carr, hz_not_S⟩, rfl⟩
          rw [hz_eq] at hmem_diff
          exact hmem_diff.2 h_in_Sall
        rcases hz_in_S with hz_side | hz_opp
        · have hz_eq_Ep : z = E_plus q_n := hInj_Sside hz_side hEp_Sside hπ_eq
          exact hz_not (Or.inl (hz_eq_Ep ▸ hEp_in.1))
        · have hμ1 : μ_opp z = 1 := hMu_Sopp z hz_opp
          have hz_Oopp : z ∈ O_opp := by
            change 1 - η_col < μ_opp z
            rw [hμ1]
            linarith [hη_col.1]
          exact hz_not (Or.inr hz_Oopp)

    have hExists_δ : ∃ δ_sep : ℝ, 0 < δ_sep ∧
        ∀ w_n ∈ K_neck, ∀ w : Fin K₁.n → ℝ, dist w w_n < δ_sep → w ∉ K_bad := by
      by_cases hBad : K_bad.Nonempty
      · obtain ⟨⟨w_n0, w_b0⟩, ⟨hwn0, hwb0⟩, hMin⟩ :=
          (hCompact_Kneck.prod hCompact_Kbad).exists_isMinOn (hNonempty_Kneck.prod hBad)
            (continuous_snd.dist continuous_fst).continuousOn
        have hMin' : ∀ p ∈ K_neck ×ˢ K_bad, dist w_b0 w_n0 ≤ dist p.2 p.1 :=
          isMinOn_iff.mp hMin
        have hne : w_b0 ≠ w_n0 := by
          intro heq
          rw [heq] at hwb0
          exact Set.disjoint_left.mp hDisj_neck_bad hwn0 hwb0
        refine ⟨dist w_b0 w_n0, dist_pos.mpr hne, ?_⟩
        intro w_n hwn w hdist hw_bad
        have hle : dist w_b0 w_n0 ≤ dist w w_n := hMin' (w_n, w) ⟨hwn, hw_bad⟩
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hBad
        refine ⟨1, zero_lt_one, fun _ _ w _ hw_bad => ?_⟩
        rw [hBad] at hw_bad
        exact hw_bad

    obtain ⟨δ_sep, hδ_pos, hδ_avoid⟩ := hExists_δ
    refine ⟨δ_sep, hCstar, hEps, hα1_lo, hα1_hi, hη_col, hδ_pos,
      hCont_Es, hInj_Es, hSub_Es, hDisj_Es, hPart_E,
      fun H hH => ⟨(hCells_E H hH).1, (hCells_E H hH).2.1, (hCells_E H hH).2.2.1, (hCells_E H hH).2.2.2.1⟩,
      hRim_Sall, hRim_SCstar, hNotNull, hCollar_eps, ?_⟩

    intro w_n hwn w hw_carr hdist
    have hw_not_bad : w ∉ K_bad := hδ_avoid w_n hwn w hdist
    by_cases hw_S : w ∈ S_all
    · left
      have hw_img : w ∈ π_split '' S_side_all := by rwa [hImg_Sside]
      rcases hw_img with ⟨z_pos, hz_side, rfl⟩
      have hz_carr : z_pos ∈ M_split.carrier := hSside_sub_M hz_side
      have hz_not_Oopp : z_pos ∉ O_opp := by
        change ¬ (1 - η_col < μ_opp z_pos)
        rw [hMu_Sside z_pos hz_side]
        linarith [hη_col.2]
      have hz_OU : z_pos ∈ O_U := by
        by_contra hz_not_OU
        exact hw_not_bad ⟨z_pos, ⟨hz_carr, fun h => h.elim hz_not_OU hz_not_Oopp⟩, rfl⟩
      have hz_in : z_pos ∈ E_plus '' Q_34 := by
        rw [← hEq_OU]
        exact ⟨hz_OU, hz_carr⟩
      rcases hz_in with ⟨q, hq, rfl⟩
      exact ⟨q, hq, hEsafe_eq q hq.1⟩
    · have hw_img : w ∈ π_split '' M_split.carrier := by rwa [hImg_M]
      rcases hw_img with ⟨z, hz_carr, rfl⟩
      have hz_in_union : z ∈ O_U ∪ O_opp := by
        by_contra hz_not_u
        exact hw_not_bad ⟨z, ⟨hz_carr, hz_not_u⟩, rfl⟩
      rcases hz_in_union with hz_OU | hz_Oopp
      · left
        have hz_in : z ∈ E_plus '' Q_34 := by
          rw [← hEq_OU]
          exact ⟨hz_OU, hz_carr⟩
        rcases hz_in with ⟨q, hq, rfl⟩
        exact ⟨q, hq, hEsafe_eq q hq.1⟩
      · right
        rcases hz_carr with ⟨t', ht', hz_t'⟩
        have hz_carr' : z ∈ M_split.carrier := ⟨t', ht', hz_t'⟩
        have h1_lt : 1 - η_col < μ_opp z := hz_Oopp
        have hMu_gt : 1 - η_col < fc1sMu K₁ X₀₁ (π_split z) := by
          rw [hMu_eq z]
          rcases hEps with rfl | rfl
          · have hne : (-1 : ℤ) ≠ 1 := by decide
            have hμ_eq : μ_opp z = ∑ x ∈ X₀₁, z (emb_pos x) := by simp [μ_opp, emb_opp, hne]
            have hnn : 0 ≤ ∑ x ∈ X₀₁, z (emb_neg x) := Finset.sum_nonneg fun x _ => hz_t'.1 _
            linarith
          · have hμ_eq : μ_opp z = ∑ x ∈ X₀₁, z (emb_neg x) := by simp [μ_opp, emb_opp]
            have hnn : 0 ≤ ∑ x ∈ X₀₁, z (emb_pos x) := Finset.sum_nonneg fun x _ => hz_t'.1 _
            linarith
        have hEx_pos : ∃ x₀ ∈ X₀₁, 0 < z (emb_opp x₀) := by
          by_contra hall
          push_neg at hall
          have hle0 : μ_opp z ≤ 0 := Finset.sum_nonpos hall
          linarith [hη_col.2]
        obtain ⟨x₀, hx₀, hz_pos⟩ := hEx_pos
        refine ⟨hw_S, hMu_gt, ?_⟩
        intro t ht hw_t v hv
        rcases hEps with rfl | rfl
        · have hne : (-1 : ℤ) ≠ 1 := by decide
          have hz_pos' : 0 < z (emb_pos x₀) := by simpa [emb_opp, hne] using hz_pos
          simpa using (hSide_sigma z hz_carr' hw_S x₀ hx₀).2 hz_pos' t ht hw_t v hv
        · have hz_pos' : 0 < z (emb_neg x₀) := by simpa [emb_opp] using hz_pos
          simpa using (hSide_sigma z hz_carr' hw_S x₀ hx₀).1 hz_pos' t ht hw_t v hv

  intro hArr W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos C_star ε_star α₁ η_col
    E_plus E_safe cells_E t_of_cell hSplit hMan_split hSafePlus
  have hSP := hSafePlus
  obtain ⟨_, _, _, _, _, _, hCont_Ep, hInj_Ep, hSub_Ep, hBdry_Ep, _, _,
      _, _, _, _, hPart_E, hCells_E, _, _, _, _⟩ := hSP
  have hOpenU := h_s3 h_s1 (h_s2 hArr) M_split E_plus cells_E hMan_split
    hCont_Ep hInj_Ep hSub_Ep hBdry_Ep hPart_E
    (fun H hH => (hCells_E H hH).2.2.2.2)
  exact h_s4 W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos C_star ε_star α₁ η_col
    E_plus E_safe cells_E t_of_cell hSplit hSafePlus hOpenU


theorem fc1s_innermost_loop_and_safe_2handle_chart : CombDisk2SquareParamProp →
    ZHCombLoopDiskProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₀ M₀.carrier →
      ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      (∀ γ : ℝ → (Fin M₀.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₀.carrier →
        IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ) →
        IsZHNullhomotopicLoopIn M₀.carrier γ) →
      ∀ (K₁ : ZHCombMan3)
        (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus₁ : Finset (Fin K₁.n))
        (X₀₁ : Finset (Fin K₁.n))
        (σ₁ : Fin K₁.n → ℤ)
        (W₁ : List (Fin K₁.n))
        (M_split : ZHCombMan3)
        (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (emb_neg emb_pos : Fin K₁.n → Fin M_split.n),
        IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
        FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
        FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos →
        HasFC1CompressibleComp W₁₁ K₁ ι₁ X₀₁ →
        ∃ (C_star : Finset (Fin K₁.n))
          (ε_star : ℤ)
          (α₁ η_col δ_sep : ℝ)
          (E_safe : R3 → (Fin K₁.n → ℝ))
          (cells_E : List PolyCell3)
          (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
          FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
            α₁ η_col δ_sep E_safe cells_E t_of_cell :=
by
  intro hDiskParam hLoop hEquiv hArr W₁₁ M₀ t₀ ι₀
    hMan_W11 _hBdry_W11 ht0 hInj_ι0 hImg_M0 hLoopPush0
    K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
    hState₁ hIso₁ hSplit hComp₁
  have hKuhn :=
    fc1sc_kuhn_sd1_filled_disk_and_laminar_spec comb_disk2_f2_homology_and_bdry_spec
  obtain ⟨C_star, ε_star, γ₀,
      hCstar, hEps, hγ0_cont, hγ0_closed, hγ0_maps, hγ0_null, hγ0_ess⟩ :=
    fc1sc_extract_innermost_split_bdry_loop hDiskParam hKuhn W₁₁ M₀ t₀ ι₀
      hInj_ι0 hImg_M0 hLoopPush0
      K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
      hState₁ hSplit hComp₁
  have hMan_split : IsZHOrientablePLMan3 M_split := (hEquiv M_split).mpr hSplit.1
  obtain ⟨α₁, η_col, E_plus, E_safe, cells_E, t_of_cell, hSafePlus⟩ :=
    fc1sc_shell12_push_and_safe_cells hLoop W₁₁ t₀
      K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
      C_star ε_star γ₀
      hMan_W11 ht0 hState₁ hIso₁ hSplit hMan_split
      hCstar hEps hγ0_cont hγ0_closed hγ0_maps hγ0_null hγ0_ess
  obtain ⟨δ_sep, hSafe⟩ :=
    fc1sc_pa_openness_and_neck_separation hArr W₁₁ t₀
      K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos
      C_star ε_star α₁ η_col E_plus E_safe cells_E t_of_cell
      hSplit hMan_split hSafePlus
  exact ⟨C_star, ε_star, α₁, η_col, δ_sep, E_safe, cells_E, t_of_cell, hSafe⟩


theorem fc1sb_local_arr_faces_and_bary_glue : ∀ (K₁ : ZHCombMan3) (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      K₁.tets ≠ [] →
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin K₁.n, ∃ t ∈ K₁.tets, v ∈ zhTetFinset t) →
      0 < δ_mesh →
      1 ≤ M_grid →
      6 < δ_mesh * (M_grid : ℝ) →
      (∀ α ∈ zhRefCoordFuncs K₁.n M_grid, α ∈ ℒ) →
      FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ :=
by
  classical
  intro K₁ δ_mesh M_grid ℒ hArr _hTetsNe _hNodup hCard4 hNonIso hδ_pos hM_ge1 hMesh6 hCoordSub
  have hM_pos_nat : 0 < M_grid := by omega
  have hM_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_ne : (M_grid : ℝ) ≠ 0 := ne_of_gt hM_pos

  
  let δBary : R3 → Fin 4 → ℝ := fun v r =>
    if r.val = 0 then -v 0 - v 1 - v 2
    else if r.val = 1 then v 0
    else if r.val = 2 then v 1
    else v 2

  have hStdBary_cases : ∀ u : R3,
      fc1sbStdBary u 0 = 1 - u 0 - u 1 - u 2 ∧
      fc1sbStdBary u 1 = u 0 ∧
      fc1sbStdBary u 2 = u 1 ∧
      fc1sbStdBary u 3 = u 2 := fun _ => ⟨rfl, rfl, rfl, rfl⟩

  have hδBary_zero : ∀ r : Fin 4, δBary 0 r = 0 := by
    intro r; dsimp [δBary]; split_ifs <;> simp

  have hStdBary_add : ∀ (x v : R3) (r : Fin 4),
      fc1sbStdBary (x + v) r = fc1sbStdBary x r + δBary v r := by
    intro x v r
    fin_cases r <;> simp [fc1sbStdBary, δBary, PiLp.add_apply] <;> ring

  have hStdBary_sub : ∀ (x y : R3) (r : Fin 4),
      fc1sbStdBary x r - fc1sbStdBary y r = δBary (x - y) r := by
    intro x y r
    fin_cases r <;> simp [fc1sbStdBary, δBary, PiLp.sub_apply] <;> ring

  have hStdBary_aff : ∀ (a b : ℝ) (x y : R3) (r : Fin 4), a + b = 1 →
      fc1sbStdBary (a • x + b • y) r = a * fc1sbStdBary x r + b * fc1sbStdBary y r := by
    intro a b x y r hab
    fin_cases r
    · change 1 - (a • x + b • y) 0 - (a • x + b • y) 1 - (a • x + b • y) 2 =
        a * (1 - x 0 - x 1 - x 2) + b * (1 - y 0 - y 1 - y 2)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc 1 - (a * x 0 + b * y 0) - (a * x 1 + b * y 1) - (a * x 2 + b * y 2)
          = (a + b) - (a * x 0 + b * y 0) - (a * x 1 + b * y 1) - (a * x 2 + b * y 2) := by
              rw [hab]
        _ = a * (1 - x 0 - x 1 - x 2) + b * (1 - y 0 - y 1 - y 2) := by ring
    · simp [fc1sbStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp [fc1sbStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp [fc1sbStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

  have hδBary_sum : ∀ v : R3, ∑ r : Fin 4, δBary v r = 0 := by
    intro v
    rw [Fin.sum_univ_four]
    dsimp [δBary]
    ring

  have hδBary_smul : ∀ (c : ℝ) (v : R3) (r : Fin 4), δBary (c • v) r = c * δBary v r := by
    intro c v r
    fin_cases r <;> simp [δBary, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hδBary_ext : ∀ {u₁ u₂ : R3}, (∀ r : Fin 4, δBary u₁ r = δBary u₂ r) → u₁ = u₂ := by
    intro u₁ u₂ h
    ext i
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · exact h 1
    · exact h 2
    · exact h 3
    · omega

  have hδBary_bound : ∀ (v : R3) (r : Fin 4), |δBary v r| ≤ 3 * ‖v‖ := by
    intro v r
    have h0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have h1 : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    have h2 : |v 2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 2
    have hnn : 0 ≤ ‖v‖ := norm_nonneg v
    rcases abs_le.mp h0 with ⟨h0a, h0b⟩
    rcases abs_le.mp h1 with ⟨h1a, h1b⟩
    rcases abs_le.mp h2 with ⟨h2a, h2b⟩
    dsimp [δBary]
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hCorner_bary : ∀ r s : Fin 4,
      fc1sbStdBary (fc1sbStdCorner r) s = if s = r then 1 else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [fc1sbStdBary, fc1sbStdCorner, BraidClosure.mkR3]

  have hCorner_mem_tet : ∀ r : Fin 4, fc1sbStdCorner r ∈ stdTetSet3 := by
    intro r
    fin_cases r <;> simp [stdTetSet3, fc1sbStdCorner, BraidClosure.mkR3]

  have hδBary_corner_sub : ∀ r₁ r₂ m : Fin 4,
      δBary (fc1sbStdCorner r₁ - fc1sbStdCorner r₂) m =
        (if m = r₁ then 1 else 0) - (if m = r₂ then 1 else 0) := by
    intro r₁ r₂ m
    rw [← hStdBary_sub, hCorner_bary, hCorner_bary]

  have hMemStdTet_iff : ∀ u : R3, u ∈ stdTetSet3 ↔ ∀ r : Fin 4, 0 ≤ fc1sbStdBary u r := by
    intro u
    constructor
    · rintro ⟨h0, h1, h2, hsum⟩ r
      fin_cases r
      · change 0 ≤ 1 - u 0 - u 1 - u 2; linarith
      · change 0 ≤ u 0; exact h0
      · change 0 ≤ u 1; exact h1
      · change 0 ≤ u 2; exact h2
    · intro h
      have h0 : 0 ≤ 1 - u 0 - u 1 - u 2 := h 0
      have h1 : 0 ≤ u 0 := h 1
      have h2 : 0 ≤ u 1 := h 2
      have h3 : 0 ≤ u 2 := h 3
      exact ⟨h1, h2, h3, by linarith⟩

  have hMemOpenTet_iff : ∀ u : R3, u ∈ wtOpenTet3 ↔ ∀ r : Fin 4, 0 < fc1sbStdBary u r := by
    intro u
    constructor
    · rintro ⟨h0, h1, h2, hsum⟩ r
      fin_cases r
      · change 0 < 1 - u 0 - u 1 - u 2; linarith
      · change 0 < u 0; exact h0
      · change 0 < u 1; exact h1
      · change 0 < u 2; exact h2
    · intro h
      have h0 : 0 < 1 - u 0 - u 1 - u 2 := h 0
      have h1 : 0 < u 0 := h 1
      have h2 : 0 < u 1 := h 2
      have h3 : 0 < u 2 := h 3
      exact ⟨h1, h2, h3, by linarith⟩

  have hStdTet_sub_cube2 : stdTetSet3 ⊆ closedCube3 2 := by
    rintro u ⟨h0, h1, h2, hsum⟩ ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · change |u 0| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 1| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 2| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · omega

  have hStdTet_norm_le2 : ∀ u ∈ stdTetSet3, ‖u‖ ≤ 2 := by
    rintro u ⟨h0, h1, h2, hsum⟩
    have hnsq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnsq
    have e0 : ‖u.ofLp 0‖ ^ 2 = (u 0) ^ 2 := by simp [Real.norm_eq_abs]
    have e1 : ‖u.ofLp 1‖ ^ 2 = (u 1) ^ 2 := by simp [Real.norm_eq_abs]
    have e2 : ‖u.ofLp 2‖ ^ 2 = (u 2) ^ 2 := by simp [Real.norm_eq_abs]
    have hs0 : (u 0) ^ 2 ≤ 1 := by nlinarith
    have hs1 : (u 1) ^ 2 ≤ 1 := by nlinarith
    have hs2 : (u 2) ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  
  have hInnerR3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have hInnerMkR3 : ∀ (a b c : ℝ) (v : R3),
      inner ℝ (BraidClosure.mkR3 a b c) v = a * v 0 + b * v 1 + c * v 2 := by
    intro a b c v
    rw [hInnerR3]
    simp [BraidClosure.mkR3]

  
  have hEmbedApply : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) (j : Fin K₁.n),
      zhStdTetEmbed K₁.n t u j =
        (1 - u 0 - u 1 - u 2) * (if j = t.1 then 1 else 0) +
        u 0 * (if j = t.2.1 then 1 else 0) +
        u 1 * (if j = t.2.2.1 then 1 else 0) +
        u 2 * (if j = t.2.2.2 then 1 else 0) := by
    intro t u j
    dsimp [zhStdTetEmbed, zhTetBaryComb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]

  have hSingleSum1 : ∀ v : Fin K₁.n, (∑ j : Fin K₁.n, (if j = v then (1 : ℝ) else 0)) = 1 := by
    intro v
    simp

  have hEmbedSum1 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j = 1 := by
    intro t u
    simp_rw [hEmbedApply t u, Finset.sum_add_distrib, ← Finset.mul_sum, hSingleSum1]
    ring

  have hPullEval : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (α : Fin K₁.n → ℝ) (u : R3),
      zhRefEvalLin α (zhStdTetEmbed K₁.n t u) =
        inner ℝ (zhRefPullPlane t α).1 u - (zhRefPullPlane t α).2 := by
    intro t α u
    have hTerm : ∀ (c : ℝ) (v : Fin K₁.n),
        (∑ j : Fin K₁.n, α j * (c * (if j = v then 1 else 0))) = c * α v := by
      intro c v
      have h1 : (fun j : Fin K₁.n => α j * (c * (if j = v then 1 else 0))) =
          (fun j : Fin K₁.n => if j = v then c * α v else 0) := by
        funext j; split_ifs with hj <;> [subst hj; skip] <;> ring
      rw [h1]
      simp
    unfold zhRefEvalLin
    simp_rw [hEmbedApply t u, mul_add, Finset.sum_add_distrib, hTerm]
    dsimp [zhRefPullPlane]
    rw [hInnerMkR3]
    ring

  have hEmbedAvg : ∀ {β : Type} (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (V₀ : Finset β) (g : β → R3), V₀.Nonempty →
      zhStdTetEmbed K₁.n t (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) =
        ((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, zhStdTetEmbed K₁.n t (g a) := by
    intro β t V₀ g hne
    have hcard_ne : (V₀.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    have hLpSum : ∀ i : Fin 3, (∑ a ∈ V₀, g a) i = ∑ a ∈ V₀, g a i := by
      intro i
      change (WithLp.ofLp (∑ a ∈ V₀, g a)) i = ∑ a ∈ V₀, (WithLp.ofLp (g a)) i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    ext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hEmbedApply]
    simp only [PiLp.smul_apply, smul_eq_mul, hLpSum]
    have h1 : (V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, (1 : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_ne]
    simp_rw [hEmbedApply t _ j]
    calc ((1 - (V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 0) -
            (V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 1) -
            (V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 2)) * (if j = t.1 then 1 else 0) +
          ((V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 0)) * (if j = t.2.1 then 1 else 0) +
          ((V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 1)) * (if j = t.2.2.1 then 1 else 0) +
          ((V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 2)) * (if j = t.2.2.2 then 1 else 0))
        = (((V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, (1 : ℝ)) -
            (V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 0) -
            (V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 1) -
            (V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 2)) * (if j = t.1 then 1 else 0) +
          ((V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 0)) * (if j = t.2.1 then 1 else 0) +
          ((V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 1)) * (if j = t.2.2.1 then 1 else 0) +
          ((V₀.card : ℝ)⁻¹ * (∑ a ∈ V₀, g a 2)) * (if j = t.2.2.2 then 1 else 0)) := by
            rw [h1]
      _ = (V₀.card : ℝ)⁻¹ * (
            (∑ a ∈ V₀, (1 : ℝ)) * (if j = t.1 then 1 else 0) -
            (∑ a ∈ V₀, g a 0) * (if j = t.1 then 1 else 0) -
            (∑ a ∈ V₀, g a 1) * (if j = t.1 then 1 else 0) -
            (∑ a ∈ V₀, g a 2) * (if j = t.1 then 1 else 0) +
            (∑ a ∈ V₀, g a 0) * (if j = t.2.1 then 1 else 0) +
            (∑ a ∈ V₀, g a 1) * (if j = t.2.2.1 then 1 else 0) +
            (∑ a ∈ V₀, g a 2) * (if j = t.2.2.2 then 1 else 0)) := by ring
      _ = (V₀.card : ℝ)⁻¹ * ∑ x ∈ V₀,
            ((1 - g x 0 - g x 1 - g x 2) * (if j = t.1 then 1 else 0) +
             g x 0 * (if j = t.2.1 then 1 else 0) +
             g x 1 * (if j = t.2.2.1 then 1 else 0) +
             g x 2 * (if j = t.2.2.2 then 1 else 0)) := by
            congr 1
            simp_rw [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]

  have hMemTetFinset_iff : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (v : Fin K₁.n),
      v ∈ zhTetFinset t ↔ ∃ r : Fin 4, fc1sbTetSlot t r = v := by
    intro t v
    constructor
    · intro hv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨r, rfl⟩
      fin_cases r <;> simp [fc1sbTetSlot, zhTetFinset]

  have hSlotInj : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      (zhTetFinset t).card = 4 → Function.Injective (fc1sbTetSlot t) := by
    intro t hc4 r₁ r₂ hEq
    by_contra hne
    have hSub : zhTetFinset t ⊆ ((Finset.univ : Finset (Fin 4)).erase r₁).image (fc1sbTetSlot t) := by
      intro v hv
      obtain ⟨r, rfl⟩ := (hMemTetFinset_iff t v).mp hv
      by_cases hr : r = r₁
      · subst hr
        rw [hEq]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ r₂⟩)
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
    have hle1 : (zhTetFinset t).card ≤
        (((Finset.univ : Finset (Fin 4)).erase r₁).image (fc1sbTetSlot t)).card :=
      Finset.card_le_card hSub
    have hle2 : (((Finset.univ : Finset (Fin 4)).erase r₁).image (fc1sbTetSlot t)).card ≤
        ((Finset.univ : Finset (Fin 4)).erase r₁).card := Finset.card_image_le
    have hc_er : ((Finset.univ : Finset (Fin 4)).erase r₁).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₁)]
      simp
    omega

  have hEmbedSlot : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      (zhTetFinset t).card = 4 →
      ∀ (u : R3) (r : Fin 4), zhStdTetEmbed K₁.n t u (fc1sbTetSlot t r) = fc1sbStdBary u r := by
    intro t hc4 u ⟨r, hr⟩
    have hInj := hSlotInj hc4
    have h01 : t.1 ≠ t.2.1 := fun h => by have := @hInj 0 1 h; omega
    have h02 : t.1 ≠ t.2.2.1 := fun h => by have := @hInj 0 2 h; omega
    have h03 : t.1 ≠ t.2.2.2 := fun h => by have := @hInj 0 3 h; omega
    have h12 : t.2.1 ≠ t.2.2.1 := fun h => by have := @hInj 1 2 h; omega
    have h13 : t.2.1 ≠ t.2.2.2 := fun h => by have := @hInj 1 3 h; omega
    have h23 : t.2.2.1 ≠ t.2.2.2 := fun h => by have := @hInj 2 3 h; omega
    rw [hEmbedApply]
    rcases r with _ | _ | _ | _ | r
    · dsimp [fc1sbTetSlot, fc1sbStdBary]; simp [h01, h02, h03]
    · dsimp [fc1sbTetSlot, fc1sbStdBary]; simp [Ne.symm h01, h12, h13]
    · dsimp [fc1sbTetSlot, fc1sbStdBary]; simp [Ne.symm h02, Ne.symm h12, h23]
    · dsimp [fc1sbTetSlot, fc1sbStdBary]; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]
    · omega

  have hEmbedOut : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) (j : Fin K₁.n),
      j ∉ zhTetFinset t → zhStdTetEmbed K₁.n t u j = 0 := by
    intro t u j hj
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases hj with ⟨h1, h2, h3, h4⟩
    rw [hEmbedApply]
    simp [h1, h2, h3, h4]

  have hCoordProjLeft : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      (zhTetFinset t).card = 4 →
      ∀ u : R3, fc1sbTetCoordProj t (zhStdTetEmbed K₁.n t u) = u := by
    intro t hc4 u
    have e1 : zhStdTetEmbed K₁.n t u t.2.1 = u 0 := hEmbedSlot hc4 u 1
    have e2 : zhStdTetEmbed K₁.n t u t.2.2.1 = u 1 := hEmbedSlot hc4 u 2
    have e3 : zhStdTetEmbed K₁.n t u t.2.2.2 = u 2 := hEmbedSlot hc4 u 3
    ext i
    fin_cases i <;> simp [fc1sbTetCoordProj, BraidClosure.mkR3, e1, e2, e3]

  have hEmbedSimplex : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      ∀ u ∈ stdTetSet3, zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t u hu
    rcases hu with ⟨h0, h1, h2, hsum⟩
    refine ⟨?_, hEmbedSum1 t u, fun j hj => hEmbedOut t u j hj⟩
    intro j
    rw [hEmbedApply]
    have ha : 0 ≤ (1 - u 0 - u 1 - u 2) * (if j = t.1 then 1 else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> norm_num)
    have hb : 0 ≤ u 0 * (if j = t.2.1 then 1 else 0) :=
      mul_nonneg h0 (by split_ifs <;> norm_num)
    have hc : 0 ≤ u 1 * (if j = t.2.2.1 then 1 else 0) :=
      mul_nonneg h1 (by split_ifs <;> norm_num)
    have hd : 0 ≤ u 2 * (if j = t.2.2.2 then 1 else 0) :=
      mul_nonneg h2 (by split_ifs <;> norm_num)
    linarith

  have hCoordProjRight : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      (zhTetFinset t).card = 4 →
      ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        fc1sbTetCoordProj t w ∈ stdTetSet3 ∧
        zhStdTetEmbed K₁.n t (fc1sbTetCoordProj t w) = w := by
    intro t hc4 w hw
    rcases hw with ⟨hwnn, hwsum, hwout⟩
    have hInj := hSlotInj hc4
    have hTetEq : zhTetFinset t = Finset.univ.image (fc1sbTetSlot t) := by
      ext j
      rw [hMemTetFinset_iff]
      simp
    have hSumSlots : ∑ j ∈ zhTetFinset t, w j =
        w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 := by
      rw [hTetEq, Finset.sum_image (fun r₁ _ r₂ _ h => hInj h), Fin.sum_univ_four]
      rfl
    have hSumSub : ∑ j ∈ zhTetFinset t, w j = ∑ j : Fin K₁.n, w j :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hwout j hj)
    have hSum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      linarith
    let u := fc1sbTetCoordProj t w
    have hu0 : u 0 = w t.2.1 := by simp [u, fc1sbTetCoordProj, BraidClosure.mkR3]
    have hu1 : u 1 = w t.2.2.1 := by simp [u, fc1sbTetCoordProj, BraidClosure.mkR3]
    have hu2 : u 2 = w t.2.2.2 := by simp [u, fc1sbTetCoordProj, BraidClosure.mkR3]
    have hu_tet : u ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hu0]; exact hwnn t.2.1
      · rw [hu1]; exact hwnn t.2.2.1
      · rw [hu2]; exact hwnn t.2.2.2
      · rw [hu0, hu1, hu2]; linarith [hwnn t.1]
    refine ⟨hu_tet, ?_⟩
    ext j
    by_cases hj : j ∈ zhTetFinset t
    · obtain ⟨r, rfl⟩ := (hMemTetFinset_iff t j).mp hj
      rw [hEmbedSlot hc4 u r]
      fin_cases r
      · change 1 - u 0 - u 1 - u 2 = w t.1
        rw [hu0, hu1, hu2]
        linarith
      · exact hu0
      · exact hu1
      · exact hu2
    · rw [hEmbedOut t u j hj, hwout j hj]

  
  let coordFunc : Fin K₁.n → ℕ → (Fin K₁.n → ℝ) :=
    fun v k j => (if j = v then (M_grid : ℝ) else 0) - (k : ℝ)

  have hCoordFuncMem : ∀ (v : Fin K₁.n) (k : ℕ), k ≤ M_grid → coordFunc v k ∈ ℒ := by
    intro v k hk
    apply hCoordSub
    unfold zhRefCoordFuncs
    refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

  have hCoordEval0 : ∀ (v : Fin K₁.n) (z : Fin K₁.n → ℝ),
      zhRefEvalLin (coordFunc v 0) z = (M_grid : ℝ) * z v := by
    intro v z
    unfold zhRefEvalLin
    have hEq : (fun j : Fin K₁.n => coordFunc v 0 j * z j) =
        (fun j : Fin K₁.n => if j = v then (M_grid : ℝ) * z v else 0) := by
      funext j
      dsimp [coordFunc]
      split_ifs with hj
      · subst hj; simp
      · simp
    rw [hEq]
    simp

  have hCoordEvalSum1 : ∀ (v : Fin K₁.n) (k : ℕ) (z : Fin K₁.n → ℝ),
      ∑ j : Fin K₁.n, z j = 1 →
      zhRefEvalLin (coordFunc v k) z = (M_grid : ℝ) * z v - (k : ℝ) := by
    intro v k z hsum
    unfold zhRefEvalLin
    have hEq : (fun j : Fin K₁.n => coordFunc v k j * z j) =
        (fun j : Fin K₁.n => (if j = v then (M_grid : ℝ) * z v else 0) - (k : ℝ) * z j) := by
      funext j
      dsimp [coordFunc]
      split_ifs with hj
      · subst hj; ring
      · ring
    simp_rw [hEq, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp

  
  have hC5 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 →
      HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) := by
    intro t _ht _hc4
    refine ⟨by norm_num, by omega, ?_, fun p hp => List.mem_append_left _ hp⟩
    intro p hp
    unfold zhRefTetPlanes at hp
    rcases List.mem_append.mp hp with hgrid | hfilt
    · simp only [arrGridPlanes, List.mem_flatMap, List.mem_map] at hgrid
      obtain ⟨j, _, _, _, hp_eq⟩ := hgrid
      intro hzero
      have hp1 : p.1 = arrAxisVec j := (congrArg Prod.fst hp_eq).symm
      rw [hp1] at hzero
      have hj1 : (arrAxisVec j) j = 1 := by
        fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3]
      have hj0 : (arrAxisVec j) j = 0 := by rw [hzero]; simp
      linarith
    · exact @of_decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) (List.mem_filter.mp hfilt).2

  
  have hFacetPlane : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t ∈ K₁.tets →
      ∀ r : Fin 4,
      ∃ i_r : Fin (zhRefTetPlanes M_grid ℒ t).length,
        let p_r := (zhRefTetPlanes M_grid ℒ t)[i_r.val]'i_r.isLt
        p_r.1 ≠ 0 ∧
        (∀ x : R3, inner ℝ p_r.1 x - p_r.2 = (M_grid : ℝ) * fc1sbStdBary x r) ∧
        (∀ v : R3, inner ℝ p_r.1 v = (M_grid : ℝ) * δBary v r) := by
    intro t ht r
    have hc4 := hCard4 t ht
    let α_r := coordFunc (fc1sbTetSlot t r) 0
    have hα_mem : α_r ∈ ℒ := hCoordFuncMem (fc1sbTetSlot t r) 0 (Nat.zero_le _)
    let p_r := zhRefPullPlane t α_r
    have hp_eval : ∀ x : R3, inner ℝ p_r.1 x - p_r.2 = (M_grid : ℝ) * fc1sbStdBary x r := by
      intro x
      rw [← hPullEval t α_r x, hCoordEval0, hEmbedSlot hc4 x r]
    have hp_dir : ∀ v : R3, inner ℝ p_r.1 v = (M_grid : ℝ) * δBary v r := by
      intro v
      have h1 := hp_eval v
      have h0 := hp_eval 0
      rw [inner_zero_right] at h0
      have hsub : inner ℝ p_r.1 v = (inner ℝ p_r.1 v - p_r.2) - (0 - p_r.2) := by ring
      rw [hsub, h1, h0, ← mul_sub, hStdBary_sub, sub_zero]
    have hp_ne : p_r.1 ≠ 0 := by
      intro hzero
      fin_cases r
      · have h := hp_dir (BraidClosure.mkR3 1 0 0)
        rw [hzero, inner_zero_left] at h
        dsimp [δBary] at h
        simp [BraidClosure.mkR3] at h
        omega
      · have h := hp_dir (BraidClosure.mkR3 1 0 0)
        rw [hzero, inner_zero_left] at h
        dsimp [δBary] at h
        have hv0 : (BraidClosure.mkR3 1 0 0) 0 = 1 := by simp [BraidClosure.mkR3]
        rw [hv0] at h
        linarith
      · have h := hp_dir (BraidClosure.mkR3 0 1 0)
        rw [hzero, inner_zero_left] at h
        dsimp [δBary] at h
        have hv1 : (BraidClosure.mkR3 0 1 0) 1 = 1 := by simp [BraidClosure.mkR3]
        rw [hv1] at h
        linarith
      · have h := hp_dir (BraidClosure.mkR3 0 0 1)
        rw [hzero, inner_zero_left] at h
        dsimp [δBary] at h
        have hv2 : (BraidClosure.mkR3 0 0 1) 2 = 1 := by simp [BraidClosure.mkR3]
        rw [hv2] at h
        linarith
    have hp_mem : p_r ∈ zhRefTetPlanes M_grid ℒ t := by
      unfold zhRefTetPlanes
      exact List.mem_append_right _
        (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α_r, hα_mem, rfl⟩,
          @decide_eq_true (p_r.1 ≠ 0) (Classical.propDecidable _) hp_ne⟩)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_mem
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    dsimp only
    rw [hidx_eq]
    exact ⟨hp_ne, hp_eval, hp_dir⟩

  
  let realSign3 : ℝ → Fin 3 := fun d =>
    if d < 0 then 0 else if d = 0 then 1 else 2

  have hPtSign_eq : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      arrPtSign planes x i =
        realSign3 (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2) := by
    intro planes x i
    dsimp [arrPtSign, realSign3]
    have hlt : (inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2) ↔
        (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 < 0) := sub_lt_zero.symm
    have heq : (inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2) ↔
        (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 = 0) := sub_eq_zero.symm
    by_cases h1 : inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2
    · have h1' := hlt.mp h1; simp [h1, h1']
    · by_cases h2 : inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2
      · have h1' : ¬ (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 < 0) :=
          fun hc => h1 (hlt.mpr hc)
        have h2' := heq.mp h2
        simp [h1, h1', h2, h2']
      · have h1' : ¬ (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 < 0) :=
          fun hc => h1 (hlt.mpr hc)
        have h2' : ¬ (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 = 0) :=
          fun hc => h2 (heq.mpr hc)
        simp [h1, h1', h2, h2']

  have hRealSign_scale : ∀ {c : ℝ} (d : ℝ), 0 < c → realSign3 (c * d) = realSign3 d := by
    intro c d hc
    dsimp [realSign3]
    have hlt : c * d < 0 ↔ d < 0 := ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hc h⟩
    have heq : c * d = 0 ↔ d = 0 := mul_eq_zero_iff_left (ne_of_gt hc)
    by_cases h1 : d < 0
    · have h1' := hlt.mpr h1; simp [h1, h1']
    · by_cases h2 : d = 0
      · have h1' : ¬ (c * d < 0) := fun h => h1 (hlt.mp h)
        have h2' := heq.mpr h2
        simp [h1, h1', h2, h2']
      · have h1' : ¬ (c * d < 0) := fun h => h1 (hlt.mp h)
        have h2' : ¬ (c * d = 0) := fun h => h2 (heq.mp h)
        simp [h1, h1', h2, h2']

  
  have hC6 : ∀ t ∈ K₁.tets, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
      arrSignLe (arrPtSign (zhRefTetPlanes M_grid ℒ t) u)
                (arrPtSign (zhRefTetPlanes M_grid ℒ t) u') ↔
      arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u))
                (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u')) := by
    intro t ht u hu u' hu'
    have hc4 := hCard4 t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    constructor
    · intro hLoc idx
      let α := ℒ[idx.val]'idx.isLt
      let p := zhRefPullPlane t α
      have heu : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u) idx =
          realSign3 (inner ℝ p.1 u - p.2) := by
        change realSign3 (zhRefEvalLin α (zhStdTetEmbed K₁.n t u)) = _
        rw [hPullEval t α u]
      have heu' : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u') idx =
          realSign3 (inner ℝ p.1 u' - p.2) := by
        change realSign3 (zhRefEvalLin α (zhStdTetEmbed K₁.n t u')) = _
        rw [hPullEval t α u']
      rw [heu, heu']
      by_cases hp0 : p.1 = 0
      · left; simp only [hp0, inner_zero_left]
      · have hp_mem : p ∈ planes_t := by
          unfold planes_t zhRefTetPlanes
          exact List.mem_append_right _
            (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α, List.getElem_mem idx.isLt, rfl⟩,
              @decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hp0⟩)
        obtain ⟨k_p, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hp_mem
        have hstep := hLoc ⟨k_p, hk_lt⟩
        rw [hPtSign_eq, hPtSign_eq] at hstep
        dsimp only [planes_t] at hstep hk_eq
        rw [hk_eq] at hstep
        exact hstep
    · intro hGlob i_p
      let p := planes_t[i_p.val]'i_p.isLt
      have hp_mem : p ∈ planes_t := List.getElem_mem i_p.isLt
      rw [hPtSign_eq, hPtSign_eq]
      change realSign3 (inner ℝ p.1 u - p.2) = realSign3 (inner ℝ p.1 u' - p.2) ∨
        realSign3 (inner ℝ p.1 u - p.2) = 1
      rcases List.mem_append.mp hp_mem with hgrid | hfilt
      · unfold arrGridPlanes at hgrid
        obtain ⟨j, _, hk_map1⟩ := List.mem_flatMap.mp hgrid
        obtain ⟨k_real, hk_map2, hkp_eq⟩ := List.mem_map.mp hk_map1
        have hk_ex : ∃ k < 2 * (2 * M_grid) + 1, (k : ℝ) = k_real := by
          simpa [eq_comm] using hk_map2
        obtain ⟨k, hk_lt, rfl⟩ := hk_ex
        have hp1 : p.1 = arrAxisVec j := (Prod.ext_iff.mp hkp_eq).1.symm
        have hp2 : p.2 = -2 + (k : ℝ) * (2 / ((2 * M_grid : ℕ) : ℝ)) :=
          (Prod.ext_iff.mp hkp_eq).2.symm
        have hp2_simp : p.2 = ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ) := by
          rw [hp2]
          push_cast
          field_simp [hM_ne]
          ring
        have hAxis : ∀ x : R3, inner ℝ (arrAxisVec j) x = x j := by
          intro x
          fin_cases j <;> dsimp [arrAxisVec] <;> rw [hInnerMkR3] <;> simp
        have huj_bounds : 0 ≤ u j ∧ u j ≤ 1 := by
          rcases hu with ⟨h0, h1, h2, hs⟩
          fin_cases j
          · change 0 ≤ u 0 ∧ u 0 ≤ 1; exact ⟨h0, by linarith⟩
          · change 0 ≤ u 1 ∧ u 1 ≤ 1; exact ⟨h1, by linarith⟩
          · change 0 ≤ u 2 ∧ u 2 ≤ 1; exact ⟨h2, by linarith⟩
        have hu'j_bounds : 0 ≤ u' j ∧ u' j ≤ 1 := by
          rcases hu' with ⟨h0, h1, h2, hs⟩
          fin_cases j
          · change 0 ≤ u' 0 ∧ u' 0 ≤ 1; exact ⟨h0, by linarith⟩
          · change 0 ≤ u' 1 ∧ u' 1 ≤ 1; exact ⟨h1, by linarith⟩
          · change 0 ≤ u' 2 ∧ u' 2 ≤ 1; exact ⟨h2, by linarith⟩
        rw [hp1, hAxis u, hAxis u']
        by_cases hk_lo : k < 2 * M_grid
        · have hk_r : (k : ℝ) < 2 * (M_grid : ℝ) := by exact_mod_cast hk_lo
          have hp2_neg : p.2 < 0 := by
            rw [hp2_simp]
            exact div_neg_of_neg_of_pos (by linarith) hM_pos
          have hpos_u : 0 < u j - p.2 := by linarith [huj_bounds.1]
          have hpos_u' : 0 < u' j - p.2 := by linarith [hu'j_bounds.1]
          have hs_u : realSign3 (u j - p.2) = 2 := by
            dsimp [realSign3]
            rw [if_neg (by linarith), if_neg (by linarith)]
          have hs_u' : realSign3 (u' j - p.2) = 2 := by
            dsimp [realSign3]
            rw [if_neg (by linarith), if_neg (by linarith)]
          left; rw [hs_u, hs_u']
        · by_cases hk_hi : 3 * M_grid < k
          · have hk_r : 3 * (M_grid : ℝ) < (k : ℝ) := by exact_mod_cast hk_hi
            have hp2_gt1 : 1 < p.2 := by
              rw [hp2_simp, lt_div_iff₀ hM_pos]
              linarith
            have hneg_u : u j - p.2 < 0 := by linarith [huj_bounds.2]
            have hneg_u' : u' j - p.2 < 0 := by linarith [hu'j_bounds.2]
            have hs_u : realSign3 (u j - p.2) = 0 := by
              dsimp [realSign3]; rw [if_pos hneg_u]
            have hs_u' : realSign3 (u' j - p.2) = 0 := by
              dsimp [realSign3]; rw [if_pos hneg_u']
            left; rw [hs_u, hs_u']
          · let m : ℕ := k - 2 * M_grid
            have hm_le : m ≤ M_grid := by omega
            have hm_eq : (m : ℝ) = (k : ℝ) - 2 * (M_grid : ℝ) := by
              have hge : 2 * M_grid ≤ k := by omega
              have hnat : m + 2 * M_grid = k := Nat.sub_add_cancel hge
              have hr : (m : ℝ) + 2 * (M_grid : ℝ) = (k : ℝ) := by exact_mod_cast hnat
              linarith
            let r_j : Fin 4 := ⟨j.val + 1, by omega⟩
            have hBaryRj : ∀ x : R3, fc1sbStdBary x r_j = x j := by
              intro x
              fin_cases j <;> rfl
            let v_j := fc1sbTetSlot t r_j
            let α := coordFunc v_j m
            have hα_mem : α ∈ ℒ := hCoordFuncMem v_j m hm_le
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hα_mem
            have hEvalScale : ∀ x : R3,
                zhRefEvalLin α (zhStdTetEmbed K₁.n t x) = (M_grid : ℝ) * (x j - p.2) := by
              intro x
              rw [hCoordEvalSum1 v_j m _ (hEmbedSum1 t x), hEmbedSlot hc4 x r_j,
                hBaryRj x, hp2_simp, ← hm_eq]
              field_simp [hM_ne]
            have hg := hGlob ⟨idx, hidx_lt⟩
            change realSign3 (zhRefEvalLin (ℒ[idx]'hidx_lt) (zhStdTetEmbed K₁.n t u)) =
                realSign3 (zhRefEvalLin (ℒ[idx]'hidx_lt) (zhStdTetEmbed K₁.n t u')) ∨
              realSign3 (zhRefEvalLin (ℒ[idx]'hidx_lt) (zhStdTetEmbed K₁.n t u)) = 1 at hg
            rw [hidx_eq, hEvalScale u, hEvalScale u',
              hRealSign_scale _ hM_pos, hRealSign_scale _ hM_pos] at hg
            exact hg
      · obtain ⟨α, hα_mem, hα_pull⟩ := List.mem_map.mp (List.mem_filter.mp hfilt).1
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hα_mem
        have hg := hGlob ⟨idx, hidx_lt⟩
        change realSign3 (zhRefEvalLin (ℒ[idx]'hidx_lt) (zhStdTetEmbed K₁.n t u)) =
            realSign3 (zhRefEvalLin (ℒ[idx]'hidx_lt) (zhStdTetEmbed K₁.n t u')) ∨
          realSign3 (zhRefEvalLin (ℒ[idx]'hidx_lt) (zhStdTetEmbed K₁.n t u)) = 1 at hg
        rw [hidx_eq, hPullEval t α u, hPullEval t α u', hα_pull] at hg
        exact hg

  
  have hC7 : ∀ t ∈ K₁.tets, ∀ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ stdTetSet3 ↔
        arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ ⊆ stdTetSet3) ∧
      (∀ r : Fin 4,
        fc1sbStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r = 0 ↔
          ∀ x ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ, fc1sbStdBary x r = 0) := by
    intro t ht τ hτ
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht (hCard4 t ht))
    let b := arrBary planes_t 2 τ
    have hb_rel : b ∈ arrRelInt planes_t 2 τ :=
      (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ).2.2.1
    have hb_cl : b ∈ arrClosedFace planes_t 2 τ :=
      (hSpec.2.2.2.2.1 τ hτ b hb_rel.1).mpr (by rw [hb_rel.2]; exact hSpec.1 τ)
    constructor
    · constructor
      · intro hb_tet x hx
        rw [hMemStdTet_iff] at hb_tet ⊢
        intro r
        obtain ⟨i_r, _, hp_eval, _⟩ := hFacetPlane ht r
        let p_r := planes_t[i_r.val]'i_r.isLt
        have hbr : 0 ≤ (M_grid : ℝ) * fc1sbStdBary b r := mul_nonneg (le_of_lt hM_pos) (hb_tet r)
        have hτ_ne0 : τ i_r ≠ 0 := by
          rw [← hb_rel.2]
          dsimp [arrPtSign]
          have hge : p_r.2 ≤ inner ℝ p_r.1 b := by linarith [hp_eval b]
          rw [if_neg (not_lt.mpr hge)]
          split_ifs <;> decide
        have hx_ge : p_r.2 ≤ inner ℝ p_r.1 x := (hx.2 i_r).2 hτ_ne0
        have hprod_nn : 0 ≤ (M_grid : ℝ) * fc1sbStdBary x r := by linarith [hp_eval x]
        exact nonneg_of_mul_nonneg_right hprod_nn hM_pos
      · intro hSub
        exact hSub hb_cl
    · intro r
      constructor
      · intro hb0 x hx
        obtain ⟨i_r, _, hp_eval, _⟩ := hFacetPlane ht r
        let p_r := planes_t[i_r.val]'i_r.isLt
        have hb_eq : inner ℝ p_r.1 b = p_r.2 := by
          have := hp_eval b; rw [hb0, mul_zero] at this; linarith
        have hτ_eq1 : τ i_r = 1 := by
          rw [← hb_rel.2]
          dsimp [arrPtSign]
          rw [if_neg (by linarith), if_pos hb_eq]
        have hx_le : inner ℝ p_r.1 x ≤ p_r.2 := (hx.2 i_r).1 (by rw [hτ_eq1]; decide)
        have hx_ge : p_r.2 ≤ inner ℝ p_r.1 x := (hx.2 i_r).2 (by rw [hτ_eq1]; decide)
        have hprod0 : (M_grid : ℝ) * fc1sbStdBary x r = 0 := by linarith [hp_eval x]
        exact (mul_eq_zero.mp hprod0).resolve_left hM_ne
      · intro hAll
        exact hAll b hb_cl

  
  have hC15 : ∀ t ∈ K₁.tets,
      ∀ τ_a ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      ∀ τ_b ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      arrSignLe τ_a τ_b →
      arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_b ∈ stdTetSet3 →
      dist (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_a))
           (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_b)) < δ_mesh := by
    intro t ht τ_a hτ_a τ_b hτ_b hLe _hb_tet
    have hc4 := hCard4 t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht hc4)
    let u_a := arrBary planes_t 2 τ_a
    let u_b := arrBary planes_t 2 τ_b
    have hua_rel : u_a ∈ arrRelInt planes_t 2 τ_a :=
      (hSpec.2.2.2.2.2.2.2.2.2.1 τ_a hτ_a).2.2.1
    have hub_rel : u_b ∈ arrRelInt planes_t 2 τ_b :=
      (hSpec.2.2.2.2.2.2.2.2.2.1 τ_b hτ_b).2.2.1
    have hua_cl_a : u_a ∈ arrClosedFace planes_t 2 τ_a :=
      (hSpec.2.2.2.2.1 τ_a hτ_a u_a hua_rel.1).mpr (by rw [hua_rel.2]; exact hSpec.1 τ_a)
    have hua_cl_b : u_a ∈ arrClosedFace planes_t 2 τ_b :=
      ((hSpec.2.2.2.2.2.1 τ_a hτ_a τ_b hτ_b).mpr hLe) hua_cl_a
    have hub_cl_b : u_b ∈ arrClosedFace planes_t 2 τ_b :=
      (hSpec.2.2.2.2.1 τ_b hτ_b u_b hub_rel.1).mpr (by rw [hub_rel.2]; exact hSpec.1 τ_b)
    have hNormLt : ‖u_a - u_b‖ < 2 * (2 / ((2 * M_grid : ℕ) : ℝ)) :=
      hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ_b hτ_b u_a hua_cl_b u_b hub_cl_b
    have hRhsEq : 2 * (2 / ((2 * M_grid : ℕ) : ℝ)) = 2 / (M_grid : ℝ) := by
      push_cast
      field_simp [hM_ne]
    rw [hRhsEq] at hNormLt
    have h6_lt : 6 / (M_grid : ℝ) < δ_mesh :=
      (div_lt_iff₀ hM_pos).mpr hMesh6
    rw [dist_pi_lt_iff hδ_pos]
    intro j
    rw [Real.dist_eq]
    have hCoordLe : |zhStdTetEmbed K₁.n t u_a j - zhStdTetEmbed K₁.n t u_b j| ≤
        3 * ‖u_a - u_b‖ := by
      by_cases hj : j ∈ zhTetFinset t
      · obtain ⟨r, rfl⟩ := (hMemTetFinset_iff t j).mp hj
        rw [hEmbedSlot hc4 u_a r, hEmbedSlot hc4 u_b r, hStdBary_sub]
        exact hδBary_bound (u_a - u_b) r
      · rw [hEmbedOut t u_a j hj, hEmbedOut t u_b j hj, sub_self, abs_zero]
        linarith [norm_nonneg (u_a - u_b)]
    have h3Norm : 3 * ‖u_a - u_b‖ < 6 / (M_grid : ℝ) := by
      calc 3 * ‖u_a - u_b‖
          < 3 * (2 / (M_grid : ℝ)) := by linarith
        _ = 6 / (M_grid : ℝ) := by ring
    dsimp only [u_a, u_b, planes_t] at hCoordLe h3Norm
    linarith

  
  
  
  

  have hDownSet : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t ∈ K₁.tets →
      ∀ μ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      arrBary (zhRefTetPlanes M_grid ℒ t) 2 μ ∈ stdTetSet3 →
      zhStdTetEmbed K₁.n t '' arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 μ =
        {w : Fin K₁.n → ℝ | w ∈ K₁.carrier ∧
          arrSignLe (zhRefGlobSign ℒ w)
            (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 μ)))} := by
    intro t ht μ hμ hb_tet
    have hc4 := hCard4 t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht hc4)
    let b_μ := arrBary planes_t 2 μ
    have hb_rel : b_μ ∈ arrRelInt planes_t 2 μ :=
      (hSpec.2.2.2.2.2.2.2.2.2.1 μ hμ).2.2.1
    have hSubTet : arrClosedFace planes_t 2 μ ⊆ stdTetSet3 :=
      (hC7 t ht μ hμ).1.mp hb_tet
    ext w
    constructor
    · rintro ⟨x, hx_cl, rfl⟩
      have hx_tet : x ∈ stdTetSet3 := hSubTet hx_cl
      have hw_carr : zhStdTetEmbed K₁.n t x ∈ K₁.carrier :=
        ⟨t, ht, hEmbedSimplex t x hx_tet⟩
      have hLoc : arrSignLe (arrPtSign planes_t x) (arrPtSign planes_t b_μ) := by
        rw [hb_rel.2]
        exact (hSpec.2.2.2.2.1 μ hμ x hx_cl.1).mp hx_cl
      exact ⟨hw_carr, (hC6 t ht x hx_tet b_μ hb_tet).mp hLoc⟩
    · rintro ⟨hw_carr, hGlobLe⟩
      rcases hw_carr with ⟨t_w, _ht_w, hwnn, hwsum, _⟩
      have hw_out : ∀ j ∉ zhTetFinset t, w j = 0 := by
        intro j hj
        let α_j := coordFunc j 0
        have hα_mem : α_j ∈ ℒ := hCoordFuncMem j 0 (Nat.zero_le _)
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hα_mem
        have heb0 : zhStdTetEmbed K₁.n t b_μ j = 0 := hEmbedOut t b_μ j hj
        have hSignB : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t b_μ) ⟨idx, hidx_lt⟩ = 1 := by
          unfold zhRefGlobSign
          dsimp only
          rw [hidx_eq, hCoordEval0 j, heb0, mul_zero]
          norm_num
        have hLe_idx := hGlobLe ⟨idx, hidx_lt⟩
        rw [hSignB] at hLe_idx
        have hSignW : zhRefGlobSign ℒ w ⟨idx, hidx_lt⟩ = 1 := by
          rcases hLe_idx with h | h <;> exact h
        unfold zhRefGlobSign at hSignW
        dsimp only at hSignW
        rw [hidx_eq, hCoordEval0 j] at hSignW
        by_contra hw_ne
        have hprod_ne : (M_grid : ℝ) * w j ≠ 0 := mul_ne_zero hM_ne hw_ne
        by_cases hneg : (M_grid : ℝ) * w j < 0
        · rw [if_pos hneg] at hSignW
          exact absurd hSignW (by decide)
        · rw [if_neg hneg, if_neg hprod_ne] at hSignW
          exact absurd hSignW (by decide)
      have hw_simp : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := ⟨hwnn, hwsum, hw_out⟩
      obtain ⟨hx_tet, hx_eq⟩ := hCoordProjRight hc4 w hw_simp
      let x := fc1sbTetCoordProj t w
      refine ⟨x, ?_, hx_eq⟩
      rw [← hx_eq] at hGlobLe
      have hLoc : arrSignLe (arrPtSign planes_t x) (arrPtSign planes_t b_μ) :=
        (hC6 t ht x hx_tet b_μ hb_tet).mpr hGlobLe
      rw [hb_rel.2] at hLoc
      exact (hSpec.2.2.2.2.1 μ hμ x (hStdTet_sub_cube2 hx_tet)).mpr hLoc

  
  have hRepPt_eq_bary0 : ∀ (planes : List (R3 × ℝ))
      (hSpec : ArrPosetDiamondAndCarrierSpec planes 2 (2 * M_grid))
      (ν : ArrSign planes.length),
      ν ∈ arrRealizable planes 2 → arrRank planes ν = 0 →
      arrRepPt planes 2 ν = arrBary planes 2 ν := by
    intro planes hSpec ν hν hrk0
    have hne : (arrRelInt planes 2 ν).Nonempty := by
      simpa only [arrRealizable, Finset.mem_filter, Finset.mem_univ, true_and] using hν
    have hMem : arrRepPt planes 2 ν ∈ arrRelInt planes 2 ν := by
      simp only [arrRepPt, hne, ↓reduceDIte]
      exact Classical.choose_spec hne
    have hSing := (hSpec.2.2.2.2.2.2.2.2.2.2.1 ν hν hrk0).1
    rw [hSing] at hMem
    exact hMem

  
  let transfer0 : (t₁ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      ArrSign (zhRefTetPlanes M_grid ℒ t₁).length →
      ArrSign (zhRefTetPlanes M_grid ℒ t₂).length :=
    fun t₁ t₂ ν₁ =>
      arrPtSign (zhRefTetPlanes M_grid ℒ t₂)
        (fc1sbTetCoordProj t₂ (zhStdTetEmbed K₁.n t₁ (arrRepPt (zhRefTetPlanes M_grid ℒ t₁) 2 ν₁)))

  have hTransfer0 : ∀ (t₁ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht₁ : t₁ ∈ K₁.tets) (ht₂ : t₂ ∈ K₁.tets)
      (τ₁ : ArrSign (zhRefTetPlanes M_grid ℒ t₁).length)
      (τ₂ : ArrSign (zhRefTetPlanes M_grid ℒ t₂).length)
      (hτ₁ : τ₁ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t₁) 2)
      (hτ₂ : τ₂ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t₂) 2),
      arrBary (zhRefTetPlanes M_grid ℒ t₁) 2 τ₁ ∈ stdTetSet3 →
      arrBary (zhRefTetPlanes M_grid ℒ t₂) 2 τ₂ ∈ stdTetSet3 →
      zhStdTetEmbed K₁.n t₁ '' arrClosedFace (zhRefTetPlanes M_grid ℒ t₁) 2 τ₁ =
        zhStdTetEmbed K₁.n t₂ '' arrClosedFace (zhRefTetPlanes M_grid ℒ t₂) 2 τ₂ →
      ∀ ν₁ ∈ arrVerts0 (zhRefTetPlanes M_grid ℒ t₁) 2 τ₁,
        transfer0 t₁ t₂ ν₁ ∈ arrVerts0 (zhRefTetPlanes M_grid ℒ t₂) 2 τ₂ ∧
        transfer0 t₂ t₁ (transfer0 t₁ t₂ ν₁) = ν₁ ∧
        zhStdTetEmbed K₁.n t₁ (arrRepPt (zhRefTetPlanes M_grid ℒ t₁) 2 ν₁) =
          zhStdTetEmbed K₁.n t₂ (arrRepPt (zhRefTetPlanes M_grid ℒ t₂) 2 (transfer0 t₁ t₂ ν₁)) := by
    intro t₁ t₂ ht₁ ht₂ τ₁ τ₂ hτ₁ hτ₂ hb₁_tet hb₂_tet hImgEq ν₁ hν₁
    have hc4_1 := hCard4 t₁ ht₁
    have hc4_2 := hCard4 t₂ ht₂
    let planes₁ := zhRefTetPlanes M_grid ℒ t₁
    let planes₂ := zhRefTetPlanes M_grid ℒ t₂
    have hSpec₁ := hArr planes₁ 2 (2 * M_grid) (hC5 t₁ ht₁ hc4_1)
    have hSpec₂ := hArr planes₂ 2 (2 * M_grid) (hC5 t₂ ht₂ hc4_2)
    have hν₁_unpack : ν₁ ∈ arrRealizable planes₁ 2 ∧ arrRank planes₁ ν₁ = 0 ∧ arrSignLe ν₁ τ₁ := by
      simpa only [arrVerts0, Finset.mem_filter] using hν₁
    rcases hν₁_unpack with ⟨hν₁_real, hν₁_rk0, hν₁_le⟩
    let u₁ := arrRepPt planes₁ 2 ν₁
    have hu₁_bary : u₁ = arrBary planes₁ 2 ν₁ := hRepPt_eq_bary0 planes₁ hSpec₁ ν₁ hν₁_real hν₁_rk0
    have hu₁_rel : u₁ ∈ arrRelInt planes₁ 2 ν₁ := by
      rw [hu₁_bary]
      exact (hSpec₁.2.2.2.2.2.2.2.2.2.1 ν₁ hν₁_real).2.2.1
    have hCl_ν₁_sing : arrClosedFace planes₁ 2 ν₁ = {arrBary planes₁ 2 ν₁} :=
      (hSpec₁.2.2.2.2.2.2.2.2.2.2.1 ν₁ hν₁_real hν₁_rk0).2
    have hSub_ν₁_τ₁ : arrClosedFace planes₁ 2 ν₁ ⊆ arrClosedFace planes₁ 2 τ₁ :=
      (hSpec₁.2.2.2.2.2.1 ν₁ hν₁_real τ₁ hτ₁).mpr hν₁_le
    have hSub_τ₁_tet : arrClosedFace planes₁ 2 τ₁ ⊆ stdTetSet3 := (hC7 t₁ ht₁ τ₁ hτ₁).1.mp hb₁_tet
    have hSub_τ₂_tet : arrClosedFace planes₂ 2 τ₂ ⊆ stdTetSet3 := (hC7 t₂ ht₂ τ₂ hτ₂).1.mp hb₂_tet
    have hu₁_cl : u₁ ∈ arrClosedFace planes₁ 2 τ₁ := by
      apply hSub_ν₁_τ₁
      rw [hCl_ν₁_sing, hu₁_bary]
      exact Set.mem_singleton _
    have hu₁_tet : u₁ ∈ stdTetSet3 := hSub_τ₁_tet hu₁_cl
    have hbary_ν₁_tet : arrBary planes₁ 2 ν₁ ∈ stdTetSet3 := hu₁_bary ▸ hu₁_tet
    have hDown_ν₁ := hDownSet t₁ ht₁ ν₁ hν₁_real hbary_ν₁_tet
    rw [show arrClosedFace planes₁ 2 ν₁ = {u₁} from by rw [hCl_ν₁_sing, ← hu₁_bary],
      Set.image_singleton, ← hu₁_bary] at hDown_ν₁
    have hMemImg₂ : zhStdTetEmbed K₁.n t₁ u₁ ∈ zhStdTetEmbed K₁.n t₂ '' arrClosedFace planes₂ 2 τ₂ := by
      rw [← hImgEq]
      exact ⟨u₁, hu₁_cl, rfl⟩
    rcases hMemImg₂ with ⟨u₂', hu₂'_cl, hu_emb_eq⟩
    let u₂ := fc1sbTetCoordProj t₂ (zhStdTetEmbed K₁.n t₁ u₁)
    have hu₂_eq' : u₂ = u₂' := by
      dsimp only [u₂]
      rw [← hu_emb_eq, hCoordProjLeft hc4_2 u₂']
    have hu₂_cl : u₂ ∈ arrClosedFace planes₂ 2 τ₂ := hu₂_eq' ▸ hu₂'_cl
    have hu₂_tet : u₂ ∈ stdTetSet3 := hSub_τ₂_tet hu₂_cl
    have hEmb_eq : zhStdTetEmbed K₁.n t₂ u₂ = zhStdTetEmbed K₁.n t₁ u₁ := by
      rw [hu₂_eq', hu_emb_eq]
    let ν₂ := transfer0 t₁ t₂ ν₁
    have hν₂_def : ν₂ = arrPtSign planes₂ u₂ := rfl
    have hν₂_real_rel := hSpec₂.2.2.2.1 u₂ (hStdTet_sub_cube2 hu₂_tet)
    have hν₂_real : ν₂ ∈ arrRealizable planes₂ 2 := hν₂_real_rel.1
    have hu₂_rel : u₂ ∈ arrRelInt planes₂ 2 ν₂ := hν₂_real_rel.2
    have hν₂_le : arrSignLe ν₂ τ₂ :=
      (hSpec₂.2.2.2.2.1 τ₂ hτ₂ u₂ (hStdTet_sub_cube2 hu₂_tet)).mp hu₂_cl
    have hν₂_rk0 : arrRank planes₂ ν₂ = 0 := by
      by_contra hrk_ne
      have hrk_pos : 0 < arrRank planes₂ ν₂ := Nat.pos_of_ne_zero hrk_ne
      obtain ⟨μ₂, hμ₂_real, ⟨hμ₂_le_ν₂, hμ₂_ne_ν₂⟩, _⟩ :=
        hSpec₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ν₂ hν₂_real hrk_pos
      let v₂ := arrBary planes₂ 2 μ₂
      have hv₂_rel : v₂ ∈ arrRelInt planes₂ 2 μ₂ :=
        (hSpec₂.2.2.2.2.2.2.2.2.2.1 μ₂ hμ₂_real).2.2.1
      have hv₂_cl_μ₂ : v₂ ∈ arrClosedFace planes₂ 2 μ₂ :=
        (hSpec₂.2.2.2.2.1 μ₂ hμ₂_real v₂ hv₂_rel.1).mpr (by rw [hv₂_rel.2]; exact hSpec₂.1 μ₂)
      have hv₂_cl_τ₂ : v₂ ∈ arrClosedFace planes₂ 2 τ₂ :=
        ((hSpec₂.2.2.2.2.2.1 μ₂ hμ₂_real τ₂ hτ₂).mpr (hSpec₂.2.1 _ _ _ hμ₂_le_ν₂ hν₂_le)) hv₂_cl_μ₂
      have hv₂_tet : v₂ ∈ stdTetSet3 := hSub_τ₂_tet hv₂_cl_τ₂
      have hLoc_v₂ : arrSignLe (arrPtSign planes₂ v₂) (arrPtSign planes₂ u₂) := by
        rw [hv₂_rel.2, ← hν₂_def]
        exact hμ₂_le_ν₂
      have hGlob_v₂ : arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t₂ v₂))
          (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t₁ u₁)) := by
        rw [← hEmb_eq]
        exact (hC6 t₂ ht₂ v₂ hv₂_tet u₂ hu₂_tet).mp hLoc_v₂
      have hv₂_carr : zhStdTetEmbed K₁.n t₂ v₂ ∈ K₁.carrier :=
        ⟨t₂, ht₂, hEmbedSimplex t₂ v₂ hv₂_tet⟩
      have hv₂_in_down : zhStdTetEmbed K₁.n t₂ v₂ ∈ ({zhStdTetEmbed K₁.n t₁ u₁} : Set (Fin K₁.n → ℝ)) := by
        rw [hDown_ν₁]
        exact ⟨hv₂_carr, hGlob_v₂⟩
      have hv₂_emb_eq : zhStdTetEmbed K₁.n t₂ v₂ = zhStdTetEmbed K₁.n t₂ u₂ := by
        have h1 : zhStdTetEmbed K₁.n t₂ v₂ = zhStdTetEmbed K₁.n t₁ u₁ := hv₂_in_down
        rw [h1, hEmb_eq]
      have hv₂_eq_u₂ : v₂ = u₂ := by
        calc v₂ = fc1sbTetCoordProj t₂ (zhStdTetEmbed K₁.n t₂ v₂) := (hCoordProjLeft hc4_2 v₂).symm
          _ = fc1sbTetCoordProj t₂ (zhStdTetEmbed K₁.n t₂ u₂) := by rw [hv₂_emb_eq]
          _ = u₂ := hCoordProjLeft hc4_2 u₂
      apply hμ₂_ne_ν₂
      rw [← hv₂_rel.2, hv₂_eq_u₂, hν₂_def]
    have hν₂_mem0 : ν₂ ∈ arrVerts0 planes₂ 2 τ₂ := by
      simp only [arrVerts0, Finset.mem_filter]
      exact ⟨hν₂_real, hν₂_rk0, hν₂_le⟩
    have hu₂_rep : arrRepPt planes₂ 2 ν₂ = u₂ := by
      have hSing := (hSpec₂.2.2.2.2.2.2.2.2.2.2.1 ν₂ hν₂_real hν₂_rk0).1
      have hu₂_bary : u₂ = arrBary planes₂ 2 ν₂ := by
        have hm := hu₂_rel
        rw [hSing] at hm
        exact hm
      rw [hRepPt_eq_bary0 planes₂ hSpec₂ ν₂ hν₂_real hν₂_rk0, hu₂_bary]
    have hRet : transfer0 t₂ t₁ ν₂ = ν₁ := by
      dsimp only [transfer0]
      change arrPtSign planes₁ (fc1sbTetCoordProj t₁ (zhStdTetEmbed K₁.n t₂ (arrRepPt planes₂ 2 ν₂))) = ν₁
      rw [hu₂_rep, hEmb_eq, hCoordProjLeft hc4_1 u₁, hu₁_rel.2]
    refine ⟨hν₂_mem0, hRet, ?_⟩
    change zhStdTetEmbed K₁.n t₁ u₁ = zhStdTetEmbed K₁.n t₂ (arrRepPt planes₂ 2 ν₂)
    rw [hu₂_rep, hEmb_eq]

  
  have hC8 : ∀ t_A ∈ K₁.tets, ∀ τ_A ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t_A) 2,
      ∀ t_B ∈ K₁.tets, ∀ τ_B ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t_B) 2,
      arrBary (zhRefTetPlanes M_grid ℒ t_A) 2 τ_A ∈ stdTetSet3 →
      arrBary (zhRefTetPlanes M_grid ℒ t_B) 2 τ_B ∈ stdTetSet3 →
      let w_A := zhStdTetEmbed K₁.n t_A (arrBary (zhRefTetPlanes M_grid ℒ t_A) 2 τ_A)
      let w_B := zhStdTetEmbed K₁.n t_B (arrBary (zhRefTetPlanes M_grid ℒ t_B) 2 τ_B)
      zhRefGlobSign ℒ w_A = zhRefGlobSign ℒ w_B → w_A = w_B := by
    intro t_A ht_A τ_A hτ_A t_B ht_B τ_B hτ_B hb_A hb_B
    dsimp only
    intro hSignEq
    let planes_A := zhRefTetPlanes M_grid ℒ t_A
    let planes_B := zhRefTetPlanes M_grid ℒ t_B
    have hSpec_A := hArr planes_A 2 (2 * M_grid) (hC5 t_A ht_A (hCard4 t_A ht_A))
    have hSpec_B := hArr planes_B 2 (2 * M_grid) (hC5 t_B ht_B (hCard4 t_B ht_B))
    have hImgEq : zhStdTetEmbed K₁.n t_A '' arrClosedFace planes_A 2 τ_A =
        zhStdTetEmbed K₁.n t_B '' arrClosedFace planes_B 2 τ_B := by
      rw [hDownSet t_A ht_A τ_A hτ_A hb_A, hDownSet t_B ht_B τ_B hτ_B hb_B, hSignEq]
    have hAB := hTransfer0 t_A t_B ht_A ht_B τ_A τ_B hτ_A hτ_B hb_A hb_B hImgEq
    have hBA := hTransfer0 t_B t_A ht_B ht_A τ_B τ_A hτ_B hτ_A hb_B hb_A hImgEq.symm
    let V_A := arrVerts0 planes_A 2 τ_A
    let V_B := arrVerts0 planes_B 2 τ_B
    have hne_A : V_A.Nonempty := (hSpec_A.2.2.2.2.2.2.2.2.2.1 τ_A hτ_A).1
    have hne_B : V_B.Nonempty := (hSpec_B.2.2.2.2.2.2.2.2.2.1 τ_B hτ_B).1
    have hCardEq : V_A.card = V_B.card :=
      Finset.card_nbij' (transfer0 t_A t_B) (transfer0 t_B t_A)
        (fun ν hν => (hAB ν hν).1)
        (fun ν hν => (hBA ν hν).1)
        (fun ν hν => (hAB ν hν).2.1)
        (fun ν hν => (hBA ν hν).2.1)
    have hSumEq : ∑ ν ∈ V_A, zhStdTetEmbed K₁.n t_A (arrRepPt planes_A 2 ν) =
        ∑ ν ∈ V_B, zhStdTetEmbed K₁.n t_B (arrRepPt planes_B 2 ν) :=
      Finset.sum_nbij' (transfer0 t_A t_B) (transfer0 t_B t_A)
        (fun ν hν => (hAB ν hν).1)
        (fun ν hν => (hBA ν hν).1)
        (fun ν hν => (hAB ν hν).2.1)
        (fun ν hν => (hBA ν hν).2.1)
        (fun ν hν => (hAB ν hν).2.2)
    change zhStdTetEmbed K₁.n t_A (arrBary planes_A 2 τ_A) =
      zhStdTetEmbed K₁.n t_B (arrBary planes_B 2 τ_B)
    unfold arrBary
    dsimp only
    rw [hEmbedAvg t_A V_A (arrRepPt planes_A 2) hne_A,
      hEmbedAvg t_B V_B (arrRepPt planes_B 2) hne_B]
    dsimp only [V_A, V_B, planes_A, planes_B] at hCardEq hSumEq
    rw [hCardEq, hSumEq]

  
  have hOrigBary : ∀ v : Fin K₁.n,
      ∃ t ∈ K₁.tets, ∃ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
        arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ stdTetSet3 ∧
        Pi.single v (1 : ℝ) = zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) := by
    intro v
    obtain ⟨t, ht, hvt⟩ := hNonIso v
    have hc4 := hCard4 t ht
    obtain ⟨r, hr_slot⟩ := (hMemTetFinset_iff t v).mp hvt
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht hc4)
    let P_r := fc1sbStdCorner r
    have hPr_tet : P_r ∈ stdTetSet3 := hCorner_mem_tet r
    have hPr_emb : zhStdTetEmbed K₁.n t P_r = Pi.single v (1 : ℝ) := by
      ext j
      by_cases hj : j ∈ zhTetFinset t
      · obtain ⟨s, rfl⟩ := (hMemTetFinset_iff t j).mp hj
        rw [hEmbedSlot hc4 P_r s, hCorner_bary r s]
        by_cases hsr : s = r
        · subst hsr
          rw [if_pos rfl, hr_slot, Pi.single_eq_same]
        · rw [if_neg hsr, ← hr_slot, Pi.single_eq_of_ne (fun h => hsr (hSlotInj hc4 h))]
      · have hjv : j ≠ v := fun h => hj (h ▸ hvt)
        rw [hEmbedOut t P_r j hj, Pi.single_eq_of_ne hjv]
    let τ_r := arrPtSign planes_t P_r
    have hτ_real_rel := hSpec.2.2.2.1 P_r (hStdTet_sub_cube2 hPr_tet)
    have hτ_real : τ_r ∈ arrRealizable planes_t 2 := hτ_real_rel.1
    have hPr_rel : P_r ∈ arrRelInt planes_t 2 τ_r := hτ_real_rel.2
    have hDirBot : arrDirSubmod planes_t τ_r = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro d hd
      have hd_other : ∀ s : Fin 4, s ≠ r → δBary d s = 0 := by
        intro s hsr
        obtain ⟨i_s, _, hp_eval, hp_dir⟩ := hFacetPlane ht s
        let p_s := planes_t[i_s.val]'i_s.isLt
        have hPr_s0 : fc1sbStdBary P_r s = 0 := by
          rw [hCorner_bary r s, if_neg hsr]
        have hEq_s : inner ℝ p_s.1 P_r = p_s.2 := by
          have := hp_eval P_r; rw [hPr_s0, mul_zero] at this; linarith
        have hτ_s1 : τ_r i_s = 1 := by
          dsimp [τ_r, arrPtSign]
          rw [if_neg (by linarith), if_pos hEq_s]
        have hd_in0 : inner ℝ p_s.1 d = 0 := hd i_s hτ_s1
        rw [hp_dir d] at hd_in0
        exact (mul_eq_zero.mp hd_in0).resolve_left hM_ne
      have hd_self : δBary d r = 0 := by
        have hsum := hδBary_sum d
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hsum
        have her0 : ∑ s ∈ (Finset.univ : Finset (Fin 4)).erase r, δBary d s = 0 :=
          Finset.sum_eq_zero (fun s hs => hd_other s (Finset.mem_erase.mp hs).1)
        linarith
      apply hδBary_ext
      intro s
      rw [hδBary_zero s]
      by_cases hsr : s = r
      · rw [hsr, hd_self]
      · exact hd_other s hsr
    have hrk0 : arrRank planes_t τ_r = 0 := by
      unfold arrRank
      rw [hDirBot, finrank_bot]
    have hSing := (hSpec.2.2.2.2.2.2.2.2.2.2.1 τ_r hτ_real hrk0).1
    have hPr_eq_bary : P_r = arrBary planes_t 2 τ_r := by
      rw [hSing] at hPr_rel
      exact hPr_rel
    exact ⟨t, ht, τ_r, hτ_real, hPr_eq_bary ▸ hPr_tet, by rw [← hPr_eq_bary, hPr_emb]⟩

  
  have hCandChar : ∀ w ∈ fc1sbCandPts K₁ M_grid ℒ,
      (∃ t ∈ K₁.tets, ∃ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
        arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ stdTetSet3 ∧
        w = zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ)) ∧
      (∀ b ∈ fc1sbBdryVerts K₁, w b = 0) := by
    intro w hw
    unfold fc1sbCandPts at hw
    rcases List.mem_append.mp hw with hSrc1 | hTail
    · obtain ⟨v, hv_filt, rfl⟩ := List.mem_map.mp hSrc1
      have hv_not_bdry : v ∉ fc1sbBdryVerts K₁ :=
        of_decide_eq_true (List.mem_filter.mp hv_filt).2
      refine ⟨hOrigBary v, ?_⟩
      intro b hb
      have hbv : b ≠ v := fun h => hv_not_bdry (h ▸ hb)
      exact Pi.single_eq_of_ne hbv 1
    · obtain ⟨t, ht, hw_t⟩ := List.mem_flatMap.mp hTail
      have hc4 := hCard4 t ht
      let planes_t := zhRefTetPlanes M_grid ℒ t
      have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht hc4)
      dsimp only at hw_t
      rcases hB : fc1sbBSlots K₁ t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
      · rw [hB] at hw_t
        dsimp only at hw_t
        obtain ⟨u_idx, _, rfl⟩ := List.mem_map.mp hw_t
        let ch_t := zhRefTetChambers M_grid ℒ t
        let τ_sub := (arrActiveVerts planes_t 2 ch_t).equivFin.symm u_idx
        have hPosEq : (zhRefTetComb M_grid ℒ t).pos u_idx = arrBary planes_t 2 τ_sub.1 := rfl
        rw [hPosEq]
        have hAct := τ_sub.2
        unfold arrActiveVerts at hAct
        obtain ⟨F, hF_mem, hτ_in_F⟩ := Finset.mem_biUnion.mp hAct
        have hFlag : IsArrFlag4 planes_t 2 ch_t F := by
          simpa only [arrFlags, Finset.mem_filter, Finset.mem_univ, true_and] using hF_mem
        rcases hFlag with ⟨hF0, hF1, hF2, hF3_ch, _, _, _, _, hLe01, hLe12, hLe23⟩
        have hF3_unpack : F.2.2.2 ∈ arrRealizable planes_t 2 ∧
            (arrRank planes_t F.2.2.2 = 3 ∧ arrBary planes_t 2 F.2.2.2 ∈ stdTetSet3) := by
          simpa only [ch_t, zhRefTetChambers, Finset.mem_filter] using hF3_ch
        have hSubF3 : arrClosedFace planes_t 2 F.2.2.2 ⊆ stdTetSet3 :=
          (hC7 t ht F.2.2.2 hF3_unpack.1).1.mp hF3_unpack.2.2
        have hτ_real_le : τ_sub.1 ∈ arrRealizable planes_t 2 ∧ arrSignLe τ_sub.1 F.2.2.2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_in_F
          rcases hτ_in_F with hEq | hEq | hEq | hEq
          · rw [hEq]
            exact ⟨hF0, hSpec.2.1 _ _ _ hLe01 (hSpec.2.1 _ _ _ hLe12 hLe23)⟩
          · rw [hEq]
            exact ⟨hF1, hSpec.2.1 _ _ _ hLe12 hLe23⟩
          · rw [hEq]
            exact ⟨hF2, hLe23⟩
          · rw [hEq]
            exact ⟨hF3_unpack.1, hSpec.1 _⟩
        have hb_rel : arrBary planes_t 2 τ_sub.1 ∈ arrRelInt planes_t 2 τ_sub.1 :=
          (hSpec.2.2.2.2.2.2.2.2.2.1 τ_sub.1 hτ_real_le.1).2.2.1
        have hb_cl : arrBary planes_t 2 τ_sub.1 ∈ arrClosedFace planes_t 2 τ_sub.1 :=
          (hSpec.2.2.2.2.1 τ_sub.1 hτ_real_le.1 _ hb_rel.1).mpr
            (by rw [hb_rel.2]; exact hSpec.1 _)
        have hb_tet : arrBary planes_t 2 τ_sub.1 ∈ stdTetSet3 :=
          hSubF3 (((hSpec.2.2.2.2.2.1 τ_sub.1 hτ_real_le.1 F.2.2.2 hF3_unpack.1).mpr hτ_real_le.2) hb_cl)
        refine ⟨⟨t, ht, τ_sub.1, hτ_real_le.1, hb_tet, rfl⟩, ?_⟩
        intro b hb
        have hb_out : b ∉ zhTetFinset t := by
          intro hb_in
          obtain ⟨r, hr_eq⟩ := (hMemTetFinset_iff t b).mp hb_in
          have hr_mem : r ∈ fc1sbBSlots K₁ t := by
            unfold fc1sbBSlots
            exact List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true (hr_eq.symm ▸ hb)⟩
          rw [hB] at hr_mem
          nomatch hr_mem
        exact hEmbedOut t _ b hb_out
      · rw [hB] at hw_t
        dsimp only at hw_t
        obtain ⟨fl, hfl_list, hw_fl⟩ := List.mem_flatMap.mp hw_t
        have hfl : fl ∈ fc1sbFlags3 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
        simp only [fc1sbFlags3, Finset.mem_filter, Finset.mem_univ, true_and] at hfl
        rcases hfl with ⟨hfl0, hfl1, hfl2_ch, _, _, hLe01, hLe12⟩
        simp only [fc1sbCh2, Finset.mem_filter] at hfl2_ch
        rcases hfl2_ch with ⟨hfl2_real, _, hb2_tet, hb2_slots⟩
        obtain ⟨τ, hτ_list, rfl⟩ := List.mem_map.mp hw_fl
        have hτ_real_le : τ ∈ arrRealizable planes_t 2 ∧ arrSignLe τ fl.2.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_list
          rcases hτ_list with rfl | rfl | rfl
          · exact ⟨hfl0, hSpec.2.1 _ _ _ hLe01 hLe12⟩
          · exact ⟨hfl1, hLe12⟩
          · exact ⟨hfl2_real, hSpec.1 _⟩
        have hb_rel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ :=
          (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ_real_le.1).2.2.1
        have hb_cl : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 τ :=
          (hSpec.2.2.2.2.1 τ hτ_real_le.1 _ hb_rel.1).mpr (by rw [hb_rel.2]; exact hSpec.1 _)
        have hb_in_top : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 fl.2.2 :=
          ((hSpec.2.2.2.2.2.1 τ hτ_real_le.1 fl.2.2 hfl2_real).mpr hτ_real_le.2) hb_cl
        have hb_tet : arrBary planes_t 2 τ ∈ stdTetSet3 :=
          ((hC7 t ht fl.2.2 hfl2_real).1.mp hb2_tet) hb_in_top
        refine ⟨⟨t, ht, τ, hτ_real_le.1, hb_tet, rfl⟩, ?_⟩
        intro b hb
        by_cases hb_in : b ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := (hMemTetFinset_iff t b).mp hb_in
          have hr_mem : r ∈ fc1sbBSlots K₁ t := by
            unfold fc1sbBSlots
            exact List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hb⟩
          have hr_zero : fc1sbStdBary (arrBary planes_t 2 fl.2.2) r = 0 := hb2_slots r hr_mem
          rw [hEmbedSlot hc4 _ r]
          exact ((hC7 t ht fl.2.2 hfl2_real).2 r).mp hr_zero _ hb_in_top
        · exact hEmbedOut t _ b hb_in
      · rw [hB] at hw_t
        dsimp only at hw_t
        obtain ⟨fl, hfl_list, hw_fl⟩ := List.mem_flatMap.mp hw_t
        have hfl : fl ∈ fc1sbFlags2 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
        simp only [fc1sbFlags2, Finset.mem_filter, Finset.mem_univ, true_and] at hfl
        rcases hfl with ⟨hfl0, hfl1_ch, _, hLe01⟩
        simp only [fc1sbCh1, Finset.mem_filter] at hfl1_ch
        rcases hfl1_ch with ⟨hfl1_real, _, hb1_tet, hb1_slots⟩
        obtain ⟨τ, hτ_list, rfl⟩ := List.mem_map.mp hw_fl
        have hτ_real_le : τ ∈ arrRealizable planes_t 2 ∧ arrSignLe τ fl.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_list
          rcases hτ_list with rfl | rfl
          · exact ⟨hfl0, hLe01⟩
          · exact ⟨hfl1_real, hSpec.1 _⟩
        have hb_rel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ :=
          (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ_real_le.1).2.2.1
        have hb_cl : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 τ :=
          (hSpec.2.2.2.2.1 τ hτ_real_le.1 _ hb_rel.1).mpr (by rw [hb_rel.2]; exact hSpec.1 _)
        have hb_in_top : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 fl.2 :=
          ((hSpec.2.2.2.2.2.1 τ hτ_real_le.1 fl.2 hfl1_real).mpr hτ_real_le.2) hb_cl
        have hb_tet : arrBary planes_t 2 τ ∈ stdTetSet3 :=
          ((hC7 t ht fl.2 hfl1_real).1.mp hb1_tet) hb_in_top
        refine ⟨⟨t, ht, τ, hτ_real_le.1, hb_tet, rfl⟩, ?_⟩
        intro b hb
        by_cases hb_in : b ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := (hMemTetFinset_iff t b).mp hb_in
          have hr_mem : r ∈ fc1sbBSlots K₁ t := by
            unfold fc1sbBSlots
            exact List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hb⟩
          have hr_zero : fc1sbStdBary (arrBary planes_t 2 fl.2) r = 0 := hb1_slots r hr_mem
          rw [hEmbedSlot hc4 _ r]
          exact ((hC7 t ht fl.2 hfl1_real).2 r).mp hr_zero _ hb_in_top
        · exact hEmbedOut t _ b hb_in
      · rw [hB] at hw_t
        nomatch hw_t

  have hOmegaPtSpec : ∀ idx : Fin (fc1sbActiveOmega K₁ M_grid ℒ).card,
      fc1sbOmegaPt K₁ M_grid ℒ idx ∈ fc1sbCandPts K₁ M_grid ℒ ∧
      zhRefGlobSign ℒ (fc1sbOmegaPt K₁ M_grid ℒ idx) =
        ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm idx).1 := by
    intro idx
    unfold fc1sbOmegaPt
    dsimp only
    exact Classical.choose_spec
      (List.mem_map.mp (List.mem_toFinset.mp ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm idx).2))

  
  have hC9 : ∀ w ∈ fc1sbCandPts K₁ M_grid ℒ,
      ∀ hω : zhRefGlobSign ℒ w ∈ fc1sbActiveOmega K₁ M_grid ℒ,
        fc1sbVertPt K₁ M_grid ℒ (fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w) hω) = w := by
    intro w hw hω
    unfold fc1sbVertPt fc1sbEmbOmega
    rw [Fin.addCases_right]
    let idx := (fc1sbActiveOmega K₁ M_grid ℒ).equivFin ⟨zhRefGlobSign ℒ w, hω⟩
    obtain ⟨hw_ch, hsign_ch⟩ := hOmegaPtSpec idx
    have hsymm : ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm idx).1 = zhRefGlobSign ℒ w := by
      dsimp only [idx]
      rw [Equiv.symm_apply_apply]
    rw [hsymm] at hsign_ch
    obtain ⟨⟨t_c, ht_c, τ_c, hτ_c, hb_c, hwc_eq⟩, _⟩ := hCandChar _ hw_ch
    obtain ⟨⟨t_w, ht_w, τ_w, hτ_w, hb_w, hw_eq⟩, _⟩ := hCandChar _ hw
    rw [hwc_eq, hw_eq] at hsign_ch ⊢
    exact hC8 t_c ht_c τ_c hτ_c t_w ht_w τ_w hτ_w hb_c hb_w hsign_ch

  
  have hC10 : ∀ v : Fin K₁.n,
      fc1sbIotaRef K₁ M_grid ℒ (Pi.single (fc1sbMapOldVert K₁ M_grid ℒ v) 1) = Pi.single v 1 := by
    intro v
    have hIotaSingle : ∀ q : Fin (fc1sbVertCard K₁ M_grid ℒ),
        fc1sbIotaRef K₁ M_grid ℒ (Pi.single q 1) = fc1sbVertPt K₁ M_grid ℒ q := by
      intro q
      change (∑ x : Fin (fc1sbVertCard K₁ M_grid ℒ),
        ((Pi.single q (1 : ℝ) : Fin (fc1sbVertCard K₁ M_grid ℒ) → ℝ) x) •
          fc1sbVertPt K₁ M_grid ℒ x) = fc1sbVertPt K₁ M_grid ℒ q
      rw [Finset.sum_eq_single q]
      · simp
      · intro x _ hxq
        rw [Pi.single_eq_of_ne hxq, zero_smul]
      · intro hq_not
        exact absurd (Finset.mem_univ q) hq_not
    rw [hIotaSingle]
    unfold fc1sbMapOldVert
    by_cases hv : v ∈ fc1sbBdryVerts K₁
    · simp only [hv, ↓reduceDIte]
      unfold fc1sbVertPt fc1sbEmbBdry
      rw [Fin.addCases_left, Equiv.symm_apply_apply]
    · simp only [hv, ↓reduceDIte]
      have hmem : Pi.single v (1 : ℝ) ∈ fc1sbCandPts K₁ M_grid ℒ :=
        List.mem_append_left _
          (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩, rfl⟩)
      exact hC9 (Pi.single v (1 : ℝ)) hmem _

  
  have hC11 : Function.Injective (fc1sbVertPt K₁ M_grid ℒ) := by
    intro x y
    refine Fin.addCases
      (fun i₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) y)
      (fun j₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) y) x
    · intro hEq'
      unfold fc1sbVertPt at hEq'
      rw [Fin.addCases_left, Fin.addCases_left] at hEq'
      let b₁ := (fc1sbBdryVerts K₁).equivFin.symm i₁
      let b₂ := (fc1sbBdryVerts K₁).equivFin.symm i₂
      have hb_eval : (Pi.single b₁.1 (1 : ℝ) : Fin K₁.n → ℝ) b₁.1 =
          (Pi.single b₂.1 (1 : ℝ) : Fin K₁.n → ℝ) b₁.1 := congrFun hEq' b₁.1
      rw [Pi.single_eq_same] at hb_eval
      have hb_eq : b₁.1 = b₂.1 := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hb_eval
        norm_num at hb_eval
      have hi_eq : i₁ = i₂ :=
        (fc1sbBdryVerts K₁).equivFin.symm.injective (Subtype.ext hb_eq)
      rw [hi_eq]
    · intro hEq'
      exfalso
      unfold fc1sbVertPt at hEq'
      rw [Fin.addCases_left, Fin.addCases_right] at hEq'
      let b₁ := (fc1sbBdryVerts K₁).equivFin.symm i₁
      obtain ⟨hw_mem, _⟩ := hOmegaPtSpec j₂
      have hw_zero : fc1sbOmegaPt K₁ M_grid ℒ j₂ b₁.1 = 0 :=
        (hCandChar _ hw_mem).2 b₁.1 b₁.2
      have hb_eval : (Pi.single b₁.1 (1 : ℝ) : Fin K₁.n → ℝ) b₁.1 =
          fc1sbOmegaPt K₁ M_grid ℒ j₂ b₁.1 := congrFun hEq' b₁.1
      rw [Pi.single_eq_same, hw_zero] at hb_eval
      norm_num at hb_eval
    · intro hEq'
      exfalso
      unfold fc1sbVertPt at hEq'
      rw [Fin.addCases_right, Fin.addCases_left] at hEq'
      let b₂ := (fc1sbBdryVerts K₁).equivFin.symm i₂
      obtain ⟨hw_mem, _⟩ := hOmegaPtSpec j₁
      have hw_zero : fc1sbOmegaPt K₁ M_grid ℒ j₁ b₂.1 = 0 :=
        (hCandChar _ hw_mem).2 b₂.1 b₂.2
      have hb_eval : fc1sbOmegaPt K₁ M_grid ℒ j₁ b₂.1 =
          (Pi.single b₂.1 (1 : ℝ) : Fin K₁.n → ℝ) b₂.1 := congrFun hEq' b₂.1
      rw [Pi.single_eq_same, hw_zero] at hb_eval
      norm_num at hb_eval
    · intro hEq'
      unfold fc1sbVertPt at hEq'
      rw [Fin.addCases_right, Fin.addCases_right] at hEq'
      have hs₁ := (hOmegaPtSpec j₁).2
      have hs₂ := (hOmegaPtSpec j₂).2
      have hω_eq : ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm j₁).1 =
          ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm j₂).1 := by
        rw [← hs₁, ← hs₂, hEq']
      have hj_eq : j₁ = j₂ :=
        (fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm.injective (Subtype.ext hω_eq)
      rw [hj_eq]

  
  
  
  

  
  have hAvoidMargin : ∀ (ps : List (R3 × ℝ)) (z₀ : R3) (δ₀ : ℝ), 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
        ∀ q ∈ ps, inner ℝ q.1 z₀ ≠ q.2 → δ * (‖q.1‖ + 1) ≤ |inner ℝ q.1 z₀ - q.2| := by
    intro ps z₀ δ₀ hδ₀
    induction ps with
    | nil =>
      exact ⟨δ₀, hδ₀, le_rfl, fun _ hmem => False.elim (List.not_mem_nil hmem)⟩
    | cons q qs ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_qs⟩ := ih
      by_cases hq_eq : inner ℝ q.1 z₀ = q.2
      · refine ⟨δ₁, hδ₁_pos, hδ₁_le, ?_⟩
        intro q' hq'_mem hq'_ne
        rcases List.mem_cons.mp hq'_mem with rfl | hq'_in
        · exact absurd hq_eq hq'_ne
        · exact hδ₁_qs q' hq'_in hq'_ne
      · let gap := |inner ℝ q.1 z₀ - q.2|
        let den := ‖q.1‖ + 1
        have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hq_eq)
        have hden_pos : 0 < den := by dsimp [den]; linarith [norm_nonneg q.1]
        let δ := min (gap / den) δ₁
        have hδ_pos : 0 < δ := lt_min (div_pos hgap_pos hden_pos) hδ₁_pos
        refine ⟨δ, hδ_pos, le_trans (min_le_right _ _) hδ₁_le, ?_⟩
        intro q' hq'_mem hq'_ne
        rcases List.mem_cons.mp hq'_mem with rfl | hq'_in
        · calc δ * (‖q'.1‖ + 1)
              ≤ (gap / den) * den :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hden_pos)
            _ = gap := div_mul_cancel₀ gap (ne_of_gt hden_pos)
        · calc δ * (‖q'.1‖ + 1)
              ≤ δ₁ * (‖q'.1‖ + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith [norm_nonneg q'.1])
            _ ≤ |inner ℝ q'.1 z₀ - q'.2| := hδ₁_qs q' hq'_in hq'_ne

  have hAvoidSubspace : ∀ (W : Submodule ℝ R3) (L : List (R3 × ℝ)) (y₀ : R3) (ρ : ℝ),
      0 < ρ →
      ∃ d ∈ W, ‖d‖ < ρ ∧
        ∀ q ∈ L, (∃ w ∈ W, inner ℝ q.1 w ≠ 0) → inner ℝ q.1 (y₀ + d) ≠ q.2 := by
    intro W L y₀ ρ hρ
    induction L generalizing ρ with
    | nil =>
      exact ⟨0, W.zero_mem, by simpa using hρ, fun _ hmem => False.elim (List.not_mem_nil hmem)⟩
    | cons p ps ih =>
      obtain ⟨d₀, hd₀_mem, hd₀_norm, hd₀_ps⟩ := ih (ρ / 2) (by linarith)
      let z₀ := y₀ + d₀
      by_cases hp_bad : (∃ w ∈ W, inner ℝ p.1 w ≠ 0) ∧ inner ℝ p.1 z₀ = p.2
      · rcases hp_bad with ⟨⟨w_p, hw_p_mem, hw_p_ne⟩, hp_z0⟩
        have hw_p_ne0 : w_p ≠ 0 := by
          intro h0; rw [h0, inner_zero_right] at hw_p_ne; exact hw_p_ne rfl
        have hw_norm_pos : 0 < ‖w_p‖ := norm_pos_iff.mpr hw_p_ne0
        obtain ⟨δ, hδ_pos, hδ_le, hδ_ps⟩ := hAvoidMargin ps z₀ (ρ / 2) (by linarith)
        let s : ℝ := δ / (2 * ‖w_p‖)
        have hs_pos : 0 < s := div_pos hδ_pos (by linarith)
        let d := d₀ + s • w_p
        have hd_mem : d ∈ W := W.add_mem hd₀_mem (W.smul_mem s hw_p_mem)
        have hsw_norm : ‖s • w_p‖ = δ / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
          dsimp [s]
          field_simp [ne_of_gt hw_norm_pos]
        have hd_norm : ‖d‖ < ρ := by
          have htri : ‖d₀ + s • w_p‖ ≤ ‖d₀‖ + ‖s • w_p‖ := norm_add_le d₀ (s • w_p)
          dsimp only [d]
          linarith
        refine ⟨d, hd_mem, hd_norm, ?_⟩
        intro q hq_mem hq_w
        have hy_eq : y₀ + d = z₀ + s • w_p := by dsimp [d, z₀]; abel
        rw [hy_eq]
        rcases List.mem_cons.mp hq_mem with rfl | hq_in
        · rw [inner_add_right, real_inner_smul_right, hp_z0]
          intro hEq
          have hmul0 : s * inner ℝ q.1 w_p = 0 := by linarith
          exact hw_p_ne ((mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hs_pos))
        · have hq_z0_ne : inner ℝ q.1 z₀ ≠ q.2 := hd₀_ps q hq_in hq_w
          have hlow : δ * (‖q.1‖ + 1) ≤ |inner ℝ q.1 z₀ - q.2| := hδ_ps q hq_in hq_z0_ne
          have hup1 : |inner ℝ q.1 (s • w_p)| ≤ ‖q.1‖ * (δ / 2) := by
            calc |inner ℝ q.1 (s • w_p)|
                ≤ ‖q.1‖ * ‖s • w_p‖ := abs_real_inner_le_norm q.1 (s • w_p)
              _ = ‖q.1‖ * (δ / 2) := by rw [hsw_norm]
          have hup2 : ‖q.1‖ * (δ / 2) < δ * (‖q.1‖ + 1) := by
            nlinarith [norm_nonneg q.1]
          intro hEq
          rw [inner_add_right] at hEq
          have hdiff : inner ℝ q.1 z₀ - q.2 = -(inner ℝ q.1 (s • w_p)) := by linarith
          have habs : |inner ℝ q.1 z₀ - q.2| = |inner ℝ q.1 (s • w_p)| := by
            rw [hdiff, abs_neg]
          linarith
      · refine ⟨d₀, hd₀_mem, by linarith, ?_⟩
        intro q hq_mem hq_w
        rcases List.mem_cons.mp hq_mem with rfl | hq_in
        · intro hEq
          exact hp_bad ⟨hq_w, hEq⟩
        · exact hd₀_ps q hq_in hq_w

  
  have hDetShift1 : ∀ X Y Z : R3, det3Vec X (X + Y) (X + Z) = det3Vec X Y Z := by
    intro X Y Z
    dsimp [det3Vec]
    ring

  have hDetShift2 : ∀ X Y Z : R3, det3Vec X Y (Y + Z) = det3Vec X Y Z := by
    intro X Y Z
    dsimp [det3Vec]
    ring

  have hGramDet : ∀ A B C X Y Z : R3,
      det3Vec A B C * det3Vec X Y Z =
        inner ℝ A X * (inner ℝ B Y * inner ℝ C Z - inner ℝ B Z * inner ℝ C Y) -
        inner ℝ A Y * (inner ℝ B X * inner ℝ C Z - inner ℝ B Z * inner ℝ C X) +
        inner ℝ A Z * (inner ℝ B X * inner ℝ C Y - inner ℝ B Y * inner ℝ C X) := by
    intro A B C X Y Z
    simp only [det3Vec, hInnerR3]
    ring

  
  have hDenseUnionEq : ∀ (planes : List (R3 × ℝ))
      (hSpec : ArrPosetDiamondAndCarrierSpec planes 2 (2 * M_grid))
      (S : Finset (ArrSign planes.length)) (T : Set R3),
      (∀ τ ∈ S, τ ∈ arrRealizable planes 2) →
      (⋃ τ ∈ S, arrClosedFace planes 2 τ) ⊆ T →
      (∀ u ∈ T, ∀ r : ℝ, 0 < r → ∃ τ ∈ S, ∃ z ∈ arrClosedFace planes 2 τ, dist u z < r) →
      (⋃ τ ∈ S, arrClosedFace planes 2 τ) = T := by
    intro planes hSpec S T hReal hSub hDense
    refine Set.Subset.antisymm hSub ?_
    have hCl : IsClosed (⋃ τ ∈ S, arrClosedFace planes 2 τ) :=
      S.finite_toSet.isClosed_biUnion (fun τ hτ =>
        (hSpec.2.2.2.2.2.2.1 τ (hReal τ hτ)).2.1.isClosed)
    intro u hu
    rw [← hCl.closure_eq, Metric.mem_closure_iff]
    intro r hr
    obtain ⟨τ, hτ, z, hz, hdist⟩ := hDense u hu r hr
    exact ⟨z, Set.mem_biUnion hτ hz, hdist⟩

  have hFinrankR3 : Module.finrank ℝ R3 = 3 := by
    simp [R3]

  
  have hC12 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
      (h0 : fc1sbBSlots K₁ t = []),
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let ch_t := zhRefTetChambers M_grid ℒ t
      ch_t.Nonempty ∧
      (∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
      (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 ∧
      Function.Injective (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0) := by
    intro t ht h0
    dsimp only
    have hc4 := hCard4 t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    have hGrid := hC5 t ht hc4
    have hSpec := hArr planes_t 2 (2 * M_grid) hGrid
    have hChProps : ∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3 := by
      intro τ hτ
      have hUnp : τ ∈ arrRealizable planes_t 2 ∧
          (arrRank planes_t τ = 3 ∧ arrBary planes_t 2 τ ∈ stdTetSet3) := by
        simpa only [ch_t, zhRefTetChambers, Finset.mem_filter] using hτ
      rcases hUnp with ⟨hτ_real, hτ_rk3, hb_tet⟩
      have hSubTet : arrClosedFace planes_t 2 τ ⊆ stdTetSet3 :=
        (hC7 t ht τ hτ_real).1.mp hb_tet
      have hNo1 : ∀ i : Fin planes_t.length, τ i ≠ 1 :=
        (hSpec.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ_real hτ_rk3).1
      let b := arrBary planes_t 2 τ
      have hb_rel : b ∈ arrRelInt planes_t 2 τ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ_real).2.2.1
      have hb_open : b ∈ wtOpenTet3 := by
        rw [hMemOpenTet_iff]
        intro r
        have hnn : 0 ≤ fc1sbStdBary b r := (hMemStdTet_iff b).mp hb_tet r
        obtain ⟨i_r, _, hp_eval, _⟩ := hFacetPlane ht r
        let p_r := planes_t[i_r.val]'i_r.isLt
        have hne1 : arrPtSign planes_t b i_r ≠ 1 := by
          rw [hb_rel.2]; exact hNo1 i_r
        have hne_eq : inner ℝ p_r.1 b ≠ p_r.2 := by
          intro hEq
          apply hne1
          dsimp [arrPtSign]
          rw [if_neg (by linarith), if_pos hEq]
        have hprod_ne : (M_grid : ℝ) * fc1sbStdBary b r ≠ 0 := by
          have := hp_eval b
          intro h0'
          exact hne_eq (by linarith)
        have hb_ne0 : fc1sbStdBary b r ≠ 0 := fun h0' => hprod_ne (by rw [h0', mul_zero])
        exact lt_of_le_of_ne hnn (Ne.symm hb_ne0)
      exact ⟨hτ_real, hτ_rk3, hb_open, hSubTet⟩
    have hDense0 : ∀ u ∈ stdTetSet3, ∀ r : ℝ, 0 < r →
        ∃ τ ∈ ch_t, ∃ z ∈ arrClosedFace planes_t 2 τ, dist u z < r := by
      intro u hu r hr
      let u_c := wtBary3
      have huc_bary : ∀ s : Fin 4, fc1sbStdBary u_c s = 1 / 4 := by
        intro s
        fin_cases s <;> simp [u_c, wtBary3, fc1sbStdBary, BraidClosure.mkR3] <;> norm_num
      have huc_tet : u_c ∈ stdTetSet3 :=
        (hMemStdTet_iff u_c).mpr (fun s => by rw [huc_bary s]; norm_num)
      have hu_norm : ‖u‖ ≤ 2 := hStdTet_norm_le2 u hu
      have huc_norm : ‖u_c‖ ≤ 2 := hStdTet_norm_le2 u_c huc_tet
      have hdiff_norm : ‖u - u_c‖ ≤ 4 := by
        calc ‖u - u_c‖ ≤ ‖u‖ + ‖u_c‖ := norm_sub_le u u_c
          _ ≤ 4 := by linarith
      let θ : ℝ := min (1 / 2) (r / 8)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le_r8 : θ ≤ r / 8 := min_le_right _ _
      let y₀ : R3 := (1 - θ) • u + θ • u_c
      have hy0_bary : ∀ s : Fin 4, θ / 4 ≤ fc1sbStdBary y₀ s := by
        intro s
        rw [hStdBary_aff (1 - θ) θ u u_c s (by ring), huc_bary s]
        have hus : 0 ≤ fc1sbStdBary u s := (hMemStdTet_iff u).mp hu s
        have h1θ : 0 ≤ 1 - θ := by linarith
        have hmul : 0 ≤ (1 - θ) * fc1sbStdBary u s := mul_nonneg h1θ hus
        linarith
      let ρ₀ : ℝ := min (θ / 16) (r / 4)
      have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) (by linarith)
      have hρ₀_le1 : ρ₀ ≤ θ / 16 := min_le_left _ _
      have hρ₀_le2 : ρ₀ ≤ r / 4 := min_le_right _ _
      obtain ⟨d, _, hd_norm, hd_avoid⟩ := hAvoidSubspace ⊤ planes_t y₀ ρ₀ hρ₀_pos
      let z := y₀ + d
      have hz_open : z ∈ wtOpenTet3 := by
        rw [hMemOpenTet_iff]
        intro s
        rw [hStdBary_add y₀ d s]
        have hy_s := hy0_bary s
        have hd_s := (abs_le.mp (hδBary_bound d s)).1
        linarith
      have hz_tet : z ∈ stdTetSet3 :=
        (hMemStdTet_iff z).mpr (fun s => le_of_lt ((hMemOpenTet_iff z).mp hz_open s))
      have hz_cube : z ∈ closedCube3 2 := hStdTet_sub_cube2 hz_tet
      have hdist_uz : dist u z < r := by
        rw [dist_eq_norm]
        have hEqDiff : u - z = θ • (u - u_c) - d := by
          dsimp [z, y₀]
          ext i
          simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hEqDiff]
        have htri : ‖θ • (u - u_c) - d‖ ≤ ‖θ • (u - u_c)‖ + ‖d‖ := norm_sub_le _ _
        have hsm : ‖θ • (u - u_c)‖ = θ * ‖u - u_c‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have hprod_le : θ * ‖u - u_c‖ ≤ (r / 8) * 4 := by
          nlinarith [norm_nonneg (u - u_c)]
        linarith
      let τ := arrPtSign planes_t z
      have hτ_real_rel := hSpec.2.2.2.1 z hz_cube
      have hτ_real : τ ∈ arrRealizable planes_t 2 := hτ_real_rel.1
      have hz_rel : z ∈ arrRelInt planes_t 2 τ := hτ_real_rel.2
      have hz_cl : z ∈ arrClosedFace planes_t 2 τ :=
        (hSpec.2.2.2.2.1 τ hτ_real z hz_cube).mpr (by rw [hz_rel.2]; exact hSpec.1 τ)
      have hDirTop : arrDirSubmod planes_t τ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro v i_p hτ1
        exfalso
        let q := planes_t[i_p.val]'i_p.isLt
        have hq_mem : q ∈ planes_t := List.getElem_mem i_p.isLt
        have hq_ne0 : q.1 ≠ 0 := hGrid.2.2.1 q hq_mem
        have hq_self : inner ℝ q.1 q.1 ≠ 0 := by
          rw [real_inner_self_eq_norm_sq]
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hq_ne0)
        have havoid_q : inner ℝ q.1 z ≠ q.2 :=
          hd_avoid q hq_mem ⟨q.1, Submodule.mem_top, hq_self⟩
        dsimp [τ, arrPtSign] at hτ1
        by_cases hlt : inner ℝ q.1 z < q.2
        · rw [if_pos hlt] at hτ1; exact absurd hτ1 (by decide)
        · rw [if_neg hlt, if_neg havoid_q] at hτ1; exact absurd hτ1 (by decide)
      have hτ_rk3 : arrRank planes_t τ = 3 := by
        unfold arrRank
        rw [hDirTop, finrank_top, hFinrankR3]
      let b := arrBary planes_t 2 τ
      have hb_rel : b ∈ arrRelInt planes_t 2 τ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ_real).2.2.1
      have hb_tet : b ∈ stdTetSet3 := by
        rw [hMemStdTet_iff]
        intro s
        obtain ⟨i_s, _, hp_eval, _⟩ := hFacetPlane ht s
        let p_s := planes_t[i_s.val]'i_s.isLt
        have hzs_pos : 0 < fc1sbStdBary z s := (hMemOpenTet_iff z).mp hz_open s
        have hz_gt : p_s.2 < inner ℝ p_s.1 z := by
          have hprod : 0 < (M_grid : ℝ) * fc1sbStdBary z s := mul_pos hM_pos hzs_pos
          linarith [hp_eval z]
        have hτ_s2 : τ i_s = 2 := by
          dsimp [τ, arrPtSign]
          rw [if_neg (by linarith), if_neg (by linarith)]
        have hb_s2 : arrPtSign planes_t b i_s = 2 := by rw [hb_rel.2]; exact hτ_s2
        have hb_gt : p_s.2 < inner ℝ p_s.1 b := by
          dsimp [arrPtSign] at hb_s2
          by_contra hle
          push_neg at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · rw [if_pos hlt] at hb_s2; exact absurd hb_s2 (by decide)
          · rw [if_neg (by linarith), if_pos heq] at hb_s2; exact absurd hb_s2 (by decide)
        have hprod_pos : 0 < (M_grid : ℝ) * fc1sbStdBary b s := by linarith [hp_eval b]
        exact le_of_lt (pos_of_mul_pos_right hprod_pos (le_of_lt hM_pos))
      have hτ_ch : τ ∈ ch_t := by
        simp only [ch_t, zhRefTetChambers, Finset.mem_filter]
        exact ⟨hτ_real, hτ_rk3, hb_tet⟩
      exact ⟨τ, hτ_ch, z, hz_cl, hdist_uz⟩
    have hChNe : ch_t.Nonempty := by
      have hbc : wtBary3 ∈ stdTetSet3 := by
        simp [wtBary3, stdTetSet3, BraidClosure.mkR3]
        norm_num
      obtain ⟨τ, hτ, _⟩ := hDense0 wtBary3 hbc 1 (by norm_num)
      exact ⟨τ, hτ⟩
    have hCover0 : (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 :=
      hDenseUnionEq planes_t hSpec ch_t stdTetSet3
        (fun τ hτ => (hChProps τ hτ).1)
        (by
          rintro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ, hx_cl⟩
          exact (hChProps τ hτ).2.2.2 hx_cl)
        hDense0
    have hInjEmb : Function.Injective (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0) := by
      intro u₁ u₂ hEq
      unfold fc1sbEmbIntTet fc1sbEmbOmega at hEq
      have hEq1 := (Fin.natAdd_inj (fc1sbBdryVerts K₁).card).mp hEq
      have hEq2 := (fc1sbActiveOmega K₁ M_grid ℒ).equivFin.injective hEq1
      have hSignEq : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos u₁)) =
          zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos u₂)) :=
        Subtype.ext_iff.mp hEq2
      have hC21 := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        ch_t hChNe (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
      let ν₁ := arrVertOf planes_t 2 ch_t u₁
      let ν₂ := arrVertOf planes_t 2 ch_t u₂
      have hPos1 : (zhRefTetComb M_grid ℒ t).pos u₁ = arrBary planes_t 2 ν₁ := (hC21.2.2.2.1 u₁).2
      have hPos2 : (zhRefTetComb M_grid ℒ t).pos u₂ = arrBary planes_t 2 ν₂ := (hC21.2.2.2.1 u₂).2
      have hAct1 : ν₁ ∈ arrRealizable planes_t 2 ∧ ∃ τ₃ ∈ ch_t, arrSignLe ν₁ τ₃ :=
        (hC21.1 ν₁).mp (hC21.2.2.2.1 u₁).1
      have hAct2 : ν₂ ∈ arrRealizable planes_t 2 ∧ ∃ τ₃ ∈ ch_t, arrSignLe ν₂ τ₃ :=
        (hC21.1 ν₂).mp (hC21.2.2.2.1 u₂).1
      have hb_tet_of : ∀ ν ∈ arrRealizable planes_t 2, (∃ τ₃ ∈ ch_t, arrSignLe ν τ₃) →
          arrBary planes_t 2 ν ∈ stdTetSet3 := by
        rintro ν hν ⟨τ₃, hτ₃, hLe⟩
        have hb_rel := (hSpec.2.2.2.2.2.2.2.2.2.1 ν hν).2.2.1
        have hb_cl := (hSpec.2.2.2.2.1 ν hν _ hb_rel.1).mpr (by rw [hb_rel.2]; exact hSpec.1 ν)
        exact (hChProps τ₃ hτ₃).2.2.2
          (((hSpec.2.2.2.2.2.1 ν hν τ₃ (hChProps τ₃ hτ₃).1).mpr hLe) hb_cl)
      have hb₁_tet := hb_tet_of ν₁ hAct1.1 hAct1.2
      have hb₂_tet := hb_tet_of ν₂ hAct2.1 hAct2.2
      rw [hPos1, hPos2] at hSignEq
      have hRel1 := (hSpec.2.2.2.2.2.2.2.2.2.1 ν₁ hAct1.1).2.2.1
      have hRel2 := (hSpec.2.2.2.2.2.2.2.2.2.1 ν₂ hAct2.1).2.2.1
      have hLe12 : arrSignLe ν₁ ν₂ := by
        rw [← hRel1.2, ← hRel2.2]
        exact (hC6 t ht _ hb₁_tet _ hb₂_tet).mpr (by rw [hSignEq]; exact fun _ => Or.inl rfl)
      have hLe21 : arrSignLe ν₂ ν₁ := by
        rw [← hRel2.2, ← hRel1.2]
        exact (hC6 t ht _ hb₂_tet _ hb₁_tet).mpr (by rw [hSignEq]; exact fun _ => Or.inl rfl)
      have hν_eq : ν₁ = ν₂ := hSpec.2.2.1 ν₁ ν₂ hLe12 hLe21
      exact hC21.2.1 hν_eq
    exact ⟨hChNe, hChProps, hCover0, hInjEmb⟩

  
  have hC13 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (_ht : t ∈ K₁.tets) (r₀ : Fin 4),
      fc1sbBSlots K₁ t = [r₀] →
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let F₂ := {u ∈ stdTetSet3 | fc1sbStdBary u r₀ = 0}
      (fc1sbCh2 K₁ M_grid ℒ t).Nonempty ∧
      (⋃ τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t, arrClosedFace planes_t 2 τ₂) = F₂ ∧
      (∀ τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t,
        ∀ s : Fin 4, s ≠ r₀ → 0 < fc1sbStdBary (arrBary planes_t 2 τ₂) s) ∧
      (∀ fl ∈ fc1sbFlags3 K₁ M_grid ℒ t,
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2.1
        let u₂ := arrBary planes_t 2 fl.2.2
        u₀ ∈ F₂ ∧ u₁ ∈ F₂ ∧ u₂ ∈ F₂ ∧
        det3Vec (u₀ - fc1sbStdCorner r₀) (u₁ - fc1sbStdCorner r₀) (u₂ - fc1sbStdCorner r₀) ≠ 0) := by
    intro t ht r₀ h1
    dsimp only
    have hc4 := hCard4 t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht hc4)
    let F₂ : Set R3 := {u ∈ stdTetSet3 | fc1sbStdBary u r₀ = 0}
    have hInIntFace_iff : ∀ u : R3, fc1sbInIntFace K₁ t u ↔ u ∈ F₂ := by
      intro u
      unfold fc1sbInIntFace
      rw [h1]
      simp [F₂]
    obtain ⟨i_r0, hn_r0_ne, hp_r0_eval, hp_r0_dir⟩ := hFacetPlane ht r₀
    let p_r0 := planes_t[i_r0.val]'i_r0.isLt
    let n_r0 := p_r0.1
    let span_r0 : Submodule ℝ R3 := ℝ ∙ n_r0
    let W₂ : Submodule ℝ R3 := span_r0ᗮ
    have hMemW2_iff : ∀ v : R3, v ∈ W₂ ↔ δBary v r₀ = 0 := by
      intro v
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hp_r0_dir v]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hM_ne, fun h => by rw [h, mul_zero]⟩
    have hDimSpan : Module.finrank ℝ ↥span_r0 = 1 := finrank_span_singleton hn_r0_ne
    have hDimSum : Module.finrank ℝ ↥span_r0 + Module.finrank ℝ ↥W₂ = Module.finrank ℝ R3 :=
      Submodule.finrank_add_finrank_orthogonal span_r0
    have hDimW2 : Module.finrank ℝ ↥W₂ = 2 := by omega
    have hCh2Sub : ∀ τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t,
        τ₂ ∈ arrRealizable planes_t 2 ∧ arrClosedFace planes_t 2 τ₂ ⊆ F₂ := by
      intro τ₂ hτ₂
      simp only [fc1sbCh2, Finset.mem_filter] at hτ₂
      rcases hτ₂ with ⟨hτ₂_real, _, hb_face⟩
      rw [hInIntFace_iff] at hb_face
      refine ⟨hτ₂_real, ?_⟩
      intro x hx
      exact ⟨((hC7 t ht τ₂ hτ₂_real).1.mp hb_face.1) hx,
        ((hC7 t ht τ₂ hτ₂_real).2 r₀).mp hb_face.2 x hx⟩
    have hCh2Pos : ∀ τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t,
        ∀ s : Fin 4, s ≠ r₀ → 0 < fc1sbStdBary (arrBary planes_t 2 τ₂) s := by
      intro τ₂ hτ₂ s hs_ne
      simp only [fc1sbCh2, Finset.mem_filter] at hτ₂
      rcases hτ₂ with ⟨hτ₂_real, hτ₂_rk2, hb_face⟩
      rw [hInIntFace_iff] at hb_face
      let b := arrBary planes_t 2 τ₂
      have hb_rel : b ∈ arrRelInt planes_t 2 τ₂ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_real).2.2.1
      have hnn : 0 ≤ fc1sbStdBary b s := (hMemStdTet_iff b).mp hb_face.1 s
      by_contra hnot_pos
      have hbs0 : fc1sbStdBary b s = 0 := le_antisymm (not_lt.mp hnot_pos) hnn
      have hτ_r0_1 : τ₂ i_r0 = 1 := by
        rw [← hb_rel.2]
        dsimp [arrPtSign]
        have heq0 : inner ℝ n_r0 b = p_r0.2 := by
          have := hp_r0_eval b; rw [hb_face.2, mul_zero] at this; linarith
        rw [if_neg (by linarith), if_pos heq0]
      have hDirLe : arrDirSubmod planes_t τ₂ ≤ W₂ := by
        intro v hv
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact hv i_r0 hτ_r0_1
      obtain ⟨i_s, _, hp_s_eval, hp_s_dir⟩ := hFacetPlane ht s
      let p_s := planes_t[i_s.val]'i_s.isLt
      have hτ_s_1 : τ₂ i_s = 1 := by
        rw [← hb_rel.2]
        dsimp [arrPtSign]
        have heqs : inner ℝ p_s.1 b = p_s.2 := by
          have := hp_s_eval b; rw [hbs0, mul_zero] at this; linarith
        rw [if_neg (by linarith), if_pos heqs]
      have hCardEr2 : (((Finset.univ : Finset (Fin 4)).erase r₀).erase s).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs_ne, Finset.mem_univ s⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r₀)]
        simp
      obtain ⟨s', hs'_mem⟩ := Finset.card_pos.mp
        (by omega : 0 < (((Finset.univ : Finset (Fin 4)).erase r₀).erase s).card)
      have hs'_ne_s : s' ≠ s := (Finset.mem_erase.mp hs'_mem).1
      have hs'_ne_r0 : s' ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs'_mem).2).1
      let w_star := fc1sbStdCorner s - fc1sbStdCorner s'
      have hw_in_W2 : w_star ∈ W₂ := by
        rw [hMemW2_iff]
        dsimp [w_star]
        rw [hδBary_corner_sub s s' r₀, if_neg (Ne.symm hs_ne), if_neg (Ne.symm hs'_ne_r0), sub_self]
      have hw_not_Dir : w_star ∉ arrDirSubmod planes_t τ₂ := by
        intro hw_dir
        have h0 : inner ℝ p_s.1 w_star = 0 := hw_dir i_s hτ_s_1
        rw [hp_s_dir w_star] at h0
        dsimp [w_star] at h0
        rw [hδBary_corner_sub s s' s, if_pos rfl, if_neg (Ne.symm hs'_ne_s), sub_zero, mul_one] at h0
        exact hM_ne h0
      have hStrictLt : arrDirSubmod planes_t τ₂ < W₂ :=
        lt_of_le_not_ge hDirLe (fun hge => hw_not_Dir (hge hw_in_W2))
      have hRankLt : arrRank planes_t τ₂ < Module.finrank ℝ ↥W₂ :=
        Submodule.finrank_lt_finrank_of_lt hStrictLt
      dsimp only [planes_t] at hRankLt hτ₂_rk2
      omega
    have hDense1 : ∀ u ∈ F₂, ∀ r : ℝ, 0 < r →
        ∃ τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t, ∃ z ∈ arrClosedFace planes_t 2 τ₂, dist u z < r := by
      intro u hu r hr
      let c_F2 : R3 :=
        if r₀.val = 0 then BraidClosure.mkR3 (1 / 3) (1 / 3) (1 / 3)
        else if r₀.val = 1 then BraidClosure.mkR3 0 (1 / 3) (1 / 3)
        else if r₀.val = 2 then BraidClosure.mkR3 (1 / 3) 0 (1 / 3)
        else BraidClosure.mkR3 (1 / 3) (1 / 3) 0
      have hc_bary : ∀ s : Fin 4, fc1sbStdBary c_F2 s = if s = r₀ then 0 else 1 / 3 := by
        intro s
        fin_cases r₀ <;> fin_cases s <;>
          simp [c_F2, fc1sbStdBary, BraidClosure.mkR3] <;> norm_num
      have hc_tet : c_F2 ∈ stdTetSet3 :=
        (hMemStdTet_iff c_F2).mpr (fun s => by rw [hc_bary s]; split_ifs <;> norm_num)
      have hu_norm : ‖u‖ ≤ 2 := hStdTet_norm_le2 u hu.1
      have hc_norm : ‖c_F2‖ ≤ 2 := hStdTet_norm_le2 c_F2 hc_tet
      have hdiff_norm : ‖u - c_F2‖ ≤ 4 := by
        calc ‖u - c_F2‖ ≤ ‖u‖ + ‖c_F2‖ := norm_sub_le u c_F2
          _ ≤ 4 := by linarith
      let θ : ℝ := min (1 / 2) (r / 8)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le_r8 : θ ≤ r / 8 := min_le_right _ _
      let y₀ : R3 := (1 - θ) • u + θ • c_F2
      have hy0_r0 : fc1sbStdBary y₀ r₀ = 0 := by
        rw [hStdBary_aff (1 - θ) θ u c_F2 r₀ (by ring), hu.2, hc_bary r₀, if_pos rfl]
        ring
      have hy0_other : ∀ s : Fin 4, s ≠ r₀ → θ / 3 ≤ fc1sbStdBary y₀ s := by
        intro s hs_ne
        rw [hStdBary_aff (1 - θ) θ u c_F2 s (by ring), hc_bary s, if_neg hs_ne]
        have hus : 0 ≤ fc1sbStdBary u s := (hMemStdTet_iff u).mp hu.1 s
        have hmul : 0 ≤ (1 - θ) * fc1sbStdBary u s := mul_nonneg (by linarith) hus
        linarith
      let ρ₀ : ℝ := min (θ / 16) (r / 4)
      have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) (by linarith)
      have hρ₀_le1 : ρ₀ ≤ θ / 16 := min_le_left _ _
      have hρ₀_le2 : ρ₀ ≤ r / 4 := min_le_right _ _
      obtain ⟨d, hd_W2, hd_norm, hd_avoid⟩ := hAvoidSubspace W₂ planes_t y₀ ρ₀ hρ₀_pos
      let z := y₀ + d
      have hz_r0 : fc1sbStdBary z r₀ = 0 := by
        rw [hStdBary_add y₀ d r₀, hy0_r0, (hMemW2_iff d).mp hd_W2, add_zero]
      have hz_other : ∀ s : Fin 4, s ≠ r₀ → 0 < fc1sbStdBary z s := by
        intro s hs_ne
        rw [hStdBary_add y₀ d s]
        have hy_s := hy0_other s hs_ne
        have hd_s := (abs_le.mp (hδBary_bound d s)).1
        linarith
      have hz_tet : z ∈ stdTetSet3 := by
        rw [hMemStdTet_iff]
        intro s
        by_cases hs : s = r₀
        · rw [hs, hz_r0]
        · exact le_of_lt (hz_other s hs)
      have hz_cube : z ∈ closedCube3 2 := hStdTet_sub_cube2 hz_tet
      have hdist_uz : dist u z < r := by
        rw [dist_eq_norm]
        have hEqDiff : u - z = θ • (u - c_F2) - d := by
          dsimp [z, y₀]
          ext i
          simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hEqDiff]
        have htri : ‖θ • (u - c_F2) - d‖ ≤ ‖θ • (u - c_F2)‖ + ‖d‖ := norm_sub_le _ _
        have hsm : ‖θ • (u - c_F2)‖ = θ * ‖u - c_F2‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have hprod_le : θ * ‖u - c_F2‖ ≤ (r / 8) * 4 := by
          nlinarith [norm_nonneg (u - c_F2)]
        linarith
      let τ₂ := arrPtSign planes_t z
      have hτ₂_real_rel := hSpec.2.2.2.1 z hz_cube
      have hτ₂_real : τ₂ ∈ arrRealizable planes_t 2 := hτ₂_real_rel.1
      have hz_rel : z ∈ arrRelInt planes_t 2 τ₂ := hτ₂_real_rel.2
      have hz_cl : z ∈ arrClosedFace planes_t 2 τ₂ :=
        (hSpec.2.2.2.2.1 τ₂ hτ₂_real z hz_cube).mpr (by rw [hz_rel.2]; exact hSpec.1 τ₂)
      have hτ₂_r0_1 : τ₂ i_r0 = 1 := by
        dsimp [τ₂, arrPtSign]
        have heq0 : inner ℝ n_r0 z = p_r0.2 := by
          have := hp_r0_eval z; rw [hz_r0, mul_zero] at this; linarith
        rw [if_neg (by linarith), if_pos heq0]
      have hDirEqW2 : arrDirSubmod planes_t τ₂ = W₂ := by
        refine le_antisymm ?_ ?_
        · intro v hv
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact hv i_r0 hτ₂_r0_1
        · intro w hw i_p hτ_i1
          by_contra hne0
          let q := planes_t[i_p.val]'i_p.isLt
          have hq_mem : q ∈ planes_t := List.getElem_mem i_p.isLt
          have havoid_q : inner ℝ q.1 z ≠ q.2 := hd_avoid q hq_mem ⟨w, hw, hne0⟩
          dsimp [τ₂, arrPtSign] at hτ_i1
          by_cases hlt : inner ℝ q.1 z < q.2
          · rw [if_pos hlt] at hτ_i1; exact absurd hτ_i1 (by decide)
          · rw [if_neg hlt, if_neg havoid_q] at hτ_i1; exact absurd hτ_i1 (by decide)
      have hτ₂_rk2 : arrRank planes_t τ₂ = 2 := by
        unfold arrRank
        rw [hDirEqW2, hDimW2]
      let b := arrBary planes_t 2 τ₂
      have hb_rel : b ∈ arrRelInt planes_t 2 τ₂ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_real).2.2.1
      have hb_r0 : fc1sbStdBary b r₀ = 0 := by
        have hb_i1 : arrPtSign planes_t b i_r0 = 1 := by rw [hb_rel.2]; exact hτ₂_r0_1
        dsimp [arrPtSign] at hb_i1
        have heq0 : inner ℝ n_r0 b = p_r0.2 := by
          by_cases hlt : inner ℝ n_r0 b < p_r0.2
          · rw [if_pos hlt] at hb_i1; exact absurd hb_i1 (by decide)
          · rw [if_neg hlt] at hb_i1
            by_cases heq : inner ℝ n_r0 b = p_r0.2
            · exact heq
            · rw [if_neg heq] at hb_i1; exact absurd hb_i1 (by decide)
        have hprod0 : (M_grid : ℝ) * fc1sbStdBary b r₀ = 0 := by linarith [hp_r0_eval b]
        exact (mul_eq_zero.mp hprod0).resolve_left hM_ne
      have hb_tet : b ∈ stdTetSet3 := by
        rw [hMemStdTet_iff]
        intro s
        by_cases hs : s = r₀
        · rw [hs, hb_r0]
        · obtain ⟨i_s, _, hp_s_eval, _⟩ := hFacetPlane ht s
          let p_s := planes_t[i_s.val]'i_s.isLt
          have hzs_pos : 0 < fc1sbStdBary z s := hz_other s hs
          have hz_gt : p_s.2 < inner ℝ p_s.1 z := by
            have hprod : 0 < (M_grid : ℝ) * fc1sbStdBary z s := mul_pos hM_pos hzs_pos
            linarith [hp_s_eval z]
          have hτ_s2 : τ₂ i_s = 2 := by
            dsimp [τ₂, arrPtSign]
            rw [if_neg (by linarith), if_neg (by linarith)]
          have hb_s2 : arrPtSign planes_t b i_s = 2 := by rw [hb_rel.2]; exact hτ_s2
          have hb_gt : p_s.2 < inner ℝ p_s.1 b := by
            dsimp [arrPtSign] at hb_s2
            by_contra hle
            push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · rw [if_pos hlt] at hb_s2; exact absurd hb_s2 (by decide)
            · rw [if_neg (by linarith), if_pos heq] at hb_s2; exact absurd hb_s2 (by decide)
          have hprod_pos : 0 < (M_grid : ℝ) * fc1sbStdBary b s := by linarith [hp_s_eval b]
          exact le_of_lt (pos_of_mul_pos_right hprod_pos (le_of_lt hM_pos))
      have hτ₂_ch2 : τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t := by
        simp only [fc1sbCh2, Finset.mem_filter]
        exact ⟨hτ₂_real, hτ₂_rk2, (hInIntFace_iff b).mpr ⟨hb_tet, hb_r0⟩⟩
      exact ⟨τ₂, hτ₂_ch2, z, hz_cl, hdist_uz⟩
    have hCh2Ne : (fc1sbCh2 K₁ M_grid ℒ t).Nonempty := by
      let c_seed : R3 :=
        if r₀.val = 0 then BraidClosure.mkR3 (1 / 3) (1 / 3) (1 / 3)
        else if r₀.val = 1 then BraidClosure.mkR3 0 (1 / 3) (1 / 3)
        else if r₀.val = 2 then BraidClosure.mkR3 (1 / 3) 0 (1 / 3)
        else BraidClosure.mkR3 (1 / 3) (1 / 3) 0
      have hc_F2 : c_seed ∈ F₂ := by
        fin_cases r₀ <;> simp [F₂, c_seed, stdTetSet3, fc1sbStdBary, BraidClosure.mkR3] <;> norm_num
      obtain ⟨τ₂, hτ₂, _⟩ := hDense1 c_seed hc_F2 1 (by norm_num)
      exact ⟨τ₂, hτ₂⟩
    have hCover1 : (⋃ τ₂ ∈ fc1sbCh2 K₁ M_grid ℒ t, arrClosedFace planes_t 2 τ₂) = F₂ :=
      hDenseUnionEq planes_t hSpec (fc1sbCh2 K₁ M_grid ℒ t) F₂
        (fun τ₂ hτ₂ => (hCh2Sub τ₂ hτ₂).1)
        (by
          rintro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨τ₂, hτ₂, hx_cl⟩
          exact (hCh2Sub τ₂ hτ₂).2 hx_cl)
        hDense1
    have hFlags3Det : ∀ fl ∈ fc1sbFlags3 K₁ M_grid ℒ t,
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2.1
        let u₂ := arrBary planes_t 2 fl.2.2
        u₀ ∈ F₂ ∧ u₁ ∈ F₂ ∧ u₂ ∈ F₂ ∧
        det3Vec (u₀ - fc1sbStdCorner r₀) (u₁ - fc1sbStdCorner r₀) (u₂ - fc1sbStdCorner r₀) ≠ 0 := by
      intro fl hfl
      dsimp only
      simp only [fc1sbFlags3, Finset.mem_filter, Finset.mem_univ, true_and] at hfl
      rcases hfl with ⟨hfl0_real, hfl1_real, hfl2_ch, hrk0, hrk1, hLe01, hLe12⟩
      obtain ⟨hfl2_real, hSub2_F2⟩ := hCh2Sub fl.2.2 hfl2_ch
      have hrk2 : arrRank planes_t fl.2.2 = 2 := by
        simp only [fc1sbCh2, Finset.mem_filter] at hfl2_ch
        exact hfl2_ch.2.1
      let u₀ := arrBary planes_t 2 fl.1
      let u₁ := arrBary planes_t 2 fl.2.1
      let u₂ := arrBary planes_t 2 fl.2.2
      have hu0_rel := (hSpec.2.2.2.2.2.2.2.2.2.1 fl.1 hfl0_real).2.2.1
      have hu1_rel := (hSpec.2.2.2.2.2.2.2.2.2.1 fl.2.1 hfl1_real).2.2.1
      have hu2_rel := (hSpec.2.2.2.2.2.2.2.2.2.1 fl.2.2 hfl2_real).2.2.1
      have hu0_cl0 := (hSpec.2.2.2.2.1 fl.1 hfl0_real u₀ hu0_rel.1).mpr
        (by rw [hu0_rel.2]; exact hSpec.1 _)
      have hu1_cl1 := (hSpec.2.2.2.2.1 fl.2.1 hfl1_real u₁ hu1_rel.1).mpr
        (by rw [hu1_rel.2]; exact hSpec.1 _)
      have hu2_cl2 := (hSpec.2.2.2.2.1 fl.2.2 hfl2_real u₂ hu2_rel.1).mpr
        (by rw [hu2_rel.2]; exact hSpec.1 _)
      have hu0_cl1 : u₀ ∈ arrClosedFace planes_t 2 fl.2.1 :=
        ((hSpec.2.2.2.2.2.1 fl.1 hfl0_real fl.2.1 hfl1_real).mpr hLe01) hu0_cl0
      have hu0_cl2 : u₀ ∈ arrClosedFace planes_t 2 fl.2.2 :=
        ((hSpec.2.2.2.2.2.1 fl.2.1 hfl1_real fl.2.2 hfl2_real).mpr hLe12) hu0_cl1
      have hu1_cl2 : u₁ ∈ arrClosedFace planes_t 2 fl.2.2 :=
        ((hSpec.2.2.2.2.2.1 fl.2.1 hfl1_real fl.2.2 hfl2_real).mpr hLe12) hu1_cl1
      have hu0_F2 : u₀ ∈ F₂ := hSub2_F2 hu0_cl2
      have hu1_F2 : u₁ ∈ F₂ := hSub2_F2 hu1_cl2
      have hu2_F2 : u₂ ∈ F₂ := hSub2_F2 hu2_cl2
      refine ⟨hu0_F2, hu1_F2, hu2_F2, ?_⟩
      have hu10_ne : u₁ - u₀ ≠ 0 := by
        intro hsub0
        have heq_u : u₁ = u₀ := sub_eq_zero.mp hsub0
        dsimp only [u₀, u₁] at heq_u
        have heq_fl : fl.2.1 = fl.1 := by rw [← hu1_rel.2, ← hu0_rel.2, heq_u]
        have hrk_eq : arrRank planes_t fl.2.1 = arrRank planes_t fl.1 := congrArg _ heq_fl
        dsimp only [planes_t] at hrk0 hrk1 hrk_eq
        omega
      have hex_sep : ∃ i_star : Fin planes_t.length, fl.2.1 i_star = 1 ∧ fl.2.2 i_star ≠ 1 := by
        by_contra hno
        push_neg at hno
        have heq12 : fl.2.1 = fl.2.2 := by
          funext i
          rcases hLe12 i with hEq | h1_eq
          · exact hEq
          · rw [h1_eq, (hno i h1_eq).symm]
        have hrk_eq : arrRank planes_t fl.2.1 = arrRank planes_t fl.2.2 := congrArg _ heq12
        dsimp only [planes_t] at hrk1 hrk2 hrk_eq
        omega
      obtain ⟨i_star, hfl1_star, hfl2_star⟩ := hex_sep
      let p_star := planes_t[i_star.val]'i_star.isLt
      have hu0_star : inner ℝ p_star.1 u₀ = p_star.2 := by
        have hle := (hu0_cl1.2 i_star).1 (by rw [hfl1_star]; decide)
        have hge := (hu0_cl1.2 i_star).2 (by rw [hfl1_star]; decide)
        linarith
      have hu1_star : inner ℝ p_star.1 u₁ = p_star.2 := by
        have hle := (hu1_cl1.2 i_star).1 (by rw [hfl1_star]; decide)
        have hge := (hu1_cl1.2 i_star).2 (by rw [hfl1_star]; decide)
        linarith
      have hu2_star_ne : inner ℝ p_star.1 u₂ ≠ p_star.2 := by
        intro heq
        apply hfl2_star
        rw [← hu2_rel.2]
        dsimp [arrPtSign]
        rw [if_neg (by linarith), if_pos heq]
      let P₀ := fc1sbStdCorner r₀
      let X := u₀ - P₀
      let Y := u₁ - u₀
      let Z := u₂ - u₀
      have hShiftEq : det3Vec (u₀ - P₀) (u₁ - P₀) (u₂ - P₀) = det3Vec X Y Z := by
        have hXY : X + Y = u₁ - P₀ := by dsimp [X, Y]; abel
        have hXZ : X + Z = u₂ - P₀ := by dsimp [X, Z]; abel
        rw [← hXY, ← hXZ]
        exact hDetShift1 X Y Z
      change det3Vec (u₀ - P₀) (u₁ - P₀) (u₂ - P₀) ≠ 0
      rw [hShiftEq]
      let A := n_r0
      let B := Y
      let C := p_star.1
      have hAX : inner ℝ A X = -(M_grid : ℝ) := by
        dsimp [A, X]
        rw [hp_r0_dir (u₀ - P₀), ← hStdBary_sub, hu0_F2.2, hCorner_bary r₀ r₀, if_pos rfl]
        ring
      have hAY : inner ℝ A Y = 0 := by
        dsimp [A, Y]
        rw [hp_r0_dir (u₁ - u₀), ← hStdBary_sub, hu1_F2.2, hu0_F2.2]
        ring
      have hAZ : inner ℝ A Z = 0 := by
        dsimp [A, Z]
        rw [hp_r0_dir (u₂ - u₀), ← hStdBary_sub, hu2_F2.2, hu0_F2.2]
        ring
      have hBY_ne : inner ℝ B Y ≠ 0 := by
        dsimp [B]
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu10_ne)
      have hCY : inner ℝ C Y = 0 := by
        dsimp [C, Y]
        rw [inner_sub_right, hu1_star, hu0_star, sub_self]
      have hCZ_ne : inner ℝ C Z ≠ 0 := by
        dsimp [C, Z]
        rw [inner_sub_right, hu0_star]
        exact sub_ne_zero.mpr hu2_star_ne
      have hProd : det3Vec A B C * det3Vec X Y Z ≠ 0 := by
        rw [hGramDet A B C X Y Z, hAX, hAY, hAZ, hCY]
        simp only [mul_zero, sub_zero, zero_mul, add_zero]
        exact mul_ne_zero (neg_ne_zero.mpr hM_ne) (mul_ne_zero hBY_ne hCZ_ne)
      exact right_ne_zero_of_mul hProd
    exact ⟨hCh2Ne, hCover1, hCh2Pos, hFlags3Det⟩

  
  have hC14 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (_ht : t ∈ K₁.tets)
      (r₀ r₁ : Fin 4),
      fc1sbBSlots K₁ t = [r₀, r₁] →
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let E₁ := {u ∈ stdTetSet3 | fc1sbStdBary u r₀ = 0 ∧ fc1sbStdBary u r₁ = 0}
      (fc1sbCh1 K₁ M_grid ℒ t).Nonempty ∧
      (⋃ τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t, arrClosedFace planes_t 2 τ₁) = E₁ ∧
      (∀ τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t,
        ∀ s : Fin 4, s ≠ r₀ → s ≠ r₁ → 0 < fc1sbStdBary (arrBary planes_t 2 τ₁) s) ∧
      (∀ fl ∈ fc1sbFlags2 K₁ M_grid ℒ t,
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2
        u₀ ∈ E₁ ∧ u₁ ∈ E₁ ∧
        det3Vec (fc1sbStdCorner r₁ - fc1sbStdCorner r₀)
                (u₀ - fc1sbStdCorner r₀) (u₁ - fc1sbStdCorner r₀) ≠ 0) := by
    intro t ht r₀ r₁ h2
    dsimp only
    have hc4 := hCard4 t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht hc4)
    let E₁ : Set R3 := {u ∈ stdTetSet3 | fc1sbStdBary u r₀ = 0 ∧ fc1sbStdBary u r₁ = 0}
    have hInIntFace2_iff : ∀ u : R3, fc1sbInIntFace K₁ t u ↔ u ∈ E₁ := by
      intro u
      unfold fc1sbInIntFace
      rw [h2]
      dsimp [E₁]
      constructor
      · rintro ⟨hu_tet, hall⟩
        exact ⟨hu_tet, hall r₀ (by simp), hall r₁ (by simp)⟩
      · rintro ⟨hu_tet, h0', h1'⟩
        refine ⟨hu_tet, ?_⟩
        intro r hr_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_in
        rcases hr_in with rfl | rfl
        · exact h0'
        · exact h1'
    have hr01_ne : r₀ ≠ r₁ := by
      intro hEq
      have hnd : (fc1sbBSlots K₁ t).Nodup := (List.nodup_finRange 4).filter _
      rw [h2, hEq] at hnd
      exact (List.nodup_cons.mp hnd).1 (by simp)
    let S_int : Finset (Fin 4) := ((Finset.univ : Finset (Fin 4)).erase r₀).erase r₁
    have hCardSint : S_int.card = 2 := by
      dsimp [S_int]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hr01_ne, Finset.mem_univ r₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ r₀)]
      simp
    obtain ⟨s₀, s₁, hs01_ne, hSint_eq⟩ := Finset.card_eq_two.mp hCardSint
    have hs0_mem : s₀ ∈ S_int := by rw [hSint_eq]; simp
    have hs1_mem : s₁ ∈ S_int := by rw [hSint_eq]; simp
    have hs0_ne_r1 : s₀ ≠ r₁ := (Finset.mem_erase.mp hs0_mem).1
    have hs0_ne_r0 : s₀ ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs0_mem).2).1
    have hs1_ne_r1 : s₁ ≠ r₁ := (Finset.mem_erase.mp hs1_mem).1
    have hs1_ne_r0 : s₁ ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs1_mem).2).1
    have hFourCases : ∀ m : Fin 4, m = r₀ ∨ m = r₁ ∨ m = s₀ ∨ m = s₁ := by
      intro m
      by_cases hm0 : m = r₀
      · exact Or.inl hm0
      · by_cases hm1 : m = r₁
        · exact Or.inr (Or.inl hm1)
        · have hm_in : m ∈ S_int :=
            Finset.mem_erase.mpr ⟨hm1, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩⟩
          rw [hSint_eq] at hm_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
          exact Or.inr (Or.inr hm_in)
    have hSum4Decomp : ∀ v : R3,
        δBary v r₀ + δBary v r₁ + δBary v s₀ + δBary v s₁ = 0 := by
      intro v
      have htot := hδBary_sum v
      have he1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) (δBary v) (Finset.mem_univ r₀)
      have he2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin 4)).erase r₀) (δBary v)
        (Finset.mem_erase.mpr ⟨Ne.symm hr01_ne, Finset.mem_univ r₁⟩)
      have he3 : ∑ x ∈ S_int, δBary v x = δBary v s₀ + δBary v s₁ := by
        rw [hSint_eq, Finset.sum_pair hs01_ne]
      dsimp only [S_int] at he3
      linarith
    obtain ⟨i_r0, _, hp_r0_eval, hp_r0_dir⟩ := hFacetPlane ht r₀
    obtain ⟨i_r1, _, hp_r1_eval, hp_r1_dir⟩ := hFacetPlane ht r₁
    let p_r0 := planes_t[i_r0.val]'i_r0.isLt
    let p_r1 := planes_t[i_r1.val]'i_r1.isLt
    let e₁₀ := fc1sbStdCorner s₁ - fc1sbStdCorner s₀
    have he10_bary : ∀ m : Fin 4,
        δBary e₁₀ m = (if m = s₁ then 1 else 0) - (if m = s₀ then 1 else 0) :=
      fun m => hδBary_corner_sub s₁ s₀ m
    have he10_ne : e₁₀ ≠ 0 := by
      intro h0
      have h1 := he10_bary s₁
      rw [h0, hδBary_zero s₁, if_pos rfl, if_neg (Ne.symm hs01_ne)] at h1
      norm_num at h1
    let W₁ : Submodule ℝ R3 := ℝ ∙ e₁₀
    have hDimW1 : Module.finrank ℝ ↥W₁ = 1 := finrank_span_singleton he10_ne
    have hMemW1_iff : ∀ v : R3, v ∈ W₁ ↔ (δBary v r₀ = 0 ∧ δBary v r₁ = 0) := by
      intro v
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        rw [hδBary_smul, hδBary_smul, he10_bary r₀, he10_bary r₁,
          if_neg (Ne.symm hs1_ne_r0), if_neg (Ne.symm hs0_ne_r0),
          if_neg (Ne.symm hs1_ne_r1), if_neg (Ne.symm hs0_ne_r1)]
        exact ⟨by ring, by ring⟩
      · rintro ⟨hv0, hv1⟩
        refine ⟨δBary v s₁, ?_⟩
        apply hδBary_ext
        intro m
        rw [hδBary_smul, he10_bary m]
        have h4 := hSum4Decomp v
        rcases hFourCases m with rfl | rfl | rfl | rfl
        · rw [if_neg (Ne.symm hs1_ne_r0), if_neg (Ne.symm hs0_ne_r0), hv0]; ring
        · rw [if_neg (Ne.symm hs1_ne_r1), if_neg (Ne.symm hs0_ne_r1), hv1]; ring
        · rw [if_neg hs01_ne, if_pos rfl]; linarith
        · rw [if_pos rfl, if_neg (Ne.symm hs01_ne)]; ring
    have hCh1Sub : ∀ τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t,
        τ₁ ∈ arrRealizable planes_t 2 ∧ arrClosedFace planes_t 2 τ₁ ⊆ E₁ := by
      intro τ₁ hτ₁
      simp only [fc1sbCh1, Finset.mem_filter] at hτ₁
      rcases hτ₁ with ⟨hτ₁_real, _, hb_face⟩
      rw [hInIntFace2_iff] at hb_face
      refine ⟨hτ₁_real, ?_⟩
      intro x hx
      exact ⟨((hC7 t ht τ₁ hτ₁_real).1.mp hb_face.1) hx,
        ((hC7 t ht τ₁ hτ₁_real).2 r₀).mp hb_face.2.1 x hx,
        ((hC7 t ht τ₁ hτ₁_real).2 r₁).mp hb_face.2.2 x hx⟩
    have hCh1Pos : ∀ τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t,
        ∀ s : Fin 4, s ≠ r₀ → s ≠ r₁ → 0 < fc1sbStdBary (arrBary planes_t 2 τ₁) s := by
      intro τ₁ hτ₁ s hs_r0 hs_r1
      simp only [fc1sbCh1, Finset.mem_filter] at hτ₁
      rcases hτ₁ with ⟨hτ₁_real, hτ₁_rk1, hb_face⟩
      rw [hInIntFace2_iff] at hb_face
      let b := arrBary planes_t 2 τ₁
      have hb_rel : b ∈ arrRelInt planes_t 2 τ₁ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_real).2.2.1
      have hnn : 0 ≤ fc1sbStdBary b s := (hMemStdTet_iff b).mp hb_face.1 s
      by_contra hnot_pos
      have hbs0 : fc1sbStdBary b s = 0 := le_antisymm (not_lt.mp hnot_pos) hnn
      have hτ_1_of_bary0 : ∀ q : Fin 4, fc1sbStdBary b q = 0 → ∀ v ∈ arrDirSubmod planes_t τ₁,
          δBary v q = 0 := by
        intro q hbq0 v hv
        obtain ⟨i_q, _, hp_q_eval, hp_q_dir⟩ := hFacetPlane ht q
        let p_q := planes_t[i_q.val]'i_q.isLt
        have heq_q : inner ℝ p_q.1 b = p_q.2 := by
          have := hp_q_eval b; rw [hbq0, mul_zero] at this; linarith
        have hτ_q1 : τ₁ i_q = 1 := by
          rw [← hb_rel.2]
          dsimp [arrPtSign]
          rw [if_neg (by linarith), if_pos heq_q]
        have hv_in : inner ℝ p_q.1 v = 0 := hv i_q hτ_q1
        rw [hp_q_dir v] at hv_in
        exact (mul_eq_zero.mp hv_in).resolve_left hM_ne
      have hDirBot : arrDirSubmod planes_t τ₁ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hv_r0 := hτ_1_of_bary0 r₀ hb_face.2.1 v hv
        have hv_r1 := hτ_1_of_bary0 r₁ hb_face.2.2 v hv
        have hv_s := hτ_1_of_bary0 s hbs0 v hv
        have h4 := hSum4Decomp v
        apply hδBary_ext
        intro m
        rw [hδBary_zero m]
        have hs_cases : s = s₀ ∨ s = s₁ := by
          rcases hFourCases s with h | h | h | h
          · exact absurd h hs_r0
          · exact absurd h hs_r1
          · exact Or.inl h
          · exact Or.inr h
        rcases hs_cases with rfl | rfl
        · rcases hFourCases m with rfl | rfl | rfl | rfl
          · exact hv_r0
          · exact hv_r1
          · exact hv_s
          · linarith
        · rcases hFourCases m with rfl | rfl | rfl | rfl
          · exact hv_r0
          · exact hv_r1
          · linarith
          · exact hv_s
      have hrk0 : arrRank planes_t τ₁ = 0 := by
        unfold arrRank
        rw [hDirBot, finrank_bot]
      dsimp only [planes_t] at hrk0 hτ₁_rk1
      omega
    have hDense2 : ∀ u ∈ E₁, ∀ r : ℝ, 0 < r →
        ∃ τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t, ∃ z ∈ arrClosedFace planes_t 2 τ₁, dist u z < r := by
      intro u hu r hr
      let c_E1 : R3 := (1 / 2 : ℝ) • fc1sbStdCorner s₀ + (1 / 2 : ℝ) • fc1sbStdCorner s₁
      have hc_bary : ∀ s : Fin 4,
          fc1sbStdBary c_E1 s = if (s = s₀ ∨ s = s₁) then 1 / 2 else 0 := by
        intro s
        dsimp [c_E1]
        rw [hStdBary_aff (1 / 2) (1 / 2) (fc1sbStdCorner s₀) (fc1sbStdCorner s₁) s (by norm_num),
          hCorner_bary s₀ s, hCorner_bary s₁ s]
        rcases hFourCases s with hs_eq | hs_eq | hs_eq | hs_eq <;> rw [hs_eq]
        · rw [if_neg hs0_ne_r0.symm, if_neg hs1_ne_r0.symm,
            if_neg (not_or.mpr ⟨hs0_ne_r0.symm, hs1_ne_r0.symm⟩)]; norm_num
        · rw [if_neg hs0_ne_r1.symm, if_neg hs1_ne_r1.symm,
            if_neg (not_or.mpr ⟨hs0_ne_r1.symm, hs1_ne_r1.symm⟩)]; norm_num
        · rw [if_pos rfl, if_neg hs01_ne, if_pos (Or.inl rfl)]; norm_num
        · rw [if_neg hs01_ne.symm, if_pos rfl, if_pos (Or.inr rfl)]; norm_num
      have hc_tet : c_E1 ∈ stdTetSet3 :=
        (hMemStdTet_iff c_E1).mpr (fun s => by rw [hc_bary s]; split_ifs <;> norm_num)
      have hu_norm : ‖u‖ ≤ 2 := hStdTet_norm_le2 u hu.1
      have hc_norm : ‖c_E1‖ ≤ 2 := hStdTet_norm_le2 c_E1 hc_tet
      have hdiff_norm : ‖u - c_E1‖ ≤ 4 := by
        calc ‖u - c_E1‖ ≤ ‖u‖ + ‖c_E1‖ := norm_sub_le u c_E1
          _ ≤ 4 := by linarith
      let θ : ℝ := min (1 / 2) (r / 8)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le_r8 : θ ≤ r / 8 := min_le_right _ _
      let y₀ : R3 := (1 - θ) • u + θ • c_E1
      have hy0_r0 : fc1sbStdBary y₀ r₀ = 0 := by
        rw [hStdBary_aff (1 - θ) θ u c_E1 r₀ (by ring), hu.2.1, hc_bary r₀,
          if_neg (not_or.mpr ⟨hs0_ne_r0.symm, hs1_ne_r0.symm⟩)]
        ring
      have hy0_r1 : fc1sbStdBary y₀ r₁ = 0 := by
        rw [hStdBary_aff (1 - θ) θ u c_E1 r₁ (by ring), hu.2.2, hc_bary r₁,
          if_neg (not_or.mpr ⟨hs0_ne_r1.symm, hs1_ne_r1.symm⟩)]
        ring
      have hy0_int : ∀ s : Fin 4, (s = s₀ ∨ s = s₁) → θ / 2 ≤ fc1sbStdBary y₀ s := by
        intro s hs_in
        rw [hStdBary_aff (1 - θ) θ u c_E1 s (by ring), hc_bary s, if_pos hs_in]
        have hus : 0 ≤ fc1sbStdBary u s := (hMemStdTet_iff u).mp hu.1 s
        have hmul : 0 ≤ (1 - θ) * fc1sbStdBary u s := mul_nonneg (by linarith) hus
        linarith
      let ρ₀ : ℝ := min (θ / 16) (r / 4)
      have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) (by linarith)
      have hρ₀_le1 : ρ₀ ≤ θ / 16 := min_le_left _ _
      have hρ₀_le2 : ρ₀ ≤ r / 4 := min_le_right _ _
      obtain ⟨d, hd_W1, hd_norm, hd_avoid⟩ := hAvoidSubspace W₁ planes_t y₀ ρ₀ hρ₀_pos
      obtain ⟨hd_r0, hd_r1⟩ := (hMemW1_iff d).mp hd_W1
      let z := y₀ + d
      have hz_r0 : fc1sbStdBary z r₀ = 0 := by rw [hStdBary_add, hy0_r0, hd_r0, add_zero]
      have hz_r1 : fc1sbStdBary z r₁ = 0 := by rw [hStdBary_add, hy0_r1, hd_r1, add_zero]
      have hz_int : ∀ s : Fin 4, (s = s₀ ∨ s = s₁) → 0 < fc1sbStdBary z s := by
        intro s hs_in
        rw [hStdBary_add y₀ d s]
        have hy_s := hy0_int s hs_in
        have hd_s := (abs_le.mp (hδBary_bound d s)).1
        linarith
      have hz_tet : z ∈ stdTetSet3 := by
        rw [hMemStdTet_iff]
        intro s
        rcases hFourCases s with hs_eq | hs_eq | hs_eq | hs_eq <;> rw [hs_eq]
        · rw [hz_r0]
        · rw [hz_r1]
        · exact le_of_lt (hz_int s₀ (Or.inl rfl))
        · exact le_of_lt (hz_int s₁ (Or.inr rfl))
      have hz_cube : z ∈ closedCube3 2 := hStdTet_sub_cube2 hz_tet
      have hdist_uz : dist u z < r := by
        rw [dist_eq_norm]
        have hEqDiff : u - z = θ • (u - c_E1) - d := by
          dsimp [z, y₀]
          ext i
          simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hEqDiff]
        have htri : ‖θ • (u - c_E1) - d‖ ≤ ‖θ • (u - c_E1)‖ + ‖d‖ := norm_sub_le _ _
        have hsm : ‖θ • (u - c_E1)‖ = θ * ‖u - c_E1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have hprod_le : θ * ‖u - c_E1‖ ≤ (r / 8) * 4 := by
          nlinarith [norm_nonneg (u - c_E1)]
        linarith
      let τ₁ := arrPtSign planes_t z
      have hτ₁_real_rel := hSpec.2.2.2.1 z hz_cube
      have hτ₁_real : τ₁ ∈ arrRealizable planes_t 2 := hτ₁_real_rel.1
      have hz_rel : z ∈ arrRelInt planes_t 2 τ₁ := hτ₁_real_rel.2
      have hz_cl : z ∈ arrClosedFace planes_t 2 τ₁ :=
        (hSpec.2.2.2.2.1 τ₁ hτ₁_real z hz_cube).mpr (by rw [hz_rel.2]; exact hSpec.1 τ₁)
      have hτ₁_r0_1 : τ₁ i_r0 = 1 := by
        dsimp [τ₁, arrPtSign]
        have heq0 : inner ℝ p_r0.1 z = p_r0.2 := by
          have := hp_r0_eval z; rw [hz_r0, mul_zero] at this; linarith
        rw [if_neg (by linarith), if_pos heq0]
      have hτ₁_r1_1 : τ₁ i_r1 = 1 := by
        dsimp [τ₁, arrPtSign]
        have heq1 : inner ℝ p_r1.1 z = p_r1.2 := by
          have := hp_r1_eval z; rw [hz_r1, mul_zero] at this; linarith
        rw [if_neg (by linarith), if_pos heq1]
      have hDirEqW1 : arrDirSubmod planes_t τ₁ = W₁ := by
        refine le_antisymm ?_ ?_
        · intro v hv
          rw [hMemW1_iff]
          have h0 : inner ℝ p_r0.1 v = 0 := hv i_r0 hτ₁_r0_1
          have h1' : inner ℝ p_r1.1 v = 0 := hv i_r1 hτ₁_r1_1
          rw [hp_r0_dir v] at h0
          rw [hp_r1_dir v] at h1'
          exact ⟨(mul_eq_zero.mp h0).resolve_left hM_ne, (mul_eq_zero.mp h1').resolve_left hM_ne⟩
        · intro w hw i_p hτ_i1
          by_contra hne0
          let q := planes_t[i_p.val]'i_p.isLt
          have hq_mem : q ∈ planes_t := List.getElem_mem i_p.isLt
          have havoid_q : inner ℝ q.1 z ≠ q.2 := hd_avoid q hq_mem ⟨w, hw, hne0⟩
          dsimp [τ₁, arrPtSign] at hτ_i1
          by_cases hlt : inner ℝ q.1 z < q.2
          · rw [if_pos hlt] at hτ_i1; exact absurd hτ_i1 (by decide)
          · rw [if_neg hlt, if_neg havoid_q] at hτ_i1; exact absurd hτ_i1 (by decide)
      have hτ₁_rk1 : arrRank planes_t τ₁ = 1 := by
        unfold arrRank
        rw [hDirEqW1, hDimW1]
      let b := arrBary planes_t 2 τ₁
      have hb_rel : b ∈ arrRelInt planes_t 2 τ₁ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_real).2.2.1
      have hb_zero_of : ∀ (i_q : Fin planes_t.length) (q : Fin 4),
          τ₁ i_q = 1 →
          (∀ x : R3, inner ℝ (planes_t[i_q.val]'i_q.isLt).1 x - (planes_t[i_q.val]'i_q.isLt).2 =
            (M_grid : ℝ) * fc1sbStdBary x q) →
          fc1sbStdBary b q = 0 := by
        intro i_q q hτ_q1 hp_q_eval
        have hb_i1 : arrPtSign planes_t b i_q = 1 := by rw [hb_rel.2]; exact hτ_q1
        dsimp [arrPtSign] at hb_i1
        let p_q := planes_t[i_q.val]'i_q.isLt
        have heq_q : inner ℝ p_q.1 b = p_q.2 := by
          by_cases hlt : inner ℝ p_q.1 b < p_q.2
          · rw [if_pos hlt] at hb_i1; exact absurd hb_i1 (by decide)
          · rw [if_neg hlt] at hb_i1
            by_cases heq : inner ℝ p_q.1 b = p_q.2
            · exact heq
            · rw [if_neg heq] at hb_i1; exact absurd hb_i1 (by decide)
        have hprod0 : (M_grid : ℝ) * fc1sbStdBary b q = 0 := by linarith [hp_q_eval b]
        exact (mul_eq_zero.mp hprod0).resolve_left hM_ne
      have hb_r0 : fc1sbStdBary b r₀ = 0 := hb_zero_of i_r0 r₀ hτ₁_r0_1 hp_r0_eval
      have hb_r1 : fc1sbStdBary b r₁ = 0 := hb_zero_of i_r1 r₁ hτ₁_r1_1 hp_r1_eval
      have hb_tet : b ∈ stdTetSet3 := by
        rw [hMemStdTet_iff]
        intro s
        rcases hFourCases s with hs_eq | hs_eq | hs_eq | hs_eq <;> rw [hs_eq]
        · rw [hb_r0]
        · rw [hb_r1]
        · obtain ⟨i_s0, _, hp_s0_eval, _⟩ := hFacetPlane ht s₀
          let p_s0 := planes_t[i_s0.val]'i_s0.isLt
          have hz_gt : p_s0.2 < inner ℝ p_s0.1 z := by
            have hprod := mul_pos hM_pos (hz_int s₀ (Or.inl rfl))
            linarith [hp_s0_eval z]
          have hτ_s2 : τ₁ i_s0 = 2 := by
            dsimp [τ₁, arrPtSign]; rw [if_neg (by linarith), if_neg (by linarith)]
          have hb_s2 : arrPtSign planes_t b i_s0 = 2 := by rw [hb_rel.2]; exact hτ_s2
          have hb_gt : p_s0.2 < inner ℝ p_s0.1 b := by
            dsimp [arrPtSign] at hb_s2
            by_contra hle; push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · rw [if_pos hlt] at hb_s2; exact absurd hb_s2 (by decide)
            · rw [if_neg (by linarith), if_pos heq] at hb_s2; exact absurd hb_s2 (by decide)
          exact le_of_lt (pos_of_mul_pos_right (by linarith [hp_s0_eval b]) (le_of_lt hM_pos))
        · obtain ⟨i_s1, _, hp_s1_eval, _⟩ := hFacetPlane ht s₁
          let p_s1 := planes_t[i_s1.val]'i_s1.isLt
          have hz_gt : p_s1.2 < inner ℝ p_s1.1 z := by
            have hprod := mul_pos hM_pos (hz_int s₁ (Or.inr rfl))
            linarith [hp_s1_eval z]
          have hτ_s2 : τ₁ i_s1 = 2 := by
            dsimp [τ₁, arrPtSign]; rw [if_neg (by linarith), if_neg (by linarith)]
          have hb_s2 : arrPtSign planes_t b i_s1 = 2 := by rw [hb_rel.2]; exact hτ_s2
          have hb_gt : p_s1.2 < inner ℝ p_s1.1 b := by
            dsimp [arrPtSign] at hb_s2
            by_contra hle; push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · rw [if_pos hlt] at hb_s2; exact absurd hb_s2 (by decide)
            · rw [if_neg (by linarith), if_pos heq] at hb_s2; exact absurd hb_s2 (by decide)
          exact le_of_lt (pos_of_mul_pos_right (by linarith [hp_s1_eval b]) (le_of_lt hM_pos))
      have hτ₁_ch1 : τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t := by
        simp only [fc1sbCh1, Finset.mem_filter]
        exact ⟨hτ₁_real, hτ₁_rk1, (hInIntFace2_iff b).mpr ⟨hb_tet, hb_r0, hb_r1⟩⟩
      exact ⟨τ₁, hτ₁_ch1, z, hz_cl, hdist_uz⟩
    have hCh1Ne : (fc1sbCh1 K₁ M_grid ℒ t).Nonempty := by
      let c_seed : R3 := (1 / 2 : ℝ) • fc1sbStdCorner s₀ + (1 / 2 : ℝ) • fc1sbStdCorner s₁
      have hc_tet : c_seed ∈ stdTetSet3 := by
        rw [hMemStdTet_iff]
        intro s
        dsimp [c_seed]
        rw [hStdBary_aff (1 / 2) (1 / 2) _ _ s (by norm_num), hCorner_bary, hCorner_bary]
        split_ifs <;> norm_num
      have hc_r0 : fc1sbStdBary c_seed r₀ = 0 := by
        dsimp [c_seed]
        rw [hStdBary_aff (1 / 2) (1 / 2) _ _ r₀ (by norm_num),
          hCorner_bary s₀ r₀, hCorner_bary s₁ r₀,
          if_neg hs0_ne_r0.symm, if_neg hs1_ne_r0.symm]
        norm_num
      have hc_r1 : fc1sbStdBary c_seed r₁ = 0 := by
        dsimp [c_seed]
        rw [hStdBary_aff (1 / 2) (1 / 2) _ _ r₁ (by norm_num),
          hCorner_bary s₀ r₁, hCorner_bary s₁ r₁,
          if_neg hs0_ne_r1.symm, if_neg hs1_ne_r1.symm]
        norm_num
      obtain ⟨τ₁, hτ₁, _⟩ := hDense2 c_seed ⟨hc_tet, hc_r0, hc_r1⟩ 1 (by norm_num)
      exact ⟨τ₁, hτ₁⟩
    have hCover2 : (⋃ τ₁ ∈ fc1sbCh1 K₁ M_grid ℒ t, arrClosedFace planes_t 2 τ₁) = E₁ :=
      hDenseUnionEq planes_t hSpec (fc1sbCh1 K₁ M_grid ℒ t) E₁
        (fun τ₁ hτ₁ => (hCh1Sub τ₁ hτ₁).1)
        (by
          rintro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨τ₁, hτ₁, hx_cl⟩
          exact (hCh1Sub τ₁ hτ₁).2 hx_cl)
        hDense2
    have hFlags2Det : ∀ fl ∈ fc1sbFlags2 K₁ M_grid ℒ t,
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2
        u₀ ∈ E₁ ∧ u₁ ∈ E₁ ∧
        det3Vec (fc1sbStdCorner r₁ - fc1sbStdCorner r₀)
                (u₀ - fc1sbStdCorner r₀) (u₁ - fc1sbStdCorner r₀) ≠ 0 := by
      intro fl hfl
      dsimp only
      simp only [fc1sbFlags2, Finset.mem_filter, Finset.mem_univ, true_and] at hfl
      rcases hfl with ⟨hfl0_real, hfl1_ch, hrk0, hLe01⟩
      obtain ⟨hfl1_real, hSub1_E1⟩ := hCh1Sub fl.2 hfl1_ch
      have hrk1 : arrRank planes_t fl.2 = 1 := by
        simp only [fc1sbCh1, Finset.mem_filter] at hfl1_ch
        exact hfl1_ch.2.1
      let u₀ := arrBary planes_t 2 fl.1
      let u₁ := arrBary planes_t 2 fl.2
      have hu0_rel := (hSpec.2.2.2.2.2.2.2.2.2.1 fl.1 hfl0_real).2.2.1
      have hu1_rel := (hSpec.2.2.2.2.2.2.2.2.2.1 fl.2 hfl1_real).2.2.1
      have hu0_cl0 := (hSpec.2.2.2.2.1 fl.1 hfl0_real u₀ hu0_rel.1).mpr
        (by rw [hu0_rel.2]; exact hSpec.1 _)
      have hu1_cl1 := (hSpec.2.2.2.2.1 fl.2 hfl1_real u₁ hu1_rel.1).mpr
        (by rw [hu1_rel.2]; exact hSpec.1 _)
      have hu0_cl1 : u₀ ∈ arrClosedFace planes_t 2 fl.2 :=
        ((hSpec.2.2.2.2.2.1 fl.1 hfl0_real fl.2 hfl1_real).mpr hLe01) hu0_cl0
      have hu0_E1 : u₀ ∈ E₁ := hSub1_E1 hu0_cl1
      have hu1_E1 : u₁ ∈ E₁ := hSub1_E1 hu1_cl1
      refine ⟨hu0_E1, hu1_E1, ?_⟩
      have hu10_ne : u₁ - u₀ ≠ 0 := by
        intro hsub0
        have heq_u : u₁ = u₀ := sub_eq_zero.mp hsub0
        dsimp only [u₀, u₁] at heq_u
        have heq_fl : fl.2 = fl.1 := by rw [← hu1_rel.2, ← hu0_rel.2, heq_u]
        have hrk_eq : arrRank planes_t fl.2 = arrRank planes_t fl.1 := congrArg _ heq_fl
        dsimp only [planes_t] at hrk0 hrk1 hrk_eq
        omega
      let P₀ := fc1sbStdCorner r₀
      let P₁ := fc1sbStdCorner r₁
      let X := P₁ - P₀
      let Y := u₀ - P₀
      let Z := u₁ - u₀
      have hShiftEq : det3Vec (P₁ - P₀) (u₀ - P₀) (u₁ - P₀) = det3Vec X Y Z := by
        have hYZ : Y + Z = u₁ - P₀ := by dsimp [Y, Z]; abel
        rw [← hYZ]
        exact hDetShift2 X Y Z
      change det3Vec (P₁ - P₀) (u₀ - P₀) (u₁ - P₀) ≠ 0
      rw [hShiftEq]
      let A := p_r1.1
      let B := p_r0.1 + p_r1.1
      let C := Z
      have hAX : inner ℝ A X = (M_grid : ℝ) := by
        dsimp [A, X, P₁, P₀]
        rw [hp_r1_dir (fc1sbStdCorner r₁ - fc1sbStdCorner r₀),
          hδBary_corner_sub r₁ r₀ r₁, if_pos rfl, if_neg (Ne.symm hr01_ne)]
        ring
      have hAY : inner ℝ A Y = 0 := by
        dsimp [A, Y, P₀]
        rw [hp_r1_dir (u₀ - fc1sbStdCorner r₀), ← hStdBary_sub,
          hu0_E1.2.2, hCorner_bary r₀ r₁, if_neg (Ne.symm hr01_ne)]
        ring
      have hAZ : inner ℝ A Z = 0 := by
        dsimp [A, Z]
        rw [hp_r1_dir (u₁ - u₀), ← hStdBary_sub, hu1_E1.2.2, hu0_E1.2.2]
        ring
      have hBY : inner ℝ B Y = -(M_grid : ℝ) := by
        dsimp [B]
        rw [inner_add_left, hAY]
        dsimp [Y, P₀]
        rw [hp_r0_dir (u₀ - fc1sbStdCorner r₀), ← hStdBary_sub,
          hu0_E1.2.1, hCorner_bary r₀ r₀, if_pos rfl]
        ring
      have hBZ : inner ℝ B Z = 0 := by
        dsimp [B]
        rw [inner_add_left, hAZ]
        dsimp [Z]
        rw [hp_r0_dir (u₁ - u₀), ← hStdBary_sub, hu1_E1.2.1, hu0_E1.2.1]
        ring
      have hCZ_ne : inner ℝ C Z ≠ 0 := by
        dsimp [C]
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu10_ne)
      have hProd : det3Vec A B C * det3Vec X Y Z ≠ 0 := by
        rw [hGramDet A B C X Y Z, hAX, hAY, hAZ, hBY, hBZ]
        simp only [zero_mul, sub_zero, add_zero]
        exact mul_ne_zero hM_ne (mul_ne_zero (neg_ne_zero.mpr hM_ne) hCZ_ne)
      exact right_ne_zero_of_mul hProd
    exact ⟨hCh1Ne, hCover2, hCh1Pos, hFlags2Det⟩

  exact ⟨hδ_pos, hM_ge1, hMesh6, hCoordSub, hC5, hC6, hC7,
    hC8, hC9, hC10, hC11, hC12, hC13, hC14, hC15⟩

