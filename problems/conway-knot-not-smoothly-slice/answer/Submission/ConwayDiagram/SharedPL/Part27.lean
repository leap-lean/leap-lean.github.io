import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part24
import Submission.ConwayDiagram.SharedPL.Part25
import Submission.ConwayDiagram.SharedPL.Part26

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem nobs_inplace_collar_offset_lid_cap : ∀ (σ_side_sel : Bool) (σ_ori ρ₁ ρ₀ η_out η_in ε₀ σ_side : ℝ)
      (cells_X₂ : List PolyCell3) (Φ₂₁ : R3 → R3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      0 < η_in → η_in ≤ η_out → η_out ≤ 1 / 2 →
      0 < ε₀ → ε₀ ≤ η_in / 4 →
      (σ_side = 1 ∨ σ_side = -1) →
      (let σ := nobsSideSign σ_side_sel
       let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
       IsPolyCellPartition X₂ cells_X₂ →
       IsPiecewiseAffineMapOn X₂ Φ₂₁ →
       Set.InjOn Φ₂₁ X₂ →
       (∀ x ∈ X₂, |(Φ₂₁ x) 2| ≤ η_out ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)) →
       (∀ y ∈ Set.Icc (-1 : ℝ) 1,
         Φ₂₁ (mkCubePt (-1 / 2, y) 0) = mkCubePt (1 / 2, σ_ori * y) 0) →
       (∀ x ∈ X₂,
         ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
         ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
         (|(Φ₂₁ x) 1| < 1 ↔ |x 1| < 1)) →
       (∀ q ∈ nobsCollar2D σ ρ₀, q.1 ≠ -1 / 2 →
         0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) →
       ∃ (s_star ε δ₀ x_bot x_top : ℝ)
         (D_lid W_keep : Set R3)
         (cells_lid cells_keep : List PolyCell3)
         (Ψ_cap : R3 → R3),
         0 < s_star ∧ 0 < ε ∧ s_star + ε ≤ ε₀ ∧ 2 * s_star ≤ ρ₀ ∧
         0 < δ₀ ∧ 4 * (s_star + ε) < δ₀ ∧ δ₀ + s_star + ε ≤ η_in ∧
         0 < σ * (x_bot + 1 / 2) ∧ σ * (x_bot + 1 / 2) ≤ ρ₀ / 4 ∧
         0 < σ * (x_top + 1 / 2) ∧ σ * (x_top + 1 / 2) ≤ ρ₀ / 4 ∧
         IsClosed D_lid ∧
         IsClosed W_keep ∧
         D_lid ∪ W_keep = closedCube3 1 ∧
         Disjoint (interior D_lid) (interior W_keep) ∧
         IsPolyCellPartition D_lid cells_lid ∧
         IsPolyCellPartition W_keep cells_keep ∧
         (∀ x ∈ D_lid, σ * (x 0 + 1 / 2) ≤ ρ₀ / 4) ∧
         (∀ x ∈ closedCube3 1, σ * (x 0 + 1 / 2) ≤ 0 → x ∈ D_lid \ W_keep) ∧
         IsPiecewiseAffineMapOn D_lid Ψ_cap ∧
         Set.InjOn Ψ_cap D_lid ∧
         (∀ x ∈ D_lid,
           (Ψ_cap x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) 1 ∧
           |(Ψ_cap x) 1| ≤ 1 ∧
           |(Ψ_cap x) 2| ≤ η_in ∧
           δ₀ / 2 ≤ σ_side * (Ψ_cap x) 2) ∧
         (∀ x ∈ D_lid,
           max (|(Ψ_cap x) 0|) (|(Ψ_cap x) 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1) ∧
         (∀ x ∈ D_lid ∩ W_keep,
           nobsCollarShear3 σ ρ₀ s_star ε x ∈ X₂ ∧
           Ψ_cap x = Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε x)) ∧
         (∀ x ∈ D_lid, ∀ y ∈ W_keep,
           (y 0, y 1) ∈ nobsCollar2D σ ρ₀ →
           Ψ_cap x = Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε y) → x = y) ∧
         (∀ y ∈ W_keep, (y 0, y 1) ∈ nobsCollar2D σ ρ₀ →
           (Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε y)) 2 ≠ 0) ∧
         (∀ p : ℝ × ℝ,
           (mkCubePt (p.1, -1) 0 ∈ D_lid ↔ (|p.1| ≤ 1 ∧ σ * (p.1 - x_bot) ≤ 0)) ∧
           (mkCubePt (p.1, 1) 0 ∈ D_lid ↔ (|p.1| ≤ 1 ∧ σ * (p.1 - x_top) ≤ 0)) ∧
           (|p.2| ≤ 1 → (mkCubePt (-σ, p.2) 0 ∈ D_lid ∧ mkCubePt (σ, p.2) 0 ∉ D_lid))) ∧
         (let z_lid0 := (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2
          (Φ₂₁ (mkCubePt (x_top, 1) s_star)) 2 = z_lid0 ∧
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            if σ_side_sel then
              Ψ_cap (mkCubePt ((1 - α) * x_top + α * (-1), 1) 0) =
                (1 - α) • Φ₂₁ (mkCubePt (x_top, 1) s_star) + α • mkCubePt (1, σ_ori) z_lid0 ∧
              Ψ_cap (mkCubePt (-1, (1 - α) * 1 + α * (-1)) 0) =
                (1 - α) • mkCubePt (1, σ_ori) z_lid0 + α • mkCubePt (1, -σ_ori) z_lid0 ∧
              Ψ_cap (mkCubePt ((1 - α) * (-1) + α * x_bot, -1) 0) =
                (1 - α) • mkCubePt (1, -σ_ori) z_lid0 + α • Φ₂₁ (mkCubePt (x_bot, -1) s_star)
            else
              Ψ_cap (mkCubePt ((1 - α) * x_bot + α * 1, -1) 0) =
                (1 - α) • Φ₂₁ (mkCubePt (x_bot, -1) s_star) + α • mkCubePt (1, -σ_ori) z_lid0 ∧
              Ψ_cap (mkCubePt (1, (1 - α) * (-1) + α * 1) 0) =
                (1 - α) • mkCubePt (1, -σ_ori) z_lid0 + α • mkCubePt (1, σ_ori) z_lid0 ∧
              Ψ_cap (mkCubePt ((1 - α) * 1 + α * x_top, 1) 0) =
                (1 - α) • mkCubePt (1, σ_ori) z_lid0 + α • Φ₂₁ (mkCubePt (x_top, 1) s_star))) :=
by
  intro σ_side_sel σ_ori ρ₁ ρ₀ η_out η_in ε₀ σ_side cells_X₂ Φ₂₁
  intro hσ_ori hρ₁ hρ₀ hη_in hη_le hη_out_le hε₀ hε₀_le hσ_side
  intro σ X₂ hPart_X₂ hPA_Φ₂₁ hInj_Φ₂₁ hMaps_Φ₂₁ hId_Φ₂₁ hY_Φ₂₁ hSign_Φ₂₁

  
  have hε₀_le1 : ε₀ ≤ 1 := by linarith
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    cases σ_side_sel <;> simp [σ, nobsSideSign]
  have hσ_sq : σ * σ = 1 := by
    rcases hσ_cases with h | h <;> rw [h] <;> ring
  have hσ_abs : |σ| = 1 := by
    rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  have hσ_ori_sq : σ_ori * σ_ori = 1 := by
    rcases hσ_ori with h | h <;> rw [h] <;> ring
  have hσ_ori_abs : |σ_ori| = 1 := by
    rcases hσ_ori with h | h <;> rw [h] <;> norm_num
  have hσ_side_sq : σ_side * σ_side = 1 := by
    rcases hσ_side with h | h <;> rw [h] <;> ring
  have hσ_side_abs : |σ_side| = 1 := by
    rcases hσ_side with h | h <;> rw [h] <;> norm_num
  have hσ_side_ne : σ_side ≠ 0 := by
    rcases hσ_side with h | h <;> linarith

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMk_eta : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x; ext i; fin_cases i <;> rfl
  have hMk_inj : ∀ {p₁ p₂ : ℝ × ℝ} {z₁ z₂ : ℝ},
      mkCubePt p₁ z₁ = mkCubePt p₂ z₂ → p₁ = p₂ ∧ z₁ = z₂ := by
    intro p₁ p₂ z₁ z₂ h
    have h0 : (mkCubePt p₁ z₁) 0 = (mkCubePt p₂ z₂) 0 := congrArg (fun v : R3 => v 0) h
    have h1 : (mkCubePt p₁ z₁) 1 = (mkCubePt p₂ z₂) 1 := congrArg (fun v : R3 => v 1) h
    have h2 : (mkCubePt p₁ z₁) 2 = (mkCubePt p₂ z₂) 2 := congrArg (fun v : R3 => v 2) h
    exact ⟨Prod.ext h0 h1, h2⟩
  have hMk_in_cube : ∀ {p : ℝ × ℝ} {z : ℝ},
      p ∈ closedSquare2 1 → |z| ≤ 1 → mkCubePt p z ∈ closedCube3 1 := by
    intro p z hp hz i
    fin_cases i
    · exact hp.1
    · exact hp.2
    · exact hz
  have hMk_smul_add : ∀ (α : ℝ) (p₁ p₂ : ℝ × ℝ) (z₁ z₂ : ℝ),
      (1 - α) • mkCubePt p₁ z₁ + α • mkCubePt p₂ z₂ =
        mkCubePt ((1 - α) • p₁ + α • p₂) ((1 - α) * z₁ + α * z₂) := by
    intro α p₁ p₂ z₁ z₂
    ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]

  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const

  have hClosed_union : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hE : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hE]; exact isClosed_empty
    | cons hd tl ih =>
      have hU : {x : R3 | ∃ H ∈ hd :: tl, x ∈ polyCellSet H} =
          polyCellSet hd ∪ {x : R3 | ∃ H ∈ tl, x ∈ polyCellSet H} := by
        ext x; simp
      rw [hU]
      exact (hClosed_cell hd).union ih

  have hClosed_part : ∀ {S : Set R3} {L : List PolyCell3},
      IsPolyCellPartition S L → IsClosed S := by
    intro S L hP
    rw [hP.2.2]
    exact hClosed_union L

  have hCell_sub_part : ∀ {S : Set R3} {L : List PolyCell3},
      IsPolyCellPartition S L → ∀ H ∈ L, polyCellSet H ⊆ S := by
    intro S L hP H hH x hx
    rw [hP.2.2]
    exact ⟨H, hH, hx⟩

  have hPaste_part : ∀ {S₁ S₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition S₁ L₁ →
      IsPolyCellPartition S₂ L₂ →
      Disjoint (interior S₁) (interior S₂) →
      IsPolyCellPartition (S₁ ∪ S₂) (L₁ ++ L₂) := by
    intro S₁ S₂ L₁ L₂ hP₁ hP₂ hDisj
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      have hi_tot : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_tot : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
      change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
        (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        have hSub1 : interior (polyCellSet (L₁[i.val]'hi)) ⊆ interior S₁ :=
          interior_mono (hCell_sub_part hP₁ _ (List.getElem_mem _))
        have hSub2 : interior (polyCellSet (L₂[j.val - L₁.length]'(by omega))) ⊆ interior S₂ :=
          interior_mono (hCell_sub_part hP₂ _ (List.getElem_mem _))
        exact hDisj.mono hSub1 hSub2
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        have hSub1 : interior (polyCellSet (L₂[i.val - L₁.length]'(by omega))) ⊆ interior S₂ :=
          interior_mono (hCell_sub_part hP₂ _ (List.getElem_mem _))
        have hSub2 : interior (polyCellSet (L₁[j.val]'hj)) ⊆ interior S₁ :=
          interior_mono (hCell_sub_part hP₁ _ (List.getElem_mem _))
        exact hDisj.symm.mono hSub1 hSub2
      · have hi' : L₁.length ≤ i.val := Nat.le_of_not_lt hi
        have hj' : L₁.length ≤ j.val := Nat.le_of_not_lt hj
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right hi', List.getElem_append_right hj']
        exact hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩
          (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega)))
    · ext x
      rw [hP₁.2.2, hP₂.2.2]
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPaste_PA : ∀ {S₁ S₂ : Set R3} {F₁ F₂ F : R3 → R3},
      Disjoint (interior S₁) (interior S₂) →
      IsPiecewiseAffineMapOn S₁ F₁ →
      IsPiecewiseAffineMapOn S₂ F₂ →
      Set.EqOn F F₁ S₁ →
      Set.EqOn F F₂ S₂ →
      IsPiecewiseAffineMapOn (S₁ ∪ S₂) F := by
    intro S₁ S₂ F₁ F₂ F hDisj ⟨hC₁, L₁, hP₁, hA₁⟩ ⟨hC₂, L₂, hP₂, hA₂⟩ hEq₁ hEq₂
    refine ⟨(hC₁.congr hEq₁).union_of_isClosed (hC₂.congr hEq₂)
        (hClosed_part hP₁) (hClosed_part hP₂),
      L₁ ++ L₂, hPaste_part hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      exact ⟨A, (hEq₁.mono (hCell_sub_part hP₁ H h1)).trans hA⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      exact ⟨A, (hEq₂.mono (hCell_sub_part hP₂ H h2)).trans hA⟩

  have hRefl_0 : ∀ x : R3, (reflectZ x) 0 = x 0 := fun _ => rfl
  have hRefl_1 : ∀ x : R3, (reflectZ x) 1 = x 1 := fun _ => rfl
  have hRefl_2 : ∀ x : R3, (reflectZ x) 2 = -(x 2) := fun _ => rfl
  have hRefl_invol : ∀ x : R3, reflectZ (reflectZ x) = x := by
    intro x; ext i; fin_cases i <;> simp [reflectZ]
  have hRefl_mk : ∀ (p : ℝ × ℝ) (z : ℝ), reflectZ (mkCubePt p z) = mkCubePt p (-z) := by
    intro p z; ext i; fin_cases i <;> simp [reflectZ, mkCubePt, BraidClosure.mkR3]
  let reflectZLin : R3 →ₗ[ℝ] R3 := {
    toFun := reflectZ
    map_add' := fun x y => by ext i; fin_cases i <;> simp [reflectZ] <;> ring
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [reflectZ] <;> ring
  }
  have hCont_refl : Continuous reflectZ := reflectZLin.continuous_of_finiteDimensional
  let reflectZHomeo : R3 ≃ₜ R3 := {
    toFun := reflectZ
    invFun := reflectZ
    left_inv := hRefl_invol
    right_inv := hRefl_invol
    continuous_toFun := hCont_refl
    continuous_invFun := hCont_refl
  }
  have hRefl_inner : ∀ n x : R3, inner ℝ (reflectZ n) x = inner ℝ n (reflectZ x) := by
    intro n x
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [reflectZ]
  have hRefl_cell : ∀ H : PolyCell3, polyCellSet (reflectZPolyCell H) = reflectZ ⁻¹' polyCellSet H := by
    intro H; ext x
    simp only [reflectZPolyCell, polyCellSet, Set.mem_preimage, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro h p hp
      have h1 := h (reflectZ p.1, p.2) ⟨p, hp, rfl⟩
      rwa [hRefl_inner] at h1
    · rintro h _ ⟨p, hp, rfl⟩
      rw [hRefl_inner]
      exact h p hp
  have hRefl_part : ∀ {S : Set R3} {L : List PolyCell3},
      IsPolyCellPartition S L →
      IsPolyCellPartition (reflectZ ⁻¹' S) (L.map reflectZPolyCell) := by
    intro S L hP
    refine ⟨?_, ?_, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      obtain ⟨y, hy⟩ := hP.1 H hH
      have hInt : interior (polyCellSet (reflectZPolyCell H)) =
          reflectZHomeo ⁻¹' interior (polyCellSet H) := by
        rw [hRefl_cell]; exact (reflectZHomeo.preimage_interior _).symm
      rw [hInt]
      refine ⟨reflectZ y, ?_⟩
      show reflectZ (reflectZ y) ∈ interior (polyCellSet H)
      rw [hRefl_invol]; exact hy
    · intro i j hij
      have hi : i.val < L.length := by simpa using i.isLt
      have hj : j.val < L.length := by simpa using j.isLt
      change Disjoint (interior (polyCellSet ((L.map reflectZPolyCell)[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map reflectZPolyCell)[j.val]'j.isLt)))
      simp only [List.getElem_map]
      have hInt1 : interior (polyCellSet (reflectZPolyCell (L[i.val]'hi))) =
          reflectZHomeo ⁻¹' interior (polyCellSet (L[i.val]'hi)) := by
        rw [hRefl_cell]; exact (reflectZHomeo.preimage_interior _).symm
      have hInt2 : interior (polyCellSet (reflectZPolyCell (L[j.val]'hj))) =
          reflectZHomeo ⁻¹' interior (polyCellSet (L[j.val]'hj)) := by
        rw [hRefl_cell]; exact (reflectZHomeo.preimage_interior _).symm
      rw [hInt1, hInt2]
      exact (hP.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun h => hij (Fin.ext (Fin.mk.inj h)))).preimage reflectZHomeo
    · ext x
      simp only [Set.mem_preimage]
      nth_rw 1 [hP.2.2]
      simp [hRefl_cell]
  have hRefl_PA : ∀ {S : Set R3} {G : R3 → R3},
      IsPiecewiseAffineMapOn S G →
      IsPiecewiseAffineMapOn (reflectZ ⁻¹' S) (fun x => G (reflectZ x)) := by
    intro S G ⟨hC, L, hP, hA⟩
    refine ⟨hC.comp hCont_refl.continuousOn (fun _ hx => hx),
      L.map reflectZPolyCell, hRefl_part hP, ?_⟩
    intro H' hH'
    rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
    obtain ⟨A, hAH⟩ := hA H hH
    refine ⟨A.comp reflectZLin.toAffineMap, ?_⟩
    intro x hx
    rw [hRefl_cell] at hx
    exact hAH hx

  have hCutoff_bounds : ∀ x₀ : ℝ,
      0 ≤ nobsCollarCutoff σ ρ₀ x₀ ∧ nobsCollarCutoff σ ρ₀ x₀ ≤ 1 := by
    intro x₀
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hCutoff_in : ∀ {x₀ : ℝ}, σ * (x₀ + 1 / 2) ≤ ρ₀ / 2 →
      nobsCollarCutoff σ ρ₀ x₀ = 1 := by
    intro x₀ hle
    have hdiv : (σ * (x₀ + 1 / 2)) / (ρ₀ / 2) ≤ 1 :=
      (div_le_one (by linarith [hρ₀.1])).mpr hle
    unfold nobsCollarCutoff
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hShear_in : ∀ {s_st ε_sh : ℝ} {x : R3},
      σ * (x 0 + 1 / 2) ≤ ρ₀ / 2 →
      nobsCollarShear3 σ ρ₀ s_st ε_sh x = mkCubePt (x 0, x 1) (s_st + ε_sh * x 2) := by
    intro s_st ε_sh x hle
    ext i; fin_cases i <;>
      simp [nobsCollarShear3, mkCubePt, BraidClosure.mkR3, hCutoff_in hle]

  have hZip_reverse : ∀ {α β γ : Type} (f : α → β → γ) (l₁ : List α) (l₂ : List β),
      l₁.length = l₂.length →
      List.zipWith f l₁.reverse l₂.reverse = (List.zipWith f l₁ l₂).reverse := by
    intro α β γ f l₁ l₂ hlen
    refine List.ext_getElem ?_ ?_
    · simp [hlen]
    · intro i hi1 hi2
      simp [List.getElem_zipWith, List.getElem_reverse, hlen]

  have hZip_neg : ∀ (P V : List (ℝ × ℝ)) (δ : ℝ),
      List.zipWith (fun p v => p + δ • v) P (V.map Neg.neg) =
        List.zipWith (fun p v => p + (-δ) • v) P V := by
    intro P V δ
    rw [List.zipWith_map_right]
    congr 1; funext p v; ext <;> simp [smul_eq_mul]

  have hZip_domPoly : ∀ (qs vs : List (ℝ × ℝ)) (δ : ℝ),
      vs.length = qs.length →
      List.zipWith (fun p v => p + δ • v)
          (nobsCapDomPoly σ_side_sel qs) (nobsCapDomVel σ_side_sel vs) =
        nobsCapDomPoly σ_side_sel (List.zipWith (fun p v => p + δ • v) qs vs) := by
    intro qs vs δ hlen
    cases σ_side_sel <;>
      simp [nobsCapDomPoly, nobsCapDomVel, List.zipWith_append, hlen.symm,
        hZip_reverse _ _ _ hlen.symm]

  have hZip_tgtPoly : ∀ (ps vs : List (ℝ × ℝ)) (δ : ℝ),
      vs.length = ps.length →
      List.zipWith (fun p v => p + δ • v)
          (nobsCapTgtPoly σ_side_sel σ_ori ps) (nobsCapTgtVel σ_side_sel vs) =
        nobsCapTgtPoly σ_side_sel σ_ori (List.zipWith (fun p v => p + δ • v) ps vs) := by
    intro ps vs δ hlen
    cases σ_side_sel <;>
      simp [nobsCapTgtPoly, nobsCapTgtVel, List.zipWith_append, hlen.symm,
        hZip_reverse _ _ _ hlen.symm]

  have hGetD_eq_getElem : ∀ {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) (d : α),
      l.getD i d = l[i]'hi := by
    intro α l i hi d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

  have hGetD_app_lt : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α),
      i < l₁.length → (l₁ ++ l₂).getD i d = l₁.getD i d := by
    intro α l₁ l₂ i d hi
    have hi' : i < (l₁ ++ l₂).length := by rw [List.length_append]; omega
    rw [hGetD_eq_getElem _ i hi', hGetD_eq_getElem _ i hi, List.getElem_append_left hi]

  have hGetD_app_ge : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α),
      l₁.length ≤ i → i < l₁.length + l₂.length →
      (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
    intro α l₁ l₂ i d hge hlt
    have hi' : i < (l₁ ++ l₂).length := by rw [List.length_append]; exact hlt
    have hi2 : i - l₁.length < l₂.length := by omega
    rw [hGetD_eq_getElem _ i hi', hGetD_eq_getElem _ _ hi2, List.getElem_append_right hge]

  have hGetD_rev : ∀ {α : Type} (l : List α) (i : ℕ) (d : α),
      i < l.length → l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
    intro α l i d hi
    have hi_rev : i < l.reverse.length := by simpa using hi
    have hi_sub : l.length - 1 - i < l.length := by omega
    rw [hGetD_eq_getElem _ i hi_rev, hGetD_eq_getElem _ _ hi_sub, List.getElem_reverse]

  
  let hWind : WindingEngineSpec := w_ray_engine_and_triangle
  let hMeisters : MeistersParabolaProp :=
    meisters_polygon_triangulation_and_parabola_homeo hWind

  obtain ⟨s_star, ε_slab, δ₀, κ, u_lo_half, u_hi_half, q₀, p₀, vDom, vTgt,
      α_line, γ_line, δ_line,
      hs_pos, hε_slab_pos, hsε_slab_le_ε0, h2s_le_ρ0,
      hδ₀_pos, h4sε_slab_lt_δ0, hδ0_sε_slab_le_η,
      hκ_cases, hu_lo_pos, hu_lo_lt_hi, hu_hi_le_ρ04,
      hq0_len2, hp0_len, hvDom_len, hvTgt_len,
      hLines_spec, hDom_par0, hAff_chambers, hOuter_bounds, hCross_ps2⟩ :=
    nobs_collar_clean_strip_cramer_flow σ_side_sel σ_ori ρ₁ ρ₀ η_out η_in ε₀ σ_side
      cells_X₂ Φ₂₁ hσ_ori hρ₁ hρ₀ hη_in hη_le hη_out_le hε₀ hε₀_le hσ_side
      hPart_X₂ hPA_Φ₂₁ hInj_Φ₂₁ hMaps_Φ₂₁ hId_Φ₂₁ hY_Φ₂₁ hSign_Φ₂₁

  have hκ_sq : κ * κ = 1 := by
    rcases hκ_cases with h | h <;> rw [h] <;> ring
  have hκ_abs : |κ| = 1 := by
    rcases hκ_cases with h | h <;> rw [h] <;> norm_num

  let N : ℕ := q₀.length - 1
  have hN_pos : 1 ≤ N := by dsimp [N]; omega
  have hq0_eq_N1 : q₀.length = N + 1 := by dsimp [N]; omega
  have h0_lt_q0 : 0 < q₀.length := by omega
  have hN_lt_q0 : N < q₀.length := by omega

  obtain ⟨hα0, hγ0, hδ0, hαN, hγN, hδN, hvDom0_y, hvDomN_y, hLine_ord, hVert_line⟩ := hLines_spec
  change α_line N = 0 at hαN
  change γ_line N = 0 at hγN
  change δ_line N = 1 at hδN
  change (vDom.getD N (0, 0)).2 = 0 at hvDomN_y

  let x_bot : ℝ := (q₀.getD 0 (0, 0)).1
  let x_top : ℝ := (q₀.getD N (0, 0)).1
  have hs_star_Icc : s_star ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) :=
    ⟨by linarith only [hε_slab_pos], by linarith only [hε_slab_pos]⟩
  have hs_star_hi_Icc : s_star + ε_slab ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) :=
    ⟨by linarith only [hε_slab_pos], le_rfl⟩

  have hq0_0_eq : q₀.getD 0 (0, 0) = (x_bot, -1) := by
    have h0 := hVert_line ⟨0, h0_lt_q0⟩ s_star hs_star_Icc
    dsimp only at h0
    simp only [sub_self, zero_smul, add_zero] at h0
    ext
    · rfl
    · rw [h0.2, hα0, hγ0, hδ0]; ring

  have hq0_N_eq : q₀.getD N (0, 0) = (x_top, 1) := by
    have hN := hVert_line ⟨N, hN_lt_q0⟩ s_star hs_star_Icc
    dsimp only at hN
    simp only [sub_self, zero_smul, add_zero] at hN
    ext
    · rfl
    · rw [hN.2, hαN, hγN, hδN]; ring

  have hx_bot_bounds : 0 < σ * (x_bot + 1 / 2) ∧ σ * (x_bot + 1 / 2) ≤ ρ₀ / 4 := by
    have h0 := (hVert_line ⟨0, h0_lt_q0⟩ s_star hs_star_Icc).1
    dsimp only at h0
    simp only [sub_self, zero_smul, add_zero] at h0
    exact ⟨lt_trans hu_lo_pos h0.1, le_trans (le_of_lt h0.2) hu_hi_le_ρ04⟩

  have hx_top_bounds : 0 < σ * (x_top + 1 / 2) ∧ σ * (x_top + 1 / 2) ≤ ρ₀ / 4 := by
    have hN := (hVert_line ⟨N, hN_lt_q0⟩ s_star hs_star_Icc).1
    dsimp only at hN
    simp only [sub_self, zero_smul, add_zero] at hN
    exact ⟨lt_trans hu_lo_pos hN.1, le_trans (le_of_lt hN.2) hu_hi_le_ρ04⟩

  
  have hEnd_bot_tgt :
      Φ₂₁ (mkCubePt (x_bot, -1) s_star) =
        mkCubePt (p₀.getD 0 (0, 0)) (σ_side * (δ₀ + κ * s_star)) ∧
      (p₀.getD 0 (0, 0)).1 ≤ 3 / 4 ∧
      (p₀.getD 0 (0, 0)).2 = -σ_ori ∧
      (vTgt.getD 0 (0, 0)).2 = 0 := by
    obtain ⟨A_0, _, hSeg0⟩ := hAff_chambers ⟨0, by dsimp [N] at hN_pos ⊢; omega⟩
    have hA_s0 := hSeg0 s_star hs_star_Icc 0 ⟨le_rfl, zero_le_one⟩
    dsimp only at hA_s0
    simp only [sub_self, sub_zero, zero_smul, one_smul, add_zero] at hA_s0
    rw [hq0_0_eq] at hA_s0
    have hΦ_eq0 : Φ₂₁ (mkCubePt (x_bot, -1) s_star) =
        mkCubePt (p₀.getD 0 (0, 0)) (σ_side * (δ₀ + κ * s_star)) :=
      hA_s0.2.1.trans hA_s0.2.2
    have hp0_x : (p₀.getD 0 (0, 0)).1 ≤ 3 / 4 := by
      have hm := (hMaps_Φ₂₁ _ hA_s0.1).2.2
      rwa [hΦ_eq0, hMk_0] at hm
    have hp0_y : (p₀.getD 0 (0, 0)).2 = -σ_ori := by
      have hy := (hY_Φ₂₁ _ hA_s0.1).1.mpr (by rw [hMk_1])
      rwa [hΦ_eq0, hMk_1] at hy
    have hA_s1 := hSeg0 (s_star + ε_slab) hs_star_hi_Icc 0 ⟨le_rfl, zero_le_one⟩
    dsimp only at hA_s1
    simp only [add_sub_cancel_left, sub_zero, one_smul, zero_smul, add_zero] at hA_s1
    have hq1_y : (q₀.getD 0 (0, 0) + ε_slab • vDom.getD 0 (0, 0)).2 = -1 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq0_0_eq, hvDom0_y, mul_zero, add_zero]
    have hy1 := (hY_Φ₂₁ _ hA_s1.1).1.mpr (by rw [hMk_1, hq1_y])
    rw [hA_s1.2.1, hA_s1.2.2, hMk_1] at hy1
    have hv_y : (p₀.getD 0 (0, 0)).2 + ε_slab * (vTgt.getD 0 (0, 0)).2 = -σ_ori := hy1
    rw [hp0_y] at hv_y
    have hv0 : (vTgt.getD 0 (0, 0)).2 = 0 := by
      have hmul : ε_slab * (vTgt.getD 0 (0, 0)).2 = 0 := by linarith only [hv_y]
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hε_slab_pos)
    exact ⟨hΦ_eq0, hp0_x, hp0_y, hv0⟩

  have hEnd_top_tgt :
      Φ₂₁ (mkCubePt (x_top, 1) s_star) =
        mkCubePt (p₀.getD N (0, 0)) (σ_side * (δ₀ + κ * s_star)) ∧
      (p₀.getD N (0, 0)).1 ≤ 3 / 4 ∧
      (p₀.getD N (0, 0)).2 = σ_ori ∧
      (vTgt.getD N (0, 0)).2 = 0 := by
    have hNm1 : N - 1 < q₀.length - 1 := by change N - 1 < N; omega
    have hNm1_add : N - 1 + 1 = N := by omega
    obtain ⟨A_L, _, hSegL⟩ := hAff_chambers ⟨N - 1, hNm1⟩
    have hA_s0 := hSegL s_star hs_star_Icc 1 ⟨zero_le_one, le_rfl⟩
    dsimp only at hA_s0
    simp only [sub_self, zero_smul, add_zero, zero_add, one_smul, hNm1_add] at hA_s0
    rw [hq0_N_eq] at hA_s0
    have hΦ_eqN : Φ₂₁ (mkCubePt (x_top, 1) s_star) =
        mkCubePt (p₀.getD N (0, 0)) (σ_side * (δ₀ + κ * s_star)) :=
      hA_s0.2.1.trans hA_s0.2.2
    have hpN_x : (p₀.getD N (0, 0)).1 ≤ 3 / 4 := by
      have hm := (hMaps_Φ₂₁ _ hA_s0.1).2.2
      rwa [hΦ_eqN, hMk_0] at hm
    have hpN_y : (p₀.getD N (0, 0)).2 = σ_ori := by
      have hy := (hY_Φ₂₁ _ hA_s0.1).2.1.mpr (by rw [hMk_1])
      rwa [hΦ_eqN, hMk_1] at hy
    have hA_s1 := hSegL (s_star + ε_slab) hs_star_hi_Icc 1 ⟨zero_le_one, le_rfl⟩
    dsimp only at hA_s1
    simp only [add_sub_cancel_left, sub_self, zero_smul, zero_add, one_smul, hNm1_add] at hA_s1
    have hq1_y : (q₀.getD N (0, 0) + ε_slab • vDom.getD N (0, 0)).2 = 1 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq0_N_eq, hvDomN_y, mul_zero, add_zero]
    have hy1 := (hY_Φ₂₁ _ hA_s1.1).2.1.mpr (by rw [hMk_1, hq1_y])
    rw [hA_s1.2.1, hA_s1.2.2, hMk_1] at hy1
    have hv_y : (p₀.getD N (0, 0)).2 + ε_slab * (vTgt.getD N (0, 0)).2 = σ_ori := hy1
    rw [hpN_y] at hv_y
    have hvN : (vTgt.getD N (0, 0)).2 = 0 := by
      have hmul : ε_slab * (vTgt.getD N (0, 0)).2 = 0 := by linarith only [hv_y]
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hε_slab_pos)
    exact ⟨hΦ_eqN, hpN_x, hpN_y, hvN⟩

  
  have hTgt_par0 : ∀ k : Fin (q₀.length - 1),
      ∃ ν_t : ℝ,
        vTgt.getD (k.val + 1) (0, 0) - vTgt.getD k.val (0, 0) =
          ν_t • (p₀.getD (k.val + 1) (0, 0) - p₀.getD k.val (0, 0)) := by
    intro k
    obtain ⟨ν_d, hν_d⟩ := hDom_par0 k
    obtain ⟨A_k, _, hSeg_k⟩ := hAff_chambers k
    refine ⟨ν_d, ?_⟩
    have ha0 := (hSeg_k s_star hs_star_Icc 0 ⟨le_rfl, zero_le_one⟩).2.2
    have hb0 := (hSeg_k s_star hs_star_Icc 1 ⟨zero_le_one, le_rfl⟩).2.2
    have ha1 := (hSeg_k (s_star + ε_slab) hs_star_hi_Icc 0 ⟨le_rfl, zero_le_one⟩).2.2
    have hb1 := (hSeg_k (s_star + ε_slab) hs_star_hi_Icc 1 ⟨zero_le_one, le_rfl⟩).2.2
    simp only [sub_self, sub_zero, zero_smul, add_zero, one_smul, zero_add, add_sub_cancel_left] at ha0 hb0 ha1 hb1
    have hLin0 : A_k.linear (mkCubePt (q₀.getD (k.val + 1) (0, 0)) s_star -ᵥ
        mkCubePt (q₀.getD k.val (0, 0)) s_star) =
        A_k (mkCubePt (q₀.getD (k.val + 1) (0, 0)) s_star) -ᵥ
        A_k (mkCubePt (q₀.getD k.val (0, 0)) s_star) :=
      AffineMap.linear_apply_vsub A_k _ _
    have hLin1 : A_k.linear
        (mkCubePt (q₀.getD (k.val + 1) (0, 0) + ε_slab • vDom.getD (k.val + 1) (0, 0)) (s_star + ε_slab) -ᵥ
         mkCubePt (q₀.getD k.val (0, 0) + ε_slab • vDom.getD k.val (0, 0)) (s_star + ε_slab)) =
        A_k (mkCubePt (q₀.getD (k.val + 1) (0, 0) + ε_slab • vDom.getD (k.val + 1) (0, 0)) (s_star + ε_slab)) -ᵥ
        A_k (mkCubePt (q₀.getD k.val (0, 0) + ε_slab • vDom.getD k.val (0, 0)) (s_star + ε_slab)) :=
      AffineMap.linear_apply_vsub A_k _ _
    rw [ha0, hb0] at hLin0
    rw [ha1, hb1] at hLin1
    have hvsub_eq :
        (mkCubePt (q₀.getD (k.val + 1) (0, 0) + ε_slab • vDom.getD (k.val + 1) (0, 0)) (s_star + ε_slab) -ᵥ
         mkCubePt (q₀.getD k.val (0, 0) + ε_slab • vDom.getD k.val (0, 0)) (s_star + ε_slab)) =
        (1 + ε_slab * ν_d) •
          (mkCubePt (q₀.getD (k.val + 1) (0, 0)) s_star -ᵥ mkCubePt (q₀.getD k.val (0, 0)) s_star) := by
      have hν_fst := congrArg Prod.fst hν_d
      have hν_snd := congrArg Prod.snd hν_d
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hν_fst hν_snd
      ext i; fin_cases i
      · simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.isValue, hMk_0, Prod.fst_add, Prod.smul_fst]
        calc (q₀.getD (k.val + 1) (0, 0)).1 + ε_slab * (vDom.getD (k.val + 1) (0, 0)).1 -
               ((q₀.getD k.val (0, 0)).1 + ε_slab * (vDom.getD k.val (0, 0)).1)
            = ((q₀.getD (k.val + 1) (0, 0)).1 - (q₀.getD k.val (0, 0)).1) +
              ε_slab * ((vDom.getD (k.val + 1) (0, 0)).1 - (vDom.getD k.val (0, 0)).1) := by ring
          _ = ((q₀.getD (k.val + 1) (0, 0)).1 - (q₀.getD k.val (0, 0)).1) +
              ε_slab * (ν_d * ((q₀.getD (k.val + 1) (0, 0)).1 - (q₀.getD k.val (0, 0)).1)) := by rw [hν_fst]
          _ = (1 + ε_slab * ν_d) * ((q₀.getD (k.val + 1) (0, 0)).1 - (q₀.getD k.val (0, 0)).1) := by ring
      · simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.mk_one, Fin.isValue, hMk_1, Prod.snd_add, Prod.smul_snd]
        calc (q₀.getD (k.val + 1) (0, 0)).2 + ε_slab * (vDom.getD (k.val + 1) (0, 0)).2 -
               ((q₀.getD k.val (0, 0)).2 + ε_slab * (vDom.getD k.val (0, 0)).2)
            = ((q₀.getD (k.val + 1) (0, 0)).2 - (q₀.getD k.val (0, 0)).2) +
              ε_slab * ((vDom.getD (k.val + 1) (0, 0)).2 - (vDom.getD k.val (0, 0)).2) := by ring
          _ = ((q₀.getD (k.val + 1) (0, 0)).2 - (q₀.getD k.val (0, 0)).2) +
              ε_slab * (ν_d * ((q₀.getD (k.val + 1) (0, 0)).2 - (q₀.getD k.val (0, 0)).2)) := by rw [hν_snd]
          _ = (1 + ε_slab * ν_d) * ((q₀.getD (k.val + 1) (0, 0)).2 - (q₀.getD k.val (0, 0)).2) := by ring
      · change (s_star + ε_slab) - (s_star + ε_slab) = (1 + ε_slab * ν_d) * (s_star - s_star)
        ring
    rw [hvsub_eq, LinearMap.map_smul, hLin0] at hLin1
    have h0 := congrArg (fun v : R3 => v 0) hLin1
    have h1 := congrArg (fun v : R3 => v 1) hLin1
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hMk_0, hMk_1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h0 h1
    have hε_ne : ε_slab ≠ 0 := ne_of_gt hε_slab_pos
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      apply mul_left_cancel₀ hε_ne; linarith only [h0]
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      apply mul_left_cancel₀ hε_ne; linarith only [h1]

  
  let qs_at : ℝ → List (ℝ × ℝ) := fun s =>
    List.zipWith (fun p v => p + (s - s_star) • v) q₀ vDom
  let ps_at : ℝ → List (ℝ × ℝ) := fun s =>
    List.zipWith (fun p v => p + (s - s_star) • v) p₀ vTgt
  let f_at : ℝ → ℝ × ℝ → ℝ := fun s p =>
    σ_side * (Φ₂₁ (mkCubePt p s)) 2 - κ * s

  have hqs_len : ∀ s : ℝ, (qs_at s).length = q₀.length := by
    intro s; simp [qs_at, hvDom_len]
  have hps_len : ∀ s : ℝ, (ps_at s).length = q₀.length := by
    intro s; simp [ps_at, hp0_len, hvTgt_len]
  have hqs_getD : ∀ (s : ℝ) (m : ℕ), m < q₀.length →
      (qs_at s).getD m (0, 0) = q₀.getD m (0, 0) + (s - s_star) • vDom.getD m (0, 0) := by
    intro s m hm
    have hm_qs : m < (qs_at s).length := by rw [hqs_len]; exact hm
    have hm_vd : m < vDom.length := by rw [hvDom_len]; exact hm
    rw [hGetD_eq_getElem _ m hm_qs, hGetD_eq_getElem _ m hm, hGetD_eq_getElem _ m hm_vd]
    simp [qs_at, List.getElem_zipWith]
  have hps_getD : ∀ (s : ℝ) (m : ℕ), m < q₀.length →
      (ps_at s).getD m (0, 0) = p₀.getD m (0, 0) + (s - s_star) • vTgt.getD m (0, 0) := by
    intro s m hm
    have hm_ps : m < (ps_at s).length := by rw [hps_len]; exact hm
    have hm_p0 : m < p₀.length := by rw [hp0_len]; exact hm
    have hm_vt : m < vTgt.length := by rw [hvTgt_len]; exact hm
    rw [hGetD_eq_getElem _ m hm_ps, hGetD_eq_getElem _ m hm_p0, hGetD_eq_getElem _ m hm_vt]
    simp [ps_at, List.getElem_zipWith]

  have hSlice_s6 : ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
      let qs := qs_at s
      let ps := ps_at s
      let Pd := nobsCapDomPoly σ_side_sel qs
      let Pt := nobsCapTgtPoly σ_side_sel σ_ori ps
      IsSimplePoly2D Pd ∧
      (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Pd → wRay Pd x = 0 ∨ wRay Pd x = 1) ∧
      IsSimplePoly2D Pt ∧
      (∀ w ∈ jordanDisk2D Pt,
        w.1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) 1 ∧ |w.2| ≤ 1 ∧
        (max (|w.1|) (|w.2|) = 1 ↔
          w ∈ segment ℝ (1, -σ_ori) (1, σ_ori) ∪
              segment ℝ (ps.getD 0 (0, 0)) (1, -σ_ori) ∪
              segment ℝ (ps.getD N (0, 0)) (1, σ_ori))) ∧
      (∀ p : ℝ × ℝ,
        p ∈ jordanDisk2D Pd ↔
          (p ∈ closedSquare2 1 ∧
            (σ * (p.1 + 1 / 2) ≤ 0 ∨
             (0 ≤ σ * (p.1 + 1 / 2) ∧ σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 ∧ f_at s p ≤ δ₀)))) ∧
      (∀ p ∈ jordanDisk2D Pd,
        σ * (p.1 + 1 / 2) ≤ ρ₀ / 4 ∧
        (max (|p.1|) (|p.2|) = 1 ↔
          p ∈ segment ℝ (-σ, -1) (-σ, 1) ∪
              segment ℝ (-σ, -1) (qs.getD 0 (0, 0)) ∪
              segment ℝ (-σ, 1) (qs.getD N (0, 0)))) ∧
      (∀ p ∈ closedSquare2 1,
        0 ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 → f_at s p = δ₀ →
        (p ∈ polyArcSet2D qs ∧
         ∃ q_hi ∈ closedSquare2 1,
           0 ≤ σ * (q_hi.1 + 1 / 2) ∧ σ * (q_hi.1 + 1 / 2) ≤ ρ₀ / 2 ∧
           ∀ lam ∈ Set.Ioc (0 : ℝ) 1, δ₀ < f_at s ((1 - lam) • p + lam • q_hi))) ∧
      (∀ ps₂ : List (ℝ × ℝ),
        2 ≤ ps₂.length →
        Disjoint (polyArcSet2D ps₂) (polyArcSet2D ps) →
        (ps₂.getD 0 (0, 0)).1 < (ps.getD 0 (0, 0)).1 →
        (∀ j : Fin (ps₂.length - 1), ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let w := (1 - α) • ps₂.getD j.val (0, 0) + α • ps₂.getD (j.val + 1) (0, 0)
          w.1 ≤ 3 / 4 ∧ |w.2| ≤ 1 ∧
          (w.2 = -σ_ori ↔ (j.val = 0 ∧ α = 0)) ∧
          (w.2 = σ_ori ↔ (j.val + 1 = ps₂.length - 1 ∧ α = 1))) →
        Disjoint (polyArcSet2D ps₂) (jordanDisk2D Pt)) := by
    intro s hs
    have hs_wide : s ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab) :=
      ⟨by linarith only [hs.1, hs_pos, hε_slab_pos], hs.2⟩
    have hκs_lt : |κ * s| < δ₀ / 4 := by
      rw [abs_mul, hκ_abs, one_mul]
      have hs_abs : |s| ≤ s_star + ε_slab := abs_le.mpr hs_wide
      linarith only [hs_abs, h4sε_slab_lt_δ0]
    let β_s : ℕ → ℝ := fun m => γ_line m * s + δ_line m
    let ψ_s : ℝ × ℝ → ℝ × ℝ := fun p => ((Φ₂₁ (mkCubePt p s)) 0, (Φ₂₁ (mkCubePt p s)) 1)
    have hN_qs : (qs_at s).length - 1 = N := by rw [hqs_len]
    have hSeg_all : ∀ (k : Fin ((qs_at s).length - 1)) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        let q_pt := (1 - α) • (qs_at s).getD k.val (0, 0) + α • (qs_at s).getD (k.val + 1) (0, 0)
        let w := (1 - α) • (ps_at s).getD k.val (0, 0) + α • (ps_at s).getD (k.val + 1) (0, 0)
        mkCubePt q_pt s ∈ X₂ ∧
        Φ₂₁ (mkCubePt q_pt s) = mkCubePt w (σ_side * (δ₀ + κ * s)) := by
      intro k α hα
      have hk_N : k.val < q₀.length - 1 := by simpa only [hqs_len] using k.isLt
      have hk0 : k.val < q₀.length := by omega
      have hk1 : k.val + 1 < q₀.length := by omega
      obtain ⟨A_k, _, hSeg_k⟩ := hAff_chambers ⟨k.val, hk_N⟩
      have hSeg_call := hSeg_k s hs α hα
      dsimp only at hSeg_call
      obtain ⟨hx_X2, hΦ_A, hA_eq⟩ := hSeg_call
      rw [← hqs_getD s k.val hk0, ← hqs_getD s (k.val + 1) hk1] at hx_X2 hΦ_A hA_eq
      rw [← hps_getD s k.val hk0, ← hps_getD s (k.val + 1) hk1] at hA_eq
      exact ⟨hx_X2, hΦ_A.trans hA_eq⟩
    have hArc_X2_z : ∀ q_pt ∈ polyArcSet2D (qs_at s),
        mkCubePt q_pt s ∈ X₂ ∧
        Φ₂₁ (mkCubePt q_pt s) = mkCubePt (ψ_s q_pt) (σ_side * (δ₀ + κ * s)) := by
      intro q_pt hq_arc
      rcases Set.mem_iUnion.mp hq_arc with ⟨k, hk_seg⟩
      rw [segment_eq_image] at hk_seg
      rcases hk_seg with ⟨α, hα, rfl⟩
      have hk0 : k.val < (qs_at s).length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
      have hk1 : k.val + 1 < (qs_at s).length := Nat.add_lt_of_lt_sub k.isLt
      have hS := hSeg_all k α hα
      dsimp only at hS
      rw [hGetD_eq_getElem (qs_at s) k.val hk0, hGetD_eq_getElem (qs_at s) (k.val + 1) hk1] at hS
      refine ⟨hS.1, ?_⟩
      have h2 := congrArg (fun v : R3 => v 2) hS.2
      rw [hMk_2] at h2
      dsimp only [ψ_s]
      rw [← h2, hMk_eta]
    have hInj_ψ : Set.InjOn ψ_s (polyArcSet2D (qs_at s)) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      obtain ⟨hx₁, hΦ₁⟩ := hArc_X2_z q₁ hq₁
      obtain ⟨hx₂, hΦ₂⟩ := hArc_X2_z q₂ hq₂
      have hΦ_eq : Φ₂₁ (mkCubePt q₁ s) = Φ₂₁ (mkCubePt q₂ s) := by
        rw [hΦ₁, hΦ₂, hEq]
      exact (hMk_inj (hInj_Φ₂₁ hx₁ hx₂ hΦ_eq)).1
    have hApplied := nobs_planar_cap_polygons_and_disk_avoidance hWind hMeisters
      σ_side_sel σ_ori ρ₁ u_lo_half u_hi_half ρ₀ δ₀
      (qs_at s) (ps_at s) α_line β_s (f_at s) ψ_s
      hσ_ori hρ₁ hu_lo_pos hu_lo_lt_hi hu_hi_le_ρ04 hρ₀
      (by rw [hqs_len]; exact hq0_len2) (by rw [hps_len, hqs_len])
      hα0 (by dsimp [β_s]; rw [hγ0, hδ0]; ring)
      (by rw [hN_qs]; exact hαN) (by rw [hN_qs]; dsimp [β_s]; rw [hγN, hδN]; ring)
      (by
        rw [hN_qs]; intro k hk u hu
        have h := hLine_ord k hk s hs u hu
        dsimp only [β_s]; linarith only [h])
      (by
        intro m
        have hm0 : m.val < q₀.length := by simpa only [hqs_len] using m.isLt
        have hEq_qm : (qs_at s)[m.val]'m.isLt =
            q₀.getD m.val (0, 0) + (s - s_star) • vDom.getD m.val (0, 0) := by
          rw [← hGetD_eq_getElem (qs_at s) m.val m.isLt (0, 0), hqs_getD s m.val hm0]
        rw [hEq_qm]
        have hV := hVert_line ⟨m.val, hm0⟩ s hs
        dsimp only at hV
        obtain ⟨hum, hqm2⟩ := hV
        exact ⟨hum, by dsimp only [β_s]; linarith only [hqm2]⟩)
      (by
        intro p hp hu0 hulo
        have hp_col : p ∈ nobsCollar2D σ ρ₀ :=
          ⟨hp, hu0, le_trans hulo (by linarith only [hu_lo_lt_hi, hu_hi_le_ρ04, hρ₀.1])⟩
        have hlt := (hOuter_bounds p hp_col s hs_wide).1 hulo
        have hlt2 := (abs_lt.mp hlt).2
        have hκ1 := (abs_lt.mp hκs_lt).1
        dsimp only [f_at]
        linarith only [hlt2, hκ1, hδ₀_pos])
      (by
        intro p hp huhi hurho
        have hp_col : p ∈ nobsCollar2D σ ρ₀ :=
          ⟨hp, by linarith only [huhi, hu_lo_pos, hu_lo_lt_hi], by linarith only [hurho, hρ₀.1]⟩
        have hgt := (hOuter_bounds p hp_col s hs_wide).2 huhi
        have hκ2 := (abs_lt.mp hκs_lt).2
        dsimp only [f_at]
        linarith only [hgt, hκ2, hδ₀_pos])
      (by
        intro m
        have hm0 : m.val < q₀.length := by simpa only [hqs_len] using m.isLt
        rw [← hGetD_eq_getElem (qs_at s) m.val m.isLt (0, 0)]
        by_cases hmN : m.val < N
        · have hk_qs : m.val < (qs_at s).length - 1 := by rw [hN_qs]; exact hmN
          have hS := (hSeg_all ⟨m.val, hk_qs⟩ 0 ⟨le_rfl, zero_le_one⟩).2
          dsimp only at hS
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hS
          dsimp only [f_at]
          rw [hS, hMk_2, ← mul_assoc, hσ_side_sq, one_mul]; ring
        · have hm_eq_N : m.val = N := by omega
          have hNm1_qs : N - 1 < (qs_at s).length - 1 := by rw [hN_qs]; omega
          have hNm1_add : N - 1 + 1 = N := by omega
          have hS := (hSeg_all ⟨N - 1, hNm1_qs⟩ 1 ⟨zero_le_one, le_rfl⟩).2
          dsimp only at hS
          simp only [sub_self, zero_smul, zero_add, one_smul, hNm1_add] at hS
          rw [hm_eq_N]
          dsimp only [f_at]
          rw [hS, hMk_2, ← mul_assoc, hσ_side_sq, one_mul]; ring)
      (by
        rw [hN_qs]
        intro k hk
        obtain ⟨A_k, hTrap_k, _⟩ := hAff_chambers ⟨k, hk⟩
        let e₀ : R3 := BraidClosure.mkR3 1 0 0
        let e₁ : R3 := BraidClosure.mkR3 0 1 0
        let p_base : R3 := mkCubePt (0, 0) s
        refine ⟨σ_side * (A_k.linear e₀) 2, σ_side * (A_k.linear e₁) 2,
          σ_side * (A_k p_base) 2 - κ * s, ?_⟩
        intro p hp hulo huhi hylo hyhi
        have hA_eq := (hTrap_k s hs p hp hulo huhi
          (by dsimp only [β_s] at hylo; linarith only [hylo])
          (by dsimp only [β_s] at hyhi; linarith only [hyhi])).2
        have hDecomp : mkCubePt p s = (p.1 • e₀ + p.2 • e₁) +ᵥ p_base := by
          ext i; fin_cases i <;> simp [e₀, e₁, p_base, mkCubePt, BraidClosure.mkR3, vadd_eq_add]
        have hMap := AffineMap.map_vadd A_k p_base (p.1 • e₀ + p.2 • e₁)
        rw [← hDecomp, map_add, map_smul, map_smul] at hMap
        have h2 := congrArg (fun v : R3 => v 2) hMap
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
        dsimp only [f_at]
        rw [hA_eq, h2]; ring)
      hInj_ψ
      (by
        rw [hN_qs]
        intro k α hα
        have hk_qs : k.val < (qs_at s).length - 1 := by rw [hN_qs]; exact k.isLt
        have hS := hSeg_all ⟨k.val, hk_qs⟩ α hα
        dsimp only at hS
        obtain ⟨hx_pt, hΦ_pt⟩ := hS
        have hψ_eq : ψ_s ((1 - α) • (qs_at s).getD k.val (0, 0) +
            α • (qs_at s).getD (k.val + 1) (0, 0)) =
            (1 - α) • (ps_at s).getD k.val (0, 0) +
            α • (ps_at s).getD (k.val + 1) (0, 0) := by
          dsimp only [ψ_s]; rw [hΦ_pt, hMk_0, hMk_1]
        have hw1 : ((1 - α) • (ps_at s).getD k.val (0, 0) +
            α • (ps_at s).getD (k.val + 1) (0, 0)).1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) := by
          have hm := (hMaps_Φ₂₁ _ hx_pt).2
          rwa [hΦ_pt, hMk_0] at hm
        obtain ⟨hy_neg, hy_pos, hy_lt⟩ := hY_Φ₂₁ _ hx_pt
        rw [hΦ_pt, hMk_1, hMk_1] at hy_neg hy_pos hy_lt
        have hw2 : |((1 - α) • (ps_at s).getD k.val (0, 0) +
            α • (ps_at s).getD (k.val + 1) (0, 0)).2| ≤ 1 := by
          have hq_le1 : |((1 - α) • (qs_at s).getD k.val (0, 0) +
              α • (qs_at s).getD (k.val + 1) (0, 0)).2| ≤ 1 := hx_pt.1 1
          rcases lt_or_eq_of_le hq_le1 with hlt | heq
          · exact le_of_lt (hy_lt.mpr hlt)
          · rcases abs_eq (zero_le_one' ℝ) |>.mp heq with h1 | hm1
            · rw [hy_pos.mpr h1, hσ_ori_abs]
            · rw [hy_neg.mpr hm1, abs_neg, hσ_ori_abs]
        exact ⟨hψ_eq, hw1, hw2, hy_neg, hy_pos⟩)
    rwa [hN_qs] at hApplied
  clear hLine_ord hVert_line hα0 hγ0 hδ0 hαN hγN hδN

  
  let P_dom₀ : List (ℝ × ℝ) := nobsCapDomPoly σ_side_sel q₀
  let P_tgt₀ : List (ℝ × ℝ) := nobsCapTgtPoly σ_side_sel σ_ori p₀
  let vDomFull : List (ℝ × ℝ) := nobsCapDomVel σ_side_sel vDom
  let vTgtFull : List (ℝ × ℝ) := nobsCapTgtVel σ_side_sel vTgt

  have hqs_sstar : qs_at s_star = q₀ := by
    refine List.ext_getElem (by rw [hqs_len]) ?_
    intro i hi1 hi2
    simp [qs_at, List.getElem_zipWith]
  have hps_sstar : ps_at s_star = p₀ := by
    refine List.ext_getElem (by rw [hps_len, hp0_len]) ?_
    intro i hi1 hi2
    simp [ps_at, List.getElem_zipWith]

  have hS6_0 := hSlice_s6 s_star hs_star_Icc
  dsimp only at hS6_0
  rw [hqs_sstar, hps_sstar] at hS6_0

  have hLen_Pdom : P_dom₀.length = N + 3 := by
    cases σ_side_sel <;> simp [P_dom₀, nobsCapDomPoly, hq0_eq_N1]
  have hLen_Ptgt : P_tgt₀.length = N + 3 := by
    cases σ_side_sel <;> simp [P_tgt₀, nobsCapTgtPoly, hp0_len, hq0_eq_N1]
  have hLen_vDomFull : vDomFull.length = P_dom₀.length := by
    cases σ_side_sel <;> simp [vDomFull, P_dom₀, nobsCapDomVel, nobsCapDomPoly, hvDom_len]
  have hLen_vTgtFull : vTgtFull.length = P_tgt₀.length := by
    cases σ_side_sel <;> simp [vTgtFull, P_tgt₀, nobsCapTgtVel, nobsCapTgtPoly, hvTgt_len, hp0_len]

  obtain ⟨σ₂, centStart, intDom, intTgt, idxTris, φ, φ_inv, hWitness⟩ :=
    paired_polygon_common_triangulation P_dom₀ P_tgt₀ hS6_0.1 hS6_0.2.2.1
      (hLen_Pdom.trans hLen_Ptgt.symm) hS6_0.2.1

  have hφ_bdry : ∀ k : Fin P_dom₀.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      φ ((1 - α) • (P_dom₀[k.val]'k.isLt) +
          α • (P_dom₀[(k.val + 1) % P_dom₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) =
        (1 - α) • (P_tgt₀.getD k.val (0, 0)) +
          α • (P_tgt₀.getD ((k.val + 1) % P_dom₀.length) (0, 0)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h26⟩ :=
      hWitness
    exact h26

  
  have hHoriz_par : ∀ (p q v w : ℝ × ℝ),
      p.2 = q.2 → v.2 = w.2 → q.1 - p.1 ≠ 0 →
      ∃ ν : ℝ, w - v = ν • (q - p) := by
    intro p q v w hpq hvw hne
    refine ⟨(w.1 - v.1) / (q.1 - p.1), ?_⟩
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      exact (div_mul_cancel₀ _ hne).symm
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, hpq, hvw, sub_self, mul_zero]

  have hEdge_par_pos : ∀ k : Fin P_dom₀.length,
      let k1 := (k.val + 1) % P_dom₀.length
      (∃ ν_d : ℝ,
        vDomFull.getD k1 (0, 0) - vDomFull.getD k.val (0, 0) =
          ν_d • (P_dom₀.getD k1 (0, 0) - P_dom₀.getD k.val (0, 0))) ∧
      (∃ ν_t : ℝ,
        vTgtFull.getD k1 (0, 0) - vTgtFull.getD k.val (0, 0) =
          ν_t • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0))) := by
    have hNat : ∀ (i : ℕ), i < N + 3 →
        let k1 := (i + 1) % (N + 3)
        (∃ ν_d : ℝ,
          vDomFull.getD k1 (0, 0) - vDomFull.getD i (0, 0) =
            ν_d • (P_dom₀.getD k1 (0, 0) - P_dom₀.getD i (0, 0))) ∧
        (∃ ν_t : ℝ,
          vTgtFull.getD k1 (0, 0) - vTgtFull.getD i (0, 0) =
            ν_t • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD i (0, 0))) := by
      intro i hk_bound
      by_cases hk_lt_N : i < N
      · have hk1_eq : (i + 1) % (N + 3) = i + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only
        rw [hk1_eq]
        cases hsel : σ_side_sel
        · 
          have hm_lt : N - 1 - i < q₀.length - 1 := by change N - 1 - i < N; omega
          have hm_idx1 : q₀.length - 1 - i = (N - 1 - i) + 1 := by omega
          have hm_idx2 : q₀.length - 1 - (i + 1) = N - 1 - i := by omega
          have hk_lt_q0 : i < q₀.length := by omega
          have hk1_lt_q0 : i + 1 < q₀.length := by omega
          obtain ⟨ν_d, hν_d⟩ := hDom_par0 ⟨N - 1 - i, hm_lt⟩
          obtain ⟨ν_t, hν_t⟩ := hTgt_par0 ⟨N - 1 - i, hm_lt⟩
          refine ⟨⟨ν_d, ?_⟩, ⟨ν_t, ?_⟩⟩
          · dsimp [vDomFull, P_dom₀, nobsCapDomVel, nobsCapDomPoly]
            rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hGetD_app_lt _ _ (i + 1) _ (by simpa [hvDom_len] using hk1_lt_q0),
                hGetD_app_lt _ _ i _ (by simpa [hvDom_len] using hk_lt_q0),
                hGetD_app_lt _ _ (i + 1) _ (by simpa using hk1_lt_q0),
                hGetD_app_lt _ _ i _ (by simpa using hk_lt_q0),
                hGetD_rev vDom (i + 1) _ (by rwa [hvDom_len]),
                hGetD_rev vDom i _ (by rwa [hvDom_len]),
                hGetD_rev q₀ (i + 1) _ hk1_lt_q0,
                hGetD_rev q₀ i _ hk_lt_q0]
            rw [hvDom_len, hm_idx1, hm_idx2]
            calc vDom.getD (N - 1 - i) (0, 0) - vDom.getD (N - 1 - i + 1) (0, 0)
                = -(vDom.getD (N - 1 - i + 1) (0, 0) - vDom.getD (N - 1 - i) (0, 0)) := by abel
              _ = -(ν_d • (q₀.getD (N - 1 - i + 1) (0, 0) - q₀.getD (N - 1 - i) (0, 0))) := by
                  rw [hν_d]
              _ = ν_d • (q₀.getD (N - 1 - i) (0, 0) - q₀.getD (N - 1 - i + 1) (0, 0)) := by
                  rw [← smul_neg, neg_sub]
          · dsimp [vTgtFull, P_tgt₀, nobsCapTgtVel, nobsCapTgtPoly]
            rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hGetD_app_lt _ _ (i + 1) _ (by simpa [hvTgt_len] using hk1_lt_q0),
                hGetD_app_lt _ _ i _ (by simpa [hvTgt_len] using hk_lt_q0),
                hGetD_app_lt _ _ (i + 1) _ (by simpa [hp0_len] using hk1_lt_q0),
                hGetD_app_lt _ _ i _ (by simpa [hp0_len] using hk_lt_q0),
                hGetD_rev vTgt (i + 1) _ (by rwa [hvTgt_len]),
                hGetD_rev vTgt i _ (by rwa [hvTgt_len]),
                hGetD_rev p₀ (i + 1) _ (by rwa [hp0_len]),
                hGetD_rev p₀ i _ (by rwa [hp0_len])]
            rw [hvTgt_len, hp0_len, hm_idx1, hm_idx2]
            calc vTgt.getD (N - 1 - i) (0, 0) - vTgt.getD (N - 1 - i + 1) (0, 0)
                = -(vTgt.getD (N - 1 - i + 1) (0, 0) - vTgt.getD (N - 1 - i) (0, 0)) := by abel
              _ = -(ν_t • (p₀.getD (N - 1 - i + 1) (0, 0) - p₀.getD (N - 1 - i) (0, 0))) := by
                  rw [hν_t]
              _ = ν_t • (p₀.getD (N - 1 - i) (0, 0) - p₀.getD (N - 1 - i + 1) (0, 0)) := by
                  rw [← smul_neg, neg_sub]
        · 
          have hk_N' : i < q₀.length - 1 := hk_lt_N
          have hk_lt_q0 : i < q₀.length := by omega
          have hk1_lt_q0 : i + 1 < q₀.length := by omega
          obtain ⟨ν_d, hν_d⟩ := hDom_par0 ⟨i, hk_N'⟩
          obtain ⟨ν_t, hν_t⟩ := hTgt_par0 ⟨i, hk_N'⟩
          refine ⟨⟨ν_d, ?_⟩, ⟨ν_t, ?_⟩⟩
          · dsimp [vDomFull, P_dom₀, nobsCapDomVel, nobsCapDomPoly]
            rw [hsel]; simp only [↓reduceIte]
            rw [hGetD_app_lt _ _ (i + 1) _ (by rwa [hvDom_len]),
                hGetD_app_lt _ _ i _ (by rwa [hvDom_len]),
                hGetD_app_lt _ _ (i + 1) _ hk1_lt_q0,
                hGetD_app_lt _ _ i _ hk_lt_q0]
            exact hν_d
          · dsimp [vTgtFull, P_tgt₀, nobsCapTgtVel, nobsCapTgtPoly]
            rw [hsel]; simp only [↓reduceIte]
            rw [hGetD_app_lt _ _ (i + 1) _ (by rwa [hvTgt_len]),
                hGetD_app_lt _ _ i _ (by rwa [hvTgt_len]),
                hGetD_app_lt _ _ (i + 1) _ (by rwa [hp0_len]),
                hGetD_app_lt _ _ i _ (by rwa [hp0_len])]
            exact hν_t
      · 
        have hk_cases : i = N ∨ i = N + 1 ∨ i = N + 2 := by omega
        rcases hk_cases with hkN | hkN1 | hkN2
        · 
          have hk1_eq : (i + 1) % (N + 3) = N + 1 := by
            rw [hkN]; exact Nat.mod_eq_of_lt (by omega)
          dsimp only
          rw [hk1_eq, hkN]
          cases hsel : σ_side_sel
          · 
            have hσ_eq : σ = -1 := by dsimp [σ, nobsSideSign]; rw [hsel]; rfl
            have hxbot_lt1 : 1 - x_bot ≠ 0 := by
              have hxb := hx_bot_bounds.1; rw [hσ_eq] at hxb; linarith only [hxb]
            refine ⟨?_, ?_⟩
            · dsimp [vDomFull, P_dom₀, nobsCapDomVel, nobsCapDomPoly]
              rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hGetD_app_ge _ _ (N + 1) _ (by simp [hvDom_len, hq0_eq_N1])
                    (by simp [hvDom_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ N _ (by simp [hvDom_len, hq0_eq_N1]),
                  hGetD_app_ge _ _ (N + 1) _ (by simp [hq0_eq_N1]) (by simp [hq0_eq_N1]),
                  hGetD_app_lt _ _ N _ (by simp [hq0_eq_N1]),
                  hGetD_rev vDom N _ (by rw [hvDom_len]; exact hN_lt_q0),
                  hGetD_rev q₀ N _ hN_lt_q0]
              simp only [List.length_reverse, hvDom_len, hq0_eq_N1, Nat.add_sub_cancel, Nat.sub_self]
              change ∃ ν_d, (0, 0) - vDom.getD 0 (0, 0) = ν_d • ((1, -1) - q₀.getD 0 (0, 0))
              rw [hq0_0_eq]
              exact hHoriz_par (x_bot, -1) (1, -1) (vDom.getD 0 (0, 0)) (0, 0) rfl hvDom0_y hxbot_lt1
            · dsimp [vTgtFull, P_tgt₀, nobsCapTgtVel, nobsCapTgtPoly]
              rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hGetD_app_ge _ _ (N + 1) _ (by simp [hvTgt_len, hq0_eq_N1])
                    (by simp [hvTgt_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ N _ (by simp [hvTgt_len, hq0_eq_N1]),
                  hGetD_app_ge _ _ (N + 1) _ (by simp [hp0_len, hq0_eq_N1])
                    (by simp [hp0_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ N _ (by simp [hp0_len, hq0_eq_N1]),
                  hGetD_rev vTgt N _ (by rw [hvTgt_len]; exact hN_lt_q0),
                  hGetD_rev p₀ N _ (by rw [hp0_len]; exact hN_lt_q0)]
              simp only [List.length_reverse, hvTgt_len, hp0_len, hq0_eq_N1, Nat.add_sub_cancel, Nat.sub_self]
              change ∃ ν_t, (0, 0) - vTgt.getD 0 (0, 0) = ν_t • ((1, -σ_ori) - p₀.getD 0 (0, 0))
              have hp0_le := hEnd_bot_tgt.2.1
              exact hHoriz_par (p₀.getD 0 (0, 0)) (1, -σ_ori) (vTgt.getD 0 (0, 0)) (0, 0)
                hEnd_bot_tgt.2.2.1 hEnd_bot_tgt.2.2.2 (by linarith only [hp0_le])
          · 
            have hσ_eq : σ = 1 := by dsimp [σ, nobsSideSign]; rw [hsel]; rfl
            have hxtop_gt : (-1 : ℝ) - x_top ≠ 0 := by
              have hxt := hx_top_bounds.1; rw [hσ_eq] at hxt; linarith only [hxt]
            refine ⟨?_, ?_⟩
            · dsimp [vDomFull, P_dom₀, nobsCapDomVel, nobsCapDomPoly]
              rw [hsel]; simp only [↓reduceIte]
              rw [hGetD_app_ge _ _ (N + 1) _ (by simp [hvDom_len, hq0_eq_N1])
                    (by simp [hvDom_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ N _ (by simp [hvDom_len, hq0_eq_N1]),
                  hGetD_app_ge _ _ (N + 1) _ (by simp [hq0_eq_N1]) (by simp [hq0_eq_N1]),
                  hGetD_app_lt _ _ N _ (by simp [hq0_eq_N1])]
              simp only [hvDom_len, hq0_eq_N1, Nat.sub_self]
              change ∃ ν_d, (0, 0) - vDom.getD N (0, 0) = ν_d • ((-1, 1) - q₀.getD N (0, 0))
              rw [hq0_N_eq]
              exact hHoriz_par (x_top, 1) (-1, 1) (vDom.getD N (0, 0)) (0, 0) rfl hvDomN_y hxtop_gt
            · dsimp [vTgtFull, P_tgt₀, nobsCapTgtVel, nobsCapTgtPoly]
              rw [hsel]; simp only [↓reduceIte]
              rw [hGetD_app_ge _ _ (N + 1) _ (by simp [hvTgt_len, hq0_eq_N1])
                    (by simp [hvTgt_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ N _ (by simp [hvTgt_len, hq0_eq_N1]),
                  hGetD_app_ge _ _ (N + 1) _ (by simp [hp0_len, hq0_eq_N1])
                    (by simp [hp0_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ N _ (by simp [hp0_len, hq0_eq_N1])]
              simp only [hvTgt_len, hp0_len, hq0_eq_N1, Nat.sub_self]
              change ∃ ν_t, (0, 0) - vTgt.getD N (0, 0) = ν_t • ((1, σ_ori) - p₀.getD N (0, 0))
              have hpN_le := hEnd_top_tgt.2.1
              exact hHoriz_par (p₀.getD N (0, 0)) (1, σ_ori) (vTgt.getD N (0, 0)) (0, 0)
                hEnd_top_tgt.2.2.1 hEnd_top_tgt.2.2.2 (by linarith only [hpN_le])
        · 
          have hk1_eq : (i + 1) % (N + 3) = N + 2 := by
            rw [hkN1]; exact Nat.mod_eq_of_lt (by omega)
          dsimp only
          rw [hk1_eq, hkN1]
          refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
          · cases hsel : σ_side_sel <;>
              (dsimp [vDomFull, nobsCapDomVel]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte];
               rw [hGetD_app_ge _ _ (N + 2) _ (by simp [hvDom_len, hq0_eq_N1])
                     (by simp [hvDom_len, hq0_eq_N1]),
                   hGetD_app_ge _ _ (N + 1) _ (by simp [hvDom_len, hq0_eq_N1])
                     (by simp [hvDom_len, hq0_eq_N1])];
               simp [hvDom_len, hq0_eq_N1, show N + 2 - (N + 1) = 1 by omega])
          · cases hsel : σ_side_sel <;>
              (dsimp [vTgtFull, nobsCapTgtVel]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte];
               rw [hGetD_app_ge _ _ (N + 2) _ (by simp [hvTgt_len, hq0_eq_N1])
                     (by simp [hvTgt_len, hq0_eq_N1]),
                   hGetD_app_ge _ _ (N + 1) _ (by simp [hvTgt_len, hq0_eq_N1])
                     (by simp [hvTgt_len, hq0_eq_N1])];
               simp [hvTgt_len, hq0_eq_N1, show N + 2 - (N + 1) = 1 by omega])
        · 
          have hk1_eq : (i + 1) % (N + 3) = 0 := by
            rw [hkN2]; simp
          have hSub1 : N + 2 - (N + 1) = 1 := by omega
          dsimp only
          rw [hk1_eq, hkN2]
          cases hsel : σ_side_sel
          · 
            have hσ_eq : σ = -1 := by dsimp [σ, nobsSideSign]; rw [hsel]; rfl
            have hxtop_lt1 : x_top - 1 ≠ 0 := by
              have hxt := hx_top_bounds.1; rw [hσ_eq] at hxt; linarith only [hxt]
            refine ⟨?_, ?_⟩
            · dsimp [vDomFull, P_dom₀, nobsCapDomVel, nobsCapDomPoly]
              rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hGetD_app_lt _ _ 0 _ (by simp [hvDom_len, h0_lt_q0]),
                  hGetD_app_ge _ _ (N + 2) _ (by simp [hvDom_len, hq0_eq_N1])
                    (by simp [hvDom_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ 0 _ (by simp [h0_lt_q0]),
                  hGetD_app_ge _ _ (N + 2) _ (by simp [hq0_eq_N1]) (by simp [hq0_eq_N1]),
                  hGetD_rev vDom 0 _ (by rwa [hvDom_len]),
                  hGetD_rev q₀ 0 _ h0_lt_q0]
              simp only [List.length_reverse, hvDom_len, hq0_eq_N1, hSub1,
                show N + 1 - 1 - 0 = N by omega]
              change ∃ ν_d, vDom.getD N (0, 0) - (0, 0) = ν_d • (q₀.getD N (0, 0) - (1, 1))
              rw [hq0_N_eq]
              exact hHoriz_par (1, 1) (x_top, 1) (0, 0) (vDom.getD N (0, 0)) rfl hvDomN_y.symm hxtop_lt1
            · dsimp [vTgtFull, P_tgt₀, nobsCapTgtVel, nobsCapTgtPoly]
              rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hGetD_app_lt _ _ 0 _ (by simp [hvTgt_len, h0_lt_q0]),
                  hGetD_app_ge _ _ (N + 2) _ (by simp [hvTgt_len, hq0_eq_N1])
                    (by simp [hvTgt_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ 0 _ (by simp [hp0_len, h0_lt_q0]),
                  hGetD_app_ge _ _ (N + 2) _ (by simp [hp0_len, hq0_eq_N1])
                    (by simp [hp0_len, hq0_eq_N1]),
                  hGetD_rev vTgt 0 _ (by rwa [hvTgt_len]),
                  hGetD_rev p₀ 0 _ (by rwa [hp0_len])]
              simp only [List.length_reverse, hvTgt_len, hp0_len, hq0_eq_N1, hSub1,
                show N + 1 - 1 - 0 = N by omega]
              change ∃ ν_t, vTgt.getD N (0, 0) - (0, 0) = ν_t • (p₀.getD N (0, 0) - (1, σ_ori))
              have hpN_le := hEnd_top_tgt.2.1
              exact hHoriz_par (1, σ_ori) (p₀.getD N (0, 0)) (0, 0) (vTgt.getD N (0, 0))
                hEnd_top_tgt.2.2.1.symm hEnd_top_tgt.2.2.2.symm (by linarith only [hpN_le])
          · 
            have hσ_eq : σ = 1 := by dsimp [σ, nobsSideSign]; rw [hsel]; rfl
            have hxbot_gt : x_bot - (-1 : ℝ) ≠ 0 := by
              have hxb := hx_bot_bounds.1; rw [hσ_eq] at hxb; linarith only [hxb]
            refine ⟨?_, ?_⟩
            · dsimp [vDomFull, P_dom₀, nobsCapDomVel, nobsCapDomPoly]
              rw [hsel]; simp only [↓reduceIte]
              rw [hGetD_app_lt _ _ 0 _ (by simp [hvDom_len, h0_lt_q0]),
                  hGetD_app_ge _ _ (N + 2) _ (by simp [hvDom_len, hq0_eq_N1])
                    (by simp [hvDom_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ 0 _ h0_lt_q0,
                  hGetD_app_ge _ _ (N + 2) _ (by simp [hq0_eq_N1]) (by simp [hq0_eq_N1])]
              simp only [hvDom_len, hq0_eq_N1, hSub1]
              change ∃ ν_d, vDom.getD 0 (0, 0) - (0, 0) = ν_d • (q₀.getD 0 (0, 0) - (-1, -1))
              rw [hq0_0_eq]
              exact hHoriz_par (-1, -1) (x_bot, -1) (0, 0) (vDom.getD 0 (0, 0)) rfl hvDom0_y.symm hxbot_gt
            · dsimp [vTgtFull, P_tgt₀, nobsCapTgtVel, nobsCapTgtPoly]
              rw [hsel]; simp only [↓reduceIte]
              rw [hGetD_app_lt _ _ 0 _ (by simp [hvTgt_len, h0_lt_q0]),
                  hGetD_app_ge _ _ (N + 2) _ (by simp [hvTgt_len, hq0_eq_N1])
                    (by simp [hvTgt_len, hq0_eq_N1]),
                  hGetD_app_lt _ _ 0 _ (by rwa [hp0_len]),
                  hGetD_app_ge _ _ (N + 2) _ (by simp [hp0_len, hq0_eq_N1])
                    (by simp [hp0_len, hq0_eq_N1])]
              simp only [hvTgt_len, hp0_len, hq0_eq_N1, hSub1]
              change ∃ ν_t, vTgt.getD 0 (0, 0) - (0, 0) = ν_t • (p₀.getD 0 (0, 0) - (1, -σ_ori))
              have hp0_le := hEnd_bot_tgt.2.1
              exact hHoriz_par (1, -σ_ori) (p₀.getD 0 (0, 0)) (0, 0) (vTgt.getD 0 (0, 0))
                hEnd_bot_tgt.2.2.1.symm hEnd_bot_tgt.2.2.2.symm (by linarith only [hp0_le])
    intro k
    have hk_lt : k.val < N + 3 := by simpa only [hLen_Pdom] using k.isLt
    have hmod : (k.val + 1) % P_dom₀.length = (k.val + 1) % (N + 3) :=
      congrArg (fun m => (k.val + 1) % m) hLen_Pdom
    dsimp only
    rw [hmod]
    exact hNat k.val hk_lt

  have hGetD_map_neg : ∀ (l : List (ℝ × ℝ)) (i : ℕ),
      (l.map Neg.neg).getD i (0, 0) = -(l.getD i (0, 0)) := by
    intro l i
    by_cases hi : i < l.length
    · have hi' : i < (l.map Neg.neg).length := by simpa using hi
      rw [hGetD_eq_getElem _ i hi', hGetD_eq_getElem _ i hi, List.getElem_map]
    · have hi1 : l.length ≤ i := Nat.le_of_not_lt hi
      have hi2 : (l.map Neg.neg).length ≤ i := by simpa using hi1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none hi2, List.getElem?_eq_none hi1]
      simp

  have hEdge_par_neg : ∀ k : Fin P_dom₀.length,
      let k1 := (k.val + 1) % P_dom₀.length
      (∃ ν_d : ℝ,
        (vDomFull.map Neg.neg).getD k1 (0, 0) - (vDomFull.map Neg.neg).getD k.val (0, 0) =
          ν_d • (P_dom₀.getD k1 (0, 0) - P_dom₀.getD k.val (0, 0))) ∧
      (∃ ν_t : ℝ,
        (vTgtFull.map Neg.neg).getD k1 (0, 0) - (vTgtFull.map Neg.neg).getD k.val (0, 0) =
          ν_t • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0))) := by
    intro k
    obtain ⟨⟨ν_d, hν_d⟩, ⟨ν_t, hν_t⟩⟩ := hEdge_par_pos k
    refine ⟨⟨-ν_d, ?_⟩, ⟨-ν_t, ?_⟩⟩
    · rw [hGetD_map_neg, hGetD_map_neg, neg_smul, ← hν_d]; abel
    · rw [hGetD_map_neg, hGetD_map_neg, neg_smul, ← hν_t]; abel

  
  obtain ⟨ε_pos, hε_pos_Ioc, hPrism_pos⟩ :=
    nobs_unit_slab_kuhn_prism_cap hWind hMeisters
      P_dom₀ P_tgt₀ vDomFull vTgtFull σ₂ centStart intDom intTgt idxTris φ φ_inv ε_slab
      hS6_0.1 hS6_0.2.2.1 (hLen_Pdom.trans hLen_Ptgt.symm) hWitness
      hε_slab_pos hLen_vDomFull hLen_vTgtFull hEdge_par_pos
      (by
        intro s' hs'
        have hs_in : s_star + s' ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) :=
          ⟨by linarith [hs'.1, hε_slab_pos], by linarith [hs'.2]⟩
        have hS := hSlice_s6 (s_star + s') hs_in
        dsimp only at hS ⊢
        rw [hZip_domPoly q₀ vDom s' hvDom_len,
            hZip_tgtPoly p₀ vTgt s' (hvTgt_len.trans hp0_len.symm)]
        have hqs_eq : List.zipWith (fun p v => p + s' • v) q₀ vDom = qs_at (s_star + s') := by
          dsimp [qs_at]; simp [add_sub_cancel_left]
        have hps_eq : List.zipWith (fun p v => p + s' • v) p₀ vTgt = ps_at (s_star + s') := by
          dsimp [ps_at]; simp [add_sub_cancel_left]
        rw [hqs_eq, hps_eq]
        exact ⟨hS.1, hS.2.1, hS.2.2.1⟩)

  obtain ⟨ε_neg, hε_neg_Ioc, hPrism_neg⟩ :=
    nobs_unit_slab_kuhn_prism_cap hWind hMeisters
      P_dom₀ P_tgt₀ (vDomFull.map Neg.neg) (vTgtFull.map Neg.neg)
      σ₂ centStart intDom intTgt idxTris φ φ_inv ε_slab
      hS6_0.1 hS6_0.2.2.1 (hLen_Pdom.trans hLen_Ptgt.symm) hWitness
      hε_slab_pos (by simp [hLen_vDomFull]) (by simp [hLen_vTgtFull]) hEdge_par_neg
      (by
        intro s' hs'
        have hs_in : s_star - s' ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) :=
          ⟨by linarith [hs'.2], by linarith [hs'.1, hε_slab_pos]⟩
        have hS := hSlice_s6 (s_star - s') hs_in
        dsimp only at hS ⊢
        rw [hZip_neg, hZip_neg,
            hZip_domPoly q₀ vDom (-s') hvDom_len,
            hZip_tgtPoly p₀ vTgt (-s') (hvTgt_len.trans hp0_len.symm)]
        have hqs_eq : List.zipWith (fun p v => p + (-s') • v) q₀ vDom = qs_at (s_star - s') := by
          dsimp [qs_at]; congr 1; funext p v; rw [show s_star - s' - s_star = -s' by ring]
        have hps_eq : List.zipWith (fun p v => p + (-s') • v) p₀ vTgt = ps_at (s_star - s') := by
          dsimp [ps_at]; congr 1; funext p v; rw [show s_star - s' - s_star = -s' by ring]
        rw [hqs_eq, hps_eq]
        exact ⟨hS.1, hS.2.1, hS.2.2.1⟩)
  clear hWitness hEdge_par_pos hEdge_par_neg hGetD_map_neg hHoriz_par hTgt_par0 hDom_par0

  let ε : ℝ := min ε_pos ε_neg
  have hε_pos : 0 < ε := lt_min hε_pos_Ioc.1 hε_neg_Ioc.1
  have hε_le_pos : ε ≤ ε_pos := min_le_left _ _
  have hε_le_neg : ε ≤ ε_neg := min_le_right _ _
  have hε_le_slab : ε ≤ ε_slab := le_trans hε_le_pos hε_pos_Ioc.2

  let z_lid0 : ℝ := σ_side * (δ₀ + κ * s_star)
  let slope_z : ℝ := σ_side * κ * ε
  have hslope_ne : slope_z ≠ 0 := by
    have habs : |slope_z| = ε := by
      dsimp [slope_z]; rw [abs_mul, abs_mul, hσ_side_abs, hκ_abs, abs_of_pos hε_pos]; ring
    intro h0; rw [h0, abs_zero] at habs; linarith only [habs, hε_pos]

  let Pd_pos : ℝ → List (ℝ × ℝ) := fun t =>
    List.zipWith (fun p v => p + (ε * t) • v) P_dom₀ vDomFull
  let Pt_pos : ℝ → List (ℝ × ℝ) := fun t =>
    List.zipWith (fun p v => p + (ε * t) • v) P_tgt₀ vTgtFull
  let D_pos : Set R3 :=
    {x : R3 | x 2 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 0, x 1) ∈ jordanDisk2D (Pd_pos (x 2))}

  let Pd_neg : ℝ → List (ℝ × ℝ) := fun t =>
    List.zipWith (fun p v => p + (ε * t) • v) P_dom₀ (vDomFull.map Neg.neg)
  let Pt_neg : ℝ → List (ℝ × ℝ) := fun t =>
    List.zipWith (fun p v => p + (ε * t) • v) P_tgt₀ (vTgtFull.map Neg.neg)
  let D_neg_refl : Set R3 :=
    {x : R3 | x 2 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 0, x 1) ∈ jordanDisk2D (Pd_neg (x 2))}

  have hPrism_pos_inst :
      ∃ cells_half Ψ_half,
        IsPolyCellPartition D_pos cells_half ∧
        IsPiecewiseAffineMapOn D_pos Ψ_half ∧
        Set.InjOn Ψ_half D_pos ∧
        (∀ x ∈ D_pos,
          ((Ψ_half x) 0, (Ψ_half x) 1) ∈ jordanDisk2D (Pt_pos (x 2)) ∧
          (Ψ_half x) 2 = z_lid0 + slope_z * (x 2)) ∧
        (∀ p ∈ jordanDisk2D P_dom₀, Ψ_half (mkCubePt p 0) = mkCubePt (φ p) z_lid0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin P_dom₀.length,
          ∀ w ∈ segment ℝ ((Pt_pos t).getD k.val (0, 0))
              ((Pt_pos t).getD ((k.val + 1) % P_dom₀.length) (0, 0)),
            ∃ p ∈ segment ℝ ((Pd_pos t).getD k.val (0, 0))
                ((Pd_pos t).getD ((k.val + 1) % P_dom₀.length) (0, 0)),
              Ψ_half (mkCubePt p t) = mkCubePt w (z_lid0 + slope_z * t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin P_dom₀.length,
          ∀ p ∈ segment ℝ ((Pd_pos t).getD k.val (0, 0))
              ((Pd_pos t).getD ((k.val + 1) % P_dom₀.length) (0, 0)),
            ∃ w ∈ segment ℝ ((Pt_pos t).getD k.val (0, 0))
                ((Pt_pos t).getD ((k.val + 1) % P_dom₀.length) (0, 0)),
              Ψ_half (mkCubePt p t) = mkCubePt w (z_lid0 + slope_z * t)) ∧
        (∀ k : Fin P_dom₀.length, ∀ A : R3 →ᵃ[ℝ] R3,
          A (mkCubePt (P_dom₀.getD k.val (0, 0)) 0) = mkCubePt (P_tgt₀.getD k.val (0, 0)) z_lid0 →
          A (mkCubePt (P_dom₀.getD ((k.val + 1) % P_dom₀.length) (0, 0)) 0) =
            mkCubePt (P_tgt₀.getD ((k.val + 1) % P_dom₀.length) (0, 0)) z_lid0 →
          A (mkCubePt ((Pd_pos 1).getD k.val (0, 0)) 1) =
            mkCubePt ((Pt_pos 1).getD k.val (0, 0)) (z_lid0 + slope_z) →
          A (mkCubePt ((Pd_pos 1).getD ((k.val + 1) % P_dom₀.length) (0, 0)) 1) =
            mkCubePt ((Pt_pos 1).getD ((k.val + 1) % P_dom₀.length) (0, 0)) (z_lid0 + slope_z) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
            Ψ_half (mkCubePt ((1 - α) • (Pd_pos t).getD k.val (0, 0) +
                α • (Pd_pos t).getD ((k.val + 1) % P_dom₀.length) (0, 0)) t) =
              A (mkCubePt ((1 - α) • (Pd_pos t).getD k.val (0, 0) +
                α • (Pd_pos t).getD ((k.val + 1) % P_dom₀.length) (0, 0)) t)) :=
    hPrism_pos ε ⟨hε_pos, hε_le_pos⟩ z_lid0 slope_z hslope_ne

  have hPrism_neg_inst :
      ∃ cells_half Ψ_half,
        IsPolyCellPartition D_neg_refl cells_half ∧
        IsPiecewiseAffineMapOn D_neg_refl Ψ_half ∧
        Set.InjOn Ψ_half D_neg_refl ∧
        (∀ x ∈ D_neg_refl,
          ((Ψ_half x) 0, (Ψ_half x) 1) ∈ jordanDisk2D (Pt_neg (x 2)) ∧
          (Ψ_half x) 2 = z_lid0 + (-slope_z) * (x 2)) ∧
        (∀ p ∈ jordanDisk2D P_dom₀, Ψ_half (mkCubePt p 0) = mkCubePt (φ p) z_lid0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin P_dom₀.length,
          ∀ w ∈ segment ℝ ((Pt_neg t).getD k.val (0, 0))
              ((Pt_neg t).getD ((k.val + 1) % P_dom₀.length) (0, 0)),
            ∃ p ∈ segment ℝ ((Pd_neg t).getD k.val (0, 0))
                ((Pd_neg t).getD ((k.val + 1) % P_dom₀.length) (0, 0)),
              Ψ_half (mkCubePt p t) = mkCubePt w (z_lid0 + (-slope_z) * t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin P_dom₀.length,
          ∀ p ∈ segment ℝ ((Pd_neg t).getD k.val (0, 0))
              ((Pd_neg t).getD ((k.val + 1) % P_dom₀.length) (0, 0)),
            ∃ w ∈ segment ℝ ((Pt_neg t).getD k.val (0, 0))
                ((Pt_neg t).getD ((k.val + 1) % P_dom₀.length) (0, 0)),
              Ψ_half (mkCubePt p t) = mkCubePt w (z_lid0 + (-slope_z) * t)) ∧
        (∀ k : Fin P_dom₀.length, ∀ A : R3 →ᵃ[ℝ] R3,
          A (mkCubePt (P_dom₀.getD k.val (0, 0)) 0) = mkCubePt (P_tgt₀.getD k.val (0, 0)) z_lid0 →
          A (mkCubePt (P_dom₀.getD ((k.val + 1) % P_dom₀.length) (0, 0)) 0) =
            mkCubePt (P_tgt₀.getD ((k.val + 1) % P_dom₀.length) (0, 0)) z_lid0 →
          A (mkCubePt ((Pd_neg 1).getD k.val (0, 0)) 1) =
            mkCubePt ((Pt_neg 1).getD k.val (0, 0)) (z_lid0 + (-slope_z)) →
          A (mkCubePt ((Pd_neg 1).getD ((k.val + 1) % P_dom₀.length) (0, 0)) 1) =
            mkCubePt ((Pt_neg 1).getD ((k.val + 1) % P_dom₀.length) (0, 0)) (z_lid0 + (-slope_z)) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
            Ψ_half (mkCubePt ((1 - α) • (Pd_neg t).getD k.val (0, 0) +
                α • (Pd_neg t).getD ((k.val + 1) % P_dom₀.length) (0, 0)) t) =
              A (mkCubePt ((1 - α) • (Pd_neg t).getD k.val (0, 0) +
                α • (Pd_neg t).getD ((k.val + 1) % P_dom₀.length) (0, 0)) t)) :=
    hPrism_neg ε ⟨hε_pos, hε_le_neg⟩ z_lid0 (-slope_z) (neg_ne_zero.mpr hslope_ne)

  obtain ⟨cells_pos, Ψ_pos, hPart_pos, hPA_pos, hInj_pos, hImg_pos, hBase_pos,
      hSurj_seg_pos, hFwd_seg_pos, hAff_seg_pos⟩ := hPrism_pos_inst

  obtain ⟨cells_neg_refl, Ψ_neg_refl, hPart_neg_refl, hPA_neg_refl, hInj_neg_refl,
      hImg_neg_refl, hBase_neg_refl, hSurj_seg_neg, hFwd_seg_neg, hAff_seg_neg⟩ := hPrism_neg_inst

  clear hPrism_pos hPrism_neg hε_pos_Ioc hε_neg_Ioc

  
  let D_neg : Set R3 := reflectZ ⁻¹' D_neg_refl
  let D_lid : Set R3 := D_pos ∪ D_neg
  let cells_lid : List PolyCell3 := cells_pos ++ cells_neg_refl.map reflectZPolyCell
  let Ψ_cap : R3 → R3 := fun x => if 0 ≤ x 2 then Ψ_pos x else Ψ_neg_refl (reflectZ x)

  have hPd_pos_eq : ∀ z : ℝ,
      Pd_pos z = nobsCapDomPoly σ_side_sel (qs_at (s_star + ε * z)) := by
    intro z
    dsimp [Pd_pos]
    rw [hZip_domPoly q₀ vDom (ε * z) hvDom_len]
    congr 1; dsimp [qs_at]; simp [add_sub_cancel_left]
  have hPt_pos_eq : ∀ z : ℝ,
      Pt_pos z = nobsCapTgtPoly σ_side_sel σ_ori (ps_at (s_star + ε * z)) := by
    intro z
    dsimp [Pt_pos]
    rw [hZip_tgtPoly p₀ vTgt (ε * z) (hvTgt_len.trans hp0_len.symm)]
    congr 1; dsimp [ps_at]; simp [add_sub_cancel_left]
  have hPd_neg_eq : ∀ z : ℝ,
      Pd_neg (-z) = nobsCapDomPoly σ_side_sel (qs_at (s_star + ε * z)) := by
    intro z
    dsimp [Pd_neg]
    rw [hZip_neg, show -(ε * -z) = ε * z by ring,
        hZip_domPoly q₀ vDom (ε * z) hvDom_len]
    congr 1; dsimp [qs_at]; simp [add_sub_cancel_left]
  have hPt_neg_eq : ∀ z : ℝ,
      Pt_neg (-z) = nobsCapTgtPoly σ_side_sel σ_ori (ps_at (s_star + ε * z)) := by
    intro z
    dsimp [Pt_neg]
    rw [hZip_neg, show -(ε * -z) = ε * z by ring,
        hZip_tgtPoly p₀ vTgt (ε * z) (hvTgt_len.trans hp0_len.symm)]
    congr 1; dsimp [ps_at]; simp [add_sub_cancel_left]

  have he₂_norm : ‖BraidClosure.mkR3 0 0 1‖ = 1 := by
    have hsq : ‖BraidClosure.mkR3 0 0 1‖ ^ 2 =
        ∑ i : Fin 3, ‖(BraidClosure.mkR3 0 0 1).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    have hrhs : (∑ i : Fin 3, ‖(BraidClosure.mkR3 0 0 1).ofLp i‖ ^ 2) = 1 := by
      rw [Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    rw [hrhs] at hsq
    have hnn : 0 ≤ ‖BraidClosure.mkR3 0 0 1‖ := norm_nonneg _
    nlinarith only [hsq, hnn]

  have hDisj_int_pos_neg : Disjoint (interior D_pos) (interior D_neg) := by
    rw [Set.disjoint_left]
    intro x hx_pos hx_neg
    obtain ⟨r₁, hr₁, hB₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_pos)
    obtain ⟨r₂, hr₂, hB₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_neg)
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have hm₁ : x - (r₁ / 2) • e₂ ∈ D_pos := by
      apply hB₁
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by linarith only [hr₁]), he₂_norm]
      linarith only [hr₁]
    have hm₂ : x + (r₂ / 2) • e₂ ∈ D_neg := by
      apply hB₂
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith only [hr₂]), he₂_norm]
      linarith only [hr₂]
    have hz₁ : 0 ≤ (x - (r₁ / 2) • e₂) 2 := hm₁.1.1
    have hz₂ : 0 ≤ -(x + (r₂ / 2) • e₂) 2 := hm₂.1.1
    simp only [e₂, BraidClosure.mkR3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      ↓reduceIte, mul_one] at hz₁ hz₂
    linarith only [hz₁, hz₂, hr₁, hr₂]

  have hEqOn_cap_pos : Set.EqOn Ψ_cap Ψ_pos D_pos := by
    intro x hx
    dsimp [Ψ_cap]; simp [hx.1.1]

  have hEqOn_cap_neg : Set.EqOn Ψ_cap (fun x => Ψ_neg_refl (reflectZ x)) D_neg := by
    intro x hx
    have hxz_le0 : x 2 ≤ 0 := by have := hx.1.1; rw [hRefl_2] at this; linarith only [this]
    rcases lt_or_eq_of_le hxz_le0 with hlt | heq0
    · have hnot : ¬ (0 ≤ x 2) := not_le.mpr hlt
      dsimp [Ψ_cap]; simp [hnot]
    · dsimp [Ψ_cap]; simp only [le_of_eq heq0.symm, ↓reduceIte]
      have hx_mk : x = mkCubePt (x 0, x 1) 0 := by
        conv_lhs => rw [← hMk_eta x, heq0]
      have hrefl_mk : reflectZ x = mkCubePt (x 0, x 1) 0 := by
        conv_lhs => rw [hx_mk]
        rw [hRefl_mk, neg_zero]
      have hp_in0 : (x 0, x 1) ∈ jordanDisk2D P_dom₀ := by
        have hmem := hx.2
        rw [hRefl_0, hRefl_1, hRefl_2, heq0, hPd_neg_eq 0, mul_zero, add_zero,
            hqs_sstar] at hmem
        exact hmem
      rw [hrefl_mk, hBase_neg_refl (x 0, x 1) hp_in0]
      conv_lhs => rw [hx_mk]
      exact hBase_pos (x 0, x 1) hp_in0

  have hCap_neg_eq : ∀ {x : R3}, x ∈ D_neg → Ψ_cap x = Ψ_neg_refl (reflectZ x) :=
    fun hx => hEqOn_cap_neg hx

  have hPart_neg : IsPolyCellPartition D_neg (cells_neg_refl.map reflectZPolyCell) :=
    hRefl_part hPart_neg_refl
  have hPA_neg : IsPiecewiseAffineMapOn D_neg (fun x => Ψ_neg_refl (reflectZ x)) :=
    hRefl_PA hPA_neg_refl

  have hPart_lid : IsPolyCellPartition D_lid cells_lid :=
    hPaste_part hPart_pos hPart_neg hDisj_int_pos_neg
  have hPA_lid : IsPiecewiseAffineMapOn D_lid Ψ_cap :=
    hPaste_PA hDisj_int_pos_neg hPA_pos hPA_neg hEqOn_cap_pos hEqOn_cap_neg
  have hClosed_D : IsClosed D_lid := hClosed_part hPart_lid
  clear hPart_pos hPA_pos hPart_neg_refl hPA_neg_refl hPart_neg hPA_neg hDisj_int_pos_neg he₂_norm hBase_neg_refl

  
  have hs_in_slab : ∀ {z : ℝ}, |z| ≤ 1 →
      s_star + ε * z ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) := by
    intro z hz
    rcases abs_le.mp hz with ⟨hlo, hhi⟩
    exact ⟨by nlinarith only [hlo, hhi, hε_pos, hε_le_slab],
           by nlinarith only [hlo, hhi, hε_pos, hε_le_slab]⟩

  have hD_lid_iff : ∀ x : R3,
      x ∈ D_lid ↔
        |x 2| ≤ 1 ∧ (x 0, x 1) ∈ jordanDisk2D (nobsCapDomPoly σ_side_sel (qs_at (s_star + ε * x 2))) := by
    intro x
    constructor
    · rintro (hx_pos | hx_neg)
      · have hm := hx_pos.2
        rw [hPd_pos_eq (x 2)] at hm
        exact ⟨abs_le.mpr ⟨by linarith only [hx_pos.1.1], hx_pos.1.2⟩, hm⟩
      · have hz : -(x 2) ∈ Set.Icc (0 : ℝ) 1 := by
          have := hx_neg.1; rwa [hRefl_2] at this
        have hmem := hx_neg.2
        rw [hRefl_0, hRefl_1, hRefl_2, hPd_neg_eq (x 2)] at hmem
        exact ⟨abs_le.mpr ⟨by linarith only [hz.2], by linarith only [hz.1]⟩, hmem⟩
    · rintro ⟨hz, hmem⟩
      rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
      by_cases hz0 : 0 ≤ x 2
      · left; exact ⟨⟨hz0, hz_hi⟩, by rwa [hPd_pos_eq (x 2)]⟩
      · right
        refine ⟨⟨by rw [hRefl_2]; linarith only [hz0], by rw [hRefl_2]; linarith only [hz_lo]⟩, ?_⟩
        rw [hRefl_0, hRefl_1, hRefl_2, hPd_neg_eq (x 2)]
        exact hmem

  have hD_lid_char : ∀ x : R3,
      x ∈ D_lid ↔
        x ∈ closedCube3 1 ∧
        (σ * (x 0 + 1 / 2) ≤ 0 ∨
         (0 ≤ σ * (x 0 + 1 / 2) ∧ σ * (x 0 + 1 / 2) ≤ ρ₀ / 2 ∧
          nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x ≤ δ₀)) := by
    intro x
    rw [hD_lid_iff]
    constructor
    · rintro ⟨hz, hmem⟩
      have hS6 := (hSlice_s6 (s_star + ε * x 2) (hs_in_slab hz)).2.2.2.2.1 (x 0, x 1)
      obtain ⟨hxy_sq, hcases⟩ := hS6.mp hmem
      have hcube : x ∈ closedCube3 1 := by
        intro i; fin_cases i
        · exact hxy_sq.1
        · exact hxy_sq.2
        · exact hz
      refine ⟨hcube, ?_⟩
      rcases hcases with hu_le0 | ⟨hu0, hurho, hfle⟩
      · exact Or.inl hu_le0
      · right
        refine ⟨hu0, hurho, ?_⟩
        unfold nobsCapCutHeight
        rw [hShear_in hurho]
        exact hfle
    · rintro ⟨hcube, hcases⟩
      have hz : |x 2| ≤ 1 := hcube 2
      refine ⟨hz, ?_⟩
      have hS6 := (hSlice_s6 (s_star + ε * x 2) (hs_in_slab hz)).2.2.2.2.1 (x 0, x 1)
      refine hS6.mpr ⟨⟨hcube 0, hcube 1⟩, ?_⟩
      rcases hcases with hu_le0 | ⟨hu0, hurho, hcut_le⟩
      · exact Or.inl hu_le0
      · right
        refine ⟨hu0, hurho, ?_⟩
        unfold nobsCapCutHeight at hcut_le
        rwa [hShear_in hurho] at hcut_le

  have hΨ_cap_slice : ∀ x ∈ D_lid,
      ((Ψ_cap x) 0, (Ψ_cap x) 1) ∈
        jordanDisk2D (nobsCapTgtPoly σ_side_sel σ_ori (ps_at (s_star + ε * x 2))) ∧
      (Ψ_cap x) 2 = z_lid0 + slope_z * (x 2) := by
    intro x hx
    rcases hx with hx_pos | hx_neg
    · rw [hEqOn_cap_pos hx_pos]
      obtain ⟨hxy, hz⟩ := hImg_pos x hx_pos
      rw [hPt_pos_eq (x 2)] at hxy
      exact ⟨hxy, hz⟩
    · rw [hCap_neg_eq hx_neg]
      obtain ⟨hxy, hz⟩ := hImg_neg_refl (reflectZ x) hx_neg
      rw [hRefl_2, hPt_neg_eq (x 2)] at hxy
      rw [hRefl_2] at hz
      exact ⟨hxy, by linarith only [hz]⟩

  have hInj_cap : Set.InjOn Ψ_cap D_lid := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hz₁ := (hΨ_cap_slice x₁ hx₁).2
    have hz₂ := (hΨ_cap_slice x₂ hx₂).2
    have h2_eq : z_lid0 + slope_z * (x₁ 2) = z_lid0 + slope_z * (x₂ 2) := by
      rw [← hz₁, ← hz₂, hEq]
    have hx2_eq : x₁ 2 = x₂ 2 :=
      mul_left_cancel₀ hslope_ne (by linarith only [h2_eq])
    obtain ⟨hz1_abs, hm1⟩ := (hD_lid_iff x₁).mp hx₁
    obtain ⟨hz2_abs, hm2⟩ := (hD_lid_iff x₂).mp hx₂
    by_cases hz0 : 0 ≤ x₁ 2
    · have hx1_pos : x₁ ∈ D_pos := ⟨⟨hz0, (abs_le.mp hz1_abs).2⟩, by rwa [hPd_pos_eq (x₁ 2)]⟩
      have hx2_pos : x₂ ∈ D_pos :=
        ⟨⟨by linarith only [hz0, hx2_eq], (abs_le.mp hz2_abs).2⟩, by rwa [hPd_pos_eq (x₂ 2)]⟩
      rw [hEqOn_cap_pos hx1_pos, hEqOn_cap_pos hx2_pos] at hEq
      exact hInj_pos hx1_pos hx2_pos hEq
    · have hz1_lt : x₁ 2 < 0 := not_le.mp hz0
      have hx1_neg : x₁ ∈ D_neg := by
        have hlo1 := (abs_le.mp hz1_abs).1
        refine ⟨⟨by rw [hRefl_2]; linarith only [hz1_lt], by rw [hRefl_2]; linarith only [hlo1]⟩, ?_⟩
        rwa [hRefl_0, hRefl_1, hRefl_2, hPd_neg_eq (x₁ 2)]
      have hx2_neg : x₂ ∈ D_neg := by
        have hlo2 := (abs_le.mp hz2_abs).1
        refine ⟨⟨by rw [hRefl_2]; linarith only [hz1_lt, hx2_eq], by rw [hRefl_2]; linarith only [hlo2]⟩, ?_⟩
        rwa [hRefl_0, hRefl_1, hRefl_2, hPd_neg_eq (x₂ 2)]
      rw [hCap_neg_eq hx1_neg, hCap_neg_eq hx2_neg] at hEq
      have hrefl_eq := hInj_neg_refl hx1_neg hx2_neg hEq
      calc x₁ = reflectZ (reflectZ x₁) := (hRefl_invol x₁).symm
        _ = reflectZ (reflectZ x₂) := by rw [hrefl_eq]
        _ = x₂ := hRefl_invol x₂
  clear hInj_pos hInj_neg_refl hImg_pos hImg_neg_refl

  
  let W_keep : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧
    (ρ₀ / 2 ≤ σ * (x 0 + 1 / 2) ∨
     (0 ≤ σ * (x 0 + 1 / 2) ∧ σ * (x 0 + 1 / 2) ≤ ρ₀ / 2 ∧
      δ₀ ≤ nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x))}

  have hsε_le_ε0 : s_star + ε ≤ ε₀ := by linarith only [hsε_slab_le_ε0, hε_le_slab]
  have h4sε_lt_δ0 : 4 * (s_star + ε) < δ₀ := by linarith only [h4sε_slab_lt_δ0, hε_le_slab]
  have hδ0_sε_le_η : δ₀ + s_star + ε ≤ η_in := by linarith only [hδ0_sε_slab_le_η, hε_le_slab]

  obtain ⟨cells_keep, hPart_keep⟩ :=
    nobs_kept_region_bounded_cell_partition σ_side_sel ρ₀ ε₀ s_star ε δ₀ σ_side κ Φ₂₁
      hρ₀ hε₀ hε₀_le1 hs_pos hε_pos hsε_le_ε0 hδ₀_pos h4sε_lt_δ0 hσ_side hκ_cases
      hPA_Φ₂₁
      (by
        intro x hx hu_eq
        have hx_col : (x 0, x 1) ∈ nobsCollar2D σ ρ₀ :=
          ⟨⟨hx 0, hx 1⟩, by linarith only [hu_eq, hρ₀.1], by linarith only [hu_eq, hρ₀.1]⟩
        let s := s_star + ε * x 2
        have hs_wide : s ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab) := by
          rcases abs_le.mp (hx 2) with ⟨hlo, hhi⟩
          exact ⟨by dsimp [s]; nlinarith only [hlo, hhi, hs_pos, hε_pos, hε_le_slab],
                 by dsimp [s]; nlinarith only [hlo, hhi, hs_pos, hε_pos, hε_le_slab]⟩
        have hgt := (hOuter_bounds (x 0, x 1) hx_col s hs_wide).2
          (by linarith only [hu_eq, hu_hi_le_ρ04, hρ₀.1])
        have hκs : |κ * s| < δ₀ / 4 := by
          rw [abs_mul, hκ_abs, one_mul]
          have hs_abs : |s| ≤ s_star + ε_slab := abs_le.mpr hs_wide
          linarith only [hs_abs, h4sε_slab_lt_δ0]
        have hκs2 := (abs_lt.mp hκs).2
        unfold nobsCapCutHeight
        rw [hShear_in (le_of_eq hu_eq)]
        linarith only [hgt, hκs2, hδ₀_pos])
      (by
        intro x hx hu0 hurho hcut_eq
        let s := s_star + ε * x 2
        have hs_in : s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) := hs_in_slab (hx 2)
        have hf_eq : f_at s (x 0, x 1) = δ₀ := by
          unfold nobsCapCutHeight at hcut_eq
          rwa [hShear_in hurho] at hcut_eq
        obtain ⟨_, q_hi, hq_sq, hq_u0, hq_urho, hq_asc⟩ :=
          (hSlice_s6 s hs_in).2.2.2.2.2.2.1 (x 0, x 1) ⟨hx 0, hx 1⟩ hu0 hurho hf_eq
        refine ⟨q_hi, hq_sq, hq_u0, hq_urho, ?_⟩
        intro lam hlam
        have hu_lam : σ * (((1 - lam) • (x 0, x 1) + lam • q_hi).1 + 1 / 2) ≤ ρ₀ / 2 := by
          have hlin : σ * (((1 - lam) • (x 0, x 1) + lam • q_hi).1 + 1 / 2) =
              (1 - lam) * (σ * (x 0 + 1 / 2)) + lam * (σ * (q_hi.1 + 1 / 2)) := by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
          rw [hlin]
          have hlam1 := hlam.1
          have hlam2 := hlam.2
          nlinarith only [hlam1, hlam2, hurho, hq_urho]
        unfold nobsCapCutHeight
        rw [hShear_in (by simpa [hMk_0] using hu_lam), hMk_0, hMk_1, hMk_2]
        exact hq_asc lam hlam)

  have hClosed_W : IsClosed W_keep := hClosed_part hPart_keep

  
  have hUnion_DW : D_lid ∪ W_keep = closedCube3 1 := by
    ext x
    rw [Set.mem_union, hD_lid_char]
    constructor
    · rintro (⟨hxc, _⟩ | ⟨hxc, _⟩) <;> exact hxc
    · intro hxc
      rcases le_or_gt (σ * (x 0 + 1 / 2)) 0 with hu_le0 | hu_pos
      · exact Or.inl ⟨hxc, Or.inl hu_le0⟩
      · rcases le_or_gt (σ * (x 0 + 1 / 2)) (ρ₀ / 2) with hu_mid | hu_far
        · rcases le_total (nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x) δ₀ with hle | hge
          · exact Or.inl ⟨hxc, Or.inr ⟨le_of_lt hu_pos, hu_mid, hle⟩⟩
          · exact Or.inr ⟨hxc, Or.inr ⟨le_of_lt hu_pos, hu_mid, hge⟩⟩
        · exact Or.inr ⟨hxc, Or.inl (le_of_lt hu_far)⟩

  have hD_x0_le : ∀ x ∈ D_lid, σ * (x 0 + 1 / 2) ≤ ρ₀ / 4 := by
    intro x hx
    obtain ⟨hz, hmem⟩ := (hD_lid_iff x).mp hx
    exact ((hSlice_s6 (s_star + ε * x 2) (hs_in_slab hz)).2.2.2.2.2.1 (x 0, x 1) hmem).1

  have hLow_u_cut_lt : ∀ {x : R3}, x ∈ closedCube3 1 →
      0 ≤ σ * (x 0 + 1 / 2) → σ * (x 0 + 1 / 2) ≤ u_lo_half →
      nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x < δ₀ := by
    intro x hxc hu0 hulo
    have hurho : σ * (x 0 + 1 / 2) ≤ ρ₀ / 2 := by
      linarith only [hulo, hu_lo_lt_hi, hu_hi_le_ρ04, hρ₀.1]
    have hx_col : (x 0, x 1) ∈ nobsCollar2D σ ρ₀ :=
      ⟨⟨hxc 0, hxc 1⟩, hu0, by linarith only [hurho, hρ₀.1]⟩
    let s := s_star + ε * x 2
    have hs_wide : s ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab) := by
      rcases abs_le.mp (hxc 2) with ⟨hlo, hhi⟩
      exact ⟨by dsimp [s]; nlinarith only [hlo, hhi, hs_pos, hε_pos, hε_le_slab],
             by dsimp [s]; nlinarith only [hlo, hhi, hs_pos, hε_pos, hε_le_slab]⟩
    have hlt := (hOuter_bounds (x 0, x 1) hx_col s hs_wide).1 hulo
    have hκs : |κ * s| < δ₀ / 4 := by
      rw [abs_mul, hκ_abs, one_mul]
      have hs_abs : |s| ≤ s_star + ε_slab := abs_le.mpr hs_wide
      linarith only [hs_abs, h4sε_slab_lt_δ0]
    have hlt2 := (abs_lt.mp hlt).2
    have hκs1 := (abs_lt.mp hκs).1
    unfold nobsCapCutHeight
    rw [hShear_in hurho]
    linarith only [hlt2, hκs1, hδ₀_pos]

  have hDisc_in_D_diff_W : ∀ x ∈ closedCube3 1,
      σ * (x 0 + 1 / 2) ≤ 0 → x ∈ D_lid \ W_keep := by
    intro x hxc hu_le0
    refine ⟨(hD_lid_char x).mpr ⟨hxc, Or.inl hu_le0⟩, ?_⟩
    rintro ⟨_, hfar | ⟨hu0, _, hge⟩⟩
    · linarith only [hu_le0, hfar, hρ₀.1]
    · have hlt := hLow_u_cut_lt hxc hu0 (by linarith only [hu_le0, hu_lo_pos])
      linarith only [hlt, hge]

  have hDisj_int_DW : Disjoint (interior D_lid) (interior W_keep) := by
    rw [Set.disjoint_left]
    intro x hx_intD hx_intW
    have hxD : x ∈ D_lid := interior_subset hx_intD
    have hxW : x ∈ W_keep := interior_subset hx_intW
    obtain ⟨hxc, hD_cases⟩ := (hD_lid_char x).mp hxD
    have hu_le_ρ04 : σ * (x 0 + 1 / 2) ≤ ρ₀ / 4 := hD_x0_le x hxD
    rcases hxW.2 with hfar | ⟨hu0, hurho, hcut_ge⟩
    · linarith only [hu_le_ρ04, hfar, hρ₀.1]
    · have hu_pos : 0 < σ * (x 0 + 1 / 2) := by
        rcases lt_or_eq_of_le hu0 with hpos | heq0
        · exact hpos
        · exfalso
          have hlt := hLow_u_cut_lt hxc hu0 (by linarith only [heq0, hu_lo_pos])
          linarith only [hlt, hcut_ge]
      have hcut_le : nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x ≤ δ₀ := by
        rcases hD_cases with hle0 | ⟨_, _, hle⟩
        · linarith only [hu_pos, hle0]
        · exact hle
      have hcut_eq : nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x = δ₀ :=
        le_antisymm hcut_le hcut_ge
      let s := s_star + ε * x 2
      have hs_in : s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) := hs_in_slab (hxc 2)
      have hf_eq : f_at s (x 0, x 1) = δ₀ := by
        unfold nobsCapCutHeight at hcut_eq
        rwa [hShear_in hurho] at hcut_eq
      obtain ⟨_, q_hi, hq_sq, hq_u0, hq_urho, hq_asc⟩ :=
        (hSlice_s6 s hs_in).2.2.2.2.2.2.1 (x 0, x 1) ⟨hxc 0, hxc 1⟩ hu0 hurho hf_eq
      obtain ⟨r, hr_pos, hBall⟩ :=
        Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_intD)
      let v_step : R3 := mkCubePt q_hi (x 2) - x
      let lam : ℝ := min (1 / 2) (r / (2 * (‖v_step‖ + 1)))
      have hv_nn : 0 ≤ ‖v_step‖ := norm_nonneg v_step
      have hdenom_pos : 0 < 2 * (‖v_step‖ + 1) := by linarith only [hv_nn]
      have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr_pos hdenom_pos)
      have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
      have hlam_Ioc : lam ∈ Set.Ioc (0 : ℝ) 1 := ⟨hlam_pos, by linarith only [hlam_le_half]⟩
      let x_lam : R3 := mkCubePt ((1 - lam) • (x 0, x 1) + lam • q_hi) (x 2)
      have hx_lam_eq : x_lam = x + lam • v_step := by
        ext i; fin_cases i <;>
          simp [x_lam, v_step, mkCubePt, BraidClosure.mkR3] <;> ring
      have hx_lam_D : x_lam ∈ D_lid := by
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm, hx_lam_eq, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hlam_pos)]
        have hlam_le_div : lam ≤ r / (2 * (‖v_step‖ + 1)) := min_le_right _ _
        have hmul_le : lam * (2 * (‖v_step‖ + 1)) ≤ r := (le_div_iff₀ hdenom_pos).mp hlam_le_div
        nlinarith only [hmul_le, hv_nn, hlam_pos]
      have hu_lam_pos : 0 < σ * (x_lam 0 + 1 / 2) := by
        have hlin : σ * (x_lam 0 + 1 / 2) =
            (1 - lam) * (σ * (x 0 + 1 / 2)) + lam * (σ * (q_hi.1 + 1 / 2)) := by
          simp only [x_lam, hMk_0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        rw [hlin]
        nlinarith only [hlam_pos, hlam_le_half, hu_pos, hq_u0]
      have hu_lam_rho : σ * (x_lam 0 + 1 / 2) ≤ ρ₀ / 2 := by
        have hlin : σ * (x_lam 0 + 1 / 2) =
            (1 - lam) * (σ * (x 0 + 1 / 2)) + lam * (σ * (q_hi.1 + 1 / 2)) := by
          simp only [x_lam, hMk_0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        rw [hlin]
        nlinarith only [hlam_pos, hlam_le_half, hurho, hq_urho]
      obtain ⟨_, hlam_cases⟩ := (hD_lid_char x_lam).mp hx_lam_D
      rcases hlam_cases with hle0 | ⟨_, _, hcut_lam_le⟩
      · linarith only [hu_lam_pos, hle0]
      · unfold nobsCapCutHeight at hcut_lam_le
        rw [hShear_in hu_lam_rho] at hcut_lam_le
        dsimp only [x_lam] at hcut_lam_le
        rw [hMk_0, hMk_1, hMk_2, Prod.mk.eta] at hcut_lam_le
        have hgt := hq_asc lam hlam_Ioc
        dsimp only [f_at, s] at hgt
        linarith only [hcut_lam_le, hgt]

  
  have hCap_bounds : ∀ x ∈ D_lid,
      (Ψ_cap x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) 1 ∧
      |(Ψ_cap x) 1| ≤ 1 ∧
      |(Ψ_cap x) 2| ≤ η_in ∧
      δ₀ / 2 ≤ σ_side * (Ψ_cap x) 2 := by
    intro x hx
    obtain ⟨hz, _⟩ := (hD_lid_iff x).mp hx
    obtain ⟨hxy, hz_eq⟩ := hΨ_cap_slice x hx
    obtain ⟨hx0_Icc, hx1_abs, _⟩ :=
      (hSlice_s6 (s_star + ε * x 2) (hs_in_slab hz)).2.2.2.1 _ hxy
    have hz_formula : (Ψ_cap x) 2 = σ_side * (δ₀ + κ * (s_star + ε * x 2)) := by
      rw [hz_eq]; dsimp [z_lid0, slope_z]; ring
    have hκs_le : |κ * (s_star + ε * x 2)| ≤ s_star + ε := by
      rw [abs_mul, hκ_abs, one_mul]
      rcases abs_le.mp hz with ⟨hlo, hhi⟩
      exact abs_le.mpr ⟨by nlinarith only [hlo, hhi, hs_pos, hε_pos],
                        by nlinarith only [hlo, hhi, hs_pos, hε_pos]⟩
    have hz_abs : |(Ψ_cap x) 2| ≤ η_in := by
      rw [hz_formula, abs_mul, hσ_side_abs, one_mul]
      rcases abs_le.mp hκs_le with ⟨hlo, hhi⟩
      exact abs_le.mpr ⟨by linarith only [hlo, h4sε_lt_δ0, hs_pos, hε_pos, hη_in],
                        by linarith only [hhi, hδ0_sε_le_η]⟩
    have hz_ht : δ₀ / 2 ≤ σ_side * (Ψ_cap x) 2 := by
      rw [hz_formula, ← mul_assoc, hσ_side_sq, one_mul]
      rcases abs_le.mp hκs_le with ⟨hlo, _⟩
      linarith only [hlo, h4sε_lt_δ0, hs_pos, hε_pos]
    exact ⟨hx0_Icc, hx1_abs, hz_abs, hz_ht⟩

  
  have hOuter3_dom_iff : ∀ (s : ℝ) (p : ℝ × ℝ),
      p ∈ segment ℝ (-σ, -1) (-σ, 1) ∪
          segment ℝ (-σ, -1) ((qs_at s).getD 0 (0, 0)) ∪
          segment ℝ (-σ, 1) ((qs_at s).getD N (0, 0)) ↔
        ∃ k ∈ ([N, N + 1, N + 2] : List ℕ),
          let Pd_s := nobsCapDomPoly σ_side_sel (qs_at s)
          p ∈ segment ℝ (Pd_s.getD k (0, 0)) (Pd_s.getD ((k + 1) % (N + 3)) (0, 0)) := by
    intro s p
    have hq_len : (qs_at s).length = N + 1 := by rw [hqs_len, hq0_eq_N1]
    have hm1 : (N + 1) % (N + 3) = N + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (N + 2) % (N + 3) = N + 2 := Nat.mod_eq_of_lt (by omega)
    have hm3 : (N + 2 + 1) % (N + 3) = 0 := by simp
    cases hsel : σ_side_sel
    · have hσ_eq : σ = -1 := by dsimp [σ, nobsSideSign]; rw [hsel]; rfl
      rw [hσ_eq, neg_neg]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        nobsCapDomPoly, Bool.false_eq_true, ↓reduceIte, hm1, hm2, hm3]
      have eN : ((qs_at s).reverse ++ [(1, -1), (1, 1)]).getD N (0, 0) =
          (qs_at s).getD 0 (0, 0) := by
        rw [hGetD_app_lt _ _ N _ (by simp [hq_len]), hGetD_rev _ N _ (by omega),
            hq_len, show N + 1 - 1 - N = 0 by omega]
      have eN1 : ((qs_at s).reverse ++ [(1, -1), (1, 1)]).getD (N + 1) (0, 0) = (1, -1) := by
        rw [hGetD_app_ge _ _ (N + 1) _ (by simp [hq_len]) (by simp [hq_len])]
        simp [hq_len]
      have eN2 : ((qs_at s).reverse ++ [(1, -1), (1, 1)]).getD (N + 2) (0, 0) = (1, 1) := by
        rw [hGetD_app_ge _ _ (N + 2) _ (by simp [hq_len]) (by simp [hq_len])]
        simp [hq_len, show N + 2 - (N + 1) = 1 by omega]
      have e0 : ((qs_at s).reverse ++ [(1, -1), (1, 1)]).getD 0 (0, 0) =
          (qs_at s).getD N (0, 0) := by
        rw [hGetD_app_lt _ _ 0 _ (by simp [hq_len]), hGetD_rev _ 0 _ (by omega),
            hq_len, show N + 1 - 1 - 0 = N by omega]
      rw [eN, eN1, eN2, e0, segment_symm ℝ ((qs_at s).getD 0 (0, 0)) (1, -1)]
      simp only [Set.mem_union]; tauto
    · have hσ_eq : σ = 1 := by dsimp [σ, nobsSideSign]; rw [hsel]; rfl
      rw [hσ_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        nobsCapDomPoly, ↓reduceIte, hm1, hm2, hm3]
      have eN : (qs_at s ++ [(-1, 1), (-1, -1)]).getD N (0, 0) =
          (qs_at s).getD N (0, 0) :=
        hGetD_app_lt _ _ N _ (by omega)
      have eN1 : (qs_at s ++ [(-1, 1), (-1, -1)]).getD (N + 1) (0, 0) = (-1, 1) := by
        rw [hGetD_app_ge _ _ (N + 1) _ (by omega) (by simp [hq_len])]; simp [hq_len]
      have eN2 : (qs_at s ++ [(-1, 1), (-1, -1)]).getD (N + 2) (0, 0) = (-1, -1) := by
        rw [hGetD_app_ge _ _ (N + 2) _ (by omega) (by simp [hq_len])]
        simp [hq_len, show N + 2 - (N + 1) = 1 by omega]
      have e0 : (qs_at s ++ [(-1, 1), (-1, -1)]).getD 0 (0, 0) =
          (qs_at s).getD 0 (0, 0) :=
        hGetD_app_lt _ _ 0 _ (by omega)
      rw [eN, eN1, eN2, e0,
          segment_symm ℝ ((qs_at s).getD N (0, 0)) (-1, 1),
          segment_symm ℝ (-1, 1) (-1, -1)]
      simp only [Set.mem_union]; tauto

  have hOuter3_tgt_iff : ∀ (s : ℝ) (w : ℝ × ℝ),
      w ∈ segment ℝ (1, -σ_ori) (1, σ_ori) ∪
          segment ℝ ((ps_at s).getD 0 (0, 0)) (1, -σ_ori) ∪
          segment ℝ ((ps_at s).getD N (0, 0)) (1, σ_ori) ↔
        ∃ k ∈ ([N, N + 1, N + 2] : List ℕ),
          let Pt_s := nobsCapTgtPoly σ_side_sel σ_ori (ps_at s)
          w ∈ segment ℝ (Pt_s.getD k (0, 0)) (Pt_s.getD ((k + 1) % (N + 3)) (0, 0)) := by
    intro s w
    have hp_len : (ps_at s).length = N + 1 := by rw [hps_len, hq0_eq_N1]
    have hm1 : (N + 1) % (N + 3) = N + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (N + 2) % (N + 3) = N + 2 := Nat.mod_eq_of_lt (by omega)
    have hm3 : (N + 2 + 1) % (N + 3) = 0 := by simp
    cases hsel : σ_side_sel
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        nobsCapTgtPoly, Bool.false_eq_true, ↓reduceIte, hm1, hm2, hm3]
      have eN : ((ps_at s).reverse ++ [(1, -σ_ori), (1, σ_ori)]).getD N (0, 0) =
          (ps_at s).getD 0 (0, 0) := by
        rw [hGetD_app_lt _ _ N _ (by simp [hp_len]), hGetD_rev _ N _ (by omega),
            hp_len, show N + 1 - 1 - N = 0 by omega]
      have eN1 : ((ps_at s).reverse ++ [(1, -σ_ori), (1, σ_ori)]).getD (N + 1) (0, 0) =
          (1, -σ_ori) := by
        rw [hGetD_app_ge _ _ (N + 1) _ (by simp [hp_len]) (by simp [hp_len])]; simp [hp_len]
      have eN2 : ((ps_at s).reverse ++ [(1, -σ_ori), (1, σ_ori)]).getD (N + 2) (0, 0) =
          (1, σ_ori) := by
        rw [hGetD_app_ge _ _ (N + 2) _ (by simp [hp_len]) (by simp [hp_len])]
        simp [hp_len, show N + 2 - (N + 1) = 1 by omega]
      have e0 : ((ps_at s).reverse ++ [(1, -σ_ori), (1, σ_ori)]).getD 0 (0, 0) =
          (ps_at s).getD N (0, 0) := by
        rw [hGetD_app_lt _ _ 0 _ (by simp [hp_len]), hGetD_rev _ 0 _ (by omega),
            hp_len, show N + 1 - 1 - 0 = N by omega]
      rw [eN, eN1, eN2, e0, segment_symm ℝ (1, σ_ori) ((ps_at s).getD N (0, 0))]
      simp only [Set.mem_union]; tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        nobsCapTgtPoly, ↓reduceIte, hm1, hm2, hm3]
      have eN : (ps_at s ++ [(1, σ_ori), (1, -σ_ori)]).getD N (0, 0) =
          (ps_at s).getD N (0, 0) :=
        hGetD_app_lt _ _ N _ (by omega)
      have eN1 : (ps_at s ++ [(1, σ_ori), (1, -σ_ori)]).getD (N + 1) (0, 0) =
          (1, σ_ori) := by
        rw [hGetD_app_ge _ _ (N + 1) _ (by omega) (by simp [hp_len])]; simp [hp_len]
      have eN2 : (ps_at s ++ [(1, σ_ori), (1, -σ_ori)]).getD (N + 2) (0, 0) =
          (1, -σ_ori) := by
        rw [hGetD_app_ge _ _ (N + 2) _ (by omega) (by simp [hp_len])]
        simp [hp_len, show N + 2 - (N + 1) = 1 by omega]
      have e0 : (ps_at s ++ [(1, σ_ori), (1, -σ_ori)]).getD 0 (0, 0) =
          (ps_at s).getD 0 (0, 0) :=
        hGetD_app_lt _ _ 0 _ (by omega)
      rw [eN, eN1, eN2, e0,
          segment_symm ℝ (1, σ_ori) (1, -σ_ori),
          segment_symm ℝ (1, -σ_ori) ((ps_at s).getD 0 (0, 0))]
      simp only [Set.mem_union]; tauto

  have hSeg_sub_disk : ∀ (Q : List (ℝ × ℝ)) (k : ℕ), k < Q.length →
      segment ℝ (Q.getD k (0, 0)) (Q.getD ((k + 1) % Q.length) (0, 0)) ⊆ jordanDisk2D Q := by
    intro Q k hk p hp
    left
    refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
    have hk1 : (k + 1) % Q.length < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
    rwa [← hGetD_eq_getElem Q k hk (0, 0), ← hGetD_eq_getElem Q _ hk1 (0, 0)]

  have hWall_seg_bij : ∀ (z : ℝ), |z| ≤ 1 →
      ∀ (k : ℕ) (hk : k < N + 3),
      let s := s_star + ε * z
      let Pd_s := nobsCapDomPoly σ_side_sel (qs_at s)
      let Pt_s := nobsCapTgtPoly σ_side_sel σ_ori (ps_at s)
      let k1 := (k + 1) % (N + 3)
      (∀ p ∈ segment ℝ (Pd_s.getD k (0, 0)) (Pd_s.getD k1 (0, 0)),
        ∃ w ∈ segment ℝ (Pt_s.getD k (0, 0)) (Pt_s.getD k1 (0, 0)),
          Ψ_cap (mkCubePt p z) = mkCubePt w (z_lid0 + slope_z * z)) ∧
      (∀ w ∈ segment ℝ (Pt_s.getD k (0, 0)) (Pt_s.getD k1 (0, 0)),
        ∃ p ∈ segment ℝ (Pd_s.getD k (0, 0)) (Pd_s.getD k1 (0, 0)),
          Ψ_cap (mkCubePt p z) = mkCubePt w (z_lid0 + slope_z * z)) := by
    intro z hz k hk
    have hk_dom : k < P_dom₀.length := by rwa [hLen_Pdom]
    have hPd_len : (nobsCapDomPoly σ_side_sel (qs_at (s_star + ε * z))).length = N + 3 := by
      cases σ_side_sel <;> simp [nobsCapDomPoly, hqs_len, hq0_eq_N1]
    rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
    by_cases hz0 : 0 ≤ z
    · constructor
      · intro p hp
        have hp' : p ∈ segment ℝ ((Pd_pos z).getD k (0, 0))
            ((Pd_pos z).getD ((k + 1) % P_dom₀.length) (0, 0)) := by
          rwa [hPd_pos_eq z, hLen_Pdom]
        obtain ⟨w, hw, hΨ⟩ := hFwd_seg_pos z ⟨hz0, hz_hi⟩ ⟨k, hk_dom⟩ p hp'
        dsimp only at hw
        rw [hPt_pos_eq z, hLen_Pdom] at hw
        have hx_pos : mkCubePt p z ∈ D_pos := by
          refine ⟨by rw [hMk_2]; exact ⟨hz0, hz_hi⟩, ?_⟩
          rw [hMk_0, hMk_1, hMk_2, hPd_pos_eq z]
          exact hSeg_sub_disk _ k (by rwa [hPd_len]) (by simpa [hPd_len] using hp)
        exact ⟨w, hw, (hEqOn_cap_pos hx_pos).trans hΨ⟩
      · intro w hw
        have hw' : w ∈ segment ℝ ((Pt_pos z).getD k (0, 0))
            ((Pt_pos z).getD ((k + 1) % P_dom₀.length) (0, 0)) := by
          rwa [hPt_pos_eq z, hLen_Pdom]
        obtain ⟨p, hp, hΨ⟩ := hSurj_seg_pos z ⟨hz0, hz_hi⟩ ⟨k, hk_dom⟩ w hw'
        dsimp only at hp
        have hp_s : p ∈ segment ℝ
            ((nobsCapDomPoly σ_side_sel (qs_at (s_star + ε * z))).getD k (0, 0))
            ((nobsCapDomPoly σ_side_sel (qs_at (s_star + ε * z))).getD ((k + 1) % (N + 3)) (0, 0)) := by
          rwa [hPd_pos_eq z, hLen_Pdom] at hp
        have hx_pos : mkCubePt p z ∈ D_pos := by
          refine ⟨by rw [hMk_2]; exact ⟨hz0, hz_hi⟩, ?_⟩
          rw [hMk_0, hMk_1, hMk_2, hPd_pos_eq z]
          exact hSeg_sub_disk _ k (by rwa [hPd_len]) (by simpa [hPd_len] using hp_s)
        exact ⟨p, hp_s, (hEqOn_cap_pos hx_pos).trans hΨ⟩
    · have hz_lt0 : z < 0 := not_le.mp hz0
      have hz_neg_Icc : -z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hz_lt0], by linarith only [hz_lo]⟩
      constructor
      · intro p hp
        have hp' : p ∈ segment ℝ ((Pd_neg (-z)).getD k (0, 0))
            ((Pd_neg (-z)).getD ((k + 1) % P_dom₀.length) (0, 0)) := by
          rwa [hPd_neg_eq z, hLen_Pdom]
        obtain ⟨w, hw, hΨ⟩ := hFwd_seg_neg (-z) hz_neg_Icc ⟨k, hk_dom⟩ p hp'
        dsimp only at hw
        rw [hPt_neg_eq z, hLen_Pdom] at hw
        have hx_neg : mkCubePt p z ∈ D_neg := by
          refine ⟨by change (reflectZ (mkCubePt p z)) 2 ∈ Set.Icc 0 1; rw [hRefl_mk, hMk_2]; exact hz_neg_Icc, ?_⟩
          change ((reflectZ (mkCubePt p z)) 0, (reflectZ (mkCubePt p z)) 1) ∈
            jordanDisk2D (Pd_neg ((reflectZ (mkCubePt p z)) 2))
          rw [hRefl_mk, hMk_0, hMk_1, hMk_2, hPd_neg_eq z]
          exact hSeg_sub_disk _ k (by rwa [hPd_len]) (by simpa [hPd_len] using hp)
        have hΨ_eq : Ψ_cap (mkCubePt p z) = mkCubePt w (z_lid0 + slope_z * z) := by
          rw [hCap_neg_eq hx_neg, hRefl_mk, hΨ, show z_lid0 + -slope_z * -z = z_lid0 + slope_z * z by ring]
        exact ⟨w, hw, hΨ_eq⟩
      · intro w hw
        have hw' : w ∈ segment ℝ ((Pt_neg (-z)).getD k (0, 0))
            ((Pt_neg (-z)).getD ((k + 1) % P_dom₀.length) (0, 0)) := by
          rwa [hPt_neg_eq z, hLen_Pdom]
        obtain ⟨p, hp, hΨ⟩ := hSurj_seg_neg (-z) hz_neg_Icc ⟨k, hk_dom⟩ w hw'
        dsimp only at hp
        have hp_s : p ∈ segment ℝ
            ((nobsCapDomPoly σ_side_sel (qs_at (s_star + ε * z))).getD k (0, 0))
            ((nobsCapDomPoly σ_side_sel (qs_at (s_star + ε * z))).getD ((k + 1) % (N + 3)) (0, 0)) := by
          rwa [hPd_neg_eq z, hLen_Pdom] at hp
        have hx_neg : mkCubePt p z ∈ D_neg := by
          refine ⟨by change (reflectZ (mkCubePt p z)) 2 ∈ Set.Icc 0 1; rw [hRefl_mk, hMk_2]; exact hz_neg_Icc, ?_⟩
          change ((reflectZ (mkCubePt p z)) 0, (reflectZ (mkCubePt p z)) 1) ∈
            jordanDisk2D (Pd_neg ((reflectZ (mkCubePt p z)) 2))
          rw [hRefl_mk, hMk_0, hMk_1, hMk_2, hPd_neg_eq z]
          exact hSeg_sub_disk _ k (by rwa [hPd_len]) (by simpa [hPd_len] using hp_s)
        have hΨ_eq : Ψ_cap (mkCubePt p z) = mkCubePt w (z_lid0 + slope_z * z) := by
          rw [hCap_neg_eq hx_neg, hRefl_mk, hΨ, show z_lid0 + -slope_z * -z = z_lid0 + slope_z * z by ring]
        exact ⟨p, hp_s, hΨ_eq⟩
  clear hSurj_seg_pos hFwd_seg_pos hSurj_seg_neg hFwd_seg_neg

  have hCap_bdry_iff : ∀ x ∈ D_lid,
      max (|(Ψ_cap x) 0|) (|(Ψ_cap x) 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    obtain ⟨hz, hdom_mem⟩ := (hD_lid_iff x).mp hx
    obtain ⟨htgt_mem, hz_eq⟩ := hΨ_cap_slice x hx
    let s := s_star + ε * x 2
    have hs_in := hs_in_slab hz
    have hTgt_max := ((hSlice_s6 s hs_in).2.2.2.1 ((Ψ_cap x) 0, (Ψ_cap x) 1) htgt_mem).2.2
    have hDom_max := ((hSlice_s6 s hs_in).2.2.2.2.2.1 (x 0, x 1) hdom_mem).2
    rw [hTgt_max, hDom_max, hOuter3_tgt_iff s, hOuter3_dom_iff s]
    constructor
    · rintro ⟨k, hk_mem, hw_seg⟩
      have hk_lt : k < N + 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        rcases hk_mem with rfl | rfl | rfl <;> omega
      obtain ⟨p, hp_seg, hΨ_p⟩ := (hWall_seg_bij (x 2) hz k hk_lt).2 _ hw_seg
      have hPd_len : (nobsCapDomPoly σ_side_sel (qs_at s)).length = N + 3 := by
        cases σ_side_sel <;> simp [nobsCapDomPoly, hqs_len, hq0_eq_N1]
      have hp_disk : p ∈ jordanDisk2D (nobsCapDomPoly σ_side_sel (qs_at s)) :=
        hSeg_sub_disk _ k (by rwa [hPd_len]) (by simpa [hPd_len] using hp_seg)
      have hxp_D : mkCubePt p (x 2) ∈ D_lid := (hD_lid_iff _).mpr ⟨hz, hp_disk⟩
      have hΨ_x : Ψ_cap x = mkCubePt ((Ψ_cap x) 0, (Ψ_cap x) 1) (z_lid0 + slope_z * (x 2)) := by
        rw [← hz_eq, hMk_eta]
      have hx_eq : mkCubePt p (x 2) = x := hInj_cap hxp_D hx (hΨ_p.trans hΨ_x.symm)
      have hp_eq : p = (x 0, x 1) := by
        have := hMk_inj (hx_eq.trans (hMk_eta x).symm); exact this.1
      rw [← hp_eq]
      exact ⟨k, hk_mem, hp_seg⟩
    · rintro ⟨k, hk_mem, hp_seg⟩
      have hk_lt : k < N + 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        rcases hk_mem with rfl | rfl | rfl <;> omega
      obtain ⟨w, hw_seg, hΨ_w⟩ := (hWall_seg_bij (x 2) hz k hk_lt).1 (x 0, x 1) hp_seg
      rw [hMk_eta x] at hΨ_w
      have hw_eq : ((Ψ_cap x) 0, (Ψ_cap x) 1) = w := by
        rw [hΨ_w, hMk_0, hMk_1]
      rw [hw_eq]
      exact ⟨k, hk_mem, hw_seg⟩
  clear hWall_seg_bij hOuter3_tgt_iff

  
  let Θ_lin : ℝ → (R3 →ₗ[ℝ] R3) := fun m_z => {
    toFun := fun x => BraidClosure.mkR3 (x 0) (x 1) (m_z * x 2)
    map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
  }
  let Θ_aff : ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun c_z m_z => {
    toFun := fun x => BraidClosure.mkR3 (x 0) (x 1) (c_z + m_z * x 2)
    linear := Θ_lin m_z
    map_vadd' := fun p v => by
      ext i; fin_cases i <;> simp [Θ_lin, BraidClosure.mkR3, vadd_eq_add] <;> ring
  }

  have hSeam_eq : ∀ x ∈ D_lid ∩ W_keep,
      nobsCollarShear3 σ ρ₀ s_star ε x ∈ X₂ ∧
      Ψ_cap x = Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε x) := by
    rintro x ⟨hxD, hxW⟩
    obtain ⟨hxc, hD_cases⟩ := (hD_lid_char x).mp hxD
    have hu_le_ρ04 : σ * (x 0 + 1 / 2) ≤ ρ₀ / 4 := hD_x0_le x hxD
    rcases hxW.2 with hfar | ⟨hu0, hurho, hcut_ge⟩
    · exfalso; linarith only [hu_le_ρ04, hfar, hρ₀.1]
    · have hu_pos : 0 < σ * (x 0 + 1 / 2) := by
        rcases lt_or_eq_of_le hu0 with hpos | heq0
        · exact hpos
        · exfalso
          have hlt := hLow_u_cut_lt hxc hu0 (by linarith only [heq0, hu_lo_pos])
          linarith only [hlt, hcut_ge]
      have hcut_le : nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x ≤ δ₀ := by
        rcases hD_cases with hle0 | ⟨_, _, hle⟩
        · linarith only [hu_pos, hle0]
        · exact hle
      have hcut_eq : nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x = δ₀ :=
        le_antisymm hcut_le hcut_ge
      let s := s_star + ε * x 2
      have hs_in : s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) := hs_in_slab (hxc 2)
      have hsh_eq : nobsCollarShear3 σ ρ₀ s_star ε x = mkCubePt (x 0, x 1) s :=
        hShear_in hurho
      have hs_abs_ε0 : |s| ≤ ε₀ := by
        rcases abs_le.mp (hxc 2) with ⟨hlo, hhi⟩
        exact abs_le.mpr ⟨by dsimp [s]; nlinarith only [hlo, hhi, hs_pos, hε_pos, hsε_le_ε0],
                          by dsimp [s]; nlinarith only [hlo, hhi, hs_pos, hε_pos, hsε_le_ε0]⟩
      have hsh_X2 : nobsCollarShear3 σ ρ₀ s_star ε x ∈ X₂ := by
        rw [hsh_eq]
        refine ⟨hMk_in_cube ⟨hxc 0, hxc 1⟩ (le_trans hs_abs_ε0 hε₀_le1), ?_,
          by rw [hMk_2]; exact hs_abs_ε0⟩
        rw [hMk_0, hMk_1]
        exact ⟨⟨hxc 0, hxc 1⟩, hu0, by linarith only [hurho, hρ₀.1]⟩
      refine ⟨hsh_X2, ?_⟩
      have hf_eq : f_at s (x 0, x 1) = δ₀ := by
        unfold nobsCapCutHeight at hcut_eq
        rwa [hsh_eq] at hcut_eq
      obtain ⟨hmem_arc, _⟩ :=
        (hSlice_s6 s hs_in).2.2.2.2.2.2.1 (x 0, x 1) ⟨hxc 0, hxc 1⟩ hu0 hurho hf_eq
      rcases Set.mem_iUnion.mp hmem_arc with ⟨k_seg, hk_seg⟩
      rw [segment_eq_image] at hk_seg
      rcases hk_seg with ⟨α, hα, hxy_seg⟩
      dsimp only at hxy_seg
      have hk_N : k_seg.val < N := by simpa only [hqs_len] using k_seg.isLt
      have hk0_q : k_seg.val < q₀.length := by omega
      have hk1_q : k_seg.val + 1 < q₀.length := by omega
      have hk0_qs : k_seg.val < (qs_at s).length := Nat.lt_of_lt_of_le k_seg.isLt (Nat.sub_le _ _)
      have hk1_qs : k_seg.val + 1 < (qs_at s).length := Nat.add_lt_of_lt_sub k_seg.isLt
      rw [← hGetD_eq_getElem (qs_at s) k_seg.val hk0_qs (0, 0),
          ← hGetD_eq_getElem (qs_at s) (k_seg.val + 1) hk1_qs (0, 0)] at hxy_seg
      obtain ⟨A_k, _, hSeg_k⟩ := hAff_chambers ⟨k_seg.val, hk_N⟩
      have hΦ_target : Φ₂₁ (mkCubePt (x 0, x 1) s) = A_k (mkCubePt (x 0, x 1) s) := by
        have hS := (hSeg_k s hs_in α hα).2.1
        dsimp only at hS
        rw [← hqs_getD s k_seg.val hk0_q, ← hqs_getD s (k_seg.val + 1) hk1_q, hxy_seg] at hS
        exact hS
      rw [hsh_eq, hΦ_target]
      
      let k_edge : ℕ := if σ_side_sel then k_seg.val else N - 1 - k_seg.val
      let α_edge : ℝ := if σ_side_sel then α else 1 - α
      have hk_edge_lt : k_edge < P_dom₀.length := by
        rw [hLen_Pdom]; cases σ_side_sel <;> dsimp [k_edge] <;> omega
      have hk1_edge_eq : (k_edge + 1) % P_dom₀.length = k_edge + 1 := by
        rw [hLen_Pdom]; apply Nat.mod_eq_of_lt; cases σ_side_sel <;> dsimp [k_edge] <;> omega
      have hα_edge_Icc : α_edge ∈ Set.Icc (0 : ℝ) 1 := by
        cases σ_side_sel <;> dsimp [α_edge]
        · exact ⟨by linarith only [hα.2], by linarith only [hα.1]⟩
        · exact hα
      have hDom_end : ∀ s' : ℝ,
          let Pd_s' := nobsCapDomPoly σ_side_sel (qs_at s')
          (σ_side_sel = true →
            Pd_s'.getD k_edge (0, 0) = (qs_at s').getD k_seg.val (0, 0) ∧
            Pd_s'.getD (k_edge + 1) (0, 0) = (qs_at s').getD (k_seg.val + 1) (0, 0)) ∧
          (σ_side_sel = false →
            Pd_s'.getD k_edge (0, 0) = (qs_at s').getD (k_seg.val + 1) (0, 0) ∧
            Pd_s'.getD (k_edge + 1) (0, 0) = (qs_at s').getD k_seg.val (0, 0)) := by
        intro s'
        have hq_l : (qs_at s').length = N + 1 := by rw [hqs_len, hq0_eq_N1]
        constructor
        · intro hsel; subst hsel
          dsimp [k_edge, nobsCapDomPoly]
          exact ⟨hGetD_app_lt _ _ k_seg.val _ (by omega),
                 hGetD_app_lt _ _ (k_seg.val + 1) _ (by omega)⟩
        · intro hsel; subst hsel
          dsimp [k_edge, nobsCapDomPoly]
          rw [hGetD_app_lt _ _ (N - 1 - k_seg.val) _ (by simp [hq_l]; omega),
              hGetD_app_lt _ _ (N - 1 - k_seg.val + 1) _ (by simp [hq_l]; omega),
              hGetD_rev _ (N - 1 - k_seg.val) _ (by omega),
              hGetD_rev _ (N - 1 - k_seg.val + 1) _ (by omega),
              hq_l]
          exact ⟨by congr 1; omega, by congr 1; omega⟩
      have hTgt_end : ∀ s' : ℝ,
          let Pt_s' := nobsCapTgtPoly σ_side_sel σ_ori (ps_at s')
          (σ_side_sel = true →
            Pt_s'.getD k_edge (0, 0) = (ps_at s').getD k_seg.val (0, 0) ∧
            Pt_s'.getD (k_edge + 1) (0, 0) = (ps_at s').getD (k_seg.val + 1) (0, 0)) ∧
          (σ_side_sel = false →
            Pt_s'.getD k_edge (0, 0) = (ps_at s').getD (k_seg.val + 1) (0, 0) ∧
            Pt_s'.getD (k_edge + 1) (0, 0) = (ps_at s').getD k_seg.val (0, 0)) := by
        intro s'
        have hp_l : (ps_at s').length = N + 1 := by rw [hps_len, hq0_eq_N1]
        constructor
        · intro hsel; subst hsel
          dsimp [k_edge, nobsCapTgtPoly]
          exact ⟨hGetD_app_lt _ _ k_seg.val _ (by omega),
                 hGetD_app_lt _ _ (k_seg.val + 1) _ (by omega)⟩
        · intro hsel; subst hsel
          dsimp [k_edge, nobsCapTgtPoly]
          rw [hGetD_app_lt _ _ (N - 1 - k_seg.val) _ (by simp [hp_l]; omega),
              hGetD_app_lt _ _ (N - 1 - k_seg.val + 1) _ (by simp [hp_l]; omega),
              hGetD_rev _ (N - 1 - k_seg.val) _ (by omega),
              hGetD_rev _ (N - 1 - k_seg.val + 1) _ (by omega),
              hp_l]
          exact ⟨by congr 1; omega, by congr 1; omega⟩
      have hCorner_A : ∀ (s' : ℝ), s' ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
          let Pd_s' := nobsCapDomPoly σ_side_sel (qs_at s')
          let Pt_s' := nobsCapTgtPoly σ_side_sel σ_ori (ps_at s')
          A_k (mkCubePt (Pd_s'.getD k_edge (0, 0)) s') =
            mkCubePt (Pt_s'.getD k_edge (0, 0)) (σ_side * (δ₀ + κ * s')) ∧
          A_k (mkCubePt (Pd_s'.getD (k_edge + 1) (0, 0)) s') =
            mkCubePt (Pt_s'.getD (k_edge + 1) (0, 0)) (σ_side * (δ₀ + κ * s')) := by
        intro s' hs'
        have h0 := (hSeg_k s' hs' 0 ⟨le_rfl, zero_le_one⟩).2.2
        have h1 := (hSeg_k s' hs' 1 ⟨zero_le_one, le_rfl⟩).2.2
        dsimp only at h0 h1
        simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h0 h1
        rw [← hqs_getD s' k_seg.val hk0_q, ← hps_getD s' k_seg.val hk0_q] at h0
        rw [← hqs_getD s' (k_seg.val + 1) hk1_q, ← hps_getD s' (k_seg.val + 1) hk1_q] at h1
        cases hsel : σ_side_sel
        · obtain ⟨hd0, hd1⟩ := (hDom_end s').2 hsel
          obtain ⟨ht0, ht1⟩ := (hTgt_end s').2 hsel
          rw [hsel] at hd0 hd1 ht0 ht1
          dsimp only; rw [hd0, hd1, ht0, ht1]; exact ⟨h1, h0⟩
        · obtain ⟨hd0, hd1⟩ := (hDom_end s').1 hsel
          obtain ⟨ht0, ht1⟩ := (hTgt_end s').1 hsel
          rw [hsel] at hd0 hd1 ht0 ht1
          dsimp only; rw [hd0, hd1, ht0, ht1]; exact ⟨h0, h1⟩
      have hSeg_pt_eq : (1 - α_edge) • (nobsCapDomPoly σ_side_sel (qs_at s)).getD k_edge (0, 0) +
          α_edge • (nobsCapDomPoly σ_side_sel (qs_at s)).getD (k_edge + 1) (0, 0) = (x 0, x 1) := by
        cases hsel : σ_side_sel
        · obtain ⟨hd0, hd1⟩ := (hDom_end s).2 hsel
          rw [hsel] at hd0 hd1
          dsimp only [α_edge]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hd0, hd1, sub_sub_cancel, ← hxy_seg, add_comm]
        · obtain ⟨hd0, hd1⟩ := (hDom_end s).1 hsel
          rw [hsel] at hd0 hd1
          dsimp only [α_edge]; rw [hsel]; simp only [↓reduceIte]
          rw [hd0, hd1, hxy_seg]
      have hΘ_mk : ∀ (c_z m_z : ℝ) (p : ℝ × ℝ) (t : ℝ),
          Θ_aff c_z m_z (mkCubePt p t) = mkCubePt p (c_z + m_z * t) := by
        intro c_z m_z p t; ext i; fin_cases i <;> rfl
      by_cases hz0 : 0 ≤ x 2
      · have hx_pos : x ∈ D_pos := by
          obtain ⟨hz, hmem⟩ := (hD_lid_iff x).mp hxD
          exact ⟨⟨hz0, (abs_le.mp hz).2⟩, by rwa [hPd_pos_eq (x 2)]⟩
        rw [hEqOn_cap_pos hx_pos]
        let A_pos : R3 →ᵃ[ℝ] R3 := A_k.comp (Θ_aff s_star ε)
        have hC0 := hCorner_A s_star hs_star_Icc
        have hC1 := hCorner_A (s_star + ε)
          ⟨by linarith only [hε_pos, hε_slab_pos], by linarith only [hε_le_slab]⟩
        dsimp only at hC0 hC1
        rw [hqs_sstar, hps_sstar] at hC0
        have hAff_call := hAff_seg_pos ⟨k_edge, hk_edge_lt⟩ A_pos
          (by dsimp [A_pos]; rw [hΘ_mk, mul_zero, add_zero]; exact hC0.1)
          (by dsimp [A_pos]; rw [hk1_edge_eq, hΘ_mk, mul_zero, add_zero]; exact hC0.2)
          (by dsimp [A_pos]; rw [hPd_pos_eq 1, hPt_pos_eq 1, mul_one, hΘ_mk, mul_one,
              hC1.1]; congr 1; dsimp [z_lid0, slope_z]; ring)
          (by dsimp [A_pos]; rw [hk1_edge_eq, hPd_pos_eq 1, hPt_pos_eq 1, mul_one,
              hΘ_mk, mul_one, hC1.2]; congr 1; dsimp [z_lid0, slope_z]; ring)
          (x 2) ⟨hz0, (hxc 2 |> abs_le.mp).2⟩ α_edge hα_edge_Icc
        dsimp only at hAff_call
        rw [hk1_edge_eq, hPd_pos_eq (x 2), hSeg_pt_eq, hMk_eta x] at hAff_call
        rw [hAff_call]
        dsimp [A_pos]
        congr 1
      · have hz_lt0 : x 2 < 0 := not_le.mp hz0
        have hx2_lo := (abs_le.mp (hxc 2)).1
        have hz_neg_Icc : -(x 2) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith only [hz_lt0], by linarith only [hx2_lo]⟩
        have hx_neg : x ∈ D_neg := by
          obtain ⟨_, hmem⟩ := (hD_lid_iff x).mp hxD
          refine ⟨by change (reflectZ x) 2 ∈ Set.Icc 0 1; rw [hRefl_2]; exact hz_neg_Icc, ?_⟩
          rwa [hRefl_0, hRefl_1, hRefl_2, hPd_neg_eq (x 2)]
        rw [hCap_neg_eq hx_neg]
        let A_neg : R3 →ᵃ[ℝ] R3 := A_k.comp (Θ_aff s_star (-ε))
        have hC0 := hCorner_A s_star hs_star_Icc
        have hC1 := hCorner_A (s_star - ε)
          ⟨by linarith only [hε_le_slab], by linarith only [hε_pos, hε_slab_pos]⟩
        dsimp only at hC0 hC1
        rw [hqs_sstar, hps_sstar] at hC0
        have hs_m1 : s_star + ε * (-1 : ℝ) = s_star - ε := by ring
        have hAff_call := hAff_seg_neg ⟨k_edge, hk_edge_lt⟩ A_neg
          (by dsimp [A_neg]; rw [hΘ_mk, mul_zero, add_zero]; exact hC0.1)
          (by dsimp [A_neg]; rw [hk1_edge_eq, hΘ_mk, mul_zero, add_zero]; exact hC0.2)
          (by dsimp [A_neg]; rw [show (1 : ℝ) = -(-1 : ℝ) by ring, hPd_neg_eq (-1), hPt_neg_eq (-1), hs_m1]
              rw [show -(-1 : ℝ) = 1 by ring, hΘ_mk,
                  show s_star + -ε * 1 = s_star - ε by ring, hC1.1]
              congr 1; dsimp [z_lid0, slope_z]; ring)
          (by dsimp [A_neg]; rw [hk1_edge_eq, show (1 : ℝ) = -(-1 : ℝ) by ring, hPd_neg_eq (-1), hPt_neg_eq (-1), hs_m1]
              rw [show -(-1 : ℝ) = 1 by ring, hΘ_mk,
                  show s_star + -ε * 1 = s_star - ε by ring, hC1.2]
              congr 1; dsimp [z_lid0, slope_z]; ring)
          (-(x 2)) hz_neg_Icc α_edge hα_edge_Icc
        dsimp only at hAff_call
        rw [hk1_edge_eq, hPd_neg_eq (x 2), hSeg_pt_eq] at hAff_call
        have hrefl_eq : mkCubePt (x 0, x 1) (-(x 2)) = reflectZ x := by
          ext i; fin_cases i <;> rfl
        rw [hrefl_eq] at hAff_call
        rw [hAff_call]
        dsimp [A_neg]
        congr 1; ext i; fin_cases i <;> simp [Θ_aff, mkCubePt, BraidClosure.mkR3, reflectZ, s]
  clear hAff_seg_pos hAff_seg_neg hAff_chambers Θ_aff Θ_lin

  
  have hCross_inj : ∀ x ∈ D_lid, ∀ y ∈ W_keep,
      (y 0, y 1) ∈ nobsCollar2D σ ρ₀ →
      Ψ_cap x = Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε y) → x = y := by
    intro x hxD y hyW hy_col hEq
    obtain ⟨hz_x, _⟩ := (hD_lid_iff x).mp hxD
    obtain ⟨hxy_tgt, hz_Ψ⟩ := hΨ_cap_slice x hxD
    let s₁ := s_star + ε * x 2
    have hs₁_in : s₁ ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) := hs_in_slab hz_x
    let s₂_raw := s_star * nobsCollarCutoff σ ρ₀ (y 0) + ε * y 2
    have hy_sh_mk : nobsCollarShear3 σ ρ₀ s_star ε y = mkCubePt (y 0, y 1) s₂_raw := by
      ext i; fin_cases i <;> rfl
    have hs₂_raw_wide : s₂_raw ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab) := by
      obtain ⟨hc0, hc1⟩ := hCutoff_bounds (y 0)
      rcases abs_le.mp (hyW.1 2) with ⟨hlo, hhi⟩
      exact ⟨by dsimp [s₂_raw]; nlinarith only [hc0, hc1, hlo, hhi, hs_pos, hε_pos, hε_le_slab],
             by dsimp [s₂_raw]; nlinarith only [hc0, hc1, hlo, hhi, hs_pos, hε_pos, hε_le_slab]⟩
    have hz_match : σ_side * (Φ₂₁ (mkCubePt (y 0, y 1) s₂_raw)) 2 = δ₀ + κ * s₁ := by
      have h2 := congrArg (fun v : R3 => v 2) hEq
      rw [hy_sh_mk, hz_Ψ] at h2
      rw [← h2]; dsimp [z_lid0, slope_z, s₁]
      calc σ_side * (σ_side * (δ₀ + κ * s_star) + σ_side * κ * ε * x 2)
          = (σ_side * σ_side) * (δ₀ + κ * (s_star + ε * x 2)) := by ring
        _ = δ₀ + κ * (s_star + ε * x 2) := by rw [hσ_side_sq, one_mul]
    have hκs₁_lt : |κ * s₁| < δ₀ / 4 := by
      rw [abs_mul, hκ_abs, one_mul]
      have hs1_lo := hs₁_in.1
      have hs1_hi := hs₁_in.2
      have hs1_abs : |s₁| ≤ s_star + ε_slab :=
        abs_le.mpr ⟨by linarith only [hs1_lo, hs_pos, hε_slab_pos], hs1_hi⟩
      linarith only [hs1_abs, h4sε_slab_lt_δ0]
    rcases hyW.2 with hfar | ⟨hu0, hurho, hcut_ge⟩
    · exfalso
      have hgt := (hOuter_bounds (y 0, y 1) hy_col s₂_raw hs₂_raw_wide).2
        (by linarith only [hfar, hu_hi_le_ρ04, hρ₀.1])
      have hκ2 := (abs_lt.mp hκs₁_lt).2
      linarith only [hgt, hz_match, hκ2, hδ₀_pos]
    · let s₂ := s_star + ε * y 2
      have hs₂_eq : s₂_raw = s₂ := by
        dsimp [s₂_raw, s₂]; rw [hCutoff_in hurho, mul_one]
      rw [hs₂_eq] at hy_sh_mk hs₂_raw_wide hz_match
      have hcut_ge' : δ₀ ≤ σ_side * (Φ₂₁ (mkCubePt (y 0, y 1) s₂)) 2 - κ * s₂ := by
        unfold nobsCapCutHeight at hcut_ge
        rwa [hy_sh_mk] at hcut_ge
      by_cases hs_eq : s₁ = s₂
      · have hyD : y ∈ D_lid := by
          refine (hD_lid_char y).mpr ⟨hyW.1, Or.inr ⟨hu0, hurho, ?_⟩⟩
          unfold nobsCapCutHeight
          rw [hy_sh_mk, hz_match, hs_eq]; linarith only []
        have hSeam_y := (hSeam_eq y ⟨hyD, hyW⟩).2
        exact hInj_cap hxD hyD (hEq.trans hSeam_y.symm)
      · exfalso
        have hCross_call :=
          hCross_ps2 s₁ hs₁_in (y 0, y 1) hy_col s₂ hs₂_raw_wide hu0 hurho hcut_ge' hs_eq hz_match
        dsimp only at hCross_call
        obtain ⟨ps₂, hps₂_len, hmem_ps₂, hdisj_ps, hlt_x0, hps₂_props⟩ := hCross_call
        have hDisj_disk :=
          (hSlice_s6 s₁ hs₁_in).2.2.2.2.2.2.2 ps₂ hps₂_len hdisj_ps hlt_x0 hps₂_props
        have hxy_eq : ((Ψ_cap x) 0, (Ψ_cap x) 1) =
            ((Φ₂₁ (mkCubePt (y 0, y 1) s₂)) 0, (Φ₂₁ (mkCubePt (y 0, y 1) s₂)) 1) := by
          rw [hEq, hy_sh_mk]
        rw [hxy_eq] at hxy_tgt
        exact Set.disjoint_left.mp hDisj_disk hmem_ps₂ hxy_tgt

  
  have hKeep_z_ne0 : ∀ y ∈ W_keep, (y 0, y 1) ∈ nobsCollar2D σ ρ₀ →
      (Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε y)) 2 ≠ 0 := by
    intro y hyW hy_col hz0
    let s₂_raw := s_star * nobsCollarCutoff σ ρ₀ (y 0) + ε * y 2
    have hy_sh_mk : nobsCollarShear3 σ ρ₀ s_star ε y = mkCubePt (y 0, y 1) s₂_raw := by
      ext i; fin_cases i <;> rfl
    have hs₂_raw_wide : s₂_raw ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab) := by
      obtain ⟨hc0, hc1⟩ := hCutoff_bounds (y 0)
      rcases abs_le.mp (hyW.1 2) with ⟨hlo, hhi⟩
      exact ⟨by dsimp [s₂_raw]; nlinarith only [hc0, hc1, hlo, hhi, hs_pos, hε_pos, hε_le_slab],
             by dsimp [s₂_raw]; nlinarith only [hc0, hc1, hlo, hhi, hs_pos, hε_pos, hε_le_slab]⟩
    rcases hyW.2 with hfar | ⟨hu0, hurho, hcut_ge⟩
    · have hgt := (hOuter_bounds (y 0, y 1) hy_col s₂_raw hs₂_raw_wide).2
        (by linarith only [hfar, hu_hi_le_ρ04, hρ₀.1])
      rw [← hy_sh_mk, hz0, mul_zero] at hgt
      linarith only [hgt, hδ₀_pos]
    · unfold nobsCapCutHeight at hcut_ge
      rw [hz0, mul_zero, zero_sub] at hcut_ge
      have hκs : |κ * (s_star + ε * y 2)| < δ₀ / 4 := by
        rw [abs_mul, hκ_abs, one_mul]
        rcases abs_le.mp (hyW.1 2) with ⟨hlo, hhi⟩
        have habs : |s_star + ε * y 2| ≤ s_star + ε_slab :=
          abs_le.mpr ⟨by nlinarith only [hlo, hhi, hs_pos, hε_pos, hε_le_slab],
                      by nlinarith only [hlo, hhi, hs_pos, hε_pos, hε_le_slab]⟩
        linarith only [habs, h4sε_slab_lt_δ0]
      have hκ1 := (abs_lt.mp hκs).1
      linarith only [hcut_ge, hκ1, hδ₀_pos]
  clear hCross_ps2 hSlice_s6 hOuter_bounds

  
  have hMk0_D_iff : ∀ q : ℝ × ℝ, mkCubePt q 0 ∈ D_lid ↔ q ∈ jordanDisk2D P_dom₀ := by
    intro q
    rw [hD_lid_iff, hMk_0, hMk_1, hMk_2, abs_zero, mul_zero, add_zero, hqs_sstar]
    exact ⟨fun h => h.2, fun h => ⟨zero_le_one, h⟩⟩

  have hPerim_D : ∀ p : ℝ × ℝ,
      (mkCubePt (p.1, -1) 0 ∈ D_lid ↔ (|p.1| ≤ 1 ∧ σ * (p.1 - x_bot) ≤ 0)) ∧
      (mkCubePt (p.1, 1) 0 ∈ D_lid ↔ (|p.1| ≤ 1 ∧ σ * (p.1 - x_top) ≤ 0)) ∧
      (|p.2| ≤ 1 → (mkCubePt (-σ, p.2) 0 ∈ D_lid ∧ mkCubePt (σ, p.2) 0 ∉ D_lid)) := by
    intro p
    have hS6_dom_disk := hS6_0.2.2.2.2.1
    have hS6_dom_bdry := hS6_0.2.2.2.2.2.1
    have hbot1 := hx_bot_bounds.1
    have htop1 := hx_top_bounds.1
    have hρ02 := hρ₀.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hMk0_D_iff]
      constructor
      · intro hmem
        have hp_sq : (p.1, (-1 : ℝ)) ∈ closedSquare2 1 := (hS6_dom_disk _).mp hmem |>.1
        have hmax : max (|p.1|) (|(-1 : ℝ)|) = 1 := by
          rw [abs_neg, abs_one, max_eq_right hp_sq.1]
        have h3 := (hS6_dom_bdry _ hmem).2.mp hmax
        rw [hq0_0_eq, hq0_N_eq] at h3
        refine ⟨hp_sq.1, ?_⟩
        rcases h3 with (hseg_v | hseg_b) | hseg_t
        · rw [segment_eq_image] at hseg_v
          rcases hseg_v with ⟨α, hα, hEq⟩
          have h1 := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
          have hp1 : p.1 = -σ := by linarith only [h1]
          rw [hp1]
          have : σ * (-σ - x_bot) = -(σ * σ) - σ * (x_bot + 1 / 2) + σ / 2 := by ring
          rw [this, hσ_sq]
          rcases hσ_cases with h | h <;> linarith only [h, hbot1]
        · rw [segment_eq_image] at hseg_b
          rcases hseg_b with ⟨α, hα, hEq⟩
          have h1 := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
          have hdiff : σ * (p.1 - x_bot) = (1 - α) * (-(σ * σ) - σ * (x_bot + 1 / 2) + σ / 2) := by
            rw [← h1]; ring
          rw [hdiff, hσ_sq]
          have hneg : -(1 : ℝ) - σ * (x_bot + 1 / 2) + σ / 2 < 0 := by
            rcases hσ_cases with h | h <;> linarith only [h, hbot1]
          have hα1 := hα.1
          have hα2 := hα.2
          nlinarith only [hα1, hα2, hneg]
        · exfalso
          rw [segment_eq_image] at hseg_t
          rcases hseg_t with ⟨α, _, hEq⟩
          have h2 := congrArg Prod.snd hEq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
          linarith only [h2]
      · rintro ⟨hp1_abs, hle_bot⟩
        have hdenom_pos : 0 < σ * (x_bot - (-σ)) := by
          have : σ * (x_bot - (-σ)) = σ * σ + σ * (x_bot + 1 / 2) - σ / 2 := by ring
          rw [this, hσ_sq]
          rcases hσ_cases with h | h <;> linarith only [h, hbot1]
        have hnum_nonneg : 0 ≤ σ * (p.1 - (-σ)) := by
          have : σ * (p.1 - (-σ)) = σ * p.1 + σ * σ := by ring
          rw [this, hσ_sq]
          have habs : |σ * p.1| ≤ 1 := by rw [abs_mul, hσ_abs, one_mul]; exact hp1_abs
          have hlo := (abs_le.mp habs).1
          linarith only [hlo]
        let α := (σ * (p.1 - (-σ))) / (σ * (x_bot - (-σ)))
        have hα0 : 0 ≤ α := div_nonneg hnum_nonneg (le_of_lt hdenom_pos)
        have hα1 : α ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith only [hle_bot])
        have hseg : (p.1, (-1 : ℝ)) ∈ segment ℝ (-σ, -1) (q₀.getD 0 (0, 0)) := by
          rw [hq0_0_eq, segment_eq_image]
          refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
          have hmul : α * (σ * (x_bot - (-σ))) = σ * (p.1 - (-σ)) :=
            div_mul_cancel₀ _ (ne_of_gt hdenom_pos)
          have hmul' : σ * ((1 - α) * (-σ) + α * x_bot - p.1) = 0 := by linarith only [hmul]
          have hσ_ne : σ ≠ 0 := by rcases hσ_cases with h | h <;> linarith only [h]
          have hx_eq : (1 - α) * (-σ) + α * x_bot = p.1 := by
            have := (mul_eq_zero.mp hmul').resolve_left hσ_ne; linarith only [this]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; exact hx_eq
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have h3 : (p.1, (-1 : ℝ)) ∈ segment ℝ (-σ, -1) (-σ, 1) ∪
            segment ℝ (-σ, -1) ((qs_at s_star).getD 0 (0, 0)) ∪
            segment ℝ (-σ, 1) ((qs_at s_star).getD N (0, 0)) := by
          rw [hqs_sstar]; exact Or.inl (Or.inr hseg)
        obtain ⟨k, hk_mem, hk_seg⟩ := (hOuter3_dom_iff s_star _).mp h3
        rw [hqs_sstar] at hk_seg
        have hk_lt : k < P_dom₀.length := by
          rw [hLen_Pdom]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
          rcases hk_mem with rfl | rfl | rfl <;> omega
        exact hSeg_sub_disk P_dom₀ k hk_lt (by simpa [hLen_Pdom] using hk_seg)
    · rw [hMk0_D_iff]
      constructor
      · intro hmem
        have hp_sq : (p.1, (1 : ℝ)) ∈ closedSquare2 1 := (hS6_dom_disk _).mp hmem |>.1
        have hmax : max (|p.1|) (|(1 : ℝ)|) = 1 := by
          rw [abs_one, max_eq_right hp_sq.1]
        have h3 := (hS6_dom_bdry _ hmem).2.mp hmax
        rw [hq0_0_eq, hq0_N_eq] at h3
        refine ⟨hp_sq.1, ?_⟩
        rcases h3 with (hseg_v | hseg_b) | hseg_t
        · rw [segment_eq_image] at hseg_v
          rcases hseg_v with ⟨α, _, hEq⟩
          have h1 := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
          have hp1 : p.1 = -σ := by linarith only [h1]
          rw [hp1]
          have : σ * (-σ - x_top) = -(σ * σ) - σ * (x_top + 1 / 2) + σ / 2 := by ring
          rw [this, hσ_sq]
          rcases hσ_cases with h | h <;> linarith only [h, htop1]
        · exfalso
          rw [segment_eq_image] at hseg_b
          rcases hseg_b with ⟨α, _, hEq⟩
          have h2 := congrArg Prod.snd hEq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
          linarith only [h2]
        · rw [segment_eq_image] at hseg_t
          rcases hseg_t with ⟨α, hα, hEq⟩
          have h1 := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
          have hdiff : σ * (p.1 - x_top) = (1 - α) * (-(σ * σ) - σ * (x_top + 1 / 2) + σ / 2) := by
            rw [← h1]; ring
          rw [hdiff, hσ_sq]
          have hneg : -(1 : ℝ) - σ * (x_top + 1 / 2) + σ / 2 < 0 := by
            rcases hσ_cases with h | h <;> linarith only [h, htop1]
          have hα1 := hα.1
          have hα2 := hα.2
          nlinarith only [hα1, hα2, hneg]
      · rintro ⟨hp1_abs, hle_top⟩
        have hdenom_pos : 0 < σ * (x_top - (-σ)) := by
          have : σ * (x_top - (-σ)) = σ * σ + σ * (x_top + 1 / 2) - σ / 2 := by ring
          rw [this, hσ_sq]
          rcases hσ_cases with h | h <;> linarith only [h, htop1]
        have hnum_nonneg : 0 ≤ σ * (p.1 - (-σ)) := by
          have : σ * (p.1 - (-σ)) = σ * p.1 + σ * σ := by ring
          rw [this, hσ_sq]
          have habs : |σ * p.1| ≤ 1 := by rw [abs_mul, hσ_abs, one_mul]; exact hp1_abs
          have hlo := (abs_le.mp habs).1
          linarith only [hlo]
        let α := (σ * (p.1 - (-σ))) / (σ * (x_top - (-σ)))
        have hα0 : 0 ≤ α := div_nonneg hnum_nonneg (le_of_lt hdenom_pos)
        have hα1 : α ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith only [hle_top])
        have hseg : (p.1, (1 : ℝ)) ∈ segment ℝ (-σ, 1) (q₀.getD N (0, 0)) := by
          rw [hq0_N_eq, segment_eq_image]
          refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
          have hmul : α * (σ * (x_top - (-σ))) = σ * (p.1 - (-σ)) :=
            div_mul_cancel₀ _ (ne_of_gt hdenom_pos)
          have hmul' : σ * ((1 - α) * (-σ) + α * x_top - p.1) = 0 := by linarith only [hmul]
          have hσ_ne : σ ≠ 0 := by rcases hσ_cases with h | h <;> linarith only [h]
          have hx_eq : (1 - α) * (-σ) + α * x_top = p.1 := by
            have := (mul_eq_zero.mp hmul').resolve_left hσ_ne; linarith only [this]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; exact hx_eq
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have h3 : (p.1, (1 : ℝ)) ∈ segment ℝ (-σ, -1) (-σ, 1) ∪
            segment ℝ (-σ, -1) ((qs_at s_star).getD 0 (0, 0)) ∪
            segment ℝ (-σ, 1) ((qs_at s_star).getD N (0, 0)) := by
          rw [hqs_sstar]; exact Or.inr hseg
        obtain ⟨k, hk_mem, hk_seg⟩ := (hOuter3_dom_iff s_star _).mp h3
        rw [hqs_sstar] at hk_seg
        have hk_lt : k < P_dom₀.length := by
          rw [hLen_Pdom]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
          rcases hk_mem with rfl | rfl | rfl <;> omega
        exact hSeg_sub_disk P_dom₀ k hk_lt (by simpa [hLen_Pdom] using hk_seg)
    · intro hp2_abs
      rw [hMk0_D_iff, hMk0_D_iff]
      refine ⟨?_, ?_⟩
      · refine (hS6_dom_disk (-σ, p.2)).mpr ⟨⟨by rw [abs_neg, hσ_abs], hp2_abs⟩, Or.inl ?_⟩
        have : σ * (-σ + 1 / 2) = -(σ * σ) + σ / 2 := by ring
        rw [this, hσ_sq]
        rcases hσ_cases with h | h <;> linarith only [h]
      · intro hmem
        have hle := (hS6_dom_bdry (σ, p.2) hmem).1
        have : σ * (σ + 1 / 2) = σ * σ + σ / 2 := by ring
        rw [this, hσ_sq] at hle
        rcases hσ_cases with h | h <;> linarith only [h, hle, hρ02]
  clear hS6_0

  
  have hz_lid0_bot : (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2 = z_lid0 := by
    rw [hEnd_bot_tgt.1, hMk_2]
  have hz_lid0_top : (Φ₂₁ (mkCubePt (x_top, 1) s_star)) 2 = z_lid0 := by
    rw [hEnd_top_tgt.1, hMk_2]

  have hΨ_edge_z0 : ∀ (k : ℕ) (hk : k < P_dom₀.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      let k1 := (k + 1) % P_dom₀.length
      Ψ_cap (mkCubePt ((1 - α) • P_dom₀.getD k (0, 0) + α • P_dom₀.getD k1 (0, 0)) 0) =
        (1 - α) • mkCubePt (P_tgt₀.getD k (0, 0)) z_lid0 +
        α • mkCubePt (P_tgt₀.getD k1 (0, 0)) z_lid0 := by
    intro k hk α hα
    dsimp only
    let k1 := (k + 1) % P_dom₀.length
    have hk1 : k1 < P_dom₀.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
    let p_α := (1 - α) • P_dom₀.getD k (0, 0) + α • P_dom₀.getD k1 (0, 0)
    have hp_seg : p_α ∈ segment ℝ (P_dom₀.getD k (0, 0)) (P_dom₀.getD k1 (0, 0)) := by
      rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
    have hp_disk : p_α ∈ jordanDisk2D P_dom₀ := hSeg_sub_disk P_dom₀ k hk hp_seg
    have hx_pos : mkCubePt p_α 0 ∈ D_pos := by
      refine ⟨by rw [hMk_2]; exact ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hMk_0, hMk_1, hMk_2, hPd_pos_eq 0, mul_zero, add_zero, hqs_sstar]
      exact hp_disk
    change Ψ_cap (mkCubePt p_α 0) = _
    rw [hEqOn_cap_pos hx_pos, hBase_pos p_α hp_disk]
    have hφ_eq := hφ_bdry ⟨k, hk⟩ α hα
    rw [← hGetD_eq_getElem P_dom₀ k hk (0, 0), ← hGetD_eq_getElem P_dom₀ k1 hk1 (0, 0)] at hφ_eq
    change mkCubePt (φ p_α) z_lid0 = _
    rw [hφ_eq, hMk_smul_add, show (1 - α) * z_lid0 + α * z_lid0 = z_lid0 by ring]

  have hLid_trace :
      let z_0 := (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2
      (Φ₂₁ (mkCubePt (x_top, 1) s_star)) 2 = z_0 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        if σ_side_sel then
          Ψ_cap (mkCubePt ((1 - α) * x_top + α * (-1), 1) 0) =
            (1 - α) • Φ₂₁ (mkCubePt (x_top, 1) s_star) + α • mkCubePt (1, σ_ori) z_0 ∧
          Ψ_cap (mkCubePt (-1, (1 - α) * 1 + α * (-1)) 0) =
            (1 - α) • mkCubePt (1, σ_ori) z_0 + α • mkCubePt (1, -σ_ori) z_0 ∧
          Ψ_cap (mkCubePt ((1 - α) * (-1) + α * x_bot, -1) 0) =
            (1 - α) • mkCubePt (1, -σ_ori) z_0 + α • Φ₂₁ (mkCubePt (x_bot, -1) s_star)
        else
          Ψ_cap (mkCubePt ((1 - α) * x_bot + α * 1, -1) 0) =
            (1 - α) • Φ₂₁ (mkCubePt (x_bot, -1) s_star) + α • mkCubePt (1, -σ_ori) z_0 ∧
          Ψ_cap (mkCubePt (1, (1 - α) * (-1) + α * 1) 0) =
            (1 - α) • mkCubePt (1, -σ_ori) z_0 + α • mkCubePt (1, σ_ori) z_0 ∧
          Ψ_cap (mkCubePt ((1 - α) * 1 + α * x_top, 1) 0) =
            (1 - α) • mkCubePt (1, σ_ori) z_0 + α • Φ₂₁ (mkCubePt (x_top, 1) s_star) := by
    dsimp only
    rw [hz_lid0_bot]
    refine ⟨hz_lid0_top, ?_⟩
    intro α hα
    have hkN : N < P_dom₀.length := by rw [hLen_Pdom]; omega
    have hkN1 : N + 1 < P_dom₀.length := by rw [hLen_Pdom]; omega
    have hkN2 : N + 2 < P_dom₀.length := by rw [hLen_Pdom]; omega
    have hm1 : (N + 1) % P_dom₀.length = N + 1 := by rw [hLen_Pdom]; exact Nat.mod_eq_of_lt (by omega)
    have hm2 : (N + 2) % P_dom₀.length = N + 2 := by rw [hLen_Pdom]; exact Nat.mod_eq_of_lt (by omega)
    have hm3 : (N + 2 + 1) % P_dom₀.length = 0 := by rw [hLen_Pdom]; simp
    have hE0 := hΨ_edge_z0 N hkN α hα
    have hE1 := hΨ_edge_z0 (N + 1) hkN1 α hα
    have hE2 := hΨ_edge_z0 (N + 2) hkN2 α hα
    dsimp only at hE0 hE1 hE2
    rw [hm1] at hE0
    rw [hm2] at hE1
    rw [hm3] at hE2
    cases hsel : σ_side_sel
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have dN : P_dom₀.getD N (0, 0) = (x_bot, -1) := by
        dsimp [P_dom₀, nobsCapDomPoly]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hGetD_app_lt _ _ N _ (by simp [hq0_eq_N1]), hGetD_rev q₀ N _ hN_lt_q0,
            hq0_eq_N1, show N + 1 - 1 - N = 0 by omega, hq0_0_eq]
      have dN1 : P_dom₀.getD (N + 1) (0, 0) = (1, -1) := by
        dsimp [P_dom₀, nobsCapDomPoly]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hGetD_app_ge _ _ (N + 1) _ (by simp [hq0_eq_N1]) (by simp [hq0_eq_N1])]
        simp [hq0_eq_N1]
      have dN2 : P_dom₀.getD (N + 2) (0, 0) = (1, 1) := by
        dsimp [P_dom₀, nobsCapDomPoly]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hGetD_app_ge _ _ (N + 2) _ (by simp [hq0_eq_N1]) (by simp [hq0_eq_N1])]
        simp [hq0_eq_N1, show N + 2 - (N + 1) = 1 by omega]
      have d0 : P_dom₀.getD 0 (0, 0) = (x_top, 1) := by
        dsimp [P_dom₀, nobsCapDomPoly]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hGetD_app_lt _ _ 0 _ (by simp [h0_lt_q0]), hGetD_rev q₀ 0 _ h0_lt_q0,
            hq0_eq_N1, show N + 1 - 1 - 0 = N by omega, hq0_N_eq]
      have tN : P_tgt₀.getD N (0, 0) = p₀.getD 0 (0, 0) := by
        dsimp [P_tgt₀, nobsCapTgtPoly]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hGetD_app_lt _ _ N _ (by simp [hp0_len, hq0_eq_N1]),
            hGetD_rev p₀ N _ (by rw [hp0_len]; exact hN_lt_q0),
            hp0_len, hq0_eq_N1, show N + 1 - 1 - N = 0 by omega]
      have tN1 : P_tgt₀.getD (N + 1) (0, 0) = (1, -σ_ori) := by
        dsimp [P_tgt₀, nobsCapTgtPoly]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hGetD_app_ge _ _ (N + 1) _ (by simp [hp0_len, hq0_eq_N1]) (by simp [hp0_len, hq0_eq_N1])]
        simp [hp0_len, hq0_eq_N1]
      have tN2 : P_tgt₀.getD (N + 2) (0, 0) = (1, σ_ori) := by
        dsimp [P_tgt₀, nobsCapTgtPoly]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hGetD_app_ge _ _ (N + 2) _ (by simp [hp0_len, hq0_eq_N1]) (by simp [hp0_len, hq0_eq_N1])]
        simp [hp0_len, hq0_eq_N1, show N + 2 - (N + 1) = 1 by omega]
      have t0 : P_tgt₀.getD 0 (0, 0) = p₀.getD N (0, 0) := by
        dsimp [P_tgt₀, nobsCapTgtPoly]; rw [hsel]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hGetD_app_lt _ _ 0 _ (by simp [hp0_len, h0_lt_q0]),
            hGetD_rev p₀ 0 _ (by rw [hp0_len]; exact h0_lt_q0),
            hp0_len, hq0_eq_N1, show N + 1 - 1 - 0 = N by omega]
      rw [dN, dN1, tN, tN1, ← hEnd_bot_tgt.1] at hE0
      rw [dN1, dN2, tN1, tN2] at hE1
      rw [dN2, d0, tN2, t0, ← hEnd_top_tgt.1] at hE2
      refine ⟨?_, ?_, ?_⟩
      · convert hE0 using 3; ext <;> simp [smul_eq_mul] <;> ring
      · convert hE1 using 3; ext <;> simp [smul_eq_mul] <;> ring
      · convert hE2 using 3; ext <;> simp [smul_eq_mul] <;> ring
    · simp only [↓reduceIte]
      have dN : P_dom₀.getD N (0, 0) = (x_top, 1) := by
        dsimp [P_dom₀, nobsCapDomPoly]; rw [hsel]; simp only [↓reduceIte]
        rw [hGetD_app_lt _ _ N _ hN_lt_q0, hq0_N_eq]
      have dN1 : P_dom₀.getD (N + 1) (0, 0) = (-1, 1) := by
        dsimp [P_dom₀, nobsCapDomPoly]; rw [hsel]; simp only [↓reduceIte]
        rw [hGetD_app_ge _ _ (N + 1) _ (by omega) (by simp [hq0_eq_N1])]; simp [hq0_eq_N1]
      have dN2 : P_dom₀.getD (N + 2) (0, 0) = (-1, -1) := by
        dsimp [P_dom₀, nobsCapDomPoly]; rw [hsel]; simp only [↓reduceIte]
        rw [hGetD_app_ge _ _ (N + 2) _ (by omega) (by simp [hq0_eq_N1])]
        simp [hq0_eq_N1, show N + 2 - (N + 1) = 1 by omega]
      have d0 : P_dom₀.getD 0 (0, 0) = (x_bot, -1) := by
        dsimp [P_dom₀, nobsCapDomPoly]; rw [hsel]; simp only [↓reduceIte]
        rw [hGetD_app_lt _ _ 0 _ h0_lt_q0, hq0_0_eq]
      have tN : P_tgt₀.getD N (0, 0) = p₀.getD N (0, 0) := by
        dsimp [P_tgt₀, nobsCapTgtPoly]; rw [hsel]; simp only [↓reduceIte]
        exact hGetD_app_lt _ _ N _ (by rwa [hp0_len])
      have tN1 : P_tgt₀.getD (N + 1) (0, 0) = (1, σ_ori) := by
        dsimp [P_tgt₀, nobsCapTgtPoly]; rw [hsel]; simp only [↓reduceIte]
        rw [hGetD_app_ge _ _ (N + 1) _ (by omega) (by simp [hp0_len, hq0_eq_N1])]
        simp [hp0_len, hq0_eq_N1]
      have tN2 : P_tgt₀.getD (N + 2) (0, 0) = (1, -σ_ori) := by
        dsimp [P_tgt₀, nobsCapTgtPoly]; rw [hsel]; simp only [↓reduceIte]
        rw [hGetD_app_ge _ _ (N + 2) _ (by omega) (by simp [hp0_len, hq0_eq_N1])]
        simp [hp0_len, hq0_eq_N1, show N + 2 - (N + 1) = 1 by omega]
      have t0 : P_tgt₀.getD 0 (0, 0) = p₀.getD 0 (0, 0) := by
        dsimp [P_tgt₀, nobsCapTgtPoly]; rw [hsel]; simp only [↓reduceIte]
        exact hGetD_app_lt _ _ 0 _ (by rwa [hp0_len])
      rw [dN, dN1, tN, tN1, ← hEnd_top_tgt.1] at hE0
      rw [dN1, dN2, tN1, tN2] at hE1
      rw [dN2, d0, tN2, t0, ← hEnd_bot_tgt.1] at hE2
      refine ⟨?_, ?_, ?_⟩
      · convert hE0 using 3; ext <;> simp [smul_eq_mul] <;> ring
      · convert hE1 using 3; ext <;> simp [smul_eq_mul] <;> ring
      · convert hE2 using 3; ext <;> simp [smul_eq_mul] <;> ring

  exact ⟨s_star, ε, δ₀, x_bot, x_top, D_lid, W_keep, cells_lid, cells_keep, Ψ_cap,
    hs_pos, hε_pos, hsε_le_ε0, h2s_le_ρ0,
    hδ₀_pos, h4sε_lt_δ0, hδ0_sε_le_η,
    hx_bot_bounds.1, hx_bot_bounds.2,
    hx_top_bounds.1, hx_top_bounds.2,
    hClosed_D, hClosed_W, hUnion_DW, hDisj_int_DW,
    hPart_lid, hPart_keep,
    hD_x0_le, hDisc_in_D_diff_W,
    hPA_lid, hInj_cap, hCap_bounds, hCap_bdry_iff,
    hSeam_eq, hCross_inj, hKeep_z_ne0,
    hPerim_D, hLid_trace⟩


theorem nobs_pasted_bicollar_cell_partition : ∀ (V : CombMan3) (F_norm F_cand : R3 → (Fin V.n → ℝ))
      (σ ρ₀ s_star ε : ℝ)
      (D_lid W_keep : Set R3)
      (cells_F cells_lid cells_keep : List PolyCell3)
      (Ψ_cap : R3 → R3),
      (σ = 1 ∨ σ = -1) →
      0 < ρ₀ → 0 < s_star → 0 < ε → s_star + ε ≤ 1 →
      ContinuousOn F_cand (closedCube3 1) →
      IsPolyCellPartition (closedCube3 1) cells_F →
      (∀ H ∈ cells_F,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F_norm A (polyCellSet H)) ∧
        (∃ t ∈ V.tets, F_norm '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) →
      D_lid ∪ W_keep = closedCube3 1 →
      Disjoint (interior D_lid) (interior W_keep) →
      IsPolyCellPartition D_lid cells_lid →
      IsPolyCellPartition W_keep cells_keep →
      IsPiecewiseAffineMapOn D_lid Ψ_cap →
      Set.MapsTo Ψ_cap D_lid (closedCube3 1) →
      Set.EqOn F_cand (fun x => F_norm (Ψ_cap x)) D_lid →
      Set.EqOn F_cand (fun x => F_norm (nobsCollarShear3 σ ρ₀ s_star ε x)) W_keep →
      ∃ cells_cand : List PolyCell3,
        IsPolyCellPartition (closedCube3 1) cells_cand ∧
        ∀ H ∈ cells_cand,
          (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F_cand A (polyCellSet H)) ∧
          (∃ t ∈ V.tets, F_cand '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t)) :=
by
  classical
  intro V F_norm F_cand σ ρ₀ s_star ε D_lid W_keep cells_F _cells_lid cells_keep Ψ_cap
    _hσ hρ₀ hs_star hε hsum _hCont_cand hPart_F hAff_F
    hUnion hDisjInt _hPart_lid hPart_keep hPA_cap hMaps_cap hEq_lid hEq_keep

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab q hq
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ q.1 x + b * inner ℝ q.1 y
        ≤ a * q.2 + b * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx q hq) ha)
            (mul_le_mul_of_nonneg_left (hy q hq) hb)
      _ = (a + b) * q.2 := by ring
      _ = q.2 := by rw [hab, one_mul]

  have hIntStrictGt : ∀ (S : Set R3) (x₀ : R3) (n : R3) (c : ℝ),
      x₀ ∈ interior S → n ≠ 0 → (∀ z ∈ S, c ≤ inner ℝ n z) → c < inner ℝ n x₀ := by
    intro S x₀ n c hx₀ hn hGe
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
    let t : ℝ := δ / (2 * ‖n‖)
    have ht_pos : 0 < t := div_pos hδ (by linarith)
    let z : R3 := x₀ - t • n
    have hz_ball : z ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - x₀ = -(t • n) := by dsimp [z]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hmul : t * ‖n‖ = δ / 2 := by
        dsimp [t]
        field_simp [hn_ne]
      linarith
    have hz_S : z ∈ S := interior_subset (hBall hz_ball)
    have hcz : c ≤ inner ℝ n z := hGe z hz_S
    have hinner_z : inner ℝ n z = inner ℝ n x₀ - t * ‖n‖ ^ 2 := by
      dsimp [z]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have ht_sq_pos : 0 < t * ‖n‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hn_pos)
    linarith

  have hSepDisj : ∀ (n : R3) (c : ℝ) (S₁ S₂ : Set R3),
      n ≠ 0 →
      (∀ x ∈ S₁, inner ℝ n x ≤ c) →
      (∀ x ∈ S₂, c ≤ inner ℝ n x) →
      Disjoint (interior S₁) (interior S₂) := by
    intro n c S₁ S₂ hn hLe hGe
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle : inner ℝ n x ≤ c := hLe x (interior_subset hx₁)
    have hlt : c < inner ℝ n x := hIntStrictGt S₂ x n c hx₂ hn hGe
    linarith

  have hHalfEmptyImpSub : ∀ (H : PolyCell3) (a : R3) (c : ℝ),
      (interior (polyCellSet H)).Nonempty →
      ¬ (interior (polyCellSet ((a, c) :: H))).Nonempty →
      ∀ y ∈ polyCellSet H, c ≤ inner ℝ a y := by
    intro H a c ⟨x₀, hx₀⟩ hEmp y hy
    by_contra hnot
    have hlt : inner ℝ a y < c := not_le.mp hnot
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let d : ℝ := c - inner ℝ a y
    have hd_pos : 0 < d := by dsimp [d]; linarith
    let M : ℝ := |inner ℝ a x₀ - inner ℝ a y| + 1
    have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg (inner ℝ a x₀ - inner ℝ a y)]
    let t : ℝ := min (1 / 2) (d / (2 * M))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hd_pos (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ d / (2 * M) := min_le_right _ _
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    let x_t : R3 := (1 - t) • y + t • x₀
    have hxt_lt : inner ℝ a x_t < c := by
      have hEq : inner ℝ a x_t = inner ℝ a y + t * (inner ℝ a x₀ - inner ℝ a y) := by
        dsimp [x_t]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        ring
      have hdiff_lt : inner ℝ a x₀ - inner ℝ a y < M := by
        dsimp [M]
        linarith [le_abs_self (inner ℝ a x₀ - inner ℝ a y)]
      have htm_lt : t * (inner ℝ a x₀ - inner ℝ a y) < t * M :=
        mul_lt_mul_of_pos_left hdiff_lt ht_pos
      have htm_le : t * M ≤ d / 2 := by
        have h1 : t * (2 * M) ≤ d := (le_div_iff₀ (by linarith)).mp ht_le_div
        linarith
      dsimp [d] at htm_le
      linarith
    let U : Set R3 := Metric.ball x_t (t * δ) ∩ {w : R3 | inner ℝ a w < c}
    have hOpen_U : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
    have hxt_U : x_t ∈ U := ⟨Metric.mem_ball_self (mul_pos ht_pos hδ), hxt_lt⟩
    have hSub_U : U ⊆ polyCellSet ((a, c) :: H) := by
      intro w ⟨hw_ball, hw_lt⟩
      let z : R3 := x₀ + t⁻¹ • (w - x_t)
      have hz_ball : z ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hw_ball ⊢
        have hsub : z - x₀ = t⁻¹ • (w - x_t) := by dsimp [z]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
        have h1 : t⁻¹ * ‖w - x_t‖ < t⁻¹ * (t * δ) :=
          mul_lt_mul_of_pos_left hw_ball (inv_pos.mpr ht_pos)
        rw [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at h1
        exact h1
      have hz_H : z ∈ polyCellSet H := interior_subset (hBall hz_ball)
      have hw_comb : (1 - t) • y + t • z = w := by
        dsimp [z, x_t]
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
        abel
      have hw_H : w ∈ polyCellSet H := by
        rw [← hw_comb]
        exact hCellConvex H hy hz_H (by linarith) (le_of_lt ht_pos) (by ring)
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_tl
      · exact le_of_lt hw_lt
      · exact hw_H q hq_tl
    exact hEmp ⟨x_t, interior_maximal hSub_U hOpen_U hxt_U⟩

  let DisjInt : PolyCell3 → PolyCell3 → Prop :=
    fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))

  have hPairwiseIffFin : ∀ L : List PolyCell3,
      L.Pairwise DisjInt ↔
        ∀ i j : Fin L.length, i ≠ j → DisjInt (L[i.val]'i.isLt) (L[j.val]'j.isLt) := by
    intro L
    rw [List.pairwise_iff_getElem]
    constructor
    · intro hPW i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact hPW i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · exact (hPW j.val i.val j.isLt i.isLt hgt).symm
    · intro hFin i j hi hj hij
      exact hFin ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hij (Fin.mk.inj h))

  have hPairwiseFlatMap : ∀ (L : List PolyCell3) (f : PolyCell3 → List PolyCell3),
      L.Pairwise DisjInt →
      (∀ H ∈ L, (f H).Pairwise DisjInt ∧ ∀ Q ∈ f H, polyCellSet Q ⊆ polyCellSet H) →
      (L.flatMap f).Pairwise DisjInt := by
    intro L f hPW hf
    induction L with
    | nil => simp
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      rw [List.pairwise_cons] at hPW
      have hhd := hf hd List.mem_cons_self
      refine ⟨hhd.1, ih hPW.2 (fun H hH => hf H (List.mem_cons_of_mem _ hH)), ?_⟩
      intro Q₁ hQ₁ Q₂ hQ₂
      rcases List.mem_flatMap.mp hQ₂ with ⟨H₂, hH₂, hQ₂_mem⟩
      exact (hPW.1 H₂ hH₂).mono
        (interior_mono (hhd.2 Q₁ hQ₁))
        (interior_mono ((hf H₂ (List.mem_cons_of_mem _ hH₂)).2 Q₂ hQ₂_mem))

  let splitCellByPlane : R3 × ℝ → PolyCell3 → List PolyCell3 := fun p H =>
    if p.1 = 0 then [H]
    else if (interior (polyCellSet ((p.1, p.2) :: H))).Nonempty then
      if (interior (polyCellSet ((-p.1, -p.2) :: H))).Nonempty then
        [(p.1, p.2) :: H, (-p.1, -p.2) :: H]
      else
        [(p.1, p.2) :: H]
    else
      [(-p.1, -p.2) :: H]

  have hConsSub : ∀ (r : R3 × ℝ) (H : PolyCell3), polyCellSet (r :: H) ⊆ polyCellSet H :=
    fun _ _ _ hx q hq => hx q (List.mem_cons_of_mem _ hq)

  have hSplitCellProps : ∀ (p : R3 × ℝ) (H : PolyCell3),
      (interior (polyCellSet H)).Nonempty →
      (∀ Q ∈ splitCellByPlane p H, (interior (polyCellSet Q)).Nonempty) ∧
      (∀ Q ∈ splitCellByPlane p H, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ splitCellByPlane p H,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) ∧
      (splitCellByPlane p H).Pairwise DisjInt ∧
      polyCellSet H = {x : R3 | ∃ Q ∈ splitCellByPlane p H, x ∈ polyCellSet Q} := by
    intro p H hIntH
    by_cases hp0 : p.1 = 0
    · dsimp only [splitCellByPlane]
      simp only [hp0, ↓reduceIte]
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
      · intro Q hQ
        rcases List.mem_singleton.mp hQ with rfl
        exact hIntH
      · intro Q hQ
        rcases List.mem_singleton.mp hQ with rfl
        exact Set.Subset.rfl
      · intro Q hQ
        rcases List.mem_singleton.mp hQ with rfl
        rcases le_total (0 : ℝ) p.2 with h0 | h0
        · exact Or.inl (fun x _ => by rw [inner_zero_left]; exact h0)
        · exact Or.inr (fun x _ => by rw [inner_zero_left]; exact h0)
      · ext x
        simp
    · by_cases hne_le : (interior (polyCellSet ((p.1, p.2) :: H))).Nonempty
      · by_cases hne_ge : (interior (polyCellSet ((-p.1, -p.2) :: H))).Nonempty
        · dsimp only [splitCellByPlane]
          simp only [hp0, hne_le, hne_ge, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro Q hQ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl
            · exact hne_le
            · exact hne_ge
          · intro Q hQ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl <;> exact hConsSub _ H
          · intro Q hQ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl
            · exact Or.inl (fun x hx => hx (p.1, p.2) List.mem_cons_self)
            · refine Or.inr (fun x hx => ?_)
              have h := hx (-p.1, -p.2) List.mem_cons_self
              dsimp only at h
              rw [inner_neg_left] at h
              linarith
          · rw [List.pairwise_cons]
            refine ⟨?_, List.pairwise_singleton _ _⟩
            intro Q hQ
            rcases List.mem_singleton.mp hQ with rfl
            refine hSepDisj p.1 p.2 _ _ hp0
              (fun x hx => hx (p.1, p.2) List.mem_cons_self) (fun x hx => ?_)
            have h := hx (-p.1, -p.2) List.mem_cons_self
            dsimp only at h
            rw [inner_neg_left] at h
            linarith
          · ext x
            simp only [Set.mem_ofPred_eq]
            constructor
            · intro hx
              rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
              · refine ⟨(p.1, p.2) :: H, by simp, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq_tl
                · exact hle
                · exact hx q hq_tl
              · refine ⟨(-p.1, -p.2) :: H, by simp, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq_tl
                · dsimp only
                  rw [inner_neg_left]
                  linarith
                · exact hx q hq_tl
            · rintro ⟨Q, hQ, hx⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
              rcases hQ with rfl | rfl <;> exact hConsSub _ H hx
        · dsimp only [splitCellByPlane]
          simp only [hp0, hne_le, hne_ge, ↓reduceIte]
          have hAllLe : ∀ y ∈ polyCellSet H, inner ℝ p.1 y ≤ p.2 := by
            intro y hy
            have h := hHalfEmptyImpSub H (-p.1) (-p.2) hIntH hne_ge y hy
            rw [inner_neg_left] at h
            linarith
          have hSetEq : polyCellSet ((p.1, p.2) :: H) = polyCellSet H := by
            refine Set.Subset.antisymm (hConsSub _ H) (fun y hy q hq => ?_)
            rcases List.mem_cons.mp hq with rfl | hq_tl
            · exact hAllLe y hy
            · exact hy q hq_tl
          refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
          · intro Q hQ
            rcases List.mem_singleton.mp hQ with rfl
            exact hne_le
          · intro Q hQ
            rcases List.mem_singleton.mp hQ with rfl
            exact hConsSub _ H
          · intro Q hQ
            rcases List.mem_singleton.mp hQ with rfl
            exact Or.inl (fun x hx => hx (p.1, p.2) List.mem_cons_self)
          · ext x
            simp [hSetEq]
      · dsimp only [splitCellByPlane]
        simp only [hp0, hne_le, ↓reduceIte]
        have hAllGe : ∀ y ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 y :=
          hHalfEmptyImpSub H p.1 p.2 hIntH hne_le
        have hSetEq : polyCellSet ((-p.1, -p.2) :: H) = polyCellSet H := by
          refine Set.Subset.antisymm (hConsSub _ H) (fun y hy q hq => ?_)
          rcases List.mem_cons.mp hq with rfl | hq_tl
          · dsimp only
            rw [inner_neg_left]
            linarith [hAllGe y hy]
          · exact hy q hq_tl
        refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
        · intro Q hQ
          rcases List.mem_singleton.mp hQ with rfl
          rwa [hSetEq]
        · intro Q hQ
          rcases List.mem_singleton.mp hQ with rfl
          exact hConsSub _ H
        · intro Q hQ
          rcases List.mem_singleton.mp hQ with rfl
          refine Or.inr (fun x hx => ?_)
          have h := hx (-p.1, -p.2) List.mem_cons_self
          dsimp only at h
          rw [inner_neg_left] at h
          linarith
        · ext x
          simp [hSetEq]

  have hFlatSplit : ∀ (p : R3 × ℝ) (L : List PolyCell3),
      (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
      L.Pairwise DisjInt →
      let L₁ := L.flatMap (splitCellByPlane p)
      (∀ Q ∈ L₁, (interior (polyCellSet Q)).Nonempty) ∧
      (∀ Q ∈ L₁, ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ L₁,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) ∧
      L₁.Pairwise DisjInt ∧
      {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = {x : R3 | ∃ Q ∈ L₁, x ∈ polyCellSet Q} := by
    intro p L hNe hPW
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQH⟩
      exact (hSplitCellProps p H (hNe H hH)).1 Q hQH
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQH⟩
      exact ⟨H, hH, (hSplitCellProps p H (hNe H hH)).2.1 Q hQH⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQH⟩
      exact (hSplitCellProps p H (hNe H hH)).2.2.1 Q hQH
    · refine hPairwiseFlatMap L (splitCellByPlane p) hPW (fun H hH => ?_)
      have hsp := hSplitCellProps p H (hNe H hH)
      exact ⟨hsp.2.2.2.1, hsp.2.1⟩
    · ext x
      simp only [Set.mem_ofPred_eq, List.mem_flatMap]
      constructor
      · rintro ⟨H, hH, hxH⟩
        have hEq := (hSplitCellProps p H (hNe H hH)).2.2.2.2
        rw [hEq] at hxH
        rcases hxH with ⟨Q, hQH, hxQ⟩
        exact ⟨Q, ⟨H, hH, hQH⟩, hxQ⟩
      · rintro ⟨Q, ⟨H, hH, hQH⟩, hxQ⟩
        exact ⟨H, hH, (hSplitCellProps p H (hNe H hH)).2.1 Q hQH hxQ⟩

  let refineCellsByPlanes : List (R3 × ℝ) → List PolyCell3 → List PolyCell3 :=
    fun ps L => ps.foldl (fun acc p => acc.flatMap (splitCellByPlane p)) L

  have hRefineByPlanes : ∀ (ps : List (R3 × ℝ)) (L : List PolyCell3),
      (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
      L.Pairwise DisjInt →
      let L' := refineCellsByPlanes ps L
      (∀ Q ∈ L', (interior (polyCellSet Q)).Nonempty) ∧
      (∀ Q ∈ L', ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ L', ∀ p ∈ ps,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) ∧
      L'.Pairwise DisjInt ∧
      {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = {x : R3 | ∃ Q ∈ L', x ∈ polyCellSet Q} := by
    intro ps
    induction ps with
    | nil =>
      intro L hNe hPW
      dsimp only [refineCellsByPlanes, List.foldl_nil]
      refine ⟨hNe, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩, ?_, hPW, rfl⟩
      intro _ _ p hp
      cases hp
    | cons p rest ih =>
      intro L hNe hPW
      dsimp only [refineCellsByPlanes, List.foldl_cons]
      obtain ⟨hNe₁, hSub₁, hSide₁, hPW₁, hCov₁⟩ := hFlatSplit p L hNe hPW
      obtain ⟨hNe', hSub', hSide', hPW', hCov'⟩ := ih (L.flatMap (splitCellByPlane p)) hNe₁ hPW₁
      refine ⟨hNe', ?_, ?_, hPW', hCov₁.trans hCov'⟩
      · intro Q hQ
        obtain ⟨H₁, hH₁, hsubQ⟩ := hSub' Q hQ
        obtain ⟨H, hH, hsubH₁⟩ := hSub₁ H₁ hH₁
        exact ⟨H, hH, hsubQ.trans hsubH₁⟩
      · intro Q hQ q hq
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · obtain ⟨H₁, hH₁, hsubQ⟩ := hSub' Q hQ
          rcases hSide₁ H₁ hH₁ with hle | hge
          · exact Or.inl (fun x hx => hle x (hsubQ hx))
          · exact Or.inr (fun x hx => hge x (hsubQ hx))
        · exact hSide' Q hQ q hq_rest

  have hShear_maps : Set.MapsTo (nobsCollarShear3 σ ρ₀ s_star ε) W_keep (closedCube3 1) := by
    intro x hxW i
    have hx_cube : x ∈ closedCube3 1 := hUnion ▸ Or.inr hxW
    have hc0 : 0 ≤ nobsCollarCutoff σ ρ₀ (x 0) := le_max_left 0 _
    have hc1 : nobsCollarCutoff σ ρ₀ (x 0) ≤ 1 := max_le (by norm_num) (min_le_left 1 _)
    fin_cases i
    · change |x 0| ≤ 1
      exact hx_cube 0
    · change |x 1| ≤ 1
      exact hx_cube 1
    · change |s_star * nobsCollarCutoff σ ρ₀ (x 0) + ε * x 2| ≤ 1
      have h1 : |s_star * nobsCollarCutoff σ ρ₀ (x 0)| ≤ s_star := by
        rw [abs_of_nonneg (mul_nonneg (le_of_lt hs_star) hc0)]
        nlinarith
      have h2 : |ε * x 2| ≤ ε := by
        rw [abs_mul, abs_of_pos hε]
        have hx2 : |x 2| ≤ 1 := hx_cube 2
        nlinarith [abs_nonneg (x 2)]
      exact le_trans (abs_add_le _ _) (by linarith)

  let mkShearLin : ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun a b => {
    toFun := fun x => BraidClosure.mkR3 (x 0) (x 1) (a * x 0 + b * x 2)
    map_add' := fun x y => by
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
      ring
    map_smul' := fun r x => by
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
      ring
  }
  let mkShearAff : ℝ → ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun a b c =>
    (mkShearLin a b).toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 0 c)

  have hShearAff_eval : ∀ (a b c : ℝ) (x : R3),
      mkShearAff a b c x = BraidClosure.mkR3 (x 0) (x 1) (a * x 0 + b * x 2 + c) := by
    intro a b c x
    ext i
    fin_cases i <;> simp [mkShearAff, mkShearLin, BraidClosure.mkR3]

  let n_x : R3 := BraidClosure.mkR3 σ 0 0
  let p_mid : R3 × ℝ := (n_x, (ρ₀ - σ) / 2)
  let p_out : R3 × ℝ := (n_x, ρ₀ - σ / 2)

  have hInner_nx : ∀ x : R3, inner ℝ n_x x = σ * x 0 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [n_x, BraidClosure.mkR3]
    ring

  have hρ2 : 0 < ρ₀ / 2 := by linarith
  have hρ_ne : ρ₀ ≠ 0 := ne_of_gt hρ₀

  have hShearRegime1 : ∀ x : R3, inner ℝ p_mid.1 x ≤ p_mid.2 →
      nobsCollarShear3 σ ρ₀ s_star ε x = mkShearAff 0 ε s_star x := by
    intro x hle
    dsimp only [p_mid] at hle
    rw [hInner_nx] at hle
    have hshift : σ * (x 0 + 1 / 2) ≤ ρ₀ / 2 := by linarith
    have hdiv : (σ * (x 0 + 1 / 2)) / (ρ₀ / 2) ≤ 1 := (div_le_one hρ2).mpr hshift
    have hcut : nobsCollarCutoff σ ρ₀ (x 0) = 1 := by
      unfold nobsCollarCutoff
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    rw [hShearAff_eval, nobsCollarShear3, hcut]
    congr 1
    ring

  have hShearRegime2 : ∀ x : R3, p_mid.2 ≤ inner ℝ p_mid.1 x → inner ℝ p_out.1 x ≤ p_out.2 →
      nobsCollarShear3 σ ρ₀ s_star ε x =
        mkShearAff (-(2 * s_star * σ / ρ₀)) ε (s_star * (2 - σ / ρ₀)) x := by
    intro x hge hle
    dsimp only [p_mid, p_out] at hge hle
    rw [hInner_nx] at hge hle
    have hlo : ρ₀ / 2 ≤ σ * (x 0 + 1 / 2) := by linarith
    have hhi : σ * (x 0 + 1 / 2) ≤ ρ₀ := by linarith
    have hdiv_ge : 1 ≤ (σ * (x 0 + 1 / 2)) / (ρ₀ / 2) := (one_le_div hρ2).mpr hlo
    have hdiv_le : (σ * (x 0 + 1 / 2)) / (ρ₀ / 2) ≤ 2 := (div_le_iff₀ hρ2).mpr (by linarith)
    have hcut : nobsCollarCutoff σ ρ₀ (x 0) = 2 - (σ * (x 0 + 1 / 2)) / (ρ₀ / 2) := by
      unfold nobsCollarCutoff
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hShearAff_eval, nobsCollarShear3, hcut]
    congr 1
    field_simp [hρ_ne]
    ring

  have hShearRegime3 : ∀ x : R3, p_out.2 ≤ inner ℝ p_out.1 x →
      nobsCollarShear3 σ ρ₀ s_star ε x = mkShearAff 0 ε 0 x := by
    intro x hge
    dsimp only [p_out] at hge
    rw [hInner_nx] at hge
    have hshift : ρ₀ ≤ σ * (x 0 + 1 / 2) := by linarith
    have hdiv : 2 ≤ (σ * (x 0 + 1 / 2)) / (ρ₀ / 2) := (le_div_iff₀ hρ2).mpr (by linarith)
    have hmin_le : min 1 (2 - (σ * (x 0 + 1 / 2)) / (ρ₀ / 2)) ≤ 0 :=
      le_trans (min_le_right 1 _) (by linarith)
    have hcut : nobsCollarCutoff σ ρ₀ (x 0) = 0 := by
      unfold nobsCollarCutoff
      exact max_eq_left hmin_le
    rw [hShearAff_eval, nobsCollarShear3, hcut]
    congr 1
    ring

  let cells_keep_sh : List PolyCell3 := refineCellsByPlanes [p_mid, p_out] cells_keep
  obtain ⟨hNe_sh, _hSub_sh, hSide_sh, hPW_sh, hCov_sh⟩ :=
    hRefineByPlanes [p_mid, p_out] cells_keep hPart_keep.1
      ((hPairwiseIffFin cells_keep).mpr hPart_keep.2.1)
  have hPart_keep_sh : IsPolyCellPartition W_keep cells_keep_sh :=
    ⟨hNe_sh, (hPairwiseIffFin cells_keep_sh).mp hPW_sh, hPart_keep.2.2.trans hCov_sh⟩
  have hAff_keep_sh : ∀ Q ∈ cells_keep_sh,
      ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn (nobsCollarShear3 σ ρ₀ s_star ε) B (polyCellSet Q) := by
    intro Q hQ
    rcases hSide_sh Q hQ p_mid (by simp) with hmid_le | hmid_ge
    · exact ⟨mkShearAff 0 ε s_star, fun x hx => hShearRegime1 x (hmid_le x hx)⟩
    · rcases hSide_sh Q hQ p_out (by simp) with hout_le | hout_ge
      · exact ⟨mkShearAff (-(2 * s_star * σ / ρ₀)) ε (s_star * (2 - σ / ρ₀)),
          fun x hx => hShearRegime2 x (hmid_ge x hx) (hout_le x hx)⟩
      · exact ⟨mkShearAff 0 ε 0, fun x hx => hShearRegime3 x (hout_ge x hx)⟩

  let pullPlane : (R3 →ᵃ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ) :=
    fun B p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0))

  have hPullPlane_iff : ∀ (B : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
      inner ℝ (pullPlane B p).1 x ≤ (pullPlane B p).2 ↔ inner ℝ p.1 (B x) ≤ p.2 := by
    intro B p x
    have hBx : B x = B.linear x + B 0 := by simpa using B.map_vadd (0 : R3) x
    dsimp only [pullPlane]
    rw [LinearMap.adjoint_inner_left, hBx, inner_add_right]
    constructor <;> intro h <;> linarith

  have hRefineMapOn : ∀ (X : Set R3) (Φ : R3 → R3) (cells_X : List PolyCell3),
      IsPolyCellPartition X cells_X →
      (∀ H ∈ cells_X, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ B (polyCellSet H)) →
      Set.MapsTo Φ X (closedCube3 1) →
      Set.EqOn F_cand (fun x => F_norm (Φ x)) X →
      ∃ cells_X' : List PolyCell3,
        IsPolyCellPartition X cells_X' ∧
        ∀ Q ∈ cells_X',
          (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F_cand A (polyCellSet Q)) ∧
          (∃ t ∈ V.tets, F_cand '' (polyCellSet Q) ⊆ simplexCarrier V.n (tetFinset t)) := by
    intro X Φ cells_X hPart_X hAff_Φ hMaps_Φ hEq_cand
    let B_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if h : H ∈ cells_X then Classical.choose (hAff_Φ H h)
      else (0 : R3 →ₗ[ℝ] R3).toAffineMap
    let subCells : PolyCell3 → List PolyCell3 := fun H =>
      refineCellsByPlanes (cells_F.flatten.map (pullPlane (B_of H))) [H]
    let cells_X' : List PolyCell3 := cells_X.flatMap subCells
    have hSubProps : ∀ H ∈ cells_X,
        (∀ Q ∈ subCells H, (interior (polyCellSet Q)).Nonempty) ∧
        (∀ Q ∈ subCells H, polyCellSet Q ⊆ polyCellSet H) ∧
        (∀ Q ∈ subCells H, ∀ q ∈ cells_F.flatten.map (pullPlane (B_of H)),
          (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x)) ∧
        (subCells H).Pairwise DisjInt ∧
        polyCellSet H = {x : R3 | ∃ Q ∈ subCells H, x ∈ polyCellSet Q} := by
      intro H hH
      have hRef := hRefineByPlanes (cells_F.flatten.map (pullPlane (B_of H))) [H]
        (fun H' hH' => by
          have hEq : H' = H := List.mem_singleton.mp hH'
          rw [hEq]
          exact hPart_X.1 H hH)
        (List.pairwise_singleton _ H)
      refine ⟨hRef.1, ?_, hRef.2.2.1, hRef.2.2.2.1, ?_⟩
      · intro Q hQ
        obtain ⟨H', hH', hsub⟩ := hRef.2.1 Q hQ
        have hEq : H' = H := List.mem_singleton.mp hH'
        rwa [hEq] at hsub
      · ext x
        have hEq := hRef.2.2.2.2
        have hL : x ∈ polyCellSet H ↔ x ∈ {z : R3 | ∃ H' ∈ ([H] : List PolyCell3), z ∈ polyCellSet H'} := by
          simp
        exact hL.trans (Set.ext_iff.mp hEq x)
    have hPW_X' : cells_X'.Pairwise DisjInt :=
      hPairwiseFlatMap cells_X subCells ((hPairwiseIffFin cells_X).mpr hPart_X.2.1)
        (fun H hH => ⟨(hSubProps H hH).2.2.2.1, (hSubProps H hH).2.1⟩)
    have hPart_X' : IsPolyCellPartition X cells_X' := by
      refine ⟨?_, (hPairwiseIffFin cells_X').mp hPW_X', ?_⟩
      · intro Q hQ
        rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQ_sub⟩
        exact (hSubProps H hH).1 Q hQ_sub
      · rw [hPart_X.2.2]
        ext x
        simp only [cells_X', Set.mem_ofPred_eq, List.mem_flatMap]
        constructor
        · rintro ⟨H, hH, hxH⟩
          rw [(hSubProps H hH).2.2.2.2] at hxH
          rcases hxH with ⟨Q, hQ_sub, hxQ⟩
          exact ⟨Q, ⟨H, hH, hQ_sub⟩, hxQ⟩
        · rintro ⟨Q, ⟨H, hH, hQ_sub⟩, hxQ⟩
          exact ⟨H, hH, (hSubProps H hH).2.1 Q hQ_sub hxQ⟩
    refine ⟨cells_X', hPart_X', ?_⟩
    intro Q hQ
    rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQ_sub⟩
    obtain ⟨hNe_sub, hSub_QH, hSide_sub, _, _⟩ := hSubProps H hH
    have hB_eq : B_of H = Classical.choose (hAff_Φ H hH) := by
      dsimp only [B_of]
      simp only [hH, ↓reduceDIte]
    have hEq_B : Set.EqOn Φ (B_of H) (polyCellSet H) := by
      rw [hB_eq]
      exact Classical.choose_spec (hAff_Φ H hH)
    have hH_sub_X : polyCellSet H ⊆ X := by
      intro x hx
      rw [hPart_X.2.2]
      exact ⟨H, hH, hx⟩
    obtain ⟨x₀, hx₀_int⟩ := hNe_sub Q hQ_sub
    have hx₀_Q : x₀ ∈ polyCellSet Q := interior_subset hx₀_int
    have hx₀_H : x₀ ∈ polyCellSet H := hSub_QH Q hQ_sub hx₀_Q
    have hx₀_X : x₀ ∈ X := hH_sub_X hx₀_H
    have hBx₀_cube : B_of H x₀ ∈ closedCube3 1 := by
      rw [← hEq_B hx₀_H]
      exact hMaps_Φ hx₀_X
    rw [hPart_F.2.2] at hBx₀_cube
    rcases hBx₀_cube with ⟨K₀, hK₀, hBx₀_K₀⟩
    have hQ_into_K₀ : ∀ x ∈ polyCellSet Q, B_of H x ∈ polyCellSet K₀ := by
      intro x hxQ p hp
      let q : R3 × ℝ := pullPlane (B_of H) p
      have hq_mem : q ∈ cells_F.flatten.map (pullPlane (B_of H)) :=
        List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨K₀, hK₀, hp⟩, rfl⟩
      have hq_x₀ : inner ℝ q.1 x₀ ≤ q.2 :=
        (hPullPlane_iff (B_of H) p x₀).mpr (hBx₀_K₀ p hp)
      have hq_x : inner ℝ q.1 x ≤ q.2 := by
        rcases hSide_sub Q hQ_sub q hq_mem with hle | hge
        · exact hle x hxQ
        · by_cases hq0 : q.1 = 0
          · rw [hq0, inner_zero_left] at hq_x₀ ⊢
            exact hq_x₀
          · exfalso
            have hgt : q.2 < inner ℝ q.1 x₀ :=
              hIntStrictGt (polyCellSet Q) x₀ q.1 q.2 hx₀_int hq0 hge
            linarith
      exact (hPullPlane_iff (B_of H) p x).mp hq_x
    obtain ⟨⟨A_F, hEq_AF⟩, ⟨t, ht_mem, hSub_tet⟩⟩ := hAff_F K₀ hK₀
    have hEq_Fcand_Q : ∀ x ∈ polyCellSet Q, F_cand x = F_norm (B_of H x) := by
      intro x hxQ
      have hxH : x ∈ polyCellSet H := hSub_QH Q hQ_sub hxQ
      exact (hEq_cand (hH_sub_X hxH)).trans (congrArg F_norm (hEq_B hxH))
    refine ⟨⟨A_F.comp (B_of H), ?_⟩, ⟨t, ht_mem, ?_⟩⟩
    · intro x hxQ
      rw [hEq_Fcand_Q x hxQ, hEq_AF (hQ_into_K₀ x hxQ), AffineMap.comp_apply]
    · rintro w ⟨x, hxQ, rfl⟩
      rw [hEq_Fcand_Q x hxQ]
      exact hSub_tet (Set.mem_image_of_mem _ (hQ_into_K₀ x hxQ))

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisj
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx
      rw [hP₁.2.2]
      exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx
      rw [hP₂.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, (hPairwiseIffFin (L₁ ++ L₂)).mp ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · rw [List.pairwise_append]
      refine ⟨(hPairwiseIffFin L₁).mpr hP₁.2.1, (hPairwiseIffFin L₂).mpr hP₂.2.1, ?_⟩
      intro H₁ hH₁ H₂ hH₂
      exact hDisj.mono (interior_mono (hSub₁ H₁ hH₁)) (interior_mono (hSub₂ H₂ hH₂))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  obtain ⟨_hCont_cap, cells_cap, hPart_cap, hAff_cap⟩ := hPA_cap
  obtain ⟨cells_lid', hPart_lid', hProps_lid'⟩ :=
    hRefineMapOn D_lid Ψ_cap cells_cap hPart_cap hAff_cap hMaps_cap hEq_lid
  obtain ⟨cells_keep', hPart_keep', hProps_keep'⟩ :=
    hRefineMapOn W_keep (nobsCollarShear3 σ ρ₀ s_star ε) cells_keep_sh
      hPart_keep_sh hAff_keep_sh hShear_maps hEq_keep

  refine ⟨cells_lid' ++ cells_keep', ?_, ?_⟩
  · rw [← hUnion]
    exact hAppendPart hPart_lid' hPart_keep' hDisjInt
  · intro H hH
    rcases List.mem_append.mp hH with hL | hR
    · exact hProps_lid' H hL
    · exact hProps_keep' H hR


theorem planar_subdivided_polygon_pl_homeo : PlanarSubdivPolyHomeoProp :=
by
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hAntisymm := hWind.1
  have hTriWind := hWind.2.2.2.2.1
  refine ⟨hWind, ?_⟩
  intro Q hPos
  obtain ⟨hSimple, i₀, hLex, hDetPos⟩ := hPos
  obtain ⟨ε, tris, hPT, hParaImp⟩ :=
    meisters_polygon_triangulation_and_parabola_homeo hWind Q hSimple

  
  have hSegAvoid : ∀ b p q : ℝ × ℝ, LexLt2D p b → LexLt2D q b →
      ∀ᶠ x in nhds b, x ∉ segment ℝ p q := by
    intro b p q hp hq
    have hb_not : b ∉ segment ℝ p q := by
      rw [segment_eq_image]
      rintro ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
      have hx1 : (1 - θ) * p.1 + θ * q.1 = b.1 := by
        simpa [Prod.fst_add, Prod.fst_smul, smul_eq_mul] using congr_arg Prod.fst hθeq
      have hx2 : (1 - θ) * p.2 + θ * q.2 = b.2 := by
        simpa [Prod.snd_add, Prod.snd_smul, smul_eq_mul] using congr_arg Prod.snd hθeq
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · rcases hp with hp1 | ⟨hp1, hp2⟩ <;> linarith
      · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
        · rcases hq with hq1 | ⟨hq1, hq2⟩ <;> linarith
        · rcases hp with hp1 | ⟨hp1, hp2⟩ <;> rcases hq with hq1 | ⟨hq1, hq2⟩
          · have hpos1 : 0 < (1 - θ) * (b.1 - p.1) := mul_pos (by linarith) (by linarith)
            have hpos2 : 0 < θ * (b.1 - q.1) := mul_pos hθ_pos (by linarith)
            linarith
          · have hpos1 : 0 < (1 - θ) * (b.1 - p.1) := mul_pos (by linarith) (by linarith)
            have h0 : θ * (b.1 - q.1) = 0 := by rw [hq1]; ring
            linarith
          · have h0 : (1 - θ) * (b.1 - p.1) = 0 := by rw [hp1]; ring
            have hpos2 : 0 < θ * (b.1 - q.1) := mul_pos hθ_pos (by linarith)
            linarith
          · have hpos1 : 0 < (1 - θ) * (b.2 - p.2) := mul_pos (by linarith) (by linarith)
            have hpos2 : 0 < θ * (b.2 - q.2) := mul_pos hθ_pos (by linarith)
            linarith
    have hContSeg : Continuous (fun θ : ℝ => (1 - θ) • p + θ • q) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hClosedSeg : IsClosed (segment ℝ p q) := by
      rw [segment_eq_image]
      exact (isCompact_Icc.image hContSeg).isClosed
    exact hClosedSeg.compl_mem_nhds hb_not

  have hZeroOrd : ∀ b p q : ℝ × ℝ, LexLt2D p b → LexLt2D q b → p.2 ≤ q.2 →
      ∀ᶠ x in nhds b, edgeCrossInt p q x = 0 := by
    intro b p q hp hq hpq
    by_cases hqb : q.2 < b.2
    · have hMem : {x : ℝ × ℝ | q.2 < x.2} ∈ nhds b :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds hqb
      refine Filter.Eventually.mono hMem ?_
      intro x hx
      have hx_gt : q.2 < x.2 := hx
      have h1 : ¬ (p.2 ≤ x.2 ∧ x.2 < q.2) := fun h => by linarith [h.2]
      have h2 : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.1, h.2]
      simp only [edgeCrossInt, h1, h2, ↓reduceIte]
    · by_cases hbp : b.2 < p.2
      · have hMem : {x : ℝ × ℝ | x.2 < p.2} ∈ nhds b :=
          (isOpen_lt continuous_snd continuous_const).mem_nhds hbp
        refine Filter.Eventually.mono hMem ?_
        intro x hx
        have hx_lt : x.2 < p.2 := hx
        have h1 : ¬ (p.2 ≤ x.2 ∧ x.2 < q.2) := fun h => by linarith [h.1]
        have h2 : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.1, h.2]
        simp only [edgeCrossInt, h1, h2, ↓reduceIte]
      · rcases lt_or_eq_of_le hpq with hpq_lt | hpq_eq
        · have hb_le_q : b.2 ≤ q.2 := not_lt.mp hqb
          have hp_le_b : p.2 ≤ b.2 := not_lt.mp hbp
          have hq1 : q.1 < b.1 := by
            rcases hq with hq1 | ⟨_, hq2⟩
            · exact hq1
            · exfalso; exact hqb hq2
          let F : ℝ × ℝ → ℝ := fun x =>
            (x.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (x.2 - p.2)
          have hFb_id : F b = (b.1 - p.1) * (q.2 - b.2) + (b.1 - q.1) * (b.2 - p.2) := by
            dsimp only [F]
            ring
          have hFb_pos : 0 < F b := by
            rw [hFb_id]
            rcases hp with hp1 | ⟨hp1, hp2⟩
            · rcases lt_or_eq_of_le hb_le_q with hbq_lt | hbq_eq
              · have hpos1 : 0 < (b.1 - p.1) * (q.2 - b.2) := mul_pos (by linarith) (by linarith)
                have hnn2 : 0 ≤ (b.1 - q.1) * (b.2 - p.2) := mul_nonneg (by linarith) (by linarith)
                linarith
              · have hnn1 : 0 ≤ (b.1 - p.1) * (q.2 - b.2) := mul_nonneg (by linarith) (by linarith)
                have hpos2 : 0 < (b.1 - q.1) * (b.2 - p.2) := mul_pos (by linarith) (by linarith)
                linarith
            · have hzero1 : (b.1 - p.1) * (q.2 - b.2) = 0 := by rw [hp1]; ring
              have hpos2 : 0 < (b.1 - q.1) * (b.2 - p.2) := mul_pos (by linarith) (by linarith)
              linarith
          have hContF : Continuous F := by
            dsimp only [F]
            exact ((continuous_fst.sub continuous_const).mul continuous_const).sub
              (continuous_const.mul (continuous_snd.sub continuous_const))
          have hMem : {x : ℝ × ℝ | 0 < F x} ∈ nhds b :=
            (isOpen_lt continuous_const hContF).mem_nhds hFb_pos
          refine Filter.Eventually.mono hMem ?_
          intro x hx
          have hx_pos : 0 < F x := hx
          have hnot_lt : ¬ ((x.1 - p.1) * (q.2 - p.2) < (q.1 - p.1) * (x.2 - p.2)) := by
            dsimp only [F] at hx_pos
            linarith
          have h2 : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.1, h.2]
          by_cases h1 : p.2 ≤ x.2 ∧ x.2 < q.2
          · simp only [edgeCrossInt, h1, hnot_lt, and_self, ↓reduceIte]
          · simp only [edgeCrossInt, h1, h2, ↓reduceIte]
        · refine Filter.Eventually.of_forall ?_
          intro x
          have h1 : ¬ (p.2 ≤ x.2 ∧ x.2 < q.2) := fun h => by linarith [h.1, h.2]
          have h2 : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.1, h.2]
          simp only [edgeCrossInt, h1, h2, ↓reduceIte]

  have hLocalZero : ∀ b p q : ℝ × ℝ, LexLt2D p b → LexLt2D q b →
      ∀ᶠ x in nhds b, x ∉ segment ℝ p q ∧ edgeCrossInt p q x = 0 := by
    intro b p q hp hq
    refine (hSegAvoid b p q hp hq).and ?_
    rcases le_or_gt p.2 q.2 with hpq | hqp
    · exact hZeroOrd b p q hp hq hpq
    · refine (hZeroOrd b q p hq hp (le_of_lt hqp)).mono ?_
      intro x hx
      have hanti := hAntisymm p q x
      omega

  
  let M : ℕ := Q.length
  have hM3 : 3 ≤ M := hSimple.1
  have hM_pos : 0 < M := Nat.zero_lt_of_lt i₀.isLt
  let ip_fin : Fin M := ⟨(i₀.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩
  let inext_fin : Fin M := ⟨(i₀.val + 1) % M, Nat.mod_lt _ hM_pos⟩
  let b : ℝ × ℝ := Q[i₀.val]'i₀.isLt
  let a : ℝ × ℝ := Q[ip_fin.val]'ip_fin.isLt
  let c : ℝ × ℝ := Q[inext_fin.val]'inext_fin.isLt

  have h_ip_val : ip_fin.val = if i₀.val = 0 then M - 1 else i₀.val - 1 := by
    dsimp only [ip_fin]
    split_ifs with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show i₀.val + M - 1 = (i₀.val - 1) + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

  have h_ip_ne : ip_fin ≠ i₀ := by
    intro hEq
    have hval : ip_fin.val = i₀.val := congr_arg Fin.val hEq
    rw [h_ip_val] at hval
    split_ifs at hval with h0 <;> omega

  have h_ip_succ : (ip_fin.val + 1) % M = i₀.val := by
    rw [h_ip_val]
    split_ifs with h0
    · rw [show M - 1 + 1 = M by omega, Nat.mod_self, h0]
    · rw [show i₀.val - 1 + 1 = i₀.val by omega, Nat.mod_eq_of_lt i₀.isLt]

  have h_inext_ne : inext_fin ≠ i₀ := by
    intro hEq
    have hval : (i₀.val + 1) % M = i₀.val := congr_arg Fin.val hEq
    by_cases hlt : i₀.val + 1 < M
    · rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have heqM : i₀.val + 1 = M := by omega
      rw [heqM, Nat.mod_self] at hval
      omega

  have h_pred_uniq : ∀ k : Fin M, (k.val + 1) % M = i₀.val → k = ip_fin := by
    intro k hk
    apply Fin.ext
    rw [h_ip_val]
    by_cases hlt : k.val + 1 < M
    · rw [Nat.mod_eq_of_lt hlt] at hk
      have h0 : i₀.val ≠ 0 := by omega
      simp only [h0, ↓reduceIte]
      omega
    · have heqM : k.val + 1 = M := by omega
      rw [heqM, Nat.mod_self] at hk
      have h0 : i₀.val = 0 := hk.symm
      simp only [h0, ↓reduceIte]
      omega

  have hLex_ab : LexLt2D a b := hLex ip_fin h_ip_ne
  have hLex_cb : LexLt2D c b := hLex inext_fin h_inext_ne

  
  have hEv_other : ∀ᶠ x in nhds b, ∀ k : Fin M, k ≠ ip_fin → k ≠ i₀ →
      x ∉ segment ℝ (Q[k.val]'k.isLt) (Q[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) ∧
      edgeCrossInt (Q[k.val]'k.isLt) (Q[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) x = 0 := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk_ip : k = ip_fin
    · exact Filter.Eventually.of_forall (fun _ h => absurd hk_ip h)
    · by_cases hk_i0 : k = i₀
      · exact Filter.Eventually.of_forall (fun _ _ h => absurd hk_i0 h)
      · let k_next : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        have hk_next_ne : k_next ≠ i₀ := by
          intro hEq
          exact hk_ip (h_pred_uniq k (congr_arg Fin.val hEq))
        have hLex_k : LexLt2D (Q[k.val]'k.isLt) b := hLex k hk_i0
        have hLex_kn : LexLt2D (Q[k_next.val]'k_next.isLt) b := hLex k_next hk_next_ne
        exact (hLocalZero b (Q[k.val]'k.isLt) (Q[k_next.val]'k_next.isLt) hLex_k hLex_kn).mono
          (fun _ hx _ _ => hx)

  have hEv_b := (hLocalZero b c a hLex_cb hLex_ab).and hEv_other

  let γ : ℝ → ℝ × ℝ := fun t => (1 - 2 * t) • b + t • a + t • c
  have hCont_γ : Continuous γ := by
    dsimp only [γ]
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const).add
      (continuous_id.smul continuous_const)).add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = b := by
    ext <;> simp [γ]
  have hTendsto : Filter.Tendsto γ (nhds 0) (nhds b) := by
    rw [← hγ0]
    exact hCont_γ.continuousAt.tendsto
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp (hTendsto.eventually hEv_b)

  let t₀ : ℝ := min (1 / 4) (r / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by linarith)
  have ht₀_le : t₀ ≤ 1 / 4 := min_le_left _ _
  have ht₀_lt_r : dist t₀ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    have hle : t₀ ≤ r / 2 := min_le_right _ _
    linarith

  let x_star : ℝ × ℝ := γ t₀
  obtain ⟨⟨hx_not_ca, hx_cross_ca⟩, hx_other⟩ := hr_ball ht₀_lt_r

  
  have hx_hull : x_star ∈ triHull2D (a, b, c) := by
    dsimp only [triHull2D]
    let S : Set (ℝ × ℝ) := {a, b, c}
    have ha_mem : a ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hb_mem : b ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hc_mem : c ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    let m_ac : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c
    have hm_mem : m_ac ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S) ha_mem hc_mem (by norm_num) (by norm_num) (by norm_num)
    have hcomb_mem : (1 - 2 * t₀) • b + (2 * t₀) • m_ac ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S) hb_mem hm_mem (by linarith) (by linarith) (by ring)
    have hcomb_eq : (1 - 2 * t₀) • b + (2 * t₀) • m_ac = x_star := by
      ext <;> simp [x_star, γ, m_ac] <;> ring
    rwa [← hcomb_eq]

  have hDetPos' : 0 < det2D (b - a) (c - a) := hDetPos

  have hx_not_ab : x_star ∉ segment ℝ a b := by
    rw [segment_eq_image]
    rintro ⟨s, _, hs_eq⟩
    have hdet0 : det2D (b - a) (x_star - a) = 0 := by
      rw [← hs_eq]
      simp [det2D]
      ring
    have hdet_pos : det2D (b - a) (x_star - a) = t₀ * det2D (b - a) (c - a) := by
      simp [x_star, γ, det2D]
      ring
    have hgt : 0 < det2D (b - a) (x_star - a) := by
      rw [hdet_pos]
      exact mul_pos ht₀_pos hDetPos'
    linarith

  have hx_not_bc : x_star ∉ segment ℝ b c := by
    rw [segment_eq_image]
    rintro ⟨s, _, hs_eq⟩
    have hdet0 : det2D (c - b) (x_star - b) = 0 := by
      rw [← hs_eq]
      simp [det2D]
      ring
    have hdet_pos : det2D (c - b) (x_star - b) = t₀ * det2D (b - a) (c - a) := by
      simp [x_star, γ, det2D]
      ring
    have hgt : 0 < det2D (c - b) (x_star - b) := by
      rw [hdet_pos]
      exact mul_pos ht₀_pos hDetPos'
    linarith

  have hx_triInt : x_star ∈ triInt2D (a, b, c) := by
    refine ⟨hx_hull, ?_⟩
    rintro ((hab | hbc) | hca)
    · exact hx_not_ab hab
    · exact hx_not_bc hbc
    · exact hx_not_ca hca

  have hQ_ip_succ : Q[(ip_fin.val + 1) % M]'(Nat.mod_lt _ hM_pos) = b := by
    dsimp only [b]
    congr 1

  have hx_not_poly : x_star ∉ polyEdgeSet2D Q := by
    rw [polyEdgeSet2D, Set.mem_iUnion]
    rintro ⟨k, hk_seg⟩
    by_cases hk_ip : k = ip_fin
    · subst hk_ip
      rw [hQ_ip_succ] at hk_seg
      exact hx_not_ab hk_seg
    · by_cases hk_i0 : k = i₀
      · subst hk_i0
        exact hx_not_bc hk_seg
      · exact (hx_other k hk_ip hk_i0).1 hk_seg

  
  have hwRay_Q : wRay Q x_star = edgeCrossInt a b x_star + edgeCrossInt b c x_star := by
    unfold wRay
    rw [← Fin.sum_univ_def]
    rw [Fintype.sum_eq_add ip_fin i₀ h_ip_ne
      (fun k hk => (hx_other k hk.1 hk.2).2)]
    rw [hQ_ip_succ]

  have hwRay_abc : wRay [a, b, c] x_star =
      edgeCrossInt a b x_star + edgeCrossInt b c x_star := by
    have hwRay3 : wRay [a, b, c] x_star =
        edgeCrossInt a b x_star + edgeCrossInt b c x_star + edgeCrossInt c a x_star := by
      simp [wRay, List.finRange_succ, add_assoc]
    rw [hwRay3, hx_cross_ca, add_zero]

  have hwRay_abc_one : wRay [a, b, c] x_star = 1 :=
    (hTriWind a b c 1 (Or.inl rfl) (by simpa using hDetPos')).2.1 x_star hx_triInt

  have hwRay_Q_one : wRay Q x_star = 1 := by
    rw [hwRay_Q, ← hwRay_abc, hwRay_abc_one]

  have hε1 : ε = 1 := by
    have hOr := (hPT.2.2.2.2.1 x_star hx_not_poly).2
    rw [hwRay_Q_one] at hOr
    omega

  obtain ⟨uTris, Φ, hPara⟩ := hParaImp hε1
  exact ⟨tris, uTris, Φ, hε1 ▸ hPT, hPara⟩


theorem comb_man3_vertex_link_cube_slice_and_bdry_cycle : ∀ (M : Set R3) (K₁ : CombMan3),
      IsValidCombMan3 M K₁ →
      ∀ (u : Fin K₁.n),
        let lkTris := (K₁.tets.filter (fun t => decide (u ∈ tetFinset t))).map (fun t => tetFinset t \ {u})
        let lkVerts := Finset.univ.filter (fun w => ∃ f ∈ lkTris, w ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ∃ ρ : ℝ, 0 < ρ ∧
          (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
            Disjoint {y : R3 | y - K₁.pos u ∈ closedCube3 ρ}
              (K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
          ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) →
            {y : R3 | y - K₁.pos u ∈ closedCube3 ρ} ⊆ K₁.geomMap '' (K₁.closedStar u)) ∧
          ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) →
            let bdryLkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
              (fun e' => e'.card = 2 ∧ u ∉ e' ∧
                ((e' ∪ {u}).card = 3 ∧
                  (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length = 1))
            let bdryLkVerts := Finset.univ.filter (fun w => ∃ e' ∈ bdryLkEdgesSet, w ∈ e')
            bdryLkVerts.Nonempty ∧
            (∀ w₁ ∈ bdryLkVerts, ∀ w₂ ∈ bdryLkVerts,
              Relation.ReflTransGen (fun a b => ∃ e' ∈ bdryLkEdgesSet, a ∈ e' ∧ b ∈ e') w₁ w₂) ∧
            (∀ w ∈ bdryLkVerts, (bdryLkEdgesSet.filter (fun e' => w ∈ e')).card = 2) ∧
            ∃ (q_out : R3) (i₀ : Fin 3),
              q_out - K₁.pos u ∈ plCubeBdry ρ ∧
              |q_out i₀ - K₁.pos u i₀| = ρ ∧
              (∀ j : Fin 3, j ≠ i₀ → |q_out j - K₁.pos u j| < ρ) ∧
              q_out ∉ K₁.geomMap '' (K₁.closedStar u)) :=
by
  intro M K₁ hValid u lkTris lkVerts
  rcases hValid with ⟨hTetsNe, hTetsNodup, hVertInTet, hDetPos, hInjStar,
    hFaceDeg, hEdgeLk, hVertLk, _, _, _⟩

  
  have hInnerR3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = x 0 * y 0 + x 1 * y 1 + x 2 * y 2
    ring
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hTetBaryReconstruct : ∀ (T : Tet3) (y : R3), tetDet T ≠ 0 →
      tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
        tetBary3 T y • T.2.2.2 = y := by
    intro T y hD
    have hm1 : tetBary1 T y * tetDet T = inner ℝ (tetNormal1 T) (y - T.1) :=
      div_mul_cancel₀ _ hD
    have hm2 : tetBary2 T y * tetDet T = inner ℝ (tetNormal2 T) (y - T.1) :=
      div_mul_cancel₀ _ hD
    have hm3 : tetBary3 T y * tetDet T = inner ℝ (tetNormal3 T) (y - T.1) :=
      div_mul_cancel₀ _ hD
    have hCoord : ∀ k : Fin 3,
        (tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
          tetBary3 T y • T.2.2.2) k * tetDet T =
        T.1 k * tetDet T +
          inner ℝ (tetNormal1 T) (y - T.1) * (T.2.1 k - T.1 k) +
          inner ℝ (tetNormal2 T) (y - T.1) * (T.2.2.1 k - T.1 k) +
          inner ℝ (tetNormal3 T) (y - T.1) * (T.2.2.2 k - T.1 k) := by
      intro k
      calc (tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
              tetBary3 T y • T.2.2.2) k * tetDet T
          = ((1 - tetBary1 T y - tetBary2 T y - tetBary3 T y) * T.1 k +
              tetBary1 T y * T.2.1 k + tetBary2 T y * T.2.2.1 k +
              tetBary3 T y * T.2.2.2 k) * tetDet T := by
              simp only [tetBary0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        _ = T.1 k * tetDet T +
              (tetBary1 T y * tetDet T) * (T.2.1 k - T.1 k) +
              (tetBary2 T y * tetDet T) * (T.2.2.1 k - T.1 k) +
              (tetBary3 T y * tetDet T) * (T.2.2.2 k - T.1 k) := by ring
        _ = _ := by rw [hm1, hm2, hm3]
    ext i
    apply mul_right_cancel₀ hD
    fin_cases i
    · change (tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
          tetBary3 T y • T.2.2.2) 0 * tetDet T = y 0 * tetDet T
      rw [hCoord 0]
      simp only [tetNormal1, tetNormal2, tetNormal3, tetDet, det3Vec, crossR3, hInnerR3,
        hMkR3_0, hMkR3_1, hMkR3_2, PiLp.sub_apply]
      ring
    · change (tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
          tetBary3 T y • T.2.2.2) 1 * tetDet T = y 1 * tetDet T
      rw [hCoord 1]
      simp only [tetNormal1, tetNormal2, tetNormal3, tetDet, det3Vec, crossR3, hInnerR3,
        hMkR3_0, hMkR3_1, hMkR3_2, PiLp.sub_apply]
      ring
    · change (tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
          tetBary3 T y • T.2.2.2) 2 * tetDet T = y 2 * tetDet T
      rw [hCoord 2]
      simp only [tetNormal1, tetNormal2, tetNormal3, tetDet, det3Vec, crossR3, hInnerR3,
        hMkR3_0, hMkR3_1, hMkR3_2, PiLp.sub_apply]
      ring

  have hTetBaryOfAffine : ∀ (T : Tet3) (α₀ α₁ α₂ α₃ : ℝ),
      tetDet T ≠ 0 → α₀ + α₁ + α₂ + α₃ = 1 →
      let y := α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2
      tetBary0 T y = α₀ ∧ tetBary1 T y = α₁ ∧ tetBary2 T y = α₂ ∧ tetBary3 T y = α₃ := by
    intro T α₀ α₁ α₂ α₃ hD hSum
    dsimp only
    have hα₀ : α₀ = 1 - α₁ - α₂ - α₃ := by linarith
    have hb1 : tetBary1 T (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2) = α₁ := by
      rw [tetBary1, div_eq_iff hD]
      simp only [tetNormal1, tetDet, det3Vec, crossR3, hInnerR3,
        hMkR3_0, hMkR3_1, hMkR3_2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, hα₀]; ring
    have hb2 : tetBary2 T (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2) = α₂ := by
      rw [tetBary2, div_eq_iff hD]
      simp only [tetNormal2, tetDet, det3Vec, crossR3, hInnerR3,
        hMkR3_0, hMkR3_1, hMkR3_2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, hα₀]; ring
    have hb3 : tetBary3 T (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2) = α₃ := by
      rw [tetBary3, div_eq_iff hD]
      simp only [tetNormal3, tetDet, det3Vec, crossR3, hInnerR3,
        hMkR3_0, hMkR3_1, hMkR3_2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, hα₀]; ring
    refine ⟨?_, hb1, hb2, hb3⟩
    unfold tetBary0; rw [hb1, hb2, hb3, hα₀]

  have hTetCard4 : ∀ t ∈ K₁.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      (tetFinset t).card = 4 := by
    intro t ht
    have hpos := hDetPos t ht
    have h01 : t.1 ≠ t.2.1 := fun heq => by rw [heq] at hpos; simp [det3Vec] at hpos
    have h02 : t.1 ≠ t.2.2.1 := fun heq => by rw [heq] at hpos; simp [det3Vec] at hpos
    have h03 : t.1 ≠ t.2.2.2 := fun heq => by rw [heq] at hpos; simp [det3Vec] at hpos
    have h12 : t.2.1 ≠ t.2.2.1 := fun heq => by
      rw [heq] at hpos
      have hz : det3Vec (K₁.pos t.2.2.1 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have h13 : t.2.1 ≠ t.2.2.2 := fun heq => by
      rw [heq] at hpos
      have hz : det3Vec (K₁.pos t.2.2.2 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have h23 : t.2.2.1 ≠ t.2.2.2 := fun heq => by
      rw [heq] at hpos
      have hz : det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.2 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    refine ⟨h01, h02, h03, h12, h13, h23, ?_⟩
    unfold tetFinset
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]

  have hTetDetNeZero : ∀ t ∈ K₁.tets, ∀ a b c d : Fin K₁.n,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b, c, d} : Finset (Fin K₁.n)) = tetFinset t →
      tetDet (K₁.pos a, K₁.pos b, K₁.pos c, K₁.pos d) ≠ 0 := by
    have hTetDetSwap01 : ∀ p₀ p₁ p₂ p₃ : R3,
        tetDet (p₁, p₀, p₂, p₃) = -tetDet (p₀, p₁, p₂, p₃) := by
      intro p₀ p₁ p₂ p₃; simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
    have hTetDetSwap12 : ∀ p₀ p₁ p₂ p₃ : R3,
        tetDet (p₀, p₂, p₁, p₃) = -tetDet (p₀, p₁, p₂, p₃) := by
      intro p₀ p₁ p₂ p₃; simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
    have hTetDetSwap23 : ∀ p₀ p₁ p₂ p₃ : R3,
        tetDet (p₀, p₁, p₃, p₂) = -tetDet (p₀, p₁, p₂, p₃) := by
      intro p₀ p₁ p₂ p₃; simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
    have hPerm2 : ∀ (p₀ p₁ : R3) (c d z₂ z₃ : Fin K₁.n),
        c ≠ d → ({c, d} : Finset (Fin K₁.n)) = {z₂, z₃} →
        |tetDet (p₀, p₁, K₁.pos c, K₁.pos d)| = |tetDet (p₀, p₁, K₁.pos z₂, K₁.pos z₃)| := by
      intro p₀ p₁ c d z₂ z₃ hcd hEq
      have hc_mem : c ∈ ({z₂, z₃} : Finset (Fin K₁.n)) := hEq ▸ by simp
      have hd_mem : d ∈ ({z₂, z₃} : Finset (Fin K₁.n)) := hEq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem hd_mem
      rcases hc_mem with rfl | rfl <;> rcases hd_mem with rfl | rfl
      · exact absurd rfl hcd
      · rfl
      · rw [hTetDetSwap23, abs_neg]
      · exact absurd rfl hcd
    have hPerm3 : ∀ (p₀ : R3) (b c d y₁ y₂ y₃ : Fin K₁.n),
        b ≠ c → b ≠ d → c ≠ d → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        ({b, c, d} : Finset (Fin K₁.n)) = {y₁, y₂, y₃} →
        |tetDet (p₀, K₁.pos b, K₁.pos c, K₁.pos d)| =
          |tetDet (p₀, K₁.pos y₁, K₁.pos y₂, K₁.pos y₃)| := by
      intro p₀ b c d y₁ y₂ y₃ hbc hbd hcd hy12 hy13 hy23 hEq
      have hb_mem : b ∈ ({y₁, y₂, y₃} : Finset (Fin K₁.n)) := hEq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · have hSub : ({c, d} : Finset (Fin K₁.n)) = {y₂, y₃} := by
          have hErase := congrArg (fun s : Finset (Fin K₁.n) => s.erase b) hEq
          simpa [Finset.erase_insert (show b ∉ ({c, d} : Finset (Fin K₁.n)) by simp [hbc, hbd]),
                 Finset.erase_insert (show b ∉ ({y₂, y₃} : Finset (Fin K₁.n)) by simp [hy12, hy13])]
            using hErase
        exact hPerm2 p₀ (K₁.pos b) c d y₂ y₃ hcd hSub
      · have hSub : ({c, d} : Finset (Fin K₁.n)) = {y₁, y₃} := by
          have hEq' : ({b, c, d} : Finset (Fin K₁.n)) = {b, y₁, y₃} := by
            rw [hEq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hErase := congrArg (fun s : Finset (Fin K₁.n) => s.erase b) hEq'
          simpa [Finset.erase_insert (show b ∉ ({c, d} : Finset (Fin K₁.n)) by simp [hbc, hbd]),
                 Finset.erase_insert (show b ∉ ({y₁, y₃} : Finset (Fin K₁.n))
                   by simp [hy12.symm, hy23])] using hErase
        rw [hPerm2 p₀ (K₁.pos b) c d y₁ y₃ hcd hSub, hTetDetSwap12, abs_neg]
      · have hSub : ({c, d} : Finset (Fin K₁.n)) = {y₁, y₂} := by
          have hEq' : ({b, c, d} : Finset (Fin K₁.n)) = {b, y₁, y₂} := by
            rw [hEq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hErase := congrArg (fun s : Finset (Fin K₁.n) => s.erase b) hEq'
          simpa [Finset.erase_insert (show b ∉ ({c, d} : Finset (Fin K₁.n)) by simp [hbc, hbd]),
                 Finset.erase_insert (show b ∉ ({y₁, y₂} : Finset (Fin K₁.n))
                   by simp [hy13.symm, hy23.symm])] using hErase
        rw [hPerm2 p₀ (K₁.pos b) c d y₁ y₂ hcd hSub, hTetDetSwap12, abs_neg, hTetDetSwap23, abs_neg]
    intro t ht a b c d hab hac had hbc hbd hcd hEq
    obtain ⟨hx01, hx02, hx03, hx12, hx13, hx23, _⟩ := hTetCard4 t ht
    have hpos : 0 < tetDet (K₁.pos t.1, K₁.pos t.2.1, K₁.pos t.2.2.1, K₁.pos t.2.2.2) :=
      hDetPos t ht
    have ha_mem : a ∈ tetFinset t := hEq ▸ by simp
    unfold tetFinset at ha_mem hEq
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    have hAbsPos : 0 < |tetDet (K₁.pos a, K₁.pos b, K₁.pos c, K₁.pos d)| := by
      rcases ha_mem with ha | ha | ha | ha
      · have hEq' : ({a, b, c, d} : Finset (Fin K₁.n)) = {a, t.2.1, t.2.2.1, t.2.2.2} := by
          rw [hEq, ha]
        have hSub : ({b, c, d} : Finset (Fin K₁.n)) = {t.2.1, t.2.2.1, t.2.2.2} := by
          have hErase := congrArg (fun s : Finset (Fin K₁.n) => s.erase a) hEq'
          simpa [Finset.erase_insert (show a ∉ ({b, c, d} : Finset (Fin K₁.n)) by simp [hab, hac, had]),
                 Finset.erase_insert (show a ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₁.n))
                   by rw [ha]; simp [hx01, hx02, hx03])] using hErase
        rw [hPerm3 (K₁.pos a) b c d t.2.1 t.2.2.1 t.2.2.2 hbc hbd hcd hx12 hx13 hx23 hSub, ha]
        exact abs_pos.mpr (ne_of_gt hpos)
      · have hEq' : ({a, b, c, d} : Finset (Fin K₁.n)) = {a, t.1, t.2.2.1, t.2.2.2} := by
          rw [hEq, ha]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hSub : ({b, c, d} : Finset (Fin K₁.n)) = {t.1, t.2.2.1, t.2.2.2} := by
          have hErase := congrArg (fun s : Finset (Fin K₁.n) => s.erase a) hEq'
          simpa [Finset.erase_insert (show a ∉ ({b, c, d} : Finset (Fin K₁.n)) by simp [hab, hac, had]),
                 Finset.erase_insert (show a ∉ ({t.1, t.2.2.1, t.2.2.2} : Finset (Fin K₁.n))
                   by rw [ha]; simp [hx01.symm, hx12, hx13])] using hErase
        rw [hPerm3 (K₁.pos a) b c d t.1 t.2.2.1 t.2.2.2 hbc hbd hcd hx02 hx03 hx23 hSub, ha,
            hTetDetSwap01, abs_neg]
        exact abs_pos.mpr (ne_of_gt hpos)
      · have hEq' : ({a, b, c, d} : Finset (Fin K₁.n)) = {a, t.1, t.2.1, t.2.2.2} := by
          rw [hEq, ha]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hSub : ({b, c, d} : Finset (Fin K₁.n)) = {t.1, t.2.1, t.2.2.2} := by
          have hErase := congrArg (fun s : Finset (Fin K₁.n) => s.erase a) hEq'
          simpa [Finset.erase_insert (show a ∉ ({b, c, d} : Finset (Fin K₁.n)) by simp [hab, hac, had]),
                 Finset.erase_insert (show a ∉ ({t.1, t.2.1, t.2.2.2} : Finset (Fin K₁.n))
                   by rw [ha]; simp [hx02.symm, hx12.symm, hx23])] using hErase
        rw [hPerm3 (K₁.pos a) b c d t.1 t.2.1 t.2.2.2 hbc hbd hcd hx01 hx03 hx13 hSub, ha,
            hTetDetSwap01, abs_neg, hTetDetSwap12, abs_neg]
        exact abs_pos.mpr (ne_of_gt hpos)
      · have hEq' : ({a, b, c, d} : Finset (Fin K₁.n)) = {a, t.1, t.2.1, t.2.2.1} := by
          rw [hEq, ha]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hSub : ({b, c, d} : Finset (Fin K₁.n)) = {t.1, t.2.1, t.2.2.1} := by
          have hErase := congrArg (fun s : Finset (Fin K₁.n) => s.erase a) hEq'
          simpa [Finset.erase_insert (show a ∉ ({b, c, d} : Finset (Fin K₁.n)) by simp [hab, hac, had]),
                 Finset.erase_insert (show a ∉ ({t.1, t.2.1, t.2.2.1} : Finset (Fin K₁.n))
                   by rw [ha]; simp [hx03.symm, hx13.symm, hx23.symm])] using hErase
        rw [hPerm3 (K₁.pos a) b c d t.1 t.2.1 t.2.2.1 hbc hbd hcd hx01 hx02 hx12 hSub, ha,
            hTetDetSwap01, abs_neg, hTetDetSwap12, abs_neg, hTetDetSwap23, abs_neg]
        exact abs_pos.mpr (ne_of_gt hpos)
    exact abs_pos.mp hAbsPos

  have hFwdBary : ∀ t ∈ K₁.tets, ∀ a b c d : Fin K₁.n,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b, c, d} : Finset (Fin K₁.n)) = tetFinset t →
      ∀ w ∈ simplexCarrier K₁.n (tetFinset t),
      let T : Tet3 := (K₁.pos a, K₁.pos b, K₁.pos c, K₁.pos d)
      let y := K₁.geomMap w
      tetBary0 T y = w a ∧ tetBary1 T y = w b ∧ tetBary2 T y = w c ∧ tetBary3 T y = w d := by
    intro t ht a b c d hab hac had hbc hbd hcd hEq w hw
    have hD := hTetDetNeZero t ht a b c d hab hac had hbc hbd hcd hEq
    have hSumW : w a + w b + w c + w d = 1 := by
      have h1 := hw.2.1
      have hSub : ({a, b, c, d} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hSub (fun i _ hi => hw.2.2 i (hEq ▸ hi))] at h1
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_pair hcd] at h1
      linarith
    have hGeomW : K₁.geomMap w =
        w a • K₁.pos a + w b • K₁.pos b + w c • K₁.pos c + w d • K₁.pos d := by
      unfold CombMan3.geomMap
      have hSub : ({a, b, c, d} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hSub (fun i _ hi => by rw [hw.2.2 i (hEq ▸ hi), zero_smul])]
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_pair hcd]
      abel
    dsimp only
    rw [hGeomW]
    exact hTetBaryOfAffine _ (w a) (w b) (w c) (w d) hD hSumW

  
  have hCompSimp : ∀ s : Finset (Fin K₁.n), IsCompact (simplexCarrier K₁.n s) := by
    have hCompCube : IsCompact (Set.univ.pi fun _ : Fin K₁.n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    intro s
    have hEq : simplexCarrier K₁.n s =
        ((⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K₁.n → ℝ | ∑ i : Fin K₁.n, w i = 1}) ∩
        (⋂ i : Fin K₁.n, ⋂ (_ : i ∉ s), {w : Fin K₁.n → ℝ | w i = 0}) := by
      ext w; simp [simplexCarrier, and_assoc]
    have hClosed : IsClosed (simplexCarrier K₁.n s) := by
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_).inter ?_
      · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
      · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompCube hClosed ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
  have hContGeom : Continuous K₁.geomMap :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  let eVert : Fin K₁.n → (Fin K₁.n → ℝ) := fun v j => if j = v then 1 else 0
  have hGeomVert : ∀ v : Fin K₁.n, K₁.geomMap (eVert v) = K₁.pos v := by
    intro v; unfold CombMan3.geomMap eVert
    rw [Finset.sum_eq_single v]
    · simp
    · intro j _ hj; simp [hj]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hMemSimpVert : ∀ (s : Finset (Fin K₁.n)) (v : Fin K₁.n),
      v ∈ s → eVert v ∈ simplexCarrier K₁.n s := by
    intro s v hv
    refine ⟨fun i => by dsimp [eVert]; split_ifs <;> norm_num, ?_, ?_⟩
    · dsimp [eVert]; rw [Finset.sum_eq_single v] <;> simp
    · intro i hi
      have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [eVert, hne]
  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin K₁.n)}, s₁ ⊆ s₂ →
      simplexCarrier K₁.n s₁ ⊆ simplexCarrier K₁.n s₂ :=
    fun hsub _ hw => ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩
  obtain ⟨t_u0, ht_u0, hu_tu0⟩ := hVertInTet u
  have he_u_star : eVert u ∈ K₁.closedStar u :=
    ⟨t_u0, ht_u0, hu_tu0, hMemSimpVert (tetFinset t_u0) u hu_tu0⟩

  have hExistsRho : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
        Disjoint {y : R3 | y - K₁.pos u ∈ closedCube3 ρ}
          (K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u})) := by
    let S_tets_u : Set (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
      {t₁ | t₁ ∈ K₁.tets ∧ u ∈ tetFinset t₁}
    have hFin_Stets : S_tets_u.Finite :=
      (List.finite_toSet K₁.tets).subset (fun _ ht => ht.1)
    let F_opp : Set R3 :=
      ⋃ t₁ ∈ S_tets_u, K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u})
    have hClosed_Fopp : IsClosed F_opp :=
      hFin_Stets.isClosed_biUnion fun t₁ _ =>
        ((hCompSimp _).image hContGeom).isClosed
    have hpu_not_Fopp : K₁.pos u ∉ F_opp := by
      intro hmem
      simp only [F_opp, Set.mem_iUnion, S_tets_u] at hmem
      rcases hmem with ⟨t₁, ⟨ht₁, hu_t₁⟩, w, hw_opp, hw_eq⟩
      have hw_star : w ∈ K₁.closedStar u :=
        ⟨t₁, ht₁, hu_t₁, hSimpMono Finset.sdiff_subset hw_opp⟩
      have hweq : w = eVert u :=
        hInjStar u hw_star he_u_star (hw_eq.trans (hGeomVert u).symm)
      have hwu0 : w u = 0 := hw_opp.2.2 u (by simp)
      have heu1 : eVert u u = 1 := by simp [eVert]
      rw [hweq, heu1] at hwu0
      norm_num at hwu0
    obtain ⟨ε_opp, hε_opp, hBall_opp⟩ :=
      Metric.isOpen_iff.mp hClosed_Fopp.isOpen_compl (K₁.pos u) hpu_not_Fopp
    let ρ : ℝ := ε_opp / 4
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    refine ⟨ρ, hρ_pos, ?_⟩
    intro t₁ ht₁ hu_t₁
    rw [Set.disjoint_left]
    intro y hy_cube hy_img
    have hsq : ∀ i : Fin 3, |(y - K₁.pos u) i| ^ 2 ≤ ρ ^ 2 := by
      intro i
      have hi : |(y - K₁.pos u) i| ≤ ρ := hy_cube i
      nlinarith [abs_nonneg ((y - K₁.pos u) i)]
    have hnorm_sq : ‖y - K₁.pos u‖ ^ 2 = ∑ i : Fin 3, ‖(y - K₁.pos u).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - K₁.pos u)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖(y - K₁.pos u).ofLp 0‖ ^ 2 = |(y - K₁.pos u) 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖(y - K₁.pos u).ofLp 1‖ ^ 2 = |(y - K₁.pos u) 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖(y - K₁.pos u).ofLp 2‖ ^ 2 = |(y - K₁.pos u) 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hlt_ball : y ∈ Metric.ball (K₁.pos u) ε_opp := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [ρ] at hsq0 hsq1 hsq2
      nlinarith [norm_nonneg (y - K₁.pos u)]
    exact hBall_opp hlt_ball (Set.mem_biUnion ⟨ht₁, hu_t₁⟩ hy_img)
  obtain ⟨ρ, hρ_pos, hDisj_opp⟩ := hExistsRho

  refine ⟨(hVertLk u).1, ρ, hρ_pos, hDisj_opp, ?_, ?_⟩
  · 
    intro hNoBdry
    have hMemLkVerts : ∀ w, w ∈ lkVerts ↔ ∃ f ∈ lkTris, w ∈ f := fun w => by simp [lkVerts]
    have hLkVertsNe : lkVerts.Nonempty := (hVertLk u).1.1

    have hCrossOrthL : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
      intro a b; simp only [crossR3, hInnerR3, hMkR3_0, hMkR3_1, hMkR3_2]; ring
    have hCrossOrthR : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
      intro a b; simp only [crossR3, hInnerR3, hMkR3_0, hMkR3_1, hMkR3_2]; ring
    have hCollinearOfCrossZero : ∀ x d : R3, d ≠ 0 → crossR3 x d = 0 → ∃ c : ℝ, x = c • d := by
      intro x d hd hcr
      have hc0 : x 1 * d 2 - x 2 * d 1 = 0 := by
        simpa [crossR3, hMkR3_0] using congrArg (fun z : R3 => z 0) hcr
      have hc1 : x 2 * d 0 - x 0 * d 2 = 0 := by
        simpa [crossR3, hMkR3_1] using congrArg (fun z : R3 => z 1) hcr
      have hc2 : x 0 * d 1 - x 1 * d 0 = 0 := by
        simpa [crossR3, hMkR3_2] using congrArg (fun z : R3 => z 2) hcr
      by_cases hd0 : d 0 ≠ 0
      · refine ⟨x 0 / d 0, ?_⟩
        ext i; fin_cases i
        · change x 0 = x 0 / d 0 * d 0
          exact (div_mul_cancel₀ _ hd0).symm
        · change x 1 = x 0 / d 0 * d 1
          apply mul_right_cancel₀ hd0
          calc x 1 * d 0 = x 0 * d 1 := by linarith
            _ = (x 0 / d 0 * d 1) * d 0 := by field_simp [hd0]
        · change x 2 = x 0 / d 0 * d 2
          apply mul_right_cancel₀ hd0
          calc x 2 * d 0 = x 0 * d 2 := by linarith
            _ = (x 0 / d 0 * d 2) * d 0 := by field_simp [hd0]
      · have hd0_eq : d 0 = 0 := not_not.mp hd0
        by_cases hd1 : d 1 ≠ 0
        · refine ⟨x 1 / d 1, ?_⟩
          ext i; fin_cases i
          · change x 0 = x 1 / d 1 * d 0
            apply mul_right_cancel₀ hd1
            rw [hd0_eq, mul_zero, zero_mul]
            rw [hd0_eq, mul_zero] at hc2
            linarith
          · change x 1 = x 1 / d 1 * d 1
            exact (div_mul_cancel₀ _ hd1).symm
          · change x 2 = x 1 / d 1 * d 2
            apply mul_right_cancel₀ hd1
            calc x 2 * d 1 = x 1 * d 2 := by linarith
              _ = (x 1 / d 1 * d 2) * d 1 := by field_simp [hd1]
        · have hd1_eq : d 1 = 0 := not_not.mp hd1
          have hd2 : d 2 ≠ 0 := by
            intro hd2; apply hd; ext i; fin_cases i
            · exact hd0_eq
            · exact hd1_eq
            · exact hd2
          refine ⟨x 2 / d 2, ?_⟩
          ext i; fin_cases i
          · change x 0 = x 2 / d 2 * d 0
            apply mul_right_cancel₀ hd2
            rw [hd0_eq, mul_zero, zero_mul]
            rw [hd0_eq, mul_zero] at hc1
            linarith
          · change x 1 = x 2 / d 2 * d 1
            apply mul_right_cancel₀ hd2
            rw [hd1_eq, mul_zero, zero_mul]
            rw [hd1_eq, mul_zero] at hc0
            linarith
          · change x 2 = x 2 / d 2 * d 2
            exact (div_mul_cancel₀ _ hd2).symm

    have hExistsPerpNonzero : ∀ v' d : R3, d ≠ 0 →
        ∃ n : R3, n ≠ 0 ∧ inner ℝ n v' = 0 ∧ inner ℝ n d = 0 := by
      intro v' d hd
      by_cases hcr : crossR3 v' d ≠ 0
      · exact ⟨crossR3 v' d, hcr, hCrossOrthL v' d, hCrossOrthR v' d⟩
      · obtain ⟨c, rfl⟩ := hCollinearOfCrossZero v' d hd (not_not.mp hcr)
        by_cases hd01 : d 0 ≠ 0 ∨ d 1 ≠ 0
        · let e : R3 := BraidClosure.mkR3 0 0 1
          refine ⟨crossR3 e d, ?_, ?_, hCrossOrthR e d⟩
          · intro h0
            have hc0 : (crossR3 e d) 0 = 0 := congrArg (fun z : R3 => z 0) h0
            have hc1 : (crossR3 e d) 1 = 0 := congrArg (fun z : R3 => z 1) h0
            dsimp [crossR3, e] at hc0 hc1
            rw [hMkR3_0, hMkR3_1, hMkR3_2] at hc0 hc1
            rcases hd01 with hd0 | hd1
            · exact hd0 (by linarith)
            · exact hd1 (by linarith)
          · rw [inner_smul_right, hCrossOrthR e d, mul_zero]
        · have hd0_eq : d 0 = 0 := not_not.mp (not_or.mp hd01).1
          have hd1_eq : d 1 = 0 := not_not.mp (not_or.mp hd01).2
          have hd2 : d 2 ≠ 0 := by
            intro hd2; apply hd; ext i; fin_cases i
            · exact hd0_eq
            · exact hd1_eq
            · exact hd2
          let e : R3 := BraidClosure.mkR3 1 0 0
          refine ⟨crossR3 e d, ?_, ?_, hCrossOrthR e d⟩
          · intro h0
            have hc1 : (crossR3 e d) 1 = 0 := congrArg (fun z : R3 => z 1) h0
            dsimp [crossR3, e] at hc1
            rw [hMkR3_0, hMkR3_1, hMkR3_2] at hc1
            exact hd2 (by linarith)
          · rw [inner_smul_right, hCrossOrthR e d, mul_zero]

    have hMomentAvoid : ∀ (normals : List R3) (δ : ℝ),
        (∀ n ∈ normals, n ≠ 0) → 0 < δ →
        ∃ g : R3, (∀ i : Fin 3, |g i| < δ) ∧ ‖g‖ < δ ∧ ∀ n ∈ normals, inner ℝ n g ≠ 0 := by
      let tauBound : R3 → ℝ := fun n =>
        if n 0 ≠ 0 then |n 0| / (1 + |n 1| + |n 2|)
        else if n 1 ≠ 0 then |n 1| / (1 + |n 2|)
        else 1
      have hTauPos : ∀ n : R3, 0 < tauBound n := by
        intro n
        dsimp [tauBound]
        by_cases h0 : n 0 ≠ 0
        · simp only [h0, ↓reduceIte]
          exact div_pos (abs_pos.mpr h0) (by linarith [abs_nonneg (n 1), abs_nonneg (n 2)])
        · simp only [h0, ↓reduceIte]
          by_cases h1 : n 1 ≠ 0
          · simp only [h1, ↓reduceIte]
            exact div_pos (abs_pos.mpr h1) (by linarith [abs_nonneg (n 2)])
          · simp only [h1, ↓reduceIte]; norm_num
      intro normals δ hNe δ_pos
      let base : ℝ := min 1 (δ / 2)
      have hBasePos : 0 < base := lt_min (by norm_num) (by linarith)
      let M_t : ℝ := normals.foldr (fun n acc => min (tauBound n) acc) base
      have hMtProps : 0 < M_t ∧ M_t ≤ base ∧ ∀ n ∈ normals, M_t ≤ tauBound n := by
        dsimp [M_t]
        clear hNe
        induction normals with
        | nil => exact ⟨hBasePos, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
        | cons hd tl ih =>
          dsimp only [List.foldr_cons]
          refine ⟨lt_min (hTauPos hd) ih.1, le_trans (min_le_right _ _) ih.2.1, ?_⟩
          intro n hn
          rcases List.mem_cons.mp hn with rfl | htl
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih.2.2 n htl)
      let t_s : ℝ := M_t / 2
      have hts_pos : 0 < t_s := by dsimp [t_s]; linarith [hMtProps.1]
      have hts_lt_Mt : t_s < M_t := by dsimp [t_s]; linarith [hMtProps.1]
      have hts_lt1 : t_s < 1 := lt_of_lt_of_le hts_lt_Mt (le_trans hMtProps.2.1 (min_le_left _ _))
      have hts_lt_half : t_s < δ / 2 :=
        lt_of_lt_of_le hts_lt_Mt (le_trans hMtProps.2.1 (min_le_right _ _))
      let g : R3 := BraidClosure.mkR3 t_s (t_s ^ 2) (t_s ^ 3)
      have hts2_le : t_s ^ 2 ≤ t_s := by nlinarith
      have hts3_le : t_s ^ 3 ≤ t_s := by nlinarith
      have hg_coord : ∀ i : Fin 3, |g i| < δ / 2 := by
        intro i; fin_cases i
        · change |t_s| < δ / 2; rw [abs_of_pos hts_pos]; exact hts_lt_half
        · change |t_s ^ 2| < δ / 2; rw [abs_of_pos (pow_pos hts_pos 2)]; linarith
        · change |t_s ^ 3| < δ / 2; rw [abs_of_pos (pow_pos hts_pos 3)]; linarith
      refine ⟨g, fun i => lt_trans (hg_coord i) (by linarith), ?_, ?_⟩
      · have hnorm_sq : ‖g‖ ^ 2 = ∑ i : Fin 3, ‖g.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) g
        rw [Fin.sum_univ_three] at hnorm_sq
        have h0 : ‖g.ofLp 0‖ ^ 2 < (δ / 2) ^ 2 := by
          rw [Real.norm_eq_abs]; nlinarith [hg_coord 0, abs_nonneg (g 0)]
        have h1 : ‖g.ofLp 1‖ ^ 2 < (δ / 2) ^ 2 := by
          rw [Real.norm_eq_abs]; nlinarith [hg_coord 1, abs_nonneg (g 1)]
        have h2 : ‖g.ofLp 2‖ ^ 2 < (δ / 2) ^ 2 := by
          rw [Real.norm_eq_abs]; nlinarith [hg_coord 2, abs_nonneg (g 2)]
        nlinarith [norm_nonneg g]
      · intro n hn hZero
        have hn_ne := hNe n hn
        have hts_tau : t_s < tauBound n := lt_of_lt_of_le hts_lt_Mt (hMtProps.2.2 n hn)
        rw [hInnerR3] at hZero
        dsimp [g] at hZero
        rw [hMkR3_0, hMkR3_1, hMkR3_2] at hZero
        dsimp [tauBound] at hts_tau
        by_cases hn0 : n 0 ≠ 0
        · simp only [hn0, ↓reduceIte] at hts_tau
          have hden : 0 < 1 + |n 1| + |n 2| := by linarith [abs_nonneg (n 1), abs_nonneg (n 2)]
          have hmul_lt : t_s * (1 + |n 1| + |n 2|) < |n 0| := (lt_div_iff₀ hden).mp hts_tau
          have hquad : n 0 = -(n 1 * t_s + n 2 * t_s ^ 2) := by
            have : t_s * (n 0 + n 1 * t_s + n 2 * t_s ^ 2) = 0 := by linarith
            rcases mul_eq_zero.mp this with hts0 | hq
            · linarith
            · linarith
          have habs_eq : |n 0| = |n 1 * t_s + n 2 * t_s ^ 2| := by rw [hquad, abs_neg]
          have habs_le : |n 1 * t_s + n 2 * t_s ^ 2| ≤ t_s * (|n 1| + |n 2|) := by
            calc |n 1 * t_s + n 2 * t_s ^ 2|
                ≤ |n 1 * t_s| + |n 2 * t_s ^ 2| := abs_add_le _ _
              _ = |n 1| * t_s + |n 2| * t_s ^ 2 := by
                  rw [abs_mul, abs_mul, abs_of_pos hts_pos, abs_of_pos (pow_pos hts_pos 2)]
              _ ≤ |n 1| * t_s + |n 2| * t_s :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left hts2_le (abs_nonneg _))
              _ = t_s * (|n 1| + |n 2|) := by ring
          linarith
        · simp only [hn0, ↓reduceIte] at hts_tau
          have hn0_eq : n 0 = 0 := not_not.mp hn0
          by_cases hn1 : n 1 ≠ 0
          · simp only [hn1, ↓reduceIte] at hts_tau
            have hden : 0 < 1 + |n 2| := by linarith [abs_nonneg (n 2)]
            have hmul_lt : t_s * (1 + |n 2|) < |n 1| := (lt_div_iff₀ hden).mp hts_tau
            rw [hn0_eq, zero_mul, zero_add] at hZero
            have hlin : n 1 = -(n 2 * t_s) := by
              have : t_s ^ 2 * (n 1 + n 2 * t_s) = 0 := by linarith
              rcases mul_eq_zero.mp this with hts0 | hl
              · exfalso; exact ne_of_gt (pow_pos hts_pos 2) hts0
              · linarith
            have habs_eq : |n 1| = |n 2| * t_s := by
              rw [hlin, abs_neg, abs_mul, abs_of_pos hts_pos]
            linarith
          · have hn1_eq : n 1 = 0 := not_not.mp hn1
            have hn2 : n 2 ≠ 0 := by
              intro hn2; apply hn_ne; ext i; fin_cases i
              · exact hn0_eq
              · exact hn1_eq
              · exact hn2
            rw [hn0_eq, hn1_eq] at hZero
            have : n 2 * t_s ^ 3 = 0 := by linarith
            exact mul_ne_zero hn2 (ne_of_gt (pow_pos hts_pos 3)) this

    have hContBary1 : ∀ T : Tet3, Continuous (tetBary1 T) := fun T =>
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hContBary2 : ∀ T : Tet3, Continuous (tetBary2 T) := fun T =>
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hContBary3 : ∀ T : Tet3, Continuous (tetBary3 T) := fun T =>
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hContBary0 : ∀ T : Tet3, Continuous (tetBary0 T) := fun T =>
      (((continuous_const.sub (hContBary1 T)).sub (hContBary2 T)).sub (hContBary3 T))

    have hBwdBary : ∀ t ∈ K₁.tets, ∀ a b c d : Fin K₁.n,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ({a, b, c, d} : Finset (Fin K₁.n)) = tetFinset t →
        ∀ y : R3,
        let T : Tet3 := (K₁.pos a, K₁.pos b, K₁.pos c, K₁.pos d)
        0 ≤ tetBary0 T y → 0 ≤ tetBary1 T y → 0 ≤ tetBary2 T y → 0 ≤ tetBary3 T y →
        ∃ w ∈ simplexCarrier K₁.n (tetFinset t),
          w a = tetBary0 T y ∧ w b = tetBary1 T y ∧ w c = tetBary2 T y ∧ w d = tetBary3 T y ∧
          K₁.geomMap w = y := by
      intro t ht a b c d hab hac had hbc hbd hcd hEq y T hb0 hb1 hb2 hb3
      have hD := hTetDetNeZero t ht a b c d hab hac had hbc hbd hcd hEq
      let w : Fin K₁.n → ℝ := fun i =>
        if i = a then tetBary0 T y
        else if i = b then tetBary1 T y
        else if i = c then tetBary2 T y
        else if i = d then tetBary3 T y
        else 0
      have hwa : w a = tetBary0 T y := by simp [w]
      have hwb : w b = tetBary1 T y := by simp [w, hab.symm]
      have hwc : w c = tetBary2 T y := by simp [w, hac.symm, hbc.symm]
      have hwd : w d = tetBary3 T y := by simp [w, had.symm, hbd.symm, hcd.symm]
      have hw_out : ∀ i : Fin K₁.n, i ∉ tetFinset t → w i = 0 := by
        intro i hi
        rw [← hEq] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [w, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
      have hw_simp : w ∈ simplexCarrier K₁.n (tetFinset t) := by
        refine ⟨?_, ?_, hw_out⟩
        · intro i; dsimp [w]; split_ifs <;> linarith
        · have hSub : ({a, b, c, d} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hSub (fun i _ hi => hw_out i (hEq ▸ hi)),
              Finset.sum_insert (by simp [hab, hac, had]),
              Finset.sum_insert (by simp [hbc, hbd]),
              Finset.sum_pair hcd, hwa, hwb, hwc, hwd]
          unfold tetBary0; ring
      refine ⟨w, hw_simp, hwa, hwb, hwc, hwd, ?_⟩
      unfold CombMan3.geomMap
      have hSub : ({a, b, c, d} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hSub (fun i _ hi => by rw [hw_out i (hEq ▸ hi), zero_smul]),
          Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_pair hcd, hwa, hwb, hwc, hwd]
      calc tetBary0 T y • K₁.pos a +
            (tetBary1 T y • K₁.pos b + (tetBary2 T y • K₁.pos c + tetBary3 T y • K₁.pos d))
          = tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
              tetBary3 T y • T.2.2.2 := by dsimp [T]; abel
        _ = y := hTetBaryReconstruct T y hD

    let p_u : R3 := K₁.pos u
    let S_u : Set R3 := K₁.geomMap '' (K₁.closedStar u)
    have hClosed_Su : IsClosed S_u := by
      let S_tets_u : Set (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
        {t₁ | t₁ ∈ K₁.tets ∧ u ∈ tetFinset t₁}
      have hFin_Stets : S_tets_u.Finite :=
        (List.finite_toSet K₁.tets).subset (fun _ ht => ht.1)
      have hEq : S_u = ⋃ t₁ ∈ S_tets_u, K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
        ext y
        simp only [S_u, CombMan3.closedStar, Set.mem_image, Set.mem_ofPred_eq,
          Set.mem_iUnion, S_tets_u]
        constructor
        · rintro ⟨w, ⟨t₁, ht₁, hu_t₁, hw⟩, rfl⟩
          exact ⟨t₁, ⟨ht₁, hu_t₁⟩, w, hw, rfl⟩
        · rintro ⟨t₁, ⟨ht₁, hu_t₁⟩, w, hw, rfl⟩
          exact ⟨w, ⟨t₁, ht₁, hu_t₁, hw⟩, rfl⟩
      rw [hEq]
      exact hFin_Stets.isClosed_biUnion fun t₁ _ => ((hCompSimp _).image hContGeom).isClosed

    have hd_ne : ∀ w ∈ lkVerts, K₁.pos w - p_u ≠ 0 := by
      intro w hw hsub
      obtain ⟨f, hf_lk, hw_f⟩ := (hMemLkVerts w).mp hw
      obtain ⟨t₁, ht₁_filt, rfl⟩ := List.mem_map.mp hf_lk
      rw [List.mem_filter] at ht₁_filt
      have ht₁ := ht₁_filt.1
      have hu_t₁ : u ∈ tetFinset t₁ := of_decide_eq_true ht₁_filt.2
      have hw_t₁ : w ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hw_f).1
      have hwu_ne : w ≠ u := fun heq =>
        (Finset.mem_sdiff.mp hw_f).2 (Finset.mem_singleton.mpr heq)
      have he_w_star : eVert w ∈ K₁.closedStar u :=
        ⟨t₁, ht₁, hu_t₁, hMemSimpVert (tetFinset t₁) w hw_t₁⟩
      have hpos_eq : K₁.pos w = K₁.pos u := sub_eq_zero.mp hsub
      have hweq : eVert w = eVert u :=
        hInjStar u he_w_star he_u_star ((hGeomVert w).trans (hpos_eq.trans (hGeomVert u).symm))
      have : eVert w u = eVert u u := congrFun hweq u
      simp [eVert, hwu_ne.symm] at this

    let BadLines : Set R3 := {x : R3 | ∃ w ∈ lkVerts, ∃ c : ℝ, x = c • (K₁.pos w - p_u)}
    let U : Set R3 := openCube3 ρ \ BadLines
    have hZeroNotU : (0 : R3) ∉ U := by
      intro h0
      obtain ⟨w₀, hw₀⟩ := hLkVertsNe
      exact h0.2 ⟨w₀, hw₀, 0, by simp⟩

    classical
    have hPreconn_U : IsPreconnected U := by
      have hConvOpenCube : Convex ℝ (openCube3 ρ) := by
        intro x hx y hy a b ha hb hab i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |a * x i + b * y i|
            ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ < a * ρ + b * ρ := by
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · have hb1 : b = 1 := by linarith
                rw [zero_mul, zero_add, zero_mul, zero_add, hb1, one_mul, one_mul]
                exact hy i
              · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha_pos)
                  (mul_le_mul_of_nonneg_left (le_of_lt (hy i)) hb)
          _ = ρ := by rw [← add_mul, hab, one_mul]
      intro A B hOpenA hOpenB hSubAB ⟨x, hxU, hxA⟩ ⟨y, hyU, hyB⟩
      have hCrX : ∀ w ∈ lkVerts, crossR3 x (K₁.pos w - p_u) ≠ 0 := by
        intro w hw h0
        obtain ⟨c, hc⟩ := hCollinearOfCrossZero x (K₁.pos w - p_u) (hd_ne w hw) h0
        exact hxU.2 ⟨w, hw, c, hc⟩
      have hCrY : ∀ w ∈ lkVerts, crossR3 y (K₁.pos w - p_u) ≠ 0 := by
        intro w hw h0
        obtain ⟨c, hc⟩ := hCollinearOfCrossZero y (K₁.pos w - p_u) (hd_ne w hw) h0
        exact hyU.2 ⟨w, hw, c, hc⟩
      let normalsXY : List R3 :=
        (lkVerts.toList.map (fun w => crossR3 x (K₁.pos w - p_u))) ++
        (lkVerts.toList.map (fun w => crossR3 y (K₁.pos w - p_u)))
      have hNormXY_ne : ∀ n ∈ normalsXY, n ≠ 0 := by
        intro n hn
        rcases List.mem_append.mp hn with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨w, hw, rfl⟩
          exact hCrX w (Finset.mem_toList.mp hw)
        · rcases List.mem_map.mp h2 with ⟨w, hw, rfl⟩
          exact hCrY w (Finset.mem_toList.mp hw)
      obtain ⟨z, hz_coord, _, hz_avoid⟩ := hMomentAvoid normalsXY ρ hNormXY_ne hρ_pos
      have hz_cube : z ∈ openCube3 ρ := hz_coord
      have hSegXZ : segment ℝ x z ⊆ U := by
        intro q hq
        refine ⟨hConvOpenCube.segment_subset hxU.1 hz_cube hq, ?_⟩
        rintro ⟨w, hw, c, hq_eq⟩
        rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
        let n_wx := crossR3 x (K₁.pos w - p_u)
        have hn_mem : n_wx ∈ normalsXY :=
          List.mem_append_left _ (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩)
        have hInEq : inner ℝ n_wx (a • x + b • z) = inner ℝ n_wx (c • (K₁.pos w - p_u)) :=
          congrArg (inner ℝ n_wx) hq_eq
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            hCrossOrthL x _, hCrossOrthR x _, mul_zero, zero_add, mul_zero] at hInEq
        have hb0 : b = 0 := (mul_eq_zero.mp hInEq).resolve_right (hz_avoid n_wx hn_mem)
        have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero] at hq_eq
        exact hxU.2 ⟨w, hw, c, hq_eq⟩
      have hSegZY : segment ℝ z y ⊆ U := by
        intro q hq
        rw [segment_symm] at hq
        refine ⟨hConvOpenCube.segment_subset hyU.1 hz_cube hq, ?_⟩
        rintro ⟨w, hw, c, hq_eq⟩
        rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
        let n_wy := crossR3 y (K₁.pos w - p_u)
        have hn_mem : n_wy ∈ normalsXY :=
          List.mem_append_right _ (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩)
        have hInEq : inner ℝ n_wy (a • y + b • z) = inner ℝ n_wy (c • (K₁.pos w - p_u)) :=
          congrArg (inner ℝ n_wy) hq_eq
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            hCrossOrthL y _, hCrossOrthR y _, mul_zero, zero_add, mul_zero] at hInEq
        have hb0 : b = 0 := (mul_eq_zero.mp hInEq).resolve_right (hz_avoid n_wy hn_mem)
        have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero] at hq_eq
        exact hyU.2 ⟨w, hw, c, hq_eq⟩
      let P_xy : Set R3 := segment ℝ x z ∪ segment ℝ z y
      have hSubP : P_xy ⊆ U := Set.union_subset hSegXZ hSegZY
      have hPreP : IsPreconnected P_xy :=
        (convex_segment x z).isPreconnected.union z
          (right_mem_segment ℝ x z) (left_mem_segment ℝ z y) (convex_segment z y).isPreconnected
      obtain ⟨q, hqP, hqAB⟩ := hPreP A B hOpenA hOpenB (Set.Subset.trans hSubP hSubAB)
        ⟨x, Or.inl (left_mem_segment ℝ x z), hxA⟩
        ⟨y, Or.inr (right_mem_segment ℝ z y), hyB⟩
      exact ⟨q, hSubP hqP, hqAB⟩

    have hApproxInU : ∀ v' ∈ openCube3 ρ, ∀ ε : ℝ, 0 < ε → ∃ u' ∈ U, ‖u' - v'‖ < ε := by
      intro v' hv' ε hε
      let δ_c : ℝ := min ((ρ - |v' 0|) / 2) (min ((ρ - |v' 1|) / 2) ((ρ - |v' 2|) / 2))
      have hδc_pos : 0 < δ_c :=
        lt_min (by linarith [hv' 0]) (lt_min (by linarith [hv' 1]) (by linarith [hv' 2]))
      let δ : ℝ := min ε δ_c
      have hδ_pos : 0 < δ := lt_min hε hδc_pos
      let chooseN : {w // w ∈ lkVerts} → R3 := fun ⟨w, hw⟩ =>
        Classical.choose (hExistsPerpNonzero v' (K₁.pos w - p_u) (hd_ne w hw))
      have hChooseProps : ∀ x : {w // w ∈ lkVerts},
          chooseN x ≠ 0 ∧ inner ℝ (chooseN x) v' = 0 ∧
          inner ℝ (chooseN x) (K₁.pos x.1 - p_u) = 0 :=
        fun ⟨w, hw⟩ => Classical.choose_spec (hExistsPerpNonzero v' (K₁.pos w - p_u) (hd_ne w hw))
      let normalsV : List R3 := lkVerts.attach.toList.map chooseN
      have hNormV_ne : ∀ n ∈ normalsV, n ≠ 0 := by
        intro n hn
        rcases List.mem_map.mp hn with ⟨x, _, rfl⟩
        exact (hChooseProps x).1
      obtain ⟨g, hg_coord, hg_norm, hg_avoid⟩ := hMomentAvoid normalsV δ hNormV_ne hδ_pos
      refine ⟨v' + g, ⟨?_, ?_⟩, ?_⟩
      · intro i; fin_cases i
        · change |(v' + g) 0| < ρ
          have hgi : |g 0| < δ_c := lt_of_lt_of_le (hg_coord 0) (min_le_right _ _)
          have habs : |(v' + g) 0| ≤ |v' 0| + |g 0| := abs_add_le (v' 0) (g 0)
          have : δ_c ≤ (ρ - |v' 0|) / 2 := min_le_left _ _
          linarith
        · change |(v' + g) 1| < ρ
          have hgi : |g 1| < δ_c := lt_of_lt_of_le (hg_coord 1) (min_le_right _ _)
          have habs : |(v' + g) 1| ≤ |v' 1| + |g 1| := abs_add_le (v' 1) (g 1)
          have : δ_c ≤ (ρ - |v' 1|) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith
        · change |(v' + g) 2| < ρ
          have hgi : |g 2| < δ_c := lt_of_lt_of_le (hg_coord 2) (min_le_right _ _)
          have habs : |(v' + g) 2| ≤ |v' 2| + |g 2| := abs_add_le (v' 2) (g 2)
          have : δ_c ≤ (ρ - |v' 2|) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith
      · rintro ⟨w, hw, c, heq⟩
        let xw : {x // x ∈ lkVerts} := ⟨w, hw⟩
        have hmem : chooseN xw ∈ normalsV :=
          List.mem_map.mpr ⟨xw, Finset.mem_toList.mpr (Finset.mem_attach _ xw), rfl⟩
        have hIn := congrArg (inner ℝ (chooseN xw)) heq
        rw [inner_add_right, inner_smul_right, (hChooseProps xw).2.1,
            (hChooseProps xw).2.2, zero_add, mul_zero] at hIn
        exact hg_avoid (chooseN xw) hmem hIn
      · rw [add_sub_cancel_left]
        exact lt_of_lt_of_le hg_norm (min_le_left _ _)

    have hClosU : closedCube3 ρ ⊆ closure U := by
      intro v hv
      rw [mem_closure_iff]
      intro O hOpenO hvO
      obtain ⟨ε, hε, hBallO⟩ := Metric.isOpen_iff.mp hOpenO v hvO
      let η : ℝ := min (1 / 2) (ε / (4 * (‖v‖ + 1)))
      have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith [norm_nonneg v]))
      have hη_le1 : η ≤ 1 / 2 := min_le_left _ _
      have hη_le2 : η ≤ ε / (4 * (‖v‖ + 1)) := min_le_right _ _
      let v' : R3 := (1 - η) • v
      have hv'_cube : v' ∈ openCube3 ρ := by
        intro i
        change |(1 - η) * v i| < ρ
        rw [abs_mul, abs_of_pos (by linarith)]
        have hvi : |v i| ≤ ρ := hv i
        nlinarith
      have hv'_dist : ‖v' - v‖ < ε / 2 := by
        have hrew : v' - v = (-η) • v := by
          ext i; simp only [v', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
        have := (le_div_iff₀ (by linarith [norm_nonneg v] : 0 < 4 * (‖v‖ + 1))).mp hη_le2
        nlinarith [norm_nonneg v]
      obtain ⟨u', hu'U, hu'Dist⟩ := hApproxInU v' hv'_cube (ε / 2) (by linarith)
      refine ⟨u', hBallO ?_, hu'U⟩
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖u' - v‖ = ‖(u' - v') + (v' - v)‖ := by abel_nf
        _ ≤ ‖u' - v'‖ + ‖v' - v‖ := norm_add_le _ _
        _ < ε := by linarith

    let O_in : Set R3 := {v : R3 | p_u + v ∈ interior S_u}
    let O_out : Set R3 := {v : R3 | p_u + v ∉ S_u}
    have hOpen_Oin : IsOpen O_in :=
      isOpen_interior.preimage (continuous_const.add continuous_id)
    have hOpen_Oout : IsOpen O_out :=
      hClosed_Su.isOpen_compl.preimage (continuous_const.add continuous_id)
    have hDisj_O : Disjoint O_in O_out := by
      rw [Set.disjoint_left]
      exact fun _ hvin hvout => hvout (interior_subset hvin)

    have hU_union : U ⊆ O_in ∪ O_out := by
      intro v hvU
      by_cases hy_in : p_u + v ∈ S_u
      · left
        change p_u + v ∈ interior S_u
        let y₀ : R3 := p_u + v
        rcases hy_in with ⟨z, ⟨t₁, ht₁, hu_t₁, hz_simp⟩, hz_geom⟩
        let σ : Finset (Fin K₁.n) := (tetFinset t₁).filter (fun i => 0 < z i)
        have hσ_sub : σ ⊆ tetFinset t₁ := Finset.filter_subset _ _
        have hz_out_σ : ∀ i : Fin K₁.n, i ∉ σ → z i = 0 := by
          intro i hi
          by_cases hit : i ∈ tetFinset t₁
          · have hnp : ¬ (0 < z i) := fun hp => hi (Finset.mem_filter.mpr ⟨hit, hp⟩)
            linarith [hz_simp.1 i]
          · exact hz_simp.2.2 i hit
        have hz_simp_σ : z ∈ simplexCarrier K₁.n σ := ⟨hz_simp.1, hz_simp.2.1, hz_out_σ⟩
        have hu_in_σ : u ∈ σ := by
          by_contra hu_not
          have hsub_opp : σ ⊆ tetFinset t₁ \ {u} := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hσ_sub hx, Finset.notMem_singleton.mpr (fun h => hu_not (h ▸ hx))⟩
          have hy_opp : y₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u}) :=
            ⟨z, hSimpMono hsub_opp hz_simp_σ, hz_geom⟩
          have hy_cube : y₀ - K₁.pos u ∈ closedCube3 ρ := by
            intro k
            have hk : v k = (y₀ - K₁.pos u) k := by dsimp [y₀, p_u]; ring
            rw [← hk]
            exact le_of_lt (hvU.1 k)
          exact Set.disjoint_left.mp (hDisj_opp t₁ ht₁ hu_t₁) hy_cube hy_opp
        have hσ_card_le4 : σ.card ≤ 4 := by
          calc σ.card ≤ (tetFinset t₁).card := Finset.card_le_card hσ_sub
            _ = 4 := (hTetCard4 t₁ ht₁).2.2.2.2.2.2
        have hσ_card_pos : 1 ≤ σ.card := Finset.card_pos.mpr ⟨u, hu_in_σ⟩
        have hσ_ne1 : σ.card ≠ 1 := by
          intro hc1
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
          have hux : u = x := Finset.mem_singleton.mp (hx_eq ▸ hu_in_σ)
          subst hux
          have hzu1 : z u = 1 := by
            have h1 := hz_simp_σ.2.1
            rw [← Finset.sum_subset (Finset.subset_univ σ) (fun i _ hi => hz_out_σ i hi),
                hx_eq, Finset.sum_singleton] at h1
            exact h1
          have hzeq : z = eVert u := by
            ext i
            by_cases hiu : i = u
            · subst hiu; simp [eVert, hzu1]
            · rw [hz_out_σ i (by rw [hx_eq]; simp [hiu])]
              simp [eVert, hiu]
          rw [hzeq, hGeomVert u] at hz_geom
          have hv0 : v = 0 := by
            ext k
            have := congrArg (fun q : R3 => q k) hz_geom
            dsimp [y₀, p_u] at this; simp at this ⊢; linarith
          exact hZeroNotU (hv0 ▸ hvU)
        have hσ_ne2 : σ.card ≠ 2 := by
          intro hc2
          have herase1 : (σ.erase u).card = 1 := by
            rw [Finset.card_erase_of_mem hu_in_σ, hc2]
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase1
          have hu_ne_w : u ≠ w := by
            intro heq; subst heq
            exact Finset.notMem_erase u σ (hw_eq ▸ Finset.mem_singleton_self u)
          have hσ_eq : σ = {u, w} := by rw [← Finset.insert_erase hu_in_σ, hw_eq]
          have hw_in_σ : w ∈ σ := hσ_eq ▸ by simp
          have hw_lk : w ∈ lkVerts := by
            rw [hMemLkVerts]
            refine ⟨tetFinset t₁ \ {u}, List.mem_map.mpr ⟨t₁,
              List.mem_filter.mpr ⟨ht₁, decide_eq_true hu_t₁⟩, rfl⟩, ?_⟩
            exact Finset.mem_sdiff.mpr ⟨hσ_sub hw_in_σ, Finset.notMem_singleton.mpr hu_ne_w.symm⟩
          have hSumUW : z u + z w = 1 := by
            have h1 := hz_simp_σ.2.1
            rw [← Finset.sum_subset (Finset.subset_univ σ) (fun i _ hi => hz_out_σ i hi),
                hσ_eq, Finset.sum_pair hu_ne_w] at h1
            exact h1
          have hGeomUW : K₁.geomMap z = z u • p_u + z w • K₁.pos w := by
            unfold CombMan3.geomMap
            rw [← Finset.sum_subset (Finset.subset_univ σ)
                (fun i _ hi => by rw [hz_out_σ i hi, zero_smul]),
                hσ_eq, Finset.sum_pair hu_ne_w]
          have hv_eq : v = z w • (K₁.pos w - p_u) := by
            ext k
            have hgk := congrArg (fun q : R3 => q k) (hz_geom.symm.trans hGeomUW)
            change p_u k + v k = z u * p_u k + z w * K₁.pos w k at hgk
            change v k = z w * (K₁.pos w k - p_u k)
            have hzu : z u = 1 - z w := by linarith
            rw [hzu] at hgk
            linarith
          exact hvU.2 ⟨w, hw_lk, z w, hv_eq⟩

        have hCard3or4 : σ.card = 4 ∨ σ.card = 3 := by omega
        rcases hCard3or4 with hc4 | hc3
        · have hσ_eq_tet : σ = tetFinset t₁ :=
            Finset.eq_of_subset_of_card_le hσ_sub (by rw [hc4, (hTetCard4 t₁ ht₁).2.2.2.2.2.2])
          obtain ⟨hx01, hx02, hx03, hx12, hx13, hx23, _⟩ := hTetCard4 t₁ ht₁
          let T₁ : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
          have hBaryEq := hFwdBary t₁ ht₁ t₁.1 t₁.2.1 t₁.2.2.1 t₁.2.2.2
            hx01 hx02 hx03 hx12 hx13 hx23 rfl z hz_simp
          dsimp only [T₁] at hBaryEq
          rw [hz_geom] at hBaryEq
          have hz0_pos : 0 < z t₁.1 := by
            have hm : t₁.1 ∈ σ := by rw [hσ_eq_tet]; simp [tetFinset]
            exact (Finset.mem_filter.mp hm).2
          have hz1_pos : 0 < z t₁.2.1 := by
            have hm : t₁.2.1 ∈ σ := by rw [hσ_eq_tet]; simp [tetFinset]
            exact (Finset.mem_filter.mp hm).2
          have hz2_pos : 0 < z t₁.2.2.1 := by
            have hm : t₁.2.2.1 ∈ σ := by rw [hσ_eq_tet]; simp [tetFinset]
            exact (Finset.mem_filter.mp hm).2
          have hz3_pos : 0 < z t₁.2.2.2 := by
            have hm : t₁.2.2.2 ∈ σ := by rw [hσ_eq_tet]; simp [tetFinset]
            exact (Finset.mem_filter.mp hm).2
          let W : Set R3 := {y : R3 | 0 < tetBary0 T₁ y ∧ 0 < tetBary1 T₁ y ∧
            0 < tetBary2 T₁ y ∧ 0 < tetBary3 T₁ y}
          have hOpenW : IsOpen W :=
            (isOpen_lt continuous_const (hContBary0 T₁)).inter
              ((isOpen_lt continuous_const (hContBary1 T₁)).inter
                ((isOpen_lt continuous_const (hContBary2 T₁)).inter
                  (isOpen_lt continuous_const (hContBary3 T₁))))
          refine mem_interior.mpr ⟨W, ?_, hOpenW, ?_⟩
          · intro y hyW
            obtain ⟨w_y, hw_y_simp, _, _, _, _, hw_y_eq⟩ :=
              hBwdBary t₁ ht₁ t₁.1 t₁.2.1 t₁.2.2.1 t₁.2.2.2 hx01 hx02 hx03 hx12 hx13 hx23 rfl y
                (le_of_lt hyW.1) (le_of_lt hyW.2.1) (le_of_lt hyW.2.2.1) (le_of_lt hyW.2.2.2)
            exact ⟨w_y, ⟨t₁, ht₁, hu_t₁, hw_y_simp⟩, hw_y_eq⟩
          · exact ⟨by linarith [hBaryEq.1], by linarith [hBaryEq.2.1],
              by linarith [hBaryEq.2.2.1], by linarith [hBaryEq.2.2.2]⟩
        · have hσ_simp_of : K₁.isSimplexOf σ := ⟨⟨u, hu_in_σ⟩, t₁, ht₁, hσ_sub⟩
          have hLen2 : (K₁.tets.filter (fun t => decide (σ ⊆ tetFinset t))).length = 2 := by
            rcases hFaceDeg σ hc3 hσ_simp_of with h1 | h2
            · exfalso; exact hNoBdry ⟨σ, ⟨hc3, h1⟩, hu_in_σ⟩
            · exact h2
          have hNodupTets : K₁.tets.Nodup := hTetsNodup.of_map tetFinset
          let L_σ := K₁.tets.filter (fun t => decide (σ ⊆ tetFinset t))
          change L_σ.length = 2 at hLen2
          have hNodupL : L_σ.Nodup := hNodupTets.filter _
          obtain ⟨t_a, t_b, hL_eq⟩ : ∃ t_a t_b, L_σ = [t_a, t_b] := by
            cases hL : L_σ with
            | nil => rw [hL] at hLen2; simp at hLen2
            | cons a tl =>
              cases htl : tl with
              | nil => rw [hL, htl] at hLen2; simp at hLen2
              | cons b tl2 =>
                cases htl2 : tl2 with
                | nil => exact ⟨a, b, rfl⟩
                | cons c tl3 =>
                  rw [hL, htl, htl2] at hLen2
                  simp at hLen2
          have hta_filt : t_a ∈ L_σ := by rw [hL_eq]; simp
          have htb_filt : t_b ∈ L_σ := by rw [hL_eq]; simp
          have htab_ne : t_a ≠ t_b := by
            rw [hL_eq, List.nodup_cons] at hNodupL
            simpa using hNodupL.1
          rw [List.mem_filter] at hta_filt htb_filt
          have hta_mem : t_a ∈ K₁.tets := hta_filt.1
          have htb_mem : t_b ∈ K₁.tets := htb_filt.1
          have hσ_sub_a : σ ⊆ tetFinset t_a := of_decide_eq_true hta_filt.2
          have hσ_sub_b : σ ⊆ tetFinset t_b := of_decide_eq_true htb_filt.2
          have hTetSetNe : tetFinset t_a ≠ tetFinset t_b := fun hEqSet =>
            htab_ne (List.inj_on_of_nodup_map hTetsNodup hta_mem htb_mem hEqSet)

          have hEraseCard2 : (σ.erase u).card = 2 := by
            rw [Finset.card_erase_of_mem hu_in_σ, hc3]
          obtain ⟨v₁, v₂, hv12_ne, hEraseEq⟩ := Finset.card_eq_two.mp hEraseCard2
          have hu_ne_v1 : u ≠ v₁ := by
            intro h; rw [← h] at hEraseEq
            exact Finset.notMem_erase u σ (hEraseEq ▸ by simp)
          have hu_ne_v2 : u ≠ v₂ := by
            intro h; rw [← h] at hEraseEq
            exact Finset.notMem_erase u σ (hEraseEq ▸ by simp)
          have hσ_eq : σ = {u, v₁, v₂} := by
            rw [← Finset.insert_erase hu_in_σ, hEraseEq]
          have hv1_pos : 0 < z v₁ := by
            have hm : v₁ ∈ σ := by rw [hσ_eq]; simp
            exact (Finset.mem_filter.mp hm).2
          have hv2_pos : 0 < z v₂ := by
            have hm : v₂ ∈ σ := by rw [hσ_eq]; simp
            exact (Finset.mem_filter.mp hm).2
          have hu_pos : 0 < z u := (Finset.mem_filter.mp hu_in_σ).2

          have hSdiffA1 : (tetFinset t_a \ σ).card = 1 := by
            have h := Finset.card_sdiff_add_card_eq_card hσ_sub_a
            rw [hc3, (hTetCard4 t_a hta_mem).2.2.2.2.2.2] at h; omega
          obtain ⟨w_a, hwa_eq⟩ := Finset.card_eq_one.mp hSdiffA1
          have hwa_sdiff : w_a ∈ tetFinset t_a \ σ := hwa_eq ▸ Finset.mem_singleton_self w_a
          have hwa_not_σ : w_a ∉ σ := (Finset.mem_sdiff.mp hwa_sdiff).2
          have hTetAEq : ({u, v₁, v₂, w_a} : Finset (Fin K₁.n)) = tetFinset t_a := by
            ext x; constructor
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl | rfl | rfl)
              · exact hσ_sub_a hu_in_σ
              · exact hσ_sub_a (hσ_eq ▸ by simp)
              · exact hσ_sub_a (hσ_eq ▸ by simp)
              · exact (Finset.mem_sdiff.mp hwa_sdiff).1
            · intro hx
              by_cases hxσ : x ∈ σ
              · rw [hσ_eq] at hxσ
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ ⊢
                rcases hxσ with rfl | rfl | rfl <;> simp
              · have hxs : x ∈ tetFinset t_a \ σ := Finset.mem_sdiff.mpr ⟨hx, hxσ⟩
                rw [hwa_eq, Finset.mem_singleton] at hxs; subst hxs; simp

          have hSdiffB1 : (tetFinset t_b \ σ).card = 1 := by
            have h := Finset.card_sdiff_add_card_eq_card hσ_sub_b
            rw [hc3, (hTetCard4 t_b htb_mem).2.2.2.2.2.2] at h; omega
          obtain ⟨w_b, hwb_eq⟩ := Finset.card_eq_one.mp hSdiffB1
          have hwb_sdiff : w_b ∈ tetFinset t_b \ σ := hwb_eq ▸ Finset.mem_singleton_self w_b
          have hwb_not_σ : w_b ∉ σ := (Finset.mem_sdiff.mp hwb_sdiff).2
          have hTetBEq : ({u, v₁, v₂, w_b} : Finset (Fin K₁.n)) = tetFinset t_b := by
            ext x; constructor
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl | rfl | rfl)
              · exact hσ_sub_b hu_in_σ
              · exact hσ_sub_b (hσ_eq ▸ by simp)
              · exact hσ_sub_b (hσ_eq ▸ by simp)
              · exact (Finset.mem_sdiff.mp hwb_sdiff).1
            · intro hx
              by_cases hxσ : x ∈ σ
              · rw [hσ_eq] at hxσ
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ ⊢
                rcases hxσ with rfl | rfl | rfl <;> simp
              · have hxs : x ∈ tetFinset t_b \ σ := Finset.mem_sdiff.mpr ⟨hx, hxσ⟩
                rw [hwb_eq, Finset.mem_singleton] at hxs; subst hxs; simp

          have hwab_ne : w_a ≠ w_b := fun heq => by
            apply hTetSetNe; rw [← hTetAEq, ← hTetBEq, heq]
          have hu_ne_wa : u ≠ w_a := fun h => hwa_not_σ (h ▸ hu_in_σ)
          have hv1_ne_wa : v₁ ≠ w_a := fun h => hwa_not_σ (h ▸ (hσ_eq ▸ by simp))
          have hv2_ne_wa : v₂ ≠ w_a := fun h => hwa_not_σ (h ▸ (hσ_eq ▸ by simp))
          have hu_ne_wb : u ≠ w_b := fun h => hwb_not_σ (h ▸ hu_in_σ)
          have hv1_ne_wb : v₁ ≠ w_b := fun h => hwb_not_σ (h ▸ (hσ_eq ▸ by simp))
          have hv2_ne_wb : v₂ ≠ w_b := fun h => hwb_not_σ (h ▸ (hσ_eq ▸ by simp))

          let T_a : Tet3 := (p_u, K₁.pos v₁, K₁.pos v₂, K₁.pos w_a)
          let T_b : Tet3 := (p_u, K₁.pos v₁, K₁.pos v₂, K₁.pos w_b)
          have hDetANe : tetDet T_a ≠ 0 :=
            hTetDetNeZero t_a hta_mem u v₁ v₂ w_a hu_ne_v1 hu_ne_v2 hu_ne_wa hv12_ne hv1_ne_wa hv2_ne_wa hTetAEq
          have hDetBNe : tetDet T_b ≠ 0 :=
            hTetDetNeZero t_b htb_mem u v₁ v₂ w_b hu_ne_v1 hu_ne_v2 hu_ne_wb hv12_ne hv1_ne_wb hv2_ne_wb hTetBEq
          let N_σ : R3 := tetNormal3 T_a
          have hNorm3Eq : tetNormal3 T_b = N_σ := rfl
          have hNσ_ne : N_σ ≠ 0 := by
            intro h0
            have hb3_1 : tetBary3 T_a (K₁.pos w_a) = 1 := by
              simpa using (hTetBaryOfAffine T_a 0 0 0 1 hDetANe (by norm_num)).2.2.2
            unfold tetBary3 at hb3_1
            change inner ℝ N_σ (K₁.pos w_a - p_u) / tetDet T_a = 1 at hb3_1
            rw [h0, inner_zero_left, zero_div] at hb3_1
            norm_num at hb3_1
          have hInnerNσPos : 0 < inner ℝ N_σ N_σ := real_inner_self_pos.mpr hNσ_ne

          have hBaryA0 := hFwdBary t_a hta_mem u v₁ v₂ w_a
            hu_ne_v1 hu_ne_v2 hu_ne_wa hv12_ne hv1_ne_wa hv2_ne_wa hTetAEq
            z (hSimpMono hσ_sub_a hz_simp_σ)
          have hBaryB0 := hFwdBary t_b htb_mem u v₁ v₂ w_b
            hu_ne_v1 hu_ne_v2 hu_ne_wb hv12_ne hv1_ne_wb hv2_ne_wb hTetBEq
            z (hSimpMono hσ_sub_b hz_simp_σ)
          dsimp only [T_a] at hBaryA0
          dsimp only [T_b] at hBaryB0
          rw [hz_geom] at hBaryA0 hBaryB0
          have hInnerY0 : inner ℝ N_σ (y₀ - p_u) = 0 := by
            have hb3 := hBaryA0.2.2.2
            rw [hz_out_σ w_a hwa_not_σ] at hb3
            unfold tetBary3 at hb3
            exact (div_eq_zero_iff.mp hb3).resolve_right hDetANe

          have hDetOppSign : tetDet T_a * tetDet T_b < 0 := by
            by_contra hNotNeg
            have hProdPos : 0 < tetDet T_a * tetDet T_b :=
              lt_of_le_of_ne (not_lt.mp hNotNeg) (mul_ne_zero hDetANe hDetBNe).symm
            let γ : ℝ → R3 := fun s => y₀ + s • (tetDet T_a • N_σ)
            have hContγ : Continuous γ :=
              continuous_const.add (continuous_id.smul continuous_const)
            let W₀ : Set R3 := {y : R3 |
              0 < tetBary0 T_a y ∧ 0 < tetBary1 T_a y ∧ 0 < tetBary2 T_a y ∧
              0 < tetBary0 T_b y ∧ 0 < tetBary1 T_b y ∧ 0 < tetBary2 T_b y}
            have hOpenW₀ : IsOpen W₀ :=
              (isOpen_lt continuous_const (hContBary0 T_a)).inter
                ((isOpen_lt continuous_const (hContBary1 T_a)).inter
                  ((isOpen_lt continuous_const (hContBary2 T_a)).inter
                    ((isOpen_lt continuous_const (hContBary0 T_b)).inter
                      ((isOpen_lt continuous_const (hContBary1 T_b)).inter
                        (isOpen_lt continuous_const (hContBary2 T_b))))))
            have hy₀_W₀ : γ 0 ∈ W₀ := by
              have hg0 : γ 0 = y₀ := by simp [γ]
              rw [hg0]
              exact ⟨by linarith [hBaryA0.1], by linarith [hBaryA0.2.1], by linarith [hBaryA0.2.2.1],
                     by linarith [hBaryB0.1], by linarith [hBaryB0.2.1], by linarith [hBaryB0.2.2.1]⟩
            obtain ⟨δ_s, hδs_pos, hBall_s⟩ :=
              Metric.isOpen_iff.mp (hOpenW₀.preimage hContγ) 0 hy₀_W₀
            let s₀ : ℝ := δ_s / 2
            have hs₀_pos : 0 < s₀ := by dsimp [s₀]; linarith
            have hs₀_mem : γ s₀ ∈ W₀ := by
              apply hBall_s
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
              dsimp [s₀]; linarith
            have hBary3A_pos : 0 < tetBary3 T_a (γ s₀) := by
              unfold tetBary3
              have hsub : γ s₀ - T_a.1 = (y₀ - p_u) + (s₀ * tetDet T_a) • N_σ := by
                dsimp [γ, T_a]; rw [smul_smul]; abel
              rw [hsub, inner_add_right, hInnerY0, zero_add, inner_smul_right]
              have h1 : (s₀ * tetDet T_a * inner ℝ N_σ N_σ) / tetDet T_a =
                  s₀ * inner ℝ N_σ N_σ := by field_simp [hDetANe]
              change 0 < (s₀ * tetDet T_a * inner ℝ N_σ N_σ) / tetDet T_a
              rw [h1]
              exact mul_pos hs₀_pos hInnerNσPos
            have hBary3B_pos : 0 < tetBary3 T_b (γ s₀) := by
              unfold tetBary3
              rw [hNorm3Eq]
              have hsub : γ s₀ - T_b.1 = (y₀ - p_u) + (s₀ * tetDet T_a) • N_σ := by
                dsimp [γ, T_b]; rw [smul_smul]; abel
              rw [hsub, inner_add_right, hInnerY0, zero_add, inner_smul_right]
              have hQuotPos : 0 < tetDet T_a / tetDet T_b := by
                rcases mul_pos_iff.mp hProdPos with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact div_pos ha hb
                · exact div_pos_of_neg_of_neg ha hb
              have h1 : (s₀ * tetDet T_a * inner ℝ N_σ N_σ) / tetDet T_b =
                  s₀ * (tetDet T_a / tetDet T_b) * inner ℝ N_σ N_σ := by ring
              change 0 < (s₀ * tetDet T_a * inner ℝ N_σ N_σ) / tetDet T_b
              rw [h1]
              exact mul_pos (mul_pos hs₀_pos hQuotPos) hInnerNσPos
            obtain ⟨w_A, hwA_simp, _, _, _, hwA_wa, hwA_eq⟩ :=
              hBwdBary t_a hta_mem u v₁ v₂ w_a
                hu_ne_v1 hu_ne_v2 hu_ne_wa hv12_ne hv1_ne_wa hv2_ne_wa hTetAEq (γ s₀)
                (le_of_lt hs₀_mem.1) (le_of_lt hs₀_mem.2.1) (le_of_lt hs₀_mem.2.2.1)
                (le_of_lt hBary3A_pos)
            obtain ⟨w_B, hwB_simp, _, _, _, _, hwB_eq⟩ :=
              hBwdBary t_b htb_mem u v₁ v₂ w_b
                hu_ne_v1 hu_ne_v2 hu_ne_wb hv12_ne hv1_ne_wb hv2_ne_wb hTetBEq (γ s₀)
                (le_of_lt hs₀_mem.2.2.2.1) (le_of_lt hs₀_mem.2.2.2.2.1) (le_of_lt hs₀_mem.2.2.2.2.2)
                (le_of_lt hBary3B_pos)
            have hwAB_eq : w_A = w_B :=
              hInjStar u ⟨t_a, hta_mem, hσ_sub_a hu_in_σ, hwA_simp⟩
                ⟨t_b, htb_mem, hσ_sub_b hu_in_σ, hwB_simp⟩ (hwA_eq.trans hwB_eq.symm)
            have hwa_not_tb : w_a ∉ tetFinset t_b := by
              rw [← hTetBEq]
              simp [hu_ne_wa.symm, hv1_ne_wa.symm, hv2_ne_wa.symm, hwab_ne]
            have hwB_wa0 : w_B w_a = 0 := hwB_simp.2.2 w_a hwa_not_tb
            rw [hwAB_eq, hwB_wa0] at hwA_wa
            linarith [hBary3A_pos]

          let W : Set R3 := {y : R3 |
            0 < tetBary0 T_a y ∧ 0 < tetBary1 T_a y ∧ 0 < tetBary2 T_a y ∧
            0 < tetBary0 T_b y ∧ 0 < tetBary1 T_b y ∧ 0 < tetBary2 T_b y}
          have hOpenW : IsOpen W :=
            (isOpen_lt continuous_const (hContBary0 T_a)).inter
              ((isOpen_lt continuous_const (hContBary1 T_a)).inter
                ((isOpen_lt continuous_const (hContBary2 T_a)).inter
                  ((isOpen_lt continuous_const (hContBary0 T_b)).inter
                    ((isOpen_lt continuous_const (hContBary1 T_b)).inter
                      (isOpen_lt continuous_const (hContBary2 T_b))))))
          refine mem_interior.mpr ⟨W, ?_, hOpenW, ?_⟩
          · intro y hyW
            have hProdBary3 : tetBary3 T_a y * tetBary3 T_b y ≤ 0 := by
              unfold tetBary3
              rw [hNorm3Eq]
              have hT1 : T_b.1 = T_a.1 := rfl
              rw [hT1]
              let r := inner ℝ N_σ (y - T_a.1)
              change (r / tetDet T_a) * (r / tetDet T_b) ≤ 0
              rw [div_mul_div_comm]
              exact div_nonpos_of_nonneg_of_nonpos (mul_self_nonneg r) (le_of_lt hDetOppSign)
            have hNonneg3 : 0 ≤ tetBary3 T_a y ∨ 0 ≤ tetBary3 T_b y := by
              by_contra hBoth
              have hb1 : tetBary3 T_a y < 0 := not_le.mp (not_or.mp hBoth).1
              have hb2 : tetBary3 T_b y < 0 := not_le.mp (not_or.mp hBoth).2
              linarith [mul_pos_of_neg_of_neg hb1 hb2]
            rcases hNonneg3 with hb3a | hb3b
            · obtain ⟨w_y, hw_y, _, _, _, _, hgeom_y⟩ :=
                hBwdBary t_a hta_mem u v₁ v₂ w_a
                  hu_ne_v1 hu_ne_v2 hu_ne_wa hv12_ne hv1_ne_wa hv2_ne_wa hTetAEq y
                  (le_of_lt hyW.1) (le_of_lt hyW.2.1) (le_of_lt hyW.2.2.1) hb3a
              exact ⟨w_y, ⟨t_a, hta_mem, hσ_sub_a hu_in_σ, hw_y⟩, hgeom_y⟩
            · obtain ⟨w_y, hw_y, _, _, _, _, hgeom_y⟩ :=
                hBwdBary t_b htb_mem u v₁ v₂ w_b
                  hu_ne_v1 hu_ne_v2 hu_ne_wb hv12_ne hv1_ne_wb hv2_ne_wb hTetBEq y
                  (le_of_lt hyW.2.2.2.1) (le_of_lt hyW.2.2.2.2.1) (le_of_lt hyW.2.2.2.2.2) hb3b
              exact ⟨w_y, ⟨t_b, htb_mem, hσ_sub_b hu_in_σ, hw_y⟩, hgeom_y⟩
          · exact ⟨by linarith [hBaryA0.1], by linarith [hBaryA0.2.1], by linarith [hBaryA0.2.2.1],
                   by linarith [hBaryB0.1], by linarith [hBaryB0.2.1], by linarith [hBaryB0.2.2.1]⟩
      · exact Or.inr hy_in

    have hU_inter_Oin : (U ∩ O_in).Nonempty := by
      have hErase3 : ((tetFinset t_u0).erase u).card = 3 := by
        rw [Finset.card_erase_of_mem hu_tu0, (hTetCard4 t_u0 ht_u0).2.2.2.2.2.2]
      obtain ⟨v₁, s₂, hv1_not, hs2_eq, hs2_card2⟩ := Finset.card_eq_succ.mp hErase3
      obtain ⟨v₂, v₃, hv23_ne, hs2_pair⟩ := Finset.card_eq_two.mp hs2_card2
      rw [hs2_pair] at hv1_not hs2_eq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv1_not
      have hu_not_3 : u ∉ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) := by
        rw [hs2_eq]; exact Finset.notMem_erase u _
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not_3
      have hTet0Eq : ({u, v₁, v₂, v₃} : Finset (Fin K₁.n)) = tetFinset t_u0 := by
        rw [← Finset.insert_erase hu_tu0, hs2_eq]
      let T₀ : Tet3 := (p_u, K₁.pos v₁, K₁.pos v₂, K₁.pos v₃)
      have hDet0Ne : tetDet T₀ ≠ 0 :=
        hTetDetNeZero t_u0 ht_u0 u v₁ v₂ v₃
          hu_not_3.1 hu_not_3.2.1 hu_not_3.2.2 hv1_not.1 hv1_not.2 hv23_ne hTet0Eq
      let M₀ : ℝ := 1 + ‖K₁.pos v₁ - p_u‖ + ‖K₁.pos v₂ - p_u‖ + ‖K₁.pos v₃ - p_u‖
      have hM₀_pos : 0 < M₀ := by
        dsimp [M₀]
        linarith [norm_nonneg (K₁.pos v₁ - p_u), norm_nonneg (K₁.pos v₂ - p_u),
          norm_nonneg (K₁.pos v₃ - p_u)]
      let δ₀ : ℝ := min (1 / 8) (ρ / (2 * M₀))
      have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hρ_pos (by linarith))
      have hδ₀_le1 : δ₀ ≤ 1 / 8 := min_le_left _ _
      have hδ₀_le2 : δ₀ ≤ ρ / (2 * M₀) := min_le_right _ _
      let v_seed : R3 :=
        δ₀ • (K₁.pos v₁ - p_u) + δ₀ • (K₁.pos v₂ - p_u) + δ₀ • (K₁.pos v₃ - p_u)
      have hv_seed_cube : v_seed ∈ openCube3 ρ := by
        have hnorm : ‖v_seed‖ < ρ := by
          have htri : ‖v_seed‖ ≤
              δ₀ * (‖K₁.pos v₁ - p_u‖ + ‖K₁.pos v₂ - p_u‖ + ‖K₁.pos v₃ - p_u‖) := by
            dsimp [v_seed]
            calc ‖δ₀ • (K₁.pos v₁ - p_u) + δ₀ • (K₁.pos v₂ - p_u) + δ₀ • (K₁.pos v₃ - p_u)‖
                ≤ ‖δ₀ • (K₁.pos v₁ - p_u) + δ₀ • (K₁.pos v₂ - p_u)‖ +
                    ‖δ₀ • (K₁.pos v₃ - p_u)‖ := norm_add_le _ _
              _ ≤ ‖δ₀ • (K₁.pos v₁ - p_u)‖ + ‖δ₀ • (K₁.pos v₂ - p_u)‖ +
                    ‖δ₀ • (K₁.pos v₃ - p_u)‖ := add_le_add (norm_add_le _ _) le_rfl
              _ = δ₀ * (‖K₁.pos v₁ - p_u‖ + ‖K₁.pos v₂ - p_u‖ + ‖K₁.pos v₃ - p_u‖) := by
                  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos]; ring
          have hltM : δ₀ * (‖K₁.pos v₁ - p_u‖ + ‖K₁.pos v₂ - p_u‖ + ‖K₁.pos v₃ - p_u‖) <
              δ₀ * M₀ := by dsimp [M₀]; nlinarith
          have hleρ : δ₀ * M₀ ≤ ρ / 2 := by
            have := (le_div_iff₀ (by linarith : 0 < 2 * M₀)).mp hδ₀_le2
            linarith
          linarith
        intro i
        exact lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v_seed i) hnorm
      have hv_seed_Oin : v_seed ∈ O_in := by
        change p_u + v_seed ∈ interior S_u
        have hy_eq : p_u + v_seed =
            (1 - 3 * δ₀) • T₀.1 + δ₀ • T₀.2.1 + δ₀ • T₀.2.2.1 + δ₀ • T₀.2.2.2 := by
          dsimp [v_seed, T₀]
          ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hAff := hTetBaryOfAffine T₀ (1 - 3 * δ₀) δ₀ δ₀ δ₀ hDet0Ne (by ring)
        let W : Set R3 := {y : R3 | 0 < tetBary0 T₀ y ∧ 0 < tetBary1 T₀ y ∧
          0 < tetBary2 T₀ y ∧ 0 < tetBary3 T₀ y}
        have hOpenW : IsOpen W :=
          (isOpen_lt continuous_const (hContBary0 T₀)).inter
            ((isOpen_lt continuous_const (hContBary1 T₀)).inter
              ((isOpen_lt continuous_const (hContBary2 T₀)).inter
                (isOpen_lt continuous_const (hContBary3 T₀))))
        refine mem_interior.mpr ⟨W, ?_, hOpenW, ?_⟩
        · intro y hyW
          obtain ⟨w_y, hw_y, _, _, _, _, hgeom_y⟩ :=
            hBwdBary t_u0 ht_u0 u v₁ v₂ v₃
              hu_not_3.1 hu_not_3.2.1 hu_not_3.2.2 hv1_not.1 hv1_not.2 hv23_ne hTet0Eq y
              (le_of_lt hyW.1) (le_of_lt hyW.2.1) (le_of_lt hyW.2.2.1) (le_of_lt hyW.2.2.2)
          exact ⟨w_y, ⟨t_u0, ht_u0, hu_tu0, hw_y⟩, hgeom_y⟩
        · rw [hy_eq]
          exact ⟨by linarith [hAff.1], by linarith [hAff.2.1],
                 by linarith [hAff.2.2.1], by linarith [hAff.2.2.2]⟩
      obtain ⟨ε_s, hεs_pos, hBall_Oin⟩ := Metric.isOpen_iff.mp hOpen_Oin v_seed hv_seed_Oin
      obtain ⟨u', hu'U, hu'Dist⟩ := hApproxInU v_seed hv_seed_cube ε_s hεs_pos
      exact ⟨u', hu'U, hBall_Oin (by rwa [Metric.mem_ball, dist_eq_norm])⟩

    have hU_sub_Oin : U ⊆ O_in :=
      hPreconn_U.subset_left_of_subset_union hOpen_Oin hOpen_Oout hDisj_O hU_union hU_inter_Oin
    have hClosedShift : IsClosed {v : R3 | p_u + v ∈ S_u} :=
      hClosed_Su.preimage (continuous_const.add continuous_id)
    have hSubShift : U ⊆ {v : R3 | p_u + v ∈ S_u} := by
      intro v hv
      have hmem : p_u + v ∈ interior S_u := hU_sub_Oin hv
      change p_u + v ∈ S_u
      exact interior_subset hmem
    have hClosSub : closure U ⊆ {v : R3 | p_u + v ∈ S_u} :=
      closure_minimal hSubShift hClosedShift
    intro y hy_cube
    have hv_in : p_u + (y - p_u) ∈ S_u := hClosSub (hClosU hy_cube)
    rwa [add_sub_cancel] at hv_in

  · 
    intro hBdry bdryLkEdgesSet bdryLkVerts
    have hBdryCycle :
        bdryLkVerts.Nonempty ∧
        (∀ w₁ ∈ bdryLkVerts, ∀ w₂ ∈ bdryLkVerts,
          Relation.ReflTransGen (fun a b => ∃ e' ∈ bdryLkEdgesSet, a ∈ e' ∧ b ∈ e') w₁ w₂) ∧
        (∀ w ∈ bdryLkVerts, (bdryLkEdgesSet.filter (fun e' => w ∈ e')).card = 2) := by
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let edgeTris : Finset (Fin K₁.n) → List (Finset (Fin K₁.n)) :=
        fun e' => lkTris.filter (fun f => decide (e' ⊆ f))
      let incBdryEdges : Fin K₁.n → Finset (Finset (Fin K₁.n)) :=
        fun w => bdryLkEdgesSet.filter (fun e' => w ∈ e')

      have hConnLk : IsSimpleGraphConn lkVerts lkTris := (hVertLk u).1
      have hEuler : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 :=
        (hVertLk u).2.1 hBdry
      have hMemLkVerts : ∀ w, w ∈ lkVerts ↔ ∃ f ∈ lkTris, w ∈ f := fun w => by simp [lkVerts]
      have hMemLkEdges : ∀ s, s ∈ lkEdgesSet ↔ s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f :=
        fun s => by simp [lkEdgesSet]
      have hMemBdryEdges : ∀ e', e' ∈ bdryLkEdgesSet ↔
          e'.card = 2 ∧ u ∉ e' ∧
            ((e' ∪ {u}).card = 3 ∧
              (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length = 1) :=
        fun e' => by simp [bdryLkEdgesSet]
      have hMemBdryVerts : ∀ w, w ∈ bdryLkVerts ↔ ∃ e' ∈ bdryLkEdgesSet, w ∈ e' :=
        fun w => by simp [bdryLkVerts]
      have hMemEdgeTris : ∀ e' f, f ∈ edgeTris e' ↔ f ∈ lkTris ∧ e' ⊆ f :=
        fun e' f => by simp [edgeTris]
      have hMemIncBdry : ∀ w e', e' ∈ incBdryEdges w ↔ e' ∈ bdryLkEdgesSet ∧ w ∈ e' :=
        fun w e' => by simp [incBdryEdges]

      have hInjPair : ∀ w : Fin K₁.n, Function.Injective (fun x : Fin K₁.n => ({w, x} : Finset (Fin K₁.n))) := by
        intro w x₁ x₂ hEq
        change ({w, x₁} : Finset (Fin K₁.n)) = {w, x₂} at hEq
        by_cases hx1 : x₁ = w
        · subst hx1
          have : x₂ ∈ ({x₁} : Finset (Fin K₁.n)) := by
            have hmem : x₂ ∈ ({x₁, x₂} : Finset (Fin K₁.n)) := by simp
            rw [← hEq] at hmem
            simpa using hmem
          exact (Finset.mem_singleton.mp this).symm
        · have hmem : x₁ ∈ ({w, x₂} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hmem with rfl | hsingle
          · exact absurd rfl hx1
          · exact Finset.mem_singleton.mp hsingle

      have hLkTriProps : ∀ f ∈ lkTris,
          f.card = 3 ∧ u ∉ f ∧ f ⊆ lkVerts ∧ ∃ t ∈ K₁.tets, u ∈ tetFinset t ∧ f = tetFinset t \ {u} := by
        intro f hf
        obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_filter] at ht_filt
        have ht := ht_filt.1
        have hu_t : u ∈ tetFinset t := of_decide_eq_true ht_filt.2
        have hc3 : (tetFinset t \ {u}).card = 3 := by
          have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_t)
          rw [Finset.card_singleton, (hTetCard4 t ht).2.2.2.2.2.2] at h; omega
        refine ⟨hc3, by simp, fun w hw => (hMemLkVerts w).mpr ⟨_, hf, hw⟩, t, ht, hu_t, rfl⟩

      have hNodupLkTris : lkTris.Nodup := by
        let tets_u := K₁.tets.filter (fun t => decide (u ∈ tetFinset t))
        have hSub : (tets_u.map tetFinset).Sublist (K₁.tets.map tetFinset) :=
          (List.filter_sublist).map tetFinset
        have hNodupMap : (tets_u.map tetFinset).Nodup := hSub.nodup hTetsNodup
        have hEqMap : lkTris = (tets_u.map tetFinset).map (fun s => s \ {u}) := by
          dsimp [lkTris, tets_u]; rw [List.map_map]; rfl
        rw [hEqMap]
        refine List.Nodup.map_on ?_ hNodupMap
        intro s₁ hs₁ s₂ hs₂ hEqS
        rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
        have hu₁ : u ∈ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hu₂ : u ∈ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        calc tetFinset t₁ = (tetFinset t₁ \ {u}) ∪ {u} :=
              (Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hu₁)).symm
          _ = (tetFinset t₂ \ {u}) ∪ {u} := by rw [hEqS]
          _ = tetFinset t₂ := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hu₂)

      have hEdgeTrisLen : ∀ e' : Finset (Fin K₁.n), u ∉ e' →
          (edgeTris e').length =
            (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length := by
        intro e' hu_not
        dsimp [edgeTris, lkTris]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        apply List.filter_congr
        intro t _
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨he_sub, hu_t⟩ x hx
          rcases Finset.mem_union.mp hx with hxe | hxu
          · exact (Finset.mem_sdiff.mp (he_sub hxe)).1
          · rw [Finset.mem_singleton.mp hxu]; exact hu_t
        · intro hsub
          refine ⟨?_, hsub (Finset.mem_union_right _ (Finset.mem_singleton_self u))⟩
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_left _ hx),
            Finset.notMem_singleton.mpr (fun h => hu_not (h ▸ hx))⟩

      have hLkEdgeDeg12 : ∀ e' ∈ lkEdgesSet,
          u ∉ e' ∧ ((edgeTris e').length = 1 ∨ (edgeTris e').length = 2) := by
        intro e' he'
        obtain ⟨hc2, f, hf_lk, he_sub_f⟩ := (hMemLkEdges e').mp he'
        obtain ⟨_, hu_not_f, _, t, ht, hu_t, rfl⟩ := hLkTriProps f hf_lk
        have hu_not_e : u ∉ e' := fun hu_e => hu_not_f (he_sub_f hu_e)
        have hcard3 : (e' ∪ {u}).card = 3 := by
          have heq_ins : e' ∪ {u} = insert u e' := by ext x; simp
          rw [heq_ins, Finset.card_insert_of_notMem hu_not_e, hc2]
        have hsub_t : e' ∪ {u} ⊆ tetFinset t := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact (Finset.mem_sdiff.mp (he_sub_f h1)).1
          · rw [Finset.mem_singleton.mp h2]; exact hu_t
        have hsimp : K₁.isSimplexOf (e' ∪ {u}) :=
          ⟨⟨u, Finset.mem_union_right _ (Finset.mem_singleton_self u)⟩, t, ht, hsub_t⟩
        rw [hEdgeTrisLen e' hu_not_e]
        exact ⟨hu_not_e, hFaceDeg (e' ∪ {u}) hcard3 hsimp⟩

      have hBdryEdgesIff : ∀ e',
          e' ∈ bdryLkEdgesSet ↔ e' ∈ lkEdgesSet ∧ (edgeTris e').length = 1 := by
        intro e'
        rw [hMemBdryEdges, hMemLkEdges]
        constructor
        · rintro ⟨hc2, hu_not, _, hlen1⟩
          have hne_filt : (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))) ≠ [] := by
            intro hnil; rw [hnil] at hlen1; simp at hlen1
          obtain ⟨t, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne_filt
          rw [List.mem_filter] at ht_mem
          have hsub : e' ∪ {u} ⊆ tetFinset t := of_decide_eq_true ht_mem.2
          have hu_t : u ∈ tetFinset t := hsub (Finset.mem_union_right _ (Finset.mem_singleton_self u))
          have he_sub : e' ⊆ tetFinset t \ {u} := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_left _ hx),
              Finset.notMem_singleton.mpr (fun h => hu_not (h ▸ hx))⟩
          refine ⟨⟨hc2, tetFinset t \ {u},
            List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem.1, decide_eq_true hu_t⟩, rfl⟩, he_sub⟩, ?_⟩
          rw [hEdgeTrisLen e' hu_not]; exact hlen1
        · rintro ⟨⟨hc2, hex_f⟩, hlen1⟩
          have hu_not := (hLkEdgeDeg12 e' ((hMemLkEdges e').mpr ⟨hc2, hex_f⟩)).1
          have hc3 : (e' ∪ {u}).card = 3 := by
            have heq_ins : e' ∪ {u} = insert u e' := by ext x; simp
            rw [heq_ins, Finset.card_insert_of_notMem hu_not, hc2]
          rw [hEdgeTrisLen e' hu_not] at hlen1
          exact ⟨hc2, hu_not, hc3, hlen1⟩

      have hBdryVertsNe : bdryLkVerts.Nonempty := by
        obtain ⟨f₀, ⟨hf₀_card, hf₀_len⟩, hu_f₀⟩ := hBdry
        let e'₀ : Finset (Fin K₁.n) := f₀ \ {u}
        have hc2 : e'₀.card = 2 := by
          dsimp [e'₀]
          have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_f₀)
          rw [Finset.card_singleton, hf₀_card] at h; omega
        have hu_not : u ∉ e'₀ := by simp [e'₀]
        have hunion : e'₀ ∪ {u} = f₀ :=
          Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hu_f₀)
        have he₀_mem : e'₀ ∈ bdryLkEdgesSet := by
          rw [hMemBdryEdges, hunion]
          exact ⟨hc2, hu_not, hf₀_card, hf₀_len⟩
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < e'₀.card)
        exact ⟨w₀, (hMemBdryVerts w₀).mpr ⟨e'₀, he₀_mem, hw₀⟩⟩

      have hDeg2 : ∀ w ∈ bdryLkVerts, (incBdryEdges w).card = 2 := by
        intro w hw
        obtain ⟨e₁, he₁_bdry, hw_e₁⟩ := (hMemBdryVerts w).mp hw
        obtain ⟨he₁_c2, hu_not_e₁, he₁_c3, he₁_len1⟩ := (hMemBdryEdges e₁).mp he₁_bdry
        have hwu_ne : w ≠ u := fun h => hu_not_e₁ (h ▸ hw_e₁)
        let e : Finset (Fin K₁.n) := {u, w}
        have he_c2 : e.card = 2 := Finset.card_pair hwu_ne.symm
        have he_sub_f1 : e ⊆ e₁ ∪ {u} := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxu | hxw
          · rw [hxu]; exact Finset.mem_union_right _ (Finset.mem_singleton_self u)
          · rw [Finset.mem_singleton.mp hxw]; exact Finset.mem_union_left _ hw_e₁
        have hne_f1 : (K₁.tets.filter (fun t => decide (e₁ ∪ {u} ⊆ tetFinset t))) ≠ [] := by
          intro hnil; rw [hnil] at he₁_len1; simp at he₁_len1
        obtain ⟨t₁, ht₁_m⟩ := List.exists_mem_of_ne_nil _ hne_f1
        rw [List.mem_filter] at ht₁_m
        have he₁_sub_t₁ : e₁ ∪ {u} ⊆ tetFinset t₁ := of_decide_eq_true ht₁_m.2
        have he_simp : K₁.isSimplexOf e :=
          ⟨⟨u, by simp [e]⟩, t₁, ht₁_m.1, Finset.Subset.trans he_sub_f1 he₁_sub_t₁⟩
        have hBdryE := (hEdgeLk e he_c2 he_simp).2.1 ⟨e₁ ∪ {u}, ⟨he₁_c3, he₁_len1⟩, he_sub_f1⟩
        let lkEdges_e := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts_e := Finset.univ.filter (fun x => ∃ s ∈ lkEdges_e, x ∈ s)
        let deg1_e := lkVerts_e.filter (fun x => (lkEdges_e.filter (fun s => decide (x ∈ s))).length = 1)
        have hDeg1Card2 : deg1_e.card = 2 := hBdryE.1

        have hLenEqX : ∀ x : Fin K₁.n, x ∉ e →
            (lkEdges_e.filter (fun s => decide (x ∈ s))).length =
              (K₁.tets.filter (fun t => decide (({w, x} : Finset (Fin K₁.n)) ∪ {u} ⊆ tetFinset t))).length := by
          intro x hx_not_e
          dsimp [lkEdges_e]
          rw [List.filter_map, List.length_map, List.filter_filter]
          congr 1
          apply List.filter_congr
          intro t _
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hx_sdiff, he_t⟩ y hy
            rcases Finset.mem_union.mp hy with hywx | hyu
            · rcases Finset.mem_insert.mp hywx with rfl | hyx
              · exact he_t (by simp [e])
              · rw [Finset.mem_singleton.mp hyx]; exact (Finset.mem_sdiff.mp hx_sdiff).1
            · rw [Finset.mem_singleton.mp hyu]; exact he_t (by simp [e])
          · intro hsub
            refine ⟨Finset.mem_sdiff.mpr ⟨?_, hx_not_e⟩, ?_⟩
            · exact hsub (Finset.mem_union_left _ (by simp))
            · intro y hy
              rcases Finset.mem_insert.mp hy with hyu | hyw
              · rw [hyu]; exact hsub (Finset.mem_union_right _ (Finset.mem_singleton_self u))
              · rw [Finset.mem_singleton.mp hyw]
                exact hsub (Finset.mem_union_left _ (by simp))

        have hImgEq : deg1_e.image (fun x => ({w, x} : Finset (Fin K₁.n))) = incBdryEdges w := by
          ext e'
          simp only [Finset.mem_image, hMemIncBdry]
          constructor
          · rintro ⟨x, hx_deg1, rfl⟩
            have hx_lk : x ∈ lkVerts_e := (Finset.mem_filter.mp hx_deg1).1
            have hx_len1 : (lkEdges_e.filter (fun s => decide (x ∈ s))).length = 1 :=
              (Finset.mem_filter.mp hx_deg1).2
            have hx_ex : ∃ s ∈ lkEdges_e, x ∈ s := by simpa [lkVerts_e] using hx_lk
            rcases hx_ex with ⟨s, hs_lk, hx_s⟩
            rcases List.mem_map.mp hs_lk with ⟨t, _, rfl⟩
            have hx_not_e : x ∉ e := (Finset.mem_sdiff.mp hx_s).2
            have hxu : x ≠ u := fun h => hx_not_e (by subst h; simp [e])
            have hxw : x ≠ w := fun h => hx_not_e (by subst h; simp [e])
            have hc2' : ({w, x} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hxw.symm
            have hu_not' : u ∉ ({w, x} : Finset (Fin K₁.n)) := by simp [hwu_ne.symm, hxu.symm]
            have hc3' : (({w, x} : Finset (Fin K₁.n)) ∪ {u}).card = 3 := by
              have hins : ({w, x} : Finset (Fin K₁.n)) ∪ {u} = insert u {w, x} := by
                ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
              rw [hins, Finset.card_insert_of_notMem hu_not', hc2']
            rw [hLenEqX x hx_not_e] at hx_len1
            exact ⟨(hMemBdryEdges _).mpr ⟨hc2', hu_not', hc3', hx_len1⟩, by simp⟩
          · rintro ⟨he'_bdry, hw_e'⟩
            obtain ⟨he'_c2, hu_not', _, he'_len1⟩ := (hMemBdryEdges e').mp he'_bdry
            have herase1 : (e'.erase w).card = 1 := by
              rw [Finset.card_erase_of_mem hw_e', he'_c2]
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp herase1
            have hwx_ne : w ≠ x := by
              intro h; subst h
              exact Finset.notMem_erase w e' (hx_eq ▸ Finset.mem_singleton_self w)
            have he'_pair : ({w, x} : Finset (Fin K₁.n)) = e' := by
              rw [← Finset.insert_erase hw_e', hx_eq]
            have hx_in_e' : x ∈ e' := he'_pair ▸ by simp
            have hxu_ne : x ≠ u := fun h => hu_not' (h ▸ hx_in_e')
            have hx_not_e : x ∉ e := by simp [e, hxu_ne, hwx_ne.symm]
            rw [← he'_pair, ← hLenEqX x hx_not_e] at he'_len1
            have hne_x : (lkEdges_e.filter (fun s => decide (x ∈ s))) ≠ [] := by
              intro hnil; rw [hnil] at he'_len1; simp at he'_len1
            obtain ⟨s, hs_m⟩ := List.exists_mem_of_ne_nil _ hne_x
            rw [List.mem_filter] at hs_m
            have hx_lk : x ∈ lkVerts_e := by
              simp only [lkVerts_e, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s, hs_m.1, of_decide_eq_true hs_m.2⟩
            exact ⟨x, Finset.mem_filter.mpr ⟨hx_lk, he'_len1⟩, he'_pair⟩

        rw [← hImgEq, Finset.card_image_of_injective deg1_e (hInjPair w), hDeg1Card2]

      let DualStep : Finset (Fin K₁.n) → Finset (Fin K₁.n) → Prop :=
        fun f_a f_b => f_a ∈ lkTris ∧ f_b ∈ lkTris ∧ (f_a ∩ f_b).card = 2

      have hSameVertDual : ∀ (w : Fin K₁.n) (f_a f_b : Finset (Fin K₁.n)),
          f_a ∈ lkTris → f_b ∈ lkTris → w ∈ f_a → w ∈ f_b →
          Relation.ReflTransGen DualStep f_a f_b := by
        intro w f_a f_b hfa hfb hwa hwb
        obtain ⟨_, hu_not_fa, _, t_a, hta, hu_ta, hfa_eq⟩ := hLkTriProps f_a hfa
        obtain ⟨_, _, _, t_b, htb, hu_tb, hfb_eq⟩ := hLkTriProps f_b hfb
        have hwu_ne : w ≠ u := fun h => hu_not_fa (h ▸ hwa)
        let e : Finset (Fin K₁.n) := {u, w}
        have he_c2 : e.card = 2 := Finset.card_pair hwu_ne.symm
        have he_sub_ta : e ⊆ tetFinset t_a := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyw
          · exact hu_ta
          · rw [Finset.mem_singleton.mp hyw]
            exact (Finset.mem_sdiff.mp (hfa_eq ▸ hwa)).1
        have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t_a, hta, he_sub_ta⟩
        let lkEdges_e := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts_e := Finset.univ.filter (fun x => ∃ s ∈ lkEdges_e, x ∈ s)
        have hConnE : IsSimpleGraphConn lkVerts_e lkEdges_e := (hEdgeLk e he_c2 he_simp).1

        have hEdgePropsE : ∀ s ∈ lkEdges_e,
            s.card = 2 ∧ w ∉ s ∧ insert w s ∈ lkTris := by
          intro s hs
          obtain ⟨t, ht_f, rfl⟩ := List.mem_map.mp hs
          rw [List.mem_filter] at ht_f
          have ht := ht_f.1
          have he_t : e ⊆ tetFinset t := of_decide_eq_true ht_f.2
          have hc2 : (tetFinset t \ e).card = 2 := by
            have h := Finset.card_sdiff_add_card_eq_card he_t
            rw [he_c2, (hTetCard4 t ht).2.2.2.2.2.2] at h; omega
          have hw_not : w ∉ tetFinset t \ e := fun hm =>
            (Finset.mem_sdiff.mp hm).2 (by simp [e])
          have hins_eq : insert w (tetFinset t \ e) = tetFinset t \ {u} := by
            ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, e]
            constructor
            · rintro (rfl | ⟨hz_t, hnot⟩)
              · exact ⟨he_t (by simp [e]), hwu_ne⟩
              · exact ⟨hz_t, (not_or.mp hnot).1⟩
            · rintro ⟨hz_t, hzu⟩
              by_cases hzw : z = w
              · exact Or.inl hzw
              · exact Or.inr ⟨hz_t, by simp [hzu, hzw]⟩
          refine ⟨hc2, hw_not, ?_⟩
          rw [hins_eq]
          exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (he_t (by simp [e]))⟩, rfl⟩

        have hStepShareX : ∀ s₁ ∈ lkEdges_e, ∀ s₂ ∈ lkEdges_e, ∀ x : Fin K₁.n,
            x ∈ s₁ → x ∈ s₂ → Relation.ReflTransGen DualStep (insert w s₁) (insert w s₂) := by
          intro s₁ hs₁ s₂ hs₂ x hx₁ hx₂
          obtain ⟨_, hw_not₁, hg₁_lk⟩ := hEdgePropsE s₁ hs₁
          obtain ⟨_, _, hg₂_lk⟩ := hEdgePropsE s₂ hs₂
          by_cases hEqG : insert w s₁ = insert w s₂
          · rw [hEqG]
          · apply Relation.ReflTransGen.single
            refine ⟨hg₁_lk, hg₂_lk, ?_⟩
            have hwx_ne : w ≠ x := fun h => hw_not₁ (h ▸ hx₁)
            have hPairSub : ({w, x} : Finset (Fin K₁.n)) ⊆ insert w s₁ ∩ insert w s₂ := by
              intro z hz
              simp only [Finset.mem_inter, Finset.mem_insert]
              rcases Finset.mem_insert.mp hz with rfl | hzx
              · exact ⟨Or.inl rfl, Or.inl rfl⟩
              · rw [Finset.mem_singleton.mp hzx]
                exact ⟨Or.inr hx₁, Or.inr hx₂⟩
            have hle2 : 2 ≤ (insert w s₁ ∩ insert w s₂).card := by
              simpa [Finset.card_pair hwx_ne] using Finset.card_le_card hPairSub
            have hc3_1 : (insert w s₁).card = 3 := (hLkTriProps _ hg₁_lk).1
            have hc3_2 : (insert w s₂).card = 3 := (hLkTriProps _ hg₂_lk).1
            have hlt3 : (insert w s₁ ∩ insert w s₂).card < 3 := by
              rw [← hc3_1]
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.inter_subset_left, fun hIntEq => hEqG ?_⟩
              have hSub12 : insert w s₁ ⊆ insert w s₂ := by
                rw [← hIntEq]; exact Finset.inter_subset_right
              exact Finset.eq_of_subset_of_card_le hSub12 (by rw [hc3_1, hc3_2])
            omega

        let s_a : Finset (Fin K₁.n) := tetFinset t_a \ e
        let s_b : Finset (Fin K₁.n) := tetFinset t_b \ e
        have hs_a_mem : s_a ∈ lkEdges_e :=
          List.mem_map.mpr ⟨t_a, List.mem_filter.mpr ⟨hta, decide_eq_true he_sub_ta⟩, rfl⟩
        have he_sub_tb : e ⊆ tetFinset t_b := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyw
          · exact hu_tb
          · rw [Finset.mem_singleton.mp hyw]; exact (Finset.mem_sdiff.mp (hfb_eq ▸ hwb)).1
        have hs_b_mem : s_b ∈ lkEdges_e :=
          List.mem_map.mpr ⟨t_b, List.mem_filter.mpr ⟨htb, decide_eq_true he_sub_tb⟩, rfl⟩
        have hins_sa : insert w s_a = f_a := by
          rw [hfa_eq]; ext z; simp only [s_a, e, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨hz_t, hnot⟩)
            · exact ⟨(Finset.mem_sdiff.mp (hfa_eq ▸ hwa)).1, hwu_ne⟩
            · exact ⟨hz_t, (not_or.mp hnot).1⟩
          · rintro ⟨hz_t, hzu⟩
            by_cases hzw : z = w
            · exact Or.inl hzw
            · exact Or.inr ⟨hz_t, by simp [hzu, hzw]⟩
        have hins_sb : insert w s_b = f_b := by
          rw [hfb_eq]; ext z; simp only [s_b, e, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨hz_t, hnot⟩)
            · exact ⟨(Finset.mem_sdiff.mp (hfb_eq ▸ hwb)).1, hwu_ne⟩
            · exact ⟨hz_t, (not_or.mp hnot).1⟩
          · rintro ⟨hz_t, hzu⟩
            by_cases hzw : z = w
            · exact Or.inl hzw
            · exact Or.inr ⟨hz_t, by simp [hzu, hzw]⟩

        obtain ⟨x_a, hxa_sa⟩ := Finset.card_pos.mp (by linarith [(hEdgePropsE s_a hs_a_mem).1] : 0 < s_a.card)
        obtain ⟨x_b, hxb_sb⟩ := Finset.card_pos.mp (by linarith [(hEdgePropsE s_b hs_b_mem).1] : 0 < s_b.card)
        have hxa_lk : x_a ∈ lkVerts_e := by
          simp only [lkVerts_e, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s_a, hs_a_mem, hxa_sa⟩
        have hxb_lk : x_b ∈ lkVerts_e := by
          simp only [lkVerts_e, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s_b, hs_b_mem, hxb_sb⟩
        have hWalk := hConnE.2 x_a hxa_lk x_b hxb_lk
        have hInd : ∀ x,
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges_e, a ∈ s ∧ b ∈ s) x x_b →
            ∀ s ∈ lkEdges_e, x ∈ s →
            Relation.ReflTransGen DualStep (insert w s) (insert w s_b) := by
          intro x hrel
          refine Relation.ReflTransGen.head_induction_on hrel ?_ ?_
          · intro s hs hxb_s
            exact hStepShareX s hs s_b hs_b_mem x_b hxb_s hxb_sb
          · rintro x y ⟨s_m, hsm, hx_sm, hy_sm⟩ _ ih s hs hx_s
            exact (hStepShareX s hs s_m hsm x hx_s hx_sm).trans (ih s_m hsm hy_sm)
        rw [← hins_sa, ← hins_sb]
        exact hInd x_a hWalk s_a hs_a_mem hxa_sa

      have hDualConn : ∀ f₁ ∈ lkTris, ∀ f₂ ∈ lkTris, Relation.ReflTransGen DualStep f₁ f₂ := by
        intro f₁ hf₁ f₂ hf₂
        obtain ⟨v₁, hv₁_f₁⟩ := Finset.card_pos.mp (by linarith [(hLkTriProps f₁ hf₁).1] : 0 < f₁.card)
        obtain ⟨v₂, hv₂_f₂⟩ := Finset.card_pos.mp (by linarith [(hLkTriProps f₂ hf₂).1] : 0 < f₂.card)
        have hv₁_lk : v₁ ∈ lkVerts := (hLkTriProps f₁ hf₁).2.2.1 hv₁_f₁
        have hv₂_lk : v₂ ∈ lkVerts := (hLkTriProps f₂ hf₂).2.2.1 hv₂_f₂
        have hWalk := hConnLk.2 v₁ hv₁_lk v₂ hv₂_lk
        have hInd : ∀ v,
            Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) v v₂ →
            ∀ f ∈ lkTris, v ∈ f →
            Relation.ReflTransGen DualStep f f₂ := by
          intro v hrel
          refine Relation.ReflTransGen.head_induction_on hrel ?_ ?_
          · intro f hf hv₂_f
            exact hSameVertDual v₂ f f₂ hf hf₂ hv₂_f hv₂_f₂
          · rintro v v' ⟨f_m, hfm, hv_fm, hv'_fm⟩ _ ih f hf hv_f
            exact (hSameVertDual v f f_m hf hfm hv_f hv_fm).trans (ih f_m hfm hv'_fm)
        exact hInd v₁ hWalk f₁ hf₁ hv₁_f₁

      classical
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hTwoZero : ((2 : ℕ) : ZMod 2) = 0 := rfl

      let trisSet : Finset (Finset (Fin K₁.n)) := lkTris.toFinset
      have hTrisCard : trisSet.card = lkTris.length := List.toFinset_card_of_nodup hNodupLkTris
      have hMemTrisSet : ∀ f, f ∈ trisSet ↔ f ∈ lkTris := fun _ => List.mem_toFinset

      let d₂ : (↥trisSet → ZMod 2) →ₗ[ZMod 2] (↥lkEdgesSet → ZMod 2) := {
        toFun := fun c e => ∑ f : ↥trisSet, if e.1 ⊆ f.1 then c f else 0
        map_add' := fun c₁ c₂ => by
          ext e; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext e
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero]
      }
      let d₁ : (↥lkEdgesSet → ZMod 2) →ₗ[ZMod 2] (↥lkVerts → ZMod 2) := {
        toFun := fun z v => ∑ e : ↥lkEdgesSet, if v.1 ∈ e.1 then z e else 0
        map_add' := fun z₁ z₂ => by
          ext v; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          ext v
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero]
      }
      let aug₀ : Module.Dual (ZMod 2) (↥lkVerts → ZMod 2) := {
        toFun := fun x => ∑ v : ↥lkVerts, x v
        map_add' := fun x₁ x₂ => Finset.sum_add_distrib
        map_smul' := fun r x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      }

      have hRangeLeKer : LinearMap.range d₂ ≤ LinearMap.ker d₁ := by
        rintro _ ⟨c, rfl⟩
        rw [LinearMap.mem_ker]
        ext v
        change (∑ e : ↥lkEdgesSet, if v.1 ∈ e.1 then
          (∑ f : ↥trisSet, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
        have hcomm :
            (∑ e : ↥lkEdgesSet, if v.1 ∈ e.1 then
              (∑ f : ↥trisSet, if e.1 ⊆ f.1 then c f else 0) else 0) =
            ∑ f : ↥trisSet, c f *
              (∑ e : ↥lkEdgesSet, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then (1 : ZMod 2) else 0) := by
          trans (∑ e : ↥lkEdgesSet, ∑ f : ↥trisSet,
            if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0)
          · refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hv : v.1 ∈ e.1 <;> simp [hv]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases h : v.1 ∈ e.1 ∧ e.1 ⊆ f.1 <;> simp [h]
        rw [hcomm]
        refine Finset.sum_eq_zero fun f _ => ?_
        have hf_lk : f.1 ∈ lkTris := (hMemTrisSet f.1).mp f.2
        have hInnerZero : (∑ e : ↥lkEdgesSet, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then (1 : ZMod 2) else 0) = 0 := by
          have hcoe := Finset.sum_coe_sort lkEdgesSet
            (fun e => if v.1 ∈ e ∧ e ⊆ f.1 then (1 : ZMod 2) else 0)
          rw [hcoe, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          by_cases hvf : v.1 ∈ f.1
          · have hImg : (f.1.erase v.1).image (fun y => ({v.1, y} : Finset (Fin K₁.n))) =
                lkEdgesSet.filter (fun e => v.1 ∈ e ∧ e ⊆ f.1) := by
              ext e
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, hMemLkEdges]
              constructor
              · rintro ⟨y, ⟨hyv, hyf⟩, rfl⟩
                refine ⟨⟨Finset.card_pair hyv.symm, f.1, hf_lk, ?_⟩, by simp, ?_⟩
                · intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hzy
                  · exact hvf
                  · rw [Finset.mem_singleton.mp hzy]; exact hyf
                · intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hzy
                  · exact hvf
                  · rw [Finset.mem_singleton.mp hzy]; exact hyf
              · rintro ⟨⟨hc2, _⟩, hve, hef⟩
                have her1 : (e.erase v.1).card = 1 := by
                  rw [Finset.card_erase_of_mem hve, hc2]
                obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp her1
                have hyv : y ≠ v.1 := by
                  intro h; rw [h] at hy_eq
                  exact Finset.notMem_erase v.1 e (hy_eq ▸ Finset.mem_singleton_self v.1)
                have he_pair : ({v.1, y} : Finset (Fin K₁.n)) = e := by
                  rw [← Finset.insert_erase hve, hy_eq]
                refine ⟨y, ⟨hyv, hef (he_pair ▸ by simp)⟩, he_pair⟩
            have hc2 : (lkEdgesSet.filter (fun e => v.1 ∈ e ∧ e ⊆ f.1)).card = 2 := by
              rw [← hImg, Finset.card_image_of_injective _ (hInjPair v.1),
                  Finset.card_erase_of_mem hvf, (hLkTriProps f.1 hf_lk).1]
            rw [hc2]; exact hTwoZero
          · have hEmp : (lkEdgesSet.filter (fun e => v.1 ∈ e ∧ e ⊆ f.1)) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro e he
              have h := (Finset.mem_filter.mp he).2
              exact hvf (h.2 h.1)
            rw [hEmp]; simp
        rw [hInnerZero, mul_zero]

      have hConstAndBdryEval : ∀ c : ↥trisSet → ZMod 2,
          (∀ e : ↥lkEdgesSet, e.1 ∉ bdryLkEdgesSet → d₂ c e = 0) →
          (∀ f₁ : ↥trisSet, ∀ f₂ : ↥trisSet, c f₁ = c f₂) ∧
          (∀ e' : Finset (Fin K₁.n), ∀ he' : e' ∈ lkEdgesSet,
            e' ∈ bdryLkEdgesSet → ∃ f₀ : ↥trisSet, d₂ c ⟨e', he'⟩ = c f₀) := by
        intro c hIntZero
        let cExt : Finset (Fin K₁.n) → ZMod 2 :=
          fun f => if hf : f ∈ trisSet then c ⟨f, hf⟩ else 0
        have hStepEq : ∀ a b : Finset (Fin K₁.n), DualStep a b → cExt a = cExt b := by
          rintro a b ⟨ha_lk, hb_lk, hab_card2⟩
          by_cases hab : a = b
          · rw [hab]
          · let e' := a ∩ b
            have he'_lk : e' ∈ lkEdgesSet :=
              (hMemLkEdges e').mpr ⟨hab_card2, a, ha_lk, Finset.inter_subset_left⟩
            let S := trisSet.filter (fun f => e' ⊆ f)
            have hSubAB : ({a, b} : Finset (Finset (Fin K₁.n))) ⊆ S := by
              intro x hx
              simp only [S, Finset.mem_filter, hMemTrisSet]
              rcases Finset.mem_insert.mp hx with rfl | hxb
              · exact ⟨ha_lk, Finset.inter_subset_left⟩
              · rw [Finset.mem_singleton.mp hxb]; exact ⟨hb_lk, Finset.inter_subset_right⟩
            have hSubEdgeTris : S ⊆ (edgeTris e').toFinset := by
              intro f hf
              rw [List.mem_toFinset, hMemEdgeTris]
              exact ⟨(hMemTrisSet f).mp (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩
            have hLeLen : S.card ≤ (edgeTris e').length :=
              le_trans (Finset.card_le_card hSubEdgeTris) (List.toFinset_card_le _)
            have hCardAB : ({a, b} : Finset (Finset (Fin K₁.n))).card = 2 := Finset.card_pair hab
            have hGe2 : 2 ≤ S.card := hCardAB ▸ Finset.card_le_card hSubAB
            have hLenLe2 : (edgeTris e').length ≤ 2 := by
              rcases (hLkEdgeDeg12 e' he'_lk).2 with h1 | h2 <;> omega
            have hLenEq2 : (edgeTris e').length = 2 := by omega
            have hSEq : S = {a, b} :=
              (Finset.eq_of_subset_of_card_le hSubAB (by omega)).symm
            have he'_not_bdry : e' ∉ bdryLkEdgesSet := by
              rw [hBdryEdgesIff]; intro h; linarith [h.2]
            have hd2_zero : d₂ c ⟨e', he'_lk⟩ = 0 := hIntZero ⟨e', he'_lk⟩ he'_not_bdry
            have hSumS : d₂ c ⟨e', he'_lk⟩ = ∑ f ∈ S, cExt f := by
              change (∑ f : ↥trisSet, if e' ⊆ f.1 then c f else 0) = ∑ f ∈ S, cExt f
              have hcoe := Finset.sum_coe_sort trisSet
                (fun f => if e' ⊆ f then cExt f else 0)
              have hcongr : (∑ f : ↥trisSet, if e' ⊆ f.1 then c f else 0) =
                  ∑ f : ↥trisSet, if e' ⊆ f.1 then cExt f.1 else 0 := by
                refine Finset.sum_congr rfl fun f _ => ?_
                dsimp [cExt]; simp [f.2]
              rw [hcongr, hcoe, ← Finset.sum_filter]
            rw [hSumS, hSEq, Finset.sum_pair hab] at hd2_zero
            exact CharTwo.add_eq_zero.mp hd2_zero
        have hConst : ∀ f₁ : ↥trisSet, ∀ f₂ : ↥trisSet, c f₁ = c f₂ := by
          intro f₁ f₂
          have hWalk := hDualConn f₁.1 ((hMemTrisSet _).mp f₁.2) f₂.1 ((hMemTrisSet _).mp f₂.2)
          have hExtEq : cExt f₁.1 = cExt f₂.1 := by
            refine Relation.ReflTransGen.head_induction_on hWalk rfl ?_
            intro x y hxy _ ih
            exact (hStepEq x y hxy).trans ih
          dsimp [cExt] at hExtEq
          simpa [f₁.2, f₂.2] using hExtEq
        refine ⟨hConst, ?_⟩
        intro e' he'_lk he'_bdry
        have hlen1 : (edgeTris e').length = 1 := ((hBdryEdgesIff e').mp he'_bdry).2
        obtain ⟨f₀, hf₀_eq⟩ := List.length_eq_one_iff.mp hlen1
        have hf₀_mem : f₀ ∈ edgeTris e' := by rw [hf₀_eq]; simp
        obtain ⟨hf₀_lk, he'_sub_f₀⟩ := (hMemEdgeTris e' f₀).mp hf₀_mem
        have hf₀_tris : f₀ ∈ trisSet := (hMemTrisSet f₀).mpr hf₀_lk
        refine ⟨⟨f₀, hf₀_tris⟩, ?_⟩
        change (∑ f : ↥trisSet, if e' ⊆ f.1 then c f else 0) = c ⟨f₀, hf₀_tris⟩
        rw [Finset.sum_eq_single ⟨f₀, hf₀_tris⟩]
        · simp [he'_sub_f₀]
        · intro f _ hf_ne
          rw [ite_eq_right_iff]
          intro hsub
          exfalso
          have hmem : f.1 ∈ edgeTris e' := (hMemEdgeTris e' f.1).mpr ⟨(hMemTrisSet _).mp f.2, hsub⟩
          rw [hf₀_eq, List.mem_singleton] at hmem
          exact hf_ne (Subtype.ext hmem)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot

      have hInjD2 : Function.Injective d₂ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro c hc
        rw [LinearMap.mem_ker] at hc
        have hProps := hConstAndBdryEval c (fun e _ => by rw [hc]; rfl)
        obtain ⟨w₀, hw₀⟩ := hBdryVertsNe
        obtain ⟨e'₀, he'₀_bdry, _⟩ := (hMemBdryVerts w₀).mp hw₀
        have he'₀_lk : e'₀ ∈ lkEdgesSet := ((hBdryEdgesIff e'₀).mp he'₀_bdry).1
        obtain ⟨f₀, hf₀_eval⟩ := hProps.2 e'₀ he'₀_lk he'₀_bdry
        have hc_f0 : c f₀ = 0 := by rw [← hf₀_eval, hc]; rfl
        ext f
        rw [hProps.1 f f₀, hc_f0]; rfl

      have hRankRangeD2 : Module.finrank (ZMod 2) (LinearMap.range d₂) = lkTris.length := by
        rw [LinearMap.finrank_range_of_inj hInjD2, Module.finrank_pi, Fintype.card_coe, hTrisCard]

      obtain ⟨v₀, hv₀_lk⟩ := hConnLk.1
      let v₀' : ↥lkVerts := ⟨v₀, hv₀_lk⟩
      have hAugNeZero : aug₀ ≠ 0 := by
        intro h0
        have : aug₀ (Pi.single v₀' 1) = 0 := by rw [h0]; rfl
        change (∑ v : ↥lkVerts, Pi.single v₀' (1 : ZMod 2) v) = 0 at this
        rw [Finset.sum_eq_single v₀'] at this
        · simp at this
        · intro v _ hv; exact Pi.single_eq_of_ne hv 1
        · intro h; exact absurd (Finset.mem_univ _) h

      have hRangeD1EqKerAug : LinearMap.range d₁ = LinearMap.ker aug₀ := by
        apply le_antisymm
        · rintro _ ⟨z, rfl⟩
          rw [LinearMap.mem_ker]
          change (∑ v : ↥lkVerts, ∑ e : ↥lkEdgesSet, if v.1 ∈ e.1 then z e else 0) = 0
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun e _ => ?_
          have hpull : (∑ v : ↥lkVerts, if v.1 ∈ e.1 then z e else 0) =
              z e * (∑ v : ↥lkVerts, if v.1 ∈ e.1 then (1 : ZMod 2) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases h : v.1 ∈ e.1 <;> simp [h]
          rw [hpull]
          obtain ⟨hc2, f, hf_lk, hef⟩ := (hMemLkEdges e.1).mp e.2
          have he_sub_lk : e.1 ⊆ lkVerts := Set.Subset.trans hef (hLkTriProps f hf_lk).2.2.1
          have hcoe := Finset.sum_coe_sort lkVerts (fun v => if v ∈ e.1 then (1 : ZMod 2) else 0)
          rw [hcoe, ← Finset.sum_filter]
          have hfilt : lkVerts.filter (fun v => v ∈ e.1) = e.1 := by
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hx => ⟨he_sub_lk hx, hx⟩⟩
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, hc2, hTwoZero, mul_zero]
        · intro x hx
          rw [LinearMap.mem_ker] at hx
          let delta₀ : Fin K₁.n → (↥lkVerts → ZMod 2) :=
            fun w y => if y.1 = w then 1 else 0
          have hAdjInRange : ∀ a b : Fin K₁.n, (∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) →
              delta₀ a + delta₀ b ∈ LinearMap.range d₁ := by
            rintro a b ⟨f, hf_lk, ha_f, hb_f⟩
            by_cases hab : a = b
            · subst hab
              have h0 : delta₀ a + delta₀ a = 0 := by
                ext y; simp [delta₀, CharTwo.add_self_eq_zero]
              rw [h0]; exact Submodule.zero_mem _
            · let e' : Finset (Fin K₁.n) := {a, b}
              have he'_lk : e' ∈ lkEdgesSet := by
                rw [hMemLkEdges]
                refine ⟨Finset.card_pair hab, f, hf_lk, ?_⟩
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzb
                · exact ha_f
                · rw [Finset.mem_singleton.mp hzb]; exact hb_f
              refine ⟨Pi.single ⟨e', he'_lk⟩ 1, ?_⟩
              ext y
              change (∑ e : ↥lkEdgesSet, if y.1 ∈ e.1 then
                Pi.single (⟨e', he'_lk⟩ : ↥lkEdgesSet) (1 : ZMod 2) e else 0) =
                delta₀ a y + delta₀ b y
              rw [Finset.sum_eq_single ⟨e', he'_lk⟩]
              · simp only [Pi.single_eq_same, e', Finset.mem_insert, Finset.mem_singleton, delta₀]
                by_cases hya : y.1 = a <;> by_cases hyb : y.1 = b
                · exfalso; exact hab (hya ▸ hyb)
                · rw [hya]; simp [hab]
                · rw [hyb]; simp [Ne.symm hab]
                · simp [hya, hyb]
              · intro e _ he_ne
                rw [Pi.single_eq_of_ne he_ne, ite_self]
              · intro h; exact absurd (Finset.mem_univ _) h

          have hPairV0 : ∀ w ∈ lkVerts, delta₀ w + delta₀ v₀ ∈ LinearMap.range d₁ := by
            intro w hw
            have hWalk := hConnLk.2 w hw v₀ hv₀_lk
            refine Relation.ReflTransGen.head_induction_on hWalk ?_ ?_
            · have h0 : delta₀ v₀ + delta₀ v₀ = 0 := by
                ext y; simp [delta₀, CharTwo.add_self_eq_zero]
              rw [h0]; exact Submodule.zero_mem _
            · intro a b hab _ ih
              have h1 := hAdjInRange a b hab
              have hEqAdd : (delta₀ a + delta₀ b) + (delta₀ b + delta₀ v₀) =
                  delta₀ a + delta₀ v₀ := by
                ext y
                dsimp [Pi.add_apply]
                calc (delta₀ a y + delta₀ b y) + (delta₀ b y + delta₀ v₀ y)
                    = delta₀ a y + (delta₀ b y + delta₀ b y) + delta₀ v₀ y := by ring
                  _ = delta₀ a y + delta₀ v₀ y := by rw [CharTwo.add_self_eq_zero, add_zero]
              rw [← hEqAdd]
              exact Submodule.add_mem _ h1 ih

          have hx_decomp : x = ∑ w : ↥lkVerts, x w • (delta₀ w.1 + delta₀ v₀) := by
            ext y
            rw [Finset.sum_apply]
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
              ← Finset.sum_mul]
            have hx0 : (∑ w : ↥lkVerts, x w) = 0 := hx
            rw [hx0, zero_mul, add_zero]
            dsimp [delta₀]
            rw [Finset.sum_eq_single y]
            · simp
            · intro w _ hwy
              have hne : y.1 ≠ w.1 := fun h => hwy (Subtype.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hx_decomp]
          exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ (x w) (hPairV0 w.1 w.2)

      have hRankRangeD1 : Module.finrank (ZMod 2) (LinearMap.range d₁) + 1 = lkVerts.card := by
        rw [hRangeD1EqKerAug, Module.Dual.finrank_ker_add_one_of_ne_zero hAugNeZero,
            Module.finrank_pi, Fintype.card_coe]

      have hRankNullD1 :
          Module.finrank (ZMod 2) (LinearMap.range d₁) +
            Module.finrank (ZMod 2) (LinearMap.ker d₁) = lkEdgesSet.card := by
        simpa [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_range_add_finrank_ker d₁

      have hRangeEqKer : LinearMap.range d₂ = LinearMap.ker d₁ := by
        apply Submodule.eq_of_le_of_finrank_eq hRangeLeKer
        omega

      refine ⟨hBdryVertsNe, ?_, hDeg2⟩
      intro w₁ hw₁ w₂ hw₂
      let R_bdry : Fin K₁.n → Fin K₁.n → Prop :=
        fun a b => ∃ e' ∈ bdryLkEdgesSet, a ∈ e' ∧ b ∈ e'
      let V₁ : Finset (Fin K₁.n) := bdryLkVerts.filter (fun x => Relation.ReflTransGen R_bdry w₁ x)
      let E₁ : Finset (Finset (Fin K₁.n)) := bdryLkEdgesSet.filter (fun e' => ∃ x ∈ e', x ∈ V₁)

      have hEdgeClosure : ∀ e' ∈ bdryLkEdgesSet, ∀ y ∈ e', e' ∈ E₁ ↔ y ∈ V₁ := by
        intro e' he' y hy
        simp only [E₁, Finset.mem_filter]
        constructor
        · rintro ⟨_, x, hx_e', hx_V₁⟩
          have hx_reach : Relation.ReflTransGen R_bdry w₁ x := (Finset.mem_filter.mp hx_V₁).2
          have hy_bdry : y ∈ bdryLkVerts := (hMemBdryVerts y).mpr ⟨e', he', hy⟩
          exact Finset.mem_filter.mpr ⟨hy_bdry, hx_reach.tail ⟨e', he', hx_e', hy⟩⟩
        · intro hy_V₁
          exact ⟨he', y, hy, hy_V₁⟩

      let z₁ : ↥lkEdgesSet → ZMod 2 := fun e => if e.1 ∈ E₁ then 1 else 0
      have hz₁_ker : z₁ ∈ LinearMap.ker d₁ := by
        rw [LinearMap.mem_ker]
        ext v
        change (∑ e : ↥lkEdgesSet, if v.1 ∈ e.1 then (if e.1 ∈ E₁ then (1 : ZMod 2) else 0) else 0) = 0
        have hcongr :
            (∑ e : ↥lkEdgesSet, if v.1 ∈ e.1 then (if e.1 ∈ E₁ then (1 : ZMod 2) else 0) else 0) =
            ∑ e : ↥lkEdgesSet, if e.1 ∈ E₁ ∧ v.1 ∈ e.1 then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : v.1 ∈ e.1 <;> by_cases h2 : e.1 ∈ E₁ <;> simp [h1, h2]
        have hcoe := Finset.sum_coe_sort lkEdgesSet
          (fun e => if e ∈ E₁ ∧ v.1 ∈ e then (1 : ZMod 2) else 0)
        rw [hcongr, hcoe, ← Finset.sum_filter]
        have hE₁_sub_lk : E₁ ⊆ lkEdgesSet := fun e' he' =>
          ((hBdryEdgesIff e').mp (Finset.mem_filter.mp he').1).1
        have hFiltEq : lkEdgesSet.filter (fun e => e ∈ E₁ ∧ v.1 ∈ e) =
            E₁.filter (fun e => v.1 ∈ e) := by
          ext e; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hE₁_sub_lk h.1, h⟩⟩
        rw [hFiltEq, Finset.sum_const, nsmul_eq_mul, mul_one]
        by_cases hv_V₁ : v.1 ∈ V₁
        · have hEqInc : E₁.filter (fun e => v.1 ∈ e) = incBdryEdges v.1 := by
            ext e'
            simp only [Finset.mem_filter, hMemIncBdry]
            exact ⟨fun ⟨he'_E₁, hv_e'⟩ => ⟨(Finset.mem_filter.mp he'_E₁).1, hv_e'⟩,
                   fun ⟨he'_bdry, hv_e'⟩ => ⟨(hEdgeClosure e' he'_bdry v.1 hv_e').mpr hv_V₁, hv_e'⟩⟩
          have hv_bdry : v.1 ∈ bdryLkVerts := (Finset.mem_filter.mp hv_V₁).1
          rw [hEqInc, hDeg2 v.1 hv_bdry]
          exact hTwoZero
        · have hEmp : E₁.filter (fun e => v.1 ∈ e) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e' he'
            obtain ⟨he'_E₁, hv_e'⟩ := Finset.mem_filter.mp he'
            have he'_bdry : e' ∈ bdryLkEdgesSet := (Finset.mem_filter.mp he'_E₁).1
            exact hv_V₁ ((hEdgeClosure e' he'_bdry v.1 hv_e').mp he'_E₁)
          rw [hEmp]; simp

      rw [← hRangeEqKer] at hz₁_ker
      obtain ⟨c, hc⟩ := hz₁_ker
      have hIntZeroC : ∀ e : ↥lkEdgesSet, e.1 ∉ bdryLkEdgesSet → d₂ c e = 0 := by
        intro e he_not
        rw [hc]
        have hnotE : e.1 ∉ E₁ := fun he_E₁ => he_not (Finset.mem_filter.mp he_E₁).1
        simp [z₁, hnotE]
      have hPropsC := hConstAndBdryEval c hIntZeroC

      obtain ⟨e₁, he₁_bdry, hw₁_e₁⟩ := (hMemBdryVerts w₁).mp hw₁
      obtain ⟨e₂, he₂_bdry, hw₂_e₂⟩ := (hMemBdryVerts w₂).mp hw₂
      have hw₁_V₁ : w₁ ∈ V₁ := Finset.mem_filter.mpr ⟨hw₁, Relation.ReflTransGen.refl⟩
      have he₁_E₁ : e₁ ∈ E₁ := (hEdgeClosure e₁ he₁_bdry w₁ hw₁_e₁).mpr hw₁_V₁
      have he₁_lk : e₁ ∈ lkEdgesSet := ((hBdryEdgesIff e₁).mp he₁_bdry).1
      have he₂_lk : e₂ ∈ lkEdgesSet := ((hBdryEdgesIff e₂).mp he₂_bdry).1

      obtain ⟨f₁, hf₁_eval⟩ := hPropsC.2 e₁ he₁_lk he₁_bdry
      obtain ⟨f₂, hf₂_eval⟩ := hPropsC.2 e₂ he₂_lk he₂_bdry
      have hz₁_e₁ : z₁ ⟨e₁, he₁_lk⟩ = 1 := by simp [z₁, he₁_E₁]
      have hz₁_e₂ : z₁ ⟨e₂, he₂_lk⟩ = 1 := by
        calc z₁ ⟨e₂, he₂_lk⟩ = d₂ c ⟨e₂, he₂_lk⟩ := by rw [hc]
          _ = c f₂ := hf₂_eval
          _ = c f₁ := hPropsC.1 f₂ f₁
          _ = d₂ c ⟨e₁, he₁_lk⟩ := hf₁_eval.symm
          _ = z₁ ⟨e₁, he₁_lk⟩ := by rw [hc]
          _ = 1 := hz₁_e₁
      have he₂_E₁ : e₂ ∈ E₁ := by
        by_contra hnot
        simp [z₁, hnot] at hz₁_e₂
      have hw₂_V₁ : w₂ ∈ V₁ := (hEdgeClosure e₂ he₂_bdry w₂ hw₂_e₂).mp he₂_E₁
      exact (Finset.mem_filter.mp hw₂_V₁).2

    
    have hPuncture : ∃ (q_out : R3) (i₀ : Fin 3),
        q_out - K₁.pos u ∈ plCubeBdry ρ ∧
        |q_out i₀ - K₁.pos u i₀| = ρ ∧
        (∀ j : Fin 3, j ≠ i₀ → |q_out j - K₁.pos u j| < ρ) ∧
        q_out ∉ K₁.geomMap '' (K₁.closedStar u) := by
      let p_u : R3 := K₁.pos u
      let S_u : Set R3 := K₁.geomMap '' (K₁.closedStar u)
      have hGeomLinear : ∀ (a b : ℝ) (w₁ w₂ : Fin K₁.n → ℝ),
          K₁.geomMap (a • w₁ + b • w₂) = a • K₁.geomMap w₁ + b • K₁.geomMap w₂ := by
        intro a b w₁ w₂
        unfold CombMan3.geomMap
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum]
      have hStarShaped : ∀ q ∈ S_u, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          (1 - θ) • p_u + θ • q ∈ S_u := by
        rintro q ⟨w, ⟨t₁, ht₁, hu_t₁, hw_simp⟩, rfl⟩ θ ⟨hθ0, hθ1⟩
        let w' : Fin K₁.n → ℝ := (1 - θ) • eVert u + θ • w
        have he_simp : eVert u ∈ simplexCarrier K₁.n (tetFinset t₁) :=
          hMemSimpVert (tetFinset t₁) u hu_t₁
        have hw'_simp : w' ∈ simplexCarrier K₁.n (tetFinset t₁) := by
          refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (he_simp.1 i))
            (mul_nonneg hθ0 (hw_simp.1 i)), ?_, ?_⟩
          · simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, he_simp.2.1, hw_simp.2.1]
            ring
          · intro i hi
            simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              he_simp.2.2 i hi, hw_simp.2.2 i hi, mul_zero, add_zero]
        refine ⟨w', ⟨t₁, ht₁, hu_t₁, hw'_simp⟩, ?_⟩
        dsimp only [w', p_u]
        rw [hGeomLinear, hGeomVert u]

      obtain ⟨f₀, ⟨hf₀_card, hf₀_len⟩, hu_f₀⟩ := hBdry
      obtain ⟨t_star, ht_star_eq⟩ := List.length_eq_one_iff.mp hf₀_len
      have ht_star_mem_filt : t_star ∈ K₁.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) := by
        rw [ht_star_eq]; simp
      rw [List.mem_filter] at ht_star_mem_filt
      have ht_star_mem : t_star ∈ K₁.tets := ht_star_mem_filt.1
      have hf₀_sub : f₀ ⊆ tetFinset t_star := of_decide_eq_true ht_star_mem_filt.2
      have ht_star_uniq : ∀ t₁ ∈ K₁.tets, f₀ ⊆ tetFinset t₁ → t₁ = t_star := by
        intro t₁ ht₁ hsub
        have hmem : t₁ ∈ K₁.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) :=
          List.mem_filter.mpr ⟨ht₁, decide_eq_true hsub⟩
        rw [ht_star_eq] at hmem
        simpa using hmem
      have hEraseCard2 : (f₀.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu_f₀, hf₀_card]
      obtain ⟨w₁, w₂, hw12_ne, hEraseEq⟩ := Finset.card_eq_two.mp hEraseCard2
      have hu_ne_w1 : u ≠ w₁ := by
        intro heq; subst heq
        exact Finset.notMem_erase u f₀ (hEraseEq ▸ by simp)
      have hu_ne_w2 : u ≠ w₂ := by
        intro heq; subst heq
        exact Finset.notMem_erase u f₀ (hEraseEq ▸ by simp)
      have hf₀_eq : f₀ = {u, w₁, w₂} := by
        rw [← Finset.insert_erase hu_f₀, hEraseEq]
      have hSdiffCard1 : (tetFinset t_star \ f₀).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hf₀_sub
        rw [hf₀_card, (hTetCard4 t_star ht_star_mem).2.2.2.2.2.2] at hadd
        omega
      obtain ⟨w₃, hw₃_eq⟩ := Finset.card_eq_one.mp hSdiffCard1
      have hw₃_mem_sdiff : w₃ ∈ tetFinset t_star \ f₀ := hw₃_eq ▸ Finset.mem_singleton_self w₃
      have hw₃_not_f₀ : w₃ ∉ f₀ := (Finset.mem_sdiff.mp hw₃_mem_sdiff).2
      have hu_ne_w3 : u ≠ w₃ := fun h => hw₃_not_f₀ (h ▸ hu_f₀)
      have hw1_ne_w3 : w₁ ≠ w₃ := fun h => hw₃_not_f₀ (h ▸ (hf₀_eq ▸ by simp))
      have hw2_ne_w3 : w₂ ≠ w₃ := fun h => hw₃_not_f₀ (h ▸ (hf₀_eq ▸ by simp))
      have hTetStarEq : ({u, w₁, w₂, w₃} : Finset (Fin K₁.n)) = tetFinset t_star := by
        ext x; constructor
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl)
          · exact hf₀_sub hu_f₀
          · exact hf₀_sub (hf₀_eq ▸ by simp)
          · exact hf₀_sub (hf₀_eq ▸ by simp)
          · exact (Finset.mem_sdiff.mp hw₃_mem_sdiff).1
        · intro hx
          by_cases hxf : x ∈ f₀
          · rw [hf₀_eq] at hxf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxf ⊢
            rcases hxf with rfl | rfl | rfl <;> simp
          · have hxs : x ∈ tetFinset t_star \ f₀ := Finset.mem_sdiff.mpr ⟨hx, hxf⟩
            rw [hw₃_eq, Finset.mem_singleton] at hxs
            subst hxs; simp

      let T_star : Tet3 := (p_u, K₁.pos w₁, K₁.pos w₂, K₁.pos w₃)
      have hDetStarNe : tetDet T_star ≠ 0 :=
        hTetDetNeZero t_star ht_star_mem u w₁ w₂ w₃
          hu_ne_w1 hu_ne_w2 hu_ne_w3 hw12_ne hw1_ne_w3 hw2_ne_w3 hTetStarEq
      let N_star : R3 := tetNormal3 T_star
      have hNstarNe : N_star ≠ 0 := by
        intro h0
        have hb3_1 : tetBary3 T_star (K₁.pos w₃) = 1 := by
          simpa using (hTetBaryOfAffine T_star 0 0 0 1 hDetStarNe (by norm_num)).2.2.2
        unfold tetBary3 at hb3_1
        change inner ℝ N_star (K₁.pos w₃ - p_u) / tetDet T_star = 1 at hb3_1
        rw [h0, inner_zero_left, zero_div] at hb3_1
        norm_num at hb3_1
      have hNormNstarPos : 0 < ‖N_star‖ := norm_pos_iff.mpr hNstarNe

      let M_face : ℝ := 1 + ‖K₁.pos w₁ - p_u‖ + ‖K₁.pos w₂ - p_u‖
      have hMfacePos : 0 < M_face := by
        dsimp [M_face]
        linarith [norm_nonneg (K₁.pos w₁ - p_u), norm_nonneg (K₁.pos w₂ - p_u)]
      let δ : ℝ := min (1 / 8) (ρ / (4 * M_face))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hρ_pos (by linarith))
      have hδ_le1 : δ ≤ 1 / 8 := min_le_left _ _
      have hδ_le2 : δ ≤ ρ / (4 * M_face) := min_le_right _ _
      let z_star : Fin K₁.n → ℝ := (1 - 2 * δ) • eVert u + δ • eVert w₁ + δ • eVert w₂
      have hz_star_f₀ : z_star ∈ simplexCarrier K₁.n f₀ := by
        refine ⟨?_, ?_, ?_⟩
        · intro i; dsimp [z_star, eVert]; split_ifs <;> linarith
        · simp only [z_star, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          have h1 : (∑ i : Fin K₁.n, eVert u i) = 1 := (hMemSimpVert {u} u (by simp)).2.1
          have h2 : (∑ i : Fin K₁.n, eVert w₁ i) = 1 := (hMemSimpVert {w₁} w₁ (by simp)).2.1
          have h3 : (∑ i : Fin K₁.n, eVert w₂ i) = 1 := (hMemSimpVert {w₂} w₂ (by simp)).2.1
          rw [h1, h2, h3]; ring
        · intro i hi
          rw [hf₀_eq] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [z_star, eVert, hi.1, hi.2.1, hi.2.2]
      have hz_star_closed : z_star ∈ K₁.closedStar u :=
        ⟨t_star, ht_star_mem, hf₀_sub hu_f₀, hSimpMono hf₀_sub hz_star_f₀⟩
      let y_star : R3 := K₁.geomMap z_star
      have hy_star_eq : y_star - p_u = δ • (K₁.pos w₁ - p_u) + δ • (K₁.pos w₂ - p_u) := by
        have hg1 : K₁.geomMap z_star =
            (1 - 2 * δ) • p_u + δ • K₁.pos w₁ + δ • K₁.pos w₂ := by
          dsimp [z_star, p_u]
          rw [show (1 - 2 * δ) • eVert u + δ • eVert w₁ + δ • eVert w₂ =
              (1 - 2 * δ) • eVert u + ((1 : ℝ) • (δ • eVert w₁ + δ • eVert w₂)) by
                ext i; simp; ring]
          rw [hGeomLinear, hGeomLinear, one_smul, hGeomVert u, hGeomVert w₁, hGeomVert w₂]
          abel
        dsimp [y_star]; rw [hg1]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hy_star_norm : ‖y_star - p_u‖ < ρ / 4 := by
        rw [hy_star_eq]
        have htri : ‖δ • (K₁.pos w₁ - p_u) + δ • (K₁.pos w₂ - p_u)‖ ≤
            δ * (‖K₁.pos w₁ - p_u‖ + ‖K₁.pos w₂ - p_u‖) := by
          calc ‖δ • (K₁.pos w₁ - p_u) + δ • (K₁.pos w₂ - p_u)‖
              ≤ ‖δ • (K₁.pos w₁ - p_u)‖ + ‖δ • (K₁.pos w₂ - p_u)‖ := norm_add_le _ _
            _ = |δ| * ‖K₁.pos w₁ - p_u‖ + |δ| * ‖K₁.pos w₂ - p_u‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs]
            _ = δ * (‖K₁.pos w₁ - p_u‖ + ‖K₁.pos w₂ - p_u‖) := by
                rw [abs_of_pos hδ_pos]; ring
        have hltM : δ * (‖K₁.pos w₁ - p_u‖ + ‖K₁.pos w₂ - p_u‖) < δ * M_face := by
          dsimp [M_face]; nlinarith
        have hleρ : δ * M_face ≤ ρ / 4 := by
          have := (le_div_iff₀ (by linarith : 0 < 4 * M_face)).mp hδ_le2
          linarith
        linarith
      have hInnerYstar : inner ℝ N_star (y_star - p_u) = 0 := by
        have hB := (hFwdBary t_star ht_star_mem u w₁ w₂ w₃
          hu_ne_w1 hu_ne_w2 hu_ne_w3 hw12_ne hw1_ne_w3 hw2_ne_w3 hTetStarEq
          z_star (hSimpMono hf₀_sub hz_star_f₀)).2.2.2
        have hzw3 : z_star w₃ = 0 := hz_star_f₀.2.2 w₃ hw₃_not_f₀
        dsimp only [tetBary3, T_star, y_star] at hB
        rw [hzw3, div_eq_zero_iff] at hB
        exact hB.resolve_right hDetStarNe

      let S_other_tets : Set (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
        {t₁ | t₁ ∈ K₁.tets ∧ u ∈ tetFinset t₁ ∧ t₁ ≠ t_star}
      have hFin_other : S_other_tets.Finite :=
        (List.finite_toSet K₁.tets).subset (fun _ ht => ht.1)
      let K_other : Set R3 :=
        ⋃ t₁ ∈ S_other_tets, K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁)
      have hClosed_other : IsClosed K_other :=
        hFin_other.isClosed_biUnion fun t₁ _ => ((hCompSimp _).image hContGeom).isClosed
      have hy_not_other : y_star ∉ K_other := by
        intro hmem
        simp only [K_other, Set.mem_iUnion, S_other_tets] at hmem
        rcases hmem with ⟨t₁, ⟨ht₁, hu_t₁, hne_t₁⟩, w, hw_simp, hw_eq⟩
        have hw_star : w ∈ K₁.closedStar u := ⟨t₁, ht₁, hu_t₁, hw_simp⟩
        have hweq : w = z_star := hInjStar u hw_star hz_star_closed hw_eq
        have hf₀_sub_t₁ : f₀ ⊆ tetFinset t₁ := by
          intro x hx
          by_contra hx_not
          have hwx0 : w x = 0 := hw_simp.2.2 x hx_not
          rw [hweq] at hwx0
          rw [hf₀_eq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · dsimp [z_star, eVert] at hwx0
            simp [hu_ne_w1, hu_ne_w2] at hwx0; linarith
          · dsimp [z_star, eVert] at hwx0
            simp [hu_ne_w1.symm, hw12_ne] at hwx0; linarith
          · dsimp [z_star, eVert] at hwx0
            simp [hu_ne_w2.symm, hw12_ne.symm] at hwx0; linarith
        exact hne_t₁ (ht_star_uniq t₁ ht₁ hf₀_sub_t₁)
      obtain ⟨η₀, hη₀_pos, hBall_other⟩ :=
        Metric.isOpen_iff.mp hClosed_other.isOpen_compl y_star hy_not_other

      let η : ℝ := min η₀ (ρ / 2)
      have hη_pos : 0 < η := lt_min hη₀_pos (by linarith)
      have hη_le1 : η ≤ η₀ := min_le_left _ _
      have hη_le2 : η ≤ ρ / 2 := min_le_right _ _
      let s_D : ℝ := if 0 < tetDet T_star then 1 else -1
      have hsD_abs : |s_D| = 1 := by dsimp [s_D]; split_ifs <;> norm_num
      have hsD_div : s_D / tetDet T_star = 1 / |tetDet T_star| := by
        dsimp [s_D]
        split_ifs with hpos
        · rw [abs_of_pos hpos]
        · have hneg : tetDet T_star < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDetStarNe
          rw [abs_of_neg hneg]; ring
      let v_raw : R3 := (y_star - p_u) - ((η / (4 * ‖N_star‖)) * s_D) • N_star
      obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image Finset.univ (fun i : Fin 3 => |v_raw i|) Finset.univ_nonempty
      let σ₀ : ℝ := if 0 ≤ v_raw i₀ then 1 else -1
      have hσ₀_abs : |σ₀| = 1 := by dsimp [σ₀]; split_ifs <;> norm_num
      let ε' : ℝ := min (η / 8) (ρ / 8)
      have hε'_pos : 0 < ε' := lt_min (by linarith) (by linarith)
      have hε'_le1 : ε' ≤ η / 8 := min_le_left _ _
      have hε'_le2 : ε' ≤ ρ / 8 := min_le_right _ _
      let e_i0 : R3 := BraidClosure.mkR3
        (if i₀ = 0 then 1 else 0) (if i₀ = 1 then 1 else 0) (if i₀ = 2 then 1 else 0)
      have hEi0_apply : ∀ j : Fin 3, e_i0 j = if j = i₀ then 1 else 0 := by
        intro j; fin_cases j <;> fin_cases i₀ <;> rfl
      have hNormEi0 : ‖e_i0‖ = 1 := by
        have hsq : ‖e_i0‖ ^ 2 = ∑ j : Fin 3, ‖e_i0.ofLp j‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e_i0
        rw [Fin.sum_univ_three] at hsq
        have h0 : ‖e_i0.ofLp 0‖ ^ 2 = (e_i0 0) ^ 2 := by simp [Real.norm_eq_abs]
        have h1 : ‖e_i0.ofLp 1‖ ^ 2 = (e_i0 1) ^ 2 := by simp [Real.norm_eq_abs]
        have h2 : ‖e_i0.ofLp 2‖ ^ 2 = (e_i0 2) ^ 2 := by simp [Real.norm_eq_abs]
        rw [h0, h1, h2, hEi0_apply 0, hEi0_apply 1, hEi0_apply 2] at hsq
        have hsq_or : ‖e_i0‖ = 1 ∨ ‖e_i0‖ = -1 := by
          fin_cases i₀ <;> norm_num at hsq <;> exact hsq
        rcases hsq_or with h1' | hm1'
        · exact h1'
        · linarith [norm_nonneg e_i0]
      let v : R3 := v_raw + (ε' * σ₀) • e_i0
      have hv_i0_abs : |v i₀| = |v_raw i₀| + ε' := by
        have hvi0 : v i₀ = v_raw i₀ + ε' * σ₀ := by
          change v_raw i₀ + (ε' * σ₀) * e_i0 i₀ = v_raw i₀ + ε' * σ₀
          rw [hEi0_apply i₀]; simp
        rw [hvi0]
        dsimp [σ₀]
        split_ifs with hge
        · rw [mul_one, abs_of_nonneg hge, abs_of_pos (by linarith)]
        · have hlt : v_raw i₀ < 0 := not_le.mp hge
          rw [mul_neg_one, abs_of_neg hlt, abs_of_neg (by linarith)]; ring
      have hv_i0_pos : 0 < |v i₀| := by
        rw [hv_i0_abs]; linarith [abs_nonneg (v_raw i₀)]
      have hv_j_lt : ∀ j : Fin 3, j ≠ i₀ → |v j| < |v i₀| := by
        intro j hj
        have hvj : v j = v_raw j := by
          change v_raw j + (ε' * σ₀) * e_i0 j = v_raw j
          rw [hEi0_apply j]; simp [hj]
        rw [hvj, hv_i0_abs]
        linarith [hi₀_max j (Finset.mem_univ j)]
      have hNormStep1 : ‖((η / (4 * ‖N_star‖)) * s_D) • N_star‖ = η / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hsD_abs, mul_one,
            abs_of_pos (div_pos hη_pos (by linarith))]
        field_simp [ne_of_gt hNormNstarPos]
      have hNormStep2 : ‖(ε' * σ₀) • e_i0‖ = ε' := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ₀_abs, mul_one,
            abs_of_pos hε'_pos, hNormEi0, mul_one]
      have hpv_ball : p_u + v ∈ Metric.ball y_star η₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hrew : (p_u + v) - y_star =
            (ε' * σ₀) • e_i0 - ((η / (4 * ‖N_star‖)) * s_D) • N_star := by
          dsimp [v, v_raw]; abel
        rw [hrew]
        have htri := norm_sub_le ((ε' * σ₀) • e_i0) (((η / (4 * ‖N_star‖)) * s_D) • N_star)
        rw [hNormStep1, hNormStep2] at htri
        linarith
      have hpv_not_other : p_u + v ∉ K_other := hBall_other hpv_ball
      have hv_norm_lt : ‖v‖ < ρ := by
        have h1 : ‖v_raw‖ ≤ ‖y_star - p_u‖ + η / 4 := by
          calc ‖v_raw‖
              ≤ ‖y_star - p_u‖ + ‖((η / (4 * ‖N_star‖)) * s_D) • N_star‖ := norm_sub_le _ _
            _ = ‖y_star - p_u‖ + η / 4 := by rw [hNormStep1]
        have h2 : ‖v‖ ≤ ‖v_raw‖ + ε' := by
          calc ‖v‖ ≤ ‖v_raw‖ + ‖(ε' * σ₀) • e_i0‖ := norm_add_le _ _
            _ = ‖v_raw‖ + ε' := by rw [hNormStep2]
        linarith
      have hv_i0_lt_ρ : |v i₀| < ρ :=
        lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i₀) hv_norm_lt
      have hBary3_neg : tetBary3 T_star (p_u + v) < 0 := by
        have hsub : (p_u + v) - T_star.1 = v := by dsimp [T_star]; abel
        unfold tetBary3
        rw [hsub]
        change inner ℝ N_star (v_raw + (ε' * σ₀) • e_i0) / tetDet T_star < 0
        rw [inner_add_right, add_div]
        have hInRaw : inner ℝ N_star v_raw / tetDet T_star =
            -(η * ‖N_star‖) / (4 * |tetDet T_star|) := by
          dsimp [v_raw]
          rw [inner_sub_right, hInnerYstar, zero_sub, inner_smul_right, real_inner_self_eq_norm_sq]
          calc -((η / (4 * ‖N_star‖) * s_D) * ‖N_star‖ ^ 2) / tetDet T_star
              = -((η / (4 * ‖N_star‖)) * ‖N_star‖ ^ 2) * (s_D / tetDet T_star) := by ring
            _ = -(η * ‖N_star‖ / 4) * (1 / |tetDet T_star|) := by
                rw [hsD_div]
                congr 1
                field_simp [ne_of_gt hNormNstarPos]
            _ = -(η * ‖N_star‖) / (4 * |tetDet T_star|) := by ring
        have hInPert : |inner ℝ N_star ((ε' * σ₀) • e_i0) / tetDet T_star| ≤
            (η * ‖N_star‖) / (8 * |tetDet T_star|) := by
          rw [abs_div]
          have hcs : |inner ℝ N_star ((ε' * σ₀) • e_i0)| ≤ ‖N_star‖ * ε' := by
            calc |inner ℝ N_star ((ε' * σ₀) • e_i0)|
                ≤ ‖N_star‖ * ‖(ε' * σ₀) • e_i0‖ := abs_real_inner_le_norm _ _
              _ = ‖N_star‖ * ε' := by rw [hNormStep2]
          have hnum : ‖N_star‖ * ε' ≤ (η * ‖N_star‖) / 8 := by nlinarith
          calc |inner ℝ N_star ((ε' * σ₀) • e_i0)| / |tetDet T_star|
              ≤ ((η * ‖N_star‖) / 8) / |tetDet T_star| :=
                div_le_div_of_nonneg_right (le_trans hcs hnum) (abs_nonneg _)
            _ = (η * ‖N_star‖) / (8 * |tetDet T_star|) := by ring
        have hPertHi := (abs_le.mp hInPert).2
        have hPosTerm : 0 < (η * ‖N_star‖) / (8 * |tetDet T_star|) :=
          div_pos (mul_pos hη_pos hNormNstarPos) (mul_pos (by norm_num) (abs_pos.mpr hDetStarNe))
        rw [hInRaw]
        have hHalf : -(η * ‖N_star‖) / (4 * |tetDet T_star|) =
            -2 * ((η * ‖N_star‖) / (8 * |tetDet T_star|)) := by ring
        linarith
      have hpv_not_Su : p_u + v ∉ S_u := by
        rintro ⟨w, ⟨t₁, ht₁, hu_t₁, hw_simp⟩, hw_eq⟩
        by_cases ht_eq : t₁ = t_star
        · subst ht_eq
          have hb3 := (hFwdBary t₁ ht₁ u w₁ w₂ w₃
            hu_ne_w1 hu_ne_w2 hu_ne_w3 hw12_ne hw1_ne_w3 hw2_ne_w3 hTetStarEq w hw_simp).2.2.2
          change tetBary3 T_star (K₁.geomMap w) = w w₃ at hb3
          rw [hw_eq] at hb3
          linarith [hw_simp.1 w₃]
        · exact hpv_not_other (Set.mem_biUnion ⟨ht₁, hu_t₁, ht_eq⟩ ⟨w, hw_simp, hw_eq⟩)

      let scale : ℝ := ρ / |v i₀|
      have hscale_pos : 0 < scale := div_pos hρ_pos hv_i0_pos
      let q_out : R3 := p_u + scale • v
      have hq_diff : q_out - p_u = scale • v := by dsimp [q_out]; abel
      have hq_eq_i0 : |q_out i₀ - p_u i₀| = ρ := by
        change |(q_out - p_u) i₀| = ρ
        rw [hq_diff]
        change |scale * v i₀| = ρ
        rw [abs_mul, abs_of_pos hscale_pos]
        exact div_mul_cancel₀ ρ (ne_of_gt hv_i0_pos)
      have hq_lt_j : ∀ j : Fin 3, j ≠ i₀ → |q_out j - p_u j| < ρ := by
        intro j hj
        change |(q_out - p_u) j| < ρ
        rw [hq_diff]
        change |scale * v j| < ρ
        rw [abs_mul, abs_of_pos hscale_pos]
        calc scale * |v j|
            < scale * |v i₀| := mul_lt_mul_of_pos_left (hv_j_lt j hj) hscale_pos
          _ = ρ := div_mul_cancel₀ ρ (ne_of_gt hv_i0_pos)
      have hq_bdry : q_out - p_u ∈ plCubeBdry ρ := by
        refine ⟨?_, ?_⟩
        · intro k
          by_cases hk : k = i₀
          · subst hk; exact le_of_eq hq_eq_i0
          · exact le_of_lt (hq_lt_j k hk)
        · intro hopen
          have := hopen i₀
          change |q_out i₀ - p_u i₀| < ρ at this
          linarith [hq_eq_i0]
      have hq_not_Su : q_out ∉ S_u := by
        intro hq_in
        let θ : ℝ := |v i₀| / ρ
        have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (abs_nonneg _) (le_of_lt hρ_pos), (div_le_one hρ_pos).mpr (le_of_lt hv_i0_lt_ρ)⟩
        have hMemSeg := hStarShaped q_out hq_in θ hθ_mem
        have hSegEq : (1 - θ) • p_u + θ • q_out = p_u + v := by
          dsimp [q_out, θ, scale]
          have hmul : (|v i₀| / ρ) * (ρ / |v i₀|) = 1 := by
            field_simp [ne_of_gt hρ_pos, ne_of_gt hv_i0_pos]
          ext k
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc (1 - |v i₀| / ρ) * p_u k + |v i₀| / ρ * (p_u k + ρ / |v i₀| * v k)
              = p_u k + ((|v i₀| / ρ) * (ρ / |v i₀|)) * v k := by ring
            _ = p_u k + v k := by rw [hmul, one_mul]
        rw [hSegEq] at hMemSeg
        exact hpv_not_Su hMemSeg
      exact ⟨q_out, i₀, hq_bdry, hq_eq_i0, hq_lt_j, hq_not_Su⟩

    exact ⟨hBdryCycle.1, hBdryCycle.2.1, hBdryCycle.2.2, hPuncture⟩

