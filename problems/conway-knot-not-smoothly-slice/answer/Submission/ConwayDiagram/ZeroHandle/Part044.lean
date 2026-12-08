import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part043

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1_surf2_sphere_or_cap_homeo_euler : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
    tris ≠ [] →
    tris.Nodup →
    (∀ f ∈ tris, f.card = 3) →
    (∀ e ∈ surf2Edges N tris,
      (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
    (∀ u ∈ surf2Verts N tris,
      let lkEdges := (tris.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      IsSimpleGraphConn lkVerts lkEdges) →
    IsSimpleGraphConn (surf2Verts N tris) tris →
    ((surf2BdryEdges N tris = ∅ →
      (∃ (φ : (Fin N → ℝ) → R3) (ψ : R3 → (Fin N → ℝ)),
        ContinuousOn φ (surf2Carrier N tris) ∧
        ContinuousOn ψ (closedCube3 1 \ openCube3 1) ∧
        Set.MapsTo φ (surf2Carrier N tris) (closedCube3 1 \ openCube3 1) ∧
        Set.MapsTo ψ (closedCube3 1 \ openCube3 1) (surf2Carrier N tris) ∧
        (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, φ (ψ x) = x)) →
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 2) ∧
     ((surf2BdryEdges N tris).Nonempty →
      (∃ (φ : (Fin N → ℝ) → R3) (ψ : R3 → (Fin N → ℝ)),
        let Cap_plus := {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
        ContinuousOn φ (surf2Carrier N tris) ∧
        ContinuousOn ψ Cap_plus ∧
        Set.MapsTo φ (surf2Carrier N tris) Cap_plus ∧
        Set.MapsTo ψ Cap_plus (surf2Carrier N tris) ∧
        (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) ∧
        (∀ x ∈ Cap_plus, φ (ψ x) = x)) →
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 1)) :=
by
  
  
  
  have hSecEngine : ∀ (E : Type) [TopologicalSpace E] (N : ℕ) (S : Set (Fin N → ℝ))
      (π : E → ↥S),
      IsCoveringMap π →
      Function.Surjective π →
      (((∃ (φ : (Fin N → ℝ) → R3) (ψ : R3 → (Fin N → ℝ)),
          ContinuousOn φ S ∧
          ContinuousOn ψ (closedCube3 1 \ openCube3 1) ∧
          Set.MapsTo φ S (closedCube3 1 \ openCube3 1) ∧
          Set.MapsTo ψ (closedCube3 1 \ openCube3 1) S ∧
          (∀ w ∈ S, ψ (φ w) = w) ∧
          (∀ x ∈ closedCube3 1 \ openCube3 1, φ (ψ x) = x)) →
        ∃ σ : ↥S → E, Continuous σ ∧ ∀ y : ↥S, π (σ y) = y) ∧
       ((∃ (φ : (Fin N → ℝ) → R3) (ψ : R3 → (Fin N → ℝ)),
          let Cap_plus := {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ S ∧
          ContinuousOn ψ Cap_plus ∧
          Set.MapsTo φ S Cap_plus ∧
          Set.MapsTo ψ Cap_plus S ∧
          (∀ w ∈ S, ψ (φ w) = w) ∧
          (∀ x ∈ Cap_plus, φ (ψ x) = x)) →
        ∃ σ : ↥S → E, Continuous σ ∧ ∀ y : ↥S, π (σ y) = y)) := by
    intro E _ N S π hCov hSurj
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_mk : ∀ {X : Type} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ},
        Continuous f₀ → Continuous f₁ → Continuous f₂ →
        Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
      intro X _ f₀ f₁ f₂ hf₀ hf₁ hf₂
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · simpa using hf₀
      · simpa using hf₁
      · simpa using hf₂
    have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
      intro x y h0 h1 h2
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hClosedCube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hOpenCube1 : IsOpen (openCube3 1) := by
      have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
        ext x; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    let Bdry : Set R3 := closedCube3 1 \ openCube3 1
    let Cap_plus : Set R3 := {x : R3 | x ∈ Bdry ∧ 0 ≤ x 2}
    let Cap_minus : Set R3 := {x : R3 | x ∈ Bdry ∧ x 2 ≤ 0}
    let Rim_0 : Set R3 := Cap_plus ∩ Cap_minus
    let p₀ : R3 := BraidClosure.mkR3 1 0 0
    have hClosedBdry : IsClosed Bdry := hClosedCube1.sdiff hOpenCube1
    have hClosedPlus : IsClosed Cap_plus :=
      hClosedBdry.inter (isClosed_le continuous_const (hCont_coord 2))
    have hClosedMinus : IsClosed Cap_minus :=
      hClosedBdry.inter (isClosed_le (hCont_coord 2) continuous_const)
    have hBdryUnion : Bdry = Cap_plus ∪ Cap_minus := by
      ext x
      constructor
      · intro hx
        rcases le_total 0 (x 2) with hpos | hneg
        · exact Or.inl ⟨hx, hpos⟩
        · exact Or.inr ⟨hx, hneg⟩
      · rintro (h | h) <;> exact h.1
    have hp₀_coords : p₀ 0 = 1 ∧ p₀ 1 = 0 ∧ p₀ 2 = 0 := by simp [p₀, BraidClosure.mkR3]
    have hp₀_rim : p₀ ∈ Rim_0 := by
      have hp₀_cl : p₀ ∈ closedCube3 1 := by
        intro i; fin_cases i <;> simp [p₀, BraidClosure.mkR3]
      have hp₀_not_op : p₀ ∉ openCube3 1 := by
        intro hop
        have h0 := hop 0
        simp [p₀, BraidClosure.mkR3] at h0
      exact ⟨⟨⟨hp₀_cl, hp₀_not_op⟩, by simp [hp₀_coords.2.2]⟩,
             ⟨⟨hp₀_cl, hp₀_not_op⟩, by simp [hp₀_coords.2.2]⟩⟩
    have hPreconn_Rim : IsPreconnected Rim_0 := by
      let boxSet := fun (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) =>
        {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}
      have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
          a ≤ α * c + β * d := by
        intro α β a c d hα hβ hαβ hc hd
        calc a = (α + β) * a := by rw [hαβ, one_mul]
          _ = α * a + β * a := by ring
          _ ≤ α * c + β * d :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
      have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
          α * c + β * d ≤ b := by
        intro α β b c d hα hβ hαβ hc hd
        calc α * c + β * d
            ≤ α * b + β * b :=
              add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
      have hBoxConv : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ, Convex ℝ (boxSet a₀ b₀ a₁ b₁ a₂ b₂) := by
        intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
        rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
        rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
        have h0 : (α • x + β • y) 0 = α * x 0 + β * y 0 := by simp
        have h1 : (α • x + β • y) 1 = α * x 1 + β * y 1 := by simp
        have h2 : (α • x + β • y) 2 = α * x 2 + β * y 2 := by simp
        exact ⟨by rw [h0]; exact hConvLo hα hβ hαβ hx0a hy0a,
               by rw [h0]; exact hConvHi hα hβ hαβ hx0b hy0b,
               by rw [h1]; exact hConvLo hα hβ hαβ hx1a hy1a,
               by rw [h1]; exact hConvHi hα hβ hαβ hx1b hy1b,
               by rw [h2]; exact hConvLo hα hβ hαβ hx2a hy2a,
               by rw [h2]; exact hConvHi hα hβ hαβ hx2b hy2b⟩
      let S_E := boxSet 1 1 (-1) 1 0 0
      let S_N := boxSet (-1) 1 1 1 0 0
      let S_W := boxSet (-1) (-1) (-1) 1 0 0
      let S_S := boxSet (-1) 1 (-1) (-1) 0 0
      have hEN : IsPreconnected (S_E ∪ S_N) := by
        refine (hBoxConv _ _ _ _ _ _).isPreconnected.union (BraidClosure.mkR3 1 1 0) ?_ ?_
          (hBoxConv _ _ _ _ _ _).isPreconnected
        · simp [boxSet, BraidClosure.mkR3]
        · simp [S_N, boxSet, BraidClosure.mkR3]
      have hENW : IsPreconnected ((S_E ∪ S_N) ∪ S_W) := by
        refine hEN.union (BraidClosure.mkR3 (-1) 1 0) ?_ ?_ (hBoxConv _ _ _ _ _ _).isPreconnected
        · right; simp [S_N, boxSet, BraidClosure.mkR3]
        · simp [S_W, boxSet, BraidClosure.mkR3]
      have hENWS : IsPreconnected (((S_E ∪ S_N) ∪ S_W) ∪ S_S) := by
        refine hENW.union (BraidClosure.mkR3 (-1) (-1) 0) ?_ ?_ (hBoxConv _ _ _ _ _ _).isPreconnected
        · right; simp [S_W, boxSet, BraidClosure.mkR3]
        · simp [S_S, boxSet, BraidClosure.mkR3]
      have hRimEq : Rim_0 = (((S_E ∪ S_N) ∪ S_W) ∪ S_S) := by
        ext x
        constructor
        · rintro ⟨⟨⟨hcl, hnop⟩, hge⟩, ⟨_, hle⟩⟩
          have hx2 : x 2 = 0 := le_antisymm hle hge
          have hx0_abs : |x 0| ≤ 1 := hcl 0
          have hx1_abs : |x 1| ≤ 1 := hcl 1
          rcases abs_le.mp hx0_abs with ⟨hx0a, hx0b⟩
          rcases abs_le.mp hx1_abs with ⟨hx1a, hx1b⟩
          have hEdge : |x 0| = 1 ∨ |x 1| = 1 := by
            by_contra hne
            push_neg at hne
            have hlt0 : |x 0| < 1 := lt_of_le_of_ne hx0_abs hne.1
            have hlt1 : |x 1| < 1 := lt_of_le_of_ne hx1_abs hne.2
            apply hnop
            intro i; fin_cases i
            · exact hlt0
            · exact hlt1
            · simp [hx2]
          rcases hEdge with h0 | h1
          · rcases eq_or_eq_neg_of_abs_eq h0 with hx0 | hx0
            · left; left; left; exact ⟨by linarith, by linarith, hx1a, hx1b, by linarith, by linarith⟩
            · left; right; exact ⟨by linarith, by linarith, hx1a, hx1b, by linarith, by linarith⟩
          · rcases eq_or_eq_neg_of_abs_eq h1 with hx1 | hx1
            · left; left; right; exact ⟨hx0a, hx0b, by linarith, by linarith, by linarith, by linarith⟩
            · right; exact ⟨hx0a, hx0b, by linarith, by linarith, by linarith, by linarith⟩
        · intro hx
          have hBounds : |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ x 2 = 0 ∧ (|x 0| = 1 ∨ |x 1| = 1) := by
            rcases hx with ((h | h) | h) | h <;> rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            · refine ⟨abs_le.mpr ⟨by linarith, h0b⟩, abs_le.mpr ⟨h1a, h1b⟩, by linarith, Or.inl ?_⟩
              have : x 0 = 1 := by linarith
              simp [this]
            · refine ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨by linarith, h1b⟩, by linarith, Or.inr ?_⟩
              have : x 1 = 1 := by linarith
              simp [this]
            · refine ⟨abs_le.mpr ⟨h0a, by linarith⟩, abs_le.mpr ⟨h1a, h1b⟩, by linarith, Or.inl ?_⟩
              have : x 0 = -1 := by linarith
              simp [this]
            · refine ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨h1a, by linarith⟩, by linarith, Or.inr ?_⟩
              have : x 1 = -1 := by linarith
              simp [this]
          rcases hBounds with ⟨h0, h1, h2, hEd⟩
          have hcl : x ∈ closedCube3 1 := by
            intro i; fin_cases i
            · exact h0
            · exact h1
            · simp [h2]
          have hnop : x ∉ openCube3 1 := by
            intro hop
            rcases hEd with h0eq | h1eq
            · have := hop 0; linarith
            · have := hop 1; linarith
          exact ⟨⟨⟨hcl, hnop⟩, by linarith⟩, ⟨⟨hcl, hnop⟩, by linarith⟩⟩
      rw [hRimEq]
      exact hENWS

    
    let Pi_plus : R3 → ℝ × ℝ := fun x => ((1 - x 2 / 2) * x 0, (1 - x 2 / 2) * x 1)
    let m_sq : ℝ × ℝ → ℝ := fun p => max (max (|p.1|) (|p.2|)) (1 / 2)
    let Pi_inv : ℝ × ℝ → R3 := fun p =>
      BraidClosure.mkR3 (p.1 / m_sq p) (p.2 / m_sq p) (2 - 2 * m_sq p)
    have hm_ge : ∀ p : ℝ × ℝ, 1 / 2 ≤ m_sq p := fun p => le_max_right _ _
    have hm_pos : ∀ p : ℝ × ℝ, 0 < m_sq p := fun p => lt_of_lt_of_le (by norm_num) (hm_ge p)
    have hm_ne : ∀ p : ℝ × ℝ, m_sq p ≠ 0 := fun p => ne_of_gt (hm_pos p)
    have hCont_Pi : Continuous Pi_plus :=
      ((continuous_const.sub ((hCont_coord 2).div_const 2)).mul (hCont_coord 0)).prodMk
        ((continuous_const.sub ((hCont_coord 2).div_const 2)).mul (hCont_coord 1))
    have hCont_m : Continuous m_sq :=
      (continuous_fst.abs.max continuous_snd.abs).max continuous_const
    have hCont_PiInv : Continuous Pi_inv :=
      hCont_mk (f₀ := fun p : ℝ × ℝ => p.1 / m_sq p) (f₁ := fun p : ℝ × ℝ => p.2 / m_sq p)
        (f₂ := fun p : ℝ × ℝ => 2 - 2 * m_sq p)
        (continuous_fst.div hCont_m hm_ne) (continuous_snd.div hCont_m hm_ne)
        (continuous_const.sub (continuous_const.mul hCont_m))
    have hMaps_Pi : Set.MapsTo Pi_plus Cap_plus (closedSquare2 1) := by
      rintro x ⟨⟨hcl, _⟩, hx2_ge⟩
      have hx0 : |x 0| ≤ 1 := hcl 0
      have hx1 : |x 1| ≤ 1 := hcl 1
      have hx2 : |x 2| ≤ 1 := hcl 2
      have hx2_le : x 2 ≤ 1 := (abs_le.mp hx2).2
      have hs_nn : 0 ≤ 1 - x 2 / 2 := by linarith
      have hs_le : 1 - x 2 / 2 ≤ 1 := by linarith
      dsimp [Pi_plus, closedSquare2]
      rw [abs_mul, abs_mul, abs_of_nonneg hs_nn]
      exact ⟨by nlinarith [abs_nonneg (x 0)], by nlinarith [abs_nonneg (x 1)]⟩
    have hMaps_PiInv : Set.MapsTo Pi_inv (closedSquare2 1) Cap_plus := by
      rintro p ⟨hp1, hp2⟩
      have hm_le : m_sq p ≤ 1 := max_le (max_le hp1 hp2) (by norm_num)
      have hp1_le_m : |p.1| ≤ m_sq p := le_trans (le_max_left _ _) (le_max_left _ _)
      have hp2_le_m : |p.2| ≤ m_sq p := le_trans (le_max_right _ _) (le_max_left _ _)
      have hpos := hm_pos p
      have hge := hm_ge p
      have hdiv1 : |p.1 / m_sq p| ≤ 1 := by
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        exact hp1_le_m
      have hdiv2 : |p.2 / m_sq p| ≤ 1 := by
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        exact hp2_le_m
      have hcl : Pi_inv p ∈ closedCube3 1 := by
        intro i; fin_cases i
        · simpa [Pi_inv, BraidClosure.mkR3] using hdiv1
        · simpa [Pi_inv, BraidClosure.mkR3] using hdiv2
        · simp [Pi_inv, BraidClosure.mkR3]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hnop : Pi_inv p ∉ openCube3 1 := by
        intro hop
        have hop0 : |p.1 / m_sq p| < 1 := by simpa [Pi_inv, BraidClosure.mkR3] using hop 0
        have hop1 : |p.2 / m_sq p| < 1 := by simpa [Pi_inv, BraidClosure.mkR3] using hop 1
        have hop2 : |2 - 2 * m_sq p| < 1 := by simpa [Pi_inv, BraidClosure.mkR3] using hop 2
        rcases le_or_gt (max (|p.1|) (|p.2|)) (1 / 2) with hsmall | hbig
        · have hm_eq : m_sq p = 1 / 2 := max_eq_right hsmall
          rw [hm_eq] at hop2
          norm_num at hop2
        · have hm_eq : m_sq p = max (|p.1|) (|p.2|) := max_eq_left (le_of_lt hbig)
          rcases max_choice (|p.1|) (|p.2|) with hc1 | hc2
          · have h1 : |p.1 / m_sq p| = 1 := by
              rw [abs_div, abs_of_pos hpos, hm_eq, hc1, div_self (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_of_lt (hc1 ▸ hbig))))]
            linarith
          · have h2 : |p.2 / m_sq p| = 1 := by
              rw [abs_div, abs_of_pos hpos, hm_eq, hc2, div_self (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_of_lt (hc2 ▸ hbig))))]
            linarith
      exact ⟨⟨hcl, hnop⟩, by simp [Pi_inv, BraidClosure.mkR3]; linarith⟩
    have hLeft_Pi : ∀ x ∈ Cap_plus, Pi_inv (Pi_plus x) = x := by
      rintro x ⟨⟨hcl, hnop⟩, hx2_ge⟩
      have hx0 : |x 0| ≤ 1 := hcl 0
      have hx1 : |x 1| ≤ 1 := hcl 1
      have hx2_le : x 2 ≤ 1 := (abs_le.mp (hcl 2)).2
      let s := 1 - x 2 / 2
      have hs_ge : 1 / 2 ≤ s := by dsimp [s]; linarith
      have hs_pos : 0 < s := by linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hBdryCases : x 2 = 1 ∨ |x 0| = 1 ∨ |x 1| = 1 := by
        by_contra hne
        push_neg at hne
        apply hnop
        intro i; fin_cases i
        · exact lt_of_le_of_ne hx0 hne.2.1
        · exact lt_of_le_of_ne hx1 hne.2.2
        · have hx2_lt : x 2 < 1 := lt_of_le_of_ne hx2_le hne.1
          change |x 2| < 1
          exact abs_lt.mpr ⟨by linarith, hx2_lt⟩
      have hm_val : m_sq (Pi_plus x) = s := by
        dsimp [m_sq, Pi_plus]
        rw [abs_mul, abs_mul, abs_of_pos hs_pos]
        rcases hBdryCases with hx2_eq | hx0_eq | hx1_eq
        · have hs_half : s = 1 / 2 := by dsimp [s]; linarith
          rw [hs_half]
          exact max_eq_right (max_le (by nlinarith) (by nlinarith))
        · rw [hx0_eq, mul_one]
          have hmax1 : max s (s * |x 1|) = s := max_eq_left (by nlinarith)
          rw [hmax1]
          exact max_eq_left hs_ge
        · rw [hx1_eq, mul_one]
          have hmax1 : max (s * |x 0|) s = s := max_eq_right (by nlinarith)
          rw [hmax1]
          exact max_eq_left hs_ge
      apply hR3_ext
      · simp [Pi_inv, Pi_plus, BraidClosure.mkR3, hm_val]
        change (s * x 0) / s = x 0
        exact mul_div_cancel_left₀ (x 0) hs_ne
      · simp [Pi_inv, Pi_plus, BraidClosure.mkR3, hm_val]
        change (s * x 1) / s = x 1
        exact mul_div_cancel_left₀ (x 1) hs_ne
      · simp [Pi_inv, BraidClosure.mkR3, hm_val]
        dsimp [s]; ring
    have hPi_p₀ : Pi_plus p₀ = (1, 0) := by
      ext <;> simp [Pi_plus, hp₀_coords.1, hp₀_coords.2.1, hp₀_coords.2.2]
    have hp₀_plus : p₀ ∈ Cap_plus := hp₀_rim.1
    have hp₀_minus : p₀ ∈ Cap_minus := hp₀_rim.2

    
    let H_plus : ℝ × R3 → R3 := fun tx =>
      Pi_inv ((1 - tx.1) + tx.1 * (Pi_plus tx.2).1, tx.1 * (Pi_plus tx.2).2)
    let reflZ : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 1) (-x 2)
    let H_minus : ℝ × R3 → R3 := fun tx => reflZ (H_plus (tx.1, reflZ tx.2))
    have hCont_Hplus : Continuous H_plus :=
      hCont_PiInv.comp
        (((continuous_const.sub continuous_fst).add
            (continuous_fst.mul ((hCont_Pi.comp continuous_snd).fst))).prodMk
          (continuous_fst.mul ((hCont_Pi.comp continuous_snd).snd)))
    have hCont_reflZ : Continuous reflZ :=
      hCont_mk (hCont_coord 0) (hCont_coord 1) (hCont_coord 2).neg
    have hCont_Hminus : Continuous H_minus :=
      hCont_reflZ.comp (hCont_Hplus.comp (continuous_fst.prodMk (hCont_reflZ.comp continuous_snd)))
    have hHplus_maps : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Cap_plus, H_plus (t, x) ∈ Cap_plus := by
      rintro t ⟨ht0, ht1⟩ x hx
      obtain ⟨hq1, hq2⟩ := hMaps_Pi hx
      rcases abs_le.mp hq1 with ⟨hq1a, hq1b⟩
      rcases abs_le.mp hq2 with ⟨hq2a, hq2b⟩
      apply hMaps_PiInv
      exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    have hHplus_0 : ∀ x : R3, H_plus (0, x) = p₀ := by
      intro x
      dsimp [H_plus]
      have hEq : ((1 - (0 : ℝ)) + 0 * (Pi_plus x).1, (0 : ℝ) * (Pi_plus x).2) = Pi_plus p₀ := by
        rw [hPi_p₀]; ext <;> ring
      rw [hEq, hLeft_Pi p₀ hp₀_plus]
    have hHplus_1 : ∀ x ∈ Cap_plus, H_plus (1, x) = x := by
      intro x hx
      dsimp [H_plus]
      have hEq : ((1 - (1 : ℝ)) + 1 * (Pi_plus x).1, (1 : ℝ) * (Pi_plus x).2) = Pi_plus x := by
        ext <;> ring
      rw [hEq, hLeft_Pi x hx]
    have hHplus_p0 : ∀ t : ℝ, H_plus (t, p₀) = p₀ := by
      intro t
      dsimp [H_plus]
      rw [hPi_p₀]
      have hEq : ((1 - t) + t * (1 : ℝ), t * (0 : ℝ)) = Pi_plus p₀ := by
        rw [hPi_p₀]; ext <;> ring
      rw [hEq, hLeft_Pi p₀ hp₀_plus]
    have hreflZ_inv : ∀ x : R3, reflZ (reflZ x) = x := by
      intro x; apply hR3_ext <;> simp [reflZ, BraidClosure.mkR3]
    have hreflZ_p0 : reflZ p₀ = p₀ := by
      apply hR3_ext <;> simp [reflZ, p₀, BraidClosure.mkR3]
    have hreflZ_minus_to_plus : ∀ x ∈ Cap_minus, reflZ x ∈ Cap_plus := by
      rintro x ⟨⟨hcl, hnop⟩, hx2⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i; fin_cases i
        · simpa [reflZ, BraidClosure.mkR3] using hcl 0
        · simpa [reflZ, BraidClosure.mkR3] using hcl 1
        · simpa [reflZ, BraidClosure.mkR3] using hcl 2
      · intro hop; apply hnop
        intro i; fin_cases i
        · simpa [reflZ, BraidClosure.mkR3] using hop 0
        · simpa [reflZ, BraidClosure.mkR3] using hop 1
        · simpa [reflZ, BraidClosure.mkR3] using hop 2
      · simp [reflZ, BraidClosure.mkR3]; linarith
    have hreflZ_plus_to_minus : ∀ x ∈ Cap_plus, reflZ x ∈ Cap_minus := by
      rintro x ⟨⟨hcl, hnop⟩, hx2⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i; fin_cases i
        · simpa [reflZ, BraidClosure.mkR3] using hcl 0
        · simpa [reflZ, BraidClosure.mkR3] using hcl 1
        · simpa [reflZ, BraidClosure.mkR3] using hcl 2
      · intro hop; apply hnop
        intro i; fin_cases i
        · simpa [reflZ, BraidClosure.mkR3] using hop 0
        · simpa [reflZ, BraidClosure.mkR3] using hop 1
        · simpa [reflZ, BraidClosure.mkR3] using hop 2
      · simp [reflZ, BraidClosure.mkR3]; linarith

    
    have hLiftCap : ∀ (C : Set R3) (hp₀C : p₀ ∈ C) (H_C : ℝ × R3 → R3),
        Continuous H_C →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ C, H_C (t, x) ∈ C) →
        (∀ x ∈ C, H_C (0, x) = p₀) →
        (∀ x ∈ C, H_C (1, x) = x) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H_C (t, p₀) = p₀) →
        ∀ (ψ : R3 → (Fin N → ℝ)),
          ContinuousOn ψ C →
          ∀ (hMaps_ψ : Set.MapsTo ψ C S) (z₀ : E), π z₀ = ⟨ψ p₀, hMaps_ψ hp₀C⟩ →
            ∃ τ : ↥C → E,
              Continuous τ ∧
              (∀ a : ↥C, π (τ a) = ⟨ψ a.1, hMaps_ψ a.2⟩) ∧
              τ ⟨p₀, hp₀C⟩ = z₀ := by
      intro C hp₀C H_C hCont_HC hMaps_HC hHC_0 hHC_1 hHC_p0 ψ hCont_ψ hMaps_ψ z₀ hz₀
      have hCont_ψ_sub : Continuous (C.domRestrict ψ) :=
        continuousOn_iff_continuous_domRestrict.mp hCont_ψ
      let hcMap : ↑unitInterval × ↥C → ↥C :=
        fun ta => ⟨H_C (ta.1.1, ta.2.1), hMaps_HC ta.1.1 ta.1.2 ta.2.1 ta.2.2⟩
      have hCont_hcMap : Continuous hcMap :=
        Continuous.subtype_mk
          (hCont_HC.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd))) _
      let H_map : C(↑unitInterval × ↥C, ↥S) := {
        toFun := fun ta => ⟨C.domRestrict ψ (hcMap ta), hMaps_ψ (hcMap ta).2⟩
        continuous_toFun := Continuous.subtype_mk (hCont_ψ_sub.comp hCont_hcMap) _
      }
      let f_0 : C(↥C, E) := ContinuousMap.const ↥C z₀
      have hH0 : ∀ a : ↥C, H_map (0, a) = π (f_0 a) := by
        intro a
        rw [show f_0 a = z₀ from rfl, hz₀]
        apply Subtype.ext
        change ψ (H_C (0, a.1)) = ψ p₀
        rw [hHC_0 a.1 a.2]
      let L := hCov.liftHomotopy H_map f_0 hH0
      have hL_lifts : ∀ ta, π (L ta) = H_map ta :=
        congrFun (hCov.liftHomotopy_lifts H_map f_0 hH0)
      let τ : ↥C → E := fun a => L (1, a)
      have hCont_τ : Continuous τ := L.continuous.comp (continuous_const.prodMk continuous_id)
      have hProj_τ : ∀ a : ↥C, π (τ a) = ⟨ψ a.1, hMaps_ψ a.2⟩ := by
        intro a
        dsimp [τ]
        rw [hL_lifts (1, a)]
        apply Subtype.ext
        change ψ (H_C (1, a.1)) = ψ a.1
        exact congrArg ψ (hHC_1 a.1 a.2)
      have hBase_τ : τ ⟨p₀, hp₀C⟩ = z₀ := by
        haveI : PreconnectedSpace ↑unitInterval :=
          isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
        let γ : ↑unitInterval → E := fun t => L (t, ⟨p₀, hp₀C⟩)
        have hCont_γ : Continuous γ := L.continuous.comp (continuous_id.prodMk continuous_const)
        have hConst := hCov.const_of_comp hCont_γ (by
          intro t₁ t₂
          dsimp [γ]
          rw [hL_lifts, hL_lifts]
          apply Subtype.ext
          change ψ (H_C (t₁.1, p₀)) = ψ (H_C (t₂.1, p₀))
          rw [hHC_p0 t₁.1 t₁.2, hHC_p0 t₂.1 t₂.2])
        calc τ ⟨p₀, hp₀C⟩ = γ 1 := rfl
          _ = γ 0 := hConst 1 0
          _ = z₀ := hCov.liftHomotopy_zero H_map f_0 hH0 ⟨p₀, hp₀C⟩
      exact ⟨τ, hCont_τ, hProj_τ, hBase_τ⟩

    constructor
    · 
      rintro ⟨φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft, _⟩
      have hp₀_bdry : p₀ ∈ Bdry := hp₀_plus.1
      obtain ⟨z₀, hz₀⟩ := hSurj ⟨ψ p₀, hMaps_ψ hp₀_bdry⟩
      have hSubPlus : Cap_plus ⊆ Bdry := fun _ hx => hx.1
      have hSubMinus : Cap_minus ⊆ Bdry := fun _ hx => hx.1
      obtain ⟨τ_plus, hCont_τp, hProj_τp, hBase_τp⟩ :=
        hLiftCap Cap_plus hp₀_plus H_plus hCont_Hplus hHplus_maps
          (fun x _ => hHplus_0 x) hHplus_1 (fun t _ => hHplus_p0 t)
          ψ (hCont_ψ.mono hSubPlus) (hMaps_ψ.mono_left hSubPlus) z₀ hz₀
      obtain ⟨τ_minus, hCont_τm, hProj_τm, hBase_τm⟩ :=
        hLiftCap Cap_minus hp₀_minus H_minus hCont_Hminus
          (fun t ht x hx => hreflZ_plus_to_minus _ (hHplus_maps t ht _ (hreflZ_minus_to_plus x hx)))
          (fun x _ => by dsimp [H_minus]; rw [hHplus_0, hreflZ_p0])
          (fun x hx => by dsimp [H_minus]; rw [hHplus_1 _ (hreflZ_minus_to_plus x hx), hreflZ_inv])
          (fun t _ => by dsimp [H_minus]; rw [hreflZ_p0, hHplus_p0, hreflZ_p0])
          ψ (hCont_ψ.mono hSubMinus) (hMaps_ψ.mono_left hSubMinus) z₀ hz₀
      haveI : PreconnectedSpace ↥Rim_0 :=
        isPreconnected_iff_preconnectedSpace.mp hPreconn_Rim
      let g_p : ↥Rim_0 → E := fun q => τ_plus ⟨q.1, q.2.1⟩
      let g_m : ↥Rim_0 → E := fun q => τ_minus ⟨q.1, q.2.2⟩
      have hCont_gp : Continuous g_p :=
        hCont_τp.comp (Continuous.subtype_mk continuous_subtype_val _)
      have hCont_gm : Continuous g_m :=
        hCont_τm.comp (Continuous.subtype_mk continuous_subtype_val _)
      have hComp_gpm : π ∘ g_p = π ∘ g_m := by
        funext q
        dsimp [Function.comp, g_p, g_m]
        rw [hProj_τp, hProj_τm]
      have hEq_rim : g_p = g_m :=
        hCov.eq_of_comp_eq hCont_gp hCont_gm hComp_gpm ⟨p₀, hp₀_rim⟩
          (by dsimp [g_p, g_m]; rw [hBase_τp, hBase_τm])
      have hAgree : ∀ (x : R3) (hp : x ∈ Cap_plus) (hm : x ∈ Cap_minus),
          τ_plus ⟨x, hp⟩ = τ_minus ⟨x, hm⟩ :=
        fun x hp hm => congrFun hEq_rim ⟨x, ⟨hp, hm⟩⟩
      letI := Classical.propDecidable
      let τ_R3 : R3 → E := fun x =>
        if hp : x ∈ Cap_plus then τ_plus ⟨x, hp⟩
        else if hm : x ∈ Cap_minus then τ_minus ⟨x, hm⟩
        else z₀
      have hContOn_p : ContinuousOn τ_R3 Cap_plus := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : Cap_plus.domRestrict τ_R3 = τ_plus := by
          funext a; simp [Set.domRestrict, τ_R3, a.2]
        rw [hEq]; exact hCont_τp
      have hContOn_m : ContinuousOn τ_R3 Cap_minus := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : Cap_minus.domRestrict τ_R3 = τ_minus := by
          funext a
          dsimp [Set.domRestrict, τ_R3]
          by_cases hp : a.1 ∈ Cap_plus
          · rw [dif_pos hp]; exact hAgree a.1 hp a.2
          · rw [dif_neg hp, dif_pos a.2]
        rw [hEq]; exact hCont_τm
      have hContOn_bdry : ContinuousOn τ_R3 Bdry := by
        rw [hBdryUnion]
        exact hContOn_p.union_of_isClosed hContOn_m hClosedPlus hClosedMinus
      have hContOn_comp : ContinuousOn (fun w => τ_R3 (φ w)) S :=
        hContOn_bdry.comp hCont_φ hMaps_φ
      let σ : ↥S → E := S.domRestrict (fun w => τ_R3 (φ w))
      refine ⟨σ, continuousOn_iff_continuous_domRestrict.mp hContOn_comp, ?_⟩
      intro y
      have hy_bdry : φ y.1 ∈ Bdry := hMaps_φ y.2
      dsimp [σ, Set.domRestrict, τ_R3]
      by_cases hp : φ y.1 ∈ Cap_plus
      · rw [dif_pos hp, hProj_τp]
        exact Subtype.ext (hLeft y.1 y.2)
      · have hm : φ y.1 ∈ Cap_minus := by
          rw [hBdryUnion] at hy_bdry
          rcases hy_bdry with h1 | h2
          · exact absurd h1 hp
          · exact h2
        rw [dif_neg hp, dif_pos hm, hProj_τm]
        exact Subtype.ext (hLeft y.1 y.2)
    · 
      rintro ⟨φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft, _⟩
      obtain ⟨z₀, hz₀⟩ := hSurj ⟨ψ p₀, hMaps_ψ hp₀_plus⟩
      obtain ⟨τ_plus, hCont_τp, hProj_τp, _⟩ :=
        hLiftCap Cap_plus hp₀_plus H_plus hCont_Hplus hHplus_maps
          (fun x _ => hHplus_0 x) hHplus_1 (fun t _ => hHplus_p0 t)
          ψ hCont_ψ hMaps_ψ z₀ hz₀
      have hCont_φ_sub : Continuous (S.domRestrict φ) :=
        continuousOn_iff_continuous_domRestrict.mp hCont_φ
      let φ_map : ↥S → ↥Cap_plus := fun y => ⟨S.domRestrict φ y, hMaps_φ y.2⟩
      let σ : ↥S → E := fun y => τ_plus (φ_map y)
      refine ⟨σ, hCont_τp.comp (Continuous.subtype_mk hCont_φ_sub _), ?_⟩
      intro y
      dsimp [σ, φ_map, Set.domRestrict]
      rw [hProj_τp]
      exact Subtype.ext (hLeft y.1 y.2)

  
  
  
  have hCovEngine : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      tris ≠ [] →
      (∀ f ∈ tris, f.card = 3) →
      ∀ (ε : Fin N → Fin N → ZMod 2),
        (∀ u : Fin N, ε u u = 0) →
        (∀ u v : Fin N, ε u v = ε v u) →
        (∀ f ∈ tris, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f, ε u v + ε v w + ε u w = 0) →
        ∃ (S_til : Set (Fin N × ZMod 2 → ℝ)) (π : ↥S_til → ↥(surf2Carrier N tris)),
          IsCoveringMap π ∧
          Function.Surjective π ∧
          ((∃ σ : ↥(surf2Carrier N tris) → ↥S_til, Continuous σ ∧ ∀ y, π (σ y) = y) →
            ∃ φ_Z2 : Fin N → ZMod 2,
              ∀ f ∈ tris, ∀ u ∈ f, ∀ v ∈ f, ε u v = φ_Z2 v - φ_Z2 u) := by
    intro N tris hNe hCard3 ε hDiag _hSymm hCocyc
    have hZ2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have hZ2_ne : (0 : ZMod 2) ≠ 1 := by decide
    have hZ2_shift : ∀ b x y z : ZMod 2, x + y + z = 0 → (b + x) + y = b + z := by decide
    let S : Set (Fin N → ℝ) := surf2Carrier N tris
    let L : Fin N → ZMod 2 → (Fin N → ℝ) → (Fin N × ZMod 2 → ℝ) :=
      fun u₀ b w p => if p.2 = b + ε u₀ p.1 then w p.1 else 0
    let piProj : (Fin N × ZMod 2 → ℝ) → (Fin N → ℝ) :=
      fun w_til i => w_til (i, 0) + w_til (i, 1)
    have hCont_piProj : Continuous piProj :=
      continuous_pi fun i => (continuous_apply (i, (0 : ZMod 2))).add (continuous_apply (i, (1 : ZMod 2)))
    have hpiProj_L : ∀ u₀ b w, piProj (L u₀ b w) = w := by
      intro u₀ b w
      funext i
      dsimp [piProj, L]
      rcases hZ2_cases (b + ε u₀ i) with h0 | h1
      · rw [h0]; simp [hZ2_ne.symm]
      · rw [h1]; simp [hZ2_ne]
    let S_til : Set (Fin N × ZMod 2 → ℝ) :=
      {w_til | ∃ f ∈ tris, ∃ u₀ ∈ f, ∃ b : ZMod 2, ∃ w ∈ simplexCarrier N f, w_til = L u₀ b w}
    have hpiProj_mem : ∀ z : ↥S_til, piProj z.1 ∈ S := by
      intro z
      obtain ⟨f, hf, u₀, _, b, w, hw, hz⟩ := z.2
      rw [hz, hpiProj_L]
      exact ⟨f, hf, hw⟩
    let π : ↥S_til → ↥S := fun z => ⟨piProj z.1, hpiProj_mem z⟩
    have hCont_π : Continuous π :=
      Continuous.subtype_mk (hCont_piProj.comp continuous_subtype_val) _
    have hSurj_π : Function.Surjective π := by
      intro y
      obtain ⟨f, hf, hy_f⟩ := y.2
      have hf_pos : 0 < f.card := by rw [hCard3 f hf]; decide
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hf_pos
      refine ⟨⟨L u₀ 0 y.1, ⟨f, hf, u₀, hu₀, 0, y.1, hy_f, rfl⟩⟩, ?_⟩
      exact Subtype.ext (hpiProj_L u₀ 0 y.1)
    let eVert : Fin N → (Fin N → ℝ) := fun v i => if i = v then 1 else 0
    have heVert_mem : ∀ (v : Fin N) (f : Finset (Fin N)), v ∈ f → eVert v ∈ simplexCarrier N f := by
      intro v f hv
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp [eVert]; split_ifs <;> norm_num
      · simp [eVert]
      · have hne : i ≠ v := fun h => hi (h ▸ hv)
        simp [eVert, hne]
    obtain ⟨f_def, hf_def⟩ := List.exists_mem_of_ne_nil tris hNe
    obtain ⟨v_def, hv_def⟩ := Finset.card_pos.mp (by rw [hCard3 f_def hf_def]; decide : 0 < f_def.card)
    let z_def : ↥S_til :=
      ⟨L v_def 0 (eVert v_def), ⟨f_def, hf_def, v_def, hv_def, 0, eVert v_def, heVert_mem v_def f_def hv_def, rfl⟩⟩
    have hShift : ∀ f ∈ tris, ∀ u₀ ∈ f, ∀ u₁ ∈ f, ∀ (b : ZMod 2) (w : Fin N → ℝ),
        w ∈ simplexCarrier N f → L u₀ b w = L u₁ (b + ε u₀ u₁) w := by
      intro f hf u₀ hu₀ u₁ hu₁ b w hw
      funext p
      rcases p with ⟨i, c⟩
      dsimp [L]
      by_cases hi : i ∈ f
      · rw [hZ2_shift b _ _ _ (hCocyc f hf u₀ hu₀ u₁ hu₁ i hi)]
      · rw [hw.2.2 i hi]; split_ifs <;> rfl

    
    let U : Fin N → Set ↥S := fun u => {y : ↥S | 0 < y.1 u}
    have hOpen_U : ∀ u : Fin N, IsOpen (U u) :=
      fun u => isOpen_lt continuous_const ((continuous_apply u).comp continuous_subtype_val)
    letI := Classical.propDecidable
    let sheet : Fin N → (Fin N × ZMod 2 → ℝ) → ZMod 2 :=
      fun u w_til => if 0 < w_til (u, 0) then 0 else 1
    have hMemL : ∀ (u : Fin N) (y : ↥S), y ∈ U u → ∀ b : ZMod 2, L u b y.1 ∈ S_til := by
      intro u y hy b
      obtain ⟨f, hf, hy_f⟩ := y.2
      have hu_f : u ∈ f := by
        by_contra hnu
        have h0 := hy_f.2.2 u hnu
        have hpos : 0 < y.1 u := hy
        linarith
      exact ⟨f, hf, u, hu_f, b, y.1, hy_f, rfl⟩
    have hSheetL : ∀ (u : Fin N) (b : ZMod 2) (w : Fin N → ℝ),
        0 < w u →
        sheet u (L u b w) = b ∧
        ((b = 0 ↔ 0 < L u b w (u, 0)) ∧ (b = 1 ↔ 0 < L u b w (u, 1))) := by
      intro u b w hw_pos
      rcases hZ2_cases b with rfl | rfl
      · have h0 : L u 0 w (u, 0) = w u := by simp [L, hDiag u]
        have h1 : L u 0 w (u, 1) = 0 := by simp [L, hDiag u, hZ2_ne.symm]
        refine ⟨?_, ⟨?_, ?_⟩⟩
        · dsimp [sheet]; rw [h0, if_pos hw_pos]
        · rw [h0]; exact ⟨fun _ => hw_pos, fun _ => rfl⟩
        · rw [h1]; exact ⟨fun h => absurd h hZ2_ne, fun h => absurd h (lt_irrefl 0)⟩
      · have h0 : L u 1 w (u, 0) = 0 := by simp [L, hDiag u, hZ2_ne]
        have h1 : L u 1 w (u, 1) = w u := by simp [L, hDiag u]
        refine ⟨?_, ⟨?_, ?_⟩⟩
        · dsimp [sheet]; rw [h0, if_neg (lt_irrefl 0)]
        · rw [h0]; exact ⟨fun h => absurd h hZ2_ne.symm, fun h => absurd h (lt_irrefl 0)⟩
        · rw [h1]; exact ⟨fun _ => hw_pos, fun _ => rfl⟩
    have hFiber : ∀ (u : Fin N) (z : ↥S_til),
        π z ∈ U u →
        z.1 = L u (sheet u z.1) (π z).1 ∧
        (sheet u z.1 = 0 ↔ 0 < z.1 (u, 0)) ∧
        (sheet u z.1 = 1 ↔ 0 < z.1 (u, 1)) := by
      intro u z hz
      obtain ⟨f, hf, u₀, hu₀, b₀, w, hw, hz_eq⟩ := z.2
      have hπ_eq : (π z).1 = w := by dsimp [π]; rw [hz_eq, hpiProj_L]
      have hw_pos : 0 < w u := by rw [← hπ_eq]; exact hz
      have hu_f : u ∈ f := by
        by_contra hnu
        linarith [hw.2.2 u hnu]
      have hz_L : z.1 = L u (b₀ + ε u₀ u) w := by
        rw [hz_eq]; exact hShift f hf u₀ hu₀ u hu_f b₀ w hw
      obtain ⟨hsh, hb0, hb1⟩ := hSheetL u (b₀ + ε u₀ u) w hw_pos
      rw [← hz_L] at hsh hb0 hb1
      refine ⟨?_, ?_, ?_⟩
      · rw [hsh, hπ_eq]; exact hz_L
      · rw [hsh]; exact hb0
      · rw [hsh]; exact hb1

    let inv_u : Fin N → (↥S × ZMod 2) → ↥S_til := fun u p =>
      if hp : p.1 ∈ U u then ⟨L u p.2 p.1.1, hMemL u p.1 hp p.2⟩ else z_def
    let ophOf : Fin N → OpenPartialHomeomorph ↥S_til (↥S × ZMod 2) := fun u => {
      toFun := fun z => (π z, sheet u z.1)
      invFun := inv_u u
      source := π ⁻¹' U u
      target := U u ×ˢ Set.univ
      map_source' := fun z hz => ⟨hz, Set.mem_univ _⟩
      map_target' := by
        intro p hp
        dsimp [inv_u]
        rw [dif_pos hp.1]
        change ⟨piProj (L u p.2 p.1.1), _⟩ ∈ U u
        have hEq : (⟨piProj (L u p.2 p.1.1), hpiProj_mem ⟨L u p.2 p.1.1, hMemL u p.1 hp.1 p.2⟩⟩ : ↥S) = p.1 :=
          Subtype.ext (hpiProj_L u p.2 p.1.1)
        rw [hEq]; exact hp.1
      left_inv' := by
        intro z hz
        have hz' : π z ∈ U u := hz
        dsimp [inv_u]
        rw [dif_pos hz']
        exact Subtype.ext (hFiber u z hz').1.symm
      right_inv' := by
        intro p hp
        dsimp [inv_u]
        rw [dif_pos hp.1]
        exact Prod.ext (Subtype.ext (hpiProj_L u p.2 p.1.1)) ((hSheetL u p.2 p.1.1 hp.1).1)
      open_source := (hOpen_U u).preimage hCont_π
      open_target := (hOpen_U u).prod isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (hCont_π.comp continuous_subtype_val).prodMk ?_
        rw [continuous_def]
        intro V _
        let S0 : Set ↥(π ⁻¹' U u) :=
          if (0 : ZMod 2) ∈ V then {q | 0 < q.1.1 (u, 0)} else ∅
        let S1 : Set ↥(π ⁻¹' U u) :=
          if (1 : ZMod 2) ∈ V then {q | 0 < q.1.1 (u, 1)} else ∅
        have hOpen0 : IsOpen S0 := by
          dsimp [S0]; split_ifs
          · exact isOpen_lt continuous_const
              ((continuous_apply (u, (0 : ZMod 2))).comp
                (continuous_subtype_val.comp continuous_subtype_val))
          · exact isOpen_empty
        have hOpen1 : IsOpen S1 := by
          dsimp [S1]; split_ifs
          · exact isOpen_lt continuous_const
              ((continuous_apply (u, (1 : ZMod 2))).comp
                (continuous_subtype_val.comp continuous_subtype_val))
          · exact isOpen_empty
        have hPreEq : (fun q : ↥(π ⁻¹' U u) => sheet u q.1.1) ⁻¹' V = S0 ∪ S1 := by
          ext q
          obtain ⟨_, hq0, hq1⟩ := hFiber u q.1 q.2
          simp only [Set.mem_preimage, Set.mem_union]
          dsimp [S0, S1]
          rcases hZ2_cases (sheet u q.1.1) with hs0 | hs1
          · have hpos0 : 0 < q.1.1 (u, 0) := hq0.mp hs0
            have hnpos1 : ¬ (0 < q.1.1 (u, 1)) := fun hp1 => hZ2_ne (hs0 ▸ hq1.mpr hp1)
            rw [hs0]
            by_cases h0V : (0 : ZMod 2) ∈ V <;> by_cases h1V : (1 : ZMod 2) ∈ V <;>
              simp [h0V, h1V, hpos0, hnpos1]
          · have hnpos0 : ¬ (0 < q.1.1 (u, 0)) := fun hp0 => hZ2_ne (hs1 ▸ hq0.mpr hp0).symm
            have hpos1 : 0 < q.1.1 (u, 1) := hq1.mp hs1
            rw [hs1]
            by_cases h0V : (0 : ZMod 2) ∈ V <;> by_cases h1V : (1 : ZMod 2) ∈ V <;>
              simp [h0V, h1V, hnpos0, hpos1]
        rw [hPreEq]
        exact hOpen0.union hOpen1
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hValCont : Continuous (fun q : ↥(U u ×ˢ (Set.univ : Set (ZMod 2))) =>
            L u q.1.2 q.1.1.1) := by
          refine continuous_pi fun ic => ?_
          have hEqFn : (fun q : ↥(U u ×ˢ (Set.univ : Set (ZMod 2))) => L u q.1.2 q.1.1.1 ic) =
              fun q => (if ic.2 = q.1.2 + ε u ic.1 then (1 : ℝ) else 0) * q.1.1.1 ic.1 := by
            funext q; dsimp [L]; split_ifs <;> ring
          rw [hEqFn]
          have hDisc : Continuous (fun b : ZMod 2 => if ic.2 = b + ε u ic.1 then (1 : ℝ) else 0) :=
            continuous_of_discreteTopology
          exact (hDisc.comp (continuous_snd.comp continuous_subtype_val)).mul
            ((continuous_apply ic.1).comp
              (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
        have hDomEq : (U u ×ˢ (Set.univ : Set (ZMod 2))).domRestrict (inv_u u) =
            fun q => ⟨L u q.1.2 q.1.1.1, hMemL u q.1.1 q.2.1 q.1.2⟩ := by
          funext q
          dsimp [Set.domRestrict, inv_u]
          rw [dif_pos q.2.1]
        rw [hDomEq]
        exact Continuous.subtype_mk hValCont _
    }
    let trivOf : Fin N → Bundle.Trivialization (ZMod 2) π := fun u => {
      toOpenPartialHomeomorph := ophOf u
      baseSet := U u
      open_baseSet := hOpen_U u
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl
    }
    have hPos : ∀ x : ↥S, ∃ u : Fin N, x ∈ U u := by
      intro x
      obtain ⟨f, _, hx_f⟩ := x.2
      by_contra hno
      push_neg at hno
      have hle : ∑ i : Fin N, x.1 i ≤ 0 :=
        Finset.sum_nonpos (fun i _ => le_of_not_gt (hno i))
      linarith [hx_f.2.1]
    have hCov_π : IsCoveringMap π :=
      IsCoveringMap.mk π (fun _ => ZMod 2) (fun x => trivOf (Classical.choose (hPos x)))
        (fun x => Classical.choose_spec (hPos x))

    refine ⟨S_til, π, hCov_π, hSurj_π, ?_⟩
    
    rintro ⟨σ, hCont_σ, hSec_σ⟩
    have heVert_S : ∀ v : Fin N, (∃ f ∈ tris, v ∈ f) → eVert v ∈ S := by
      rintro v ⟨f, hf, hv⟩
      exact ⟨f, hf, heVert_mem v f hv⟩
    let φ_Z2 : Fin N → ZMod 2 := fun v =>
      if hv : ∃ f ∈ tris, v ∈ f then sheet v (σ ⟨eVert v, heVert_S v hv⟩).1 else 0
    have hHalfSeg : ∀ (f : Finset (Fin N)) (hf : f ∈ tris) (u : Fin N) (hu : u ∈ f)
        (v : Fin N) (hv : v ∈ f), u ≠ v →
        let m_uv : Fin N → ℝ := fun i => (1 / 2 : ℝ) * eVert u i + (1 / 2 : ℝ) * eVert v i
        ∃ hm_S : m_uv ∈ S, (σ ⟨m_uv, hm_S⟩).1 = L u (φ_Z2 u) m_uv := by
      intro f hf u hu v hv huv m_uv
      have hm_S : m_uv ∈ S := by
        refine ⟨f, hf, fun i => ?_, ?_, fun i hi => ?_⟩
        · dsimp [m_uv, eVert]; split_ifs <;> norm_num
        · simp [m_uv, Finset.sum_add_distrib, eVert]; norm_num
        · have h1 : i ≠ u := fun h => hi (h ▸ hu)
          have h2 : i ≠ v := fun h => hi (h ▸ hv)
          simp [m_uv, eVert, h1, h2]
      refine ⟨hm_S, ?_⟩
      let I_half : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
      haveI : PreconnectedSpace ↥I_half :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      let γ_raw : ℝ → (Fin N → ℝ) := fun t i => (1 - t) * eVert u i + t * eVert v i
      have hγ_mem : ∀ t : ↥I_half, γ_raw t.1 ∈ S := by
        intro t
        rcases t.2 with ⟨ht0, ht1⟩
        refine ⟨f, hf, fun i => ?_, ?_, fun i hi => ?_⟩
        · have heu : 0 ≤ eVert u i := by dsimp [eVert]; split_ifs <;> norm_num
          have hev : 0 ≤ eVert v i := by dsimp [eVert]; split_ifs <;> norm_num
          dsimp [γ_raw]; nlinarith
        · simp [γ_raw, Finset.sum_add_distrib, eVert]
        · have h1 : i ≠ u := fun h => hi (h ▸ hu)
          have h2 : i ≠ v := fun h => hi (h ▸ hv)
          simp [γ_raw, eVert, h1, h2]
      let γ : ↥I_half → ↥S := fun t => ⟨γ_raw t.1, hγ_mem t⟩
      have hCont_γ : Continuous γ := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      have hγ_Uu : ∀ t : ↥I_half, γ t ∈ U u := by
        intro t
        change 0 < (1 - t.1) * eVert u u + t.1 * eVert v u
        have heu : eVert u u = 1 := by simp [eVert]
        have hev : eVert v u = 0 := by simp [eVert, huv]
        rw [heu, hev]
        linarith [t.2.2]
      let g₁ : ↥I_half → ↥S_til := fun t => σ (γ t)
      let g₂ : ↥I_half → ↥S_til := fun t => ⟨L u (φ_Z2 u) (γ t).1, hMemL u (γ t) (hγ_Uu t) (φ_Z2 u)⟩
      have hCont_g₁ : Continuous g₁ := hCont_σ.comp hCont_γ
      have hCont_g₂ : Continuous g₂ := by
        refine Continuous.subtype_mk (continuous_pi fun ic => ?_) _
        dsimp only [L]
        split_ifs
        · exact (continuous_apply ic.1).comp (continuous_subtype_val.comp hCont_γ)
        · exact continuous_const
      have hComp_g : π ∘ g₁ = π ∘ g₂ := by
        funext t
        dsimp [Function.comp, g₁, g₂]
        rw [hSec_σ]
        exact (Subtype.ext (hpiProj_L u (φ_Z2 u) (γ t).1)).symm
      let t₀ : ↥I_half := ⟨0, ⟨le_rfl, by norm_num⟩⟩
      have hγ_0 : γ t₀ = ⟨eVert u, heVert_S u ⟨f, hf, hu⟩⟩ := by
        apply Subtype.ext; funext i; dsimp [γ, γ_raw, t₀]; ring
      have hg_0 : g₁ t₀ = g₂ t₀ := by
        apply Subtype.ext
        dsimp [g₁, g₂]
        have hπ_in : π (σ (γ t₀)) ∈ U u := by rw [hSec_σ]; exact hγ_Uu t₀
        obtain ⟨hf_eq, _, _⟩ := hFiber u (σ (γ t₀)) hπ_in
        rw [hSec_σ] at hf_eq
        have hφ_eq : sheet u (σ (γ t₀)).1 = φ_Z2 u := by
          rw [hγ_0]
          dsimp [φ_Z2]
          rw [dif_pos ⟨f, hf, hu⟩]
        rw [hf_eq, hφ_eq]
      have hg_eq : g₁ = g₂ := hCov_π.eq_of_comp_eq hCont_g₁ hCont_g₂ hComp_g t₀ hg_0
      let t_mid : ↥I_half := ⟨1 / 2, ⟨by norm_num, le_rfl⟩⟩
      have hγ_mid : γ t_mid = ⟨m_uv, hm_S⟩ := by
        apply Subtype.ext; funext i; dsimp [γ, γ_raw, m_uv, t_mid]; ring
      have hEval := congrArg Subtype.val (congrFun hg_eq t_mid)
      dsimp [g₁, g₂] at hEval
      rw [hγ_mid] at hEval
      exact hEval

    refine ⟨φ_Z2, fun f hf u hu v hv => ?_⟩
    by_cases huv : u = v
    · subst huv; rw [hDiag u, sub_self]
    · let m_uv : Fin N → ℝ := fun i => (1 / 2 : ℝ) * eVert u i + (1 / 2 : ℝ) * eVert v i
      let m_vu : Fin N → ℝ := fun i => (1 / 2 : ℝ) * eVert v i + (1 / 2 : ℝ) * eVert u i
      have hm_eq : m_uv = m_vu := by funext i; dsimp [m_uv, m_vu]; ring
      obtain ⟨hm_uv, h1⟩ := hHalfSeg f hf u hu v hv huv
      obtain ⟨hm_vu, h2⟩ := hHalfSeg f hf v hv u hu (Ne.symm huv)
      have hSubEq : (⟨m_uv, hm_uv⟩ : ↥S) = ⟨m_vu, hm_vu⟩ := Subtype.ext hm_eq
      have hL_eq : L u (φ_Z2 u) m_uv = L v (φ_Z2 v) m_uv := by
        calc L u (φ_Z2 u) m_uv = (σ ⟨m_uv, hm_uv⟩).1 := h1.symm
          _ = (σ ⟨m_vu, hm_vu⟩).1 := congrArg (fun q => (σ q).1) hSubEq
          _ = L v (φ_Z2 v) m_vu := h2
          _ = L v (φ_Z2 v) m_uv := by rw [hm_eq]
      have hAt_v := congrFun hL_eq (v, φ_Z2 v)
      have hm_at_v : m_uv v = 1 / 2 := by
        dsimp [m_uv, eVert]
        rw [if_neg (Ne.symm huv), if_pos rfl]
        ring
      dsimp [L] at hAt_v
      rw [hDiag v, add_zero, if_pos rfl, hm_at_v] at hAt_v
      by_cases hc : φ_Z2 v = φ_Z2 u + ε u v
      · exact eq_sub_iff_add_eq'.mpr hc.symm
      · rw [if_neg hc] at hAt_v
        norm_num at hAt_v

  
  
  
  have hEulerEngine : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      tris ≠ [] →
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      (∀ e ∈ surf2Edges N tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ u ∈ surf2Verts N tris,
        let lkEdges := (tris.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
        let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
        IsSimpleGraphConn lkVerts lkEdges) →
      IsSimpleGraphConn (surf2Verts N tris) tris →
      HasTrivialSurf2ZMod2H1 N tris →
      (surf2BdryEdges N tris = ∅ →
        ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 2) ∧
      ((surf2BdryEdges N tris).Nonempty →
        ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 1) := by
    intro N tris hNe hNodup hCard3 hMult hLkConn hConn hH1
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hZ2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
    have hZ2_add_eq_zero : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    have hZ2_sub_eq_add : ∀ x y : ZMod 2, x - y = x + y := by decide
    have hZ2_tri_cancel : ∀ x y z : ZMod 2, (x + y) + (y + z) + (x + z) = 0 := by decide

    let V : Finset (Fin N) := surf2Verts N tris
    let E : Finset (Finset (Fin N)) := surf2Edges N tris
    let F : Finset (Finset (Fin N)) := tris.toFinset
    have hF_card : F.card = tris.length := List.toFinset_card_of_nodup hNodup

    let d₀ : (↥V → ZMod 2) →ₗ[ZMod 2] (↥E → ZMod 2) := {
      toFun := fun α e => ∑ v : ↥V, if v.1 ∈ e.1 then α v else 0
      map_add' := fun α β => by
        funext e
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
      map_smul' := fun r α => by
        funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    }
    let d₁ : (↥E → ZMod 2) →ₗ[ZMod 2] (↥F → ZMod 2) := {
      toFun := fun η f => ∑ e : ↥E, if e.1 ⊆ f.1 then η e else 0
      map_add' := fun η₁ η₂ => by
        funext f
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun r η => by
        funext f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
    }
    let bdry₂ : (↥F → ZMod 2) →ₗ[ZMod 2] (↥E → ZMod 2) := {
      toFun := fun c e => ∑ f : ↥F, if e.1 ⊆ f.1 then c f else 0
      map_add' := fun c₁ c₂ => by
        funext e
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
      map_smul' := fun r c => by
        funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    }

    
    have hSum2 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
        (g : ι → ZMod 2) (a b : ι),
        a ≠ b → (∀ i : ι, P i ↔ i = a ∨ i = b) →
        (∑ i : ι, if P i then g i else 0) = g a + g b := by
      intro ι _ _ P _ g a b hab hiff
      have hpt : ∀ i : ι, (if P i then g i else 0) =
          (if i = a then g i else 0) + (if i = b then g i else 0) := by
        intro i
        rw [if_congr (hiff i) rfl rfl]
        by_cases hia : i = a
        · subst hia; simp [hab]
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · simp [hia, hib]
      simp_rw [hpt]
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hSum3 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
        (g : ι → ZMod 2) (a b c : ι),
        a ≠ b → a ≠ c → b ≠ c → (∀ i : ι, P i ↔ i = a ∨ i = b ∨ i = c) →
        (∑ i : ι, if P i then g i else 0) = g a + g b + g c := by
      intro ι _ _ P _ g a b c hab hac hbc hiff
      have hpt : ∀ i : ι, (if P i then g i else 0) =
          (if i = a then g i else 0) + (if i = b then g i else 0) + (if i = c then g i else 0) := by
        intro i
        rw [if_congr (hiff i) rfl rfl]
        by_cases hia : i = a
        · subst hia; simp [hab, hac]
        · by_cases hib : i = b
          · subst hib; simp [hia, hbc]
          · by_cases hic : i = c
            · subst hic; simp [hia, hib]
            · simp [hia, hib, hic]
      simp_rw [hpt]
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq']

    have hVertOfEdge : ∀ {x y : Fin N}, ({x, y} : Finset (Fin N)) ∈ E → x ∈ V ∧ y ∈ V := by
      intro x y he
      obtain ⟨_, _, f, hf, hsub⟩ := Finset.mem_filter.mp he
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hsub (by simp)⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hsub (by simp)⟩⟩
    have hd₀_pair : ∀ (α : ↥V → ZMod 2) {x y : Fin N} (hxy : x ≠ y)
        (he : ({x, y} : Finset (Fin N)) ∈ E),
        d₀ α ⟨{x, y}, he⟩ = α ⟨x, (hVertOfEdge he).1⟩ + α ⟨y, (hVertOfEdge he).2⟩ := by
      intro α x y hxy he
      have hxV := (hVertOfEdge he).1
      have hyV := (hVertOfEdge he).2
      refine hSum2 (fun v : ↥V => v.1 ∈ ({x, y} : Finset (Fin N))) α ⟨x, hxV⟩ ⟨y, hyV⟩
        (fun h => hxy (congrArg Subtype.val h)) (fun v => ?_)
      simp [Subtype.ext_iff]

    have hPairEdgeMem : ∀ {f a b : Fin N} {tf : Finset (Fin N)},
        tf ∈ tris → a ≠ b → a ∈ tf → b ∈ tf → ({a, b} : Finset (Fin N)) ∈ E := by
      intro _ a b tf htf hab ha hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, tf, htf, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ha
      · exact (Finset.mem_singleton.mp hz') ▸ hb

    have hd₁_tri : ∀ (η : ↥E → ZMod 2) (qf : ↥F) {a b c : Fin N}
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hEq : qf.1 = {a, b, c}),
        have hf_tris : qf.1 ∈ tris := List.mem_toFinset.mp qf.2
        have he_ab : ({a, b} : Finset (Fin N)) ∈ E :=
          @hPairEdgeMem a a b qf.1 hf_tris hab (by rw [hEq]; simp) (by rw [hEq]; simp)
        have he_bc : ({b, c} : Finset (Fin N)) ∈ E :=
          @hPairEdgeMem a b c qf.1 hf_tris hbc (by rw [hEq]; simp) (by rw [hEq]; simp)
        have he_ac : ({a, c} : Finset (Fin N)) ∈ E :=
          @hPairEdgeMem a a c qf.1 hf_tris hac (by rw [hEq]; simp) (by rw [hEq]; simp)
        d₁ η qf = η ⟨{a, b}, he_ab⟩ + η ⟨{b, c}, he_bc⟩ + η ⟨{a, c}, he_ac⟩ := by
      intro η qf a b c hab hac hbc hEq hf_tris he_ab he_bc he_ac
      have hne12 : (⟨{a, b}, he_ab⟩ : ↥E) ≠ ⟨{b, c}, he_bc⟩ := by
        intro h
        have hval : ({a, b} : Finset (Fin N)) = {b, c} := congrArg Subtype.val h
        have hmem : a ∈ ({b, c} : Finset (Fin N)) := by rw [← hval]; simp
        rcases Finset.mem_insert.mp hmem with rfl | h'
        · exact hab rfl
        · exact hac (Finset.mem_singleton.mp h')
      have hne13 : (⟨{a, b}, he_ab⟩ : ↥E) ≠ ⟨{a, c}, he_ac⟩ := by
        intro h
        have hval : ({a, b} : Finset (Fin N)) = {a, c} := congrArg Subtype.val h
        have hmem : b ∈ ({a, c} : Finset (Fin N)) := by rw [← hval]; simp
        rcases Finset.mem_insert.mp hmem with rfl | h'
        · exact hab.symm rfl
        · exact hbc (Finset.mem_singleton.mp h')
      have hne23 : (⟨{b, c}, he_bc⟩ : ↥E) ≠ ⟨{a, c}, he_ac⟩ := by
        intro h
        have hval : ({b, c} : Finset (Fin N)) = {a, c} := congrArg Subtype.val h
        have hmem : b ∈ ({a, c} : Finset (Fin N)) := by rw [← hval]; simp
        rcases Finset.mem_insert.mp hmem with rfl | h'
        · exact hab.symm rfl
        · exact hbc (Finset.mem_singleton.mp h')
      refine hSum3 (fun e : ↥E => e.1 ⊆ qf.1) η ⟨{a, b}, he_ab⟩ ⟨{b, c}, he_bc⟩ ⟨{a, c}, he_ac⟩
        hne12 hne13 hne23 (fun e => ?_)
      constructor
      · intro hsub
        rw [hEq] at hsub
        obtain ⟨x, y, hxy, he_val⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp e.2).2.1
        have hx : x ∈ ({a, b, c} : Finset (Fin N)) := hsub (by rw [he_val]; simp)
        have hy : y ∈ ({a, b, c} : Finset (Fin N)) := hsub (by rw [he_val]; simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        simp only [Subtype.ext_iff]
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at he_val hxy
        · exact absurd rfl hxy
        · exact Or.inl he_val
        · exact Or.inr (Or.inr he_val)
        · exact Or.inl (he_val.trans (Finset.pair_comm b a))
        · exact absurd rfl hxy
        · exact Or.inr (Or.inl he_val)
        · exact Or.inr (Or.inr (he_val.trans (Finset.pair_comm c a)))
        · exact Or.inr (Or.inl (he_val.trans (Finset.pair_comm c b)))
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl) <;> rw [hEq] <;> intro z hz <;> simp at hz ⊢ <;> tauto

    
    have hExact : LinearMap.range d₀ = LinearMap.ker d₁ := by
      apply le_antisymm
      · rintro _ ⟨α, rfl⟩
        rw [LinearMap.mem_ker]
        funext qf
        have hf_tris : qf.1 ∈ tris := List.mem_toFinset.mp qf.2
        obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp (hCard3 qf.1 hf_tris)
        rw [hd₁_tri (d₀ α) qf hab hac hbc hEq,
            hd₀_pair α hab _, hd₀_pair α hbc _, hd₀_pair α hac _]
        exact hZ2_tri_cancel _ _ _
      · intro η hη
        rw [LinearMap.mem_ker] at hη
        let ε_set : Finset (Fin N) → ZMod 2 := fun s => if hs : s ∈ E then η ⟨s, hs⟩ else 0
        let ε : Fin N → Fin N → ZMod 2 := fun u v => ε_set {u, v}
        have hε_diag : ∀ u : Fin N, ε u u = 0 := by
          intro u
          dsimp [ε, ε_set]
          have hnot : ({u, u} : Finset (Fin N)) ∉ E := by
            intro hmem
            have h2 := (Finset.mem_filter.mp hmem).2.1
            simp at h2
          rw [dif_neg hnot]
        have hε_symm : ∀ u v : Fin N, ε u v = ε v u :=
          fun u v => congrArg ε_set (Finset.pair_comm u v)
        have hε_cocyc : ∀ f ∈ tris, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f, ε u v + ε v w + ε u w = 0 := by
          intro f hf u hu v hv w hw
          by_cases huv : u = v
          · subst huv; rw [hε_diag u, zero_add, hZ2_add_self]
          · by_cases hvw : v = w
            · subst hvw; rw [hε_diag v, add_zero, hZ2_add_self]
            · by_cases huw : u = w
              · subst huw; rw [hε_diag u, add_zero, hε_symm v u, hZ2_add_self]
              · have hsub : ({u, v, w} : Finset (Fin N)) ⊆ f := by
                  intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
                have hcard3 : ({u, v, w} : Finset (Fin N)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
                      Finset.card_pair hvw]
                have hf_eq : f = {u, v, w} :=
                  (Finset.eq_of_subset_of_card_le hsub (by rw [hCard3 f hf, hcard3])).symm
                let qf : ↥F := ⟨f, List.mem_toFinset.mpr hf⟩
                have h0 : d₁ η qf = 0 := congrFun hη qf
                rw [hd₁_tri η qf huv huw hvw hf_eq] at h0
                have he_uv : ({u, v} : Finset (Fin N)) ∈ E := @hPairEdgeMem u u v f hf huv hu hv
                have he_vw : ({v, w} : Finset (Fin N)) ∈ E := @hPairEdgeMem v v w f hf hvw hv hw
                have he_uw : ({u, w} : Finset (Fin N)) ∈ E := @hPairEdgeMem u u w f hf huw hu hw
                have he1 : ε u v = η ⟨{u, v}, he_uv⟩ := by dsimp [ε, ε_set]; rw [dif_pos he_uv]
                have he2 : ε v w = η ⟨{v, w}, he_vw⟩ := by dsimp [ε, ε_set]; rw [dif_pos he_vw]
                have he3 : ε u w = η ⟨{u, w}, he_uw⟩ := by dsimp [ε, ε_set]; rw [dif_pos he_uw]
                rw [he1, he2, he3]
                exact h0
        obtain ⟨φ_Z2, hφ_Z2⟩ := hH1 ε hε_diag hε_symm hε_cocyc
        refine ⟨fun v => φ_Z2 v.1, ?_⟩
        funext e
        obtain ⟨x, y, hxy, he_eq⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp e.2).2.1
        obtain ⟨_, _, f, hf, hsub⟩ := Finset.mem_filter.mp e.2
        have he_sub : e = ⟨{x, y}, he_eq ▸ e.2⟩ := Subtype.ext he_eq
        rw [he_sub, hd₀_pair _ hxy _]
        change φ_Z2 x + φ_Z2 y = η ⟨{x, y}, he_eq ▸ e.2⟩
        have hη_eq : η ⟨{x, y}, he_eq ▸ e.2⟩ = ε x y := by
          dsimp [ε, ε_set]
          rw [dif_pos (he_eq ▸ e.2)]
        rw [hη_eq, hφ_Z2 f hf x (hsub (by rw [he_eq]; simp)) y (hsub (by rw [he_eq]; simp)),
            hZ2_sub_eq_add, add_comm]

    
    let one_V : ↥V → ZMod 2 := fun _ => 1
    have hKer_d₀ : LinearMap.ker d₀ = Submodule.span (ZMod 2) {one_V} := by
      apply le_antisymm
      · intro α hα
        rw [LinearMap.mem_ker] at hα
        have hStep : ∀ {a b : Fin N} (ha : a ∈ V) (hb : b ∈ V),
            (∃ f ∈ tris, a ∈ f ∧ b ∈ f) → α ⟨a, ha⟩ = α ⟨b, hb⟩ := by
          rintro a b ha hb ⟨f, hf, haf, hbf⟩
          by_cases hab : a = b
          · subst hab; rfl
          · have he : ({a, b} : Finset (Fin N)) ∈ E :=
              @hPairEdgeMem a a b f hf hab haf hbf
            have h0 : d₀ α ⟨{a, b}, he⟩ = 0 := congrFun hα ⟨{a, b}, he⟩
            rw [hd₀_pair α hab he] at h0
            exact hZ2_add_eq_zero _ _ h0
        have hWalk : ∀ (a b : Fin N),
            Relation.ReflTransGen (fun x y => ∃ f ∈ tris, x ∈ f ∧ y ∈ f) a b →
            ∀ (ha : a ∈ V) (hb : b ∈ V), α ⟨a, ha⟩ = α ⟨b, hb⟩ := by
          intro a b hrel
          induction hrel with
          | refl => intro ha _; rfl
          | @tail mid b _ hstep ih =>
            intro ha hb
            rcases hstep with ⟨f, hf, hmid_f, hb_f⟩
            have hmid_V : mid ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hmid_f⟩
            exact (ih ha hmid_V).trans (hStep hmid_V hb ⟨f, hf, hmid_f, hb_f⟩)
        obtain ⟨v₀, hv₀⟩ := hConn.1
        rw [Submodule.mem_span_singleton]
        refine ⟨α ⟨v₀, hv₀⟩, ?_⟩
        funext v
        change α ⟨v₀, hv₀⟩ * 1 = α v
        rw [mul_one]
        exact hWalk v₀ v.1 (hConn.2 v₀ hv₀ v.1 v.2) hv₀ v.2
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        funext e
        obtain ⟨x, y, hxy, he_eq⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp e.2).2.1
        have he_sub : e = ⟨{x, y}, he_eq ▸ e.2⟩ := Subtype.ext he_eq
        rw [he_sub, hd₀_pair one_V hxy _]
        exact hZ2_add_self 1
    have hone_V_ne : one_V ≠ 0 := by
      obtain ⟨v₀, hv₀⟩ := hConn.1
      intro h0
      have : (1 : ZMod 2) = 0 := congrFun h0 ⟨v₀, hv₀⟩
      exact absurd this.symm (by decide)
    have hRank_ker_d₀ : Module.finrank (ZMod 2) (LinearMap.ker d₀) = 1 := by
      rw [hKer_d₀]; exact finrank_span_singleton hone_V_ne
    have hRank_d₀ : Module.finrank (ZMod 2) (LinearMap.range d₀) + 1 = V.card := by
      have hRN := LinearMap.finrank_range_add_finrank_ker d₀
      rw [hRank_ker_d₀, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
      exact hRN

    
    let dotEquiv : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
        (ι → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (ι → ZMod 2) :=
      fun ι _ _ => {
        toFun := fun x => {
          toFun := fun y => ∑ i : ι, x i * y i
          map_add' := fun y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro y
          change (∑ i : ι, (x₁ i + x₂ i) * y i) = (∑ i : ι, x₁ i * y i) + (∑ i : ι, x₂ i * y i)
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          apply LinearMap.ext; intro y
          change (∑ i : ι, (r * x i) * y i) = r * (∑ i : ι, x i * y i)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        invFun := fun φ i => φ (fun j => if j = i then 1 else 0)
        left_inv := fun x => by
          funext i
          simp [Finset.sum_ite_eq']
        right_inv := fun φ => by
          apply LinearMap.ext; intro y
          have hy_exp : y = ∑ i : ι, y i • (fun j : ι => if j = i then (1 : ZMod 2) else 0) := by
            funext j
            simp [Finset.sum_apply]
          conv_rhs => rw [hy_exp]
          rw [map_sum]
          change (∑ i : ι, φ (fun j => if j = i then 1 else 0) * y i) =
            ∑ i : ι, φ (y i • fun j => if j = i then 1 else 0)
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
      }
    let eE := dotEquiv ↥E
    let eF := (dotEquiv ↥F).symm
    have hd₁_dual : d₁ = (eF.toLinearMap.comp bdry₂.dualMap).comp eE.toLinearMap := by
      apply LinearMap.ext; intro η; funext qf
      change (∑ e : ↥E, if e.1 ⊆ qf.1 then η e else 0) =
        ∑ e : ↥E, η e * (∑ g : ↥F, if e.1 ⊆ g.1 then (if g = qf then 1 else 0) else 0)
      refine Finset.sum_congr rfl fun e _ => ?_
      have hInner : (∑ g : ↥F, if e.1 ⊆ g.1 then (if g = qf then (1 : ZMod 2) else 0) else 0) =
          if e.1 ⊆ qf.1 then 1 else 0 := by
        have hRewrite : ∀ g : ↥F,
            (if e.1 ⊆ g.1 then (if g = qf then (1 : ZMod 2) else 0) else 0) =
            if g = qf then (if e.1 ⊆ qf.1 then 1 else 0) else 0 := by
          intro g
          by_cases hg : g = qf
          · subst hg; simp
          · simp [hg]
        simp_rw [hRewrite]
        simp [Finset.sum_ite_eq']
      rw [hInner]
      split_ifs <;> ring
    have hRange_d₁ : LinearMap.range d₁ = Submodule.map eF.toLinearMap (LinearMap.range bdry₂.dualMap) := by
      rw [hd₁_dual]
      ext y
      simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.mem_map]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨bdry₂.dualMap (eE x), ⟨eE x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨eE.symm z, by simp⟩
    have hRank_d₁_bdry₂ :
        Module.finrank (ZMod 2) (LinearMap.range d₁) =
        Module.finrank (ZMod 2) (LinearMap.range bdry₂) := by
      rw [hRange_d₁, LinearEquiv.finrank_map_eq, LinearMap.finrank_range_dualMap_eq_finrank_range]

    
    have hBdry₂_len1 : ∀ (c : ↥F → ZMod 2) (e : ↥E),
        (tris.filter (fun f => decide (e.1 ⊆ f))).length = 1 →
        ∃ q₀ : ↥F, e.1 ⊆ q₀.1 ∧ bdry₂ c e = c q₀ := by
      intro c e hlen1
      let L_e := tris.filter (fun f => decide (e.1 ⊆ f))
      have hcard1 : L_e.toFinset.card = 1 := by
        rw [List.toFinset_card_of_nodup (hNodup.filter _)]; exact hlen1
      obtain ⟨g₀, hg₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hg₀_mem : g₀ ∈ L_e := List.mem_toFinset.mp (by rw [hg₀_eq]; simp)
      obtain ⟨hg₀_tris, hg₀_sub_dec⟩ := List.mem_filter.mp hg₀_mem
      have hg₀_sub : e.1 ⊆ g₀ := of_decide_eq_true hg₀_sub_dec
      let q₀ : ↥F := ⟨g₀, List.mem_toFinset.mpr hg₀_tris⟩
      refine ⟨q₀, hg₀_sub, ?_⟩
      have hIff : ∀ q : ↥F, e.1 ⊆ q.1 ↔ q = q₀ := by
        intro q
        constructor
        · intro hsub
          have hmem : q.1 ∈ L_e.toFinset :=
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp q.2, decide_eq_true hsub⟩)
          rw [hg₀_eq, Finset.mem_singleton] at hmem
          exact Subtype.ext hmem
        · rintro rfl; exact hg₀_sub
      change (∑ q : ↥F, if e.1 ⊆ q.1 then c q else 0) = c q₀
      simp_rw [if_congr (hIff _) rfl rfl]
      simp [Finset.sum_ite_eq']

    have hBdry₂_len2 : ∀ (c : ↥F → ZMod 2) (e : ↥E),
        (tris.filter (fun f => decide (e.1 ⊆ f))).length = 2 →
        ∃ q₁ q₂ : ↥F, q₁ ≠ q₂ ∧ bdry₂ c e = c q₁ + c q₂ := by
      intro c e hlen2
      let L_e := tris.filter (fun f => decide (e.1 ⊆ f))
      have hcard2 : L_e.toFinset.card = 2 := by
        rw [List.toFinset_card_of_nodup (hNodup.filter _)]; exact hlen2
      obtain ⟨g₁, g₂, hg12, hg_eq⟩ := Finset.card_eq_two.mp hcard2
      have hg₁_mem : g₁ ∈ L_e := List.mem_toFinset.mp (by rw [hg_eq]; simp)
      have hg₂_mem : g₂ ∈ L_e := List.mem_toFinset.mp (by rw [hg_eq]; simp)
      let q₁ : ↥F := ⟨g₁, List.mem_toFinset.mpr (List.mem_filter.mp hg₁_mem).1⟩
      let q₂ : ↥F := ⟨g₂, List.mem_toFinset.mpr (List.mem_filter.mp hg₂_mem).1⟩
      have hq12 : q₁ ≠ q₂ := fun h => hg12 (congrArg Subtype.val h)
      refine ⟨q₁, q₂, hq12, ?_⟩
      refine hSum2 (fun q : ↥F => e.1 ⊆ q.1) c q₁ q₂ hq12 (fun q => ?_)
      constructor
      · intro hsub
        have hmem : q.1 ∈ L_e.toFinset :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp q.2, decide_eq_true hsub⟩)
        rw [hg_eq] at hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
      · rintro (rfl | rfl)
        · exact of_decide_eq_true (List.mem_filter.mp hg₁_mem).2
        · exact of_decide_eq_true (List.mem_filter.mp hg₂_mem).2

    have hKerBdry₂_const : ∀ c ∈ LinearMap.ker bdry₂, ∀ q₁ q₂ : ↥F, c q₁ = c q₂ := by
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hEdgeShare : ∀ {g₁ g₂ : Finset (Fin N)} (hg₁ : g₁ ∈ tris) (hg₂ : g₂ ∈ tris)
          {u w : Fin N}, u ≠ w → ({u, w} : Finset (Fin N)) ⊆ g₁ → ({u, w} : Finset (Fin N)) ⊆ g₂ →
          c ⟨g₁, List.mem_toFinset.mpr hg₁⟩ = c ⟨g₂, List.mem_toFinset.mpr hg₂⟩ := by
        intro g₁ g₂ hg₁ hg₂ u w huw hsub1 hsub2
        by_cases hgg : g₁ = g₂
        · subst hgg; rfl
        · have he : ({u, w} : Finset (Fin N)) ∈ E :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw, g₁, hg₁, hsub1⟩
          let L_e := tris.filter (fun f => decide (({u, w} : Finset (Fin N)) ⊆ f))
          have hsub_pair : ({g₁, g₂} : Finset (Finset (Fin N))) ⊆ L_e.toFinset := by
            intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg'
            · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hg₁, decide_eq_true hsub1⟩)
            · rw [Finset.mem_singleton.mp hg']
              exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hg₂, decide_eq_true hsub2⟩)
          have hcard_ge : 2 ≤ L_e.length := by
            rw [← List.toFinset_card_of_nodup (hNodup.filter _), ← Finset.card_pair hgg]
            exact Finset.card_le_card hsub_pair
          have hlen2 : L_e.length = 2 := by
            rcases hMult {u, w} he with h1 | h2
            · dsimp [L_e] at hcard_ge; omega
            · exact h2
          have hEqPair : ({g₁, g₂} : Finset _) = L_e.toFinset :=
            Finset.eq_of_subset_of_card_le hsub_pair
              (by rw [List.toFinset_card_of_nodup (hNodup.filter _), hlen2, Finset.card_pair hgg])
          have hq12_ne : (⟨g₁, List.mem_toFinset.mpr hg₁⟩ : ↥F) ≠ ⟨g₂, List.mem_toFinset.mpr hg₂⟩ :=
            fun h => hgg (congrArg Subtype.val h)
          have hSumEq : bdry₂ c ⟨{u, w}, he⟩ =
              c ⟨g₁, List.mem_toFinset.mpr hg₁⟩ + c ⟨g₂, List.mem_toFinset.mpr hg₂⟩ := by
            refine hSum2 (fun q : ↥F => ({u, w} : Finset (Fin N)) ⊆ q.1) c
              ⟨g₁, List.mem_toFinset.mpr hg₁⟩ ⟨g₂, List.mem_toFinset.mpr hg₂⟩ hq12_ne (fun q => ?_)
            constructor
            · intro hsub
              have hmem : q.1 ∈ L_e.toFinset :=
                List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp q.2, decide_eq_true hsub⟩)
              rw [← hEqPair] at hmem
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact Or.inl (Subtype.ext h1)
              · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
            · rintro (rfl | rfl) <;> assumption
          have h0 : bdry₂ c ⟨{u, w}, he⟩ = 0 := congrFun hc ⟨{u, w}, he⟩
          rw [hSumEq] at h0
          exact hZ2_add_eq_zero _ _ h0

      have hStarConst : ∀ {u : Fin N} (hu : u ∈ V) {f₁ f₂ : Finset (Fin N)}
          (hf₁ : f₁ ∈ tris) (hf₂ : f₂ ∈ tris), u ∈ f₁ → u ∈ f₂ →
          c ⟨f₁, List.mem_toFinset.mpr hf₁⟩ = c ⟨f₂, List.mem_toFinset.mpr hf₂⟩ := by
        intro u hu f₁ f₂ hf₁ hf₂ huf₁ huf₂
        let lkEdges := (tris.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
        let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
        have hLk := hLkConn u hu
        have hLkWalk : ∀ (a b : Fin N),
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
            ∀ {g_a g_b : Finset (Fin N)} (hga : g_a ∈ tris) (hgb : g_b ∈ tris),
              ({u, a} : Finset (Fin N)) ⊆ g_a → ({u, b} : Finset (Fin N)) ⊆ g_b →
              a ≠ u → b ≠ u →
              c ⟨g_a, List.mem_toFinset.mpr hga⟩ = c ⟨g_b, List.mem_toFinset.mpr hgb⟩ := by
          intro a b hrel
          induction hrel with
          | refl =>
            intro g_a g_b hga hgb hsub_a hsub_b hau _
            exact hEdgeShare hga hgb hau.symm hsub_a hsub_b
          | @tail mid b _ hstep ih =>
            intro g_a g_b hga hgb hsub_a hsub_b hau hbu
            rcases hstep with ⟨s, hs, hmid_s, hb_s⟩
            obtain ⟨f_s, hf_s_filt, rfl⟩ := List.mem_map.mp hs
            obtain ⟨hf_s_tris, hu_fs_dec⟩ := List.mem_filter.mp hf_s_filt
            have hu_fs : u ∈ f_s := of_decide_eq_true hu_fs_dec
            obtain ⟨hmid_fs, hmid_ne⟩ := Finset.mem_sdiff.mp hmid_s
            obtain ⟨hb_fs, hb_ne⟩ := Finset.mem_sdiff.mp hb_s
            have hmid_ne' : mid ≠ u := Finset.notMem_singleton.mp hmid_ne
            have hb_ne' : b ≠ u := Finset.notMem_singleton.mp hb_ne
            have hsub_mid : ({u, mid} : Finset (Fin N)) ⊆ f_s := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu_fs
              · exact (Finset.mem_singleton.mp hz') ▸ hmid_fs
            have hsub_b_fs : ({u, b} : Finset (Fin N)) ⊆ f_s := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu_fs
              · exact (Finset.mem_singleton.mp hz') ▸ hb_fs
            exact (ih hga hf_s_tris hsub_a hsub_mid hau hmid_ne').trans
              (hEdgeShare hf_s_tris hgb hb_ne'.symm hsub_b_fs hsub_b)
        have hex_other : ∀ {f : Finset (Fin N)}, f ∈ tris → u ∈ f →
            ∃ w ∈ lkVerts, w ≠ u ∧ ({u, w} : Finset (Fin N)) ⊆ f := by
          intro f hf huf
          have hcard_erase : (f.erase u).card = 2 := by
            rw [Finset.card_erase_of_mem huf, hCard3 f hf]
          obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by omega : 0 < (f.erase u).card)
          have hw_ne : w ≠ u := Finset.ne_of_mem_erase hw_er
          have hw_f : w ∈ f := Finset.mem_of_mem_erase hw_er
          have hs_lk : f \ {u} ∈ lkEdges :=
            List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true huf⟩, rfl⟩
          have hw_lk : w ∈ lkVerts :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {u}, hs_lk,
              Finset.mem_sdiff.mpr ⟨hw_f, Finset.notMem_singleton.mpr hw_ne⟩⟩
          refine ⟨w, hw_lk, hw_ne, ?_⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact huf
          · exact (Finset.mem_singleton.mp hz') ▸ hw_f
        obtain ⟨w₁, hw₁_lk, hw₁_ne, hsub₁⟩ := hex_other hf₁ huf₁
        obtain ⟨w₂, hw₂_lk, hw₂_ne, hsub₂⟩ := hex_other hf₂ huf₂
        exact hLkWalk w₁ w₂ (hLk.2 w₁ hw₁_lk w₂ hw₂_lk) hf₁ hf₂ hsub₁ hsub₂ hw₁_ne hw₂_ne

      have hGlobWalk : ∀ (a b : Fin N),
          Relation.ReflTransGen (fun x y => ∃ f ∈ tris, x ∈ f ∧ y ∈ f) a b →
          ∀ {g_a g_b : Finset (Fin N)} (hga : g_a ∈ tris) (hgb : g_b ∈ tris),
            a ∈ g_a → b ∈ g_b →
            c ⟨g_a, List.mem_toFinset.mpr hga⟩ = c ⟨g_b, List.mem_toFinset.mpr hgb⟩ := by
        intro a b hrel
        induction hrel with
        | refl =>
          intro g_a g_b hga hgb ha_ga ha_gb
          have ha_V : a ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g_a, hga, ha_ga⟩
          exact hStarConst ha_V hga hgb ha_ga ha_gb
        | @tail mid b _ hstep ih =>
          intro g_a g_b hga hgb ha_ga hb_gb
          rcases hstep with ⟨f_s, hfs, hmid_fs, hb_fs⟩
          have hb_V : b ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_s, hfs, hb_fs⟩
          exact (ih hga hfs ha_ga hmid_fs).trans (hStarConst hb_V hfs hgb hb_fs hb_gb)

      intro q₁ q₂
      have hq₁_tris : q₁.1 ∈ tris := List.mem_toFinset.mp q₁.2
      have hq₂_tris : q₂.1 ∈ tris := List.mem_toFinset.mp q₂.2
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [hCard3 q₁.1 hq₁_tris]; decide : 0 < q₁.1.card)
      obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [hCard3 q₂.1 hq₂_tris]; decide : 0 < q₂.1.card)
      have hu₁_V : u₁ ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁.1, hq₁_tris, hu₁⟩
      have hu₂_V : u₂ ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₂.1, hq₂_tris, hu₂⟩
      exact hGlobWalk u₁ u₂ (hConn.2 u₁ hu₁_V u₂ hu₂_V) hq₁_tris hq₂_tris hu₁ hu₂

    have hRN_d₁ :
        Module.finrank (ZMod 2) (LinearMap.range bdry₂) +
        Module.finrank (ZMod 2) (LinearMap.range d₀) = E.card := by
      have hRN := LinearMap.finrank_range_add_finrank_ker d₁
      rw [hRank_d₁_bdry₂, ← hExact, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
      exact hRN

    obtain ⟨f₀, hf₀_tris⟩ := List.exists_mem_of_ne_nil tris hNe
    let q_f₀ : ↥F := ⟨f₀, List.mem_toFinset.mpr hf₀_tris⟩

    constructor
    · 
      intro hBdryEmpty
      let one_F : ↥F → ZMod 2 := fun _ => 1
      have hKer_bdry₂ : LinearMap.ker bdry₂ = Submodule.span (ZMod 2) {one_F} := by
        apply le_antisymm
        · intro c hc
          rw [Submodule.mem_span_singleton]
          refine ⟨c q_f₀, ?_⟩
          funext q
          change c q_f₀ * 1 = c q
          rw [mul_one]
          exact hKerBdry₂_const c hc q_f₀ q
        · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
          funext e
          have hlen2 : (tris.filter (fun f => decide (e.1 ⊆ f))).length = 2 := by
            rcases hMult e.1 e.2 with h1 | h2
            · exfalso
              have hmem : e.1 ∈ surf2BdryEdges N tris := Finset.mem_filter.mpr ⟨e.2, h1⟩
              rw [hBdryEmpty] at hmem
              exact Finset.notMem_empty _ hmem
            · exact h2
          obtain ⟨q₁, q₂, _, hEq⟩ := hBdry₂_len2 one_F e hlen2
          rw [hEq]
          exact hZ2_add_self 1
      have hone_F_ne : one_F ≠ 0 := by
        intro h0
        have : (1 : ZMod 2) = 0 := congrFun h0 q_f₀
        exact absurd this.symm (by decide)
      have hRank_ker_bdry₂ : Module.finrank (ZMod 2) (LinearMap.ker bdry₂) = 1 := by
        rw [hKer_bdry₂]; exact finrank_span_singleton hone_F_ne
      have hRank_bdry₂ : Module.finrank (ZMod 2) (LinearMap.range bdry₂) + 1 = tris.length := by
        have hRN := LinearMap.finrank_range_add_finrank_ker bdry₂
        rw [hRank_ker_bdry₂, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hF_card] at hRN
        exact hRN
      change (V.card : ℤ) - (E.card : ℤ) + (tris.length : ℤ) = 2
      omega
    · 
      intro hBdryNe
      obtain ⟨e₀, he₀⟩ := hBdryNe
      obtain ⟨he₀_E, hlen1⟩ := Finset.mem_filter.mp he₀
      have hKer_bdry₂ : LinearMap.ker bdry₂ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro c hc
        obtain ⟨q₀, _, hEq⟩ := hBdry₂_len1 c ⟨e₀, he₀_E⟩ hlen1
        have h0 : bdry₂ c ⟨e₀, he₀_E⟩ = 0 := congrFun (LinearMap.mem_ker.mp hc) ⟨e₀, he₀_E⟩
        rw [hEq] at h0
        funext q
        exact (hKerBdry₂_const c hc q q₀).trans h0
      have hRank_ker_bdry₂ : Module.finrank (ZMod 2) (LinearMap.ker bdry₂) = 0 := by
        rw [hKer_bdry₂]; exact finrank_bot (ZMod 2) (↥F → ZMod 2)
      have hRank_bdry₂ : Module.finrank (ZMod 2) (LinearMap.range bdry₂) = tris.length := by
        have hRN := LinearMap.finrank_range_add_finrank_ker bdry₂
        rw [hRank_ker_bdry₂, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
            hF_card] at hRN
        exact hRN
      change (V.card : ℤ) - (E.card : ℤ) + (tris.length : ℤ) = 1
      omega

  
  
  
  intro N tris hNe hNodup hCard3 hMult hLkConn hConn
  constructor
  · intro hBdryEmpty hHomeo
    have hTriv : HasTrivialSurf2ZMod2H1 N tris := by
      intro ε hDiag hSymm hCocyc
      obtain ⟨S_til, π, hCov, hSurj, hSecToCob⟩ :=
        hCovEngine N tris hNe hCard3 ε hDiag hSymm hCocyc
      exact hSecToCob ((hSecEngine (↥S_til) N (surf2Carrier N tris) π hCov hSurj).1 hHomeo)
    exact (hEulerEngine N tris hNe hNodup hCard3 hMult hLkConn hConn hTriv).1 hBdryEmpty
  · intro hBdryNe hHomeo
    have hTriv : HasTrivialSurf2ZMod2H1 N tris := by
      intro ε hDiag hSymm hCocyc
      obtain ⟨S_til, π, hCov, hSurj, hSecToCob⟩ :=
        hCovEngine N tris hNe hCard3 ε hDiag hSymm hCocyc
      exact hSecToCob ((hSecEngine (↥S_til) N (surf2Carrier N tris) π hCov hSurj).2 hHomeo)
    exact (hEulerEngine N tris hNe hNodup hCard3 hMult hLkConn hConn hTriv).2 hBdryNe


theorem fc1_int_link_pbtc_2sphere_bridge : ∀ (K : ZHCombMan3), IsFC1CombMan3 K →
    ∀ (v : Fin K.n), (∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f) →
      ∃ (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin K.n),
        IsPBTCComb2Sphere S ∧
        Function.Injective ι_S ∧
        (∀ j : Fin S.n, ι_S j ≠ v) ∧
        (∀ (β : R3 → (Fin S.n → ℝ)) (β_inv : (Fin S.n → ℝ) → R3),
          ContinuousOn β (closedCube3 1 \ openCube3 1) →
          ContinuousOn β_inv S.carrier →
          Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier →
          Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) →
          (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) →
          (∀ w ∈ S.carrier, β (β_inv w) = w) →
          IsZHChartPAOn (closedCube3 1) (pbtcConeMap β) →
          (∀ f ∈ S.tris, IsPiecewiseAffineMapOn stdTetSet3 (fun u =>
            if u 0 + u 1 + u 2 = 0 then (0 : R3)
            else (u 0 + u 1 + u 2) • β_inv (
              ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
              ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
              ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1))) →
          ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
            ContinuousOn φ_v (K.closedStar v) ∧
            IsZHChartPAOn (closedCube3 1) ψ_v ∧
            (∀ t ∈ K.tets, v ∈ zhTetFinset t →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
            Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) ∧
            (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v 1) = 0 ∧
            φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) :=
by
  classical
  
  have hSimplexConv : ∀ (m : ℕ) (c : Finset (Fin m)), Convex ℝ (zhSimplexCarrier m c) := by
    intro m c w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi,
        mul_zero, add_zero]
  have hSingleMem : ∀ (m : ℕ) (c : Finset (Fin m)) (u : Fin m),
      u ∈ c → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier m c := by
    intro m c u hu
    refine ⟨fun i => ?_, Fintype.sum_pi_single' u (1 : ℝ), fun i hi => ?_⟩
    · by_cases h : i = u
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · apply Pi.single_eq_of_ne
      rintro rfl
      exact hi hu
  have hGraphToPreconn : ∀ (m : ℕ) (cells : List (Finset (Fin m))),
      (∀ c ∈ cells, c.Nonempty) →
      IsSimpleGraphConn (Finset.univ.filter (fun u => ∃ c ∈ cells, u ∈ c)) cells →
      IsPreconnected {w : Fin m → ℝ | ∃ c ∈ cells, w ∈ zhSimplexCarrier m c} := by
    intro m cells hNe hConn U W hOpenU hOpenW hCov hXU hXW
    let X : Set (Fin m → ℝ) := {w : Fin m → ℝ | ∃ c ∈ cells, w ∈ zhSimplexCarrier m c}
    by_contra hNot
    have hPin : ∀ c ∈ cells, ∀ p ∈ zhSimplexCarrier m c, p ∈ U →
        ∀ q ∈ zhSimplexCarrier m c, q ∈ U := by
      intro c hc p hp hpU q hq
      by_contra hqU
      have hqX : q ∈ X := ⟨c, hc, hq⟩
      have hqW : q ∈ W := (hCov hqX).resolve_left hqU
      have hSub : zhSimplexCarrier m c ⊆ U ∪ W := fun z hz => hCov ⟨c, hc, hz⟩
      obtain ⟨z, hz_c, hz_UW⟩ :=
        (hSimplexConv m c).isPreconnected U W hOpenU hOpenW hSub ⟨p, hp, hpU⟩ ⟨q, hq, hqW⟩
      exact hNot ⟨z, ⟨c, hc, hz_c⟩, hz_UW⟩
    have hStepProp : ∀ x y : Fin m,
        Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) x y →
        Pi.single x (1 : ℝ) ∈ U → Pi.single y (1 : ℝ) ∈ U := by
      intro x y hRel
      induction hRel using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hStep _ ih =>
        rcases hStep with ⟨c, hc, ha, hb⟩
        intro hxU
        exact ih (hPin c hc _ (hSingleMem m c _ ha) hxU _ (hSingleMem m c _ hb))
    obtain ⟨w₁, ⟨c₁, hc₁, hw₁⟩, hw₁U⟩ := hXU
    obtain ⟨w₂, ⟨c₂, hc₂, hw₂⟩, hw₂W⟩ := hXW
    obtain ⟨u₁, hu₁⟩ := hNe c₁ hc₁
    obtain ⟨u₂, hu₂⟩ := hNe c₂ hc₂
    have hu₁V : u₁ ∈ Finset.univ.filter (fun u => ∃ c ∈ cells, u ∈ c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₁, hc₁, hu₁⟩
    have hu₂V : u₂ ∈ Finset.univ.filter (fun u => ∃ c ∈ cells, u ∈ c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₂, hc₂, hu₂⟩
    have hu₁U : Pi.single u₁ (1 : ℝ) ∈ U :=
      hPin c₁ hc₁ w₁ hw₁ hw₁U _ (hSingleMem m c₁ u₁ hu₁)
    have hu₂U : Pi.single u₂ (1 : ℝ) ∈ U :=
      hStepProp u₁ u₂ (hConn.2 u₁ hu₁V u₂ hu₂V) hu₁U
    have hw₂U : w₂ ∈ U :=
      hPin c₂ hc₂ _ (hSingleMem m c₂ u₂ hu₂) hu₂U w₂ hw₂
    exact hNot ⟨w₂, ⟨c₂, hc₂, hw₂⟩, hw₂U, hw₂W⟩

  
  intro K hFC1 v hv_int
  obtain ⟨_, _, hTetCard4, _, _, hNoClash, hLinks⟩ := hFC1
  let incTets := K.tets.filter (fun t => decide (v ∈ zhTetFinset t))
  let lkTris := incTets.map (fun t => zhTetFinset t \ {v})
  obtain ⟨⟨hLkNe, hLkNodup, hLkCard3, hLkEdge2, hLkVertLinks⟩, hLkConn, hEuler⟩ :=
    (hLinks v).1 hv_int
  change lkTris ≠ [] at hLkNe
  change lkTris.Nodup at hLkNodup
  let V_lk : Finset (Fin K.n) := surf2Verts K.n lkTris
  let e_V : ↥V_lk ≃ Fin V_lk.card := V_lk.equivFin
  let ι_S : Fin V_lk.card → Fin K.n := fun j => (e_V.symm j).1
  have hInj_ιS : Function.Injective ι_S := fun j₁ j₂ h => e_V.symm.injective (Subtype.ext h)
  have hMem_ιS : ∀ j : Fin V_lk.card, ι_S j ∈ V_lk := fun j => (e_V.symm j).2
  have hApply_eV : ∀ (u : Fin K.n) (hu : u ∈ V_lk), ι_S (e_V ⟨u, hu⟩) = u :=
    fun u hu => congrArg Subtype.val (e_V.symm_apply_apply ⟨u, hu⟩)
  have hNeV : ∀ j : Fin V_lk.card, ι_S j ≠ v := by
    intro j hEq
    have hj := hMem_ιS j
    simp only [V_lk, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, lkTris,
      List.mem_map] at hj
    rcases hj with ⟨_, ⟨t, _, rfl⟩, hmem⟩
    rw [hEq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_singleton_self v)

  have hCard4Dist : ∀ {a b c d : Fin K.n},
      ({a, b, c, d} : Finset (Fin K.n)).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d h4
    have hle3 : ∀ x y z : Fin K.n, ({x, y, z} : Finset (Fin K.n)).card ≤ 3 := by
      intro x y z
      calc ({x, y, z} : Finset (Fin K.n)).card
          ≤ ({y, z} : Finset (Fin K.n)).card + 1 := Finset.card_insert_le x {y, z}
        _ ≤ ({z} : Finset (Fin K.n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le y {z}) 1
        _ = 3 := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq <;> subst hEq
    · have hsub : ({a, a, c, d} : Finset (Fin K.n)) = {a, c, d} := by ext; simp
      rw [hsub] at h4; have := hle3 a c d; omega
    · have hsub : ({a, b, a, d} : Finset (Fin K.n)) = {a, b, d} := by ext; simp; tauto
      rw [hsub] at h4; have := hle3 a b d; omega
    · have hsub : ({a, b, c, a} : Finset (Fin K.n)) = {a, b, c} := by ext; simp; tauto
      rw [hsub] at h4; have := hle3 a b c; omega
    · have hsub : ({a, b, b, d} : Finset (Fin K.n)) = {a, b, d} := by ext; simp
      rw [hsub] at h4; have := hle3 a b d; omega
    · have hsub : ({a, b, c, b} : Finset (Fin K.n)) = {a, b, c} := by ext; simp; tauto
      rw [hsub] at h4; have := hle3 a b c; omega
    · have hsub : ({a, b, c, c} : Finset (Fin K.n)) = {a, b, c} := by ext; simp
      rw [hsub] at h4; have := hle3 a b c; omega

  let rawLinkTri (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) :
      Fin K.n × Fin K.n × Fin K.n :=
    if v = t.1 then (t.2.1, t.2.2.1, t.2.2.2)
    else if v = t.2.1 then (t.1, t.2.2.2, t.2.2.1)
    else if v = t.2.2.1 then (t.1, t.2.1, t.2.2.2)
    else (t.1, t.2.2.1, t.2.1)

  have hRawMaster : ∀ t ∈ incTets,
      ({(rawLinkTri t).1, (rawLinkTri t).2.1, (rawLinkTri t).2.2} : Finset (Fin K.n)) =
        zhTetFinset t \ {v} ∧
      (t = (v, (rawLinkTri t).1, (rawLinkTri t).2.1, (rawLinkTri t).2.2) ∨
       t = ((rawLinkTri t).1, v, (rawLinkTri t).2.2, (rawLinkTri t).2.1) ∨
       t = ((rawLinkTri t).1, (rawLinkTri t).2.1, v, (rawLinkTri t).2.2) ∨
       t = ((rawLinkTri t).1, (rawLinkTri t).2.2, (rawLinkTri t).2.1, v)) ∧
      (∀ a b : Fin K.n,
        ((a = (rawLinkTri t).1 ∧ b = (rawLinkTri t).2.1) ∨
         (a = (rawLinkTri t).2.1 ∧ b = (rawLinkTri t).2.2) ∨
         (a = (rawLinkTri t).2.2 ∧ b = (rawLinkTri t).1)) →
        zhTetHasOrientedFace t v b a = true) := by
    rintro ⟨t0, t1, t2, t3⟩ ht_inc
    obtain ⟨ht_tets, hv_dec⟩ := List.mem_filter.mp ht_inc
    have hv_in : v ∈ zhTetFinset (t0, t1, t2, t3) := of_decide_eq_true hv_dec
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4Dist (hTetCard4 _ ht_tets)
    dsimp only at h01 h02 h03 h12 h13 h23
    by_cases hv0 : v = t0
    · subst hv0
      have hrt : rawLinkTri (v, t1, t2, t3) = (t1, t2, t3) := by simp [rawLinkTri]
      rw [hrt]
      refine ⟨?_, Or.inl rfl, ?_⟩
      · ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
        by_cases hxv : x = v
        · subst hxv; simp [h01, h02, h03]
        · simp [hxv]
      · intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [zhTetHasOrientedFace, zhEvenCycle3]
    · by_cases hv1 : v = t1
      · subst hv1
        have hrt : rawLinkTri (t0, v, t2, t3) = (t0, t3, t2) := by simp [rawLinkTri, hv0]
        rw [hrt]
        refine ⟨?_, Or.inr (Or.inl rfl), ?_⟩
        · ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
          by_cases hxv : x = v
          · subst hxv; simp [hv0, h12, h13]
          · simp [hxv]; tauto
        · intro a b hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [zhTetHasOrientedFace, zhEvenCycle3]
      · by_cases hv2 : v = t2
        · subst hv2
          have hrt : rawLinkTri (t0, t1, v, t3) = (t0, t1, t3) := by simp [rawLinkTri, hv0, hv1]
          rw [hrt]
          refine ⟨?_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
          · ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
            by_cases hxv : x = v
            · subst hxv; simp [hv0, hv1, h23]
            · simp [hxv]
          · intro a b hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [zhTetHasOrientedFace, zhEvenCycle3]
        · have hv3 : v = t3 := by
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
            rcases hv_in with rfl | rfl | rfl | rfl
            · exact absurd rfl hv0
            · exact absurd rfl hv1
            · exact absurd rfl hv2
            · rfl
          subst hv3
          have hrt : rawLinkTri (t0, t1, t2, v) = (t0, t2, t1) := by
            simp [rawLinkTri, hv0, hv1, hv2]
          rw [hrt]
          refine ⟨?_, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
          · ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
            by_cases hxv : x = v
            · subst hxv; simp [hv0, hv1, hv2]
            · simp [hxv]; tauto
          · intro a b hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [zhTetHasOrientedFace, zhEvenCycle3]

  have hRawInV : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ incTets),
      (rawLinkTri t).1 ∈ V_lk ∧ (rawLinkTri t).2.1 ∈ V_lk ∧ (rawLinkTri t).2.2 ∈ V_lk := by
    intro t ht
    have hSet := (hRawMaster t ht).1
    have hLkMem : zhTetFinset t \ {v} ∈ lkTris := List.mem_map_of_mem ht
    have hMemV : ∀ u ∈ ({(rawLinkTri t).1, (rawLinkTri t).2.1, (rawLinkTri t).2.2} : Finset (Fin K.n)),
        u ∈ V_lk := by
      intro u hu
      rw [hSet] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hLkMem, hu⟩
    exact ⟨hMemV _ (by simp), hMemV _ (by simp), hMemV _ (by simp)⟩

  let mkSTri : {t // t ∈ incTets} → Fin V_lk.card × Fin V_lk.card × Fin V_lk.card :=
    fun ⟨t, ht⟩ =>
      let hm := hRawInV t ht
      (e_V ⟨(rawLinkTri t).1, hm.1⟩,
       e_V ⟨(rawLinkTri t).2.1, hm.2.1⟩,
       e_V ⟨(rawLinkTri t).2.2, hm.2.2⟩)
  let S : PBTCCombSurf2 := { n := V_lk.card, tris := incTets.attach.map mkSTri }

  have hMkIota : ∀ sub : {t // t ∈ incTets},
      let f := mkSTri sub
      ι_S f.1 = (rawLinkTri sub.1).1 ∧
      ι_S f.2.1 = (rawLinkTri sub.1).2.1 ∧
      ι_S f.2.2 = (rawLinkTri sub.1).2.2 := by
    rintro ⟨t, ht⟩
    exact ⟨hApply_eV _ _, hApply_eV _ _, hApply_eV _ _⟩

  have hMkFinset : ∀ sub : {t // t ∈ incTets},
      (pbtcTriFinset (mkSTri sub)).image ι_S = zhTetFinset sub.1 \ {v} := by
    intro sub
    obtain ⟨h1, h2, h3⟩ := hMkIota sub
    calc (pbtcTriFinset (mkSTri sub)).image ι_S
        = {ι_S (mkSTri sub).1, ι_S (mkSTri sub).2.1, ι_S (mkSTri sub).2.2} := by
            simp [pbtcTriFinset]
      _ = {(rawLinkTri sub.1).1, (rawLinkTri sub.1).2.1, (rawLinkTri sub.1).2.2} := by
            rw [h1, h2, h3]
      _ = zhTetFinset sub.1 \ {v} := (hRawMaster sub.1 sub.2).1

  have hMapLkTris : (S.tris.map pbtcTriFinset).map (fun c => c.image ι_S) = lkTris := by
    dsimp only [S, lkTris]
    rw [List.map_map, List.map_map]
    calc incTets.attach.map ((fun c => c.image ι_S) ∘ pbtcTriFinset ∘ mkSTri)
        = incTets.attach.map ((fun t => zhTetFinset t \ {v}) ∘ Subtype.val) := by
            congr 1; funext sub; exact hMkFinset sub
      _ = incTets.map (fun t => zhTetFinset t \ {v}) := by
            rw [← List.map_map, List.attach_map_subtype_val]

  have hSTrisNe : S.tris ≠ [] := by
    intro hNil
    apply hLkNe
    rw [← hMapLkTris, hNil]
    rfl

  have hSTrisNodup : (S.tris.map pbtcTriFinset).Nodup := by
    refine List.Nodup.of_map (fun c => c.image ι_S) ?_
    rwa [hMapLkTris]

  have hSTrisCard3 : ∀ f ∈ S.tris, (pbtcTriFinset f).card = 3 := by
    intro f hf
    have hImgMem : (pbtcTriFinset f).image ι_S ∈ lkTris := by
      rw [← hMapLkTris]
      exact List.mem_map_of_mem (List.mem_map_of_mem hf)
    have hCard := hLkCard3 _ hImgMem
    rwa [Finset.card_image_of_injective _ hInj_ιS] at hCard

  have hSVertCov : ∀ j : Fin S.n, ∃ f ∈ S.tris, j ∈ pbtcTriFinset f := by
    intro j
    have hj := hMem_ιS j
    simp only [V_lk, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨g, hg, hjg⟩
    rw [← hMapLkTris, List.mem_map] at hg
    rcases hg with ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
    rcases Finset.mem_image.mp hjg with ⟨j', hj', hEq⟩
    have := hInj_ιS hEq
    subst this
    exact ⟨f, hf, hj'⟩

  have hSubImgIff : ∀ (a b : Finset (Fin S.n)), a ⊆ b ↔ a.image ι_S ⊆ b.image ι_S :=
    fun a b => (Finset.image_subset_image_iff hInj_ιS).symm

  have hFilterMult : ∀ e : Finset (Fin S.n),
      (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length =
        (lkTris.filter (fun g => decide (e.image ι_S ⊆ g))).length := by
    intro e
    have h1 : (lkTris.filter (fun g => decide (e.image ι_S ⊆ g))).length =
        ((S.tris.map pbtcTriFinset).filter (fun c => decide (e.image ι_S ⊆ c.image ι_S))).length := by
      rw [← hMapLkTris, List.filter_map, List.length_map]; rfl
    have h2 : ((S.tris.map pbtcTriFinset).filter (fun c => decide (e.image ι_S ⊆ c.image ι_S))).length =
        (S.tris.filter (fun f => decide (e.image ι_S ⊆ (pbtcTriFinset f).image ι_S))).length := by
      rw [List.filter_map, List.length_map]; rfl
    rw [h1, h2]
    congr 2
    funext f
    simp only [decide_eq_decide]
    exact hSubImgIff e (pbtcTriFinset f)

  have hEdgeSetImg : S.edgeSet.image (fun e => e.image ι_S) = surf2Edges K.n lkTris := by
    ext e'
    simp only [PBTCCombSurf2.edgeSet, surf2Edges, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨he2, hpos⟩, rfl⟩
      refine ⟨by rw [Finset.card_image_of_injective _ hInj_ιS]; exact he2, ?_⟩
      rw [hFilterMult e, List.length_pos_iff_exists_mem] at hpos
      rcases hpos with ⟨g, hg⟩
      obtain ⟨hg_mem, hsub_dec⟩ := List.mem_filter.mp hg
      exact ⟨g, hg_mem, of_decide_eq_true hsub_dec⟩
    · rintro ⟨he'2, g, hg, he'g⟩
      let e : Finset (Fin S.n) := Finset.univ.filter (fun j => ι_S j ∈ e')
      have he_img : e.image ι_S = e' := by
        ext u
        simp only [e, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hu
          have huV : u ∈ V_lk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, he'g hu⟩
          exact ⟨e_V ⟨u, huV⟩, by rwa [hApply_eV u huV], hApply_eV u huV⟩
      have he2 : e.card = 2 := by
        have h := Finset.card_image_of_injective e hInj_ιS
        rw [he_img] at h
        exact h.symm.trans he'2
      refine ⟨e, ⟨he2, ?_⟩, he_img⟩
      rw [hFilterMult e, he_img, List.length_pos_iff_exists_mem]
      exact ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true he'g⟩⟩

  have hSEdge2 : ∀ e ∈ S.edgeSet,
      (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length = 2 := by
    intro e he
    rw [hFilterMult e]
    apply hLkEdge2
    rw [← hEdgeSetImg]
    exact Finset.mem_image_of_mem _ he

  have hSChi2 : (S.n : ℤ) - (S.edgeSet.card : ℤ) + (S.tris.length : ℤ) = 2 := by
    have hCardE : S.edgeSet.card = (surf2Edges K.n lkTris).card := by
      rw [← hEdgeSetImg]
      exact (Finset.card_image_of_injective _ (Finset.image_injective hInj_ιS)).symm
    have hLenF : S.tris.length = lkTris.length := by
      have := congrArg List.length hMapLkTris
      simpa using this
    dsimp only [S] at hLenF ⊢
    rw [hCardE, hLenF]
    exact hEuler

  have hNoDirClash : ∀ f₁ ∈ S.tris, ∀ f₂ ∈ S.tris, f₁ ≠ f₂ → ∀ a b : Fin S.n,
      ¬ (pbtcTriHasDirEdge f₁ a b = true ∧ pbtcTriHasDirEdge f₂ a b = true) := by
    intro f₁ hf₁ f₂ hf₂ hne a b ⟨hd₁, hd₂⟩
    rcases List.mem_map.mp hf₁ with ⟨sub₁, _, rfl⟩
    rcases List.mem_map.mp hf₂ with ⟨sub₂, _, rfl⟩
    have ht_ne : sub₁.1 ≠ sub₂.1 := fun hEq => hne (congrArg mkSTri (Subtype.ext hEq))
    have hToFace : ∀ sub : {t // t ∈ incTets},
        pbtcTriHasDirEdge (mkSTri sub) a b = true →
        zhTetHasOrientedFace sub.1 v (ι_S b) (ι_S a) = true := by
      intro sub hd
      obtain ⟨hm1, hm2, hm3⟩ := hMkIota sub
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hd
      apply (hRawMaster sub.1 sub.2).2.2 (ι_S a) (ι_S b)
      rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨by rw [ha, hm1], by rw [hb, hm2]⟩
      · exact Or.inr (Or.inl ⟨by rw [ha, hm2], by rw [hb, hm3]⟩)
      · exact Or.inr (Or.inr ⟨by rw [ha, hm3], by rw [hb, hm1]⟩)
    exact hNoClash sub₁.1 (List.mem_filter.mp sub₁.2).1 sub₂.1 (List.mem_filter.mp sub₂.2).1
      ht_ne v (ι_S b) (ι_S a) ⟨hToFace sub₁ hd₁, hToFace sub₂ hd₂⟩

  have hPullGraphConn : ∀ (cells : List (Finset (Fin S.n))),
      IsSimpleGraphConn
        (Finset.univ.filter (fun u => ∃ g ∈ cells.map (fun s => s.image ι_S), u ∈ g))
        (cells.map (fun s => s.image ι_S)) →
      IsSimpleGraphConn (Finset.univ.filter (fun j => ∃ s ∈ cells, j ∈ s)) cells := by
    intro cells ⟨⟨u₀, hu₀⟩, hWalk⟩
    have hu₀' := Finset.mem_filter.mp hu₀
    rcases hu₀'.2 with ⟨_, hg_mem, hu₀g⟩
    rcases List.mem_map.mp hg_mem with ⟨s₀, hs₀, rfl⟩
    rcases Finset.mem_image.mp hu₀g with ⟨j₀, hj₀, _⟩
    refine ⟨⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, hs₀, hj₀⟩⟩, ?_⟩
    have hRelPull : ∀ {u₁ u₂ : Fin K.n},
        Relation.ReflTransGen
          (fun x y => ∃ g ∈ cells.map (fun s => s.image ι_S), x ∈ g ∧ y ∈ g) u₁ u₂ →
        ∀ j₁ j₂ : Fin S.n, ι_S j₁ = u₁ → ι_S j₂ = u₂ →
          Relation.ReflTransGen (fun a b => ∃ s ∈ cells, a ∈ s ∧ b ∈ s) j₁ j₂ := by
      intro u₁ u₂ hRel
      induction hRel using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro j₁ j₂ h1 h2
        have := hInj_ιS (h1.trans h2.symm)
        subst this
        exact Relation.ReflTransGen.refl
      | head hStep _ ih =>
        intro j₁ j₂ h1 h2
        rcases hStep with ⟨_, hg, hx, hy⟩
        rcases List.mem_map.mp hg with ⟨s, hs, rfl⟩
        rw [← h1] at hx
        rcases Finset.mem_image.mp hx with ⟨j₁', hj₁', hj₁'eq⟩
        have := hInj_ιS hj₁'eq; subst this
        rcases Finset.mem_image.mp hy with ⟨j_mid, hj_mid, hj_mideq⟩
        exact Relation.ReflTransGen.head ⟨s, hs, hj₁', hj_mid⟩ (ih j_mid j₂ hj_mideq h2)
    intro j₁ hj₁ j₂ hj₂
    have hj₁_img : ι_S j₁ ∈ Finset.univ.filter
        (fun u => ∃ g ∈ cells.map (fun s => s.image ι_S), u ∈ g) := by
      rcases (Finset.mem_filter.mp hj₁).2 with ⟨s, hs, hjs⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.image ι_S,
        List.mem_map_of_mem hs, Finset.mem_image_of_mem _ hjs⟩
    have hj₂_img : ι_S j₂ ∈ Finset.univ.filter
        (fun u => ∃ g ∈ cells.map (fun s => s.image ι_S), u ∈ g) := by
      rcases (Finset.mem_filter.mp hj₂).2 with ⟨s, hs, hjs⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.image ι_S,
        List.mem_map_of_mem hs, Finset.mem_image_of_mem _ hjs⟩
    exact hRelPull (hWalk (ι_S j₁) hj₁_img (ι_S j₂) hj₂_img) j₁ j₂ rfl rfl

  have hGlobPre : IsPreconnected S.carrier := by
    have hEqCarr : S.carrier =
        {w : Fin S.n → ℝ | ∃ c ∈ S.tris.map pbtcTriFinset, w ∈ zhSimplexCarrier S.n c} := by
      ext w; simp [PBTCCombSurf2.carrier]
    rw [hEqCarr]
    apply hGraphToPreconn S.n (S.tris.map pbtcTriFinset)
    · intro c hc
      rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
      exact Finset.card_pos.mp (by rw [hSTrisCard3 f hf]; norm_num)
    · apply hPullGraphConn (S.tris.map pbtcTriFinset)
      rwa [hMapLkTris]

  have hVertLkPre : ∀ j : Fin S.n,
      IsPreconnected {w : Fin S.n → ℝ |
        ∃ f ∈ S.tris, j ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {j})} := by
    intro j
    let lk_j : List (Finset (Fin S.n)) :=
      (S.tris.filter (fun f => decide (j ∈ pbtcTriFinset f))).map (fun f => pbtcTriFinset f \ {j})
    have hEqSet : {w : Fin S.n → ℝ |
        ∃ f ∈ S.tris, j ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {j})} =
        {w : Fin S.n → ℝ | ∃ s ∈ lk_j, w ∈ zhSimplexCarrier S.n s} := by
      ext w
      simp only [lk_j, Set.mem_ofPred, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨f, hf, hjf, hw⟩; exact ⟨pbtcTriFinset f \ {j}, ⟨f, ⟨hf, hjf⟩, rfl⟩, hw⟩
      · rintro ⟨_, ⟨f, ⟨hf, hjf⟩, rfl⟩, hw⟩; exact ⟨f, hf, hjf, hw⟩
    rw [hEqSet]
    apply hGraphToPreconn S.n lk_j
    · intro s hs
      rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
      obtain ⟨hf, hj_dec⟩ := List.mem_filter.mp hf_filt
      have hj_in : j ∈ pbtcTriFinset f := of_decide_eq_true hj_dec
      have hcard : (pbtcTriFinset f \ {j}).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hj_in),
          hSTrisCard3 f hf, Finset.card_singleton]
      exact Finset.card_pos.mp (by omega)
    · apply hPullGraphConn lk_j
      have hMapLkj : lk_j.map (fun s => s.image ι_S) =
          (lkTris.filter (fun g => decide (ι_S j ∈ g))).map (fun g => g \ {ι_S j}) := by
        have hMemImgIff : ∀ c : Finset (Fin S.n), j ∈ c ↔ ι_S j ∈ c.image ι_S := by
          intro c
          constructor
          · exact Finset.mem_image_of_mem ι_S
          · intro hm
            rcases Finset.mem_image.mp hm with ⟨j', hj', hEq⟩
            exact (hInj_ιS hEq) ▸ hj'
        have hSdiffImg : ∀ c : Finset (Fin S.n),
            (c \ {j}).image ι_S = c.image ι_S \ {ι_S j} := by
          intro c
          ext u
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨j', ⟨hj'c, hj'ne⟩, rfl⟩
            exact ⟨⟨j', hj'c, rfl⟩, fun hEq => hj'ne (hInj_ιS hEq)⟩
          · rintro ⟨⟨j', hj'c, rfl⟩, hne⟩
            exact ⟨j', ⟨hj'c, fun hEq => hne (congrArg ι_S hEq)⟩, rfl⟩
        rw [← hMapLkTris, List.filter_map, List.filter_map]
        dsimp only [lk_j]
        rw [List.map_map, List.map_map, List.map_map]
        have hFiltEq : S.tris.filter (fun f => decide (j ∈ pbtcTriFinset f)) =
            S.tris.filter
              (((fun g => decide (ι_S j ∈ g)) ∘ fun c => c.image ι_S) ∘ pbtcTriFinset) := by
          congr 1; funext f
          simp only [Function.comp_def, decide_eq_decide]
          exact hMemImgIff (pbtcTriFinset f)
        rw [hFiltEq]
        congr 1; funext f
        exact hSdiffImg (pbtcTriFinset f)
      rw [hMapLkj]
      exact (hLkVertLinks (ι_S j) (hMem_ιS j)).1

  have hSphere_S : IsPBTCComb2Sphere S :=
    ⟨⟨hSTrisNe, hSTrisNodup, hSTrisCard3, hSVertCov, hSEdge2, hNoDirClash, hVertLkPre⟩,
      hGlobPre, hSChi2⟩

  have hSlotFwd : ∀ t ∈ K.tets, v ∈ zhTetFinset t →
      ∃ f ∈ S.tris,
        t = (v, ι_S f.1, ι_S f.2.1, ι_S f.2.2) ∨
        t = (ι_S f.1, v, ι_S f.2.2, ι_S f.2.1) ∨
        t = (ι_S f.1, ι_S f.2.1, v, ι_S f.2.2) ∨
        t = (ι_S f.1, ι_S f.2.2, ι_S f.2.1, v) := by
    intro t ht hv_in
    have ht_inc : t ∈ incTets := List.mem_filter.mpr ⟨ht, decide_eq_true hv_in⟩
    let sub : {t' // t' ∈ incTets} := ⟨t, ht_inc⟩
    refine ⟨mkSTri sub, List.mem_map_of_mem (List.mem_attach _ sub), ?_⟩
    obtain ⟨hm1, hm2, hm3⟩ := hMkIota sub
    rw [hm1, hm2, hm3]
    exact (hRawMaster t ht_inc).2.1

  have hSlotRev : ∀ f ∈ S.tris, ∃ t ∈ K.tets,
      zhTetFinset t = insert v ((pbtcTriFinset f).image ι_S) := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨sub, _, rfl⟩
    obtain ⟨ht_tets, hv_dec⟩ := List.mem_filter.mp sub.2
    have hv_in : v ∈ zhTetFinset sub.1 := of_decide_eq_true hv_dec
    refine ⟨sub.1, ht_tets, ?_⟩
    rw [hMkFinset sub]
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hxv : x = v
    · subst hxv; simp [hv_in]
    · simp [hxv]

  
  refine ⟨S, ι_S, hSphere_S, hInj_ιS, hNeV, ?_⟩
  intro β β_inv _hCont_β _hCont_βinv hMaps_β hMaps_βinv hLeft_β hRight_β hPA_cone hPA_tet

  let supNorm3 (x : R3) : ℝ := max (|x 0|) (max (|x 1|) (|x 2|))
  have hSup_nonneg : ∀ x : R3, 0 ≤ supNorm3 x :=
    fun x => le_trans (abs_nonneg (x 0)) (le_max_left _ _)
  have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
    intro x i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hSup_eq_zero_iff : ∀ x : R3, supNorm3 x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h0
      ext i
      have hi : |x i| ≤ 0 := h0 ▸ hCoord_le_sup x i
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    · rintro rfl
      simp [supNorm3]
  have hMem_closedCube_iff : ∀ x : R3, x ∈ closedCube3 1 ↔ supNorm3 x ≤ 1 := by
    intro x
    constructor
    · intro hx
      exact max_le (hx 0) (max_le (hx 1) (hx 2))
    · intro hle i
      exact le_trans (hCoord_le_sup x i) hle
  have hMem_openCube_iff : ∀ x : R3, x ∈ openCube3 1 ↔ supNorm3 x < 1 := by
    intro x
    constructor
    · intro hx
      exact max_lt (hx 0) (max_lt (hx 1) (hx 2))
    · intro hlt i
      exact lt_of_le_of_lt (hCoord_le_sup x i) hlt
  have hMem_bdryCube_iff : ∀ x : R3, x ∈ closedCube3 1 \ openCube3 1 ↔ supNorm3 x = 1 := by
    intro x
    rw [Set.mem_sdiff, hMem_closedCube_iff, hMem_openCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    dsimp only [supNorm3]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
      mul_max_of_nonneg _ _ hc]

  let κ : Fin (S.n + 1) → Fin K.n := Fin.lastCases v ι_S
  let pull_S (w : Fin K.n → ℝ) : Fin S.n → ℝ := fun j => w (ι_S j)
  let ψ_v : R3 → (Fin K.n → ℝ) := fun x => pbtcPushLinear κ (pbtcConeMap β x)
  let φ_v : (Fin K.n → ℝ) → R3 := fun w =>
    if 1 - w v ≤ 0 then 0
    else (1 - w v) • β_inv ((1 - w v)⁻¹ • pull_S w)

  have hPush_last : pbtcPushLinear κ (Pi.single (Fin.last S.n) 1) = Pi.single v 1 := by
    ext k
    simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    have h0 : ∑ i : Fin S.n,
        (Pi.single (Fin.last S.n) (1 : ℝ) : Fin (S.n + 1) → ℝ) (Fin.castSucc i) *
        (Pi.single (κ (Fin.castSucc i)) (1 : ℝ) : Fin K.n → ℝ) k = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), zero_mul]
    rw [h0, zero_add, Pi.single_eq_same, one_mul]
    simp [κ]

  have hPush_lift : ∀ u : Fin S.n → ℝ,
      pbtcPushLinear κ (pbtcLiftZero u) = pbtcPushLinear ι_S u := by
    intro u
    ext k
    simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    have hLast0 : pbtcLiftZero u (Fin.last S.n) = 0 := by simp [pbtcLiftZero]
    rw [hLast0, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : pbtcLiftZero u (Fin.castSucc j) = u j := by
      simp [pbtcLiftZero, j.isLt]
    rw [hj]
    simp [κ]

  have hPsi_eq : ∀ x : R3,
      ψ_v x = if supNorm3 x = 0 then Pi.single v 1
        else (1 - supNorm3 x) • Pi.single v 1 +
          (supNorm3 x) • pbtcPushLinear ι_S (β ((supNorm3 x)⁻¹ • x)) := by
    intro x
    dsimp only [ψ_v, pbtcConeMap, supNorm3]
    split_ifs with hr
    · exact hPush_last
    · rw [map_add, map_smul, map_smul, hPush_last, hPush_lift]

  have hPushS_v : ∀ u : Fin S.n → ℝ, (pbtcPushLinear ι_S u) v = 0 := by
    intro u
    simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero (fun j _ => by rw [Pi.single_eq_of_ne (hNeV j).symm, mul_zero])

  have hPushS_iota : ∀ (u : Fin S.n → ℝ) (j : Fin S.n),
      (pbtcPushLinear ι_S u) (ι_S j) = u j := by
    intro u j
    simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [Pi.single_eq_of_ne (fun h => hj' (hInj_ιS h.symm)), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hPushS_out : ∀ (u : Fin S.n → ℝ) (k : Fin K.n),
      (∀ j : Fin S.n, k ≠ ι_S j) → (pbtcPushLinear ι_S u) k = 0 := by
    intro u k hk
    simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero (fun j _ => by rw [Pi.single_eq_of_ne (hk j), mul_zero])

  obtain ⟨hCont_cone, cells_cone, hPart_cone, hAff_cone⟩ := hPA_cone
  have hCont_pushκ : Continuous (pbtcPushLinear κ) :=
    (pbtcPushLinear κ).continuous_of_finiteDimensional
  have hPA_ψ : IsZHChartPAOn (closedCube3 1) ψ_v := by
    refine ⟨hCont_pushκ.comp_continuousOn hCont_cone, cells_cone, hPart_cone, ?_⟩
    intro H hH
    obtain ⟨A, hEqA⟩ := hAff_cone H hH
    refine ⟨(pbtcPushLinear κ).toAffineMap.comp A, fun x hx => ?_⟩
    change pbtcPushLinear κ (pbtcConeMap β x) = pbtcPushLinear κ (A x)
    rw [hEqA hx]

  have hPhi_apex : φ_v (Pi.single v 1) = 0 := by
    dsimp only [φ_v]
    simp

  have hLeft_ψ : ∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x := by
    intro x hx
    rw [hPsi_eq x]
    by_cases hr0 : supNorm3 x = 0
    · simp only [hr0, ↓reduceIte, hPhi_apex]
      exact ((hSup_eq_zero_iff x).mp hr0).symm
    · simp only [hr0, ↓reduceIte]
      have hr_pos : 0 < supNorm3 x := lt_of_le_of_ne (hSup_nonneg x) (Ne.symm hr0)
      let y : R3 := (supNorm3 x)⁻¹ • x
      have hy_bdry : y ∈ closedCube3 1 \ openCube3 1 := by
        rw [hMem_bdryCube_iff, hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hr_pos)),
          inv_mul_cancel₀ hr0]
      let z : Fin K.n → ℝ := (1 - supNorm3 x) • Pi.single v 1 +
        (supNorm3 x) • pbtcPushLinear ι_S (β y)
      have hzv : z v = 1 - supNorm3 x := by
        simp [z, hPushS_v]
      have h1zv : 1 - z v = supNorm3 x := by linarith
      have hnle : ¬ (supNorm3 x ≤ 0) := not_le.mpr hr_pos
      have hpull : pull_S z = (supNorm3 x) • β y := by
        ext j
        dsimp only [pull_S, z]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (hNeV j),
          mul_zero, zero_add, hPushS_iota]
      change φ_v z = x
      dsimp only [φ_v]
      rw [h1zv]
      simp only [hnle, ↓reduceIte, hpull, inv_smul_smul₀ hr0, hLeft_β y hy_bdry]
      exact smul_inv_smul₀ hr0 x

  have hMaps_ψ : Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) := by
    intro x hx
    have hr_le1 : supNorm3 x ≤ 1 := (hMem_closedCube_iff x).mp hx
    rw [hPsi_eq x]
    by_cases hr0 : supNorm3 x = 0
    · simp only [hr0, ↓reduceIte]
      cases hList : S.tris with
      | nil => exact absurd hList hSTrisNe
      | cons f₀ rest =>
        have hf₀ : f₀ ∈ S.tris := by rw [hList]; exact List.mem_cons_self
        obtain ⟨t₀, ht₀, hEq₀⟩ := hSlotRev f₀ hf₀
        have hv_in₀ : v ∈ zhTetFinset t₀ := by rw [hEq₀]; exact Finset.mem_insert_self _ _
        refine ⟨t₀, ht₀, hv_in₀, ?_, Fintype.sum_pi_single' v (1 : ℝ), ?_⟩
        · intro i
          by_cases h : i = v
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        · intro i hi
          apply Pi.single_eq_of_ne
          rintro rfl
          exact hi hv_in₀
    · simp only [hr0, ↓reduceIte]
      have hr_pos : 0 < supNorm3 x := lt_of_le_of_ne (hSup_nonneg x) (Ne.symm hr0)
      let r := supNorm3 x
      have hy_bdry : r⁻¹ • x ∈ closedCube3 1 \ openCube3 1 := by
        rw [hMem_bdryCube_iff, hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hr_pos)),
          inv_mul_cancel₀ hr0]
      let u := β (r⁻¹ • x)
      obtain ⟨f, hf, hu_carr⟩ : u ∈ S.carrier := hMaps_β hy_bdry
      obtain ⟨t, ht, hTetEq⟩ := hSlotRev f hf
      have hv_in : v ∈ zhTetFinset t := by rw [hTetEq]; exact Finset.mem_insert_self _ _
      refine ⟨t, ht, hv_in, ?_, ?_, ?_⟩
      · intro k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg (le_of_lt hr_pos) ?_)
        · by_cases hk : k = v
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
        · simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_nonneg (fun j _ => mul_nonneg (hu_carr.1 j) ?_)
          by_cases hk : k = ι_S j
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Fintype.sum_pi_single' v (1 : ℝ), mul_one]
        have hSumPush : ∑ k : Fin K.n, (pbtcPushLinear ι_S u) k = 1 := by
          simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, Fintype.sum_pi_single' _ (1 : ℝ), mul_one]
          exact hu_carr.2.1
        rw [hSumPush, mul_one]
        ring
      · intro k hk
        rw [hTetEq, Finset.mem_insert, not_or] at hk
        obtain ⟨hkv, hk_img⟩ := hk
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hkv,
          mul_zero, zero_add]
        have hPush0 : (pbtcPushLinear ι_S u) k = 0 := by
          simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          by_cases hjf : j ∈ pbtcTriFinset f
          · have hne : k ≠ ι_S j := fun hEq =>
              hk_img (hEq ▸ Finset.mem_image_of_mem ι_S hjf)
            rw [Pi.single_eq_of_ne hne, mul_zero]
          · rw [hu_carr.2.2 j hjf, zero_mul]
        rw [hPush0, mul_zero]

  have hSurj_ψ : ∀ w ∈ K.closedStar v, ∃ x ∈ closedCube3 1, ψ_v x = w := by
    intro w ⟨t, ht, hv_in, hwt⟩
    obtain ⟨f, hf, hCases⟩ := hSlotFwd t ht hv_in
    have hTetEq : zhTetFinset t = insert v ((pbtcTriFinset f).image ι_S) := by
      rcases hCases with rfl | rfl | rfl | rfl <;> {
        ext k
        simp only [zhTetFinset, pbtcTriFinset, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton]
        try tauto
      }
    have hwv_nonneg : 0 ≤ w v := hwt.1 v
    have hwv_le1 : w v ≤ 1 := by
      rw [← hwt.2.1]
      exact Finset.single_le_sum (fun i _ => hwt.1 i) (Finset.mem_univ v)
    let s := 1 - w v
    by_cases hs0 : s = 0
    · have hwv1 : w v = 1 := by linarith
      have h0_sup : supNorm3 0 = 0 := (hSup_eq_zero_iff 0).mpr rfl
      refine ⟨0, (hMem_closedCube_iff 0).mpr (by rw [h0_sup]; norm_num), ?_⟩
      rw [hPsi_eq 0]
      simp only [h0_sup, ↓reduceIte]
      ext k
      by_cases hkv : k = v
      · subst hkv; simp [hwv1]
      · rw [Pi.single_eq_of_ne hkv]
        have hSumErase : w v + ∑ i ∈ Finset.univ.erase v, w i = 1 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          exact hwt.2.1
        have hRest0 : ∑ i ∈ Finset.univ.erase v, w i = 0 := by linarith
        have hk_mem : k ∈ Finset.univ.erase v :=
          Finset.mem_erase.mpr ⟨hkv, Finset.mem_univ k⟩
        have hk_le0 : w k ≤ 0 := by
          rw [← hRest0]
          exact Finset.single_le_sum (fun i _ => hwt.1 i) hk_mem
        exact (le_antisymm hk_le0 (hwt.1 k)).symm
    · have hs_pos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
      have hs_le1 : s ≤ 1 := by linarith
      let u : Fin S.n → ℝ := s⁻¹ • pull_S w
      have hu_f : u ∈ zhSimplexCarrier S.n (pbtcTriFinset f) := by
        refine ⟨fun j => mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) (hwt.1 (ι_S j)), ?_, ?_⟩
        · have hSubSupport : ∀ k : Fin K.n,
              k ∉ insert v (Finset.univ.image ι_S) → w k = 0 := by
            intro k hk
            apply hwt.2.2 k
            rw [hTetEq]
            intro hk_in
            apply hk
            rcases Finset.mem_insert.mp hk_in with rfl | hk_im
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_image.mp hk_im with ⟨j, _, rfl⟩
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          have hSumSplit : ∑ k : Fin K.n, w k = w v + ∑ j : Fin S.n, w (ι_S j) := by
            calc ∑ k : Fin K.n, w k
                = ∑ k ∈ insert v (Finset.univ.image ι_S), w k := by
                    symm
                    exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hSubSupport k hk)
              _ = w v + ∑ k ∈ Finset.univ.image ι_S, w k := by
                    refine Finset.sum_insert ?_
                    intro hv_im
                    rcases Finset.mem_image.mp hv_im with ⟨j, _, hj⟩
                    exact hNeV j hj
              _ = w v + ∑ j : Fin S.n, w (ι_S j) := by
                    rw [Finset.sum_image (fun j₁ _ j₂ _ h => hInj_ιS h)]
          have hSumPull : ∑ j : Fin S.n, w (ι_S j) = s := by
            have := hwt.2.1
            linarith
          dsimp only [u, pull_S]
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hSumPull,
            inv_mul_cancel₀ hs0]
        · intro j hjf
          have hnot_tet : ι_S j ∉ zhTetFinset t := by
            rw [hTetEq, Finset.mem_insert, not_or]
            refine ⟨hNeV j, fun him => ?_⟩
            rcases Finset.mem_image.mp him with ⟨j', hj', hEq⟩
            exact hjf ((hInj_ιS hEq) ▸ hj')
          dsimp only [u, pull_S]
          simp only [Pi.smul_apply, smul_eq_mul, hwt.2.2 (ι_S j) hnot_tet, mul_zero]
      have hu_carr : u ∈ S.carrier := ⟨f, hf, hu_f⟩
      let y : R3 := β_inv u
      have hy_bdry : y ∈ closedCube3 1 \ openCube3 1 := hMaps_βinv hu_carr
      have hy_sup1 : supNorm3 y = 1 := (hMem_bdryCube_iff y).mp hy_bdry
      let x : R3 := s • y
      have hx_sup : supNorm3 x = s := by
        dsimp only [x]
        rw [hSup_smul s y (le_of_lt hs_pos), hy_sup1, mul_one]
      have hx_cube : x ∈ closedCube3 1 := (hMem_closedCube_iff x).mpr (hx_sup ▸ hs_le1)
      refine ⟨x, hx_cube, ?_⟩
      rw [hPsi_eq x, hx_sup]
      simp only [hs0, ↓reduceIte]
      have hsinv_x : s⁻¹ • x = y := inv_smul_smul₀ hs0 y
      rw [hsinv_x, hRight_β u hu_carr]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hkv : k = v
      · subst hkv
        rw [Pi.single_eq_same, hPushS_v, mul_one, mul_zero, add_zero]
        dsimp only [s]; ring
      · rw [Pi.single_eq_of_ne hkv, mul_zero, zero_add]
        by_cases hkr : ∃ j : Fin S.n, k = ι_S j
        · rcases hkr with ⟨j, rfl⟩
          rw [hPushS_iota]
          dsimp only [u, pull_S]
          simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hs0]
        · have hkr' : ∀ j : Fin S.n, k ≠ ι_S j := fun j hj => hkr ⟨j, hj⟩
          rw [hPushS_out u k hkr', mul_zero]
          symm
          apply hwt.2.2 k
          rw [hTetEq, Finset.mem_insert, not_or]
          exact ⟨hkv, fun him => by
            rcases Finset.mem_image.mp him with ⟨j, _, hEq⟩
            exact hkr' j hEq.symm⟩

  have hMaps_φ : Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hSurj_ψ w hw
    rwa [hLeft_ψ x hx]

  have hRight_ψ : ∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hSurj_ψ w hw
    rw [hLeft_ψ x hx]

  have hBdry_φ : φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1 := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw_star, hwv0⟩, rfl⟩
      obtain ⟨x₀, hx₀, rfl⟩ := hSurj_ψ w hw_star
      rw [hLeft_ψ x₀ hx₀, hMem_bdryCube_iff]
      rw [hPsi_eq x₀] at hwv0
      by_cases hr0 : supNorm3 x₀ = 0
      · simp only [hr0, ↓reduceIte, Pi.single_eq_same, one_ne_zero] at hwv0
      · simp only [hr0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, hPushS_v, mul_one, mul_zero, add_zero] at hwv0
        linarith
    · intro hx_bdry
      have hx_cube : x ∈ closedCube3 1 := hx_bdry.1
      have hx_sup1 : supNorm3 x = 1 := (hMem_bdryCube_iff x).mp hx_bdry
      refine ⟨ψ_v x, ⟨hMaps_ψ hx_cube, ?_⟩, hLeft_ψ x hx_cube⟩
      rw [hPsi_eq x, hx_sup1]
      simp [hPushS_v]

  have hCont_φ : ContinuousOn φ_v (K.closedStar v) := by
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hClosedCube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompactCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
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
      have := hsq 0; have := hsq 1; have := hsq 2; have := norm_nonneg x
      nlinarith
    have : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp hCompactCube1
    let e_star : ↥(closedCube3 1) ≃ ↥(K.closedStar v) :=
      { toFun := fun x => ⟨ψ_v x.1, hMaps_ψ x.2⟩
        invFun := fun w => ⟨φ_v w.1, hMaps_φ w.2⟩
        left_inv := fun x => Subtype.ext (hLeft_ψ x.1 x.2)
        right_inv := fun w => Subtype.ext (hRight_ψ w.1 w.2) }
    have hCont_estar : Continuous ⇑e_star :=
      (continuousOn_iff_continuous_domRestrict.mp hPA_ψ.1).subtype_mk (fun x => hMaps_ψ x.2)
    have hCont_estar_symm : Continuous ⇑e_star.symm :=
      hCont_estar.continuous_symm_of_equiv_compact_to_t2
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hCont_estar_symm

  
  have hPA_slot0 : ∀ f ∈ S.tris,
      IsPiecewiseAffineMapOn stdTetSet3
        (φ_v ∘ zhStdTetEmbed K.n (v, ι_S f.1, ι_S f.2.1, ι_S f.2.2)) := by
    intro f hf
    let G_f : R3 → R3 := fun u =>
      if u 0 + u 1 + u 2 = 0 then (0 : R3)
      else (u 0 + u 1 + u 2) • β_inv (
        ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
        ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
        ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1)
    have hEqOn : Set.EqOn (φ_v ∘ zhStdTetEmbed K.n (v, ι_S f.1, ι_S f.2.1, ι_S f.2.2))
        G_f stdTetSet3 := by
      intro u hu
      obtain ⟨hu0, hu1, hu2, _⟩ := hu
      let w := zhStdTetEmbed K.n (v, ι_S f.1, ι_S f.2.1, ι_S f.2.2) u
      have hw_v : w v = 1 - u 0 - u 1 - u 2 := by
        dsimp only [w, zhStdTetEmbed, zhTetBaryComb]
        simp [Pi.single_eq_of_ne (hNeV f.1).symm, Pi.single_eq_of_ne (hNeV f.2.1).symm,
          Pi.single_eq_of_ne (hNeV f.2.2).symm]
      have h1wv : 1 - w v = u 0 + u 1 + u 2 := by linarith
      have hpull_w : pull_S w =
          u 0 • Pi.single f.1 1 + u 1 • Pi.single f.2.1 1 + u 2 • Pi.single f.2.2 1 := by
        ext j
        dsimp only [pull_S, w, zhStdTetEmbed, zhTetBaryComb]
        have hSing : ∀ c : Fin S.n,
            (Pi.single (ι_S c) (1 : ℝ) : Fin K.n → ℝ) (ι_S j) =
              (Pi.single c (1 : ℝ) : Fin S.n → ℝ) j := by
          intro c
          by_cases h : j = c
          · subst h; simp
          · rw [Pi.single_eq_of_ne (fun heq => h (hInj_ιS heq)), Pi.single_eq_of_ne h]
        simp [Pi.single_eq_of_ne (hNeV j), hSing]
      change φ_v w = G_f u
      dsimp only [φ_v, G_f]
      rw [h1wv]
      by_cases hsum0 : u 0 + u 1 + u 2 = 0
      · simp [hsum0]
      · have hnle : ¬ (u 0 + u 1 + u 2 ≤ 0) := by
          intro hle
          exact hsum0 (le_antisymm hle (by linarith))
        simp only [hnle, hsum0, ↓reduceIte, hpull_w, smul_add, smul_smul]
    obtain ⟨hContG, cellsG, hPartG, hAffG⟩ := hPA_tet f hf
    refine ⟨hContG.congr hEqOn, cellsG, hPartG, ?_⟩
    intro H hH
    obtain ⟨A, hEqA⟩ := hAffG H hH
    refine ⟨A, fun u hu => ?_⟩
    have hu_tet : u ∈ stdTetSet3 := by
      rw [hPartG.2.2]
      exact ⟨H, hH, hu⟩
    rw [hEqOn hu_tet]
    exact hEqA hu

  have hPA_pullback : ∀ (G : R3 → R3) (M M_inv : R3 →ᵃ[ℝ] R3),
      IsPiecewiseAffineMapOn stdTetSet3 G →
      (∀ u : R3, M_inv (M u) = u) →
      (∀ u' : R3, M (M_inv u') = u') →
      Set.MapsTo M stdTetSet3 stdTetSet3 →
      Set.MapsTo M_inv stdTetSet3 stdTetSet3 →
      IsPiecewiseAffineMapOn stdTetSet3 (G ∘ M) := by
    intro G M M_inv ⟨hContG, cells, ⟨hIntNe, hDisj, hUnion⟩, hAffG⟩
      hLeftM hRightM hMapsM hMapsMinv
    let e_Minv : R3 ≃ₜ R3 :=
      { toFun := M_inv
        invFun := M
        left_inv := hRightM
        right_inv := hLeftM
        continuous_toFun := M_inv.continuous_of_finiteDimensional
        continuous_invFun := M.continuous_of_finiteDimensional }
    let mapCell (H : PolyCell3) : PolyCell3 := H.map (pullbackPlane3 M)
    have hPlaneIff : ∀ (p : R3 × ℝ) (u : R3),
        inner ℝ (pullbackPlane3 M p).1 u ≤ (pullbackPlane3 M p).2 ↔
          inner ℝ p.1 (M u) ≤ p.2 := by
      intro p u
      dsimp only [pullbackPlane3]
      rw [LinearMap.adjoint_inner_left]
      have hLin : M.linear u = M u - M 0 := by
        have h := M.linear_apply_vsub u 0
        simpa [vsub_eq_sub] using h
      rw [hLin, inner_sub_right]
      exact sub_le_sub_iff_right (inner ℝ p.1 (M 0))
    have hCellPre : ∀ (H : PolyCell3) (u : R3),
        u ∈ polyCellSet (mapCell H) ↔ M u ∈ polyCellSet H := by
      intro H u
      simp only [mapCell, polyCellSet, Set.mem_ofPred, List.mem_map]
      constructor
      · intro h p hp
        exact (hPlaneIff p u).mp (h (pullbackPlane3 M p) ⟨p, hp, rfl⟩)
      · rintro h _ ⟨p, hp, rfl⟩
        exact (hPlaneIff p u).mpr (h p hp)
    have hCellImg : ∀ H : PolyCell3, polyCellSet (mapCell H) = e_Minv '' polyCellSet H := by
      intro H
      ext u
      rw [hCellPre]
      constructor
      · intro hMu
        exact ⟨M u, hMu, hLeftM u⟩
      · rintro ⟨y, hy, rfl⟩
        change M (M_inv y) ∈ polyCellSet H
        rwa [hRightM y]
    refine ⟨hContG.comp M.continuous_of_finiteDimensional.continuousOn hMapsM,
      cells.map mapCell, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rw [hCellImg H, ← e_Minv.image_interior]
      exact (hIntNe H hH).image _
    · intro i j hij
      have hi : i.val < cells.length := by simpa using i.isLt
      have hj : j.val < cells.length := by simpa using j.isLt
      have hij' : (⟨i.val, hi⟩ : Fin cells.length) ≠ ⟨j.val, hj⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      have hget_i : (cells.map mapCell)[i] = mapCell (cells[i.val]'hi) := by simp
      have hget_j : (cells.map mapCell)[j] = mapCell (cells[j.val]'hj) := by simp
      rw [hget_i, hget_j, hCellImg, hCellImg, ← e_Minv.image_interior, ← e_Minv.image_interior]
      exact Set.disjoint_image_of_injective e_Minv.injective (hDisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij')
    · ext u
      simp only [Set.mem_ofPred, List.mem_map]
      constructor
      · intro hu
        have hMu : M u ∈ stdTetSet3 := hMapsM hu
        rw [hUnion] at hMu
        rcases hMu with ⟨H, hH, hMuH⟩
        exact ⟨mapCell H, ⟨H, hH, rfl⟩, (hCellPre H u).mpr hMuH⟩
      · rintro ⟨_, ⟨H, hH, rfl⟩, huH'⟩
        have hMuH : M u ∈ polyCellSet H := (hCellPre H u).mp huH'
        have hMu : M u ∈ stdTetSet3 := by rw [hUnion]; exact ⟨H, hH, hMuH⟩
        have := hMapsMinv hMu
        rwa [hLeftM u] at this
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      obtain ⟨A, hEqA⟩ := hAffG H hH
      refine ⟨A.comp M, fun u hu => ?_⟩
      exact hEqA ((hCellPre H u).mp hu)

  let mkAff3 (a00 a01 a02 b0 a10 a11 a12 b1 a20 a21 a22 b2 : ℝ) : R3 →ᵃ[ℝ] R3 :=
    ({ toFun := fun u => BraidClosure.mkR3
         (a00 * u 0 + a01 * u 1 + a02 * u 2)
         (a10 * u 0 + a11 * u 1 + a12 * u 2)
         (a20 * u 0 + a21 * u 1 + a22 * u 2)
       map_add' := fun u w => by
         ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply] <;> ring
       map_smul' := fun r u => by
         ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring
     } : R3 →ₗ[ℝ] R3).toAffineMap +
    AffineMap.const ℝ R3 (BraidClosure.mkR3 b0 b1 b2)

  have hMkAff3Eval : ∀ (a00 a01 a02 b0 a10 a11 a12 b1 a20 a21 a22 b2 : ℝ) (u : R3),
      (mkAff3 a00 a01 a02 b0 a10 a11 a12 b1 a20 a21 a22 b2 u) 0 =
        a00 * u 0 + a01 * u 1 + a02 * u 2 + b0 ∧
      (mkAff3 a00 a01 a02 b0 a10 a11 a12 b1 a20 a21 a22 b2 u) 1 =
        a10 * u 0 + a11 * u 1 + a12 * u 2 + b1 ∧
      (mkAff3 a00 a01 a02 b0 a10 a11 a12 b1 a20 a21 a22 b2 u) 2 =
        a20 * u 0 + a21 * u 1 + a22 * u 2 + b2 := by
    intro a00 a01 a02 b0 a10 a11 a12 b1 a20 a21 a22 b2 u
    refine ⟨?_, ?_, ?_⟩ <;> rfl

  have hPA_all_slots : ∀ t ∈ K.tets, v ∈ zhTetFinset t →
      IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t) := by
    intro t ht hv_in
    obtain ⟨f, hf, hCases⟩ := hSlotFwd t ht hv_in
    have hSlot0 := hPA_slot0 f hf
    let t_std := (v, ι_S f.1, ι_S f.2.1, ι_S f.2.2)
    rcases hCases with rfl | rfl | rfl | rfl
    · exact hSlot0
    · 
      let M₁ := mkAff3 (-1) (-1) (-1) 1  0 0 1 0  0 1 0 0
      have hM₁ : ∀ u : R3, (M₁ u) 0 = 1 - u 0 - u 1 - u 2 ∧ (M₁ u) 1 = u 2 ∧ (M₁ u) 2 = u 1 := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hMkAff3Eval (-1) (-1) (-1) 1 0 0 1 0 0 1 0 0 u
        exact ⟨by linarith, by linarith, by linarith⟩
      have hInv₁ : ∀ u : R3, M₁ (M₁ u) = u := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hM₁ u
        obtain ⟨g0, g1, g2⟩ := hM₁ (M₁ u)
        ext i; fin_cases i <;> dsimp <;> linarith
      have hMaps₁ : Set.MapsTo M₁ stdTetSet3 stdTetSet3 := by
        intro u ⟨hu0, hu1, hu2, hsum⟩
        obtain ⟨h0, h1, h2⟩ := hM₁ u
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hComp₁ : φ_v ∘ zhStdTetEmbed K.n (ι_S f.1, v, ι_S f.2.2, ι_S f.2.1) =
          (φ_v ∘ zhStdTetEmbed K.n t_std) ∘ M₁ := by
        funext u
        obtain ⟨h0, h1, h2⟩ := hM₁ u
        have hEmb : zhStdTetEmbed K.n (ι_S f.1, v, ι_S f.2.2, ι_S f.2.1) u =
            zhStdTetEmbed K.n t_std (M₁ u) := by
          ext k
          simp only [zhStdTetEmbed, zhTetBaryComb, t_std, Fin.isValue, Matrix.cons_val,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2]
          ring
        exact congrArg φ_v hEmb
      rw [hComp₁]
      exact hPA_pullback _ M₁ M₁ hSlot0 hInv₁ hInv₁ hMaps₁ hMaps₁
    · 
      let M₂ := mkAff3 (-1) (-1) (-1) 1  1 0 0 0  0 0 1 0
      let M₂_inv := mkAff3 0 1 0 0  (-1) (-1) (-1) 1  0 0 1 0
      have hM₂ : ∀ u : R3, (M₂ u) 0 = 1 - u 0 - u 1 - u 2 ∧ (M₂ u) 1 = u 0 ∧ (M₂ u) 2 = u 2 := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hMkAff3Eval (-1) (-1) (-1) 1 1 0 0 0 0 0 1 0 u
        exact ⟨by linarith, by linarith, by linarith⟩
      have hM₂_inv : ∀ u : R3,
          (M₂_inv u) 0 = u 1 ∧ (M₂_inv u) 1 = 1 - u 0 - u 1 - u 2 ∧ (M₂_inv u) 2 = u 2 := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hMkAff3Eval 0 1 0 0 (-1) (-1) (-1) 1 0 0 1 0 u
        exact ⟨by linarith, by linarith, by linarith⟩
      have hL₂ : ∀ u : R3, M₂_inv (M₂ u) = u := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hM₂ u
        obtain ⟨g0, g1, g2⟩ := hM₂_inv (M₂ u)
        ext i; fin_cases i <;> dsimp <;> linarith
      have hR₂ : ∀ u : R3, M₂ (M₂_inv u) = u := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hM₂_inv u
        obtain ⟨g0, g1, g2⟩ := hM₂ (M₂_inv u)
        ext i; fin_cases i <;> dsimp <;> linarith
      have hMaps₂ : Set.MapsTo M₂ stdTetSet3 stdTetSet3 := by
        intro u ⟨hu0, hu1, hu2, hsum⟩
        obtain ⟨h0, h1, h2⟩ := hM₂ u
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hMaps₂_inv : Set.MapsTo M₂_inv stdTetSet3 stdTetSet3 := by
        intro u ⟨hu0, hu1, hu2, hsum⟩
        obtain ⟨h0, h1, h2⟩ := hM₂_inv u
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hComp₂ : φ_v ∘ zhStdTetEmbed K.n (ι_S f.1, ι_S f.2.1, v, ι_S f.2.2) =
          (φ_v ∘ zhStdTetEmbed K.n t_std) ∘ M₂ := by
        funext u
        obtain ⟨h0, h1, h2⟩ := hM₂ u
        have hEmb : zhStdTetEmbed K.n (ι_S f.1, ι_S f.2.1, v, ι_S f.2.2) u =
            zhStdTetEmbed K.n t_std (M₂ u) := by
          ext k
          simp only [zhStdTetEmbed, zhTetBaryComb, t_std, Fin.isValue, Matrix.cons_val,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2]
          ring
        exact congrArg φ_v hEmb
      rw [hComp₂]
      exact hPA_pullback _ M₂ M₂_inv hSlot0 hL₂ hR₂ hMaps₂ hMaps₂_inv
    · 
      let M₃ := mkAff3 (-1) (-1) (-1) 1  0 1 0 0  1 0 0 0
      let M₃_inv := mkAff3 0 0 1 0  0 1 0 0  (-1) (-1) (-1) 1
      have hM₃ : ∀ u : R3, (M₃ u) 0 = 1 - u 0 - u 1 - u 2 ∧ (M₃ u) 1 = u 1 ∧ (M₃ u) 2 = u 0 := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hMkAff3Eval (-1) (-1) (-1) 1 0 1 0 0 1 0 0 0 u
        exact ⟨by linarith, by linarith, by linarith⟩
      have hM₃_inv : ∀ u : R3,
          (M₃_inv u) 0 = u 2 ∧ (M₃_inv u) 1 = u 1 ∧ (M₃_inv u) 2 = 1 - u 0 - u 1 - u 2 := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hMkAff3Eval 0 0 1 0 0 1 0 0 (-1) (-1) (-1) 1 u
        exact ⟨by linarith, by linarith, by linarith⟩
      have hL₃ : ∀ u : R3, M₃_inv (M₃ u) = u := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hM₃ u
        obtain ⟨g0, g1, g2⟩ := hM₃_inv (M₃ u)
        ext i; fin_cases i <;> dsimp <;> linarith
      have hR₃ : ∀ u : R3, M₃ (M₃_inv u) = u := by
        intro u
        obtain ⟨h0, h1, h2⟩ := hM₃_inv u
        obtain ⟨g0, g1, g2⟩ := hM₃ (M₃_inv u)
        ext i; fin_cases i <;> dsimp <;> linarith
      have hMaps₃ : Set.MapsTo M₃ stdTetSet3 stdTetSet3 := by
        intro u ⟨hu0, hu1, hu2, hsum⟩
        obtain ⟨h0, h1, h2⟩ := hM₃ u
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hMaps₃_inv : Set.MapsTo M₃_inv stdTetSet3 stdTetSet3 := by
        intro u ⟨hu0, hu1, hu2, hsum⟩
        obtain ⟨h0, h1, h2⟩ := hM₃_inv u
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hComp₃ : φ_v ∘ zhStdTetEmbed K.n (ι_S f.1, ι_S f.2.2, ι_S f.2.1, v) =
          (φ_v ∘ zhStdTetEmbed K.n t_std) ∘ M₃ := by
        funext u
        obtain ⟨h0, h1, h2⟩ := hM₃ u
        have hEmb : zhStdTetEmbed K.n (ι_S f.1, ι_S f.2.2, ι_S f.2.1, v) u =
            zhStdTetEmbed K.n t_std (M₃ u) := by
          ext k
          simp only [zhStdTetEmbed, zhTetBaryComb, t_std, Fin.isValue, Matrix.cons_val,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2]
          ring
        exact congrArg φ_v hEmb
      rw [hComp₃]
      exact hPA_pullback _ M₃ M₃_inv hSlot0 hL₃ hR₃ hMaps₃ hMaps₃_inv

  exact ⟨φ_v, ψ_v, hCont_φ, hPA_ψ, hPA_all_slots, hMaps_φ, hMaps_ψ, hRight_ψ, hLeft_ψ,
    hPhi_apex, hBdry_φ⟩


theorem comb_disk2_exists_bdry_cycle_walk : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
    IsCombDisk2 N tris →
    ∃ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc :=
by
  intro N tris hDisk
  rcases hDisk with ⟨_hNe, _hNodup, _hCard3, _hMult, hLk, _hConn, hB_ne, hB_conn, _hEuler⟩
  have hGetEq : ∀ {α : Type} (l : List α) (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    rintro α l i _ hi _ rfl
    rfl
  let B : Finset (Finset (Fin N)) := surf2BdryEdges N tris
  have hB_edge : ∀ {e : Finset (Fin N)}, e ∈ B →
      e.card = 2 ∧ (∃ f ∈ tris, e ⊆ f) ∧ (tris.filter (fun f => decide (e ⊆ f))).length = 1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_edges, hlen1⟩
    rcases Finset.mem_filter.mp he_edges with ⟨_, hcard2, hf⟩
    exact ⟨hcard2, hf, hlen1⟩
  have hSelf_not_B : ∀ v : Fin N, ({v, v} : Finset (Fin N)) ∉ B := by
    intro v hv
    have hcard2 : ({v, v} : Finset (Fin N)).card = 2 := (hB_edge hv).1
    rw [Finset.pair_eq_singleton, Finset.card_singleton] at hcard2
    omega
  have hB_vert_surf : ∀ {v : Fin N}, (∃ e ∈ B, v ∈ e) → v ∈ surf2Verts N tris := by
    rintro v ⟨e, heB, hve⟩
    obtain ⟨_, ⟨f, hf, hef⟩, _⟩ := hB_edge heB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hef hve⟩
  let nbrs : Fin N → Finset (Fin N) :=
    fun v => Finset.univ.filter (fun u : Fin N => ({v, u} : Finset (Fin N)) ∈ B)
  have hNbr_ne : ∀ {v u : Fin N}, u ∈ nbrs v → u ≠ v := by
    intro v u hu hEq
    subst hEq
    exact hSelf_not_B u (Finset.mem_filter.mp hu).2
  have hNbrCard2 : ∀ v : Fin N, (∃ e ∈ B, v ∈ e) → (nbrs v).card = 2 := by
    intro v hv_B
    have hv_surf : v ∈ surf2Verts N tris := hB_vert_surf hv_B
    let lkEdges : List (Finset (Fin N)) :=
      (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts : Finset (Fin N) :=
      Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges, u ∈ s)
    have hCardLk : (lkVerts.filter (fun u =>
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 :=
      ((hLk v hv_surf).2.1 hv_B).1
    have hSetEq : nbrs v = lkVerts.filter (fun u =>
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) := by
      apply Finset.ext_iff.mpr
      intro u
      by_cases huv : u = v
      · subst huv
        constructor
        · intro hu
          exact False.elim (hSelf_not_B u (Finset.mem_filter.mp hu).2)
        · intro hu
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨_, s, hs, hus⟩
          rcases List.mem_map.mp hs with ⟨f, _, rfl⟩
          exact False.elim ((Finset.mem_sdiff.mp hus).2 (Finset.mem_singleton_self u))
      · have hLenEq : (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
          dsimp only [lkEdges]
          rw [List.filter_map, List.length_map, List.filter_filter]
          congr 1
          apply List.filter_congr
          intro f _
          apply Bool.eq_iff_iff.mpr
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
            Finset.singleton_subset_iff]
          exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, huv⟩, h.1⟩⟩
        have hVertIff : u ∈ lkVerts ↔ ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris := by
          constructor
          · intro hu
            rcases Finset.mem_filter.mp hu with ⟨_, s, hs, hus⟩
            rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
            rcases List.mem_filter.mp hf_filt with ⟨hf, hvf_dec⟩
            have hvf : v ∈ f := of_decide_eq_true hvf_dec
            have huf : u ∈ f := (Finset.mem_sdiff.mp hus).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (Ne.symm huv), f, hf, ?_⟩
            exact Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr huf⟩
          · intro he
            rcases Finset.mem_filter.mp he with ⟨_, _, f, hf, hvuf⟩
            rcases Finset.insert_subset_iff.mp hvuf with ⟨hvf, huf_sing⟩
            have huf : u ∈ f := Finset.singleton_subset_iff.mp huf_sing
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, ?_, ?_⟩
            · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩, rfl⟩
            · exact Finset.mem_sdiff.mpr ⟨huf, fun h => huv (Finset.mem_singleton.mp h)⟩
        simp only [nbrs, B, surf2BdryEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hVertIff, hLenEq]
    rw [hSetEq]
    exact hCardLk
  let IsSimpleWalk : List (Fin N) → Prop := fun W =>
    2 ≤ W.length ∧
    W.Nodup ∧
    ∀ (k : ℕ) (hk : k + 1 < W.length),
      ({W[k]'(Nat.lt_of_succ_lt hk), W[k + 1]'hk} : Finset (Fin N)) ∈ B
  have hWalkLenLe : ∀ {W : List (Fin N)}, IsSimpleWalk W → W.length ≤ N := by
    intro W hW
    simpa only [Fintype.card_fin] using hW.2.1.length_le_card
  obtain ⟨e₀, he₀⟩ := hB_ne
  obtain ⟨u₀, u₁, hu₀₁_ne, rfl⟩ := Finset.card_eq_two.mp (hB_edge he₀).1
  let W₀ : List (Fin N) := [u₀, u₁]
  have hW₀ : IsSimpleWalk W₀ := by
    refine ⟨by simp [W₀], ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by simp [hu₀₁_ne], List.nodup_singleton u₁⟩
    · intro k hk
      have hk0 : k = 0 := by simp [W₀] at hk; omega
      subst hk0
      exact he₀
  have hExtend : ∀ (fuel : ℕ) (W : List (Fin N)),
      IsSimpleWalk W → N - W.length = fuel →
      ∃ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc := by
    intro fuel
    refine Nat.strongRecOn fuel (fun fuel ih W hW hFuel => ?_)
    rcases hW with ⟨hLen2, hNodupW, hEdgesW⟩
    let L : ℕ := W.length
    have hL2 : 2 ≤ L := hLen2
    let prev : Fin N := W[L - 2]'(by omega)
    let cur : Fin N := W[L - 1]'(by omega)
    have hEdgePrevCur : ({prev, cur} : Finset (Fin N)) ∈ B := by
      have hRaw := hEdgesW (L - 2) (by omega)
      have hIdx : W[(L - 2) + 1]'(by omega) = cur :=
        hGetEq W ((L - 2) + 1) (L - 1) (by omega) (by omega) (by omega)
      rwa [hIdx] at hRaw
    have hEdgeCurPrev : ({cur, prev} : Finset (Fin N)) ∈ B := by
      rwa [Finset.pair_comm]
    have hPrevMem : prev ∈ nbrs cur :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hEdgeCurPrev⟩
    have hCurB : ∃ e ∈ B, cur ∈ e :=
      ⟨{cur, prev}, hEdgeCurPrev, Finset.mem_insert_self cur {prev}⟩
    obtain ⟨a, b, hab_ne, hNbrCurEq⟩ := Finset.card_eq_two.mp (hNbrCard2 cur hCurB)
    have hPrevAB : prev = a ∨ prev = b := by
      have hMem : prev ∈ ({a, b} : Finset (Fin N)) := hNbrCurEq ▸ hPrevMem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hMem
    let nxt : Fin N := if prev = a then b else a
    have hNxtMem : nxt ∈ nbrs cur := by
      rw [hNbrCurEq]
      dsimp only [nxt]
      split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      · exact Finset.mem_insert_self a {b}
    have hEdgeCurNxt : ({cur, nxt} : Finset (Fin N)) ∈ B :=
      (Finset.mem_filter.mp hNxtMem).2
    have hNxtNeCur : nxt ≠ cur := hNbr_ne hNxtMem
    have hNxtNePrev : nxt ≠ prev := by
      dsimp only [nxt]
      split_ifs with hpa
      · rw [hpa]; exact hab_ne.symm
      · rcases hPrevAB with h1 | h2
        · exact False.elim (hpa h1)
        · rw [h2]; exact hab_ne
    by_cases hNxtInW : nxt ∈ W
    · let r : ℕ := W.idxOf nxt
      have hr_lt : r < L := List.idxOf_lt_length_of_mem hNxtInW
      have hWr : W[r]'hr_lt = nxt := List.getElem_idxOf hr_lt
      have hr_ne1 : r ≠ L - 1 := by
        intro hr1
        have hEq : W[r]'hr_lt = cur := hGetEq W r (L - 1) hr_lt (by omega) hr1
        exact hNxtNeCur (hWr.symm.trans hEq)
      have hr_ne2 : r ≠ L - 2 := by
        intro hr2
        have hEq : W[r]'hr_lt = prev := hGetEq W r (L - 2) hr_lt (by omega) hr2
        exact hNxtNePrev (hWr.symm.trans hEq)
      have hr3 : r + 3 ≤ L := by omega
      let cyc : List (Fin N) := W.drop r
      let m : ℕ := cyc.length
      have hm_eq : m = L - r := by simp [m, cyc, L]
      have hm3 : 3 ≤ cyc.length := by change 3 ≤ m; omega
      have hm_pos : 0 < cyc.length := by omega
      have hCycNodup : cyc.Nodup := hNodupW.sublist (List.drop_sublist r W)
      have hCycEdges : ∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ B := by
        intro k
        have hk_lt_m : k.val < m := k.isLt
        have hck : cyc[k.val]'k.isLt = W[r + k.val]'(by omega) := by
          simp only [cyc, List.getElem_drop]
        by_cases hk1 : k.val + 1 < cyc.length
        · have hmod : (k.val + 1) % cyc.length = k.val + 1 := Nat.mod_eq_of_lt hk1
          have hck1 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              W[(r + k.val) + 1]'(by omega) := by
            rw [hGetEq cyc ((k.val + 1) % cyc.length) (k.val + 1) _ hk1 hmod]
            simp only [cyc, List.getElem_drop]
            exact hGetEq W (r + (k.val + 1)) ((r + k.val) + 1) (by omega) (by omega) (by omega)
          rw [hck, hck1]
          exact hEdgesW (r + k.val) (by omega)
        · have hk_eq : k.val + 1 = cyc.length := by omega
          have hmod : (k.val + 1) % cyc.length = 0 := by rw [hk_eq, Nat.mod_self]
          have hck_cur : cyc[k.val]'k.isLt = cur := by
            rw [hck]
            exact hGetEq W (r + k.val) (L - 1) (by omega) (by omega) (by omega)
          have hck1_nxt :
              cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = nxt := by
            rw [hGetEq cyc ((k.val + 1) % cyc.length) 0 _ hm_pos hmod]
            simp only [cyc, List.getElem_drop]
            rw [hGetEq W (r + 0) r (by omega) hr_lt (by omega)]
            exact hWr
          rw [hck_cur, hck1_nxt]
          exact hEdgeCurNxt
      have hCycInB : ∀ z : Fin N, z ∈ cyc → ∃ e ∈ B, z ∈ e := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
        exact ⟨{cyc[k]'hk, cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ hm_pos)},
          hCycEdges ⟨k, hk⟩, Finset.mem_insert_self _ _⟩
      have hStepClosed : ∀ {u z : Fin N}, u ∈ cyc → (∃ e ∈ B, u ∈ e ∧ z ∈ e) → z ∈ cyc := by
        intro u z hu ⟨e, heB, hue, hze⟩
        by_cases hzu : z = u
        · exact hzu ▸ hu
        · have huz_sub : ({u, z} : Finset (Fin N)) ⊆ e :=
            Finset.insert_subset_iff.mpr ⟨hue, Finset.singleton_subset_iff.mpr hze⟩
          have huz_card : ({u, z} : Finset (Fin N)).card = 2 := Finset.card_pair (Ne.symm hzu)
          have he_card : e.card = 2 := (hB_edge heB).1
          have he_eq : ({u, z} : Finset (Fin N)) = e :=
            Finset.eq_of_subset_of_card_le huz_sub (by omega)
          have hz_nbr : z ∈ nbrs u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, he_eq.symm ▸ heB⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          let j_prev : ℕ := if j = 0 then m - 1 else j - 1
          let j_next : ℕ := (j + 1) % m
          have hj_prev : j_prev < cyc.length := by
            change j_prev < m
            dsimp only [j_prev]
            split_ifs <;> omega
          have hj_next : j_next < cyc.length := Nat.mod_lt _ hm_pos
          have hj_prev_succ : (j_prev + 1) % cyc.length = j := by
            change (j_prev + 1) % m = j
            by_cases hj0 : j = 0
            · have h1 : j_prev + 1 = m := by dsimp only [j_prev]; simp [hj0]; omega
              rw [h1, Nat.mod_self, hj0]
            · have h1 : j_prev + 1 = j := by dsimp only [j_prev]; simp [hj0]; omega
              rw [h1]
              exact Nat.mod_eq_of_lt hj
          have hj_ne : j_prev ≠ j_next := by
            by_cases hj0 : j = 0
            · have hp : j_prev = m - 1 := by dsimp only [j_prev]; simp [hj0]
              have hn : j_next = 1 := by
                dsimp only [j_next]
                rw [hj0, zero_add]
                exact Nat.mod_eq_of_lt (by omega)
              omega
            · have hp : j_prev = j - 1 := by dsimp only [j_prev]; simp [hj0]
              by_cases hj1 : j + 1 < m
              · have hn : j_next = j + 1 := Nat.mod_eq_of_lt hj1
                omega
              · have hjm : j + 1 = m := by change j < m at hj; omega
                have hn : j_next = 0 := by dsimp only [j_next]; rw [hjm, Nat.mod_self]
                have : 3 ≤ m := hm3
                omega
          let v_prev : Fin N := cyc[j_prev]'hj_prev
          let v_next : Fin N := cyc[j_next]'hj_next
          have hv_ne : v_prev ≠ v_next := by
            intro hvEq
            exact hj_ne ((List.Nodup.getElem_inj_iff hCycNodup).mp hvEq)
          have hv_prev_nbr : v_prev ∈ nbrs (cyc[j]'hj) := by
            have hRaw := hCycEdges ⟨j_prev, hj_prev⟩
            have hEq2 : cyc[(j_prev + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj_prev)) =
                cyc[j]'hj :=
              hGetEq cyc ((j_prev + 1) % cyc.length) j _ hj hj_prev_succ
            rw [hEq2, Finset.pair_comm] at hRaw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v_prev, hRaw⟩
          have hv_next_nbr : v_next ∈ nbrs (cyc[j]'hj) := by
            have hRaw := hCycEdges ⟨j, hj⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v_next, hRaw⟩
          have hPairSub : ({v_prev, v_next} : Finset (Fin N)) ⊆ nbrs (cyc[j]'hj) :=
            Finset.insert_subset_iff.mpr ⟨hv_prev_nbr, Finset.singleton_subset_iff.mpr hv_next_nbr⟩
          have hPairCard : ({v_prev, v_next} : Finset (Fin N)).card = 2 :=
            Finset.card_pair hv_ne
          have hNbrJCard : (nbrs (cyc[j]'hj)).card = 2 :=
            hNbrCard2 (cyc[j]'hj) (hCycInB _ (List.getElem_mem hj))
          have hPairEq : ({v_prev, v_next} : Finset (Fin N)) = nbrs (cyc[j]'hj) :=
            Finset.eq_of_subset_of_card_le hPairSub (by omega)
          have hz_pair : z ∈ ({v_prev, v_next} : Finset (Fin N)) := hPairEq.symm ▸ hz_nbr
          rcases Finset.mem_insert.mp hz_pair with rfl | hz_sing
          · exact List.getElem_mem hj_prev
          · rw [Finset.mem_singleton.mp hz_sing]
            exact List.getElem_mem hj_next
      refine ⟨cyc, hm3, hCycNodup, ?_, hCycEdges⟩
      intro z
      refine ⟨hCycInB z, fun hz_B => ?_⟩
      let c₀ : Fin N := cyc[0]'hm_pos
      have hc₀_mem : c₀ ∈ cyc := List.getElem_mem hm_pos
      have hc₀_B : ∃ e ∈ B, c₀ ∈ e := hCycInB c₀ hc₀_mem
      have hRel := hB_conn c₀ hc₀_B z hz_B
      clear hz_B
      induction hRel with
      | refl => exact hc₀_mem
      | tail _ hStep ih_rel => exact hStepClosed ih_rel hStep
    · let W' : List (Fin N) := W ++ [nxt]
      have hW' : IsSimpleWalk W' := by
        refine ⟨by simp [W']; omega, ?_, ?_⟩
        · refine List.nodup_append.mpr ⟨hNodupW, List.nodup_singleton nxt, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton.mp hy] at hxy
          exact hNxtInW (hxy ▸ hx)
        · intro k hk
          have hk_len : k + 1 < L + 1 := by simpa [W', L] using hk
          by_cases hkL : k + 1 < L
          · have h1 : W'[k]'(Nat.lt_of_succ_lt hk) = W[k]'(Nat.lt_of_succ_lt hkL) :=
              List.getElem_append_left (Nat.lt_of_succ_lt hkL)
            have h2 : W'[k + 1]'hk = W[k + 1]'hkL :=
              List.getElem_append_left hkL
            rw [h1, h2]
            exact hEdgesW k hkL
          · have hk_eq : k = L - 1 := by omega
            have hk_lt_L : k < W.length := by change k < L; omega
            have h1 : W'[k]'(Nat.lt_of_succ_lt hk) = cur := by
              rw [List.getElem_append_left hk_lt_L]
              exact hGetEq W k (L - 1) hk_lt_L (by omega) hk_eq
            have hk1_ge : W.length ≤ k + 1 := by change L ≤ k + 1; omega
            have h2 : W'[k + 1]'hk = nxt := by
              rw [List.getElem_append_right hk1_ge]
              have h0 : k + 1 - W.length = 0 := by change k + 1 - L = 0; omega
              exact hGetEq [nxt] (k + 1 - W.length) 0 (by simp; omega) (by simp) h0
            rw [h1, h2]
            exact hEdgeCurNxt
      have hLenW' : W'.length ≤ N := hWalkLenLe hW'
      have hLenW'_eq : W'.length = L + 1 := by simp [W', L]
      have hFuelLt : N - W'.length < fuel := by omega
      exact ih (N - W'.length) hFuelLt W' hW' rfl
  exact hExtend (N - W₀.length) W₀ hW₀ rfl


theorem fc1_half_cube_to_flat_pyr_pl_bijection : (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    Continuous fc1HalfCubeToPyr ∧
    Continuous fc1PyrToHalfCube ∧
    Set.MapsTo fc1HalfCubeToPyr fc1HalfCubePlusSet fc1FlatPyrPlusSet ∧
    Set.MapsTo fc1PyrToHalfCube fc1FlatPyrPlusSet fc1HalfCubePlusSet ∧
    (∀ x ∈ fc1HalfCubePlusSet, fc1PyrToHalfCube (fc1HalfCubeToPyr x) = x) ∧
    (∀ y ∈ fc1FlatPyrPlusSet, fc1HalfCubeToPyr (fc1PyrToHalfCube y) = y) ∧
    fc1PyrToHalfCube 0 = 0 ∧
    fc1PyrToHalfCube '' {y : R3 | y ∈ fc1FlatPyrPlusSet ∧ max (|y 0|) (|y 1|) = y 2} =
      {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
    fc1PyrToHalfCube '' {y : R3 | y ∈ fc1FlatPyrPlusSet ∧ y 2 = 1} =
      {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} ∧
    IsPiecewiseAffineMapOn fc1FlatPyrPlusSet fc1PyrToHalfCube ∧
    ∃ (planes_U : List (R3 × ℝ)) (lin_U : List (R3 →ₗ[ℝ] R3)),
      ∀ C : Set R3,
        (∀ p ∈ planes_U, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
        ∃ L ∈ lin_U, ∀ x ∈ C, fc1HalfCubeToPyr x = L x :=
by
  classical
  intro hCubeArr
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hMkR3_0, hMkR3_1, hMkR3_2]
    ring
  let e_vec : Fin 3 → R3 := fun i =>
    if i.val = 0 then BraidClosure.mkR3 1 0 0
    else if i.val = 1 then BraidClosure.mkR3 0 1 0
    else BraidClosure.mkR3 0 0 1
  have hInnerE : ∀ (i : Fin 3) (x : R3), inner ℝ (e_vec i) x = x i := by
    intro i x
    fin_cases i <;> dsimp [e_vec] <;> rw [hInnerMkR3] <;> ring
  let mkLin3 : R3 → R3 → R3 → (R3 →ₗ[ℝ] R3) := fun a b c =>
    { toFun := fun x => BraidClosure.mkR3 (inner ℝ a x) (inner ℝ b x) (inner ℝ c x)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3, real_inner_smul_right] }
  have hMkLin3_0 : ∀ (a b c x : R3), (mkLin3 a b c x) 0 = inner ℝ a x := fun _ _ _ _ => rfl
  have hMkLin3_1 : ∀ (a b c x : R3), (mkLin3 a b c x) 1 = inner ℝ b x := fun _ _ _ _ => rfl
  have hMkLin3_2 : ∀ (a b c x : R3), (mkLin3 a b c x) 2 = inner ℝ c x := fun _ _ _ _ => rfl
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ),
      0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hu
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i
      have hi := hu i
      have h0 := abs_nonneg (u i)
      nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnn := norm_nonneg u
    nlinarith

  let SignDef0 : List R3 → Set R3 → Prop := fun normals S =>
    ∀ n ∈ normals, (∀ x ∈ S, inner ℝ n x ≤ 0) ∨ (∀ x ∈ S, 0 ≤ inner ℝ n x)
  have hSD_left : ∀ {L₁ L₂ : List R3} {S : Set R3},
      SignDef0 (L₁ ++ L₂) S → SignDef0 L₁ S :=
    fun {L₁ L₂ _} h n hn => h n (List.mem_append_left L₂ hn)
  have hSD_right : ∀ {L₁ L₂ : List R3} {S : Set R3},
      SignDef0 (L₁ ++ L₂) S → SignDef0 L₂ S :=
    fun {L₁ _ _} h n hn => h n (List.mem_append_right L₁ hn)
  let HasSplitLin : (R3 → ℝ) → Prop := fun f =>
    Continuous f ∧
    ∃ (normals : List R3) (forms : List R3),
      ∀ S : Set R3, SignDef0 normals S →
        ∃ w ∈ forms, ∀ x ∈ S, f x = inner ℝ w x
  have hSL_coord : ∀ i : Fin 3, HasSplitLin (fun x : R3 => x i) := by
    intro i
    refine ⟨PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i, [], [e_vec i], ?_⟩
    intro S _
    exact ⟨e_vec i, List.mem_singleton_self _, fun x _ => (hInnerE i x).symm⟩
  have hSL_smul : ∀ (a : ℝ) {f : R3 → ℝ}, HasSplitLin f → HasSplitLin (fun x => a * f x) := by
    rintro a f ⟨hCf, nf, wf, hf⟩
    refine ⟨continuous_const.mul hCf, nf, wf.map (fun w => a • w), ?_⟩
    intro S hS
    obtain ⟨w, hw, hEq⟩ := hf S hS
    refine ⟨a • w, List.mem_map_of_mem hw, fun x hx => ?_⟩
    dsimp only
    rw [hEq x hx, real_inner_smul_left]
  have hSL_neg : ∀ {f : R3 → ℝ}, HasSplitLin f → HasSplitLin (fun x => -f x) := by
    intro f hf
    have h1 := hSL_smul (-1 : ℝ) hf
    have hEq : (fun x => (-1 : ℝ) * f x) = (fun x => -f x) := by funext x; ring
    rwa [hEq] at h1
  have hSL_div2 : ∀ {f : R3 → ℝ}, HasSplitLin f → HasSplitLin (fun x => f x / 2) := by
    intro f hf
    have h1 := hSL_smul (1 / 2 : ℝ) hf
    have hEq : (fun x => (1 / 2 : ℝ) * f x) = (fun x => f x / 2) := by funext x; ring
    rwa [hEq] at h1
  have hSL_add : ∀ {f g : R3 → ℝ}, HasSplitLin f → HasSplitLin g →
      HasSplitLin (fun x => f x + g x) := by
    rintro f g ⟨hCf, nf, wf, hf⟩ ⟨hCg, ng, wg, hg⟩
    refine ⟨hCf.add hCg, nf ++ ng, wf.flatMap (fun u => wg.map (fun v => u + v)), ?_⟩
    intro S hS
    obtain ⟨u, hu, hEqu⟩ := hf S (hSD_left hS)
    obtain ⟨v, hv, hEqv⟩ := hg S (hSD_right hS)
    refine ⟨u + v, List.mem_flatMap.mpr ⟨u, hu, List.mem_map_of_mem hv⟩, fun x hx => ?_⟩
    dsimp only
    rw [hEqu x hx, hEqv x hx, inner_add_left]
  have hSL_sub : ∀ {f g : R3 → ℝ}, HasSplitLin f → HasSplitLin g →
      HasSplitLin (fun x => f x - g x) := by
    intro f g hf hg
    have h1 := hSL_add hf (hSL_neg hg)
    have hEq : (fun x => f x + -g x) = (fun x => f x - g x) := by funext x; ring
    rwa [hEq] at h1
  have hSL_max : ∀ {f g : R3 → ℝ}, HasSplitLin f → HasSplitLin g →
      HasSplitLin (fun x => max (f x) (g x)) := by
    rintro f g ⟨hCf, nf, wf, hf⟩ ⟨hCg, ng, wg, hg⟩
    let cross : List R3 := wf.flatMap (fun u => wg.map (fun v => u - v))
    refine ⟨hCf.max hCg, (nf ++ ng) ++ cross, wf ++ wg, ?_⟩
    intro S hS
    have hS_fg := hSD_left hS
    have hS_cr := hSD_right hS
    obtain ⟨u, hu, hEqu⟩ := hf S (hSD_left hS_fg)
    obtain ⟨v, hv, hEqv⟩ := hg S (hSD_right hS_fg)
    have huv_mem : u - v ∈ cross := List.mem_flatMap.mpr ⟨u, hu, List.mem_map_of_mem hv⟩
    rcases hS_cr (u - v) huv_mem with hle | hge
    · refine ⟨v, List.mem_append_right wf hv, fun x hx => ?_⟩
      dsimp only
      have hsub := hle x hx
      rw [inner_sub_left] at hsub
      rw [hEqu x hx, hEqv x hx]
      exact max_eq_right (by linarith)
    · refine ⟨u, List.mem_append_left wg hu, fun x hx => ?_⟩
      dsimp only
      have hsub := hge x hx
      rw [inner_sub_left] at hsub
      rw [hEqu x hx, hEqv x hx]
      exact max_eq_left (by linarith)
  have hSL_min : ∀ {f g : R3 → ℝ}, HasSplitLin f → HasSplitLin g →
      HasSplitLin (fun x => min (f x) (g x)) := by
    intro f g hf hg
    have h1 := hSL_neg (hSL_max (hSL_neg hf) (hSL_neg hg))
    have hEq : (fun x => -max (-f x) (-g x)) = (fun x => min (f x) (g x)) := by
      funext x
      rcases le_total (f x) (g x) with h | h
      · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
      · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
    rwa [hEq] at h1
  have hSL_abs : ∀ {f : R3 → ℝ}, HasSplitLin f → HasSplitLin (fun x => |f x|) := by
    intro f hf
    have h1 := hSL_max hf (hSL_neg hf)
    have hEq : (fun x => max (f x) (-f x)) = (fun x => |f x|) := by
      funext x
      exact abs_eq_max_neg.symm
    rwa [hEq] at h1
  have hSL_theta : ∀ {u t : R3 → ℝ}, HasSplitLin u → HasSplitLin t →
      HasSplitLin (fun x => pbtcHCP_Theta (u x) (t x)) := by
    intro u t hu ht
    exact hSL_min (hSL_add hu (hSL_div2 ht)) (hSL_max (hSL_div2 hu) (hSL_sub hu (hSL_div2 ht)))
  have hSL_thetaInv : ∀ {v t : R3 → ℝ}, HasSplitLin v → HasSplitLin t →
      HasSplitLin (fun y => pbtcHCP_ThetaInv (v y) (t y)) := by
    intro v t hv ht
    exact hSL_max (hSL_sub hv (hSL_div2 ht)) (hSL_min (hSL_smul 2 hv) (hSL_add hv (hSL_div2 ht)))

  let f₀ : R3 → ℝ := fun x => pbtcHCP_Theta (x 0) (x 2)
  let f₁ : R3 → ℝ := fun x => pbtcHCP_Theta (x 1) (x 2)
  let f₂ : R3 → ℝ := fun x => max (max (|x 0|) (|x 1|)) (x 2)
  have hf₀ : HasSplitLin f₀ := hSL_theta (hSL_coord 0) (hSL_coord 2)
  have hf₁ : HasSplitLin f₁ := hSL_theta (hSL_coord 1) (hSL_coord 2)
  have hf₂ : HasSplitLin f₂ :=
    hSL_max (hSL_max (hSL_abs (hSL_coord 0)) (hSL_abs (hSL_coord 1))) (hSL_coord 2)

  let g₂ : R3 → ℝ := fun y => min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|)))
  let g₀ : R3 → ℝ := fun y => pbtcHCP_ThetaInv (y 0) (g₂ y)
  let g₁ : R3 → ℝ := fun y => pbtcHCP_ThetaInv (y 1) (g₂ y)
  have hg₂ : HasSplitLin g₂ :=
    hSL_min (hSL_coord 2)
      (hSL_smul 2 (hSL_sub (hSL_coord 2)
        (hSL_max (hSL_abs (hSL_coord 0)) (hSL_abs (hSL_coord 1)))))
  have hg₀ : HasSplitLin g₀ := hSL_thetaInv (hSL_coord 0) hg₂
  have hg₁ : HasSplitLin g₁ := hSL_thetaInv (hSL_coord 1) hg₂

  have hCont_fwd : Continuous fc1HalfCubeToPyr := by
    change Continuous ((WithLp.toLp 2) ∘ fun (x : R3) (i : Fin 3) =>
      if i.val = 0 then f₀ x else if i.val = 1 then f₁ x else f₂ x)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp; exact hf₀.1
    · dsimp; exact hf₁.1
    · dsimp; exact hf₂.1

  have hCont_inv : Continuous fc1PyrToHalfCube := by
    change Continuous ((WithLp.toLp 2) ∘ fun (y : R3) (i : Fin 3) =>
      if i.val = 0 then g₀ y else if i.val = 1 then g₁ y else g₂ y)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp; exact hg₀.1
    · dsimp; exact hg₁.1
    · dsimp; exact hg₂.1

  obtain ⟨nf₀, wf₀, hwf₀⟩ := hf₀.2
  obtain ⟨nf₁, wf₁, hwf₁⟩ := hf₁.2
  obtain ⟨nf₂, wf₂, hwf₂⟩ := hf₂.2
  let planes_U : List (R3 × ℝ) := ((nf₀ ++ nf₁) ++ nf₂).map (fun n => (n, (0 : ℝ)))
  let lin_U : List (R3 →ₗ[ℝ] R3) :=
    wf₀.flatMap (fun a => wf₁.flatMap (fun b => wf₂.map (fun c => mkLin3 a b c)))
  have hLin_U : ∀ C : Set R3,
      (∀ p ∈ planes_U, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ L ∈ lin_U, ∀ x ∈ C, fc1HalfCubeToPyr x = L x := by
    intro C hC
    have hSD : SignDef0 ((nf₀ ++ nf₁) ++ nf₂) C := by
      intro n hn
      exact hC (n, 0) (List.mem_map_of_mem hn)
    have hSD01 := hSD_left hSD
    obtain ⟨a, ha, hEqa⟩ := hwf₀ C (hSD_left hSD01)
    obtain ⟨b, hb, hEqb⟩ := hwf₁ C (hSD_right hSD01)
    obtain ⟨c, hc, hEqc⟩ := hwf₂ C (hSD_right hSD)
    refine ⟨mkLin3 a b c,
      List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, List.mem_map_of_mem hc⟩⟩,
      fun x hx => ?_⟩
    ext i
    fin_cases i
    · change f₀ x = (mkLin3 a b c x) 0
      rw [hMkLin3_0, hEqa x hx]
    · change f₁ x = (mkLin3 a b c x) 1
      rw [hMkLin3_1, hEqb x hx]
    · change f₂ x = (mkLin3 a b c x) 2
      rw [hMkLin3_2, hEqc x hx]

  obtain ⟨ng₀, wg₀, hwg₀⟩ := hg₀.2
  obtain ⟨ng₁, wg₁, hwg₁⟩ := hg₁.2
  obtain ⟨ng₂, wg₂, hwg₂⟩ := hg₂.2
  let planes_inv : List (R3 × ℝ) := ((ng₀ ++ ng₁) ++ ng₂).map (fun n => (n, (0 : ℝ)))
  let planes_Pbdry : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 0 0 (-1), 0),
     (BraidClosure.mkR3 0 0 1, 1),
     (BraidClosure.mkR3 1 0 (-1), 0),
     (BraidClosure.mkR3 (-1) 0 (-1), 0),
     (BraidClosure.mkR3 0 1 (-1), 0),
     (BraidClosure.mkR3 0 (-1) (-1), 0)]
  have hPyrEqCell : polyCellSet planes_Pbdry = fc1FlatPyrPlusSet := by
    ext y
    simp only [polyCellSet, planes_Pbdry, fc1FlatPyrPlusSet, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [hInnerMkR3, hInnerMkR3, hInnerMkR3, hInnerMkR3, hInnerMkR3, hInnerMkR3]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨by linarith, by linarith, max_le ?_ ?_⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy1, hmax⟩
      rcases max_le_iff.mp hmax with ⟨ha0, ha1⟩
      rcases abs_le.mp ha0 with ⟨h0lo, h0hi⟩
      rcases abs_le.mp ha1 with ⟨h1lo, h1hi⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hPyrSubCube : fc1FlatPyrPlusSet ⊆ closedCube3 1 := by
    rintro y ⟨hy0, hy1, hmax⟩ i
    rcases max_le_iff.mp hmax with ⟨ha0, ha1⟩
    fin_cases i
    · exact le_trans ha0 hy1
    · exact le_trans ha1 hy1
    · change |y 2| ≤ 1
      exact abs_le.mpr ⟨by linarith, hy1⟩
  obtain ⟨cells_all, hPart_all, hSign_all⟩ :=
    hCubeArr 1 zero_lt_one (planes_Pbdry ++ planes_inv)
  let cells_P : List PolyCell3 :=
    cells_all.filter (fun H => decide (polyCellSet H ⊆ fc1FlatPyrPlusSet))
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p tl ih =>
      have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hClosedUnion : ∀ L : List PolyCell3, IsClosed {y : R3 | ∃ H ∈ L, y ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {y : R3 | ∃ H ∈ ([] : List PolyCell3), y ∈ polyCellSet H} = ∅ := by
        ext y; simp
      rw [hEq]; exact isClosed_empty
    | cons H tl ih =>
      have hEq : {y : R3 | ∃ H' ∈ H :: tl, y ∈ polyCellSet H'} =
          polyCellSet H ∪ {y : R3 | ∃ H' ∈ tl, y ∈ polyCellSet H'} := by
        ext y; simp [or_and_right, exists_or]
      rw [hEq]
      exact (hClosedCell H).union ih
  have hStrictInUnion : ∀ z : R3,
      0 < z 2 → z 2 < 1 → max (|z 0|) (|z 1|) < z 2 →
      ∃ H ∈ cells_P, z ∈ polyCellSet H := by
    intro z hz0 hz1 hzmax
    have hz_pyr : z ∈ fc1FlatPyrPlusSet := ⟨le_of_lt hz0, le_of_lt hz1, le_of_lt hzmax⟩
    have hz_cube : z ∈ closedCube3 1 := hPyrSubCube hz_pyr
    have hz_ex : z ∈ {x : R3 | ∃ H ∈ cells_all, x ∈ polyCellSet H} := by
      rwa [← hPart_all.2.2]
    rcases hz_ex with ⟨H, hH_mem, hz_H⟩
    have hSub_H : polyCellSet H ⊆ fc1FlatPyrPlusSet := by
      rw [← hPyrEqCell]
      intro w hw p hp
      rcases hSign_all H hH_mem p (List.mem_append_left planes_inv hp) with hle | hge
      · exact hle w hw
      · exfalso
        have hpz : p.2 ≤ inner ℝ p.1 z := hge z hz_H
        rcases max_lt_iff.mp hzmax with ⟨ha0, ha1⟩
        rcases abs_lt.mp ha0 with ⟨h0lo, h0hi⟩
        rcases abs_lt.mp ha1 with ⟨h1lo, h1hi⟩
        simp only [planes_Pbdry, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only at hpz; rw [hInnerMkR3] at hpz; linarith)
    exact ⟨H, List.mem_filter.mpr ⟨hH_mem, decide_eq_true hSub_H⟩, hz_H⟩
  have hPyrUnion : fc1FlatPyrPlusSet = {y : R3 | ∃ H ∈ cells_P, y ∈ polyCellSet H} := by
    ext y
    constructor
    · intro hy
      rw [← (hClosedUnion cells_P).closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let y_c : R3 := BraidClosure.mkR3 0 0 (1 / 2)
      have hy_cube : y ∈ closedCube3 1 := hPyrSubCube hy
      have hDiffSup : ∀ i : Fin 3, |(y - y_c) i| ≤ 2 := by
        rcases abs_le.mp (hy_cube 0) with ⟨hy0a, hy0b⟩
        rcases abs_le.mp (hy_cube 1) with ⟨hy1a, hy1b⟩
        rcases abs_le.mp (hy_cube 2) with ⟨hy2a, hy2b⟩
        intro i
        fin_cases i
        · change |y 0 - y_c 0| ≤ 2
          rw [show y_c 0 = 0 from rfl]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |y 1 - y_c 1| ≤ 2
          rw [show y_c 1 = 0 from rfl]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |y 2 - y_c 2| ≤ 2
          rw [show y_c 2 = 1 / 2 from rfl]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hNormDiff : ‖y - y_c‖ ≤ 4 := by
        have h := hNorm_le_two_sup (y - y_c) 2 (by norm_num) hDiffSup
        linarith
      let θ : ℝ := min (1 / 2) (ε / 5)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le_eps : θ ≤ ε / 5 := min_le_right _ _
      have h1θ_pos : 0 < 1 - θ := by linarith
      let z : R3 := (1 - θ) • y + θ • y_c
      rcases hy with ⟨hy2_0, hy2_1, hym⟩
      rcases max_le_iff.mp hym with ⟨hy0_le, hy1_le⟩
      have hz0_eq : z 0 = (1 - θ) * y 0 := by
        change (1 - θ) * y 0 + θ * y_c 0 = (1 - θ) * y 0
        rw [show y_c 0 = 0 from rfl]; ring
      have hz1_eq : z 1 = (1 - θ) * y 1 := by
        change (1 - θ) * y 1 + θ * y_c 1 = (1 - θ) * y 1
        rw [show y_c 1 = 0 from rfl]; ring
      have hz2_eq : z 2 = (1 - θ) * y 2 + θ * (1 / 2) := by
        change (1 - θ) * y 2 + θ * y_c 2 = (1 - θ) * y 2 + θ * (1 / 2)
        rw [show y_c 2 = 1 / 2 from rfl]
      have hz2_pos : 0 < z 2 := by rw [hz2_eq]; nlinarith
      have hz2_lt1 : z 2 < 1 := by rw [hz2_eq]; nlinarith
      have hz0_lt : |z 0| < z 2 := by
        rw [hz0_eq, hz2_eq, abs_mul, abs_of_pos h1θ_pos]
        nlinarith [abs_nonneg (y 0)]
      have hz1_lt : |z 1| < z 2 := by
        rw [hz1_eq, hz2_eq, abs_mul, abs_of_pos h1θ_pos]
        nlinarith [abs_nonneg (y 1)]
      have hz_mem : z ∈ {w : R3 | ∃ H ∈ cells_P, w ∈ polyCellSet H} :=
        hStrictInUnion z hz2_pos hz2_lt1 (max_lt hz0_lt hz1_lt)
      refine ⟨z, hz_mem, ?_⟩
      have hyz : y - z = θ • (y - y_c) := by
        ext i
        simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [dist_eq_norm, hyz, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
      nlinarith [norm_nonneg (y - y_c)]
    · rintro ⟨H, hH, hyH⟩
      exact (of_decide_eq_true (List.mem_filter.mp hH).2) hyH
  have hPA_inv : IsPiecewiseAffineMapOn fc1FlatPyrPlusSet fc1PyrToHalfCube := by
    refine ⟨hCont_inv.continuousOn, cells_P, ⟨?_, ?_, hPyrUnion⟩, ?_⟩
    · intro H hH
      exact hPart_all.1 H (List.mem_filter.mp hH).1
    · let R_disj : PolyCell3 → PolyCell3 → Prop :=
        fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))
      have hPW_all : List.Pairwise R_disj cells_all :=
        List.pairwise_iff_getElem.mpr (fun i j hi hj hlt =>
          hPart_all.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (by intro h; exact Nat.ne_of_lt hlt (congrArg Fin.val h)))
      have hPW_P : List.Pairwise R_disj cells_P :=
        hPW_all.filter (fun H => decide (polyCellSet H ⊆ fc1FlatPyrPlusSet))
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hPW_P i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hPW_P j.val i.val j.isLt i.isLt hgt).symm
    · intro H hH
      have hH_all : H ∈ cells_all := (List.mem_filter.mp hH).1
      have hSD_H : SignDef0 ((ng₀ ++ ng₁) ++ ng₂) (polyCellSet H) := by
        intro n hn
        exact hSign_all H hH_all (n, 0)
          (List.mem_append_right planes_Pbdry (List.mem_map_of_mem hn))
      have hSD01 := hSD_left hSD_H
      obtain ⟨a, _, hEqa⟩ := hwg₀ (polyCellSet H) (hSD_left hSD01)
      obtain ⟨b, _, hEqb⟩ := hwg₁ (polyCellSet H) (hSD_right hSD01)
      obtain ⟨c, _, hEqc⟩ := hwg₂ (polyCellSet H) (hSD_right hSD_H)
      refine ⟨(mkLin3 a b c).toAffineMap, fun y hy => ?_⟩
      ext i
      fin_cases i
      · change g₀ y = (mkLin3 a b c y) 0
        rw [hMkLin3_0, hEqa y hy]
      · change g₁ y = (mkLin3 a b c y) 1
        rw [hMkLin3_1, hEqb y hy]
      · change g₂ y = (mkLin3 a b c y) 2
        rw [hMkLin3_2, hEqc y hy]

  have hTheta_low : ∀ {u t : ℝ}, 0 ≤ t → u ≤ -t → pbtcHCP_Theta u t = u + t / 2 := by
    intro u t ht hu
    unfold pbtcHCP_Theta
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  have hTheta_mid : ∀ {u t : ℝ}, -t ≤ u → u ≤ t → pbtcHCP_Theta u t = u / 2 := by
    intro u t hlo hhi
    unfold pbtcHCP_Theta
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  have hTheta_high : ∀ {u t : ℝ}, 0 ≤ t → t ≤ u → pbtcHCP_Theta u t = u - t / 2 := by
    intro u t ht hu
    unfold pbtcHCP_Theta
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]

  have hThetaInv_low : ∀ {v t : ℝ}, 0 ≤ t → v ≤ -t / 2 → pbtcHCP_ThetaInv v t = v - t / 2 := by
    intro v t ht hv
    unfold pbtcHCP_ThetaInv
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  have hThetaInv_mid : ∀ {v t : ℝ}, -t / 2 ≤ v → v ≤ t / 2 → pbtcHCP_ThetaInv v t = 2 * v := by
    intro v t hlo hhi
    unfold pbtcHCP_ThetaInv
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hThetaInv_high : ∀ {v t : ℝ}, 0 ≤ t → t / 2 ≤ v → pbtcHCP_ThetaInv v t = v + t / 2 := by
    intro v t ht hv
    unfold pbtcHCP_ThetaInv
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

  have hTheta_left : ∀ (u t : ℝ), 0 ≤ t → pbtcHCP_ThetaInv (pbtcHCP_Theta u t) t = u := by
    intro u t ht
    rcases le_total u (-t) with h1 | h1
    · rw [hTheta_low ht h1, hThetaInv_low ht (by linarith)]; ring
    · rcases le_total u t with h2 | h2
      · rw [hTheta_mid h1 h2, hThetaInv_mid (by linarith) (by linarith)]; ring
      · rw [hTheta_high ht h2, hThetaInv_high ht (by linarith)]; ring

  have hTheta_right : ∀ (v t : ℝ), 0 ≤ t → pbtcHCP_Theta (pbtcHCP_ThetaInv v t) t = v := by
    intro v t ht
    rcases le_total v (-t / 2) with h1 | h1
    · rw [hThetaInv_low ht h1, hTheta_low ht (by linarith)]; ring
    · rcases le_total v (t / 2) with h2 | h2
      · rw [hThetaInv_mid h1 h2, hTheta_mid (by linarith) (by linarith)]; ring
      · rw [hThetaInv_high ht h2, hTheta_high ht (by linarith)]; ring

  have hAbs_theta : ∀ (u t : ℝ), 0 ≤ t → |pbtcHCP_Theta u t| = max (|u| / 2) (|u| - t / 2) := by
    intro u t ht
    rcases le_total u (-t) with h1 | h1
    · have hu_nonpos : u ≤ 0 := by linarith
      rw [hTheta_low ht h1, abs_of_nonpos (by linarith), abs_of_nonpos hu_nonpos,
        max_eq_right (by linarith)]
      ring
    · rcases le_total u t with h2 | h2
      · have habs : |u| ≤ t := abs_le.mpr ⟨h1, h2⟩
        rw [hTheta_mid h1 h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          max_eq_left (by linarith)]
      · have hu_nonneg : 0 ≤ u := by linarith
        rw [hTheta_high ht h2, abs_of_nonneg (by linarith), abs_of_nonneg hu_nonneg,
          max_eq_right (by linarith)]

  have hAbs_thetaInv : ∀ (v t : ℝ), 0 ≤ t →
      |pbtcHCP_ThetaInv v t| = min (2 * |v|) (|v| + t / 2) := by
    intro v t ht
    rcases le_total v (-t / 2) with h1 | h1
    · have hv_nonpos : v ≤ 0 := by linarith
      rw [hThetaInv_low ht h1, abs_of_nonpos (by linarith), abs_of_nonpos hv_nonpos,
        min_eq_right (by linarith)]
      ring
    · rcases le_total v (t / 2) with h2 | h2
      · have habs : |v| ≤ t / 2 := abs_le.mpr ⟨by linarith, h2⟩
        rw [hThetaInv_mid h1 h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          min_eq_left (by linarith)]
      · have hv_nonneg : 0 ≤ v := by linarith
        rw [hThetaInv_high ht h2, abs_of_nonneg (by linarith), abs_of_nonneg hv_nonneg,
          min_eq_right (by linarith)]

  have hMaxDist_theta : ∀ (a b t : ℝ),
      max (max (a / 2) (a - t / 2)) (max (b / 2) (b - t / 2)) =
        max (max a b / 2) (max a b - t / 2) := by
    intro a b t
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (max_le_max (by linarith) (by linarith))]
    · rw [max_eq_left h, max_eq_left (max_le_max (by linarith) (by linarith))]

  have hMaxDist_thetaInv : ∀ (a b t : ℝ),
      max (min (2 * a) (a + t / 2)) (min (2 * b) (b + t / 2)) =
        min (2 * max a b) (max a b + t / 2) := by
    intro a b t
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (min_le_min (by linarith) (by linarith))]
    · rw [max_eq_left h, max_eq_left (min_le_min (by linarith) (by linarith))]

  have hPyrZ_eq_sup : ∀ (x : R3), 0 ≤ x 2 →
      (fc1HalfCubeToPyr x) 2 = max (max (|x 0|) (|x 1|)) (|x 2|) := by
    intro x hx2
    change max (max (|x 0|) (|x 1|)) (x 2) = max (max (|x 0|) (|x 1|)) (|x 2|)
    rw [abs_of_nonneg hx2]

  have hUpper_props : ∀ (x : R3), 0 ≤ x 2 →
      let y := fc1HalfCubeToPyr x
      0 ≤ y 2 ∧
      max (|y 0|) (|y 1|) ≤ y 2 ∧
      min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|))) = x 2 ∧
      fc1PyrToHalfCube y = x ∧
      (x 2 = 0 → max (|y 0|) (|y 1|) = y 2) := by
    intro x hx2
    dsimp only
    set t : ℝ := x 2
    set m : ℝ := max (|x 0|) (|x 1|)
    let y : R3 := fc1HalfCubeToPyr x
    have hm_nonneg : 0 ≤ m := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
    have hy0 : y 0 = pbtcHCP_Theta (x 0) t := rfl
    have hy1 : y 1 = pbtcHCP_Theta (x 1) t := rfl
    have hy2 : y 2 = max m t := rfl
    have hy2_nonneg : 0 ≤ y 2 := by rw [hy2]; exact le_trans hx2 (le_max_right m t)
    have hmy : max (|y 0|) (|y 1|) = max (m / 2) (m - t / 2) := by
      rw [hy0, hy1, hAbs_theta (x 0) t hx2, hAbs_theta (x 1) t hx2,
        hMaxDist_theta (|x 0|) (|x 1|) t]
    have hConeAndRec : max (|y 0|) (|y 1|) ≤ y 2 ∧
        min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|))) = t := by
      rw [hmy, hy2]
      rcases le_total m t with hmt | htm
      · rw [max_eq_right hmt, max_eq_left (by linarith)]
        exact ⟨by linarith, min_eq_left (by linarith)⟩
      · rw [max_eq_left htm, max_eq_right (by linarith)]
        refine ⟨by linarith, ?_⟩
        have hsub : 2 * (m - (m - t / 2)) = t := by ring
        rw [hsub]
        exact min_eq_right htm
    have hInv : fc1PyrToHalfCube y = x := by
      ext i
      fin_cases i
      · change pbtcHCP_ThetaInv (y 0) (min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|)))) = x 0
        rw [hConeAndRec.2, hy0, hTheta_left (x 0) t hx2]
      · change pbtcHCP_ThetaInv (y 1) (min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|)))) = x 1
        rw [hConeAndRec.2, hy1, hTheta_left (x 1) t hx2]
      · change min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|))) = x 2
        exact hConeAndRec.2
    have hWall0 : x 2 = 0 → max (|y 0|) (|y 1|) = y 2 := by
      intro ht0
      rw [hmy, hy2]
      have ht0' : t = 0 := ht0
      rw [ht0', max_eq_left hm_nonneg, max_eq_right (by linarith)]
      ring
    exact ⟨hy2_nonneg, hConeAndRec.1, hConeAndRec.2, hInv, hWall0⟩

  have hCone_props : ∀ (y : R3), max (|y 0|) (|y 1|) ≤ y 2 →
      0 ≤ (fc1PyrToHalfCube y) 2 ∧ fc1HalfCubeToPyr (fc1PyrToHalfCube y) = y := by
    intro y hmy
    set my : ℝ := max (|y 0|) (|y 1|)
    have hmy_nonneg : 0 ≤ my := le_trans (abs_nonneg (y 0)) (le_max_left _ _)
    have hy2_nonneg : 0 ≤ y 2 := le_trans hmy_nonneg hmy
    set t : ℝ := min (y 2) (2 * (y 2 - my))
    have ht_nonneg : 0 ≤ t := le_min hy2_nonneg (by linarith)
    let x : R3 := fc1PyrToHalfCube y
    have hx0 : x 0 = pbtcHCP_ThetaInv (y 0) t := rfl
    have hx1 : x 1 = pbtcHCP_ThetaInv (y 1) t := rfl
    have hx2 : x 2 = t := rfl
    refine ⟨ht_nonneg, ?_⟩
    ext i
    fin_cases i
    · change pbtcHCP_Theta (x 0) (x 2) = y 0
      rw [hx0, hx2, hTheta_right (y 0) t ht_nonneg]
    · change pbtcHCP_Theta (x 1) (x 2) = y 1
      rw [hx1, hx2, hTheta_right (y 1) t ht_nonneg]
    · change max (max (|x 0|) (|x 1|)) (x 2) = y 2
      rw [hx0, hx1, hx2, hAbs_thetaInv (y 0) t ht_nonneg, hAbs_thetaInv (y 1) t ht_nonneg,
        hMaxDist_thetaInv (|y 0|) (|y 1|) t]
      change max (min (2 * my) (my + t / 2)) t = y 2
      rcases le_total (y 2) (2 * my) with h1 | h2
      · have ht_eq : t = 2 * (y 2 - my) := min_eq_right (by linarith)
        have hsum : my + t / 2 = y 2 := by rw [ht_eq]; ring
        rw [hsum, min_eq_right h1, max_eq_left (min_le_left _ _)]
      · have ht_eq : t = y 2 := min_eq_left (by linarith)
        rw [ht_eq, min_eq_left (by linarith), max_eq_right h2]

  have hMaps_fwd : Set.MapsTo fc1HalfCubeToPyr fc1HalfCubePlusSet fc1FlatPyrPlusSet := by
    rintro x ⟨hx_cube, hx2⟩
    obtain ⟨hy2_0, hcone, _, _, _⟩ := hUpper_props x hx2
    have hy2_1 : (fc1HalfCubeToPyr x) 2 ≤ 1 := by
      rw [hPyrZ_eq_sup x hx2]
      exact max_le (max_le (hx_cube 0) (hx_cube 1)) (hx_cube 2)
    exact ⟨hy2_0, hy2_1, hcone⟩

  have hMaps_inv : Set.MapsTo fc1PyrToHalfCube fc1FlatPyrPlusSet fc1HalfCubePlusSet := by
    rintro y ⟨_, hy2_1, hmy⟩
    obtain ⟨hx2, hRight⟩ := hCone_props y hmy
    let x : R3 := fc1PyrToHalfCube y
    have hSup : max (max (|x 0|) (|x 1|)) (|x 2|) ≤ 1 := by
      have hEq : max (max (|x 0|) (|x 1|)) (|x 2|) = y 2 := by
        rw [← hPyrZ_eq_sup x hx2, hRight]
      linarith
    refine ⟨fun i => ?_, hx2⟩
    rcases max_le_iff.mp hSup with ⟨h01, h2⟩
    rcases max_le_iff.mp h01 with ⟨h0, h1⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hLeft_H : ∀ x ∈ fc1HalfCubePlusSet, fc1PyrToHalfCube (fc1HalfCubeToPyr x) = x :=
    fun x hx => (hUpper_props x hx.2).2.2.2.1

  have hRight_P : ∀ y ∈ fc1FlatPyrPlusSet, fc1HalfCubeToPyr (fc1PyrToHalfCube y) = y :=
    fun y hy => (hCone_props y hy.2.2).2

  have hZero : fc1PyrToHalfCube 0 = 0 := by
    ext i
    have hz0 : (0 : R3) 0 = 0 := rfl
    have hz1 : (0 : R3) 1 = 0 := rfl
    have hz2 : (0 : R3) 2 = 0 := rfl
    fin_cases i
    · change pbtcHCP_ThetaInv ((0 : R3) 0)
        (min ((0 : R3) 2) (2 * ((0 : R3) 2 - max (|(0 : R3) 0|) (|(0 : R3) 1|)))) = (0 : R3) 0
      rw [hz0, hz1, hz2]; unfold pbtcHCP_ThetaInv; norm_num
    · change pbtcHCP_ThetaInv ((0 : R3) 1)
        (min ((0 : R3) 2) (2 * ((0 : R3) 2 - max (|(0 : R3) 0|) (|(0 : R3) 1|)))) = (0 : R3) 1
      rw [hz0, hz1, hz2]; unfold pbtcHCP_ThetaInv; norm_num
    · change min ((0 : R3) 2) (2 * ((0 : R3) 2 - max (|(0 : R3) 0|) (|(0 : R3) 1|))) = (0 : R3) 2
      rw [hz0, hz1, hz2]; norm_num

  have hImg_Walls :
      fc1PyrToHalfCube '' {y : R3 | y ∈ fc1FlatPyrPlusSet ∧ max (|y 0|) (|y 1|) = y 2} =
        {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy_plus, hwall⟩, rfl⟩
      refine ⟨(hMaps_inv hy_plus).1, ?_⟩
      change min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|))) = 0
      rw [hwall]
      have hsub : 2 * (y 2 - y 2) = 0 := by ring
      rw [hsub]
      exact min_eq_right hy_plus.1
    · rintro ⟨hx_cube, hx2_0⟩
      have hx_plus : x ∈ fc1HalfCubePlusSet := ⟨hx_cube, by linarith⟩
      exact ⟨fc1HalfCubeToPyr x,
        ⟨hMaps_fwd hx_plus, (hUpper_props x hx_plus.2).2.2.2.2 hx2_0⟩,
        hLeft_H x hx_plus⟩

  have hImg_Top :
      fc1PyrToHalfCube '' {y : R3 | y ∈ fc1FlatPyrPlusSet ∧ y 2 = 1} =
        {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy_plus, hy2_1⟩, rfl⟩
      have hx_plus := hMaps_inv hy_plus
      refine ⟨⟨hx_plus.1, ?_⟩, hx_plus.2⟩
      intro hx_open
      have hlt : max (max (|(fc1PyrToHalfCube y) 0|) (|(fc1PyrToHalfCube y) 1|))
          (|(fc1PyrToHalfCube y) 2|) < 1 :=
        max_lt (max_lt (hx_open 0) (hx_open 1)) (hx_open 2)
      rw [← hPyrZ_eq_sup (fc1PyrToHalfCube y) hx_plus.2, hRight_P y hy_plus, hy2_1] at hlt
      linarith
    · rintro ⟨⟨hx_cube, hx_not_open⟩, hx2⟩
      have hx_plus : x ∈ fc1HalfCubePlusSet := ⟨hx_cube, hx2⟩
      have hSup_le : max (max (|x 0|) (|x 1|)) (|x 2|) ≤ 1 :=
        max_le (max_le (hx_cube 0) (hx_cube 1)) (hx_cube 2)
      have hSup_ge : 1 ≤ max (max (|x 0|) (|x 1|)) (|x 2|) := by
        by_contra hlt_neg
        have hlt : max (max (|x 0|) (|x 1|)) (|x 2|) < 1 := lt_of_not_ge hlt_neg
        rcases max_lt_iff.mp hlt with ⟨h01, h2⟩
        rcases max_lt_iff.mp h01 with ⟨h0, h1⟩
        apply hx_not_open
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hy2_eq : (fc1HalfCubeToPyr x) 2 = 1 := by
        rw [hPyrZ_eq_sup x hx2]
        linarith
      exact ⟨fc1HalfCubeToPyr x, ⟨hMaps_fwd hx_plus, hy2_eq⟩, hLeft_H x hx_plus⟩

  exact ⟨hCont_fwd, hCont_inv, hMaps_fwd, hMaps_inv, hLeft_H, hRight_P,
    hZero, hImg_Walls, hImg_Top, hPA_inv, planes_U, lin_U, hLin_U⟩


theorem fc1_pyr_cone_star_top_homeo_and_bdry : ∀ (K : ZHCombMan3), IsFC1CombMan3 K →
    ∀ (v : Fin K.n), (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
    ∀ (Φ : ℝ × ℝ → (Fin K.n → ℝ)),
      let lkTris := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})
      ContinuousOn Φ (closedSquare2 1) →
      Set.InjOn Φ (closedSquare2 1) →
      Φ '' (closedSquare2 1) = surf2Carrier K.n lkTris →
      (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier K.n lkTris ↔ max (|p.1|) (|p.2|) = 1) →
      ∃ Φ_inv : (Fin K.n → ℝ) → ℝ × ℝ,
        let φ_pyr := fc1PyrConePhi v Φ_inv
        let ψ_pyr := fc1PyrConePsi v Φ
        ContinuousOn Φ_inv (surf2Carrier K.n lkTris) ∧
        Set.MapsTo Φ_inv (surf2Carrier K.n lkTris) (closedSquare2 1) ∧
        (∀ p ∈ closedSquare2 1, Φ_inv (Φ p) = p) ∧
        (∀ z ∈ surf2Carrier K.n lkTris, Φ (Φ_inv z) = z) ∧
        ContinuousOn φ_pyr (K.closedStar v) ∧
        ContinuousOn ψ_pyr fc1FlatPyrPlusSet ∧
        Set.MapsTo φ_pyr (K.closedStar v) fc1FlatPyrPlusSet ∧
        Set.MapsTo ψ_pyr fc1FlatPyrPlusSet (K.closedStar v) ∧
        (∀ w ∈ K.closedStar v, ψ_pyr (φ_pyr w) = w) ∧
        (∀ y ∈ fc1FlatPyrPlusSet, φ_pyr (ψ_pyr y) = y) ∧
        φ_pyr (Pi.single v 1) = 0 ∧
        φ_pyr '' (K.closedStar v ∩ K.bdryCarrier) =
          {y : R3 | y ∈ fc1FlatPyrPlusSet ∧ max (|y 0|) (|y 1|) = y 2} ∧
        φ_pyr '' {w ∈ K.closedStar v | w v = 0} =
          {y : R3 | y ∈ fc1FlatPyrPlusSet ∧ y 2 = 1} :=
by
  classical
  intro K hFC1 v hv_bdry Φ lkTris hCont_Φ hInj_Φ hImg_Φ hBdry_Φ
  let Q : Set (ℝ × ℝ) := closedSquare2 1
  let S_lk : Set (Fin K.n → ℝ) := surf2Carrier K.n lkTris
  have hΦ_mem : ∀ p ∈ Q, Φ p ∈ S_lk := by
    intro p hp
    change Φ p ∈ surf2Carrier K.n lkTris
    rw [← hImg_Φ]
    exact ⟨p, hp, rfl⟩

  
  have hQ_eq : Q = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext ⟨a, b⟩
    simp only [Q, closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hComp_Q : IsCompact Q := by
    rw [hQ_eq]
    exact isCompact_Icc.prod isCompact_Icc
  have : CompactSpace ↥Q := isCompact_iff_compactSpace.mp hComp_Q
  let f_sub : ↥Q → ↥S_lk := fun p => ⟨Φ p.1, hΦ_mem p.1 p.2⟩
  have hBij_sub : Function.Bijective f_sub := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ hEq
      exact Subtype.ext (hInj_Φ p₁.2 p₂.2 (Subtype.ext_iff.mp hEq))
    · rintro ⟨z, hz⟩
      have hz' : z ∈ Φ '' Q := by rwa [hImg_Φ]
      rcases hz' with ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  let e_Φ : ↥Q ≃ ↥S_lk := Equiv.ofBijective f_sub hBij_sub
  have hCont_dom : Continuous (Q.domRestrict Φ) :=
    continuousOn_iff_continuous_domRestrict.mp hCont_Φ
  have hCont_e : Continuous ⇑e_Φ := by
    change Continuous f_sub
    exact hCont_dom.subtype_mk _
  have hCont_esymm : Continuous ⇑e_Φ.symm :=
    hCont_e.continuous_symm_of_equiv_compact_to_t2
  let Φ_inv : (Fin K.n → ℝ) → ℝ × ℝ := fun z =>
    if hz : z ∈ S_lk then (e_Φ.symm ⟨z, hz⟩).1 else (0, 0)

  have hC1 : ContinuousOn Φ_inv S_lk := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hDomEq : S_lk.domRestrict Φ_inv = fun z : ↥S_lk => (e_Φ.symm z).1 := by
      funext ⟨z, hz⟩
      change (if hz' : z ∈ S_lk then (e_Φ.symm ⟨z, hz'⟩).1 else (0, 0)) = (e_Φ.symm ⟨z, hz⟩).1
      simp only [hz, ↓reduceDIte]
    rw [hDomEq]
    exact continuous_subtype_val.comp hCont_esymm

  have hC2 : Set.MapsTo Φ_inv S_lk Q := by
    intro z hz
    dsimp [Φ_inv]
    simp only [hz, ↓reduceDIte]
    exact (e_Φ.symm ⟨z, hz⟩).2

  have hC3 : ∀ p ∈ Q, Φ_inv (Φ p) = p := by
    intro p hp
    have hz : Φ p ∈ S_lk := hΦ_mem p hp
    have hSubEq : (⟨Φ p, hz⟩ : ↥S_lk) = e_Φ ⟨p, hp⟩ := Subtype.ext rfl
    dsimp [Φ_inv]
    simp only [hz, ↓reduceDIte, hSubEq]
    exact congrArg Subtype.val (e_Φ.symm_apply_apply ⟨p, hp⟩)

  have hC4 : ∀ z ∈ S_lk, Φ (Φ_inv z) = z := by
    intro z hz
    dsimp [Φ_inv]
    simp only [hz, ↓reduceDIte]
    exact Subtype.ext_iff.mp (e_Φ.apply_symm_apply ⟨z, hz⟩)

  
  let e_v : Fin K.n → ℝ := Pi.single v (1 : ℝ)
  let z_ray : (Fin K.n → ℝ) → (Fin K.n → ℝ) :=
    fun w => (1 - w v)⁻¹ • (w - w v • e_v)

  have hEv_v : e_v v = 1 := by simp [e_v]
  have hEv_ne : ∀ {i : Fin K.n}, i ≠ v → e_v i = 0 :=
    fun h => by simp [e_v, h]
  have hEv_nn : ∀ i : Fin K.n, 0 ≤ e_v i := by
    intro i
    by_cases h : i = v
    · rw [h, hEv_v]; norm_num
    · rw [hEv_ne h]
  have hEv_sum : ∑ i : Fin K.n, e_v i = 1 := by
    rw [Finset.sum_eq_single v]
    · exact hEv_v
    · intro i _ hne
      exact hEv_ne hne
    · intro hv_not
      exact absurd (Finset.mem_univ v) hv_not
  have hSingleMem : ∀ S_fin : Finset (Fin K.n), v ∈ S_fin → e_v ∈ zhSimplexCarrier K.n S_fin := by
    intro S_fin hvS
    refine ⟨hEv_nn, hEv_sum, ?_⟩
    intro i hiS
    exact hEv_ne (fun hEq => hiS (hEq ▸ hvS))
  have hEv_star_bdry : e_v ∈ K.closedStar v ∧ e_v ∈ K.bdryCarrier := by
    obtain ⟨t₀, ht₀, hv_t₀⟩ := hFC1.2.2.2.1 v
    obtain ⟨f₀, hf₀, hv_f₀⟩ := hv_bdry
    exact ⟨⟨t₀, ht₀, hv_t₀, hSingleMem (zhTetFinset t₀) hv_t₀⟩,
           ⟨f₀, hf₀, hSingleMem f₀ hv_f₀⟩⟩

  have hSimplexDecomp : ∀ (S_fin : Finset (Fin K.n)) (w : Fin K.n → ℝ),
      w ∈ zhSimplexCarrier K.n S_fin →
      (0 ≤ 1 - w v ∧ 1 - w v ≤ 1) ∧
      (1 - w v = 0 → w = e_v) ∧
      (0 < 1 - w v →
        z_ray w ∈ simplexCarrier K.n (S_fin \ {v}) ∧
        w v • e_v + (1 - w v) • z_ray w = w) := by
    intro S_fin w ⟨hw_nn, hw_sum, hw_supp⟩
    have hwv_nn : 0 ≤ w v := hw_nn v
    have hwv_le1 : w v ≤ 1 := by
      rw [← hw_sum]
      exact Finset.single_le_sum (fun i _ => hw_nn i) (Finset.mem_univ v)
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro hs0
      have hwv1 : w v = 1 := by linarith
      have hEraseSum : ∑ i ∈ Finset.univ.erase v, w i = 0 := by
        have hAdd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
        linarith
      have hEraseZero : ∀ i ∈ Finset.univ.erase v, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw_nn i)).mp hEraseSum
      ext i
      by_cases hiv : i = v
      · rw [hiv, hwv1, hEv_v]
      · rw [hEraseZero i (Finset.mem_erase.mpr ⟨hiv, Finset.mem_univ i⟩), hEv_ne hiv]
    · intro hs_pos
      have hs_ne : 1 - w v ≠ 0 := ne_of_gt hs_pos
      have hsinv_nn : 0 ≤ (1 - w v)⁻¹ := inv_nonneg.mpr (le_of_lt hs_pos)
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        dsimp [z_ray]
        by_cases hiv : i = v
        · rw [hiv, hEv_v]
          have hsub0 : w v - w v * 1 = 0 := by ring
          rw [hsub0, mul_zero]
        · simp only [hEv_ne hiv, mul_zero, sub_zero]
          exact mul_nonneg hsinv_nn (hw_nn i)
      · change ∑ i : Fin K.n, (1 - w v)⁻¹ * (w i - w v * e_v i) = 1
        simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hEv_sum,
          mul_one]
        exact inv_mul_cancel₀ hs_ne
      · intro i hi_not
        dsimp [z_ray]
        by_cases hiv : i = v
        · rw [hiv]
          simp [hEv_v]
        · have hi_notS : i ∉ S_fin := fun hiS =>
            hi_not (Finset.mem_sdiff.mpr ⟨hiS, Finset.notMem_singleton.mpr hiv⟩)
          simp [hw_supp i hi_notS, hEv_ne hiv]
      · dsimp [z_ray]
        rw [smul_inv_smul₀ hs_ne, add_sub_cancel]

  have hSimplexJoin : ∀ (S_fin : Finset (Fin K.n)), v ∈ S_fin →
      ∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
      ∀ (z : Fin K.n → ℝ), z ∈ simplexCarrier K.n (S_fin \ {v}) →
      let w := (1 - s) • e_v + s • z
      w ∈ zhSimplexCarrier K.n S_fin ∧
      1 - w v = s ∧
      (0 < s → z_ray w = z) := by
    intro S_fin hvS s hs0 hs1 z ⟨hz_nn, hz_sum, hz_supp⟩
    dsimp only
    have hzv : z v = 0 :=
      hz_supp v (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self v))
    have hwv : ((1 - s) • e_v + s • z) v = 1 - s := by
      simp [hEv_v, hzv]
    refine ⟨⟨?_, ?_, ?_⟩, by linarith, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (hEv_nn i)) (mul_nonneg hs0 (hz_nn i))
    · change ∑ i : Fin K.n, ((1 - s) * e_v i + s * z i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hEv_sum, hz_sum]
      ring
    · intro i hi_notS
      have hiv : i ≠ v := fun hEq => hi_notS (hEq ▸ hvS)
      have hi_not_sdiff : i ∉ S_fin \ {v} := fun hMem => hi_notS (Finset.mem_sdiff.mp hMem).1
      simp [hEv_ne hiv, hz_supp i hi_not_sdiff]
    · intro hs_pos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have h1wv : 1 - ((1 - s) • e_v + s • z) v = s := by linarith
      have hSub : ((1 - s) • e_v + s • z) - (((1 - s) • e_v + s • z) v) • e_v = s • z := by
        rw [hwv, add_sub_cancel_left]
      dsimp only [z_ray]
      rw [h1wv, hSub, inv_smul_smul₀ hs_ne]

  obtain ⟨_hDisk, hBdryEdgesIff, hNoChords⟩ := (hFC1.2.2.2.2.2.2 v).2 hv_bdry

  have hLk_props : ∀ z ∈ S_lk, z v = 0 ∧ ∀ i : Fin K.n, 0 ≤ z i ∧ z i ≤ 1 := by
    rintro z ⟨f, hf_lk, hz_nn, hz_sum, hz_supp⟩
    rcases List.mem_map.mp hf_lk with ⟨t, _, rfl⟩
    have hzv : z v = 0 :=
      hz_supp v (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self v))
    refine ⟨hzv, fun i => ⟨hz_nn i, ?_⟩⟩
    rw [← hz_sum]
    exact Finset.single_le_sum (fun j _ => hz_nn j) (Finset.mem_univ i)

  have hBdrySubLk : surf2BdryCarrier K.n lkTris ⊆ S_lk := by
    rintro z ⟨e, he_bdry, hz_nn, hz_sum, hz_supp⟩
    have he_edge : e ∈ surf2Edges K.n lkTris := (Finset.mem_filter.mp he_bdry).1
    obtain ⟨_, _, f, hf_lk, hef⟩ := Finset.mem_filter.mp he_edge
    exact ⟨f, hf_lk, hz_nn, hz_sum, fun i hi_notf => hz_supp i (fun hie => hi_notf (hef hie))⟩

  have hStarDecomp : ∀ w ∈ K.closedStar v,
      (0 ≤ 1 - w v ∧ 1 - w v ≤ 1) ∧
      (1 - w v = 0 → w = e_v) ∧
      (0 < 1 - w v →
        z_ray w ∈ S_lk ∧ w v • e_v + (1 - w v) • z_ray w = w) := by
    rintro w ⟨t, ht, hv_t, hw_t⟩
    obtain ⟨hbds, hapex, hray⟩ := hSimplexDecomp (zhTetFinset t) w hw_t
    refine ⟨hbds, hapex, fun hs_pos => ?_⟩
    obtain ⟨hz_mem, hrec⟩ := hray hs_pos
    have hMem_lk : zhTetFinset t \ {v} ∈ lkTris :=
      List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hv_t⟩, rfl⟩
    exact ⟨⟨zhTetFinset t \ {v}, hMem_lk, hz_mem⟩, hrec⟩

  have hStarJoin : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ z ∈ S_lk,
      let w := (1 - s) • e_v + s • z
      w ∈ K.closedStar v ∧ 1 - w v = s ∧ (0 < s → z_ray w = z) := by
    rintro s hs0 hs1 z ⟨f, hf_lk, hz_f⟩
    rcases List.mem_map.mp hf_lk with ⟨t, ht_filt, rfl⟩
    obtain ⟨ht, hv_dec⟩ := List.mem_filter.mp ht_filt
    have hv_t : v ∈ zhTetFinset t := of_decide_eq_true hv_dec
    obtain ⟨hw_t, h1wv, hray⟩ := hSimplexJoin (zhTetFinset t) hv_t s hs0 hs1 z hz_f
    exact ⟨⟨t, ht, hv_t, hw_t⟩, h1wv, hray⟩

  have hBdryStarDecomp : ∀ w ∈ K.closedStar v ∩ K.bdryCarrier,
      0 < 1 - w v → z_ray w ∈ surf2BdryCarrier K.n lkTris := by
    intro w hw hs_pos
    rw [hNoChords] at hw
    rcases hw with ⟨f_b, hf_bdry, hv_fb, hw_fb⟩
    let e : Finset (Fin K.n) := f_b \ {v}
    have he_erase : e = f_b.erase v := Finset.sdiff_singleton_eq_erase v f_b
    have he_card : e.card = 2 := by
      rw [he_erase, Finset.card_erase_of_mem hv_fb, hf_bdry.1]
    have hv_not_e : v ∉ e := Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self v)
    have hIns : insert v e = f_b := by
      rw [he_erase, Finset.insert_erase hv_fb]
    have he_bdry : e ∈ surf2BdryEdges K.n lkTris :=
      (hBdryEdgesIff e).mpr ⟨he_card, hv_not_e, hIns.symm ▸ hf_bdry⟩
    exact ⟨e, he_bdry, ((hSimplexDecomp f_b w hw_fb).2.2 hs_pos).1⟩

  have hBdryStarJoin : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
      ∀ z ∈ surf2BdryCarrier K.n lkTris,
      (1 - s) • e_v + s • z ∈ K.closedStar v ∩ K.bdryCarrier := by
    rintro s hs0 hs1 z ⟨e, he_bdry, hz_e⟩
    obtain ⟨_, hv_not_e, hf_bdry⟩ := (hBdryEdgesIff e).mp he_bdry
    let f_b : Finset (Fin K.n) := insert v e
    have hv_fb : v ∈ f_b := Finset.mem_insert_self v e
    have hSdiff : f_b \ {v} = e := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hv_not_e]
    have hz_fb : z ∈ simplexCarrier K.n (f_b \ {v}) := hSdiff.symm ▸ hz_e
    have hw_fb : (1 - s) • e_v + s • z ∈ zhSimplexCarrier K.n f_b :=
      (hSimplexJoin f_b hv_fb s hs0 hs1 z hz_fb).1
    rw [hNoChords]
    exact ⟨f_b, hf_bdry, hv_fb, hw_fb⟩

  
  let φ_pyr : (Fin K.n → ℝ) → R3 := fc1PyrConePhi v Φ_inv
  let ψ_pyr : R3 → (Fin K.n → ℝ) := fc1PyrConePsi v Φ

  have hMkR3_id : ∀ y : R3, BraidClosure.mkR3 (y 0) (y 1) (y 2) = y := by
    intro y
    ext i
    fin_cases i <;> rfl

  have hPyr_zero_of_y2_zero : ∀ y ∈ fc1FlatPyrPlusSet, y 2 = 0 → y = 0 := by
    rintro y ⟨_, _, hmax⟩ hy2
    have h0_le : |y 0| ≤ 0 := le_trans (le_max_left _ _) (hy2 ▸ hmax)
    have h1_le : |y 1| ≤ 0 := le_trans (le_max_right _ _) (hy2 ▸ hmax)
    have hy0 : y 0 = 0 := abs_eq_zero.mp (le_antisymm h0_le (abs_nonneg _))
    have hy1 : y 1 = 0 := abs_eq_zero.mp (le_antisymm h1_le (abs_nonneg _))
    rw [← hMkR3_id y, hy0, hy1, hy2]
    ext i
    fin_cases i <;> rfl

  have h0_mem_pyr : (0 : R3) ∈ fc1FlatPyrPlusSet := by
    refine ⟨?_, ?_, ?_⟩
    · change (0 : ℝ) ≤ (0 : R3) 2; simp
    · change (0 : R3) 2 ≤ 1; simp
    · change max (|(0 : R3) 0|) (|(0 : R3) 1|) ≤ (0 : R3) 2; simp

  have hC11 : φ_pyr e_v = 0 := by
    dsimp only [φ_pyr, fc1PyrConePhi]
    have hs0 : 1 - e_v v ≤ 0 := by rw [hEv_v]; norm_num
    simp only [hs0, ↓reduceIte]

  have hC7_C9 : ∀ w ∈ K.closedStar v,
      φ_pyr w ∈ fc1FlatPyrPlusSet ∧ ψ_pyr (φ_pyr w) = w := by
    intro w hw
    obtain ⟨⟨hs0, hs1⟩, hapex, hray⟩ := hStarDecomp w hw
    rcases eq_or_lt_of_le hs0 with hs_eq0 | hs_pos
    · have hs_le0 : 1 - w v ≤ 0 := le_of_eq hs_eq0.symm
      have hφ0 : φ_pyr w = 0 := by
        dsimp only [φ_pyr, fc1PyrConePhi]
        simp only [hs_le0, ↓reduceIte]
      refine ⟨hφ0 ▸ h0_mem_pyr, ?_⟩
      rw [hφ0]
      dsimp only [ψ_pyr, fc1PyrConePsi]
      have h02 : (0 : R3) 2 ≤ 0 := by simp
      simp only [h02, ↓reduceIte]
      exact (hapex hs_eq0.symm).symm
    · have hs_not_le0 : ¬ (1 - w v ≤ 0) := not_le.mpr hs_pos
      have hs_ne : 1 - w v ≠ 0 := ne_of_gt hs_pos
      obtain ⟨hz_lk, hrec⟩ := hray hs_pos
      let p := Φ_inv (z_ray w)
      have hp_Q : p ∈ Q := hC2 hz_lk
      have hΦp : Φ p = z_ray w := hC4 (z_ray w) hz_lk
      have hφ_eq : φ_pyr w = BraidClosure.mkR3 ((1 - w v) * p.1) ((1 - w v) * p.2) (1 - w v) := by
        dsimp only [φ_pyr, fc1PyrConePhi, z_ray, e_v, p]
        simp only [hs_not_le0, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hφ_eq]
        refine ⟨hs0, hs1, ?_⟩
        change max (|(1 - w v) * p.1|) (|(1 - w v) * p.2|) ≤ 1 - w v
        rw [abs_mul, abs_mul, abs_of_pos hs_pos]
        exact max_le
          (by nlinarith [hp_Q.1])
          (by nlinarith [hp_Q.2])
      · rw [hφ_eq]
        dsimp only [ψ_pyr, fc1PyrConePsi]
        change (if (1 - w v) ≤ 0 then e_v
          else (1 - (1 - w v)) • e_v +
            (1 - w v) • Φ ((1 - w v)⁻¹ * ((1 - w v) * p.1),
                           (1 - w v)⁻¹ * ((1 - w v) * p.2))) = w
        simp only [hs_not_le0, ↓reduceIte]
        rw [inv_mul_cancel_left₀ hs_ne, inv_mul_cancel_left₀ hs_ne]
        have h1s : 1 - (1 - w v) = w v := by ring
        rw [h1s, Prod.mk.eta, hΦp]
        exact hrec

  have hC7 : Set.MapsTo φ_pyr (K.closedStar v) fc1FlatPyrPlusSet :=
    fun w hw => (hC7_C9 w hw).1
  have hC9 : ∀ w ∈ K.closedStar v, ψ_pyr (φ_pyr w) = w :=
    fun w hw => (hC7_C9 w hw).2

  have hPyrRayInQ : ∀ y ∈ fc1FlatPyrPlusSet, 0 < y 2 →
      ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1) ∈ Q := by
    rintro y ⟨_, _, hmax⟩ hy_pos
    have hy_ne : y 2 ≠ 0 := ne_of_gt hy_pos
    have hy_inv_pos : 0 < (y 2)⁻¹ := inv_pos.mpr hy_pos
    have h0_le : |y 0| ≤ y 2 := le_trans (le_max_left _ _) hmax
    have h1_le : |y 1| ≤ y 2 := le_trans (le_max_right _ _) hmax
    refine ⟨?_, ?_⟩
    · change |(y 2)⁻¹ * y 0| ≤ 1
      rw [abs_mul, abs_of_pos hy_inv_pos]
      calc (y 2)⁻¹ * |y 0| ≤ (y 2)⁻¹ * y 2 := mul_le_mul_of_nonneg_left h0_le (le_of_lt hy_inv_pos)
        _ = 1 := inv_mul_cancel₀ hy_ne
    · change |(y 2)⁻¹ * y 1| ≤ 1
      rw [abs_mul, abs_of_pos hy_inv_pos]
      calc (y 2)⁻¹ * |y 1| ≤ (y 2)⁻¹ * y 2 := mul_le_mul_of_nonneg_left h1_le (le_of_lt hy_inv_pos)
        _ = 1 := inv_mul_cancel₀ hy_ne

  have hC8_C10 : ∀ y ∈ fc1FlatPyrPlusSet,
      ψ_pyr y ∈ K.closedStar v ∧ φ_pyr (ψ_pyr y) = y := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with hy_eq0 | hy_pos
    · have hy0 : y = 0 := hPyr_zero_of_y2_zero y hy hy_eq0.symm
      subst hy0
      have hψ0 : ψ_pyr 0 = e_v := by
        dsimp only [ψ_pyr, fc1PyrConePsi, e_v]
        have h02 : (0 : R3) 2 ≤ 0 := by simp
        simp only [h02, ↓reduceIte]
      rw [hψ0]
      exact ⟨hEv_star_bdry.1, hC11⟩
    · have hy_not_le0 : ¬ (y 2 ≤ 0) := not_le.mpr hy_pos
      have hy_ne : y 2 ≠ 0 := ne_of_gt hy_pos
      let q : ℝ × ℝ := ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1)
      have hq_Q : q ∈ Q := hPyrRayInQ y hy hy_pos
      have hz_lk : Φ q ∈ S_lk := hΦ_mem q hq_Q
      have hΦinv_z : Φ_inv (Φ q) = q := hC3 q hq_Q
      have hψ_eq : ψ_pyr y = (1 - y 2) • e_v + y 2 • Φ q := by
        dsimp only [ψ_pyr, fc1PyrConePsi, e_v, q]
        simp only [hy_not_le0, ↓reduceIte]
      obtain ⟨hw_star, h1wv, hray⟩ := hStarJoin (y 2) hy.1 hy.2.1 (Φ q) hz_lk
      rw [hψ_eq]
      refine ⟨hw_star, ?_⟩
      dsimp only [φ_pyr, fc1PyrConePhi]
      change (if (1 - ((1 - y 2) • e_v + y 2 • Φ q) v) ≤ 0 then (0 : R3)
        else
          let s := 1 - ((1 - y 2) • e_v + y 2 • Φ q) v
          let p := Φ_inv (z_ray ((1 - y 2) • e_v + y 2 • Φ q))
          BraidClosure.mkR3 (s * p.1) (s * p.2) s) = y
      rw [h1wv]
      simp only [hy_not_le0, ↓reduceIte]
      rw [hray hy_pos, hΦinv_z]
      dsimp only [q]
      rw [mul_inv_cancel_left₀ hy_ne, mul_inv_cancel_left₀ hy_ne, hMkR3_id]

  have hC8 : Set.MapsTo ψ_pyr fc1FlatPyrPlusSet (K.closedStar v) :=
    fun y hy => (hC8_C10 y hy).1
  have hC10 : ∀ y ∈ fc1FlatPyrPlusSet, φ_pyr (ψ_pyr y) = y :=
    fun y hy => (hC8_C10 y hy).2

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun y : R3 => y i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hC6 : ContinuousOn ψ_pyr fc1FlatPyrPlusSet := by
    intro y₀ hy₀
    rcases eq_or_lt_of_le hy₀.1 with hy₀_eq0 | hy₀_pos
    · have hy₀_zero : y₀ = 0 := hPyr_zero_of_y2_zero y₀ hy₀ hy₀_eq0.symm
      subst hy₀_zero
      have hψ0 : ψ_pyr 0 = e_v := by
        dsimp only [ψ_pyr, fc1PyrConePsi, e_v]
        have h02 : (0 : R3) 2 ≤ 0 := by simp
        simp only [h02, ↓reduceIte]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε, hε, ?_⟩
      intro y hy hdist
      rw [hψ0]
      by_cases hy2_le : y 2 ≤ 0
      · have hψy : ψ_pyr y = e_v := by
          dsimp only [ψ_pyr, fc1PyrConePsi, e_v]
          simp only [hy2_le, ↓reduceIte]
        rw [hψy, dist_self]
        exact hε
      · have hy2_pos : 0 < y 2 := not_le.mp hy2_le
        let q : ℝ × ℝ := ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1)
        have hq_Q : q ∈ Q := hPyrRayInQ y hy hy2_pos
        let z : Fin K.n → ℝ := Φ q
        have hz_lk : z ∈ S_lk := hΦ_mem q hq_Q
        obtain ⟨hzv, hz_bds⟩ := hLk_props z hz_lk
        have hψy_diff : ψ_pyr y - e_v = y 2 • (z - e_v) := by
          dsimp only [ψ_pyr, fc1PyrConePsi]
          simp only [hy2_le, ↓reduceIte]
          ext i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_v, z, q]
          ring
        have hNorm_ze : ‖z - e_v‖ ≤ 1 := by
          refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
          rw [Pi.sub_apply, Real.norm_eq_abs]
          by_cases hiv : i = v
          · rw [hiv, hzv, hEv_v]; norm_num
          · rw [hEv_ne hiv, sub_zero, abs_of_nonneg (hz_bds i).1]
            exact (hz_bds i).2
        have hy2_le_norm : y 2 ≤ ‖y‖ := by
          have hcoord : |y 2| ≤ ‖y‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 2
          exact le_trans (le_abs_self _) hcoord
        rw [dist_eq_norm, hψy_diff, norm_smul, Real.norm_of_nonneg (le_of_lt hy2_pos)]
        rw [dist_zero_right] at hdist
        calc y 2 * ‖z - e_v‖ ≤ y 2 * 1 := mul_le_mul_of_nonneg_left hNorm_ze (le_of_lt hy2_pos)
          _ = y 2 := mul_one _
          _ ≤ ‖y‖ := hy2_le_norm
          _ < ε := hdist
    · let U_pos : Set R3 := {y : R3 | 0 < y 2}
      have hOpen_Upos : IsOpen U_pos := isOpen_lt continuous_const (hCont_coord 2)
      let S_pos : Set R3 := fc1FlatPyrPlusSet ∩ U_pos
      have hy2_ne : ∀ y ∈ S_pos, y 2 ≠ 0 := fun y hy => ne_of_gt hy.2
      let q_fn : R3 → ℝ × ℝ := fun y => ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1)
      have hCont_q : ContinuousOn q_fn S_pos :=
        (((hCont_coord 2).continuousOn.inv₀ hy2_ne).mul (hCont_coord 0).continuousOn).prodMk
          (((hCont_coord 2).continuousOn.inv₀ hy2_ne).mul (hCont_coord 1).continuousOn)
      have hMaps_q : Set.MapsTo q_fn S_pos Q := fun y hy => hPyrRayInQ y hy.1 hy.2
      let f_pos : R3 → (Fin K.n → ℝ) :=
        fun y => (1 - y 2) • e_v + y 2 • Φ (q_fn y)
      have hCont_fpos : ContinuousOn f_pos S_pos :=
        ((continuousOn_const.sub (hCont_coord 2).continuousOn).smul continuousOn_const).add
          ((hCont_coord 2).continuousOn.smul (hCont_Φ.comp hCont_q hMaps_q))
      have hEq_fpos : Set.EqOn ψ_pyr f_pos S_pos := by
        intro y hy
        dsimp only [ψ_pyr, fc1PyrConePsi, f_pos, q_fn, e_v]
        have hnot : ¬ (y 2 ≤ 0) := not_le.mpr hy.2
        simp only [hnot, ↓reduceIte]
      exact (continuousWithinAt_inter (hOpen_Upos.mem_nhds hy₀_pos)).mp
        ((hCont_fpos.congr hEq_fpos).continuousWithinAt ⟨hy₀, hy₀_pos⟩)

  have hC5 : ContinuousOn φ_pyr (K.closedStar v) := by
    intro w₀ hw₀
    obtain ⟨⟨hs₀_nn, _⟩, _, _⟩ := hStarDecomp w₀ hw₀
    rcases eq_or_lt_of_le hs₀_nn with hs₀_eq0 | hs₀_pos
    · have hw₀_v : w₀ v = 1 := by linarith
      have hφ_w₀ : φ_pyr w₀ = 0 := by
        dsimp only [φ_pyr, fc1PyrConePhi]
        have hs0_le : 1 - w₀ v ≤ 0 := by linarith
        simp only [hs0_le, ↓reduceIte]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / 3, by linarith, ?_⟩
      intro w hw hdist
      rw [hφ_w₀, dist_zero_right]
      let y : R3 := φ_pyr w
      have hy_pyr : y ∈ fc1FlatPyrPlusSet := hC7 hw
      have hy2_le_s : y 2 ≤ 1 - w v := by
        obtain ⟨⟨hs_nn, _⟩, _, _⟩ := hStarDecomp w hw
        dsimp only [y, φ_pyr, fc1PyrConePhi]
        split_ifs with hs_le
        · change (0 : R3) 2 ≤ 1 - w v
          simpa using hs_nn
        · exact le_rfl
      have hy2_nn : 0 ≤ y 2 := hy_pyr.1
      have hy0_abs : |y 0| ≤ y 2 := le_trans (le_max_left _ _) hy_pyr.2.2
      have hy1_abs : |y 1| ≤ y 2 := le_trans (le_max_right _ _) hy_pyr.2.2
      have hNorm_y : ‖y‖ ≤ 2 * y 2 := by
        have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin 3, ‖y.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) y
        rw [Fin.sum_univ_three] at hnorm_sq
        have h0' : ‖y.ofLp 0‖ ^ 2 = |y 0| ^ 2 := by simp [Real.norm_eq_abs]
        have h1' : ‖y.ofLp 1‖ ^ 2 = |y 1| ^ 2 := by simp [Real.norm_eq_abs]
        have h2' : ‖y.ofLp 2‖ ^ 2 = |y 2| ^ 2 := by simp [Real.norm_eq_abs]
        have hsq0 : |y 0| ^ 2 ≤ (y 2) ^ 2 := by nlinarith [abs_nonneg (y 0)]
        have hsq1 : |y 1| ^ 2 ≤ (y 2) ^ 2 := by nlinarith [abs_nonneg (y 1)]
        have hsq2 : |y 2| ^ 2 = (y 2) ^ 2 := sq_abs (y 2)
        have hnn : 0 ≤ ‖y‖ := norm_nonneg y
        nlinarith
      have hs_lt : 1 - w v < ε / 3 := by
        have hcoord : |w v - w₀ v| ≤ ‖w - w₀‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (w - w₀) v
        rw [dist_eq_norm] at hdist
        have h1w : 1 - w v ≤ |w v - w₀ v| := by
          rw [hw₀_v, abs_sub_comm]
          exact le_abs_self (1 - w v)
        linarith
      change ‖y‖ < ε
      linarith
    · let W_pos : Set (Fin K.n → ℝ) := {w : Fin K.n → ℝ | 0 < 1 - w v}
      have hOpen_Wpos : IsOpen W_pos :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_apply v))
      let T_pos : Set (Fin K.n → ℝ) := K.closedStar v ∩ W_pos
      let s_fn : (Fin K.n → ℝ) → ℝ := fun w => 1 - w v
      have hCont_s : ContinuousOn s_fn T_pos :=
        continuousOn_const.sub (continuous_apply v).continuousOn
      have hs_ne : ∀ w ∈ T_pos, s_fn w ≠ 0 := fun w hw => ne_of_gt hw.2
      have hCont_zray : ContinuousOn z_ray T_pos :=
        (hCont_s.inv₀ hs_ne).smul
          (continuousOn_id.sub ((continuous_apply v).continuousOn.smul continuousOn_const))
      have hMaps_zray : Set.MapsTo z_ray T_pos S_lk :=
        fun w hw => ((hStarDecomp w hw.1).2.2 hw.2).1
      let p_fn : (Fin K.n → ℝ) → ℝ × ℝ := fun w => Φ_inv (z_ray w)
      have hCont_p : ContinuousOn p_fn T_pos := hC1.comp hCont_zray hMaps_zray
      let g_pos : (Fin K.n → ℝ) → R3 :=
        fun w => BraidClosure.mkR3 (s_fn w * (p_fn w).1) (s_fn w * (p_fn w).2) (s_fn w)
      have hCont_gpos : ContinuousOn g_pos T_pos := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn ?_
        rw [continuousOn_pi]
        intro i
        fin_cases i
        · exact hCont_s.mul (continuous_fst.comp_continuousOn hCont_p)
        · exact hCont_s.mul (continuous_snd.comp_continuousOn hCont_p)
        · exact hCont_s
      have hEq_gpos : Set.EqOn φ_pyr g_pos T_pos := by
        intro w hw
        dsimp only [φ_pyr, fc1PyrConePhi, g_pos, s_fn, p_fn, z_ray, e_v]
        have hnot : ¬ (1 - w v ≤ 0) := not_le.mpr hw.2
        simp only [hnot, ↓reduceIte]
      exact (continuousWithinAt_inter (hOpen_Wpos.mem_nhds hs₀_pos)).mp
        ((hCont_gpos.congr hEq_gpos).continuousWithinAt ⟨hw₀, hs₀_pos⟩)

  
  have hC12 : φ_pyr '' (K.closedStar v ∩ K.bdryCarrier) =
      {y : R3 | y ∈ fc1FlatPyrPlusSet ∧ max (|y 0|) (|y 1|) = y 2} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      have hy_pyr : φ_pyr w ∈ fc1FlatPyrPlusSet := hC7 hw.1
      obtain ⟨⟨hs0, _⟩, _, _⟩ := hStarDecomp w hw.1
      refine ⟨hy_pyr, ?_⟩
      rcases eq_or_lt_of_le hs0 with hs_eq0 | hs_pos
      · have hs_le0 : 1 - w v ≤ 0 := le_of_eq hs_eq0.symm
        have hφ0 : φ_pyr w = 0 := by
          dsimp only [φ_pyr, fc1PyrConePhi]
          simp only [hs_le0, ↓reduceIte]
        rw [hφ0]
        change max (|(0 : R3) 0|) (|(0 : R3) 1|) = (0 : R3) 2
        simp
      · have hs_not_le0 : ¬ (1 - w v ≤ 0) := not_le.mpr hs_pos
        have hz_bdry : z_ray w ∈ surf2BdryCarrier K.n lkTris := hBdryStarDecomp w hw hs_pos
        have hz_lk : z_ray w ∈ S_lk := hBdrySubLk hz_bdry
        let p := Φ_inv (z_ray w)
        have hp_Q : p ∈ Q := hC2 hz_lk
        have hΦp : Φ p = z_ray w := hC4 (z_ray w) hz_lk
        have hp_max1 : max (|p.1|) (|p.2|) = 1 :=
          (hBdry_Φ p hp_Q).mp (hΦp.symm ▸ hz_bdry)
        have hφ_eq : φ_pyr w = BraidClosure.mkR3 ((1 - w v) * p.1) ((1 - w v) * p.2) (1 - w v) := by
          dsimp only [φ_pyr, fc1PyrConePhi, z_ray, e_v, p]
          simp only [hs_not_le0, ↓reduceIte]
        rw [hφ_eq]
        change max (|(1 - w v) * p.1|) (|(1 - w v) * p.2|) = 1 - w v
        rw [abs_mul, abs_mul, abs_of_pos hs_pos, ← mul_max_of_nonneg _ _ (le_of_lt hs_pos),
          hp_max1, mul_one]
    · rintro y ⟨hy_pyr, hmax_eq⟩
      rcases eq_or_lt_of_le hy_pyr.1 with hy_eq0 | hy_pos
      · have hy0 : y = 0 := hPyr_zero_of_y2_zero y hy_pyr hy_eq0.symm
        subst hy0
        exact ⟨e_v, hEv_star_bdry, hC11⟩
      · have hy_not_le0 : ¬ (y 2 ≤ 0) := not_le.mpr hy_pos
        have hy_ne : y 2 ≠ 0 := ne_of_gt hy_pos
        have hy_inv_pos : 0 < (y 2)⁻¹ := inv_pos.mpr hy_pos
        let q : ℝ × ℝ := ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1)
        have hq_Q : q ∈ Q := hPyrRayInQ y hy_pyr hy_pos
        have hq_max1 : max (|q.1|) (|q.2|) = 1 := by
          dsimp only [q]
          rw [abs_mul, abs_mul, abs_of_pos hy_inv_pos,
            ← mul_max_of_nonneg _ _ (le_of_lt hy_inv_pos), hmax_eq, inv_mul_cancel₀ hy_ne]
        have hz_bdry : Φ q ∈ surf2BdryCarrier K.n lkTris := (hBdry_Φ q hq_Q).mpr hq_max1
        have hψ_eq : ψ_pyr y = (1 - y 2) • e_v + y 2 • Φ q := by
          dsimp only [ψ_pyr, fc1PyrConePsi, e_v, q]
          simp only [hy_not_le0, ↓reduceIte]
        have hw_mem : ψ_pyr y ∈ K.closedStar v ∩ K.bdryCarrier := by
          rw [hψ_eq]
          exact hBdryStarJoin (y 2) hy_pyr.1 hy_pyr.2.1 (Φ q) hz_bdry
        exact ⟨ψ_pyr y, hw_mem, hC10 y hy_pyr⟩

  have hC13 : φ_pyr '' {w ∈ K.closedStar v | w v = 0} =
      {y : R3 | y ∈ fc1FlatPyrPlusSet ∧ y 2 = 1} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w, ⟨hw_star, hwv0⟩, rfl⟩
      refine ⟨hC7 hw_star, ?_⟩
      dsimp only [φ_pyr, fc1PyrConePhi]
      have h1_not_le0 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      rw [hwv0, sub_zero]
      simp only [h1_not_le0, ↓reduceIte]
      rfl
    · rintro y ⟨hy_pyr, hy2_1⟩
      refine ⟨ψ_pyr y, ⟨hC8 hy_pyr, ?_⟩, hC10 y hy_pyr⟩
      have h1_not_le0 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hq_Q : (y 0, y 1) ∈ Q := by
        have hmax1 : max (|y 0|) (|y 1|) ≤ 1 := hy2_1 ▸ hy_pyr.2.2
        exact ⟨le_trans (le_max_left _ _) hmax1, le_trans (le_max_right _ _) hmax1⟩
      have hz_lk : Φ (y 0, y 1) ∈ S_lk := hΦ_mem (y 0, y 1) hq_Q
      have hψ_eq : ψ_pyr y = Φ (y 0, y 1) := by
        dsimp only [ψ_pyr, fc1PyrConePsi]
        rw [hy2_1]
        simp only [h1_not_le0, ↓reduceIte]
        simp
      rw [hψ_eq]
      exact (hLk_props (Φ (y 0, y 1)) hz_lk).1

  
  exact ⟨Φ_inv, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13⟩


theorem fc1_half_cube_pyr_cone_chart_pa : (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    ∀ (N : ℕ) (v : Fin N)
      (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N → ℝ))
      (U_fwd : R3 → R3)
      (planes_U : List (R3 × ℝ))
      (lin_U : List (R3 →ₗ[ℝ] R3)),
      IsSquareTri2 sqTris →
      ContinuousOn Φ (closedSquare2 1) →
      (∀ T ∈ sqTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) →
      Continuous U_fwd →
      Set.MapsTo U_fwd fc1HalfCubePlusSet fc1FlatPyrPlusSet →
      (∀ C : Set R3,
        (∀ p ∈ planes_U, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
        ∃ L ∈ lin_U, ∀ x ∈ C, U_fwd x = L x) →
      ContinuousOn (fc1PyrConePsi v Φ) fc1FlatPyrPlusSet →
      IsZHChartPAOn fc1HalfCubePlusSet (fc1PyrConePsi v Φ ∘ U_fwd) :=
by
  classical
  intro hCubeArr N v sqTris Φ U_fwd planes_U lin_U
    hSqTri _hCont_Φ hAff_Φ hCont_Ufwd hMaps_Ufwd hLin_U hCont_Ψpyr

  
  have hR3_ext : ∀ {u w : R3}, u 0 = w 0 → u 1 = w 1 → u 2 = w 2 → u = w := by
    intro u w h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInner : ∀ u w : R3, inner ℝ u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    intro u w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = u 0 * w 0 + u 1 * w 1 + u 2 * w 2
    ring
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have he₂_0 : e₂ 0 = 0 := rfl
  have he₂_1 : e₂ 1 = 0 := rfl
  have he₂_2 : e₂ 2 = 1 := rfl
  have hInner_e₂ : ∀ x : R3, inner ℝ e₂ x = x 2 := by
    intro x
    rw [hInner, he₂_0, he₂_1, he₂_2]
    ring
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = ∑ i : Fin 3, ‖e₂.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₂
    rw [Fin.sum_univ_three] at hsq
    have h0' : ‖e₂.ofLp 0‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
    have h1' : ‖e₂.ofLp 1‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
    have h2' : ‖e₂.ofLp 2‖ ^ 2 = 1 := by simp [e₂, BraidClosure.mkR3]
    have hnn : 0 ≤ ‖e₂‖ := norm_nonneg e₂
    nlinarith
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_inner : ∀ w : R3, Continuous (fun x : R3 => inner ℝ w x) := by
    intro w
    have hEq : (fun x : R3 => inner ℝ w x) =
        fun x : R3 => w 0 * x 0 + w 1 * x 1 + w 2 * x 2 := by
      funext x
      exact hInner w x
    rw [hEq]
    exact (((continuous_const.mul (hCont_coord 0)).add
      (continuous_const.mul (hCont_coord 1))).add
      (continuous_const.mul (hCont_coord 2)))
  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (hCont_inner p.1) continuous_const).inter ih
  have hClosed_union : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ C ∈ L, x ∈ polyCellSet C} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ C ∈ ([] : List PolyCell3), x ∈ polyCellSet C} = ∅ := by
        ext x; simp
      rw [hEq]
      exact isClosed_empty
    | cons c cs ih =>
      have hEq : {x : R3 | ∃ C ∈ c :: cs, x ∈ polyCellSet C} =
          polyCellSet c ∪ {x : R3 | ∃ C ∈ cs, x ∈ polyCellSet C} := by
        ext x
        simp [List.mem_cons, or_and_right, exists_or]
      rw [hEq]
      exact (hClosed_cell c).union ih
  have hSignInt : ∀ {S : Set R3} {x_star : R3} (p : R3 × ℝ),
      x_star ∈ interior S →
      ((∀ x ∈ S, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ S, p.2 ≤ inner ℝ p.1 x)) →
      inner ℝ p.1 x_star ≤ p.2 →
      ∀ x ∈ S, inner ℝ p.1 x ≤ p.2 := by
    intro S x_star p hx_int hDisj hx_le
    rcases hDisj with hLe | hGe
    · exact hLe
    · by_cases hw : p.1 = 0
      · intro x _
        rw [hw, inner_zero_left] at hx_le ⊢
        exact hx_le
      · exfalso
        have hw_norm : 0 < ‖p.1‖ := norm_pos_iff.mpr hw
        have hw_inner : 0 < inner ℝ p.1 p.1 := real_inner_self_pos.mpr hw
        obtain ⟨r_star, hr_star, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x_star hx_int
        let lam : ℝ := r_star / (2 * ‖p.1‖)
        have hlam_pos : 0 < lam := div_pos hr_star (by linarith)
        let z : R3 := x_star - lam • p.1
        have hz_ball : z ∈ Metric.ball x_star r_star := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : z - x_star = -(lam • p.1) := by
            dsimp [z]
            abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos)]
          have hcalc : lam * ‖p.1‖ = r_star / 2 := by
            dsimp [lam]
            have hne : ‖p.1‖ ≠ 0 := ne_of_gt hw_norm
            field_simp [hne]
          rw [hcalc]
          linarith
        have hz_S : z ∈ S := interior_subset (hBall hz_ball)
        have hz_ge : p.2 ≤ inner ℝ p.1 z := hGe z hz_S
        have hz_inner : inner ℝ p.1 z = inner ℝ p.1 x_star - lam * inner ℝ p.1 p.1 := by
          dsimp [z]
          rw [inner_sub_right, inner_smul_right]
        have hpos_prod : 0 < lam * inner ℝ p.1 p.1 := mul_pos hlam_pos hw_inner
        linarith

  
  have hBary2D_iff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ),
      q ∈ triHull2D T ↔
        ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
          q = μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 := by
    intro T q
    let S : Set (ℝ × ℝ) :=
      {p | ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        p = μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2}
    constructor
    · intro hq
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S := by
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S := by
        rintro p₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩
               p₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩ a b ha hb hab
        refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂,
          add_nonneg (mul_nonneg ha hα₀) (mul_nonneg hb hβ₀),
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hβ₁),
          add_nonneg (mul_nonneg ha hα₂) (mul_nonneg hb hβ₂),
          by nlinarith, ?_⟩
        ext <;> simp [smul_eq_mul] <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, rfl⟩
      have hConvH : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
      have hv0 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hv1 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hv2 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      by_cases hs0 : μ₁ + μ₂ = 0
      · have h1 : μ₁ = 0 := by linarith
        have h2 : μ₂ = 0 := by linarith
        have h0 : μ₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hv0
      · have hs_pos : 0 < μ₁ + μ₂ := lt_of_le_of_ne (add_nonneg hμ₁ hμ₂) (Ne.symm hs0)
        have hs_ne : μ₁ + μ₂ ≠ 0 := ne_of_gt hs_pos
        let q₁₂ : ℝ × ℝ := (μ₁ / (μ₁ + μ₂)) • T.2.1 + (μ₂ / (μ₁ + μ₂)) • T.2.2
        have hq₁₂ : q₁₂ ∈ triHull2D T := by
          refine hConvH hv1 hv2 (div_nonneg hμ₁ (le_of_lt hs_pos))
            (div_nonneg hμ₂ (le_of_lt hs_pos)) ?_
          rw [← add_div, div_self hs_ne]
        have hComb : μ₀ • T.1 + (μ₁ + μ₂) • q₁₂ ∈ triHull2D T :=
          hConvH hv0 hq₁₂ hμ₀ (le_of_lt hs_pos) (by linarith)
        have hEq : μ₀ • T.1 + (μ₁ + μ₂) • q₁₂ = μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 := by
          dsimp [q₁₂]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, add_assoc]
        rwa [← hEq]
  have hPhiBaryAff : ∀ T ∈ sqTris, ∀ μ₀ μ₁ μ₂ : ℝ,
      0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
      Φ (μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2) =
        μ₀ • Φ T.1 + μ₁ • Φ T.2.1 + μ₂ • Φ T.2.2 := by
    intro T hT μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hsum
    obtain ⟨A, hA⟩ := hAff_Φ T hT
    have hq_mem : μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 ∈ triHull2D T :=
      (hBary2D_iff T _).mpr ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, rfl⟩
    have hv0 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hv1 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hv2 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    rw [hA hq_mem, hA hv0, hA hv1, hA hv2]
    have hvadd : μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 =
        (μ₁ • (T.2.1 -ᵥ T.1) + μ₂ • (T.2.2 -ᵥ T.1)) +ᵥ T.1 := by
      have hμ₀_eq : μ₀ = 1 - μ₁ - μ₂ := by linarith
      rw [hμ₀_eq]
      ext <;> simp [vadd_eq_add, vsub_eq_sub, smul_eq_mul] <;> ring
    rw [hvadd, AffineMap.map_vadd, map_add, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
    have hμ₀_eq : μ₀ = 1 - μ₁ - μ₂ := by linarith
    rw [hμ₀_eq]
    ext i
    simp only [vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

  
  let liftTop : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 p.2 1
  let coneTet : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → Tet3 :=
    fun T => (0, liftTop T.1, liftTop T.2.1, liftTop T.2.2)
  have hConeDet_eq : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      tetDet (coneTet T) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro T
    dsimp [coneTet, liftTop, tetDet, det3Vec, det2D, BraidClosure.mkR3]
    simp only [sub_zero]
    change T.1.1 * (T.2.1.2 * 1 - 1 * T.2.2.2) -
        T.1.2 * (T.2.1.1 * 1 - 1 * T.2.2.1) +
        1 * (T.2.1.1 * T.2.2.2 - T.2.1.2 * T.2.2.1) =
      (T.2.1.1 - T.1.1) * (T.2.2.2 - T.1.2) - (T.2.1.2 - T.1.2) * (T.2.2.1 - T.1.1)
    ring
  have hInner_cross : ∀ u w y : R3, inner ℝ (crossR3 u w) y = det3Vec y u w := by
    intro u w y
    rw [hInner]
    dsimp [crossR3, BraidClosure.mkR3, det3Vec]
    change (u 1 * w 2 - u 2 * w 1) * y 0 + (u 2 * w 0 - u 0 * w 2) * y 1 +
        (u 0 * w 1 - u 1 * w 0) * y 2 =
      y 0 * (u 1 * w 2 - u 2 * w 1) - y 1 * (u 0 * w 2 - u 2 * w 0) +
        y 2 * (u 0 * w 1 - u 1 * w 0)
    ring
  have hCramer_raw : ∀ P₀ P₁ P₂ y : R3,
      (det3Vec y P₁ P₂) • P₀ + (det3Vec P₀ y P₂) • P₁ + (det3Vec P₀ P₁ y) • P₂ =
        (det3Vec P₀ P₁ P₂) • y := by
    intro P₀ P₁ P₂ y
    apply hR3_ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec] <;>
      ring
  have hDual_raw : ∀ P₀ P₁ P₂ : R3, ∀ c₁ c₂ c₃ : ℝ,
      let y := c₁ • P₀ + c₂ • P₁ + c₃ • P₂
      det3Vec y P₁ P₂ = c₁ * det3Vec P₀ P₁ P₂ ∧
      det3Vec P₀ y P₂ = c₂ * det3Vec P₀ P₁ P₂ ∧
      det3Vec P₀ P₁ y = c₃ * det3Vec P₀ P₁ P₂ := by
    intro P₀ P₁ P₂ c₁ c₂ c₃
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec] <;>
      ring
  have hConeNormals : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (y : R3),
      inner ℝ (tetNormal1 (coneTet T)) y = det3Vec y (liftTop T.2.1) (liftTop T.2.2) ∧
      inner ℝ (tetNormal2 (coneTet T)) y = det3Vec (liftTop T.1) y (liftTop T.2.2) ∧
      inner ℝ (tetNormal3 (coneTet T)) y = det3Vec (liftTop T.1) (liftTop T.2.1) y := by
    intro T y
    refine ⟨?_, ?_, ?_⟩
    · dsimp [coneTet, tetNormal1]
      rw [sub_zero, sub_zero, hInner_cross]
    · dsimp [coneTet, tetNormal2]
      rw [sub_zero, sub_zero, hInner_cross]
      dsimp [det3Vec]; ring
    · dsimp [coneTet, tetNormal3]
      rw [sub_zero, sub_zero, hInner_cross]
      dsimp [det3Vec]; ring
  have hConeTetProps : ∀ T ∈ sqTris,
      let τ := coneTet T
      0 < tetDet τ ∧
      (∀ y : R3,
        tetBary1 τ y • liftTop T.1 + tetBary2 τ y • liftTop T.2.1 + tetBary3 τ y • liftTop T.2.2 = y ∧
        y 2 = tetBary1 τ y + tetBary2 τ y + tetBary3 τ y) ∧
      (∀ c₁ c₂ c₃ : ℝ,
        let y := c₁ • liftTop T.1 + c₂ • liftTop T.2.1 + c₃ • liftTop T.2.2
        tetBary1 τ y = c₁ ∧ tetBary2 τ y = c₂ ∧ tetBary3 τ y = c₃) ∧
      (∀ y : R3,
        y ∈ polyCellSet (tetCell τ) ↔
          (0 ≤ tetBary1 τ y ∧ 0 ≤ tetBary2 τ y ∧ 0 ≤ tetBary3 τ y ∧
           tetBary1 τ y + tetBary2 τ y + tetBary3 τ y ≤ 1)) := by
    intro T hT
    set τ := coneTet T
    have hD : 0 < tetDet τ := by
      dsimp [τ]
      rw [hConeDet_eq T]
      exact hSqTri.1 T hT
    have hD_ne : tetDet τ ≠ 0 := ne_of_gt hD
    have hD_def : tetDet τ = det3Vec (liftTop T.1) (liftTop T.2.1) (liftTop T.2.2) := by
      dsimp [τ, coneTet, tetDet]
      simp only [sub_zero]
    refine ⟨hD, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨hN1, hN2, hN3⟩ := hConeNormals T y
      have hb1 : tetBary1 τ y = det3Vec y (liftTop T.2.1) (liftTop T.2.2) / tetDet τ := by
        dsimp [tetBary1]; simp only [τ, coneTet, sub_zero] at hN1 ⊢; rw [hN1]
      have hb2 : tetBary2 τ y = det3Vec (liftTop T.1) y (liftTop T.2.2) / tetDet τ := by
        dsimp [tetBary2]; simp only [τ, coneTet, sub_zero] at hN2 ⊢; rw [hN2]
      have hb3 : tetBary3 τ y = det3Vec (liftTop T.1) (liftTop T.2.1) y / tetDet τ := by
        dsimp [tetBary3]; simp only [τ, coneTet, sub_zero] at hN3 ⊢; rw [hN3]
      have hRec : tetBary1 τ y • liftTop T.1 + tetBary2 τ y • liftTop T.2.1 +
          tetBary3 τ y • liftTop T.2.2 = y := by
        rw [hb1, hb2, hb3]
        simp only [div_eq_inv_mul, mul_smul, ← smul_add]
        rw [hCramer_raw, ← hD_def, smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
      refine ⟨hRec, ?_⟩
      have h2 := congrArg (fun z : R3 => z 2) hRec
      dsimp at h2
      have hL0 : (liftTop T.1) 2 = 1 := rfl
      have hL1 : (liftTop T.2.1) 2 = 1 := rfl
      have hL2 : (liftTop T.2.2) 2 = 1 := rfl
      simp only [hL0, hL1, hL2, mul_one] at h2
      exact h2.symm
    · intro c₁ c₂ c₃
      set y := c₁ • liftTop T.1 + c₂ • liftTop T.2.1 + c₃ • liftTop T.2.2
      obtain ⟨hN1, hN2, hN3⟩ := hConeNormals T y
      obtain ⟨hD1, hD2, hD3⟩ := hDual_raw (liftTop T.1) (liftTop T.2.1) (liftTop T.2.2) c₁ c₂ c₃
      have hτ0 : τ.1 = 0 := rfl
      refine ⟨?_, ?_, ?_⟩
      · dsimp [tetBary1]; rw [hτ0, sub_zero, hN1, hD1, ← hD_def, mul_div_cancel_right₀ _ hD_ne]
      · dsimp [tetBary2]; rw [hτ0, sub_zero, hN2, hD2, ← hD_def, mul_div_cancel_right₀ _ hD_ne]
      · dsimp [tetBary3]; rw [hτ0, sub_zero, hN3, hD3, ← hD_def, mul_div_cancel_right₀ _ hD_ne]
    · intro y
      have hτ0 : τ.1 = 0 := rfl
      have hb1_mul : inner ℝ (tetNormal1 τ) y = tetBary1 τ y * tetDet τ := by
        dsimp [tetBary1]; rw [hτ0, sub_zero, div_mul_cancel₀ _ hD_ne]
      have hb2_mul : inner ℝ (tetNormal2 τ) y = tetBary2 τ y * tetDet τ := by
        dsimp [tetBary2]; rw [hτ0, sub_zero, div_mul_cancel₀ _ hD_ne]
      have hb3_mul : inner ℝ (tetNormal3 τ) y = tetBary3 τ y * tetDet τ := by
        dsimp [tetBary3]; rw [hτ0, sub_zero, div_mul_cancel₀ _ hD_ne]
      simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hτ0, inner_zero_right, zero_add,
        inner_neg_left, tetNormal0, inner_add_left, hb1_mul, hb2_mul, hb3_mul]
      constructor
      · rintro ⟨h1, h2, h3, h0⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · nlinarith
        · nlinarith
        · nlinarith
        · nlinarith
      · rintro ⟨h1, h2, h3, h0⟩
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

  have hPyrCov : ∀ y ∈ fc1FlatPyrPlusSet,
      ∃ T ∈ sqTris, y ∈ polyCellSet (tetCell (coneTet T)) := by
    have h0_sq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by simp [closedSquare2]
    rw [hSqTri.2.2] at h0_sq
    obtain ⟨T₀, hT₀, _⟩ := h0_sq
    intro y hy
    rcases hy with ⟨hy2_nn, hy2_le1, hmax_le⟩
    have hy0_abs : |y 0| ≤ y 2 := le_trans (le_max_left _ _) hmax_le
    have hy1_abs : |y 1| ≤ y 2 := le_trans (le_max_right _ _) hmax_le
    rcases eq_or_lt_of_le hy2_nn with hy2_zero | hy2_pos
    · have hy2_eq : y 2 = 0 := hy2_zero.symm
      have hy0_eq : y 0 = 0 := abs_eq_zero.mp (le_antisymm (hy2_eq ▸ hy0_abs) (abs_nonneg _))
      have hy1_eq : y 1 = 0 := abs_eq_zero.mp (le_antisymm (hy2_eq ▸ hy1_abs) (abs_nonneg _))
      have hy_zero : y = (0 : ℝ) • liftTop T₀.1 + (0 : ℝ) • liftTop T₀.2.1 + (0 : ℝ) • liftTop T₀.2.2 := by
        simp only [zero_smul, add_zero]
        exact hR3_ext hy0_eq hy1_eq hy2_eq
      obtain ⟨_, _, hDual₀, hCell₀⟩ := hConeTetProps T₀ hT₀
      obtain ⟨hb1, hb2, hb3⟩ := hDual₀ 0 0 0
      refine ⟨T₀, hT₀, (hCell₀ y).mpr ?_⟩
      rw [hy_zero, hb1, hb2, hb3]
      norm_num
    · have hy2_ne : y 2 ≠ 0 := ne_of_gt hy2_pos
      let q : ℝ × ℝ := ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1)
      have hq_sq : q ∈ closedSquare2 1 := by
        dsimp [closedSquare2, q]
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hy2_pos]
        exact ⟨(inv_mul_le_iff₀ hy2_pos).mpr (by linarith),
               (inv_mul_le_iff₀ hy2_pos).mpr (by linarith)⟩
      have hq_sq' := hq_sq
      rw [hSqTri.2.2] at hq_sq'
      obtain ⟨T, hT, hq_T⟩ := hq_sq'
      obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hq_eq⟩ := (hBary2D_iff T q).mp hq_T
      have hq0 : (y 2)⁻¹ * y 0 = μ₀ * T.1.1 + μ₁ * T.2.1.1 + μ₂ * T.2.2.1 :=
        congrArg Prod.fst hq_eq
      have hq1 : (y 2)⁻¹ * y 1 = μ₀ * T.1.2 + μ₁ * T.2.1.2 + μ₂ * T.2.2.2 :=
        congrArg Prod.snd hq_eq
      have hy_comb : y = (y 2 * μ₀) • liftTop T.1 + (y 2 * μ₁) • liftTop T.2.1 +
          (y 2 * μ₂) • liftTop T.2.2 := by
        apply hR3_ext
        · change y 0 = (y 2 * μ₀) * T.1.1 + (y 2 * μ₁) * T.2.1.1 + (y 2 * μ₂) * T.2.2.1
          calc y 0 = y 2 * ((y 2)⁻¹ * y 0) := (mul_inv_cancel_left₀ hy2_ne (y 0)).symm
            _ = y 2 * (μ₀ * T.1.1 + μ₁ * T.2.1.1 + μ₂ * T.2.2.1) := by rw [hq0]
            _ = (y 2 * μ₀) * T.1.1 + (y 2 * μ₁) * T.2.1.1 + (y 2 * μ₂) * T.2.2.1 := by ring
        · change y 1 = (y 2 * μ₀) * T.1.2 + (y 2 * μ₁) * T.2.1.2 + (y 2 * μ₂) * T.2.2.2
          calc y 1 = y 2 * ((y 2)⁻¹ * y 1) := (mul_inv_cancel_left₀ hy2_ne (y 1)).symm
            _ = y 2 * (μ₀ * T.1.2 + μ₁ * T.2.1.2 + μ₂ * T.2.2.2) := by rw [hq1]
            _ = (y 2 * μ₀) * T.1.2 + (y 2 * μ₁) * T.2.1.2 + (y 2 * μ₂) * T.2.2.2 := by ring
        · change y 2 = (y 2 * μ₀) * 1 + (y 2 * μ₁) * 1 + (y 2 * μ₂) * 1
          calc y 2 = y 2 * 1 := (mul_one _).symm
            _ = y 2 * (μ₀ + μ₁ + μ₂) := by rw [← hμsum]
            _ = (y 2 * μ₀) * 1 + (y 2 * μ₁) * 1 + (y 2 * μ₂) * 1 := by ring
      obtain ⟨_, _, hDual_T, hCell_T⟩ := hConeTetProps T hT
      obtain ⟨hb1, hb2, hb3⟩ := hDual_T (y 2 * μ₀) (y 2 * μ₁) (y 2 * μ₂)
      refine ⟨T, hT, (hCell_T y).mpr ?_⟩
      rw [hy_comb, hb1, hb2, hb3]
      exact ⟨mul_nonneg (le_of_lt hy2_pos) hμ₀,
             mul_nonneg (le_of_lt hy2_pos) hμ₁,
             mul_nonneg (le_of_lt hy2_pos) hμ₂,
             by nlinarith⟩

  
  let e_v : Fin N → ℝ := Pi.single v 1
  let coneLin : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (R3 →ₗ[ℝ] (Fin N → ℝ)) := fun T =>
    let τ := coneTet T
    { toFun := fun y =>
        (inner ℝ (tetNormal1 τ) y / tetDet τ) • (Φ T.1 - e_v) +
        (inner ℝ (tetNormal2 τ) y / tetDet τ) • (Φ T.2.1 - e_v) +
        (inner ℝ (tetNormal3 τ) y / tetDet τ) • (Φ T.2.2 - e_v)
      map_add' := fun x y => by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add] }
  let coneAff : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (R3 →ᵃ[ℝ] (Fin N → ℝ)) := fun T =>
    (coneLin T).toAffineMap + AffineMap.const ℝ R3 e_v
  have hConeAff_apply : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (y : R3),
      coneAff T y =
        tetBary1 (coneTet T) y • (Φ T.1 - e_v) +
        tetBary2 (coneTet T) y • (Φ T.2.1 - e_v) +
        tetBary3 (coneTet T) y • (Φ T.2.2 - e_v) + e_v := by
    intro T y
    dsimp [coneAff, coneLin, tetBary1, tetBary2, tetBary3, coneTet]
    simp only [sub_zero]
  have hConeAff_eq : ∀ T ∈ sqTris, ∀ y ∈ polyCellSet (tetCell (coneTet T)),
      fc1PyrConePsi v Φ y = coneAff T y := by
    intro T hT y hy
    obtain ⟨_, hRecH, _, hCell_T⟩ := hConeTetProps T hT
    obtain ⟨hRec, hHeight⟩ := hRecH y
    obtain ⟨hb1_nn, hb2_nn, hb3_nn, _⟩ := (hCell_T y).mp hy
    set b₁ := tetBary1 (coneTet T) y
    set b₂ := tetBary2 (coneTet T) y
    set b₃ := tetBary3 (coneTet T) y
    rw [hConeAff_apply T y]
    change fc1PyrConePsi v Φ y =
      b₁ • (Φ T.1 - e_v) + b₂ • (Φ T.2.1 - e_v) + b₃ • (Φ T.2.2 - e_v) + e_v
    unfold fc1PyrConePsi
    by_cases hy2 : y 2 ≤ 0
    · simp only [hy2, ↓reduceIte]
      have hb1_0 : b₁ = 0 := by linarith
      have hb2_0 : b₂ = 0 := by linarith
      have hb3_0 : b₃ = 0 := by linarith
      rw [hb1_0, hb2_0, hb3_0]
      simp [e_v]
    · simp only [hy2, ↓reduceIte]
      have hs_pos : 0 < y 2 := not_le.mp hy2
      have hs_ne : y 2 ≠ 0 := ne_of_gt hs_pos
      have hy0_eq : y 0 = b₁ * T.1.1 + b₂ * T.2.1.1 + b₃ * T.2.2.1 := by
        have h0 := congrArg (fun z : R3 => z 0) hRec
        simpa [liftTop, BraidClosure.mkR3] using h0.symm
      have hy1_eq : y 1 = b₁ * T.1.2 + b₂ * T.2.1.2 + b₃ * T.2.2.2 := by
        have h1 := congrArg (fun z : R3 => z 1) hRec
        simpa [liftTop, BraidClosure.mkR3] using h1.symm
      have hq_bary : ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1) =
          (b₁ / y 2) • T.1 + (b₂ / y 2) • T.2.1 + (b₃ / y 2) • T.2.2 := by
        rw [hy0_eq, hy1_eq]
        ext <;> simp [div_eq_inv_mul, smul_eq_mul] <;> ring
      have hsum1 : b₁ / y 2 + b₂ / y 2 + b₃ / y 2 = 1 := by
        rw [← add_div, ← add_div, ← hHeight, div_self hs_ne]
      have hPhi_eval : Φ ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1) =
          (b₁ / y 2) • Φ T.1 + (b₂ / y 2) • Φ T.2.1 + (b₃ / y 2) • Φ T.2.2 := by
        rw [hq_bary]
        exact hPhiBaryAff T hT (b₁ / y 2) (b₂ / y 2) (b₃ / y 2)
          (div_nonneg hb1_nn (le_of_lt hs_pos))
          (div_nonneg hb2_nn (le_of_lt hs_pos))
          (div_nonneg hb3_nn (le_of_lt hs_pos))
          hsum1
      rw [hPhi_eval, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, hHeight]
      ext i
      simp only [e_v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

  
  let pullLin : (R3 →ₗ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ) :=
    fun L p => (LinearMap.adjoint L p.1, p.2)
  have hPullLin_inner : ∀ (L : R3 →ₗ[ℝ] R3) (p : R3 × ℝ) (x : R3),
      inner ℝ (pullLin L p).1 x = inner ℝ p.1 (L x) :=
    fun L p x => LinearMap.adjoint_inner_left L x p.1
  let conePlanes : List (R3 × ℝ) :=
    lin_U.flatMap (fun L => sqTris.flatMap (fun T => (tetCell (coneTet T)).map (pullLin L)))
  let planes_H : List (R3 × ℝ) := [(e₂, (0 : ℝ))] ++ planes_U ++ conePlanes
  obtain ⟨cells_cube, hPart_cube, hSign_cube⟩ := hCubeArr 1 zero_lt_one planes_H
  let cells_H : List PolyCell3 :=
    cells_cube.filter (fun C =>
      @decide (polyCellSet C ⊆ fc1HalfCubePlusSet) (Classical.propDecidable _))
  have hMem_cellsH : ∀ C : PolyCell3,
      C ∈ cells_H ↔ C ∈ cells_cube ∧ polyCellSet C ⊆ fc1HalfCubePlusSet := by
    intro C
    dsimp [cells_H]
    rw [List.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, of_decide_eq_true h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, @decide_eq_true (polyCellSet C ⊆ fc1HalfCubePlusSet) (Classical.propDecidable _) h2⟩

  have hPart_H : IsPolyCellPartition fc1HalfCubePlusSet cells_H := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      exact hPart_cube.1 C ((hMem_cellsH C).mp hC).1
    · let R_disj : PolyCell3 → PolyCell3 → Prop :=
        fun A B => Disjoint (interior (polyCellSet A)) (interior (polyCellSet B))
      have hPW_cube : List.Pairwise R_disj cells_cube :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hlt =>
          hPart_cube.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hlt (Fin.mk.inj h))
      have hPW_H : List.Pairwise R_disj cells_H := hPW_cube.filter _
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hPW_H i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hPW_H j.val i.val j.isLt i.isLt hgt).symm
    · let U_plus : Set R3 := {x : R3 | ∃ C ∈ cells_H, x ∈ polyCellSet C}
      change fc1HalfCubePlusSet = U_plus
      have hSub_right : U_plus ⊆ fc1HalfCubePlusSet := by
        rintro x ⟨C, hC, hxC⟩
        exact ((hMem_cellsH C).mp hC).2 hxC
      have hStrictPlus : ∀ x : R3, x ∈ closedCube3 1 → 0 < x 2 → x ∈ U_plus := by
        intro x hx_cube hx2_pos
        have hx_in : x ∈ {z : R3 | ∃ C ∈ cells_cube, z ∈ polyCellSet C} := by
          rwa [← hPart_cube.2.2]
        obtain ⟨C, hC_cube, hxC⟩ := hx_in
        have he2_mem : (e₂, (0 : ℝ)) ∈ planes_H := by
          simp [planes_H]
        rcases hSign_cube C hC_cube (e₂, 0) he2_mem with hNeg | hPos
        · exfalso
          have hle0 : inner ℝ e₂ x ≤ 0 := hNeg x hxC
          rw [hInner_e₂] at hle0
          linarith
        · have hC_sub : polyCellSet C ⊆ fc1HalfCubePlusSet := by
            intro z hzC
            have hz_cube : z ∈ closedCube3 1 := by
              rw [hPart_cube.2.2]
              exact ⟨C, hC_cube, hzC⟩
            have hz2 : 0 ≤ z 2 := by
              have h0 := hPos z hzC
              rwa [hInner_e₂] at h0
            exact ⟨hz_cube, hz2⟩
          exact ⟨C, (hMem_cellsH C).mpr ⟨hC_cube, hC_sub⟩, hxC⟩
      have hSub_left : fc1HalfCubePlusSet ⊆ U_plus := by
        have hCl_U : closure U_plus = U_plus := (hClosed_union cells_H).closure_eq
        intro x ⟨hx_cube, hx2_nn⟩
        rw [← hCl_U, Metric.mem_closure_iff]
        intro ε hε
        rcases eq_or_lt_of_le hx2_nn with hx2_zero | hx2_pos
        · let δ : ℝ := min (ε / 2) 1
          have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
          have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
          have hδ_le1 : δ ≤ 1 := min_le_right _ _
          let b : R3 := x + δ • e₂
          have hb_cube : b ∈ closedCube3 1 := by
            intro i
            fin_cases i
            · change |x 0 + δ * e₂ 0| ≤ 1
              rw [he₂_0, mul_zero, add_zero]
              exact hx_cube 0
            · change |x 1 + δ * e₂ 1| ≤ 1
              rw [he₂_1, mul_zero, add_zero]
              exact hx_cube 1
            · change |x 2 + δ * e₂ 2| ≤ 1
              rw [← hx2_zero, he₂_2, mul_one, zero_add, abs_of_pos hδ_pos]
              exact hδ_le1
          have hb2_pos : 0 < b 2 := by
            change 0 < x 2 + δ * e₂ 2
            rw [← hx2_zero, he₂_2, mul_one, zero_add]
            exact hδ_pos
          refine ⟨b, hStrictPlus b hb_cube hb2_pos, ?_⟩
          rw [dist_eq_norm]
          have hdiff : x - b = -(δ • e₂) := by
            dsimp [b]
            abel
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), he₂_norm, mul_one]
          linarith
        · exact ⟨x, hStrictPlus x hx_cube hx2_pos, by simp [hε]⟩
      exact Set.Subset.antisymm hSub_left hSub_right

  refine ⟨hCont_Ψpyr.comp hCont_Ufwd.continuousOn hMaps_Ufwd, cells_H, hPart_H, ?_⟩
  intro C hC
  obtain ⟨hC_cube, hC_sub⟩ := (hMem_cellsH C).mp hC
  have hSign_U : ∀ p ∈ planes_U,
      (∀ x ∈ polyCellSet C, inner ℝ p.1 x ≤ p.2) ∨
      (∀ x ∈ polyCellSet C, p.2 ≤ inner ℝ p.1 x) := by
    intro p hp
    have hp_H : p ∈ planes_H := by
      dsimp [planes_H]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hp)
    exact hSign_cube C hC_cube p hp_H
  obtain ⟨L₀, hL₀_mem, hL₀_eq⟩ := hLin_U (polyCellSet C) hSign_U
  obtain ⟨x_star, hx_star_int⟩ := hPart_H.1 C hC
  have hx_star_C : x_star ∈ polyCellSet C := interior_subset hx_star_int
  have hx_star_H : x_star ∈ fc1HalfCubePlusSet := hC_sub hx_star_C
  have hLx_pyr : L₀ x_star ∈ fc1FlatPyrPlusSet := by
    rw [← hL₀_eq x_star hx_star_C]
    exact hMaps_Ufwd hx_star_H
  obtain ⟨T₀, hT₀_mem, hLx_cone⟩ := hPyrCov (L₀ x_star) hLx_pyr
  have hAllInCone : ∀ x ∈ polyCellSet C, L₀ x ∈ polyCellSet (tetCell (coneTet T₀)) := by
    intro x hxC p hp_tet
    have hq_cone : pullLin L₀ p ∈ conePlanes := by
      dsimp [conePlanes]
      exact List.mem_flatMap.mpr ⟨L₀, hL₀_mem,
        List.mem_flatMap.mpr ⟨T₀, hT₀_mem, List.mem_map_of_mem hp_tet⟩⟩
    have hq_H : pullLin L₀ p ∈ planes_H := by
      dsimp [planes_H]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hq_cone)
    have hq_sign := hSign_cube C hC_cube (pullLin L₀ p) hq_H
    have hq_star : inner ℝ (pullLin L₀ p).1 x_star ≤ (pullLin L₀ p).2 := by
      rw [hPullLin_inner L₀ p x_star]
      exact hLx_cone p hp_tet
    have hq_x := hSignInt (pullLin L₀ p) hx_star_int hq_sign hq_star x hxC
    rwa [hPullLin_inner L₀ p x] at hq_x
  refine ⟨(coneAff T₀).comp L₀.toAffineMap, ?_⟩
  intro x hxC
  simp only [Function.comp_apply, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
  rw [hL₀_eq x hxC]
  exact hConeAff_eq T₀ hT₀_mem (L₀ x) (hAllInCone x hxC)


theorem fc1_pyr_cone_tet_pa_on_std_tet : (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    ∀ (N : ℕ) (v : Fin N)
      (lkTris : List (Finset (Fin N)))
      (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N → ℝ))
      (Φ_inv : (Fin N → ℝ) → ℝ × ℝ)
      (t : Fin N × Fin N × Fin N × Fin N),
      (∀ f ∈ lkTris, f.card = 3 ∧ v ∉ f) →
      IsSquareTri2 sqTris →
      ContinuousOn Φ (closedSquare2 1) →
      Set.InjOn Φ (closedSquare2 1) →
      Φ '' (closedSquare2 1) = surf2Carrier N lkTris →
      (∀ T ∈ sqTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
        (∃ g ∈ lkTris, Φ '' (triHull2D T) ⊆ simplexCarrier N g)) →
      (∀ p ∈ closedSquare2 1, Φ_inv (Φ p) = p) →
      (∀ z ∈ surf2Carrier N lkTris, Φ_inv z ∈ closedSquare2 1 ∧ Φ (Φ_inv z) = z) →
      ContinuousOn (fc1PyrConePhi v Φ_inv) (zhSimplexCarrier N (zhTetFinset t)) →
      (zhTetFinset t).card = 4 →
      v ∈ zhTetFinset t →
      zhTetFinset t \ {v} ∈ lkTris →
      let F := fc1PyrConePhi v Φ_inv ∘ zhStdTetEmbed N t
      IsPiecewiseAffineMapOn stdTetSet3 F ∧
      Set.InjOn F stdTetSet3 ∧
      Set.MapsTo F stdTetSet3 fc1FlatPyrPlusSet :=
by
  classical
  intro hCubeArr N v lkTris sqTris Φ Φ_inv t
    hLkCard hSqTri _hCont_Φ hInj_Φ _hImg_Φ hAff_Φ hLeft_Φ hRight_Φ
    hCont_φ hCard_t hv_t hMem_lk F

  
  have hMk : ∀ a b c : ℝ,
      (BraidClosure.mkR3 a b c) 0 = a ∧
      (BraidClosure.mkR3 a b c) 1 = b ∧
      (BraidClosure.mkR3 a b c) 2 = c :=
    fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have hExtR3 : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2; ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hForall3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInner : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change b 0 * a 0 + b 1 * a 1 + b 2 * a 2 = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
    ring
  have hNorm_le_two_sup : ∀ (d : R3) (B : ℝ),
      0 ≤ B → (∀ i : Fin 3, |d i| ≤ B) → ‖d‖ ≤ 2 * B := by
    intro d B hB hd
    have hsq : ∀ i : Fin 3, |d i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hd i; have h0 := abs_nonneg (d i); nlinarith
    have hnorm_sq : ‖d‖ ^ 2 = ∑ i : Fin 3, ‖d.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) d
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖d.ofLp 0‖ ^ 2 = |d 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖d.ofLp 1‖ ^ 2 = |d 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖d.ofLp 2‖ ^ 2 = |d 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg d
    nlinarith
  let mkLin3 : R3 → R3 → R3 → (R3 →ₗ[ℝ] R3) := fun r₀ r₁ r₂ =>
    { toFun := fun x => BraidClosure.mkR3 (inner ℝ r₀ x) (inner ℝ r₁ x) (inner ℝ r₂ x)
      map_add' := fun x y => hExtR3 (inner_add_right r₀ x y)
        (inner_add_right r₁ x y) (inner_add_right r₂ x y)
      map_smul' := fun c x => hExtR3 (real_inner_smul_right r₀ x c)
        (real_inner_smul_right r₁ x c) (real_inner_smul_right r₂ x c) }
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let one_vec : R3 := BraidClosure.mkR3 1 1 1

  have hSingleNe : ∀ {c i : Fin N}, i ≠ c → (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 0 :=
    fun h => Pi.single_eq_of_ne h 1
  have hSingleNonneg : ∀ (c i : Fin N), 0 ≤ (Pi.single c (1 : ℝ) : Fin N → ℝ) i := by
    intro c i
    by_cases h : i = c
    · subst h; rw [Pi.single_eq_same]; norm_num
    · rw [hSingleNe h]
  have hSumSingle : ∀ c : Fin N, ∑ i : Fin N, (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 1 := by
    intro c
    rw [Finset.sum_eq_single c]
    · exact Pi.single_eq_same c 1
    · intro i _ hi; exact hSingleNe hi
    · intro hc; exact absurd (Finset.mem_univ c) hc

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hEmbed_eq : ∀ (τ : Fin N × Fin N × Fin N × Fin N) (u : R3),
      zhStdTetEmbed N τ u =
        (1 - u 0 - u 1 - u 2) • Pi.single τ.1 (1 : ℝ) +
        u 0 • Pi.single τ.2.1 (1 : ℝ) +
        u 1 • Pi.single τ.2.2.1 (1 : ℝ) +
        u 2 • Pi.single τ.2.2.2 (1 : ℝ) := fun _ _ => rfl
  have hCont_embed : Continuous (zhStdTetEmbed N t) := by
    rw [show zhStdTetEmbed N t = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t.1 (1 : ℝ) +
        u 0 • Pi.single t.2.1 (1 : ℝ) +
        u 1 • Pi.single t.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t.2.2.2 (1 : ℝ) from rfl]
    exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
      (hCont_coord 2)).smul continuous_const).add
      ((hCont_coord 0).smul continuous_const)).add
      ((hCont_coord 1).smul continuous_const)).add
      ((hCont_coord 2).smul continuous_const)
  have hMaps_embed : Set.MapsTo (zhStdTetEmbed N t) stdTetSet3
      (zhSimplexCarrier N (zhTetFinset t)) := by
    intro u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    have hl0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hEmbed_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg hl0 (hSingleNonneg t.1 i))
        (mul_nonneg hu0 (hSingleNonneg t.2.1 i)))
        (mul_nonneg hu1 (hSingleNonneg t.2.2.1 i)))
        (mul_nonneg hu2 (hSingleNonneg t.2.2.2 i))
    · rw [hEmbed_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle, mul_one]
      ring
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi0, hi1, hi2, hi3⟩
      rw [hEmbed_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hSingleNe hi0, hSingleNe hi1, hSingleNe hi2, hSingleNe hi3, mul_zero, add_zero]
  have hCont_F : ContinuousOn F stdTetSet3 :=
    hCont_φ.comp hCont_embed.continuousOn hMaps_embed

  
  have hCard3_le : ∀ x y z : Fin N, ({x, y, z} : Finset (Fin N)).card ≤ 3 := by
    intro x y z
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have ht01 : t.1 ≠ t.2.1 := by
    intro h; have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
      ext x; simp [zhTetFinset, h]
    have := hCard3_le t.2.1 t.2.2.1 t.2.2.2; rw [← hsub, hCard_t] at this; omega
  have ht02 : t.1 ≠ t.2.2.1 := by
    intro h; have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
      ext x; simp [zhTetFinset, h]
    have := hCard3_le t.2.1 t.2.2.1 t.2.2.2; rw [← hsub, hCard_t] at this; omega
  have ht03 : t.1 ≠ t.2.2.2 := by
    intro h; have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
      ext x; simp [zhTetFinset, h]
    have := hCard3_le t.2.1 t.2.2.1 t.2.2.2; rw [← hsub, hCard_t] at this; omega
  have ht12 : t.2.1 ≠ t.2.2.1 := by
    intro h; have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
      ext x; simp [zhTetFinset, h]
    have := hCard3_le t.1 t.2.2.1 t.2.2.2; rw [← hsub, hCard_t] at this; omega
  have ht13 : t.2.1 ≠ t.2.2.2 := by
    intro h; have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
      ext x; simp [zhTetFinset, h]
    have := hCard3_le t.1 t.2.2.1 t.2.2.2; rw [← hsub, hCard_t] at this; omega
  have ht23 : t.2.2.1 ≠ t.2.2.2 := by
    intro h; have hsub : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by
      ext x; simp [zhTetFinset, h]
    have := hCard3_le t.1 t.2.1 t.2.2.2; rw [← hsub, hCard_t] at this; omega

  
  have hSlot : ∃ (c₀ c₁ c₂ : Fin N) (A_slot : R3 →ᵃ[ℝ] R3),
      (v ≠ c₀ ∧ v ≠ c₁ ∧ v ≠ c₂ ∧ c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂) ∧
      ({c₀, c₁, c₂} : Finset (Fin N)) = zhTetFinset t \ {v} ∧
      (∀ u : R3, A_slot (A_slot u) = u) ∧
      (∀ u ∈ stdTetSet3, A_slot u ∈ stdTetSet3) ∧
      (∀ u : R3, 0 < u 0 → 0 < u 1 → 0 < u 2 → u 0 + u 1 + u 2 < 1 →
        0 < (A_slot u) 0 ∧ 0 < (A_slot u) 1 ∧ 0 < (A_slot u) 2 ∧
        (A_slot u) 0 + (A_slot u) 1 + (A_slot u) 2 < 1) ∧
      (∀ u : R3, zhStdTetEmbed N t u = zhStdTetEmbed N (v, c₀, c₁, c₂) (A_slot u)) := by
    have hv_cases : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2.1 ∨ v = t.2.2.2 := by
      simpa only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] using hv_t
    rcases hv_cases with hv | hv | hv | hv
    · refine ⟨t.2.1, t.2.2.1, t.2.2.2, AffineMap.id ℝ R3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · subst hv; exact ⟨ht01, ht02, ht03, ht12, ht13, ht23⟩
      · subst hv; ext x
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), ht01.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ht02.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ht03.symm⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · intro u; rfl
      · intro u hu; exact hu
      · intro u h0 h1 h2 hs; exact ⟨h0, h1, h2, hs⟩
      · subst hv; intro u; rfl
    · let A_s : R3 →ᵃ[ℝ] R3 := (mkLin3 (-one_vec) e₁ e₂).toAffineMap + AffineMap.const ℝ R3 e₀
      have hA : ∀ u : R3, (A_s u) 0 = 1 - u 0 - u 1 - u 2 ∧
          (A_s u) 1 = u 1 ∧ (A_s u) 2 = u 2 := by
        intro u
        change inner ℝ (-one_vec) u + e₀ 0 = 1 - u 0 - u 1 - u 2 ∧
          inner ℝ e₁ u + e₀ 1 = u 1 ∧ inner ℝ e₂ u + e₀ 2 = u 2
        rw [hInner, hInner, hInner]
        dsimp only [one_vec, e₀, e₁, e₂, BraidClosure.mkR3]; simp; ring
      refine ⟨t.1, t.2.2.1, t.2.2.2, A_s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · subst hv; exact ⟨ht01.symm, ht12, ht13, ht02, ht03, ht23⟩
      · subst hv; ext x
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, ht01⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ht12.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ht13.symm⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · intro u
        refine hExtR3 ?_ ?_ ?_
        · rw [(hA (A_s u)).1, (hA u).1, (hA u).2.1, (hA u).2.2]; ring
        · rw [(hA (A_s u)).2.1, (hA u).2.1]
        · rw [(hA (A_s u)).2.2, (hA u).2.2]
      · intro u ⟨hu0, hu1, hu2, hus⟩
        change 0 ≤ (A_s u) 0 ∧ 0 ≤ (A_s u) 1 ∧ 0 ≤ (A_s u) 2 ∧
          (A_s u) 0 + (A_s u) 1 + (A_s u) 2 ≤ 1
        rw [(hA u).1, (hA u).2.1, (hA u).2.2]
        exact ⟨by linarith, hu1, hu2, by linarith⟩
      · intro u h0 h1 h2 hs
        rw [(hA u).1, (hA u).2.1, (hA u).2.2]
        exact ⟨by linarith, h1, h2, by linarith⟩
      · subst hv; intro u; ext i
        rw [hEmbed_eq, hEmbed_eq, (hA u).1, (hA u).2.1, (hA u).2.2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · let A_s : R3 →ᵃ[ℝ] R3 := (mkLin3 e₀ (-one_vec) e₂).toAffineMap + AffineMap.const ℝ R3 e₁
      have hA : ∀ u : R3, (A_s u) 0 = u 0 ∧
          (A_s u) 1 = 1 - u 0 - u 1 - u 2 ∧ (A_s u) 2 = u 2 := by
        intro u
        change inner ℝ e₀ u + e₁ 0 = u 0 ∧
          inner ℝ (-one_vec) u + e₁ 1 = 1 - u 0 - u 1 - u 2 ∧
          inner ℝ e₂ u + e₁ 2 = u 2
        rw [hInner, hInner, hInner]
        dsimp only [one_vec, e₀, e₁, e₂, BraidClosure.mkR3]; simp; ring
      refine ⟨t.2.1, t.1, t.2.2.2, A_s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · subst hv; exact ⟨ht12.symm, ht02.symm, ht23, ht01.symm, ht13, ht03⟩
      · subst hv; ext x
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), ht12⟩
          · exact ⟨Or.inl rfl, ht02⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ht23.symm⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr (Or.inr rfl)
      · intro u
        refine hExtR3 ?_ ?_ ?_
        · rw [(hA (A_s u)).1, (hA u).1]
        · rw [(hA (A_s u)).2.1, (hA u).1, (hA u).2.1, (hA u).2.2]; ring
        · rw [(hA (A_s u)).2.2, (hA u).2.2]
      · intro u ⟨hu0, hu1, hu2, hus⟩
        change 0 ≤ (A_s u) 0 ∧ 0 ≤ (A_s u) 1 ∧ 0 ≤ (A_s u) 2 ∧
          (A_s u) 0 + (A_s u) 1 + (A_s u) 2 ≤ 1
        rw [(hA u).1, (hA u).2.1, (hA u).2.2]
        exact ⟨hu0, by linarith, hu2, by linarith⟩
      · intro u h0 h1 h2 hs
        rw [(hA u).1, (hA u).2.1, (hA u).2.2]
        exact ⟨h0, by linarith, h2, by linarith⟩
      · subst hv; intro u; ext i
        rw [hEmbed_eq, hEmbed_eq, (hA u).1, (hA u).2.1, (hA u).2.2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · let A_s : R3 →ᵃ[ℝ] R3 := (mkLin3 e₀ e₁ (-one_vec)).toAffineMap + AffineMap.const ℝ R3 e₂
      have hA : ∀ u : R3, (A_s u) 0 = u 0 ∧
          (A_s u) 1 = u 1 ∧ (A_s u) 2 = 1 - u 0 - u 1 - u 2 := by
        intro u
        change inner ℝ e₀ u + e₂ 0 = u 0 ∧
          inner ℝ e₁ u + e₂ 1 = u 1 ∧
          inner ℝ (-one_vec) u + e₂ 2 = 1 - u 0 - u 1 - u 2
        rw [hInner, hInner, hInner]
        dsimp only [one_vec, e₀, e₁, e₂, BraidClosure.mkR3]; simp; ring
      refine ⟨t.2.1, t.2.2.1, t.1, A_s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · subst hv; exact ⟨ht13.symm, ht23.symm, ht03.symm, ht12, ht01.symm, ht02.symm⟩
      · subst hv; ext x
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), ht13⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ht23⟩
          · exact ⟨Or.inl rfl, ht03⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne
      · intro u
        refine hExtR3 ?_ ?_ ?_
        · rw [(hA (A_s u)).1, (hA u).1]
        · rw [(hA (A_s u)).2.1, (hA u).2.1]
        · rw [(hA (A_s u)).2.2, (hA u).1, (hA u).2.1, (hA u).2.2]; ring
      · intro u ⟨hu0, hu1, hu2, hus⟩
        change 0 ≤ (A_s u) 0 ∧ 0 ≤ (A_s u) 1 ∧ 0 ≤ (A_s u) 2 ∧
          (A_s u) 0 + (A_s u) 1 + (A_s u) 2 ≤ 1
        rw [(hA u).1, (hA u).2.1, (hA u).2.2]
        exact ⟨hu0, hu1, by linarith, by linarith⟩
      · intro u h0 h1 h2 hs
        rw [(hA u).1, (hA u).2.1, (hA u).2.2]
        exact ⟨h0, h1, by linarith, by linarith⟩
      · subst hv; intro u; ext i
        rw [hEmbed_eq, hEmbed_eq, (hA u).1, (hA u).2.1, (hA u).2.2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

  obtain ⟨c₀, c₁, c₂, A_slot,
    ⟨hvc0, hvc1, hvc2, hc01, hc02, hc12⟩,
    hf_eq, hAslot_inv, hAslot_maps, hAslot_open, hAslot_embed⟩ := hSlot
  let f : Finset (Fin N) := {c₀, c₁, c₂}
  have hf_lk : f ∈ lkTris := by dsimp [f]; rwa [hf_eq]
  have hf_card : f.card = 3 := (hLkCard f hf_lk).1
  let F₀ : R3 → R3 := fc1PyrConePhi v Φ_inv ∘ zhStdTetEmbed N (v, c₀, c₁, c₂)
  have hF_eq : ∀ u : R3, F u = F₀ (A_slot u) := by
    intro u; dsimp [F, F₀]; rw [hAslot_embed u]

  
  let s_fn : R3 → ℝ := fun u => u 0 + u 1 + u 2
  let z_ray : R3 → (Fin N → ℝ) := fun u =>
    ((s_fn u)⁻¹ * u 0) • Pi.single c₀ (1 : ℝ) +
    ((s_fn u)⁻¹ * u 1) • Pi.single c₁ (1 : ℝ) +
    ((s_fn u)⁻¹ * u 2) • Pi.single c₂ (1 : ℝ)

  have hw_v : ∀ u : R3, zhStdTetEmbed N (v, c₀, c₁, c₂) u v = 1 - s_fn u := by
    intro u
    rw [hEmbed_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      hSingleNe hvc0, hSingleNe hvc1, hSingleNe hvc2, mul_one, mul_zero, add_zero]
    dsimp [s_fn]; ring
  have hw_sub : ∀ u : R3,
      let w := zhStdTetEmbed N (v, c₀, c₁, c₂) u
      w - w v • Pi.single v (1 : ℝ) =
        u 0 • Pi.single c₀ (1 : ℝ) +
        u 1 • Pi.single c₁ (1 : ℝ) +
        u 2 • Pi.single c₂ (1 : ℝ) := by
    intro u
    dsimp only
    rw [hw_v u, hEmbed_eq]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s_fn]
    ring
  have hF0_le : ∀ u : R3, s_fn u ≤ 0 → F₀ u = 0 := by
    intro u hs
    dsimp only [F₀, Function.comp_apply, fc1PyrConePhi]
    have h1 : 1 - zhStdTetEmbed N (v, c₀, c₁, c₂) u v = s_fn u := by rw [hw_v u]; ring
    simp only [h1, hs, ↓reduceIte]
  have hF0_pos : ∀ u : R3, ¬ (s_fn u ≤ 0) →
      F₀ u = BraidClosure.mkR3
        (s_fn u * (Φ_inv (z_ray u)).1)
        (s_fn u * (Φ_inv (z_ray u)).2)
        (s_fn u) := by
    intro u hs
    dsimp only [F₀, Function.comp_apply, fc1PyrConePhi]
    have h1 : 1 - zhStdTetEmbed N (v, c₀, c₁, c₂) u v = s_fn u := by rw [hw_v u]; ring
    simp only [h1, hs, ↓reduceIte]
    rw [hw_sub u]
    have hz : (s_fn u)⁻¹ • (u 0 • Pi.single c₀ (1 : ℝ) +
        u 1 • Pi.single c₁ (1 : ℝ) + u 2 • Pi.single c₂ (1 : ℝ)) = z_ray u := by
      simp only [smul_add, smul_smul, z_ray]
    rw [hz]

  have hz_ray_eval : ∀ u : R3,
      z_ray u c₀ = (s_fn u)⁻¹ * u 0 ∧
      z_ray u c₁ = (s_fn u)⁻¹ * u 1 ∧
      z_ray u c₂ = (s_fn u)⁻¹ * u 2 := by
    intro u
    dsimp only [z_ray]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        hSingleNe hc01, hSingleNe hc02, mul_one, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        hSingleNe hc01.symm, hSingleNe hc12, mul_one, mul_zero, add_zero, zero_add]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        hSingleNe hc02.symm, hSingleNe hc12.symm, mul_one, mul_zero, zero_add]

  have hz_ray_mem : ∀ u : R3, 0 ≤ u 0 → 0 ≤ u 1 → 0 ≤ u 2 → 0 < s_fn u →
      z_ray u ∈ simplexCarrier N f := by
    intro u hu0 hu1 hu2 hs
    have hsinv : 0 ≤ (s_fn u)⁻¹ := le_of_lt (inv_pos.mpr hs)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [z_ray]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg hsinv hu0) (hSingleNonneg c₀ i))
        (mul_nonneg (mul_nonneg hsinv hu1) (hSingleNonneg c₁ i)))
        (mul_nonneg (mul_nonneg hsinv hu2) (hSingleNonneg c₂ i))
    · dsimp only [z_ray]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle, mul_one]
      have hs_ne : s_fn u ≠ 0 := ne_of_gt hs
      calc (s_fn u)⁻¹ * u 0 + (s_fn u)⁻¹ * u 1 + (s_fn u)⁻¹ * u 2
          = (s_fn u)⁻¹ * s_fn u := by dsimp [s_fn]; ring
        _ = 1 := inv_mul_cancel₀ hs_ne
    · intro i hi
      simp only [f, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi0, hi1, hi2⟩
      dsimp only [z_ray]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hSingleNe hi0, hSingleNe hi1, hSingleNe hi2, mul_zero, add_zero]

  have hF0_coord2 : ∀ u ∈ stdTetSet3, (F₀ u) 2 = s_fn u := by
    intro u ⟨hu0, hu1, hu2, _⟩
    by_cases hs : s_fn u ≤ 0
    · rw [hF0_le u hs]
      change (0 : ℝ) = u 0 + u 1 + u 2
      dsimp [s_fn] at hs
      linarith
    · rw [hF0_pos u hs]
      exact (hMk _ _ _).2.2

  
  have hMaps_F0 : Set.MapsTo F₀ stdTetSet3 fc1FlatPyrPlusSet := by
    intro u ⟨hu0, hu1, hu2, hus⟩
    by_cases hs : s_fn u ≤ 0
    · rw [hF0_le u hs]
      change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ max (|(0 : ℝ)|) (|(0 : ℝ)|) ≤ 0
      norm_num
    · have hs_pos : 0 < s_fn u := not_le.mp hs
      have hs_le1 : s_fn u ≤ 1 := hus
      have hz_surf : z_ray u ∈ surf2Carrier N lkTris :=
        ⟨f, hf_lk, hz_ray_mem u hu0 hu1 hu2 hs_pos⟩
      obtain ⟨⟨hp1, hp2⟩, _⟩ := hRight_Φ (z_ray u) hz_surf
      rw [hF0_pos u hs]
      change 0 ≤ s_fn u ∧ s_fn u ≤ 1 ∧
        max (|s_fn u * (Φ_inv (z_ray u)).1|) (|s_fn u * (Φ_inv (z_ray u)).2|) ≤ s_fn u
      refine ⟨le_of_lt hs_pos, hs_le1, max_le ?_ ?_⟩
      · rw [abs_mul, abs_of_pos hs_pos]; nlinarith
      · rw [abs_mul, abs_of_pos hs_pos]; nlinarith
  have hMaps_F : Set.MapsTo F stdTetSet3 fc1FlatPyrPlusSet := by
    intro u hu
    rw [hF_eq u]
    exact hMaps_F0 (hAslot_maps u hu)

  
  have hInj_F0 : Set.InjOn F₀ stdTetSet3 := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hs_eq : s_fn u₁ = s_fn u₂ := by
      rw [← hF0_coord2 u₁ hu₁, hEq, hF0_coord2 u₂ hu₂]
    rcases hu₁ with ⟨hu10, hu11, hu12, _⟩
    rcases hu₂ with ⟨hu20, hu21, hu22, _⟩
    by_cases hs1 : s_fn u₁ ≤ 0
    · have hs2 : s_fn u₂ ≤ 0 := hs_eq ▸ hs1
      dsimp [s_fn] at hs1 hs2
      exact hExtR3 (by linarith) (by linarith) (by linarith)
    · have hs2 : ¬ (s_fn u₂ ≤ 0) := hs_eq ▸ hs1
      have hs_pos : 0 < s_fn u₁ := not_le.mp hs1
      have hs_ne : s_fn u₁ ≠ 0 := ne_of_gt hs_pos
      have h0_eq : (F₀ u₁) 0 = (F₀ u₂) 0 := congrArg (fun y : R3 => y 0) hEq
      have h1_eq : (F₀ u₁) 1 = (F₀ u₂) 1 := congrArg (fun y : R3 => y 1) hEq
      rw [hF0_pos u₁ hs1, hF0_pos u₂ hs2] at h0_eq h1_eq
      change s_fn u₁ * (Φ_inv (z_ray u₁)).1 = s_fn u₂ * (Φ_inv (z_ray u₂)).1 at h0_eq
      change s_fn u₁ * (Φ_inv (z_ray u₁)).2 = s_fn u₂ * (Φ_inv (z_ray u₂)).2 at h1_eq
      rw [← hs_eq] at h0_eq h1_eq
      have hp_eq : Φ_inv (z_ray u₁) = Φ_inv (z_ray u₂) :=
        Prod.ext (mul_left_cancel₀ hs_ne h0_eq) (mul_left_cancel₀ hs_ne h1_eq)
      have hz1_surf : z_ray u₁ ∈ surf2Carrier N lkTris :=
        ⟨f, hf_lk, hz_ray_mem u₁ hu10 hu11 hu12 hs_pos⟩
      have hz2_surf : z_ray u₂ ∈ surf2Carrier N lkTris :=
        ⟨f, hf_lk, hz_ray_mem u₂ hu20 hu21 hu22 (hs_eq ▸ hs_pos)⟩
      have hz_eq : z_ray u₁ = z_ray u₂ := by
        rw [← (hRight_Φ (z_ray u₁) hz1_surf).2, hp_eq, (hRight_Φ (z_ray u₂) hz2_surf).2]
      have hc0_eq := congrFun hz_eq c₀
      have hc1_eq := congrFun hz_eq c₁
      have hc2_eq := congrFun hz_eq c₂
      rw [(hz_ray_eval u₁).1, (hz_ray_eval u₂).1, ← hs_eq] at hc0_eq
      rw [(hz_ray_eval u₁).2.1, (hz_ray_eval u₂).2.1, ← hs_eq] at hc1_eq
      rw [(hz_ray_eval u₁).2.2, (hz_ray_eval u₂).2.2, ← hs_eq] at hc2_eq
      have hsinv_ne : (s_fn u₁)⁻¹ ≠ 0 := inv_ne_zero hs_ne
      exact hExtR3
        (mul_left_cancel₀ hsinv_ne hc0_eq)
        (mul_left_cancel₀ hsinv_ne hc1_eq)
        (mul_left_cancel₀ hsinv_ne hc2_eq)
  have hInj_F : Set.InjOn F stdTetSet3 := by
    intro u₁ hu₁ u₂ hu₂ hEq
    rw [hF_eq u₁, hF_eq u₂] at hEq
    have hA_eq : A_slot u₁ = A_slot u₂ :=
      hInj_F0 (hAslot_maps u₁ hu₁) (hAslot_maps u₂ hu₂) hEq
    calc u₁ = A_slot (A_slot u₁) := (hAslot_inv u₁).symm
      _ = A_slot (A_slot u₂) := by rw [hA_eq]
      _ = u₂ := hAslot_inv u₂

  
  have hTri2D_iff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ),
      q ∈ triHull2D T ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2 := by
    intro T q
    let S_bary : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
      p = α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2}
    constructor
    · intro hq
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S_bary := by
        intro p hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S_bary := by
        rintro p₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
               p₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a b ha hb hab
        refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      have hA : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hB : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hC : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hConvH : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]; simpa using hA
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : α₁ + α₂ ≠ 0 := ne_of_gt h12_pos
        let p_BC : ℝ × ℝ := (α₁ / (α₁ + α₂)) • T.2.1 + (α₂ / (α₁ + α₂)) • T.2.2
        have hp_BC : p_BC ∈ triHull2D T := hConvH hB hC
          (div_nonneg hα₁ (le_of_lt h12_pos))
          (div_nonneg hα₂ (le_of_lt h12_pos))
          (by rw [← add_div, div_self h12_ne])
        have hq_eq : α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2 =
            α₀ • T.1 + (α₁ + α₂) • p_BC := by
          dsimp [p_BC]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_ne,
              mul_div_cancel₀ _ h12_ne, add_assoc]
        rw [hq_eq]
        exact hConvH hA hp_BC hα₀ (le_of_lt h12_pos) (by linarith)

  have hHull_sub_sq : ∀ T ∈ sqTris, triHull2D T ⊆ closedSquare2 1 := by
    intro T hT p hp
    rw [hSqTri.2.2]
    exact ⟨T, hT, hp⟩

  have hPhi_aff3 : ∀ T ∈ sqTris, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      Φ (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2) =
        α₀ • Φ T.1 + α₁ • Φ T.2.1 + α₂ • Φ T.2.2 := by
    intro T hT α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
    obtain ⟨A, hEqA⟩ := (hAff_Φ T hT).1
    have hq_mem : α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2 ∈ triHull2D T :=
      (hTri2D_iff T _).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
    have h0_mem : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have h1_mem : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have h2_mem : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    rw [hEqA hq_mem, hEqA h0_mem, hEqA h1_mem, hEqA h2_mem]
    have hd : ∀ q : ℝ × ℝ, A q = A.linear q + A 0 := fun q => congrFun (AffineMap.decomp A) q
    rw [hd, hd T.1, hd T.2.1, hd T.2.2, map_add, map_add, map_smul, map_smul, map_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (A 0 i) * hsum.symm

  let P_std : (Fin N → ℝ) → R3 := fun w => BraidClosure.mkR3 (w c₀) (w c₁) (w c₂)
  have hPstd_lin3 : ∀ (a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : Fin N → ℝ),
      P_std (a₀ • w₀ + a₁ • w₁ + a₂ • w₂) =
        a₀ • P_std w₀ + a₁ • P_std w₁ + a₂ • P_std w₂ :=
    fun _ _ _ _ _ _ => hExtR3 rfl rfl rfl
  have hPstd_zray : ∀ u : R3, P_std (z_ray u) = (s_fn u)⁻¹ • u := by
    intro u
    exact hExtR3 (hz_ray_eval u).1 (hz_ray_eval u).2.1 (hz_ray_eval u).2.2

  have hw_f_decomp : ∀ w ∈ simplexCarrier N f,
      w = w c₀ • Pi.single c₀ (1 : ℝ) +
          w c₁ • Pi.single c₁ (1 : ℝ) +
          w c₂ • Pi.single c₂ (1 : ℝ) ∧
      w c₀ + w c₁ + w c₂ = 1 := by
    intro w ⟨_, hw_sum, hw_supp⟩
    have hw_eq : w = w c₀ • Pi.single c₀ (1 : ℝ) +
        w c₁ • Pi.single c₁ (1 : ℝ) + w c₂ • Pi.single c₂ (1 : ℝ) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = c₀
      · subst hi0
        simp [Pi.single_eq_same, hSingleNe hc01, hSingleNe hc02]
      · by_cases hi1 : i = c₁
        · subst hi1
          simp [Pi.single_eq_same, hSingleNe hc01.symm, hSingleNe hc12]
        · by_cases hi2 : i = c₂
          · subst hi2
            simp [Pi.single_eq_same, hSingleNe hc02.symm, hSingleNe hc12.symm]
          · have hnot : i ∉ f := by simp [f, hi0, hi1, hi2]
            rw [hw_supp i hnot, hSingleNe hi0, hSingleNe hi1, hSingleNe hi2]
            ring
    refine ⟨hw_eq, ?_⟩
    have hsum2 : ∑ i : Fin N, w i = w c₀ + w c₁ + w c₂ := by
      conv_lhs => rw [hw_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle, mul_one]
    linarith
  have hPstd_inj : Set.InjOn P_std (simplexCarrier N f) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hc0 : w₁ c₀ = w₂ c₀ := congrArg (fun x : R3 => x 0) hEq
    have hc1 : w₁ c₁ = w₂ c₁ := congrArg (fun x : R3 => x 1) hEq
    have hc2 : w₁ c₂ = w₂ c₂ := congrArg (fun x : R3 => x 2) hEq
    rw [(hw_f_decomp w₁ hw₁).1, (hw_f_decomp w₂ hw₂).1, hc0, hc1, hc2]

  let sqTris_f : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    sqTris.filter (fun T =>
      @decide (Φ '' (triHull2D T) ⊆ simplexCarrier N f) (Classical.propDecidable _))
  have hMem_sqTris_f : ∀ T, T ∈ sqTris_f ↔
      T ∈ sqTris ∧ Φ '' (triHull2D T) ⊆ simplexCarrier N f := by
    intro T
    simp only [sqTris_f, List.mem_filter,
      @decide_eq_true_eq (Φ '' (triHull2D T) ⊆ simplexCarrier N f) (Classical.propDecidable _)]

  have hDet_ne : ∀ T ∈ sqTris_f,
      det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2)) ≠ 0 := by
    intro T hTf
    obtain ⟨hT, hSub_f⟩ := (hMem_sqTris_f T).mp hTf
    have hΦ0 : Φ T.1 ∈ simplexCarrier N f :=
      hSub_f ⟨T.1, subset_convexHull ℝ _ (by simp), rfl⟩
    have hΦ1 : Φ T.2.1 ∈ simplexCarrier N f :=
      hSub_f ⟨T.2.1, subset_convexHull ℝ _ (by simp), rfl⟩
    have hΦ2 : Φ T.2.2 ∈ simplexCarrier N f :=
      hSub_f ⟨T.2.2, subset_convexHull ℝ _ (by simp), rfl⟩
    set Q₀ := P_std (Φ T.1)
    set Q₁ := P_std (Φ T.2.1)
    set Q₂ := P_std (Φ T.2.2)
    have hQ0_sum : Q₀ 0 + Q₀ 1 + Q₀ 2 = 1 := (hw_f_decomp (Φ T.1) hΦ0).2
    have hQ1_sum : Q₁ 0 + Q₁ 1 + Q₁ 2 = 1 := (hw_f_decomp (Φ T.2.1) hΦ1).2
    have hQ2_sum : Q₂ 0 + Q₂ 1 + Q₂ 2 = 1 := (hw_f_decomp (Φ T.2.2) hΦ2).2
    intro hdet0
    let d₁ : ℝ × ℝ := (Q₁ 0 - Q₀ 0, Q₁ 1 - Q₀ 1)
    let d₂ : ℝ × ℝ := (Q₂ 0 - Q₀ 0, Q₂ 1 - Q₀ 1)
    have hdet2 : det2D d₁ d₂ = 0 := by
      have hQ02 : Q₀ 2 = 1 - Q₀ 0 - Q₀ 1 := by linarith
      have hQ12 : Q₁ 2 = 1 - Q₁ 0 - Q₁ 1 := by linarith
      have hQ22 : Q₂ 2 = 1 - Q₂ 0 - Q₂ 1 := by linarith
      dsimp only [det3Vec] at hdet0
      rw [hQ02, hQ12, hQ22] at hdet0
      dsimp only [det2D, d₁, d₂]
      linarith
    have hRel2D : ∃ a₁ a₂ : ℝ, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
        a₁ * d₁.1 + a₂ * d₂.1 = 0 ∧ a₁ * d₁.2 + a₂ * d₂.2 = 0 := by
      by_cases hd11 : d₁.1 = 0
      · by_cases hd12 : d₁.2 = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hd11], by simp [hd12]⟩
        · refine ⟨-d₂.2, d₁.2, Or.inr hd12, ?_, by ring⟩
          dsimp only [det2D] at hdet2
          rw [hd11] at hdet2 ⊢; linarith
      · refine ⟨-d₂.1, d₁.1, Or.inr hd11, by ring, ?_⟩
        dsimp only [det2D] at hdet2; linarith
    obtain ⟨a₁, a₂, hane, hrel_x, hrel_y⟩ := hRel2D
    let a₀ : ℝ := -a₁ - a₂
    have hQ_comb0 : a₀ * Q₀ 0 + a₁ * Q₁ 0 + a₂ * Q₂ 0 = 0 := by
      dsimp [a₀, d₁, d₂] at hrel_x ⊢; linarith
    have hQ_comb1 : a₀ * Q₀ 1 + a₁ * Q₁ 1 + a₂ * Q₂ 1 = 0 := by
      dsimp [a₀, d₁, d₂] at hrel_y ⊢; linarith
    have hQ_comb2 : a₀ * Q₀ 2 + a₁ * Q₁ 2 + a₂ * Q₂ 2 = 0 := by
      dsimp [a₀] at hQ_comb0 hQ_comb1 ⊢
      linear_combination (-a₁ - a₂) * hQ0_sum + a₁ * hQ1_sum + a₂ * hQ2_sum -
        hQ_comb0 - hQ_comb1
    have hΦ_comb0 : a₀ • Φ T.1 + a₁ • Φ T.2.1 + a₂ • Φ T.2.2 = 0 := by
      rw [(hw_f_decomp (Φ T.1) hΦ0).1, (hw_f_decomp (Φ T.2.1) hΦ1).1,
          (hw_f_decomp (Φ T.2.2) hΦ2).1]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      let s0 := (Pi.single c₀ (1 : ℝ) : Fin N → ℝ) i
      let s1 := (Pi.single c₁ (1 : ℝ) : Fin N → ℝ) i
      let s2 := (Pi.single c₂ (1 : ℝ) : Fin N → ℝ) i
      change a₀ * (Q₀ 0 * s0 + Q₀ 1 * s1 + Q₀ 2 * s2) +
             a₁ * (Q₁ 0 * s0 + Q₁ 1 * s1 + Q₁ 2 * s2) +
             a₂ * (Q₂ 0 * s0 + Q₂ 1 * s1 + Q₂ 2 * s2) = 0
      linear_combination s0 * hQ_comb0 + s1 * hQ_comb1 + s2 * hQ_comb2
    let M : ℝ := |a₀| + |a₁| + |a₂|
    have hM_pos : 0 < M := by
      have h0 := abs_nonneg a₀; have h1 := abs_nonneg a₁; have h2 := abs_nonneg a₂
      rcases hane with hne1 | hne2
      · have := abs_pos.mpr hne1; dsimp [M]; linarith
      · have := abs_pos.mpr hne2; dsimp [M]; linarith
    let η : ℝ := (6 * M)⁻¹
    have hη_pos : 0 < η := inv_pos.mpr (by linarith)
    have hη_ne : η ≠ 0 := ne_of_gt hη_pos
    have hη_bound : ∀ x : ℝ, |x| ≤ M → 0 ≤ 1 / 3 + η * x := by
      intro x hx
      have hle : η * |x| ≤ 1 / 6 := by
        dsimp [η]
        have h6M : 0 < 6 * M := by linarith
        rw [inv_mul_eq_div, div_le_div_iff₀ h6M (by norm_num : (0 : ℝ) < 6)]
        linarith
      have hneg : -|x| ≤ x := neg_abs_le x
      have := mul_le_mul_of_nonneg_left hneg (le_of_lt hη_pos)
      linarith
    have hw0_nn : 0 ≤ 1 / 3 + η * a₀ :=
      hη_bound a₀ (by dsimp [M]; linarith [abs_nonneg a₁, abs_nonneg a₂])
    have hw1_nn : 0 ≤ 1 / 3 + η * a₁ :=
      hη_bound a₁ (by dsimp [M]; linarith [abs_nonneg a₀, abs_nonneg a₂])
    have hw2_nn : 0 ≤ 1 / 3 + η * a₂ :=
      hη_bound a₂ (by dsimp [M]; linarith [abs_nonneg a₀, abs_nonneg a₁])
    have hw_sum : (1 / 3 + η * a₀) + (1 / 3 + η * a₁) + (1 / 3 + η * a₂) = 1 := by
      dsimp [a₀]; ring
    let q₁ : ℝ × ℝ := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
    let q₂ : ℝ × ℝ := (1 / 3 + η * a₀) • T.1 + (1 / 3 + η * a₁) • T.2.1 +
      (1 / 3 + η * a₂) • T.2.2
    have hq1_hull : q₁ ∈ triHull2D T :=
      (hTri2D_iff T q₁).mpr ⟨1 / 3, 1 / 3, 1 / 3,
        by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hq2_hull : q₂ ∈ triHull2D T :=
      (hTri2D_iff T q₂).mpr ⟨_, _, _, hw0_nn, hw1_nn, hw2_nn, hw_sum, rfl⟩
    have hΦ_eq : Φ q₂ = Φ q₁ := by
      dsimp [q₁, q₂]
      rw [hPhi_aff3 T hT _ _ _ hw0_nn hw1_nn hw2_nn hw_sum,
          hPhi_aff3 T hT (1 / 3) (1 / 3) (1 / 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      have hdiff : ((1 / 3 + η * a₀) • Φ T.1 + (1 / 3 + η * a₁) • Φ T.2.1 +
          (1 / 3 + η * a₂) • Φ T.2.2) =
          ((1 / 3 : ℝ) • Φ T.1 + (1 / 3 : ℝ) • Φ T.2.1 + (1 / 3 : ℝ) • Φ T.2.2) +
          η • (a₀ • Φ T.1 + a₁ • Φ T.2.1 + a₂ • Φ T.2.2) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdiff, hΦ_comb0, smul_zero, add_zero]
    have hq_eq : q₂ = q₁ :=
      hInj_Φ (hHull_sub_sq T hT hq2_hull) (hHull_sub_sq T hT hq1_hull) hΦ_eq
    let δ : ℝ × ℝ := a₁ • (T.2.1 - T.1) + a₂ • (T.2.2 - T.1)
    have hηδ : η • δ = 0 := by
      have : η • δ = q₂ - q₁ := by
        dsimp [δ, q₁, q₂, a₀]; ext <;> simp <;> ring
      rw [this, hq_eq, sub_self]
    have hδ0 : δ = 0 := (smul_eq_zero.mp hηδ).resolve_left hη_ne
    have hDetT_pos : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSqTri.1 T hT
    have ha1_det : a₁ * det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
      calc a₁ * det2D (T.2.1 - T.1) (T.2.2 - T.1)
          = det2D δ (T.2.2 - T.1) := by dsimp [δ, det2D]; ring
        _ = 0 := by rw [hδ0]; simp [det2D]
    have ha2_det : a₂ * det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
      calc a₂ * det2D (T.2.1 - T.1) (T.2.2 - T.1)
          = det2D (T.2.1 - T.1) δ := by dsimp [δ, det2D]; ring
        _ = 0 := by rw [hδ0]; simp [det2D]
    have ha1_0 : a₁ = 0 := (mul_eq_zero.mp ha1_det).resolve_right (ne_of_gt hDetT_pos)
    have ha2_0 : a₂ = 0 := (mul_eq_zero.mp ha2_det).resolve_right (ne_of_gt hDetT_pos)
    rcases hane with h1 | h2
    · exact h1 ha1_0
    · exact h2 ha2_0

  
  have hCone_props : ∀ (R₀ R₁ R₂ : R3), 0 < det3Vec R₀ R₁ R₂ →
      let C : Tet3 := (0, R₀, R₁, R₂)
      (∀ u : R3, tetBary1 C u • R₀ + tetBary2 C u • R₁ + tetBary3 C u • R₂ = u) ∧
      (∀ b₁ b₂ b₃ : ℝ,
        let u := b₁ • R₀ + b₂ • R₁ + b₃ • R₂
        tetBary1 C u = b₁ ∧ tetBary2 C u = b₂ ∧ tetBary3 C u = b₃ ∧
        tetBary0 C u = 1 - b₁ - b₂ - b₃) ∧
      (∀ u : R3, u ∈ polyCellSet (tetCell C) ↔
        0 ≤ tetBary0 C u ∧ 0 ≤ tetBary1 C u ∧ 0 ≤ tetBary2 C u ∧ 0 ≤ tetBary3 C u) ∧
      (∀ Q₀ Q₁ Q₂ u : R3,
        tetAffineMap C (0, Q₀, Q₁, Q₂) u =
          tetBary1 C u • Q₀ + tetBary2 C u • Q₁ + tetBary3 C u • Q₂) := by
    intro R₀ R₁ R₂ hD C
    have hDetC : tetDet C = det3Vec R₀ R₁ R₂ := by simp only [C, tetDet, sub_zero]
    have hD_ne : det3Vec R₀ R₁ R₂ ≠ 0 := ne_of_gt hD
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      refine hExtR3 ?_ ?_ ?_
      · change tetBary1 C u * R₀ 0 + tetBary2 C u * R₁ 0 + tetBary3 C u * R₂ 0 = u 0
        simp only [tetBary1, tetBary2, tetBary3, tetNormal1, tetNormal2, tetNormal3,
          C, sub_zero, hDetC]
        rw [hInner, hInner, hInner, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
            ← add_div, ← add_div, div_eq_iff hD_ne]
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]; simp; ring
      · change tetBary1 C u * R₀ 1 + tetBary2 C u * R₁ 1 + tetBary3 C u * R₂ 1 = u 1
        simp only [tetBary1, tetBary2, tetBary3, tetNormal1, tetNormal2, tetNormal3,
          C, sub_zero, hDetC]
        rw [hInner, hInner, hInner, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
            ← add_div, ← add_div, div_eq_iff hD_ne]
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]; simp; ring
      · change tetBary1 C u * R₀ 2 + tetBary2 C u * R₁ 2 + tetBary3 C u * R₂ 2 = u 2
        simp only [tetBary1, tetBary2, tetBary3, tetNormal1, tetNormal2, tetNormal3,
          C, sub_zero, hDetC]
        rw [hInner, hInner, hInner, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
            ← add_div, ← add_div, div_eq_iff hD_ne]
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]; simp; ring
    · intro b₁ b₂ b₃ u
      have hb1 : tetBary1 C u = b₁ := by
        simp only [tetBary1, tetNormal1, C, sub_zero, hDetC]
        rw [hInner, div_eq_iff hD_ne]
        change ((crossR3 R₁ R₂) 0 * (b₁ * R₀ 0 + b₂ * R₁ 0 + b₃ * R₂ 0) +
                (crossR3 R₁ R₂) 1 * (b₁ * R₀ 1 + b₂ * R₁ 1 + b₃ * R₂ 1) +
                (crossR3 R₁ R₂) 2 * (b₁ * R₀ 2 + b₂ * R₁ 2 + b₃ * R₂ 2)) =
          b₁ * det3Vec R₀ R₁ R₂
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]; simp; ring
      have hb2 : tetBary2 C u = b₂ := by
        simp only [tetBary2, tetNormal2, C, sub_zero, hDetC]
        rw [hInner, div_eq_iff hD_ne]
        change ((crossR3 R₂ R₀) 0 * (b₁ * R₀ 0 + b₂ * R₁ 0 + b₃ * R₂ 0) +
                (crossR3 R₂ R₀) 1 * (b₁ * R₀ 1 + b₂ * R₁ 1 + b₃ * R₂ 1) +
                (crossR3 R₂ R₀) 2 * (b₁ * R₀ 2 + b₂ * R₁ 2 + b₃ * R₂ 2)) =
          b₂ * det3Vec R₀ R₁ R₂
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]; simp; ring
      have hb3 : tetBary3 C u = b₃ := by
        simp only [tetBary3, tetNormal3, C, sub_zero, hDetC]
        rw [hInner, div_eq_iff hD_ne]
        change ((crossR3 R₀ R₁) 0 * (b₁ * R₀ 0 + b₂ * R₁ 0 + b₃ * R₂ 0) +
                (crossR3 R₀ R₁) 1 * (b₁ * R₀ 1 + b₂ * R₁ 1 + b₃ * R₂ 1) +
                (crossR3 R₀ R₁) 2 * (b₁ * R₀ 2 + b₂ * R₁ 2 + b₃ * R₂ 2)) =
          b₃ * det3Vec R₀ R₁ R₂
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]; simp; ring
      exact ⟨hb1, hb2, hb3, by simp only [tetBary0, hb1, hb2, hb3]⟩
    · intro u
      simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, C, inner_zero_right, inner_neg_left, zero_add,
        hDetC, tetBary0, tetBary1, tetBary2, tetBary3, sub_zero, tetNormal0, inner_add_left]
      set n₁ := inner ℝ (tetNormal1 (0, R₀, R₁, R₂)) u
      set n₂ := inner ℝ (tetNormal2 (0, R₀, R₁, R₂)) u
      set n₃ := inner ℝ (tetNormal3 (0, R₀, R₁, R₂)) u
      set D := det3Vec R₀ R₁ R₂
      constructor
      · rintro ⟨h1, h2, h3, h0⟩
        have h1' : 0 ≤ n₁ / D := div_nonneg (by linarith) (le_of_lt hD)
        have h2' : 0 ≤ n₂ / D := div_nonneg (by linarith) (le_of_lt hD)
        have h3' : 0 ≤ n₃ / D := div_nonneg (by linarith) (le_of_lt hD)
        have hsum : n₁ / D + n₂ / D + n₃ / D ≤ 1 := by
          rw [← add_div, ← add_div, div_le_one hD]
          exact h0
        exact ⟨by linarith, h1', h2', h3'⟩
      · rintro ⟨h0, h1, h2, h3⟩
        have hn1 : 0 ≤ n₁ := by
          have := mul_nonneg h1 (le_of_lt hD); rwa [div_mul_cancel₀ _ hD_ne] at this
        have hn2 : 0 ≤ n₂ := by
          have := mul_nonneg h2 (le_of_lt hD); rwa [div_mul_cancel₀ _ hD_ne] at this
        have hn3 : 0 ≤ n₃ := by
          have := mul_nonneg h3 (le_of_lt hD); rwa [div_mul_cancel₀ _ hD_ne] at this
        have hsum : n₁ + n₂ + n₃ ≤ D := by
          have hle1 : (n₁ + n₂ + n₃) / D ≤ 1 := by rw [add_div, add_div]; linarith
          exact (div_le_one hD).mp hle1
        exact ⟨by linarith, by linarith, by linarith, hsum⟩
    · intro Q₀ Q₁ Q₂ u
      change tetLinearPart C (0, Q₀, Q₁, Q₂) u +
        ((0 : R3) - tetLinearPart C (0, Q₀, Q₁, Q₂) 0) = _
      rw [map_zero, sub_zero, add_zero]
      simp only [tetLinearPart, tetBary1, tetBary2, tetBary3, C, sub_zero]
      rfl

  let lift2D : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 p.2 1
  let C_T : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Tet3 := fun T =>
    pbtcCupOrientCone (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2))
  let S_T : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Tet3 := fun T =>
    if 0 < det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2)) then
      (0, lift2D T.1, lift2D T.2.1, lift2D T.2.2)
    else
      (0, lift2D T.1, lift2D T.2.2, lift2D T.2.1)

  have hSubCone_spec : ∀ T ∈ sqTris_f,
      (∀ (s α₀ α₁ α₂ : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ →
        α₀ + α₁ + α₂ = 1 →
        (s * α₀) • P_std (Φ T.1) + (s * α₁) • P_std (Φ T.2.1) +
          (s * α₂) • P_std (Φ T.2.2) ∈ polyCellSet (tetCell (C_T T))) ∧
      Set.EqOn F₀ (tetAffineMap (C_T T) (S_T T)) (polyCellSet (tetCell (C_T T))) := by
    intro T hTf
    obtain ⟨hT, hSub_f⟩ := (hMem_sqTris_f T).mp hTf
    have hD_ne_T : det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2)) ≠ 0 :=
      hDet_ne T hTf
    let p' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      if 0 < det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2)) then
        (T.1, T.2.1, T.2.2)
      else
        (T.1, T.2.2, T.2.1)
    let R'₀ := P_std (Φ p'.1)
    let R'₁ := P_std (Φ p'.2.1)
    let R'₂ := P_std (Φ p'.2.2)
    have hOrient : C_T T = (0, R'₀, R'₁, R'₂) ∧
        S_T T = (0, lift2D p'.1, lift2D p'.2.1, lift2D p'.2.2) ∧
        0 < det3Vec R'₀ R'₁ R'₂ ∧
        (p'.1 ∈ triHull2D T ∧ p'.2.1 ∈ triHull2D T ∧ p'.2.2 ∈ triHull2D T) ∧
        (∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
          μ₀ • p'.1 + μ₁ • p'.2.1 + μ₂ • p'.2.2 ∈ triHull2D T ∧
          Φ (μ₀ • p'.1 + μ₁ • p'.2.1 + μ₂ • p'.2.2) =
            μ₀ • Φ p'.1 + μ₁ • Φ p'.2.1 + μ₂ • Φ p'.2.2) := by
      by_cases hpos : 0 < det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2))
      · have hp' : p' = (T.1, T.2.1, T.2.2) := by simp only [p', hpos, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [C_T, R'₀, R'₁, R'₂]; rw [hp']
          simp only [pbtcCupOrientCone, hpos, ↓reduceIte]
        · simp only [S_T, hp', hpos, ↓reduceIte]
        · dsimp only [R'₀, R'₁, R'₂]; rw [hp']; exact hpos
        · rw [hp']; exact ⟨subset_convexHull ℝ _ (by simp),
            subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
        · intro μ₀ μ₁ μ₂ h0 h1 h2 hsum
          rw [hp']
          exact ⟨(hTri2D_iff T _).mpr ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, rfl⟩,
            hPhi_aff3 T hT μ₀ μ₁ μ₂ h0 h1 h2 hsum⟩
      · have hp' : p' = (T.1, T.2.2, T.2.1) := by simp only [p', hpos, ↓reduceIte]
        have hlt : det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2)) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hD_ne_T
        have hswap : det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.2)) (P_std (Φ T.2.1)) =
            -det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2)) := by
          dsimp only [det3Vec]; ring
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [C_T, R'₀, R'₁, R'₂]; rw [hp']
          simp only [pbtcCupOrientCone, hpos, ↓reduceIte]
        · simp only [S_T, hp', hpos, ↓reduceIte]
        · dsimp only [R'₀, R'₁, R'₂]; rw [hp', hswap]; linarith
        · rw [hp']; exact ⟨subset_convexHull ℝ _ (by simp),
            subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
        · intro μ₀ μ₁ μ₂ h0 h1 h2 hsum
          rw [hp']
          have hq_comm : μ₀ • T.1 + μ₁ • T.2.2 + μ₂ • T.2.1 =
              μ₀ • T.1 + μ₂ • T.2.1 + μ₁ • T.2.2 := by abel
          rw [hq_comm]
          refine ⟨(hTri2D_iff T _).mpr ⟨μ₀, μ₂, μ₁, h0, h2, h1, by linarith, rfl⟩, ?_⟩
          rw [hPhi_aff3 T hT μ₀ μ₂ μ₁ h0 h2 h1 (by linarith)]
          abel
    obtain ⟨hCT_eq, hST_eq, hDet_pos, ⟨hp'0_in, hp'1_in, hp'2_in⟩, hHull_p'⟩ := hOrient
    obtain ⟨hRecon, hBary, hCell, hAff0⟩ := hCone_props R'₀ R'₁ R'₂ hDet_pos
    refine ⟨?_, ?_⟩
    · intro s α₀ α₁ α₂ hs0 hs1 hα₀ hα₁ hα₂ hαsum
      rw [hCT_eq, hCell]
      by_cases hpos : 0 < det3Vec (P_std (Φ T.1)) (P_std (Φ T.2.1)) (P_std (Φ T.2.2))
      · have hp' : p' = (T.1, T.2.1, T.2.2) := by simp only [p', hpos, ↓reduceIte]
        have hu_eq : (s * α₀) • P_std (Φ T.1) + (s * α₁) • P_std (Φ T.2.1) +
            (s * α₂) • P_std (Φ T.2.2) =
            (s * α₀) • R'₀ + (s * α₁) • R'₁ + (s * α₂) • R'₂ := by
          dsimp [R'₀, R'₁, R'₂]; rw [hp']
        rw [hu_eq]
        obtain ⟨hb1, hb2, hb3, hb0⟩ := hBary (s * α₀) (s * α₁) (s * α₂)
        rw [hb0, hb1, hb2, hb3]
        have hsum_b : s * α₀ + s * α₁ + s * α₂ = s := by
          calc s * α₀ + s * α₁ + s * α₂ = s * (α₀ + α₁ + α₂) := by ring
            _ = s := by rw [hαsum, mul_one]
        exact ⟨by linarith, mul_nonneg hs0 hα₀, mul_nonneg hs0 hα₁, mul_nonneg hs0 hα₂⟩
      · have hp' : p' = (T.1, T.2.2, T.2.1) := by simp only [p', hpos, ↓reduceIte]
        have hu_eq : (s * α₀) • P_std (Φ T.1) + (s * α₁) • P_std (Φ T.2.1) +
            (s * α₂) • P_std (Φ T.2.2) =
            (s * α₀) • R'₀ + (s * α₂) • R'₁ + (s * α₁) • R'₂ := by
          dsimp [R'₀, R'₁, R'₂]; rw [hp']; abel
        rw [hu_eq]
        obtain ⟨hb1, hb2, hb3, hb0⟩ := hBary (s * α₀) (s * α₂) (s * α₁)
        rw [hb0, hb1, hb2, hb3]
        have hsum_b : s * α₀ + s * α₂ + s * α₁ = s := by
          calc s * α₀ + s * α₂ + s * α₁ = s * (α₀ + α₁ + α₂) := by ring
            _ = s := by rw [hαsum, mul_one]
        exact ⟨by linarith, mul_nonneg hs0 hα₀, mul_nonneg hs0 hα₂, mul_nonneg hs0 hα₁⟩
    · intro u hu
      rw [hCT_eq] at hu ⊢
      rw [hST_eq, hAff0 (lift2D p'.1) (lift2D p'.2.1) (lift2D p'.2.2) u]
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hCell u).mp hu
      set b₁ := tetBary1 (0, R'₀, R'₁, R'₂) u
      set b₂ := tetBary2 (0, R'₀, R'₁, R'₂) u
      set b₃ := tetBary3 (0, R'₀, R'₁, R'₂) u
      have hb_le1 : b₁ + b₂ + b₃ ≤ 1 := by
        dsimp only [tetBary0] at hb0; linarith
      have hu_rec : u = b₁ • R'₀ + b₂ • R'₁ + b₃ • R'₂ := (hRecon u).symm
      have hΦp'0 : Φ p'.1 ∈ simplexCarrier N f := hSub_f ⟨p'.1, hp'0_in, rfl⟩
      have hΦp'1 : Φ p'.2.1 ∈ simplexCarrier N f := hSub_f ⟨p'.2.1, hp'1_in, rfl⟩
      have hΦp'2 : Φ p'.2.2 ∈ simplexCarrier N f := hSub_f ⟨p'.2.2, hp'2_in, rfl⟩
      have hR'0_sum : R'₀ 0 + R'₀ 1 + R'₀ 2 = 1 := (hw_f_decomp _ hΦp'0).2
      have hR'1_sum : R'₁ 0 + R'₁ 1 + R'₁ 2 = 1 := (hw_f_decomp _ hΦp'1).2
      have hR'2_sum : R'₂ 0 + R'₂ 1 + R'₂ 2 = 1 := (hw_f_decomp _ hΦp'2).2
      have hs_eq_b : s_fn u = b₁ + b₂ + b₃ := by
        dsimp only [s_fn]
        conv_lhs => rw [hu_rec]
        change (b₁ * R'₀ 0 + b₂ * R'₁ 0 + b₃ * R'₂ 0) +
               (b₁ * R'₀ 1 + b₂ * R'₁ 1 + b₃ * R'₂ 1) +
               (b₁ * R'₀ 2 + b₂ * R'₁ 2 + b₃ * R'₂ 2) = b₁ + b₂ + b₃
        linear_combination b₁ * hR'0_sum + b₂ * hR'1_sum + b₃ * hR'2_sum
      by_cases hs : s_fn u ≤ 0
      · have hb1_0 : b₁ = 0 := by linarith
        have hb2_0 : b₂ = 0 := by linarith
        have hb3_0 : b₃ = 0 := by linarith
        rw [hF0_le u hs, hb1_0, hb2_0, hb3_0]
        simp
      · have hs_pos : 0 < s_fn u := not_le.mp hs
        have hs_ne : s_fn u ≠ 0 := ne_of_gt hs_pos
        have hsinv_nn : 0 ≤ (s_fn u)⁻¹ := le_of_lt (inv_pos.mpr hs_pos)
        let μ₀ := (s_fn u)⁻¹ * b₁
        let μ₁ := (s_fn u)⁻¹ * b₂
        let μ₂ := (s_fn u)⁻¹ * b₃
        have hμ0 : 0 ≤ μ₀ := mul_nonneg hsinv_nn hb1
        have hμ1 : 0 ≤ μ₁ := mul_nonneg hsinv_nn hb2
        have hμ2 : 0 ≤ μ₂ := mul_nonneg hsinv_nn hb3
        have hμ_sum : μ₀ + μ₁ + μ₂ = 1 := by
          dsimp [μ₀, μ₁, μ₂]
          calc (s_fn u)⁻¹ * b₁ + (s_fn u)⁻¹ * b₂ + (s_fn u)⁻¹ * b₃
              = (s_fn u)⁻¹ * s_fn u := by rw [hs_eq_b]; ring
            _ = 1 := inv_mul_cancel₀ hs_ne
        let q : ℝ × ℝ := μ₀ • p'.1 + μ₁ • p'.2.1 + μ₂ • p'.2.2
        obtain ⟨hq_hull, hΦq_eq⟩ := hHull_p' μ₀ μ₁ μ₂ hμ0 hμ1 hμ2 hμ_sum
        have hq_sq : q ∈ closedSquare2 1 := hHull_sub_sq T hT hq_hull
        have hΦq_f : Φ q ∈ simplexCarrier N f := hSub_f ⟨q, hq_hull, rfl⟩
        have hu_nn : 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 := by
          rw [hu_rec]
          exact ⟨add_nonneg (add_nonneg (mul_nonneg hb1 (hΦp'0.1 c₀))
              (mul_nonneg hb2 (hΦp'1.1 c₀))) (mul_nonneg hb3 (hΦp'2.1 c₀)),
            add_nonneg (add_nonneg (mul_nonneg hb1 (hΦp'0.1 c₁))
              (mul_nonneg hb2 (hΦp'1.1 c₁))) (mul_nonneg hb3 (hΦp'2.1 c₁)),
            add_nonneg (add_nonneg (mul_nonneg hb1 (hΦp'0.1 c₂))
              (mul_nonneg hb2 (hΦp'1.1 c₂))) (mul_nonneg hb3 (hΦp'2.1 c₂))⟩
        have hz_f : z_ray u ∈ simplexCarrier N f :=
          hz_ray_mem u hu_nn.1 hu_nn.2.1 hu_nn.2.2 hs_pos
        have hP_eq : P_std (Φ q) = P_std (z_ray u) := by
          calc P_std (Φ q)
              = μ₀ • R'₀ + μ₁ • R'₁ + μ₂ • R'₂ := by rw [hΦq_eq, hPstd_lin3]
            _ = (s_fn u)⁻¹ • (b₁ • R'₀ + b₂ • R'₁ + b₃ • R'₂) := by
                dsimp [μ₀, μ₁, μ₂]; simp only [smul_add, smul_smul]
            _ = (s_fn u)⁻¹ • u := by rw [← hu_rec]
            _ = P_std (z_ray u) := (hPstd_zray u).symm
        have hΦq_z : Φ q = z_ray u := hPstd_inj hΦq_f hz_f hP_eq
        have hΦinv_z : Φ_inv (z_ray u) = q := by
          rw [← hΦq_z, hLeft_Φ q hq_sq]
        have hss : s_fn u * (s_fn u)⁻¹ = 1 := mul_inv_cancel₀ hs_ne
        rw [hF0_pos u hs, hΦinv_z]
        refine hExtR3 ?_ ?_ ?_
        · change s_fn u * (((s_fn u)⁻¹ * b₁) * p'.1.1 + ((s_fn u)⁻¹ * b₂) * p'.2.1.1 +
              ((s_fn u)⁻¹ * b₃) * p'.2.2.1) = b₁ * p'.1.1 + b₂ * p'.2.1.1 + b₃ * p'.2.2.1
          linear_combination (b₁ * p'.1.1 + b₂ * p'.2.1.1 + b₃ * p'.2.2.1) * hss
        · change s_fn u * (((s_fn u)⁻¹ * b₁) * p'.1.2 + ((s_fn u)⁻¹ * b₂) * p'.2.1.2 +
              ((s_fn u)⁻¹ * b₃) * p'.2.2.2) = b₁ * p'.1.2 + b₂ * p'.2.1.2 + b₃ * p'.2.2.2
          linear_combination (b₁ * p'.1.2 + b₂ * p'.2.1.2 + b₃ * p'.2.2.2) * hss
        · change s_fn u = b₁ * 1 + b₂ * 1 + b₃ * 1
          linarith

  
  have hPullback_le : ∀ (M : R3 →ᵃ[ℝ] R3) (h : R3 × ℝ) (u : R3),
      inner ℝ (pullbackPlane3 M h).1 u ≤ (pullbackPlane3 M h).2 ↔
      inner ℝ h.1 (M u) ≤ h.2 := by
    intro M h u
    have hMu : M u = M.linear u + M 0 := congrFun (AffineMap.decomp M) u
    have hAdj : inner ℝ (pullbackPlane3 M h).1 u = inner ℝ h.1 (M u) - inner ℝ h.1 (M 0) := by
      dsimp only [pullbackPlane3]
      rw [LinearMap.adjoint_inner_left, hMu, inner_add_right]
      ring
    rw [hAdj]
    dsimp only [pullbackPlane3]
    constructor <;> intro hle <;> linarith

  let planes_Tbdry : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 (-1) 0 0, 0),
     (BraidClosure.mkR3 0 (-1) 0, 0),
     (BraidClosure.mkR3 0 0 (-1), 0),
     (one_vec, 1)]
  have hTbdry_eq : polyCellSet planes_Tbdry = stdTetSet3 := by
    ext u
    simp only [polyCellSet, planes_Tbdry, stdTetSet3, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [hInner, hInner, hInner, hInner]
    dsimp only [one_vec, BraidClosure.mkR3]
    simp

  have hTet_sub_cube1 : stdTetSet3 ⊆ closedCube3 1 := by
    intro u ⟨hu0, hu1, hu2, hus⟩
    exact hForall3
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)

  let planes_tet : List (R3 × ℝ) :=
    planes_Tbdry ++ sqTris_f.flatMap (fun T => (tetCell (C_T T)).map (pullbackPlane3 A_slot))
  obtain ⟨cells_all, hPart_all, hSign_all⟩ := hCubeArr 1 zero_lt_one planes_tet
  let pred_tet : PolyCell3 → Bool := fun C =>
    @decide (polyCellSet C ⊆ stdTetSet3) (Classical.propDecidable _)
  let cells_tet : List PolyCell3 := cells_all.filter pred_tet
  have hMem_cells_tet : ∀ C, C ∈ cells_tet ↔
      C ∈ cells_all ∧ polyCellSet C ⊆ stdTetSet3 := by
    intro C
    simp only [cells_tet, pred_tet, List.mem_filter,
      @decide_eq_true_eq (polyCellSet C ⊆ stdTetSet3) (Classical.propDecidable _)]

  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hClosed_union : ∀ L : List PolyCell3,
      IsClosed {u : R3 | ∃ C ∈ L, u ∈ polyCellSet C} := by
    intro L
    induction L with
    | nil =>
      have hEq : {u : R3 | ∃ C ∈ ([] : List PolyCell3), u ∈ polyCellSet C} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons C₀ Cs ih =>
      have hEq : {u : R3 | ∃ C ∈ C₀ :: Cs, u ∈ polyCellSet C} =
          polyCellSet C₀ ∪ {u : R3 | ∃ C ∈ Cs, u ∈ polyCellSet C} := by
        ext x; simp [exists_eq_or_imp]
      rw [hEq]; exact (hClosed_cell C₀).union ih

  have hPart_tet : IsPolyCellPartition stdTetSet3 cells_tet := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      exact hPart_all.1 C ((hMem_cells_tet C).mp hC).1
    · intro i j hij
      have hPair_all : cells_all.Pairwise
          (fun C₁ C₂ => Disjoint (interior (polyCellSet C₁)) (interior (polyCellSet C₂))) :=
        List.pairwise_iff_getElem.mpr fun a b ha hb hab =>
          hPart_all.2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => Nat.ne_of_lt hab (Fin.ext_iff.mp h))
      have hPair_tet := hPair_all.filter pred_tet
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (List.pairwise_iff_getElem.mp hPair_tet) i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · exact ((List.pairwise_iff_getElem.mp hPair_tet) j.val i.val j.isLt i.isLt hgt).symm
    · let S_union : Set R3 := {w : R3 | ∃ C ∈ cells_tet, w ∈ polyCellSet C}
      have hOpen_in_union : ∀ w : R3,
          0 < w 0 → 0 < w 1 → 0 < w 2 → w 0 + w 1 + w 2 < 1 → w ∈ S_union := by
        intro w hw0 hw1 hw2 hws
        have hw_cube : w ∈ closedCube3 1 :=
          hTet_sub_cube1 ⟨le_of_lt hw0, le_of_lt hw1, le_of_lt hw2, le_of_lt hws⟩
        rw [hPart_all.2.2] at hw_cube
        obtain ⟨C, hC_all, hw_C⟩ := hw_cube
        refine ⟨C, (hMem_cells_tet C).mpr ⟨hC_all, ?_⟩, hw_C⟩
        rw [← hTbdry_eq]
        intro x hx p hp
        have hp_tet : p ∈ planes_tet := List.mem_append_left _ hp
        have hp_strict : inner ℝ p.1 w < p.2 := by
          simp only [planes_Tbdry, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;>
          · rw [hInner]; dsimp only [one_vec, BraidClosure.mkR3]; simp; linarith
        rcases hSign_all C hC_all p hp_tet with hLe | hGe
        · exact hLe x hx
        · linarith [hGe w hw_C]
      ext u
      constructor
      · intro hu
        change u ∈ {w : R3 | ∃ C ∈ cells_tet, w ∈ polyCellSet C}
        rw [← (hClosed_union cells_tet).closure_eq, Metric.mem_closure_iff]
        intro ε hε
        rcases hu with ⟨hu0, hu1, hu2, hus⟩
        let u_c : R3 := BraidClosure.mkR3 (1 / 8) (1 / 8) (1 / 8)
        let θ : ℝ := min (1 / 2) (ε / 5)
        have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
        have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
        have hθ_le_eps : θ ≤ ε / 5 := min_le_right _ _
        have h1θ_pos : 0 < 1 - θ := by linarith
        let w : R3 := (1 - θ) • u + θ • u_c
        have hw_mem : w ∈ S_union := by
          refine hOpen_in_union w ?_ ?_ ?_ ?_
          · change 0 < (1 - θ) * u 0 + θ * (1 / 8)
            nlinarith
          · change 0 < (1 - θ) * u 1 + θ * (1 / 8)
            nlinarith
          · change 0 < (1 - θ) * u 2 + θ * (1 / 8)
            nlinarith
          · change ((1 - θ) * u 0 + θ * (1 / 8)) +
                   ((1 - θ) * u 1 + θ * (1 / 8)) +
                   ((1 - θ) * u 2 + θ * (1 / 8)) < 1
            nlinarith
        refine ⟨w, hw_mem, ?_⟩
        rw [dist_eq_norm]
        have hdiff : u - w = θ • (u - u_c) := by
          dsimp [w]; rw [sub_smul, one_smul, smul_sub]; abel
        have hnorm_uc : ‖u - u_c‖ ≤ 2 := by
          have := hNorm_le_two_sup (u - u_c) 1 (by norm_num) (hForall3
            (by change |u 0 - 1 / 8| ≤ 1; rw [abs_le]; constructor <;> linarith)
            (by change |u 1 - 1 / 8| ≤ 1; rw [abs_le]; constructor <;> linarith)
            (by change |u 2 - 1 / 8| ≤ 1; rw [abs_le]; constructor <;> linarith))
          linarith
        rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        nlinarith
      · rintro ⟨C, hC, huC⟩
        exact ((hMem_cells_tet C).mp hC).2 huC

  have hSignInt : ∀ (S : Set R3) (u_star : R3) (r_star : ℝ) (p : R3 × ℝ),
      0 < r_star →
      Metric.ball u_star r_star ⊆ S →
      ((∀ u ∈ S, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ S, p.2 ≤ inner ℝ p.1 u)) →
      inner ℝ p.1 u_star ≤ p.2 →
      ∀ u ∈ S, inner ℝ p.1 u ≤ p.2 := by
    intro S u_star r_star ⟨w, d⟩ hr hBall hDisj hStar
    rcases hDisj with hLe | hGe
    · exact hLe
    · intro u _hu
      by_cases hw : w = 0
      · subst hw; rw [inner_zero_left] at hStar ⊢; exact hStar
      · exfalso
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hw_ne : ‖w‖ ≠ 0 := ne_of_gt hw_pos
        let c : ℝ := r_star / (2 * ‖w‖)
        have hc_pos : 0 < c := div_pos hr (by linarith)
        let u' : R3 := u_star - c • w
        have hu'_ball : u' ∈ Metric.ball u_star r_star := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : u' - u_star = -(c • w) := by dsimp [u']; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
          have : c * ‖w‖ = r_star / 2 := by dsimp [c]; field_simp [hw_ne]
          linarith
        have hGe' : d ≤ inner ℝ w u' := hGe u' (hBall hu'_ball)
        have hInner_u' : inner ℝ w u' = inner ℝ w u_star - (r_star / 2) * ‖w‖ := by
          dsimp [u']
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          dsimp [c]; field_simp [hw_ne]
        rw [hInner_u'] at hGe'
        nlinarith

  
  have hAff_tet : ∀ C ∈ cells_tet, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn F B (polyCellSet C) := by
    intro C hC
    obtain ⟨hC_all, hC_sub⟩ := (hMem_cells_tet C).mp hC
    obtain ⟨u_star, hu_star_int⟩ := hPart_tet.1 C hC
    obtain ⟨r_star, hr_star, hBall_int⟩ :=
      Metric.isOpen_iff.mp isOpen_interior u_star hu_star_int
    have hBall_C : Metric.ball u_star r_star ⊆ polyCellSet C :=
      fun x hx => interior_subset (hBall_int hx)
    have hBall_tet : Metric.ball u_star r_star ⊆ stdTetSet3 :=
      fun x hx => hC_sub (hBall_C hx)
    have hStep_ball : ∀ (e : R3), (∀ i : Fin 3, |e i| ≤ 1) →
        u_star - (r_star / 4) • e ∈ stdTetSet3 ∧
        u_star + (r_star / 4) • e ∈ stdTetSet3 := by
      intro e he
      have hr4 : 0 ≤ r_star / 4 := by linarith
      have hnorm_δ : ‖(r_star / 4) • e‖ < r_star := by
        have hle : ‖(r_star / 4) • e‖ ≤ 2 * (r_star / 4) := by
          refine hNorm_le_two_sup _ (r_star / 4) hr4 (fun i => ?_)
          change |(r_star / 4) * e i| ≤ r_star / 4
          rw [abs_mul, abs_of_nonneg hr4]
          nlinarith [he i]
        linarith
      refine ⟨hBall_tet ?_, hBall_tet ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : u_star - (r_star / 4) • e - u_star = -((r_star / 4) • e) := by abel
        rwa [this, norm_neg]
      · rw [Metric.mem_ball, dist_eq_norm]
        have : u_star + (r_star / 4) • e - u_star = (r_star / 4) • e := by abel
        rwa [this]
    have he0_bd : ∀ i : Fin 3, |e₀ i| ≤ 1 :=
      hForall3 (by dsimp [e₀, BraidClosure.mkR3]; norm_num)
               (by dsimp [e₀, BraidClosure.mkR3]; norm_num)
               (by dsimp [e₀, BraidClosure.mkR3]; norm_num)
    have he1_bd : ∀ i : Fin 3, |e₁ i| ≤ 1 :=
      hForall3 (by dsimp [e₁, BraidClosure.mkR3]; norm_num)
               (by dsimp [e₁, BraidClosure.mkR3]; norm_num)
               (by dsimp [e₁, BraidClosure.mkR3]; norm_num)
    have he2_bd : ∀ i : Fin 3, |e₂ i| ≤ 1 :=
      hForall3 (by dsimp [e₂, BraidClosure.mkR3]; norm_num)
               (by dsimp [e₂, BraidClosure.mkR3]; norm_num)
               (by dsimp [e₂, BraidClosure.mkR3]; norm_num)
    have hu_m0 := (hStep_ball e₀ he0_bd).1.1
    have hu_m1 := (hStep_ball e₁ he1_bd).1.2.1
    have hu_m2 := (hStep_ball e₂ he2_bd).1.2.2.1
    have hu_p0 := (hStep_ball e₀ he0_bd).2.2.2.2
    change 0 ≤ u_star 0 - (r_star / 4) * 1 at hu_m0
    change 0 ≤ u_star 1 - (r_star / 4) * 1 at hu_m1
    change 0 ≤ u_star 2 - (r_star / 4) * 1 at hu_m2
    change (u_star 0 + (r_star / 4) * 1) + (u_star 1 + (r_star / 4) * 0) +
           (u_star 2 + (r_star / 4) * 0) ≤ 1 at hu_p0
    obtain ⟨hu'0, hu'1, hu'2, hu's⟩ := hAslot_open u_star
      (by linarith) (by linarith) (by linarith) (by linarith)
    set u' := A_slot u_star
    have hs'_pos : 0 < s_fn u' := by dsimp [s_fn]; linarith
    have hs'_le1 : s_fn u' ≤ 1 := by dsimp [s_fn]; linarith
    have hs'_ne : s_fn u' ≠ 0 := ne_of_gt hs'_pos
    set z' := z_ray u'
    have hz'_f : z' ∈ simplexCarrier N f :=
      hz_ray_mem u' (le_of_lt hu'0) (le_of_lt hu'1) (le_of_lt hu'2) hs'_pos
    have hz'_surf : z' ∈ surf2Carrier N lkTris := ⟨f, hf_lk, hz'_f⟩
    have hz'_pos0 : 0 < z' c₀ := by
      dsimp only [z']; rw [(hz_ray_eval u').1]; exact mul_pos (inv_pos.mpr hs'_pos) hu'0
    have hz'_pos1 : 0 < z' c₁ := by
      dsimp only [z']; rw [(hz_ray_eval u').2.1]; exact mul_pos (inv_pos.mpr hs'_pos) hu'1
    have hz'_pos2 : 0 < z' c₂ := by
      dsimp only [z']; rw [(hz_ray_eval u').2.2]; exact mul_pos (inv_pos.mpr hs'_pos) hu'2
    obtain ⟨hq'_sq, hΦq'⟩ := hRight_Φ z' hz'_surf
    set q' := Φ_inv z'
    rw [hSqTri.2.2] at hq'_sq
    obtain ⟨T₀, hT₀, hq'_hull⟩ := hq'_sq
    obtain ⟨g, hg_lk, hSub_g⟩ := (hAff_Φ T₀ hT₀).2
    have hz'_g : z' ∈ simplexCarrier N g := by
      rw [← hΦq']
      exact hSub_g ⟨q', hq'_hull, rfl⟩
    have hf_sub_g : f ⊆ g := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      by_contra hnot
      have h0 : z' x = 0 := hz'_g.2.2 x hnot
      rcases hx with rfl | rfl | rfl <;> linarith
    have hf_eq_g : f = g :=
      Finset.eq_of_subset_of_card_le hf_sub_g (by rw [hf_card, (hLkCard g hg_lk).1])
    have hT₀_f : T₀ ∈ sqTris_f :=
      (hMem_sqTris_f T₀).mpr ⟨hT₀, hf_eq_g ▸ hSub_g⟩

    
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, hq'_bary⟩ := (hTri2D_iff T₀ q').mp hq'_hull
    have hz'_bary : z' = α₀ • Φ T₀.1 + α₁ • Φ T₀.2.1 + α₂ • Φ T₀.2.2 := by
      calc z' = Φ q' := hΦq'.symm
        _ = α₀ • Φ T₀.1 + α₁ • Φ T₀.2.1 + α₂ • Φ T₀.2.2 := by
            rw [hq'_bary, hPhi_aff3 T₀ hT₀ α₀ α₁ α₂ hα₀ hα₁ hα₂ hαsum]
    have hu'_bary : u' =
        (s_fn u' * α₀) • P_std (Φ T₀.1) +
        (s_fn u' * α₁) • P_std (Φ T₀.2.1) +
        (s_fn u' * α₂) • P_std (Φ T₀.2.2) := by
      have hP : (s_fn u')⁻¹ • u' =
          α₀ • P_std (Φ T₀.1) + α₁ • P_std (Φ T₀.2.1) + α₂ • P_std (Φ T₀.2.2) := by
        calc (s_fn u')⁻¹ • u' = P_std z' := (hPstd_zray u').symm
          _ = α₀ • P_std (Φ T₀.1) + α₁ • P_std (Φ T₀.2.1) + α₂ • P_std (Φ T₀.2.2) := by
              rw [hz'_bary, hPstd_lin3]
      calc u' = s_fn u' • ((s_fn u')⁻¹ • u') := (smul_inv_smul₀ hs'_ne u').symm
        _ = (s_fn u' * α₀) • P_std (Φ T₀.1) +
            (s_fn u' * α₁) • P_std (Φ T₀.2.1) +
            (s_fn u' * α₂) • P_std (Φ T₀.2.2) := by
            rw [hP, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hu'_in_cone : u' ∈ polyCellSet (tetCell (C_T T₀)) := by
      rw [hu'_bary]
      exact (hSubCone_spec T₀ hT₀_f).1 (s_fn u') α₀ α₁ α₂
        (le_of_lt hs'_pos) hs'_le1 hα₀ hα₁ hα₂ hαsum

    
    have hC_in_cone : ∀ u ∈ polyCellSet C, A_slot u ∈ polyCellSet (tetCell (C_T T₀)) := by
      intro u hu h hh
      let p := pullbackPlane3 A_slot h
      have hp_tet : p ∈ planes_tet := by
        refine List.mem_append_right _ ?_
        rw [List.mem_flatMap]
        exact ⟨T₀, hT₀_f, List.mem_map.mpr ⟨h, hh, rfl⟩⟩
      have hp_star : inner ℝ p.1 u_star ≤ p.2 :=
        (hPullback_le A_slot h u_star).mpr (hu'_in_cone h hh)
      have hp_u : inner ℝ p.1 u ≤ p.2 :=
        hSignInt (polyCellSet C) u_star r_star p hr_star hBall_C
          (hSign_all C hC_all p hp_tet) hp_star u hu
      exact (hPullback_le A_slot h u).mp hp_u

    refine ⟨(tetAffineMap (C_T T₀) (S_T T₀)).comp A_slot, ?_⟩
    intro u hu
    rw [hF_eq u, AffineMap.comp_apply]
    exact (hSubCone_spec T₀ hT₀_f).2 (hC_in_cone u hu)

  exact ⟨⟨hCont_F, cells_tet, hPart_tet, hAff_tet⟩, hInj_F, hMaps_F⟩


theorem fc1_bdry_link_disk_to_half_cube_star_chart : CombDisk2SquareParamProp →
    (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    ∀ (K : ZHCombMan3), IsFC1CombMan3 K →
    ∀ (v : Fin K.n), (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
      ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
        let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
        ContinuousOn φ_v (K.closedStar v) ∧
        IsZHChartPAOn H_plus ψ_v ∧
        (∀ t ∈ K.tets, v ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
        Set.MapsTo φ_v (K.closedStar v) H_plus ∧
        Set.MapsTo ψ_v H_plus (K.closedStar v) ∧
        (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
        (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
        φ_v (Pi.single v 1) = 0 ∧
        φ_v '' (K.closedStar v ∩ K.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
        φ_v '' {w ∈ K.closedStar v | w v = 0} =
          {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} :=
by
  intro hDiskParam hCubeArr K hFC1 v hv_bdry
  let lkTris : List (Finset (Fin K.n)) :=
    (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v})
  have hDisk : IsCombDisk2 K.n lkTris := ((hFC1.2.2.2.2.2.2 v).2 hv_bdry).1
  obtain ⟨cyc_v, hCyc_v⟩ := comb_disk2_exists_bdry_cycle_walk K.n lkTris hDisk
  obtain ⟨sqTris, Φ, _θ, hSqTri, hCont_Φ, hInj_Φ, hImg_Φ, hAff_Φ, hBdry_Φ, _⟩ :=
    hDiskParam K.n lkTris cyc_v hDisk hCyc_v
  obtain ⟨hCont_Ufwd, hCont_Uinv, hMaps_Ufwd, hMaps_Uinv, hLeft_U, hRight_U, hUinv0,
      hImg_Walls, hImg_Top, hPA_Uinv, planes_U, lin_U, hLin_U⟩ :=
    fc1_half_cube_to_flat_pyr_pl_bijection hCubeArr
  obtain ⟨Φ_inv, _hCont_Φinv, hMaps_Φinv, hLeft_Φ, hRight_Φ, hCont_Φpyr, hCont_Ψpyr,
      hMaps_Φpyr, hMaps_Ψpyr, hLeft_pyr, hRight_pyr, hΦpyr_ev, hImg_bdry_pyr, hImg_link_pyr⟩ :=
    fc1_pyr_cone_star_top_homeo_and_bdry K hFC1 v hv_bdry Φ hCont_Φ hInj_Φ hImg_Φ hBdry_Φ
  let φ_pyr : (Fin K.n → ℝ) → R3 := fc1PyrConePhi v Φ_inv
  let ψ_pyr : R3 → (Fin K.n → ℝ) := fc1PyrConePsi v Φ
  let φ_v : (Fin K.n → ℝ) → R3 := fc1PyrToHalfCube ∘ φ_pyr
  let ψ_v : R3 → (Fin K.n → ℝ) := ψ_pyr ∘ fc1HalfCubeToPyr
  have hLkCardNotMem : ∀ f ∈ lkTris, f.card = 3 ∧ v ∉ f := by
    intro f hf
    refine ⟨hDisk.2.2.1 f hf, ?_⟩
    rcases List.mem_map.mp hf with ⟨t', _, rfl⟩
    simp
  refine ⟨φ_v, ψ_v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hCont_Uinv.comp_continuousOn hCont_Φpyr
  · exact fc1_half_cube_pyr_cone_chart_pa hCubeArr K.n v sqTris Φ fc1HalfCubeToPyr
      planes_U lin_U hSqTri hCont_Φ (fun T hT => (hAff_Φ T hT).1)
      hCont_Ufwd hMaps_Ufwd hLin_U hCont_Ψpyr
  · intro t ht hv_t
    have hMem_lk : zhTetFinset t \ {v} ∈ lkTris :=
      List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hv_t⟩, rfl⟩
    have hCont_tet : ContinuousOn φ_pyr (zhSimplexCarrier K.n (zhTetFinset t)) :=
      hCont_Φpyr.mono (fun w hw => ⟨t, ht, hv_t, hw⟩)
    obtain ⟨hPA_Ft, hInj_Ft, hMaps_Ft⟩ :=
      fc1_pyr_cone_tet_pa_on_std_tet hCubeArr K.n v lkTris sqTris Φ Φ_inv t
        hLkCardNotMem hSqTri hCont_Φ hInj_Φ hImg_Φ hAff_Φ hLeft_Φ
        (fun z hz => ⟨hMaps_Φinv hz, hRight_Φ z hz⟩)
        hCont_tet (hFC1.2.2.1 t ht) hv_t hMem_lk
    exact piecewise_affine_and_global_pl_homeo_comp.1 stdTetSet3 fc1FlatPyrPlusSet
      (φ_pyr ∘ zhStdTetEmbed K.n t) fc1PyrToHalfCube hPA_Ft hInj_Ft hMaps_Ft hPA_Uinv
  · exact hMaps_Uinv.comp hMaps_Φpyr
  · exact hMaps_Ψpyr.comp hMaps_Ufwd
  · intro w hw
    dsimp only [φ_v, ψ_v, φ_pyr, ψ_pyr, Function.comp_apply]
    rw [hRight_U _ (hMaps_Φpyr hw), hLeft_pyr w hw]
  · intro x hx
    dsimp only [φ_v, ψ_v, φ_pyr, ψ_pyr, Function.comp_apply]
    rw [hRight_pyr _ (hMaps_Ufwd hx), hLeft_U x hx]
  · dsimp only [φ_v, φ_pyr, Function.comp_apply]
    rw [hΦpyr_ev, hUinv0]
  · change (fc1PyrToHalfCube ∘ φ_pyr) '' (K.closedStar v ∩ K.bdryCarrier) =
      {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0}
    rw [Set.image_comp, hImg_bdry_pyr, hImg_Walls]
  · change (fc1PyrToHalfCube ∘ φ_pyr) '' {w ∈ K.closedStar v | w v = 0} =
      {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
    rw [Set.image_comp, hImg_link_pyr, hImg_Top]


theorem fc1_comb_links_iff_orientable_pl_man3 : CombDisk2SquareParamProp →
    ∀ (K : ZHCombMan3), IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K :=
by
  intro hDiskParam K
  constructor
  · intro hMan
    refine ⟨hMan.1, hMan.2.1, hMan.2.2.1, hMan.2.2.2.1, hMan.2.2.2.2.1, hMan.2.2.2.2.2.1, ?_⟩
    intro v
    let lkTris := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v})
    obtain ⟨hIntTop, hBdryTop⟩ := fc1_pl_man3_link_topology_and_no_chords K hMan v
    constructor
    · intro hv_int
      obtain ⟨hClosed, hConn, hBdryEmpty, φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ,
          hLeft_φ, hRight_φ⟩ := hIntTop hv_int
      have hEuler := (fc1_surf2_sphere_or_cap_homeo_euler K.n lkTris
        hClosed.1 hClosed.2.1 hClosed.2.2.1
        (fun e he => Or.inr (hClosed.2.2.2.1 e he))
        (fun u hu => (hClosed.2.2.2.2 u hu).1)
        hConn).1 hBdryEmpty ⟨φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ⟩
      exact ⟨hClosed, hConn, hEuler⟩
    · intro hv_bdry
      obtain ⟨hLkNe, hLkNodup, hLkCard3, hLkMult, hLkVerts, hLkConn, hBdryNe, hBdryConn,
          hBdryIff, hNoChords, φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ,
          hLeft_φ, hRight_φ⟩ := hBdryTop hv_bdry
      have hEuler := (fc1_surf2_sphere_or_cap_homeo_euler K.n lkTris
        hLkNe hLkNodup hLkCard3 hLkMult
        (fun u hu => (hLkVerts u hu).1)
        hLkConn).2 hBdryNe ⟨φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ⟩
      have hDisk : IsCombDisk2 K.n lkTris :=
        ⟨hLkNe, hLkNodup, hLkCard3, hLkMult, hLkVerts, hLkConn, hBdryNe, hBdryConn, hEuler⟩
      exact ⟨hDisk, hBdryIff, hNoChords⟩
  · intro hFC1
    refine ⟨hFC1.1, hFC1.2.1, hFC1.2.2.1, hFC1.2.2.2.1, hFC1.2.2.2.2.1, hFC1.2.2.2.2.2.1, ?_⟩
    intro v
    constructor
    · intro hv_int
      obtain ⟨S, _ι_S, hSphere_S, _hInj_ιS, _hNe_ιS, hLiftChart⟩ :=
        fc1_int_link_pbtc_2sphere_bridge K hFC1 v hv_int
      obtain ⟨f₀, hf₀, hDisk_rem, hCyc_rem, _hCard3_f0, hOther_f0, hCarr_S, hInter_S, hBdry_S⟩ :=
        pbtc_comb_2sphere_puncture_is_disk2 S hSphere_S
      let tris_rem := (S.tris.erase f₀).map pbtcTriFinset
      let cyc := [f₀.1, f₀.2.1, f₀.2.2]
      obtain ⟨sqTris, Φ, _θ, hSqTri, hCont_Φ, hInj_Φ, hImg_Φ, hAff_Φ, hBdry_Φ, _⟩ :=
        hDiskParam S.n tris_rem cyc hDisk_rem hCyc_rem
      obtain ⟨β, β_inv, hCont_β, hCont_βinv, hMaps_β, hMaps_βinv, hLeft_β, hRight_β,
          hPA_cone, hPA_tet⟩ :=
        pbtc_square_disk_and_cup_cone_sphere_param S f₀ hf₀
          hSphere_S.1.2.1 hSphere_S.1.2.2.1
          hOther_f0 hCarr_S hInter_S hBdry_S
          sqTris Φ hSqTri hCont_Φ hInj_Φ hImg_Φ hAff_Φ hBdry_Φ
      exact hLiftChart β β_inv hCont_β hCont_βinv hMaps_β hMaps_βinv
        hLeft_β hRight_β hPA_cone hPA_tet
    · intro hv_bdry
      exact fc1_bdry_link_disk_to_half_cube_star_chart
        hDiskParam global_pl_comp_arrangement_and_hull_push.2.1 K hFC1 v hv_bdry

