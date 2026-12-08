import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part85
import Submission.ConwayDiagram.OneHandle.Part20

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem tube_surgered_winding_boundary_component (hWind : WindingEngineSpec)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (p : ℝ × ℝ) (r₀ δ_r δ_col : ℝ)
    (W_core : Set R3)
    (K_pre S K_rem D_pos D_neg : List AnnTri3)
    (P_pos P_neg : List R3)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hTube :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
      let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
      let ℓ₃ : ℝ := c_a - (4 / 16 : ℝ) * δ_col
      0 < δ_col ∧ δ_col ≤ (c₁ - c_a) / 7 ∧
      (∀ z ∈ W_core, z ∈ h_tilde '' {x : R3 | |x 0| ≤ ℓ₂ ∧
        r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r}) ∧
      IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r K_pre ∧
      {z : R3 | z ∈ annSurfCarrier K_pre ∧ ℓ₃ ≤ |h_tilde_inv z 0|} =
        h_tilde '' {x : R3 | ℓ₃ ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      IsTubeSurgeredSplit W_core h_tilde_inv ℓ₃ K_pre S K_rem D_pos D_neg P_pos P_neg) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
    IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r (K_rem ++ D_pos ++ D_neg) ∨
    ∃ (K' K₂ D' : List AnnTri3),
      IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r K' ∧
      annNegTwoChi (K_rem ++ D_pos ++ D_neg) = annNegTwoChi K' + annNegTwoChi K₂ ∧
      K₂ ≠ [] ∧
      IsOrientedTriSurf2 K₂ ∧
      annBdryEdges K₂ = [] ∧
      (∀ u ∈ annSurfVerts K₂, ∀ w ∈ annSurfVerts K₂,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K₂ ∨ (y, x) ∈ annDirEdges K₂) u w) ∧
      IsOrientedTriSurf2 D' ∧
      (∀ t ∈ D', t ∈ K_rem) ∧
      annSurfCarrier D' ⊆ annSurfCarrier S ∧
      ((List.Perm K₂ (D' ++ D_pos) ∧ (annBdryEdges D').Perm (compRevCycEdges P_pos)) ∨
       (List.Perm K₂ (D' ++ D_neg) ∧ (annBdryEdges D').Perm (compRevCycEdges P_neg))) :=
by
  intro c₁ c_a
  let dyadicSegs : ℕ → R3 → R3 → List (R3 × R3) :=
    fun m => Nat.rec (fun u v => [(u, v)])
      (fun _ prev u v =>
        let mid : R3 := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
        prev u mid ++ prev mid v) m
  have hDyadic0 : ∀ u v : R3, dyadicSegs 0 u v = [(u, v)] := fun _ _ => rfl
  have hDyadicS : ∀ (m : ℕ) (u v : R3),
      dyadicSegs (m + 1) u v =
        dyadicSegs m u ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ++
        dyadicSegs m ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) v := fun _ _ _ => rfl
  have hDecTrue : ∀ {P : Prop}, P ↔ @decide P (Classical.propDecidable P) = true :=
    fun {P} => ⟨@decide_eq_true P (Classical.propDecidable P),
      @of_decide_eq_true P (Classical.propDecidable P)⟩
  have hPreconnSubLeft : ∀ {s A B : Set R3},
      IsPreconnected s → IsClosed A → IsClosed B → Disjoint A B →
      s ⊆ A ∪ B → (s ∩ A).Nonempty → s ⊆ A := by
    rintro s A B hs hCA hCB hDisj hSub ⟨y₀, hy₀s, hy₀A⟩ y₁ hy₁s
    by_contra hy₁nA
    have hCov : s ⊆ Bᶜ ∪ Aᶜ := by
      intro z _
      by_cases hzB : z ∈ B
      · exact Or.inr (fun hzA => Set.disjoint_left.mp hDisj hzA hzB)
      · exact Or.inl hzB
    obtain ⟨w, hws, hwBc, hwAc⟩ :=
      hs Bᶜ Aᶜ hCB.isOpen_compl hCA.isOpen_compl hCov
        ⟨y₀, hy₀s, Set.disjoint_left.mp hDisj hy₀A⟩ ⟨y₁, hy₁s, hy₁nA⟩
    rcases hSub hws with hwA | hwB
    · exact hwAc hwA
    · exact hwBc hwB
  have hEndsCol : ∀ (ht ht_inv : R3 → R3) (c_end1 l3 : ℝ) (pt : ℝ × ℝ) (rad : ℝ),
      Continuous ht → (∀ x : R3, ht_inv (ht x) = x) →
      0 < l3 → l3 < c_end1 → 0 < rad →
      let C_p : Set R3 :=
        ht '' {x : R3 | x 0 = c_end1 ∧ max (|x 1 - pt.1|) (|x 2 - pt.2|) = rad}
      let C_n : Set R3 :=
        ht '' {x : R3 | x 0 = -c_end1 ∧ max (|x 1 - pt.1|) (|x 2 - pt.2|) = rad}
      let Cl : Set R3 :=
        ht '' {x : R3 | l3 ≤ |x 0| ∧ |x 0| ≤ c_end1 ∧ max (|x 1 - pt.1|) (|x 2 - pt.2|) = rad}
      C_p.Nonempty ∧ C_n.Nonempty ∧ IsClosed C_p ∧ IsClosed C_n ∧
      IsPreconnected C_p ∧ IsPreconnected C_n ∧ Disjoint C_p C_n ∧
      ht '' {x : R3 | |x 0| = c_end1 ∧ max (|x 1 - pt.1|) (|x 2 - pt.2|) = rad} = C_p ∪ C_n ∧
      (∀ A B : Set R3, IsClosed A → IsClosed B → Disjoint A B →
        C_p ∪ C_n ⊆ A → Cl ⊆ A ∪ B → Cl ⊆ A) := by
    intro ht ht_inv c_end1 l3 pt rad hCont hLeft hl3_pos hl3_lt hrad_pos C_p C_n Cl
    have hc1_pos : 0 < c_end1 := lt_trans hl3_pos hl3_lt
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hEndProps : ∀ c_e : ℝ,
        let Q : Set R3 := {x : R3 | x 0 = c_e ∧ max (|x 1 - pt.1|) (|x 2 - pt.2|) = rad}
        (ht '' Q).Nonempty ∧ IsClosed (ht '' Q) ∧ IsPreconnected (ht '' Q) := by
      intro c_e Q
      have hNe : (ht '' Q).Nonempty := by
        refine ⟨ht (BraidClosure.mkR3 c_e (pt.1 + rad) pt.2),
          BraidClosure.mkR3 c_e (pt.1 + rad) pt.2, ?_, rfl⟩
        change (BraidClosure.mkR3 c_e (pt.1 + rad) pt.2) 0 = c_e ∧
          max (|(BraidClosure.mkR3 c_e (pt.1 + rad) pt.2) 1 - pt.1|)
            (|(BraidClosure.mkR3 c_e (pt.1 + rad) pt.2) 2 - pt.2|) = rad
        simp only [BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_zero, ↓reduceIte, Fin.val_one,
          one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_sub_cancel_left,
          sub_self, abs_of_pos hrad_pos, abs_zero, max_eq_left (le_of_lt hrad_pos), and_self]
      have hClosedQ : IsClosed Q :=
        (isClosed_eq (hCont_coord 0) continuous_const).inter
          (isClosed_eq (((hCont_coord 1).sub continuous_const).abs.max
            ((hCont_coord 2).sub continuous_const).abs) continuous_const)
      let M : ℝ := max (|c_e|) (max (|pt.1| + rad) (|pt.2| + rad))
      have hM0 : 0 ≤ M := le_trans (abs_nonneg c_e) (le_max_left _ _)
      have hCompQ : IsCompact Q := by
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) hClosedQ ?_
        rintro x ⟨hx0, hxm⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hb0 : |x 0| ≤ M := hx0 ▸ le_max_left _ _
        have hb1 : |x 1| ≤ M := by
          have h1 : |x 1 - pt.1| ≤ rad := hxm ▸ le_max_left _ _
          have htri : |x 1| ≤ |x 1 - pt.1| + |pt.1| := by
            calc |x 1| = |(x 1 - pt.1) + pt.1| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
        have hb2 : |x 2| ≤ M := by
          have h2 : |x 2 - pt.2| ≤ rad := hxm ▸ le_max_right _ _
          have htri : |x 2| ≤ |x 2 - pt.2| + |pt.2| := by
            calc |x 2| = |(x 2 - pt.2) + pt.2| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
          intro i
          have hi : |x i| ≤ M := by fin_cases i <;> assumption
          nlinarith [abs_nonneg (x i)]
        have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
        rw [Fin.sum_univ_three] at hnorm_sq
        have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
        have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
        have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
        nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]
      let B_box := fun (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) =>
        {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}
      have hBoxPre : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ, IsPreconnected (B_box a₀ b₀ a₁ b₁ a₂ b₂) := by
        intro a₀ b₀ a₁ b₁ a₂ b₂
        refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
        have hLo : ∀ {a c d : ℝ}, a ≤ c → a ≤ d → a ≤ α * c + β * d := fun {a c d} hc hd => by
          calc a = (α + β) * a := by rw [hαβ, one_mul]
            _ = α * a + β * a := by ring
            _ ≤ α * c + β * d :=
              add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
        have hHi : ∀ {b c d : ℝ}, c ≤ b → d ≤ b → α * c + β * d ≤ b := fun {b c d} hc hd => by
          calc α * c + β * d ≤ α * b + β * b :=
                add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
            _ = (α + β) * b := by ring
            _ = b := by rw [hαβ, one_mul]
        exact ⟨hLo hx.1 hy.1, hHi hx.2.1 hy.2.1, hLo hx.2.2.1 hy.2.2.1, hHi hx.2.2.2.1 hy.2.2.2.1,
          hLo hx.2.2.2.2.1 hy.2.2.2.2.1, hHi hx.2.2.2.2.2 hy.2.2.2.2.2⟩
      let S_E := B_box c_e c_e (pt.1 + rad) (pt.1 + rad) (pt.2 - rad) (pt.2 + rad)
      let S_N := B_box c_e c_e (pt.1 - rad) (pt.1 + rad) (pt.2 + rad) (pt.2 + rad)
      let S_W := B_box c_e c_e (pt.1 - rad) (pt.1 - rad) (pt.2 - rad) (pt.2 + rad)
      let S_S := B_box c_e c_e (pt.1 - rad) (pt.1 + rad) (pt.2 - rad) (pt.2 - rad)
      have hEN : IsPreconnected (S_E ∪ S_N) := by
        refine (hBoxPre _ _ _ _ _ _).union (BraidClosure.mkR3 c_e (pt.1 + rad) (pt.2 + rad))
          ?_ ?_ (hBoxPre _ _ _ _ _ _)
        · dsimp [S_E, B_box, BraidClosure.mkR3]
          exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, by linarith, le_rfl⟩
        · dsimp [S_N, B_box, BraidClosure.mkR3]
          exact ⟨le_rfl, le_rfl, by linarith, le_rfl, le_rfl, le_rfl⟩
      have hENW : IsPreconnected ((S_E ∪ S_N) ∪ S_W) := by
        refine hEN.union (BraidClosure.mkR3 c_e (pt.1 - rad) (pt.2 + rad))
          ?_ ?_ (hBoxPre _ _ _ _ _ _)
        · right; dsimp [S_N, B_box, BraidClosure.mkR3]
          exact ⟨le_rfl, le_rfl, le_rfl, by linarith, le_rfl, le_rfl⟩
        · dsimp [S_W, B_box, BraidClosure.mkR3]
          exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, by linarith, le_rfl⟩
      have hENWS : IsPreconnected (((S_E ∪ S_N) ∪ S_W) ∪ S_S) := by
        refine hENW.union (BraidClosure.mkR3 c_e (pt.1 - rad) (pt.2 - rad))
          ?_ ?_ (hBoxPre _ _ _ _ _ _)
        · right; dsimp [S_W, B_box, BraidClosure.mkR3]
          exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by linarith⟩
        · dsimp [S_S, B_box, BraidClosure.mkR3]
          exact ⟨le_rfl, le_rfl, le_rfl, by linarith, le_rfl, le_rfl⟩
      have hEqQ : Q = (((S_E ∪ S_N) ∪ S_W) ∪ S_S) := by
        ext x
        simp only [Q, S_E, S_N, S_W, S_S, B_box, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨hx0, hxm⟩
          have h1 : |x 1 - pt.1| ≤ rad := hxm ▸ le_max_left _ _
          have h2 : |x 2 - pt.2| ≤ rad := hxm ▸ le_max_right _ _
          rcases abs_le.mp h1 with ⟨hx1a, hx1b⟩
          rcases abs_le.mp h2 with ⟨hx2a, hx2b⟩
          rcases max_choice (|x 1 - pt.1|) (|x 2 - pt.2|) with hm1 | hm2
          · rw [hm1] at hxm
            rcases (abs_eq (le_of_lt hrad_pos)).mp hxm with hpos | hneg
            · left; left; left
              exact ⟨le_of_eq hx0.symm, le_of_eq hx0, by linarith, by linarith, by linarith, by linarith⟩
            · left; right
              exact ⟨le_of_eq hx0.symm, le_of_eq hx0, by linarith, by linarith, by linarith, by linarith⟩
          · rw [hm2] at hxm
            rcases (abs_eq (le_of_lt hrad_pos)).mp hxm with hpos | hneg
            · left; left; right
              exact ⟨le_of_eq hx0.symm, le_of_eq hx0, by linarith, by linarith, by linarith, by linarith⟩
            · right
              exact ⟨le_of_eq hx0.symm, le_of_eq hx0, by linarith, by linarith, by linarith, by linarith⟩
        · rintro (((h | h) | h) | h)
          · exact ⟨le_antisymm h.2.1 h.1, le_antisymm
              (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
              (le_trans (by linarith [le_abs_self (x 1 - pt.1)]) (le_max_left _ _))⟩
          · exact ⟨le_antisymm h.2.1 h.1, le_antisymm
              (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
              (le_trans (by linarith [le_abs_self (x 2 - pt.2)]) (le_max_right _ _))⟩
          · exact ⟨le_antisymm h.2.1 h.1, le_antisymm
              (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
              (le_trans (by linarith [neg_le_abs (x 1 - pt.1)]) (le_max_left _ _))⟩
          · exact ⟨le_antisymm h.2.1 h.1, le_antisymm
              (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
              (le_trans (by linarith [neg_le_abs (x 2 - pt.2)]) (le_max_right _ _))⟩
      refine ⟨hNe, (hCompQ.image hCont).isClosed, ?_⟩
      rw [hEqQ]
      exact hENWS.image ht hCont.continuousOn
    obtain ⟨hNe_pos, hCl_pos, hPre_pos⟩ := hEndProps c_end1
    obtain ⟨hNe_neg, hCl_neg, hPre_neg⟩ := hEndProps (-c_end1)
    have hDisj : Disjoint C_p C_n := by
      rw [Set.disjoint_left]
      rintro z ⟨x₁, ⟨hx₁, _⟩, rfl⟩ ⟨x₂, ⟨hx₂, _⟩, hEq⟩
      have hx_eq : x₁ = x₂ := by
        calc x₁ = ht_inv (ht x₁) := (hLeft x₁).symm
          _ = ht_inv (ht x₂) := by rw [hEq]
          _ = x₂ := hLeft x₂
      rw [hx_eq] at hx₁
      linarith
    have hUnion : ht '' {x : R3 | |x 0| = c_end1 ∧ max (|x 1 - pt.1|) (|x 2 - pt.2|) = rad} =
        C_p ∪ C_n := by
      ext z
      simp only [C_p, C_n, Set.mem_image, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨x, ⟨hx0, hxm⟩, rfl⟩
        rcases (abs_eq (le_of_lt hc1_pos)).mp hx0 with hp | hn
        · exact Or.inl ⟨x, ⟨hp, hxm⟩, rfl⟩
        · exact Or.inr ⟨x, ⟨hn, hxm⟩, rfl⟩
      · rintro (⟨x, ⟨hp, hxm⟩, rfl⟩ | ⟨x, ⟨hn, hxm⟩, rfl⟩)
        · exact ⟨x, ⟨by rw [hp, abs_of_pos hc1_pos], hxm⟩, rfl⟩
        · exact ⟨x, ⟨by rw [hn, abs_neg, abs_of_pos hc1_pos], hxm⟩, rfl⟩
    refine ⟨hNe_pos, hNe_neg, hCl_pos, hCl_neg, hPre_pos, hPre_neg, hDisj, hUnion, ?_⟩
    rintro A B hCA hCB hDisjAB hEndsA hColAB z ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
    let c_sgn : ℝ := if 0 ≤ x 0 then c_end1 else -c_end1
    let γ : ℝ → R3 := fun s => ht (BraidClosure.mkR3 ((1 - s) * x 0 + s * c_sgn) (x 1) (x 2))
    have hCont_γ : Continuous γ := by
      refine hCont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      · exact continuous_const
      · exact continuous_const
    let P : Set R3 := γ '' Set.Icc (0 : ℝ) 1
    have hPreP : IsPreconnected P := isPreconnected_Icc.image γ hCont_γ.continuousOn
    have hP_sub : P ⊆ Cl := by
      rintro y ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨BraidClosure.mkR3 ((1 - s) * x 0 + s * c_sgn) (x 1) (x 2), ⟨?_, ?_, ?_⟩, rfl⟩
      · change l3 ≤ |(1 - s) * x 0 + s * c_sgn|
        dsimp only [c_sgn]
        split_ifs with h0
        · have hx0_ge : l3 ≤ x 0 := by rwa [abs_of_nonneg h0] at hx_lo
          have hpos : 0 ≤ (1 - s) * x 0 + s * c_end1 :=
            add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg hs0 (le_of_lt hc1_pos))
          rw [abs_of_nonneg hpos]
          calc l3 = (1 - s) * l3 + s * l3 := by ring
            _ ≤ (1 - s) * x 0 + s * c_end1 :=
              add_le_add (mul_le_mul_of_nonneg_left hx0_ge (by linarith))
                (mul_le_mul_of_nonneg_left (le_of_lt hl3_lt) hs0)
        · have h0' : x 0 < 0 := lt_of_not_ge h0
          have hx0_le : x 0 ≤ -l3 := by
            rw [abs_of_neg h0'] at hx_lo; linarith
          have hneg : (1 - s) * x 0 + s * (-c_end1) ≤ 0 :=
            add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt h0'))
              (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith))
          rw [abs_of_nonpos hneg]
          calc l3 = (1 - s) * l3 + s * l3 := by ring
            _ ≤ (1 - s) * (-x 0) + s * c_end1 :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
                (mul_le_mul_of_nonneg_left (le_of_lt hl3_lt) hs0)
            _ = -((1 - s) * x 0 + s * (-c_end1)) := by ring
      · change |(1 - s) * x 0 + s * c_sgn| ≤ c_end1
        have hc_abs : |c_sgn| = c_end1 := by
          dsimp only [c_sgn]; split_ifs <;> simp [abs_of_pos hc1_pos]
        calc |(1 - s) * x 0 + s * c_sgn|
            ≤ |(1 - s) * x 0| + |s * c_sgn| := abs_add_le _ _
          _ = (1 - s) * |x 0| + s * c_end1 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0, hc_abs]
          _ ≤ (1 - s) * c_end1 + s * c_end1 :=
              add_le_add (mul_le_mul_of_nonneg_left hx_hi (by linarith)) le_rfl
          _ = c_end1 := by ring
      · exact hxm
    have hγ1_A : γ 1 ∈ P ∩ A := by
      refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hEndsA ?_⟩
      dsimp only [γ, c_sgn]
      split_ifs with h0
      · left
        refine ⟨BraidClosure.mkR3 ((1 - 1) * x 0 + 1 * c_end1) (x 1) (x 2),
          ⟨by change _ = c_end1; dsimp [BraidClosure.mkR3]; ring, hxm⟩, rfl⟩
      · right
        refine ⟨BraidClosure.mkR3 ((1 - 1) * x 0 + 1 * (-c_end1)) (x 1) (x 2),
          ⟨by change _ = -c_end1; dsimp [BraidClosure.mkR3]; ring, hxm⟩, rfl⟩
    have hP_A : P ⊆ A :=
      hPreconnSubLeft hPreP hCA hCB hDisjAB (hP_sub.trans hColAB) ⟨γ 1, hγ1_A⟩
    have hγ0_eq : γ 0 = ht x := by
      dsimp only [γ]
      congr 1
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
    rw [← hγ0_eq]
    exact hP_A ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hSplitComp :
      (∀ (K K₁ K₂ : List AnnTri3),
        IsOrientedTriSurf2 K →
        List.Perm K (K₁ ++ K₂) →
        (∀ v ∈ annSurfVerts K₁, v ∉ annSurfVerts K₂) →
        IsOrientedTriSurf2 K₁ ∧
        IsOrientedTriSurf2 K₂ ∧
        Disjoint (annSurfCarrier K₁) (annSurfCarrier K₂) ∧
        IsClosed (annSurfCarrier K₁) ∧
        IsClosed (annSurfCarrier K₂) ∧
        annSurfCarrier K = annSurfCarrier K₁ ∪ annSurfCarrier K₂ ∧
        (annBdryEdges K).Perm (annBdryEdges K₁ ++ annBdryEdges K₂) ∧
        annBdryCarrier K = annBdryCarrier K₁ ∪ annBdryCarrier K₂ ∧
        annNegTwoChi K = annNegTwoChi K₁ + annNegTwoChi K₂) ∧
      (∀ (K : List AnnTri3) (u₀ : R3),
        IsOrientedTriSurf2 K →
        u₀ ∈ annSurfVerts K →
        ∃ (K₁ K₂ : List AnnTri3),
          List.Perm K (K₁ ++ K₂) ∧
          K₁ ≠ [] ∧
          u₀ ∈ annSurfVerts K₁ ∧
          (∀ v ∈ annSurfVerts K₁, v ∉ annSurfVerts K₂) ∧
          (∀ u ∈ annSurfVerts K₁, ∀ w ∈ annSurfVerts K₁,
            Relation.ReflTransGen
              (fun x y => (x, y) ∈ annDirEdges K₁ ∨ (y, x) ∈ annDirEdges K₁) u w) ∧
          IsPreconnected (annSurfCarrier K₁)) ∧
      (∀ (K₂ D' D_cap : List AnnTri3),
        IsOrientedTriSurf2 K₂ →
        annBdryEdges K₂ = [] →
        List.Perm K₂ (D' ++ D_cap) →
        (annBdryEdges D').Perm ((annBdryEdges D_cap).map fun e => (e.2, e.1))) := by
    have hMemVerts : ∀ (L : List AnnTri3) (v : R3),
        v ∈ annSurfVerts L ↔ ∃ t ∈ L, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
      intro L v
      dsimp only [annSurfVerts]
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hEdgeVerts : ∀ {L : List AnnTri3} {e : R3 × R3},
        e ∈ annDirEdges L → e.1 ∈ annSurfVerts L ∧ e.2 ∈ annSurfVerts L := by
      intro L e he
      dsimp only [annDirEdges] at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rw [hMemVerts, hMemVerts]
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
      · exact ⟨⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
      · exact ⟨⟨t, ht, Or.inr (Or.inr rfl)⟩, ⟨t, ht, Or.inl rfl⟩⟩
    have hCompCarrier : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
      intro L
      induction L with
      | nil =>
          have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
          rw [hEmpty]; exact isCompact_empty
      | cons t ts ih =>
          have hUn : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
            ext y; simp [annSurfCarrier]
          rw [hUn]
          have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
            ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
          dsimp only [annTriSet]
          have hCompT : IsCompact (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) :=
            hFin.isCompact_convexHull (𝕜 := ℝ)
          exact hCompT.union ih
    have hFanPerm : ∀ {a₁ a₂ : List (R3 × R3)} {v : R3},
        a₁.Perm a₂ → IsValidVertexFan a₁ v → IsValidVertexFan a₂ v := by
      rintro a₁ a₂ v hp ⟨us, hnd, hvn, hcases⟩
      refine ⟨us, hnd, hvn, ?_⟩
      rcases hcases with ⟨h3, hp1⟩ | ⟨h2, hp2⟩
      · exact Or.inl ⟨h3, hp.symm.trans hp1⟩
      · exact Or.inr ⟨h2, hp.symm.trans hp2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro K K₁ K₂ hOriK hPerm hDisjV
      obtain ⟨hNodupK, hNodupDirK, hNonColK, hInterK, hFanK⟩ := hOriK
      have hNodup12 : (K₁ ++ K₂).Nodup := hPerm.nodup_iff.mp hNodupK
      obtain ⟨hNodup1, hNodup2, _⟩ := List.nodup_append.mp hNodup12
      have hPermDir : (annDirEdges K).Perm (annDirEdges K₁ ++ annDirEdges K₂) := by
        dsimp only [annDirEdges]
        rw [← List.flatMap_append]
        exact hPerm.flatMap (fun _ _ => List.Perm.refl _)
      have hNodupDir12 : (annDirEdges K₁ ++ annDirEdges K₂).Nodup :=
        hPermDir.nodup_iff.mp hNodupDirK
      obtain ⟨hNodupDir1, hNodupDir2, _⟩ := List.nodup_append.mp hNodupDir12
      have hSub1 : ∀ t ∈ K₁, t ∈ K := fun t ht => hPerm.mem_iff.mpr (List.mem_append_left K₂ ht)
      have hSub2 : ∀ t ∈ K₂, t ∈ K := fun t ht => hPerm.mem_iff.mpr (List.mem_append_right K₁ ht)
      have hDisjV' : ∀ v ∈ annSurfVerts K₂, v ∉ annSurfVerts K₁ :=
        fun v hv2 hv1 => hDisjV v hv1 hv2
      have hArrowsNil : ∀ {L₁ L₂ : List AnnTri3} {v : R3},
          (∀ w ∈ annSurfVerts L₁, w ∉ annSurfVerts L₂) →
          v ∈ annSurfVerts L₁ → annLinkArrows L₂ v = [] := by
        intro L₁ L₂ v hDV hv1
        have hvn2 : v ∉ annSurfVerts L₂ := hDV v hv1
        dsimp only [annLinkArrows]
        rw [List.filterMap_eq_nil_iff]
        intro t ht
        split_ifs with h1 h2 h3
        · exfalso; exact hvn2 ((hMemVerts L₂ v).mpr ⟨t, ht, Or.inl (hDecTrue.mpr h1)⟩)
        · exfalso; exact hvn2 ((hMemVerts L₂ v).mpr ⟨t, ht, Or.inr (Or.inl (hDecTrue.mpr h2))⟩)
        · exfalso; exact hvn2 ((hMemVerts L₂ v).mpr ⟨t, ht, Or.inr (Or.inr (hDecTrue.mpr h3))⟩)
        · rfl
      have hOri1 : IsOrientedTriSurf2 K₁ := by
        refine ⟨hNodup1, hNodupDir1, fun t ht => hNonColK t (hSub1 t ht),
          fun t₁ ht₁ t₂ ht₂ => hInterK t₁ (hSub1 t₁ ht₁) t₂ (hSub1 t₂ ht₂), ?_⟩
        intro v hv1
        have hvK : v ∈ annSurfVerts K := by
          rcases (hMemVerts K₁ v).mp hv1 with ⟨t, ht, htv⟩
          exact (hMemVerts K v).mpr ⟨t, hSub1 t ht, htv⟩
        have hPermArr : (annLinkArrows K v).Perm (annLinkArrows K₁ v) := by
          have hp : (annLinkArrows K v).Perm (annLinkArrows (K₁ ++ K₂) v) :=
            hPerm.filterMap _
          dsimp only [annLinkArrows] at hp
          rw [List.filterMap_append] at hp
          change (annLinkArrows K v).Perm (annLinkArrows K₁ v ++ annLinkArrows K₂ v) at hp
          rw [hArrowsNil hDisjV hv1, List.append_nil] at hp
          exact hp
        exact hFanPerm hPermArr (hFanK v hvK)
      have hOri2 : IsOrientedTriSurf2 K₂ := by
        refine ⟨hNodup2, hNodupDir2, fun t ht => hNonColK t (hSub2 t ht),
          fun t₁ ht₁ t₂ ht₂ => hInterK t₁ (hSub2 t₁ ht₁) t₂ (hSub2 t₂ ht₂), ?_⟩
        intro v hv2
        have hvK : v ∈ annSurfVerts K := by
          rcases (hMemVerts K₂ v).mp hv2 with ⟨t, ht, htv⟩
          exact (hMemVerts K v).mpr ⟨t, hSub2 t ht, htv⟩
        have hPermArr : (annLinkArrows K v).Perm (annLinkArrows K₂ v) := by
          have hp : (annLinkArrows K v).Perm (annLinkArrows (K₁ ++ K₂) v) :=
            hPerm.filterMap _
          dsimp only [annLinkArrows] at hp
          rw [List.filterMap_append] at hp
          change (annLinkArrows K v).Perm (annLinkArrows K₁ v ++ annLinkArrows K₂ v) at hp
          rw [hArrowsNil hDisjV' hv2, List.nil_append] at hp
          exact hp
        exact hFanPerm hPermArr (hFanK v hvK)
      have hDisjCar : Disjoint (annSurfCarrier K₁) (annSurfCarrier K₂) := by
        rw [Set.disjoint_left]
        rintro y ⟨t₁, ht₁, hy₁⟩ ⟨t₂, ht₂, hy₂⟩
        have hy_inter : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁, hy₂⟩
        rw [hInterK t₁ (hSub1 t₁ ht₁) t₂ (hSub2 t₂ ht₂)] at hy_inter
        have hEmptyV : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} = ∅ := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hw1, hw2⟩
          exact hDisjV w ((hMemVerts K₁ w).mpr ⟨t₁, ht₁, hw1⟩) ((hMemVerts K₂ w).mpr ⟨t₂, ht₂, hw2⟩)
        rw [hEmptyV, convexHull_empty] at hy_inter
        exact hy_inter
      have hCarUnion : annSurfCarrier K = annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
        ext y
        simp only [annSurfCarrier, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨t, ht, hyt⟩
          rcases List.mem_append.mp (hPerm.mem_iff.mp ht) with ht1 | ht2
          · exact Or.inl ⟨t, ht1, hyt⟩
          · exact Or.inr ⟨t, ht2, hyt⟩
        · rintro (⟨t, ht1, hyt⟩ | ⟨t, ht2, hyt⟩)
          · exact ⟨t, hSub1 t ht1, hyt⟩
          · exact ⟨t, hSub2 t ht2, hyt⟩
      let predK : R3 × R3 → Bool :=
        fun e => @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)
      have hPermBdry0 : (annBdryEdges K).Perm
          ((annDirEdges K₁).filter predK ++ (annDirEdges K₂).filter predK) := by
        dsimp only [annBdryEdges]
        rw [← List.filter_append]
        exact hPermDir.filter predK
      have hFilter1 : (annDirEdges K₁).filter predK = annBdryEdges K₁ := by
        dsimp only [annBdryEdges]
        refine List.filter_congr fun e he1 => ?_
        dsimp only [predK]
        rw [@decide_eq_decide]
        constructor
        · intro hnK he1'
          exact hnK (hPermDir.mem_iff.mpr (List.mem_append_left _ he1'))
        · intro hn1 heK
          rcases List.mem_append.mp (hPermDir.mem_iff.mp heK) with h1 | h2
          · exact hn1 h1
          · exact hDisjV e.1 (hEdgeVerts he1).1 (hEdgeVerts h2).2
      have hFilter2 : (annDirEdges K₂).filter predK = annBdryEdges K₂ := by
        dsimp only [annBdryEdges]
        refine List.filter_congr fun e he2 => ?_
        dsimp only [predK]
        rw [@decide_eq_decide]
        constructor
        · intro hnK he2'
          exact hnK (hPermDir.mem_iff.mpr (List.mem_append_right _ he2'))
        · intro hn2 heK
          rcases List.mem_append.mp (hPermDir.mem_iff.mp heK) with h1 | h2
          · exact hDisjV e.1 (hEdgeVerts h1).2 (hEdgeVerts he2).1
          · exact hn2 h2
      rw [hFilter1, hFilter2] at hPermBdry0
      have hBdryCarUnion : annBdryCarrier K = annBdryCarrier K₁ ∪ annBdryCarrier K₂ := by
        ext y
        simp only [annBdryCarrier, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨e, he, hye⟩
          rcases List.mem_append.mp (hPermBdry0.mem_iff.mp he) with he1 | he2
          · exact Or.inl ⟨e, he1, hye⟩
          · exact Or.inr ⟨e, he2, hye⟩
        · rintro (⟨e, he1, hye⟩ | ⟨e, he2, hye⟩)
          · exact ⟨e, hPermBdry0.mem_iff.mpr (List.mem_append_left _ he1), hye⟩
          · exact ⟨e, hPermBdry0.mem_iff.mpr (List.mem_append_right _ he2), hye⟩
      have hNodupVertsK : (annSurfVerts K).Nodup := by
        dsimp only [annSurfVerts]
        exact @List.nodup_dedup R3 (Classical.decEq R3) _
      have hNodupVerts1 : (annSurfVerts K₁).Nodup := by
        dsimp only [annSurfVerts]
        exact @List.nodup_dedup R3 (Classical.decEq R3) _
      have hNodupVerts2 : (annSurfVerts K₂).Nodup := by
        dsimp only [annSurfVerts]
        exact @List.nodup_dedup R3 (Classical.decEq R3) _
      have hNodupVerts12 : (annSurfVerts K₁ ++ annSurfVerts K₂).Nodup :=
        List.nodup_append.mpr ⟨hNodupVerts1, hNodupVerts2,
          fun v hv1 w hw2 hvw => hDisjV v hv1 (hvw ▸ hw2)⟩
      have hPermVerts : (annSurfVerts K).Perm (annSurfVerts K₁ ++ annSurfVerts K₂) := by
        let _ : DecidableEq R3 := Classical.decEq R3
        rw [List.perm_ext_iff_of_nodup hNodupVertsK hNodupVerts12]
        intro v
        rw [List.mem_append, hMemVerts, hMemVerts, hMemVerts]
        constructor
        · rintro ⟨t, ht, htv⟩
          rcases List.mem_append.mp (hPerm.mem_iff.mp ht) with ht1 | ht2
          · exact Or.inl ⟨t, ht1, htv⟩
          · exact Or.inr ⟨t, ht2, htv⟩
        · rintro (⟨t, ht1, htv⟩ | ⟨t, ht2, htv⟩)
          · exact ⟨t, hSub1 t ht1, htv⟩
          · exact ⟨t, hSub2 t ht2, htv⟩
      have hChi : annNegTwoChi K = annNegTwoChi K₁ + annNegTwoChi K₂ := by
        have hLK : K.length = K₁.length + K₂.length := by
          rw [hPerm.length_eq, List.length_append]
        have hLB : (annBdryEdges K).length = (annBdryEdges K₁).length + (annBdryEdges K₂).length := by
          rw [hPermBdry0.length_eq, List.length_append]
        have hLV : (annSurfVerts K).length = (annSurfVerts K₁).length + (annSurfVerts K₂).length := by
          rw [hPermVerts.length_eq, List.length_append]
        dsimp only [annNegTwoChi]
        omega
      exact ⟨hOri1, hOri2, hDisjCar, (hCompCarrier K₁).isClosed, (hCompCarrier K₂).isClosed,
        hCarUnion, hPermBdry0, hBdryCarUnion, hChi⟩
    · intro K u₀ _ hu₀
      let adj : List AnnTri3 → R3 → R3 → Prop :=
        fun L x y => (x, y) ∈ annDirEdges L ∨ (y, x) ∈ annDirEdges L
      let conn : List AnnTri3 → R3 → R3 → Prop := fun L => Relation.ReflTransGen (adj L)
      have hConnSymm : ∀ {L : List AnnTri3} {x y : R3}, conn L x y → conn L y x := by
        intro L x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hxy ih =>
            exact (@Relation.ReflTransGen.single R3 (adj L) _ _ hxy.symm).trans ih
      have hTriEdges : ∀ {L : List AnnTri3} {t : AnnTri3}, t ∈ L →
          (t.1, t.2.1) ∈ annDirEdges L ∧ (t.2.1, t.2.2) ∈ annDirEdges L ∧
            (t.2.2, t.1) ∈ annDirEdges L := by
        intro L t ht
        dsimp only [annDirEdges]
        exact ⟨List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
          List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
          List.mem_flatMap.mpr ⟨t, ht, by simp⟩⟩
      have hTriConn : ∀ {t : AnnTri3}, t ∈ K → ∀ {v : R3},
          (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → (conn K u₀ v ↔ conn K u₀ t.1) := by
        intro t ht v htv
        obtain ⟨he1, _, he3⟩ := hTriEdges ht
        rcases htv with rfl | rfl | rfl
        · exact Iff.rfl
        · exact ⟨fun h => h.tail (Or.inr he1), fun h => h.tail (Or.inl he1)⟩
        · exact ⟨fun h => h.tail (Or.inl he3), fun h => h.tail (Or.inr he3)⟩
      let p_reach : AnnTri3 → Bool := fun t => @decide (conn K u₀ t.1) (Classical.propDecidable _)
      let K₁ := K.filter p_reach
      let K₂ := K.filter (fun t => !p_reach t)
      have hInsMid : ∀ {α : Type} (l₁ l₂ : List α) (a : α),
          List.Perm (a :: (l₁ ++ l₂)) (l₁ ++ a :: l₂) := by
        intro α l₁ l₂ a
        induction l₁ with
        | nil => exact List.Perm.refl _
        | cons b bs ih => exact (List.Perm.swap b a (bs ++ l₂)).trans (ih.cons b)
      have hPermFilter : ∀ (L : List AnnTri3),
          List.Perm L (L.filter p_reach ++ L.filter (fun t => !p_reach t)) := by
        intro L
        induction L with
        | nil => exact List.Perm.refl []
        | cons a as ih =>
            simp only [List.filter]
            cases hp : p_reach a
            · simp only [Bool.not_false]
              exact (ih.cons a).trans (hInsMid _ _ a)
            · simp only [Bool.not_true, List.cons_append]
              exact ih.cons a
      have hPerm : List.Perm K (K₁ ++ K₂) := hPermFilter K
      rcases (hMemVerts K u₀).mp hu₀ with ⟨t₀, ht₀, htu₀⟩
      have hConn_t₀ : conn K u₀ t₀.1 := (hTriConn ht₀ htu₀).mp Relation.ReflTransGen.refl
      have ht₀_K₁ : t₀ ∈ K₁ :=
        List.mem_filter.mpr ⟨ht₀, hDecTrue.mp hConn_t₀⟩
      have hK₁_ne : K₁ ≠ [] := List.ne_nil_of_mem ht₀_K₁
      have hu₀_K₁ : u₀ ∈ annSurfVerts K₁ := (hMemVerts K₁ u₀).mpr ⟨t₀, ht₀_K₁, htu₀⟩
      have hVerts1_conn : ∀ v ∈ annSurfVerts K₁, conn K u₀ v := by
        intro v hv
        rcases (hMemVerts K₁ v).mp hv with ⟨t, ht1, htv⟩
        obtain ⟨htK, hp⟩ := List.mem_filter.mp ht1
        exact (hTriConn htK htv).mpr (hDecTrue.mpr hp)
      have hVerts2_nconn : ∀ v ∈ annSurfVerts K₂, ¬ conn K u₀ v := by
        intro v hv hconn
        rcases (hMemVerts K₂ v).mp hv with ⟨t, ht2, htv⟩
        obtain ⟨htK, hp⟩ := List.mem_filter.mp ht2
        have hc1 : conn K u₀ t.1 := (hTriConn htK htv).mp hconn
        have hpt : p_reach t = true := hDecTrue.mp hc1
        rw [hpt] at hp
        exact Bool.noConfusion hp
      have hDisjV : ∀ v ∈ annSurfVerts K₁, v ∉ annSurfVerts K₂ :=
        fun v hv1 hv2 => hVerts2_nconn v hv2 (hVerts1_conn v hv1)
      have hLiftConn : ∀ v : R3, conn K u₀ v → conn K₁ u₀ v := by
        intro v hv
        induction hv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y hux hxy ih =>
            have hx_edge : adj K₁ x y := by
              rcases hxy with he | he
              · dsimp only [annDirEdges] at he
                rcases List.mem_flatMap.mp he with ⟨t, htK, hmem⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                have hxt : x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
                  rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                have ht1 : t ∈ K₁ := List.mem_filter.mpr
                  ⟨htK, hDecTrue.mp ((hTriConn htK hxt).mp hux)⟩
                left
                dsimp only [annDirEdges]
                refine List.mem_flatMap.mpr ⟨t, ht1, ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                exact hmem
              · dsimp only [annDirEdges] at he
                rcases List.mem_flatMap.mp he with ⟨t, htK, hmem⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                have hxt : x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
                  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                have ht1 : t ∈ K₁ := List.mem_filter.mpr
                  ⟨htK, hDecTrue.mp ((hTriConn htK hxt).mp hux)⟩
                right
                dsimp only [annDirEdges]
                refine List.mem_flatMap.mpr ⟨t, ht1, ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                exact hmem
            exact ih.tail hx_edge
      have hSkel1 : ∀ u ∈ annSurfVerts K₁, ∀ w ∈ annSurfVerts K₁, conn K₁ u w := by
        intro u hu w hw
        exact (hConnSymm (hLiftConn u (hVerts1_conn u hu))).trans (hLiftConn w (hVerts1_conn w hw))
      have hPre1 : IsPreconnected (annSurfCarrier K₁) := by
        intro U V hOU hOV hCov ⟨yU, ⟨tU, htU, hyU_t⟩, hyU⟩ ⟨yV, ⟨tV, htV, hyV_t⟩, hyV⟩
        by_contra hDisjUV
        rw [Set.not_nonempty_iff_eq_empty] at hDisjUV
        have hTriIn : ∀ {t : AnnTri3} {W₁ W₂ : Set R3},
            IsOpen W₁ → IsOpen W₂ → annSurfCarrier K₁ ⊆ W₁ ∪ W₂ →
            annSurfCarrier K₁ ∩ (W₁ ∩ W₂) = ∅ →
            t ∈ K₁ → (annTriSet t ∩ W₁).Nonempty → annTriSet t ⊆ W₁ := by
          intro t W₁ W₂ hW₁ hW₂ hSubW hEmpW ht hNeW z hzt
          have hSubT : annTriSet t ⊆ annSurfCarrier K₁ := fun q hq => ⟨t, ht, hq⟩
          rcases hSubW (hSubT hzt) with hz1 | hz2
          · exact hz1
          · exfalso
            obtain ⟨q, hqt, hq12⟩ :=
              (convex_convexHull ℝ _).isPreconnected W₁ W₂ hW₁ hW₂ (hSubT.trans hSubW)
                hNeW ⟨z, hzt, hz2⟩
            have hqEmp : q ∈ (∅ : Set R3) := hEmpW ▸ ⟨hSubT hqt, hq12⟩
            exact hqEmp
        have hVertMemTri : ∀ (t : AnnTri3),
            t.1 ∈ annTriSet t ∧ t.2.1 ∈ annTriSet t ∧ t.2.2 ∈ annTriSet t := by
          intro t
          exact ⟨subset_convexHull ℝ _ (by simp),
            subset_convexHull ℝ _ (by simp),
            subset_convexHull ℝ _ (by simp)⟩
        have htU_in_U : tU.1 ∈ U :=
          hTriIn hOU hOV hCov hDisjUV htU ⟨yU, hyU_t, hyU⟩ (hVertMemTri tU).1
        have htV_in_V : tV.1 ∈ V := by
          have hCov' : annSurfCarrier K₁ ⊆ V ∪ U := fun q hq => (hCov hq).symm
          have hDisj' : annSurfCarrier K₁ ∩ (V ∩ U) = ∅ := by
            rw [Set.inter_comm V U]; exact hDisjUV
          exact hTriIn hOV hOU hCov' hDisj' htV ⟨yV, hyV_t, hyV⟩ (hVertMemTri tV).1
        have hStepU : ∀ {x y : R3}, adj K₁ x y → x ∈ U → y ∈ U := by
          rintro x y (he | he) hxU
          · dsimp only [annDirEdges] at he
            rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            obtain ⟨hm1, hm2, hm3⟩ := hVertMemTri t
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hTriIn hOU hOV hCov hDisjUV ht ⟨t.1, hm1, hxU⟩ hm2
            · exact hTriIn hOU hOV hCov hDisjUV ht ⟨t.2.1, hm2, hxU⟩ hm3
            · exact hTriIn hOU hOV hCov hDisjUV ht ⟨t.2.2, hm3, hxU⟩ hm1
          · dsimp only [annDirEdges] at he
            rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            obtain ⟨hm1, hm2, hm3⟩ := hVertMemTri t
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hTriIn hOU hOV hCov hDisjUV ht ⟨t.2.1, hm2, hxU⟩ hm1
            · exact hTriIn hOU hOV hCov hDisjUV ht ⟨t.2.2, hm3, hxU⟩ hm2
            · exact hTriIn hOU hOV hCov hDisjUV ht ⟨t.1, hm1, hxU⟩ hm3
        have hWalkU : ∀ {w : R3}, conn K₁ tU.1 w → w ∈ U := by
          intro w hw
          induction hw with
          | refl => exact htU_in_U
          | tail _ hxy ih => exact hStepU hxy ih
        have htV_in_U : tV.1 ∈ U :=
          hWalkU (hSkel1 tU.1 ((hMemVerts K₁ tU.1).mpr ⟨tU, htU, Or.inl rfl⟩)
            tV.1 ((hMemVerts K₁ tV.1).mpr ⟨tV, htV, Or.inl rfl⟩))
        have hMemEmp : tV.1 ∈ (∅ : Set R3) :=
          hDisjUV ▸ ⟨⟨tV, htV, (hVertMemTri tV).1⟩, htV_in_U, htV_in_V⟩
        exact hMemEmp
      exact ⟨K₁, K₂, hPerm, hK₁_ne, hu₀_K₁, hDisjV, hSkel1, hPre1⟩
    · intro K₂ D' D_cap hOriK₂ hBdryNil hPerm
      have hPermDir : (annDirEdges K₂).Perm (annDirEdges D' ++ annDirEdges D_cap) := by
        dsimp only [annDirEdges]
        rw [← List.flatMap_append]
        exact hPerm.flatMap (fun _ _ => List.Perm.refl _)
      have hNodup12 : (annDirEdges D' ++ annDirEdges D_cap).Nodup :=
        hPermDir.nodup_iff.mp hOriK₂.2.1
      obtain ⟨hNodup1, hNodup2, hDisjDir⟩ := List.nodup_append.mp hNodup12
      have hClosedPair : ∀ e ∈ annDirEdges K₂, (e.2, e.1) ∈ annDirEdges K₂ := by
        intro e he
        by_contra hne
        have hmem : e ∈ annBdryEdges K₂ :=
          List.mem_filter.mpr ⟨he, hDecTrue.mp hne⟩
        rw [hBdryNil] at hmem
        exact List.not_mem_nil hmem
      have hNodupB1 : (annBdryEdges D').Nodup := hNodup1.filter _
      have hNodupB2 : ((annBdryEdges D_cap).map fun e => (e.2, e.1)).Nodup :=
        (hNodup2.filter _).map (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      let _ : DecidableEq (R3 × R3) := Classical.decEq (R3 × R3)
      rw [List.perm_ext_iff_of_nodup hNodupB1 hNodupB2]
      intro e
      constructor
      · intro he1
        obtain ⟨heD', hneD'⟩ := List.mem_filter.mp he1
        have hneD'_prop : (e.2, e.1) ∉ annDirEdges D' := hDecTrue.mpr hneD'
        have heK₂ : e ∈ annDirEdges K₂ := hPermDir.mem_iff.mpr (List.mem_append_left _ heD')
        have hrevK₂ : (e.2, e.1) ∈ annDirEdges K₂ := hClosedPair e heK₂
        have hrevCap : (e.2, e.1) ∈ annDirEdges D_cap := by
          rcases List.mem_append.mp (hPermDir.mem_iff.mp hrevK₂) with h1 | h2
          · exact absurd h1 hneD'_prop
          · exact h2
        have he_not_cap : e ∉ annDirEdges D_cap := fun hc => hDisjDir e heD' e hc rfl
        rw [List.mem_map]
        refine ⟨(e.2, e.1), List.mem_filter.mpr ⟨hrevCap, hDecTrue.mp he_not_cap⟩, ?_⟩
        exact Prod.ext rfl rfl
      · intro he2
        rw [List.mem_map] at he2
        rcases he2 with ⟨f, hf, hfeq⟩
        obtain ⟨hfCap, hnfCap⟩ := List.mem_filter.mp hf
        have hnfCap_prop : (f.2, f.1) ∉ annDirEdges D_cap := hDecTrue.mpr hnfCap
        have hfK₂ : f ∈ annDirEdges K₂ := hPermDir.mem_iff.mpr (List.mem_append_right _ hfCap)
        have hrevK₂ : (f.2, f.1) ∈ annDirEdges K₂ := hClosedPair f hfK₂
        have hrevD' : (f.2, f.1) ∈ annDirEdges D' := by
          rcases List.mem_append.mp (hPermDir.mem_iff.mp hrevK₂) with h1 | h2
          · exact h1
          · exact absurd h2 hnfCap_prop
        have hf_not_D' : f ∉ annDirEdges D' := fun hd => hDisjDir f hd f hfCap rfl
        subst hfeq
        exact List.mem_filter.mpr ⟨hrevD', hDecTrue.mp hf_not_D'⟩
  have hSumZero : ∀ (K : List AnnTri3) (g : R3 → ℝ × ℝ) (x₀ : ℝ × ℝ) (δ : ℝ) (k : ℕ),
      IsOrientedTriSurf2 K → 0 < δ →
      (∀ z ∈ annSurfCarrier K, 3 * δ < max (|(g z).1|) (|(g z).2|)) →
      max (|x₀.1|) (|x₀.2|) < δ →
      (∀ t ∈ K, ∀ z₁ ∈ annTriSet t, ∀ z₂ ∈ annTriSet t,
        ‖z₁ - z₂‖ ≤ (2 : ℝ) * ((1 / 2 : ℝ) ^ k) *
          max ‖t.1 - t.2.1‖ (max ‖t.2.1 - t.2.2‖ ‖t.2.2 - t.1‖) →
        |(g z₁).1 - (g z₂).1| < δ ∧ |(g z₁).2 - (g z₂).2| < δ) →
      (((annBdryEdges K).flatMap (fun e => dyadicSegs k e.1 e.2)).map
        (fun s => edgeCrossInt (g s.1) (g s.2) x₀)).sum = 0 := by
    intro K g x₀ δ k hOri hδ hAway hx₀ hOsc
    have hwRay3 : ∀ a b c : ℝ × ℝ,
        wRay [a, b, c] x₀ = edgeCrossInt a b x₀ + edgeCrossInt b c x₀ + edgeCrossInt c a x₀ := by
      intro a b c
      have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
      change ((List.finRange 3).map (fun i : Fin 3 =>
        edgeCrossInt ([a, b, c][i.val]'i.isLt)
          ([a, b, c][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) x₀)).sum = _
      rw [hfr3]
      simp only [List.map_cons, List.map_nil, Nat.reduceAdd, Nat.reduceMod,
        List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons, List.sum_nil, add_zero]
      ring
    have hwRayOut : ∀ a b c : ℝ × ℝ, x₀ ∉ triHull2D (a, b, c) → wRay [a, b, c] x₀ = 0 := by
      intro a b c hxOut
      rcases lt_trichotomy (det2D (b - a) (c - a)) 0 with hneg | hzero | hpos
      · exact (hWind.2.2.2.2.1 a b c (-1) (Or.inr rfl) (by push_cast; linarith)).1 x₀ hxOut
      · by_cases hba : b = a
        · rw [hba, hwRay3]
          have h1 := hWind.1 a a x₀
          have h2 := hWind.1 a c x₀
          omega
        · have hne : b.1 ≠ a.1 ∨ b.2 ≠ a.2 := by
            by_contra h
            exact hba (Prod.ext (not_ne_iff.mp (not_or.mp h).1) (not_ne_iff.mp (not_or.mp h).2))
          let α : ℝ :=
            if @decide (b.1 ≠ a.1) (Classical.propDecidable _) then (c.1 - a.1) / (b.1 - a.1)
            else (c.2 - a.2) / (b.2 - a.2)
          have hc_aff : c = (1 - α) • a + α • b := by
            dsimp only [det2D] at hzero
            simp only [Prod.fst_sub, Prod.snd_sub] at hzero
            dsimp only [α]
            split_ifs with h1
            · have hb1 : b.1 ≠ a.1 := hDecTrue.mpr h1
              have hsub1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hb1
              ext
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                field_simp [hsub1]; ring
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                field_simp [hsub1]; linarith
            · have hb1_eq : b.1 = a.1 := by
                by_contra hne1; exact h1 (hDecTrue.mp hne1)
              have h2 : b.2 ≠ a.2 := hne.resolve_left (not_not.mpr hb1_eq)
              have hsub2 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr h2
              have hc1 : c.1 = a.1 := by
                have hprod : (b.2 - a.2) * (c.1 - a.1) = 0 := by
                  rw [hb1_eq, sub_self, zero_mul, zero_sub, neg_eq_zero] at hzero
                  exact hzero
                rcases mul_eq_zero.mp hprod with hz | hz
                · exact absurd hz hsub2
                · linarith
              ext
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hb1_eq, hc1]; ring
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                field_simp [hsub2]; ring
          rw [hwRay3]
          rcases lt_or_ge α 0 with hα_neg | hα0
          · have h1α : 0 < 1 - α := by linarith
            have ha_seg : a ∈ segment ℝ c b := by
              refine ⟨1 / (1 - α), (-α) / (1 - α), by positivity,
                div_nonneg (by linarith) (le_of_lt h1α),
                by field_simp [ne_of_gt h1α]; ring, ?_⟩
              rw [hc_aff]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> (field_simp [ne_of_gt h1α]; ring)
            have hs := hWind.2.1 c b a x₀ ha_seg
            have hr := hWind.1 b c x₀
            omega
          · rcases le_or_gt α 1 with hα1 | hα_gt1
            · have hc_seg : c ∈ segment ℝ a b :=
                ⟨1 - α, α, by linarith, hα0, by ring, hc_aff.symm⟩
              have hs := hWind.2.1 a b c x₀ hc_seg
              have hr1 := hWind.1 c b x₀
              have hr2 := hWind.1 a c x₀
              omega
            · have hα_pos : 0 < α := by linarith
              have hb_seg : b ∈ segment ℝ a c := by
                refine ⟨1 - 1 / α, 1 / α,
                  sub_nonneg.mpr (by rw [div_le_iff₀ hα_pos]; linarith),
                  by positivity, by ring, ?_⟩
                rw [hc_aff]
                ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  smul_eq_mul] <;> (field_simp [ne_of_gt hα_pos]; ring)
              have hs := hWind.2.1 a c b x₀ hb_seg
              have hr := hWind.1 a c x₀
              omega
      · exact (hWind.2.2.2.2.1 a b c 1 (Or.inl rfl) (by push_cast; linarith)).1 x₀ hxOut
    let maxEdge : AnnTri3 → ℝ := fun t => max ‖t.1 - t.2.1‖ (max ‖t.2.1 - t.2.2‖ ‖t.2.2 - t.1‖)
    let midPt : R3 → R3 → R3 := fun u v => (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hMidComm : ∀ u v : R3, midPt u v = midPt v u := fun u v => add_comm _ _
    have hMidMem : ∀ {S : Set R3} {u v : R3}, Convex ℝ S → u ∈ S → v ∈ S → midPt u v ∈ S :=
      fun hC hu hv => hC hu hv (by norm_num) (by norm_num) (by norm_num)
    let midSplit4 : AnnTri3 → List AnnTri3 := fun t =>
      let a := t.1; let b := t.2.1; let c := t.2.2
      let mab := midPt a b; let mbc := midPt b c; let mca := midPt c a
      [(a, mab, mca), (mab, b, mbc), (mca, mbc, c), (mab, mbc, mca)]
    have hSplit4Props : ∀ (t τ : AnnTri3), τ ∈ midSplit4 t →
        annTriSet τ ⊆ annTriSet t ∧ maxEdge τ = (1 / 2 : ℝ) * maxEdge t := by
      intro ⟨a, b, c⟩ τ hτ
      have hConv : Convex ℝ (annTriSet (a, b, c)) := convex_convexHull ℝ _
      have ha : a ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hb : b ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hc : c ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hmab : midPt a b ∈ annTriSet (a, b, c) := hMidMem hConv ha hb
      have hmbc : midPt b c ∈ annTriSet (a, b, c) := hMidMem hConv hb hc
      have hmca : midPt c a ∈ annTriSet (a, b, c) := hMidMem hConv hc ha
      have hHalf : ∀ u v : R3, ‖(1 / 2 : ℝ) • (u - v)‖ = (1 / 2 : ℝ) * ‖u - v‖ := by
        intro u v; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hMaxMul : ∀ x y z : ℝ,
          max ((1 / 2 : ℝ) * x) (max ((1 / 2 : ℝ) * y) ((1 / 2 : ℝ) * z)) =
            (1 / 2 : ℝ) * max x (max y z) := by
        intro x y z
        rw [← mul_max_of_nonneg y z (by norm_num), ← mul_max_of_nonneg x _ (by norm_num)]
      simp only [midSplit4, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl | rfl
      · refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption) hConv, ?_⟩
        dsimp only [maxEdge]
        have e1 : a - midPt a b = (1 / 2 : ℝ) • (a - b) := by dsimp [midPt]; module
        have e2 : midPt a b - midPt c a = (1 / 2 : ℝ) • (b - c) := by dsimp [midPt]; module
        have e3 : midPt c a - a = (1 / 2 : ℝ) • (c - a) := by dsimp [midPt]; module
        rw [e1, e2, e3, hHalf, hHalf, hHalf, hMaxMul]
      · refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption) hConv, ?_⟩
        dsimp only [maxEdge]
        have e1 : midPt a b - b = (1 / 2 : ℝ) • (a - b) := by dsimp [midPt]; module
        have e2 : b - midPt b c = (1 / 2 : ℝ) • (b - c) := by dsimp [midPt]; module
        have e3 : midPt b c - midPt a b = (1 / 2 : ℝ) • (c - a) := by dsimp [midPt]; module
        rw [e1, e2, e3, hHalf, hHalf, hHalf, hMaxMul]
      · refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption) hConv, ?_⟩
        dsimp only [maxEdge]
        have e1 : midPt c a - midPt b c = (1 / 2 : ℝ) • (a - b) := by dsimp [midPt]; module
        have e2 : midPt b c - c = (1 / 2 : ℝ) • (b - c) := by dsimp [midPt]; module
        have e3 : c - midPt c a = (1 / 2 : ℝ) • (c - a) := by dsimp [midPt]; module
        rw [e1, e2, e3, hHalf, hHalf, hHalf, hMaxMul]
      · refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption) hConv, ?_⟩
        dsimp only [maxEdge]
        have e1 : midPt a b - midPt b c = (1 / 2 : ℝ) • (a - c) := by dsimp [midPt]; module
        have e2 : midPt b c - midPt c a = (1 / 2 : ℝ) • (b - a) := by dsimp [midPt]; module
        have e3 : midPt c a - midPt a b = (1 / 2 : ℝ) • (c - b) := by dsimp [midPt]; module
        rw [e1, e2, e3, hHalf, hHalf, hHalf, norm_sub_rev a c, norm_sub_rev b a,
          norm_sub_rev c b, hMaxMul]
        congr 1
        rw [max_comm ‖c - a‖ (max ‖a - b‖ ‖b - c‖), max_assoc]
    let triMidSubdiv : ℕ → AnnTri3 → List AnnTri3 :=
      fun m => Nat.rec (fun t => [t]) (fun _ prev t => (midSplit4 t).flatMap prev) m
    have hSubdivProps : ∀ (m : ℕ) (t τ : AnnTri3), τ ∈ triMidSubdiv m t →
        annTriSet τ ⊆ annTriSet t ∧ maxEdge τ = ((1 / 2 : ℝ) ^ m) * maxEdge t := by
      intro m
      induction m with
      | zero =>
          intro t τ hτ
          change τ ∈ [t] at hτ
          rw [List.mem_singleton] at hτ
          subst hτ
          exact ⟨Set.Subset.rfl, by simp⟩
      | succ m ih =>
          intro t τ hτ
          change τ ∈ (midSplit4 t).flatMap (triMidSubdiv m) at hτ
          rcases List.mem_flatMap.mp hτ with ⟨t₁, ht₁, hτ₁⟩
          obtain ⟨hsub1, hmax1⟩ := hSplit4Props t t₁ ht₁
          obtain ⟨hsub2, hmax2⟩ := ih t₁ τ hτ₁
          exact ⟨hsub2.trans hsub1, by rw [hmax2, hmax1, pow_succ]; ring⟩
    let Φ : ℕ → R3 → R3 → ℤ := fun m u v =>
      ((dyadicSegs m u v).map (fun s => edgeCrossInt (g s.1) (g s.2) x₀)).sum
    have hΦ_skew : ∀ (m : ℕ) (u v : R3), Φ m v u = -Φ m u v := by
      intro m
      induction m with
      | zero =>
          intro u v
          dsimp only [Φ]
          rw [hDyadic0, hDyadic0]
          simp only [List.map_singleton, List.sum_singleton]
          exact hWind.1 (g u) (g v) x₀
      | succ m ih =>
          intro u v
          have hstep : ∀ a b : R3, Φ (m + 1) a b = Φ m a (midPt a b) + Φ m (midPt a b) b := by
            intro a b
            dsimp only [Φ]
            rw [hDyadicS, List.map_append, List.sum_append]
          rw [hstep v u, hstep u v, hMidComm v u, ih (midPt u v) u, ih v (midPt u v)]
          omega
    have hTriTelescope : ∀ (m : ℕ) (t : AnnTri3),
        ((triMidSubdiv m t).map (fun τ => wRay [g τ.1, g τ.2.1, g τ.2.2] x₀)).sum =
          Φ m t.1 t.2.1 + Φ m t.2.1 t.2.2 + Φ m t.2.2 t.1 := by
      intro m
      induction m with
      | zero =>
          intro t
          change wRay [g t.1, g t.2.1, g t.2.2] x₀ + 0 =
            (edgeCrossInt (g t.1) (g t.2.1) x₀ + 0) +
            (edgeCrossInt (g t.2.1) (g t.2.2) x₀ + 0) +
            (edgeCrossInt (g t.2.2) (g t.1) x₀ + 0)
          simp only [add_zero]
          exact hwRay3 (g t.1) (g t.2.1) (g t.2.2)
      | succ m ih =>
          intro ⟨a, b, c⟩
          have hstep : ∀ u v : R3, Φ (m + 1) u v = Φ m u (midPt u v) + Φ m (midPt u v) v := by
            intro u v
            dsimp only [Φ]
            rw [hDyadicS, List.map_append, List.sum_append]
          change (((midSplit4 (a, b, c)).flatMap (triMidSubdiv m)).map
            (fun τ => wRay [g τ.1, g τ.2.1, g τ.2.2] x₀)).sum =
            Φ (m + 1) a b + Φ (m + 1) b c + Φ (m + 1) c a
          dsimp only [midSplit4]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.map_append, List.sum_append]
          rw [ih, ih, ih, ih, hstep a b, hstep b c, hstep c a]
          dsimp only
          have hs1 := hΦ_skew m (midPt a b) (midPt c a)
          have hs2 := hΦ_skew m (midPt a b) (midPt b c)
          have hs3 := hΦ_skew m (midPt c a) (midPt b c)
          omega
    have hTriZero : ∀ t ∈ K, Φ k t.1 t.2.1 + Φ k t.2.1 t.2.2 + Φ k t.2.2 t.1 = 0 := by
      intro t ht
      rw [← hTriTelescope k t]
      refine List.sum_eq_zero ?_
      intro n hn
      rcases List.mem_map.mp hn with ⟨τ, hτ, rfl⟩
      obtain ⟨hSubτ, hMaxτ⟩ := hSubdivProps k t τ hτ
      have hDiamτ : ∀ z₁ ∈ annTriSet τ, ∀ z₂ ∈ annTriSet τ,
          ‖z₁ - z₂‖ ≤ (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * maxEdge t := by
        have hBall : annTriSet τ ⊆ Metric.closedBall τ.1 (maxEdge τ) := by
          refine convexHull_min ?_ (convex_closedBall τ.1 (maxEdge τ))
          rintro w (rfl | rfl | rfl)
          · rw [Metric.mem_closedBall, dist_self]
            exact le_trans (norm_nonneg _) (le_max_left _ _)
          · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
            exact le_max_left _ _
          · rw [Metric.mem_closedBall, dist_eq_norm]
            exact le_trans (le_max_right _ _) (le_max_right _ _)
        intro z₁ hz₁ z₂ hz₂
        have hd1 : ‖z₁ - τ.1‖ ≤ maxEdge τ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hBall hz₁
        have hd2 : ‖z₂ - τ.1‖ ≤ maxEdge τ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hBall hz₂
        calc ‖z₁ - z₂‖ = ‖(z₁ - τ.1) - (z₂ - τ.1)‖ := by congr 1; abel
          _ ≤ ‖z₁ - τ.1‖ + ‖z₂ - τ.1‖ := norm_sub_le _ _
          _ ≤ 2 * maxEdge τ := by linarith
          _ = (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * maxEdge t := by rw [hMaxτ]; ring
      have hv0_mem : τ.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
      have hv1_mem : τ.2.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
      have hv2_mem : τ.2.2 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
      have hosc1 := hOsc t ht τ.2.1 (hSubτ hv1_mem) τ.1 (hSubτ hv0_mem) (hDiamτ _ hv1_mem _ hv0_mem)
      have hosc2 := hOsc t ht τ.2.2 (hSubτ hv2_mem) τ.1 (hSubτ hv0_mem) (hDiamτ _ hv2_mem _ hv0_mem)
      have hAway0 : 3 * δ < max (|(g τ.1).1|) (|(g τ.1).2|) :=
        hAway τ.1 ⟨t, ht, hSubτ hv0_mem⟩
      have hx₀_1 : |x₀.1| < δ := lt_of_le_of_lt (le_max_left _ _) hx₀
      have hx₀_2 : |x₀.2| < δ := lt_of_le_of_lt (le_max_right _ _) hx₀
      apply hwRayOut
      intro hxIn
      rcases lt_max_iff.mp hAway0 with hBig1 | hBig2
      · rcases lt_abs.mp hBig1 with hp1 | hn1
        · have hHalf : triHull2D (g τ.1, g τ.2.1, g τ.2.2) ⊆ {q : ℝ × ℝ | 2 * δ < q.1} := by
            refine convexHull_min ?_ (fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_)
            · rintro q (rfl | rfl | rfl)
              · change 2 * δ < (g τ.1).1; linarith
              · change 2 * δ < (g τ.2.1).1; linarith [(abs_lt.mp hosc1.1).1]
              · change 2 * δ < (g τ.2.2).1; linarith [(abs_lt.mp hosc2.1).1]
            · change 2 * δ < a * p₁.1 + b * p₂.1
              have hp₁' : 2 * δ < p₁.1 := hp₁
              have hp₂' : 2 * δ < p₂.1 := hp₂
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · simp only [zero_add] at hab; subst hab; linarith
              · calc 2 * δ = (a + b) * (2 * δ) := by rw [hab, one_mul]
                  _ = a * (2 * δ) + b * (2 * δ) := by ring
                  _ < a * p₁.1 + b * p₂.1 :=
                    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁' ha_pos)
                      (mul_le_mul_of_nonneg_left (le_of_lt hp₂') hb)
          have hx_gt : 2 * δ < x₀.1 := hHalf hxIn
          linarith [(abs_lt.mp hx₀_1).2]
        · have hHalf : triHull2D (g τ.1, g τ.2.1, g τ.2.2) ⊆ {q : ℝ × ℝ | q.1 < -2 * δ} := by
            refine convexHull_min ?_ (fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_)
            · rintro q (rfl | rfl | rfl)
              · change (g τ.1).1 < -2 * δ; linarith
              · change (g τ.2.1).1 < -2 * δ; linarith [(abs_lt.mp hosc1.1).2]
              · change (g τ.2.2).1 < -2 * δ; linarith [(abs_lt.mp hosc2.1).2]
            · change a * p₁.1 + b * p₂.1 < -2 * δ
              have hp₁' : p₁.1 < -2 * δ := hp₁
              have hp₂' : p₂.1 < -2 * δ := hp₂
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · simp only [zero_add] at hab; subst hab; linarith
              · calc a * p₁.1 + b * p₂.1
                    < a * (-2 * δ) + b * (-2 * δ) :=
                      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁' ha_pos)
                        (mul_le_mul_of_nonneg_left (le_of_lt hp₂') hb)
                  _ = (a + b) * (-2 * δ) := by ring
                  _ = -2 * δ := by rw [hab, one_mul]
          have hx_lt : x₀.1 < -2 * δ := hHalf hxIn
          linarith [(abs_lt.mp hx₀_1).1]
      · rcases lt_abs.mp hBig2 with hp2 | hn2
        · have hHalf : triHull2D (g τ.1, g τ.2.1, g τ.2.2) ⊆ {q : ℝ × ℝ | 2 * δ < q.2} := by
            refine convexHull_min ?_ (fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_)
            · rintro q (rfl | rfl | rfl)
              · change 2 * δ < (g τ.1).2; linarith
              · change 2 * δ < (g τ.2.1).2; linarith [(abs_lt.mp hosc1.2).1]
              · change 2 * δ < (g τ.2.2).2; linarith [(abs_lt.mp hosc2.2).1]
            · change 2 * δ < a * p₁.2 + b * p₂.2
              have hp₁' : 2 * δ < p₁.2 := hp₁
              have hp₂' : 2 * δ < p₂.2 := hp₂
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · simp only [zero_add] at hab; subst hab; linarith
              · calc 2 * δ = (a + b) * (2 * δ) := by rw [hab, one_mul]
                  _ = a * (2 * δ) + b * (2 * δ) := by ring
                  _ < a * p₁.2 + b * p₂.2 :=
                    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁' ha_pos)
                      (mul_le_mul_of_nonneg_left (le_of_lt hp₂') hb)
          have hx_gt : 2 * δ < x₀.2 := hHalf hxIn
          linarith [(abs_lt.mp hx₀_2).2]
        · have hHalf : triHull2D (g τ.1, g τ.2.1, g τ.2.2) ⊆ {q : ℝ × ℝ | q.2 < -2 * δ} := by
            refine convexHull_min ?_ (fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_)
            · rintro q (rfl | rfl | rfl)
              · change (g τ.1).2 < -2 * δ; linarith
              · change (g τ.2.1).2 < -2 * δ; linarith [(abs_lt.mp hosc1.2).2]
              · change (g τ.2.2).2 < -2 * δ; linarith [(abs_lt.mp hosc2.2).2]
            · change a * p₁.2 + b * p₂.2 < -2 * δ
              have hp₁' : p₁.2 < -2 * δ := hp₁
              have hp₂' : p₂.2 < -2 * δ := hp₂
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · simp only [zero_add] at hab; subst hab; linarith
              · calc a * p₁.2 + b * p₂.2
                    < a * (-2 * δ) + b * (-2 * δ) :=
                      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁' ha_pos)
                        (mul_le_mul_of_nonneg_left (le_of_lt hp₂') hb)
                  _ = (a + b) * (-2 * δ) := by ring
                  _ = -2 * δ := by rw [hab, one_mul]
          have hx_lt : x₀.2 < -2 * δ := hHalf hxIn
          linarith [(abs_lt.mp hx₀_2).1]
    have hFlatSum : ∀ (L : List (R3 × R3)),
        ((L.flatMap (fun e => dyadicSegs k e.1 e.2)).map
          (fun s => edgeCrossInt (g s.1) (g s.2) x₀)).sum =
          (L.map (fun e => Φ k e.1 e.2)).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons e es ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons]
          rw [ih]
    have hDirSumZero : ((annDirEdges K).map (fun e => Φ k e.1 e.2)).sum = 0 := by
      have hAux : ∀ L : List AnnTri3,
          (∀ t ∈ L, Φ k t.1 t.2.1 + Φ k t.2.1 t.2.2 + Φ k t.2.2 t.1 = 0) →
          ((annDirEdges L).map (fun e => Φ k e.1 e.2)).sum = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons t ts ih =>
            dsimp only [annDirEdges]
            simp only [List.flatMap_cons, List.map_append, List.sum_append,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have ht0 := hL t List.mem_cons_self
            have hts0 := ih (fun t' ht' => hL t' (List.mem_cons_of_mem _ ht'))
            change (Φ k t.1 t.2.1 + (Φ k t.2.1 t.2.2 + Φ k t.2.2 t.1)) +
              ((annDirEdges ts).map (fun e => Φ k e.1 e.2)).sum = 0
            omega
      exact hAux K hTriZero
    let D := annDirEdges K
    let p_bdry : R3 × R3 → Bool := fun e => @decide ((e.2, e.1) ∉ D) (Classical.propDecidable _)
    let I := D.filter (fun e => !p_bdry e)
    have hInsMid : ∀ {α : Type} (l₁ l₂ : List α) (a : α),
        List.Perm (a :: (l₁ ++ l₂)) (l₁ ++ a :: l₂) := by
      intro α l₁ l₂ a
      induction l₁ with
      | nil => exact List.Perm.refl _
      | cons b bs ih => exact (List.Perm.swap b a (bs ++ l₂)).trans (ih.cons b)
    have hPermDI : List.Perm D (annBdryEdges K ++ I) := by
      have hGen : ∀ L : List (R3 × R3),
          List.Perm L (L.filter p_bdry ++ L.filter (fun e => !p_bdry e)) := by
        intro L
        induction L with
        | nil => exact List.Perm.refl []
        | cons a as ih =>
            simp only [List.filter]
            cases hp : p_bdry a
            · simp only [Bool.not_false]
              exact (ih.cons a).trans (hInsMid _ _ a)
            · simp only [Bool.not_true, List.cons_append]
              exact ih.cons a
      exact hGen D
    have hNodupI : I.Nodup := hOri.2.1.filter _
    have hNodupSwapI : (I.map Prod.swap).Nodup :=
      hNodupI.map (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    have hPermSwapI : I.Perm (I.map Prod.swap) := by
      let _ : DecidableEq (R3 × R3) := Classical.decEq (R3 × R3)
      rw [List.perm_ext_iff_of_nodup hNodupI hNodupSwapI]
      intro e
      constructor
      · intro he
        obtain ⟨heD, hnp⟩ := List.mem_filter.mp he
        have hrevD : (e.2, e.1) ∈ D := by
          by_contra hnr
          have hp : p_bdry e = true := hDecTrue.mp hnr
          rw [hp] at hnp
          exact Bool.noConfusion hnp
        have hrevI : (e.2, e.1) ∈ I := by
          refine List.mem_filter.mpr ⟨hrevD, ?_⟩
          dsimp only [p_bdry]
          have hfalse : @decide ((e.1, e.2) ∉ D) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr heD)
          rw [hfalse]
          rfl
        exact List.mem_map.mpr ⟨(e.2, e.1), hrevI, Prod.ext rfl rfl⟩
      · intro he
        rcases List.mem_map.mp he with ⟨f, hfI, rfl⟩
        obtain ⟨hfD, hnp⟩ := List.mem_filter.mp hfI
        have hrevD : (f.2, f.1) ∈ D := by
          by_contra hnr
          have hp : p_bdry f = true := hDecTrue.mp hnr
          rw [hp] at hnp
          exact Bool.noConfusion hnp
        refine List.mem_filter.mpr ⟨hrevD, ?_⟩
        dsimp only [p_bdry, Prod.swap]
        have hfalse : @decide ((f.1, f.2) ∉ D) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hfD)
        rw [hfalse]
        rfl
    have hSumI : (I.map (fun e => Φ k e.1 e.2)).sum = 0 := by
      have hEqSwap : (I.map (fun e => Φ k e.1 e.2)).sum =
          ((I.map Prod.swap).map (fun e => Φ k e.1 e.2)).sum :=
        (hPermSwapI.map _).sum_eq
      rw [List.map_map] at hEqSwap
      have hNegSum : ∀ L : List (R3 × R3),
          (L.map ((fun e : R3 × R3 => Φ k e.1 e.2) ∘ Prod.swap)).sum =
            -(L.map (fun e => Φ k e.1 e.2)).sum := by
        intro L
        induction L with
        | nil => rfl
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, Prod.swap]
            rw [hΦ_skew k a.1 a.2, ih]
            omega
      rw [hNegSum I] at hEqSwap
      omega
    have hSumSplit : ((annDirEdges K).map (fun e => Φ k e.1 e.2)).sum =
        ((annBdryEdges K).map (fun e => Φ k e.1 e.2)).sum +
        (I.map (fun e => Φ k e.1 e.2)).sum := by
      rw [(hPermDI.map (fun e => Φ k e.1 e.2)).sum_eq, List.map_append, List.sum_append]
    rw [hFlatSum]
    omega
  have hSumNeZero : ∀ (K' : List AnnTri3),
      IsOrientedTriSurf2 K' →
      annSurfCarrier K' ⊆
        h_tilde '' {x : R3 | |x 0| ≤ c₁ ∧
          r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r} →
      annBdryCarrier K' =
        h_tilde '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} →
      let g : R3 → ℝ × ℝ := fun z => (h_tilde_inv z 1 - p.1, h_tilde_inv z 2 - p.2)
      ∃ (k : ℕ) (y_star : ℝ),
        |y_star| < δ_r ∧
        (∀ t ∈ K', ∀ z₁ ∈ annTriSet t, ∀ z₂ ∈ annTriSet t,
          ‖z₁ - z₂‖ ≤ (2 : ℝ) * ((1 / 2 : ℝ) ^ k) *
            max ‖t.1 - t.2.1‖ (max ‖t.2.1 - t.2.2‖ ‖t.2.2 - t.1‖) →
          |(g z₁).1 - (g z₂).1| < δ_r ∧ |(g z₁).2 - (g z₂).2| < δ_r) ∧
        (((annBdryEdges K').flatMap (fun e => dyadicSegs k e.1 e.2)).map
          (fun s => edgeCrossInt (g s.1) (g s.2) (0, y_star))).sum ≠ 0 := by
    intro K' hOri hSub hBdry g
    have hr₀_pos : 0 < r₀ := by linarith
    have hSubUniv : annSurfCarrier K' ⊆ h_tilde '' Set.univ :=
      hSub.trans (Set.image_mono (Set.subset_univ _))
    have hRightOn : ∀ z ∈ annSurfCarrier K', h_tilde (h_tilde_inv z) = z := by
      intro z hz
      rcases hSub hz with ⟨x, _, rfl⟩
      rw [hLeft_ht x]
    have hDirTri : ∀ {e : R3 × R3}, e ∈ annDirEdges K' →
        ∃ t ∈ K', (e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1)) ∧
          segment ℝ e.1 e.2 ⊆ annTriSet t := by
      intro e he
      dsimp only [annDirEdges] at he
      rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      refine ⟨t, ht, hmem, ?_⟩
      rw [← convexHull_pair]
      refine convexHull_mono ?_
      rcases hmem with rfl | rfl | rfl <;>
        (rintro w (rfl | rfl) <;> simp)
    have hBdrySubSurf : annBdryCarrier K' ⊆ annSurfCarrier K' := by
      rintro y ⟨e, heB, hye⟩
      obtain ⟨t, ht, _, hseg⟩ := hDirTri (List.mem_filter.mp heB).1
      exact ⟨t, ht, hseg hye⟩
    have hBdryCoord : ∀ y ∈ annBdryCarrier K',
        h_tilde_inv y 0 = c₁ ∧ max (|(g y).1|) (|(g y).2|) = r₀ := by
      intro y hy
      have hy' : y ∈ h_tilde '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
        rwa [← hBdry]
      rcases hy' with ⟨x, ⟨hx0, hxm⟩, rfl⟩
      dsimp only [g]
      rw [hLeft_ht x]
      exact ⟨hx0, hxm⟩
    have hCompK' : IsCompact (annSurfCarrier K') := by
      have hAux : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
        intro L
        induction L with
        | nil =>
            have hEmp : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
            rw [hEmp]; exact isCompact_empty
        | cons t ts ih =>
            have hUn : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
              ext y; simp [annSurfCarrier]
            rw [hUn]
            dsimp only [annTriSet]
            have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
              ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
            have hCompT : IsCompact (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) :=
              hFin.isCompact_convexHull (𝕜 := ℝ)
            exact hCompT.union ih
      exact hAux K'
    have hCont_g1 : ContinuousOn (fun z : R3 => (g z).1) (annSurfCarrier K') :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp_continuousOn
        (hCont_inv.mono hSubUniv)).sub continuousOn_const
    have hCont_g2 : ContinuousOn (fun z : R3 => (g z).2) (annSurfCarrier K') :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
        (hCont_inv.mono hSubUniv)).sub continuousOn_const
    obtain ⟨η₁, hη₁_pos, hUC₁⟩ :=
      Metric.uniformContinuousOn_iff.mp (hCompK'.uniformContinuousOn_of_continuous hCont_g1)
        δ_r hδ_pos
    obtain ⟨η₂, hη₂_pos, hUC₂⟩ :=
      Metric.uniformContinuousOn_iff.mp (hCompK'.uniformContinuousOn_of_continuous hCont_g2)
        δ_r hδ_pos
    let η_uc : ℝ := min η₁ η₂
    have hη_uc_pos : 0 < η_uc := lt_min hη₁_pos hη₂_pos
    let maxEdge : AnnTri3 → ℝ := fun t => max ‖t.1 - t.2.1‖ (max ‖t.2.1 - t.2.2‖ ‖t.2.2 - t.1‖)
    let M_max : ℝ := (K'.map maxEdge).foldr max 0
    have hM_max_props : 0 ≤ M_max ∧ ∀ t ∈ K', maxEdge t ≤ M_max := by
      have hGen : ∀ L : List AnnTri3,
          0 ≤ (L.map maxEdge).foldr max 0 ∧ ∀ t ∈ L, maxEdge t ≤ (L.map maxEdge).foldr max 0 := by
        intro L
        induction L with
        | nil => exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
        | cons a as ih =>
            simp only [List.map_cons, List.foldr_cons]
            refine ⟨le_trans ih.1 (le_max_right _ _), fun t ht => ?_⟩
            rcases List.mem_cons.mp ht with rfl | htas
            · exact le_max_left _ _
            · exact le_trans (ih.2 t htas) (le_max_right _ _)
      exact hGen K'
    have hM1_pos : 0 < 2 * (M_max + 1) := by linarith [hM_max_props.1]
    obtain ⟨k, hk_pow⟩ := exists_pow_lt_of_lt_one (div_pos hη_uc_pos hM1_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hOsc_k : ∀ t ∈ K', ∀ z₁ ∈ annTriSet t, ∀ z₂ ∈ annTriSet t,
        ‖z₁ - z₂‖ ≤ (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * maxEdge t →
        |(g z₁).1 - (g z₂).1| < δ_r ∧ |(g z₁).2 - (g z₂).2| < δ_r := by
      intro t ht z₁ hz₁ z₂ hz₂ hle
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have hlt_uc : dist z₁ z₂ < η_uc := by
        rw [dist_eq_norm]
        have h1 : (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * maxEdge t ≤
            ((1 / 2 : ℝ) ^ k) * (2 * (M_max + 1)) := by
          have hm := hM_max_props.2 t ht
          nlinarith
        have h2 : ((1 / 2 : ℝ) ^ k) * (2 * (M_max + 1)) < η_uc :=
          (lt_div_iff₀ hM1_pos).mp hk_pow
        linarith
      have hz₁K : z₁ ∈ annSurfCarrier K' := ⟨t, ht, hz₁⟩
      have hz₂K : z₂ ∈ annSurfCarrier K' := ⟨t, ht, hz₂⟩
      have hd1 := hUC₁ z₁ hz₁K z₂ hz₂K (lt_of_lt_of_le hlt_uc (min_le_left _ _))
      have hd2 := hUC₂ z₁ hz₁K z₂ hz₂K (lt_of_lt_of_le hlt_uc (min_le_right _ _))
      rw [Real.dist_eq] at hd1 hd2
      exact ⟨hd1, hd2⟩
    let S_bdry : List (R3 × R3) := (annBdryEdges K').flatMap (fun e => dyadicSegs k e.1 e.2)
    let badList : List ℝ :=
      (annSurfVerts K').map (fun v => (g v).2) ++ S_bdry.flatMap (fun s => [(g s.1).2, (g s.2).2])
    have hExistsY : ∃ y_star : ℝ, |y_star| < δ_r ∧ y_star ∉ badList := by
      let _ : DecidableEq ℝ := Classical.decEq ℝ
      let badY : Finset ℝ := badList.toFinset
      let N : ℕ := badY.card + 1
      have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      have hN2_pos : 0 < (N : ℝ) + 2 := by linarith
      let candFn : Fin N → ℝ := fun m => -δ_r + (((m.val : ℝ) + 1) / ((N : ℝ) + 2)) * (2 * δ_r)
      have hInjCand : Function.Injective candFn := by
        intro m₁ m₂ hEq
        dsimp only [candFn] at hEq
        have h2δ_ne : (2 : ℝ) * δ_r ≠ 0 := by linarith
        have hdiv : ((m₁.val : ℝ) + 1) / ((N : ℝ) + 2) = ((m₂.val : ℝ) + 1) / ((N : ℝ) + 2) :=
          mul_right_cancel₀ h2δ_ne (by linarith)
        have hnum : (m₁.val : ℝ) + 1 = (m₂.val : ℝ) + 1 := by
          have h := congrArg (· * ((N : ℝ) + 2)) hdiv
          rwa [div_mul_cancel₀ _ (ne_of_gt hN2_pos), div_mul_cancel₀ _ (ne_of_gt hN2_pos)] at h
        have hnat : m₁.val = m₂.val := Nat.cast_injective (R := ℝ) (by linarith)
        exact Fin.ext hnat
      let candSet : Finset ℝ := Finset.univ.image candFn
      have hCardCand : badY.card < candSet.card := by
        rw [Finset.card_image_of_injective _ hInjCand, Finset.card_fin]
        dsimp only [N]; omega
      obtain ⟨y_star, hy_cand, hy_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardCand
      rcases Finset.mem_image.mp hy_cand with ⟨m, _, rfl⟩
      refine ⟨candFn m, ?_, fun hmem => hy_not_bad (List.mem_toFinset.mpr hmem)⟩
      dsimp only [candFn]
      have hm0 : 0 ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
      have hm_lt : (m.val : ℝ) + 1 < (N : ℝ) + 2 := by
        have hm : m.val < N := m.isLt
        have hmr : (m.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm
        linarith
      have hfrac_pos : 0 < ((m.val : ℝ) + 1) / ((N : ℝ) + 2) := div_pos (by linarith) hN2_pos
      have hfrac_lt1 : ((m.val : ℝ) + 1) / ((N : ℝ) + 2) < 1 := (div_lt_one hN2_pos).mpr hm_lt
      rw [abs_lt]
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨y_star, hy_abs, hy_not_bad⟩ := hExistsY
    have hy_not_vert : ∀ v ∈ annSurfVerts K', (g v).2 ≠ y_star := by
      intro v hv hEq
      apply hy_not_bad
      rw [List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨v, hv, hEq⟩)
    have hy_not_end : ∀ s ∈ S_bdry, (g s.1).2 ≠ y_star ∧ (g s.2).2 ≠ y_star := by
      intro s hs
      refine ⟨fun h1 => hy_not_bad ?_, fun h2 => hy_not_bad ?_⟩
      · rw [List.mem_append]
        exact Or.inr (List.mem_flatMap.mpr ⟨s, hs, by simp [h1]⟩)
      · rw [List.mem_append]
        exact Or.inr (List.mem_flatMap.mpr ⟨s, hs, by simp [h2]⟩)
    have hDyadicProps : ∀ (m : ℕ) (u v : R3), u ≠ v →
        (∀ s ∈ dyadicSegs m u v, s.1 ≠ s.2 ∧ segment ℝ s.1 s.2 ⊆ segment ℝ u v ∧
          ‖s.1 - s.2‖ = ((1 / 2 : ℝ) ^ m) * ‖u - v‖ ∧
          (∀ w : R3, (w = u ∨ w = v) → w ∈ segment ℝ s.1 s.2 → w = s.1 ∨ w = s.2)) ∧
        (∀ y ∈ segment ℝ u v, ∃ s ∈ dyadicSegs m u v, y ∈ segment ℝ s.1 s.2) ∧
        (dyadicSegs m u v).Nodup ∧
        (∀ s₁ ∈ dyadicSegs m u v, ∀ s₂ ∈ dyadicSegs m u v, s₁ ≠ s₂ →
          ∀ y ∈ segment ℝ s₁.1 s₁.2, y ∈ segment ℝ s₂.1 s₂.2 → y = s₁.1 ∨ y = s₁.2) := by
      intro m
      induction m with
      | zero =>
          intro u v huv
          rw [hDyadic0]
          refine ⟨?_, ?_, List.nodup_singleton _, ?_⟩
          · intro s hs
            rw [List.mem_singleton] at hs; subst hs
            exact ⟨huv, Set.Subset.rfl, by simp, fun w hw _ => hw⟩
          · intro y hy
            exact ⟨(u, v), List.mem_singleton_self _, hy⟩
          · intro s₁ hs₁ s₂ hs₂ hne
            rw [List.mem_singleton] at hs₁ hs₂
            exact False.elim (hne (hs₁.trans hs₂.symm))
      | succ m ih =>
          intro u v huv
          let mid : R3 := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
          have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
          have hu_mid_eq : u - mid = (1 / 2 : ℝ) • (u - v) := by dsimp [mid]; module
          have hmid_v_eq : mid - v = (1 / 2 : ℝ) • (u - v) := by dsimp [mid]; module
          have hu_mid : u ≠ mid := fun h =>
            huv (smul_eq_zero.mp (hu_mid_eq.symm.trans (sub_eq_zero.mpr h))
              |>.resolve_left (by norm_num) |> sub_eq_zero.mp)
          have hmid_v : mid ≠ v := fun h =>
            huv (smul_eq_zero.mp (hmid_v_eq.symm.trans (sub_eq_zero.mpr h))
              |>.resolve_left (by norm_num) |> sub_eq_zero.mp)
          have hmid_mem : mid ∈ segment ℝ u v :=
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
          have hSubL : segment ℝ u mid ⊆ segment ℝ u v := by
            rw [← convexHull_pair]
            refine convexHull_min ?_ (convex_segment u v)
            rintro z (hz | hz) <;> subst z
            · exact left_mem_segment ℝ u v
            · exact hmid_mem
          have hSubR : segment ℝ mid v ⊆ segment ℝ u v := by
            rw [← convexHull_pair]
            refine convexHull_min ?_ (convex_segment u v)
            rintro z (hz | hz) <;> subst z
            · exact hmid_mem
            · exact right_mem_segment ℝ u v
          have hInterMid : ∀ y : R3, y ∈ segment ℝ u mid → y ∈ segment ℝ mid v → y = mid := by
            rintro y ⟨a1, b1, _, hb1, hab1, rfl⟩ ⟨a2, b2, ha2, hb2, hab2, hEq⟩
            have ha1' : a1 = 1 - b1 := by linarith
            have ha2' : a2 = 1 - b2 := by linarith
            rw [ha1', ha2'] at hEq
            have hvec : ((1 + b2 - b1) / 2 : ℝ) • (v - u) = 0 := by
              calc ((1 + b2 - b1) / 2 : ℝ) • (v - u)
                  = ((1 - b2) • mid + b2 • v) - ((1 - b1) • u + b1 • mid) := by
                    dsimp only [mid]; module
                _ = 0 := sub_eq_zero.mpr hEq
            have hsc : (1 + b2 - b1) / 2 = 0 := (smul_eq_zero.mp hvec).resolve_right hvu_ne
            have hb1_1 : b1 = 1 := by linarith
            have ha1_0 : a1 = 0 := by linarith
            rw [ha1_0, hb1_1, zero_smul, zero_add, one_smul]
          obtain ⟨hP1L, hP2L, hNodupL, hP4L⟩ := ih u mid hu_mid
          obtain ⟨hP1R, hP2R, hNodupR, hP4R⟩ := ih mid v hmid_v
          rw [hDyadicS m u v]
          change (∀ s ∈ dyadicSegs m u mid ++ dyadicSegs m mid v, _) ∧
            (∀ y ∈ segment ℝ u v, ∃ s ∈ dyadicSegs m u mid ++ dyadicSegs m mid v, _) ∧
            (dyadicSegs m u mid ++ dyadicSegs m mid v).Nodup ∧ _
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_append.mp hs with hsL | hsR
            · obtain ⟨hne, hsub, hnorm, hend⟩ := hP1L s hsL
              refine ⟨hne, hsub.trans hSubL, ?_, ?_⟩
              · rw [hnorm, hu_mid_eq, norm_smul, Real.norm_of_nonneg (by norm_num), pow_succ]; ring
              · rintro w (hw | hw) hws <;> subst w
                · exact hend u (Or.inl rfl) hws
                · exfalso
                  exact hmid_v (hInterMid v (hsub hws) (right_mem_segment ℝ mid v)).symm
            · obtain ⟨hne, hsub, hnorm, hend⟩ := hP1R s hsR
              refine ⟨hne, hsub.trans hSubR, ?_, ?_⟩
              · rw [hnorm, hmid_v_eq, norm_smul, Real.norm_of_nonneg (by norm_num), pow_succ]; ring
              · rintro w (hw | hw) hws <;> subst w
                · exfalso
                  exact hu_mid (hInterMid u (left_mem_segment ℝ u mid) (hsub hws))
                · exact hend v (Or.inr rfl) hws
          · rintro y ⟨a, b, ha, hb, hab, rfl⟩
            have ha' : a = 1 - b := by linarith
            rw [ha']
            rcases le_or_gt b (1 / 2) with hblo | hbhi
            · have hyL : (1 - b) • u + b • v ∈ segment ℝ u mid := by
                refine ⟨1 - 2 * b, 2 * b, by linarith, by linarith, by ring, ?_⟩
                dsimp only [mid]; module
              obtain ⟨s, hsL, hys⟩ := hP2L _ hyL
              exact ⟨s, List.mem_append_left _ hsL, hys⟩
            · have hyR : (1 - b) • u + b • v ∈ segment ℝ mid v := by
                refine ⟨2 - 2 * b, 2 * b - 1, by linarith, by linarith, by ring, ?_⟩
                dsimp only [mid]; module
              obtain ⟨s, hsR, hys⟩ := hP2R _ hyR
              exact ⟨s, List.mem_append_right _ hsR, hys⟩
          · refine List.nodup_append.mpr ⟨hNodupL, hNodupR, fun s₁ hs₁ s₂ hs₂ hEq => ?_⟩
            subst hEq
            obtain ⟨hne1, hsub1, _, _⟩ := hP1L s₁ hs₁
            obtain ⟨_, hsub2, _, _⟩ := hP1R s₁ hs₂
            have h1 := hInterMid s₁.1 (hsub1 (left_mem_segment ℝ s₁.1 s₁.2))
              (hsub2 (left_mem_segment ℝ s₁.1 s₁.2))
            have h2 := hInterMid s₁.2 (hsub1 (right_mem_segment ℝ s₁.1 s₁.2))
              (hsub2 (right_mem_segment ℝ s₁.1 s₁.2))
            exact hne1 (h1.trans h2.symm)
          · intro s₁ hs₁ s₂ hs₂ hne y hy1 hy2
            rcases List.mem_append.mp hs₁ with hs₁L | hs₁R
            · rcases List.mem_append.mp hs₂ with hs₂L | hs₂R
              · exact hP4L s₁ hs₁L s₂ hs₂L hne y hy1 hy2
              · have hymid : y = mid :=
                  hInterMid y ((hP1L s₁ hs₁L).2.1 hy1) ((hP1R s₂ hs₂R).2.1 hy2)
                rw [hymid] at hy1 ⊢
                exact (hP1L s₁ hs₁L).2.2.2 mid (Or.inr rfl) hy1
            · rcases List.mem_append.mp hs₂ with hs₂L | hs₂R
              · have hymid : y = mid :=
                  hInterMid y ((hP1L s₂ hs₂L).2.1 hy2) ((hP1R s₁ hs₁R).2.1 hy1)
                rw [hymid] at hy1 ⊢
                exact (hP1R s₁ hs₁R).2.2.2 mid (Or.inl rfl) hy1
              · exact hP4R s₁ hs₁R s₂ hs₂R hne y hy1 hy2
    have hEdgeNe : ∀ e ∈ annDirEdges K', e.1 ≠ e.2 := by
      intro e he hEq
      obtain ⟨t, ht, hmem, _⟩ := hDirTri he
      have hNonCol := hOri.2.2.1 t ht
      rcases hmem with rfl | rfl | rfl
      · dsimp only at hEq; rw [hEq] at hNonCol
        have hSet : ({t.2.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by ext z; simp
        rw [hSet] at hNonCol; exact hNonCol (collinear_pair ℝ _ _)
      · dsimp only at hEq; rw [hEq] at hNonCol
        have hSet : ({t.1, t.2.2, t.2.2} : Set R3) = {t.1, t.2.2} := by ext z; simp
        rw [hSet] at hNonCol; exact hNonCol (collinear_pair ℝ _ _)
      · dsimp only at hEq; rw [hEq] at hNonCol
        have hSet : ({t.1, t.2.1, t.1} : Set R3) = {t.1, t.2.1} := by ext z; simp [or_comm]
        rw [hSet] at hNonCol; exact hNonCol (collinear_pair ℝ _ _)
    have hTriAffInd : ∀ t ∈ K',
        let _ : DecidableEq R3 := Classical.decEq R3
        let S : Finset R3 := {t.1, t.2.1, t.2.2}
        AffineIndependent ℝ (Subtype.val : S → R3) := by
      intro t ht
      let _ : DecidableEq R3 := Classical.decEq R3
      let S : Finset R3 := {t.1, t.2.1, t.2.2}
      have hNonCol := hOri.2.2.1 t ht
      have hAI3 : AffineIndependent ℝ ![t.1, t.2.1, t.2.2] :=
        affineIndependent_iff_not_collinear_set.mpr hNonCol
      let idx : S → Fin 3 := fun x =>
        if @decide (x.1 = t.1) (Classical.propDecidable _) then 0
        else if @decide (x.1 = t.2.1) (Classical.propDecidable _) then 1
        else 2
      have hComp : (![t.1, t.2.1, t.2.2] ∘ idx) = (Subtype.val : S → R3) := by
        funext ⟨x, hx⟩
        have hx3 : x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
          simpa [S] using hx
        dsimp only [Function.comp_apply, idx]
        split_ifs with h1 h2
        · exact (hDecTrue.mpr h1).symm
        · exact (hDecTrue.mpr h2).symm
        · rcases hx3 with rfl | rfl | rfl
          · exact absurd (hDecTrue.mp rfl) h1
          · exact absurd (hDecTrue.mp rfl) h2
          · rfl
      have hInjIdx : Function.Injective idx := by
        intro x₁ x₂ hEq
        have hv : (![t.1, t.2.1, t.2.2] ∘ idx) x₁ = (![t.1, t.2.1, t.2.2] ∘ idx) x₂ :=
          congrArg (![t.1, t.2.1, t.2.2]) hEq
        rw [hComp] at hv
        exact Subtype.ext hv
      dsimp only
      rw [← hComp]
      exact hAI3.comp_embedding ⟨idx, hInjIdx⟩
    have hBdryEdgeInter : ∀ e₁ ∈ annBdryEdges K', ∀ e₂ ∈ annBdryEdges K', e₁ ≠ e₂ →
        segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 ⊆ ({e₁.1} : Set R3) ∨
        segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 ⊆ ({e₁.2} : Set R3) := by
      intro e₁ he₁ e₂ he₂ hne12
      let _ : DecidableEq R3 := Classical.decEq R3
      obtain ⟨he₁D, hrev1⟩ := List.mem_filter.mp he₁
      have hrev1_prop : (e₁.2, e₁.1) ∉ annDirEdges K' := hDecTrue.mpr hrev1
      obtain ⟨he₂D, _⟩ := List.mem_filter.mp he₂
      obtain ⟨t₁, ht₁, hmem1, _⟩ := hDirTri he₁D
      obtain ⟨t₂, ht₂, hmem2, _⟩ := hDirTri he₂D
      let S₁ : Finset R3 := {t₁.1, t₁.2.1, t₁.2.2}
      let S₂ : Finset R3 := {t₂.1, t₂.2.1, t₂.2.2}
      let E₁ : Finset R3 := {e₁.1, e₁.2}
      let E₂ : Finset R3 := {e₂.1, e₂.2}
      have hE₁S₁ : E₁ ⊆ S₁ := by
        rcases hmem1 with rfl | rfl | rfl <;>
          (intro x hx; simp only [E₁, S₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      have hE₂S₂ : E₂ ⊆ S₂ := by
        rcases hmem2 with rfl | rfl | rfl <;>
          (intro x hx; simp only [E₂, S₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      have hAI₁ := hTriAffInd t₁ ht₁
      have hAI₂ := hTriAffInd t₂ ht₂
      have hInterHull : segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 =
          convexHull ℝ (↑(E₁ ∩ E₂) : Set R3) := by
        have hSeg1 : segment ℝ e₁.1 e₁.2 = convexHull ℝ (↑E₁ : Set R3) := by
          simp [E₁, convexHull_pair]
        have hSeg2 : segment ℝ e₂.1 e₂.2 = convexHull ℝ (↑E₂ : Set R3) := by
          simp [E₂, convexHull_pair]
        have hTri1 : annTriSet t₁ = convexHull ℝ (↑S₁ : Set R3) := by simp [annTriSet, S₁]
        have hTri2 : annTriSet t₂ = convexHull ℝ (↑S₂ : Set R3) := by simp [annTriSet, S₂]
        have hClause4 : annTriSet t₁ ∩ annTriSet t₂ = convexHull ℝ (↑(S₁ ∩ S₂) : Set R3) := by
          rw [hOri.2.2.2.1 t₁ ht₁ t₂ ht₂]
          simp [S₁, S₂, Finset.coe_inter]
        have hStep1 : convexHull ℝ (↑E₁ : Set R3) ∩ convexHull ℝ (↑(S₁ ∩ S₂) : Set R3) =
            convexHull ℝ (↑(E₁ ∩ S₂) : Set R3) := by
          rw [← hAI₁.convexHull_inter hE₁S₁ Finset.inter_subset_left]
          congr 1
          ext w
          simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_inter]
          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hE₁S₁ h1, h2⟩⟩
        have hStep2 : convexHull ℝ (↑(E₁ ∩ S₂) : Set R3) ∩ convexHull ℝ (↑E₂ : Set R3) =
            convexHull ℝ (↑(E₁ ∩ E₂) : Set R3) := by
          rw [← hAI₂.convexHull_inter Finset.inter_subset_right hE₂S₂]
          congr 1
          ext w
          simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_inter]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hE₂S₂ h2⟩, h2⟩⟩
        have hAbsorb : convexHull ℝ (↑E₁ : Set R3) ∩ convexHull ℝ (↑E₂ : Set R3) =
            (convexHull ℝ (↑E₁ : Set R3) ∩ (annTriSet t₁ ∩ annTriSet t₂)) ∩
              convexHull ℝ (↑E₂ : Set R3) := by
          ext w
          simp only [Set.mem_inter_iff]
          have hm1 : convexHull ℝ (↑E₁ : Set R3) ⊆ annTriSet t₁ := by
            rw [hTri1]; exact convexHull_mono (Finset.coe_subset.mpr hE₁S₁)
          have hm2 : convexHull ℝ (↑E₂ : Set R3) ⊆ annTriSet t₂ := by
            rw [hTri2]; exact convexHull_mono (Finset.coe_subset.mpr hE₂S₂)
          exact ⟨fun ⟨hw1, hw2⟩ => ⟨⟨hw1, hm1 hw1, hm2 hw2⟩, hw2⟩,
            fun ⟨⟨hw1, _⟩, hw2⟩ => ⟨hw1, hw2⟩⟩
        rw [hSeg1, hSeg2, hAbsorb, hClause4, hStep1, hStep2]
      have hNotBoth : ¬ (e₁.1 ∈ E₂ ∧ e₁.2 ∈ E₂) := by
        rintro ⟨h1, h2⟩
        simp only [E₂, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have he1_ne := hEdgeNe e₁ he₁D
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact he1_ne (h1a.trans h2a.symm)
        · exact hne12 (Prod.ext h1a h2b)
        · exact hrev1_prop ((Prod.ext h2a h1b : (e₁.2, e₁.1) = e₂) ▸ he₂D)
        · exact he1_ne (h1b.trans h2b.symm)
      rw [hInterHull]
      by_cases h2_in : e₁.2 ∈ E₂
      · right
        have h1_nin : e₁.1 ∉ E₂ := fun h1 => hNotBoth ⟨h1, h2_in⟩
        have hSubSet : (↑(E₁ ∩ E₂) : Set R3) ⊆ {e₁.2} := by
          intro w hw
          simp only [Finset.mem_coe, Finset.mem_inter, E₁, Finset.mem_insert,
            Finset.mem_singleton] at hw
          rcases hw with ⟨rfl | rfl, hw2⟩
          · exact absurd hw2 h1_nin
          · rfl
        exact (convexHull_mono hSubSet).trans (le_of_eq (convexHull_singleton e₁.2))
      · left
        have hSubSet : (↑(E₁ ∩ E₂) : Set R3) ⊆ {e₁.1} := by
          intro w hw
          simp only [Finset.mem_coe, Finset.mem_inter, E₁, Finset.mem_insert,
            Finset.mem_singleton] at hw
          rcases hw with ⟨rfl | rfl, hw2⟩
          · rfl
          · exact absurd hw2 h2_in
        exact (convexHull_mono hSubSet).trans (le_of_eq (convexHull_singleton e₁.1))
    have hEdgeVertsMem : ∀ e ∈ annDirEdges K', e.1 ∈ annSurfVerts K' ∧ e.2 ∈ annSurfVerts K' := by
      intro e he
      obtain ⟨t, ht, hmem, _⟩ := hDirTri he
      have hMemV : ∀ v : R3, (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → v ∈ annSurfVerts K' := by
        intro v hv
        dsimp only [annSurfVerts]
        rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
        exact ⟨t, ht, by simp [hv]⟩
      rcases hmem with rfl | rfl | rfl
      · exact ⟨hMemV t.1 (Or.inl rfl), hMemV t.2.1 (Or.inr (Or.inl rfl))⟩
      · exact ⟨hMemV t.2.1 (Or.inr (Or.inl rfl)), hMemV t.2.2 (Or.inr (Or.inr rfl))⟩
      · exact ⟨hMemV t.2.2 (Or.inr (Or.inr rfl)), hMemV t.1 (Or.inl rfl)⟩
    have hNodupS : S_bdry.Nodup := by
      have hGen : ∀ L : List (R3 × R3), L.Nodup → (∀ e ∈ L, e ∈ annBdryEdges K') →
          (L.flatMap (fun e => dyadicSegs k e.1 e.2)).Nodup := by
        intro L hnd hsub
        induction L with
        | nil => exact List.nodup_nil
        | cons e es ih =>
            obtain ⟨he_not_es, hnd_es⟩ := List.nodup_cons.mp hnd
            have heB : e ∈ annBdryEdges K' := hsub e List.mem_cons_self
            have heD : e ∈ annDirEdges K' := (List.mem_filter.mp heB).1
            obtain ⟨hP1, _, hnd_e, _⟩ := hDyadicProps k e.1 e.2 (hEdgeNe e heD)
            simp only [List.flatMap_cons]
            refine List.nodup_append.mpr ⟨hnd_e,
              ih hnd_es (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')), ?_⟩
            intro s₁ hs₁ s₂ hs₂ hEq
            subst hEq
            rcases List.mem_flatMap.mp hs₂ with ⟨e₂, he₂_es, hs₁_e₂⟩
            have he₂B : e₂ ∈ annBdryEdges K' := hsub e₂ (List.mem_cons_of_mem _ he₂_es)
            have he₂D : e₂ ∈ annDirEdges K' := (List.mem_filter.mp he₂B).1
            have he_ne_e₂ : e ≠ e₂ := fun h => he_not_es (h ▸ he₂_es)
            obtain ⟨hs_ne, hs_sub1, _, _⟩ := hP1 s₁ hs₁
            obtain ⟨_, hs_sub2, _, _⟩ := (hDyadicProps k e₂.1 e₂.2 (hEdgeNe e₂ he₂D)).1 s₁ hs₁_e₂
            have hIn1 : s₁.1 ∈ segment ℝ e.1 e.2 ∩ segment ℝ e₂.1 e₂.2 :=
              ⟨hs_sub1 (left_mem_segment ℝ s₁.1 s₁.2), hs_sub2 (left_mem_segment ℝ s₁.1 s₁.2)⟩
            have hIn2 : s₁.2 ∈ segment ℝ e.1 e.2 ∩ segment ℝ e₂.1 e₂.2 :=
              ⟨hs_sub1 (right_mem_segment ℝ s₁.1 s₁.2), hs_sub2 (right_mem_segment ℝ s₁.1 s₁.2)⟩
            rcases hBdryEdgeInter e heB e₂ he₂B he_ne_e₂ with hSub1 | hSub2
            · exact hs_ne ((Set.mem_singleton_iff.mp (hSub1 hIn1)).trans
                (Set.mem_singleton_iff.mp (hSub1 hIn2)).symm)
            · exact hs_ne ((Set.mem_singleton_iff.mp (hSub2 hIn1)).trans
                (Set.mem_singleton_iff.mp (hSub2 hIn2)).symm)
      exact hGen (annBdryEdges K') (hOri.2.1.filter _) (fun _ h => h)
    let x_star : R3 := BraidClosure.mkR3 c₁ (p.1 + r₀) (p.2 + y_star)
    let z_star : R3 := h_tilde x_star
    have hx_star_0 : x_star 0 = c₁ := by simp [x_star, BraidClosure.mkR3]
    have hx_star_1 : x_star 1 = p.1 + r₀ := by simp [x_star, BraidClosure.mkR3]
    have hx_star_2 : x_star 2 = p.2 + y_star := by simp [x_star, BraidClosure.mkR3]
    have hz_star_bdry : z_star ∈ annBdryCarrier K' := by
      rw [hBdry]
      refine ⟨x_star, ⟨hx_star_0, ?_⟩, rfl⟩
      rw [hx_star_1, hx_star_2, add_sub_cancel_left, add_sub_cancel_left, abs_of_pos hr₀_pos]
      exact max_eq_left (by linarith)
    have hg_z_star : g z_star = (r₀, y_star) := by
      dsimp only [g, z_star]
      rw [hLeft_ht x_star, hx_star_1, hx_star_2]
      ext <;> simp
    rcases hz_star_bdry with ⟨e_star, he_star_B, hz_in_estar⟩
    have he_star_D : e_star ∈ annDirEdges K' := (List.mem_filter.mp he_star_B).1
    obtain ⟨s_star, hs_star_dy, hz_in_sstar⟩ :=
      (hDyadicProps k e_star.1 e_star.2 (hEdgeNe e_star he_star_D)).2.1 z_star hz_in_estar
    have hs_star_mem : s_star ∈ S_bdry := List.mem_flatMap.mpr ⟨e_star, he_star_B, hs_star_dy⟩
    have hz_unique_seg : ∀ s ∈ S_bdry, z_star ∈ segment ℝ s.1 s.2 → s = s_star := by
      intro s hs hz_s
      by_contra hne_s
      rcases List.mem_flatMap.mp hs with ⟨e, heB, hs_dy⟩
      have heD : e ∈ annDirEdges K' := (List.mem_filter.mp heB).1
      by_cases he_eq : e = e_star
      · subst he_eq
        have hEnd := (hDyadicProps k e.1 e.2 (hEdgeNe e heD)).2.2.2 s hs_dy s_star hs_star_dy hne_s
          z_star hz_s hz_in_sstar
        rcases hEnd with h1 | h2
        · exact (hy_not_end s hs).1 (h1 ▸ congrArg Prod.snd hg_z_star)
        · exact (hy_not_end s hs).2 (h2 ▸ congrArg Prod.snd hg_z_star)
      · have hz_inter : z_star ∈ segment ℝ e.1 e.2 ∩ segment ℝ e_star.1 e_star.2 :=
          ⟨((hDyadicProps k e.1 e.2 (hEdgeNe e heD)).1 s hs_dy).2.1 hz_s, hz_in_estar⟩
        have hEV := hEdgeVertsMem e heD
        rcases hBdryEdgeInter e heB e_star he_star_B he_eq with hSub1 | hSub2
        · have hz_v : z_star = e.1 := Set.mem_singleton_iff.mp (hSub1 hz_inter)
          exact hy_not_vert e.1 hEV.1 (hz_v ▸ congrArg Prod.snd hg_z_star)
        · have hz_v : z_star = e.2 := Set.mem_singleton_iff.mp (hSub2 hz_inter)
          exact hy_not_vert e.2 hEV.2 (hz_v ▸ congrArg Prod.snd hg_z_star)
    have hSegOscAndBdry : ∀ s ∈ S_bdry,
        s.1 ≠ s.2 ∧
        segment ℝ s.1 s.2 ⊆ annBdryCarrier K' ∧
        (∀ y₁ ∈ segment ℝ s.1 s.2, ∀ y₂ ∈ segment ℝ s.1 s.2,
          |(g y₁).1 - (g y₂).1| < δ_r ∧ |(g y₁).2 - (g y₂).2| < δ_r) := by
      intro s hs
      rcases List.mem_flatMap.mp hs with ⟨e, heB, hs_dy⟩
      have heD : e ∈ annDirEdges K' := (List.mem_filter.mp heB).1
      obtain ⟨t, ht, hmem, hseg_t⟩ := hDirTri heD
      obtain ⟨hs_ne, hs_sub_e, hs_norm, _⟩ := (hDyadicProps k e.1 e.2 (hEdgeNe e heD)).1 s hs_dy
      refine ⟨hs_ne, fun y hy => ⟨e, heB, hs_sub_e hy⟩, ?_⟩
      intro y₁ hy₁ y₂ hy₂
      have he_le_max : ‖e.1 - e.2‖ ≤ maxEdge t := by
        dsimp only [maxEdge]
        rcases hmem with rfl | rfl | rfl
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hBall : segment ℝ s.1 s.2 ⊆ Metric.closedBall s.1 ‖s.1 - s.2‖ := by
        rw [← convexHull_pair]
        refine convexHull_min ?_ (convex_closedBall s.1 ‖s.1 - s.2‖)
        rintro w (rfl | rfl)
        · rw [Metric.mem_closedBall, dist_self]; exact norm_nonneg _
        · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      have hd1 : ‖y₁ - s.1‖ ≤ ‖s.1 - s.2‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hBall hy₁
      have hd2 : ‖y₂ - s.1‖ ≤ ‖s.1 - s.2‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hBall hy₂
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have hdist_le : ‖y₁ - y₂‖ ≤ (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * maxEdge t := by
        calc ‖y₁ - y₂‖ = ‖(y₁ - s.1) - (y₂ - s.1)‖ := by congr 1; abel
          _ ≤ ‖y₁ - s.1‖ + ‖y₂ - s.1‖ := norm_sub_le _ _
          _ ≤ 2 * ‖s.1 - s.2‖ := by linarith
          _ = 2 * (((1 / 2 : ℝ) ^ k) * ‖e.1 - e.2‖) := by rw [hs_norm]
          _ ≤ (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * maxEdge t := by
              have := mul_le_mul_of_nonneg_left he_le_max hpow_nn
              linarith
      exact hOsc_k t ht y₁ (hseg_t (hs_sub_e hy₁)) y₂ (hseg_t (hs_sub_e hy₂)) hdist_le
    have hOtherZero : ∀ s ∈ S_bdry, s ≠ s_star → edgeCrossInt (g s.1) (g s.2) (0, y_star) = 0 := by
      intro s hs hne_s
      by_contra hCrossNe
      obtain ⟨_, hs_bdry, hs_osc⟩ := hSegOscAndBdry s hs
      have hu_seg : s.1 ∈ segment ℝ s.1 s.2 := left_mem_segment ℝ s.1 s.2
      have hv_seg : s.2 ∈ segment ℝ s.1 s.2 := right_mem_segment ℝ s.1 s.2
      have hStrad : ((g s.1).2 ≤ y_star ∧ y_star < (g s.2).2) ∨
          ((g s.2).2 ≤ y_star ∧ y_star < (g s.1).2) := by
        dsimp only [edgeCrossInt] at hCrossNe
        split_ifs at hCrossNe with h1 _ h2
        · exact Or.inl h1
        · exact Or.inl h1
        · exact Or.inr h2
        · exact Or.inr h2
        · exact absurd rfl hCrossNe
      have hosc_uv := hs_osc s.1 hu_seg s.2 hv_seg
      have hu_ystar : |(g s.1).2 - y_star| < δ_r := by
        rcases hStrad with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
          exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hosc_uv.2).1, (abs_lt.mp hosc_uv.2).2],
            by linarith [(abs_lt.mp hosc_uv.2).1, (abs_lt.mp hosc_uv.2).2]⟩
      have hg1_const : ∀ y ∈ segment ℝ s.1 s.2, (g y).1 = (g s.1).1 ∧ |(g s.1).1| = r₀ := by
        intro y hy
        have hy_osc := hs_osc y hy s.1 hu_seg
        have hy2_lt : |(g y).2| < r₀ := by
          have htri : |(g y).2| ≤ |(g y).2 - (g s.1).2| + |(g s.1).2 - y_star| + |y_star| := by
            calc |(g y).2| = |((g y).2 - (g s.1).2) + ((g s.1).2 - y_star) + y_star| := by ring_nf
              _ ≤ |((g y).2 - (g s.1).2) + ((g s.1).2 - y_star)| + |y_star| := abs_add_le _ _
              _ ≤ |(g y).2 - (g s.1).2| + |(g s.1).2 - y_star| + |y_star| :=
                  add_le_add (abs_add_le _ _) le_rfl
          linarith
        have hy_max : max (|(g y).1|) (|(g y).2|) = r₀ := (hBdryCoord y (hs_bdry hy)).2
        have hy1_abs : |(g y).1| = r₀ := by
          rcases max_choice (|(g y).1|) (|(g y).2|) with hm1 | hm2
          · rwa [hm1] at hy_max
          · rw [hm2] at hy_max; linarith
        have hu2_lt : |(g s.1).2| < r₀ := by
          have htri : |(g s.1).2| ≤ |(g s.1).2 - y_star| + |y_star| := by
            calc |(g s.1).2| = |((g s.1).2 - y_star) + y_star| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          linarith
        have hu_max : max (|(g s.1).1|) (|(g s.1).2|) = r₀ := (hBdryCoord s.1 (hs_bdry hu_seg)).2
        have hu1_abs : |(g s.1).1| = r₀ := by
          rcases max_choice (|(g s.1).1|) (|(g s.1).2|) with hm1 | hm2
          · rwa [hm1] at hu_max
          · rw [hm2] at hu_max; linarith
        refine ⟨?_, hu1_abs⟩
        rcases (abs_eq (le_of_lt hr₀_pos)).mp hy1_abs with hyp | hyn <;>
          rcases (abs_eq (le_of_lt hr₀_pos)).mp hu1_abs with hup | hun
        · linarith
        · exfalso; linarith [(abs_lt.mp hy_osc.1).1, (abs_lt.mp hy_osc.1).2]
        · exfalso; linarith [(abs_lt.mp hy_osc.1).1, (abs_lt.mp hy_osc.1).2]
        · linarith
      have hg1_v_eq : (g s.2).1 = (g s.1).1 := (hg1_const s.2 hv_seg).1
      have hu1_abs : |(g s.1).1| = r₀ := (hg1_const s.1 hu_seg).2
      have hg1_pos : (g s.1).1 = r₀ := by
        rcases (abs_eq (le_of_lt hr₀_pos)).mp hu1_abs with hp | hn
        · exact hp
        · exfalso
          apply hCrossNe
          dsimp only [edgeCrossInt]
          rw [hg1_v_eq, hn]
          simp only [sub_self, zero_mul, sub_neg_eq_add, zero_add]
          split_ifs with h1 h2 h3 h4
          · exfalso; nlinarith [h1.1, h1.2]
          · rfl
          · exfalso; nlinarith [h3.1, h3.2]
          · rfl
          · rfl
      let γ : ℝ → R3 := fun t => (1 - t) • s.1 + t • s.2
      have hMapsγ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (segment ℝ s.1 s.2) :=
        fun t ht => ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
      have hContγ : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hCont_f : ContinuousOn (fun t : ℝ => (g (γ t)).2) (Set.Icc (0 : ℝ) 1) :=
        hCont_g2.comp hContγ.continuousOn (hMapsγ.mono_right (hs_bdry.trans hBdrySubSurf))
      have hγ0 : γ 0 = s.1 := by simp [γ]
      have hγ1 : γ 1 = s.2 := by simp [γ]
      have hExistsT : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, (g (γ t₀)).2 = y_star := by
        rcases hStrad with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · have hy_mem : y_star ∈ Set.Icc ((g (γ 0)).2) ((g (γ 1)).2) := by
            rw [hγ0, hγ1]; exact ⟨hlo, le_of_lt hhi⟩
          exact intermediate_value_Icc zero_le_one hCont_f hy_mem
        · have hy_mem : y_star ∈ Set.Icc ((g (γ 1)).2) ((g (γ 0)).2) := by
            rw [hγ0, hγ1]; exact ⟨hlo, le_of_lt hhi⟩
          exact intermediate_value_Icc' zero_le_one hCont_f hy_mem
      obtain ⟨t₀, ht₀, hft₀⟩ := hExistsT
      have hy₀_seg : γ t₀ ∈ segment ℝ s.1 s.2 := hMapsγ ht₀
      have hy₀_bdry : γ t₀ ∈ annBdryCarrier K' := hs_bdry hy₀_seg
      have hy₀_0 : h_tilde_inv (γ t₀) 0 = c₁ := (hBdryCoord (γ t₀) hy₀_bdry).1
      have hy₀_1 : (g (γ t₀)).1 = r₀ := (hg1_const (γ t₀) hy₀_seg).1.trans hg1_pos
      have hinv_eq : h_tilde_inv (γ t₀) = x_star := by
        ext i
        dsimp only [g] at hy₀_1 hft₀
        fin_cases i
        · change h_tilde_inv (γ t₀) 0 = x_star 0; rw [hy₀_0, hx_star_0]
        · change h_tilde_inv (γ t₀) 1 = x_star 1; rw [hx_star_1]; linarith
        · change h_tilde_inv (γ t₀) 2 = x_star 2; rw [hx_star_2]; linarith
      have hy₀_eq_zstar : γ t₀ = z_star := by
        calc γ t₀ = h_tilde (h_tilde_inv (γ t₀)) := (hRightOn (γ t₀) (hBdrySubSurf hy₀_bdry)).symm
          _ = h_tilde x_star := by rw [hinv_eq]
          _ = z_star := rfl
      rw [hy₀_eq_zstar] at hy₀_seg
      exact hne_s (hz_unique_seg s hs hy₀_seg)
    have hStarNeZero : edgeCrossInt (g s_star.1) (g s_star.2) (0, y_star) ≠ 0 := by
      obtain ⟨hs_ne, hs_bdry, hs_osc⟩ := hSegOscAndBdry s_star hs_star_mem
      have hg1_star : ∀ y ∈ segment ℝ s_star.1 s_star.2, (g y).1 = r₀ := by
        intro y hy
        have hy_osc := hs_osc y hy z_star hz_in_sstar
        have hz1 : (g z_star).1 = r₀ := congrArg Prod.fst hg_z_star
        have hz2 : (g z_star).2 = y_star := congrArg Prod.snd hg_z_star
        rw [hz1] at hy_osc
        rw [hz2] at hy_osc
        have hy2_lt : |(g y).2| < r₀ := by
          have htri : |(g y).2| ≤ |(g y).2 - y_star| + |y_star| := by
            calc |(g y).2| = |((g y).2 - y_star) + y_star| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          linarith [hy_osc.2]
        have hy_max : max (|(g y).1|) (|(g y).2|) = r₀ := (hBdryCoord y (hs_bdry hy)).2
        have hy1_abs : |(g y).1| = r₀ := by
          rcases max_choice (|(g y).1|) (|(g y).2|) with hm1 | hm2
          · rwa [hm1] at hy_max
          · rw [hm2] at hy_max; linarith
        rcases (abs_eq (le_of_lt hr₀_pos)).mp hy1_abs with hp | hn
        · exact hp
        · exfalso; linarith [(abs_lt.mp hy_osc.1).1, (abs_lt.mp hy_osc.1).2]
      have hg1_u : (g s_star.1).1 = r₀ := hg1_star s_star.1 (left_mem_segment ℝ _ _)
      have hg1_v : (g s_star.2).1 = r₀ := hg1_star s_star.2 (right_mem_segment ℝ _ _)
      let γ : ℝ → R3 := fun t => (1 - t) • s_star.1 + t • s_star.2
      let f : ℝ → ℝ := fun t => (g (γ t)).2
      have hMapsγ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (segment ℝ s_star.1 s_star.2) :=
        fun t ht => ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
      have hContγ : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hCont_f : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
        hCont_g2.comp hContγ.continuousOn (hMapsγ.mono_right (hs_bdry.trans hBdrySubSurf))
      have hInj_f : Set.InjOn f (Set.Icc (0 : ℝ) 1) := by
        intro t₁ ht₁ t₂ ht₂ hfEq
        have hy1_seg := hMapsγ ht₁
        have hy2_seg := hMapsγ ht₂
        have hy1_bdry := hs_bdry hy1_seg
        have hy2_bdry := hs_bdry hy2_seg
        have hinv_eq : h_tilde_inv (γ t₁) = h_tilde_inv (γ t₂) := by
          ext i
          have h0_1 := (hBdryCoord (γ t₁) hy1_bdry).1
          have h0_2 := (hBdryCoord (γ t₂) hy2_bdry).1
          have h1_1 := hg1_star (γ t₁) hy1_seg
          have h1_2 := hg1_star (γ t₂) hy2_seg
          dsimp only [g] at h1_1 h1_2
          dsimp only [f, g] at hfEq
          fin_cases i
          · change h_tilde_inv (γ t₁) 0 = h_tilde_inv (γ t₂) 0; rw [h0_1, h0_2]
          · change h_tilde_inv (γ t₁) 1 = h_tilde_inv (γ t₂) 1; linarith
          · change h_tilde_inv (γ t₁) 2 = h_tilde_inv (γ t₂) 2; linarith
        have hγ_eq : γ t₁ = γ t₂ := by
          calc γ t₁ = h_tilde (h_tilde_inv (γ t₁)) :=
                (hRightOn (γ t₁) (hBdrySubSurf hy1_bdry)).symm
            _ = h_tilde (h_tilde_inv (γ t₂)) := by rw [hinv_eq]
            _ = γ t₂ := hRightOn (γ t₂) (hBdrySubSurf hy2_bdry)
        have hvec : (t₁ - t₂) • (s_star.2 - s_star.1) = 0 := by
          calc (t₁ - t₂) • (s_star.2 - s_star.1) = γ t₁ - γ t₂ := by dsimp only [γ]; module
            _ = 0 := sub_eq_zero.mpr hγ_eq
        have hvu_ne : s_star.2 - s_star.1 ≠ 0 := sub_ne_zero.mpr hs_ne.symm
        linarith [(smul_eq_zero.mp hvec).resolve_right hvu_ne]
      rcases hz_in_sstar with ⟨a_s, t_s, ha_s, ht_s, hab_s, hz_eq⟩
      have ha_s' : a_s = 1 - t_s := by linarith
      have hγ_ts : γ t_s = z_star := by dsimp only [γ]; rw [← ha_s']; exact hz_eq
      have hts_Icc : t_s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_s, by linarith⟩
      have hfts : f t_s = y_star := by dsimp only [f]; rw [hγ_ts, hg_z_star]
      have hf0 : f 0 = (g s_star.1).2 := by simp [f, γ]
      have hf1 : f 1 = (g s_star.2).2 := by simp [f, γ]
      have hf0_ne : f 0 ≠ y_star := hf0 ▸ (hy_not_end s_star hs_star_mem).1
      have hf1_ne : f 1 ≠ y_star := hf1 ▸ (hy_not_end s_star hs_star_mem).2
      have hts_gt0 : 0 < t_s := lt_of_le_of_ne ht_s (fun h0 => hf0_ne (h0 ▸ hfts))
      have hts_lt1 : t_s < 1 := lt_of_le_of_ne hts_Icc.2 (fun h1 => hf1_ne (h1 ▸ hfts))
      have hNotBothLt : ¬ (f 0 < y_star ∧ f 1 < y_star) := by
        rintro ⟨hl0, hl1⟩
        rcases le_or_gt (f 0) (f 1) with h01 | h10
        · obtain ⟨q, hq_Icc, hfq⟩ := intermediate_value_Icc (le_of_lt hts_gt0)
            (hCont_f.mono (Set.Icc_subset_Icc_right (le_of_lt hts_lt1)))
            ⟨h01, le_of_lt (hfts.symm ▸ hl1)⟩
          have hq1 : q = 1 := hInj_f ⟨hq_Icc.1, le_trans hq_Icc.2 (le_of_lt hts_lt1)⟩
            ⟨zero_le_one, le_rfl⟩ hfq
          linarith [hq_Icc.2]
        · obtain ⟨q, hq_Icc, hfq⟩ := intermediate_value_Icc' (le_of_lt hts_lt1)
            (hCont_f.mono (Set.Icc_subset_Icc_left (le_of_lt hts_gt0)))
            ⟨le_of_lt h10, le_of_lt (hfts.symm ▸ hl0)⟩
          have hq0 : q = 0 := hInj_f ⟨le_trans (le_of_lt hts_gt0) hq_Icc.1, hq_Icc.2⟩
            ⟨le_rfl, zero_le_one⟩ hfq
          linarith [hq_Icc.1]
      have hNotBothGt : ¬ (y_star < f 0 ∧ y_star < f 1) := by
        rintro ⟨hg0, hg1⟩
        rcases le_or_gt (f 1) (f 0) with h10 | h01
        · obtain ⟨q, hq_Icc, hfq⟩ := intermediate_value_Icc' (le_of_lt hts_gt0)
            (hCont_f.mono (Set.Icc_subset_Icc_right (le_of_lt hts_lt1)))
            ⟨le_of_lt (hfts.symm ▸ hg1), h10⟩
          have hq1 : q = 1 := hInj_f ⟨hq_Icc.1, le_trans hq_Icc.2 (le_of_lt hts_lt1)⟩
            ⟨zero_le_one, le_rfl⟩ hfq
          linarith [hq_Icc.2]
        · obtain ⟨q, hq_Icc, hfq⟩ := intermediate_value_Icc (le_of_lt hts_lt1)
            (hCont_f.mono (Set.Icc_subset_Icc_left (le_of_lt hts_gt0)))
            ⟨le_of_lt (hfts.symm ▸ hg0), le_of_lt h01⟩
          have hq0 : q = 0 := hInj_f ⟨le_trans (le_of_lt hts_gt0) hq_Icc.1, hq_Icc.2⟩
            ⟨le_rfl, zero_le_one⟩ hfq
          linarith [hq_Icc.1]
      rcases lt_or_gt_of_ne hf0_ne with hf0_lt | hf0_gt
      · have hf1_gt : y_star < f 1 := by
          rcases lt_or_gt_of_ne hf1_ne with hf1_lt | hf1_gt
          · exact absurd ⟨hf0_lt, hf1_lt⟩ hNotBothLt
          · exact hf1_gt
        rw [hf0] at hf0_lt; rw [hf1] at hf1_gt
        dsimp only [edgeCrossInt]
        rw [if_pos ⟨le_of_lt hf0_lt, hf1_gt⟩, hg1_u, hg1_v, if_pos (by nlinarith)]
        decide
      · have hf1_lt : f 1 < y_star := by
          rcases lt_or_gt_of_ne hf1_ne with hf1_lt | hf1_gt
          · exact hf1_lt
          · exact absurd ⟨hf0_gt, hf1_gt⟩ hNotBothGt
        rw [hf0] at hf0_gt; rw [hf1] at hf1_lt
        dsimp only [edgeCrossInt]
        rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨le_of_lt hf1_lt, hf0_gt⟩,
          hg1_u, hg1_v, if_pos (by nlinarith)]
        decide
    have hSumUnique : ∀ (L : List (R3 × R3)) (s₀ : R3 × R3) (F : R3 × R3 → ℤ),
        L.Nodup → s₀ ∈ L → (∀ s ∈ L, s ≠ s₀ → F s = 0) → (L.map F).sum = F s₀ := by
      intro L s₀ F
      induction L with
      | nil => intro _ hs₀ _; exact False.elim (List.not_mem_nil hs₀)
      | cons a as ih =>
          intro hnd hs₀ hzero
          obtain ⟨ha_not_as, hnd_as⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hs₀ with rfl | hs₀_as
          · have hRest : (as.map F).sum = 0 := by
              refine List.sum_eq_zero ?_
              intro n hn
              rcases List.mem_map.mp hn with ⟨s, hs, rfl⟩
              exact hzero s (List.mem_cons_of_mem _ hs) (fun hEq => ha_not_as (hEq ▸ hs))
            rw [hRest, add_zero]
          · have ha0 : F a = 0 :=
              hzero a List.mem_cons_self (fun hEq => ha_not_as (hEq ▸ hs₀_as))
            have hRest : (as.map F).sum = F a + (as.map F).sum := by rw [ha0, zero_add]
            rw [← hRest]
            exact ih hnd_as hs₀_as (fun s hs hne => hzero s (List.mem_cons_of_mem _ hs) hne)
    refine ⟨k, y_star, hy_abs, hOsc_k, ?_⟩
    change (S_bdry.map (fun s => edgeCrossInt (g s.1) (g s.2) (0, y_star))).sum ≠ 0
    rw [hSumUnique S_bdry s_star _ hNodupS hs_star_mem hOtherZero]
    exact hStarNeZero
  let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
  let ℓ₃ : ℝ := c_a - (4 / 16 : ℝ) * δ_col
  let K_surg : List AnnTri3 := K_rem ++ D_pos ++ D_neg
  have hBdrySubSurf : ∀ L : List AnnTri3, annBdryCarrier L ⊆ annSurfCarrier L := by
    rintro L y ⟨e, heB, hye⟩
    have heD : e ∈ annDirEdges L := (List.mem_filter.mp heB).1
    dsimp only [annDirEdges] at heD
    rcases List.mem_flatMap.mp heD with ⟨t, ht, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    refine ⟨t, ht, ?_⟩
    rw [← convexHull_pair] at hye
    exact convexHull_mono (by
      rcases hmem with rfl | rfl | rfl <;>
        (rintro w (hw | hw) <;> subst w <;> simp)) hye
  have hMemVerts : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L ↔ ∃ t ∈ L, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro L v
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hTriPt1Mem : ∀ t : AnnTri3, t.1 ∈ annTriSet t :=
    fun t => subset_convexHull ℝ _ (by simp)
  obtain ⟨hδ_col_pos, hδ_col_le, hW_tube, hCol_pre, hCol_ℓ3_pre, hSplit⟩ := hTube
  obtain ⟨hOri_surg, hOri_rem, _hOri_Dpos, _hOri_Dneg, _hChi_pre, _hChi_pos, _hChi_neg,
    hNe_Dpos, hNe_Dneg, hPre_Dpos, hPre_Dneg,
    _hLen_Ppos, _hNodup_Ppos, hBdry_Dpos,
    _hLen_Pneg, _hNodup_Pneg, hBdry_Dneg,
    _hBdry_rem_perm, _hDisj_caps, _hInter_pos_rem, _hInter_neg_rem,
    _hVerts_pos, _hVerts_neg, _hVerts_disj,
    hClopen_rem_caps, hClopen_rem_S,
    hCar_surg_sub, hCaps_in_W, hBdry_surg_eq, hCol_ℓ3_surg,
    _hEss_Ppos, _hEss_Pneg⟩ := hSplit
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hr₀_pos : 0 < r₀ := by linarith
  have hℓ₂_lt_ℓ₃ : ℓ₂ < ℓ₃ := by dsimp [ℓ₂, ℓ₃]; linarith
  have hℓ₃_pos : 0 < ℓ₃ := by
    dsimp [ℓ₃, c_a, c₁] at hδ_col_le ⊢; linarith
  have hℓ₃_lt_c₁ : ℓ₃ < c₁ := by
    dsimp [ℓ₃, c_a, c₁] at hδ_col_le ⊢; linarith
  let Tube : Set R3 := h_tilde '' {x : R3 | |x 0| ≤ c₁ ∧
    r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
    max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r}
  have hW_sub_Tube : W_core ⊆ Tube := by
    intro z hz
    rcases hW_tube z hz with ⟨x, ⟨hx0, hm1, hm2⟩, rfl⟩
    exact ⟨x, ⟨le_trans hx0 (le_of_lt (lt_trans hℓ₂_lt_ℓ₃ hℓ₃_lt_c₁)), hm1, hm2⟩, rfl⟩
  have hSurg_sub_Tube : annSurfCarrier K_surg ⊆ Tube := by
    intro z hz
    rcases hCar_surg_sub hz with hzPre | hzCaps
    · exact hCol_pre.2.2.2.1 hzPre
    · exact hW_sub_Tube (hCaps_in_W hzCaps)
  let C_pos : Set R3 := h_tilde '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
  let C_neg : Set R3 := h_tilde '' {x : R3 | x 0 = -c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
  let Col : Set R3 :=
    h_tilde '' {x : R3 | ℓ₃ ≤ |x 0| ∧ |x 0| ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
  obtain ⟨hNe_Cpos, hNe_Cneg, _hCl_Cpos, _hCl_Cneg, hPre_Cpos, hPre_Cneg,
    _hDisj_Ends, hEnds_union, hCol_absorb⟩ :=
    hEndsCol h_tilde h_tilde_inv c₁ ℓ₃ p r₀ hCont_ht hLeft_ht hℓ₃_pos hℓ₃_lt_c₁ hr₀_pos
  have hBdry_surg_ends : annBdryCarrier K_surg = C_pos ∪ C_neg := by
    rw [hBdry_surg_eq, hCol_pre.2.2.2.2.1, hEnds_union]
  obtain ⟨z_pos, hz_pos_C⟩ := hNe_Cpos
  have hz_pos_surg : z_pos ∈ annSurfCarrier K_surg :=
    hBdrySubSurf K_surg (hBdry_surg_ends.symm ▸ Or.inl hz_pos_C)
  rcases hz_pos_surg with ⟨t_pos, ht_pos_surg, hz_pos_tri⟩
  have ht_pos_vert : t_pos.1 ∈ annSurfVerts K_surg :=
    (hMemVerts K_surg t_pos.1).mpr ⟨t_pos, ht_pos_surg, Or.inl rfl⟩
  obtain ⟨K', K₂, hPerm_surg, hNe_K', ht_pos_vK', hDisjV_K'_K₂, _hSkel_K', hPre_K'⟩ :=
    hSplitComp.2.1 K_surg t_pos.1 hOri_surg ht_pos_vert
  obtain ⟨hOri_K', hOri_K₂, hDisjCar_K'_K₂, hClosed_K', hClosed_K₂,
    hCar_union, _hBdryPerm, hBdryCar_union, hChi_sum⟩ :=
    hSplitComp.1 K_surg K' K₂ hOri_surg hPerm_surg hDisjV_K'_K₂
  have ht_pos_in_K' : t_pos ∈ K' := by
    rcases List.mem_append.mp (hPerm_surg.mem_iff.mp ht_pos_surg) with h1 | h2
    · exact h1
    · exfalso
      exact hDisjV_K'_K₂ t_pos.1 ht_pos_vK' ((hMemVerts K₂ t_pos.1).mpr ⟨t_pos, h2, Or.inl rfl⟩)
  have hz_pos_K' : z_pos ∈ annSurfCarrier K' := ⟨t_pos, ht_pos_in_K', hz_pos_tri⟩
  have hEnds_sub_union : C_pos ∪ C_neg ⊆ annSurfCarrier K' ∪ annSurfCarrier K₂ := by
    rw [← hCar_union, ← hBdry_surg_ends]
    exact hBdrySubSurf K_surg
  have hCpos_in_K' : C_pos ⊆ annSurfCarrier K' :=
    hPreconnSubLeft hPre_Cpos hClosed_K' hClosed_K₂ hDisjCar_K'_K₂
      (Set.subset_union_left.trans hEnds_sub_union) ⟨z_pos, hz_pos_C, hz_pos_K'⟩
  have hCpos_bdry_K' : C_pos ⊆ annBdryCarrier K' := by
    intro z hz
    have hz_b : z ∈ annBdryCarrier K' ∪ annBdryCarrier K₂ :=
      hBdryCar_union ▸ hBdry_surg_ends.symm ▸ Or.inl hz
    rcases hz_b with h1 | h2
    · exact h1
    · exact absurd (hBdrySubSurf K₂ h2) (Set.disjoint_left.mp hDisjCar_K'_K₂ (hCpos_in_K' hz))
  have hSub_K'_Tube : annSurfCarrier K' ⊆ Tube :=
    (Set.subset_union_left.trans (le_of_eq hCar_union.symm)).trans hSurg_sub_Tube
  have hCneg_in_K' : C_neg ⊆ annSurfCarrier K' := by
    obtain ⟨z_neg, hz_neg_C⟩ := hNe_Cneg
    by_cases hz_neg_K' : z_neg ∈ annSurfCarrier K'
    · exact hPreconnSubLeft hPre_Cneg hClosed_K' hClosed_K₂ hDisjCar_K'_K₂
        (Set.subset_union_right.trans hEnds_sub_union) ⟨z_neg, hz_neg_C, hz_neg_K'⟩
    · exfalso
      have hz_neg_K₂ : z_neg ∈ annSurfCarrier K₂ :=
        (hEnds_sub_union (Or.inr hz_neg_C)).resolve_left hz_neg_K'
      have hCneg_K₂ : C_neg ⊆ annSurfCarrier K₂ :=
        hPreconnSubLeft hPre_Cneg hClosed_K₂ hClosed_K' hDisjCar_K'_K₂.symm
          ((Set.subset_union_right.trans hEnds_sub_union).trans (Set.union_comm _ _).subset)
          ⟨z_neg, hz_neg_C, hz_neg_K₂⟩
      have hBdry_K'_eq_pos : annBdryCarrier K' = C_pos := by
        refine Set.Subset.antisymm ?_ hCpos_bdry_K'
        intro y hy
        have hy_ends : y ∈ C_pos ∪ C_neg :=
          hBdry_surg_ends ▸ hBdryCar_union.symm ▸ Or.inl hy
        rcases hy_ends with hp | hn
        · exact hp
        · exact absurd (hCneg_K₂ hn) (Set.disjoint_left.mp hDisjCar_K'_K₂ (hBdrySubSurf K' hy))
      obtain ⟨k, y_star, hy_abs, hOsc_k, hNeZero⟩ :=
        hSumNeZero K' hOri_K' hSub_K'_Tube hBdry_K'_eq_pos
      let g : R3 → ℝ × ℝ := fun z => (h_tilde_inv z 1 - p.1, h_tilde_inv z 2 - p.2)
      have hAway_K' : ∀ z ∈ annSurfCarrier K', 3 * δ_r < max (|(g z).1|) (|(g z).2|) := by
        intro z hz
        rcases hSub_K'_Tube hz with ⟨x, ⟨_, hm_gt, _⟩, rfl⟩
        dsimp only [g]
        rw [hLeft_ht x]
        linarith
      have hx₀_lt : max (|(0 : ℝ)|) (|y_star|) < δ_r := by
        rw [abs_zero, max_eq_right (abs_nonneg y_star)]
        exact hy_abs
      have hZero := hSumZero K' g (0, y_star) δ_r k
        hOri_K' hδ_pos hAway_K' hx₀_lt hOsc_k
      exact hNeZero hZero
  have hCneg_bdry_K' : C_neg ⊆ annBdryCarrier K' := by
    intro z hz
    have hz_b : z ∈ annBdryCarrier K' ∪ annBdryCarrier K₂ :=
      hBdryCar_union ▸ hBdry_surg_ends.symm ▸ Or.inr hz
    rcases hz_b with h1 | h2
    · exact h1
    · exact absurd (hBdrySubSurf K₂ h2) (Set.disjoint_left.mp hDisjCar_K'_K₂ (hCneg_in_K' hz))
  have hBdry_K'_eq : annBdryCarrier K' = C_pos ∪ C_neg :=
    Set.Subset.antisymm
      ((Set.subset_union_left.trans (le_of_eq hBdryCar_union.symm)).trans (le_of_eq hBdry_surg_ends))
      (Set.union_subset hCpos_bdry_K' hCneg_bdry_K')
  have hBdryNil_K₂ : annBdryEdges K₂ = [] := by
    cases hEq : annBdryEdges K₂ with
    | nil => rfl
    | cons e es =>
        exfalso
        have he_mem : e ∈ annBdryEdges K₂ := hEq ▸ List.mem_cons_self
        have he1_bdry2 : e.1 ∈ annBdryCarrier K₂ := ⟨e, he_mem, left_mem_segment ℝ e.1 e.2⟩
        have he1_ends : e.1 ∈ C_pos ∪ C_neg :=
          hBdry_surg_ends ▸ hBdryCar_union.symm ▸ Or.inr he1_bdry2
        have he1_K' : e.1 ∈ annSurfCarrier K' :=
          hBdrySubSurf K' (hBdry_K'_eq.symm ▸ he1_ends)
        exact Set.disjoint_left.mp hDisjCar_K'_K₂ he1_K' (hBdrySubSurf K₂ he1_bdry2)
  have hCol_surg_eq : {z : R3 | z ∈ annSurfCarrier K_surg ∧ ℓ₃ ≤ |h_tilde_inv z 0|} = Col :=
    hCol_ℓ3_surg.trans hCol_ℓ3_pre
  have hCol_sub_union : Col ⊆ annSurfCarrier K' ∪ annSurfCarrier K₂ := by
    rw [← hCar_union, ← hCol_surg_eq]
    exact fun _ hz => hz.1
  have hCol_in_K' : Col ⊆ annSurfCarrier K' :=
    hCol_absorb (annSurfCarrier K') (annSurfCarrier K₂) hClosed_K' hClosed_K₂ hDisjCar_K'_K₂
      (hBdry_K'_eq ▸ hBdrySubSurf K') hCol_sub_union
  have hColSurf_K' : IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r K' := by
    refine ⟨hNe_K', hOri_K', hPre_K', hSub_K'_Tube, hEnds_union.trans hBdry_K'_eq.symm |>.symm, ?_⟩
    refine ⟨(4 / 16 : ℝ) * δ_col, by linarith, by dsimp [c₁, c_a] at hδ_col_le ⊢; linarith, ?_⟩
    change {z : R3 | z ∈ annSurfCarrier K' ∧ ℓ₃ ≤ |h_tilde_inv z 0|} = Col
    ext z
    constructor
    · rintro ⟨hzK', hz_ge⟩
      rw [← hCol_surg_eq]
      exact ⟨hCar_union.symm ▸ Or.inl hzK', hz_ge⟩
    · intro hzCol
      have hz_surg : z ∈ {w : R3 | w ∈ annSurfCarrier K_surg ∧ ℓ₃ ≤ |h_tilde_inv w 0|} :=
        hCol_surg_eq.symm ▸ hzCol
      exact ⟨hCol_in_K' hzCol, hz_surg.2⟩
  by_cases hK₂_empty : K₂ = []
  · left
    have hCar_eq : annSurfCarrier K_surg = annSurfCarrier K' := by
      rw [hCar_union, hK₂_empty]
      have hEmp : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEmp, Set.union_empty]
    have hNe_surg : K_surg ≠ [] := by
      intro hNil
      rw [hNil, hK₂_empty, List.append_nil] at hPerm_surg
      exact hNe_K' hPerm_surg.symm.eq_nil
    refine ⟨hNe_surg, hOri_surg, hCar_eq ▸ hPre_K', hSurg_sub_Tube,
      hBdry_surg_eq.trans hCol_pre.2.2.2.2.1, ?_⟩
    obtain ⟨δ_c, hδc_pos, hδc_le, hδc_eq⟩ := hColSurf_K'.2.2.2.2.2
    exact ⟨δ_c, hδc_pos, hδc_le, hCar_eq.symm ▸ hδc_eq⟩
  · right
    have hInsMid : ∀ {α : Type} (l₁ l₂ : List α) (a : α),
        List.Perm (a :: (l₁ ++ l₂)) (l₁ ++ a :: l₂) := by
      intro α l₁ l₂ a
      induction l₁ with
      | nil => exact List.Perm.refl _
      | cons b bs ih => exact (List.Perm.swap b a (bs ++ l₂)).trans (ih.cons b)
    have hFilterSplitPerm : ∀ (L : List AnnTri3) (q : AnnTri3 → Bool),
        List.Perm L (L.filter q ++ L.filter (fun t => !q t)) := by
      intro L q
      induction L with
      | nil => exact List.Perm.refl []
      | cons a as ih =>
          simp only [List.filter]
          cases hq : q a
          · simp only [Bool.not_false]; exact (ih.cons a).trans (hInsMid _ _ a)
          · simp only [Bool.not_true, List.cons_append]; exact ih.cons a
    have hCl_rem_only : IsClosed (annSurfCarrier K_rem) :=
      (hSplitComp.1 K_rem K_rem [] hOri_rem (by simp) (by simp [annSurfVerts])).2.2.2.1
    have hCapDichot : ∀ (M₁ M₂ D_cap : List AnnTri3),
        List.Perm K_surg (M₁ ++ M₂) →
        (∀ v ∈ annSurfVerts M₁, v ∉ annSurfVerts M₂) →
        D_cap ≠ [] →
        IsPreconnected (annSurfCarrier D_cap) →
        (∀ t ∈ D_cap, t ∈ K_surg) →
        (annSurfCarrier D_cap ⊆ annSurfCarrier M₁ ∧ ∀ t ∈ D_cap, t ∈ M₁) ∨
        (annSurfCarrier D_cap ⊆ annSurfCarrier M₂ ∧ ∀ t ∈ D_cap, t ∈ M₂) := by
      intro M₁ M₂ D_cap hPM hDVM hNeCap hPreCap hSubCap
      obtain ⟨_, _, hDisjM, hClM1, hClM2, hCarM, _, _, _⟩ :=
        hSplitComp.1 K_surg M₁ M₂ hOri_surg hPM hDVM
      have hCapSubM : annSurfCarrier D_cap ⊆ annSurfCarrier M₁ ∪ annSurfCarrier M₂ := by
        rw [← hCarM]
        rintro y ⟨t, ht, hyt⟩
        exact ⟨t, hSubCap t ht, hyt⟩
      obtain ⟨t_c, ht_c⟩ := List.exists_mem_of_ne_nil D_cap hNeCap
      rcases List.mem_append.mp (hPM.mem_iff.mp (hSubCap t_c ht_c)) with htc1 | htc2
      · left
        have hSubCar1 : annSurfCarrier D_cap ⊆ annSurfCarrier M₁ :=
          hPreconnSubLeft hPreCap hClM1 hClM2 hDisjM hCapSubM
            ⟨t_c.1, ⟨t_c, ht_c, hTriPt1Mem t_c⟩, ⟨t_c, htc1, hTriPt1Mem t_c⟩⟩
        refine ⟨hSubCar1, fun t ht => ?_⟩
        rcases List.mem_append.mp (hPM.mem_iff.mp (hSubCap t ht)) with ht1 | ht2
        · exact ht1
        · exfalso
          exact Set.disjoint_left.mp hDisjM (hSubCar1 ⟨t, ht, hTriPt1Mem t⟩) ⟨t, ht2, hTriPt1Mem t⟩
      · right
        have hSubCar2 : annSurfCarrier D_cap ⊆ annSurfCarrier M₂ :=
          hPreconnSubLeft hPreCap hClM2 hClM1 hDisjM.symm
            (hCapSubM.trans (Set.union_comm _ _).subset)
            ⟨t_c.1, ⟨t_c, ht_c, hTriPt1Mem t_c⟩, ⟨t_c, htc2, hTriPt1Mem t_c⟩⟩
        refine ⟨hSubCar2, fun t ht => ?_⟩
        rcases List.mem_append.mp (hPM.mem_iff.mp (hSubCap t ht)) with ht1 | ht2
        · exfalso
          exact Set.disjoint_left.mp hDisjM ⟨t, ht1, hTriPt1Mem t⟩ (hSubCar2 ⟨t, ht, hTriPt1Mem t⟩)
        · exact ht2
    have hDpos_in_surg : ∀ t ∈ D_pos, t ∈ K_surg :=
      fun t ht => List.mem_append_left _ (List.mem_append_right _ ht)
    have hDneg_in_surg : ∀ t ∈ D_neg, t ∈ K_surg :=
      fun t ht => List.mem_append_right _ ht
    have hNonemptyPieceHasCap : ∀ (M₁ M₂ : List AnnTri3),
        List.Perm K_surg (M₁ ++ M₂) →
        (∀ v ∈ annSurfVerts M₁, v ∉ annSurfVerts M₂) →
        M₁ ≠ [] →
        (∀ t ∈ D_pos, t ∈ M₁) ∨ (∀ t ∈ D_neg, t ∈ M₁) := by
      intro M₁ M₂ hPM hDVM hNeM1
      rcases hCapDichot M₁ M₂ D_pos hPM hDVM hNe_Dpos hPre_Dpos hDpos_in_surg with
        ⟨_, hPos1⟩ | ⟨hPosCar2, hPos2⟩
      · exact Or.inl hPos1
      · rcases hCapDichot M₁ M₂ D_neg hPM hDVM hNe_Dneg hPre_Dneg hDneg_in_surg with
          ⟨_, hNeg1⟩ | ⟨hNegCar2, hNeg2⟩
        · exact Or.inr hNeg1
        · exfalso
          obtain ⟨_, _, hDisjM, hClM1, hClM2, hCarM, _, _, _⟩ :=
            hSplitComp.1 K_surg M₁ M₂ hOri_surg hPM hDVM
          have hM1_in_rem : ∀ t ∈ M₁, t ∈ K_rem := by
            intro t ht1
            have hts : t ∈ (K_rem ++ D_pos) ++ D_neg :=
              hPM.mem_iff.mpr (List.mem_append_left _ ht1)
            rcases List.mem_append.mp hts with h_rp | h_n
            · rcases List.mem_append.mp h_rp with h_r | h_p
              · exact h_r
              · exfalso
                exact hDVM t.1 ((hMemVerts M₁ t.1).mpr ⟨t, ht1, Or.inl rfl⟩)
                  ((hMemVerts M₂ t.1).mpr ⟨t, hPos2 t h_p, Or.inl rfl⟩)
            · exfalso
              exact hDVM t.1 ((hMemVerts M₁ t.1).mpr ⟨t, ht1, Or.inl rfl⟩)
                ((hMemVerts M₂ t.1).mpr ⟨t, hNeg2 t h_n, Or.inl rfl⟩)
          let C : Set R3 := annSurfCarrier M₁
          obtain ⟨t₁, ht₁⟩ := List.exists_mem_of_ne_nil M₁ hNeM1
          have hC_ne : C.Nonempty := ⟨t₁.1, t₁, ht₁, hTriPt1Mem t₁⟩
          have hC_sub_rem : C ⊆ annSurfCarrier K_rem :=
            fun _ ⟨t, ht, hyt⟩ => ⟨t, hM1_in_rem t ht, hyt⟩
          have hDiff_eq : annSurfCarrier K_rem \ C = annSurfCarrier K_rem ∩ annSurfCarrier M₂ := by
            ext y
            constructor
            · rintro ⟨hy_rem, hny_M1⟩
              have hy_surg : y ∈ annSurfCarrier K_surg := by
                rcases hy_rem with ⟨t, ht, hyt⟩
                exact ⟨t, List.mem_append_left _ (List.mem_append_left _ ht), hyt⟩
              exact ⟨hy_rem, (hCarM ▸ hy_surg).resolve_left hny_M1⟩
            · rintro ⟨hy_rem, hy_M2⟩
              exact ⟨hy_rem, fun hy_M1 => Set.disjoint_left.mp hDisjM hy_M1 hy_M2⟩
          have hCl_diff : IsClosed (annSurfCarrier K_rem \ C) := by
            rw [hDiff_eq]
            exact hCl_rem_only.inter hClM2
          obtain ⟨w, hwC, hwCaps⟩ := hClopen_rem_caps C hC_ne hC_sub_rem hClM1 hCl_diff
          have hwM2 : w ∈ annSurfCarrier M₂ := by
            rcases hwCaps with hwP | hwN
            · exact hPosCar2 (hBdrySubSurf D_pos hwP)
            · exact hNegCar2 (hBdrySubSurf D_neg hwN)
          exact Set.disjoint_left.mp hDisjM hwC hwM2
    obtain ⟨t₂_0, ht₂_0⟩ := List.exists_mem_of_ne_nil K₂ hK₂_empty
    have ht₂_vert : t₂_0.1 ∈ annSurfVerts K₂ :=
      (hMemVerts K₂ t₂_0.1).mpr ⟨t₂_0, ht₂_0, Or.inl rfl⟩
    obtain ⟨M₂, R₂, hPerm_K₂_MR, hNe_M₂, _, hDisjV_M₂_R₂, hSkel_M₂, _⟩ :=
      hSplitComp.2.1 K₂ t₂_0.1 hOri_K₂ ht₂_vert
    have hVertsSubPerm : ∀ {A B C : List AnnTri3}, List.Perm A (B ++ C) →
        (∀ v ∈ annSurfVerts B, v ∈ annSurfVerts A) ∧
        (∀ v ∈ annSurfVerts C, v ∈ annSurfVerts A) := by
      intro A B C hP
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rcases (hMemVerts B v).mp hv with ⟨t, ht, htv⟩
        exact (hMemVerts A v).mpr ⟨t, hP.mem_iff.mpr (List.mem_append_left _ ht), htv⟩
      · rcases (hMemVerts C v).mp hv with ⟨t, ht, htv⟩
        exact (hMemVerts A v).mpr ⟨t, hP.mem_iff.mpr (List.mem_append_right _ ht), htv⟩
    have hR₂_nil : R₂ = [] := by
      by_contra hR₂_ne
      obtain ⟨hVM2_K2, hVR2_K2⟩ := hVertsSubPerm hPerm_K₂_MR
      have hPerm_M_KR : List.Perm K_surg (M₂ ++ (K' ++ R₂)) := by
        have p1 : List.Perm K_surg (K' ++ (M₂ ++ R₂)) :=
          hPerm_surg.trans (hPerm_K₂_MR.append_left K')
        rw [← List.append_assoc] at p1
        have p2 : List.Perm K_surg ((M₂ ++ K') ++ R₂) :=
          p1.trans (List.perm_append_comm.append_right R₂)
        rwa [List.append_assoc] at p2
      have hPerm_R_KM : List.Perm K_surg (R₂ ++ (K' ++ M₂)) := by
        have p1 : List.Perm K_surg (K' ++ (R₂ ++ M₂)) :=
          (hPerm_surg.trans (hPerm_K₂_MR.append_left K')).trans
            (List.perm_append_comm.append_left K')
        rw [← List.append_assoc] at p1
        have p2 : List.Perm K_surg ((R₂ ++ K') ++ M₂) :=
          p1.trans (List.perm_append_comm.append_right M₂)
        rwa [List.append_assoc] at p2
      have hDV_M : ∀ v ∈ annSurfVerts M₂, v ∉ annSurfVerts (K' ++ R₂) := by
        intro v hvM hvKR
        rcases (hMemVerts (K' ++ R₂) v).mp hvKR with ⟨t, htKR, htv⟩
        rcases List.mem_append.mp htKR with htK | htR
        · exact hDisjV_K'_K₂ v ((hMemVerts K' v).mpr ⟨t, htK, htv⟩) (hVM2_K2 v hvM)
        · exact hDisjV_M₂_R₂ v hvM ((hMemVerts R₂ v).mpr ⟨t, htR, htv⟩)
      have hDV_R : ∀ v ∈ annSurfVerts R₂, v ∉ annSurfVerts (K' ++ M₂) := by
        intro v hvR hvKM
        rcases (hMemVerts (K' ++ M₂) v).mp hvKM with ⟨t, htKM, htv⟩
        rcases List.mem_append.mp htKM with htK | htM
        · exact hDisjV_K'_K₂ v ((hMemVerts K' v).mpr ⟨t, htK, htv⟩) (hVR2_K2 v hvR)
        · exact hDisjV_M₂_R₂ v ((hMemVerts M₂ v).mpr ⟨t, htM, htv⟩) hvR
      have hC1 := hNonemptyPieceHasCap K' K₂ hPerm_surg hDisjV_K'_K₂ hNe_K'
      have hC2 := hNonemptyPieceHasCap M₂ (K' ++ R₂) hPerm_M_KR hDV_M hNe_M₂
      have hC3 := hNonemptyPieceHasCap R₂ (K' ++ M₂) hPerm_R_KM hDV_R hR₂_ne
      obtain ⟨tp, htp⟩ := List.exists_mem_of_ne_nil D_pos hNe_Dpos
      obtain ⟨tn, htn⟩ := List.exists_mem_of_ne_nil D_neg hNe_Dneg
      have hNoKM : ∀ t : AnnTri3, t ∈ K' → t ∈ M₂ → False := fun t h1 h2 =>
        hDisjV_K'_K₂ t.1 ((hMemVerts K' t.1).mpr ⟨t, h1, Or.inl rfl⟩)
          (hVM2_K2 t.1 ((hMemVerts M₂ t.1).mpr ⟨t, h2, Or.inl rfl⟩))
      have hNoKR : ∀ t : AnnTri3, t ∈ K' → t ∈ R₂ → False := fun t h1 h2 =>
        hDisjV_K'_K₂ t.1 ((hMemVerts K' t.1).mpr ⟨t, h1, Or.inl rfl⟩)
          (hVR2_K2 t.1 ((hMemVerts R₂ t.1).mpr ⟨t, h2, Or.inl rfl⟩))
      have hNoMR : ∀ t : AnnTri3, t ∈ M₂ → t ∈ R₂ → False := fun t h1 h2 =>
        hDisjV_M₂_R₂ t.1 ((hMemVerts M₂ t.1).mpr ⟨t, h1, Or.inl rfl⟩)
          ((hMemVerts R₂ t.1).mpr ⟨t, h2, Or.inl rfl⟩)
      rcases hC1 with hp1 | hn1 <;> rcases hC2 with hp2 | hn2 <;> rcases hC3 with hp3 | hn3
      · exact hNoKM tp (hp1 tp htp) (hp2 tp htp)
      · exact hNoKM tp (hp1 tp htp) (hp2 tp htp)
      · exact hNoKR tp (hp1 tp htp) (hp3 tp htp)
      · exact hNoMR tn (hn2 tn htn) (hn3 tn htn)
      · exact hNoMR tp (hp2 tp htp) (hp3 tp htp)
      · exact hNoKR tn (hn1 tn htn) (hn3 tn htn)
      · exact hNoKM tn (hn1 tn htn) (hn2 tn htn)
      · exact hNoKM tn (hn1 tn htn) (hn2 tn htn)
    rw [hR₂_nil, List.append_nil] at hPerm_K₂_MR
    have hSkel_K₂ : ∀ u ∈ annSurfVerts K₂, ∀ w ∈ annSurfVerts K₂,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K₂ ∨ (y, x) ∈ annDirEdges K₂) u w := by
      have hPermDirK₂ : (annDirEdges K₂).Perm (annDirEdges M₂) :=
        hPerm_K₂_MR.flatMap (fun _ _ => List.Perm.refl _)
      have hRelEq : (fun x y => (x, y) ∈ annDirEdges K₂ ∨ (y, x) ∈ annDirEdges K₂) =
          (fun x y => (x, y) ∈ annDirEdges M₂ ∨ (y, x) ∈ annDirEdges M₂) := by
        funext x y
        exact propext ⟨fun h => h.imp hPermDirK₂.mem_iff.mp hPermDirK₂.mem_iff.mp,
          fun h => h.imp hPermDirK₂.mem_iff.mpr hPermDirK₂.mem_iff.mpr⟩
      rw [hRelEq]
      intro u hu w hw
      have huM : u ∈ annSurfVerts M₂ := by
        rcases (hMemVerts K₂ u).mp hu with ⟨t, ht, htu⟩
        exact (hMemVerts M₂ u).mpr ⟨t, hPerm_K₂_MR.mem_iff.mp ht, htu⟩
      have hwM : w ∈ annSurfVerts M₂ := by
        rcases (hMemVerts K₂ w).mp hw with ⟨t, ht, htw⟩
        exact (hMemVerts M₂ w).mpr ⟨t, hPerm_K₂_MR.mem_iff.mp ht, htw⟩
      exact hSkel_M₂ u huM w hwM
    have hBuildD' : ∀ (D_cap D_other : List AnnTri3) (P_cap : List R3),
        List.Perm K_surg (K_rem ++ D_cap ++ D_other) →
        (annBdryEdges D_cap).Perm (compCycEdges P_cap) →
        (∀ t ∈ D_cap, t ∈ K₂) →
        (∀ t ∈ D_other, t ∈ K') →
        ∃ D' : List AnnTri3,
          IsOrientedTriSurf2 D' ∧
          (∀ t ∈ D', t ∈ K_rem) ∧
          annSurfCarrier D' ⊆ annSurfCarrier S ∧
          List.Perm K₂ (D' ++ D_cap) ∧
          (annBdryEdges D').Perm (compRevCycEdges P_cap) := by
      intro D_cap D_other P_cap hPermSurgCap hBdryCap hCapInK₂ hOtherInK'
      let _ : DecidableEq AnnTri3 := Classical.decEq AnnTri3
      let q_not_cap : AnnTri3 → Bool := fun t => @decide (t ∉ D_cap) (Classical.propDecidable _)
      let D' : List AnnTri3 := K₂.filter q_not_cap
      have hNodupRCO : ((K_rem ++ D_cap) ++ D_other).Nodup :=
        hPermSurgCap.nodup_iff.mp hOri_surg.1
      obtain ⟨hNodupRC, _, _⟩ := List.nodup_append.mp hNodupRCO
      obtain ⟨_, hNodupCap, hDisjRemCap⟩ := List.nodup_append.mp hNodupRC
      have hPermK₂_D' : List.Perm K₂ (D' ++ D_cap) := by
        have hp0 := hFilterSplitPerm K₂ q_not_cap
        have hCapEq : (K₂.filter (fun t => !q_not_cap t)).Perm D_cap := by
          rw [List.perm_ext_iff_of_nodup (hOri_K₂.1.filter _) hNodupCap]
          intro t
          rw [List.mem_filter]
          constructor
          · rintro ⟨_, hnq⟩
            by_contra hnc
            have hq_true : q_not_cap t = true := hDecTrue.mp hnc
            rw [hq_true] at hnq
            exact Bool.noConfusion hnq
          · intro htc
            refine ⟨hCapInK₂ t htc, ?_⟩
            dsimp only [q_not_cap]
            have hfalse : @decide (t ∉ D_cap) (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr htc)
            rw [hfalse]
            rfl
        exact hp0.trans (hCapEq.append_left D')
      have hD'_in_rem : ∀ t ∈ D', t ∈ K_rem := by
        intro t htD'
        obtain ⟨htK₂, hnq⟩ := List.mem_filter.mp htD'
        have ht_not_cap : t ∉ D_cap := hDecTrue.mpr hnq
        have hts : t ∈ (K_rem ++ D_cap) ++ D_other :=
          hPermSurgCap.mem_iff.mp (hPerm_surg.mem_iff.mpr (List.mem_append_right _ htK₂))
        rcases List.mem_append.mp hts with hrc | ho
        · rcases List.mem_append.mp hrc with hr | hc
          · exact hr
          · exact absurd hc ht_not_cap
        · exfalso
          exact hDisjV_K'_K₂ t.1 ((hMemVerts K' t.1).mpr ⟨t, hOtherInK' t ho, Or.inl rfl⟩)
            ((hMemVerts K₂ t.1).mpr ⟨t, htK₂, Or.inl rfl⟩)
      let q_in_K₂ : AnnTri3 → Bool := fun t => @decide (t ∈ K₂) (Classical.propDecidable _)
      let K_rem' : List AnnTri3 := K_rem.filter (fun t => !q_in_K₂ t)
      have hPerm_rem : List.Perm K_rem (D' ++ K_rem') := by
        have hp0 := hFilterSplitPerm K_rem q_in_K₂
        have hD'Eq : (K_rem.filter q_in_K₂).Perm D' := by
          rw [List.perm_ext_iff_of_nodup (hOri_rem.1.filter _) (hOri_K₂.1.filter _)]
          intro t
          rw [List.mem_filter, List.mem_filter]
          constructor
          · rintro ⟨htr, hq2⟩
            exact ⟨hDecTrue.mpr hq2, hDecTrue.mp (fun hc => hDisjRemCap t htr t hc rfl)⟩
          · rintro ⟨ht2, hnq⟩
            exact ⟨hD'_in_rem t (List.mem_filter.mpr ⟨ht2, hnq⟩), hDecTrue.mp ht2⟩
        exact hp0.trans (hD'Eq.append_right K_rem')
      have hRem'_in_K' : ∀ t ∈ K_rem', t ∈ K' := by
        intro t ht'
        obtain ⟨htr, hnq2⟩ := List.mem_filter.mp ht'
        have ht_not_K₂ : t ∉ K₂ := by
          intro ht2
          have hqt : q_in_K₂ t = true := hDecTrue.mp ht2
          rw [hqt] at hnq2
          exact Bool.noConfusion hnq2
        have hts : t ∈ K_surg := List.mem_append_left _ (List.mem_append_left _ htr)
        exact (List.mem_append.mp (hPerm_surg.mem_iff.mp hts)).resolve_right ht_not_K₂
      have hDV_D'_rem' : ∀ v ∈ annSurfVerts D', v ∉ annSurfVerts K_rem' := by
        intro v hvD' hvRem'
        rcases (hMemVerts D' v).mp hvD' with ⟨t₁, ht₁, htv₁⟩
        rcases (hMemVerts K_rem' v).mp hvRem' with ⟨t₂, ht₂, htv₂⟩
        exact hDisjV_K'_K₂ v ((hMemVerts K' v).mpr ⟨t₂, hRem'_in_K' t₂ ht₂, htv₂⟩)
          ((hMemVerts K₂ v).mpr ⟨t₁, (List.mem_filter.mp ht₁).1, htv₁⟩)
      obtain ⟨hOri_D', _, hDisjCar_D'_rem', hCl_D', hCl_rem', hCar_rem_eq, _, _, _⟩ :=
        hSplitComp.1 K_rem D' K_rem' hOri_rem hPerm_rem hDV_D'_rem'
      have hDiff_rem_eq : annSurfCarrier K_rem \ annSurfCarrier D' = annSurfCarrier K_rem' := by
        ext y
        rw [hCar_rem_eq]
        constructor
        · rintro ⟨hy1 | hy2, hny1⟩
          · exact absurd hy1 hny1
          · exact hy2
        · intro hy2
          exact ⟨Or.inr hy2, fun hy1 => Set.disjoint_left.mp hDisjCar_D'_rem' hy1 hy2⟩
      have hDisj_D'_bdryPre : Disjoint (annSurfCarrier D') (annBdryCarrier K_pre) := by
        rw [Set.disjoint_left]
        rintro y ⟨t, htD', hyt⟩ hyBPre
        have hyK₂ : y ∈ annSurfCarrier K₂ := ⟨t, (List.mem_filter.mp htD').1, hyt⟩
        have hyK' : y ∈ annSurfCarrier K' :=
          hBdrySubSurf K' (hBdry_K'_eq.symm ▸ hBdry_surg_ends ▸ hBdry_surg_eq.symm ▸ hyBPre)
        exact Set.disjoint_left.mp hDisjCar_K'_K₂ hyK' hyK₂
      have hCar_D'_S : annSurfCarrier D' ⊆ annSurfCarrier S :=
        hClopen_rem_S (annSurfCarrier D')
          (fun _ ⟨t, ht, hyt⟩ => ⟨t, hD'_in_rem t ht, hyt⟩)
          hCl_D' (hDiff_rem_eq ▸ hCl_rem') hDisj_D'_bdryPre
      have hBdry_D'_rev : (annBdryEdges D').Perm (compRevCycEdges P_cap) := by
        have hp1 := hSplitComp.2.2 K₂ D' D_cap hOri_K₂ hBdryNil_K₂ hPermK₂_D'
        exact hp1.trans (hBdryCap.map fun e => (e.2, e.1))
      exact ⟨D', hOri_D', hD'_in_rem, hCar_D'_S, hPermK₂_D', hBdry_D'_rev⟩
    have hDV_K₂_K' : ∀ v ∈ annSurfVerts K₂, v ∉ annSurfVerts K' :=
      fun v hv2 hv1 => hDisjV_K'_K₂ v hv1 hv2
    have hPerm_K₂_K' : List.Perm K_surg (K₂ ++ K') :=
      hPerm_surg.trans List.perm_append_comm
    have hC_K' := hNonemptyPieceHasCap K' K₂ hPerm_surg hDisjV_K'_K₂ hNe_K'
    have hC_K₂ := hNonemptyPieceHasCap K₂ K' hPerm_K₂_K' hDV_K₂_K' hK₂_empty
    obtain ⟨tp, htp⟩ := List.exists_mem_of_ne_nil D_pos hNe_Dpos
    obtain ⟨tn, htn⟩ := List.exists_mem_of_ne_nil D_neg hNe_Dneg
    have hNoKK₂ : ∀ t : AnnTri3, t ∈ K' → t ∈ K₂ → False := fun t h1 h2 =>
      hDisjV_K'_K₂ t.1 ((hMemVerts K' t.1).mpr ⟨t, h1, Or.inl rfl⟩)
        ((hMemVerts K₂ t.1).mpr ⟨t, h2, Or.inl rfl⟩)
    rcases hC_K' with hpK' | hnK' <;> rcases hC_K₂ with hpK₂ | hnK₂
    · exact False.elim (hNoKK₂ tp (hpK' tp htp) (hpK₂ tp htp))
    · have hPermSwapCaps : List.Perm K_surg (K_rem ++ D_neg ++ D_pos) := by
        dsimp only [K_surg]
        rw [List.append_assoc, List.append_assoc]
        exact List.perm_append_comm.append_left K_rem
      obtain ⟨D', hOri_D', hD'_rem, hCar_D'_S, hPermK₂_D', hBdry_D'⟩ :=
        hBuildD' D_neg D_pos P_neg hPermSwapCaps hBdry_Dneg hnK₂ hpK'
      exact ⟨K', K₂, D', hColSurf_K', hChi_sum, hK₂_empty, hOri_K₂, hBdryNil_K₂,
        hSkel_K₂, hOri_D', hD'_rem, hCar_D'_S, Or.inr ⟨hPermK₂_D', hBdry_D'⟩⟩
    · obtain ⟨D', hOri_D', hD'_rem, hCar_D'_S, hPermK₂_D', hBdry_D'⟩ :=
        hBuildD' D_pos D_neg P_pos (List.Perm.refl _) hBdry_Dpos hpK₂ hnK'
      exact ⟨K', K₂, D', hColSurf_K', hChi_sum, hK₂_empty, hOri_K₂, hBdryNil_K₂,
        hSkel_K₂, hOri_D', hD'_rem, hCar_D'_S, Or.inl ⟨hPermK₂_D', hBdry_D'⟩⟩
    · exact False.elim (hNoKK₂ tn (hnK' tn htn) (hnK₂ tn htn))


theorem closed_split_component_nonneg_neg_two_chi (hCohom : ∀ (nV : ℕ) (tris : List (CombTri nV)),
      IsClosedOriSurf2 nV tris →
      LinearMap.range (combD0 nV tris) ≤ LinearMap.ker (combD1 nV tris) ∧
      2 * ((Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) : ℤ) -
           (Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) : ℤ)) =
        (tris.length : ℤ) - 2 * (nV : ℤ) + 4 ∧
      (∀ α : ↥(combUndirEdges nV tris) → ℚ,
        α ∈ LinearMap.range (combD0 nV tris) ↔
          ∀ z ∈ LinearMap.ker (combPartial1 nV tris),
            ∑ e : ↥(combUndirEdges nV tris), α e * z e = 0))
    (hEvenBetti : ∀ (nV : ℕ) (tris : List (CombTri nV)),
      IsClosedOriSurf2 nV tris →
      LinearMap.range (combD0 nV tris) ≤ LinearMap.ker (combD1 nV tris) →
      (∀ α : ↥(combUndirEdges nV tris) → ℚ,
        α ∈ LinearMap.range (combD0 nV tris) ↔
          ∀ z ∈ LinearMap.ker (combPartial1 nV tris),
            ∑ e : ↥(combUndirEdges nV tris), α e * z e = 0) →
      ∃ g : ℕ,
        Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) =
          Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) + 2 * g)
    (hDiskParam : CombDisk2SquareParamProp)
    (S : Set R3) (K₂ D' D_cap : List AnnTri3) (P_cap : List R3)
    (hNe_K₂ : K₂ ≠ [])
    (hOri_K₂ : IsOrientedTriSurf2 K₂)
    (hClosed_K₂ : annBdryEdges K₂ = [])
    (hConn_K₂ : ∀ u ∈ annSurfVerts K₂, ∀ w ∈ annSurfVerts K₂,
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ annDirEdges K₂ ∨ (y, x) ∈ annDirEdges K₂) u w)
    (hOri_D' : IsOrientedTriSurf2 D')
    (hOri_Dcap : IsOrientedTriSurf2 D_cap)
    (hChi_Dcap : annNegTwoChi D_cap = -2)
    (hLen_P : 3 ≤ P_cap.length)
    (hNodup_P : P_cap.Nodup)
    (hBdry_Dcap : (annBdryEdges D_cap).Perm (compCycEdges P_cap))
    (hBdry_D' : (annBdryEdges D').Perm (compRevCycEdges P_cap))
    (hPerm_K₂ : List.Perm K₂ (D' ++ D_cap))
    (hInter_verts : ∀ v ∈ annSurfVerts D_cap, v ∈ annSurfVerts D' ↔ v ∈ P_cap)
    (hSub_S : annSurfCarrier D' ⊆ S)
    (hEss_P : ¬ IsNullhomotopicLoopIn S (compPolyLoop P_cap)) :
    0 ≤ annNegTwoChi K₂ :=
by
  obtain ⟨g, hg⟩ : ∃ g : ℕ, annNegTwoChi K₂ = 4 * (g : ℤ) - 4 := by
    clear hDiskParam S D' D_cap P_cap hOri_D' hOri_Dcap hChi_Dcap hLen_P hNodup_P
      hBdry_Dcap hBdry_D' hPerm_K₂ hInter_verts hSub_S hEss_P
    let _ : DecidableEq R3 := Classical.decEq R3
    let V₂ : List R3 := annSurfVerts K₂
    let nV : ℕ := V₂.length
    have hMem_verts : ∀ (K : List AnnTri3) (x : R3),
        x ∈ annSurfVerts K ↔ ∃ t ∈ K, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
      intro K x
      dsimp only [annSurfVerts]
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hTri_verts_K₂ : ∀ t ∈ K₂, t.1 ∈ V₂ ∧ t.2.1 ∈ V₂ ∧ t.2.2 ∈ V₂ := by
      intro t ht
      exact ⟨(hMem_verts K₂ t.1).mpr ⟨t, ht, Or.inl rfl⟩,
        (hMem_verts K₂ t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
        (hMem_verts K₂ t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    have hnV_pos : 0 < nV := by
      cases hK : K₂ with
      | nil => exact absurd hK hNe_K₂
      | cons t₀ ts =>
        have ht₀ : t₀.1 ∈ V₂ := (hTri_verts_K₂ t₀ (by simp [hK])).1
        exact List.length_pos_of_mem ht₀
    have hV₂_nodup : V₂.Nodup := by
      dsimp only [V₂, annSurfVerts]
      exact @List.nodup_dedup R3 (Classical.decEq R3) (K₂.flatMap fun t => [t.1, t.2.1, t.2.2])
    let valV : Fin nV → R3 := fun i => V₂[i.val]'i.isLt
    have hInj_valV : Function.Injective valV := by
      intro i j hij
      exact Fin.ext ((hV₂_nodup.getElem_inj_iff).mp hij)
    let idxV : R3 → Fin nV := fun x =>
      if h : V₂.idxOf x < nV then ⟨V₂.idxOf x, h⟩ else ⟨0, hnV_pos⟩
    have h_val_idx : ∀ x ∈ V₂, valV (idxV x) = x := by
      intro x hx
      have hlt : V₂.idxOf x < nV := List.idxOf_lt_length_iff.mpr hx
      dsimp only [idxV, valV]
      rw [dif_pos hlt]
      exact List.getElem_idxOf hlt
    have h_idx_val : ∀ i : Fin nV, idxV (valV i) = i := by
      intro i
      apply hInj_valV
      exact h_val_idx (valV i) (List.getElem_mem i.isLt)
    let tris_K2 : List (CombTri nV) :=
      K₂.map fun t => (idxV t.1, idxV t.2.1, idxV t.2.2)
    have hK₂_map : K₂ = tris_K2.map fun τ => (valV τ.1, valV τ.2.1, valV τ.2.2) := by
      apply List.ext_getElem
      · simp [tris_K2]
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3⟩ := hTri_verts_K₂ K₂[k] (List.getElem_mem hk1)
        rcases htk : K₂[k] with ⟨a, b, c⟩
        rw [htk] at h1 h2 h3
        simp only [tris_K2, List.getElem_map, htk]
        rw [h_val_idx a h1, h_val_idx b h2, h_val_idx c h3]
    have hTri_dist_K₂ : ∀ t ∈ K₂, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      have hnc := hOri_K₂.2.2.1 t ht
      refine ⟨?_, ?_, ?_⟩
      · intro hEq; apply hnc; rw [hEq, Set.insert_eq_of_mem (by simp)]
        exact collinear_pair ℝ t.2.1 t.2.2
      · intro hEq; apply hnc
        have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
          ext z; simp [hEq]
        rw [hSet]; exact collinear_pair ℝ t.1 t.2.2
      · intro hEq; apply hnc
        have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
          ext z; simp [← hEq]; tauto
        rw [hSet]; exact collinear_pair ℝ t.1 t.2.1
    have hDirEdges_map :
        annDirEdges K₂ = (combDirEdges tris_K2).map (Prod.map valV valV) := by
      conv_lhs => rw [hK₂_map]
      dsimp only [annDirEdges, combDirEdges]
      rw [List.flatMap_map, List.map_flatMap]
      rfl
    have hClosed_rev : ∀ x y : R3, (x, y) ∈ annDirEdges K₂ → (y, x) ∈ annDirEdges K₂ := by
      intro x y hxy
      have hnil := List.filter_eq_nil_iff.mp hClosed_K₂ (x, y) hxy
      by_contra hnyx
      exact hnil (@decide_eq_true _ (Classical.propDecidable _) hnyx)
    have hLink_map : ∀ v : Fin nV,
        annLinkArrows K₂ (valV v) = (combLinkArrows tris_K2 v).map (Prod.map valV valV) := by
      intro v
      conv_lhs => rw [hK₂_map]
      dsimp only [annLinkArrows, combLinkArrows]
      rw [List.filterMap_map]
      dsimp only [Function.comp_def]
      induction tris_K2 with
      | nil => rfl
      | cons τ τs ih =>
        rcases τ with ⟨a, b, c⟩
        simp only [List.filterMap_cons]
        have h1 : @decide (valV v = valV a) (Classical.propDecidable _) = decide (v = a) := by
          simp [hInj_valV.eq_iff]
        have h2 : @decide (valV v = valV b) (Classical.propDecidable _) = decide (v = b) := by
          simp [hInj_valV.eq_iff]
        have h3 : @decide (valV v = valV c) (Classical.propDecidable _) = decide (v = c) := by
          simp [hInj_valV.eq_iff]
        rw [h1, h2, h3]
        by_cases hv1 : v = a
        · have hd1 : decide (v = a) = true := decide_eq_true hv1
          rw [hd1, if_pos rfl, if_pos hv1]
          simp only [List.map_cons, Prod.map_apply, ih]
        · have hd1 : decide (v = a) = false := decide_eq_false hv1
          rw [hd1, if_neg Bool.false_ne_true, if_neg hv1]
          by_cases hv2 : v = b
          · have hd2 : decide (v = b) = true := decide_eq_true hv2
            rw [hd2, if_pos rfl, if_pos hv2]
            simp only [List.map_cons, Prod.map_apply, ih]
          · have hd2 : decide (v = b) = false := decide_eq_false hv2
            rw [hd2, if_neg Bool.false_ne_true, if_neg hv2]
            by_cases hv3 : v = c
            · have hd3 : decide (v = c) = true := decide_eq_true hv3
              rw [hd3, if_pos rfl, if_pos hv3]
              simp only [List.map_cons, Prod.map_apply, ih]
            · have hd3 : decide (v = c) = false := decide_eq_false hv3
              rw [hd3, if_neg Bool.false_ne_true, if_neg hv3]
              exact ih
    have hArrow_to_dir : ∀ (x : R3) (p : R3 × R3),
        p ∈ annLinkArrows K₂ x → (x, p.1) ∈ annDirEdges K₂ := by
      intro x p hp
      dsimp only [annLinkArrows] at hp
      rw [List.mem_filterMap] at hp
      rcases hp with ⟨t, ht, hopt⟩
      dsimp only [annDirEdges]
      rw [List.mem_flatMap]
      refine ⟨t, ht, ?_⟩
      by_cases h1 : @decide (x = t.1) (Classical.propDecidable _) = true
      · rw [if_pos h1] at hopt
        injection hopt with hp_eq; subst hp_eq
        have hx : x = t.1 := @of_decide_eq_true _ (Classical.propDecidable _) h1
        simp [hx]
      · rw [if_neg h1] at hopt
        by_cases h2 : @decide (x = t.2.1) (Classical.propDecidable _) = true
        · rw [if_pos h2] at hopt
          injection hopt with hp_eq; subst hp_eq
          have hx : x = t.2.1 := @of_decide_eq_true _ (Classical.propDecidable _) h2
          simp [hx]
        · rw [if_neg h2] at hopt
          by_cases h3 : @decide (x = t.2.2) (Classical.propDecidable _) = true
          · rw [if_pos h3] at hopt
            injection hopt with hp_eq; subst hp_eq
            have hx : x = t.2.2 := @of_decide_eq_true _ (Classical.propDecidable _) h3
            simp [hx]
          · rw [if_neg h3] at hopt; simp at hopt
    have hDir_to_inArrow : ∀ a x : R3,
        (a, x) ∈ annDirEdges K₂ → ∃ w : R3, (w, a) ∈ annLinkArrows K₂ x := by
      intro a x hax
      dsimp only [annDirEdges] at hax
      rw [List.mem_flatMap] at hax
      rcases hax with ⟨t, ht, hmem⟩
      obtain ⟨hd12, hd23, hd31⟩ := hTri_dist_K₂ t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨ha, hx⟩ | ⟨ha, hx⟩ | ⟨ha, hx⟩
      · refine ⟨t.2.2, ?_⟩
        dsimp only [annLinkArrows]; rw [List.mem_filterMap]; refine ⟨t, ht, ?_⟩
        have hn1 : ¬ (x = t.1) := by rw [hx]; exact hd12.symm
        have hy2 : x = t.2.1 := hx
        rw [if_neg (@decide_eq_false _ (Classical.propDecidable _) hn1 ▸ Bool.false_ne_true),
            if_pos (@decide_eq_true _ (Classical.propDecidable _) hy2)]
        simp [ha]
      · refine ⟨t.1, ?_⟩
        dsimp only [annLinkArrows]; rw [List.mem_filterMap]; refine ⟨t, ht, ?_⟩
        have hn1 : ¬ (x = t.1) := by rw [hx]; exact hd31
        have hn2 : ¬ (x = t.2.1) := by rw [hx]; exact hd23.symm
        have hy3 : x = t.2.2 := hx
        rw [if_neg (@decide_eq_false _ (Classical.propDecidable _) hn1 ▸ Bool.false_ne_true),
            if_neg (@decide_eq_false _ (Classical.propDecidable _) hn2 ▸ Bool.false_ne_true),
            if_pos (@decide_eq_true _ (Classical.propDecidable _) hy3)]
        simp [ha]
      · refine ⟨t.2.1, ?_⟩
        dsimp only [annLinkArrows]; rw [List.mem_filterMap]; refine ⟨t, ht, ?_⟩
        have hy1 : x = t.1 := hx
        rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) hy1)]
        simp [ha]
    have hClosedSurf : IsClosedOriSurf2 nV tris_K2 := by
      refine ⟨hnV_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hnil
        rw [hnil] at hK₂_map
        exact hNe_K₂ hK₂_map
      · have hnd := hOri_K₂.1
        rw [hK₂_map] at hnd
        exact List.Nodup.of_map _ hnd
      · intro τ hτ
        have ht_mem : (valV τ.1, valV τ.2.1, valV τ.2.2) ∈ K₂ := by
          rw [hK₂_map]; exact List.mem_map_of_mem hτ
        obtain ⟨hd1, hd2, hd3⟩ := hTri_dist_K₂ _ ht_mem
        exact ⟨fun h => hd1 (congrArg valV h), fun h => hd2 (congrArg valV h),
          fun h => hd3 (congrArg valV h)⟩
      · have hnd := hOri_K₂.2.1
        rw [hDirEdges_map] at hnd
        exact List.Nodup.of_map _ hnd
      · intro e he
        have hmem : (valV e.1, valV e.2) ∈ annDirEdges K₂ := by
          rw [hDirEdges_map]
          exact List.mem_map.mpr ⟨e, he, rfl⟩
        have hrev := hClosed_rev (valV e.1) (valV e.2) hmem
        rw [hDirEdges_map, List.mem_map] at hrev
        rcases hrev with ⟨e', he', hEq⟩
        have h1 : e'.1 = e.2 := hInj_valV (Prod.mk.inj hEq).1
        have h2 : e'.2 = e.1 := hInj_valV (Prod.mk.inj hEq).2
        rcases e' with ⟨a, b⟩
        dsimp only at h1 h2
        rwa [← h1, ← h2]
      · intro v
        have hv_mem : valV v ∈ V₂ := List.getElem_mem v.isLt
        obtain ⟨us', hus'_nodup, hv_notin, hFan⟩ := hOri_K₂.2.2.2.2 (valV v) hv_mem
        rcases hFan with ⟨h3_len, hPerm_cyc⟩ | ⟨h2_len, hPerm_lin⟩
        · have hus'_in_V₂ : ∀ u ∈ us', u ∈ V₂ := by
            intro u hu
            rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
            have hk_pos : 0 < us'.length := Nat.zero_lt_of_lt hk
            have hmem_map : (us'[k], us'[(k + 1) % us'.length]'(Nat.mod_lt _ hk_pos)) ∈
                (List.finRange us'.length).map fun i =>
                  (us'[i.val]'i.isLt, us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ hk_pos)) := by
              rw [List.mem_map]
              exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
            have harrow : (us'[k], us'[(k + 1) % us'.length]'(Nat.mod_lt _ hk_pos)) ∈
                annLinkArrows K₂ (valV v) := hPerm_cyc.symm.subset hmem_map
            have hdir := hArrow_to_dir (valV v) _ harrow
            dsimp only [annDirEdges] at hdir
            rw [List.mem_flatMap] at hdir
            rcases hdir with ⟨t, ht, hmem⟩
            obtain ⟨h1, h2, h3⟩ := hTri_verts_K₂ t ht
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩
            · rw [hEq]; exact h2
            · rw [hEq]; exact h3
            · rw [hEq]; exact h1
          let us : List (Fin nV) := us'.map idxV
          have hus_map : us.map valV = us' := by
            apply List.ext_getElem
            · simp [us]
            · intro k hk1 hk2
              simp only [us, List.getElem_map]
              exact h_val_idx us'[k] (hus'_in_V₂ us'[k] (List.getElem_mem hk2))
          have hus_nodup : us.Nodup := by
            apply List.Nodup.of_map valV
            rwa [hus_map]
          have hv_notin_us : v ∉ us := by
            intro hv_in
            apply hv_notin
            rw [← hus_map]
            exact List.mem_map_of_mem hv_in
          have hus_len : us.length = us'.length := List.length_map _
          refine ⟨us, hus_nodup, hv_notin_us, by omega, ?_⟩
          have hPerm_mapped := hPerm_cyc.map (Prod.map idxV idxV)
          have hLHS : (annLinkArrows K₂ (valV v)).map (Prod.map idxV idxV) =
              combLinkArrows tris_K2 v := by
            rw [hLink_map v]
            apply List.ext_getElem
            · simp
            · intro k hk1 hk2
              rcases hpk : (combLinkArrows tris_K2 v)[k] with ⟨a, b⟩
              simp [Prod.map, h_idx_val, hpk]
          have hRHS : (((List.finRange us'.length).map fun i =>
                (us'[i.val]'i.isLt,
                 us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map
                (Prod.map idxV idxV)) =
              ((List.finRange us.length).map fun i =>
                (us[i.val]'i.isLt,
                 us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
            apply List.ext_getElem
            · simp [hus_len]
            · intro k hk1 hk2
              simp [us, hus_len, Prod.map]
          rwa [hLHS, hRHS] at hPerm_mapped
        · exfalso
          have h0_lt : 0 < us'.length - 1 := by omega
          have h0_mem : (us'[0]'(by omega), us'[1]'(by omega)) ∈
              (List.finRange (us'.length - 1)).map fun i =>
                (us'[i.val]'(by omega), us'[i.val + 1]'(by omega)) := by
            rw [List.mem_map]
            exact ⟨⟨0, h0_lt⟩, List.mem_finRange _, rfl⟩
          have harrow0 := hPerm_lin.symm.subset h0_mem
          have hdir_out := hArrow_to_dir (valV v) _ harrow0
          have hdir_in := hClosed_rev (valV v) (us'[0]'(by omega)) hdir_out
          obtain ⟨w, hw_in⟩ := hDir_to_inArrow (us'[0]'(by omega)) (valV v) hdir_in
          have hw_map := hPerm_lin.subset hw_in
          rw [List.mem_map] at hw_map
          rcases hw_map with ⟨i, _, hEq⟩
          have hEq2 : us'[i.val + 1]'(by omega) = us'[0]'(by omega) := (Prod.mk.inj hEq).2
          have hIdxEq : i.val + 1 = 0 := (hus'_nodup.getElem_inj_iff).mp hEq2
          omega
      · intro u w
        have hu_V₂ : valV u ∈ V₂ := List.getElem_mem u.isLt
        have hw_V₂ : valV w ∈ V₂ := List.getElem_mem w.isLt
        have hWalk := hConn_K₂ (valV u) hu_V₂ (valV w) hw_V₂
        have hLift : ∀ (x : R3),
            Relation.ReflTransGen
              (fun a b => (a, b) ∈ annDirEdges K₂ ∨ (b, a) ∈ annDirEdges K₂) x (valV w) →
            x ∈ V₂ →
            Relation.ReflTransGen
              (fun a b => (a, b) ∈ combDirEdges tris_K2 ∨ (b, a) ∈ combDirEdges tris_K2)
              (idxV x) w := by
          intro x hxWalk
          refine Relation.ReflTransGen.head_induction_on hxWalk ?_ ?_
          · intro _
            simpa only [h_idx_val w] using Relation.ReflTransGen.refl
          · intro a c hac _ ih ha_V₂
            have hc_V₂ : c ∈ V₂ := by
              rcases hac with hac1 | hca1
              · rw [hDirEdges_map, List.mem_map] at hac1
                rcases hac1 with ⟨e, _, he⟩
                rw [← (Prod.mk.inj he).2]
                exact List.getElem_mem e.2.isLt
              · rw [hDirEdges_map, List.mem_map] at hca1
                rcases hca1 with ⟨e, _, he⟩
                rw [← (Prod.mk.inj he).1]
                exact List.getElem_mem e.1.isLt
            have hStep : (idxV a, idxV c) ∈ combDirEdges tris_K2 ∨
                (idxV c, idxV a) ∈ combDirEdges tris_K2 := by
              rcases hac with hac1 | hca1
              · left
                rw [hDirEdges_map, List.mem_map] at hac1
                rcases hac1 with ⟨e, he, hEq⟩
                have h1 : idxV a = e.1 := by rw [← (Prod.mk.inj hEq).1, h_idx_val]
                have h2 : idxV c = e.2 := by rw [← (Prod.mk.inj hEq).2, h_idx_val]
                rcases e with ⟨e1, e2⟩; dsimp only at h1 h2; rwa [h1, h2]
              · right
                rw [hDirEdges_map, List.mem_map] at hca1
                rcases hca1 with ⟨e, he, hEq⟩
                have h1 : idxV c = e.1 := by rw [← (Prod.mk.inj hEq).1, h_idx_val]
                have h2 : idxV a = e.2 := by rw [← (Prod.mk.inj hEq).2, h_idx_val]
                rcases e with ⟨e1, e2⟩; dsimp only at h1 h2; rwa [h1, h2]
            exact Relation.ReflTransGen.head hStep (ih hc_V₂)
        simpa only [h_idx_val u] using hLift (valV u) hWalk hu_V₂
    obtain ⟨hLe, hRk, hOrth⟩ := hCohom nV tris_K2 hClosedSurf
    obtain ⟨g, hg⟩ := hEvenBetti nV tris_K2 hClosedSurf hLe hOrth
    refine ⟨g, ?_⟩
    have hLen_tris : tris_K2.length = K₂.length := List.length_map _
    have hLen_bdry : (annBdryEdges K₂).length = 0 := by rw [hClosed_K₂]; rfl
    dsimp only [annNegTwoChi]
    rw [hLen_bdry]
    change (K₂.length : ℤ) + (0 : ℤ) - 2 * (nV : ℤ) = 4 * (g : ℤ) - 4
    omega
  rcases Nat.eq_zero_or_pos g with rfl | hg_pos
  · exfalso
    obtain ⟨hChi_sum, hConn_D'⟩ :
        annNegTwoChi K₂ = annNegTwoChi D' + annNegTwoChi D_cap ∧
        ∀ u ∈ annSurfVerts D', ∀ w ∈ annSurfVerts D',
          Relation.ReflTransGen
            (fun x y => (x, y) ∈ annDirEdges D' ∨ (y, x) ∈ annDirEdges D') u w := by
      clear hCohom hEvenBetti hDiskParam S hNe_K₂ hOri_K₂ hOri_D' hOri_Dcap hChi_Dcap
        hSub_S hEss_P hg
      let _ : DecidableEq R3 := Classical.decEq R3
      have hMem_verts : ∀ (K : List AnnTri3) (x : R3),
          x ∈ annSurfVerts K ↔ ∃ t ∈ K, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
        intro K x
        dsimp only [annSurfVerts]
        rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hDir_verts : ∀ (K : List AnnTri3) (x y : R3),
          (x, y) ∈ annDirEdges K → x ∈ annSurfVerts K ∧ y ∈ annSurfVerts K := by
        intro K x y hxy
        dsimp only [annDirEdges] at hxy
        rw [List.mem_flatMap] at hxy
        rcases hxy with ⟨t, ht, hmem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨(hMem_verts K x).mpr ⟨t, ht, Or.inl hx⟩,
            (hMem_verts K y).mpr ⟨t, ht, Or.inr (Or.inl hy)⟩⟩
        · exact ⟨(hMem_verts K x).mpr ⟨t, ht, Or.inr (Or.inl hx)⟩,
            (hMem_verts K y).mpr ⟨t, ht, Or.inr (Or.inr hy)⟩⟩
        · exact ⟨(hMem_verts K x).mpr ⟨t, ht, Or.inr (Or.inr hx)⟩,
            (hMem_verts K y).mpr ⟨t, ht, Or.inl hy⟩⟩
      have hPos_L : 0 < P_cap.length := by omega
      have hP_in_Dcap_and_D' : ∀ v ∈ P_cap, v ∈ annSurfVerts D_cap ∧ v ∈ annSurfVerts D' := by
        intro v hv
        rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
        let w : R3 := P_cap[(i + 1) % P_cap.length]'(Nat.mod_lt _ hPos_L)
        have hcyc : (P_cap[i], w) ∈ compCycEdges P_cap := by
          dsimp only [compCycEdges]
          rw [List.mem_map]
          exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
        have hrev : (w, P_cap[i]) ∈ compRevCycEdges P_cap := by
          dsimp only [compRevCycEdges]
          rw [List.mem_map]
          exact ⟨(P_cap[i], w), hcyc, rfl⟩
        have hb_cap : (P_cap[i], w) ∈ annDirEdges D_cap :=
          (List.mem_filter.mp (hBdry_Dcap.symm.subset hcyc)).1
        have hb_D' : (w, P_cap[i]) ∈ annDirEdges D' :=
          (List.mem_filter.mp (hBdry_D'.symm.subset hrev)).1
        exact ⟨(hDir_verts D_cap _ _ hb_cap).1, (hDir_verts D' _ _ hb_D').2⟩
      let F_K₂ : Finset R3 := (annSurfVerts K₂).toFinset
      let F_D' : Finset R3 := (annSurfVerts D').toFinset
      let F_cap : Finset R3 := (annSurfVerts D_cap).toFinset
      let F_P : Finset R3 := P_cap.toFinset
      have hUnion : F_D' ∪ F_cap = F_K₂ := by
        ext x
        simp only [F_D', F_cap, F_K₂, Finset.mem_union, List.mem_toFinset, hMem_verts]
        constructor
        · rintro (⟨t, ht, hxt⟩ | ⟨t, ht, hxt⟩)
          · exact ⟨t, hPerm_K₂.symm.subset (List.mem_append_left _ ht), hxt⟩
          · exact ⟨t, hPerm_K₂.symm.subset (List.mem_append_right _ ht), hxt⟩
        · rintro ⟨t, ht, hxt⟩
          rcases List.mem_append.mp (hPerm_K₂.subset ht) with ht' | ht_cap
          · exact Or.inl ⟨t, ht', hxt⟩
          · exact Or.inr ⟨t, ht_cap, hxt⟩
      have hInter : F_D' ∩ F_cap = F_P := by
        ext x
        simp only [F_D', F_cap, F_P, Finset.mem_inter, List.mem_toFinset]
        constructor
        · rintro ⟨hx_D', hx_cap⟩
          exact (hInter_verts x hx_cap).mp hx_D'
        · intro hx_P
          exact ⟨(hP_in_Dcap_and_D' x hx_P).2, (hP_in_Dcap_and_D' x hx_P).1⟩
      have hCard_verts :
          (annSurfVerts K₂).length + P_cap.length =
            (annSurfVerts D').length + (annSurfVerts D_cap).length := by
        have hc_K₂ : F_K₂.card = (annSurfVerts K₂).length :=
          List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
        have hc_D' : F_D'.card = (annSurfVerts D').length :=
          List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
        have hc_cap : F_cap.card = (annSurfVerts D_cap).length :=
          List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
        have hc_P : F_P.card = P_cap.length := List.toFinset_card_of_nodup hNodup_P
        have hIE := Finset.card_union_add_card_inter F_D' F_cap
        rw [hUnion, hInter, hc_K₂, hc_P, hc_D', hc_cap] at hIE
        exact hIE
      have hChi_eq : annNegTwoChi K₂ = annNegTwoChi D' + annNegTwoChi D_cap := by
        have hLen_K₂ : K₂.length = D'.length + D_cap.length := by
          rw [hPerm_K₂.length_eq, List.length_append]
        have hB_K₂ : (annBdryEdges K₂).length = 0 := by rw [hClosed_K₂]; rfl
        have hB_cap : (annBdryEdges D_cap).length = P_cap.length := by
          rw [hBdry_Dcap.length_eq]; simp [compCycEdges]
        have hB_D' : (annBdryEdges D').length = P_cap.length := by
          rw [hBdry_D'.length_eq]; simp [compRevCycEdges, compCycEdges]
        dsimp only [annNegTwoChi]
        rw [hLen_K₂, hB_K₂, hB_cap, hB_D']
        omega
      refine ⟨hChi_eq, ?_⟩
      let adj (K : List AnnTri3) (x y : R3) : Prop :=
        (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K
      have hadj_symm : ∀ (K : List AnnTri3) {x y : R3},
          Relation.ReflTransGen (adj K) x y → Relation.ReflTransGen (adj K) y x := by
        intro K x y h
        refine Relation.ReflTransGen.head_induction_on h Relation.ReflTransGen.refl ?_
        intro a c hac _ ih
        exact Relation.ReflTransGen.tail ih hac.symm
      have hadj_K₂_split : ∀ x y : R3, adj K₂ x y ↔ adj D' x y ∨ adj D_cap x y := by
        have hDir_split : ∀ e : R3 × R3,
            e ∈ annDirEdges K₂ ↔ e ∈ annDirEdges D' ∨ e ∈ annDirEdges D_cap := by
          intro e
          dsimp only [annDirEdges]
          rw [List.mem_flatMap, List.mem_flatMap, List.mem_flatMap]
          constructor
          · rintro ⟨t, ht, he⟩
            rcases List.mem_append.mp (hPerm_K₂.subset ht) with ht' | htc
            · exact Or.inl ⟨t, ht', he⟩
            · exact Or.inr ⟨t, htc, he⟩
          · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
            · exact ⟨t, hPerm_K₂.symm.subset (List.mem_append_left _ ht), he⟩
            · exact ⟨t, hPerm_K₂.symm.subset (List.mem_append_right _ ht), he⟩
        intro x y
        dsimp only [adj]
        rw [hDir_split, hDir_split]
        tauto
      let p₀ : R3 := P_cap[0]'hPos_L
      have hp₀_P : p₀ ∈ P_cap := List.getElem_mem hPos_L
      have hp₀_D' : p₀ ∈ annSurfVerts D' := (hP_in_Dcap_and_D' p₀ hp₀_P).2
      have hp₀_K₂ : p₀ ∈ annSurfVerts K₂ := by
        have hmem : p₀ ∈ F_K₂ := by
          rw [← hUnion]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr hp₀_D')
        exact List.mem_toFinset.mp hmem
      have hP_conn_idx : ∀ k : ℕ, (hk : k < P_cap.length) →
          Relation.ReflTransGen (adj D') p₀ (P_cap[k]'hk) := by
        intro k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hk1
          have hk : k < P_cap.length := Nat.lt_of_succ_lt hk1
          have hmod : (k + 1) % P_cap.length = k + 1 := Nat.mod_eq_of_lt hk1
          have hcyc : (P_cap[k]'hk, P_cap[k + 1]'hk1) ∈ compCycEdges P_cap := by
            dsimp only [compCycEdges]
            rw [List.mem_map]
            refine ⟨⟨k, hk⟩, List.mem_finRange _, ?_⟩
            simp [hmod]
          have hrev : (P_cap[k + 1]'hk1, P_cap[k]'hk) ∈ compRevCycEdges P_cap := by
            dsimp only [compRevCycEdges]
            rw [List.mem_map]
            exact ⟨(P_cap[k]'hk, P_cap[k + 1]'hk1), hcyc, rfl⟩
          have hdir : (P_cap[k + 1]'hk1, P_cap[k]'hk) ∈ annDirEdges D' :=
            (List.mem_filter.mp (hBdry_D'.symm.subset hrev)).1
          exact Relation.ReflTransGen.tail (ih hk) (Or.inr hdir)
      have hP_to_p₀ : ∀ q ∈ P_cap, Relation.ReflTransGen (adj D') q p₀ := by
        intro q hq
        rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
        exact hadj_symm D' (hP_conn_idx k hk)
      have hD'_to_p₀ : ∀ x ∈ annSurfVerts D', Relation.ReflTransGen (adj D') x p₀ := by
        intro x hx_D'
        have hx_K₂ : x ∈ annSurfVerts K₂ := by
          have hmem : x ∈ F_K₂ := by
            rw [← hUnion]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx_D')
          exact List.mem_toFinset.mp hmem
        have hWalk := hConn_K₂ x hx_K₂ p₀ hp₀_K₂
        revert hx_D'
        refine Relation.ReflTransGen.head_induction_on hWalk ?_ ?_
        · intro _; exact Relation.ReflTransGen.refl
        · intro a c hac _ ih ha_D'
          rcases (hadj_K₂_split a c).mp hac with hac_D' | hac_cap
          · have hc_D' : c ∈ annSurfVerts D' := by
              rcases hac_D' with h1 | h2
              · exact (hDir_verts D' a c h1).2
              · exact (hDir_verts D' c a h2).1
            exact Relation.ReflTransGen.head hac_D' (ih hc_D')
          · have ha_cap : a ∈ annSurfVerts D_cap := by
              rcases hac_cap with h1 | h2
              · exact (hDir_verts D_cap a c h1).1
              · exact (hDir_verts D_cap c a h2).2
            have ha_P : a ∈ P_cap := (hInter_verts a ha_cap).mp ha_D'
            exact hP_to_p₀ a ha_P
      intro u hu w hw
      exact Relation.ReflTransGen.trans (hD'_to_p₀ u hu) (hadj_symm D' (hD'_to_p₀ w hw))
    have hChi_D' : annNegTwoChi D' = -2 := by omega
    obtain ⟨N, valD, tris, cyc, hDisk, hWalk, hP_eq, hTri_car⟩ :
        ∃ (N : ℕ) (valD : Fin N → R3) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
          IsCombDisk2 N tris ∧
          IsBdryCycleWalk2 N tris cyc ∧
          P_cap = cyc.map valD ∧
          ∀ f ∈ tris, convexHull ℝ (valD '' (f : Set (Fin N))) ⊆ annSurfCarrier D' := by
      clear hCohom hEvenBetti hDiskParam S K₂ D_cap hNe_K₂ hOri_K₂ hClosed_K₂ hConn_K₂
        hOri_Dcap hChi_Dcap hBdry_Dcap hPerm_K₂ hInter_verts hSub_S hEss_P hg hChi_sum
      let _ : DecidableEq R3 := Classical.decEq R3
      let V' : List R3 := annSurfVerts D'
      let N : ℕ := V'.length
      let L : ℕ := P_cap.length
      have hL_pos : 0 < L := by omega
      have hMem_V' : ∀ x : R3, x ∈ V' ↔ ∃ t ∈ D', x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
        intro x
        dsimp only [V', annSurfVerts]
        rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hTri_in_V' : ∀ t ∈ D', t.1 ∈ V' ∧ t.2.1 ∈ V' ∧ t.2.2 ∈ V' := by
        intro t ht
        exact ⟨(hMem_V' t.1).mpr ⟨t, ht, Or.inl rfl⟩,
          (hMem_V' t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
          (hMem_V' t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
      have hTri_dist : ∀ t ∈ D', t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
        intro t ht
        have hnc := hOri_D'.2.2.1 t ht
        refine ⟨?_, ?_, ?_⟩
        · intro hEq; apply hnc; rw [hEq, Set.insert_eq_of_mem (by simp)]
          exact collinear_pair ℝ t.2.1 t.2.2
        · intro hEq; apply hnc
          have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by ext z; simp [hEq]
          rw [hSet]; exact collinear_pair ℝ t.1 t.2.2
        · intro hEq; apply hnc
          have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by ext z; simp [← hEq]; tauto
          rw [hSet]; exact collinear_pair ℝ t.1 t.2.1
      have hDir_in_V' : ∀ x y : R3, (x, y) ∈ annDirEdges D' → x ∈ V' ∧ y ∈ V' := by
        intro x y hxy
        dsimp only [annDirEdges] at hxy
        rw [List.mem_flatMap] at hxy
        rcases hxy with ⟨t, ht, hmem⟩
        obtain ⟨h1, h2, h3⟩ := hTri_in_V' t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨hx ▸ h1, hy ▸ h2⟩
        · exact ⟨hx ▸ h2, hy ▸ h3⟩
        · exact ⟨hx ▸ h3, hy ▸ h1⟩
      have hP_in_V' : ∀ x ∈ P_cap, x ∈ V' := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        let w : R3 := P_cap[(i + 1) % L]'(Nat.mod_lt _ hL_pos)
        have hcyc : (P_cap[i], w) ∈ compCycEdges P_cap := by
          dsimp only [compCycEdges]; rw [List.mem_map]
          exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
        have hrev : (w, P_cap[i]) ∈ compRevCycEdges P_cap := by
          dsimp only [compRevCycEdges]; rw [List.mem_map]
          exact ⟨(P_cap[i], w), hcyc, rfl⟩
        have hdir : (w, P_cap[i]) ∈ annDirEdges D' :=
          (List.mem_filter.mp (hBdry_D'.symm.subset hrev)).1
        exact (hDir_in_V' w P_cap[i] hdir).2
      have hBdry_len : (annBdryEdges D').length = L := by
        rw [hBdry_D'.length_eq]; simp [compRevCycEdges, compCycEdges, L]
      have hD'_ne : D' ≠ [] := by
        intro hnil
        have h0 : (annBdryEdges D').length = 0 := by
          rw [hnil]; simp [annBdryEdges, annDirEdges]
        omega
      have hV'_nodup : V'.Nodup := by
        dsimp only [V', annSurfVerts]
        exact @List.nodup_dedup R3 (Classical.decEq R3) _
      have hN_ge3 : 3 ≤ N := by
        have hsub : P_cap.toFinset ⊆ V'.toFinset := by
          intro x hx
          exact List.mem_toFinset.mpr (hP_in_V' x (List.mem_toFinset.mp hx))
        have hcP : P_cap.toFinset.card = L := List.toFinset_card_of_nodup hNodup_P
        have hcV : V'.toFinset.card = N := List.toFinset_card_of_nodup hV'_nodup
        have hle := Finset.card_le_card hsub
        omega
      have hN_pos : 0 < N := by omega
      let valD : Fin N → R3 := fun i => V'[i.val]'i.isLt
      have hInj_valD : Function.Injective valD := by
        intro i j hij
        exact Fin.ext ((hV'_nodup.getElem_inj_iff).mp hij)
      let idxD : R3 → Fin N := fun x =>
        if h : V'.idxOf x < N then ⟨V'.idxOf x, h⟩ else ⟨0, hN_pos⟩
      have h_val_idx : ∀ x ∈ V', valD (idxD x) = x := by
        intro x hx
        have hlt : V'.idxOf x < N := List.idxOf_lt_length_iff.mpr hx
        dsimp only [idxD, valD]
        rw [dif_pos hlt]
        exact List.getElem_idxOf hlt
      have h_idx_val : ∀ i : Fin N, idxD (valD i) = i := by
        intro i
        apply hInj_valD
        exact h_val_idx (valD i) (List.getElem_mem i.isLt)
      have hIdx_eq_iff : ∀ (u : Fin N) (x : R3), x ∈ V' → (u = idxD x ↔ valD u = x) := by
        intro u x hx
        constructor
        · rintro rfl; exact h_val_idx x hx
        · intro h; rw [← h, h_idx_val]
      let triSetOf : AnnTri3 → Finset (Fin N) := fun t => {idxD t.1, idxD t.2.1, idxD t.2.2}
      let tris : List (Finset (Fin N)) := D'.map triSetOf
      let cyc : List (Fin N) := P_cap.map idxD
      have hCyc_len : cyc.length = L := List.length_map _
      have hP_eq : P_cap = cyc.map valD := by
        apply List.ext_getElem
        · simp [cyc]
        · intro k hk1 hk2
          simp only [cyc, List.getElem_map]
          exact (h_val_idx P_cap[k] (hP_in_V' P_cap[k] (List.getElem_mem hk1))).symm
      have hCyc_nodup : cyc.Nodup := by
        apply List.Nodup.of_map valD
        rwa [← hP_eq]
      have hTri_car : ∀ f ∈ tris, convexHull ℝ (valD '' (f : Set (Fin N))) ⊆ annSurfCarrier D' := by
        intro f hf
        rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hTri_in_V' t ht
        have hImg : valD '' (triSetOf t : Set (Fin N)) = ({t.1, t.2.1, t.2.2} : Set R3) := by
          ext z
          simp only [triSetOf, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
            Set.image_singleton, h_val_idx t.1 h1, h_val_idx t.2.1 h2, h_val_idx t.2.2 h3]
        rw [hImg]
        intro y hy
        exact ⟨t, ht, hy⟩
      have hMem_triSetOf : ∀ t ∈ D', ∀ u : Fin N,
          u ∈ triSetOf t ↔ valD u = t.1 ∨ valD u = t.2.1 ∨ valD u = t.2.2 := by
        intro t ht u
        obtain ⟨h1, h2, h3⟩ := hTri_in_V' t ht
        simp only [triSetOf, Finset.mem_insert, Finset.mem_singleton,
          hIdx_eq_iff u t.1 h1, hIdx_eq_iff u t.2.1 h2, hIdx_eq_iff u t.2.2 h3]
      have hCard_tri : ∀ f ∈ tris, f.card = 3 := by
        intro f hf
        rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hTri_in_V' t ht
        obtain ⟨hd12, hd23, hd31⟩ := hTri_dist t ht
        have hn12 : idxD t.1 ≠ idxD t.2.1 := fun h => hd12 (by rw [← h_val_idx t.1 h1, h, h_val_idx t.2.1 h2])
        have hn23 : idxD t.2.1 ≠ idxD t.2.2 := fun h => hd23 (by rw [← h_val_idx t.2.1 h2, h, h_val_idx t.2.2 h3])
        have hn13 : idxD t.1 ≠ idxD t.2.2 := fun h => hd31.symm (by rw [← h_val_idx t.1 h1, h, h_val_idx t.2.2 h3])
        simp [triSetOf, hn12, hn23, hn13]
      let triEdges : AnnTri3 → List (R3 × R3) := fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
      have hDisj_tri : ∀ t₁ ∈ D', ∀ t₂ ∈ D', t₁ ≠ t₂ → List.Disjoint (triEdges t₁) (triEdges t₂) := by
        have hAux : ∀ K : List AnnTri3, K.Nodup →
            List.Pairwise (Function.onFun List.Disjoint triEdges) K →
            ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ → List.Disjoint (triEdges t₁) (triEdges t₂) := by
          intro K hnd hpw
          induction K with
          | nil => intro t₁ ht₁; simp at ht₁
          | cons hd tl ih =>
            obtain ⟨_, hnd_tl⟩ := List.nodup_cons.mp hnd
            obtain ⟨hd_pw, hpw_tl⟩ := List.pairwise_cons.mp hpw
            intro t₁ ht₁ t₂ ht₂ hne
            rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
              rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
            · exact absurd rfl hne
            · exact hd_pw t₂ ht₂_tl
            · exact (hd_pw t₁ ht₁_tl).symm
            · exact ih hnd_tl hpw_tl t₁ ht₁_tl t₂ ht₂_tl hne
        exact hAux D' hOri_D'.1 (List.nodup_flatMap.mp hOri_D'.2.1).2
      have hSub2_iff : ∀ t ∈ D', ∀ u w : Fin N, u ≠ w →
          (({u, w} : Finset (Fin N)) ⊆ triSetOf t ↔
            (valD u, valD w) ∈ triEdges t ∨ (valD w, valD u) ∈ triEdges t) := by
        intro t ht u w huw
        have hvuw : valD u ≠ valD w := fun h => huw (hInj_valD h)
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
            hMem_triSetOf t ht u, hMem_triSetOf t ht w]
        dsimp only [triEdges]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        constructor
        · rintro ⟨hu | hu | hu, hw | hw | hw⟩
          · exact absurd (hu.trans hw.symm) hvuw
          · exact Or.inl (Or.inl ⟨hu, hw⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨hw, hu⟩))
          · exact Or.inr (Or.inl ⟨hw, hu⟩)
          · exact absurd (hu.trans hw.symm) hvuw
          · exact Or.inl (Or.inr (Or.inl ⟨hu, hw⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨hu, hw⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hw, hu⟩))
          · exact absurd (hu.trans hw.symm) hvuw
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩))
          · exact ⟨Or.inl h1, Or.inr (Or.inl h2)⟩
          · exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inr h2)⟩
          · exact ⟨Or.inr (Or.inr h1), Or.inl h2⟩
          · exact ⟨Or.inr (Or.inl h2), Or.inl h1⟩
          · exact ⟨Or.inr (Or.inr h2), Or.inr (Or.inl h1)⟩
          · exact ⟨Or.inl h2, Or.inr (Or.inr h1)⟩
      have hNoOppArrows : ∀ a b c : R3, a ∈ V' →
          (b, c) ∈ annLinkArrows D' a → (c, b) ∈ annLinkArrows D' a → False := by
        intro a b c ha hbc hcb
        obtain ⟨us', hus'_nodup, _, hFan⟩ := hOri_D'.2.2.2.2 a ha
        rcases hFan with ⟨h3_M, hPerm_cyc⟩ | ⟨h2_M, hPerm_lin⟩
        · have hbc' := hPerm_cyc.subset hbc
          have hcb' := hPerm_cyc.subset hcb
          rw [List.mem_map] at hbc' hcb'
          rcases hbc' with ⟨i, _, hi_eq⟩
          rcases hcb' with ⟨j, _, hj_eq⟩
          have hb1 : us'[i.val]'i.isLt = b := (Prod.mk.inj hi_eq).1
          have hc1 : us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (by omega)) = c := (Prod.mk.inj hi_eq).2
          have hc2 : us'[j.val]'j.isLt = c := (Prod.mk.inj hj_eq).1
          have hb2 : us'[(j.val + 1) % us'.length]'(Nat.mod_lt _ (by omega)) = b := (Prod.mk.inj hj_eq).2
          have hj_idx : j.val = (i.val + 1) % us'.length :=
            (hus'_nodup.getElem_inj_iff).mp (hc2.trans hc1.symm)
          have hi_idx : i.val = (j.val + 1) % us'.length :=
            (hus'_nodup.getElem_inj_iff).mp (hb1.trans hb2.symm)
          rcases lt_or_eq_of_le (by omega : i.val + 1 ≤ us'.length) with hi_lt | hi_eqM
          · rw [Nat.mod_eq_of_lt hi_lt] at hj_idx
            rcases lt_or_eq_of_le (by omega : j.val + 1 ≤ us'.length) with hj_lt | hj_eqM
            · rw [Nat.mod_eq_of_lt hj_lt] at hi_idx; omega
            · rw [hj_eqM, Nat.mod_self] at hi_idx; omega
          · rw [hi_eqM, Nat.mod_self] at hj_idx
            have hj_lt : j.val + 1 < us'.length := by omega
            rw [Nat.mod_eq_of_lt hj_lt] at hi_idx; omega
        · have hbc' := hPerm_lin.subset hbc
          have hcb' := hPerm_lin.subset hcb
          rw [List.mem_map] at hbc' hcb'
          rcases hbc' with ⟨i, _, hi_eq⟩
          rcases hcb' with ⟨j, _, hj_eq⟩
          have hj_idx : j.val = i.val + 1 :=
            (hus'_nodup.getElem_inj_iff).mp ((Prod.mk.inj hj_eq).1.trans (Prod.mk.inj hi_eq).2.symm)
          have hi_idx : i.val = j.val + 1 :=
            (hus'_nodup.getElem_inj_iff).mp ((Prod.mk.inj hi_eq).1.trans (Prod.mk.inj hj_eq).2.symm)
          omega
      have hInj_triSetOf : ∀ t₁ ∈ D', ∀ t₂ ∈ D', triSetOf t₁ = triSetOf t₂ → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ hEq
        by_contra hne
        obtain ⟨h1a, h1b, h1c⟩ := hTri_in_V' t₁ ht₁
        obtain ⟨hd1_12, hd1_23, hd1_31⟩ := hTri_dist t₁ ht₁
        obtain ⟨hd2_12, hd2_23, hd2_31⟩ := hTri_dist t₂ ht₂
        have huw_ne : idxD t₁.1 ≠ idxD t₁.2.1 :=
          fun h => hd1_12 (by rw [← h_val_idx t₁.1 h1a, h, h_val_idx t₁.2.1 h1b])
        have hSub12 : ({idxD t₁.1, idxD t₁.2.1} : Finset (Fin N)) ⊆ triSetOf t₂ := by
          rw [← hEq]; intro z hz; simp only [triSetOf, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> tauto
        have hEdge12 := (hSub2_iff t₂ ht₂ (idxD t₁.1) (idxD t₁.2.1) huw_ne).mp hSub12
        rw [h_val_idx t₁.1 h1a, h_val_idx t₁.2.1 h1b] at hEdge12
        rcases hEdge12 with hFwd | hRev
        · exact hDisj_tri t₁ ht₁ t₂ ht₂ hne (by simp [triEdges]) hFwd
        · have harrow1 : (t₁.2.1, t₁.2.2) ∈ annLinkArrows D' t₁.1 := by
            dsimp only [annLinkArrows]; rw [List.mem_filterMap]; refine ⟨t₁, ht₁, ?_⟩
            rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) rfl)]
          have harrow2 : (t₁.2.2, t₁.2.1) ∈ annLinkArrows D' t₁.1 := by
            dsimp only [triEdges] at hRev
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRev
            dsimp only [annLinkArrows]; rw [List.mem_filterMap]; refine ⟨t₂, ht₂, ?_⟩
            have h2c_in : idxD t₂.2.2 ∈ triSetOf t₁ := by rw [hEq]; simp [triSetOf]
            have h2a_in : idxD t₂.1 ∈ triSetOf t₁ := by rw [hEq]; simp [triSetOf]
            have h2b_in : idxD t₂.2.1 ∈ triSetOf t₁ := by rw [hEq]; simp [triSetOf]
            obtain ⟨ht2a, ht2b, ht2c⟩ := hTri_in_V' t₂ ht₂
            have hm2a := (hMem_triSetOf t₁ ht₁ (idxD t₂.1)).mp h2a_in
            have hm2b := (hMem_triSetOf t₁ ht₁ (idxD t₂.2.1)).mp h2b_in
            have hm2c := (hMem_triSetOf t₁ ht₁ (idxD t₂.2.2)).mp h2c_in
            rw [h_val_idx t₂.1 ht2a] at hm2a
            rw [h_val_idx t₂.2.1 ht2b] at hm2b
            rw [h_val_idx t₂.2.2 ht2c] at hm2c
            rcases hRev with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩
            · have hc_eq : t₂.2.2 = t₁.2.2 := by
                rcases hm2c with h | h | h
                · exact absurd (h.trans he2) hd2_23.symm
                · exact absurd (h.trans he1) hd2_31
                · exact h
              have hn1 : ¬ (t₁.1 = t₂.1) := by rw [← he1]; exact hd1_12
              rw [if_neg (@decide_eq_false _ (Classical.propDecidable _) hn1 ▸ Bool.false_ne_true),
                  if_pos (@decide_eq_true _ (Classical.propDecidable _) he2)]
              simp [hc_eq, he1]
            · have ha_eq : t₂.1 = t₁.2.2 := by
                rcases hm2a with h | h | h
                · exact absurd (h.trans he2).symm hd2_31
                · exact absurd (h.trans he1) hd2_12
                · exact h
              have hn1 : ¬ (t₁.1 = t₂.1) := by rw [ha_eq]; exact hd1_31.symm
              have hn2 : ¬ (t₁.1 = t₂.2.1) := by rw [← he1]; exact hd1_12
              rw [if_neg (@decide_eq_false _ (Classical.propDecidable _) hn1 ▸ Bool.false_ne_true),
                  if_neg (@decide_eq_false _ (Classical.propDecidable _) hn2 ▸ Bool.false_ne_true),
                  if_pos (@decide_eq_true _ (Classical.propDecidable _) he2)]
              simp [ha_eq, he1]
            · have hb_eq : t₂.2.1 = t₁.2.2 := by
                rcases hm2b with h | h | h
                · exact absurd (he2.symm.trans h.symm) hd2_12
                · exact absurd (h.trans he1) hd2_23
                · exact h
              rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) he2)]
              simp [hb_eq, he1]
          exact hNoOppArrows t₁.1 t₁.2.1 t₁.2.2 h1a harrow1 harrow2
      have hTris_nodup : tris.Nodup := by
        have hAux : ∀ K : List AnnTri3, K.Nodup → (∀ t ∈ K, t ∈ D') → (K.map triSetOf).Nodup := by
          intro K hnd hsub
          induction K with
          | nil => simp
          | cons hd tl ih =>
            obtain ⟨h_notin, hnd_tl⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hnd_tl (fun t ht => hsub t (List.mem_cons_of_mem _ ht))⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨t', ht', hEq⟩
            have ht_eq := hInj_triSetOf t' (hsub t' (List.mem_cons_of_mem _ ht'))
              hd (hsub hd (by simp)) hEq
            exact h_notin (ht_eq ▸ ht')
        exact hAux D' hOri_D'.1 (fun _ h => h)
      have hDirTriCard : ∀ d : R3 × R3,
          (D'.toFinset.filter (fun t => d ∈ triEdges t)).card =
            if d ∈ annDirEdges D' then 1 else 0 := by
        intro d
        by_cases hd : d ∈ annDirEdges D'
        · rw [if_pos hd]
          dsimp only [annDirEdges] at hd
          rcases List.mem_flatMap.mp hd with ⟨t₀, ht₀, hd₀⟩
          have hSetEq : D'.toFinset.filter (fun t => d ∈ triEdges t) = {t₀} := by
            ext t
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨ht, hdt⟩
              by_contra hne
              exact hDisj_tri t ht t₀ ht₀ hne hdt hd₀
            · rintro rfl; exact ⟨ht₀, hd₀⟩
          rw [hSetEq, Finset.card_singleton]
        · rw [if_neg hd]
          have hSetEq : D'.toFinset.filter (fun t => d ∈ triEdges t) = ∅ := by
            ext t
            simp only [Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨ht, hdt⟩
              exact absurd (List.mem_flatMap.mpr ⟨t, ht, hdt⟩) hd
            · intro h; simp at h
          rw [hSetEq, Finset.card_empty]
      have hEdgeMult : ∀ u w : Fin N, u ≠ w →
          (tris.filter (fun f => decide (({u, w} : Finset (Fin N)) ⊆ f))).length =
            (if (valD u, valD w) ∈ annDirEdges D' then 1 else 0) +
            (if (valD w, valD u) ∈ annDirEdges D' then 1 else 0) := by
        intro u w huw
        let x : R3 := valD u
        let y : R3 := valD w
        have hxy : x ≠ y := fun h => huw (hInj_valD h)
        dsimp only [tris]
        rw [List.filter_map, List.length_map]
        dsimp only [Function.comp_def]
        have hnd_filt : (D'.filter (fun t => decide (({u, w} : Finset (Fin N)) ⊆ triSetOf t))).Nodup :=
          hOri_D'.1.filter _
        rw [← List.toFinset_card_of_nodup hnd_filt]
        let S_xy : Finset AnnTri3 := D'.toFinset.filter (fun t => (x, y) ∈ triEdges t)
        let S_yx : Finset AnnTri3 := D'.toFinset.filter (fun t => (y, x) ∈ triEdges t)
        have hFinEq : (D'.filter (fun t => decide (({u, w} : Finset (Fin N)) ⊆ triSetOf t))).toFinset =
            S_xy ∪ S_yx := by
          ext t
          simp only [S_xy, S_yx, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨ht, hsub⟩
            rcases (hSub2_iff t ht u w huw).mp hsub with h1 | h2
            · exact Or.inl ⟨ht, h1⟩
            · exact Or.inr ⟨ht, h2⟩
          · rintro (⟨ht, h1⟩ | ⟨ht, h2⟩)
            · exact ⟨ht, (hSub2_iff t ht u w huw).mpr (Or.inl h1)⟩
            · exact ⟨ht, (hSub2_iff t ht u w huw).mpr (Or.inr h2)⟩
        have hDisjS : Disjoint S_xy S_yx := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          have ht : t ∈ D' := List.mem_toFinset.mp (Finset.mem_filter.mp ht1).1
          obtain ⟨hd12, hd23, hd31⟩ := hTri_dist t ht
          have hm1 : (x, y) ∈ triEdges t := (Finset.mem_filter.mp ht1).2
          have hm2 : (y, x) ∈ triEdges t := (Finset.mem_filter.mp ht2).2
          dsimp only [triEdges] at hm1 hm2
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm1 hm2
          rcases hm1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
            rcases hm2 with ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩
          · exact hd12 (hx1.symm.trans hx2)
          · exact hd31 (hx2.symm.trans hx1)
          · exact hd23 (hy1.symm.trans hy2)
          · exact hd31 (hy1.symm.trans hy2)
          · exact hd23 (hx1.symm.trans hx2)
          · exact hd12 (hx2.symm.trans hx1)
          · exact hd23 (hx2.symm.trans hx1)
          · exact hd12 (hy1.symm.trans hy2)
          · exact hd31 (hx1.symm.trans hx2)
        rw [hFinEq, Finset.card_union_of_disjoint hDisjS, hDirTriCard (x, y), hDirTriCard (y, x)]
      have hConj4 : ∀ e ∈ surf2Edges N tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨_, hcard2, f, hf, hef⟩
        rcases Finset.card_eq_two.mp hcard2 with ⟨u, w, huw, rfl⟩
        rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
        have hDir_or : (valD u, valD w) ∈ annDirEdges D' ∨ (valD w, valD u) ∈ annDirEdges D' := by
          rcases (hSub2_iff t ht u w huw).mp hef with h1 | h2
          · exact Or.inl (List.mem_flatMap.mpr ⟨t, ht, h1⟩)
          · exact Or.inr (List.mem_flatMap.mpr ⟨t, ht, h2⟩)
        rw [hEdgeMult u w huw]
        by_cases h1 : (valD u, valD w) ∈ annDirEdges D' <;>
          by_cases h2 : (valD w, valD u) ∈ annDirEdges D'
        · right; simp [h1, h2]
        · left; simp [h1, h2]
        · left; simp [h1, h2]
        · exfalso; exact hDir_or.elim h1 h2
      have hBdryEdge_char : ∀ u w : Fin N, u ≠ w →
          (({u, w} : Finset (Fin N)) ∈ surf2BdryEdges N tris ↔
            (valD u, valD w) ∈ annBdryEdges D' ∨ (valD w, valD u) ∈ annBdryEdges D') := by
        intro u w huw
        have hMemBdry : ∀ a b : R3,
            (a, b) ∈ annBdryEdges D' ↔ (a, b) ∈ annDirEdges D' ∧ (b, a) ∉ annDirEdges D' := by
          intro a b
          dsimp only [annBdryEdges]
          rw [List.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩,
            fun ⟨h1, h2⟩ => ⟨h1, @decide_eq_true _ (Classical.propDecidable _) h2⟩⟩
        rw [hMemBdry, hMemBdry]
        constructor
        · intro hb
          obtain ⟨he_ed, hlen1⟩ := Finset.mem_filter.mp hb
          rcases (Finset.mem_filter.mp he_ed).2.2 with ⟨f, hf, hef⟩
          rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
          have hDir_or : (valD u, valD w) ∈ annDirEdges D' ∨ (valD w, valD u) ∈ annDirEdges D' := by
            rcases (hSub2_iff t ht u w huw).mp hef with h1 | h2
            · exact Or.inl (List.mem_flatMap.mpr ⟨t, ht, h1⟩)
            · exact Or.inr (List.mem_flatMap.mpr ⟨t, ht, h2⟩)
          rw [hEdgeMult u w huw] at hlen1
          by_cases h1 : (valD u, valD w) ∈ annDirEdges D' <;>
            by_cases h2 : (valD w, valD u) ∈ annDirEdges D'
          · simp [h1, h2] at hlen1
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exfalso; exact hDir_or.elim h1 h2
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pair huw, ?_⟩, ?_⟩
            · dsimp only [annDirEdges] at h1
              rcases List.mem_flatMap.mp h1 with ⟨t, ht, hdt⟩
              exact ⟨triSetOf t, List.mem_map_of_mem ht, (hSub2_iff t ht u w huw).mpr (Or.inl hdt)⟩
            · rw [hEdgeMult u w huw]; simp [h1, h2]
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pair huw, ?_⟩, ?_⟩
            · dsimp only [annDirEdges] at h1
              rcases List.mem_flatMap.mp h1 with ⟨t, ht, hdt⟩
              exact ⟨triSetOf t, List.mem_map_of_mem ht, (hSub2_iff t ht u w huw).mpr (Or.inr hdt)⟩
            · rw [hEdgeMult u w huw]; simp [h1, h2]
      have hSurf2Verts_univ : surf2Verts N tris = Finset.univ := by
        ext v
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hv_V' : valD v ∈ V' := List.getElem_mem v.isLt
        rcases (hMem_V' (valD v)).mp hv_V' with ⟨t, ht, hvt⟩
        exact ⟨triSetOf t, List.mem_map_of_mem ht, (hMem_triSetOf t ht v).mpr hvt⟩
      have hConj9 :
          ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 1 := by
        let DE : Finset (R3 × R3) := (annDirEdges D').toFinset
        let BE : Finset (R3 × R3) := (annBdryEdges D').toFinset
        let φ : R3 × R3 → Finset (Fin N) := fun d => {idxD d.1, idxD d.2}
        have hDirLen : ∀ K : List AnnTri3, (annDirEdges K).length = 3 * K.length := by
          intro K; induction K with
          | nil => rfl
          | cons t ts ih =>
            dsimp only [annDirEdges] at ih ⊢
            rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
            simp; omega
        have hDE_card : DE.card = 3 * D'.length := by
          dsimp only [DE]
          rw [List.toFinset_card_of_nodup hOri_D'.2.1, hDirLen D']
        have hBE_card : BE.card = L := by
          have hnd_bdry : (annBdryEdges D').Nodup := by
            dsimp only [annBdryEdges]; exact hOri_D'.2.1.filter _
          dsimp only [BE]
          rw [List.toFinset_card_of_nodup hnd_bdry, hBdry_len]
        have hDE_dist : ∀ d ∈ DE, d.1 ∈ V' ∧ d.2 ∈ V' ∧ idxD d.1 ≠ idxD d.2 := by
          intro d hd
          have hd_list : d ∈ annDirEdges D' := List.mem_toFinset.mp hd
          obtain ⟨h1, h2⟩ := hDir_in_V' d.1 d.2 hd_list
          refine ⟨h1, h2, ?_⟩
          intro hEq
          have hd_eq : d.1 = d.2 := by rw [← h_val_idx d.1 h1, hEq, h_val_idx d.2 h2]
          dsimp only [annDirEdges] at hd_list
          rcases List.mem_flatMap.mp hd_list with ⟨t, ht, hdt⟩
          obtain ⟨hd12, hd23, hd31⟩ := hTri_dist t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdt
          rcases hdt with h | h | h
          · exact hd12 (by rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2, hd_eq])
          · exact hd23 (by rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2, hd_eq])
          · exact hd31 (by rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2, hd_eq])
        have hMaps_DE : Set.MapsTo φ (DE : Set (R3 × R3)) (surf2Edges N tris : Set (Finset (Fin N))) := by
          intro d hd
          have hd_fin : d ∈ DE := hd
          obtain ⟨h1, h2, hne⟩ := hDE_dist d hd_fin
          have hd_list : d ∈ annDirEdges D' := List.mem_toFinset.mp hd_fin
          dsimp only [annDirEdges] at hd_list
          rcases List.mem_flatMap.mp hd_list with ⟨t, ht, hdt⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne,
            triSetOf t, List.mem_map_of_mem ht, ?_⟩
          apply (hSub2_iff t ht (idxD d.1) (idxD d.2) hne).mpr
          left
          rw [h_val_idx d.1 h1, h_val_idx d.2 h2]
          rcases d with ⟨a, b⟩; exact hdt
        have hBE_img : BE.image φ = surf2BdryEdges N tris := by
          ext e
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨d, hd_BE, rfl⟩
            have hd_bdry : d ∈ annBdryEdges D' := List.mem_toFinset.mp hd_BE
            have hd_DE : d ∈ DE := List.mem_toFinset.mpr (List.mem_filter.mp hd_bdry).1
            obtain ⟨h1, h2, hne⟩ := hDE_dist d hd_DE
            apply (hBdryEdge_char (idxD d.1) (idxD d.2) hne).mpr
            left
            rw [h_val_idx d.1 h1, h_val_idx d.2 h2]
            rcases d with ⟨a, b⟩; exact hd_bdry
          · intro he
            have he_ed : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he).1
            rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he_ed).2.1 with ⟨u, w, huw, rfl⟩
            rcases (hBdryEdge_char u w huw).mp he with h1 | h2
            · refine ⟨(valD u, valD w), List.mem_toFinset.mpr h1, ?_⟩
              simp [φ, h_idx_val]
            · refine ⟨(valD w, valD u), List.mem_toFinset.mpr h2, ?_⟩
              simp [φ, h_idx_val, Finset.pair_comm]
        have hBE_inj : Set.InjOn φ (BE : Set (R3 × R3)) := by
          intro d₁ hd₁ d₂ hd₂ hEq
          have hb₁ : d₁ ∈ annBdryEdges D' := List.mem_toFinset.mp hd₁
          have hb₂ : d₂ ∈ annBdryEdges D' := List.mem_toFinset.mp hd₂
          have hde₁ : d₁ ∈ DE := List.mem_toFinset.mpr (List.mem_filter.mp hb₁).1
          have hde₂ : d₂ ∈ DE := List.mem_toFinset.mpr (List.mem_filter.mp hb₂).1
          obtain ⟨h1a, h1b, hne1⟩ := hDE_dist d₁ hde₁
          obtain ⟨h2a, h2b, _⟩ := hDE_dist d₂ hde₂
          have hm1 : idxD d₁.1 ∈ ({idxD d₂.1, idxD d₂.2} : Finset (Fin N)) := by
            change idxD d₁.1 ∈ φ d₂; rw [← hEq]; simp [φ]
          have hm2 : idxD d₁.2 ∈ ({idxD d₂.1, idxD d₂.2} : Finset (Fin N)) := by
            change idxD d₁.2 ∈ φ d₂; rw [← hEq]; simp [φ]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with ha1 | ha2 <;> rcases hm2 with hb1' | hb2'
          · exact absurd (ha1.trans hb1'.symm) hne1
          · have heq1 : d₁.1 = d₂.1 := by rw [← h_val_idx d₁.1 h1a, ha1, h_val_idx d₂.1 h2a]
            have heq2 : d₁.2 = d₂.2 := by rw [← h_val_idx d₁.2 h1b, hb2', h_val_idx d₂.2 h2b]
            exact Prod.ext heq1 heq2
          · exfalso
            have heq1 : d₁.1 = d₂.2 := by rw [← h_val_idx d₁.1 h1a, ha2, h_val_idx d₂.2 h2b]
            have heq2 : d₁.2 = d₂.1 := by rw [← h_val_idx d₁.2 h1b, hb1', h_val_idx d₂.1 h2a]
            have hd1_dir : (d₂.2, d₂.1) ∈ annDirEdges D' := by
              rw [← heq1, ← heq2]; exact (List.mem_filter.mp hb₁).1
            have hd2_not : (d₂.2, d₂.1) ∉ annDirEdges D' :=
              @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb₂).2
            exact hd2_not hd1_dir
          · exact absurd (ha2.trans hb2'.symm) hne1
        have hBdryCard : (surf2BdryEdges N tris).card = L := by
          rw [← hBE_img, Finset.card_image_of_injOn hBE_inj, hBE_card]
        have hFiberCard : ∀ e ∈ surf2Edges N tris,
            (DE.filter (fun d => φ d = e)).card =
              (tris.filter (fun f => decide (e ⊆ f))).length := by
          intro e he
          rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1 with ⟨u, w, huw, rfl⟩
          let x : R3 := valD u
          let y : R3 := valD w
          have hxy : x ≠ y := fun h => huw (hInj_valD h)
          have hFibEq : DE.filter (fun d => φ d = {u, w}) =
              (DE.filter (fun d => d = (x, y))) ∪ (DE.filter (fun d => d = (y, x))) := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hd, hφ⟩
              obtain ⟨h1, h2, hne⟩ := hDE_dist d hd
              have hm1 : idxD d.1 ∈ ({u, w} : Finset (Fin N)) := by rw [← hφ]; simp [φ]
              have hm2 : idxD d.2 ∈ ({u, w} : Finset (Fin N)) := by rw [← hφ]; simp [φ]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
              rcases hm1 with ha1 | ha2 <;> rcases hm2 with hb1 | hb2
              · exact absurd (ha1.trans hb1.symm) hne
              · left; refine ⟨hd, Prod.ext ?_ ?_⟩
                · rw [← h_val_idx d.1 h1, ha1]
                · rw [← h_val_idx d.2 h2, hb2]
              · right; refine ⟨hd, Prod.ext ?_ ?_⟩
                · rw [← h_val_idx d.1 h1, ha2]
                · rw [← h_val_idx d.2 h2, hb1]
              · exact absurd (ha2.trans hb2.symm) hne
            · rintro (⟨hd, rfl⟩ | ⟨hd, rfl⟩)
              · exact ⟨hd, by simp [φ, x, y, h_idx_val]⟩
              · exact ⟨hd, by simp [φ, x, y, h_idx_val, Finset.pair_comm]⟩
          have hDisjFib : Disjoint (DE.filter (fun d => d = (x, y)))
              (DE.filter (fun d => d = (y, x))) := by
            rw [Finset.disjoint_left]
            intro d hd1 hd2
            have h1 := (Finset.mem_filter.mp hd1).2
            have h2 := (Finset.mem_filter.mp hd2).2
            exact hxy (Prod.mk.inj (h1.symm.trans h2)).1
          have hSingleCard : ∀ p : R3 × R3,
              (DE.filter (fun d => d = p)).card = if p ∈ annDirEdges D' then 1 else 0 := by
            intro p
            by_cases hp : p ∈ annDirEdges D'
            · rw [if_pos hp]
              have hS : DE.filter (fun d => d = p) = {p} := by
                ext d; simp only [DE, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
                exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
              rw [hS, Finset.card_singleton]
            · rw [if_neg hp]
              have hS : DE.filter (fun d => d = p) = ∅ := by
                ext d; simp only [DE, Finset.mem_filter, List.mem_toFinset]
                constructor
                · rintro ⟨hd, rfl⟩; exact absurd hd hp
                · intro h; simp at h
              rw [hS, Finset.card_empty]
          rw [hFibEq, Finset.card_union_of_disjoint hDisjFib,
              hSingleCard (x, y), hSingleCard (y, x), hEdgeMult u w huw]
        let E_set := surf2Edges N tris
        let B_set := surf2BdryEdges N tris
        have hB_sub_E : B_set ⊆ E_set := Finset.filter_subset _ _
        have hSumFib := Finset.card_eq_sum_card_fiberwise hMaps_DE
        change DE.card = ∑ b ∈ E_set, (DE.filter (fun a => φ a = b)).card at hSumFib
        rw [← Finset.sdiff_union_of_subset hB_sub_E,
            Finset.sum_union disjoint_sdiff_self_left] at hSumFib
        have hSumInt : ∑ e ∈ E_set \ B_set, (DE.filter (fun d => φ d = e)).card =
            (E_set \ B_set).card * 2 := by
          have hCongr : ∑ e ∈ E_set \ B_set, (DE.filter (fun d => φ d = e)).card =
              ∑ _e ∈ E_set \ B_set, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            obtain ⟨heE, heNB⟩ := Finset.mem_sdiff.mp he
            rw [hFiberCard e heE]
            rcases hConj4 e heE with h1 | h2
            · exfalso; exact heNB (Finset.mem_filter.mpr ⟨heE, h1⟩)
            · exact h2
          rw [hCongr, Finset.sum_const, smul_eq_mul]
        have hSumBdry : ∑ e ∈ B_set, (DE.filter (fun d => φ d = e)).card = B_set.card := by
          have hCongr : ∑ e ∈ B_set, (DE.filter (fun d => φ d = e)).card = ∑ _e ∈ B_set, 1 := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [hFiberCard e (hB_sub_E he)]
            exact (Finset.mem_filter.mp he).2
          rw [hCongr, Finset.sum_const, smul_eq_mul, mul_one]
        have hCardSplit : (E_set \ B_set).card + B_set.card = E_set.card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
              Finset.sdiff_union_of_subset hB_sub_E]
        rw [hDE_card, hSumInt, hSumBdry, hBdryCard] at hSumFib
        rw [hBdryCard] at hCardSplit
        have hVertCard : (surf2Verts N tris).card = N := by
          rw [hSurf2Verts_univ, Finset.card_univ, Fintype.card_fin]
        have hTrisLen : tris.length = D'.length := List.length_map _
        have hChiUnfold : (D'.length : ℤ) + (L : ℤ) - 2 * (N : ℤ) = -2 := by
          dsimp only [annNegTwoChi] at hChi_D'
          rwa [hBdry_len] at hChi_D'
        rw [hVertCard, hTrisLen]
        change (N : ℤ) - (E_set.card : ℤ) + (D'.length : ℤ) = 1
        omega
      have hGetEq : ∀ {α : Type} (Q : List α) {i j : ℕ} (hi : i < Q.length) (hj : j < Q.length),
          i = j → Q[i]'hi = Q[j]'hj := by
        rintro α Q i _ _ _ rfl; rfl
      have hConj5 : ∀ v ∈ surf2Verts N tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
        intro v _
        let x : R3 := valD v
        have hx_V' : x ∈ V' := List.getElem_mem v.isLt
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        have hLkEdges_eq : lkEdges =
            (annLinkArrows D' x).map (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N))) := by
          dsimp only [lkEdges, tris]
          rw [List.filter_map, List.map_map]
          have hAux : ∀ K : List AnnTri3, (∀ t ∈ K, t ∈ D') →
              (K.filter ((fun f => decide (v ∈ f)) ∘ triSetOf)).map ((fun f => f \ {v}) ∘ triSetOf) =
                (annLinkArrows K x).map (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N))) := by
            intro K hK
            induction K with
            | nil => rfl
            | cons t ts ih =>
              have ht : t ∈ D' := hK t (by simp)
              have ih' := ih (fun t' ht' => hK t' (List.mem_cons_of_mem _ ht'))
              obtain ⟨h1, h2, h3⟩ := hTri_in_V' t ht
              obtain ⟨hd12, hd23, hd31⟩ := hTri_dist t ht
              have hn12 : idxD t.1 ≠ idxD t.2.1 :=
                fun h => hd12 (by rw [← h_val_idx t.1 h1, h, h_val_idx t.2.1 h2])
              have hn23 : idxD t.2.1 ≠ idxD t.2.2 :=
                fun h => hd23 (by rw [← h_val_idx t.2.1 h2, h, h_val_idx t.2.2 h3])
              have hn13 : idxD t.1 ≠ idxD t.2.2 :=
                fun h => hd31.symm (by rw [← h_val_idx t.1 h1, h, h_val_idx t.2.2 h3])
              dsimp only [annLinkArrows] at ih' ⊢
              rw [List.filterMap_cons]
              by_cases hx1 : x = t.1
              · have hv_eq : v = idxD t.1 := (hIdx_eq_iff v t.1 h1).mpr hx1
                have hv_mem : decide (v ∈ triSetOf t) = true :=
                  decide_eq_true ((hMem_triSetOf t ht v).mpr (Or.inl hx1))
                have hsdiff : triSetOf t \ {v} = {idxD t.2.1, idxD t.2.2} := by
                  ext u; simp only [triSetOf, hv_eq, Finset.mem_sdiff, Finset.mem_insert,
                    Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hne⟩
                    · exact absurd rfl hne
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inr (Or.inl rfl), hn12.symm⟩
                    · exact ⟨Or.inr (Or.inr rfl), hn13.symm⟩
                rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) hx1),
                    List.filter_cons_of_pos (by simpa using hv_mem), List.map_cons, List.map_cons]
                simp only [Function.comp_apply, hsdiff, ih']
              · rw [if_neg (@decide_eq_false _ (Classical.propDecidable _) hx1 ▸ Bool.false_ne_true)]
                by_cases hx2 : x = t.2.1
                · have hv_eq : v = idxD t.2.1 := (hIdx_eq_iff v t.2.1 h2).mpr hx2
                  have hv_mem : decide (v ∈ triSetOf t) = true :=
                    decide_eq_true ((hMem_triSetOf t ht v).mpr (Or.inr (Or.inl hx2)))
                  have hsdiff : triSetOf t \ {v} = {idxD t.2.2, idxD t.1} := by
                    ext u; simp only [triSetOf, hv_eq, Finset.mem_sdiff, Finset.mem_insert,
                      Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl | rfl, hne⟩
                      · exact Or.inr rfl
                      · exact absurd rfl hne
                      · exact Or.inl rfl
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inr (Or.inr rfl), hn23.symm⟩
                      · exact ⟨Or.inl rfl, hn12⟩
                  rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) hx2),
                      List.filter_cons_of_pos (by simpa using hv_mem), List.map_cons, List.map_cons]
                  simp only [Function.comp_apply, hsdiff, ih']
                · rw [if_neg (@decide_eq_false _ (Classical.propDecidable _) hx2 ▸ Bool.false_ne_true)]
                  by_cases hx3 : x = t.2.2
                  · have hv_eq : v = idxD t.2.2 := (hIdx_eq_iff v t.2.2 h3).mpr hx3
                    have hv_mem : decide (v ∈ triSetOf t) = true :=
                      decide_eq_true ((hMem_triSetOf t ht v).mpr (Or.inr (Or.inr hx3)))
                    have hsdiff : triSetOf t \ {v} = {idxD t.1, idxD t.2.1} := by
                      ext u; simp only [triSetOf, hv_eq, Finset.mem_sdiff, Finset.mem_insert,
                        Finset.mem_singleton]
                      constructor
                      · rintro ⟨rfl | rfl | rfl, hne⟩
                        · exact Or.inl rfl
                        · exact Or.inr rfl
                        · exact absurd rfl hne
                      · rintro (rfl | rfl)
                        · exact ⟨Or.inl rfl, hn13⟩
                        · exact ⟨Or.inr (Or.inl rfl), hn23⟩
                    rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) hx3),
                        List.filter_cons_of_pos (by simpa using hv_mem), List.map_cons, List.map_cons]
                    simp only [Function.comp_apply, hsdiff, ih']
                  · have hv_nmem : ¬ (v ∈ triSetOf t) := by
                      rw [hMem_triSetOf t ht v]; push_neg; exact ⟨hx1, hx2, hx3⟩
                    rw [if_neg (@decide_eq_false _ (Classical.propDecidable _) hx3 ▸ Bool.false_ne_true),
                        List.filter_cons_of_neg (by simp [hv_nmem])]
                    exact ih'
          exact hAux D' (fun _ h => h)
        have hLkDeg_eq : ∀ u : Fin N, u ≠ v →
            (lkEdges.filter (fun s => decide (u ∈ s))).length =
              (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
          intro u huv
          dsimp only [lkEdges]
          rw [List.filter_map, List.length_map, List.filter_filter]
          congr 2
          ext f
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
            Finset.singleton_subset_iff]
          exact ⟨fun ⟨⟨huf, _⟩, hvf⟩ => ⟨hvf, huf⟩, fun ⟨hvf, huf⟩ => ⟨⟨huf, huv⟩, hvf⟩⟩
        have hArrow_in_V' : ∀ p ∈ annLinkArrows D' x, p.1 ∈ V' ∧ p.2 ∈ V' := by
          intro p hp
          dsimp only [annLinkArrows] at hp
          rcases List.mem_filterMap.mp hp with ⟨t, ht, hopt⟩
          obtain ⟨h1, h2, h3⟩ := hTri_in_V' t ht
          by_cases c1 : @decide (x = t.1) (Classical.propDecidable _) = true
          · rw [if_pos c1] at hopt; injection hopt with hp_eq; subst hp_eq; exact ⟨h2, h3⟩
          · rw [if_neg c1] at hopt
            by_cases c2 : @decide (x = t.2.1) (Classical.propDecidable _) = true
            · rw [if_pos c2] at hopt; injection hopt with hp_eq; subst hp_eq; exact ⟨h3, h1⟩
            · rw [if_neg c2] at hopt
              by_cases c3 : @decide (x = t.2.2) (Classical.propDecidable _) = true
              · rw [if_pos c3] at hopt; injection hopt with hp_eq; subst hp_eq; exact ⟨h1, h2⟩
              · rw [if_neg c3] at hopt; simp at hopt
        have hRel_symm : ∀ {R : Fin N → Fin N → Prop}, (∀ a b, R a b → R b a) →
            ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
          intro R hsym a b h
          refine Relation.ReflTransGen.head_induction_on h Relation.ReflTransGen.refl ?_
          intro p q hpq _ ih
          exact Relation.ReflTransGen.tail ih (hsym p q hpq)
        obtain ⟨us', hus'_nodup, hx_notin, hFan⟩ := hOri_D'.2.2.2.2 x hx_V'
        rcases hFan with ⟨h3_M, hPerm_cyc⟩ | ⟨h2_M, hPerm_lin⟩
        · have hus'_in_V' : ∀ z ∈ us', z ∈ V' := by
            intro z hz
            rcases List.mem_iff_getElem.mp hz with ⟨k, hk, rfl⟩
            have hmem : (us'[k], us'[(k + 1) % us'.length]'(Nat.mod_lt _ (by omega))) ∈
                annLinkArrows D' x := by
              apply hPerm_cyc.symm.subset
              rw [List.mem_map]
              exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
            exact (hArrow_in_V' _ hmem).1
          let us : List (Fin N) := us'.map idxD
          let M : ℕ := us.length
          have hM_eq : M = us'.length := List.length_map _
          have h3_M' : 3 ≤ M := by omega
          have hM_pos : 0 < M := by omega
          have hus_map : us.map valD = us' := by
            apply List.ext_getElem
            · simp [us]
            · intro k hk1 hk2
              simp only [us, List.getElem_map]
              exact h_val_idx us'[k] (hus'_in_V' us'[k] (List.getElem_mem hk2))
          have hus_nodup : us.Nodup := by
            apply List.Nodup.of_map valD; rwa [hus_map]
          have hv_notin_us : v ∉ us := by
            intro hv_in; apply hx_notin; rw [← hus_map]; exact List.mem_map_of_mem hv_in
          let cycEdgesLk : List (Finset (Fin N)) :=
            (List.finRange M).map fun i =>
              ({us[i.val]'i.isLt, us[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N))
          have hPerm_lk : lkEdges.Perm cycEdgesLk := by
            rw [hLkEdges_eq]
            have hm := hPerm_cyc.map (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N)))
            have hRHS : (((List.finRange us'.length).map fun i =>
                  (us'[i.val]'i.isLt,
                   us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map
                  (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N)))) = cycEdgesLk := by
              apply List.ext_getElem
              · simp [cycEdgesLk, M, hM_eq]
              · intro k hk1 hk2
                simp only [cycEdgesLk, List.getElem_map, List.getElem_finRange]
                congr 1
                · simp [us]
                · congr 1
                  simp only [us, List.getElem_map]
                  congr 1
                  exact hGetEq us' _ _ (by simp [M, hM_eq])
            rwa [hRHS] at hm
          have hLkVerts_iff : ∀ u : Fin N, u ∈ lkVerts ↔ u ∈ us := by
            intro u
            simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨s, hs, hus_s⟩
              have hs' := hPerm_lk.subset hs
              dsimp only [cycEdgesLk] at hs'
              rcases List.mem_map.mp hs' with ⟨i, _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hus_s
              rcases hus_s with rfl | rfl <;> exact List.getElem_mem _
            · intro hu_us
              rcases List.mem_iff_getElem.mp hu_us with ⟨k, hk, rfl⟩
              refine ⟨{us[k], us[(k + 1) % M]'(Nat.mod_lt _ hM_pos)}, ?_, by simp⟩
              apply hPerm_lk.symm.subset
              dsimp only [cycEdgesLk]; rw [List.mem_map]
              exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
          have hConn_lk : IsSimpleGraphConn lkVerts lkEdges := by
            refine ⟨⟨us[0]'hM_pos, (hLkVerts_iff _).mpr (List.getElem_mem hM_pos)⟩, ?_⟩
            have hFrom0 : ∀ k : ℕ, (hk : k < M) →
                Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c)
                  (us[0]'hM_pos) (us[k]'hk) := by
              intro k; induction k with
              | zero => intro _; exact Relation.ReflTransGen.refl
              | succ k ih =>
                intro hk1
                have hk : k < M := Nat.lt_of_succ_lt hk1
                have hmod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1
                have hmem : ({us[k]'hk, us[k + 1]'hk1} : Finset (Fin N)) ∈ lkEdges := by
                  apply hPerm_lk.symm.subset
                  dsimp only [cycEdgesLk]; rw [List.mem_map]
                  refine ⟨⟨k, hk⟩, List.mem_finRange _, ?_⟩
                  congr 1; congr 1; exact hGetEq us _ _ hmod
                exact Relation.ReflTransGen.tail (ih hk) ⟨_, hmem, by simp, by simp⟩
            intro u hu w hw
            rcases List.mem_iff_getElem.mp ((hLkVerts_iff u).mp hu) with ⟨ku, hku, rfl⟩
            rcases List.mem_iff_getElem.mp ((hLkVerts_iff w).mp hw) with ⟨kw, hkw, rfl⟩
            exact Relation.ReflTransGen.trans
              (hRel_symm (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) (hFrom0 ku hku))
              (hFrom0 kw hkw)
          have hDeg2_all : ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
            intro u hu
            rcases List.mem_iff_getElem.mp ((hLkVerts_iff u).mp hu) with ⟨k, hk, rfl⟩
            rw [(hPerm_lk.filter _).length_eq]
            dsimp only [cycEdgesLk]
            rw [List.filter_map, List.length_map]
            dsimp only [Function.comp_def]
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
            let idx1 : Fin M := ⟨k, hk⟩
            let idx2 : Fin M := ⟨(k + M - 1) % M, Nat.mod_lt _ hM_pos⟩
            have hne_idx : idx1 ≠ idx2 := by
              intro hEq
              have hval : k = (k + M - 1) % M := congrArg Fin.val hEq
              by_cases hk0 : k = 0
              · subst hk0
                have hm : (0 + M - 1) % M = M - 1 := by
                  rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                omega
              · have hm : (k + M - 1) % M = k - 1 := by
                  have heq : k + M - 1 = (k - 1) + M := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
            have hSetEq : ((List.finRange M).filter (fun i : Fin M =>
                decide (us[k]'hk ∈ ({us[i.val]'i.isLt,
                  us[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N))))).toFinset =
                {idx1, idx2} := by
              ext i
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
                hus_nodup.getElem_inj_iff, Fin.ext_iff, idx1, idx2]
              constructor
              · rintro (hEq | hEq)
                · exact Or.inl hEq.symm
                · right
                  rcases lt_or_eq_of_le (by omega : i.val + 1 ≤ M) with hi_lt | hi_eq
                  · rw [Nat.mod_eq_of_lt hi_lt] at hEq
                    have heq : k + M - 1 = i.val + M := by omega
                    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                  · rw [hi_eq, Nat.mod_self] at hEq
                    subst hEq
                    have hm : (0 + M - 1) % M = M - 1 := by
                      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                    omega
              · rintro (hEq | hEq)
                · exact Or.inl hEq.symm
                · right
                  by_cases hk0 : k = 0
                  · subst hk0
                    have hm : (0 + M - 1) % M = M - 1 := by
                      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hm] at hEq
                    have hi1 : i.val + 1 = M := by omega
                    rw [hi1, Nat.mod_self]
                  · have hm : (k + M - 1) % M = k - 1 := by
                      have heq : k + M - 1 = (k - 1) + M := by omega
                      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [hm] at hEq
                    have hi1 : i.val + 1 = k := by omega
                    rw [hi1, Nat.mod_eq_of_lt hk]
            rw [hSetEq, Finset.card_pair hne_idx]
          have hNoBdry_v : ¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e := by
            rintro ⟨e, he, hve⟩
            obtain ⟨he_ed, hlen1⟩ := Finset.mem_filter.mp he
            rcases Finset.mem_filter.mp he_ed with ⟨_, hcard2, f, hf, hef⟩
            rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with rfl | rfl
            · have hb_lk : b ∈ lkVerts := by
                simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨f \ {v}, ?_, Finset.mem_sdiff.mpr ⟨hef (by simp), by simp [hab.symm]⟩⟩
                dsimp only [lkEdges]; rw [List.mem_map]
                exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true (hef (by simp))⟩, rfl⟩
              have hd2 := hDeg2_all b hb_lk
              rw [hLkDeg_eq b hab.symm, hlen1] at hd2
              omega
            · have ha_lk : a ∈ lkVerts := by
                simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨f \ {v}, ?_, Finset.mem_sdiff.mpr ⟨hef (by simp), by simp [hab]⟩⟩
                dsimp only [lkEdges]; rw [List.mem_map]
                exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true (hef (by simp))⟩, rfl⟩
              have hd2 := hDeg2_all a ha_lk
              rw [hLkDeg_eq a hab, Finset.pair_comm v a, hlen1] at hd2
              omega
          exact ⟨hConn_lk, fun h => False.elim (hNoBdry_v h), fun _ => hDeg2_all⟩
        · have hus'_in_V' : ∀ z ∈ us', z ∈ V' := by
            intro z hz
            rcases List.mem_iff_getElem.mp hz with ⟨k, hk, rfl⟩
            by_cases hk0 : k = 0
            · subst hk0
              have hmem : (us'[0]'(by omega), us'[1]'(by omega)) ∈ annLinkArrows D' x := by
                apply hPerm_lin.symm.subset; rw [List.mem_map]
                exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
              exact (hArrow_in_V' _ hmem).1
            · have hmem : (us'[k - 1]'(by omega), us'[k]'hk) ∈ annLinkArrows D' x := by
                apply hPerm_lin.symm.subset; rw [List.mem_map]
                refine ⟨⟨k - 1, by omega⟩, List.mem_finRange _, ?_⟩
                dsimp only
                congr 1; exact hGetEq us' _ _ (by omega)
              exact (hArrow_in_V' _ hmem).2
          let us : List (Fin N) := us'.map idxD
          let M : ℕ := us.length
          have hM_eq : M = us'.length := List.length_map _
          have h2_M' : 2 ≤ M := by omega
          have hM_pos : 0 < M := by omega
          have hus_map : us.map valD = us' := by
            apply List.ext_getElem
            · simp [us]
            · intro k hk1 hk2
              simp only [us, List.getElem_map]
              exact h_val_idx us'[k] (hus'_in_V' us'[k] (List.getElem_mem hk2))
          have hus_nodup : us.Nodup := by
            apply List.Nodup.of_map valD; rwa [hus_map]
          have hv_notin_us : v ∉ us := by
            intro hv_in; apply hx_notin; rw [← hus_map]; exact List.mem_map_of_mem hv_in
          let linEdgesLk : List (Finset (Fin N)) :=
            (List.finRange (M - 1)).map fun i =>
              ({us[i.val]'(by omega), us[i.val + 1]'(by omega)} : Finset (Fin N))
          have hPerm_lk : lkEdges.Perm linEdgesLk := by
            rw [hLkEdges_eq]
            have hm := hPerm_lin.map (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N)))
            have hRHS : (((List.finRange (us'.length - 1)).map fun i =>
                  (us'[i.val]'(by omega), us'[i.val + 1]'(by omega))).map
                  (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N)))) = linEdgesLk := by
              apply List.ext_getElem
              · simp [linEdgesLk, M, hM_eq]
              · intro k hk1 hk2
                simp [linEdgesLk, us]
            rwa [hRHS] at hm
          have hLkVerts_iff : ∀ u : Fin N, u ∈ lkVerts ↔ u ∈ us := by
            intro u
            simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨s, hs, hus_s⟩
              have hs' := hPerm_lk.subset hs
              dsimp only [linEdgesLk] at hs'
              rcases List.mem_map.mp hs' with ⟨i, _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hus_s
              rcases hus_s with rfl | rfl <;> exact List.getElem_mem _
            · intro hu_us
              rcases List.mem_iff_getElem.mp hu_us with ⟨k, hk, rfl⟩
              by_cases hk0 : k = 0
              · subst hk0
                refine ⟨{us[0]'(by omega), us[1]'(by omega)}, ?_, by simp⟩
                apply hPerm_lk.symm.subset
                dsimp only [linEdgesLk]; rw [List.mem_map]
                exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
              · refine ⟨{us[k - 1]'(by omega), us[k]'hk}, ?_, by simp⟩
                apply hPerm_lk.symm.subset
                dsimp only [linEdgesLk]; rw [List.mem_map]
                refine ⟨⟨k - 1, by omega⟩, List.mem_finRange _, ?_⟩
                dsimp only; congr 1; congr 1; exact hGetEq us _ _ (by omega)
          have hConn_lk : IsSimpleGraphConn lkVerts lkEdges := by
            refine ⟨⟨us[0]'hM_pos, (hLkVerts_iff _).mpr (List.getElem_mem hM_pos)⟩, ?_⟩
            have hFrom0 : ∀ k : ℕ, (hk : k < M) →
                Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c)
                  (us[0]'hM_pos) (us[k]'hk) := by
              intro k; induction k with
              | zero => intro _; exact Relation.ReflTransGen.refl
              | succ k ih =>
                intro hk1
                have hk : k < M := Nat.lt_of_succ_lt hk1
                have hmem : ({us[k]'hk, us[k + 1]'hk1} : Finset (Fin N)) ∈ lkEdges := by
                  apply hPerm_lk.symm.subset
                  dsimp only [linEdgesLk]; rw [List.mem_map]
                  exact ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩
                exact Relation.ReflTransGen.tail (ih hk) ⟨_, hmem, by simp, by simp⟩
            intro u hu w hw
            rcases List.mem_iff_getElem.mp ((hLkVerts_iff u).mp hu) with ⟨ku, hku, rfl⟩
            rcases List.mem_iff_getElem.mp ((hLkVerts_iff w).mp hw) with ⟨kw, hkw, rfl⟩
            exact Relation.ReflTransGen.trans
              (hRel_symm (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) (hFrom0 ku hku))
              (hFrom0 kw hkw)
          have hDeg_lin : ∀ k : ℕ, (hk : k < M) →
              (lkEdges.filter (fun s => decide (us[k]'hk ∈ s))).length =
                if k = 0 ∨ k = M - 1 then 1 else 2 := by
            intro k hk
            rw [(hPerm_lk.filter _).length_eq]
            dsimp only [linEdgesLk]
            rw [List.filter_map, List.length_map]
            dsimp only [Function.comp_def]
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (M - 1)).filter _)]
            by_cases hk0 : k = 0
            · subst hk0
              rw [if_pos (Or.inl rfl)]
              have hSetEq : ((List.finRange (M - 1)).filter (fun i : Fin (M - 1) =>
                  decide (us[0]'hk ∈ ({us[i.val]'(by omega),
                    us[i.val + 1]'(by omega)} : Finset (Fin N))))).toFinset =
                  {⟨0, by omega⟩} := by
                ext i
                simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                  decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
                  hus_nodup.getElem_inj_iff, Fin.ext_iff]
                omega
              rw [hSetEq, Finset.card_singleton]
            · by_cases hkM : k = M - 1
              · rw [if_pos (Or.inr hkM)]
                have hSetEq : ((List.finRange (M - 1)).filter (fun i : Fin (M - 1) =>
                    decide (us[k]'hk ∈ ({us[i.val]'(by omega),
                      us[i.val + 1]'(by omega)} : Finset (Fin N))))).toFinset =
                    {⟨M - 2, by omega⟩} := by
                  ext i
                  have hi_lt : i.val < M - 1 := i.isLt
                  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                    decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
                    hus_nodup.getElem_inj_iff, Fin.ext_iff]
                  omega
                rw [hSetEq, Finset.card_singleton]
              · rw [if_neg (by push_neg; exact ⟨hk0, hkM⟩)]
                let i1 : Fin (M - 1) := ⟨k - 1, by omega⟩
                let i2 : Fin (M - 1) := ⟨k, by omega⟩
                have hne_i : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
                have hSetEq : ((List.finRange (M - 1)).filter (fun i : Fin (M - 1) =>
                    decide (us[k]'hk ∈ ({us[i.val]'(by omega),
                      us[i.val + 1]'(by omega)} : Finset (Fin N))))).toFinset =
                    {i1, i2} := by
                  ext i
                  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                    decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
                    hus_nodup.getElem_inj_iff, Fin.ext_iff, i1, i2]
                  omega
                rw [hSetEq, Finset.card_pair hne_i]
          have hDeg1_set : lkVerts.filter (fun u =>
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              {us[0]'hM_pos, us[M - 1]'(by omega)} := by
            ext u
            simp only [Finset.mem_filter, hLkVerts_iff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hu_us, hdeg1⟩
              rcases List.mem_iff_getElem.mp hu_us with ⟨k, hk, rfl⟩
              rw [hDeg_lin k hk] at hdeg1
              by_cases hcond : k = 0 ∨ k = M - 1
              · rcases hcond with rfl | hkM
                · exact Or.inl rfl
                · exact Or.inr (hGetEq us _ _ hkM)
              · rw [if_neg hcond] at hdeg1; omega
            · rintro (rfl | rfl)
              · exact ⟨List.getElem_mem hM_pos, by rw [hDeg_lin 0 hM_pos, if_pos (Or.inl rfl)]⟩
              · exact ⟨List.getElem_mem _, by rw [hDeg_lin (M - 1) (by omega), if_pos (Or.inr rfl)]⟩
          have hCard_deg1 : (lkVerts.filter (fun u =>
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
            have hne_ends : us[0]'hM_pos ≠ us[M - 1]'(by omega) := by
              intro hEq
              have := (hus_nodup.getElem_inj_iff).mp hEq
              omega
            rw [hDeg1_set, Finset.card_pair hne_ends]
          have hDeg_1or2 : ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
            intro u hu
            rcases List.mem_iff_getElem.mp ((hLkVerts_iff u).mp hu) with ⟨k, hk, rfl⟩
            rw [hDeg_lin k hk]
            split_ifs
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hHasBdry_v : ∃ e ∈ surf2BdryEdges N tris, v ∈ e := by
            let u₀ : Fin N := us[0]'hM_pos
            have hu₀_ne : u₀ ≠ v := fun h => hv_notin_us (h ▸ List.getElem_mem hM_pos)
            have hs₀_mem : ({us[0]'hM_pos, us[1]'(by omega)} : Finset (Fin N)) ∈ lkEdges := by
              apply hPerm_lk.symm.subset
              dsimp only [linEdgesLk]; rw [List.mem_map]
              exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
            dsimp only [lkEdges] at hs₀_mem
            rcases List.mem_map.mp hs₀_mem with ⟨f₀, hf₀_filt, hf₀_eq⟩
            obtain ⟨hf₀_mem, hv_f₀_dec⟩ := List.mem_filter.mp hf₀_filt
            have hv_f₀ : v ∈ f₀ := of_decide_eq_true hv_f₀_dec
            have hu₀_f₀ : u₀ ∈ f₀ := by
              have hu₀_sdiff : u₀ ∈ f₀ \ {v} := by rw [hf₀_eq]; simp [u₀]
              exact (Finset.mem_sdiff.mp hu₀_sdiff).1
            refine ⟨{v, u₀}, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pair hu₀_ne.symm, f₀, hf₀_mem, ?_⟩, ?_⟩, by simp⟩
            · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨hv_f₀, hu₀_f₀⟩
            · rw [← hLkDeg_eq u₀ hu₀_ne]
              dsimp only [u₀]
              rw [hDeg_lin 0 hM_pos, if_pos (Or.inl rfl)]
          exact ⟨hConn_lk, fun _ => ⟨hCard_deg1, hDeg_1or2⟩, fun h => False.elim (h hHasBdry_v)⟩
      have hConj6 : IsSimpleGraphConn (surf2Verts N tris) tris := by
        rw [hSurf2Verts_univ]
        refine ⟨⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩, ?_⟩
        intro u _ w _
        have hu_V' : valD u ∈ V' := List.getElem_mem u.isLt
        have hw_V' : valD w ∈ V' := List.getElem_mem w.isLt
        have hWalk := hConn_D' (valD u) hu_V' (valD w) hw_V'
        have hLift : ∀ a : R3,
            Relation.ReflTransGen
              (fun x y => (x, y) ∈ annDirEdges D' ∨ (y, x) ∈ annDirEdges D') a (valD w) →
            a ∈ V' →
            Relation.ReflTransGen (fun x y => ∃ c ∈ tris, x ∈ c ∧ y ∈ c) (idxD a) w := by
          intro a haWalk
          refine Relation.ReflTransGen.head_induction_on haWalk ?_ ?_
          · intro _; simpa only [h_idx_val w] using Relation.ReflTransGen.refl
          · intro p q hpq _ ih hp_V'
            have hStep : (∃ c ∈ tris, idxD p ∈ c ∧ idxD q ∈ c) ∧ q ∈ V' := by
              rcases hpq with h1 | h2
              · obtain ⟨_, hq_V'⟩ := hDir_in_V' p q h1
                dsimp only [annDirEdges] at h1
                rcases List.mem_flatMap.mp h1 with ⟨t, ht, hmem⟩
                refine ⟨⟨triSetOf t, List.mem_map_of_mem ht, ?_, ?_⟩, hq_V'⟩
                · rw [hMem_triSetOf t ht (idxD p), h_val_idx p hp_V']
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> tauto
                · rw [hMem_triSetOf t ht (idxD q), h_val_idx q hq_V']
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, hq⟩ <;> tauto
              · obtain ⟨hq_V', _⟩ := hDir_in_V' q p h2
                dsimp only [annDirEdges] at h2
                rcases List.mem_flatMap.mp h2 with ⟨t, ht, hmem⟩
                refine ⟨⟨triSetOf t, List.mem_map_of_mem ht, ?_, ?_⟩, hq_V'⟩
                · rw [hMem_triSetOf t ht (idxD p), h_val_idx p hp_V']
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ <;> tauto
                · rw [hMem_triSetOf t ht (idxD q), h_val_idx q hq_V']
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ <;> tauto
            exact Relation.ReflTransGen.head hStep.1 (ih hStep.2)
        simpa only [h_idx_val u] using hLift (valD u) hWalk hu_V'
      have hCyc_pos : 0 < cyc.length := by rw [hCyc_len]; exact hL_pos
      have hBdry_cyc_iff : ∀ e : Finset (Fin N),
          e ∈ surf2BdryEdges N tris ↔
            ∃ k : Fin cyc.length,
              e = {cyc[k.val]'k.isLt,
                   cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ hCyc_pos)} := by
        intro e
        constructor
        · intro he
          have he_ed : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he).1
          rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he_ed).2.1 with ⟨u, w, huw, rfl⟩
          rcases (hBdryEdge_char u w huw).mp he with h1 | h2
          · have hrev := hBdry_D'.subset h1
            dsimp only [compRevCycEdges, compCycEdges] at hrev
            rw [List.mem_map] at hrev
            rcases hrev with ⟨p, hp, hp_eq⟩
            rw [List.mem_map] at hp
            rcases hp with ⟨i, _, hi_eq⟩
            have h_u : valD u = P_cap[(i.val + 1) % L]'(Nat.mod_lt _ hL_pos) := by
              have := (Prod.mk.inj hp_eq).1.symm; rw [← hi_eq] at this; exact this
            have h_w : valD w = P_cap[i.val]'i.isLt := by
              have := (Prod.mk.inj hp_eq).2.symm; rw [← hi_eq] at this; exact this
            refine ⟨⟨i.val, by rw [hCyc_len]; exact i.isLt⟩, ?_⟩
            have hu_eq : u = cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hCyc_pos) := by
              apply hInj_valD
              rw [h_u]
              simp only [cyc, List.getElem_map]
              rw [h_val_idx _ (hP_in_V' _ (List.getElem_mem _))]
              exact hGetEq P_cap _ _ (by rw [hCyc_len])
            have hw_eq : w = cyc[i.val]'(by rw [hCyc_len]; exact i.isLt) := by
              apply hInj_valD
              rw [h_w]
              simp only [cyc, List.getElem_map]
              exact (h_val_idx _ (hP_in_V' _ (List.getElem_mem _))).symm
            rw [hu_eq, hw_eq, Finset.pair_comm]
          · have hrev := hBdry_D'.subset h2
            dsimp only [compRevCycEdges, compCycEdges] at hrev
            rw [List.mem_map] at hrev
            rcases hrev with ⟨p, hp, hp_eq⟩
            rw [List.mem_map] at hp
            rcases hp with ⟨i, _, hi_eq⟩
            have h_w : valD w = P_cap[(i.val + 1) % L]'(Nat.mod_lt _ hL_pos) := by
              have := (Prod.mk.inj hp_eq).1.symm; rw [← hi_eq] at this; exact this
            have h_u : valD u = P_cap[i.val]'i.isLt := by
              have := (Prod.mk.inj hp_eq).2.symm; rw [← hi_eq] at this; exact this
            refine ⟨⟨i.val, by rw [hCyc_len]; exact i.isLt⟩, ?_⟩
            have hu_eq : u = cyc[i.val]'(by rw [hCyc_len]; exact i.isLt) := by
              apply hInj_valD
              rw [h_u]
              simp only [cyc, List.getElem_map]
              exact (h_val_idx _ (hP_in_V' _ (List.getElem_mem _))).symm
            have hw_eq : w = cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hCyc_pos) := by
              apply hInj_valD
              rw [h_w]
              simp only [cyc, List.getElem_map]
              rw [h_val_idx _ (hP_in_V' _ (List.getElem_mem _))]
              exact hGetEq P_cap _ _ (by rw [hCyc_len])
            rw [hu_eq, hw_eq]
        · rintro ⟨k, rfl⟩
          let kval : ℕ := k.val
          have hkL : kval < L := by dsimp [kval]; rw [← hCyc_len]; exact k.isLt
          have hIdx_ne : kval ≠ (kval + 1) % cyc.length := by
            rw [hCyc_len]
            rcases lt_or_eq_of_le (by omega : kval + 1 ≤ L) with hlt | heq
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · rw [heq, Nat.mod_self]; omega
          have huw_ne : cyc[k.val]'k.isLt ≠ cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ hCyc_pos) :=
            fun h => hIdx_ne ((hCyc_nodup.getElem_inj_iff).mp h)
          apply (hBdryEdge_char _ _ huw_ne).mpr
          right
          apply hBdry_D'.symm.subset
          dsimp only [compRevCycEdges, compCycEdges]
          rw [List.mem_map]
          refine ⟨(P_cap[kval]'hkL, P_cap[(kval + 1) % L]'(Nat.mod_lt _ hL_pos)), ?_, ?_⟩
          · rw [List.mem_map]; exact ⟨⟨kval, hkL⟩, List.mem_finRange _, rfl⟩
          · dsimp only
            have hv1 : valD (cyc[k.val]'k.isLt) = P_cap[kval]'hkL := by
              simp only [cyc, List.getElem_map, kval]
              exact h_val_idx _ (hP_in_V' _ (List.getElem_mem hkL))
            have hv2 : valD (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ hCyc_pos)) =
                P_cap[(kval + 1) % L]'(Nat.mod_lt _ hL_pos) := by
              simp only [cyc, List.getElem_map]
              rw [h_val_idx _ (hP_in_V' _ (List.getElem_mem _))]
              apply hGetEq P_cap
              change (kval + 1) % cyc.length = (kval + 1) % L
              rw [hCyc_len]
            rw [hv1, hv2]
      have hWalk_mem_iff : ∀ v : Fin N, v ∈ cyc ↔ ∃ e ∈ surf2BdryEdges N tris, v ∈ e := by
        intro v
        constructor
        · intro hv
          rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
          exact ⟨{cyc[k]'hk, cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ hCyc_pos)},
            (hBdry_cyc_iff _).mpr ⟨⟨k, hk⟩, rfl⟩, by simp⟩
        · rintro ⟨e, he, hve⟩
          rcases (hBdry_cyc_iff e).mp he with ⟨k, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl <;> exact List.getElem_mem _
      have hConj7 : (surf2BdryEdges N tris).Nonempty :=
        ⟨{cyc[0]'hCyc_pos, cyc[(0 + 1) % cyc.length]'(Nat.mod_lt _ hCyc_pos)},
          (hBdry_cyc_iff _).mpr ⟨⟨0, hCyc_pos⟩, rfl⟩⟩
      have hConj8 : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
          ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v := by
        have hBdrySymm : ∀ {a b : Fin N},
            Relation.ReflTransGen (fun p q => ∃ e ∈ surf2BdryEdges N tris, p ∈ e ∧ q ∈ e) a b →
            Relation.ReflTransGen (fun p q => ∃ e ∈ surf2BdryEdges N tris, p ∈ e ∧ q ∈ e) b a := by
          intro a b h
          refine Relation.ReflTransGen.head_induction_on h Relation.ReflTransGen.refl ?_
          intro p q ⟨e, he, hp, hq⟩ _ ih
          exact Relation.ReflTransGen.tail ih ⟨e, he, hq, hp⟩
        have hFrom0 : ∀ k : ℕ, (hk : k < cyc.length) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e)
              (cyc[0]'hCyc_pos) (cyc[k]'hk) := by
          intro k; induction k with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ k ih =>
            intro hk1
            have hk : k < cyc.length := Nat.lt_of_succ_lt hk1
            have hmod : (k + 1) % cyc.length = k + 1 := Nat.mod_eq_of_lt hk1
            have hmem : ({cyc[k]'hk, cyc[k + 1]'hk1} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
              apply (hBdry_cyc_iff _).mpr
              refine ⟨⟨k, hk⟩, ?_⟩
              congr 1; congr 1; exact hGetEq cyc _ _ (hmod.symm)
            exact Relation.ReflTransGen.tail (ih hk) ⟨_, hmem, by simp, by simp⟩
        intro u hu v hv
        rcases List.mem_iff_getElem.mp ((hWalk_mem_iff u).mpr hu) with ⟨ku, hku, rfl⟩
        rcases List.mem_iff_getElem.mp ((hWalk_mem_iff v).mpr hv) with ⟨kv, hkv, rfl⟩
        exact Relation.ReflTransGen.trans (hBdrySymm (hFrom0 ku hku)) (hFrom0 kv hkv)
      have hTris_ne : tris ≠ [] := by
        intro hnil
        have : D'.length = 0 := by have := congrArg List.length hnil; simpa [tris] using this
        exact hD'_ne (List.eq_nil_of_length_eq_zero this)
      have hIsDisk : IsCombDisk2 N tris :=
        ⟨hTris_ne, hTris_nodup, hCard_tri, hConj4, hConj5, hConj6, hConj7, hConj8, hConj9⟩
      have hIsWalk : IsBdryCycleWalk2 N tris cyc :=
        ⟨by rw [hCyc_len]; exact hLen_P, hCyc_nodup, hWalk_mem_iff,
         fun k => (hBdry_cyc_iff _).mpr ⟨k, rfl⟩⟩
      exact ⟨N, valD, tris, cyc, hIsDisk, hIsWalk, hP_eq, hTri_car⟩
    have hNull : IsNullhomotopicLoopIn S (compPolyLoop (cyc.map valD)) := by
      have hTri_S : ∀ f ∈ tris, convexHull ℝ (valD '' (f : Set (Fin N))) ⊆ S :=
        fun f hf => (hTri_car f hf).trans hSub_S
      clear hCohom hEvenBetti K₂ D' D_cap P_cap hNe_K₂ hOri_K₂ hClosed_K₂ hConn_K₂
        hOri_D' hOri_Dcap hChi_Dcap hLen_P hNodup_P hBdry_Dcap hBdry_D' hPerm_K₂
        hInter_verts hSub_S hEss_P hg hChi_sum hConn_D' hChi_D' hP_eq hTri_car
      let geomD : (Fin N → ℝ) →ₗ[ℝ] R3 := {
        toFun := fun w => ∑ j : Fin N, w j • valD j
        map_add' := fun w₁ w₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
      }
      have hCont_geomD : Continuous geomD := geomD.continuous_of_finiteDimensional
      have hCarrier_S : ∀ w ∈ surf2Carrier N tris, geomD w ∈ S := by
        rintro w ⟨f, hf_mem, hw_nonneg, hw_sum, hw_supp⟩
        have hsum_f : ∑ j ∈ f, w j = 1 := by
          rw [← hw_sum]
          exact Finset.sum_subset (Finset.subset_univ f) (fun j _ hj => hw_supp j hj)
        have hgeom_f : geomD w = ∑ j ∈ f, w j • valD j := by
          change (∑ j : Fin N, w j • valD j) = ∑ j ∈ f, w j • valD j
          symm
          exact Finset.sum_subset (Finset.subset_univ f)
            (fun j _ hj => by rw [hw_supp j hj, zero_smul])
        rw [hgeom_f]
        apply hTri_S f hf_mem
        exact (convex_convexHull ℝ _).sum_mem (fun j _ => hw_nonneg j) hsum_f
          (fun j hj => subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
      let P : List R3 := cyc.map valD
      let M : ℕ := cyc.length
      have hM3 : 3 ≤ M := hWalk.1
      have hM_pos : 0 < M := by omega
      have hM_ne : M ≠ 0 := by omega
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hM_rne : (M : ℝ) ≠ 0 := ne_of_gt hM_rpos
      have hP_len : P.length = M := List.length_map _
      have hP_ne : P.length ≠ 0 := by omega
      have hGetEq : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
          i = j → L[i]'hi = L[j]'hj := by
        rintro α L i _ _ _ rfl; rfl
      have hLoop_eq : ∀ u : ℝ, geomD (polyCycleLoop cyc u) = compPolyLoop P u := by
        intro u
        let s : ℝ := (M : ℝ) * (u - (Int.floor u : ℝ))
        have hu0 : 0 ≤ u - (Int.floor u : ℝ) := sub_nonneg.mpr (Int.floor_le u)
        have hu1 : u - (Int.floor u : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)
        have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hM_rpos) hu0
        have hsM : s < (M : ℝ) := by
          calc s = (M : ℝ) * (u - (Int.floor u : ℝ)) := rfl
            _ < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hu1 hM_rpos
            _ = (M : ℝ) := mul_one _
        have hfl_s0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
        have hfl_sM : Int.floor s < (M : ℤ) := Int.floor_lt.mpr hsM
        let k : ℕ := (Int.floor s).toNat
        have hk_lt : k < M := by omega
        have hk_min : min (M - 1) k = k := Nat.min_eq_right (by omega)
        have hk_mod : k % M = k := Nat.mod_eq_of_lt hk_lt
        have hLHS : geomD (polyCycleLoop cyc u) =
            (1 - (s - (k : ℝ))) • (P[k]'(by omega)) +
            (s - (k : ℝ)) • (P[(k + 1) % M]'(by rw [hP_len]; exact Nat.mod_lt _ hM_pos)) := by
          change (∑ j : Fin N, polyCycleLoop cyc u j • valD j) = _
          dsimp only [polyCycleLoop]
          rw [dif_neg hM_ne]
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          congr 1
          · congr 1
            · dsimp only [M, s, k]; rw [hk_min]
            · simp only [P, List.getElem_map]
              congr 1
              exact hGetEq cyc _ _ hk_min
          · congr 1
            · dsimp only [M, s, k]; rw [hk_min]
            · simp only [P, List.getElem_map]
              congr 1
              apply hGetEq cyc
              dsimp only [M, s, k]; rw [hk_min]
        have hRHS : compPolyLoop P u =
            (1 - (s - (k : ℝ))) • (P[k]'(by omega)) +
            (s - (k : ℝ)) • (P[(k + 1) % M]'(by rw [hP_len]; exact Nat.mod_lt _ hM_pos)) := by
          dsimp [compPolyLoop, plCurve]
          rw [dif_neg hP_ne]
          have hdiv : ((P.length : ℝ) * u) / (P.length : ℝ) = u := by
            rw [hP_len]; exact mul_div_cancel_left₀ u hM_rne
          have hs_eq : (P.length : ℝ) * u - (P.length : ℝ) *
              (Int.floor (((P.length : ℝ) * u) / (P.length : ℝ)) : ℝ) = s := by
            rw [hdiv, hP_len]; dsimp only [s]; ring
          congr 1
          · congr 1
            · rw [hs_eq]
            · apply hGetEq P; rw [hs_eq, hP_len]; exact hk_mod
          · congr 1
            · rw [hs_eq]
            · apply hGetEq P; rw [hs_eq, hP_len]
        rw [hLHS, hRHS]
      have hSeg_eq : ∀ (k : ℕ) (hk : k < M), ∀ s ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
          plCurve P s =
            (1 - (s - (k : ℝ))) • (P[k]'(by omega)) +
            (s - (k : ℝ)) • (P[(k + 1) % M]'(by rw [hP_len]; exact Nat.mod_lt _ hM_pos)) := by
        intro k hk s ⟨hs0, hs1⟩
        have hs_nonneg : 0 ≤ s := le_trans (Nat.cast_nonneg k) hs0
        rcases lt_or_eq_of_le hs1 with hslt | rfl
        · have hs_lt_M : s < (M : ℝ) := by
            have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
            push_cast at hk1_le
            linarith
          have hfl_div : Int.floor (s / (P.length : ℝ)) = 0 := by
            rw [hP_len, Int.floor_eq_iff]
            norm_num
            exact ⟨div_nonneg hs_nonneg (le_of_lt hM_rpos), (div_lt_one hM_rpos).mpr hs_lt_M⟩
          have hs_rem : s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ) = s := by
            rw [hfl_div]; ring
          have hfl_s : Int.floor s = (k : ℤ) := by
            rw [Int.floor_eq_iff]; push_cast; exact ⟨hs0, hslt⟩
          have hk_nat : (Int.floor s).toNat = k := by rw [hfl_s]; omega
          have hk_mod : k % P.length = k := by rw [hP_len]; exact Nat.mod_eq_of_lt hk
          dsimp [plCurve]
          rw [dif_neg hP_ne]
          congr 1
          · congr 1
            · rw [hs_rem, hk_nat]
            · apply hGetEq P; rw [hs_rem, hk_nat, hk_mod]
          · congr 1
            · rw [hs_rem, hk_nat]
            · apply hGetEq P; rw [hs_rem, hk_nat, hP_len]
        · have hRHS_end :
              (1 - (((k : ℝ) + 1) - (k : ℝ))) • (P[k]'(by omega)) +
              (((k : ℝ) + 1) - (k : ℝ)) •
                (P[(k + 1) % M]'(by rw [hP_len]; exact Nat.mod_lt _ hM_pos)) =
              P[(k + 1) % M]'(by rw [hP_len]; exact Nat.mod_lt _ hM_pos) := by
            have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
            rw [hsub, sub_self, zero_smul, one_smul, zero_add]
          rw [hRHS_end]
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1_lt | hk1_eq
          · have hs_lt_M : (k : ℝ) + 1 < (M : ℝ) := by exact_mod_cast hk1_lt
            have hfl_div : Int.floor (((k : ℝ) + 1) / (P.length : ℝ)) = 0 := by
              rw [hP_len, Int.floor_eq_iff]
              norm_num
              exact ⟨div_nonneg hs_nonneg (le_of_lt hM_rpos), (div_lt_one hM_rpos).mpr hs_lt_M⟩
            have hs_rem : ((k : ℝ) + 1) - (P.length : ℝ) *
                (Int.floor (((k : ℝ) + 1) / (P.length : ℝ)) : ℝ) = (k : ℝ) + 1 := by
              rw [hfl_div]; ring
            have hfl_s : Int.floor ((k : ℝ) + 1) = (k : ℤ) + 1 := by
              rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
            have hk_nat : (Int.floor ((k : ℝ) + 1)).toNat = k + 1 := by rw [hfl_s]; omega
            dsimp [plCurve]
            rw [dif_neg hP_ne]
            have hα0 : (((k : ℝ) + 1) - (P.length : ℝ) *
                (Int.floor (((k : ℝ) + 1) / (P.length : ℝ)) : ℝ)) -
                (((Int.floor (((k : ℝ) + 1) - (P.length : ℝ) *
                  (Int.floor (((k : ℝ) + 1) / (P.length : ℝ)) : ℝ))).toNat : ℕ) : ℝ) = 0 := by
              rw [hs_rem, hk_nat]; push_cast; ring
            rw [hα0, sub_zero, one_smul, zero_smul, add_zero]
            apply hGetEq P
            rw [hs_rem, hk_nat, hP_len]
          · have hk1_eq' : k + 1 = M := hk1_eq
            have hs_eq_M : (k : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hk1_eq'
            have hfl_div : Int.floor (((k : ℝ) + 1) / (P.length : ℝ)) = 1 := by
              rw [hs_eq_M, hP_len, div_self hM_rne, Int.floor_one]
            have hs_rem : ((k : ℝ) + 1) - (P.length : ℝ) *
                (Int.floor (((k : ℝ) + 1) / (P.length : ℝ)) : ℝ) = 0 := by
              rw [hfl_div, hs_eq_M, hP_len]; ring
            dsimp [plCurve]
            rw [dif_neg hP_ne]
            have hα0 : (((k : ℝ) + 1) - (P.length : ℝ) *
                (Int.floor (((k : ℝ) + 1) / (P.length : ℝ)) : ℝ)) -
                (((Int.floor (((k : ℝ) + 1) - (P.length : ℝ) *
                  (Int.floor (((k : ℝ) + 1) / (P.length : ℝ)) : ℝ))).toNat : ℕ) : ℝ) = 0 := by
              rw [hs_rem]; norm_num
            rw [hα0, sub_zero, one_smul, zero_smul, add_zero]
            apply hGetEq P
            rw [hs_rem, Int.floor_zero, Int.toNat_zero, hk1_eq', Nat.zero_mod, Nat.mod_self]
      have hSeg_cont_maps : ∀ (k : ℕ) (hk : k < M),
          ContinuousOn (plCurve P) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) ∧
          Set.MapsTo (plCurve P) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) S := by
        intro k hk
        let v₀ : R3 := P[k]'(by omega)
        let v₁ : R3 := P[(k + 1) % M]'(by rw [hP_len]; exact Nat.mod_lt _ hM_pos)
        have hAff_cont : Continuous (fun s : ℝ => (1 - (s - (k : ℝ))) • v₀ + (s - (k : ℝ)) • v₁) :=
          ((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)
        have hBdry_k := hWalk.2.2.2 ⟨k, hk⟩
        have hEdge_k : ({cyc[k]'hk, cyc[(k + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) ∈
            surf2Edges N tris := (Finset.mem_filter.mp hBdry_k).1
        rcases (Finset.mem_filter.mp hEdge_k).2.2 with ⟨f_k, hf_k, hsub_fk⟩
        have hv₀_in : v₀ ∈ convexHull ℝ (valD '' (f_k : Set (Fin N))) := by
          apply subset_convexHull ℝ _
          refine ⟨cyc[k]'hk, hsub_fk (by simp), ?_⟩
          simp [v₀, P]
        have hv₁_in : v₁ ∈ convexHull ℝ (valD '' (f_k : Set (Fin N))) := by
          apply subset_convexHull ℝ _
          refine ⟨cyc[(k + 1) % M]'(Nat.mod_lt _ hM_pos), hsub_fk (by simp), ?_⟩
          simp [v₁, P]
        refine ⟨hAff_cont.continuousOn.congr (fun s hs => hSeg_eq k hk s hs), ?_⟩
        intro s hs
        rw [hSeg_eq k hk s hs]
        apply hTri_S f_k hf_k
        exact convex_convexHull ℝ _ hv₀_in hv₁_in
          (by linarith [hs.2]) (by linarith [hs.1]) (by ring)
      have hPrefix : ∀ m : ℕ, 1 ≤ m → m ≤ M →
          ContinuousOn (plCurve P) (Set.Icc (0 : ℝ) (m : ℝ)) ∧
          Set.MapsTo (plCurve P) (Set.Icc (0 : ℝ) (m : ℝ)) S := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro _ hm1
          by_cases hm0 : m = 0
          · subst hm0
            simpa using hSeg_cont_maps 0 hM_pos
          · have hm_ge1 : 1 ≤ m := by omega
            obtain ⟨hC_prev, hM_prev⟩ := ih hm_ge1 (by omega)
            obtain ⟨hC_cur, hM_cur⟩ := hSeg_cont_maps m (by omega)
            have hIcc_union : Set.Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
                Set.Icc (0 : ℝ) (m : ℝ) ∪ Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
              ext s
              simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
              constructor
              · rintro ⟨hs0, hs1⟩
                rcases le_total s (m : ℝ) with hle | hge
                · exact Or.inl ⟨hs0, hle⟩
                · exact Or.inr ⟨hge, hs1⟩
              · rintro (⟨hs0, hs1⟩ | ⟨hs0, hs1⟩)
                · exact ⟨hs0, by linarith⟩
                · have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                  exact ⟨by linarith, hs1⟩
            rw [hIcc_union]
            exact ⟨hC_prev.union_of_isClosed hC_cur isClosed_Icc isClosed_Icc,
              fun s hs => hs.elim (fun h => hM_prev h) (fun h => hM_cur h)⟩
      obtain ⟨hCont_plM, hMaps_plM⟩ := hPrefix M (by omega) le_rfl
      have hCont_compP : ContinuousOn (compPolyLoop P) (Set.Icc (0 : ℝ) 1) := by
        refine hCont_plM.comp ((continuous_const.mul continuous_id).continuousOn) ?_
        rintro u ⟨hu0, hu1⟩
        simp only [Set.mem_Icc, hP_len]
        exact ⟨mul_nonneg (le_of_lt hM_rpos) hu0,
          by calc (M : ℝ) * u ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hu1 (le_of_lt hM_rpos)
               _ = (M : ℝ) := mul_one _⟩
      have hMaps_compP : Set.MapsTo (compPolyLoop P) (Set.Icc (0 : ℝ) 1) S := by
        rintro u ⟨hu0, hu1⟩
        apply hMaps_plM
        simp only [Set.mem_Icc, hP_len]
        exact ⟨mul_nonneg (le_of_lt hM_rpos) hu0,
          by calc (M : ℝ) * u ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hu1 (le_of_lt hM_rpos)
               _ = (M : ℝ) := mul_one _⟩
      have hCompP_per : compPolyLoop P 0 = compPolyLoop P 1 := by
        rw [← hLoop_eq 0, ← hLoop_eq 1]
        congr 1
        dsimp only [polyCycleLoop]
        rw [dif_neg hM_ne, dif_neg hM_ne]
        simp only [Int.floor_zero, Int.cast_zero, mul_zero,
          Int.floor_one, Int.cast_one, sub_self]
      have hSqPerim_in_sq : ∀ s : ℝ, sqPerimParam 1 s ∈ closedSquare2 1 := by
        intro s
        have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
        dsimp only [sqPerimParam, closedSquare2]
        rw [if_neg h1]
        simp only [mul_one, Set.mem_setOf_eq]
        set u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
        have hu_lo : 0 ≤ u := by have := Int.floor_le (s / 8); dsimp [u]; linarith
        have hu_hi : u < 8 := by have := Int.lt_floor_add_one (s / 8); dsimp [u]; linarith
        by_cases h2 : u < 2
        · rw [if_pos h2]; exact ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · rw [if_neg h2]
          by_cases h4 : u < 4
          · rw [if_pos h4]; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
          · rw [if_neg h4]
            by_cases h6 : u < 6
            · rw [if_pos h6]; exact ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
            · rw [if_neg h6]; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
      have hSqPerim_Ico : ∀ t : ℝ, 0 ≤ t → t < 1 →
          sqPerimParam 1 (8 * t) =
            if 8 * t < 2 then (1, -1 + 8 * t)
            else if 8 * t < 4 then (3 - 8 * t, 1)
            else if 8 * t < 6 then (-1, 5 - 8 * t)
            else (-7 + 8 * t, -1) := by
        intro t ht0 ht1
        have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
        have hdiv : (8 * t) / 8 = t := by ring
        have hfl : Int.floor ((8 * t) / 8) = 0 := by
          rw [hdiv, Int.floor_eq_iff]; norm_num; exact ⟨ht0, ht1⟩
        dsimp only [sqPerimParam]
        rw [if_neg h1]
        simp only [mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]
      have hSqPerim_0 : sqPerimParam 1 (8 * 0) = (1, -1) := by
        rw [hSqPerim_Ico 0 le_rfl zero_lt_one]; norm_num
      have hSqPerim_1 : sqPerimParam 1 (8 * 1) = (1, -1) := by
        have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
        dsimp only [sqPerimParam]
        rw [if_neg h1]; simp only [mul_one]
        rw [show (8 : ℝ) / 8 = 1 by norm_num, Int.floor_one]; norm_num
      have hCont_sq : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) 1) := by
        have hF0 : Continuous (fun t : ℝ => ((1 : ℝ), -1 + 8 * t)) :=
          continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
        have hF1 : Continuous (fun t : ℝ => (3 - 8 * t, (1 : ℝ))) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const
        have hF2 : Continuous (fun t : ℝ => ((-1 : ℝ), 5 - 8 * t)) :=
          continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
        have hF3 : Continuous (fun t : ℝ => (-7 + 8 * t, (-1 : ℝ))) :=
          (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
        have hC0 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) (1 / 4)) := by
          refine hF0.continuousOn.congr ?_
          rintro t ⟨ht0, ht1⟩; dsimp only; rw [hSqPerim_Ico t ht0 (by linarith)]
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · rw [if_pos (by linarith)]
          · norm_num
        have hC1 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
            (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
          refine hF1.continuousOn.congr ?_
          rintro t ⟨ht0, ht1⟩; dsimp only; rw [hSqPerim_Ico t (by linarith) (by linarith)]
          rw [if_neg (by linarith)]
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · rw [if_pos (by linarith)]
          · norm_num
        have hC2 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
            (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
          refine hF2.continuousOn.congr ?_
          rintro t ⟨ht0, ht1⟩; dsimp only; rw [hSqPerim_Ico t (by linarith) (by linarith)]
          rw [if_neg (by linarith), if_neg (by linarith)]
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · rw [if_pos (by linarith)]
          · norm_num
        have hC3 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
            (Set.Icc (3 / 4 : ℝ) 1) := by
          refine hF3.continuousOn.congr ?_
          rintro t ⟨ht0, ht1⟩; dsimp only
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · rw [hSqPerim_Ico t (by linarith) hlt,
              if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
          · rw [hSqPerim_1]; norm_num
        have hU : Set.Icc (0 : ℝ) 1 =
            ((Set.Icc (0 : ℝ) (1 / 4) ∪ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∪
              Set.Icc (1 / 2 : ℝ) (3 / 4)) ∪ Set.Icc (3 / 4 : ℝ) 1 := by
          ext t; simp only [Set.mem_Icc, Set.mem_union]
          constructor
          · rintro ⟨h0, h1⟩
            rcases le_total t (1 / 4) with h_a | h_a
            · exact Or.inl (Or.inl (Or.inl ⟨h0, h_a⟩))
            · rcases le_total t (1 / 2) with h_b | h_b
              · exact Or.inl (Or.inl (Or.inr ⟨h_a, h_b⟩))
              · rcases le_total t (3 / 4) with h_c | h_c
                · exact Or.inl (Or.inr ⟨h_b, h_c⟩)
                · exact Or.inr ⟨h_c, h1⟩
          · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;>
              exact ⟨by linarith, by linarith⟩
        rw [hU]
        have h01 := hC0.union_of_isClosed hC1 isClosed_Icc isClosed_Icc
        have h012 := h01.union_of_isClosed hC2 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
        exact h012.union_of_isClosed hC3
          ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc
      obtain ⟨_sqTris, Φ, θ, _hSqTri, hContΦ, _hInjΦ, hImgΦ, _hAffΦ, _hBdryΦ,
        hContθ, hθ0, hθ1, hθ_Icc, hΦ_perim⟩ := hDiskParam N tris cyc hDisk hWalk
      let A₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
      let A₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      let arg₁ : ℝ × ℝ → ℝ := fun p => (1 - 2 * p.1) * p.2 + 2 * p.1 * θ p.2
      let arg₂ : ℝ × ℝ → ℝ × ℝ := fun p =>
        (2 - 2 * p.1) • sqPerimParam 1 (8 * p.2) + (2 * p.1 - 1) • ((1 : ℝ), (-1 : ℝ))
      let H₁ : ℝ × ℝ → R3 := fun p => compPolyLoop P (arg₁ p)
      let H₂ : ℝ × ℝ → R3 := fun p => geomD (Φ (arg₂ p))
      let H : ℝ × ℝ → R3 := fun p => if p.1 ≤ 1 / 2 then H₁ p else H₂ p
      have hMaps_arg₁ : Set.MapsTo arg₁ A₁ (Set.Icc (0 : ℝ) 1) := by
        rintro ⟨s, t⟩ ⟨⟨hs0, hs12⟩, ⟨ht0, ht1⟩⟩
        obtain ⟨hθt0, hθt1⟩ := hθ_Icc t ⟨ht0, ht1⟩
        dsimp only [arg₁]
        exact ⟨by nlinarith, by nlinarith⟩
      have hMaps_arg₂ : Set.MapsTo arg₂ A₂ (closedSquare2 1) := by
        rintro ⟨s, t⟩ ⟨⟨hs12, hs1⟩, _⟩
        obtain ⟨hq1, hq2⟩ := hSqPerim_in_sq (8 * t)
        rcases abs_le.mp hq1 with ⟨hq1_lo, hq1_hi⟩
        rcases abs_le.mp hq2 with ⟨hq2_lo, hq2_hi⟩
        dsimp only [arg₂, closedSquare2, Set.mem_setOf_eq]
        constructor
        · change |(2 - 2 * s) * (sqPerimParam 1 (8 * t)).1 + (2 * s - 1) * 1| ≤ 1
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        · change |(2 - 2 * s) * (sqPerimParam 1 (8 * t)).2 + (2 * s - 1) * (-1)| ≤ 1
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hSeam : ∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (1 / 2, t) = H₂ (1 / 2, t) := by
        intro t ht
        dsimp only [H₁, H₂, arg₁, arg₂]
        have h1 : (1 - 2 * (1 / 2 : ℝ)) * t + 2 * (1 / 2 : ℝ) * θ t = θ t := by ring
        have h2 : (2 - 2 * (1 / 2 : ℝ)) • sqPerimParam 1 (8 * t) +
            (2 * (1 / 2 : ℝ) - 1) • ((1 : ℝ), (-1 : ℝ)) = sqPerimParam 1 (8 * t) := by
          norm_num
        rw [h1, h2, hΦ_perim t ht, hLoop_eq (θ t)]
      have hCont_H₁ : ContinuousOn H A₁ := by
        have hCont_a1 : ContinuousOn arg₁ A₁ := by
          refine (((continuous_const.sub (continuous_const.mul continuous_fst)).mul
            continuous_snd).continuousOn).add
            (((continuous_const.mul continuous_fst).continuousOn).mul
              (hContθ.comp continuous_snd.continuousOn (fun p hp => hp.2)))
        exact (hCont_compP.comp hCont_a1 hMaps_arg₁).congr
          (fun p hp => by dsimp only [H]; rw [if_pos hp.1.2]; rfl)
      have hCont_H₂ : ContinuousOn H A₂ := by
        have hCont_a2 : ContinuousOn arg₂ A₂ := by
          refine (((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn).smul
            (hCont_sq.comp continuous_snd.continuousOn (fun p hp => hp.2))).add
            ((((continuous_const.mul continuous_fst).sub continuous_const).continuousOn).smul
              continuous_const.continuousOn)
        have hCont_H₂_raw : ContinuousOn H₂ A₂ :=
          hCont_geomD.comp_continuousOn (hContΦ.comp hCont_a2 hMaps_arg₂)
        refine hCont_H₂_raw.congr ?_
        rintro ⟨s, t⟩ ⟨⟨hs12, _⟩, ht⟩
        dsimp only [H]
        by_cases hs_le : s ≤ 1 / 2
        · have hs_eq : s = 1 / 2 := le_antisymm hs_le hs12
          rw [if_pos hs_le, hs_eq]
          exact hSeam t ht
        · rw [if_neg hs_le]
      have hUnion_A : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = A₁ ∪ A₂ := by
        ext ⟨s, t⟩
        simp only [A₁, A₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨⟨hs0, hs1⟩, ht⟩
          rcases le_total s (1 / 2) with hle | hge
          · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
          · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
        · rintro (⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs1⟩, ht⟩)
          · exact ⟨⟨hs0, by linarith⟩, ht⟩
          · exact ⟨⟨by linarith, hs1⟩, ht⟩
      refine ⟨H, ?_, ?_, ?_, ?_⟩
      · rw [hUnion_A]
        exact hCont_H₁.union_of_isClosed hCont_H₂
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      · intro s hs t ht
        dsimp only [H]
        by_cases hs12 : s ≤ 1 / 2
        · rw [if_pos hs12]
          exact hMaps_compP (hMaps_arg₁ ⟨⟨hs.1, hs12⟩, ht⟩)
        · rw [if_neg hs12]
          have h_in_sq : arg₂ (s, t) ∈ closedSquare2 1 :=
            hMaps_arg₂ ⟨⟨le_of_not_ge hs12, hs.2⟩, ht⟩
          have h_in_car : Φ (arg₂ (s, t)) ∈ surf2Carrier N tris := by
            rw [← hImgΦ]; exact ⟨arg₂ (s, t), h_in_sq, rfl⟩
          exact hCarrier_S _ h_in_car
      · intro t ht
        constructor
        · dsimp only [H, H₁, arg₁]
          rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          congr 1; ring
        · dsimp only [H, H₂, arg₂]
          rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
          have harg : (2 - 2 * (1 : ℝ)) • sqPerimParam 1 (8 * t) +
              (2 * (1 : ℝ) - 1) • ((1 : ℝ), (-1 : ℝ)) = (1, -1) := by
            norm_num
          rw [harg, ← hSqPerim_0, hΦ_perim 0 ⟨le_rfl, zero_le_one⟩, hθ0, hLoop_eq 0]
      · intro s hs
        dsimp only [H]
        by_cases hs12 : s ≤ 1 / 2
        · rw [if_pos hs12, if_pos hs12]
          dsimp only [H₁, arg₁]
          rw [hθ0, hθ1]
          have h0 : (1 - 2 * s) * 0 + 2 * s * 0 = 0 := by ring
          have h1 : (1 - 2 * s) * 1 + 2 * s * 1 = 1 := by ring
          rw [h0, h1, hCompP_per]
        · rw [if_neg hs12, if_neg hs12]
          dsimp only [H₂, arg₂]
          rw [hSqPerim_0, hSqPerim_1]
    rw [← hP_eq] at hNull
    exact hEss_P hNull
  · omega


theorem square_tube_handle_excision_and_cap_surgery (hWind : WindingEngineSpec)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_step E_Δ : R3 → R3)
    (p : ℝ × ℝ) (r₀ δ_r δ_col : ℝ)
    (S K_ext : List AnnTri3)
    (W_core M_K O_B : Set R3)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i))
    (hSurg :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
      let ℓ₁' : ℝ := c_a - (8 / 16 : ℝ) * δ_col
      let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
      let ℓ₃ : ℝ := c_a - (4 / 16 : ℝ) * δ_col
      0 < δ_col ∧ δ_col ≤ (c₁ - c_a) / 7 ∧
      (∀ x : R3, c₁ - 3 * (η / 16) ≤ |x 0| → |x 0| ≤ c₁ + 2 * (η / 16) →
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
        Φ_step (h_tilde x) = x) ∧
      (∀ z ∈ W_core, z ∈ h_tilde '' {x : R3 | |x 0| ≤ ℓ₂ ∧
        r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r}) ∧
      IsOrientedTriSurf2 S ∧
      IsOrientedTriSurf2 K_ext ∧
      annSurfCarrier S ⊆ W_core ∧
      annSurfCarrier S ⊆ M_K \ interior M_K ∧
      annSurfCarrier K_ext ⊆ {z : R3 | ℓ₂ ≤ |Φ_step z 0|} ∧
      annSurfCarrier S ∩ annSurfCarrier K_ext = annBdryCarrier S ∧
      (∀ y ∈ annBdryCarrier S, |Φ_step y 0| = ℓ₂) ∧
      (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext →
        IsClosed C → IsClosed (annSurfCarrier K_ext \ C) →
        (C ∩ annBdryCarrier (S ++ K_ext)).Nonempty) ∧
      IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r (S ++ K_ext) ∧
      {z : R3 | z ∈ annSurfCarrier (S ++ K_ext) ∧ ℓ₃ ≤ |h_tilde_inv z 0|} =
        h_tilde '' {x : R3 | ℓ₃ ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      M_K ⊆ W_core ∧
      (∀ z ∈ interior M_K, |Φ_step z 0| < ℓ₂) ∧
      O_B ∩ (M_K \ interior M_K) ⊆
        {z : R3 | z ∈ annSurfCarrier S ∧ |Φ_step z 0| < ℓ₁'} ∧
      (∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
        Set.MapsTo α (Set.Icc (0 : ℝ) 1) (O_B ∩ (M_K \ interior M_K)) →
        IsNullhomotopicLoopIn (annSurfCarrier S) α →
        IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) α) ∧
      IsPiecewiseAffineMapOn (closedCube3 1) E_Δ ∧
      Set.InjOn E_Δ (closedCube3 1) ∧
      E_Δ '' closedCube3 1 ⊆ M_K ∧
      (∀ x ∈ closedCube3 1, E_Δ x ∈ M_K \ interior M_K ↔ max (|x 0|) (|x 1|) = 1) ∧
      (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_Δ x ∈ O_B ∩ (M_K \ interior M_K)) ∧
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) (cubeRimLoop E_Δ)) :
    ∃ K' : List AnnTri3,
      IsCollarSquareTubeSurf h_tilde h_tilde_inv (1 - (3 / 4 : ℝ) * η)
        (1 - (3 / 4 : ℝ) * η - (7 / 4 : ℝ) * (η / 16)) p r₀ δ_r K' ∧
      annNegTwoChi K' + 4 ≤ annNegTwoChi (S ++ K_ext) :=
by
  classical
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
  let ℓ₁' : ℝ := c_a - (8 / 16 : ℝ) * δ_col
  let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
  let ℓ₃ : ℝ := c_a - (4 / 16 : ℝ) * δ_col
  obtain ⟨hδ_col_pos, hδ_col_le, _hΦ_col, hW_tube,
    hOri_S, hOri_Kext, hS_in_W, hS_in_bdry, hKext_ge, hInter_S_Kext,
    _hBdry_S_eq, hClopen_Kext, hCol_pre, hCol_ℓ3_pre,
    hMK_in_W, hInt_MK_lt, hOB_sub, hLift_OB,
    hPA_E, hInj_E, hE_in_MK, hBdry_E, hRim_OB, hEss_OB⟩ := hSurg
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hℓ1_lt_ℓ2 : ℓ₁' < ℓ₂ := by dsimp [ℓ₁', ℓ₂]; linarith
  have hℓ2_lt_ℓ3 : ℓ₂ < ℓ₃ := by dsimp [ℓ₂, ℓ₃]; linarith
  have hℓ3_lt_c1 : ℓ₃ < c₁ := by dsimp [ℓ₃, c_a, c₁] at hδ_col_le ⊢; linarith

  have hW_lt_ℓ3 : ∀ z ∈ W_core, |h_tilde_inv z 0| < ℓ₃ := by
    intro z hz
    rcases hW_tube z hz with ⟨x, ⟨hx0, _, _⟩, rfl⟩
    rw [hLeft_ht]
    exact lt_of_le_of_lt hx0 hℓ2_lt_ℓ3

  have hDisj_S_bdryPre : Disjoint (annSurfCarrier S) (annBdryCarrier (S ++ K_ext)) := by
    rw [Set.disjoint_left]
    intro z hzS hzB
    have hlt : |h_tilde_inv z 0| < ℓ₃ := hW_lt_ℓ3 z (hS_in_W hzS)
    rw [hCol_pre.2.2.2.2.1] at hzB
    rcases hzB with ⟨u, ⟨hu0, _⟩, rfl⟩
    rw [hLeft_ht] at hlt
    dsimp only [c₁] at hℓ3_lt_c1
    linarith

  have hE_in_W : E_Δ '' closedCube3 1 ⊆ W_core := hE_in_MK.trans hMK_in_W

  have hDisj_E_Kext : Disjoint (E_Δ '' closedCube3 1) (annSurfCarrier K_ext) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ hzK
    have hge : ℓ₂ ≤ |Φ_step (E_Δ x) 0| := hKext_ge hzK
    by_cases hm : max (|x 0|) (|x 1|) = 1
    · have hlt : |Φ_step (E_Δ x) 0| < ℓ₁' := (hOB_sub (hRim_OB x hx hm)).2
      linarith
    · have hx_MK : E_Δ x ∈ M_K := hE_in_MK ⟨x, hx, rfl⟩
      have hx_int : E_Δ x ∈ interior M_K := by
        by_contra hn_int
        exact hm ((hBdry_E x hx).mp ⟨hx_MK, hn_int⟩)
      have hlt : |Φ_step (E_Δ x) 0| < ℓ₂ := hInt_MK_lt (E_Δ x) hx_int
      linarith

  have hDisj_E_bdryS : Disjoint (E_Δ '' closedCube3 1) (annBdryCarrier S) := by
    rw [← hInter_S_Kext]
    exact hDisj_E_Kext.mono_right Set.inter_subset_right

  have hInter_E_S :
      (E_Δ '' closedCube3 1) ∩ annSurfCarrier S =
        E_Δ '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hzS⟩
      exact ⟨x, ⟨hx, (hBdry_E x hx).mp (hS_in_bdry hzS)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hm⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hOB_sub (hRim_OB x hx hm)).1⟩

  have hRim_in_S :
      E_Δ '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} ⊆ annSurfCarrier S := by
    rw [← hInter_E_S]
    exact Set.inter_subset_right

  
  have hSqPerim_max : ∀ s : ℝ, max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul]
    set u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hu_lo : 0 ≤ u := by
      have hfl := Int.floor_le (s / 8)
      dsimp only [u]; linarith
    have hu_hi : u < 8 := by
      have hfl := Int.lt_floor_add_one (s / 8)
      dsimp only [u]; linarith
    by_cases h2 : u < 2
    · rw [if_pos h2]; dsimp only
      have habs : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_one]; exact max_eq_left habs
    · rw [if_neg h2]
      by_cases h4 : u < 4
      · rw [if_pos h4]; dsimp only
        have habs : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_one]; exact max_eq_right habs
      · rw [if_neg h4]
        by_cases h6 : u < 6
        · rw [if_pos h6]; dsimp only
          have habs : |5 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [abs_neg, abs_one]; exact max_eq_left habs
        · rw [if_neg h6]; dsimp only
          have habs : |-7 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [abs_neg, abs_one]; exact max_eq_right habs

  have hSqPerim_Ico : ∀ t : ℝ, 0 ≤ t → t < 1 →
      sqPerimParam 1 (8 * t) =
        if 8 * t < 2 then (1, -1 + 8 * t)
        else if 8 * t < 4 then (3 - 8 * t, 1)
        else if 8 * t < 6 then (-1, 5 - 8 * t)
        else (-7 + 8 * t, -1) := by
    intro t ht0 ht1
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hdiv : (8 * t) / 8 = t := by ring
    have hfl : Int.floor ((8 * t) / 8) = 0 := by
      rw [hdiv, Int.floor_eq_iff]
      norm_num
      exact ⟨ht0, ht1⟩
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul, hfl, Int.cast_zero, mul_zero, sub_zero]

  have hSqPerim_0 : sqPerimParam 1 (8 * 0) = (1, -1) := by
    rw [hSqPerim_Ico 0 le_rfl zero_lt_one]
    norm_num

  have hSqPerim_1 : sqPerimParam 1 (8 * 1) = (1, -1) := by
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul]
    rw [show (8 : ℝ) / 8 = 1 by norm_num, Int.floor_one]
    norm_num

  have hCont_sq : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) 1) := by
    have hF0 : Continuous (fun t : ℝ => ((1 : ℝ), -1 + 8 * t)) :=
      continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
    have hF1 : Continuous (fun t : ℝ => (3 - 8 * t, (1 : ℝ))) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const
    have hF2 : Continuous (fun t : ℝ => ((-1 : ℝ), 5 - 8 * t)) :=
      continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
    have hF3 : Continuous (fun t : ℝ => (-7 + 8 * t, (-1 : ℝ))) :=
      (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
    have hC0 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) (1 / 4)) := by
      refine hF0.continuousOn.congr ?_
      rintro t ⟨ht0, ht1⟩
      dsimp only
      rw [hSqPerim_Ico t ht0 (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num
    have hC1 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
        (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
      refine hF1.continuousOn.congr ?_
      rintro t ⟨ht0, ht1⟩
      dsimp only
      rw [hSqPerim_Ico t (by linarith) (by linarith)]
      rw [if_neg (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num
    have hC2 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
        (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
      refine hF2.continuousOn.congr ?_
      rintro t ⟨ht0, ht1⟩
      dsimp only
      rw [hSqPerim_Ico t (by linarith) (by linarith)]
      rw [if_neg (by linarith), if_neg (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num
    have hC3 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
        (Set.Icc (3 / 4 : ℝ) 1) := by
      refine hF3.continuousOn.congr ?_
      rintro t ⟨ht0, ht1⟩
      dsimp only
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [hSqPerim_Ico t (by linarith) hlt,
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      · rw [hSqPerim_1]; norm_num
    have hU : Set.Icc (0 : ℝ) 1 =
        ((Set.Icc (0 : ℝ) (1 / 4) ∪ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∪
          Set.Icc (1 / 2 : ℝ) (3 / 4)) ∪ Set.Icc (3 / 4 : ℝ) 1 := by
      ext t
      simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨h0, h1⟩
        rcases le_total t (1 / 4) with h_a | h_a
        · exact Or.inl (Or.inl (Or.inl ⟨h0, h_a⟩))
        · rcases le_total t (1 / 2) with h_b | h_b
          · exact Or.inl (Or.inl (Or.inr ⟨h_a, h_b⟩))
          · rcases le_total t (3 / 4) with h_c | h_c
            · exact Or.inl (Or.inr ⟨h_b, h_c⟩)
            · exact Or.inr ⟨h_c, h1⟩
      · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;>
          exact ⟨by linarith, by linarith⟩
    rw [hU]
    have h01 := hC0.union_of_isClosed hC1 isClosed_Icc isClosed_Icc
    have h012 := h01.union_of_isClosed hC2 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    exact h012.union_of_isClosed hC3
      ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc

  let liftXY0 : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 q.1 q.2 0
  have hCont_liftXY0 : Continuous liftXY0 := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  let γ_dom : ℝ → R3 := fun t => liftXY0 (sqPerimParam 1 (8 * t))
  have hγdom_rim : ∀ t : ℝ, γ_dom t ∈ closedCube3 1 ∧ max (|γ_dom t 0|) (|γ_dom t 1|) = 1 := by
    intro t
    have hm := hSqPerim_max (8 * t)
    have h0 : γ_dom t 0 = (sqPerimParam 1 (8 * t)).1 := rfl
    have h1 : γ_dom t 1 = (sqPerimParam 1 (8 * t)).2 := rfl
    have h2 : γ_dom t 2 = 0 := rfl
    refine ⟨fun i => ?_, by rw [h0, h1]; exact hm⟩
    fin_cases i
    · change |γ_dom t 0| ≤ 1
      rw [h0]
      exact le_trans (le_max_left _ _) (le_of_eq hm)
    · change |γ_dom t 1| ≤ 1
      rw [h1]
      exact le_trans (le_max_right _ _) (le_of_eq hm)
    · change |γ_dom t 2| ≤ 1; rw [h2, abs_zero]; norm_num

  have hCont_rim : ContinuousOn (cubeRimLoop E_Δ) (Set.Icc (0 : ℝ) 1) :=
    hPA_E.1.comp (hCont_liftXY0.comp_continuousOn hCont_sq) (fun t _ => (hγdom_rim t).1)

  have hPer_rim : cubeRimLoop E_Δ 0 = cubeRimLoop E_Δ 1 := by
    dsimp only [cubeRimLoop]
    rw [hSqPerim_0, hSqPerim_1]

  have hMaps_rim : Set.MapsTo (cubeRimLoop E_Δ) (Set.Icc (0 : ℝ) 1) (O_B ∩ (M_K \ interior M_K)) :=
    fun t _ => hRim_OB (γ_dom t) (hγdom_rim t).1 (hγdom_rim t).2

  have hEss_rim : ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (cubeRimLoop E_Δ) :=
    fun hNull => hEss_OB (hLift_OB (cubeRimLoop E_Δ) hCont_rim hPer_rim hMaps_rim hNull)

  
  obtain ⟨T_top, T_rim, T_bot, Λ_rim,
      hNe_top, hNe_bot, hOri_top, hOri_rim, hOri_bot, hConn_top, hConn_bot,
      hCar_top, hCar_bot, hCar_rim, hBdry_top, hBdry_bot, hBdry_rim,
      hChi_top, hChi_bot, hAff_E, hRim_tri_S, hBij_Λ, hBdry_Λ, hAff_Λ⟩ :=
    cube_rim_and_caps_plane_subdiv_and_frame_unfold
      cut_surf_by_planes_preserves_surf_and_chi
      E_Δ S hPA_E hInj_E hOri_S hRim_in_S

  obtain ⟨K_rem, D_pos, D_neg, P_pos, P_neg, hSplit⟩ :=
    surface_rim_excision_and_barysubdiv_cap_gluing
      cut_surf_by_planes_preserves_surf_and_chi
      planar_square_frame_tri_surf_zero_chi
      W_core h_tilde_inv E_Δ Λ_rim ℓ₃ S K_ext T_top T_rim T_bot
      hPA_E.1 hInj_E hE_in_W hW_lt_ℓ3
      hDisj_E_Kext hDisj_E_bdryS hDisj_S_bdryPre hInter_E_S
      hOri_S hOri_Kext hCol_pre.2.1 hCol_pre.2.2.1 hInter_S_Kext hClopen_Kext hEss_rim
      hNe_top hNe_bot hOri_top hOri_rim hOri_bot hConn_top hConn_bot
      hCar_top hCar_bot hCar_rim hBdry_top hBdry_bot hBdry_rim
      hChi_top hChi_bot hAff_E hRim_tri_S hBij_Λ hBdry_Λ hAff_Λ

  have hChi_surg : annNegTwoChi (K_rem ++ D_pos ++ D_neg) + 4 = annNegTwoChi (S ++ K_ext) :=
    hSplit.2.2.2.2.1

  have hWinding :=
    tube_surgered_winding_boundary_component hWind η hη h_tilde h_tilde_inv
      p r₀ δ_r δ_col W_core (S ++ K_ext) S K_rem D_pos D_neg P_pos P_neg
      hCont_ht hCont_inv hLeft_ht hδ_pos hr₀_ge
      ⟨hδ_col_pos, hδ_col_le, hW_tube, hCol_pre, hCol_ℓ3_pre, hSplit⟩

  rcases hWinding with hCol_all |
    ⟨K', K₂, D', hCol_K', hChi_sum, hNe_K₂, hOri_K₂, hClosed_K₂, hConn_K₂,
      hOri_D', hSub_D'_rem, hCar_D'_S, hCap_cases⟩
  · exact ⟨K_rem ++ D_pos ++ D_neg, hCol_all, le_of_eq hChi_surg⟩
  · have hInterVertsOf : ∀ (D_cap : List AnnTri3) (P_cap : List R3),
        3 ≤ P_cap.length →
        (annBdryEdges D').Perm (compRevCycEdges P_cap) →
        (∀ v ∈ annSurfVerts D_cap, v ∈ annSurfVerts K_rem ↔ v ∈ P_cap) →
        (∀ v ∈ annSurfVerts D_cap, v ∈ annSurfVerts D' ↔ v ∈ P_cap) := by
      intro D_cap P_cap hLen hPerm_bdry hVert_rem v hv_cap
      constructor
      · intro hv_D'
        rw [← hVert_rem v hv_cap]
        dsimp only [annSurfVerts] at hv_D' ⊢
        rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hv_D' ⊢
        rcases hv_D' with ⟨t, ht, hvt⟩
        exact ⟨t, hSub_D'_rem t ht, hvt⟩
      · intro hv_P
        rcases List.mem_iff_getElem.mp hv_P with ⟨i, hi, hPi⟩
        have hPos : 0 < P_cap.length := by omega
        let w : R3 := P_cap[(i + 1) % P_cap.length]'(Nat.mod_lt _ hPos)
        have h_cyc : (v, w) ∈ compCycEdges P_cap := by
          dsimp only [compCycEdges]
          rw [List.mem_map]
          exact ⟨⟨i, hi⟩, List.mem_finRange _, Prod.ext hPi rfl⟩
        have h_rev : (w, v) ∈ compRevCycEdges P_cap := by
          dsimp only [compRevCycEdges]
          rw [List.mem_map]
          exact ⟨(v, w), h_cyc, rfl⟩
        have h_bdry : (w, v) ∈ annBdryEdges D' := hPerm_bdry.symm.subset h_rev
        have h_dir : (w, v) ∈ annDirEdges D' := (List.mem_filter.mp h_bdry).1
        dsimp only [annDirEdges] at h_dir
        rw [List.mem_flatMap] at h_dir
        rcases h_dir with ⟨t, ht, he⟩
        dsimp only [annSurfVerts]
        rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
        refine ⟨t, ht, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he ⊢
        rcases he with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩
        · exact Or.inr (Or.inl hEq)
        · exact Or.inr (Or.inr hEq)
        · exact Or.inl hEq
    obtain ⟨_, _, hOri_Dpos, hOri_Dneg, _, hChi_Dpos, hChi_Dneg, _, _, _, _,
      hLen_Ppos, hNodup_Ppos, hBdry_Dpos,
      hLen_Pneg, hNodup_Pneg, hBdry_Dneg,
      _, _, _, _, hVerts_pos, hVerts_neg, _, _, _, _, _, _, _,
      hEss_Ppos, hEss_Pneg⟩ := hSplit
    have hNonneg_K₂ : 0 ≤ annNegTwoChi K₂ := by
      rcases hCap_cases with ⟨hPerm_K₂, hBdry_D'⟩ | ⟨hPerm_K₂, hBdry_D'⟩
      · exact closed_split_component_nonneg_neg_two_chi
          closed_comb_surf_cohom_rank_and_cycle_orth
          closed_comb_surf_barycentric_cup_even_betti
          comb_disk2_square_pl_param
          (annSurfCarrier S) K₂ D' D_pos P_pos
          hNe_K₂ hOri_K₂ hClosed_K₂ hConn_K₂
          hOri_D' hOri_Dpos hChi_Dpos hLen_Ppos hNodup_Ppos
          hBdry_Dpos hBdry_D' hPerm_K₂
          (hInterVertsOf D_pos P_pos hLen_Ppos hBdry_D' hVerts_pos)
          hCar_D'_S hEss_Ppos
      · exact closed_split_component_nonneg_neg_two_chi
          closed_comb_surf_cohom_rank_and_cycle_orth
          closed_comb_surf_barycentric_cup_even_betti
          comb_disk2_square_pl_param
          (annSurfCarrier S) K₂ D' D_neg P_neg
          hNe_K₂ hOri_K₂ hClosed_K₂ hConn_K₂
          hOri_D' hOri_Dneg hChi_Dneg hLen_Pneg hNodup_Pneg
          hBdry_Dneg hBdry_D' hPerm_K₂
          (hInterVertsOf D_neg P_neg hLen_Pneg hBdry_D' hVerts_neg)
          hCar_D'_S hEss_Pneg
    exact ⟨K', hCol_K', by omega⟩

