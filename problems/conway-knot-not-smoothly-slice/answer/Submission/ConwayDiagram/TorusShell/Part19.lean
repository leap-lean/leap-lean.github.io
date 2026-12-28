import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08
import Submission.ConwayDiagram.SharedPL.Part16

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_bce_order_complex_and_block_contraction : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      csus_arr_IsTwoSidedLinkBase V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      (let K₀ := arrBuildCombMan3 planes R_box chambers
       csus_bce_OrderComplexSpec K₀ ∧
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
         ∃ (q₀ : R3) (H_B : ℝ × R3 → R3),
           q₀ ∈ B_set ∧
           ContinuousOn H_B (Set.Icc (0 : ℝ) 1 ×ˢ B_set) ∧
           (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ B_set, H_B (t, q) ∈ B_set) ∧
           (∀ q ∈ B_set, H_B (0, q) = q ∧ H_B (1, q) = q₀)) ∧
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         csus_bce_BlockGraphConn K₀ (csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ))) :=
by
  have hEngine : ∀ (K₀ : CombMan3) (W_core F_core : Set R3) (R_box : ℝ)
      (V_S₀ : Finset (Fin K₀.n)) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (_hR_pos : 0 < R_box)
      (_hW_box : W_core ⊆ openCube3 R_box)
      (_hK0_det : ∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1))
      (_hK0_inj : Set.InjOn K₀.geomMap K₀.carrier)
      (_hK0_img : K₀.geomMap '' K₀.carrier = W_core)
      (_hK1_inj : Set.InjOn (sdCombMan K₀).geomMap (sdCombMan K₀).carrier)
      (_hK1_img : (sdCombMan K₀).geomMap '' (sdCombMan K₀).carrier = W_core)
      (_hSdPsi : ∀ w ∈ K₀.carrier, sdPsi K₀ w ∈ (sdCombMan K₀).carrier ∧
        (sdCombMan K₀).geomMap (sdPsi K₀ w) = K₀.geomMap w)
      (_hVS0_dim2 : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
        ∃ f : Finset (Fin K₀.n), f.card = 3 ∧ K₀.isSimplexOf f ∧ σ ⊆ f ∧ f ⊆ V_S₀)
      (_hVS0_full : ∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀)
      (_hVS1_mem : ∀ u : Fin (sdCombMan K₀).n, u ∈ csus_VS1 K₀ V_S₀ ↔ (sdCombMan K₀).pos u ∈ F_core)
      (_hVS1_full : ∀ w ∈ (sdCombMan K₀).carrier,
        (sdCombMan K₀).geomMap w ∈ F_core ↔ ∀ u : Fin (sdCombMan K₀).n, 0 < w u → u ∈ csus_VS1 K₀ V_S₀)
      (_hSide_mono : ∀ s₁ ∈ sdVertFinset K₀, ∀ s₂ ∈ sdVertFinset K₀,
        s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂)
      (_hSide_face : ∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
        ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
            t₀ ∈ K₀.tets ∧ f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn)
      (_hLink_chart : ∀ p ∈ F_core, ∀ ε : ℝ, 0 < ε →
        ∃ (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
          IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball p ε ∧
          Disjoint U_pos U_neg ∧
          V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg ∧
          (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
            ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
              K₀.geomMap z ∈ V_p ∩ (W_core \ F_core) →
              (sideOfSimp (tetFinset t₀) = 1 ↔ K₀.geomMap z ∈ U_pos) ∧
              (sideOfSimp (tetFinset t₀) = -1 ↔ K₀.geomMap z ∈ U_neg)) ∧
          y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
          (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
          y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
          (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg)),
      csus_bce_OrderComplexSpec K₀ ∧
      (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
        ∃ (q₀ : R3) (H_B : ℝ × R3 → R3),
          q₀ ∈ B_set ∧
          ContinuousOn H_B (Set.Icc (0 : ℝ) 1 ×ˢ B_set) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ B_set, H_B (t, q) ∈ B_set) ∧
          (∀ q ∈ B_set, H_B (0, q) = q ∧ H_B (1, q) = q₀)) ∧
      (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        csus_bce_BlockGraphConn K₀ (csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ)) := by
    intro K₀ W_core F_core R_box V_S₀ sideOfSimp
      hR_pos hW_box hK0_det hK0_inj hK0_img hK1_inj hK1_img hSdPsi
      hVS0_dim2 hVS0_full hVS1_mem hVS1_full hSide_mono hSide_face hLink_chart
    let K₁ := sdCombMan K₀
    let V_S₁ := csus_VS1 K₀ V_S₀

    
    have hMkDef : ∀ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht₀ : t₀ ∈ K₀.tets)
        (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t₀ →
        sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ s) = s := by
      intro t₀ ht₀ s hs_ne hs_sub
      have hs_mem : s ∈ sdVertFinset K₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t₀, ht₀, hs_sub⟩
      simp only [sdMkInTet, dif_pos hs_mem, sdSimplexDef, Equiv.symm_apply_apply]

    have hInjDef : Function.Injective (sdSimplexDef K₀) := by
      intro u₁ u₂ hEq
      exact (sdVertEquiv K₀).symm.injective (Subtype.ext hEq)

    have hOdTet : ∀ {q : ℕ} (u₀ u₁ u₂ u₃ : Fin q),
        tetFinset (u₀, u₁, u₃, u₂) = ({u₀, u₁, u₂, u₃} : Finset (Fin q)) := by
      intro q u₀ u₁ u₂ u₃
      ext u
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      tauto

    have hMem4_0 : ∀ {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m}, x₀ ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) := by
      intro m x₀ x₁ x₂ x₃; simp only [Finset.mem_insert, true_or]
    have hMem4_1 : ∀ {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m}, x₁ ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) := by
      intro m x₀ x₁ x₂ x₃; simp only [Finset.mem_insert, true_or, or_true]
    have hMem4_2 : ∀ {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m}, x₂ ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) := by
      intro m x₀ x₁ x₂ x₃; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    have hMem4_3 : ∀ {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m}, x₃ ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) := by
      intro m x₀ x₁ x₂ x₃; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]

    have hPerm4 : ∀ {m : ℕ} {a b c₀ d x₀ x₁ x₂ x₃ : Fin m},
        x₀ ∈ ({a, b, c₀, d} : Finset (Fin m)) →
        x₁ ∈ ({a, b, c₀, d} : Finset (Fin m)) →
        x₂ ∈ ({a, b, c₀, d} : Finset (Fin m)) →
        x₃ ∈ ({a, b, c₀, d} : Finset (Fin m)) →
        a ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) →
        b ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) →
        c₀ ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) →
        d ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) →
        ({x₀, x₁, x₂, x₃} : Finset (Fin m)) = {a, b, c₀, d} := by
      intro m a b c₀ d x₀ x₁ x₂ x₃ h0 h1 h2 h3 ha hb hc hd
      refine Finset.Subset.antisymm ?_ ?_
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption

    have hSort4Gen : ∀ {m q : ℕ} (k : Fin m → ℕ) (f : Finset (Fin m) → Fin q) (a b c₀ d : Fin m),
        let ev_f := fun x₀ x₁ x₂ x₃ => (f {x₀}, f {x₀, x₁}, f {x₀, x₁, x₂}, f {x₀, x₁, x₂, x₃})
        let od_f := fun x₀ x₁ x₂ x₃ => (f {x₀}, f {x₀, x₁}, f {x₀, x₁, x₂, x₃}, f {x₀, x₁, x₂})
        let L_f := [ev_f a b c₀ d, ev_f a c₀ d b, ev_f a d b c₀,
                    ev_f b a d c₀, ev_f b c₀ a d, ev_f b d c₀ a,
                    ev_f c₀ a b d, ev_f c₀ b d a, ev_f c₀ d a b,
                    ev_f d a c₀ b, ev_f d b a c₀, ev_f d c₀ b a,
                    od_f a b d c₀, od_f a d c₀ b, od_f a c₀ b d,
                    od_f b a c₀ d, od_f b d a c₀, od_f b c₀ d a,
                    od_f c₀ a d b, od_f c₀ d b a, od_f c₀ b a d,
                    od_f d a b c₀, od_f d c₀ a b, od_f d b c₀ a]
        ∃ (x₀ x₁ x₂ x₃ : Fin m) (t₁ : Fin q × Fin q × Fin q × Fin q),
          k x₀ ≤ k x₁ ∧ k x₁ ≤ k x₂ ∧ k x₂ ≤ k x₃ ∧
          ({x₀, x₁, x₂, x₃} : Finset (Fin m)) = {a, b, c₀, d} ∧
          t₁ ∈ L_f ∧
          tetFinset t₁ = {f {x₀}, f {x₀, x₁}, f {x₀, x₁, x₂}, f {x₀, x₁, x₂, x₃}} := by
      intro m q k f a b c₀ d ev_f od_f L_f
      have hSort3 : ∀ p r s : Fin m,
          (k p ≤ k r ∧ k r ≤ k s) ∨ (k p ≤ k s ∧ k s ≤ k r) ∨
          (k r ≤ k p ∧ k p ≤ k s) ∨ (k r ≤ k s ∧ k s ≤ k p) ∨
          (k s ≤ k p ∧ k p ≤ k r) ∨ (k s ≤ k r ∧ k r ≤ k p) := by
        intro p r s
        rcases le_total (k p) (k r) with hpr | hrp <;>
        rcases le_total (k r) (k s) with hrs | hsr <;>
        rcases le_total (k p) (k s) with hps | hsp <;> tauto
      have hMin4 : (k a ≤ k b ∧ k a ≤ k c₀ ∧ k a ≤ k d) ∨
                   (k b ≤ k a ∧ k b ≤ k c₀ ∧ k b ≤ k d) ∨
                   (k c₀ ≤ k a ∧ k c₀ ≤ k b ∧ k c₀ ≤ k d) ∨
                   (k d ≤ k a ∧ k d ≤ k b ∧ k d ≤ k c₀) := by
        rcases le_total (k a) (k b) with hab | hba <;>
        rcases le_total (k c₀) (k d) with hcd | hdc
        · rcases le_total (k a) (k c₀) with hac | hca
          · exact Or.inl ⟨hab, hac, le_trans hac hcd⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hca, le_trans hca hab, hcd⟩))
        · rcases le_total (k a) (k d) with had | hda
          · exact Or.inl ⟨hab, le_trans had hdc, had⟩
          · exact Or.inr (Or.inr (Or.inr ⟨hda, le_trans hda hab, hdc⟩))
        · rcases le_total (k b) (k c₀) with hbc | hcb
          · exact Or.inr (Or.inl ⟨hba, hbc, le_trans hbc hcd⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨le_trans hcb hba, hcb, hcd⟩))
        · rcases le_total (k b) (k d) with hbd | hdb
          · exact Or.inr (Or.inl ⟨hba, le_trans hbd hdc, hbd⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨le_trans hdb hba, hdb, hdc⟩))
      rcases hMin4 with ⟨hab, hac, had⟩ | ⟨hba, hbc, hbd⟩ | ⟨hca, hcb, hcd⟩ | ⟨hda, hdb, hdc⟩
      · rcases hSort3 b c₀ d with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨a, b, c₀, d, ev_f a b c₀ d, hab, h1, h2,
            hPerm4 hMem4_0 hMem4_1 hMem4_2 hMem4_3 hMem4_0 hMem4_1 hMem4_2 hMem4_3,
            by simp only [L_f, List.mem_cons, true_or], rfl⟩
        · exact ⟨a, b, d, c₀, od_f a b d c₀, hab, h1, h2,
            hPerm4 hMem4_0 hMem4_1 hMem4_3 hMem4_2 hMem4_0 hMem4_1 hMem4_3 hMem4_2,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨a, c₀, b, d, od_f a c₀ b d, hac, h1, h2,
            hPerm4 hMem4_0 hMem4_2 hMem4_1 hMem4_3 hMem4_0 hMem4_2 hMem4_1 hMem4_3,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨a, c₀, d, b, ev_f a c₀ d b, hac, h1, h2,
            hPerm4 hMem4_0 hMem4_2 hMem4_3 hMem4_1 hMem4_0 hMem4_3 hMem4_1 hMem4_2,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨a, d, b, c₀, ev_f a d b c₀, had, h1, h2,
            hPerm4 hMem4_0 hMem4_3 hMem4_1 hMem4_2 hMem4_0 hMem4_2 hMem4_3 hMem4_1,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨a, d, c₀, b, od_f a d c₀ b, had, h1, h2,
            hPerm4 hMem4_0 hMem4_3 hMem4_2 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_1,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
      · rcases hSort3 a c₀ d with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨b, a, c₀, d, od_f b a c₀ d, hba, h1, h2,
            hPerm4 hMem4_1 hMem4_0 hMem4_2 hMem4_3 hMem4_1 hMem4_0 hMem4_2 hMem4_3,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨b, a, d, c₀, ev_f b a d c₀, hba, h1, h2,
            hPerm4 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_1 hMem4_0 hMem4_3 hMem4_2,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨b, c₀, a, d, ev_f b c₀ a d, hbc, h1, h2,
            hPerm4 hMem4_1 hMem4_2 hMem4_0 hMem4_3 hMem4_2 hMem4_0 hMem4_1 hMem4_3,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨b, c₀, d, a, od_f b c₀ d a, hbc, h1, h2,
            hPerm4 hMem4_1 hMem4_2 hMem4_3 hMem4_0 hMem4_3 hMem4_0 hMem4_1 hMem4_2,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨b, d, a, c₀, od_f b d a c₀, hbd, h1, h2,
            hPerm4 hMem4_1 hMem4_3 hMem4_0 hMem4_2 hMem4_2 hMem4_0 hMem4_3 hMem4_1,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨b, d, c₀, a, ev_f b d c₀ a, hbd, h1, h2,
            hPerm4 hMem4_1 hMem4_3 hMem4_2 hMem4_0 hMem4_3 hMem4_0 hMem4_2 hMem4_1,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
      · rcases hSort3 a b d with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨c₀, a, b, d, ev_f c₀ a b d, hca, h1, h2,
            hPerm4 hMem4_2 hMem4_0 hMem4_1 hMem4_3 hMem4_1 hMem4_2 hMem4_0 hMem4_3,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨c₀, a, d, b, od_f c₀ a d b, hca, h1, h2,
            hPerm4 hMem4_2 hMem4_0 hMem4_3 hMem4_1 hMem4_1 hMem4_3 hMem4_0 hMem4_2,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨c₀, b, a, d, od_f c₀ b a d, hcb, h1, h2,
            hPerm4 hMem4_2 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_1 hMem4_0 hMem4_3,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨c₀, b, d, a, ev_f c₀ b d a, hcb, h1, h2,
            hPerm4 hMem4_2 hMem4_1 hMem4_3 hMem4_0 hMem4_3 hMem4_1 hMem4_0 hMem4_2,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨c₀, d, a, b, ev_f c₀ d a b, hcd, h1, h2,
            hPerm4 hMem4_2 hMem4_3 hMem4_0 hMem4_1 hMem4_2 hMem4_3 hMem4_0 hMem4_1,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨c₀, d, b, a, od_f c₀ d b a, hcd, h1, h2,
            hPerm4 hMem4_2 hMem4_3 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_0 hMem4_1,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
      · rcases hSort3 a b c₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨d, a, b, c₀, od_f d a b c₀, hda, h1, h2,
            hPerm4 hMem4_3 hMem4_0 hMem4_1 hMem4_2 hMem4_1 hMem4_2 hMem4_3 hMem4_0,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨d, a, c₀, b, ev_f d a c₀ b, hda, h1, h2,
            hPerm4 hMem4_3 hMem4_0 hMem4_2 hMem4_1 hMem4_1 hMem4_3 hMem4_2 hMem4_0,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨d, b, a, c₀, ev_f d b a c₀, hdb, h1, h2,
            hPerm4 hMem4_3 hMem4_1 hMem4_0 hMem4_2 hMem4_2 hMem4_1 hMem4_3 hMem4_0,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩
        · exact ⟨d, b, c₀, a, od_f d b c₀ a, hdb, h1, h2,
            hPerm4 hMem4_3 hMem4_1 hMem4_2 hMem4_0 hMem4_3 hMem4_1 hMem4_2 hMem4_0,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨d, c₀, a, b, od_f d c₀ a b, hdc, h1, h2,
            hPerm4 hMem4_3 hMem4_2 hMem4_0 hMem4_1 hMem4_2 hMem4_3 hMem4_1 hMem4_0,
            by simp only [L_f, List.mem_cons, true_or, or_true], hOdTet _ _ _ _⟩
        · exact ⟨d, c₀, b, a, ev_f d c₀ b a, hdc, h1, h2,
            hPerm4 hMem4_3 hMem4_2 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_1 hMem4_0,
            by simp only [L_f, List.mem_cons, true_or, or_true], rfl⟩

    have hEmitForm : ∀ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht₀ : t₀ ∈ K₀.tets),
        ∀ t₁ ∈ sdTetEmit K₀ t₀ ht₀,
          ∃ x₀ x₁ x₂ x₃ : Fin K₀.n,
            ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t₀ ∧
            tetFinset t₁ = {sdMkInTet K₀ t₀ ht₀ {x₀}, sdMkInTet K₀ t₀ ht₀ {x₀, x₁},
              sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂}, sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂, x₃}} := by
      intro t₀ ht₀ t₁ ht₁
      dsimp only [sdTetEmit, tetFinset] at ht₁ ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁
      rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2,
          hPerm4 hMem4_0 hMem4_1 hMem4_2 hMem4_3 hMem4_0 hMem4_1 hMem4_2 hMem4_3, rfl⟩
      · exact ⟨t₀.1, t₀.2.2.1, t₀.2.2.2, t₀.2.1,
          hPerm4 hMem4_0 hMem4_2 hMem4_3 hMem4_1 hMem4_0 hMem4_3 hMem4_1 hMem4_2, rfl⟩
      · exact ⟨t₀.1, t₀.2.2.2, t₀.2.1, t₀.2.2.1,
          hPerm4 hMem4_0 hMem4_3 hMem4_1 hMem4_2 hMem4_0 hMem4_2 hMem4_3 hMem4_1, rfl⟩
      · exact ⟨t₀.2.1, t₀.1, t₀.2.2.2, t₀.2.2.1,
          hPerm4 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_1 hMem4_0 hMem4_3 hMem4_2, rfl⟩
      · exact ⟨t₀.2.1, t₀.2.2.1, t₀.1, t₀.2.2.2,
          hPerm4 hMem4_1 hMem4_2 hMem4_0 hMem4_3 hMem4_2 hMem4_0 hMem4_1 hMem4_3, rfl⟩
      · exact ⟨t₀.2.1, t₀.2.2.2, t₀.2.2.1, t₀.1,
          hPerm4 hMem4_1 hMem4_3 hMem4_2 hMem4_0 hMem4_3 hMem4_0 hMem4_2 hMem4_1, rfl⟩
      · exact ⟨t₀.2.2.1, t₀.1, t₀.2.1, t₀.2.2.2,
          hPerm4 hMem4_2 hMem4_0 hMem4_1 hMem4_3 hMem4_1 hMem4_2 hMem4_0 hMem4_3, rfl⟩
      · exact ⟨t₀.2.2.1, t₀.2.1, t₀.2.2.2, t₀.1,
          hPerm4 hMem4_2 hMem4_1 hMem4_3 hMem4_0 hMem4_3 hMem4_1 hMem4_0 hMem4_2, rfl⟩
      · exact ⟨t₀.2.2.1, t₀.2.2.2, t₀.1, t₀.2.1,
          hPerm4 hMem4_2 hMem4_3 hMem4_0 hMem4_1 hMem4_2 hMem4_3 hMem4_0 hMem4_1, rfl⟩
      · exact ⟨t₀.2.2.2, t₀.1, t₀.2.2.1, t₀.2.1,
          hPerm4 hMem4_3 hMem4_0 hMem4_2 hMem4_1 hMem4_1 hMem4_3 hMem4_2 hMem4_0, rfl⟩
      · exact ⟨t₀.2.2.2, t₀.2.1, t₀.1, t₀.2.2.1,
          hPerm4 hMem4_3 hMem4_1 hMem4_0 hMem4_2 hMem4_2 hMem4_1 hMem4_3 hMem4_0, rfl⟩
      · exact ⟨t₀.2.2.2, t₀.2.2.1, t₀.2.1, t₀.1,
          hPerm4 hMem4_3 hMem4_2 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_1 hMem4_0, rfl⟩
      · exact ⟨t₀.1, t₀.2.1, t₀.2.2.2, t₀.2.2.1,
          hPerm4 hMem4_0 hMem4_1 hMem4_3 hMem4_2 hMem4_0 hMem4_1 hMem4_3 hMem4_2, hOdTet _ _ _ _⟩
      · exact ⟨t₀.1, t₀.2.2.2, t₀.2.2.1, t₀.2.1,
          hPerm4 hMem4_0 hMem4_3 hMem4_2 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_1, hOdTet _ _ _ _⟩
      · exact ⟨t₀.1, t₀.2.2.1, t₀.2.1, t₀.2.2.2,
          hPerm4 hMem4_0 hMem4_2 hMem4_1 hMem4_3 hMem4_0 hMem4_2 hMem4_1 hMem4_3, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.1, t₀.1, t₀.2.2.1, t₀.2.2.2,
          hPerm4 hMem4_1 hMem4_0 hMem4_2 hMem4_3 hMem4_1 hMem4_0 hMem4_2 hMem4_3, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.1, t₀.2.2.2, t₀.1, t₀.2.2.1,
          hPerm4 hMem4_1 hMem4_3 hMem4_0 hMem4_2 hMem4_2 hMem4_0 hMem4_3 hMem4_1, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.1, t₀.2.2.1, t₀.2.2.2, t₀.1,
          hPerm4 hMem4_1 hMem4_2 hMem4_3 hMem4_0 hMem4_3 hMem4_0 hMem4_1 hMem4_2, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.2.1, t₀.1, t₀.2.2.2, t₀.2.1,
          hPerm4 hMem4_2 hMem4_0 hMem4_3 hMem4_1 hMem4_1 hMem4_3 hMem4_0 hMem4_2, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.2.1, t₀.2.2.2, t₀.2.1, t₀.1,
          hPerm4 hMem4_2 hMem4_3 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_0 hMem4_1, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.2.1, t₀.2.1, t₀.1, t₀.2.2.2,
          hPerm4 hMem4_2 hMem4_1 hMem4_0 hMem4_3 hMem4_2 hMem4_1 hMem4_0 hMem4_3, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.2.2, t₀.1, t₀.2.1, t₀.2.2.1,
          hPerm4 hMem4_3 hMem4_0 hMem4_1 hMem4_2 hMem4_1 hMem4_2 hMem4_3 hMem4_0, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.2.2, t₀.2.2.1, t₀.1, t₀.2.1,
          hPerm4 hMem4_3 hMem4_2 hMem4_0 hMem4_1 hMem4_2 hMem4_3 hMem4_1 hMem4_0, hOdTet _ _ _ _⟩
      · exact ⟨t₀.2.2.2, t₀.2.1, t₀.2.2.1, t₀.1,
          hPerm4 hMem4_3 hMem4_1 hMem4_2 hMem4_0 hMem4_3 hMem4_1 hMem4_2 hMem4_0, hOdTet _ _ _ _⟩

    have hEmitSub : ∀ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht₀ : t₀ ∈ K₀.tets),
        ∀ t₁ ∈ sdTetEmit K₀ t₀ ht₀, ∀ u ∈ tetFinset t₁, sdSimplexDef K₀ u ⊆ tetFinset t₀ := by
      intro t₀ ht₀ t₁ ht₁ u hu
      obtain ⟨x₀, x₁, x₂, x₃, hx_eq, ht₁_eq⟩ := hEmitForm t₀ ht₀ t₁ ht₁
      rw [ht₁_eq] at hu
      have hs01 : ({x₀} : Finset (Fin K₀.n)) ⊆ {x₀, x₁} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hs12 : ({x₀, x₁} : Finset (Fin K₀.n)) ⊆ {x₀, x₁, x₂} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hs23 : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) ⊆ {x₀, x₁, x₂, x₃} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hs3 : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := le_of_eq hx_eq
      have hs2 : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := hs23.trans hs3
      have hs1 : ({x₀, x₁} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := hs12.trans hs2
      have hs0 : ({x₀} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := hs01.trans hs1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [hMkDef t₀ ht₀ {x₀} (Finset.singleton_nonempty _) hs0]; exact hs0
      · rw [hMkDef t₀ ht₀ {x₀, x₁} (Finset.insert_nonempty _ _) hs1]; exact hs1
      · rw [hMkDef t₀ ht₀ {x₀, x₁, x₂} (Finset.insert_nonempty _ _) hs2]; exact hs2
      · rw [hMkDef t₀ ht₀ {x₀, x₁, x₂, x₃} (Finset.insert_nonempty _ _) hs3]; exact hs3

    have hUnpackSdTets : ∀ t₁ : Fin (sdVertCard K₀) × Fin (sdVertCard K₀) ×
        Fin (sdVertCard K₀) × Fin (sdVertCard K₀),
        t₁ ∈ sdTets K₀ ↔
        ∃ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht₀ : t₀ ∈ K₀.tets),
          t₁ ∈ sdTetEmit K₀ t₀ ht₀ := by
      intro t₁
      unfold sdTets
      constructor
      · intro h
        rcases List.mem_flatMap.mp h with ⟨⟨t₀, ht₀⟩, _, hmem⟩
        exact ⟨t₀, ht₀, hmem⟩
      · rintro ⟨t₀, ht₀, hmem⟩
        exact List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, hmem⟩

    have hOrd : csus_bce_OrderComplexSpec K₀ := by
      dsimp only [csus_bce_OrderComplexSpec, CombMan3.isSimplexOf, sdCombMan]
      intro E
      constructor
      · rintro ⟨hE_ne, t₁, ht₁_mem, hE_sub⟩
        refine ⟨hE_ne, fun u₁ hu₁ u₂ hu₂ => ?_⟩
        obtain ⟨t₀, ht₀, ht₁_emit⟩ := (hUnpackSdTets t₁).mp ht₁_mem
        obtain ⟨x₀, x₁, x₂, x₃, hx_eq, ht₁_eq⟩ := hEmitForm t₀ ht₀ t₁ ht₁_emit
        have hs01 : ({x₀} : Finset (Fin K₀.n)) ⊆ {x₀, x₁} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hs12 : ({x₀, x₁} : Finset (Fin K₀.n)) ⊆ {x₀, x₁, x₂} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hs23 : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) ⊆ {x₀, x₁, x₂, x₃} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hs3 : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := le_of_eq hx_eq
        have hs2 : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := hs23.trans hs3
        have hs1 : ({x₀, x₁} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := hs12.trans hs2
        have hs0 : ({x₀} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := hs01.trans hs1
        have h1 : u₁ ∈ tetFinset t₁ := hE_sub hu₁
        have h2 : u₂ ∈ tetFinset t₁ := hE_sub hu₂
        rw [ht₁_eq] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hd0 := hMkDef t₀ ht₀ {x₀} (Finset.singleton_nonempty _) hs0
        have hd1 := hMkDef t₀ ht₀ {x₀, x₁} (Finset.insert_nonempty _ _) hs1
        have hd2 := hMkDef t₀ ht₀ {x₀, x₁, x₂} (Finset.insert_nonempty _ _) hs2
        have hd3 := hMkDef t₀ ht₀ {x₀, x₁, x₂, x₃} (Finset.insert_nonempty _ _) hs3
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
        · exact Or.inl (Finset.Subset.refl _)
        · rw [hd0, hd1]; exact Or.inl hs01
        · rw [hd0, hd2]; exact Or.inl (hs01.trans hs12)
        · rw [hd0, hd3]; exact Or.inl (hs01.trans (hs12.trans hs23))
        · rw [hd1, hd0]; exact Or.inr hs01
        · exact Or.inl (Finset.Subset.refl _)
        · rw [hd1, hd2]; exact Or.inl hs12
        · rw [hd1, hd3]; exact Or.inl (hs12.trans hs23)
        · rw [hd2, hd0]; exact Or.inr (hs01.trans hs12)
        · rw [hd2, hd1]; exact Or.inr hs12
        · exact Or.inl (Finset.Subset.refl _)
        · rw [hd2, hd3]; exact Or.inl hs23
        · rw [hd3, hd0]; exact Or.inr (hs01.trans (hs12.trans hs23))
        · rw [hd3, hd1]; exact Or.inr (hs12.trans hs23)
        · rw [hd3, hd2]; exact Or.inr hs23
        · exact Or.inl (Finset.Subset.refl _)
      · rintro ⟨hE_ne, hChain⟩
        obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
          Finset.exists_max_image E (fun u => (sdSimplexDef K₀ u).card) hE_ne
        have hSub_max : ∀ u ∈ E, sdSimplexDef K₀ u ⊆ sdSimplexDef K₀ u_max := by
          intro u hu
          rcases hChain u hu u_max hu_max_mem with h1 | h2
          · exact h1
          · rw [Finset.eq_of_subset_of_card_le h2 (hu_max u hu)]
        have hmax_vert : sdSimplexDef K₀ u_max ∈ sdVertFinset K₀ := ((sdVertEquiv K₀).symm u_max).2
        obtain ⟨_, _, t₀, ht₀, hmax_t0⟩ := Finset.mem_filter.mp hmax_vert
        have hSub_t0 : ∀ u ∈ E, sdSimplexDef K₀ u ⊆ tetFinset t₀ :=
          fun u hu => (hSub_max u hu).trans hmax_t0
        let k : Fin K₀.n → ℕ := fun x => (E.filter (fun u => x ∉ sdSimplexDef K₀ u)).card
        have hk_lt : ∀ u ∈ E, ∀ x ∈ sdSimplexDef K₀ u, ∀ y : Fin K₀.n, y ∉ sdSimplexDef K₀ u →
            k x < k y := by
          intro u hu x hx_in y hy_out
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
          · intro u' hu'
            obtain ⟨hu'_E, hx_out'⟩ := Finset.mem_filter.mp hu'
            refine Finset.mem_filter.mpr ⟨hu'_E, fun hy_in => ?_⟩
            rcases hChain u hu u' hu'_E with hsub | hsub
            · exact hx_out' (hsub hx_in)
            · exact hy_out (hsub hy_in)
          · refine ⟨u, Finset.mem_filter.mpr ⟨hu, hy_out⟩, fun hmem => ?_⟩
            exact (Finset.mem_filter.mp hmem).2 hx_in
        let mk := sdMkInTet K₀ t₀ ht₀
        obtain ⟨x₀, x₁, x₂, x₃, t₁, hk01, hk12, hk23, hx_eq, ht₁_emit, ht₁_eq⟩ :=
          hSort4Gen k mk t₀.1 t₀.2.1 t₀.2.2.1 t₀.2.2.2
        have ht₁_mem : t₁ ∈ sdTets K₀ := (hUnpackSdTets t₁).mpr ⟨t₀, ht₀, ht₁_emit⟩
        refine ⟨hE_ne, t₁, ht₁_mem, fun u hu => ?_⟩
        rw [ht₁_eq]
        let s := sdSimplexDef K₀ u
        have hs_vert : s ∈ sdVertFinset K₀ := ((sdVertEquiv K₀).symm u).2
        have hs_ne : s.Nonempty := (Finset.mem_filter.mp hs_vert).2.1
        have hs_sub : s ⊆ ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) := by
          rw [hx_eq]; exact hSub_t0 u hu
        have hs3_sub : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := le_of_eq hx_eq
        have hs2_sub : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := by
          intro z hz; apply hs3_sub; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hs1_sub : ({x₀, x₁} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := by
          intro z hz; apply hs2_sub; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hs0_sub : ({x₀} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := by
          intro z hz; apply hs1_sub; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        by_cases hx3 : x₃ ∈ s
        · have hx0 : x₀ ∈ s := by
            by_contra hn; have := hk_lt u hu x₃ hx3 x₀ hn; omega
          have hx1 : x₁ ∈ s := by
            by_contra hn; have := hk_lt u hu x₃ hx3 x₁ hn; omega
          have hx2 : x₂ ∈ s := by
            by_contra hn; have := hk_lt u hu x₃ hx3 x₂ hn; omega
          have hs_eq : s = {x₀, x₁, x₂, x₃} := by
            refine Finset.Subset.antisymm hs_sub ?_
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have hu_eq : (u : Fin (sdVertCard K₀)) = mk {x₀, x₁, x₂, x₃} := hInjDef (by
            rw [hMkDef t₀ ht₀ {x₀, x₁, x₂, x₃} (Finset.insert_nonempty _ _) hs3_sub, ← hs_eq])
          rw [hu_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
        · by_cases hx2 : x₂ ∈ s
          · have hx0 : x₀ ∈ s := by
              by_contra hn; have := hk_lt u hu x₂ hx2 x₀ hn; omega
            have hx1 : x₁ ∈ s := by
              by_contra hn; have := hk_lt u hu x₂ hx2 x₁ hn; omega
            have hs_eq : s = {x₀, x₁, x₂} := by
              refine Finset.Subset.antisymm ?_ ?_
              · intro z hz
                have hz4 := hs_sub hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
                rcases hz4 with rfl | rfl | rfl | rfl
                · tauto
                · tauto
                · tauto
                · exact False.elim (hx3 hz)
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
            have hu_eq : (u : Fin (sdVertCard K₀)) = mk {x₀, x₁, x₂} := hInjDef (by
              rw [hMkDef t₀ ht₀ {x₀, x₁, x₂} (Finset.insert_nonempty _ _) hs2_sub, ← hs_eq])
            rw [hu_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · by_cases hx1 : x₁ ∈ s
            · have hx0 : x₀ ∈ s := by
                by_contra hn; have := hk_lt u hu x₁ hx1 x₀ hn; omega
              have hs_eq : s = {x₀, x₁} := by
                refine Finset.Subset.antisymm ?_ ?_
                · intro z hz
                  have hz4 := hs_sub hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
                  rcases hz4 with rfl | rfl | rfl | rfl
                  · tauto
                  · tauto
                  · exact False.elim (hx2 hz)
                  · exact False.elim (hx3 hz)
                · intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
              have hu_eq : (u : Fin (sdVertCard K₀)) = mk {x₀, x₁} := hInjDef (by
                rw [hMkDef t₀ ht₀ {x₀, x₁} (Finset.insert_nonempty _ _) hs1_sub, ← hs_eq])
              rw [hu_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · obtain ⟨z₀, hz₀⟩ := hs_ne
              have hz₀_eq : z₀ = x₀ := by
                have hz4 := hs_sub hz₀
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
                rcases hz4 with rfl | rfl | rfl | rfl
                · rfl
                · exact False.elim (hx1 hz₀)
                · exact False.elim (hx2 hz₀)
                · exact False.elim (hx3 hz₀)
              have hx0 : x₀ ∈ s := hz₀_eq ▸ hz₀
              have hs_eq : s = {x₀} := by
                refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hx0)
                intro z hz
                have hz4 := hs_sub hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
                rcases hz4 with rfl | rfl | rfl | rfl
                · rfl
                · exact False.elim (hx1 hz)
                · exact False.elim (hx2 hz)
                · exact False.elim (hx3 hz)
              have hu_eq : (u : Fin (sdVertCard K₀)) = mk {x₀} := hInjDef (by
                rw [hMkDef t₀ ht₀ {x₀} (Finset.singleton_nonempty _) hs0_sub, ← hs_eq])
              rw [hu_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]

    
    have hContGeom : ∀ K : CombMan3, Continuous K.geomMap := by
      intro K
      unfold CombMan3.geomMap
      exact continuous_finset_sum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)

    have hCompCarr : ∀ K : CombMan3, IsCompact K.carrier := by
      intro K
      have hCompSimp : ∀ s : Finset (Fin K.n), IsCompact (simplexCarrier K.n s) := by
        intro s
        have hClosed : IsClosed (simplexCarrier K.n s) := by
          have hEq : simplexCarrier K.n s =
              (⋂ i : Fin K.n, {w : Fin K.n → ℝ | 0 ≤ w i}) ∩
              ({w : Fin K.n → ℝ | ∑ i : Fin K.n, w i = 1} ∩
                ⋂ i : Fin K.n, ⋂ (_ : i ∉ s), {w : Fin K.n → ℝ | w i = 0}) := by
            ext w
            simp only [simplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
          rw [hEq]
          refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
          refine (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
            continuous_const).inter ?_
          exact isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const
        refine IsCompact.of_isClosed_subset
          (isCompact_univ_pi (fun _ : Fin K.n => isCompact_Icc (a := (0 : ℝ)) (b := 1))) hClosed ?_
        rintro w ⟨hw_nonneg, hw_sum, _⟩ i -
        refine ⟨hw_nonneg i, ?_⟩
        rw [← hw_sum]
        exact Finset.single_le_sum (fun j _ => hw_nonneg j) (Finset.mem_univ i)
      letI := Classical.decEq (Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, simplexCarrier K.n (tetFinset t) := by
        ext w
        simp only [CombMan3.carrier, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_toFinset, exists_prop]
      rw [hEq]
      exact K.tets.toFinset.isCompact_biUnion (fun t _ => hCompSimp (tetFinset t))

    have hComp0 : IsCompact K₀.carrier := hCompCarr K₀
    have hComp1 : IsCompact K₁.carrier := hCompCarr K₁
    have hContGeom0 : Continuous K₀.geomMap := hContGeom K₀
    have hContGeom1 : Continuous K₁.geomMap := hContGeom K₁

    let subSet : Finset (Fin K₁.n) → Set R3 := fun S =>
      {y : R3 | ∃ w ∈ K₁.carrier, (∀ u : Fin K₁.n, 0 < w u → u ∈ S) ∧ K₁.geomMap w = y}

    have hSubClosed : ∀ S : Finset (Fin K₁.n), IsClosed (subSet S) := by
      intro S
      have hEq : subSet S =
          K₁.geomMap '' (K₁.carrier ∩ ⋂ u : Fin K₁.n, ⋂ (_ : u ∉ S), {w : Fin K₁.n → ℝ | w u = 0}) := by
        ext y
        simp only [subSet, Set.mem_setOf_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨w, hw_carr, hw_supp, rfl⟩
          refine ⟨w, ⟨hw_carr, fun u hu_not => ?_⟩, rfl⟩
          rcases hw_carr with ⟨t₁, _, hw_nonneg, _, _⟩
          rcases lt_or_eq_of_le (hw_nonneg u) with hpos | hzero
          · exact False.elim (hu_not (hw_supp u hpos))
          · exact hzero.symm
        · rintro ⟨w, ⟨hw_carr, hw_zero⟩, rfl⟩
          refine ⟨w, hw_carr, fun u hu_pos => ?_, rfl⟩
          by_contra hu_not
          linarith [hw_zero u hu_not]
      rw [hEq]
      have hClosedZero : IsClosed (⋂ u : Fin K₁.n, ⋂ (_ : u ∉ S), {w : Fin K₁.n → ℝ | w u = 0}) :=
        isClosed_iInter fun u => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply u) continuous_const
      exact ((hComp1.inter_right hClosedZero).image hContGeom1).isClosed

    have hBaryMemSimp : ∀ {n : ℕ} {s s' : Finset (Fin n)}, s.Nonempty → s ⊆ s' →
        simpBarycenter n s ∈ simplexCarrier n s' := by
      intro n s s' hs_ne hs_sub
      have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs_ne)
      have hcard_nonneg : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
      refine ⟨fun i => ?_, ?_, fun i hi_not => ?_⟩
      · simp only [simpBarycenter]
        split_ifs
        · exact div_nonneg zero_le_one hcard_nonneg
        · exact le_rfl
      · simp only [simpBarycenter, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        exact mul_one_div_cancel hcard_ne
      · have hi_not_s : i ∉ s := fun hi_s => hi_not (hs_sub hi_s)
        simp only [simpBarycenter, if_neg hi_not_s]

    have hSingleCarr1 : ∀ u : Fin K₁.n,
        simpBarycenter K₁.n {u} ∈ K₁.carrier ∧ K₁.geomMap (simpBarycenter K₁.n {u}) = K₁.pos u := by
      intro u
      have hSimp1 : K₁.isSimplexOf ({u} : Finset (Fin K₁.n)) := by
        refine (hOrd {u}).mpr ⟨Finset.singleton_nonempty u, ?_⟩
        intro u₁ hu₁ u₂ hu₂
        rw [Finset.mem_singleton.mp hu₁, Finset.mem_singleton.mp hu₂]
        exact Or.inl (Finset.Subset.refl _)
      obtain ⟨_, t₁, ht₁, hu_sub⟩ := hSimp1
      refine ⟨⟨t₁, ht₁, hBaryMemSimp (Finset.singleton_nonempty u) hu_sub⟩, ?_⟩
      unfold CombMan3.geomMap simpBarycenter
      simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

    have hVertSubMem : ∀ {S : Finset (Fin K₁.n)} {u : Fin K₁.n}, u ∈ S → K₁.pos u ∈ subSet S := by
      intro S u hu
      refine ⟨simpBarycenter K₁.n {u}, (hSingleCarr1 u).1, ?_, (hSingleCarr1 u).2⟩
      intro v hv_pos
      by_contra hv_not
      have hv_ne : v ≠ u := fun hEq => hv_not (hEq ▸ hu)
      simp only [simpBarycenter, Finset.mem_singleton, if_neg hv_ne] at hv_pos
      exact lt_irrefl 0 hv_pos

    have hContPsi : Continuous (sdPsi K₀) := by
      refine continuous_pi fun u => ?_
      unfold sdPsi
      dsimp only
      let s := sdSimplexDef K₀ u
      have hs : s.Nonempty := (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2.1
      have hContInf : Continuous (fun z : Fin K₀.n → ℝ => s.inf' hs z) :=
        Continuous.finset_inf'_apply hs (fun i _ => continuous_apply i)
      have hContOut : Continuous (fun z : Fin K₀.n → ℝ => sdOutMax K₀.n s z) := by
        unfold sdOutMax
        by_cases hc : (Finset.univ \ s).Nonempty
        · simp only [dif_pos hc]
          exact continuous_const.max (Continuous.finset_sup'_apply hc (fun i _ => continuous_apply i))
        · simp only [dif_neg hc]
          exact continuous_const
      exact continuous_const.mul (continuous_const.max (hContInf.sub hContOut))

    have hInclGeom : ∀ w : Fin K₁.n → ℝ, K₀.geomMap (sdInclusion K₀ w) = K₁.geomMap w := by
      intro w
      change (∑ i : Fin K₀.n,
        (∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) • K₀.pos i) =
        ∑ u : Fin K₁.n, w u • K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ u))
      calc ∑ i : Fin K₀.n,
            (∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) • K₀.pos i
          = ∑ i : Fin K₀.n, ∑ u : Fin K₁.n,
              (w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) • K₀.pos i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_smul
        _ = ∑ u : Fin K₁.n, ∑ i : Fin K₀.n,
              w u • (simpBarycenter K₀.n (sdSimplexDef K₀ u) i • K₀.pos i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => mul_smul _ _ _
        _ = ∑ u : Fin K₁.n, w u • K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ u)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.smul_sum]; rfl

    have hInclTet : ∀ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht₀ : t₀ ∈ K₀.tets),
        ∀ t₁ ∈ sdTetEmit K₀ t₀ ht₀, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
          sdInclusion K₀ w ∈ simplexCarrier K₀.n (tetFinset t₀) := by
      intro t₀ ht₀ t₁ ht₁ w ⟨hw_nonneg, hw_sum, hw_supp⟩
      refine ⟨fun i => ?_, ?_, fun i hi_not => ?_⟩
      · change 0 ≤ ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i
        refine Finset.sum_nonneg fun u _ => mul_nonneg (hw_nonneg u) ?_
        simp only [simpBarycenter]
        split_ifs
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
        · exact le_rfl
      · change (∑ i : Fin K₀.n, ∑ u : Fin K₁.n,
          w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) = 1
        rw [Finset.sum_comm]
        have hBary1 : ∀ u : Fin K₁.n, ∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef K₀ u) i = 1 := by
          intro u
          have hs : (sdSimplexDef K₀ u).Nonempty :=
            (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2.1
          exact (hBaryMemSimp hs (Finset.subset_univ _)).2.1
        calc ∑ u : Fin K₁.n, ∑ i : Fin K₀.n, w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i
            = ∑ u : Fin K₁.n, w u * (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef K₀ u) i) := by
              refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ u : Fin K₁.n, w u := by
              refine Finset.sum_congr rfl fun u _ => by rw [hBary1 u, mul_one]
          _ = 1 := hw_sum
      · change (∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) = 0
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u ∈ tetFinset t₁
        · have hi_not_u : i ∉ sdSimplexDef K₀ u :=
            fun hi_u => hi_not (hEmitSub t₀ ht₀ t₁ ht₁ u hu hi_u)
          simp only [simpBarycenter, if_neg hi_not_u, mul_zero]
        · rw [hw_supp u hu, zero_mul]

    have hInclPsi : ∀ z ∈ K₀.carrier, sdInclusion K₀ (sdPsi K₀ z) = z := by
      intro z hz
      obtain ⟨hPsi_carr, hPsi_geom⟩ := hSdPsi z hz
      obtain ⟨t₁, ht₁_mem, hPsi_tet⟩ := hPsi_carr
      obtain ⟨t₀, ht₀, ht₁_emit⟩ := (hUnpackSdTets t₁).mp ht₁_mem
      have hIncl_carr : sdInclusion K₀ (sdPsi K₀ z) ∈ K₀.carrier :=
        ⟨t₀, ht₀, hInclTet t₀ ht₀ t₁ ht₁_emit _ hPsi_tet⟩
      exact hK0_inj hIncl_carr hz (by rw [hInclGeom, hPsi_geom])

    have hExistsBary0 : ∃ bary₀ : R3 → (Fin K₀.n → ℝ),
        ContinuousOn bary₀ W_core ∧
        (∀ y ∈ W_core, bary₀ y ∈ K₀.carrier ∧ K₀.geomMap (bary₀ y) = y) ∧
        (∀ z ∈ K₀.carrier, bary₀ (K₀.geomMap z) = z) := by
      letI := Classical.propDecidable
      haveI : CompactSpace ↥K₀.carrier := isCompact_iff_compactSpace.mp hComp0
      have hImgSub : ∀ z : ↥K₀.carrier, K₀.geomMap z.1 ∈ W_core := by
        intro z; rw [← hK0_img]; exact ⟨z.1, z.2, rfl⟩
      let f₀ : ↥K₀.carrier → ↥W_core := fun z => ⟨K₀.geomMap z.1, hImgSub z⟩
      have hBij_f₀ : Function.Bijective f₀ := by
        refine ⟨fun z₁ z₂ hEq => Subtype.ext (hK0_inj z₁.2 z₂.2 (congrArg Subtype.val hEq)), ?_⟩
        rintro ⟨y, hy⟩
        rw [← hK0_img] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
      let e₀ : ↥K₀.carrier ≃ ↥W_core := Equiv.ofBijective f₀ hBij_f₀
      have he₀_val : ∀ z : ↥K₀.carrier, (e₀ z).1 = K₀.geomMap z.1 := fun _ => rfl
      have hCont_e₀ : Continuous e₀ :=
        Continuous.subtype_mk (hContGeom0.comp continuous_subtype_val) _
      let hHomeo₀ : ↥K₀.carrier ≃ₜ ↥W_core := Continuous.homeoOfEquivCompactToT2 hCont_e₀
      let bary₀ : R3 → (Fin K₀.n → ℝ) :=
        fun y => if hy : y ∈ W_core then (hHomeo₀.symm ⟨y, hy⟩).1 else 0
      refine ⟨bary₀, ?_, ?_, ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        have hDomEq : W_core.domRestrict bary₀ = fun y : ↥W_core => (hHomeo₀.symm y).1 := by
          funext y
          exact dif_pos y.2
        rw [hDomEq]
        exact continuous_subtype_val.comp hHomeo₀.continuous_invFun
      · intro y hy
        have hb_eq : bary₀ y = (hHomeo₀.symm ⟨y, hy⟩).1 := dif_pos hy
        rw [hb_eq]
        refine ⟨(hHomeo₀.symm ⟨y, hy⟩).2, ?_⟩
        exact congrArg Subtype.val (hHomeo₀.apply_symm_apply ⟨y, hy⟩)
      · intro z hz
        have hy : K₀.geomMap z ∈ W_core := by
          rw [← hK0_img]
          exact ⟨z, hz, rfl⟩
        have hb_eq : bary₀ (K₀.geomMap z) = (hHomeo₀.symm ⟨K₀.geomMap z, hy⟩).1 := dif_pos hy
        rw [hb_eq]
        have harg : (⟨K₀.geomMap z, hy⟩ : ↥W_core) = hHomeo₀ ⟨z, hz⟩ :=
          Subtype.ext (he₀_val ⟨z, hz⟩).symm
        rw [harg, hHomeo₀.symm_apply_apply]

    obtain ⟨bary₀, hContBary0, hBaryRight, hBaryLeft⟩ := hExistsBary0

    
    have hCubeNorm : ∀ x ∈ openCube3 R_box, ‖x‖ < 2 * R_box := by
      intro x hx
      have hsq : ∀ i : Fin 3, |x i| ^ 2 < R_box ^ 2 := by
        intro i
        have hi : |x i| < R_box := hx i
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

    have hTetCard4 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := by
      intro t ht
      have hdet := hK0_det t ht
      let p0 := K₀.pos t.1
      let p1 := K₀.pos t.2.1
      let p2 := K₀.pos t.2.2.1
      let p3 := K₀.pos t.2.2.2
      have h01 : t.1 ≠ t.2.1 := by
        intro hEq; rw [hEq] at hdet
        have : det3Vec (p1 - p1) (p2 - p1) (p3 - p1) = 0 := by
          unfold det3Vec; simp
        linarith
      have h02 : t.1 ≠ t.2.2.1 := by
        intro hEq; rw [hEq] at hdet
        have : det3Vec (p1 - p2) (p2 - p2) (p3 - p2) = 0 := by
          unfold det3Vec; simp
        linarith
      have h03 : t.1 ≠ t.2.2.2 := by
        intro hEq; rw [hEq] at hdet
        have : det3Vec (p1 - p3) (p2 - p3) (p3 - p3) = 0 := by
          unfold det3Vec; simp
        linarith
      have h12 : t.2.1 ≠ t.2.2.1 := by
        intro hEq; rw [hEq] at hdet
        have : det3Vec (p2 - p0) (p2 - p0) (p3 - p0) = 0 := by
          unfold det3Vec; ring
        linarith
      have h13 : t.2.1 ≠ t.2.2.2 := by
        intro hEq; rw [hEq] at hdet
        have : det3Vec (p3 - p0) (p2 - p0) (p3 - p0) = 0 := by
          unfold det3Vec; ring
        linarith
      have h23 : t.2.2.1 ≠ t.2.2.2 := by
        intro hEq; rw [hEq] at hdet
        have : det3Vec (p1 - p0) (p3 - p0) (p3 - p0) = 0 := by
          unfold det3Vec; ring
        linarith
      simp [tetFinset, h01, h02, h03, h12, h13, h23]

    have hMemVS1 : ∀ u : Fin K₁.n, u ∈ V_S₁ ↔ sdSimplexDef K₀ u ⊆ V_S₀ := by
      intro u
      simp only [V_S₁, csus_VS1, Finset.mem_filter, Finset.mem_univ, true_and]

    have hMemBlockVerts : ∀ (sgn : ℝ) (σ : Finset (Fin K₀.n)) (u : Fin K₁.n),
        u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ ↔
          σ ⊆ sdSimplexDef K₀ u ∧
          (sdSimplexDef K₀ u ∩ V_S₀).Nonempty ∧
          ¬ (sdSimplexDef K₀ u ⊆ V_S₀) ∧
          sideOfSimp (sdSimplexDef K₀ u) = sgn := by
      intro sgn σ u
      have hDecEq : ((fun a b : Fin K₀.n => Classical.propDecidable (a = b)) : DecidableEq (Fin K₀.n)) =
          instDecidableEqFin K₀.n := by
        funext a b
        exact Subsingleton.elim _ _
      constructor
      · intro h
        obtain ⟨_, h1, h2, h3, h4⟩ := Iff.mp (@Finset.mem_filter _ _ (Classical.decPred _) _ u) h
        rw [hDecEq] at h2
        exact ⟨h1, h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine Iff.mpr (@Finset.mem_filter _ _ (Classical.decPred _) _ u)
          ⟨Finset.mem_univ u, h1, ?_, h3, h4⟩
        rw [hDecEq]
        exact h2

    have hBlocks : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
        ∃ (q₀ : R3) (H_B : ℝ × R3 → R3),
          q₀ ∈ B_set ∧
          ContinuousOn H_B (Set.Icc (0 : ℝ) 1 ×ˢ B_set) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ B_set, H_B (t, q) ∈ B_set) ∧
          (∀ q ∈ B_set, H_B (0, q) = q ∧ H_B (1, q) = q₀) := by
      intro σ hσ_mem hσ_sub sgn hsgn
      let B_verts := csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ
      let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
      have hBset_eq : B_set = subSet B_verts := rfl

      obtain ⟨_, hσ_ne, t_σ, ht_σ, hσ_t⟩ := Finset.mem_filter.mp hσ_mem
      obtain ⟨f_σ, hf_card, hf_simp, hσ_f, hf_sub⟩ := hVS0_dim2 σ hσ_mem hσ_sub
      obtain ⟨t_star, ⟨ht_star, hf_tstar, hside_tstar⟩, _⟩ :=
        hSide_face f_σ hf_card hf_simp hf_sub sgn hsgn
      have htstar_card : (tetFinset t_star).card = 4 := hTetCard4 t_star ht_star
      have htstar_ne : (tetFinset t_star).Nonempty :=
        Finset.card_pos.mp (by omega)
      have htstar_vert : tetFinset t_star ∈ sdVertFinset K₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htstar_ne, t_star, ht_star, (Finset.Subset.refl _)⟩
      have htstar_not_sub : ¬ (tetFinset t_star ⊆ V_S₀) := by
        intro hsub
        obtain ⟨f', hf'_card, _, hsub', _⟩ := hVS0_dim2 (tetFinset t_star) htstar_vert hsub
        have hle := Finset.card_le_card hsub'
        omega
      have htstar_inter : (tetFinset t_star ∩ V_S₀).Nonempty := by
        obtain ⟨v₀, hv₀⟩ := hσ_ne
        exact ⟨v₀, Finset.mem_inter.mpr ⟨hf_tstar (hσ_f hv₀), hσ_sub hv₀⟩⟩
      let u_star : Fin K₁.n := sdVertEquiv K₀ ⟨tetFinset t_star, htstar_vert⟩
      have hustar_def : sdSimplexDef K₀ u_star = tetFinset t_star := by
        simp only [u_star, sdSimplexDef, Equiv.symm_apply_apply]
      have hustar_B : u_star ∈ B_verts := by
        rw [hMemBlockVerts, hustar_def]
        exact ⟨hσ_f.trans hf_tstar, htstar_inter, htstar_not_sub, hside_tstar⟩
      let q₀ : R3 := K₁.pos u_star
      have hq₀_B : q₀ ∈ B_set := hVertSubMem hustar_B

      let u_σ : Fin K₁.n := sdVertEquiv K₀ ⟨σ, hσ_mem⟩
      have huσ_def : sdSimplexDef K₀ u_σ = σ := by
        simp only [u_σ, sdSimplexDef, Equiv.symm_apply_apply]
      have huσ_VS1 : u_σ ∈ V_S₁ := by
        rw [hMemVS1, huσ_def]
        exact hσ_sub
      have huσ_not_B : u_σ ∉ B_verts := by
        intro hmem
        have h1 := (hMemBlockVerts sgn σ u_σ).mp hmem
        rw [huσ_def] at h1
        exact h1.2.2.1 hσ_sub
      let p_σ : R3 := K₁.pos u_σ
      have hpσ_F : p_σ ∈ F_core := (hVS1_mem u_σ).mp huσ_VS1
      have hbary_σ_carr : simpBarycenter K₀.n σ ∈ K₀.carrier :=
        ⟨t_σ, ht_σ, hBaryMemSimp hσ_ne hσ_t⟩
      have hpσ_geom : K₀.geomMap (simpBarycenter K₀.n σ) = p_σ := by
        change K₀.geomMap (simpBarycenter K₀.n σ) = sdPos K₀ u_σ
        unfold sdPos
        rw [huσ_def]
      have hpσ_W : p_σ ∈ W_core := by
        rw [← hK0_img]
        exact ⟨simpBarycenter K₀.n σ, hbary_σ_carr, hpσ_geom⟩
      have hbary0_pσ : bary₀ p_σ = simpBarycenter K₀.n σ := by
        rw [← hpσ_geom]
        exact hBaryLeft _ hbary_σ_carr

      let C_σ : ℝ := (σ.card : ℝ)
      have hCσ_pos : 0 < C_σ := Nat.cast_pos.mpr (Finset.card_pos.mpr hσ_ne)
      let δ_bary : ℝ := (1 / 4 : ℝ) / C_σ
      have hδ_bary_pos : 0 < δ_bary := div_pos (by norm_num) hCσ_pos
      obtain ⟨ε_σ, hε_σ_pos, hε_σ_ball⟩ :=
        Metric.continuousOn_iff.mp hContBary0 p_σ hpσ_W δ_bary hδ_bary_pos
      have hBaryGap : ∀ y ∈ W_core, dist y p_σ < ε_σ →
          (∀ v ∈ σ, (3 / 4 : ℝ) / C_σ < bary₀ y v) ∧
          (∀ x : Fin K₀.n, x ∉ σ → bary₀ y x < (1 / 4 : ℝ) / C_σ) := by
        intro y hy_W hy_dist
        have hdist_pi := hε_σ_ball y hy_W hy_dist
        rw [hbary0_pσ, dist_pi_lt_iff hδ_bary_pos] at hdist_pi
        refine ⟨fun v hv => ?_, fun x hx => ?_⟩
        · have hv_dist := hdist_pi v
          rw [Real.dist_eq, simpBarycenter, if_pos hv] at hv_dist
          have hsub : (1 : ℝ) / C_σ - (1 / 4 : ℝ) / C_σ = (3 / 4 : ℝ) / C_σ := by ring
          linarith [(abs_lt.mp hv_dist).1]
        · have hx_dist := hdist_pi x
          rw [Real.dist_eq, simpBarycenter, if_neg hx, sub_zero] at hx_dist
          exact (abs_lt.mp hx_dist).2

      obtain ⟨V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
          hOpen_Vp, hpσ_Vp, hVp_ball, _, hVp_eq, hCalib,
          hy_pos, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
          hy_neg, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩ :=
        hLink_chart p_σ hpσ_F ε_σ hε_σ_pos
      have hChartSgn : ∃ (U_sgn : Set R3) (y_sgn : R3) (H_sgn : ℝ × R3 → R3),
          U_sgn ⊆ V_p ∩ (W_core \ F_core) ∧
          (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
            ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
              K₀.geomMap z ∈ V_p ∩ (W_core \ F_core) →
              (sideOfSimp (tetFinset t₀) = sgn ↔ K₀.geomMap z ∈ U_sgn)) ∧
          y_sgn ∈ U_sgn ∧ ContinuousOn H_sgn (Set.Icc (0 : ℝ) 1 ×ˢ U_sgn) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_sgn, H_sgn (s, y) ∈ U_sgn) ∧
          (∀ y ∈ U_sgn, H_sgn (0, y) = y ∧ H_sgn (1, y) = y_sgn) := by
        rcases hsgn with rfl | rfl
        · refine ⟨U_pos, y_pos, H_pos, ?_, ?_, hy_pos, hCont_Hpos, hMaps_Hpos, hEnd_Hpos⟩
          · rw [hVp_eq]; exact Set.subset_union_left
          · intro t₀ ht₀ hne z hz hgeom
            exact (hCalib t₀ ht₀ hne z hz hgeom).1
        · refine ⟨U_neg, y_neg, H_neg, ?_, ?_, hy_neg, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩
          · rw [hVp_eq]; exact Set.subset_union_right
          · intro t₀ ht₀ hne z hz hgeom
            exact (hCalib t₀ ht₀ hne z hz hgeom).2
      obtain ⟨U_sgn, y_sgn, H_sgn, hUsgn_sub, hCalib_sgn, hy_sgn, hCont_Hsgn, hMaps_Hsgn, hEnd_Hsgn⟩ :=
        hChartSgn

      obtain ⟨r_V, hr_V_pos, hr_V_ball⟩ := Metric.isOpen_iff.mp hOpen_Vp p_σ hpσ_Vp
      let lam₀ : ℝ := min (1 / 2) (r_V / (8 * R_box))
      have hlam₀_pos : 0 < lam₀ := lt_min (by norm_num) (div_pos hr_V_pos (by linarith))
      have hlam₀_nonneg : 0 ≤ lam₀ := le_of_lt hlam₀_pos
      have hlam₀_le_half : lam₀ ≤ 1 / 2 := min_le_left _ _
      have hlam₀_le_rad : lam₀ ≤ r_V / (8 * R_box) := min_le_right _ _
      have h1lam₀_nonneg : 0 ≤ 1 - lam₀ := by linarith
      let ι : R3 → R3 := fun q => (1 - lam₀) • p_σ + lam₀ • q
      have hCont_ι : Continuous ι :=
        continuous_const.add (continuous_const_smul lam₀)

      have hIotaProps : ∀ (q : R3), ∀ w_q ∈ K₁.carrier,
          (∀ u : Fin K₁.n, 0 < w_q u → u ∈ B_verts) → K₁.geomMap w_q = q →
          ι q ∈ U_sgn ∧
          let w_mix : Fin K₁.n → ℝ := fun u => (1 - lam₀) * simpBarycenter K₁.n {u_σ} u + lam₀ * w_q u
          w_mix ∈ K₁.carrier ∧ K₁.geomMap w_mix = ι q := by
        intro q w_q hw_q_carr hw_q_B hw_q_geom
        have hq_W : q ∈ W_core := by
          rw [← hK1_img]
          exact ⟨w_q, hw_q_carr, hw_q_geom⟩
        have hq_norm : ‖q‖ < 2 * R_box := hCubeNorm q (hW_box hq_W)
        have hpσ_norm : ‖p_σ‖ < 2 * R_box := hCubeNorm p_σ (hW_box hpσ_W)
        have hdiff_norm : ‖q - p_σ‖ < 4 * R_box := by
          have htri : ‖q - p_σ‖ ≤ ‖q‖ + ‖p_σ‖ := norm_sub_le q p_σ
          linarith
        have hIota_sub : ι q - p_σ = lam₀ • (q - p_σ) := by
          ext i
          simp only [ι, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hIota_Vp : ι q ∈ V_p := by
          apply hr_V_ball
          rw [Metric.mem_ball, dist_eq_norm, hIota_sub, norm_smul, Real.norm_of_nonneg hlam₀_nonneg]
          have h1 : lam₀ * ‖q - p_σ‖ ≤ (r_V / (8 * R_box)) * ‖q - p_σ‖ :=
            mul_le_mul_of_nonneg_right hlam₀_le_rad (norm_nonneg _)
          have h2 : (r_V / (8 * R_box)) * (4 * R_box) = r_V / 2 := by
            have hR_ne : R_box ≠ 0 := ne_of_gt hR_pos
            field_simp [hR_ne]
            ring
          have h3 : (r_V / (8 * R_box)) * ‖q - p_σ‖ < (r_V / (8 * R_box)) * (4 * R_box) :=
            mul_lt_mul_of_pos_left hdiff_norm (div_pos hr_V_pos (by linarith))
          linarith
        obtain ⟨t₁_q, ht₁_q, hw_q_nonneg, hw_q_sum, hw_q_supp⟩ := hw_q_carr
        let S_q : Finset (Fin K₁.n) :=
          @Finset.filter _ (fun u => 0 < w_q u) (Classical.decPred _) Finset.univ
        have hMemSq : ∀ u : Fin K₁.n, u ∈ S_q ↔ 0 < w_q u := by
          intro u
          simp only [S_q, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
        have hSq_ne : S_q.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have hzero : ∀ u : Fin K₁.n, w_q u = 0 := by
            intro u
            rcases lt_or_eq_of_le (hw_q_nonneg u) with hpos | hzero
            · have hmem : u ∈ S_q := (hMemSq u).mpr hpos
              rw [hEmpty] at hmem
              simp at hmem
            · exact hzero.symm
          have : ∑ u : Fin K₁.n, w_q u = 0 := Finset.sum_eq_zero (fun u _ => hzero u)
          linarith
        obtain ⟨u₁, hu₁_Sq⟩ := hSq_ne
        have hu₁_pos : 0 < w_q u₁ := (hMemSq u₁).mp hu₁_Sq
        have hu₁_B : u₁ ∈ B_verts := hw_q_B u₁ hu₁_pos
        have hSq_sub : S_q ⊆ tetFinset t₁_q := by
          intro u hu
          have hpos : 0 < w_q u := (hMemSq u).mp hu
          by_contra hnot
          linarith [hw_q_supp u hnot]
        have hSq_chain := ((hOrd S_q).mp ⟨⟨u₁, hu₁_Sq⟩, t₁_q, ht₁_q, hSq_sub⟩).2
        let E_mix : Finset (Fin K₁.n) := insert u_σ S_q
        have hEmix_simp : K₁.isSimplexOf E_mix := by
          refine (hOrd E_mix).mpr ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | ha_Sq
          · rcases Finset.mem_insert.mp hb with rfl | hb_Sq
            · exact Or.inl (Finset.Subset.refl _)
            · have hb_B : b ∈ B_verts := hw_q_B b ((hMemSq b).mp hb_Sq)
              rw [huσ_def]
              exact Or.inl ((hMemBlockVerts sgn σ b).mp hb_B).1
          · rcases Finset.mem_insert.mp hb with rfl | hb_Sq
            · have ha_B : a ∈ B_verts := hw_q_B a ((hMemSq a).mp ha_Sq)
              rw [huσ_def]
              exact Or.inr ((hMemBlockVerts sgn σ a).mp ha_B).1
            · exact hSq_chain a ha_Sq b hb_Sq
        obtain ⟨_, t₁', ht₁'_mem, hEmix_sub⟩ := hEmix_simp
        obtain ⟨t₀, ht₀, ht₁'_emit⟩ := (hUnpackSdTets t₁').mp ht₁'_mem
        let w_mix : Fin K₁.n → ℝ := fun u => (1 - lam₀) * simpBarycenter K₁.n {u_σ} u + lam₀ * w_q u
        have hw_mix_tet : w_mix ∈ simplexCarrier K₁.n (tetFinset t₁') := by
          have hb1 := hBaryMemSimp (Finset.singleton_nonempty u_σ) (Finset.subset_univ _)
          refine ⟨fun u => add_nonneg (mul_nonneg h1lam₀_nonneg (hb1.1 u))
            (mul_nonneg hlam₀_nonneg (hw_q_nonneg u)), ?_, fun u hu_not => ?_⟩
          · calc ∑ u : Fin K₁.n, ((1 - lam₀) * simpBarycenter K₁.n {u_σ} u + lam₀ * w_q u)
                = (1 - lam₀) * (∑ u : Fin K₁.n, simpBarycenter K₁.n {u_σ} u) +
                  lam₀ * (∑ u : Fin K₁.n, w_q u) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ = (1 - lam₀) * 1 + lam₀ * 1 := by rw [hb1.2.1, hw_q_sum]
              _ = 1 := by ring
          · have hu_ne_σ : u ≠ u_σ := fun hEq =>
              hu_not (hEmix_sub (hEq ▸ Finset.mem_insert_self u_σ S_q))
            have hu_not_Sq : u ∉ S_q := fun hmem =>
              hu_not (hEmix_sub (Finset.mem_insert_of_mem hmem))
            have hw_u_zero : w_q u = 0 := by
              rcases lt_or_eq_of_le (hw_q_nonneg u) with hpos | hzero
              · exact False.elim (hu_not_Sq ((hMemSq u).mpr hpos))
              · exact hzero.symm
            simp only [w_mix, simpBarycenter, Finset.mem_singleton, if_neg hu_ne_σ, hw_u_zero,
              mul_zero, add_zero]
        have hw_mix_carr : w_mix ∈ K₁.carrier :=
          ⟨t₁', (hUnpackSdTets t₁').mpr ⟨t₀, ht₀, ht₁'_emit⟩, hw_mix_tet⟩
        have hw_mix_geom : K₁.geomMap w_mix = ι q := by
          calc K₁.geomMap w_mix
              = ∑ u : Fin K₁.n, ((1 - lam₀) * simpBarycenter K₁.n {u_σ} u) • K₁.pos u +
                ∑ u : Fin K₁.n, (lam₀ * w_q u) • K₁.pos u := by
                  unfold CombMan3.geomMap
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun u _ => add_smul _ _ _
            _ = (1 - lam₀) • K₁.geomMap (simpBarycenter K₁.n {u_σ}) + lam₀ • K₁.geomMap w_q := by
                  unfold CombMan3.geomMap
                  rw [Finset.smul_sum, Finset.smul_sum]
                  congr 1
                  · exact Finset.sum_congr rfl fun u _ => mul_smul (1 - lam₀) _ _
                  · exact Finset.sum_congr rfl fun u _ => mul_smul lam₀ _ _
            _ = ι q := by rw [(hSingleCarr1 u_σ).2, hw_q_geom]
        have hIota_W : ι q ∈ W_core := by
          rw [← hK1_img]
          exact ⟨w_mix, hw_mix_carr, hw_mix_geom⟩
        have hIota_notF : ι q ∉ F_core := by
          intro hF
          rw [← hw_mix_geom, hVS1_full w_mix hw_mix_carr] at hF
          have hb1_nonneg : 0 ≤ (1 - lam₀) * simpBarycenter K₁.n {u_σ} u₁ :=
            mul_nonneg h1lam₀_nonneg ((hBaryMemSimp (Finset.singleton_nonempty u_σ)
              (Finset.subset_univ _)).1 u₁)
          have hpos_mix : 0 < w_mix u₁ :=
            add_pos_of_nonneg_of_pos hb1_nonneg (mul_pos hlam₀_pos hu₁_pos)
          exact ((hMemBlockVerts sgn σ u₁).mp hu₁_B).2.2.1 ((hMemVS1 u₁).mp (hF u₁ hpos_mix))
        have hz_mix_tet : sdInclusion K₀ w_mix ∈ simplexCarrier K₀.n (tetFinset t₀) :=
          hInclTet t₀ ht₀ t₁' ht₁'_emit w_mix hw_mix_tet
        have hz_mix_geom : K₀.geomMap (sdInclusion K₀ w_mix) = ι q := by
          rw [hInclGeom, hw_mix_geom]
        have hu₁_in_t1' : u₁ ∈ tetFinset t₁' :=
          hEmix_sub (Finset.mem_insert_of_mem hu₁_Sq)
        have hs₁_sub_t0 : sdSimplexDef K₀ u₁ ⊆ tetFinset t₀ :=
          hEmitSub t₀ ht₀ t₁' ht₁'_emit u₁ hu₁_in_t1'
        have hs₁_vert : sdSimplexDef K₀ u₁ ∈ sdVertFinset K₀ := ((sdVertEquiv K₀).symm u₁).2
        obtain ⟨_, hu₁_inter, hu₁_not_sub, hu₁_side⟩ := (hMemBlockVerts sgn σ u₁).mp hu₁_B
        have ht0_inter : (tetFinset t₀ ∩ V_S₀).Nonempty := by
          obtain ⟨v, hv⟩ := hu₁_inter
          exact ⟨v, Finset.mem_inter.mpr ⟨hs₁_sub_t0 (Finset.mem_inter.mp hv).1,
            (Finset.mem_inter.mp hv).2⟩⟩
        have ht0_ne : (tetFinset t₀).Nonempty := by
          obtain ⟨v, hv⟩ := ht0_inter
          exact ⟨v, (Finset.mem_inter.mp hv).1⟩
        have ht0_vert : tetFinset t₀ ∈ sdVertFinset K₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0_ne, t₀, ht₀, (Finset.Subset.refl _)⟩
        have ht0_side : sideOfSimp (tetFinset t₀) = sgn := by
          rw [← hu₁_side]
          exact (hSide_mono _ hs₁_vert _ ht0_vert hs₁_sub_t0 hu₁_inter hu₁_not_sub).symm
        have hIota_Usgn : ι q ∈ U_sgn := by
          rw [← hz_mix_geom]
          exact (hCalib_sgn t₀ ht₀ ht0_inter (sdInclusion K₀ w_mix) hz_mix_tet
            (by rw [hz_mix_geom]; exact ⟨hIota_Vp, hIota_W, hIota_notF⟩)).mp ht0_side
        exact ⟨hIota_Usgn, hw_mix_carr, hw_mix_geom⟩

      have hMaps_ι : ∀ q ∈ B_set, ι q ∈ U_sgn := by
        intro q hq
        obtain ⟨w_q, hw_q_carr, hw_q_B, hw_q_geom⟩ := hq
        exact (hIotaProps q w_q hw_q_carr hw_q_B hw_q_geom).1

      let w_fn : R3 → (Fin K₁.n → ℝ) := fun y => sdPsi K₀ (bary₀ y)
      let S_B : R3 → ℝ := fun y => ∑ u ∈ B_verts, w_fn y u
      let w_norm : R3 → (Fin K₁.n → ℝ) :=
        fun y u => if u ∈ B_verts then w_fn y u / S_B y else 0
      let r_avg : R3 → R3 := fun y => K₁.geomMap (w_norm y)

      have hRetProps : ∀ y ∈ U_sgn, 0 < S_B y ∧ r_avg y ∈ B_set := by
        intro y hy_Usgn
        obtain ⟨hy_Vp, hy_W, hy_notF⟩ := hUsgn_sub hy_Usgn
        have hy_dist : dist y p_σ < ε_σ := Metric.mem_ball.mp (hVp_ball hy_Vp)
        obtain ⟨hGapIn, hGapOut⟩ := hBaryGap y hy_W hy_dist
        let z := bary₀ y
        obtain ⟨hz_carr, hz_geom⟩ := hBaryRight y hy_W
        obtain ⟨t, ht, hz_tet⟩ := hz_carr
        rcases hz_tet with ⟨hz_nonneg, hz_sum, hz_supp⟩
        let w := w_fn y
        have hw_carr : w ∈ K₁.carrier := (hSdPsi z ⟨t, ht, hz_nonneg, hz_sum, hz_supp⟩).1
        obtain ⟨t₁, ht₁, hw_nonneg, _, hw_supp⟩ := hw_carr
        have hIncl_w : sdInclusion K₀ w = z := hInclPsi z ⟨t, ht, hz_nonneg, hz_sum, hz_supp⟩
        have hσ_sub_t : σ ⊆ tetFinset t := by
          intro v hv
          have hpos : 0 < z v := lt_trans (div_pos (by norm_num) hCσ_pos) (hGapIn v hv)
          by_contra hnot
          linarith [hz_supp v hnot]
        have ht_inter : (tetFinset t ∩ V_S₀).Nonempty := by
          obtain ⟨v₀, hv₀⟩ := hσ_ne
          exact ⟨v₀, Finset.mem_inter.mpr ⟨hσ_sub_t hv₀, hσ_sub hv₀⟩⟩
        have ht_vert : tetFinset t ∈ sdVertFinset K₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ht_inter.mono Finset.inter_subset_left, t, ht, (Finset.Subset.refl _)⟩
        have ht_side : sideOfSimp (tetFinset t) = sgn :=
          (hCalib_sgn t ht ht_inter z ⟨hz_nonneg, hz_sum, hz_supp⟩
            (by rw [hz_geom]; exact ⟨hy_Vp, hy_W, hy_notF⟩)).mpr
            (by rw [hz_geom]; exact hy_Usgn)

        have hSuppFilter : ∀ u : Fin K₁.n, 0 < w u → u ∉ V_S₁ → u ∈ B_verts := by
          intro u hw_pos hu_not_VS1
          let s := sdSimplexDef K₀ u
          have hs_vert : s ∈ sdVertFinset K₀ := ((sdVertEquiv K₀).symm u).2
          have hs_ne : s.Nonempty := (Finset.mem_filter.mp hs_vert).2.1
          have hs_card_pos : (0 : ℝ) < (s.card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
          have hpsi_pos : 0 < (s.card : ℝ) * max (0 : ℝ) (s.inf' hs_ne z - sdOutMax K₀.n s z) :=
            hw_pos
          have hmax_pos : 0 < max (0 : ℝ) (s.inf' hs_ne z - sdOutMax K₀.n s z) := by
            by_contra hle
            push_neg at hle
            have : (s.card : ℝ) * max (0 : ℝ) (s.inf' hs_ne z - sdOutMax K₀.n s z) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs_card_pos) hle
            linarith
          have hdiff_pos : sdOutMax K₀.n s z < s.inf' hs_ne z := by
            by_contra hle
            push_neg at hle
            have hsub_le : s.inf' hs_ne z - sdOutMax K₀.n s z ≤ 0 := by linarith
            rw [max_eq_left hsub_le] at hmax_pos
            exact lt_irrefl 0 hmax_pos
          have hout_nonneg : 0 ≤ sdOutMax K₀.n s z := by
            unfold sdOutMax
            split_ifs
            · exact le_max_left 0 _
            · exact le_rfl
          have hinf_pos : 0 < s.inf' hs_ne z := lt_of_le_of_lt hout_nonneg hdiff_pos
          have hs_sub_t : s ⊆ tetFinset t := by
            intro i hi
            have hi_pos : 0 < z i := lt_of_lt_of_le hinf_pos (Finset.inf'_le z hi)
            by_contra hnot
            linarith [hz_supp i hnot]
          have hs_not_VS0 : ¬ (s ⊆ V_S₀) := by
            intro hsub
            exact hu_not_VS1 ((hMemVS1 u).mpr hsub)
          obtain ⟨x₀, hx₀_s, hx₀_not_VS0⟩ := Finset.not_subset.mp hs_not_VS0
          have hx₀_not_σ : x₀ ∉ σ := fun hx₀_σ => hx₀_not_VS0 (hσ_sub hx₀_σ)
          have hinf_lt : s.inf' hs_ne z < (1 / 4 : ℝ) / C_σ :=
            lt_of_le_of_lt (Finset.inf'_le z hx₀_s) (hGapOut x₀ hx₀_not_σ)
          have hσ_sub_s : σ ⊆ s := by
            intro v₀ hv₀_σ
            by_contra hv₀_not_s
            have hv₀_compl : v₀ ∈ Finset.univ \ s :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀_not_s⟩
            have h_compl : (Finset.univ \ s).Nonempty := ⟨v₀, hv₀_compl⟩
            have hz_le_out : z v₀ ≤ sdOutMax K₀.n s z := by
              unfold sdOutMax
              rw [dif_pos h_compl]
              exact le_trans (Finset.le_sup' z hv₀_compl) (le_max_right 0 _)
            have hv₀_gt : (3 / 4 : ℝ) / C_σ < z v₀ := hGapIn v₀ hv₀_σ
            have h14_lt_34 : (1 / 4 : ℝ) / C_σ < (3 / 4 : ℝ) / C_σ :=
              div_lt_div_of_pos_right (by norm_num) hCσ_pos
            linarith
          have hs_inter : (s ∩ V_S₀).Nonempty := by
            obtain ⟨v₀, hv₀⟩ := hσ_ne
            exact ⟨v₀, Finset.mem_inter.mpr ⟨hσ_sub_s hv₀, hσ_sub hv₀⟩⟩
          have hs_side : sideOfSimp s = sgn := by
            rw [← ht_side]
            exact hSide_mono s hs_vert (tetFinset t) ht_vert hs_sub_t hs_inter hs_not_VS0
          exact (hMemBlockVerts sgn σ u).mpr ⟨hσ_sub_s, hs_inter, hs_not_VS0, hs_side⟩

        have hSB_pos : 0 < S_B y := by
          have hnot_all : ¬ (∀ v : Fin K₀.n, 0 < z v → v ∈ V_S₀) := by
            intro hall
            exact hy_notF (hz_geom ▸ (hVS0_full z ⟨t, ht, hz_nonneg, hz_sum, hz_supp⟩).mpr hall)
          push_neg at hnot_all
          obtain ⟨x_out, hx_pos, hx_not_VS0⟩ := hnot_all
          have hsum_pos : 0 < ∑ u : Fin K₁.n,
              w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) x_out := by
            change 0 < sdInclusion K₀ w x_out
            rwa [hIncl_w]
          have hex_u : ∃ u : Fin K₁.n,
              0 < w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) x_out := by
            by_contra hno
            push_neg at hno
            have hle : ∑ u : Fin K₁.n,
                w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) x_out ≤ 0 :=
              Finset.sum_nonpos (fun u _ => hno u)
            linarith
          obtain ⟨u_out, hu_prod_pos⟩ := hex_u
          have hb_nonneg : 0 ≤ simpBarycenter K₀.n (sdSimplexDef K₀ u_out) x_out := by
            simp only [simpBarycenter]
            split_ifs
            · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
            · exact le_rfl
          have hw_u_pos : 0 < w u_out := by
            by_contra hle
            push_neg at hle
            have : w u_out * simpBarycenter K₀.n (sdSimplexDef K₀ u_out) x_out ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hle hb_nonneg
            linarith
          have hx_in_u : x_out ∈ sdSimplexDef K₀ u_out := by
            by_contra hnot
            simp only [simpBarycenter, if_neg hnot, mul_zero] at hu_prod_pos
            exact lt_irrefl 0 hu_prod_pos
          have hu_not_VS1 : u_out ∉ V_S₁ := by
            intro hmem
            simp only [V_S₁, csus_VS1, Finset.mem_filter] at hmem
            exact hx_not_VS0 (hmem.2 hx_in_u)
          have hu_B : u_out ∈ B_verts := hSuppFilter u_out hw_u_pos hu_not_VS1
          exact lt_of_lt_of_le hw_u_pos (Finset.single_le_sum (fun u _ => hw_nonneg u) hu_B)

        refine ⟨hSB_pos, ?_⟩
        have hwnorm_tet : w_norm y ∈ simplexCarrier K₁.n (tetFinset t₁) := by
          refine ⟨fun u => ?_, ?_, fun u hu_not => ?_⟩
          · simp only [w_norm]
            split_ifs
            · exact div_nonneg (hw_nonneg u) (le_of_lt hSB_pos)
            · exact le_rfl
          · calc ∑ u : Fin K₁.n, w_norm y u
                = ∑ u ∈ B_verts, (w u / S_B y) := by
                  simp only [w_norm, Finset.sum_ite_mem, Finset.univ_inter]; rfl
              _ = (∑ u ∈ B_verts, w u) / S_B y := (Finset.sum_div _ _ _).symm
              _ = 1 := div_self (ne_of_gt hSB_pos)
          · simp only [w_norm]
            split_ifs
            · rw [show w_fn y u = 0 from hw_supp u hu_not, zero_div]
            · rfl
        refine ⟨w_norm y, ⟨t₁, ht₁, hwnorm_tet⟩, ?_, rfl⟩
        intro u hu_pos
        by_contra hu_not_B
        have hzero : w_norm y u = 0 := if_neg hu_not_B
        rw [hzero] at hu_pos
        exact lt_irrefl (0 : ℝ) hu_pos

      have hCont_ravg : ContinuousOn r_avg U_sgn := by
        have hUsgn_W : U_sgn ⊆ W_core := fun y hy => (hUsgn_sub hy).2.1
        have hCont_wfn : ContinuousOn w_fn U_sgn :=
          hContPsi.comp_continuousOn (hContBary0.mono hUsgn_W)
        have hCont_SB : ContinuousOn S_B U_sgn :=
          continuousOn_finset_sum B_verts (fun u _ => (continuous_apply u).comp_continuousOn hCont_wfn)
        have hCont_wnorm : ContinuousOn w_norm U_sgn := by
          refine continuousOn_pi.mpr fun u => ?_
          by_cases hu : u ∈ B_verts
          · have hEq : (fun y => w_norm y u) = (fun y => w_fn y u / S_B y) := by
              funext y; exact if_pos hu
            rw [hEq]
            exact ((continuous_apply u).comp_continuousOn hCont_wfn).div hCont_SB
              (fun y hy => ne_of_gt (hRetProps y hy).1)
          · have hEq : (fun y => w_norm y u) = fun _ => 0 := by
              funext y; exact if_neg hu
            rw [hEq]
            exact continuousOn_const
        exact hContGeom1.comp_continuousOn hCont_wnorm

      have hRetLeftInv : ∀ q ∈ B_set, r_avg (ι q) = q := by
        intro q hq
        obtain ⟨w_q, hw_q_carr, hw_q_B, hw_q_geom⟩ := hq
        obtain ⟨hIota_Usgn, hw_mix_carr, hw_mix_geom⟩ :=
          hIotaProps q w_q hw_q_carr hw_q_B hw_q_geom
        have hIota_W : ι q ∈ W_core := (hUsgn_sub hIota_Usgn).2.1
        obtain ⟨hb_carr, hb_geom⟩ := hBaryRight (ι q) hIota_W
        obtain ⟨hwfn_carr, hwfn_geom⟩ := hSdPsi (bary₀ (ι q)) hb_carr
        let w_mix : Fin K₁.n → ℝ := fun u => (1 - lam₀) * simpBarycenter K₁.n {u_σ} u + lam₀ * w_q u
        have hwfn_eq : w_fn (ι q) = w_mix :=
          hK1_inj hwfn_carr hw_mix_carr (by rw [hwfn_geom, hb_geom, hw_mix_geom])
        obtain ⟨_, _, hw_q_nonneg, hw_q_sum, _⟩ := hw_q_carr
        have hw_q_zero : ∀ u : Fin K₁.n, u ∉ B_verts → w_q u = 0 := by
          intro u hu_not
          rcases lt_or_eq_of_le (hw_q_nonneg u) with hpos | hzero
          · exact False.elim (hu_not (hw_q_B u hpos))
          · exact hzero.symm
        have hw_q_sum_B : ∑ u ∈ B_verts, w_q u = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ B_verts) (fun u _ hu => hw_q_zero u hu)]
          exact hw_q_sum
        have hwfn_on_B : ∀ u ∈ B_verts, w_fn (ι q) u = lam₀ * w_q u := by
          intro u hu_B
          have hu_ne_σ : u ≠ u_σ := fun hEq => huσ_not_B (hEq ▸ hu_B)
          rw [hwfn_eq]
          simp only [w_mix, simpBarycenter, Finset.mem_singleton, if_neg hu_ne_σ, mul_zero, zero_add]
        have hSB_iota : S_B (ι q) = lam₀ := by
          calc S_B (ι q)
              = ∑ u ∈ B_verts, (lam₀ * w_q u) := Finset.sum_congr rfl fun u hu => hwfn_on_B u hu
            _ = lam₀ * (∑ u ∈ B_verts, w_q u) := (Finset.mul_sum _ _ _).symm
            _ = lam₀ := by rw [hw_q_sum_B, mul_one]
        have hwnorm_eq : w_norm (ι q) = w_q := by
          funext u
          by_cases hu : u ∈ B_verts
          · simp only [w_norm, if_pos hu, hwfn_on_B u hu, hSB_iota]
            exact mul_div_cancel_left₀ (w_q u) (ne_of_gt hlam₀_pos)
          · simp only [w_norm, if_neg hu, hw_q_zero u hu]
        change K₁.geomMap (w_norm (ι q)) = q
        rw [hwnorm_eq, hw_q_geom]

      letI := Classical.propDecidable
      let H_B : ℝ × R3 → R3 := fun p =>
        if p.1 ≤ 1 / 2 then r_avg (H_sgn (2 * p.1, ι p.2))
        else r_avg (H_sgn (2 - 2 * p.1, ι q₀))
      let D₁ : Set (ℝ × R3) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ B_set
      let D₂ : Set (ℝ × R3) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ B_set
      have hClosed_B : IsClosed B_set := hBset_eq ▸ hSubClosed B_verts
      have hClosed_D1 : IsClosed D₁ := isClosed_Icc.prod hClosed_B
      have hClosed_D2 : IsClosed D₂ := isClosed_Icc.prod hClosed_B
      have hDomUnion : Set.Icc (0 : ℝ) 1 ×ˢ B_set = D₁ ∪ D₂ := by
        ext ⟨t, q⟩
        simp only [D₁, D₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨⟨ht0, ht1⟩, hq⟩
          rcases le_total t (1 / 2) with hle | hge
          · exact Or.inl ⟨⟨ht0, hle⟩, hq⟩
          · exact Or.inr ⟨⟨hge, ht1⟩, hq⟩
        · rintro (⟨⟨ht0, hle⟩, hq⟩ | ⟨⟨hge, ht1⟩, hq⟩)
          · exact ⟨⟨ht0, by linarith⟩, hq⟩
          · exact ⟨⟨by linarith, ht1⟩, hq⟩
      have hCont_D1 : ContinuousOn H_B D₁ := by
        have hEq1 : Set.EqOn H_B (fun p : ℝ × R3 => r_avg (H_sgn (2 * p.1, ι p.2))) D₁ := by
          rintro ⟨t, q⟩ ⟨⟨_, ht_hi⟩, _⟩
          exact if_pos ht_hi
        have hCont_g1 : Continuous (fun p : ℝ × R3 => (2 * p.1, ι p.2)) :=
          (continuous_const.mul continuous_fst).prodMk (hCont_ι.comp continuous_snd)
        have hMaps_g1 : Set.MapsTo (fun p : ℝ × R3 => (2 * p.1, ι p.2)) D₁
            (Set.Icc (0 : ℝ) 1 ×ˢ U_sgn) := by
          rintro ⟨t, q⟩ ⟨⟨ht0, ht_hi⟩, hq⟩
          exact ⟨⟨by linarith, by linarith⟩, hMaps_ι q hq⟩
        have hMaps_H1 : Set.MapsTo (fun p : ℝ × R3 => H_sgn (2 * p.1, ι p.2)) D₁ U_sgn := by
          rintro ⟨t, q⟩ hp
          have hg := hMaps_g1 hp
          exact hMaps_Hsgn (2 * t) hg.1 (ι q) hg.2
        exact (hCont_ravg.comp (hCont_Hsgn.comp hCont_g1.continuousOn hMaps_g1) hMaps_H1).congr hEq1
      have hCont_D2 : ContinuousOn H_B D₂ := by
        have hEq2 : Set.EqOn H_B (fun p : ℝ × R3 => r_avg (H_sgn (2 - 2 * p.1, ι q₀))) D₂ := by
          rintro ⟨t, q⟩ ⟨⟨ht_lo, _⟩, hq⟩
          dsimp only [H_B]
          by_cases hle : t ≤ 1 / 2
          · rw [if_pos hle]
            have ht_half : t = 1 / 2 := le_antisymm hle ht_lo
            have h2t2 : (2 : ℝ) - 2 * t = 1 := by linarith
            have h2t1 : (2 : ℝ) * t = 1 := by linarith
            rw [h2t2, h2t1, (hEnd_Hsgn (ι q) (hMaps_ι q hq)).2,
                (hEnd_Hsgn (ι q₀) (hMaps_ι q₀ hq₀_B)).2]
          · exact if_neg hle
        have hCont_g2 : Continuous (fun p : ℝ × R3 => (2 - 2 * p.1, ι q₀)) :=
          (continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_const
        have hMaps_g2 : Set.MapsTo (fun p : ℝ × R3 => (2 - 2 * p.1, ι q₀)) D₂
            (Set.Icc (0 : ℝ) 1 ×ˢ U_sgn) := by
          rintro ⟨t, _⟩ ⟨⟨ht_lo, ht1⟩, _⟩
          exact ⟨⟨by linarith, by linarith⟩, hMaps_ι q₀ hq₀_B⟩
        have hMaps_H2 : Set.MapsTo (fun p : ℝ × R3 => H_sgn (2 - 2 * p.1, ι q₀)) D₂ U_sgn := by
          rintro ⟨t, q⟩ hp
          have hg := hMaps_g2 hp
          exact hMaps_Hsgn (2 - 2 * t) hg.1 (ι q₀) hg.2
        exact (hCont_ravg.comp (hCont_Hsgn.comp hCont_g2.continuousOn hMaps_g2) hMaps_H2).congr hEq2

      refine ⟨q₀, H_B, hq₀_B, ?_, ?_, ?_⟩
      · rw [hDomUnion]
        exact hCont_D1.union_of_isClosed hCont_D2 hClosed_D1 hClosed_D2
      · intro t ⟨ht0, ht1⟩ q hq
        dsimp only [H_B]
        by_cases hle : t ≤ 1 / 2
        · rw [if_pos hle]
          exact (hRetProps _ (hMaps_Hsgn (2 * t) ⟨by linarith, by linarith⟩ (ι q) (hMaps_ι q hq))).2
        · rw [if_neg hle]
          exact (hRetProps _ (hMaps_Hsgn (2 - 2 * t) ⟨by linarith, by linarith⟩
            (ι q₀) (hMaps_ι q₀ hq₀_B))).2
      · intro q hq
        refine ⟨?_, ?_⟩
        · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
          dsimp only [H_B]
          rw [if_pos h0, mul_zero, (hEnd_Hsgn (ι q) (hMaps_ι q hq)).1, hRetLeftInv q hq]
        · have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
          dsimp only [H_B]
          rw [if_neg h1, show (2 : ℝ) - 2 * 1 = 0 by ring,
              (hEnd_Hsgn (ι q₀) (hMaps_ι q₀ hq₀_B)).1, hRetLeftInv q₀ hq₀_B]

    
    have hConn : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        csus_bce_BlockGraphConn K₀ (csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ) := by
      intro σ hσ_mem hσ_sub sgn hsgn
      let B_verts := csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ
      let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
      obtain ⟨q₀, H_B, hq₀_B, hCont_HB, hMaps_HB, hEnd_HB⟩ := hBlocks σ hσ_mem hσ_sub sgn hsgn
      have hB_ne : B_verts.Nonempty := by
        obtain ⟨w₀, ⟨_, _, hw₀_nonneg, hw₀_sum, _⟩, hw₀_B, _⟩ := hq₀_B
        have hex : ∃ u : Fin K₁.n, 0 < w₀ u := by
          by_contra hno
          push_neg at hno
          have : ∑ u : Fin K₁.n, w₀ u ≤ 0 := Finset.sum_nonpos (fun u _ => hno u)
          linarith
        obtain ⟨u₀, hu₀⟩ := hex
        exact ⟨u₀, hw₀_B u₀ hu₀⟩
      refine ⟨hB_ne, fun A hA_ne hA_sub hA_closed => ?_⟩
      by_contra hA_ne_B
      let A' : Finset (Fin K₁.n) := B_verts \ A
      have hA'_ne : A'.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
        exact hA_ne_B (Finset.Subset.antisymm hA_sub hEmpty)
      obtain ⟨u_a, hu_a⟩ := hA_ne
      obtain ⟨u_b, hu_b⟩ := hA'_ne
      have hu_b_B : u_b ∈ B_verts := (Finset.mem_sdiff.mp hu_b).1
      have hu_b_notA : u_b ∉ A := (Finset.mem_sdiff.mp hu_b).2
      have hDisjSub : Disjoint (subSet A) (subSet A') := by
        rw [Set.disjoint_left]
        rintro y ⟨w₁, hw₁_carr, hw₁_A, rfl⟩ ⟨w₂, hw₂_carr, hw₂_A', hw₂_eq⟩
        have hw_eq : w₁ = w₂ := hK1_inj hw₁_carr hw₂_carr hw₂_eq.symm
        obtain ⟨_, _, hw₁_nonneg, hw₁_sum, _⟩ := hw₁_carr
        have hzero : ∀ u : Fin K₁.n, w₁ u = 0 := by
          intro u
          rcases lt_or_eq_of_le (hw₁_nonneg u) with hpos | hzero
          · have h1 : u ∈ A := hw₁_A u hpos
            have h2 : u ∈ A' := hw₂_A' u (hw_eq ▸ hpos)
            exact False.elim ((Finset.mem_sdiff.mp h2).2 h1)
          · exact hzero.symm
        have : ∑ u : Fin K₁.n, w₁ u = 0 := Finset.sum_eq_zero (fun u _ => hzero u)
        linarith
      have hCoverSub : B_set ⊆ subSet A ∪ subSet A' := by
        rintro y ⟨w, hw_carr, hw_B, rfl⟩
        by_cases hAllA : ∀ u : Fin K₁.n, 0 < w u → u ∈ A
        · exact Or.inl ⟨w, hw_carr, hAllA, rfl⟩
        · right
          push_neg at hAllA
          obtain ⟨u₁, hu₁_pos, hu₁_notA⟩ := hAllA
          have hu₁_B : u₁ ∈ B_verts := hw_B u₁ hu₁_pos
          refine ⟨w, hw_carr, fun u₂ hu₂_pos => ?_, rfl⟩
          have hu₂_B : u₂ ∈ B_verts := hw_B u₂ hu₂_pos
          refine Finset.mem_sdiff.mpr ⟨hu₂_B, fun hu₂_A => ?_⟩
          have hu₂₁_ne : u₂ ≠ u₁ := fun hEq => hu₁_notA (hEq ▸ hu₂_A)
          obtain ⟨t₁, ht₁, _, _, hw_supp⟩ := hw_carr
          have hu₁_t1 : u₁ ∈ tetFinset t₁ := by
            by_contra hnot; linarith [hw_supp u₁ hnot]
          have hu₂_t1 : u₂ ∈ tetFinset t₁ := by
            by_contra hnot; linarith [hw_supp u₂ hnot]
          have hEdge : ({u₂, u₁} : Finset (Fin K₁.n)) ∈ csus_bce_BlockEdges K₀ B_verts := by
            simp only [csus_bce_BlockEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Finset.card_pair hu₂₁_ne,
              ⟨Finset.insert_nonempty _ _, t₁, ht₁, ?_⟩, ?_⟩
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu₂_t1
              · rw [Finset.mem_singleton.mp hz']; exact hu₁_t1
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu₂_B
              · rw [Finset.mem_singleton.mp hz']; exact hu₁_B
          exact hu₁_notA (hA_closed u₂ hu₂_A u₁ hu₁_B hEdge)
      have hPathSep : ∀ q_s ∈ B_set,
          (q_s ∈ subSet A ∧ q₀ ∈ subSet A') ∨ (q_s ∈ subSet A' ∧ q₀ ∈ subSet A) → False := by
        intro q_s hq_s hEnds
        let γ : ℝ → R3 := fun t => H_B (t, q_s)
        have hCont_γ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
          hCont_HB.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hq_s⟩)
        let S_path : Set R3 := γ '' Set.Icc (0 : ℝ) 1
        have hPre_S : IsPreconnected S_path := isPreconnected_Icc.image γ hCont_γ
        have hSub_S : S_path ⊆ subSet A ∪ subSet A' := by
          rintro _ ⟨t, ht, rfl⟩
          exact hCoverSub (hMaps_HB t ht q_s hq_s)
        have hγ0_mem : q_s ∈ S_path :=
          ⟨0, ⟨le_rfl, zero_le_one⟩, (hEnd_HB q_s hq_s).1⟩
        have hγ1_mem : q₀ ∈ S_path :=
          ⟨1, ⟨zero_le_one, le_rfl⟩, (hEnd_HB q_s hq_s).2⟩
        have hHitA : (S_path ∩ subSet A).Nonempty := by
          rcases hEnds with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨q_s, hγ0_mem, h1⟩
          · exact ⟨q₀, hγ1_mem, h2⟩
        have hHitA' : (S_path ∩ subSet A').Nonempty := by
          rcases hEnds with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨q₀, hγ1_mem, h2⟩
          · exact ⟨q_s, hγ0_mem, h1⟩
        obtain ⟨x, _, hx_A, hx_A'⟩ :=
          (isPreconnected_closed_iff.mp hPre_S) (subSet A) (subSet A')
            (hSubClosed A) (hSubClosed A') hSub_S hHitA hHitA'
        exact Set.disjoint_left.mp hDisjSub hx_A hx_A'
      rcases hCoverSub hq₀_B with hq₀_A | hq₀_A'
      · exact hPathSep (K₁.pos u_b) (hVertSubMem hu_b_B)
          (Or.inr ⟨hVertSubMem hu_b, hq₀_A⟩)
      · exact hPathSep (K₁.pos u_a) (hVertSubMem (hA_sub hu_a))
          (Or.inl ⟨hVertSubMem hu_a, hq₀_A'⟩)

    exact ⟨hOrd, hBlocks, hConn⟩

  intro _hArr V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
    cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
    _hc _hδ_pos _hδ_le _hr1_lo _hr1_r1' _hr1'_hi _hr2'_lo _hr2'_r2 _hr2_hi
    hTrim hFlag hLink
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  have hR_pos : 0 < R_box := hTrim.1
  have hW_box : W_core ⊆ openCube3 R_box := hTrim.2.1
  rcases hFlag with ⟨_, _, _, _, _, _, _, _,
    hK0_det, hK0_inj, hK0_img, _, _, _, hK1_inj, hK1_img, hSdPsi, _, _, _,
    hVS0_dim2, hVS0_full, hVS1_mem, hVS1_full, _⟩
  rcases hLink with ⟨_, _, _, _, hSide_mono, hSide_face, _, _, hLink_chart, _⟩
  exact hEngine K₀ W_core F_core R_box V_S₀ sideOfSimp
    hR_pos hW_box hK0_det hK0_inj hK0_img hK1_inj hK1_img hSdPsi
    hVS0_dim2 hVS0_full hVS1_mem hVS1_full hSide_mono hSide_face hLink_chart


theorem csus_dr_sq_cut_and_single_tri_excision : (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    ∀ (T_sq : List AnnTri3),
      IsOrientedTriSurf2 T_sq →
      annSurfCarrier T_sq = planarFrame 0 0 (1 / 2) →
      annBdryCarrier T_sq = planarFrameBdry 0 (1 / 2) →
      ∃ (T_punc : List AnnTri3) (q₀ q₁ q₂ : ℝ × ℝ),
        IsOrientedTriSurf2 T_punc ∧
        annNegTwoChi T_punc = annNegTwoChi T_sq + 2 ∧
        IsSimplePoly2D [q₀, q₁, q₂] ∧
        det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 ∧
        (∀ q ∈ ([q₀, q₁, q₂] : List (ℝ × ℝ)), |q.1| ≤ 2 ∧ |q.2| ≤ 2) ∧
        annSurfCarrier T_punc =
          {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ closedSquare2 4 \ triInt2D (q₀, q₁, q₂)} ∧
        annBdryCarrier T_punc =
          planarFrameBdry 0 (1 / 2) ∪
            {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ polyEdgeSet2D [q₀, q₁, q₂]} :=
by
  intro hCut T_sq hOri_sq hCarr_sq hBdry_sq

  
  have hStep1 : ∃ (S₁ : List AnnTri3) (A₀ A₁ A₂ : R3),
      IsOrientedTriSurf2 S₁ ∧
      annSurfCarrier S₁ = planarFrame 0 0 (1 / 2) ∧
      annBdryCarrier S₁ = planarFrameBdry 0 (1 / 2) ∧
      annNegTwoChi S₁ = annNegTwoChi T_sq ∧
      (A₀, A₁, A₂) ∈ S₁ ∧
      (∀ v : R3, v ∈ ({A₀, A₁, A₂} : Set R3) →
        v 1 = 0 ∧ |v 0 - 2| ≤ 1 / 4 ∧ |v 2| ≤ 1 / 4 ∧ v ∉ annBdryCarrier S₁) := by
    have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
    have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
    have hInner_mk : ∀ (a b c : ℝ) (y : R3),
        inner ℝ (BraidClosure.mkR3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
      intro a b c y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
      ring
    let p₁ : R3 × ℝ := (BraidClosure.mkR3 1 0 0, 9 / 4)
    let p₂ : R3 × ℝ := (BraidClosure.mkR3 (-1) 0 0, -(7 / 4))
    let p₃ : R3 × ℝ := (BraidClosure.mkR3 0 0 1, 1 / 4)
    let p₄ : R3 × ℝ := (BraidClosure.mkR3 0 0 (-1), 1 / 4)
    let planes_in4 : List (R3 × ℝ) := [p₁, p₂, p₃, p₄]
    obtain ⟨_, hOri₁, hCarr₁_eq, hBdry₁_eq, hChi₁, _, hSign₁⟩ := hCut planes_in4 T_sq hOri_sq
    have hCarr₁ : annSurfCarrier (cutSurfByPlanes planes_in4 T_sq) = planarFrame 0 0 (1 / 2) :=
      hCarr₁_eq.trans hCarr_sq
    have hBdry₁ : annBdryCarrier (cutSurfByPlanes planes_in4 T_sq) = planarFrameBdry 0 (1 / 2) :=
      hBdry₁_eq.trans hBdry_sq
    let u_c : R3 := BraidClosure.mkR3 2 0 0
    have huc_mem : u_c ∈ annSurfCarrier (cutSurfByPlanes planes_in4 T_sq) := by
      rw [hCarr₁]
      refine ⟨?_, ?_, rfl⟩
      · simp [u_c, hmk0, hmk2]
      · norm_num [u_c, hmk0, hmk2]
    rcases huc_mem with ⟨⟨A₀, A₁, A₂⟩, ht_star, huc_tri⟩
    have hy0_hi : ∀ y ∈ annTriSet (A₀, A₁, A₂), y 0 ≤ 9 / 4 := by
      rcases hSign₁ (A₀, A₁, A₂) ht_star p₁ (by simp [planes_in4]) with hle | hge
      · intro y hy; have h := hle y hy; dsimp only [p₁] at h; rw [hInner_mk] at h; linarith
      · exfalso; have h := hge u_c huc_tri; dsimp only [p₁] at h; rw [hInner_mk] at h
        have huc0 : u_c 0 = 2 := rfl
        linarith
    have hy0_lo : ∀ y ∈ annTriSet (A₀, A₁, A₂), 7 / 4 ≤ y 0 := by
      rcases hSign₁ (A₀, A₁, A₂) ht_star p₂ (by simp [planes_in4]) with hle | hge
      · intro y hy; have h := hle y hy; dsimp only [p₂] at h; rw [hInner_mk] at h; linarith
      · exfalso; have h := hge u_c huc_tri; dsimp only [p₂] at h; rw [hInner_mk] at h
        have huc0 : u_c 0 = 2 := rfl
        linarith
    have hy2_hi : ∀ y ∈ annTriSet (A₀, A₁, A₂), y 2 ≤ 1 / 4 := by
      rcases hSign₁ (A₀, A₁, A₂) ht_star p₃ (by simp [planes_in4]) with hle | hge
      · intro y hy; have h := hle y hy; dsimp only [p₃] at h; rw [hInner_mk] at h; linarith
      · exfalso; have h := hge u_c huc_tri; dsimp only [p₃] at h; rw [hInner_mk] at h
        have huc2 : u_c 2 = 0 := rfl
        linarith
    have hy2_lo : ∀ y ∈ annTriSet (A₀, A₁, A₂), -(1 / 4) ≤ y 2 := by
      rcases hSign₁ (A₀, A₁, A₂) ht_star p₄ (by simp [planes_in4]) with hle | hge
      · intro y hy; have h := hle y hy; dsimp only [p₄] at h; rw [hInner_mk] at h; linarith
      · exfalso; have h := hge u_c huc_tri; dsimp only [p₄] at h; rw [hInner_mk] at h
        have huc2 : u_c 2 = 0 := rfl
        linarith
    refine ⟨cutSurfByPlanes planes_in4 T_sq, A₀, A₁, A₂, hOri₁, hCarr₁, hBdry₁, hChi₁, ht_star, ?_⟩
    intro v hv
    have hv_tri : v ∈ annTriSet (A₀, A₁, A₂) := subset_convexHull ℝ _ hv
    have hv_carr : v ∈ planarFrame 0 0 (1 / 2) := by
      rw [← hCarr₁]; exact ⟨(A₀, A₁, A₂), ht_star, hv_tri⟩
    have hv0_lo := hy0_lo v hv_tri
    have hv0_hi := hy0_hi v hv_tri
    have hv2_lo := hy2_lo v hv_tri
    have hv2_hi := hy2_hi v hv_tri
    have habs0 : |v 0 - 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs2 : |v 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hv_carr.2.2, habs0, habs2, ?_⟩
    rw [hBdry₁]
    rintro ⟨hmax, _⟩
    have hle : max (|v 0 - 2|) (|v 2|) ≤ 1 / 4 := max_le habs0 habs2
    linarith

  
  have hStep2 : ∀ (S₁ : List AnnTri3) (A₀ A₁ A₂ : R3),
      IsOrientedTriSurf2 S₁ →
      (A₀, A₁, A₂) ∈ S₁ →
      A₀ ∉ annBdryCarrier S₁ →
      A₁ ∉ annBdryCarrier S₁ →
      A₂ ∉ annBdryCarrier S₁ →
      ∃ T_punc : List AnnTri3,
        IsOrientedTriSurf2 T_punc ∧
        annNegTwoChi T_punc = annNegTwoChi S₁ + 2 ∧
        annSurfCarrier T_punc =
          annSurfCarrier S₁ \
            (annTriSet (A₀, A₁, A₂) \ (segment ℝ A₀ A₁ ∪ segment ℝ A₁ A₂ ∪ segment ℝ A₂ A₀)) ∧
        annBdryCarrier T_punc =
          annBdryCarrier S₁ ∪ (segment ℝ A₀ A₁ ∪ segment ℝ A₁ A₂ ∪ segment ℝ A₂ A₀) := by
    intro S₁ A₀ A₁ A₂ hOri₁ ht_star hA₀_nb hA₁_nb hA₂_nb
    obtain ⟨hNodup₁, hDirNodup₁, hNC₁, hInter₁, hFan₁⟩ := hOri₁

    have hTri_dist : ∀ t : AnnTri3, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t hnc
      refine ⟨?_, ?_, ?_⟩
      · intro h; apply hnc; rw [h]
        have hset : ({t.2.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by ext; simp
        rw [hset]; exact collinear_pair ℝ _ _
      · intro h; apply hnc; rw [h]
        have hset : ({t.1, t.2.2, t.2.2} : Set R3) = {t.1, t.2.2} := by ext; simp
        rw [hset]; exact collinear_pair ℝ _ _
      · intro h; apply hnc; rw [h]
        have hset : ({t.1, t.2.1, t.1} : Set R3) = {t.1, t.2.1} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hset]; exact collinear_pair ℝ _ _

    have hNC_star : ¬ Collinear ℝ ({A₀, A₁, A₂} : Set R3) := hNC₁ (A₀, A₁, A₂) ht_star
    have hA01 : A₀ ≠ A₁ := (hTri_dist (A₀, A₁, A₂) hNC_star).1
    have hA12 : A₁ ≠ A₂ := (hTri_dist (A₀, A₁, A₂) hNC_star).2.1
    have hA20 : A₂ ≠ A₀ := (hTri_dist (A₀, A₁, A₂) hNC_star).2.2

    obtain ⟨idx, hidx, hget_idx⟩ := List.mem_iff_getElem.mp ht_star
    let T_punc : List AnnTri3 := S₁.eraseIdx idx
    have hPerm : ((A₀, A₁, A₂) :: T_punc).Perm S₁ := by
      simpa only [T_punc, hget_idx] using List.getElem_cons_eraseIdx_perm hidx
    have hSub : T_punc.Sublist S₁ := List.eraseIdx_sublist S₁ idx
    have hConsNodup : ((A₀, A₁, A₂) :: T_punc).Nodup := hPerm.nodup_iff.mpr hNodup₁
    obtain ⟨ht_not_p, hNodup_p⟩ := List.nodup_cons.mp hConsNodup
    have hLen_p : T_punc.length + 1 = S₁.length := by
      simpa only [List.length_cons] using hPerm.length_eq
    have hSub_dir : (annDirEdges T_punc).Sublist (annDirEdges S₁) := hSub.flatMap _
    have hDirNodup_p : (annDirEdges T_punc).Nodup := hSub_dir.nodup hDirNodup₁
    have hPerm_dir :
        ([(A₀, A₁), (A₁, A₂), (A₂, A₀)] ++ annDirEdges T_punc).Perm (annDirEdges S₁) := by
      simpa only [annDirEdges, List.flatMap_cons] using
        hPerm.flatMap
          (f := fun t : AnnTri3 => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
          (g := fun t : AnnTri3 => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
          (fun _ _ => List.Perm.refl _)
    have hDirAppendNodup :
        ((A₀, A₁) :: (A₁, A₂) :: (A₂, A₀) :: annDirEdges T_punc).Nodup :=
      hPerm_dir.nodup_iff.mpr hDirNodup₁
    rcases List.nodup_cons.mp hDirAppendNodup with ⟨hnd_c1, hnd_r1⟩
    rcases List.nodup_cons.mp hnd_r1 with ⟨hnd_c2, hnd_r2⟩
    rcases List.nodup_cons.mp hnd_r2 with ⟨hnd_c3, _⟩
    have hNotDir_01 : (A₀, A₁) ∉ annDirEdges T_punc := fun hm => hnd_c1 (by simp [hm])
    have hNotDir_12 : (A₁, A₂) ∉ annDirEdges T_punc := fun hm => hnd_c2 (by simp [hm])
    have hNotDir_20 : (A₂, A₀) ∉ annDirEdges T_punc := fun hm => hnd_c3 (by simp [hm])

    
    let linkStep : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
      if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none
    have hLink_eq : ∀ (K : List AnnTri3) (v : R3), annLinkArrows K v = K.filterMap (linkStep v) :=
      fun _ _ => rfl

    have hLinkStep_some : ∀ (v : R3) (t : AnnTri3) (e : R3 × R3),
        (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
        (linkStep v t = some e ↔
          (v = t.1 ∧ e = (t.2.1, t.2.2)) ∨
          (v = t.2.1 ∧ e = (t.2.2, t.1)) ∨
          (v = t.2.2 ∧ e = (t.1, t.2.1))) := by
      rintro v ⟨X, Y, Z⟩ e ⟨hd12, hd23, hd31⟩
      dsimp only [linkStep]
      by_cases h1 : v = X
      · subst h1
        simp [hd12, hd31.symm, eq_comm]
      · by_cases h2 : v = Y
        · subst h2
          simp [hd12.symm, hd23, eq_comm]
        · by_cases h3 : v = Z
          · subst h3
            simp [hd31, hd23.symm, eq_comm]
          · simp [h1, h2, h3]

    have hLinkStep_none : ∀ (v : R3) (t : AnnTri3),
        v ≠ t.1 → v ≠ t.2.1 → v ≠ t.2.2 → linkStep v t = none := by
      intro v t h1 h2 h3
      dsimp only [linkStep]
      simp [h1, h2, h3]

    have hDirOut_iff : ∀ (K : List AnnTri3),
        (∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
        ∀ v w : R3, (v, w) ∈ annDirEdges K ↔ ∃ b : R3, (w, b) ∈ annLinkArrows K v := by
      intro K hNC v w
      rw [hLink_eq]
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨t.2.2, t, ht, (hLinkStep_some t.1 t _ (hTri_dist t (hNC t ht))).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨t.1, t, ht, (hLinkStep_some t.2.1 t _ (hTri_dist t (hNC t ht))).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨t.2.1, t, ht, (hLinkStep_some t.2.2 t _ (hTri_dist t (hNC t ht))).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      · rintro ⟨b, t, ht, hs⟩
        rcases (hLinkStep_some v t (w, b) (hTri_dist t (hNC t ht))).mp hs with
          ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        · exact ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

    have hDirIn_iff : ∀ (K : List AnnTri3),
        (∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
        ∀ v w : R3, (w, v) ∈ annDirEdges K ↔ ∃ a : R3, (a, w) ∈ annLinkArrows K v := by
      intro K hNC v w
      rw [hLink_eq]
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨t.2.2, t, ht, (hLinkStep_some t.2.1 t _ (hTri_dist t (hNC t ht))).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨t.1, t, ht, (hLinkStep_some t.2.2 t _ (hTri_dist t (hNC t ht))).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        · exact ⟨t.2.1, t, ht, (hLinkStep_some t.1 t _ (hTri_dist t (hNC t ht))).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · rintro ⟨a, t, ht, hs⟩
        rcases (hLinkStep_some v t (a, w) (hTri_dist t (hNC t ht))).mp hs with
          ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        · exact ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

    have hVert_mem_iff : ∀ (K : List AnnTri3) (v : R3),
        v ∈ annSurfVerts K ↔ ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
      intro K v
      change v ∈ @List.dedup R3 (Classical.decEq R3) (K.flatMap fun t => [t.1, t.2.1, t.2.2]) ↔ _
      rw [@List.mem_dedup R3 (Classical.decEq R3)]
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

    have hVert_link_iff : ∀ (K : List AnnTri3),
        (∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
        ∀ v : R3, v ∈ annSurfVerts K ↔ annLinkArrows K v ≠ [] := by
      intro K hNC v
      rw [hVert_mem_iff, hLink_eq]
      constructor
      · rintro ⟨t, ht, rfl | rfl | rfl⟩
        · exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨t, ht,
            (hLinkStep_some t.1 t _ (hTri_dist t (hNC t ht))).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
        · exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨t, ht,
            (hLinkStep_some t.2.1 t _ (hTri_dist t (hNC t ht))).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
        · exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨t, ht,
            (hLinkStep_some t.2.2 t _ (hTri_dist t (hNC t ht))).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
      · intro hne
        match hm : K.filterMap (linkStep v) with
        | [] => exact absurd hm hne
        | e :: _ =>
          have he_mem : e ∈ K.filterMap (linkStep v) := by rw [hm]; exact List.mem_cons_self
          rcases List.mem_filterMap.mp he_mem with ⟨t, ht, hs⟩
          rcases (hLinkStep_some v t e (hTri_dist t (hNC t ht))).mp hs with
            ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
          · exact ⟨t, ht, Or.inl h1⟩
          · exact ⟨t, ht, Or.inr (Or.inl h2)⟩
          · exact ⟨t, ht, Or.inr (Or.inr h3)⟩

    have hBdryEdge_iff : ∀ (K : List AnnTri3) (e : R3 × R3),
        e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
      intro K e
      simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq]

    have hIntVert_rev : ∀ v w : R3, v ∉ annBdryCarrier S₁ →
        (v, w) ∈ annDirEdges S₁ → (w, v) ∈ annDirEdges S₁ := by
      intro v w hv_nb hvw
      by_contra hwv
      exact hv_nb ⟨(v, w), (hBdryEdge_iff S₁ (v, w)).mpr ⟨hvw, hwv⟩, left_mem_segment ℝ v w⟩

    have hIntVert_cyclic : ∀ v ∈ annSurfVerts S₁, v ∉ annBdryCarrier S₁ →
        ∃ us : List R3, us.Nodup ∧ v ∉ us ∧ 3 ≤ us.length ∧
          (annLinkArrows S₁ v).Perm ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
      intro v hv hv_nb
      obtain ⟨us, hnd, hv_us, hCyc | ⟨hn2, hLin⟩⟩ := hFan₁ v hv
      · exact ⟨us, hnd, hv_us, hCyc.1, hCyc.2⟩
      · exfalso
        let u₀ : R3 := us[0]'(by omega)
        let u₁ : R3 := us[1]'(by omega)
        have hu01_map : (u₀, u₁) ∈ (List.finRange (us.length - 1)).map
            (fun i => (us[i.val]'(by omega), us[i.val + 1]'(by omega))) := by
          refine List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
        have hu01_link : (u₀, u₁) ∈ annLinkArrows S₁ v := hLin.mem_iff.mpr hu01_map
        have hvu₀ : (v, u₀) ∈ annDirEdges S₁ := (hDirOut_iff S₁ hNC₁ v u₀).mpr ⟨u₁, hu01_link⟩
        have hu₀v : (u₀, v) ∈ annDirEdges S₁ := hIntVert_rev v u₀ hv_nb hvu₀
        obtain ⟨a, hau₀⟩ := (hDirIn_iff S₁ hNC₁ v u₀).mp hu₀v
        have hau₀_map := hLin.mem_iff.mp hau₀
        rcases List.mem_map.mp hau₀_map with ⟨j, _, hj_eq⟩
        have hus_eq : us[j.val + 1]'(by omega) = us[0]'(by omega) := (Prod.mk.inj hj_eq).2
        have hidx_eq : j.val + 1 = 0 := (List.Nodup.getElem_inj_iff hnd).mp hus_eq
        omega

    
    have hRotFan : ∀ (us : List R3) (v Y Z : R3),
        us.Nodup → v ∉ us → 3 ≤ us.length →
        (∃ i : Fin us.length,
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = (Y, Z)) →
        ∀ arrows : List (R3 × R3),
          ((Y, Z) :: arrows).Perm ((List.finRange us.length).map fun j =>
            (us[j.val]'j.isLt,
             us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) →
          IsValidVertexFan arrows v ∧ arrows ≠ [] := by
      rintro us v Y Z hnd hv hn3 ⟨i, hi_eq⟩ arrows hPerm_arr
      let n : ℕ := us.length
      have hn_pos : 0 < n := by omega
      let r : ℕ := (i.val + 1) % n
      have hr_lt : r < n := Nat.mod_lt _ hn_pos
      let us_rot : List R3 := us.drop r ++ us.take r
      have hperm_us : us_rot.Perm us := by
        simpa only [us_rot, List.take_append_drop] using
          (List.perm_append_comm : (us.drop r ++ us.take r).Perm (us.take r ++ us.drop r))
      have hnd_rot : us_rot.Nodup := hperm_us.nodup_iff.mpr hnd
      have hv_rot : v ∉ us_rot := fun hm => hv (hperm_us.mem_iff.mp hm)
      have hlen_rot : us_rot.length = n := hperm_us.length_eq
      have hget_rot : ∀ k : ℕ, (hk : k < n) →
          us_rot[k]'(by omega) = us[(r + k) % n]'(Nat.mod_lt _ hn_pos) := by
        intro k hk
        dsimp only [us_rot]
        by_cases hkr : k < (us.drop r).length
        · rw [List.getElem_append_left hkr, List.getElem_drop]
          have hlen_drop : (us.drop r).length = n - r := List.length_drop
          have hrk_lt : r + k < n := by omega
          congr 1
          exact (Nat.mod_eq_of_lt hrk_lt).symm
        · have hge : (us.drop r).length ≤ k := Nat.le_of_not_lt hkr
          rw [List.getElem_append_right hge, List.getElem_take]
          have hlen_drop : (us.drop r).length = n - r := List.length_drop
          have heq_mod : (r + k) % n = k - (us.drop r).length := by
            have h1 : r + k = (k - (n - r)) + n := by omega
            have h2 : k - (n - r) < n := by omega
            rw [hlen_drop, h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
          congr 1
          exact heq_mod.symm
      let shiftEquiv : Fin n ≃ Fin n := {
        toFun := fun k => ⟨(r + k.val) % n, Nat.mod_lt _ hn_pos⟩
        invFun := fun j => ⟨(j.val + (n - r)) % n, Nat.mod_lt _ hn_pos⟩
        left_inv := fun k => by
          ext
          dsimp only
          by_cases hkr : r + k.val < n
          · rw [Nat.mod_eq_of_lt hkr]
            have h1 : r + k.val + (n - r) = k.val + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          · have h1 : r + k.val = (r + k.val - n) + n := by omega
            have h2 : r + k.val - n < n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
            have h3 : r + k.val - n + (n - r) = k.val := by omega
            rw [h3, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun j => by
          ext
          dsimp only
          by_cases hjr : j.val + (n - r) < n
          · rw [Nat.mod_eq_of_lt hjr]
            have h1 : r + (j.val + (n - r)) = j.val + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have h1 : j.val + (n - r) = (j.val + (n - r) - n) + n := by omega
            have h2 : j.val + (n - r) - n < n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
            have h3 : r + (j.val + (n - r) - n) = j.val := by omega
            rw [h3, Nat.mod_eq_of_lt j.isLt]
      }
      have hperm_fin : ((List.finRange n).map shiftEquiv).Perm (List.finRange n) := by
        refine List.perm_of_nodup_nodup_toFinset_eq
          ((List.nodup_finRange n).map shiftEquiv.injective) (List.nodup_finRange n) ?_
        ext x
        simp only [List.mem_toFinset, List.mem_finRange, iff_true, List.mem_map, true_and]
        exact ⟨shiftEquiv.symm x, shiftEquiv.apply_symm_apply x⟩
      let g_us : Fin n → R3 × R3 := fun j =>
        (us[j.val]'j.isLt, us[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos))
      let g_rot : Fin n → R3 × R3 := fun k =>
        (us_rot[k.val]'(by omega),
         us_rot[(k.val + 1) % n]'(by have := Nat.mod_lt (k.val + 1) hn_pos; omega))
      have hg_eq : ∀ k : Fin n, g_us (shiftEquiv k) = g_rot k := by
        intro k
        dsimp only [g_us, g_rot, shiftEquiv]
        rw [hget_rot k.val k.isLt, hget_rot ((k.val + 1) % n) (Nat.mod_lt _ hn_pos)]
        have hmod_step : ((r + k.val) % n + 1) % n = (r + ((k.val + 1) % n)) % n := by
          calc ((r + k.val) % n + 1) % n
              = (r + k.val + 1) % n := by rw [Nat.mod_add_mod]
            _ = (r + (k.val + 1)) % n := by ring_nf
            _ = (r + ((k.val + 1) % n)) % n := by rw [Nat.add_mod_mod]
        refine Prod.ext rfl ?_
        dsimp only
        congr 1
      have hmap_perm : ((List.finRange n).map g_us).Perm ((List.finRange n).map g_rot) := by
        have h1 := hperm_fin.symm.map g_us
        rw [List.map_map] at h1
        have hfun : g_us ∘ shiftEquiv = g_rot := funext hg_eq
        rwa [hfun] at h1
      have hsplit : (List.finRange n).map g_rot =
          ((List.finRange (us_rot.length - 1)).map fun k =>
            (us_rot[k.val]'(by omega), us_rot[k.val + 1]'(by omega))) ++ [(Y, Z)] := by
        have hfr : List.finRange n =
            (List.finRange (us_rot.length - 1)).map (fun k => (⟨k.val, by omega⟩ : Fin n)) ++
            [(⟨n - 1, by omega⟩ : Fin n)] := by
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2
            have hk_lt_n : k < n := by simpa using hk1
            rw [List.getElem_finRange]
            by_cases hkm : k < us_rot.length - 1
            · rw [List.getElem_append_left (by simp; exact hkm)]
              simp
            · have hkeq : k = us_rot.length - 1 := by omega
              subst hkeq
              rw [List.getElem_append_right (by simp)]
              simp
              omega
        rw [hfr, List.map_append, List.map_map, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro k _
          dsimp only [Function.comp_apply, g_rot]
          have hk1 : k.val + 1 < n := by omega
          have hmod1 : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hk1
          congr 1
          congr 1
        · congr 1
          rw [← hi_eq]
          dsimp only [g_rot]
          rw [hget_rot (n - 1) (by omega)]
          have hn_mod : (n - 1 + 1) % n = 0 := by
            have h1 : n - 1 + 1 = n := by omega
            rw [h1, Nat.mod_self]
          have hlast_idx : (r + (n - 1)) % n = i.val := by
            dsimp only [r]
            by_cases hi_last : i.val + 1 < n
            · rw [Nat.mod_eq_of_lt hi_last]
              have h1 : i.val + 1 + (n - 1) = i.val + n := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · have hi_eq_n : i.val + 1 = n := by omega
              rw [hi_eq_n, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              omega
          have hzero_idx : (r + 0) % n = (i.val + 1) % n := by
            dsimp only [r]
            rw [Nat.add_zero, Nat.mod_mod]
          refine Prod.ext ?_ ?_
          · dsimp only
            congr 1
          · dsimp only
            have h0_eq : us_rot[(n - 1 + 1) % n]'(by have := Nat.mod_lt (n - 1 + 1) hn_pos; omega) =
                us_rot[0]'(by omega) := by congr 1
            rw [h0_eq, hget_rot 0 hn_pos]
            congr 1
      rw [hsplit] at hmap_perm
      have hCons_perm : ((Y, Z) :: arrows).Perm
          ((Y, Z) :: (List.finRange (us_rot.length - 1)).map fun k =>
            (us_rot[k.val]'(by omega), us_rot[k.val + 1]'(by omega))) :=
        hPerm_arr.trans (hmap_perm.trans List.perm_append_comm)
      have hLin_perm := hCons_perm.cons_inv
      refine ⟨⟨us_rot, hnd_rot, hv_rot, Or.inr ⟨by omega, hLin_perm⟩⟩, ?_⟩
      intro hnil
      have hlen_arr := hLin_perm.length_eq
      simp [hnil] at hlen_arr
      omega

    have hLinkPerm_all : ∀ v : R3,
        (annLinkArrows ((A₀, A₁, A₂) :: T_punc) v).Perm (annLinkArrows S₁ v) := by
      intro v
      rw [hLink_eq, hLink_eq]
      exact hPerm.filterMap (linkStep v)

    have hCornerFan : ∀ X Y Z : R3,
        X ∈ annSurfVerts S₁ → X ∉ annBdryCarrier S₁ →
        linkStep X (A₀, A₁, A₂) = some (Y, Z) →
        IsValidVertexFan (annLinkArrows T_punc X) X ∧ X ∈ annSurfVerts T_punc := by
      intro X Y Z hX_v hX_nb hstep
      obtain ⟨us, hnd, hX_us, hn3, hCyc⟩ := hIntVert_cyclic X hX_v hX_nb
      have hCons_eq : annLinkArrows ((A₀, A₁, A₂) :: T_punc) X =
          (Y, Z) :: annLinkArrows T_punc X := by
        rw [hLink_eq, hLink_eq, List.filterMap_cons_some hstep]
      have hPerm_X : ((Y, Z) :: annLinkArrows T_punc X).Perm (annLinkArrows S₁ X) := by
        simpa only [hCons_eq] using hLinkPerm_all X
      have hYZ_in : (Y, Z) ∈ (List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
        hCyc.mem_iff.mp (hPerm_X.mem_iff.mp List.mem_cons_self)
      rcases List.mem_map.mp hYZ_in with ⟨i, _, hi_eq⟩
      obtain ⟨hFan_X, hNe_X⟩ := hRotFan us X Y Z hnd hX_us hn3 ⟨i, hi_eq⟩
        (annLinkArrows T_punc X) (hPerm_X.trans hCyc)
      exact ⟨hFan_X, (hVert_link_iff T_punc (fun t ht => hNC₁ t (hSub.subset ht)) X).mpr hNe_X⟩

    have hA₀_v₁ : A₀ ∈ annSurfVerts S₁ :=
      (hVert_mem_iff S₁ A₀).mpr ⟨(A₀, A₁, A₂), ht_star, Or.inl rfl⟩
    have hA₁_v₁ : A₁ ∈ annSurfVerts S₁ :=
      (hVert_mem_iff S₁ A₁).mpr ⟨(A₀, A₁, A₂), ht_star, Or.inr (Or.inl rfl)⟩
    have hA₂_v₁ : A₂ ∈ annSurfVerts S₁ :=
      (hVert_mem_iff S₁ A₂).mpr ⟨(A₀, A₁, A₂), ht_star, Or.inr (Or.inr rfl)⟩

    obtain ⟨hFan_A₀, hA₀_vp⟩ := hCornerFan A₀ A₁ A₂ hA₀_v₁ hA₀_nb
      ((hLinkStep_some A₀ (A₀, A₁, A₂) (A₁, A₂) ⟨hA01, hA12, hA20⟩).mpr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨hFan_A₁, hA₁_vp⟩ := hCornerFan A₁ A₂ A₀ hA₁_v₁ hA₁_nb
      ((hLinkStep_some A₁ (A₀, A₁, A₂) (A₂, A₀) ⟨hA01, hA12, hA20⟩).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    obtain ⟨hFan_A₂, hA₂_vp⟩ := hCornerFan A₂ A₀ A₁ hA₂_v₁ hA₂_nb
      ((hLinkStep_some A₂ (A₀, A₁, A₂) (A₀, A₁) ⟨hA01, hA12, hA20⟩).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

    have hOtherLinkPerm : ∀ v : R3, v ≠ A₀ → v ≠ A₁ → v ≠ A₂ →
        (annLinkArrows T_punc v).Perm (annLinkArrows S₁ v) := by
      intro v hv0 hv1 hv2
      have hnone := hLinkStep_none v (A₀, A₁, A₂) hv0 hv1 hv2
      have hEq : annLinkArrows ((A₀, A₁, A₂) :: T_punc) v = annLinkArrows T_punc v := by
        rw [hLink_eq, hLink_eq, List.filterMap_cons_none hnone]
      simpa only [hEq] using hLinkPerm_all v

    have hNC_p : ∀ t ∈ T_punc, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
      fun t ht => hNC₁ t (hSub.subset ht)

    have hOri_p : IsOrientedTriSurf2 T_punc := by
      refine ⟨hNodup_p, hDirNodup_p, hNC_p,
        fun t₁ ht₁ t₂ ht₂ => hInter₁ t₁ (hSub.subset ht₁) t₂ (hSub.subset ht₂), ?_⟩
      intro v hv
      by_cases hv0 : v = A₀
      · exact hv0 ▸ hFan_A₀
      · by_cases hv1 : v = A₁
        · exact hv1 ▸ hFan_A₁
        · by_cases hv2 : v = A₂
          · exact hv2 ▸ hFan_A₂
          · have hP := hOtherLinkPerm v hv0 hv1 hv2
            have hv_S₁ : v ∈ annSurfVerts S₁ := by
              rcases (hVert_mem_iff T_punc v).mp hv with ⟨t, ht, hvt⟩
              exact (hVert_mem_iff S₁ v).mpr ⟨t, hSub.subset ht, hvt⟩
            obtain ⟨us, hnd, hv_us, hBranch⟩ := hFan₁ v hv_S₁
            refine ⟨us, hnd, hv_us, ?_⟩
            rcases hBranch with ⟨hn3, hc⟩ | ⟨hn2, hl⟩
            · exact Or.inl ⟨hn3, hP.trans hc⟩
            · exact Or.inr ⟨hn2, hP.trans hl⟩

    have hVerts_perm : (annSurfVerts T_punc).Perm (annSurfVerts S₁) := by
      have hNodup_vp : (annSurfVerts T_punc).Nodup :=
        @List.nodup_dedup R3 (Classical.decEq R3) _
      have hNodup_v1 : (annSurfVerts S₁).Nodup :=
        @List.nodup_dedup R3 (Classical.decEq R3) _
      refine @List.perm_of_nodup_nodup_toFinset_eq R3 (Classical.decEq R3) _ _ hNodup_vp hNodup_v1 ?_
      ext v
      rw [@List.mem_toFinset R3 (Classical.decEq R3), @List.mem_toFinset R3 (Classical.decEq R3)]
      constructor
      · intro hv
        rcases (hVert_mem_iff T_punc v).mp hv with ⟨t, ht, hvt⟩
        exact (hVert_mem_iff S₁ v).mpr ⟨t, hSub.subset ht, hvt⟩
      · intro hv
        by_cases hv0 : v = A₀
        · exact hv0 ▸ hA₀_vp
        · by_cases hv1 : v = A₁
          · exact hv1 ▸ hA₁_vp
          · by_cases hv2 : v = A₂
            · exact hv2 ▸ hA₂_vp
            · have hP := hOtherLinkPerm v hv0 hv1 hv2
              have hne1 : annLinkArrows S₁ v ≠ [] := (hVert_link_iff S₁ hNC₁ v).mp hv
              have hne_p : annLinkArrows T_punc v ≠ [] := by
                intro hnil
                rw [hnil] at hP
                exact hne1 hP.nil_eq.symm
              exact (hVert_link_iff T_punc hNC_p v).mpr hne_p

    
    have hDir_01_S₁ : (A₀, A₁) ∈ annDirEdges S₁ :=
      List.mem_flatMap.mpr ⟨(A₀, A₁, A₂), ht_star, by simp⟩
    have hDir_12_S₁ : (A₁, A₂) ∈ annDirEdges S₁ :=
      List.mem_flatMap.mpr ⟨(A₀, A₁, A₂), ht_star, by simp⟩
    have hDir_20_S₁ : (A₂, A₀) ∈ annDirEdges S₁ :=
      List.mem_flatMap.mpr ⟨(A₀, A₁, A₂), ht_star, by simp⟩

    have hDir_10_S₁ : (A₁, A₀) ∈ annDirEdges S₁ := hIntVert_rev A₀ A₁ hA₀_nb hDir_01_S₁
    have hDir_21_S₁ : (A₂, A₁) ∈ annDirEdges S₁ := hIntVert_rev A₁ A₂ hA₁_nb hDir_12_S₁
    have hDir_02_S₁ : (A₀, A₂) ∈ annDirEdges S₁ := hIntVert_rev A₂ A₀ hA₂_nb hDir_20_S₁

    have hRev_not_tri : ∀ e : R3 × R3,
        (e = (A₁, A₀) ∨ e = (A₂, A₁) ∨ e = (A₀, A₂)) →
        e ∉ ([(A₀, A₁), (A₁, A₂), (A₂, A₀)] : List (R3 × R3)) := by
      rintro e (rfl | rfl | rfl) hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hm
      · rcases hm with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact hA01 h.symm
        · exact hA20 h.symm
        · exact hA12 h
      · rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact hA20 h
        · exact hA12 h.symm
        · exact hA01 h.symm
      · rcases hm with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hA12 h.symm
        · exact hA01 h
        · exact hA20 h.symm

    have hDir_10_p : (A₁, A₀) ∈ annDirEdges T_punc := by
      have hm := hPerm_dir.mem_iff.mpr hDir_10_S₁
      exact (List.mem_append.mp hm).resolve_left (hRev_not_tri _ (Or.inl rfl))
    have hDir_21_p : (A₂, A₁) ∈ annDirEdges T_punc := by
      have hm := hPerm_dir.mem_iff.mpr hDir_21_S₁
      exact (List.mem_append.mp hm).resolve_left (hRev_not_tri _ (Or.inr (Or.inl rfl)))
    have hDir_02_p : (A₀, A₂) ∈ annDirEdges T_punc := by
      have hm := hPerm_dir.mem_iff.mpr hDir_02_S₁
      exact (List.mem_append.mp hm).resolve_left (hRev_not_tri _ (Or.inr (Or.inr rfl)))

    have hBdry_mem_iff : ∀ e : R3 × R3,
        e ∈ annBdryEdges T_punc ↔
          e = (A₁, A₀) ∨ e = (A₂, A₁) ∨ e = (A₀, A₂) ∨ e ∈ annBdryEdges S₁ := by
      intro e
      rw [hBdryEdge_iff, hBdryEdge_iff]
      constructor
      · rintro ⟨he_p, hrev_not_p⟩
        have he_S₁ : e ∈ annDirEdges S₁ := hSub_dir.subset he_p
        by_cases hrev_S₁ : (e.2, e.1) ∈ annDirEdges S₁
        · rcases List.mem_append.mp (hPerm_dir.mem_iff.mpr hrev_S₁) with htri | hp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at htri
            rcases htri with h | h | h
            · exact Or.inl (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
            · exact Or.inr (Or.inl (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
            · exact Or.inr (Or.inr (Or.inl (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)))
          · exact absurd hp hrev_not_p
        · exact Or.inr (Or.inr (Or.inr ⟨he_S₁, hrev_S₁⟩))
      · rintro (rfl | rfl | rfl | ⟨he_S₁, hrev_not_S₁⟩)
        · exact ⟨hDir_10_p, hNotDir_01⟩
        · exact ⟨hDir_21_p, hNotDir_12⟩
        · exact ⟨hDir_02_p, hNotDir_20⟩
        · refine ⟨?_, fun hp => hrev_not_S₁ (hSub_dir.subset hp)⟩
          rcases List.mem_append.mp (hPerm_dir.mem_iff.mpr he_S₁) with htri | hp
          · exfalso
            simp only [List.mem_cons, List.not_mem_nil, or_false] at htri
            rcases htri with rfl | rfl | rfl
            · exact hrev_not_S₁ hDir_10_S₁
            · exact hrev_not_S₁ hDir_21_S₁
            · exact hrev_not_S₁ hDir_02_S₁
          · exact hp

    have hBdryEdges_perm :
        (annBdryEdges T_punc).Perm ((A₁, A₀) :: (A₂, A₁) :: (A₀, A₂) :: annBdryEdges S₁) := by
      have hNodup_bp : (annBdryEdges T_punc).Nodup := hDirNodup_p.filter _
      have hNodup_b1 : (annBdryEdges S₁).Nodup := hDirNodup₁.filter _
      have hn10_b1 : (A₁, A₀) ∉ annBdryEdges S₁ := fun hm =>
        ((hBdryEdge_iff S₁ _).mp hm).2 hDir_01_S₁
      have hn21_b1 : (A₂, A₁) ∉ annBdryEdges S₁ := fun hm =>
        ((hBdryEdge_iff S₁ _).mp hm).2 hDir_12_S₁
      have hn02_b1 : (A₀, A₂) ∉ annBdryEdges S₁ := fun hm =>
        ((hBdryEdge_iff S₁ _).mp hm).2 hDir_20_S₁
      have hNodup_rhs : ((A₁, A₀) :: (A₂, A₁) :: (A₀, A₂) :: annBdryEdges S₁).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hn02_b1, hNodup_b1⟩⟩⟩
        · simp only [List.mem_cons, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | hm)
          · exact hA12 h
          · exact hA01 h.symm
          · exact hn10_b1 hm
        · simp only [List.mem_cons, Prod.mk.injEq]
          rintro (⟨h, _⟩ | hm)
          · exact hA20 h
          · exact hn21_b1 hm
      refine @List.perm_of_nodup_nodup_toFinset_eq (R3 × R3) (Classical.decEq (R3 × R3)) _ _
        hNodup_bp hNodup_rhs ?_
      ext e
      rw [@List.mem_toFinset (R3 × R3) (Classical.decEq (R3 × R3)),
        @List.mem_toFinset (R3 × R3) (Classical.decEq (R3 × R3))]
      simp only [List.mem_cons, hBdry_mem_iff]

    have hChi_p : annNegTwoChi T_punc = annNegTwoChi S₁ + 2 := by
      have hLen_b := hBdryEdges_perm.length_eq
      simp only [List.length_cons] at hLen_b
      have hLen_v := hVerts_perm.length_eq
      unfold annNegTwoChi
      omega

    let E_3D : Set R3 := segment ℝ A₀ A₁ ∪ segment ℝ A₁ A₂ ∪ segment ℝ A₂ A₀

    have hBdryCarr_p : annBdryCarrier T_punc = annBdryCarrier S₁ ∪ E_3D := by
      ext y
      simp only [annBdryCarrier, Set.mem_ofPred_eq, hBdry_mem_iff, Set.mem_union, E_3D]
      constructor
      · rintro ⟨e, rfl | rfl | rfl | hb, hy⟩
        · rw [segment_symm ℝ A₁ A₀] at hy; exact Or.inr (Or.inl (Or.inl hy))
        · rw [segment_symm ℝ A₂ A₁] at hy; exact Or.inr (Or.inl (Or.inr hy))
        · rw [segment_symm ℝ A₀ A₂] at hy; exact Or.inr (Or.inr hy)
        · exact Or.inl ⟨e, hb, hy⟩
      · rintro (⟨e, hb, hy⟩ | (hy01 | hy12) | hy20)
        · exact ⟨e, Or.inr (Or.inr (Or.inr hb)), hy⟩
        · exact ⟨(A₁, A₀), Or.inl rfl, by rwa [segment_symm ℝ A₁ A₀]⟩
        · exact ⟨(A₂, A₁), Or.inr (Or.inl rfl), by rwa [segment_symm ℝ A₂ A₁]⟩
        · exact ⟨(A₀, A₂), Or.inr (Or.inr (Or.inl rfl)), by rwa [segment_symm ℝ A₀ A₂]⟩

    
    have hNoOpp_A₀ : (A₂, A₁) ∉ annLinkArrows T_punc A₀ := by
      intro hm_p
      have hm_S₁ : (A₂, A₁) ∈ annLinkArrows S₁ A₀ :=
        (hSub.filterMap (linkStep A₀)).subset (by rwa [← hLink_eq])
      have hm12_S₁ : (A₁, A₂) ∈ annLinkArrows S₁ A₀ := by
        rw [hLink_eq]
        exact List.mem_filterMap.mpr ⟨(A₀, A₁, A₂), ht_star,
          (hLinkStep_some A₀ (A₀, A₁, A₂) (A₁, A₂) ⟨hA01, hA12, hA20⟩).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      obtain ⟨us, hnd, _, hn3, hCyc⟩ := hIntVert_cyclic A₀ hA₀_v₁ hA₀_nb
      rcases List.mem_map.mp (hCyc.mem_iff.mp hm12_S₁) with ⟨i, _, hi_eq⟩
      rcases List.mem_map.mp (hCyc.mem_iff.mp hm_S₁) with ⟨j, _, hj_eq⟩
      have eq1 : i.val = (j.val + 1) % us.length :=
        (List.Nodup.getElem_inj_iff hnd).mp ((Prod.mk.inj hi_eq).1.trans (Prod.mk.inj hj_eq).2.symm)
      have eq2 : (i.val + 1) % us.length = j.val :=
        (List.Nodup.getElem_inj_iff hnd).mp ((Prod.mk.inj hi_eq).2.trans (Prod.mk.inj hj_eq).1.symm)
      by_cases hj_last : j.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hj_last] at eq1
        by_cases hi_last : i.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hi_last] at eq2; omega
        · have hi_eq_n : i.val + 1 = us.length := by omega
          rw [hi_eq_n, Nat.mod_self] at eq2; omega
      · have hj_eq_n : j.val + 1 = us.length := by omega
        rw [hj_eq_n, Nat.mod_self] at eq1
        have hi_lt : i.val + 1 < us.length := by omega
        rw [Nat.mod_eq_of_lt hi_lt] at eq2
        omega

    have hNoPillow : ∀ t ∈ T_punc, ¬ (({A₀, A₁, A₂} : Set R3) ⊆ {t.1, t.2.1, t.2.2}) := by
      rintro ⟨X, Y, Z⟩ ht hSubV
      obtain ⟨hdXY, hdYZ, hdZX⟩ := hTri_dist (X, Y, Z) (hNC_p (X, Y, Z) ht)
      have h0_in : A₀ = X ∨ A₀ = Y ∨ A₀ = Z := by simpa using hSubV (by simp)
      have h1_in : A₁ = X ∨ A₁ = Y ∨ A₁ = Z := by simpa using hSubV (by simp)
      have h2_in : A₂ = X ∨ A₂ = Y ∨ A₂ = Z := by simpa using hSubV (by simp)
      rcases h0_in with rfl | rfl | rfl
      · have h1_YZ : A₁ = Y ∨ A₁ = Z := h1_in.resolve_left hA01.symm
        have h2_YZ : A₂ = Y ∨ A₂ = Z := h2_in.resolve_left hA20
        rcases h1_YZ with rfl | rfl <;> rcases h2_YZ with rfl | rfl
        · exact hA12 rfl
        · exact ht_not_p ht
        · apply hNoOpp_A₀
          rw [hLink_eq]
          exact List.mem_filterMap.mpr ⟨(A₀, A₂, A₁), ht,
            (hLinkStep_some A₀ (A₀, A₂, A₁) (A₂, A₁) ⟨hdXY, hdYZ, hdZX⟩).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact hA12 rfl
      · have h1_XZ : A₁ = X ∨ A₁ = Z := by
          rcases h1_in with h | h | h
          · exact Or.inl h
          · exact absurd h.symm hA01
          · exact Or.inr h
        have h2_XZ : A₂ = X ∨ A₂ = Z := by
          rcases h2_in with h | h | h
          · exact Or.inl h
          · exact absurd h hA20
          · exact Or.inr h
        rcases h1_XZ with rfl | rfl <;> rcases h2_XZ with rfl | rfl
        · exact hA12 rfl
        · apply hNoOpp_A₀
          rw [hLink_eq]
          exact List.mem_filterMap.mpr ⟨(A₁, A₀, A₂), ht,
            (hLinkStep_some A₀ (A₁, A₀, A₂) (A₂, A₁) ⟨hdXY, hdYZ, hdZX⟩).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact hNotDir_01 (List.mem_flatMap.mpr ⟨(A₂, A₀, A₁), ht, by simp⟩)
        · exact hA12 rfl
      · have h1_XY : A₁ = X ∨ A₁ = Y := by
          rcases h1_in with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h.symm hA01
        have h2_XY : A₂ = X ∨ A₂ = Y := by
          rcases h2_in with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hA20
        rcases h1_XY with rfl | rfl <;> rcases h2_XY with rfl | rfl
        · exact hA12 rfl
        · exact hNotDir_01 (List.mem_flatMap.mpr ⟨(A₁, A₂, A₀), ht, by simp⟩)
        · apply hNoOpp_A₀
          rw [hLink_eq]
          exact List.mem_filterMap.mpr ⟨(A₂, A₁, A₀), ht,
            (hLinkStep_some A₀ (A₂, A₁, A₀) (A₂, A₁) ⟨hdXY, hdYZ, hdZX⟩).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        · exact hA12 rfl

    have hDirSeg_sub : ∀ u w : R3, (u, w) ∈ annDirEdges T_punc →
        segment ℝ w u ⊆ annSurfCarrier T_punc := by
      intro u w huw y hy
      rw [← convexHull_pair] at hy
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at huw
      rcases huw with ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨t, ht, convexHull_mono ?_ hy⟩
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      · refine ⟨t, ht, convexHull_mono ?_ hy⟩
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      · refine ⟨t, ht, convexHull_mono ?_ hy⟩
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto

    have hE_sub_p : E_3D ⊆ annSurfCarrier T_punc := by
      rintro y ((hy | hy) | hy)
      · exact hDirSeg_sub A₁ A₀ hDir_10_p hy
      · exact hDirSeg_sub A₂ A₁ hDir_21_p hy
      · exact hDirSeg_sub A₀ A₂ hDir_02_p hy

    have hCarr_p_3D :
        annSurfCarrier T_punc = annSurfCarrier S₁ \ (annTriSet (A₀, A₁, A₂) \ E_3D) := by
      ext y
      constructor
      · rintro ⟨t, ht, hy_t⟩
        refine ⟨⟨t, hSub.subset ht, hy_t⟩, ?_⟩
        rintro ⟨hy_star, hy_not_E⟩
        have hy_inter : y ∈ annTriSet (A₀, A₁, A₂) ∩ annTriSet t := ⟨hy_star, hy_t⟩
        rw [hInter₁ (A₀, A₁, A₂) ht_star t (hSub.subset ht)] at hy_inter
        have hnot_sub := hNoPillow t ht
        by_cases h0 : A₀ ∈ ({t.1, t.2.1, t.2.2} : Set R3)
        · by_cases h1 : A₁ ∈ ({t.1, t.2.1, t.2.2} : Set R3)
          · have h2 : A₂ ∉ ({t.1, t.2.1, t.2.2} : Set R3) := fun h2 => hnot_sub (by
              intro z hz; rcases hz with rfl | rfl | rfl <;> assumption)
            have hsub01 : ({A₀, A₁, A₂} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {A₀, A₁} := by
              rintro z ⟨rfl | rfl | rfl, hzt⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hzt h2
            have hy01 : y ∈ segment ℝ A₀ A₁ := by
              rw [← convexHull_pair]; exact convexHull_mono hsub01 hy_inter
            exact hy_not_E (Or.inl (Or.inl hy01))
          · have hsub20 : ({A₀, A₁, A₂} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {A₂, A₀} := by
              rintro z ⟨rfl | rfl | rfl, hzt⟩
              · exact Or.inr rfl
              · exact absurd hzt h1
              · exact Or.inl rfl
            have hy20 : y ∈ segment ℝ A₂ A₀ := by
              rw [← convexHull_pair]; exact convexHull_mono hsub20 hy_inter
            exact hy_not_E (Or.inr hy20)
        · have hsub12 : ({A₀, A₁, A₂} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {A₁, A₂} := by
            rintro z ⟨rfl | rfl | rfl, hzt⟩
            · exact absurd hzt h0
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hy12 : y ∈ segment ℝ A₁ A₂ := by
            rw [← convexHull_pair]; exact convexHull_mono hsub12 hy_inter
          exact hy_not_E (Or.inl (Or.inr hy12))
      · rintro ⟨⟨t, ht, hy_t⟩, hnot_int⟩
        rcases List.mem_cons.mp (hPerm.mem_iff.mpr ht) with rfl | ht_p
        · have hy_E : y ∈ E_3D := by
            by_contra hnE
            exact hnot_int ⟨hy_t, hnE⟩
          exact hE_sub_p hy_E
        · exact ⟨t, ht_p, hy_t⟩

    exact ⟨T_punc, hOri_p, hChi_p, hCarr_p_3D, hBdryCarr_p⟩

  
  have hStep3 : ∀ (A₀ A₁ A₂ : R3),
      A₀ 1 = 0 → A₁ 1 = 0 → A₂ 1 = 0 →
      ¬ Collinear ℝ ({A₀, A₁, A₂} : Set R3) →
      ∀ (q₀ q₁ q₂ : ℝ × ℝ),
        q₀ = (8 * (A₀ 0 - 2), 8 * A₀ 2) →
        q₁ = (8 * (A₁ 0 - 2), 8 * A₁ 2) →
        q₂ = (8 * (A₂ 0 - 2), 8 * A₂ 2) →
        det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 ∧
        IsSimplePoly2D [q₀, q₁, q₂] ∧
        planarFrame 0 0 (1 / 2) \
            (annTriSet (A₀, A₁, A₂) \ (segment ℝ A₀ A₁ ∪ segment ℝ A₁ A₂ ∪ segment ℝ A₂ A₀)) =
          {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ closedSquare2 4 \ triInt2D (q₀, q₁, q₂)} ∧
        (segment ℝ A₀ A₁ ∪ segment ℝ A₁ A₂ ∪ segment ℝ A₂ A₀) =
          {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ polyEdgeSet2D [q₀, q₁, q₂]} := by
    intro A₀ A₁ A₂ hA₀_1 hA₁_1 hA₂_1 hNC_star q₀ q₁ q₂ hq₀ hq₁ hq₂

    have hA10 : A₁ ≠ A₀ := by
      intro h; apply hNC_star; rw [h]
      have hset : ({A₀, A₀, A₂} : Set R3) = {A₀, A₂} := by ext; simp
      rw [hset]; exact collinear_pair ℝ _ _

    have hDet_q : det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 := by
      intro hDet
      apply hNC_star
      rw [collinear_iff_of_mem (Set.mem_insert A₀ {A₁, A₂})]
      refine ⟨A₁ - A₀, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx_eq | hx_eq | hx_eq
      · rw [hx_eq]; exact ⟨0, by simp⟩
      · rw [hx_eq]; exact ⟨1, by simp⟩
      · rw [hx_eq]
        have hv1_coord : A₁ 0 - A₀ 0 ≠ 0 ∨ A₁ 2 - A₀ 2 ≠ 0 := by
          by_contra hboth
          rw [not_or, not_not, not_not] at hboth
          apply hA10
          ext i
          fin_cases i
          · change A₁ 0 = A₀ 0; linarith [hboth.1]
          · change A₁ 1 = A₀ 1; linarith
          · change A₁ 2 = A₀ 2; linarith [hboth.2]
        have hDet_raw : (A₁ 0 - A₀ 0) * (A₂ 2 - A₀ 2) - (A₁ 2 - A₀ 2) * (A₂ 0 - A₀ 0) = 0 := by
          rw [hq₀, hq₁, hq₂] at hDet
          dsimp only [det2D] at hDet
          simp only [Prod.fst_sub, Prod.snd_sub] at hDet
          linarith
        by_cases hx0 : A₁ 0 - A₀ 0 ≠ 0
        · refine ⟨(A₂ 0 - A₀ 0) / (A₁ 0 - A₀ 0), ?_⟩
          ext i
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          fin_cases i
          · change A₂ 0 = (A₂ 0 - A₀ 0) / (A₁ 0 - A₀ 0) * (A₁ 0 - A₀ 0) + A₀ 0
            rw [div_mul_cancel₀ _ hx0]; ring
          · change A₂ 1 = (A₂ 0 - A₀ 0) / (A₁ 0 - A₀ 0) * (A₁ 1 - A₀ 1) + A₀ 1
            rw [hA₀_1, hA₁_1, hA₂_1]; ring
          · change A₂ 2 = (A₂ 0 - A₀ 0) / (A₁ 0 - A₀ 0) * (A₁ 2 - A₀ 2) + A₀ 2
            have hmul : (A₂ 0 - A₀ 0) * (A₁ 2 - A₀ 2) = (A₂ 2 - A₀ 2) * (A₁ 0 - A₀ 0) := by linarith
            calc A₂ 2 = ((A₂ 2 - A₀ 2) * (A₁ 0 - A₀ 0)) / (A₁ 0 - A₀ 0) + A₀ 2 := by
                  rw [mul_div_cancel_right₀ _ hx0]; ring
              _ = ((A₂ 0 - A₀ 0) * (A₁ 2 - A₀ 2)) / (A₁ 0 - A₀ 0) + A₀ 2 := by rw [hmul]
              _ = (A₂ 0 - A₀ 0) / (A₁ 0 - A₀ 0) * (A₁ 2 - A₀ 2) + A₀ 2 := by ring
        · rw [not_not] at hx0
          have hx2 : A₁ 2 - A₀ 2 ≠ 0 := hv1_coord.resolve_left (not_not.mpr hx0)
          rw [hx0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hDet_raw
          have hp20 : A₂ 0 - A₀ 0 = 0 := hDet_raw.resolve_left hx2
          refine ⟨(A₂ 2 - A₀ 2) / (A₁ 2 - A₀ 2), ?_⟩
          ext i
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          fin_cases i
          · change A₂ 0 = (A₂ 2 - A₀ 2) / (A₁ 2 - A₀ 2) * (A₁ 0 - A₀ 0) + A₀ 0
            rw [hx0]; linarith
          · change A₂ 1 = (A₂ 2 - A₀ 2) / (A₁ 2 - A₀ 2) * (A₁ 1 - A₀ 1) + A₀ 1
            rw [hA₀_1, hA₁_1, hA₂_1]; ring
          · change A₂ 2 = (A₂ 2 - A₀ 2) / (A₁ 2 - A₀ 2) * (A₁ 2 - A₀ 2) + A₀ 2
            rw [div_mul_cancel₀ _ hx2]; ring

    have hCorner2D : ∀ (X Y Z : ℝ × ℝ), det2D (X - Y) (Z - Y) ≠ 0 →
        X ≠ Y ∧ segment ℝ X Y ∩ segment ℝ Y Z ⊆ {Y} := by
      intro X Y Z hD
      refine ⟨?_, ?_⟩
      · intro hXY
        apply hD
        rw [hXY, sub_self]
        simp [det2D]
      · rintro p ⟨hp1, hp2⟩
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨a, _, ha_eq⟩
        rcases hp2 with ⟨b, _, hb_eq⟩
        have hcomb : (1 - a) • X + a • Y = (1 - b) • Y + b • Z := ha_eq.trans hb_eq.symm
        have hc1 : (1 - a) * X.1 + a * Y.1 = (1 - b) * Y.1 + b * Z.1 :=
          congrArg Prod.fst hcomb
        have hc2 : (1 - a) * X.2 + a * Y.2 = (1 - b) * Y.2 + b * Z.2 :=
          congrArg Prod.snd hcomb
        have hmul0 : (1 - a) * det2D (X - Y) (Z - Y) = 0 := by
          calc (1 - a) * det2D (X - Y) (Z - Y)
              = ((1 - a) * X.1 + a * Y.1 - Y.1) * (Z.2 - Y.2) -
                  ((1 - a) * X.2 + a * Y.2 - Y.2) * (Z.1 - Y.1) := by
                dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
            _ = ((1 - b) * Y.1 + b * Z.1 - Y.1) * (Z.2 - Y.2) -
                  ((1 - b) * Y.2 + b * Z.2 - Y.2) * (Z.1 - Y.1) := by rw [hc1, hc2]
            _ = 0 := by ring
        have ha1 : a = 1 := by
          rcases mul_eq_zero.mp hmul0 with h1a | hDz
          · linarith
          · exact absurd hDz hD
        rw [Set.mem_singleton_iff, ← ha_eq, ha1]
        simp

    have hD_012 : det2D (q₀ - q₁) (q₂ - q₁) ≠ 0 := by
      have heq : det2D (q₀ - q₁) (q₂ - q₁) = -det2D (q₁ - q₀) (q₂ - q₀) := by
        dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq, neg_ne_zero]; exact hDet_q
    have hD_120 : det2D (q₁ - q₂) (q₀ - q₂) ≠ 0 := by
      have heq : det2D (q₁ - q₂) (q₀ - q₂) = -det2D (q₁ - q₀) (q₂ - q₀) := by
        dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq, neg_ne_zero]; exact hDet_q
    have hD_201 : det2D (q₂ - q₀) (q₁ - q₀) ≠ 0 := by
      have heq : det2D (q₂ - q₀) (q₁ - q₀) = -det2D (q₁ - q₀) (q₂ - q₀) := by
        dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq, neg_ne_zero]; exact hDet_q

    have hSimp_q : IsSimplePoly2D [q₀, q₁, q₂] := by
      refine ⟨by simp, ?_, ?_, ?_⟩
      · rintro ⟨i, hi⟩
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using (hCorner2D q₀ q₁ q₂ hD_012).1
        · simpa using (hCorner2D q₁ q₂ q₀ hD_120).1
        · simpa using (hCorner2D q₂ q₀ q₁ hD_201).1
      · rintro ⟨i, hi⟩
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using (hCorner2D q₀ q₁ q₂ hD_012).2
        · simpa using (hCorner2D q₁ q₂ q₀ hD_120).2
        · simpa using (hCorner2D q₂ q₀ q₁ hD_201).2
      · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij hij1 hji1
        simp only [List.length_cons, List.length_nil] at hi hj hij hij1 hji1
        interval_cases i <;> interval_cases j <;> omega

    have hPolyEdge_eq : polyEdgeSet2D [q₀, q₁, q₂] = triEdges2D (q₀, q₁, q₂) := by
      ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion, triEdges2D, Set.mem_union]
      constructor
      · rintro ⟨⟨i, hi⟩, hp⟩
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · exact Or.inl (Or.inl (by simpa using hp))
        · exact Or.inl (Or.inr (by simpa using hp))
        · exact Or.inr (by simpa using hp)
      · rintro ((h01 | h12) | h20)
        · exact ⟨⟨0, by simp⟩, by simpa using h01⟩
        · exact ⟨⟨1, by simp⟩, by simpa using h12⟩
        · exact ⟨⟨2, by simp⟩, by simpa using h20⟩

    let iotaLin : (ℝ × ℝ) →ₗ[ℝ] R3 := {
      toFun := fun w => BraidClosure.mkR3 (w.1 / 8) 0 (w.2 / 8)
      map_add' := fun x y => by
        ext k; fin_cases k <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun r x => by
        ext k; fin_cases k <;> simp [BraidClosure.mkR3] <;> ring
    }
    let iotaAff : (ℝ × ℝ) →ᵃ[ℝ] R3 := {
      toFun := fun p => BraidClosure.mkR3 (2 + p.1 / 8) 0 (p.2 / 8)
      linear := iotaLin
      map_vadd' := fun p w => by
        ext k; fin_cases k <;> simp [iotaLin, BraidClosure.mkR3, vadd_eq_add] <;> ring
    }

    have hIota_img_iff : ∀ (S : Set (ℝ × ℝ)) (u : R3),
        u ∈ iotaAff '' S ↔ u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ S := by
      intro S u
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hi0 : (iotaAff p) 0 = 2 + p.1 / 8 := rfl
        have hi1 : (iotaAff p) 1 = 0 := rfl
        have hi2 : (iotaAff p) 2 = p.2 / 8 := rfl
        rw [hi0, hi1, hi2]
        refine ⟨rfl, ?_⟩
        have hpair : (8 * (2 + p.1 / 8 - 2), 8 * (p.2 / 8)) = p := by
          ext <;> dsimp <;> ring
        rwa [hpair]
      · rintro ⟨hu1, hmem⟩
        refine ⟨(8 * (u 0 - 2), 8 * u 2), hmem, ?_⟩
        ext k
        fin_cases k
        · change 2 + (8 * (u 0 - 2)) / 8 = u 0; ring
        · change (0 : ℝ) = u 1; exact hu1.symm
        · change (8 * u 2) / 8 = u 2; ring

    have hIota_q0 : iotaAff q₀ = A₀ := by
      rw [hq₀]; ext k; fin_cases k
      · change 2 + (8 * (A₀ 0 - 2)) / 8 = A₀ 0; ring
      · change (0 : ℝ) = A₀ 1; exact hA₀_1.symm
      · change (8 * A₀ 2) / 8 = A₀ 2; ring
    have hIota_q1 : iotaAff q₁ = A₁ := by
      rw [hq₁]; ext k; fin_cases k
      · change 2 + (8 * (A₁ 0 - 2)) / 8 = A₁ 0; ring
      · change (0 : ℝ) = A₁ 1; exact hA₁_1.symm
      · change (8 * A₁ 2) / 8 = A₁ 2; ring
    have hIota_q2 : iotaAff q₂ = A₂ := by
      rw [hq₂]; ext k; fin_cases k
      · change 2 + (8 * (A₂ 0 - 2)) / 8 = A₂ 0; ring
      · change (0 : ℝ) = A₂ 1; exact hA₂_1.symm
      · change (8 * A₂ 2) / 8 = A₂ 2; ring

    have hTriSet_eq : annTriSet (A₀, A₁, A₂) = iotaAff '' triHull2D (q₀, q₁, q₂) := by
      unfold annTriSet triHull2D
      rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
        hIota_q0, hIota_q1, hIota_q2]

    have hSeg_iota : ∀ X Y : ℝ × ℝ, segment ℝ (iotaAff X) (iotaAff Y) = iotaAff '' segment ℝ X Y := by
      intro X Y
      rw [← convexHull_pair, ← convexHull_pair, AffineMap.image_convexHull,
        Set.image_insert_eq, Set.image_singleton]

    have hE3D_eq :
        (segment ℝ A₀ A₁ ∪ segment ℝ A₁ A₂ ∪ segment ℝ A₂ A₀) =
          iotaAff '' triEdges2D (q₀, q₁, q₂) := by
      unfold triEdges2D
      rw [Set.image_union, Set.image_union, ← hSeg_iota, ← hSeg_iota, ← hSeg_iota,
        hIota_q0, hIota_q1, hIota_q2]

    have hE3D_set :
        (segment ℝ A₀ A₁ ∪ segment ℝ A₁ A₂ ∪ segment ℝ A₂ A₀) =
          {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ polyEdgeSet2D [q₀, q₁, q₂]} := by
      rw [hPolyEdge_eq, hE3D_eq]
      ext u
      exact hIota_img_iff _ u

    have hPFrame_iff : ∀ u : R3,
        u ∈ planarFrame 0 0 (1 / 2) ↔ u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ closedSquare2 4 := by
      intro u
      simp only [planarFrame, closedSquare2, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hmax, hu1⟩
        have h0 : |u 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hmax
        have h2 : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hmax
        refine ⟨hu1, ?_, ?_⟩
        · rw [abs_mul, abs_of_pos (by norm_num)]; linarith
        · rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      · rintro ⟨hu1, hs0, hs2⟩
        rw [abs_mul, abs_of_pos (by norm_num)] at hs0 hs2
        refine ⟨le_trans (abs_nonneg _) (le_max_left _ _), max_le (by linarith) (by linarith), hu1⟩

    have hCarr_eq :
        planarFrame 0 0 (1 / 2) \
            (annTriSet (A₀, A₁, A₂) \ (segment ℝ A₀ A₁ ∪ segment ℝ A₁ A₂ ∪ segment ℝ A₂ A₀)) =
          {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ closedSquare2 4 \ triInt2D (q₀, q₁, q₂)} := by
      rw [hTriSet_eq, hE3D_eq]
      ext u
      rw [Set.mem_sdiff, Set.mem_sdiff, hPFrame_iff u, hIota_img_iff _ u, hIota_img_iff _ u]
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, triInt2D]
      constructor
      · rintro ⟨⟨hu1, hsq⟩, hnot⟩
        exact ⟨hu1, hsq, fun ⟨hh, hnE⟩ => hnot ⟨⟨hu1, hh⟩, fun ⟨_, hE⟩ => hnE hE⟩⟩
      · rintro ⟨hu1, hsq, hnot⟩
        exact ⟨⟨hu1, hsq⟩, fun ⟨⟨_, hh⟩, hnE⟩ => hnot ⟨hh, fun hE => hnE ⟨hu1, hE⟩⟩⟩

    exact ⟨hDet_q, hSimp_q, hCarr_eq, hE3D_set⟩

  
  obtain ⟨S₁, A₀, A₁, A₂, hOri₁, hCarr₁, hBdry₁, hChi₁, ht_star, hVerts⟩ := hStep1
  obtain ⟨hA₀_1, hA₀_0, hA₀_2, hA₀_nb⟩ := hVerts A₀ (by simp)
  obtain ⟨hA₁_1, hA₁_0, hA₁_2, hA₁_nb⟩ := hVerts A₁ (by simp)
  obtain ⟨hA₂_1, hA₂_0, hA₂_2, hA₂_nb⟩ := hVerts A₂ (by simp)

  obtain ⟨T_punc, hOri_p, hChi_p, hCarr_p, hBdry_p⟩ :=
    hStep2 S₁ A₀ A₁ A₂ hOri₁ ht_star hA₀_nb hA₁_nb hA₂_nb

  have hNC_star : ¬ Collinear ℝ ({A₀, A₁, A₂} : Set R3) := hOri₁.2.2.1 (A₀, A₁, A₂) ht_star
  obtain ⟨hDet_q, hSimp_q, hCarr_eq, hEdge_eq⟩ :=
    hStep3 A₀ A₁ A₂ hA₀_1 hA₁_1 hA₂_1 hNC_star
      (8 * (A₀ 0 - 2), 8 * A₀ 2) (8 * (A₁ 0 - 2), 8 * A₁ 2) (8 * (A₂ 0 - 2), 8 * A₂ 2)
      rfl rfl rfl

  refine ⟨T_punc,
    (8 * (A₀ 0 - 2), 8 * A₀ 2),
    (8 * (A₁ 0 - 2), 8 * A₁ 2),
    (8 * (A₂ 0 - 2), 8 * A₂ 2),
    hOri_p,
    by rw [hChi_p, hChi₁],
    hSimp_q,
    hDet_q,
    ?_,
    by rw [hCarr_p, hCarr₁, hCarr_eq],
    by rw [hBdry_p, hBdry₁, hEdge_eq]⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · dsimp only; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    · dsimp only; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  · refine ⟨?_, ?_⟩
    · dsimp only; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    · dsimp only; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  · refine ⟨?_, ?_⟩
    · dsimp only; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    · dsimp only; rw [abs_mul, abs_of_pos (by norm_num)]; linarith


theorem csus_dr_cube_cap_tent_pa_bij : csus_dr_IsPASurfBij
      {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1}
      {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0}
      (planarFrame 0 0 (1 / 2))
      (planarFrameBdry 0 (1 / 2)) :=
by
  classical
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hExtR3 : ∀ x y : R3, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInnerMk : ∀ (a b c : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
    intro a b c y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  let X_cap : Set R3 := {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1}
  let B_cap : Set R3 := {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0}
  have hMemXcap : ∀ x : R3, x ∈ X_cap ↔
      |x 0| ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 ∧ (|x 0| = 1 ∨ x 1 = 1 ∨ |x 2| = 1) := by
    intro x
    constructor
    · rintro ⟨⟨hcl, hnot_op⟩, hx1_lo⟩
      have h0 : |x 0| ≤ 1 := hcl 0
      have h1 : |x 1| ≤ 1 := hcl 1
      have h2 : |x 2| ≤ 1 := hcl 2
      have hx1_abs : |x 1| = x 1 := abs_of_nonneg hx1_lo
      have hx1_hi : x 1 ≤ 1 := by linarith
      refine ⟨h0, hx1_lo, hx1_hi, h2, ?_⟩
      by_contra hnone
      push_neg at hnone
      rcases hnone with ⟨hne0, hne1, hne2⟩
      apply hnot_op
      intro i
      fin_cases i
      · exact lt_of_le_of_ne h0 hne0
      · change |x 1| < 1
        rw [hx1_abs]
        exact lt_of_le_of_ne hx1_hi hne1
      · exact lt_of_le_of_ne h2 hne2
    · rintro ⟨h0, hx1_lo, hx1_hi, h2, hface⟩
      have hx1_abs : |x 1| = x 1 := abs_of_nonneg hx1_lo
      refine ⟨⟨?_, ?_⟩, hx1_lo⟩
      · intro i
        fin_cases i
        · exact h0
        · change |x 1| ≤ 1
          linarith
        · exact h2
      · intro hop
        have hop0 : |x 0| < 1 := hop 0
        have hop1 : |x 1| < 1 := hop 1
        have hop2 : |x 2| < 1 := hop 2
        rcases hface with hf0 | hf1 | hf2 <;> linarith
  let tentPhi : ℝ → ℝ → ℝ := fun t x₁ =>
    (1 / 4 : ℝ) * t + (1 / 4 : ℝ) * max 0 (t - x₁) - (1 / 4 : ℝ) * max 0 (-t - x₁)
  let tentPhiInv : ℝ → ℝ → ℝ := fun w x₁ =>
    if |w| ≤ x₁ / 4 then 4 * w
    else if x₁ / 4 < w then 2 * w + x₁ / 2
    else 2 * w - x₁ / 2
  have hPhiFwd : ∀ t x₁ : ℝ, 0 ≤ x₁ → x₁ ≤ 1 → |t| ≤ 1 →
      |tentPhi t x₁| ≤ 1 / 2 - x₁ / 4 ∧
      tentPhiInv (tentPhi t x₁) x₁ = t ∧
      (|t| = 1 → |tentPhi t x₁| = 1 / 2 - x₁ / 4) := by
    intro t x₁ hx₁_lo hx₁_hi ht_abs
    rcases abs_le.mp ht_abs with ⟨ht_lo, ht_hi⟩
    rcases le_or_gt (|t|) x₁ with hmid | hout
    · rcases abs_le.mp hmid with ⟨htm_lo, htm_hi⟩
      have hphi_eq : tentPhi t x₁ = t / 4 := by
        dsimp only [tentPhi]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      have hw_abs : |t / 4| ≤ x₁ / 4 := by
        rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
        linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [hphi_eq]; linarith
      · rw [hphi_eq]
        dsimp only [tentPhiInv]
        rw [if_pos hw_abs]
        ring
      · intro ht1
        have hx₁_one : x₁ = 1 := by linarith
        rw [hphi_eq, abs_div, ht1, hx₁_one]
        norm_num
    · rcases lt_abs.mp hout with hpos | hneg
      · have hphi_eq : tentPhi t x₁ = t / 2 - x₁ / 4 := by
          dsimp only [tentPhi]
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        have hw_gt : x₁ / 4 < t / 2 - x₁ / 4 := by linarith
        have hw_nn : 0 ≤ t / 2 - x₁ / 4 := by linarith
        have hw_abs_eq : |t / 2 - x₁ / 4| = t / 2 - x₁ / 4 := abs_of_nonneg hw_nn
        have hnot_mid : ¬ (|t / 2 - x₁ / 4| ≤ x₁ / 4) := by linarith
        refine ⟨?_, ?_, ?_⟩
        · rw [hphi_eq, hw_abs_eq]; linarith
        · rw [hphi_eq]
          dsimp only [tentPhiInv]
          rw [if_neg hnot_mid, if_pos hw_gt]
          ring
        · intro ht1
          have ht_pos : 0 ≤ t := by linarith
          have ht_one : t = 1 := by linarith [abs_of_nonneg ht_pos]
          rw [hphi_eq, hw_abs_eq, ht_one]
      · have ht_lt : t < -x₁ := by linarith
        have hphi_eq : tentPhi t x₁ = t / 2 + x₁ / 4 := by
          dsimp only [tentPhi]
          rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        have hw_lt : t / 2 + x₁ / 4 < -(x₁ / 4) := by linarith
        have hw_np : t / 2 + x₁ / 4 ≤ 0 := by linarith
        have hw_abs_eq : |t / 2 + x₁ / 4| = -(t / 2 + x₁ / 4) := abs_of_nonpos hw_np
        have hnot_mid : ¬ (|t / 2 + x₁ / 4| ≤ x₁ / 4) := by linarith
        have hnot_pos : ¬ (x₁ / 4 < t / 2 + x₁ / 4) := by linarith
        refine ⟨?_, ?_, ?_⟩
        · rw [hphi_eq, hw_abs_eq]; linarith
        · rw [hphi_eq]
          dsimp only [tentPhiInv]
          rw [if_neg hnot_mid, if_neg hnot_pos]
          ring
        · intro ht1
          have ht_np : t ≤ 0 := by linarith
          have ht_neg_one : t = -1 := by linarith [abs_of_nonpos ht_np]
          rw [hphi_eq, hw_abs_eq, ht_neg_one]
          ring
  have hPhiBwd : ∀ w x₁ : ℝ, 0 ≤ x₁ → x₁ ≤ 1 → |w| ≤ 1 / 2 - x₁ / 4 →
      |tentPhiInv w x₁| ≤ 1 ∧
      tentPhi (tentPhiInv w x₁) x₁ = w ∧
      (|w| = 1 / 2 - x₁ / 4 → x₁ < 1 → |tentPhiInv w x₁| = 1) := by
    intro w x₁ hx₁_lo hx₁_hi hw_abs
    rcases abs_le.mp hw_abs with ⟨hw_lo, hw_hi⟩
    by_cases hmid : |w| ≤ x₁ / 4
    · rcases abs_le.mp hmid with ⟨hwm_lo, hwm_hi⟩
      have hinv_eq : tentPhiInv w x₁ = 4 * w := by
        dsimp only [tentPhiInv]
        rw [if_pos hmid]
      refine ⟨?_, ?_, ?_⟩
      · rw [hinv_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hinv_eq]
        dsimp only [tentPhi]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · intro hw_bdry hx₁_lt
        exfalso
        linarith
    · by_cases hpos : x₁ / 4 < w
      · have hinv_eq : tentPhiInv w x₁ = 2 * w + x₁ / 2 := by
          dsimp only [tentPhiInv]
          rw [if_neg hmid, if_pos hpos]
        refine ⟨?_, ?_, ?_⟩
        · rw [hinv_eq]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [hinv_eq]
          dsimp only [tentPhi]
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        · intro hw_bdry _
          have hw_nn : 0 ≤ w := by linarith
          have hw_val : w = 1 / 2 - x₁ / 4 := by linarith [abs_of_nonneg hw_nn]
          rw [hinv_eq, hw_val, show 2 * (1 / 2 - x₁ / 4) + x₁ / 2 = (1 : ℝ) by ring]
          norm_num
      · have hw_lt : w < -(x₁ / 4) := by
          by_contra hge
          exact hmid (abs_le.mpr ⟨by linarith, by linarith⟩)
        have hinv_eq : tentPhiInv w x₁ = 2 * w - x₁ / 2 := by
          dsimp only [tentPhiInv]
          rw [if_neg hmid, if_neg hpos]
        refine ⟨?_, ?_, ?_⟩
        · rw [hinv_eq]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [hinv_eq]
          dsimp only [tentPhi]
          rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        · intro hw_bdry _
          have hw_np : w ≤ 0 := by linarith
          have hw_val : w = -(1 / 2 - x₁ / 4) := by linarith [abs_of_nonpos hw_np]
          rw [hinv_eq, hw_val, show 2 * -(1 / 2 - x₁ / 4) - x₁ / 2 = (-1 : ℝ) by ring]
          norm_num
  let psiCap : R3 → R3 := fun x =>
    BraidClosure.mkR3 (2 + tentPhi (x 0) (x 1)) 0 (tentPhi (x 2) (x 1))
  let psiCapInv : R3 → R3 := fun u =>
    let w₀ : ℝ := u 0 - 2
    let w₂ : ℝ := u 2
    let r : ℝ := max (|w₀|) (|w₂|)
    if r ≤ 1 / 4 then
      BraidClosure.mkR3 (4 * w₀) 1 (4 * w₂)
    else
      BraidClosure.mkR3 (tentPhiInv w₀ (2 - 4 * r)) (2 - 4 * r) (tentPhiInv w₂ (2 - 4 * r))
  have hCapFwd : ∀ x ∈ X_cap,
      psiCap x ∈ planarFrame 0 0 (1 / 2) ∧
      psiCapInv (psiCap x) = x ∧
      (x ∈ B_cap ↔ psiCap x ∈ planarFrameBdry 0 (1 / 2)) := by
    intro x hx
    obtain ⟨hx0, hx1_lo, hx1_hi, hx2, hface⟩ := (hMemXcap x).mp hx
    obtain ⟨hb0, hinv0, hsat0⟩ := hPhiFwd (x 0) (x 1) hx1_lo hx1_hi hx0
    obtain ⟨hb2, hinv2, hsat2⟩ := hPhiFwd (x 2) (x 1) hx1_lo hx1_hi hx2
    have hp0 : (psiCap x) 0 - 2 = tentPhi (x 0) (x 1) := by
      dsimp only [psiCap]; rw [hMk0]; ring
    have hp1 : (psiCap x) 1 = 0 := by
      dsimp only [psiCap]; rw [hMk1]
    have hp2 : (psiCap x) 2 = tentPhi (x 2) (x 1) := by
      dsimp only [psiCap]; rw [hMk2]
    let r : ℝ := max (|(psiCap x) 0 - 2|) (|(psiCap x) 2|)
    have hr_nn : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
    have hr_le : r ≤ 1 / 2 - x 1 / 4 := by
      dsimp only [r]
      rw [hp0, hp2]
      exact max_le hb0 hb2
    have hmem_fr : psiCap x ∈ planarFrame 0 0 (1 / 2) :=
      ⟨hr_nn, by linarith, hp1⟩
    rcases lt_or_eq_of_le hx1_hi with hx1_lt | hx1_eq
    · have hface_side : |x 0| = 1 ∨ |x 2| = 1 := by
        rcases hface with hf0 | hf1 | hf2
        · exact Or.inl hf0
        · exfalso; linarith
        · exact Or.inr hf2
      have hr_ge : 1 / 2 - x 1 / 4 ≤ r := by
        dsimp only [r]
        rw [hp0, hp2]
        rcases hface_side with hf0 | hf2
        · rw [← hsat0 hf0]; exact le_max_left _ _
        · rw [← hsat2 hf2]; exact le_max_right _ _
      have hr_eq : r = 1 / 2 - x 1 / 4 := le_antisymm hr_le hr_ge
      have hr_not_le : ¬ (r ≤ 1 / 4) := by linarith
      have h2_4r : 2 - 4 * r = x 1 := by linarith
      refine ⟨hmem_fr, ?_, ?_⟩
      · dsimp only [psiCapInv]
        rw [if_neg hr_not_le, h2_4r, hp0, hp2, hinv0, hinv2]
        exact hExtR3 _ _ (hMk0 _ _ _) (hMk1 _ _ _) (hMk2 _ _ _)
      · constructor
        · intro hxB
          have hx1_0 : x 1 = 0 := hxB.2
          exact ⟨by change r = 1 / 2; linarith, hp1⟩
        · intro hpuB
          have hr_half : r = 1 / 2 := hpuB.1
          exact ⟨hx.1, by linarith⟩
    · have hr_le_quarter : r ≤ 1 / 4 := by linarith
      obtain ⟨hx0_lo, hx0_hi⟩ := abs_le.mp hx0
      obtain ⟨hx2_lo, hx2_hi⟩ := abs_le.mp hx2
      have hw0_top : tentPhi (x 0) (x 1) = x 0 / 4 := by
        dsimp only [tentPhi]
        rw [hx1_eq, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      have hw2_top : tentPhi (x 2) (x 1) = x 2 / 4 := by
        dsimp only [tentPhi]
        rw [hx1_eq, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      refine ⟨hmem_fr, ?_, ?_⟩
      · dsimp only [psiCapInv]
        rw [if_pos hr_le_quarter, hp0, hp2, hw0_top, hw2_top]
        refine hExtR3 _ _ ?_ ?_ ?_
        · rw [hMk0]; ring
        · rw [hMk1, hx1_eq]
        · rw [hMk2]; ring
      · constructor
        · intro hxB
          exfalso
          have hx1_0 : x 1 = 0 := hxB.2
          linarith
        · intro hpuB
          exfalso
          have hr_half : r = 1 / 2 := hpuB.1
          linarith
  have hCapBwd : ∀ u ∈ planarFrame 0 0 (1 / 2),
      psiCapInv u ∈ X_cap ∧
      psiCap (psiCapInv u) = u ∧
      (u ∈ planarFrameBdry 0 (1 / 2) → psiCapInv u ∈ B_cap) := by
    intro u ⟨_, hr_half, hu1⟩
    let w₀ : ℝ := u 0 - 2
    let w₂ : ℝ := u 2
    let r : ℝ := max (|w₀|) (|w₂|)
    have hw0_le_r : |w₀| ≤ r := le_max_left _ _
    have hw2_le_r : |w₂| ≤ r := le_max_right _ _
    by_cases hr_q : r ≤ 1 / 4
    · have hinv_eq : psiCapInv u = BraidClosure.mkR3 (4 * w₀) 1 (4 * w₂) := by
        dsimp only [psiCapInv]
        rw [if_pos hr_q]
      rcases abs_le.mp (le_trans hw0_le_r hr_q) with ⟨hw0_lo, hw0_hi⟩
      rcases abs_le.mp (le_trans hw2_le_r hr_q) with ⟨hw2_lo, hw2_hi⟩
      have hmem_X : psiCapInv u ∈ X_cap := by
        rw [hinv_eq, hMemXcap, hMk0, hMk1, hMk2]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num, by norm_num,
          abs_le.mpr ⟨by linarith, by linarith⟩, Or.inr (Or.inl rfl)⟩
      have hphi0 : tentPhi (4 * w₀) 1 = w₀ := by
        dsimp only [tentPhi]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      have hphi2 : tentPhi (4 * w₂) 1 = w₂ := by
        dsimp only [tentPhi]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      refine ⟨hmem_X, ?_, ?_⟩
      · rw [hinv_eq]
        dsimp only [psiCap]
        rw [hMk0, hMk1, hMk2, hphi0, hphi2]
        refine hExtR3 _ _ ?_ ?_ ?_
        · rw [hMk0]; dsimp only [w₀]; ring
        · rw [hMk1, hu1]
        · rw [hMk2]
      · intro huB
        exfalso
        have hr_eq_half : r = 1 / 2 := huB.1
        linarith
    · let x₁ : ℝ := 2 - 4 * r
      have hr_gt : 1 / 4 < r := not_le.mp hr_q
      have hr_le_half : r ≤ 1 / 2 := hr_half
      have hx₁_lo : 0 ≤ x₁ := by dsimp only [x₁]; linarith
      have hx₁_lt : x₁ < 1 := by dsimp only [x₁]; linarith
      have hx₁_hi : x₁ ≤ 1 := le_of_lt hx₁_lt
      have hr_form : 1 / 2 - x₁ / 4 = r := by dsimp only [x₁]; ring
      have hinv_eq : psiCapInv u =
          BraidClosure.mkR3 (tentPhiInv w₀ x₁) x₁ (tentPhiInv w₂ x₁) := by
        dsimp only [psiCapInv]
        rw [if_neg hr_q]
      obtain ⟨ht0_le, ht0_inv, ht0_sat⟩ :=
        hPhiBwd w₀ x₁ hx₁_lo hx₁_hi (by linarith)
      obtain ⟨ht2_le, ht2_inv, ht2_sat⟩ :=
        hPhiBwd w₂ x₁ hx₁_lo hx₁_hi (by linarith)
      have hface_inv : |tentPhiInv w₀ x₁| = 1 ∨ |tentPhiInv w₂ x₁| = 1 := by
        rcases le_total (|w₀|) (|w₂|) with hle | hge
        · have hr_w2 : r = |w₂| := max_eq_right hle
          exact Or.inr (ht2_sat (by linarith) hx₁_lt)
        · have hr_w0 : r = |w₀| := max_eq_left hge
          exact Or.inl (ht0_sat (by linarith) hx₁_lt)
      have hmem_X : psiCapInv u ∈ X_cap := by
        rw [hinv_eq, hMemXcap, hMk0, hMk1, hMk2]
        exact ⟨ht0_le, hx₁_lo, hx₁_hi, ht2_le,
          hface_inv.elim Or.inl (fun h2 => Or.inr (Or.inr h2))⟩
      refine ⟨hmem_X, ?_, ?_⟩
      · rw [hinv_eq]
        dsimp only [psiCap]
        rw [hMk0, hMk1, hMk2, ht0_inv, ht2_inv]
        refine hExtR3 _ _ ?_ ?_ ?_
        · rw [hMk0]; dsimp only [w₀]; ring
        · rw [hMk1, hu1]
        · rw [hMk2]
      · intro huB
        have hr_eq_half : r = 1 / 2 := huB.1
        refine ⟨hmem_X.1, ?_⟩
        rw [hinv_eq, hMk1]
        dsimp only [x₁]
        linarith
  have hInj : Set.InjOn psiCap X_cap := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = psiCapInv (psiCap x₁) := (hCapFwd x₁ hx₁).2.1.symm
      _ = psiCapInv (psiCap x₂) := by rw [hEq]
      _ = x₂ := (hCapFwd x₂ hx₂).2.1
  have hImgX : psiCap '' X_cap = planarFrame 0 0 (1 / 2) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hCapFwd x hx).1
    · intro u hu
      exact ⟨psiCapInv u, (hCapBwd u hu).1, (hCapBwd u hu).2.1⟩
  have hImgB : psiCap '' B_cap = planarFrameBdry 0 (1 / 2) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hxX : x ∈ X_cap := ⟨hx.1, le_of_eq hx.2.symm⟩
      exact (hCapFwd x hxX).2.2.mp hx
    · intro u hu
      have hu_fr : u ∈ planarFrame 0 0 (1 / 2) := by
        refine ⟨?_, le_of_eq hu.1, hu.2⟩
        rw [hu.1]; norm_num
      exact ⟨psiCapInv u, (hCapBwd u hu_fr).2.2 hu, (hCapBwd u hu_fr).2.1⟩
  let planesCap : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 (-1) 0, 0),
     (BraidClosure.mkR3 (-1) (-1) 0, 0),
     (BraidClosure.mkR3 0 (-1) 1, 0),
     (BraidClosure.mkR3 0 (-1) (-1), 0)]
  have hMaxElim : ∀ (C : Set R3) (L : R3 → ℝ),
      ((∀ y ∈ C, L y ≤ 0) ∨ (∀ y ∈ C, 0 ≤ L y)) →
      ∃ s : ℝ, ∀ y ∈ C, max 0 (L y) = s * L y := by
    intro C L h
    rcases h with hLe | hGe
    · exact ⟨0, fun y hy => by rw [max_eq_left (hLe y hy), zero_mul]⟩
    · exact ⟨1, fun y hy => by rw [max_eq_right (hGe y hy), one_mul]⟩
  let tentLin : ℝ → ℝ → ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun a₀ b₀ a₂ b₂ =>
    { toFun := fun y => BraidClosure.mkR3 (a₀ * y 0 + b₀ * y 1) 0 (a₂ * y 2 + b₂ * y 1)
      map_add' := fun x y => by
        refine hExtR3 _ _ ?_ ?_ ?_
        · simp only [hMk0, PiLp.add_apply]; ring
        · simp only [hMk1, PiLp.add_apply]; ring
        · simp only [hMk2, PiLp.add_apply]; ring
      map_smul' := fun r x => by
        refine hExtR3 _ _ ?_ ?_ ?_
        · simp only [hMk0, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [hMk1, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [hMk2, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let tentAff : ℝ → ℝ → ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun a₀ b₀ a₂ b₂ =>
    (tentLin a₀ b₀ a₂ b₂).toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 2 0 0)
  have hAff : ∀ C : Set R3, C ⊆ X_cap → Convex ℝ C →
      (∀ p ∈ planesCap, (∀ y ∈ C, inner ℝ p.1 y ≤ p.2) ∨ (∀ y ∈ C, p.2 ≤ inner ℝ p.1 y)) →
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn psiCap A C := by
    intro C _ _ hSign
    have hP1 := hSign (BraidClosure.mkR3 1 (-1) 0, 0) (by simp [planesCap])
    have hP2 := hSign (BraidClosure.mkR3 (-1) (-1) 0, 0) (by simp [planesCap])
    have hP3 := hSign (BraidClosure.mkR3 0 (-1) 1, 0) (by simp [planesCap])
    have hP4 := hSign (BraidClosure.mkR3 0 (-1) (-1), 0) (by simp [planesCap])
    have hL1 : (∀ y ∈ C, y 0 - y 1 ≤ 0) ∨ (∀ y ∈ C, 0 ≤ y 0 - y 1) := by
      rcases hP1 with hLe | hGe
      · left; intro y hy; have h := hLe y hy; rw [hInnerMk] at h; linarith
      · right; intro y hy; have h := hGe y hy; rw [hInnerMk] at h; linarith
    have hL2 : (∀ y ∈ C, -y 0 - y 1 ≤ 0) ∨ (∀ y ∈ C, 0 ≤ -y 0 - y 1) := by
      rcases hP2 with hLe | hGe
      · left; intro y hy; have h := hLe y hy; rw [hInnerMk] at h; linarith
      · right; intro y hy; have h := hGe y hy; rw [hInnerMk] at h; linarith
    have hL3 : (∀ y ∈ C, y 2 - y 1 ≤ 0) ∨ (∀ y ∈ C, 0 ≤ y 2 - y 1) := by
      rcases hP3 with hLe | hGe
      · left; intro y hy; have h := hLe y hy; rw [hInnerMk] at h; linarith
      · right; intro y hy; have h := hGe y hy; rw [hInnerMk] at h; linarith
    have hL4 : (∀ y ∈ C, -y 2 - y 1 ≤ 0) ∨ (∀ y ∈ C, 0 ≤ -y 2 - y 1) := by
      rcases hP4 with hLe | hGe
      · left; intro y hy; have h := hLe y hy; rw [hInnerMk] at h; linarith
      · right; intro y hy; have h := hGe y hy; rw [hInnerMk] at h; linarith
    obtain ⟨s₁, hs₁⟩ := hMaxElim C (fun y => y 0 - y 1) hL1
    obtain ⟨s₂, hs₂⟩ := hMaxElim C (fun y => -y 0 - y 1) hL2
    obtain ⟨s₃, hs₃⟩ := hMaxElim C (fun y => y 2 - y 1) hL3
    obtain ⟨s₄, hs₄⟩ := hMaxElim C (fun y => -y 2 - y 1) hL4
    refine ⟨tentAff ((1 + s₁ + s₂) / 4) ((-s₁ + s₂) / 4)
      ((1 + s₃ + s₄) / 4) ((-s₃ + s₄) / 4), ?_⟩
    intro y hy
    have hEval : ∀ a₀ b₀ a₂ b₂ : ℝ,
        tentAff a₀ b₀ a₂ b₂ y =
          tentLin a₀ b₀ a₂ b₂ y + BraidClosure.mkR3 2 0 0 := by
      intro a₀ b₀ a₂ b₂
      dsimp only [tentAff]
      rw [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply]
    rw [hEval]
    refine hExtR3 _ _ ?_ ?_ ?_
    · dsimp only [psiCap, tentPhi, tentLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.add_apply, hMk0, hMk0, hMk0, hs₁ y hy, hs₂ y hy]
      ring
    · dsimp only [psiCap, tentLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.add_apply, hMk1, hMk1, hMk1]
      ring
    · dsimp only [psiCap, tentPhi, tentLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.add_apply, hMk2, hMk2, hMk2, hs₃ y hy, hs₄ y hy]
      ring
  exact ⟨psiCap, planesCap, hInj, hImgX, hImgB, hAff⟩


theorem csus_dr_sq4_homeo_punc_and_disk_pa_bij : (∀ (q₀ q₁ q₂ : ℝ × ℝ) (Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ),
      det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 →
      (∀ q ∈ ([q₀, q₁, q₂] : List (ℝ × ℝ)), |q.1| ≤ 2 ∧ |q.2| ≤ 2) →
      IsPAHomeoSq4 Φ₂ Φ₂_inv →
      Φ₂ '' polyEdgeSet2D [q₀, q₁, q₂] =
        {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2} →
      csus_dr_IsPASurfBij
        {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ closedSquare2 4 \ triInt2D (q₀, q₁, q₂)}
        (planarFrameBdry 0 (1 / 2) ∪
          {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ polyEdgeSet2D [q₀, q₁, q₂]})
        (planarFrame 0 (1 / 4) (1 / 2))
        (planarFrameBdry 0 (1 / 4) ∪ planarFrameBdry 0 (1 / 2))) ∧
    (∀ (P_2D U_2D B_2D : Set (ℝ × ℝ)) (Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ),
      P_2D ⊆ closedSquare2 4 →
      U_2D ⊆ P_2D →
      B_2D = P_2D \ U_2D →
      (0, 0) ∈ U_2D →
      IsPreconnected U_2D →
      (4, 0) ∈ closedSquare2 4 \ P_2D →
      IsPreconnected (closedSquare2 4 \ P_2D) →
      IsPAHomeoSq4 Φ₂ Φ₂_inv →
      Φ₂ '' B_2D = {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2} →
      csus_dr_IsPASurfBij
        {u : R3 | u 1 = 0 ∧ (u 0, u 2) ∈ P_2D}
        {u : R3 | u 1 = 0 ∧ (u 0, u 2) ∈ B_2D}
        (planarFrame 0 0 (1 / 2))
        (planarFrameBdry 0 (1 / 2))) :=
by
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hInnerMk : ∀ (a b : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a 0 b) y = a * y 0 + b * y 2 := by
    intro a b y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hSq4Partition :
      ∀ (Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ) (U_in B_mid X_out : Set (ℝ × ℝ)),
        IsPAHomeoSq4 Φ₂ Φ₂_inv →
        closedSquare2 4 = U_in ∪ B_mid ∪ X_out →
        Disjoint U_in B_mid →
        Disjoint B_mid X_out →
        IsPreconnected U_in →
        ((4 : ℝ), (0 : ℝ)) ∈ X_out →
        IsPreconnected X_out →
        Φ₂ '' B_mid = {q : ℝ × ℝ | q ∈ closedSquare2 4 ∧ max (|q.1|) (|q.2|) = 2} →
        Φ₂ '' (U_in ∪ B_mid) = closedSquare2 2 ∧
        Φ₂ '' (B_mid ∪ X_out) =
          {q : ℝ × ℝ | q ∈ closedSquare2 4 ∧ 2 ≤ max (|q.1|) (|q.2|)} := by
    intro Φ₂ Φ₂_inv U_in B_mid X_out hPA hUnion hDisj_UB hDisj_BX hU_pre h40_X hX_pre hImg_B
    have hCont : ContinuousOn Φ₂ (closedSquare2 4) := hPA.1
    have hMaps : Set.MapsTo Φ₂ (closedSquare2 4) (closedSquare2 4) := hPA.2.2.1
    have hMapsInv : Set.MapsTo Φ₂_inv (closedSquare2 4) (closedSquare2 4) := hPA.2.2.2.1
    have hLeft : ∀ p ∈ closedSquare2 4, Φ₂_inv (Φ₂ p) = p := hPA.2.2.2.2.1
    have hRight : ∀ q ∈ closedSquare2 4, Φ₂ (Φ₂_inv q) = q := hPA.2.2.2.2.2.1
    have hBdry4 : ∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Φ₂ p = p :=
      hPA.2.2.2.2.2.2.1
    have hSub_U : U_in ⊆ closedSquare2 4 := fun p hp => by rw [hUnion]; exact Or.inl (Or.inl hp)
    have hSub_B : B_mid ⊆ closedSquare2 4 := fun p hp => by rw [hUnion]; exact Or.inl (Or.inr hp)
    have hSub_X : X_out ⊆ closedSquare2 4 := fun p hp => by rw [hUnion]; exact Or.inr hp
    let U_lt2 : Set (ℝ × ℝ) := {q : ℝ × ℝ | max (|q.1|) (|q.2|) < 2}
    let U_gt2 : Set (ℝ × ℝ) := {q : ℝ × ℝ | 2 < max (|q.1|) (|q.2|)}
    have hCont_max : Continuous (fun q : ℝ × ℝ => max (|q.1|) (|q.2|)) :=
      (continuous_fst.abs).max (continuous_snd.abs)
    have hOpen_lt2 : IsOpen U_lt2 := isOpen_lt hCont_max continuous_const
    have hOpen_gt2 : IsOpen U_gt2 := isOpen_lt continuous_const hCont_max
    have hDisj_2 : Disjoint U_lt2 U_gt2 := by
      rw [Set.disjoint_left]
      intro q h1 h2
      change max (|q.1|) (|q.2|) < 2 at h1
      change 2 < max (|q.1|) (|q.2|) at h2
      linarith
    have hNotEq2_of_not_B :
        ∀ p ∈ closedSquare2 4, p ∉ B_mid → max (|(Φ₂ p).1|) (|(Φ₂ p).2|) ≠ 2 := by
      intro p hp hpB hEq2
      have hmem : Φ₂ p ∈ {q : ℝ × ℝ | q ∈ closedSquare2 4 ∧ max (|q.1|) (|q.2|) = 2} :=
        ⟨hMaps hp, hEq2⟩
      rw [← hImg_B] at hmem
      rcases hmem with ⟨b, hbB, hbEq⟩
      have hpb : p = b := by
        calc p = Φ₂_inv (Φ₂ p) := (hLeft p hp).symm
          _ = Φ₂_inv (Φ₂ b) := by rw [hbEq]
          _ = b := hLeft b (hSub_B hbB)
      exact hpB (hpb ▸ hbB)
    have hImgU_sub : Φ₂ '' U_in ⊆ U_lt2 ∪ U_gt2 := by
      rintro _ ⟨p, hpU, rfl⟩
      have hpB : p ∉ B_mid := Set.disjoint_left.mp hDisj_UB hpU
      rcases lt_or_gt_of_ne (hNotEq2_of_not_B p (hSub_U hpU) hpB) with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    have hImgX_sub : Φ₂ '' X_out ⊆ U_lt2 ∪ U_gt2 := by
      rintro _ ⟨p, hpX, rfl⟩
      have hpB : p ∉ B_mid := Set.disjoint_right.mp hDisj_BX hpX
      rcases lt_or_gt_of_ne (hNotEq2_of_not_B p (hSub_X hpX) hpB) with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    have hPre_ImgX : IsPreconnected (Φ₂ '' X_out) := hX_pre.image Φ₂ (hCont.mono hSub_X)
    have h40_S4 : ((4 : ℝ), (0 : ℝ)) ∈ closedSquare2 4 := by simp [closedSquare2]
    have h40_fix : Φ₂ (4, 0) = (4, 0) := hBdry4 (4, 0) h40_S4 (by norm_num)
    have hImgX_inter_gt2 : (Φ₂ '' X_out ∩ U_gt2).Nonempty := by
      refine ⟨(4, 0), ⟨(4, 0), h40_X, h40_fix⟩, ?_⟩
      change (2 : ℝ) < max (|(4 : ℝ)|) (|(0 : ℝ)|)
      norm_num
    have hImgX_gt2 : Φ₂ '' X_out ⊆ U_gt2 :=
      hPre_ImgX.subset_right_of_subset_union hOpen_lt2 hOpen_gt2 hDisj_2 hImgX_sub hImgX_inter_gt2
    have h00_S4 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 4 := by simp [closedSquare2]
    let p0 := Φ₂_inv (0, 0)
    have hp0_S4 : p0 ∈ closedSquare2 4 := hMapsInv h00_S4
    have hp0_Φ : Φ₂ p0 = (0, 0) := hRight (0, 0) h00_S4
    have hp0_U : p0 ∈ U_in := by
      have hp0_union : p0 ∈ U_in ∪ B_mid ∪ X_out := hUnion ▸ hp0_S4
      rcases hp0_union with (hpU | hpB) | hpX
      · exact hpU
      · exfalso
        have hmem : Φ₂ p0 ∈ Φ₂ '' B_mid := Set.mem_image_of_mem _ hpB
        rw [hImg_B, hp0_Φ] at hmem
        have h2 : max (|(0 : ℝ)|) (|(0 : ℝ)|) = 2 := hmem.2
        norm_num at h2
      · exfalso
        have hmem : Φ₂ p0 ∈ U_gt2 := hImgX_gt2 (Set.mem_image_of_mem _ hpX)
        rw [hp0_Φ] at hmem
        change (2 : ℝ) < max (|(0 : ℝ)|) (|(0 : ℝ)|) at hmem
        norm_num at hmem
    have hPre_ImgU : IsPreconnected (Φ₂ '' U_in) := hU_pre.image Φ₂ (hCont.mono hSub_U)
    have hImgU_inter_lt2 : (Φ₂ '' U_in ∩ U_lt2).Nonempty := by
      refine ⟨(0, 0), ⟨p0, hp0_U, hp0_Φ⟩, ?_⟩
      change max (|(0 : ℝ)|) (|(0 : ℝ)|) < 2
      norm_num
    have hImgU_lt2 : Φ₂ '' U_in ⊆ U_lt2 :=
      hPre_ImgU.subset_left_of_subset_union hOpen_lt2 hOpen_gt2 hDisj_2 hImgU_sub hImgU_inter_lt2
    constructor
    · ext q
      constructor
      · rintro ⟨p, hpU | hpB, rfl⟩
        · have hlt : max (|(Φ₂ p).1|) (|(Φ₂ p).2|) < 2 :=
            hImgU_lt2 (Set.mem_image_of_mem _ hpU)
          exact ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlt),
                 le_of_lt (lt_of_le_of_lt (le_max_right _ _) hlt)⟩
        · have heq : Φ₂ p ∈ {q : ℝ × ℝ | q ∈ closedSquare2 4 ∧ max (|q.1|) (|q.2|) = 2} := by
            rw [← hImg_B]; exact Set.mem_image_of_mem _ hpB
          exact ⟨le_of_le_of_eq (le_max_left _ _) heq.2,
                 le_of_le_of_eq (le_max_right _ _) heq.2⟩
      · intro hq2
        have hq4 : q ∈ closedSquare2 4 := ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
        let p := Φ₂_inv q
        have hp4 : p ∈ closedSquare2 4 := hMapsInv hq4
        have hpq : Φ₂ p = q := hRight q hq4
        have hp_union : p ∈ U_in ∪ B_mid ∪ X_out := hUnion ▸ hp4
        rcases hp_union with hpUB | hpX
        · exact ⟨p, hpUB, hpq⟩
        · exfalso
          have hgt : 2 < max (|(Φ₂ p).1|) (|(Φ₂ p).2|) :=
            hImgX_gt2 (Set.mem_image_of_mem _ hpX)
          rw [hpq] at hgt
          have hle : max (|q.1|) (|q.2|) ≤ 2 := max_le hq2.1 hq2.2
          linarith
    · ext q
      constructor
      · rintro ⟨p, hpB | hpX, rfl⟩
        · have heq : Φ₂ p ∈ {q : ℝ × ℝ | q ∈ closedSquare2 4 ∧ max (|q.1|) (|q.2|) = 2} := by
            rw [← hImg_B]; exact Set.mem_image_of_mem _ hpB
          exact ⟨heq.1, le_of_eq heq.2.symm⟩
        · have hgt : 2 < max (|(Φ₂ p).1|) (|(Φ₂ p).2|) :=
            hImgX_gt2 (Set.mem_image_of_mem _ hpX)
          exact ⟨hMaps (hSub_X hpX), le_of_lt hgt⟩
      · rintro ⟨hq4, hq_ge2⟩
        let p := Φ₂_inv q
        have hp4 : p ∈ closedSquare2 4 := hMapsInv hq4
        have hpq : Φ₂ p = q := hRight q hq4
        have hp_union : p ∈ U_in ∪ B_mid ∪ X_out := hUnion ▸ hp4
        rcases hp_union with (hpU | hpB) | hpX
        · exfalso
          have hlt : max (|(Φ₂ p).1|) (|(Φ₂ p).2|) < 2 :=
            hImgU_lt2 (Set.mem_image_of_mem _ hpU)
          rw [hpq] at hlt
          linarith
        · exact ⟨p, Or.inl hpB, hpq⟩
        · exact ⟨p, Or.inr hpX, hpq⟩

  have hLiftPABij :
      ∀ (Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ) (α β κ : ℝ)
        (X_2D : Set (ℝ × ℝ)) (B X' B' : Set R3),
        IsPAHomeoSq4 Φ₂ Φ₂_inv →
        α ≠ 0 →
        0 < κ →
        X_2D ⊆ closedSquare2 4 →
        (let π : R3 → ℝ × ℝ := fun u => (α * u 0 + β, α * u 2)
         let τ : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 (2 + κ * q.1) 0 (κ * q.2)
         let f : R3 → R3 := fun u => τ (Φ₂ (π u))
         τ '' (Φ₂ '' X_2D) = X' →
         ((∀ S_2D : Set (ℝ × ℝ),
             f '' {u : R3 | u 1 = 0 ∧ π u ∈ S_2D} = τ '' (Φ₂ '' S_2D)) →
           f '' B = B') →
         csus_dr_IsPASurfBij {u : R3 | u 1 = 0 ∧ π u ∈ X_2D} B X' B') := by
    intro Φ₂ Φ₂_inv α β κ X_2D B X' B' hPA hα hκ hX_sub
    dsimp only
    intro hImgX' hImgB'
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    have hLeft : ∀ p ∈ closedSquare2 4, Φ₂_inv (Φ₂ p) = p := hPA.2.2.2.2.1
    obtain ⟨lines, hLines⟩ := hPA.2.2.2.2.2.2.2.1
    let π : R3 → ℝ × ℝ := fun u => (α * u 0 + β, α * u 2)
    let ι : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 ((p.1 - β) / α) 0 (p.2 / α)
    let τ : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 (2 + κ * q.1) 0 (κ * q.2)
    let τ_inv : R3 → ℝ × ℝ := fun v => ((v 0 - 2) / κ, v 2 / κ)
    let f : R3 → R3 := fun u => τ (Φ₂ (π u))
    let planes : List (R3 × ℝ) :=
      lines.map (fun l => (BraidClosure.mkR3 (α * l.1.1) 0 (α * l.1.2), l.2 - β * l.1.1))
    have hι_1 : ∀ p : ℝ × ℝ, (ι p) 1 = 0 := fun p => hMk1 _ _ _
    have hπ_ι : ∀ p : ℝ × ℝ, π (ι p) = p := by
      intro p
      ext <;> dsimp only [π, ι]
      · rw [hMk0]; field_simp [hα]; ring
      · rw [hMk2]; field_simp [hα]
    have hι_π : ∀ u : R3, u 1 = 0 → ι (π u) = u := by
      intro u hu1
      ext i
      fin_cases i
      · change (ι (π u)) 0 = u 0
        dsimp only [ι, π]; rw [hMk0]; field_simp [hα]; ring
      · change (ι (π u)) 1 = u 1
        dsimp only [ι]; rw [hMk1, hu1]
      · change (ι (π u)) 2 = u 2
        dsimp only [ι, π]; rw [hMk2]; field_simp [hα]
    have hτ_inv_τ : ∀ q : ℝ × ℝ, τ_inv (τ q) = q := by
      intro q
      ext <;> dsimp only [τ_inv, τ]
      · rw [hMk0]; field_simp [hκ_ne]; ring
      · rw [hMk2]; field_simp [hκ_ne]
    have hImgSlice : ∀ S_2D : Set (ℝ × ℝ),
        f '' {u : R3 | u 1 = 0 ∧ π u ∈ S_2D} = τ '' (Φ₂ '' S_2D) := by
      intro S_2D
      have hSetEq : {u : R3 | u 1 = 0 ∧ π u ∈ S_2D} = ι '' S_2D := by
        ext u
        constructor
        · rintro ⟨hu1, hπu⟩
          exact ⟨π u, hπu, hι_π u hu1⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨hι_1 p, by rw [hπ_ι p]; exact hp⟩
      rw [hSetEq, Set.image_image]
      calc (fun p => f (ι p)) '' S_2D
          = (fun p => τ (Φ₂ p)) '' S_2D := by
            refine Set.image_congr ?_
            intro p _
            dsimp only [f]
            rw [hπ_ι p]
        _ = τ '' (Φ₂ '' S_2D) := (Set.image_image τ Φ₂ S_2D).symm
    refine ⟨f, planes, ?_, ?_, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hfeq
      have hτeq : Φ₂ (π u₁) = Φ₂ (π u₂) := by
        calc Φ₂ (π u₁) = τ_inv (τ (Φ₂ (π u₁))) := (hτ_inv_τ _).symm
          _ = τ_inv (f u₁) := rfl
          _ = τ_inv (f u₂) := by rw [hfeq]
          _ = τ_inv (τ (Φ₂ (π u₂))) := rfl
          _ = Φ₂ (π u₂) := hτ_inv_τ _
      have hπeq : π u₁ = π u₂ := by
        calc π u₁ = Φ₂_inv (Φ₂ (π u₁)) := (hLeft (π u₁) (hX_sub hu₁.2)).symm
          _ = Φ₂_inv (Φ₂ (π u₂)) := by rw [hτeq]
          _ = π u₂ := hLeft (π u₂) (hX_sub hu₂.2)
      calc u₁ = ι (π u₁) := (hι_π u₁ hu₁.1).symm
        _ = ι (π u₂) := by rw [hπeq]
        _ = u₂ := hι_π u₂ hu₂.1
    · rw [hImgSlice X_2D, hImgX']
    · exact hImgB' hImgSlice
    · intro C hC_sub hConvC hSignC
      have hπC_sub : π '' C ⊆ closedSquare2 4 := by
        rintro _ ⟨y, hyC, rfl⟩
        exact hX_sub (hC_sub hyC).2
      have hπC_conv : Convex ℝ (π '' C) := by
        rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
        refine ⟨a • y₁ + b • y₂, hConvC hy₁ hy₂ ha hb hab, ?_⟩
        ext
        · simp only [π, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc α * (a * y₁ 0 + b * y₂ 0) + β
              = α * (a * y₁ 0 + b * y₂ 0) + 1 * β := by ring
            _ = α * (a * y₁ 0 + b * y₂ 0) + (a + b) * β := by rw [← hab]
            _ = a * (α * y₁ 0 + β) + b * (α * y₂ 0 + β) := by ring
        · simp only [π, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
      have hπC_unsplit : ∀ l ∈ lines,
          (∀ p ∈ π '' C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ π '' C, l.2 ≤ dot2D l.1 p) := by
        intro l hl
        let p_l : R3 × ℝ := (BraidClosure.mkR3 (α * l.1.1) 0 (α * l.1.2), l.2 - β * l.1.1)
        have hp_l : p_l ∈ planes := List.mem_map_of_mem hl
        have hRel : ∀ y : R3, inner ℝ p_l.1 y = dot2D l.1 (π y) - β * l.1.1 := by
          intro y
          dsimp only [p_l, dot2D, π]
          rw [hInnerMk]
          ring
        rcases hSignC p_l hp_l with hle | hge
        · left
          rintro _ ⟨y, hyC, rfl⟩
          have hy := hle y hyC
          dsimp only [p_l] at hy
          linarith [hRel y]
        · right
          rintro _ ⟨y, hyC, rfl⟩
          have hy := hge y hyC
          dsimp only [p_l] at hy
          linarith [hRel y]
      obtain ⟨m00, m01, m10, m11, b0, b1, hAff2D⟩ :=
        hLines (π '' C) hπC_sub hπC_conv hπC_unsplit
      let L : R3 →ₗ[ℝ] R3 := {
        toFun := fun y =>
          BraidClosure.mkR3
            ((κ * α * m00) * y 0 + (κ * α * m01) * y 2)
            0
            ((κ * α * m10) * y 0 + (κ * α * m11) * y 2)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      }
      let c₀ : R3 :=
        BraidClosure.mkR3 (2 + κ * (m00 * β + b0)) 0 (κ * (m10 * β + b1))
      let A : R3 →ᵃ[ℝ] R3 := L.toAffineMap + AffineMap.const ℝ R3 c₀
      refine ⟨A, ?_⟩
      intro y hyC
      have hΦy : Φ₂ (π y) =
          (m00 * (π y).1 + m01 * (π y).2 + b0, m10 * (π y).1 + m11 * (π y).2 + b1) :=
        hAff2D (π y) (Set.mem_image_of_mem _ hyC)
      have hAy : A y = L y + c₀ := by
        change (⇑(L.toAffineMap + AffineMap.const ℝ R3 c₀)) y = L y + c₀
        rw [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply]
      rw [hAy]
      dsimp only [f]
      rw [hΦy]
      ext i
      fin_cases i
      · change (τ _) 0 = (L y + c₀) 0
        dsimp only [τ, L, c₀, π, LinearMap.coe_mk, AddHom.coe_mk]
        rw [PiLp.add_apply, hMk0, hMk0, hMk0]
        ring
      · change (τ _) 1 = (L y + c₀) 1
        dsimp only [τ, L, c₀, LinearMap.coe_mk, AddHom.coe_mk]
        rw [PiLp.add_apply, hMk1, hMk1, hMk1]
        ring
      · change (τ _) 2 = (L y + c₀) 2
        dsimp only [τ, L, c₀, π, LinearMap.coe_mk, AddHom.coe_mk]
        rw [PiLp.add_apply, hMk2, hMk2, hMk2]
        ring

  have hTauNorm : ∀ (κ : ℝ), 0 < κ →
      ∀ q : ℝ × ℝ,
        let v := BraidClosure.mkR3 (2 + κ * q.1) 0 (κ * q.2)
        v 1 = 0 ∧ max (|v 0 - 2|) (|v 2|) = κ * max (|q.1|) (|q.2|) := by
    intro κ hκ q
    dsimp only
    refine ⟨hMk1 _ _ _, ?_⟩
    rw [hMk0, hMk2, show 2 + κ * q.1 - 2 = κ * q.1 by ring,
        abs_mul, abs_mul, abs_of_pos hκ, ← mul_max_of_nonneg _ _ (le_of_lt hκ)]

  have hTauRoundtrip : ∀ (κ : ℝ), κ ≠ 0 →
      ∀ v : R3, v 1 = 0 →
        BraidClosure.mkR3 (2 + κ * ((v 0 - 2) / κ)) 0 (κ * (v 2 / κ)) = v := by
    intro κ hκ v hv1
    ext i
    fin_cases i
    · change (BraidClosure.mkR3 _ _ _) 0 = v 0
      rw [hMk0]; field_simp [hκ]; ring
    · change (BraidClosure.mkR3 _ _ _) 1 = v 1
      rw [hMk1, hv1]
    · change (BraidClosure.mkR3 _ _ _) 2 = v 2
      rw [hMk2]; field_simp [hκ]

  constructor
  · intro q₀ q₁ q₂ Φ₂ Φ₂_inv hDet hIn2 hPA hEdge
    have hq0_in2 : |q₀.1| ≤ 2 ∧ |q₀.2| ≤ 2 := hIn2 q₀ (by simp)
    have hq1_in2 : |q₁.1| ≤ 2 ∧ |q₁.2| ≤ 2 := hIn2 q₁ (by simp)
    have hq2_in2 : |q₂.1| ≤ 2 ∧ |q₂.2| ≤ 2 := hIn2 q₂ (by simp)

    have hPolyEq : polyEdgeSet2D [q₀, q₁, q₂] = triEdges2D (q₀, q₁, q₂) := by
      ext p
      simp only [polyEdgeSet2D, triEdges2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl (Or.inl (by simpa using hi))
        · exact Or.inl (Or.inr (by simpa using hi))
        · exact Or.inr (by simpa using hi)
      · rintro ((h01 | h12) | h20)
        · exact ⟨⟨0, by simp⟩, by simpa using h01⟩
        · exact ⟨⟨1, by simp⟩, by simpa using h12⟩
        · exact ⟨⟨2, by simp⟩, by simpa using h20⟩

    have hConvSq2 : Convex ℝ (closedSquare2 2) := by
      intro x hx y hy a b ha hb hab
      constructor
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc |a * x.1 + b * y.1|
            ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
          _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 2 + b * 2 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
                                          (mul_le_mul_of_nonneg_left hy.1 hb)
          _ = 2 := by linear_combination 2 * hab
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc |a * x.2 + b * y.2|
            ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
          _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 2 + b * 2 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
                                          (mul_le_mul_of_nonneg_left hy.2 hb)
          _ = 2 := by linear_combination 2 * hab

    have hHullSub2 : triHull2D (q₀, q₁, q₂) ⊆ closedSquare2 2 := by
      refine convexHull_min ?_ hConvSq2
      rintro q (rfl | rfl | rfl)
      · exact hq0_in2
      · exact hq1_in2
      · exact hq2_in2

    have hHullSub4 : triHull2D (q₀, q₁, q₂) ⊆ closedSquare2 4 := by
      intro p hp
      have hp2 := hHullSub2 hp
      exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩

    let D : ℝ := det2D (q₁ - q₀) (q₂ - q₀)
    let μ₁ : ℝ × ℝ → ℝ := fun p => det2D (p - q₀) (q₂ - q₀) / D
    let μ₂ : ℝ × ℝ → ℝ := fun p => det2D (q₁ - q₀) (p - q₀) / D
    let μ₀ : ℝ × ℝ → ℝ := fun p => 1 - μ₁ p - μ₂ p

    have hD_ne : D ≠ 0 := hDet

    have hμ_sum : ∀ p : ℝ × ℝ, μ₀ p + μ₁ p + μ₂ p = 1 := fun p => by
      dsimp only [μ₀]; ring

    have hμ_rec : ∀ p : ℝ × ℝ, μ₀ p • q₀ + μ₁ p • q₁ + μ₂ p • q₂ = p := by
      intro p
      ext
      · dsimp only [μ₀, μ₁, μ₂]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      · dsimp only [μ₀, μ₁, μ₂]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring

    have hμ_comb : ∀ (a₀ a₁ a₂ : ℝ), a₀ + a₁ + a₂ = 1 →
        let z := a₀ • q₀ + a₁ • q₁ + a₂ • q₂
        μ₀ z = a₀ ∧ μ₁ z = a₁ ∧ μ₂ z = a₂ := by
      intro a₀ a₁ a₂ hsum
      have ha0 : a₀ = 1 - a₁ - a₂ := by linarith
      have h1 : μ₁ (a₀ • q₀ + a₁ • q₁ + a₂ • q₂) = a₁ := by
        dsimp only [μ₁]
        field_simp [hD_ne]
        dsimp only [D, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ha0]
        ring
      have h2 : μ₂ (a₀ • q₀ + a₁ • q₁ + a₂ • q₂) = a₂ := by
        dsimp only [μ₂]
        field_simp [hD_ne]
        dsimp only [D, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ha0]
        ring
      exact ⟨by dsimp only [μ₀]; rw [h1, h2]; linarith, h1, h2⟩

    have hμ_aff : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        μ₀ (a • x + b • y) = a * μ₀ x + b * μ₀ y ∧
        μ₁ (a • x + b • y) = a * μ₁ x + b * μ₁ y ∧
        μ₂ (a • x + b • y) = a * μ₂ x + b * μ₂ y := by
      intro x y a b hab
      have hb : b = 1 - a := by linarith
      have h1 : μ₁ (a • x + b • y) = a * μ₁ x + b * μ₁ y := by
        dsimp only [μ₁, D, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb]
        ring
      have h2 : μ₂ (a • x + b • y) = a * μ₂ x + b * μ₂ y := by
        dsimp only [μ₂, D, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb]
        ring
      refine ⟨?_, h1, h2⟩
      dsimp only [μ₀]
      rw [h1, h2, hb]
      ring

    have hμ_q0 : μ₀ q₀ = 1 ∧ μ₁ q₀ = 0 ∧ μ₂ q₀ = 0 := by
      simpa using hμ_comb 1 0 0 (by norm_num)
    have hμ_q1 : μ₀ q₁ = 0 ∧ μ₁ q₁ = 1 ∧ μ₂ q₁ = 0 := by
      simpa using hμ_comb 0 1 0 (by norm_num)
    have hμ_q2 : μ₀ q₂ = 0 ∧ μ₁ q₂ = 0 ∧ μ₂ q₂ = 1 := by
      simpa using hμ_comb 0 0 1 (by norm_num)

    have hHullIff : ∀ p : ℝ × ℝ,
        p ∈ triHull2D (q₀, q₁, q₂) ↔ 0 ≤ μ₀ p ∧ 0 ≤ μ₁ p ∧ 0 ≤ μ₂ p := by
      have hSub : triHull2D (q₀, q₁, q₂) ⊆ {p : ℝ × ℝ | 0 ≤ μ₀ p ∧ 0 ≤ μ₁ p ∧ 0 ≤ μ₂ p} := by
        refine convexHull_min ?_ ?_
        · rintro p (rfl | rfl | rfl)
          · exact ⟨by linarith [hμ_q0.1], by linarith [hμ_q0.2.1], by linarith [hμ_q0.2.2]⟩
          · exact ⟨by linarith [hμ_q1.1], by linarith [hμ_q1.2.1], by linarith [hμ_q1.2.2]⟩
          · exact ⟨by linarith [hμ_q2.1], by linarith [hμ_q2.2.1], by linarith [hμ_q2.2.2]⟩
        · intro x hx y hy a b ha hb hab
          obtain ⟨h0, h1, h2⟩ := hμ_aff x y a b hab
          exact ⟨by rw [h0]; nlinarith [hx.1, hy.1],
                 by rw [h1]; nlinarith [hx.2.1, hy.2.1],
                 by rw [h2]; nlinarith [hx.2.2, hy.2.2]⟩
      intro p
      constructor
      · exact fun hp => hSub hp
      · rintro ⟨h0, h1, h2⟩
        have hq0_mem : q₀ ∈ triHull2D (q₀, q₁, q₂) :=
          subset_convexHull ℝ _ (by simp)
        have hq1_mem : q₁ ∈ triHull2D (q₀, q₁, q₂) :=
          subset_convexHull ℝ _ (by simp)
        have hq2_mem : q₂ ∈ triHull2D (q₀, q₁, q₂) :=
          subset_convexHull ℝ _ (by simp)
        have hConvT : Convex ℝ (triHull2D (q₀, q₁, q₂)) := convex_convexHull ℝ _
        by_cases hs : μ₁ p + μ₂ p = 0
        · have hm1 : μ₁ p = 0 := by linarith
          have hm2 : μ₂ p = 0 := by linarith
          have hm0 : μ₀ p = 1 := by linarith [hμ_sum p]
          have hp_eq : p = q₀ := by
            simpa [hm0, hm1, hm2] using (hμ_rec p).symm
          rwa [hp_eq]
        · have hs_pos : 0 < μ₁ p + μ₂ p := lt_of_le_of_ne (by linarith) (Ne.symm hs)
          let s : ℝ := μ₁ p + μ₂ p
          let r : ℝ × ℝ := (μ₁ p / s) • q₁ + (μ₂ p / s) • q₂
          have hr_mem : r ∈ triHull2D (q₀, q₁, q₂) :=
            hConvT hq1_mem hq2_mem (div_nonneg h1 (le_of_lt hs_pos))
              (div_nonneg h2 (le_of_lt hs_pos)) (by dsimp only [s]; field_simp [hs])
          have hp_mem : μ₀ p • q₀ + s • r ∈ triHull2D (q₀, q₁, q₂) :=
            hConvT hq0_mem hr_mem h0 (le_of_lt hs_pos) (by dsimp only [s]; linarith [hμ_sum p])
          have hp_eq : μ₀ p • q₀ + s • r = p := by
            calc μ₀ p • q₀ + s • r
                = μ₀ p • q₀ + μ₁ p • q₁ + μ₂ p • q₂ := by
                  dsimp only [r]
                  rw [smul_add, smul_smul, smul_smul,
                      mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs, ← add_assoc]
              _ = p := hμ_rec p
          rwa [← hp_eq]

    have hSeg01 : ∀ p : ℝ × ℝ, p ∈ segment ℝ q₀ q₁ ↔ 0 ≤ μ₀ p ∧ 0 ≤ μ₁ p ∧ μ₂ p = 0 := by
      intro p
      rw [segment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only
        have hc : (1 - θ) • q₀ + θ • q₁ = (1 - θ) • q₀ + θ • q₁ + (0 : ℝ) • q₂ := by simp
        rw [hc]
        obtain ⟨h0, h1, h2⟩ := hμ_comb (1 - θ) θ 0 (by ring)
        exact ⟨by linarith, by linarith, h2⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨μ₁ p, ⟨h1, by linarith [hμ_sum p]⟩, ?_⟩
        have hm0 : 1 - μ₁ p = μ₀ p := by linarith [hμ_sum p]
        calc (1 - μ₁ p) • q₀ + μ₁ p • q₁
            = μ₀ p • q₀ + μ₁ p • q₁ + μ₂ p • q₂ := by rw [hm0, h2]; simp
          _ = p := hμ_rec p

    have hSeg12 : ∀ p : ℝ × ℝ, p ∈ segment ℝ q₁ q₂ ↔ μ₀ p = 0 ∧ 0 ≤ μ₁ p ∧ 0 ≤ μ₂ p := by
      intro p
      rw [segment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only
        have hc : (1 - θ) • q₁ + θ • q₂ = (0 : ℝ) • q₀ + (1 - θ) • q₁ + θ • q₂ := by simp
        rw [hc]
        obtain ⟨h0, h1, h2⟩ := hμ_comb 0 (1 - θ) θ (by ring)
        exact ⟨h0, by linarith, by linarith⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨μ₂ p, ⟨h2, by linarith [hμ_sum p]⟩, ?_⟩
        have hm1 : 1 - μ₂ p = μ₁ p := by linarith [hμ_sum p]
        calc (1 - μ₂ p) • q₁ + μ₂ p • q₂
            = μ₀ p • q₀ + μ₁ p • q₁ + μ₂ p • q₂ := by rw [hm1, h0]; simp
          _ = p := hμ_rec p

    have hSeg20 : ∀ p : ℝ × ℝ, p ∈ segment ℝ q₂ q₀ ↔ 0 ≤ μ₀ p ∧ μ₁ p = 0 ∧ 0 ≤ μ₂ p := by
      intro p
      rw [segment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only
        have hc : (1 - θ) • q₂ + θ • q₀ = θ • q₀ + (0 : ℝ) • q₁ + (1 - θ) • q₂ := by
          simp [add_comm]
        rw [hc]
        obtain ⟨h0, h1, h2⟩ := hμ_comb θ 0 (1 - θ) (by ring)
        exact ⟨by linarith, h1, by linarith⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨μ₀ p, ⟨h0, by linarith [hμ_sum p]⟩, ?_⟩
        have hm2 : 1 - μ₀ p = μ₂ p := by linarith [hμ_sum p]
        calc (1 - μ₀ p) • q₂ + μ₀ p • q₀
            = μ₀ p • q₀ + μ₁ p • q₁ + μ₂ p • q₂ := by rw [hm2, h1]; simp [add_comm]
          _ = p := hμ_rec p

    have hEdgesSubHull : triEdges2D (q₀, q₁, q₂) ⊆ triHull2D (q₀, q₁, q₂) := by
      intro p hp
      rw [hHullIff]
      rcases hp with (h01 | h12) | h20
      · obtain ⟨h0, h1, h2⟩ := (hSeg01 p).mp h01; exact ⟨h0, h1, by linarith⟩
      · obtain ⟨h0, h1, h2⟩ := (hSeg12 p).mp h12; exact ⟨by linarith, h1, h2⟩
      · obtain ⟨h0, h1, h2⟩ := (hSeg20 p).mp h20; exact ⟨h0, by linarith, h2⟩

    have hIntIff : ∀ p : ℝ × ℝ,
        p ∈ triInt2D (q₀, q₁, q₂) ↔ 0 < μ₀ p ∧ 0 < μ₁ p ∧ 0 < μ₂ p := by
      intro p
      simp only [triInt2D, triEdges2D, Set.mem_sdiff, Set.mem_union, hHullIff,
        hSeg01, hSeg12, hSeg20]
      constructor
      · rintro ⟨⟨h0, h1, h2⟩, hnot⟩
        refine ⟨lt_of_le_of_ne h0 fun heq => hnot (Or.inl (Or.inr ⟨heq.symm, h1, h2⟩)),
                lt_of_le_of_ne h1 fun heq => hnot (Or.inr ⟨h0, heq.symm, h2⟩),
                lt_of_le_of_ne h2 fun heq => hnot (Or.inl (Or.inl ⟨h0, h1, heq.symm⟩))⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, ?_⟩
        rintro ((⟨_, _, e2⟩ | ⟨e0, _, _⟩) | ⟨_, e1, _⟩) <;> linarith

    have hPre_Int : IsPreconnected (triInt2D (q₀, q₁, q₂)) := by
      refine Convex.isPreconnected ?_
      intro x hx y hy a b ha hb hab
      rw [hIntIff] at hx hy ⊢
      obtain ⟨h0, h1, h2⟩ := hμ_aff x y a b hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        exact ⟨by rw [h0]; linarith [hy.1],
               by rw [h1]; linarith [hy.2.1],
               by rw [h2]; linarith [hy.2.2]⟩
      · exact ⟨by rw [h0]; nlinarith [hx.1, hy.1],
               by rw [h1]; nlinarith [hx.2.1, hy.2.1],
               by rw [h2]; nlinarith [hx.2.2, hy.2.2]⟩

    let X_out : Set (ℝ × ℝ) := closedSquare2 4 \ triHull2D (q₀, q₁, q₂)
    let B₄ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 4}

    have hB4_sub_Xout : B₄ ⊆ X_out := by
      intro p ⟨hp4, hpmax⟩
      refine ⟨hp4, fun hpH => ?_⟩
      have hp2 := hHullSub2 hpH
      have hle2 : max (|p.1|) (|p.2|) ≤ 2 := max_le hp2.1 hp2.2
      linarith

    have h40_Xout : ((4 : ℝ), (0 : ℝ)) ∈ X_out :=
      hB4_sub_Xout ⟨by simp [closedSquare2], by norm_num⟩

    have hPre_B4 : IsPreconnected B₄ := by
      let E_E : Set (ℝ × ℝ) := (fun t : ℝ => ((4 : ℝ), t)) '' Set.Icc (-4 : ℝ) 4
      let E_N : Set (ℝ × ℝ) := (fun t : ℝ => (t, (4 : ℝ))) '' Set.Icc (-4 : ℝ) 4
      let E_W : Set (ℝ × ℝ) := (fun t : ℝ => ((-4 : ℝ), t)) '' Set.Icc (-4 : ℝ) 4
      let E_S : Set (ℝ × ℝ) := (fun t : ℝ => (t, (-4 : ℝ))) '' Set.Icc (-4 : ℝ) 4
      have hPE : IsPreconnected E_E :=
        isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
      have hPN : IsPreconnected E_N :=
        isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn
      have hPW : IsPreconnected E_W :=
        isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
      have hPS : IsPreconnected E_S :=
        isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn
      have hEN : IsPreconnected (E_E ∪ E_N) :=
        hPE.union (4, 4) ⟨4, by norm_num, rfl⟩ ⟨4, by norm_num, rfl⟩ hPN
      have hENW : IsPreconnected ((E_E ∪ E_N) ∪ E_W) :=
        hEN.union (-4, 4) (Or.inr ⟨-4, by norm_num, rfl⟩) ⟨4, by norm_num, rfl⟩ hPW
      have hENWS : IsPreconnected (((E_E ∪ E_N) ∪ E_W) ∪ E_S) :=
        hENW.union (-4, -4) (Or.inr ⟨-4, by norm_num, rfl⟩) ⟨-4, by norm_num, rfl⟩ hPS
      have hB4_eq : B₄ = (((E_E ∪ E_N) ∪ E_W) ∪ E_S) := by
        ext p
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hpmax⟩
          rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
          · rw [hm1] at hpmax
            have hp2_Icc : p.2 ∈ Set.Icc (-4 : ℝ) 4 := abs_le.mp hp2
            rcases eq_or_eq_neg_of_abs_eq hpmax with h4 | hm4
            · exact Or.inl (Or.inl (Or.inl ⟨p.2, hp2_Icc, Prod.ext h4.symm rfl⟩))
            · exact Or.inl (Or.inr ⟨p.2, hp2_Icc, Prod.ext hm4.symm rfl⟩)
          · rw [hm2] at hpmax
            have hp1_Icc : p.1 ∈ Set.Icc (-4 : ℝ) 4 := abs_le.mp hp1
            rcases eq_or_eq_neg_of_abs_eq hpmax with h4 | hm4
            · exact Or.inl (Or.inl (Or.inr ⟨p.1, hp1_Icc, Prod.ext rfl h4.symm⟩))
            · exact Or.inr ⟨p.1, hp1_Icc, Prod.ext rfl hm4.symm⟩
        · rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
          · have ht_abs : |t| ≤ 4 := abs_le.mpr ht
            refine ⟨⟨by norm_num, ht_abs⟩, ?_⟩
            dsimp only; rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            exact max_eq_left ht_abs
          · have ht_abs : |t| ≤ 4 := abs_le.mpr ht
            refine ⟨⟨ht_abs, by norm_num⟩, ?_⟩
            dsimp only; rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            exact max_eq_right ht_abs
          · have ht_abs : |t| ≤ 4 := abs_le.mpr ht
            refine ⟨⟨by norm_num, ht_abs⟩, ?_⟩
            dsimp only; rw [show |(-4 : ℝ)| = 4 by norm_num]
            exact max_eq_left ht_abs
          · have ht_abs : |t| ≤ 4 := abs_le.mpr ht
            refine ⟨⟨ht_abs, by norm_num⟩, ?_⟩
            dsimp only; rw [show |(-4 : ℝ)| = 4 by norm_num]
            exact max_eq_right ht_abs
      rwa [hB4_eq]

    let τ1D : ℝ → ℝ → ℝ := fun c v => if 0 < v then (4 - c) / v else (-4 - c) / v
    have hTau1D : ∀ (c v : ℝ), |c| ≤ 2 → |c + v| ≤ 4 → v ≠ 0 →
        1 ≤ τ1D c v ∧ |c + τ1D c v * v| = 4 ∧
        ∀ s ∈ Set.Icc (0 : ℝ) (τ1D c v), |c + s * v| ≤ 4 := by
      intro c v hc hcv hv
      rcases abs_le.mp hc with ⟨hc_lo, hc_hi⟩
      rcases abs_le.mp hcv with ⟨hcv_lo, hcv_hi⟩
      dsimp only [τ1D]
      split_ifs with hv_pos
      · have ht1 : 1 ≤ (4 - c) / v := (one_le_div hv_pos).mpr (by linarith)
        have hmul : (4 - c) / v * v = 4 - c := div_mul_cancel₀ _ hv
        refine ⟨ht1, by rw [hmul]; ring_nf; norm_num, ?_⟩
        rintro s ⟨hs0, hst⟩
        have hsv_lo : 0 ≤ s * v := mul_nonneg hs0 (le_of_lt hv_pos)
        have hsv_hi : s * v ≤ 4 - c := by
          calc s * v ≤ (4 - c) / v * v := mul_le_mul_of_nonneg_right hst (le_of_lt hv_pos)
            _ = 4 - c := hmul
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hv_neg : v < 0 := lt_of_le_of_ne (not_lt.mp hv_pos) hv
        have hnv_pos : 0 < -v := by linarith
        have ht1 : 1 ≤ (-4 - c) / v := by
          rw [show (-4 - c) / v = (4 + c) / (-v) by ring]
          exact (one_le_div hnv_pos).mpr (by linarith)
        have hmul : (-4 - c) / v * v = -4 - c := div_mul_cancel₀ _ hv
        refine ⟨ht1, by rw [hmul, show c + (-4 - c) = -4 by ring]; norm_num, ?_⟩
        rintro s ⟨hs0, hst⟩
        have hsv_hi : s * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (le_of_lt hv_neg)
        have hsv_lo : -4 - c ≤ s * v := by
          have h1 : (-s) * (-v) ≥ (-((-4 - c) / v)) * (-v) := by
            nlinarith
          nlinarith [hmul]
        exact abs_le.mpr ⟨by linarith, by linarith⟩

    have hRayToB4 : ∀ p ∈ X_out,
        ∃ R_p : Set (ℝ × ℝ),
          IsPreconnected R_p ∧ R_p ⊆ X_out ∧ p ∈ R_p ∧ (R_p ∩ B₄).Nonempty := by
      intro p ⟨hp4, hpNotH⟩
      rw [hHullIff] at hpNotH
      have hNegVert : ∃ (qk : ℝ × ℝ) (μk : ℝ × ℝ → ℝ),
          (|qk.1| ≤ 2 ∧ |qk.2| ≤ 2) ∧
          μk qk = 1 ∧
          μk p < 0 ∧
          (∀ s : ℝ, μk ((1 - s) • qk + s • p) = (1 - s) + s * μk p) ∧
          (∀ x ∈ triHull2D (q₀, q₁, q₂), 0 ≤ μk x) := by
        by_cases hm0 : μ₀ p < 0
        · refine ⟨q₀, μ₀, hq0_in2, hμ_q0.1, hm0, ?_, fun x hx => ((hHullIff x).mp hx).1⟩
          intro s
          rw [(hμ_aff q₀ p (1 - s) s (by ring)).1, hμ_q0.1, mul_one]
        · by_cases hm1 : μ₁ p < 0
          · refine ⟨q₁, μ₁, hq1_in2, hμ_q1.2.1, hm1, ?_, fun x hx => ((hHullIff x).mp hx).2.1⟩
            intro s
            rw [(hμ_aff q₁ p (1 - s) s (by ring)).2.1, hμ_q1.2.1, mul_one]
          · have hm2 : μ₂ p < 0 := by
              by_contra hm2_ge
              exact hpNotH ⟨not_lt.mp hm0, not_lt.mp hm1, not_lt.mp hm2_ge⟩
            refine ⟨q₂, μ₂, hq2_in2, hμ_q2.2.2, hm2, ?_, fun x hx => ((hHullIff x).mp hx).2.2⟩
            intro s
            rw [(hμ_aff q₂ p (1 - s) s (by ring)).2.2, hμ_q2.2.2, mul_one]
      obtain ⟨qk, μk, hqk_in2, hμk_qk, hμk_p, hμk_ray, hμk_hull⟩ := hNegVert
      let w : ℝ × ℝ := p - qk
      have hw_ne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
        by_contra hboth
        rcases not_or.mp hboth with ⟨hw1, hw2⟩
        have hw1' : p.1 - qk.1 = 0 := not_not.mp hw1
        have hw2' : p.2 - qk.2 = 0 := not_not.mp hw2
        have hp_eq : p = qk := Prod.ext (by linarith) (by linarith)
        rw [hp_eq, hμk_qk] at hμk_p
        linarith
      let γ : ℝ → ℝ × ℝ := fun s => (1 - s) • qk + s • p
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hγ_coords : ∀ s : ℝ, γ s = (qk.1 + s * w.1, qk.2 + s * w.2) := by
        intro s
        ext
        · dsimp only [γ, w]; simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
        · dsimp only [γ, w]; simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
      have hγ_1 : γ 1 = p := by dsimp only [γ]; simp
      have hkw1 : |qk.1 + w.1| ≤ 4 := by
        rw [show qk.1 + w.1 = p.1 by dsimp only [w]; simp only [Prod.fst_sub]; ring]
        exact hp4.1
      have hkw2 : |qk.2 + w.2| ≤ 4 := by
        rw [show qk.2 + w.2 = p.2 by dsimp only [w]; simp only [Prod.snd_sub]; ring]
        exact hp4.2
      have hExit : ∃ s_star : ℝ, 1 ≤ s_star ∧ γ s_star ∈ B₄ ∧
          ∀ s ∈ Set.Icc (1 : ℝ) s_star, γ s ∈ closedSquare2 4 := by
        by_cases hw1 : w.1 = 0
        · have hw2 : w.2 ≠ 0 := hw_ne.resolve_left (not_not.mpr hw1)
          obtain ⟨ht1, htabs, htIcc⟩ := hTau1D qk.2 w.2 hqk_in2.2 hkw2 hw2
          refine ⟨τ1D qk.2 w.2, ht1, ?_, ?_⟩
          · rw [hγ_coords]
            have h1_abs : |qk.1 + τ1D qk.2 w.2 * w.1| ≤ 2 := by
              rw [hw1, mul_zero, add_zero]; exact hqk_in2.1
            refine ⟨⟨by linarith, by rw [htabs]⟩, ?_⟩
            dsimp only; rw [htabs]
            exact max_eq_right (by linarith)
          · intro s ⟨hs1, hss⟩
            rw [hγ_coords]
            refine ⟨?_, htIcc s ⟨by linarith, hss⟩⟩
            dsimp only; rw [hw1, mul_zero, add_zero]; linarith [hqk_in2.1]
        · by_cases hw2 : w.2 = 0
          · obtain ⟨ht1, htabs, htIcc⟩ := hTau1D qk.1 w.1 hqk_in2.1 hkw1 hw1
            refine ⟨τ1D qk.1 w.1, ht1, ?_, ?_⟩
            · rw [hγ_coords]
              have h2_abs : |qk.2 + τ1D qk.1 w.1 * w.2| ≤ 2 := by
                rw [hw2, mul_zero, add_zero]; exact hqk_in2.2
              refine ⟨⟨by rw [htabs], by linarith⟩, ?_⟩
              dsimp only; rw [htabs]
              exact max_eq_left (by linarith)
            · intro s ⟨hs1, hss⟩
              rw [hγ_coords]
              refine ⟨htIcc s ⟨by linarith, hss⟩, ?_⟩
              dsimp only; rw [hw2, mul_zero, add_zero]; linarith [hqk_in2.2]
          · obtain ⟨ht1_1, ht1_abs, ht1_Icc⟩ := hTau1D qk.1 w.1 hqk_in2.1 hkw1 hw1
            obtain ⟨ht2_1, ht2_abs, ht2_Icc⟩ := hTau1D qk.2 w.2 hqk_in2.2 hkw2 hw2
            let s_star := min (τ1D qk.1 w.1) (τ1D qk.2 w.2)
            have hs_ge1 : 1 ≤ s_star := le_min ht1_1 ht2_1
            have hs_in4 : ∀ s ∈ Set.Icc (1 : ℝ) s_star, γ s ∈ closedSquare2 4 := by
              intro s ⟨hs1, hss⟩
              rw [hγ_coords]
              exact ⟨ht1_Icc s ⟨by linarith, le_trans hss (min_le_left _ _)⟩,
                     ht2_Icc s ⟨by linarith, le_trans hss (min_le_right _ _)⟩⟩
            refine ⟨s_star, hs_ge1, ⟨hs_in4 s_star ⟨hs_ge1, le_rfl⟩, ?_⟩, hs_in4⟩
            have h4_s := hs_in4 s_star ⟨hs_ge1, le_rfl⟩
            rcases min_choice (τ1D qk.1 w.1) (τ1D qk.2 w.2) with hmin1 | hmin2
            · have heq4 : |(γ s_star).1| = 4 := by
                rw [hγ_coords]; dsimp only [s_star]; rw [hmin1]; exact ht1_abs
              rw [heq4]
              exact max_eq_left h4_s.2
            · have heq4 : |(γ s_star).2| = 4 := by
                rw [hγ_coords]; dsimp only [s_star]; rw [hmin2]; exact ht2_abs
              rw [heq4]
              exact max_eq_right h4_s.1
      obtain ⟨s_star, hs_ge1, hγ_sB4, hγ_in4⟩ := hExit
      refine ⟨γ '' Set.Icc 1 s_star,
        isPreconnected_Icc.image γ hγ_cont.continuousOn, ?_,
        ⟨1, ⟨le_rfl, hs_ge1⟩, hγ_1⟩,
        ⟨γ s_star, ⟨s_star, ⟨hs_ge1, le_rfl⟩, rfl⟩, hγ_sB4⟩⟩
      rintro _ ⟨s, hsIcc, rfl⟩
      refine ⟨hγ_in4 s hsIcc, fun hInH => ?_⟩
      have hge0 : 0 ≤ μk (γ s) := hμk_hull (γ s) hInH
      have hneg : μk (γ s) < 0 := by
        dsimp only [γ]
        rw [hμk_ray s]
        nlinarith [hsIcc.1, hμk_p]
      linarith

    have hPre_Xout : IsPreconnected X_out := by
      intro U V hU hV hSub ⟨p₁, hp₁X, hp₁U⟩ ⟨p₂, hp₂X, hp₂V⟩
      obtain ⟨R₁, hPre₁, hSub₁, hp₁R, b₁, hb₁R, hb₁B⟩ := hRayToB4 p₁ hp₁X
      obtain ⟨R₂, hPre₂, hSub₂, hp₂R, b₂, hb₂R, hb₂B⟩ := hRayToB4 p₂ hp₂X
      let C₁₂ : Set (ℝ × ℝ) := (R₁ ∪ B₄) ∪ R₂
      have hPreC : IsPreconnected C₁₂ :=
        (hPre₁.union b₁ hb₁R hb₁B hPre_B4).union b₂ (Or.inr hb₂B) hb₂R hPre₂
      have hSubC : C₁₂ ⊆ X_out :=
        Set.union_subset (Set.union_subset hSub₁ hB4_sub_Xout) hSub₂
      obtain ⟨z, hzC, hzUV⟩ :=
        hPreC U V hU hV (Set.Subset.trans hSubC hSub)
          ⟨p₁, Or.inl (Or.inl hp₁R), hp₁U⟩ ⟨p₂, Or.inr hp₂R, hp₂V⟩
      exact ⟨z, hSubC hzC, hzUV⟩

    let U_in : Set (ℝ × ℝ) := triInt2D (q₀, q₁, q₂)
    let B_mid : Set (ℝ × ℝ) := polyEdgeSet2D [q₀, q₁, q₂]

    have hBmid_sub_H : B_mid ⊆ triHull2D (q₀, q₁, q₂) := by
      dsimp only [B_mid]; rw [hPolyEq]; exact hEdgesSubHull

    have hUnion4 : closedSquare2 4 = U_in ∪ B_mid ∪ X_out := by
      ext p
      constructor
      · intro hp4
        by_cases hpH : p ∈ triHull2D (q₀, q₁, q₂)
        · by_cases hpB : p ∈ B_mid
          · exact Or.inl (Or.inr hpB)
          · refine Or.inl (Or.inl ⟨hpH, ?_⟩)
            rwa [← hPolyEq]
        · exact Or.inr ⟨hp4, hpH⟩
      · rintro ((hpU | hpB) | hpX)
        · exact hHullSub4 hpU.1
        · exact hHullSub4 (hBmid_sub_H hpB)
        · exact hpX.1

    have hDisj_UB : Disjoint U_in B_mid := by
      rw [Set.disjoint_left]
      intro p hpU hpB
      dsimp only [B_mid] at hpB
      rw [hPolyEq] at hpB
      exact hpU.2 hpB

    have hDisj_BX : Disjoint B_mid X_out := by
      rw [Set.disjoint_left]
      intro p hpB hpX
      exact hpX.2 (hBmid_sub_H hpB)

    have hBX_eq : B_mid ∪ X_out = closedSquare2 4 \ U_in := by
      ext p
      constructor
      · rintro (hpB | hpX)
        · exact ⟨hHullSub4 (hBmid_sub_H hpB), Set.disjoint_right.mp hDisj_UB hpB⟩
        · exact ⟨hpX.1, fun hpU => hpX.2 hpU.1⟩
      · rintro ⟨hp4, hpNotU⟩
        by_cases hpH : p ∈ triHull2D (q₀, q₁, q₂)
        · left
          by_contra hpNotB
          apply hpNotU
          refine ⟨hpH, ?_⟩
          rwa [← hPolyEq]
        · exact Or.inr ⟨hp4, hpH⟩

    have hImgPunc :
        Φ₂ '' (closedSquare2 4 \ U_in) =
          {q : ℝ × ℝ | q ∈ closedSquare2 4 ∧ 2 ≤ max (|q.1|) (|q.2|)} := by
      rw [← hBX_eq]
      exact (hSq4Partition Φ₂ Φ₂_inv U_in B_mid X_out hPA hUnion4 hDisj_UB hDisj_BX
        hPre_Int h40_Xout hPre_Xout hEdge).2

    have hπ8_eq : ∀ u : R3, ((8 : ℝ) * u 0 + (-16 : ℝ), (8 : ℝ) * u 2) =
        (8 * (u 0 - 2), 8 * u 2) := fun _ => Prod.ext (by ring) rfl

    have hDom1Eq :
        {u : R3 | u 1 = 0 ∧
            ((8 : ℝ) * u 0 + (-16 : ℝ), (8 : ℝ) * u 2) ∈ closedSquare2 4 \ U_in} =
          {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ closedSquare2 4 \ U_in} := by
      ext u; simp only [Set.mem_ofPred_eq, hπ8_eq]

    rw [← hDom1Eq]
    refine hLiftPABij Φ₂ Φ₂_inv 8 (-16) (1 / 8) (closedSquare2 4 \ U_in)
      (planarFrameBdry 0 (1 / 2) ∪
        {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ B_mid})
      (planarFrame 0 (1 / 4) (1 / 2))
      (planarFrameBdry 0 (1 / 4) ∪ planarFrameBdry 0 (1 / 2))
      hPA (by norm_num) (by norm_num) Set.sdiff_subset ?_ ?_
    · rw [hImgPunc]
      ext v
      constructor
      · rintro ⟨q, ⟨hq4, hq_ge2⟩, rfl⟩
        obtain ⟨hv1, hvnorm⟩ := hTauNorm (1 / 8) (by norm_num) q
        have hq_le4 : max (|q.1|) (|q.2|) ≤ 4 := max_le hq4.1 hq4.2
        exact ⟨by rw [hvnorm]; linarith, by rw [hvnorm]; linarith, hv1⟩
      · rintro ⟨hv_ge, hv_le, hv1⟩
        let q : ℝ × ℝ := ((v 0 - 2) / (1 / 8 : ℝ), v 2 / (1 / 8 : ℝ))
        have hqn : max (|q.1|) (|q.2|) = 8 * max (|v 0 - 2|) (|v 2|) := by
          dsimp only [q]
          rw [show (v 0 - 2) / (1 / 8 : ℝ) = 8 * (v 0 - 2) by ring,
              show v 2 / (1 / 8 : ℝ) = 8 * v 2 by ring,
              abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
              ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
        refine ⟨q, ⟨⟨le_trans (le_max_left _ _) (by rw [hqn]; linarith),
                     le_trans (le_max_right _ _) (by rw [hqn]; linarith)⟩,
                    by rw [hqn]; linarith⟩,
                hTauRoundtrip (1 / 8) (by norm_num) v hv1⟩
    · intro hImgSlice
      have hOutBdryEq :
          planarFrameBdry 0 (1 / 2) =
            {u : R3 | u 1 = 0 ∧ ((8 : ℝ) * u 0 + (-16 : ℝ), (8 : ℝ) * u 2) ∈ B₄} := by
        ext u
        have hmax8 : max (|(8 : ℝ) * u 0 + (-16 : ℝ)|) (|(8 : ℝ) * u 2|) =
            8 * max (|u 0 - 2|) (|u 2|) := by
          rw [show (8 : ℝ) * u 0 + (-16 : ℝ) = 8 * (u 0 - 2) by ring,
              abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
              ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
        constructor
        · rintro ⟨humax, hu1⟩
          have hm4 : max (|(8 : ℝ) * u 0 + (-16 : ℝ)|) (|(8 : ℝ) * u 2|) = 4 := by
            rw [hmax8, humax]; norm_num
          exact ⟨hu1, ⟨⟨le_of_le_of_eq (le_max_left _ _) hm4,
                        le_of_le_of_eq (le_max_right _ _) hm4⟩, hm4⟩⟩
        · rintro ⟨hu1, _, hm4⟩
          refine ⟨?_, hu1⟩
          linarith [hmax8]
      have hInBdryEq :
          {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ B_mid} =
            {u : R3 | u 1 = 0 ∧ ((8 : ℝ) * u 0 + (-16 : ℝ), (8 : ℝ) * u 2) ∈ B_mid} := by
        ext u; simp only [Set.mem_ofPred_eq, hπ8_eq]
      have hImgB4 : Φ₂ '' B₄ = B₄ := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          rwa [hPA.2.2.2.2.2.2.1 q hq.1 hq.2]
        · intro hp
          exact ⟨p, hp, hPA.2.2.2.2.2.2.1 p hp.1 hp.2⟩
      have hTauBdry : ∀ r : ℝ, 0 ≤ r → r ≤ 4 →
          (fun q : ℝ × ℝ => BraidClosure.mkR3 (2 + (1 / 8 : ℝ) * q.1) 0 ((1 / 8 : ℝ) * q.2)) ''
            {q : ℝ × ℝ | q ∈ closedSquare2 4 ∧ max (|q.1|) (|q.2|) = r} =
          planarFrameBdry 0 (r / 8) := by
        intro r hr0 hr4
        ext v
        constructor
        · rintro ⟨q, ⟨_, hqr⟩, rfl⟩
          obtain ⟨hv1, hvnorm⟩ := hTauNorm (1 / 8) (by norm_num) q
          exact ⟨by rw [hvnorm, hqr]; ring, hv1⟩
        · rintro ⟨hvr, hv1⟩
          let q : ℝ × ℝ := ((v 0 - 2) / (1 / 8 : ℝ), v 2 / (1 / 8 : ℝ))
          have hqn : max (|q.1|) (|q.2|) = r := by
            dsimp only [q]
            rw [show (v 0 - 2) / (1 / 8 : ℝ) = 8 * (v 0 - 2) by ring,
                show v 2 / (1 / 8 : ℝ) = 8 * v 2 by ring,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
                ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8), hvr]
            ring
          refine ⟨q, ⟨⟨le_trans (le_max_left _ _) (by linarith),
                       le_trans (le_max_right _ _) (by linarith)⟩, hqn⟩,
                  hTauRoundtrip (1 / 8) (by norm_num) v hv1⟩
      rw [Set.image_union]
      have hImgOut :
          (fun u : R3 =>
              (fun q : ℝ × ℝ => BraidClosure.mkR3 (2 + (1 / 8 : ℝ) * q.1) 0 ((1 / 8 : ℝ) * q.2))
                (Φ₂ ((8 : ℝ) * u 0 + (-16 : ℝ), (8 : ℝ) * u 2))) ''
            planarFrameBdry 0 (1 / 2) = planarFrameBdry 0 (1 / 2) := by
        rw [hOutBdryEq, hImgSlice B₄, hImgB4, hTauBdry 4 (by norm_num) (by norm_num),
            show (4 : ℝ) / 8 = 1 / 2 by norm_num]
        exact hOutBdryEq
      have hImgIn :
          (fun u : R3 =>
              (fun q : ℝ × ℝ => BraidClosure.mkR3 (2 + (1 / 8 : ℝ) * q.1) 0 ((1 / 8 : ℝ) * q.2))
                (Φ₂ ((8 : ℝ) * u 0 + (-16 : ℝ), (8 : ℝ) * u 2))) ''
            {u : R3 | u 1 = 0 ∧ (8 * (u 0 - 2), 8 * u 2) ∈ B_mid} =
          planarFrameBdry 0 (1 / 4) := by
        rw [hInBdryEq, hImgSlice B_mid, hEdge, hTauBdry 2 (by norm_num) (by norm_num),
            show (2 : ℝ) / 8 = 1 / 4 by norm_num]
      rw [hImgOut, hImgIn, Set.union_comm]

  · intro P_2D U_2D B_2D Φ₂ Φ₂_inv hP_sub4 hU_subP hB_eq _h00_U hU_pre h40_out hOut_pre hPA hEdge
    let X_out : Set (ℝ × ℝ) := closedSquare2 4 \ P_2D
    have hUB_eq : U_2D ∪ B_2D = P_2D := by
      ext p
      rw [hB_eq]
      constructor
      · rintro (hpU | hpB)
        · exact hU_subP hpU
        · exact hpB.1
      · intro hpP
        by_cases hpU : p ∈ U_2D
        · exact Or.inl hpU
        · exact Or.inr ⟨hpP, hpU⟩
    have hUnion4 : closedSquare2 4 = U_2D ∪ B_2D ∪ X_out := by
      rw [hUB_eq]
      ext p
      constructor
      · intro hp4
        by_cases hpP : p ∈ P_2D
        · exact Or.inl hpP
        · exact Or.inr ⟨hp4, hpP⟩
      · rintro (hpP | hpX)
        · exact hP_sub4 hpP
        · exact hpX.1
    have hDisj_UB : Disjoint U_2D B_2D := by
      rw [hB_eq, Set.disjoint_left]
      intro p hpU hpB
      exact hpB.2 hpU
    have hDisj_BX : Disjoint B_2D X_out := by
      rw [hB_eq, Set.disjoint_left]
      intro p hpB hpX
      exact hpX.2 hpB.1
    have hImgP : Φ₂ '' P_2D = closedSquare2 2 := by
      rw [← hUB_eq]
      exact (hSq4Partition Φ₂ Φ₂_inv U_2D B_2D X_out hPA hUnion4 hDisj_UB hDisj_BX
        hU_pre h40_out hOut_pre hEdge).1

    have hπ1_eq : ∀ u : R3, ((1 : ℝ) * u 0 + (0 : ℝ), (1 : ℝ) * u 2) = (u 0, u 2) :=
      fun _ => Prod.ext (by ring) (by ring)

    have hDom2Eq :
        {u : R3 | u 1 = 0 ∧ ((1 : ℝ) * u 0 + (0 : ℝ), (1 : ℝ) * u 2) ∈ P_2D} =
          {u : R3 | u 1 = 0 ∧ (u 0, u 2) ∈ P_2D} := by
      ext u; simp only [Set.mem_ofPred_eq, hπ1_eq]

    rw [← hDom2Eq]
    refine hLiftPABij Φ₂ Φ₂_inv 1 0 (1 / 4) P_2D
      {u : R3 | u 1 = 0 ∧ (u 0, u 2) ∈ B_2D}
      (planarFrame 0 0 (1 / 2))
      (planarFrameBdry 0 (1 / 2))
      hPA (by norm_num) (by norm_num) hP_sub4 ?_ ?_
    · rw [hImgP]
      ext v
      constructor
      · rintro ⟨q, hq2, rfl⟩
        obtain ⟨hv1, hvnorm⟩ := hTauNorm (1 / 4) (by norm_num) q
        have hq_le2 : max (|q.1|) (|q.2|) ≤ 2 := max_le hq2.1 hq2.2
        exact ⟨le_trans (abs_nonneg _) (le_max_left _ _),
               by rw [hvnorm]; linarith, hv1⟩
      · rintro ⟨_, hv_le, hv1⟩
        let q : ℝ × ℝ := ((v 0 - 2) / (1 / 4 : ℝ), v 2 / (1 / 4 : ℝ))
        have hqn : max (|q.1|) (|q.2|) = 4 * max (|v 0 - 2|) (|v 2|) := by
          dsimp only [q]
          rw [show (v 0 - 2) / (1 / 4 : ℝ) = 4 * (v 0 - 2) by ring,
              show v 2 / (1 / 4 : ℝ) = 4 * v 2 by ring,
              abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
        refine ⟨q, ⟨le_trans (le_max_left _ _) (by rw [hqn]; linarith),
                    le_trans (le_max_right _ _) (by rw [hqn]; linarith)⟩,
                hTauRoundtrip (1 / 4) (by norm_num) v hv1⟩
    · intro hImgSlice
      have hB2Eq :
          {u : R3 | u 1 = 0 ∧ (u 0, u 2) ∈ B_2D} =
            {u : R3 | u 1 = 0 ∧ ((1 : ℝ) * u 0 + (0 : ℝ), (1 : ℝ) * u 2) ∈ B_2D} := by
        ext u; simp only [Set.mem_ofPred_eq, hπ1_eq]
      rw [hB2Eq, hImgSlice B_2D, hEdge]
      ext v
      constructor
      · rintro ⟨q, ⟨_, hq2⟩, rfl⟩
        obtain ⟨hv1, hvnorm⟩ := hTauNorm (1 / 4) (by norm_num) q
        exact ⟨by rw [hvnorm, hq2]; norm_num, hv1⟩
      · rintro ⟨hvr, hv1⟩
        let q : ℝ × ℝ := ((v 0 - 2) / (1 / 4 : ℝ), v 2 / (1 / 4 : ℝ))
        have hqn : max (|q.1|) (|q.2|) = 2 := by
          dsimp only [q]
          rw [show (v 0 - 2) / (1 / 4 : ℝ) = 4 * (v 0 - 2) by ring,
              show v 2 / (1 / 4 : ℝ) = 4 * v 2 by ring,
              abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), hvr]
          norm_num
        refine ⟨q, ⟨⟨le_trans (le_max_left _ _) (by linarith),
                     le_trans (le_max_right _ _) (by linarith)⟩, hqn⟩,
                hTauRoundtrip (1 / 4) (by norm_num) v hv1⟩


theorem csus_dr_hpoly_gauge_connected_regions : ∀ (H_poly : List ((ℝ × ℝ) × ℝ)),
      H_poly ≠ [] →
      (∀ h ∈ H_poly, 0 < h.2) →
      (∀ p : ℝ × ℝ, (∀ h ∈ H_poly, dot2D h.1 p ≤ h.2) → |p.1| < 2 ∧ |p.2| < 2) →
      (let P_2D : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ h ∈ H_poly, dot2D h.1 p ≤ h.2}
       let U_2D : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ h ∈ H_poly, dot2D h.1 p < h.2}
       let B_2D : Set (ℝ × ℝ) := P_2D \ U_2D
       P_2D ⊆ closedSquare2 4 ∧
       U_2D ⊆ P_2D ∧
       (0, 0) ∈ U_2D ∧
       IsPreconnected U_2D ∧
       B_2D.Nonempty ∧
       IsPreconnected B_2D ∧
       (∀ p ∈ B_2D, |p.1| < 2 ∧ |p.2| < 2) ∧
       (4, 0) ∈ closedSquare2 4 \ P_2D ∧
       IsPreconnected (closedSquare2 4 \ P_2D)) :=
by
  classical
  intro H_poly hH_ne hH_pos hBound P_2D U_2D B_2D
  have hP_sub4 : P_2D ⊆ closedSquare2 4 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hBound p hp
    exact ⟨by linarith, by linarith⟩
  have hU_subP : U_2D ⊆ P_2D := by
    intro p hp h hh
    exact le_of_lt (hp h hh)
  have h00_U : (0, 0) ∈ U_2D := by
    intro h hh
    have h0 : dot2D h.1 (0, 0) = 0 := by
      change h.1.1 * 0 + h.1.2 * 0 = 0
      ring
    rw [h0]
    exact hH_pos h hh
  have hBound_B : ∀ p ∈ B_2D, |p.1| < 2 ∧ |p.2| < 2 := by
    intro p hp
    exact hBound p hp.1
  have h40_out : (4, 0) ∈ closedSquare2 4 \ P_2D := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    intro h40
    have hlt : |(4 : ℝ)| < 2 := (hBound (4, 0) h40).1
    norm_num at hlt
  have hConv_U : Convex ℝ U_2D := by
    intro x hx y hy a b ha hb hab h hh
    have hx_lt : dot2D h.1 x < h.2 := hx h hh
    have hy_lt : dot2D h.1 y < h.2 := hy h hh
    have hdot : dot2D h.1 (a • x + b • y) = a * dot2D h.1 x + b * dot2D h.1 y := by
      change h.1.1 * (a * x.1 + b * y.1) + h.1.2 * (a * x.2 + b * y.2) =
        a * (h.1.1 * x.1 + h.1.2 * x.2) + b * (h.1.1 * y.1 + h.1.2 * y.2)
      ring
    rw [hdot]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · have h1 : a * dot2D h.1 x < a * h.2 := mul_lt_mul_of_pos_left hx_lt ha_pos
      have h2 : b * dot2D h.1 y ≤ b * h.2 := mul_le_mul_of_nonneg_left (le_of_lt hy_lt) hb
      calc a * dot2D h.1 x + b * dot2D h.1 y
          < a * h.2 + b * h.2 := add_lt_add_of_lt_of_le h1 h2
        _ = (a + b) * h.2 := by ring
        _ = h.2 := by rw [hab, one_mul]
  have hPre_U : IsPreconnected U_2D := hConv_U.isPreconnected
  have hExists_H : ∃ h₀, h₀ ∈ H_poly := by
    cases H_poly with
    | nil => exact False.elim (hH_ne rfl)
    | cons h₀ _ => exact ⟨h₀, by simp⟩
  let H_fin : Finset ((ℝ × ℝ) × ℝ) := H_poly.toFinset
  have h_ne : H_fin.Nonempty := by
    obtain ⟨h₀, hh₀⟩ := hExists_H
    exact ⟨h₀, List.mem_toFinset.mpr hh₀⟩
  let g : ℝ × ℝ → ℝ := fun p => H_fin.sup' h_ne (fun h => dot2D h.1 p / h.2)
  have hCont_g : Continuous g := by
    refine Continuous.finset_sup'_apply h_ne (f := fun h (p : ℝ × ℝ) => dot2D h.1 p / h.2) (fun h _ => ?_)
    change Continuous (fun p : ℝ × ℝ => (h.1.1 * p.1 + h.1.2 * p.2) / h.2)
    exact (((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)).div_const h.2)
  have hP_iff : ∀ p : ℝ × ℝ, p ∈ P_2D ↔ g p ≤ 1 := by
    intro p
    change (∀ h ∈ H_poly, dot2D h.1 p ≤ h.2) ↔ H_fin.sup' h_ne (fun h => dot2D h.1 p / h.2) ≤ 1
    rw [Finset.sup'_le_iff]
    constructor
    · intro hp h hh
      have hh' : h ∈ H_poly := List.mem_toFinset.mp hh
      exact (div_le_one (hH_pos h hh')).mpr (hp h hh')
    · intro hg h hh
      have hh' : h ∈ H_fin := List.mem_toFinset.mpr hh
      exact (div_le_one (hH_pos h hh)).mp (hg h hh')
  have hU_iff : ∀ p : ℝ × ℝ, p ∈ U_2D ↔ g p < 1 := by
    intro p
    change (∀ h ∈ H_poly, dot2D h.1 p < h.2) ↔ H_fin.sup' h_ne (fun h => dot2D h.1 p / h.2) < 1
    rw [Finset.sup'_lt_iff]
    constructor
    · intro hp h hh
      have hh' : h ∈ H_poly := List.mem_toFinset.mp hh
      exact (div_lt_one (hH_pos h hh')).mpr (hp h hh')
    · intro hg h hh
      have hh' : h ∈ H_fin := List.mem_toFinset.mpr hh
      exact (div_lt_one (hH_pos h hh)).mp (hg h hh')
  have hB_iff : ∀ p : ℝ × ℝ, p ∈ B_2D ↔ g p = 1 := by
    intro p
    change (p ∈ P_2D ∧ p ∉ U_2D) ↔ g p = 1
    rw [hP_iff, hU_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hg_zero : g (0, 0) = 0 := by
    have hdot0 : ∀ h : (ℝ × ℝ) × ℝ, dot2D h.1 (0, 0) / h.2 = 0 := by
      intro h
      change (h.1.1 * 0 + h.1.2 * 0) / h.2 = 0
      ring
    apply le_antisymm
    · dsimp only [g]
      rw [Finset.sup'_le_iff]
      intro h _
      rw [hdot0 h]
    · obtain ⟨h₀, hh₀⟩ := h_ne
      calc (0 : ℝ) = dot2D h₀.1 (0, 0) / h₀.2 := (hdot0 h₀).symm
        _ ≤ g (0, 0) := Finset.le_sup' (fun h : (ℝ × ℝ) × ℝ => dot2D h.1 (0, 0) / h.2) hh₀
  have hg_homog : ∀ (t : ℝ) (p : ℝ × ℝ), 0 ≤ t → g (t • p) = t * g p := by
    intro t p ht
    have hscale : ∀ h : (ℝ × ℝ) × ℝ, dot2D h.1 (t • p) / h.2 = t * (dot2D h.1 p / h.2) := by
      intro h
      change (h.1.1 * (t * p.1) + h.1.2 * (t * p.2)) / h.2 = t * ((h.1.1 * p.1 + h.1.2 * p.2) / h.2)
      ring
    apply le_antisymm
    · dsimp only [g]
      rw [Finset.sup'_le_iff]
      intro h hh
      rw [hscale h]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun h' : (ℝ × ℝ) × ℝ => dot2D h'.1 p / h'.2) hh) ht
    · obtain ⟨h_star, hh_star, h_eq⟩ :=
        Finset.exists_mem_eq_sup' h_ne (fun h : (ℝ × ℝ) × ℝ => dot2D h.1 p / h.2)
      calc t * g p = t * (dot2D h_star.1 p / h_star.2) := by dsimp only [g]; rw [h_eq]
        _ = dot2D h_star.1 (t • p) / h_star.2 := (hscale h_star).symm
        _ ≤ g (t • p) := Finset.le_sup' (fun h' : (ℝ × ℝ) × ℝ => dot2D h'.1 (t • p) / h'.2) hh_star
  have hMax_pos : ∀ p : ℝ × ℝ, p ≠ (0, 0) → 0 < max (|p.1|) (|p.2|) := by
    intro p hp
    have hnonneg : 0 ≤ max (|p.1|) (|p.2|) := le_trans (abs_nonneg p.1) (le_max_left _ _)
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exfalso
      have h1 : |p.1| ≤ 0 := le_trans (le_max_left _ _) (le_of_eq hzero.symm)
      have h2 : |p.2| ≤ 0 := le_trans (le_max_right _ _) (le_of_eq hzero.symm)
      have hp1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg p.1))
      have hp2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg p.2))
      exact hp (Prod.ext hp1 hp2)
  have hMax_smul : ∀ (c : ℝ) (p : ℝ × ℝ), 0 ≤ c →
      max (|(c • p).1|) (|(c • p).2|) = c * max (|p.1|) (|p.2|) := by
    intro c p hc
    change max (|c * p.1|) (|c * p.2|) = c * max (|p.1|) (|p.2|)
    rw [abs_mul, abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg (|p.1|) (|p.2|) hc]
  have hg_pos_bound : ∀ p : ℝ × ℝ, p ≠ (0, 0) → max (|p.1|) (|p.2|) / 2 < g p := by
    intro p hp
    let M : ℝ := max (|p.1|) (|p.2|)
    have hM_pos : 0 < M := hMax_pos p hp
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hc_pos : 0 < 2 / M := div_pos (by norm_num) hM_pos
    let q : ℝ × ℝ := (2 / M) • p
    have hq_max : max (|q.1|) (|q.2|) = 2 := by
      dsimp only [q]
      rw [hMax_smul (2 / M) p (le_of_lt hc_pos)]
      exact div_mul_cancel₀ 2 hM_ne
    have hq_not_P : q ∉ P_2D := by
      intro hqP
      obtain ⟨hq1, hq2⟩ := hBound q hqP
      have hlt : max (|q.1|) (|q.2|) < 2 := max_lt hq1 hq2
      linarith
    have h1_lt_gq : 1 < g q := not_le.mp (mt (hP_iff q).mpr hq_not_P)
    have hgq_eq : g q = (2 / M) * g p := hg_homog (2 / M) p (le_of_lt hc_pos)
    rw [hgq_eq] at h1_lt_gq
    have hmul : (M / 2) * 1 < (M / 2) * ((2 / M) * g p) :=
      mul_lt_mul_of_pos_left h1_lt_gq (div_pos hM_pos (by norm_num))
    have hrhs : (M / 2) * ((2 / M) * g p) = g p := by
      calc (M / 2) * ((2 / M) * g p)
          = (M * (2 / M) / 2) * g p := by ring
        _ = (2 / 2) * g p := by rw [mul_div_cancel₀ 2 hM_ne]
        _ = g p := by ring
    linarith
  let B_sq : Set (ℝ × ℝ) := {w : ℝ × ℝ | max (|w.1|) (|w.2|) = 1}
  have hPre_Bsq : IsPreconnected B_sq := by
    let I : Set ℝ := Set.Icc (-1 : ℝ) 1
    let E₁ : Set (ℝ × ℝ) := (fun t : ℝ => ((1 : ℝ), t)) '' I
    let N₁ : Set (ℝ × ℝ) := (fun t : ℝ => (t, (1 : ℝ))) '' I
    let W₁ : Set (ℝ × ℝ) := (fun t : ℝ => ((-1 : ℝ), t)) '' I
    let S₁ : Set (ℝ × ℝ) := (fun t : ℝ => (t, (-1 : ℝ))) '' I
    have hPE : IsPreconnected E₁ :=
      isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
    have hPN : IsPreconnected N₁ :=
      isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn
    have hPW : IsPreconnected W₁ :=
      isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
    have hPS : IsPreconnected S₁ :=
      isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn
    have hEN : IsPreconnected (E₁ ∪ N₁) := by
      refine hPE.union ((1 : ℝ), (1 : ℝ)) ?_ ?_ hPN
      · exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
      · exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hENW : IsPreconnected ((E₁ ∪ N₁) ∪ W₁) := by
      refine hEN.union ((-1 : ℝ), (1 : ℝ)) ?_ ?_ hPW
      · exact Or.inr ⟨-1, ⟨by norm_num, by norm_num⟩, rfl⟩
      · exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hENWS : IsPreconnected (((E₁ ∪ N₁) ∪ W₁) ∪ S₁) := by
      refine hENW.union ((-1 : ℝ), (-1 : ℝ)) ?_ ?_ hPS
      · exact Or.inr ⟨-1, ⟨by norm_num, by norm_num⟩, rfl⟩
      · exact ⟨-1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hEq_Bsq : B_sq = (((E₁ ∪ N₁) ∪ W₁) ∪ S₁) := by
      ext w
      constructor
      · intro hw
        have hw_eq : max (|w.1|) (|w.2|) = 1 := hw
        have hw1_abs : |w.1| ≤ 1 := by rw [← hw_eq]; exact le_max_left _ _
        have hw2_abs : |w.2| ≤ 1 := by rw [← hw_eq]; exact le_max_right _ _
        have hw1_I : w.1 ∈ I := abs_le.mp hw1_abs
        have hw2_I : w.2 ∈ I := abs_le.mp hw2_abs
        rcases max_choice (|w.1|) (|w.2|) with h1 | h2
        · have habs1 : |w.1| = 1 := by linarith
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs1 with hw1 | hw1
          · exact Or.inl (Or.inl (Or.inl ⟨w.2, hw2_I, Prod.ext hw1.symm rfl⟩))
          · exact Or.inl (Or.inr ⟨w.2, hw2_I, Prod.ext hw1.symm rfl⟩)
        · have habs2 : |w.2| = 1 := by linarith
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs2 with hw2 | hw2
          · exact Or.inl (Or.inl (Or.inr ⟨w.1, hw1_I, Prod.ext rfl hw2.symm⟩))
          · exact Or.inr ⟨w.1, hw1_I, Prod.ext rfl hw2.symm⟩
      · rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        · change max (|(1 : ℝ)|) (|t|) = 1
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
          exact max_eq_left (abs_le.mpr ht)
        · change max (|t|) (|(1 : ℝ)|) = 1
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
          exact max_eq_right (abs_le.mpr ht)
        · change max (|(-1 : ℝ)|) (|t|) = 1
          have h1 : |(-1 : ℝ)| = 1 := by norm_num
          rw [h1]
          exact max_eq_left (abs_le.mpr ht)
        · change max (|t|) (|(-1 : ℝ)|) = 1
          have h1 : |(-1 : ℝ)| = 1 := by norm_num
          rw [h1]
          exact max_eq_right (abs_le.mpr ht)
    rw [hEq_Bsq]
    exact hENWS
  have hg_Bsq : ∀ w ∈ B_sq, 1 / 2 < g w := by
    intro w hw
    have hw_max : max (|w.1|) (|w.2|) = 1 := hw
    have hw_ne : w ≠ (0, 0) := by
      intro h0
      rw [h0] at hw_max
      norm_num at hw_max
    have hlt := hg_pos_bound w hw_ne
    rwa [hw_max] at hlt
  let ρ : ℝ × ℝ → ℝ × ℝ := fun w => (1 / g w) • w
  have hContOn_ρ : ContinuousOn ρ B_sq := by
    refine (continuousOn_const.div hCont_g.continuousOn ?_).smul continuousOn_id
    intro w hw
    exact ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hg_Bsq w hw))
  have hImg_ρ : ρ '' B_sq = B_2D := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hgw_pos : 0 < g w := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hg_Bsq w hw)
      rw [hB_iff]
      dsimp only [ρ]
      rw [hg_homog (1 / g w) w (le_of_lt (one_div_pos.mpr hgw_pos))]
      exact one_div_mul_cancel (ne_of_gt hgw_pos)
    · intro hp
      have hgp : g p = 1 := (hB_iff p).mp hp
      have hp_ne : p ≠ (0, 0) := by
        intro h0
        rw [h0, hg_zero] at hgp
        norm_num at hgp
      let M : ℝ := max (|p.1|) (|p.2|)
      have hM_pos : 0 < M := hMax_pos p hp_ne
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let w : ℝ × ℝ := (1 / M) • p
      have hw_Bsq : w ∈ B_sq := by
        change max (|w.1|) (|w.2|) = 1
        dsimp only [w]
        rw [hMax_smul (1 / M) p (le_of_lt (one_div_pos.mpr hM_pos))]
        exact one_div_mul_cancel hM_ne
      have hgw : g w = 1 / M := by
        dsimp only [w]
        rw [hg_homog (1 / M) p (le_of_lt (one_div_pos.mpr hM_pos)), hgp, mul_one]
      refine ⟨w, hw_Bsq, ?_⟩
      dsimp only [ρ]
      rw [hgw, one_div_one_div]
      dsimp only [w]
      rw [smul_smul, mul_one_div_cancel hM_ne, one_smul]
  have h10_Bsq : ((1 : ℝ), (0 : ℝ)) ∈ B_sq := by
    change max (|(1 : ℝ)|) (|(0 : ℝ)|) = 1
    norm_num
  have hNe_B : B_2D.Nonempty := by
    rw [← hImg_ρ]
    exact ⟨ρ (1, 0), Set.mem_image_of_mem ρ h10_Bsq⟩
  have hPre_B : IsPreconnected B_2D := by
    rw [← hImg_ρ]
    exact hPre_Bsq.image ρ hContOn_ρ
  let D_ext : Set (ℝ × (ℝ × ℝ)) := Set.Ioc (0 : ℝ) 1 ×ˢ B_sq
  have hPre_Dext : IsPreconnected D_ext := isPreconnected_Ioc.prod hPre_Bsq
  let Φ_ext : ℝ × (ℝ × ℝ) → ℝ × ℝ :=
    fun q => ((1 - q.1) * (1 / g q.2) + 4 * q.1) • q.2
  have hContOn_Φext : ContinuousOn Φ_ext D_ext := by
    have hCont_gq : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => g q.2) D_ext :=
      (hCont_g.comp continuous_snd).continuousOn
    have hNe_gq : ∀ q ∈ D_ext, g q.2 ≠ 0 := by
      intro q hq
      exact ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hg_Bsq q.2 hq.2))
    have hCont_coef : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (1 - q.1) * (1 / g q.2) + 4 * q.1) D_ext :=
      ((continuousOn_const.sub continuousOn_fst).mul
        (continuousOn_const.div hCont_gq hNe_gq)).add
        (continuousOn_const.mul continuousOn_fst)
    exact hCont_coef.smul continuousOn_snd
  have hImg_Φext : Φ_ext '' D_ext = closedSquare2 4 \ P_2D := by
    ext p
    constructor
    · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hs_pos : 0 < s := hs.1
      have hs_le : s ≤ 1 := hs.2
      have hgw_half : 1 / 2 < g w := hg_Bsq w hw
      have hgw_pos : 0 < g w := lt_trans (by norm_num) hgw_half
      let r_w : ℝ := 1 / g w
      have hrw_pos : 0 < r_w := one_div_pos.mpr hgw_pos
      have hrw_lt2 : r_w < 2 := (div_lt_iff₀ hgw_pos).mpr (by linarith)
      let τ : ℝ := (1 - s) * r_w + 4 * s
      have hτ_gt : r_w < τ := by
        have hdiff : τ - r_w = s * (4 - r_w) := by dsimp only [τ]; ring
        have hpos : 0 < s * (4 - r_w) := mul_pos hs_pos (by linarith)
        linarith
      have hτ_pos : 0 < τ := lt_trans hrw_pos hτ_gt
      have hτ_le4 : τ ≤ 4 := by
        have hdiff : 4 - τ = (1 - s) * (4 - r_w) := by dsimp only [τ]; ring
        have hnonneg : 0 ≤ (1 - s) * (4 - r_w) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hw_max : max (|w.1|) (|w.2|) = 1 := hw
      have hw1_le : |w.1| ≤ 1 := by rw [← hw_max]; exact le_max_left _ _
      have hw2_le : |w.2| ≤ 1 := by rw [← hw_max]; exact le_max_right _ _
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change |τ * w.1| ≤ 4
        rw [abs_mul, abs_of_pos hτ_pos]
        calc τ * |w.1| ≤ τ * 1 := mul_le_mul_of_nonneg_left hw1_le (le_of_lt hτ_pos)
          _ = τ := mul_one τ
          _ ≤ 4 := hτ_le4
      · change |τ * w.2| ≤ 4
        rw [abs_mul, abs_of_pos hτ_pos]
        calc τ * |w.2| ≤ τ * 1 := mul_le_mul_of_nonneg_left hw2_le (le_of_lt hτ_pos)
          _ = τ := mul_one τ
          _ ≤ 4 := hτ_le4
      · intro hp_in
        have hg_le1 : g (τ • w) ≤ 1 := (hP_iff (τ • w)).mp hp_in
        have hg_gt1 : 1 < g (τ • w) := by
          rw [hg_homog τ w (le_of_lt hτ_pos)]
          calc (1 : ℝ) = r_w * g w := (one_div_mul_cancel (ne_of_gt hgw_pos)).symm
            _ < τ * g w := mul_lt_mul_of_pos_right hτ_gt hgw_pos
        linarith
    · intro hp
      rcases hp with ⟨⟨hp1, hp2⟩, hp_not_P⟩
      have h1_lt_gp : 1 < g p := not_le.mp (mt (hP_iff p).mpr hp_not_P)
      have hp_ne : p ≠ (0, 0) := by
        intro h0
        rw [h0, hg_zero] at h1_lt_gp
        norm_num at h1_lt_gp
      let M : ℝ := max (|p.1|) (|p.2|)
      have hM_pos : 0 < M := hMax_pos p hp_ne
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have hM_le4 : M ≤ 4 := max_le hp1 hp2
      let w : ℝ × ℝ := (1 / M) • p
      have hw_Bsq : w ∈ B_sq := by
        change max (|w.1|) (|w.2|) = 1
        dsimp only [w]
        rw [hMax_smul (1 / M) p (le_of_lt (one_div_pos.mpr hM_pos))]
        exact one_div_mul_cancel hM_ne
      have hMw : M • w = p := by
        dsimp only [w]
        rw [smul_smul, mul_one_div_cancel hM_ne, one_smul]
      have hgw_half : 1 / 2 < g w := hg_Bsq w hw_Bsq
      have hgw_pos : 0 < g w := lt_trans (by norm_num) hgw_half
      let r_w : ℝ := 1 / g w
      have hrw_lt2 : r_w < 2 := (div_lt_iff₀ hgw_pos).mpr (by linarith)
      have h4_sub_pos : 0 < 4 - r_w := by linarith
      have hrw_lt_M : r_w < M := by
        have hgp_eq : g p = M * g w := by
          rw [← hMw, hg_homog M w (le_of_lt hM_pos)]
        rw [hgp_eq] at h1_lt_gp
        exact (div_lt_iff₀ hgw_pos).mpr (by linarith)
      let s : ℝ := (M - r_w) / (4 - r_w)
      have hs_pos : 0 < s := div_pos (by linarith) h4_sub_pos
      have hs_le1 : s ≤ 1 := (div_le_one h4_sub_pos).mpr (by linarith)
      refine ⟨(s, w), ⟨⟨hs_pos, hs_le1⟩, hw_Bsq⟩, ?_⟩
      dsimp only [Φ_ext]
      have hcoef : (1 - s) * r_w + 4 * s = M := by
        calc (1 - s) * r_w + 4 * s
            = r_w + s * (4 - r_w) := by ring
          _ = r_w + (M - r_w) := by
              dsimp only [s]
              rw [div_mul_cancel₀ (M - r_w) (ne_of_gt h4_sub_pos)]
          _ = M := by ring
      change ((1 - s) * r_w + 4 * s) • w = p
      rw [hcoef, hMw]
  have hPre_out : IsPreconnected (closedSquare2 4 \ P_2D) := by
    rw [← hImg_Φext]
    exact hPre_Dext.image Φ_ext hContOn_Φext
  exact ⟨hP_sub4, hU_subP, h00_U, hPre_U, hNe_B, hPre_B, hBound_B, h40_out, hPre_out⟩


theorem csus_dr_planar_bdry_one_regular_simple_poly : ∀ (S : List AnnTri3) (B_2D : Set (ℝ × ℝ)),
      IsOrientedTriSurf2 S →
      (∀ u ∈ annSurfCarrier S, u 1 = 0) →
      B_2D.Nonempty →
      IsPreconnected B_2D →
      (∀ p ∈ B_2D, |p.1| < 2 ∧ |p.2| < 2) →
      annBdryCarrier S = {u : R3 | u 1 = 0 ∧ (u 0, u 2) ∈ B_2D} →
      ∃ Q : List (ℝ × ℝ),
        IsSimplePoly2D Q ∧
        (∀ q ∈ Q, |q.1| < 4 ∧ |q.2| < 4) ∧
        polyEdgeSet2D Q = B_2D :=
by
  classical
  intro S B_2D hOri _hPlanar hNe_B hPre_B hBound_B hBdry_eq
  obtain ⟨_hS_nd, _hDir_nd, hNonColl, hInter, hFans⟩ := hOri

  
  have hTriDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      refine hNonColl t ht ((collinear_pair ℝ t.2.1 t.2.2).subset ?_)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl h12
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro h23
      refine hNonColl t ht ((collinear_pair ℝ t.1 t.2.2).subset ?_)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h23
      · exact Or.inr rfl
    · intro h31
      refine hNonColl t ht ((collinear_pair ℝ t.1 t.2.1).subset ?_)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl h31

  let triFinset : AnnTri3 → Finset R3 := fun t => {t.1, t.2.1, t.2.2}
  have hAffTri : ∀ t ∈ S, AffineIndependent ℝ (Subtype.val : triFinset t → R3) := by
    intro t ht
    have hAffVec : AffineIndependent ℝ ![t.1, t.2.1, t.2.2] :=
      (affineIndependent_iff_not_collinear_set (k := ℝ)).mpr (hNonColl t ht)
    let idx : triFinset t → Fin 3 := fun x =>
      if x.1 = t.1 then 0 else if x.1 = t.2.1 then 1 else 2
    have hComp : ∀ z : triFinset t, ![t.1, t.2.1, t.2.2] (idx z) = z.1 := by
      rintro ⟨x, hx⟩
      simp only [triFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      by_cases h1 : x = t.1
      · simp only [idx, h1, ↓reduceIte]; rfl
      · by_cases h2 : x = t.2.1
        · simp only [idx, h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]; rfl
        · simp only [idx, h1, h2, ↓reduceIte]
          rcases hx with rfl | rfl | rfl
          · exact absurd rfl h1
          · exact absurd rfl h2
          · rfl
    have hInj : Function.Injective idx := by
      intro x y hxy
      apply Subtype.ext
      calc x.1 = ![t.1, t.2.1, t.2.2] (idx x) := (hComp x).symm
        _ = ![t.1, t.2.1, t.2.2] (idx y) := by rw [hxy]
        _ = y.1 := hComp y
    have hFun : ![t.1, t.2.1, t.2.2] ∘ ⇑(⟨idx, hInj⟩ : triFinset t ↪ Fin 3) =
        (Subtype.val : triFinset t → R3) :=
      funext fun z => hComp z
    have hRes := AffineIndependent.comp_embedding ⟨idx, hInj⟩ hAffVec
    rwa [hFun] at hRes

  have hSegInter : ∀ e₁ ∈ annDirEdges S, ∀ e₂ ∈ annDirEdges S,
      segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 =
        convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2}) := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨t₁, ht₁, he₁_t⟩ := List.mem_flatMap.mp he₁
    obtain ⟨t₂, ht₂, he₂_t⟩ := List.mem_flatMap.mp he₂
    let s₁ : Finset R3 := triFinset t₁
    let s₂ : Finset R3 := triFinset t₂
    let f₁ : Finset R3 := {e₁.1, e₁.2}
    let f₂ : Finset R3 := {e₂.1, e₂.2}
    have hf₁ : f₁ ⊆ s₁ := by
      intro x hx
      simp only [f₁, s₁, triFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      simp only [List.mem_cons] at he₁_t
      rcases he₁_t with rfl | rfl | rfl | hnil
      · rcases hx with rfl | rfl <;> tauto
      · rcases hx with rfl | rfl <;> tauto
      · rcases hx with rfl | rfl <;> tauto
      · cases hnil
    have hf₂ : f₂ ⊆ s₂ := by
      intro x hx
      simp only [f₂, s₂, triFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      simp only [List.mem_cons] at he₂_t
      rcases he₂_t with rfl | rfl | rfl | hnil
      · rcases hx with rfl | rfl <;> tauto
      · rcases hx with rfl | rfl <;> tauto
      · rcases hx with rfl | rfl <;> tauto
      · cases hnil
    have hCoe_s₁ : (↑s₁ : Set R3) = {t₁.1, t₁.2.1, t₁.2.2} := by simp [s₁, triFinset]
    have hCoe_s₂ : (↑s₂ : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} := by simp [s₂, triFinset]
    have hCoe_f₁ : (↑f₁ : Set R3) = {e₁.1, e₁.2} := by simp [f₁]
    have hCoe_f₂ : (↑f₂ : Set R3) = {e₂.1, e₂.2} := by simp [f₂]
    have hSeg₁ : segment ℝ e₁.1 e₁.2 = convexHull ℝ (↑f₁ : Set R3) := by
      rw [hCoe_f₁, convexHull_pair]
    have hSeg₂ : segment ℝ e₂.1 e₂.2 = convexHull ℝ (↑f₂ : Set R3) := by
      rw [hCoe_f₂, convexHull_pair]
    have hSub₁ : convexHull ℝ (↑f₁ : Set R3) ⊆ annTriSet t₁ := by
      unfold annTriSet
      rw [← hCoe_s₁]
      exact convexHull_mono (Finset.coe_subset.mpr hf₁)
    have hSub₂ : convexHull ℝ (↑f₂ : Set R3) ⊆ annTriSet t₂ := by
      unfold annTriSet
      rw [← hCoe_s₂]
      exact convexHull_mono (Finset.coe_subset.mpr hf₂)
    have hSetAbsorb :
        convexHull ℝ (↑f₁ : Set R3) ∩ convexHull ℝ (↑f₂ : Set R3) =
          (convexHull ℝ (↑f₁ : Set R3) ∩ (annTriSet t₁ ∩ annTriSet t₂)) ∩
            convexHull ℝ (↑f₂ : Set R3) := by
      ext x
      simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨hx1, hx2⟩ => ⟨⟨hx1, hSub₁ hx1, hSub₂ hx2⟩, hx2⟩,
             fun ⟨⟨hx1, _⟩, hx2⟩ => ⟨hx1, hx2⟩⟩
    have hTriInter : annTriSet t₁ ∩ annTriSet t₂ = convexHull ℝ (↑(s₁ ∩ s₂) : Set R3) := by
      rw [hInter t₁ ht₁ t₂ ht₂, ← hCoe_s₁, ← hCoe_s₂, ← Finset.coe_inter]
    have hStep₁ :
        convexHull ℝ (↑f₁ : Set R3) ∩ convexHull ℝ (↑(s₁ ∩ s₂) : Set R3) =
          convexHull ℝ (↑(f₁ ∩ (s₁ ∩ s₂)) : Set R3) := by
      dsimp only [s₁]
      rw [← (hAffTri t₁ ht₁).convexHull_inter hf₁ Finset.inter_subset_left, ← Finset.coe_inter]
    have hf₁s₁₂ : f₁ ∩ (s₁ ∩ s₂) ⊆ s₂ :=
      fun x hx => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2
    have hStep₂ :
        convexHull ℝ (↑(f₁ ∩ (s₁ ∩ s₂)) : Set R3) ∩ convexHull ℝ (↑f₂ : Set R3) =
          convexHull ℝ (↑((f₁ ∩ (s₁ ∩ s₂)) ∩ f₂) : Set R3) := by
      dsimp only [s₂]
      rw [← (hAffTri t₂ ht₂).convexHull_inter hf₁s₁₂ hf₂, ← Finset.coe_inter]
    have hFinEq : (f₁ ∩ (s₁ ∩ s₂)) ∩ f₂ = f₁ ∩ f₂ := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨hx1, _⟩, hx2⟩ => ⟨hx1, hx2⟩,
             fun ⟨hx1, hx2⟩ => ⟨⟨hx1, hf₁ hx1, hf₂ hx2⟩, hx2⟩⟩
    rw [hSeg₁, hSeg₂, hSetAbsorb, hTriInter, hStep₁, hStep₂, hFinEq,
        Finset.coe_inter, hCoe_f₁, hCoe_f₂]

  
  let B : List (R3 × R3) := annBdryEdges S
  have hMemB : ∀ e : R3 × R3, e ∈ B ↔ e ∈ annDirEdges S ∧ (e.2, e.1) ∉ annDirEdges S := by
    intro e
    simp only [B, annBdryEdges, List.mem_filter]
    exact ⟨fun ⟨he, hd⟩ => ⟨he, @of_decide_eq_true _ (Classical.propDecidable _) hd⟩,
           fun ⟨he, hnot⟩ => ⟨he, @decide_eq_true _ (Classical.propDecidable _) hnot⟩⟩

  have hMemVerts : ∀ v : R3, v ∈ annSurfVerts S ↔
      ∃ t ∈ S, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hv⟩
      refine ⟨t, ht, ?_⟩
      simp only [List.mem_cons] at hv
      rcases hv with rfl | rfl | rfl | hnil
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · cases hnil
    · rintro ⟨t, ht, rfl | rfl | rfl⟩
      · exact ⟨t, ht, List.Mem.head _⟩
      · exact ⟨t, ht, List.Mem.tail _ (List.Mem.head _)⟩
      · exact ⟨t, ht, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩

  have hB_ne : ∀ {e : R3 × R3}, e ∈ B → e.1 ≠ e.2 := by
    intro e he
    obtain ⟨t, ht, he_t⟩ := List.mem_flatMap.mp ((hMemB e).mp he).1
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    simp only [List.mem_cons] at he_t
    rcases he_t with rfl | rfl | rfl | hnil
    · exact h12
    · exact h23
    · exact h31
    · cases hnil

  have hB_verts : ∀ {e : R3 × R3}, e ∈ B → e.1 ∈ annSurfVerts S ∧ e.2 ∈ annSurfVerts S := by
    intro e he
    obtain ⟨t, ht, he_t⟩ := List.mem_flatMap.mp ((hMemB e).mp he).1
    rw [hMemVerts, hMemVerts]
    simp only [List.mem_cons] at he_t
    rcases he_t with rfl | rfl | rfl | hnil
    · exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    · exact ⟨⟨t, ht, Or.inr (Or.inr rfl)⟩, ⟨t, ht, Or.inl rfl⟩⟩
    · cases hnil

  have hB_antisym : ∀ {e : R3 × R3}, e ∈ B → (e.2, e.1) ∉ B := by
    intro e he hrev
    exact ((hMemB (e.2, e.1)).mp hrev).2 ((hMemB e).mp he).1

  have hArrow_iff : ∀ (v : R3) (t : AnnTri3) (p : R3 × R3),
      (if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
       else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
       else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
       else none) = some p ↔
      (v = t.1 ∧ p = (t.2.1, t.2.2)) ∨
      (v ≠ t.1 ∧ v = t.2.1 ∧ p = (t.2.2, t.1)) ∨
      (v ≠ t.1 ∧ v ≠ t.2.1 ∧ v = t.2.2 ∧ p = (t.1, t.2.1)) := by
    intro v t p
    by_cases h1 : v = t.1
    · rw [@decide_eq_true _ (Classical.propDecidable _) h1]
      simp only [↓reduceIte, Option.some.injEq]
      exact ⟨fun h => Or.inl ⟨h1, h.symm⟩, fun h => by
        rcases h with ⟨_, hEq⟩ | ⟨hn1, _⟩ | ⟨hn1, _⟩
        · exact hEq.symm
        · exact absurd h1 hn1
        · exact absurd h1 hn1⟩
    · rw [@decide_eq_false _ (Classical.propDecidable _) h1]
      by_cases h2 : v = t.2.1
      · rw [@decide_eq_true _ (Classical.propDecidable _) h2]
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        exact ⟨fun h => Or.inr (Or.inl ⟨h1, h2, h.symm⟩), fun h => by
          rcases h with ⟨hv1, _⟩ | ⟨_, _, hEq⟩ | ⟨_, hn2, _⟩
          · exact absurd hv1 h1
          · exact hEq.symm
          · exact absurd h2 hn2⟩
      · rw [@decide_eq_false _ (Classical.propDecidable _) h2]
        by_cases h3 : v = t.2.2
        · rw [@decide_eq_true _ (Classical.propDecidable _) h3]
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
          exact ⟨fun h => Or.inr (Or.inr ⟨h1, h2, h3, h.symm⟩), fun h => by
            rcases h with ⟨hv1, _⟩ | ⟨_, hv2, _⟩ | ⟨_, _, _, hEq⟩
            · exact absurd hv1 h1
            · exact absurd hv2 h2
            · exact hEq.symm⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) h3]
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
          rintro (⟨hv1, _⟩ | ⟨_, hv2, _⟩ | ⟨_, _, hv3, _⟩)
          · exact h1 hv1
          · exact h2 hv2
          · exact h3 hv3

  have hDirOut : ∀ v w : R3, (v, w) ∈ annDirEdges S ↔ ∃ y : R3, (w, y) ∈ annLinkArrows S v := by
    intro v w
    simp only [annDirEdges, List.mem_flatMap, annLinkArrows, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hvw⟩
      obtain ⟨h12, h23, h31⟩ := hTriDist t ht
      simp only [List.mem_cons] at hvw
      rcases hvw with hEq | hEq | hEq | hnil
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.2.2, t, ht, ?_⟩
        rw [hArrow_iff]; exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.1, t, ht, ?_⟩
        rw [hArrow_iff]; exact Or.inr (Or.inl ⟨h12.symm, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.2.1, t, ht, ?_⟩
        rw [hArrow_iff]; exact Or.inr (Or.inr ⟨h31, h23.symm, rfl, rfl⟩)
      · cases hnil
    · rintro ⟨y, t, ht, hArr⟩
      rw [hArrow_iff] at hArr
      refine ⟨t, ht, ?_⟩
      rcases hArr with ⟨rfl, hEq⟩ | ⟨_, rfl, hEq⟩ | ⟨_, _, rfl, hEq⟩
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
        exact List.Mem.head _
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
        exact List.Mem.tail _ (List.Mem.head _)
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

  have hDirIn : ∀ v w : R3, (w, v) ∈ annDirEdges S ↔ ∃ z : R3, (z, w) ∈ annLinkArrows S v := by
    intro v w
    simp only [annDirEdges, List.mem_flatMap, annLinkArrows, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hwv⟩
      obtain ⟨h12, h23, h31⟩ := hTriDist t ht
      simp only [List.mem_cons] at hwv
      rcases hwv with hEq | hEq | hEq | hnil
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.2.2, t, ht, ?_⟩
        rw [hArrow_iff]; exact Or.inr (Or.inl ⟨h12.symm, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.1, t, ht, ?_⟩
        rw [hArrow_iff]; exact Or.inr (Or.inr ⟨h31, h23.symm, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.2.1, t, ht, ?_⟩
        rw [hArrow_iff]; exact Or.inl ⟨rfl, rfl⟩
      · cases hnil
    · rintro ⟨z, t, ht, hArr⟩
      rw [hArrow_iff] at hArr
      refine ⟨t, ht, ?_⟩
      rcases hArr with ⟨rfl, hEq⟩ | ⟨_, rfl, hEq⟩ | ⟨_, _, rfl, hEq⟩
      · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
        exact List.Mem.head _
      · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
        exact List.Mem.tail _ (List.Mem.head _)

  have hFanDichotomy : ∀ v ∈ annSurfVerts S,
      (∀ w : R3, (v, w) ∉ B ∧ (w, v) ∉ B) ∨
      (∃ u_out u_in : R3,
        (∀ w : R3, (v, w) ∈ B ↔ w = u_out) ∧
        (∀ w : R3, (w, v) ∈ B ↔ w = u_in)) := by
    intro v hv
    obtain ⟨us, hus_nd, _hv_not, hBranch⟩ := hFans v hv
    rcases hBranch with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
    · left
      intro w
      refine ⟨?_, ?_⟩
      · intro hvwB
        obtain ⟨hvw_dir, hwv_not⟩ := (hMemB (v, w)).mp hvwB
        obtain ⟨y, hy⟩ := (hDirOut v w).mp hvw_dir
        rw [hPerm.mem_iff, List.mem_map] at hy
        obtain ⟨i, _, hi_eq⟩ := hy
        have hw_eq : us[i.val]'i.isLt = w := (Prod.mk.inj hi_eq).1
        let prev : Fin us.length :=
          ⟨if i.val = 0 then us.length - 1 else i.val - 1, by split_ifs <;> omega⟩
        have hprev_mod : (prev.val + 1) % us.length = i.val := by
          dsimp only [prev]
          split_ifs with h0
          · rw [show us.length - 1 + 1 = us.length by omega, Nat.mod_self, h0]
          · rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hIn_cyc : (us[prev.val]'prev.isLt, w) ∈ annLinkArrows S v := by
          rw [hPerm.mem_iff, List.mem_map]
          refine ⟨prev, List.mem_finRange prev, Prod.ext rfl ?_⟩
          simpa only [hprev_mod] using hw_eq
        exact hwv_not ((hDirIn v w).mpr ⟨us[prev.val]'prev.isLt, hIn_cyc⟩)
      · intro hwvB
        obtain ⟨hwv_dir, hvw_not⟩ := (hMemB (w, v)).mp hwvB
        obtain ⟨z, hz⟩ := (hDirIn v w).mp hwv_dir
        rw [hPerm.mem_iff, List.mem_map] at hz
        obtain ⟨i, _, hi_eq⟩ := hz
        have hw_eq : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = w :=
          (Prod.mk.inj hi_eq).2
        let nxt : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ (by omega)⟩
        have hOut_cyc :
            (w, us[(nxt.val + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈ annLinkArrows S v := by
          rw [hPerm.mem_iff, List.mem_map]
          exact ⟨nxt, List.mem_finRange nxt, Prod.ext hw_eq rfl⟩
        exact hvw_not ((hDirOut v w).mpr ⟨_, hOut_cyc⟩)
    · right
      refine ⟨us[0]'(by omega), us[us.length - 1]'(by omega), ?_, ?_⟩
      · intro w
        constructor
        · intro hvwB
          obtain ⟨hvw_dir, hwv_not⟩ := (hMemB (v, w)).mp hvwB
          obtain ⟨y, hy⟩ := (hDirOut v w).mp hvw_dir
          rw [hPerm.mem_iff, List.mem_map] at hy
          obtain ⟨i, _, hi_eq⟩ := hy
          have hw_eq : us[i.val]'(by omega) = w := (Prod.mk.inj hi_eq).1
          by_cases hi0 : i.val = 0
          · simpa only [hi0] using hw_eq.symm
          · exfalso
            let prev : Fin (us.length - 1) := ⟨i.val - 1, by omega⟩
            have hIn_lin : (us[prev.val]'(by omega), w) ∈ annLinkArrows S v := by
              rw [hPerm.mem_iff, List.mem_map]
              refine ⟨prev, List.mem_finRange prev, Prod.ext rfl ?_⟩
              have hp1 : prev.val + 1 = i.val := by dsimp only [prev]; omega
              simpa only [hp1] using hw_eq
            exact hwv_not ((hDirIn v w).mpr ⟨_, hIn_lin⟩)
        · rintro rfl
          rw [hMemB]
          refine ⟨?_, ?_⟩
          · rw [hDirOut]
            let i₀ : Fin (us.length - 1) := ⟨0, by omega⟩
            refine ⟨us[1]'(by omega), ?_⟩
            rw [hPerm.mem_iff, List.mem_map]
            exact ⟨i₀, List.mem_finRange i₀, rfl⟩
          · intro hRev
            obtain ⟨z, hz⟩ := (hDirIn v (us[0]'(by omega))).mp hRev
            rw [hPerm.mem_iff, List.mem_map] at hz
            obtain ⟨j, _, hj_eq⟩ := hz
            have hIdxEq : j.val + 1 = 0 :=
              (hus_nd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp (Prod.mk.inj hj_eq).2
            omega
      · intro w
        constructor
        · intro hwvB
          obtain ⟨hwv_dir, hvw_not⟩ := (hMemB (w, v)).mp hwvB
          obtain ⟨z, hz⟩ := (hDirIn v w).mp hwv_dir
          rw [hPerm.mem_iff, List.mem_map] at hz
          obtain ⟨j, _, hj_eq⟩ := hz
          have hw_eq : us[j.val + 1]'(by omega) = w := (Prod.mk.inj hj_eq).2
          by_cases hj_last : j.val + 1 = us.length - 1
          · simpa only [hj_last] using hw_eq.symm
          · exfalso
            have hj_lt : j.val + 1 < us.length - 1 := by omega
            let nxt : Fin (us.length - 1) := ⟨j.val + 1, hj_lt⟩
            have hOut_lin : (w, us[nxt.val + 1]'(by omega)) ∈ annLinkArrows S v := by
              rw [hPerm.mem_iff, List.mem_map]
              exact ⟨nxt, List.mem_finRange nxt, Prod.ext hw_eq rfl⟩
            exact hvw_not ((hDirOut v w).mpr ⟨_, hOut_lin⟩)
        · rintro rfl
          rw [hMemB]
          refine ⟨?_, ?_⟩
          · rw [hDirIn]
            let j₀ : Fin (us.length - 1) := ⟨us.length - 2, by omega⟩
            refine ⟨us[us.length - 2]'(by omega), ?_⟩
            rw [hPerm.mem_iff, List.mem_map]
            refine ⟨j₀, List.mem_finRange j₀, Prod.ext rfl ?_⟩
            have hj1 : j₀.val + 1 = us.length - 1 := by dsimp only [j₀]; omega
            simp only [hj1]
          · intro hRev
            obtain ⟨y, hy⟩ := (hDirOut v (us[us.length - 1]'(by omega))).mp hRev
            rw [hPerm.mem_iff, List.mem_map] at hy
            obtain ⟨i, _, hi_eq⟩ := hy
            have hIdxEq : i.val = us.length - 1 :=
              (hus_nd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp (Prod.mk.inj hi_eq).1
            omega

  have hOutUniq : ∀ {v w₁ w₂ : R3}, (v, w₁) ∈ B → (v, w₂) ∈ B → w₁ = w₂ := by
    intro v w₁ w₂ h1 h2
    rcases hFanDichotomy v (hB_verts h1).1 with hCyc | ⟨u_out, _, hOut, _⟩
    · exact absurd h1 (hCyc w₁).1
    · exact ((hOut w₁).mp h1).trans ((hOut w₂).mp h2).symm

  have hInUniq : ∀ {u₁ u₂ v : R3}, (u₁, v) ∈ B → (u₂, v) ∈ B → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    rcases hFanDichotomy v (hB_verts h1).2 with hCyc | ⟨_, u_in, _, hIn⟩
    · exact absurd h1 (hCyc u₁).2
    · exact ((hIn u₁).mp h1).trans ((hIn u₂).mp h2).symm

  have hInImpOut : ∀ {u v : R3}, (u, v) ∈ B → ∃ w : R3, (v, w) ∈ B := by
    intro u v huv
    rcases hFanDichotomy v (hB_verts huv).2 with hCyc | ⟨u_out, _, hOut, _⟩
    · exact absurd huv (hCyc u).2
    · exact ⟨u_out, (hOut u_out).mpr rfl⟩

  let V_B : Finset R3 := (B.map Prod.fst).toFinset
  have hMemVB : ∀ v : R3, v ∈ V_B ↔ ∃ w : R3, (v, w) ∈ B := by
    intro v
    simp only [V_B, List.mem_toFinset, List.mem_map, Prod.exists]
    exact ⟨fun ⟨a, b, hab, hEq⟩ => ⟨b, hEq ▸ hab⟩, fun ⟨w, hvw⟩ => ⟨v, w, hvw, rfl⟩⟩

  let nextV : V_B → V_B := fun v =>
    let w := Classical.choose ((hMemVB v.1).mp v.2)
    have hw : (v.1, w) ∈ B := Classical.choose_spec ((hMemVB v.1).mp v.2)
    ⟨w, (hMemVB w).mpr (hInImpOut hw)⟩

  have hNext_edge : ∀ v : V_B, (v.1, (nextV v).1) ∈ B :=
    fun v => Classical.choose_spec ((hMemVB v.1).mp v.2)

  have hNext_eq : ∀ {v w : V_B}, (v.1, w.1) ∈ B → nextV v = w :=
    fun {v _} h => Subtype.ext (hOutUniq (hNext_edge v) h)

  have hNext_inj : Function.Injective nextV := by
    intro v₁ v₂ hEq
    apply Subtype.ext
    have hEdge₂ : (v₂.1, (nextV v₁).1) ∈ B := by
      have hVal : (nextV v₂).1 = (nextV v₁).1 := congrArg Subtype.val hEq.symm
      rw [← hVal]
      exact hNext_edge v₂
    exact hInUniq (hNext_edge v₁) hEdge₂

  
  let ι₀₂ : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 0 p.2
  let π₀₂ : R3 → ℝ × ℝ := fun u => (u 0, u 2)

  have hι_coords : ∀ p : ℝ × ℝ, (ι₀₂ p) 0 = p.1 ∧ (ι₀₂ p) 1 = 0 ∧ (ι₀₂ p) 2 = p.2 := by
    intro p
    refine ⟨?_, ?_, ?_⟩ <;> simp [ι₀₂, BraidClosure.mkR3]

  obtain ⟨p₀, hp₀⟩ := hNe_B
  have hu₀_bdry : ι₀₂ p₀ ∈ annBdryCarrier S := by
    rw [hBdry_eq]
    exact ⟨(hι_coords p₀).2.1, by rw [(hι_coords p₀).1, (hι_coords p₀).2.2]; exact hp₀⟩
  obtain ⟨e₀, he₀_B, _⟩ := hu₀_bdry
  let v₀ : V_B := ⟨e₀.1, (hMemVB e₀.1).mpr ⟨e₀.2, he₀_B⟩⟩

  have hCancel : ∀ {a b : ℕ}, a < b → nextV^[a] v₀ = nextV^[b] v₀ → nextV^[b - a] v₀ = v₀ := by
    intro a b hab hEq
    have hb_eq : b = a + (b - a) := (Nat.add_sub_of_le (le_of_lt hab)).symm
    have hEq' : nextV^[a] (nextV^[b - a] v₀) = nextV^[a] v₀ := by
      rw [← Function.iterate_add_apply nextV a (b - a) v₀, ← hb_eq]
      exact hEq.symm
    exact (hNext_inj.iterate a) hEq'

  have hCard_lt : Fintype.card V_B < Fintype.card (Fin (V_B.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    omega

  obtain ⟨k₁, k₂, hk₁₂, hk_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (V_B.card + 1) => nextV^[k.val] v₀) hCard_lt

  have hex_per : ∃ d : ℕ, 0 < d ∧ nextV^[d] v₀ = v₀ := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hk₁₂) with hlt | hgt
    · exact ⟨k₂.val - k₁.val, by omega, hCancel hlt hk_eq⟩
    · exact ⟨k₁.val - k₂.val, by omega, hCancel hgt hk_eq.symm⟩

  let m : ℕ := Nat.find hex_per
  have hm_pos : 0 < m := (Nat.find_spec hex_per).1
  have hm_per : nextV^[m] v₀ = v₀ := (Nat.find_spec hex_per).2
  have hm_min : ∀ d : ℕ, d < m → ¬ (0 < d ∧ nextV^[d] v₀ = v₀) :=
    fun d hd => @Nat.find_min _ _ hex_per d hd

  have hOrb_inj : ∀ {a b : ℕ}, a < m → b < m → nextV^[a] v₀ = nextV^[b] v₀ → a = b := by
    intro a b ha hb hEq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hm_min (b - a) (by omega) ⟨by omega, hCancel hlt hEq⟩
    · exact hm_min (a - b) (by omega) ⟨by omega, hCancel hgt hEq.symm⟩

  have hm_ne_1 : m ≠ 1 := by
    intro hm1
    have hFix : nextV v₀ = v₀ := by
      have hp := hm_per
      rw [hm1] at hp
      exact hp
    have hSelf : (v₀.1, v₀.1) ∈ B := by
      have hEdge := hNext_edge v₀
      rwa [hFix] at hEdge
    exact hB_ne hSelf rfl

  have hm_ne_2 : m ≠ 2 := by
    intro hm2
    have hPer2 : nextV (nextV v₀) = v₀ := by
      have hp := hm_per
      rw [hm2] at hp
      exact hp
    have hEdge1 : (v₀.1, (nextV v₀).1) ∈ B := hNext_edge v₀
    have hEdge2 : ((nextV v₀).1, v₀.1) ∈ B := by
      have hEdge := hNext_edge (nextV v₀)
      rwa [hPer2] at hEdge
    exact hB_antisym hEdge1 hEdge2

  have hm3 : 3 ≤ m := by omega

  let nextIdx : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  let cyc3 : Fin m → R3 := fun i => (nextV^[i.val] v₀).1
  let C_set : Set R3 := Set.range cyc3

  have hStep_mod : ∀ i : Fin m, nextV (nextV^[i.val] v₀) = nextV^[(nextIdx i).val] v₀ := by
    intro i
    rw [← Function.iterate_succ_apply' nextV i.val v₀]
    dsimp only [nextIdx]
    by_cases hi : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi]
    · have him : i.val + 1 = m := by omega
      change nextV^[i.val + 1] v₀ = nextV^[(i.val + 1) % m] v₀
      rw [him, Nat.mod_self, hm_per]
      rfl

  have hCyc_inj : Function.Injective cyc3 := by
    intro i j hij
    exact Fin.ext (hOrb_inj i.isLt j.isLt (Subtype.ext hij))

  have hCyc_edge : ∀ i : Fin m, (cyc3 i, cyc3 (nextIdx i)) ∈ B := by
    intro i
    dsimp only [cyc3]
    rw [← hStep_mod i]
    exact hNext_edge (nextV^[i.val] v₀)

  have hCyc_closed : ∀ e ∈ B,
      (e.1 ∈ C_set ↔ e.2 ∈ C_set) ∧
      (e.1 ∈ C_set → ∃ i : Fin m, e = (cyc3 i, cyc3 (nextIdx i))) := by
    intro e he
    let u_B : V_B := ⟨e.1, (hMemVB e.1).mpr ⟨e.2, he⟩⟩
    let w_B : V_B := ⟨e.2, (hMemVB e.2).mpr (hInImpOut he)⟩
    have hStep_e : nextV u_B = w_B := hNext_eq he
    have hFwd : e.1 ∈ C_set → ∃ i : Fin m, e = (cyc3 i, cyc3 (nextIdx i)) := by
      rintro ⟨i, hi_eq⟩
      have hu_eq : nextV^[i.val] v₀ = u_B := Subtype.ext hi_eq
      have hw_eq : nextV^[(nextIdx i).val] v₀ = w_B := by
        rw [← hStep_mod i, hu_eq, hStep_e]
      refine ⟨i, Prod.ext hi_eq.symm ?_⟩
      exact (congrArg Subtype.val hw_eq).symm
    refine ⟨⟨?_, ?_⟩, hFwd⟩
    · intro h1
      obtain ⟨i, hi_e⟩ := hFwd h1
      exact ⟨nextIdx i, (Prod.mk.inj hi_e).2.symm⟩
    · rintro ⟨j, hj_eq⟩
      have hw_eq : nextV^[j.val] v₀ = w_B := Subtype.ext hj_eq
      let prevIdx : Fin m := ⟨if j.val = 0 then m - 1 else j.val - 1, by split_ifs <;> omega⟩
      have hNext_prev : nextIdx prevIdx = j := by
        apply Fin.ext
        dsimp only [nextIdx, prevIdx]
        split_ifs with hj0
        · rw [show m - 1 + 1 = m by omega, Nat.mod_self, hj0]
        · rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      have hPrev_step : nextV (nextV^[prevIdx.val] v₀) = nextV u_B := by
        rw [hStep_mod prevIdx, hNext_prev, hw_eq, hStep_e]
      exact ⟨prevIdx, congrArg Subtype.val (hNext_inj hPrev_step)⟩

  have hSegClosed : ∀ a b : R3, IsClosed (segment ℝ a b) := by
    intro a b
    rw [← convexHull_pair]
    exact (((Set.finite_singleton b).insert a).isCompact_convexHull ℝ).isClosed

  let F₁ : Set R3 := ⋃ i : Fin m, segment ℝ (cyc3 i) (cyc3 (nextIdx i))
  let B_rest : Finset (R3 × R3) := B.toFinset.filter (fun e => e.1 ∉ C_set)
  let F₂ : Set R3 := ⋃ e ∈ B_rest, segment ℝ e.1 e.2

  have hCl₁ : IsClosed F₁ := isClosed_iUnion_of_finite fun i => hSegClosed _ _
  have hCl₂ : IsClosed F₂ := B_rest.finite_toSet.isClosed_biUnion fun e _ => hSegClosed _ _

  have hBdry_split : annBdryCarrier S = F₁ ∪ F₂ := by
    ext y
    simp only [annBdryCarrier, Set.mem_ofPred_eq, Set.mem_union, F₁, F₂, Set.mem_iUnion]
    constructor
    · rintro ⟨e, he, hy⟩
      by_cases hC : e.1 ∈ C_set
      · obtain ⟨i, rfl⟩ := (hCyc_closed e he).2 hC
        exact Or.inl ⟨i, hy⟩
      · refine Or.inr ⟨e, ?_, hy⟩
        simp only [B_rest, Finset.mem_filter, List.mem_toFinset]
        exact ⟨he, hC⟩
    · rintro (⟨i, hy⟩ | ⟨e, he_rest, hy⟩)
      · exact ⟨(cyc3 i, cyc3 (nextIdx i)), hCyc_edge i, hy⟩
      · simp only [B_rest, Finset.mem_filter, List.mem_toFinset] at he_rest
        exact ⟨e, he_rest.1, hy⟩

  have hDisj_F12 : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [F₁, Set.mem_iUnion] at hy1
    simp only [F₂, Set.mem_iUnion] at hy2
    obtain ⟨i, hy1_seg⟩ := hy1
    obtain ⟨e, he_rest, hy2_seg⟩ := hy2
    simp only [B_rest, Finset.mem_filter, List.mem_toFinset] at he_rest
    obtain ⟨he_B, he1_not⟩ := he_rest
    have he2_not : e.2 ∉ C_set := fun h2 => he1_not ((hCyc_closed e he_B).1.mpr h2)
    have hy_inter : y ∈ segment ℝ (cyc3 i) (cyc3 (nextIdx i)) ∩ segment ℝ e.1 e.2 :=
      ⟨hy1_seg, hy2_seg⟩
    rw [hSegInter _ ((hMemB _).mp (hCyc_edge i)).1 _ ((hMemB _).mp he_B).1] at hy_inter
    have hEndEmpty : ({cyc3 i, cyc3 (nextIdx i)} : Set R3) ∩ {e.1, e.2} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hxe⟩
      · rcases hxe with hEq | hEq
        · exact he1_not ⟨i, hEq⟩
        · exact he2_not ⟨i, hEq⟩
      · rcases hxe with hEq | hEq
        · exact he1_not ⟨nextIdx i, hEq⟩
        · exact he2_not ⟨nextIdx i, hEq⟩
    rw [hEndEmpty, convexHull_empty] at hy_inter
    exact hy_inter

  have hCont_ι : Continuous ι₀₂ := by
    unfold ι₀₂ BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_snd

  have hImg_ι : ι₀₂ '' B_2D = annBdryCarrier S := by
    rw [hBdry_eq]
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hι_coords p).2.1, by rw [(hι_coords p).1, (hι_coords p).2.2]; exact hp⟩
    · rintro ⟨hu1, hu_mem⟩
      refine ⟨(u 0, u 2), hu_mem, ?_⟩
      ext k
      fin_cases k <;> simp [ι₀₂, BraidClosure.mkR3, hu1]

  have hPre_F12 : IsPreconnected (F₁ ∪ F₂) := by
    rw [← hBdry_split, ← hImg_ι]
    exact hPre_B.image ι₀₂ hCont_ι.continuousOn

  have hF2_empty : F₂ = ∅ := by
    by_contra hNe2
    obtain ⟨x₂, hx₂⟩ := Set.nonempty_iff_ne_empty.mpr hNe2
    let x₁ : R3 := cyc3 ⟨0, hm_pos⟩
    have hx₁ : x₁ ∈ F₁ :=
      Set.mem_iUnion.mpr ⟨⟨0, hm_pos⟩, left_mem_segment ℝ _ _⟩
    have hF1_sub : F₁ ⊆ F₂ᶜ := Set.disjoint_left.mp hDisj_F12
    have hF2_sub : F₂ ⊆ F₁ᶜ := Set.disjoint_right.mp hDisj_F12
    have hCov : F₁ ∪ F₂ ⊆ F₂ᶜ ∪ F₁ᶜ := by
      rintro y (hy1 | hy2)
      · exact Or.inl (hF1_sub hy1)
      · exact Or.inr (hF2_sub hy2)
    have hHit1 : ((F₁ ∪ F₂) ∩ F₂ᶜ).Nonempty := ⟨x₁, Or.inl hx₁, hF1_sub hx₁⟩
    have hHit2 : ((F₁ ∪ F₂) ∩ F₁ᶜ).Nonempty := ⟨x₂, Or.inr hx₂, hF2_sub hx₂⟩
    obtain ⟨z, hz_mem, hz_not2, hz_not1⟩ :=
      hPre_F12 (F₂ᶜ) (F₁ᶜ) hCl₂.isOpen_compl hCl₁.isOpen_compl hCov hHit1 hHit2
    rcases hz_mem with hz1 | hz2
    · exact hz_not1 hz1
    · exact hz_not2 hz2

  have hBdry_eq_F1 : annBdryCarrier S = F₁ := by
    rw [hBdry_split, hF2_empty, Set.union_empty]

  
  let Q : List (ℝ × ℝ) := List.ofFn (fun i : Fin m => π₀₂ (cyc3 i))
  have hQ_len : Q.length = m := List.length_ofFn

  have hCyc_mem_bdry : ∀ i : Fin m, cyc3 i ∈ annBdryCarrier S := by
    intro i
    rw [hBdry_eq_F1]
    exact Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩

  have hCyc_y0 : ∀ i : Fin m, (cyc3 i) 1 = 0 := by
    intro i
    have hmem := hCyc_mem_bdry i
    rw [hBdry_eq] at hmem
    exact hmem.1

  have hCyc_B2D : ∀ i : Fin m, π₀₂ (cyc3 i) ∈ B_2D := by
    intro i
    have hmem := hCyc_mem_bdry i
    rw [hBdry_eq] at hmem
    exact hmem.2

  have hιπ_cyc : ∀ i : Fin m, ι₀₂ (π₀₂ (cyc3 i)) = cyc3 i := by
    intro i
    ext k
    fin_cases k <;> simp [ι₀₂, π₀₂, BraidClosure.mkR3, hCyc_y0 i]

  have hπι : ∀ p : ℝ × ℝ, π₀₂ (ι₀₂ p) = p := by
    intro p
    ext <;> simp [π₀₂, ι₀₂, BraidClosure.mkR3]

  have hSeg02 : ∀ {a b : R3}, a 1 = 0 → b 1 = 0 → ∀ p : ℝ × ℝ,
      p ∈ segment ℝ (π₀₂ a) (π₀₂ b) ↔ ι₀₂ p ∈ segment ℝ a b := by
    intro a b ha hb p
    unfold segment
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun α => exists_congr fun β =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro hEq
      have h0 : α * a 0 + β * b 0 = p.1 := congrArg Prod.fst hEq
      have h2 : α * a 2 + β * b 2 = p.2 := congrArg Prod.snd hEq
      ext k
      fin_cases k
      · simpa [ι₀₂, BraidClosure.mkR3] using h0
      · simp [ι₀₂, BraidClosure.mkR3, ha, hb]
      · simpa [ι₀₂, BraidClosure.mkR3] using h2
    · intro hEq
      have h0 : (α • a + β • b) 0 = (ι₀₂ p) 0 := congrArg (fun u : R3 => u 0) hEq
      have h2 : (α • a + β • b) 2 = (ι₀₂ p) 2 := congrArg (fun u : R3 => u 2) hEq
      ext
      · simpa [π₀₂, ι₀₂, BraidClosure.mkR3] using h0
      · simpa [π₀₂, ι₀₂, BraidClosure.mkR3] using h2

  have hQ_get : ∀ (k : ℕ) (hk : k < Q.length),
      Q[k]'hk = π₀₂ (cyc3 ⟨k, hQ_len ▸ hk⟩) := by
    intro k hk
    simp only [Q, List.getElem_ofFn]

  have hBounds_Q : ∀ q ∈ Q, |q.1| < 4 ∧ |q.2| < 4 := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    obtain ⟨h1, h2⟩ := hBound_B (π₀₂ (cyc3 i)) (hCyc_B2D i)
    exact ⟨by linarith, by linarith⟩

  have hEdgeEq : polyEdgeSet2D Q = B_2D := by
    ext p
    simp only [polyEdgeSet2D, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hp_seg⟩
      let i₀ : Fin m := ⟨i.val, hQ_len ▸ i.isLt⟩
      have hGet0 : Q[i.val]'i.isLt = π₀₂ (cyc3 i₀) := hQ_get i.val i.isLt
      have hGet1 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          π₀₂ (cyc3 (nextIdx i₀)) := by
        rw [hQ_get]
        congr 2
        exact Fin.ext (by simp [nextIdx, i₀, hQ_len])
      rw [hGet0, hGet1, hSeg02 (hCyc_y0 i₀) (hCyc_y0 (nextIdx i₀))] at hp_seg
      have hp_bdry : ι₀₂ p ∈ annBdryCarrier S := by
        rw [hBdry_eq_F1]
        exact Set.mem_iUnion.mpr ⟨i₀, hp_seg⟩
      rw [hBdry_eq] at hp_bdry
      obtain ⟨_, hp_mem⟩ := hp_bdry
      have hPair : ((ι₀₂ p) 0, (ι₀₂ p) 2) = p := hπι p
      rwa [hPair] at hp_mem
    · intro hp_B
      have hp_bdry : ι₀₂ p ∈ annBdryCarrier S := by
        rw [hBdry_eq]
        exact ⟨(hι_coords p).2.1, by rw [show ((ι₀₂ p) 0, (ι₀₂ p) 2) = p from hπι p]; exact hp_B⟩
      rw [hBdry_eq_F1] at hp_bdry
      obtain ⟨i₀, hp_seg3⟩ := Set.mem_iUnion.mp hp_bdry
      let i : Fin Q.length := ⟨i₀.val, hQ_len.symm ▸ i₀.isLt⟩
      refine ⟨i, ?_⟩
      have hGet0 : Q[i.val]'i.isLt = π₀₂ (cyc3 i₀) := hQ_get i.val i.isLt
      have hGet1 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          π₀₂ (cyc3 (nextIdx i₀)) := by
        rw [hQ_get]
        congr 2
        exact Fin.ext (by simp [nextIdx, i, hQ_len])
      rw [hGet0, hGet1, hSeg02 (hCyc_y0 i₀) (hCyc_y0 (nextIdx i₀))]
      exact hp_seg3

  have hSimp_Q : IsSimplePoly2D Q := by
    refine ⟨by rw [hQ_len]; exact hm3, ?_, ?_, ?_⟩
    · intro i hEq
      let i₀ : Fin m := ⟨i.val, hQ_len ▸ i.isLt⟩
      have hGet0 : Q[i.val]'i.isLt = π₀₂ (cyc3 i₀) := hQ_get i.val i.isLt
      have hGet1 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          π₀₂ (cyc3 (nextIdx i₀)) := by
        rw [hQ_get]; congr 2; exact Fin.ext (by simp [nextIdx, i₀, hQ_len])
      rw [hGet0, hGet1] at hEq
      have hEq3 : cyc3 i₀ = cyc3 (nextIdx i₀) := by
        calc cyc3 i₀ = ι₀₂ (π₀₂ (cyc3 i₀)) := (hιπ_cyc i₀).symm
          _ = ι₀₂ (π₀₂ (cyc3 (nextIdx i₀))) := by rw [hEq]
          _ = cyc3 (nextIdx i₀) := hιπ_cyc (nextIdx i₀)
      exact hB_ne (hCyc_edge i₀) hEq3
    · intro i p hp
      let i₀ : Fin m := ⟨i.val, hQ_len ▸ i.isLt⟩
      let i₁ : Fin m := nextIdx i₀
      let i₂ : Fin m := nextIdx i₁
      have hGet0 : Q[i.val]'i.isLt = π₀₂ (cyc3 i₀) := hQ_get i.val i.isLt
      have hGet1 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          π₀₂ (cyc3 i₁) := by
        rw [hQ_get]; congr 2; exact Fin.ext (by simp [i₁, nextIdx, i₀, hQ_len])
      have hGet2 : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          π₀₂ (cyc3 i₂) := by
        rw [hQ_get]; congr 2
        apply Fin.ext
        dsimp only [i₂, i₁, nextIdx, i₀]
        calc (i.val + 2) % Q.length
            = (i.val + 2) % m := congrArg ((i.val + 2) % ·) hQ_len
          _ = ((i.val + 1) % m + 1) % m := (Nat.mod_add_mod (i.val + 1) m 1).symm
      obtain ⟨hp1, hp2⟩ := hp
      rw [hGet0, hGet1, hSeg02 (hCyc_y0 i₀) (hCyc_y0 i₁)] at hp1
      rw [hGet1, hGet2, hSeg02 (hCyc_y0 i₁) (hCyc_y0 i₂)] at hp2
      have hp_inter : ι₀₂ p ∈ segment ℝ (cyc3 i₀) (cyc3 i₁) ∩ segment ℝ (cyc3 i₁) (cyc3 i₂) :=
        ⟨hp1, hp2⟩
      rw [hSegInter _ ((hMemB _).mp (hCyc_edge i₀)).1 _ ((hMemB _).mp (hCyc_edge i₁)).1] at hp_inter
      have hi02_ne : i₀ ≠ i₂ := by
        intro hEq02
        have hVal : i.val = (i.val + 2) % m := by
          have h := congrArg Fin.val hEq02
          dsimp only [i₀, i₂, i₁, nextIdx] at h
          rwa [Nat.mod_add_mod] at h
        have hi_lt : i.val < m := hQ_len ▸ i.isLt
        by_cases hlt2 : i.val + 2 < m
        · rw [Nat.mod_eq_of_lt hlt2] at hVal; omega
        · by_cases heq2 : i.val + 2 = m
          · rw [heq2, Nat.mod_self] at hVal; omega
          · have heq1 : i.val + 2 = 1 + m := by omega
            rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < m)] at hVal
            omega
      have hSubSing : ({cyc3 i₀, cyc3 i₁} : Set R3) ∩ {cyc3 i₁, cyc3 i₂} ⊆ {cyc3 i₁} := by
        rintro x ⟨hx01, hx12⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx01 hx12 ⊢
        rcases hx01 with rfl | rfl
        · rcases hx12 with hEq | hEq
          · exact hEq
          · exact absurd (hCyc_inj hEq) hi02_ne
        · rfl
      have hp_sing := convexHull_mono hSubSing hp_inter
      rw [convexHull_singleton] at hp_sing
      rw [Set.mem_singleton_iff] at hp_sing ⊢
      rw [hGet1, ← hp_sing, hπι p]
    · intro i j hij hi1j hj1i
      rw [Set.disjoint_left]
      intro p hp_i hp_j
      let i₀ : Fin m := ⟨i.val, hQ_len ▸ i.isLt⟩
      let j₀ : Fin m := ⟨j.val, hQ_len ▸ j.isLt⟩
      let i₁ : Fin m := nextIdx i₀
      let j₁ : Fin m := nextIdx j₀
      have hGet_i0 : Q[i.val]'i.isLt = π₀₂ (cyc3 i₀) := hQ_get i.val i.isLt
      have hGet_i1 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          π₀₂ (cyc3 i₁) := by
        rw [hQ_get]; congr 2; exact Fin.ext (by simp [i₁, nextIdx, i₀, hQ_len])
      have hGet_j0 : Q[j.val]'j.isLt = π₀₂ (cyc3 j₀) := hQ_get j.val j.isLt
      have hGet_j1 : Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          π₀₂ (cyc3 j₁) := by
        rw [hQ_get]; congr 2; exact Fin.ext (by simp [j₁, nextIdx, j₀, hQ_len])
      rw [hGet_i0, hGet_i1, hSeg02 (hCyc_y0 i₀) (hCyc_y0 i₁)] at hp_i
      rw [hGet_j0, hGet_j1, hSeg02 (hCyc_y0 j₀) (hCyc_y0 j₁)] at hp_j
      have hp_inter : ι₀₂ p ∈ segment ℝ (cyc3 i₀) (cyc3 i₁) ∩ segment ℝ (cyc3 j₀) (cyc3 j₁) :=
        ⟨hp_i, hp_j⟩
      rw [hSegInter _ ((hMemB _).mp (hCyc_edge i₀)).1 _ ((hMemB _).mp (hCyc_edge j₀)).1] at hp_inter
      have hEndEmpty : ({cyc3 i₀, cyc3 i₁} : Set R3) ∩ {cyc3 j₀, cyc3 j₁} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, hxj⟩
        · rcases hxj with hEq | hEq
          · have hIdx : i₀.val = j₀.val := congrArg Fin.val (hCyc_inj hEq)
            exact hij hIdx
          · have hIdx : i₀.val = j₁.val := congrArg Fin.val (hCyc_inj hEq)
            dsimp only [i₀, j₁, nextIdx, j₀] at hIdx
            rw [← hQ_len] at hIdx
            exact hj1i hIdx.symm
        · rcases hxj with hEq | hEq
          · have hIdx : i₁.val = j₀.val := congrArg Fin.val (hCyc_inj hEq)
            dsimp only [i₁, nextIdx, i₀, j₀] at hIdx
            rw [← hQ_len] at hIdx
            exact hi1j hIdx
          · have hMod : i₁.val = j₁.val := congrArg Fin.val (hCyc_inj hEq)
            dsimp only [i₁, j₁, nextIdx, i₀, j₀] at hMod
            have hi_lt : i.val < m := hQ_len ▸ i.isLt
            have hj_lt : j.val < m := hQ_len ▸ j.isLt
            by_cases ha : i.val + 1 < m <;> by_cases hb : j.val + 1 < m
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hMod; omega
            · rw [Nat.mod_eq_of_lt ha, show j.val + 1 = m by omega, Nat.mod_self] at hMod; omega
            · rw [show i.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hMod; omega
            · omega
      rw [hEndEmpty, convexHull_empty] at hp_inter
      exact hp_inter

  exact ⟨Q, hSimp_Q, hBounds_Q, hEdgeEq⟩


theorem csus_bce_cube_cap_and_convex_poly_euler : (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    csus_bce_CubeCapEulerProp ∧ csus_bce_ConvexPolyEulerProp :=
by
  intro hCut hPFrame hInjAff
  have hTransport :
      ∀ {X B X' B' : Set R3} (S : List AnnTri3),
        csus_dr_IsPASurfBij X B X' B' →
        IsOrientedTriSurf2 S →
        annSurfCarrier S = X →
        annBdryCarrier S = B →
        ∃ S' : List AnnTri3,
          IsOrientedTriSurf2 S' ∧
          annSurfCarrier S' = X' ∧
          annBdryCarrier S' = B' ∧
          annNegTwoChi S' = annNegTwoChi S := by
    rintro X B X' B' S ⟨f, planes, hInj, hImgX, hImgB, hAff⟩ hOri hCarr hBdry
    obtain ⟨_, hOri₁, hCarr₁, hBdry₁, hChi₁, _, hSign₁⟩ := hCut planes S hOri
    have hInj₁ : Set.InjOn f (annSurfCarrier (cutSurfByPlanes planes S)) := by
      rwa [hCarr₁, hCarr]
    have hAff₁ :
        ∀ t' ∈ cutSurfByPlanes planes S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t') := by
      intro t' ht'
      have hSub : annTriSet t' ⊆ X := by
        intro y hy
        rw [← hCarr, ← hCarr₁]
        exact ⟨t', ht', hy⟩
      exact hAff (annTriSet t') hSub (convex_convexHull ℝ _) (hSign₁ t' ht')
    obtain ⟨hOri₂, hCarr₂, hBdry₂, hChi₂⟩ :=
      hInjAff (cutSurfByPlanes planes S) f hOri₁ hInj₁ hAff₁
    refine ⟨(cutSurfByPlanes planes S).map (fun t => (f t.1, f t.2.1, f t.2.2)), hOri₂, ?_, ?_, ?_⟩
    · rw [hCarr₂, hCarr₁, hCarr, hImgX]
    · rw [hBdry₂, hBdry₁, hBdry, hImgB]
    · rw [hChi₂, hChi₁]
  have hSquareDisk :
      ∀ T_sq : List AnnTri3,
        IsOrientedTriSurf2 T_sq →
        annSurfCarrier T_sq = planarFrame 0 0 (1 / 2) →
        annBdryCarrier T_sq = planarFrameBdry 0 (1 / 2) →
        annNegTwoChi T_sq = -2 := by
    intro T_sq hOri_sq hCarr_sq hBdry_sq
    obtain ⟨T_punc, q₀, q₁, q₂, hOri_p, hChi_p, hSimp_q, hDet_q, hIn2_q, hCarr_p, hBdry_p⟩ :=
      csus_dr_sq_cut_and_single_tri_excision hCut T_sq hOri_sq hCarr_sq hBdry_sq
    have hIn4_q : ∀ q ∈ ([q₀, q₁, q₂] : List (ℝ × ℝ)), |q.1| < 4 ∧ |q.2| < 4 := by
      intro q hq
      obtain ⟨h1, h2⟩ := hIn2_q q hq
      exact ⟨by linarith, by linarith⟩
    obtain ⟨Φ₂, Φ₂_inv, hPA₂, hEdge₂⟩ :=
      ambient_pl_schoenflies_square4 [q₀, q₁, q₂] hSimp_q hIn4_q
    have hBij_ann :=
      csus_dr_sq4_homeo_punc_and_disk_pa_bij.1 q₀ q₁ q₂ Φ₂ Φ₂_inv hDet_q hIn2_q hPA₂ hEdge₂
    obtain ⟨T_ann, hOri_ann, hCarr_ann, hBdry_ann, hChi_ann⟩ :=
      hTransport T_punc hBij_ann hOri_p hCarr_p hBdry_p
    have hZero : annNegTwoChi T_ann = 0 :=
      hPFrame 0 (1 / 4) (1 / 2) T_ann (by norm_num) (by norm_num) hOri_ann hCarr_ann hBdry_ann
    omega
  refine ⟨?_, ?_⟩
  · intro T_cap hOri_cap hCarr_cap hBdry_cap
    obtain ⟨T_sq, hOri_sq, hCarr_sq, hBdry_sq, hChi_sq⟩ :=
      hTransport T_cap csus_dr_cube_cap_tent_pa_bij hOri_cap hCarr_cap hBdry_cap
    have hSq := hSquareDisk T_sq hOri_sq hCarr_sq hBdry_sq
    omega
  · intro H_poly S_poly hH_ne hH_pos hH_bound _hS_ne hOri_S hCarr_S hBdry_S
    have hBound2D : ∀ p : ℝ × ℝ, (∀ h ∈ H_poly, dot2D h.1 p ≤ h.2) → |p.1| < 2 ∧ |p.2| < 2 := by
      intro p hp
      let u : R3 := BraidClosure.mkR3 p.1 0 p.2
      have hu0 : u 0 = p.1 := by simp [u, BraidClosure.mkR3]
      have hu1 : u 1 = 0 := by simp [u, BraidClosure.mkR3]
      have hu2 : u 2 = p.2 := by simp [u, BraidClosure.mkR3]
      have hres := hH_bound u hu1 (by rw [hu0, hu2]; exact hp)
      rwa [hu0, hu2] at hres
    let P_2D : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ h ∈ H_poly, dot2D h.1 p ≤ h.2}
    let U_2D : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ h ∈ H_poly, dot2D h.1 p < h.2}
    let B_2D : Set (ℝ × ℝ) := P_2D \ U_2D
    obtain ⟨hP_sub4, hU_subP, h00_U, hPre_U, hNe_B, hPre_B, hBound_B, h40_out, hPre_out⟩ :=
      csus_dr_hpoly_gauge_connected_regions H_poly hH_ne hH_pos hBound2D
    have hPlanar_S : ∀ u ∈ annSurfCarrier S_poly, u 1 = 0 := by
      intro u hu
      rw [hCarr_S] at hu
      exact hu.1
    have hBdry_S' : annBdryCarrier S_poly = {u : R3 | u 1 = 0 ∧ (u 0, u 2) ∈ B_2D} := by
      rw [hBdry_S]
      ext u
      simp only [B_2D, P_2D, U_2D, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hu1, hle⟩, hnlt⟩
        exact ⟨hu1, hle, fun hlt => hnlt ⟨hu1, hlt⟩⟩
      · rintro ⟨hu1, hle, hnlt⟩
        exact ⟨⟨hu1, hle⟩, fun ⟨_, hlt⟩ => hnlt hlt⟩
    obtain ⟨Q, hSimp_Q, hIn4_Q, hPolyQ_eq⟩ :=
      csus_dr_planar_bdry_one_regular_simple_poly S_poly B_2D hOri_S hPlanar_S hNe_B hPre_B
        hBound_B hBdry_S'
    obtain ⟨Φ₂, Φ₂_inv, hPA₂, hEdge₂⟩ :=
      ambient_pl_schoenflies_square4 Q hSimp_Q hIn4_Q
    rw [hPolyQ_eq] at hEdge₂
    have hBij_poly :=
      csus_dr_sq4_homeo_punc_and_disk_pa_bij.2 P_2D U_2D B_2D Φ₂ Φ₂_inv
        hP_sub4 hU_subP rfl h00_U hPre_U h40_out hPre_out hPA₂ hEdge₂
    obtain ⟨T_sq, hOri_sq, hCarr_sq, hBdry_sq, hChi_sq⟩ :=
      hTransport S_poly hBij_poly hOri_S hCarr_S hBdry_S'
    have hSq := hSquareDisk T_sq hOri_sq hCarr_sq hBdry_sq
    omega

