import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_poset_block_euler_one : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    csus_bce_CubeCapEulerProp →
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
       csus_bce_OrderComplexSpec K₀ →
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         csus_bce_BlockGraphConn K₀ (csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ)) →
       ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         let B₁ := csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ
         let B₂ := csus_bce_BlockEdges K₀ B₁
         let B₃ := csus_bce_BlockTris K₀ B₁
         (B₁.card : ℤ) - (B₂.card : ℤ) + (B₃.card : ℤ) = 1) :=
by
  have hStage1 :
      ∀ (M₀ : CombMan3) (V_S₀ : Finset (Fin M₀.n))
        (sideOfSimp : Finset (Fin M₀.n) → ℝ) (rk : Fin M₀.n → ℕ)
        (leV : Fin M₀.n → Fin M₀.n → Prop) [DecidableRel leV],
        (∀ x : Fin M₀.n, leV x x) →
        (∀ x y z : Fin M₀.n, leV x y → leV y z → leV x z) →
        (∀ x y : Fin M₀.n, leV x y → leV y x → x = y) →
        (∀ s : Finset (Fin M₀.n),
          (∃ t ∈ M₀.tets, tetFinset t = s) ↔
            ∃ w₀ w₁ w₂ w₃ : Fin M₀.n,
              s = {w₀, w₁, w₂, w₃} ∧
              rk w₀ = 0 ∧ rk w₁ = 1 ∧ rk w₂ = 2 ∧ rk w₃ = 3 ∧
              leV w₀ w₁ ∧ leV w₁ w₂ ∧ leV w₂ w₃) →
        (∀ v₁ v₃ : Fin M₀.n, rk v₁ = 1 → rk v₃ = 3 → leV v₁ v₃ →
          (Finset.univ.filter (fun z : Fin M₀.n => rk z = 2 ∧ leV v₁ z ∧ leV z v₃)).card = 2) →
        (∀ v₂ : Fin M₀.n, rk v₂ = 2 →
          (Finset.univ.filter (fun z : Fin M₀.n => rk z = 3 ∧ leV v₂ z)).card ≤ 2) →
        (∀ v ∈ V_S₀, rk v ≤ 2) →
        (∀ u ∈ V_S₀, ∀ v : Fin M₀.n, leV v u → v ∈ V_S₀) →
        (∀ σ ∈ sdVertFinset M₀, σ ⊆ V_S₀ →
          ∃ f : Finset (Fin M₀.n), f.card = 3 ∧ M₀.isSimplexOf f ∧ σ ⊆ f ∧ f ⊆ V_S₀) →
        (∀ s₁ ∈ sdVertFinset M₀, ∀ s₂ ∈ sdVertFinset M₀,
          s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
        (∀ f : Finset (Fin M₀.n), f.card = 3 → M₀.isSimplexOf f → f ⊆ V_S₀ →
          ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            ∃! t₀ : Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n,
              t₀ ∈ M₀.tets ∧ f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn) →
        csus_bce_OrderComplexSpec M₀ →
        (∀ σ ∈ sdVertFinset M₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          csus_bce_BlockGraphConn M₀ (csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ)) →
        (∀ σ ∈ sdVertFinset M₀, σ ⊆ V_S₀ → (∃ v₂ ∈ σ, rk v₂ = 2) →
          ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            let B₁ := csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ
            let B₂ := csus_bce_BlockEdges M₀ B₁
            let B₃ := csus_bce_BlockTris M₀ B₁
            (B₁.card : ℤ) - (B₂.card : ℤ) + (B₃.card : ℤ) = 1) ∧
        (∀ v₀ v₁ : Fin M₀.n, ({v₀, v₁} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ →
          ({v₀, v₁} : Finset (Fin M₀.n)) ⊆ V_S₀ → rk v₀ = 0 → rk v₁ = 1 →
          ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            let B₁ := csus_blockVerts M₀ V_S₀ sideOfSimp sgn {v₀, v₁}
            let B₂ := csus_bce_BlockEdges M₀ B₁
            let B₃ := csus_bce_BlockTris M₀ B₁
            (B₁.card : ℤ) - (B₂.card : ℤ) + (B₃.card : ℤ) = 1) :=
    fun M₀ V_S₀ sideOfSimp rk leV [DecidableRel leV] _hRefl hTrans _hAntisymm
      hTetIff hD13 hD23 hVS0_rk hVS0_down hVS0_pure2 hSide_mono hSide_face hOrd hConn => by
    let simpOf : Fin (sdCombMan M₀).n → Finset (Fin M₀.n) := sdSimplexDef M₀
    let mk1 : ∀ (s : Finset (Fin M₀.n)), s ∈ sdVertFinset M₀ → Fin (sdCombMan M₀).n :=
      fun s hs => sdVertEquiv M₀ ⟨s, hs⟩
    let blockChi : Finset (Fin (sdCombMan M₀).n) → ℤ := fun V =>
      (V.card : ℤ) - ((csus_bce_BlockEdges M₀ V).card : ℤ) + ((csus_bce_BlockTris M₀ V).card : ℤ)
    have hSimpMem : ∀ u : Fin (sdCombMan M₀).n, simpOf u ∈ sdVertFinset M₀ := by
      intro u; exact ((sdVertEquiv M₀).symm u).2
    have hSimpInj : Function.Injective simpOf := by
      intro u₁ u₂ h
      exact (sdVertEquiv M₀).symm.injective (Subtype.ext h)
    have hSimpMk1 : ∀ (s : Finset (Fin M₀.n)) (hs : s ∈ sdVertFinset M₀),
        simpOf (mk1 s hs) = s := by
      intro s hs
      change ((sdVertEquiv M₀).symm (sdVertEquiv M₀ ⟨s, hs⟩)).1 = s
      simp
    have hMk1Simp : ∀ (u : Fin (sdCombMan M₀).n) (hu : simpOf u ∈ sdVertFinset M₀),
        mk1 (simpOf u) hu = u := by
      intro u hu
      apply hSimpInj
      exact hSimpMk1 (simpOf u) hu
    have hMemBV : ∀ (σ : Finset (Fin M₀.n)) (sgn : ℝ) (u : Fin (sdCombMan M₀).n),
        u ∈ csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ ↔
          σ ⊆ simpOf u ∧ (simpOf u ∩ V_S₀).Nonempty ∧ ¬ (simpOf u ⊆ V_S₀) ∧
            sideOfSimp (simpOf u) = sgn := by
      intro σ sgn u
      unfold csus_blockVerts
      rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter, simpOf]
    have hMemBE : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (e : Finset (Fin (sdCombMan M₀).n)),
        e ∈ csus_bce_BlockEdges M₀ V ↔
          e.card = 2 ∧ e ⊆ V ∧
            ∀ u₁ ∈ e, ∀ u₂ ∈ e, simpOf u₁ ⊆ simpOf u₂ ∨ simpOf u₂ ⊆ simpOf u₁ := by
      intro V e
      unfold csus_bce_BlockEdges
      rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hOrd e]
      constructor
      · rintro ⟨hc, ⟨_, hcomp⟩, hsub⟩
        exact ⟨hc, hsub, hcomp⟩
      · rintro ⟨hc, hsub, hcomp⟩
        have hne : e.Nonempty := Finset.card_pos.mp (by omega)
        exact ⟨hc, ⟨hne, hcomp⟩, hsub⟩
    have hMemBT : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (f : Finset (Fin (sdCombMan M₀).n)),
        f ∈ csus_bce_BlockTris M₀ V ↔
          f.card = 3 ∧ f ⊆ V ∧
            ∀ u₁ ∈ f, ∀ u₂ ∈ f, simpOf u₁ ⊆ simpOf u₂ ∨ simpOf u₂ ⊆ simpOf u₁ := by
      intro V f
      unfold csus_bce_BlockTris
      rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hOrd f]
      constructor
      · rintro ⟨hc, ⟨_, hcomp⟩, hsub⟩
        exact ⟨hc, hsub, hcomp⟩
      · rintro ⟨hc, hsub, hcomp⟩
        have hne : f.Nonempty := Finset.card_pos.mp (by omega)
        exact ⟨hc, ⟨hne, hcomp⟩, hsub⟩
    have hMemBE_pair : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (u v : Fin (sdCombMan M₀).n),
        ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V ↔
          u ∈ V ∧ v ∈ V ∧ (simpOf u ⊂ simpOf v ∨ simpOf v ⊂ simpOf u) := by
      intro V u v
      rw [hMemBE]
      constructor
      · rintro ⟨hc, hsub, hcomp⟩
        have huv : u ≠ v := by
          intro heq; subst heq; simp at hc
        have hne_s : simpOf u ≠ simpOf v := fun hs => huv (hSimpInj hs)
        have huV : u ∈ V := hsub (by simp)
        have hvV : v ∈ V := hsub (by simp)
        rcases hcomp u (by simp) v (by simp) with h1 | h2
        · exact ⟨huV, hvV, Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne_s⟩)⟩
        · exact ⟨huV, hvV, Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨h2, hne_s.symm⟩)⟩
      · rintro ⟨huV, hvV, hss⟩
        have hne_s : simpOf u ≠ simpOf v := by
          rcases hss with h1 | h2
          · exact (Finset.ssubset_iff_subset_ne.mp h1).2
          · exact (Finset.ssubset_iff_subset_ne.mp h2).2.symm
        have huv : u ≠ v := fun heq => hne_s (congrArg simpOf heq)
        refine ⟨Finset.card_pair huv, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro x hx y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · left; exact Finset.Subset.rfl
          · rcases hss with h1 | h2
            · left; exact h1.subset
            · right; exact h2.subset
          · rcases hss with h1 | h2
            · right; exact h1.subset
            · left; exact h2.subset
          · left; exact Finset.Subset.rfl
    have hNoTrisTwo : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (k₀ : ℕ),
        (∀ u ∈ V, (simpOf u).card = k₀ ∨ (simpOf u).card = k₀ + 1) →
        csus_bce_BlockTris M₀ V = ∅ := by
      intro V k₀ hcards
      ext f
      simp only [Finset.notMem_empty, iff_false]
      intro hf
      rw [hMemBT] at hf
      rcases hf with ⟨hfc, hfsub, hcomp⟩
      rcases Finset.card_eq_three.mp hfc with ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩
      have hc1 := hcards u₁ (hfsub (by simp))
      have hc2 := hcards u₂ (hfsub (by simp))
      have hc3 := hcards u₃ (hfsub (by simp))
      have hlt12 : (simpOf u₁).card < (simpOf u₂).card ∨ (simpOf u₂).card < (simpOf u₁).card := by
        have hne : simpOf u₁ ≠ simpOf u₂ := fun h => h12 (hSimpInj h)
        rcases hcomp u₁ (by simp) u₂ (by simp) with h | h
        · left; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
        · right; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩)
      have hlt13 : (simpOf u₁).card < (simpOf u₃).card ∨ (simpOf u₃).card < (simpOf u₁).card := by
        have hne : simpOf u₁ ≠ simpOf u₃ := fun h => h13 (hSimpInj h)
        rcases hcomp u₁ (by simp) u₃ (by simp) with h | h
        · left; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
        · right; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩)
      have hlt23 : (simpOf u₂).card < (simpOf u₃).card ∨ (simpOf u₃).card < (simpOf u₂).card := by
        have hne : simpOf u₂ ≠ simpOf u₃ := fun h => h23 (hSimpInj h)
        rcases hcomp u₂ (by simp) u₃ (by simp) with h | h
        · left; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
        · right; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩)
      omega
    have hNoEdgesConst : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (k₀ : ℕ),
        (∀ u ∈ V, (simpOf u).card = k₀) →
        csus_bce_BlockEdges M₀ V = ∅ := by
      intro V k₀ hcards
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hc : e.card = 2 := ((hMemBE V e).mp he).1
      rcases Finset.card_eq_two.mp hc with ⟨u, v, _, rfl⟩
      rw [hMemBE_pair] at he
      rcases he with ⟨hu, hv, hss⟩
      have hcu := hcards u hu
      have hcv := hcards v hv
      rcases hss with h1 | h2
      · have := Finset.card_lt_card h1; omega
      · have := Finset.card_lt_card h2; omega
    have hEraseVertChi : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (u : Fin (sdCombMan M₀).n),
        u ∈ V →
        let V' := V.erase u
        let Lu := V'.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V)
        blockChi V = blockChi V' + 1 - ((Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ)) := by
      intro V u huV V' Lu
      have hVcard : V.card = V'.card + 1 := (Finset.card_erase_add_one huV).symm
      let E := csus_bce_BlockEdges M₀ V
      have hE_split : E.card = (E.filter (fun e => u ∈ e)).card + (E.filter (fun e => u ∉ e)).card :=
        (Finset.card_filter_add_card_filter_not (fun e => u ∈ e)).symm
      have hE_not : E.filter (fun e => u ∉ e) = csus_bce_BlockEdges M₀ V' := by
        ext e
        simp only [Finset.mem_filter, E, hMemBE]
        constructor
        · rintro ⟨⟨hc, hsub, hcomp⟩, hunot⟩
          refine ⟨hc, fun x hx => Finset.mem_erase.mpr ⟨fun hxu => hunot (hxu ▸ hx), hsub hx⟩, hcomp⟩
        · rintro ⟨hc, hsub, hcomp⟩
          refine ⟨⟨hc, fun x hx => Finset.erase_subset u V (hsub hx), hcomp⟩, ?_⟩
          intro hu_e
          exact (Finset.mem_erase.mp (hsub hu_e)).1 rfl
      have hE_in : (E.filter (fun e => u ∈ e)).card = Lu.card := by
        symm
        refine Finset.card_bij (fun v _ => ({u, v} : Finset (Fin (sdCombMan M₀).n))) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Lu] at hv
          exact Finset.mem_filter.mpr ⟨hv.2, by simp⟩
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv1ne : v₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hv₁).1).1
          have hv2ne : v₂ ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hv₂).1).1
          have hmem : v₁ ∈ ({u, v₂} : Finset (Fin (sdCombMan M₀).n)) := by
            rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact absurd rfl hv1ne
          · rfl
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heE, hue⟩
          have hc : e.card = 2 := ((hMemBE V e).mp heE).1
          have hsub : e ⊆ V := ((hMemBE V e).mp heE).2.1
          rcases Finset.card_eq_two.mp hc with ⟨x, y, hxy, rfl⟩
          have hsub' : ({x, y} : Finset (Fin (sdCombMan M₀).n)) ⊆ V := hsub
          simp only [Finset.mem_insert, Finset.mem_singleton] at hue
          rcases hue with hux | huy
          · subst x
            refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨hxy.symm, hsub' (by simp : y ∈ ({u, y} : Finset _))⟩, heE⟩, rfl⟩
          · subst y
            have hpair : ({u, x} : Finset (Fin (sdCombMan M₀).n)) = {x, u} := Finset.pair_comm u x
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨hxy, hsub' (by simp : x ∈ ({x, u} : Finset _))⟩, hpair.symm ▸ heE⟩, hpair⟩
      let T := csus_bce_BlockTris M₀ V
      have hT_split : T.card = (T.filter (fun f => u ∈ f)).card + (T.filter (fun f => u ∉ f)).card :=
        (Finset.card_filter_add_card_filter_not (fun f => u ∈ f)).symm
      have hT_not : T.filter (fun f => u ∉ f) = csus_bce_BlockTris M₀ V' := by
        ext f
        simp only [Finset.mem_filter, T, hMemBT]
        constructor
        · rintro ⟨⟨hc, hsub, hcomp⟩, hunot⟩
          refine ⟨hc, fun x hx => Finset.mem_erase.mpr ⟨fun hxu => hunot (hxu ▸ hx), hsub hx⟩, hcomp⟩
        · rintro ⟨hc, hsub, hcomp⟩
          refine ⟨⟨hc, fun x hx => Finset.erase_subset u V (hsub hx), hcomp⟩, ?_⟩
          intro hu_f
          exact (Finset.mem_erase.mp (hsub hu_f)).1 rfl
      have hT_in : (T.filter (fun f => u ∈ f)).card = (csus_bce_BlockEdges M₀ Lu).card := by
        symm
        refine Finset.card_bij (fun e _ => insert u e) ?_ ?_ ?_
        · intro e he
          rw [hMemBE] at he
          rcases he with ⟨hec, hesub, hecomp⟩
          have hunote : u ∉ e := by
            intro hue
            exact (Finset.mem_erase.mp ( Finset.mem_filter.mp (hesub hue) ).1).1 rfl
          refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self u e⟩
          rw [hMemBT]
          refine ⟨by rw [Finset.card_insert_of_notMem hunote, hec], ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with hxu | hxe
            · subst x; exact huV
            · exact Finset.erase_subset u V (Finset.mem_filter.mp (hesub hxe)).1
          · intro x hx y hy
            rcases Finset.mem_insert.mp hx with hxu | hxe <;> rcases Finset.mem_insert.mp hy with hyu | hye
            · subst x y; left; exact Finset.Subset.rfl
            · subst x
              have hyLu := Finset.mem_filter.mp (hesub hye)
              rcases (hMemBE_pair V u y).mp hyLu.2 with ⟨_, _, h1 | h2⟩
              · left; exact h1.subset
              · right; exact h2.subset
            · subst y
              have hxLu := Finset.mem_filter.mp (hesub hxe)
              rcases (hMemBE_pair V u x).mp hxLu.2 with ⟨_, _, h1 | h2⟩
              · right; exact h1.subset
              · left; exact h2.subset
            · exact hecomp x hxe y hye
        · intro e₁ he₁ e₂ he₂ heq
          have hu1 : u ∉ e₁ := fun h =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (((hMemBE Lu e₁).mp he₁).2.1 h)).1).1 rfl
          have hu2 : u ∉ e₂ := fun h =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (((hMemBE Lu e₂).mp he₂).2.1 h)).1).1 rfl
          have := congrArg (fun s => s.erase u) heq
          simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfT, huf⟩
          rw [hMemBT] at hfT
          rcases hfT with ⟨hfc, hfsub, hfcomp⟩
          refine ⟨f.erase u, ?_, Finset.insert_erase huf⟩
          rw [hMemBE]
          have hcard_er : (f.erase u).card = 2 := by
            have := Finset.card_erase_add_one huf
            omega
          refine ⟨hcard_er, ?_, ?_⟩
          · intro v hv
            rcases Finset.mem_erase.mp hv with ⟨hvu, hvf⟩
            have hvV' : v ∈ V' := Finset.mem_erase.mpr ⟨hvu, hfsub hvf⟩
            refine Finset.mem_filter.mpr ⟨hvV', (hMemBE_pair V u v).mpr ⟨huV, hfsub hvf, ?_⟩⟩
            have hne_s : simpOf u ≠ simpOf v := fun hs => hvu.symm (hSimpInj hs)
            rcases hfcomp u huf v hvf with h1 | h2
            · left; exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne_s⟩
            · right; exact Finset.ssubset_iff_subset_ne.mpr ⟨h2, hne_s.symm⟩
          · intro x hx y hy
            exact hfcomp x (Finset.erase_subset u f hx) y (Finset.erase_subset u f hy)
      dsimp only [blockChi]
      have hE_eq : (csus_bce_BlockEdges M₀ V).card = Lu.card + (csus_bce_BlockEdges M₀ V').card := by
        rw [← hE_in, ← hE_not]; exact hE_split
      have hT_eq : (csus_bce_BlockTris M₀ V).card =
          (csus_bce_BlockEdges M₀ Lu).card + (csus_bce_BlockTris M₀ V').card := by
        rw [← hT_in, ← hT_not]; exact hT_split
      omega
    have hIndepBatchChi : ∀ (B S : Finset (Fin (sdCombMan M₀).n)) (c : ℤ),
        Disjoint B S →
        (∀ u₁ ∈ S, ∀ u₂ ∈ S, ({u₁, u₂} : Finset (Fin (sdCombMan M₀).n)) ∉ csus_bce_BlockEdges M₀ (B ∪ S)) →
        (∀ u ∈ S,
          let Lu := B.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ S))
          (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = c) →
        blockChi (B ∪ S) = blockChi B + (1 - c) * (S.card : ℤ) := by
      intro B S c hDisj hIndep hLinkC
      induction S using Finset.induction with
      | empty =>
        simp
      | @insert a S' haS' ih =>
        have haB : a ∉ B := Finset.disjoint_right.mp hDisj (Finset.mem_insert_self a S')
        have hDisj' : Disjoint B S' :=
          Disjoint.mono_right (Finset.subset_insert a S') hDisj
        have haBS' : a ∉ B ∪ S' := by
          simp [haB, haS']
        have hUnionEq : B ∪ insert a S' = insert a (B ∪ S') := by
          ext x; simp
        have haMem : a ∈ B ∪ insert a S' := by simp
        have hEraseEq : (B ∪ insert a S').erase a = B ∪ S' := by
          rw [hUnionEq, Finset.erase_insert haBS']
        have hStep := hEraseVertChi (B ∪ insert a S') a haMem
        dsimp only at hStep
        rw [hEraseEq] at hStep
        have hLaEq : (B ∪ S').filter (fun v =>
              ({a, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ insert a S')) =
            B.filter (fun v =>
              ({a, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ insert a S')) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hvB | hvS', hedge⟩
            · exact ⟨hvB, hedge⟩
            · exfalso
              exact hIndep a (Finset.mem_insert_self a S') v (Finset.mem_insert_of_mem hvS') hedge
          · rintro ⟨hvB, hedge⟩
            exact ⟨Or.inl hvB, hedge⟩
        rw [hLaEq] at hStep
        have haLink := hLinkC a (Finset.mem_insert_self a S')
        dsimp only at haLink
        have hIndep' : ∀ u₁ ∈ S', ∀ u₂ ∈ S',
            ({u₁, u₂} : Finset (Fin (sdCombMan M₀).n)) ∉ csus_bce_BlockEdges M₀ (B ∪ S') := by
          intro u₁ hu₁ u₂ hu₂ hedge
          apply hIndep u₁ (Finset.mem_insert_of_mem hu₁) u₂ (Finset.mem_insert_of_mem hu₂)
          rw [hMemBE_pair] at hedge ⊢
          exact ⟨Finset.mem_union.mpr ((Finset.mem_union.mp hedge.1).elim Or.inl (fun h => Or.inr (Finset.mem_insert_of_mem h))),
            Finset.mem_union.mpr ((Finset.mem_union.mp hedge.2.1).elim Or.inl (fun h => Or.inr (Finset.mem_insert_of_mem h))),
            hedge.2.2⟩
        have hLinkC' : ∀ u ∈ S',
            let Lu := B.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ S'))
            (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = c := by
          intro u hu
          have hSame : B.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ S')) =
              B.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ insert a S')) := by
            ext v
            simp only [Finset.mem_filter, hMemBE_pair]
            constructor
            · rintro ⟨hvB, huM, hvM, hss⟩
              exact ⟨hvB, Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hu)),
                Finset.mem_union.mpr (Or.inl hvB), hss⟩
            · rintro ⟨hvB, _, _, hss⟩
              exact ⟨hvB, Finset.mem_union.mpr (Or.inr hu), Finset.mem_union.mpr (Or.inl hvB), hss⟩
          dsimp only
          rw [hSame]
          exact hLinkC u (Finset.mem_insert_of_mem hu)
        have hIH := ih hDisj' hIndep' hLinkC'
        have hCardIns : (insert a S').card = S'.card + 1 := Finset.card_insert_of_notMem haS'
        rw [hStep, haLink, hIH, hCardIns]
        push_cast
        ring
    have hSubcubicConnChiOne : ∀ (m : ℕ) (V : Finset (Fin (sdCombMan M₀).n)),
        V.card = m →
        csus_bce_BlockTris M₀ V = ∅ →
        csus_bce_BlockGraphConn M₀ V →
        (∀ u ∈ V, ((V.erase u).filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V)).card ≤ 2) →
        (∃ u₀ ∈ V, ((V.erase u₀).filter (fun v => ({u₀, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V)).card ≤ 1) →
        blockChi V = 1 := by
      intro m
      induction m with
      | zero =>
        intro V hcard _ hconn _ _
        rcases hconn.1 with ⟨x, hx⟩
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      | succ k ih =>
        intro V hcard hTris hconn hMaxDeg ⟨u₀, hu₀, hLeaf⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hE0 : csus_bce_BlockEdges M₀ V = ∅ := by
            ext e
            simp only [Finset.notMem_empty, iff_false]
            intro he
            have hec := ((hMemBE V e).mp he).1
            have hesub := ((hMemBE V e).mp he).2.1
            have := Finset.card_le_card hesub
            omega
          dsimp only [blockChi]
          rw [hcard, hE0, hTris]
          simp
        · let V' := V.erase u₀
          let N0 := V'.filter (fun v => ({u₀, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V)
          have hV'card : V'.card = k := by
            dsimp only [V']
            have := Finset.card_erase_add_one hu₀
            omega
          have hN0_card1 : N0.card = 1 := by
            rcases Nat.eq_zero_or_pos N0.card with h0 | hpos
            · exfalso
              have hClosed : ∀ u ∈ ({u₀} : Finset (Fin (sdCombMan M₀).n)), ∀ v ∈ V,
                  ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V →
                  v ∈ ({u₀} : Finset (Fin (sdCombMan M₀).n)) := by
                intro u hu v hvV hedge
                simp only [Finset.mem_singleton] at hu ⊢
                subst u
                by_contra hvu
                have hvN0 : v ∈ N0 := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvu, hvV⟩, hedge⟩
                have := Finset.card_pos.mpr ⟨v, hvN0⟩
                omega
              have hEq := hconn.2 {u₀} (Finset.singleton_nonempty u₀)
                (Finset.singleton_subset_iff.mpr hu₀) hClosed
              have : ({u₀} : Finset (Fin (sdCombMan M₀).n)).card = V.card := congrArg Finset.card hEq
              simp only [Finset.card_singleton] at this
              omega
            · change N0.card ≤ 1 at hLeaf
              omega
          rcases Finset.card_eq_one.mp hN0_card1 with ⟨w₀, hw₀Eq⟩
          have hw₀N0 : w₀ ∈ N0 := by rw [hw₀Eq]; simp
          have hw₀V' : w₀ ∈ V' := (Finset.mem_filter.mp hw₀N0).1
          have hw₀ne : w₀ ≠ u₀ := (Finset.mem_erase.mp hw₀V').1
          have hw₀V : w₀ ∈ V := (Finset.mem_erase.mp hw₀V').2
          have huwEdge : ({u₀, w₀} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V :=
            (Finset.mem_filter.mp hw₀N0).2
          have hTris' : csus_bce_BlockTris M₀ V' = ∅ := by
            ext f
            simp only [Finset.notMem_empty, iff_false]
            intro hf
            rw [hMemBT] at hf
            have hfV : f ∈ csus_bce_BlockTris M₀ V :=
              (hMemBT V f).mpr ⟨hf.1, fun x hx => Finset.erase_subset u₀ V (hf.2.1 hx), hf.2.2⟩
            rw [hTris] at hfV
            exact Finset.notMem_empty f hfV
          have hSubDeg : ∀ u ∈ V',
              (V'.erase u).filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V') ⊆
              (V.erase u).filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V) := by
            intro u _ v hv
            rcases Finset.mem_filter.mp hv with ⟨hvEr, hedge'⟩
            rcases Finset.mem_erase.mp hvEr with ⟨hvu, hvV'⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvu, Finset.erase_subset u₀ V hvV'⟩, ?_⟩
            rw [hMemBE_pair] at hedge' ⊢
            exact ⟨Finset.erase_subset u₀ V hedge'.1, Finset.erase_subset u₀ V hedge'.2.1, hedge'.2.2⟩
          have hMaxDeg' : ∀ u ∈ V',
              ((V'.erase u).filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V')).card ≤ 2 := by
            intro u hu
            exact le_trans (Finset.card_le_card (hSubDeg u hu)) (hMaxDeg u (Finset.erase_subset u₀ V hu))
          have hLeaf' : ∃ u₁ ∈ V',
              ((V'.erase u₁).filter (fun v => ({u₁, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V')).card ≤ 1 := by
            refine ⟨w₀, hw₀V', ?_⟩
            let Nw' := (V'.erase w₀).filter (fun v => ({w₀, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V')
            let Nw := (V.erase w₀).filter (fun v => ({w₀, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V)
            have hSub_w : insert u₀ Nw' ⊆ Nw := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxNw'
              · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw₀ne.symm, hu₀⟩, ?_⟩
                rwa [Finset.pair_comm]
              · exact hSubDeg w₀ hw₀V' hxNw'
            have hu₀NotNw' : u₀ ∉ Nw' := by
              intro hmem
              have hu₀V' : u₀ ∈ V' := (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).2
              exact (Finset.mem_erase.mp hu₀V').1 rfl
            have hle1 := Finset.card_le_card hSub_w
            rw [Finset.card_insert_of_notMem hu₀NotNw'] at hle1
            have hle2 : Nw.card ≤ 2 := hMaxDeg w₀ hw₀V
            change Nw'.card ≤ 1
            omega
          have hConn' : csus_bce_BlockGraphConn M₀ V' := by
            refine ⟨⟨w₀, hw₀V'⟩, ?_⟩
            intro A' hA'ne hA'sub hA'closed
            by_cases hw₀A' : w₀ ∈ A'
            · have hInsClosed : ∀ u ∈ insert u₀ A', ∀ v ∈ V,
                  ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V → v ∈ insert u₀ A' := by
                intro u hu v hvV hedge
                by_cases hvu₀ : v = u₀
                · subst v; exact Finset.mem_insert_self u₀ A'
                · have hvV' : v ∈ V' := Finset.mem_erase.mpr ⟨hvu₀, hvV⟩
                  rcases Finset.mem_insert.mp hu with huu₀ | huA'
                  · subst u
                    have hvN0 : v ∈ N0 := Finset.mem_filter.mpr ⟨hvV', hedge⟩
                    rw [hw₀Eq, Finset.mem_singleton] at hvN0
                    subst v
                    exact Finset.mem_insert_of_mem hw₀A'
                  · have huV' : u ∈ V' := hA'sub huA'
                    have hedge' : ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V' := by
                      rw [hMemBE_pair] at hedge ⊢
                      exact ⟨huV', hvV', hedge.2.2⟩
                    exact Finset.mem_insert_of_mem (hA'closed u huA' v hvV' hedge')
              have hInsSub : insert u₀ A' ⊆ V := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxA'
                · exact hu₀
                · exact Finset.erase_subset u₀ V (hA'sub hxA')
              have hEqV := hconn.2 (insert u₀ A') (Finset.insert_nonempty u₀ A') hInsSub hInsClosed
              have hu₀NotA' : u₀ ∉ A' := fun h => (Finset.mem_erase.mp (hA'sub h)).1 rfl
              have := congrArg (fun s => s.erase u₀) hEqV
              simpa [Finset.erase_insert hu₀NotA', V'] using this
            · exfalso
              have hAClosedV : ∀ u ∈ A', ∀ v ∈ V,
                  ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V → v ∈ A' := by
                intro u huA' v hvV hedge
                have huV' : u ∈ V' := hA'sub huA'
                by_cases hvu₀ : v = u₀
                · subst hvu₀
                  have huN0 : u ∈ N0 := by
                    refine Finset.mem_filter.mpr ⟨huV', ?_⟩
                    rwa [Finset.pair_comm]
                  rw [hw₀Eq, Finset.mem_singleton] at huN0
                  subst huN0
                  exact absurd huA' hw₀A'
                · have hvV' : v ∈ V' := Finset.mem_erase.mpr ⟨hvu₀, hvV⟩
                  have hedge' : ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V' := by
                    rw [hMemBE_pair] at hedge ⊢
                    exact ⟨huV', hvV', hedge.2.2⟩
                  exact hA'closed u huA' v hvV' hedge'
              have hEqV := hconn.2 A' hA'ne (fun x hx => Finset.erase_subset u₀ V (hA'sub hx)) hAClosedV
              have hu₀A' : u₀ ∈ A' := hEqV ▸ hu₀
              exact (Finset.mem_erase.mp (hA'sub hu₀A')).1 rfl
          have hIH := ih V' hV'card hTris' hConn' hMaxDeg' hLeaf'
          have hStep := hEraseVertChi V u₀ hu₀
          dsimp only at hStep
          have hN0Edges : csus_bce_BlockEdges M₀ N0 = ∅ := by
            rw [hw₀Eq]
            exact hNoEdgesConst {w₀} (simpOf w₀).card (fun x hx => by simp at hx; subst hx; rfl)
          change blockChi V = blockChi V' + 1 - ((N0.card : ℤ) - ((csus_bce_BlockEdges M₀ N0).card : ℤ)) at hStep
          rw [hStep, hIH, hN0_card1, hN0Edges]
          simp
    have hSimpFlag : ∀ s ∈ sdVertFinset M₀,
        ∃ w₀ w₁ w₂ w₃ : Fin M₀.n,
          s ⊆ {w₀, w₁, w₂, w₃} ∧
          rk w₀ = 0 ∧ rk w₁ = 1 ∧ rk w₂ = 2 ∧ rk w₃ = 3 ∧
          leV w₀ w₁ ∧ leV w₁ w₂ ∧ leV w₂ w₃ ∧
          (∃ t ∈ M₀.tets, tetFinset t = {w₀, w₁, w₂, w₃}) := by
      intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨_, t, ht, hsub⟩
      rcases (hTetIff (tetFinset t)).mp ⟨t, ht, rfl⟩ with
        ⟨w₀, w₁, w₂, w₃, htet, hr0, hr1, hr2, hr3, hl01, hl12, hl23⟩
      exact ⟨w₀, w₁, w₂, w₃, htet ▸ hsub, hr0, hr1, hr2, hr3, hl01, hl12, hl23, t, ht, htet⟩
    have hSimpRkInj : ∀ s ∈ sdVertFinset M₀, ∀ x ∈ s, ∀ y ∈ s, rk x = rk y → x = y := by
      intro s hs x hx y hy hrk
      rcases hSimpFlag s hs with ⟨w₀, w₁, w₂, w₃, hsub, hr0, hr1, hr2, hr3, _⟩
      have hx' := hsub hx
      have hy' := hsub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;> omega
    have hEqOfRk4 : ∀ (x₀ x₁ x₂ x₃ z : Fin M₀.n),
        z ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin M₀.n)) →
        rk x₀ = 0 → rk x₁ = 1 → rk x₂ = 2 → rk x₃ = 3 →
        (rk z = 0 → x₀ = z) ∧ (rk z = 1 → x₁ = z) ∧ (rk z = 2 → x₂ = z) ∧ (rk z = 3 → x₃ = z) := by
      intro x₀ x₁ x₂ x₃ z hz hr0 hr1 hr2 hr3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; first | rfl | omega)
    have hEqOfRk3 : ∀ (x₀ x₁ x₂ z : Fin M₀.n),
        z ∈ ({x₀, x₁, x₂} : Finset (Fin M₀.n)) →
        rk x₀ = 0 → rk x₁ = 1 → rk x₂ = 2 →
        (rk z = 0 → x₀ = z) ∧ (rk z = 1 → x₁ = z) ∧ (rk z = 2 → x₂ = z) := by
      intro x₀ x₁ x₂ z hz hr0 hr1 hr2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> (intro h; first | rfl | omega)
    have hSimpCardLe4 : ∀ s ∈ sdVertFinset M₀, s.card ≤ 4 := by
      intro s hs
      rcases hSimpFlag s hs with ⟨w₀, w₁, w₂, w₃, hsub, _⟩
      exact le_trans (Finset.card_le_card hsub) (by
        calc ({w₀, w₁, w₂, w₃} : Finset (Fin M₀.n)).card
          _ ≤ ({w₁, w₂, w₃} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({w₂, w₃} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({w₃} : Finset (Fin M₀.n)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp)
    have hTetCard4 : ∀ t ∈ M₀.tets, (tetFinset t).card = 4 ∧ tetFinset t ∈ sdVertFinset M₀ := by
      intro t ht
      rcases (hTetIff (tetFinset t)).mp ⟨t, ht, rfl⟩ with
        ⟨w₀, w₁, w₂, w₃, htet, hr0, hr1, hr2, hr3, _⟩
      have h01 : w₀ ≠ w₁ := fun h => by subst h; omega
      have h02 : w₀ ≠ w₂ := fun h => by subst h; omega
      have h03 : w₀ ≠ w₃ := fun h => by subst h; omega
      have h12 : w₁ ≠ w₂ := fun h => by subst h; omega
      have h13 : w₁ ≠ w₃ := fun h => by subst h; omega
      have h23 : w₂ ≠ w₃ := fun h => by subst h; omega
      have hc4 : (tetFinset t).card = 4 := by
        rw [htet]
        simp [h01, h02, h03, h12, h13, h23]
      refine ⟨hc4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, t, ht, Finset.Subset.rfl⟩⟩
      exact Finset.card_pos.mp (by omega)
    have hFaceTetDecomp : ∀ (f : Finset (Fin M₀.n)) (t : Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n),
        f.card = 3 → f ⊆ V_S₀ → t ∈ M₀.tets → f ⊆ tetFinset t →
        ∃ w₀ w₁ w₂ w₃ : Fin M₀.n,
          f = {w₀, w₁, w₂} ∧ tetFinset t = insert w₃ f ∧ w₃ ∉ f ∧
          rk w₀ = 0 ∧ rk w₁ = 1 ∧ rk w₂ = 2 ∧ rk w₃ = 3 ∧
          leV w₀ w₁ ∧ leV w₁ w₂ ∧ leV w₂ w₃ := by
      intro f t hfc hfVS ht hft
      rcases (hTetIff (tetFinset t)).mp ⟨t, ht, rfl⟩ with
        ⟨w₀, w₁, w₂, w₃, htet, hr0, hr1, hr2, hr3, hl01, hl12, hl23⟩
      have hw₃not : w₃ ∉ f := by
        intro hw₃f
        have := hVS0_rk w₃ (hfVS hw₃f)
        omega
      have hfsub3 : f ⊆ {w₀, w₁, w₂} := by
        intro x hxf
        have hx := hft hxf
        rw [htet] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exact absurd hxf hw₃not
      have hc3_le : ({w₀, w₁, w₂} : Finset (Fin M₀.n)).card ≤ 3 := by
        calc ({w₀, w₁, w₂} : Finset (Fin M₀.n)).card
          _ ≤ ({w₁, w₂} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({w₂} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
      have hfeq : f = {w₀, w₁, w₂} := Finset.eq_of_subset_of_card_le hfsub3 (by omega)
      have htet_ins : tetFinset t = insert w₃ f := by
        rw [htet, hfeq]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]
      exact ⟨w₀, w₁, w₂, w₃, hfeq, htet_ins, hw₃not, hr0, hr1, hr2, hr3, hl01, hl12, hl23⟩
    constructor
    · intro σ hσ hσVS ⟨v₂, hv₂σ, hrv₂⟩ sgn hsgn
      rcases hVS0_pure2 σ hσ hσVS with ⟨f, hfc, hfSimp, hσf, hfVS⟩
      have hnsgn : -sgn = 1 ∨ -sgn = -1 := by
        rcases hsgn with rfl | rfl <;> simp
      have hsgn_ne : sgn ≠ -sgn := by
        rcases hsgn with rfl | rfl <;> norm_num
      rcases (hSide_face f hfc hfSimp hfVS sgn hsgn).exists with ⟨t_pos, ht_pos, hf_pos, hside_pos⟩
      rcases (hSide_face f hfc hfSimp hfVS (-sgn) hnsgn).exists with ⟨t_neg, ht_neg, hf_neg, hside_neg⟩
      rcases hFaceTetDecomp f t_pos hfc hfVS ht_pos hf_pos with
        ⟨w₀, w₁, w₂, p₃, hfeq, htet_pos, hp₃notf, hr0, hr1, hr2, hrp3, hl01, hl12, hlp3⟩
      rcases hFaceTetDecomp f t_neg hfc hfVS ht_neg hf_neg with
        ⟨w₀', w₁', w₂', q₃, hfeq', htet_neg, hq₃notf, hr0', hr1', hr2', hrq3, _, _, hlq3⟩
      have hv₂eq : v₂ = w₂ := by
        have hv₂f : v₂ ∈ f := hσf hv₂σ
        rw [hfeq] at hv₂f
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂f
        rcases hv₂f with rfl | rfl | rfl <;> omega
      have hv₂eq' : v₂ = w₂' := by
        have hv₂f : v₂ ∈ f := hσf hv₂σ
        rw [hfeq'] at hv₂f
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂f
        rcases hv₂f with rfl | rfl | rfl <;> omega
      subst hv₂eq
      have hw₂eq' : v₂ = w₂' := hv₂eq'
      have hlv2_p3 : leV v₂ p₃ := hlp3
      have hlv2_q3 : leV v₂ q₃ := hw₂eq' ▸ hlq3
      have hpq_ne : p₃ ≠ q₃ := by
        intro hpq
        subst hpq
        rw [← htet_pos] at htet_neg
        rw [htet_neg] at hside_neg
        exact hsgn_ne (hside_pos.symm.trans hside_neg)
      let U23 := Finset.univ.filter (fun z : Fin M₀.n => rk z = 3 ∧ leV v₂ z)
      have hpq_sub : ({p₃, q₃} : Finset (Fin M₀.n)) ⊆ U23 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U23]
        rcases hz with rfl | rfl
        · exact ⟨hrp3, hlv2_p3⟩
        · exact ⟨hrq3, hlv2_q3⟩
      have hU23_eq : U23 = {p₃, q₃} := by
        apply (Finset.eq_of_subset_of_card_le hpq_sub ?_).symm
        rw [Finset.card_pair hpq_ne]
        exact hD23 v₂ hr2
      have hp₃notVS : p₃ ∉ V_S₀ := fun h => by have := hVS0_rk p₃ h; omega
      have hq₃notVS : q₃ ∉ V_S₀ := fun h => by have := hVS0_rk q₃ h; omega
      have hpair_q_mem : ({v₂, q₃} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, t_neg, ht_neg, ?_⟩
        rw [htet_neg]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; exact hσf hv₂σ
        · left; rfl
      have hside_vq : sideOfSimp {v₂, q₃} = -sgn := by
        have htet_neg_sd := (hTetCard4 t_neg ht_neg).2
        have hsub : ({v₂, q₃} : Finset (Fin M₀.n)) ⊆ tetFinset t_neg := by
          rw [htet_neg]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; exact hσf hv₂σ
          · left; rfl
        have hne_inter : (({v₂, q₃} : Finset (Fin M₀.n)) ∩ V_S₀).Nonempty :=
          ⟨v₂, Finset.mem_inter.mpr ⟨by simp, hσVS hv₂σ⟩⟩
        have hnot_sub : ¬ (({v₂, q₃} : Finset (Fin M₀.n)) ⊆ V_S₀) :=
          fun h => hq₃notVS (h (by simp))
        rw [hSide_mono {v₂, q₃} hpair_q_mem (tetFinset t_neg) htet_neg_sd hsub hne_inter hnot_sub]
        exact hside_neg
      let s_min : Finset (Fin M₀.n) := insert p₃ σ
      have hs_min_sub : s_min ⊆ tetFinset t_pos := by
        rw [htet_pos]
        exact Finset.insert_subset_insert p₃ hσf
      have hs_min_sd : s_min ∈ sdVertFinset M₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty p₃ σ, t_pos, ht_pos, hs_min_sub⟩
      have hp₃notσ : p₃ ∉ σ := fun h => hp₃notVS (hσVS h)
      have hs_min_card : 2 ≤ s_min.card := by
        rw [Finset.card_insert_of_notMem hp₃notσ]
        have : 1 ≤ σ.card := Finset.card_pos.mpr ⟨v₂, hv₂σ⟩
        omega
      let u_min := mk1 s_min hs_min_sd
      let B₁ := csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ
      have hu_min_B₁ : u_min ∈ B₁ := by
        rw [hMemBV, hSimpMk1]
        have hne_inter : (s_min ∩ V_S₀).Nonempty :=
          ⟨v₂, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv₂σ, hσVS hv₂σ⟩⟩
        have hnot_sub : ¬ (s_min ⊆ V_S₀) := fun h => hp₃notVS (h (Finset.mem_insert_self p₃ σ))
        refine ⟨Finset.subset_insert p₃ σ, hne_inter, hnot_sub, ?_⟩
        rw [hSide_mono s_min hs_min_sd (tetFinset t_pos) (hTetCard4 t_pos ht_pos).2
          hs_min_sub hne_inter hnot_sub]
        exact hside_pos
      have hMinAll : ∀ u ∈ B₁, s_min ⊆ simpOf u := by
        intro u hu
        rcases (hMemBV σ sgn u).mp hu with ⟨hσu, _, hnotVS, hside_u⟩
        have hu_sd := hSimpMem u
        rcases hSimpFlag (simpOf u) hu_sd with
          ⟨x₀, x₁, x₂, x₃, husub, hrx0, hrx1, hrx2, hrx3, hlx01, hlx12, hlx23, _⟩
        have hv₂u : v₂ ∈ simpOf u := hσu hv₂σ
        have hv₂x : x₂ = v₂ :=
          (hEqOfRk4 x₀ x₁ x₂ x₃ v₂ (husub hv₂u) hrx0 hrx1 hrx2 hrx3).2.2.1 hr2
        subst x₂
        have hx0VS : x₀ ∈ V_S₀ := hVS0_down v₂ (hσVS hv₂σ) x₀ (hTrans x₀ x₁ v₂ hlx01 hlx12)
        have hx1VS : x₁ ∈ V_S₀ := hVS0_down v₂ (hσVS hv₂σ) x₁ hlx12
        have hx₃_in_u : x₃ ∈ simpOf u := by
          by_contra hx₃not
          apply hnotVS
          intro z hz
          have hzx := husub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzx
          rcases hzx with h | h | h | h
          · subst z; exact hx0VS
          · subst z; exact hx1VS
          · subst z; exact hσVS hv₂σ
          · subst z; exact absurd hz hx₃not
        have hx₃_U23 : x₃ ∈ U23 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx3, hlx23⟩
        rw [hU23_eq] at hx₃_U23
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₃_U23
        rcases hx₃_U23 with hx₃p | hx₃q
        · subst x₃; exact Finset.insert_subset_iff.mpr ⟨hx₃_in_u, hσu⟩
        · subst x₃; exfalso
          have hsub_vq : ({v₂, q₃} : Finset (Fin M₀.n)) ⊆ simpOf u := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hne_vq : (({v₂, q₃} : Finset (Fin M₀.n)) ∩ V_S₀).Nonempty :=
            ⟨v₂, Finset.mem_inter.mpr ⟨by simp, hσVS hv₂σ⟩⟩
          have hnot_vq : ¬ (({v₂, q₃} : Finset (Fin M₀.n)) ⊆ V_S₀) :=
            fun h => hq₃notVS (h (by simp))
          have hside_eq := hSide_mono {v₂, q₃} hpair_q_mem (simpOf u) hu_sd hsub_vq hne_vq hnot_vq
          rw [hside_vq, hside_u] at hside_eq
          exact hsgn_ne hside_eq.symm
      let V' := B₁.erase u_min
      have hLu_eq : V'.filter (fun v => ({u_min, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ B₁) = V' := by
        ext v
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hvV'
        rcases Finset.mem_erase.mp hvV' with ⟨hv_ne, hvB₁⟩
        rw [hMemBE_pair]
        refine ⟨hu_min_B₁, hvB₁, Or.inl ?_⟩
        rw [hSimpMk1]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hMinAll v hvB₁,
          fun heq => hv_ne ((hMk1Simp v (hSimpMem v)).symm.trans (by
            apply hSimpInj
            rw [hSimpMk1, ← heq, hSimpMk1]))⟩
      have hV'_cards : ∀ v ∈ V', (simpOf v).card = 3 ∨ (simpOf v).card = 4 := by
        intro v hvV'
        rcases Finset.mem_erase.mp hvV' with ⟨hv_ne, hvB₁⟩
        have hss : s_min ⊂ simpOf v := Finset.ssubset_iff_subset_ne.mpr ⟨hMinAll v hvB₁,
          fun heq => hv_ne (by apply hSimpInj; rw [hSimpMk1, heq])⟩
        have hlt := Finset.card_lt_card hss
        have hle4 := hSimpCardLe4 (simpOf v) (hSimpMem v)
        omega
      have hV'_noTris : csus_bce_BlockTris M₀ V' = ∅ := hNoTrisTwo V' 3 hV'_cards
      have hStep := hEraseVertChi B₁ u_min hu_min_B₁
      change blockChi B₁ = blockChi V' + 1 -
        ((((V'.filter (fun v => ({u_min, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ B₁)).card : ℤ)) -
          ((csus_bce_BlockEdges M₀ (V'.filter (fun v => ({u_min, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ B₁))).card : ℤ)) at hStep
      rw [hLu_eq] at hStep
      change blockChi B₁ = 1
      rw [hStep]
      dsimp only [blockChi]
      rw [hV'_noTris]
      simp
    · intro v₀ v₁ hσ hσVS hrv₀ hrv₁ sgn hsgn
      let B₁ := csus_blockVerts M₀ V_S₀ sideOfSimp sgn {v₀, v₁}
      have hv₀ne₁ : v₀ ≠ v₁ := fun h => by subst h; omega
      have hσ_card2 : ({v₀, v₁} : Finset (Fin M₀.n)).card = 2 := Finset.card_pair hv₀ne₁
      have hB₁_cards : ∀ u ∈ B₁, (simpOf u).card = 3 ∨ (simpOf u).card = 4 := by
        intro u hu
        rcases (hMemBV {v₀, v₁} sgn u).mp hu with ⟨hσu, _, hnotVS, _⟩
        have hne : ({v₀, v₁} : Finset (Fin M₀.n)) ≠ simpOf u := fun heq => hnotVS (heq ▸ hσVS)
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hσu, hne⟩)
        have hle4 := hSimpCardLe4 (simpOf u) (hSimpMem u)
        omega
      have hB₁_noTris : csus_bce_BlockTris M₀ B₁ = ∅ := hNoTrisTwo B₁ 3 hB₁_cards
      have hB₁_maxDeg : ∀ u ∈ B₁,
          ((B₁.erase u).filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ B₁)).card ≤ 2 := by
        intro u huB₁
        let Nu := (B₁.erase u).filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ B₁)
        have hu_sd := hSimpMem u
        have hσu : ({v₀, v₁} : Finset (Fin M₀.n)) ⊆ simpOf u := ((hMemBV {v₀, v₁} sgn u).mp huB₁).1
        rcases hB₁_cards u huB₁ with hcard3 | hcard4
        · rcases hSimpFlag (simpOf u) hu_sd with
            ⟨x₀, x₁, x₂, x₃, husub, hrx0, hrx1, hrx2, hrx3, hlx01, hlx12, hlx23, _⟩
          have hx0_eq : x₀ = v₀ :=
            (hEqOfRk4 x₀ x₁ x₂ x₃ v₀ (husub (hσu (by simp : v₀ ∈ ({v₀, v₁} : Finset (Fin M₀.n))))) hrx0 hrx1 hrx2 hrx3).1 hrv₀
          have hx1_eq : x₁ = v₁ :=
            (hEqOfRk4 x₀ x₁ x₂ x₃ v₁ (husub (hσu (by simp : v₁ ∈ ({v₀, v₁} : Finset (Fin M₀.n))))) hrx0 hrx1 hrx2 hrx3).2.1 hrv₁
          subst x₀ x₁
          have hex_w : ∃ w ∈ simpOf u, w ≠ v₀ ∧ w ≠ v₁ ∧ simpOf u = {v₀, v₁, w} := by
            have hcard_diff : (simpOf u \ {v₀, v₁}).card = 1 := by
              rw [Finset.card_sdiff_of_subset hσu, hcard3, hσ_card2]
            rcases Finset.card_eq_one.mp hcard_diff with ⟨w, hwEq⟩
            have hwMem : w ∈ simpOf u \ {v₀, v₁} := by rw [hwEq]; simp
            rcases Finset.mem_sdiff.mp hwMem with ⟨hwu, hwnot⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
            refine ⟨w, hwu, hwnot.1, hwnot.2, ?_⟩
            ext z
            constructor
            · intro hzu
              by_cases hz01 : z ∈ ({v₀, v₁} : Finset (Fin M₀.n))
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hz01 ⊢
                rcases hz01 with h | h
                · left; exact h
                · right; left; exact h
              · have hzdiff : z ∈ simpOf u \ {v₀, v₁} := Finset.mem_sdiff.mpr ⟨hzu, hz01⟩
                rw [hwEq, Finset.mem_singleton] at hzdiff
                subst z; simp
            · intro hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h | h | h
              · subst z; exact hσu (by simp)
              · subst z; exact hσu (by simp)
              · subst z; exact hwu
          rcases hex_w with ⟨w, hwu, hw0, hw1, hu_eq⟩
          have hw_sub := husub hwu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_sub
          rcases hw_sub with hw_eq | hw_eq | hw_eq | hw_eq
          · exact absurd hw_eq hw0
          · exact absurd hw_eq hw1
          · subst x₂
            let D23w := Finset.univ.filter (fun z : Fin M₀.n => rk z = 3 ∧ leV w z)
            suffices Nu.card ≤ D23w.card from le_trans this (hD23 w hrx2)
            have hv_char : ∀ v ∈ Nu, ∃ z ∈ D23w, simpOf v = insert z (simpOf u) := by
              intro v hvNu
              rcases Finset.mem_filter.mp hvNu with ⟨hvEr, hedge⟩
              rcases (hMemBE_pair B₁ u v).mp hedge with ⟨_, hvB₁, hss⟩
              have hss' : simpOf u ⊂ simpOf v := by
                rcases hss with h1 | h2
                · exact h1
                · exfalso
                  have hlt := Finset.card_lt_card h2
                  rcases hB₁_cards v hvB₁ with hc | hc <;> omega
              rcases hSimpFlag (simpOf v) (hSimpMem v) with
                ⟨y₀, y₁, y₂, y₃, hvsub, hry0, hry1, hry2, hry3, _, _, hly23, _⟩
              have hy0 : y₀ = v₀ :=
                (hEqOfRk4 y₀ y₁ y₂ y₃ v₀ (hvsub (hss'.subset (hσu (by simp : v₀ ∈ ({v₀, v₁} : Finset (Fin M₀.n)))))) hry0 hry1 hry2 hry3).1 hrv₀
              have hy1 : y₁ = v₁ :=
                (hEqOfRk4 y₀ y₁ y₂ y₃ v₁ (hvsub (hss'.subset (hσu (by simp : v₁ ∈ ({v₀, v₁} : Finset (Fin M₀.n)))))) hry0 hry1 hry2 hry3).2.1 hrv₁
              have hy2 : y₂ = w :=
                (hEqOfRk4 y₀ y₁ y₂ y₃ w (hvsub (hss'.subset hwu)) hry0 hry1 hry2 hry3).2.2.1 hrx2
              subst y₀ y₁ y₂
              have hv_card4 : (simpOf v).card = 4 := by
                have := Finset.card_lt_card hss'
                have := hSimpCardLe4 (simpOf v) (hSimpMem v)
                omega
              have hv_eq4 : simpOf v = {v₀, v₁, w, y₃} := by
                apply Finset.eq_of_subset_of_card_le hvsub
                calc ({v₀, v₁, w, y₃} : Finset (Fin M₀.n)).card
                  _ ≤ 4 := by
                    calc ({v₀, v₁, w, y₃} : Finset (Fin M₀.n)).card
                      _ ≤ ({v₁, w, y₃} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
                      _ ≤ ({w, y₃} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
                      _ ≤ ({y₃} : Finset (Fin M₀.n)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
                      _ = 4 := by simp
                  _ = (simpOf v).card := hv_card4.symm
              refine ⟨y₃, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry3, hly23⟩, ?_⟩
              rw [hv_eq4, hu_eq]
              ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> (rintro (h | h | h | h) <;> simp [h])
            have hSubImg : Nu ⊆ D23w.biUnion (fun z => Nu.filter (fun v => simpOf v = insert z (simpOf u))) := by
              intro v hv
              rcases hv_char v hv with ⟨z, hzD, hvEq⟩
              exact Finset.mem_biUnion.mpr ⟨z, hzD, Finset.mem_filter.mpr ⟨hv, hvEq⟩⟩
            calc Nu.card
              _ ≤ (D23w.biUnion (fun z => Nu.filter (fun v => simpOf v = insert z (simpOf u)))).card :=
                Finset.card_le_card hSubImg
              _ ≤ ∑ z ∈ D23w, (Nu.filter (fun v => simpOf v = insert z (simpOf u))).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _z ∈ D23w, 1 := by
                refine Finset.sum_le_sum (fun z _ => Finset.card_le_one.mpr ?_)
                intro v₁' hv₁' v₂' hv₂'
                apply hSimpInj
                rw [(Finset.mem_filter.mp hv₁').2, (Finset.mem_filter.mp hv₂').2]
              _ = D23w.card := by simp
          · subst x₃
            let D13w := Finset.univ.filter (fun z : Fin M₀.n => rk z = 2 ∧ leV v₁ z ∧ leV z w)
            have hle_v1_w : leV v₁ w := hTrans v₁ x₂ w hlx12 hlx23
            suffices Nu.card ≤ D13w.card by
              rw [hD13 v₁ w hrv₁ hrx3 hle_v1_w] at this
              exact this
            have hv_char : ∀ v ∈ Nu, ∃ z ∈ D13w, simpOf v = insert z (simpOf u) := by
              intro v hvNu
              rcases Finset.mem_filter.mp hvNu with ⟨_, hedge⟩
              rcases (hMemBE_pair B₁ u v).mp hedge with ⟨_, hvB₁, hss⟩
              have hss' : simpOf u ⊂ simpOf v := by
                rcases hss with h1 | h2
                · exact h1
                · exfalso
                  have hlt := Finset.card_lt_card h2
                  rcases hB₁_cards v hvB₁ with hc | hc <;> omega
              rcases hSimpFlag (simpOf v) (hSimpMem v) with
                ⟨y₀, y₁, y₂, y₃, hvsub, hry0, hry1, hry2, hry3, _, hly12, hly23, _⟩
              have hy0 : y₀ = v₀ :=
                (hEqOfRk4 y₀ y₁ y₂ y₃ v₀ (hvsub (hss'.subset (hσu (by simp : v₀ ∈ ({v₀, v₁} : Finset (Fin M₀.n)))))) hry0 hry1 hry2 hry3).1 hrv₀
              have hy1 : y₁ = v₁ :=
                (hEqOfRk4 y₀ y₁ y₂ y₃ v₁ (hvsub (hss'.subset (hσu (by simp : v₁ ∈ ({v₀, v₁} : Finset (Fin M₀.n)))))) hry0 hry1 hry2 hry3).2.1 hrv₁
              have hy3 : y₃ = w :=
                (hEqOfRk4 y₀ y₁ y₂ y₃ w (hvsub (hss'.subset hwu)) hry0 hry1 hry2 hry3).2.2.2 hrx3
              subst y₀ y₁ y₃
              have hv_card4 : (simpOf v).card = 4 := by
                have := Finset.card_lt_card hss'
                have := hSimpCardLe4 (simpOf v) (hSimpMem v)
                omega
              have hv_eq4 : simpOf v = {v₀, v₁, y₂, w} := by
                apply Finset.eq_of_subset_of_card_le hvsub
                calc ({v₀, v₁, y₂, w} : Finset (Fin M₀.n)).card
                  _ ≤ ({v₁, y₂, w} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
                  _ ≤ ({y₂, w} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
                  _ ≤ ({w} : Finset (Fin M₀.n)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
                  _ = (simpOf v).card := by simp [hv_card4]
              refine ⟨y₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry2, hly12, hly23⟩, ?_⟩
              rw [hv_eq4, hu_eq]
              ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> (rintro (h | h | h | h) <;> simp [h])
            have hSubImg : Nu ⊆ D13w.biUnion (fun z => Nu.filter (fun v => simpOf v = insert z (simpOf u))) := by
              intro v hv
              rcases hv_char v hv with ⟨z, hzD, hvEq⟩
              exact Finset.mem_biUnion.mpr ⟨z, hzD, Finset.mem_filter.mpr ⟨hv, hvEq⟩⟩
            calc Nu.card
              _ ≤ (D13w.biUnion (fun z => Nu.filter (fun v => simpOf v = insert z (simpOf u)))).card :=
                Finset.card_le_card hSubImg
              _ ≤ ∑ z ∈ D13w, (Nu.filter (fun v => simpOf v = insert z (simpOf u))).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _z ∈ D13w, 1 := by
                refine Finset.sum_le_sum (fun z _ => Finset.card_le_one.mpr ?_)
                intro v₁' hv₁' v₂' hv₂'
                apply hSimpInj
                rw [(Finset.mem_filter.mp hv₁').2, (Finset.mem_filter.mp hv₂').2]
              _ = D13w.card := by simp
        · rcases hSimpFlag (simpOf u) hu_sd with
            ⟨x₀, x₁, x₂, x₃, husub, hrx0, hrx1, hrx2, hrx3, _⟩
          have hx0 : x₀ = v₀ :=
            (hEqOfRk4 x₀ x₁ x₂ x₃ v₀ (husub (hσu (by simp : v₀ ∈ ({v₀, v₁} : Finset (Fin M₀.n))))) hrx0 hrx1 hrx2 hrx3).1 hrv₀
          have hx1 : x₁ = v₁ :=
            (hEqOfRk4 x₀ x₁ x₂ x₃ v₁ (husub (hσu (by simp : v₁ ∈ ({v₀, v₁} : Finset (Fin M₀.n))))) hrx0 hrx1 hrx2 hrx3).2.1 hrv₁
          subst x₀ x₁
          have hu_eq4 : simpOf u = {v₀, v₁, x₂, x₃} := by
            apply Finset.eq_of_subset_of_card_le husub
            calc ({v₀, v₁, x₂, x₃} : Finset (Fin M₀.n)).card
              _ ≤ ({v₁, x₂, x₃} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({x₂, x₃} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ ≤ ({x₃} : Finset (Fin M₀.n)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ = (simpOf u).card := by simp [hcard4]
          let Cand : Finset (Finset (Fin M₀.n)) := {{v₀, v₁, x₂}, {v₀, v₁, x₃}}
          have hCand_le2 : Cand.card ≤ 2 := by
            calc Cand.card ≤ ({{v₀, v₁, x₃}} : Finset (Finset (Fin M₀.n))).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp
          have hImgSub : Nu.image simpOf ⊆ Cand := by
            intro s hs
            rcases Finset.mem_image.mp hs with ⟨v, hvNu, rfl⟩
            rcases Finset.mem_filter.mp hvNu with ⟨_, hedge⟩
            rcases (hMemBE_pair B₁ u v).mp hedge with ⟨_, hvB₁, hss⟩
            have hss' : simpOf v ⊂ simpOf u := by
              rcases hss with h1 | h2
              · exfalso
                have hlt := Finset.card_lt_card h1
                have := hSimpCardLe4 (simpOf v) (hSimpMem v)
                omega
              · exact h2
            have hv_card3 : (simpOf v).card = 3 := by
              have := Finset.card_lt_card hss'
              rcases hB₁_cards v hvB₁ with hc | hc <;> omega
            have hσv : ({v₀, v₁} : Finset (Fin M₀.n)) ⊆ simpOf v := ((hMemBV {v₀, v₁} sgn v).mp hvB₁).1
            have hdiff1 : (simpOf v \ {v₀, v₁}).card = 1 := by
              rw [Finset.card_sdiff_of_subset hσv, hv_card3, hσ_card2]
            rcases Finset.card_eq_one.mp hdiff1 with ⟨w, hwEq⟩
            have hwMem : w ∈ simpOf v \ {v₀, v₁} := by rw [hwEq]; simp
            rcases Finset.mem_sdiff.mp hwMem with ⟨hwv, hwnot⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
            have hv_eq : simpOf v = {v₀, v₁, w} := by
              ext q
              constructor
              · intro hqv
                by_cases hq01 : q ∈ ({v₀, v₁} : Finset (Fin M₀.n))
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hq01 ⊢
                  rcases hq01 with h | h
                  · left; exact h
                  · right; left; exact h
                · have hqdiff : q ∈ simpOf v \ {v₀, v₁} := Finset.mem_sdiff.mpr ⟨hqv, hq01⟩
                  rw [hwEq, Finset.mem_singleton] at hqdiff
                  subst q; simp
              · intro hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with h | h | h
                · subst q; exact hσv (by simp)
                · subst q; exact hσv (by simp)
                · subst q; exact hwv
            have hwu : w ∈ simpOf u := hss'.subset hwv
            rw [hu_eq4] at hwu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwu
            simp only [Finset.mem_insert, Finset.mem_singleton, Cand, hv_eq]
            rcases hwu with h | h | h | h
            · exact absurd h hwnot.1
            · exact absurd h hwnot.2
            · left; rw [h]
            · right; rw [h]
          rw [← Finset.card_image_of_injective Nu hSimpInj]
          exact le_trans (Finset.card_le_card hImgSub) hCand_le2
      have hB₁_leaf : ∃ u₀ ∈ B₁,
          ((B₁.erase u₀).filter (fun v => ({u₀, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ B₁)).card ≤ 1 := by
        rcases hVS0_pure2 {v₀, v₁} hσ hσVS with ⟨f, hfc, hfSimp, hσf, hfVS⟩
        rcases (hSide_face f hfc hfSimp hfVS sgn hsgn).exists with ⟨t₀, ht₀, hft₀, hsidet₀⟩
        rcases hFaceTetDecomp f t₀ hfc hfVS ht₀ hft₀ with
          ⟨x₀, x₁, x₂, x₃, hfeq, ht₀_ins, hx₃notf, hrx0, hrx1, hrx2, hrx3, _⟩
        have hx0 : x₀ = v₀ :=
          (hEqOfRk3 x₀ x₁ x₂ v₀ (hfeq ▸ hσf (by simp : v₀ ∈ ({v₀, v₁} : Finset (Fin M₀.n)))) hrx0 hrx1 hrx2).1 hrv₀
        have hx1 : x₁ = v₁ :=
          (hEqOfRk3 x₀ x₁ x₂ v₁ (hfeq ▸ hσf (by simp : v₁ ∈ ({v₀, v₁} : Finset (Fin M₀.n)))) hrx0 hrx1 hrx2).2.1 hrv₁
        subst x₀ x₁
        have ht₀_sd := (hTetCard4 t₀ ht₀).2
        have ht₀_card4 := (hTetCard4 t₀ ht₀).1
        let u₀ := mk1 (tetFinset t₀) ht₀_sd
        have hx₃notVS : x₃ ∉ V_S₀ := fun h => by have := hVS0_rk x₃ h; omega
        have hu₀B₁ : u₀ ∈ B₁ := by
          rw [hMemBV, hSimpMk1]
          refine ⟨hσf.trans hft₀,
            ⟨v₀, Finset.mem_inter.mpr ⟨hft₀ (hσf (by simp : v₀ ∈ ({v₀, v₁} : Finset (Fin M₀.n)))),
              hσVS (by simp : v₀ ∈ ({v₀, v₁} : Finset (Fin M₀.n)))⟩⟩,
            fun h => hx₃notVS (h (ht₀_ins ▸ Finset.mem_insert_self x₃ f)), hsidet₀⟩
        refine ⟨u₀, hu₀B₁, ?_⟩
        let Nu₀ := (B₁.erase u₀).filter (fun v => ({u₀, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ B₁)
        have hImgSub1 : Nu₀.image simpOf ⊆ {{v₀, v₁, x₃}} := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨v, hvNu₀, rfl⟩
          rcases Finset.mem_filter.mp hvNu₀ with ⟨_, hedge⟩
          rcases (hMemBE_pair B₁ u₀ v).mp hedge with ⟨_, hvB₁, hss⟩
          rw [hSimpMk1] at hss
          have hss' : simpOf v ⊂ tetFinset t₀ := by
            rcases hss with h1 | h2
            · exfalso
              have := Finset.card_lt_card h1
              have := hSimpCardLe4 (simpOf v) (hSimpMem v)
              omega
            · exact h2
          rcases (hMemBV {v₀, v₁} sgn v).mp hvB₁ with ⟨hσv, _, hvnotVS, _⟩
          have hv_card3 : (simpOf v).card = 3 := by
            have := Finset.card_lt_card hss'
            rcases hB₁_cards v hvB₁ with hc | hc <;> omega
          have hx₃_in_v : x₃ ∈ simpOf v := by
            by_contra hx₃notv
            apply hvnotVS
            intro z hzv
            have hzt := hss'.subset hzv
            rw [ht₀_ins] at hzt
            rcases Finset.mem_insert.mp hzt with hzx | hzf
            · subst z; exact absurd hzv hx₃notv
            · exact hfVS hzf
          have hsub3 : ({v₀, v₁, x₃} : Finset (Fin M₀.n)) ⊆ simpOf v := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with h | h | h
            · subst z; exact hσv (by simp)
            · subst z; exact hσv (by simp)
            · subst z; exact hx₃_in_v
          have h03 : v₀ ≠ x₃ := fun h => by subst x₃; omega
          have h13 : v₁ ≠ x₃ := fun h => by subst x₃; omega
          have hc3 : ({v₀, v₁, x₃} : Finset (Fin M₀.n)).card = 3 := by
            simp [hv₀ne₁, h03, h13]
          have heq3 : simpOf v = {v₀, v₁, x₃} :=
            (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
          simp [heq3]
        rw [← Finset.card_image_of_injective Nu₀ hSimpInj]
        exact le_trans (Finset.card_le_card hImgSub1) (by simp)
      exact hSubcubicConnChiOne B₁.card B₁ rfl hB₁_noTris (hConn {v₀, v₁} hσ hσVS sgn hsgn)
        hB₁_maxDeg hB₁_leaf
  have hStage2 :
      ∀ (M₀ : CombMan3) (V_S₀ : Finset (Fin M₀.n))
        (sideOfSimp : Finset (Fin M₀.n) → ℝ) (rk : Fin M₀.n → ℕ)
        (leV : Fin M₀.n → Fin M₀.n → Prop) [DecidableRel leV],
        (M₀.tets.map tetFinset).Nodup →
        (∀ s : Finset (Fin M₀.n),
          (∃ t ∈ M₀.tets, tetFinset t = s) ↔
            ∃ w₀ w₁ w₂ w₃ : Fin M₀.n,
              s = {w₀, w₁, w₂, w₃} ∧
              rk w₀ = 0 ∧ rk w₁ = 1 ∧ rk w₂ = 2 ∧ rk w₃ = 3 ∧
              leV w₀ w₁ ∧ leV w₁ w₂ ∧ leV w₂ w₃) →
        (∀ v₁ : Fin M₀.n, rk v₁ = 1 →
          (Finset.univ.filter (fun z : Fin M₀.n => rk z = 0 ∧ leV z v₁)).card = 2) →
        (∀ v ∈ V_S₀, rk v ≤ 2) →
        (∀ u ∈ V_S₀, ∀ v : Fin M₀.n, leV v u → v ∈ V_S₀) →
        (∀ s₁ ∈ sdVertFinset M₀, ∀ s₂ ∈ sdVertFinset M₀,
          s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
        (∀ f : Finset (Fin M₀.n), f.card = 3 → M₀.isSimplexOf f → f ⊆ V_S₀ →
          ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            ∃! t₀ : Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n,
              t₀ ∈ M₀.tets ∧ f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn) →
        (∀ v₀ ∈ V_S₀, rk v₀ = 0 → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ∃ (D_tets : Finset (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n))
            (D_verts : Finset (Fin M₀.n)) (D_edges : Finset (Finset (Fin M₀.n))),
            (∀ t, t ∈ D_tets ↔ t ∈ M₀.tets ∧ v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn) ∧
            (∀ w, w ∈ D_verts ↔ w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t) ∧
            (∀ e, e ∈ D_edges ↔ e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t) ∧
            (D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ) = 1) →
        csus_bce_OrderComplexSpec M₀ →
        (∀ σ ∈ sdVertFinset M₀, σ ⊆ V_S₀ → (∃ v₂ ∈ σ, rk v₂ = 2) →
          ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            let B₁ := csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ
            let B₂ := csus_bce_BlockEdges M₀ B₁
            let B₃ := csus_bce_BlockTris M₀ B₁
            (B₁.card : ℤ) - (B₂.card : ℤ) + (B₃.card : ℤ) = 1) →
        (∀ v₀ v₁ : Fin M₀.n, ({v₀, v₁} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ →
          ({v₀, v₁} : Finset (Fin M₀.n)) ⊆ V_S₀ → rk v₀ = 0 → rk v₁ = 1 →
          ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            let B₁ := csus_blockVerts M₀ V_S₀ sideOfSimp sgn {v₀, v₁}
            let B₂ := csus_bce_BlockEdges M₀ B₁
            let B₃ := csus_bce_BlockTris M₀ B₁
            (B₁.card : ℤ) - (B₂.card : ℤ) + (B₃.card : ℤ) = 1) →
        ∀ σ ∈ sdVertFinset M₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          let B₁ := csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ
          let B₂ := csus_bce_BlockEdges M₀ B₁
          let B₃ := csus_bce_BlockTris M₀ B₁
          (B₁.card : ℤ) - (B₂.card : ℤ) + (B₃.card : ℤ) = 1 :=
    fun M₀ V_S₀ sideOfSimp rk leV [DecidableRel leV]
      hNodup hTetIff hD01 hVS0_rk hVS0_down hSide_mono hSide_face hCap hOrd hRank2 hPair01 => by
    let simpOf : Fin (sdCombMan M₀).n → Finset (Fin M₀.n) := sdSimplexDef M₀
    let mk1 : ∀ (s : Finset (Fin M₀.n)), s ∈ sdVertFinset M₀ → Fin (sdCombMan M₀).n :=
      fun s hs => sdVertEquiv M₀ ⟨s, hs⟩
    let blockChi : Finset (Fin (sdCombMan M₀).n) → ℤ := fun V =>
      (V.card : ℤ) - ((csus_bce_BlockEdges M₀ V).card : ℤ) + ((csus_bce_BlockTris M₀ V).card : ℤ)
    have hSimpMem : ∀ u : Fin (sdCombMan M₀).n, simpOf u ∈ sdVertFinset M₀ := by
      intro u; exact ((sdVertEquiv M₀).symm u).2
    have hSimpInj : Function.Injective simpOf := by
      intro u₁ u₂ h; exact (sdVertEquiv M₀).symm.injective (Subtype.ext h)
    have hSimpMk1 : ∀ (s : Finset (Fin M₀.n)) (hs : s ∈ sdVertFinset M₀),
        simpOf (mk1 s hs) = s := by
      intro s hs; change ((sdVertEquiv M₀).symm (sdVertEquiv M₀ ⟨s, hs⟩)).1 = s; simp
    have hMk1Simp : ∀ (u : Fin (sdCombMan M₀).n) (hu : simpOf u ∈ sdVertFinset M₀),
        mk1 (simpOf u) hu = u := by
      intro u hu; apply hSimpInj; exact hSimpMk1 (simpOf u) hu
    have hMemBV : ∀ (σ : Finset (Fin M₀.n)) (sgn : ℝ) (u : Fin (sdCombMan M₀).n),
        u ∈ csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ ↔
          σ ⊆ simpOf u ∧ (simpOf u ∩ V_S₀).Nonempty ∧ ¬ (simpOf u ⊆ V_S₀) ∧
            sideOfSimp (simpOf u) = sgn := by
      intro σ sgn u
      unfold csus_blockVerts
      rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter, simpOf]
    have hMemBE : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (e : Finset (Fin (sdCombMan M₀).n)),
        e ∈ csus_bce_BlockEdges M₀ V ↔
          e.card = 2 ∧ e ⊆ V ∧
            ∀ u₁ ∈ e, ∀ u₂ ∈ e, simpOf u₁ ⊆ simpOf u₂ ∨ simpOf u₂ ⊆ simpOf u₁ := by
      intro V e; unfold csus_bce_BlockEdges; rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hOrd e]
      exact ⟨fun ⟨hc, ⟨_, hcomp⟩, hsub⟩ => ⟨hc, hsub, hcomp⟩,
        fun ⟨hc, hsub, hcomp⟩ => ⟨hc, ⟨Finset.card_pos.mp (by omega), hcomp⟩, hsub⟩⟩
    have hMemBT : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (f : Finset (Fin (sdCombMan M₀).n)),
        f ∈ csus_bce_BlockTris M₀ V ↔
          f.card = 3 ∧ f ⊆ V ∧
            ∀ u₁ ∈ f, ∀ u₂ ∈ f, simpOf u₁ ⊆ simpOf u₂ ∨ simpOf u₂ ⊆ simpOf u₁ := by
      intro V f; unfold csus_bce_BlockTris; rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hOrd f]
      exact ⟨fun ⟨hc, ⟨_, hcomp⟩, hsub⟩ => ⟨hc, hsub, hcomp⟩,
        fun ⟨hc, hsub, hcomp⟩ => ⟨hc, ⟨Finset.card_pos.mp (by omega), hcomp⟩, hsub⟩⟩
    have hMemBE_pair : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (u v : Fin (sdCombMan M₀).n),
        ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V ↔
          u ∈ V ∧ v ∈ V ∧ (simpOf u ⊂ simpOf v ∨ simpOf v ⊂ simpOf u) := by
      intro V u v; rw [hMemBE]
      constructor
      · rintro ⟨hc, hsub, hcomp⟩
        have huv : u ≠ v := fun heq => by subst heq; simp at hc
        have hne_s : simpOf u ≠ simpOf v := fun hs => huv (hSimpInj hs)
        rcases hcomp u (by simp) v (by simp) with h1 | h2
        · exact ⟨hsub (by simp), hsub (by simp), Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne_s⟩)⟩
        · exact ⟨hsub (by simp), hsub (by simp), Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨h2, hne_s.symm⟩)⟩
      · rintro ⟨huV, hvV, hss⟩
        have hne_s : simpOf u ≠ simpOf v := by
          rcases hss with h1 | h2
          · exact (Finset.ssubset_iff_subset_ne.mp h1).2
          · exact (Finset.ssubset_iff_subset_ne.mp h2).2.symm
        have huv : u ≠ v := fun heq => hne_s (congrArg simpOf heq)
        refine ⟨Finset.card_pair huv, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · left; exact Finset.Subset.rfl
          · exact hss.elim (fun h => Or.inl h.subset) (fun h => Or.inr h.subset)
          · exact hss.elim (fun h => Or.inr h.subset) (fun h => Or.inl h.subset)
          · left; exact Finset.Subset.rfl
    have hNoTrisTwo : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (k₀ : ℕ),
        (∀ u ∈ V, (simpOf u).card = k₀ ∨ (simpOf u).card = k₀ + 1) →
        csus_bce_BlockTris M₀ V = ∅ := by
      intro V k₀ hcards; ext f; simp only [Finset.notMem_empty, iff_false]; intro hf
      rcases (hMemBT V f).mp hf with ⟨hfc, hfsub, hcomp⟩
      rcases Finset.card_eq_three.mp hfc with ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩
      have hc1 := hcards u₁ (hfsub (by simp))
      have hc2 := hcards u₂ (hfsub (by simp))
      have hc3 := hcards u₃ (hfsub (by simp))
      have hlt12 : (simpOf u₁).card < (simpOf u₂).card ∨ (simpOf u₂).card < (simpOf u₁).card := by
        have hne : simpOf u₁ ≠ simpOf u₂ := fun h => h12 (hSimpInj h)
        exact (hcomp u₁ (by simp) u₂ (by simp)).elim
          (fun h => Or.inl (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)))
          (fun h => Or.inr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩)))
      have hlt13 : (simpOf u₁).card < (simpOf u₃).card ∨ (simpOf u₃).card < (simpOf u₁).card := by
        have hne : simpOf u₁ ≠ simpOf u₃ := fun h => h13 (hSimpInj h)
        exact (hcomp u₁ (by simp) u₃ (by simp)).elim
          (fun h => Or.inl (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)))
          (fun h => Or.inr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩)))
      have hlt23 : (simpOf u₂).card < (simpOf u₃).card ∨ (simpOf u₃).card < (simpOf u₂).card := by
        have hne : simpOf u₂ ≠ simpOf u₃ := fun h => h23 (hSimpInj h)
        exact (hcomp u₂ (by simp) u₃ (by simp)).elim
          (fun h => Or.inl (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)))
          (fun h => Or.inr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩)))
      omega
    have hNoEdgesConst : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (k₀ : ℕ),
        (∀ u ∈ V, (simpOf u).card = k₀) →
        csus_bce_BlockEdges M₀ V = ∅ := by
      intro V k₀ hcards; ext e; simp only [Finset.notMem_empty, iff_false]; intro he
      rcases Finset.card_eq_two.mp ((hMemBE V e).mp he).1 with ⟨u, v, _, rfl⟩
      rcases (hMemBE_pair V u v).mp he with ⟨hu, hv, h1 | h2⟩
      · have := Finset.card_lt_card h1; have := hcards u hu; have := hcards v hv; omega
      · have := Finset.card_lt_card h2; have := hcards u hu; have := hcards v hv; omega
    have hConstChi : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (k₀ : ℕ),
        (∀ u ∈ V, (simpOf u).card = k₀) →
        blockChi V = (V.card : ℤ) := by
      intro V k₀ hc
      have hE := hNoEdgesConst V k₀ hc
      have hT := hNoTrisTwo V k₀ (fun u hu => Or.inl (hc u hu))
      dsimp only [blockChi]; rw [hE, hT]; simp
    have hIndepConst : ∀ (B S : Finset (Fin (sdCombMan M₀).n)) (k₀ : ℕ),
        (∀ u ∈ S, (simpOf u).card = k₀) →
        ∀ u₁ ∈ S, ∀ u₂ ∈ S, ({u₁, u₂} : Finset (Fin (sdCombMan M₀).n)) ∉ csus_bce_BlockEdges M₀ (B ∪ S) := by
      intro B S k₀ hc u₁ hu₁ u₂ hu₂ hedge
      rcases (hMemBE_pair (B ∪ S) u₁ u₂).mp hedge with ⟨_, _, h1 | h2⟩
      · have := Finset.card_lt_card h1; have := hc u₁ hu₁; have := hc u₂ hu₂; omega
      · have := Finset.card_lt_card h2; have := hc u₁ hu₁; have := hc u₂ hu₂; omega
    have hEraseVertChi : ∀ (V : Finset (Fin (sdCombMan M₀).n)) (u : Fin (sdCombMan M₀).n),
        u ∈ V →
        let V' := V.erase u
        let Lu := V'.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ V)
        blockChi V = blockChi V' + 1 - ((Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ)) := by
      intro V u huV V' Lu
      have hVcard : V.card = V'.card + 1 := (Finset.card_erase_add_one huV).symm
      let E := csus_bce_BlockEdges M₀ V
      have hE_split : E.card = (E.filter (fun e => u ∈ e)).card + (E.filter (fun e => u ∉ e)).card :=
        (Finset.card_filter_add_card_filter_not (fun e => u ∈ e)).symm
      have hE_not : E.filter (fun e => u ∉ e) = csus_bce_BlockEdges M₀ V' := by
        ext e; simp only [Finset.mem_filter, E, hMemBE]
        exact ⟨fun ⟨⟨hc, hsub, hcomp⟩, hunot⟩ =>
          ⟨hc, fun x hx => Finset.mem_erase.mpr ⟨fun hxu => hunot (hxu ▸ hx), hsub hx⟩, hcomp⟩,
          fun ⟨hc, hsub, hcomp⟩ =>
          ⟨⟨hc, fun x hx => Finset.erase_subset u V (hsub hx), hcomp⟩,
            fun hu_e => (Finset.mem_erase.mp (hsub hu_e)).1 rfl⟩⟩
      have hE_in : (E.filter (fun e => u ∈ e)).card = Lu.card := by
        symm
        refine Finset.card_bij (fun v _ => ({u, v} : Finset (Fin (sdCombMan M₀).n))) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, by simp⟩
        · intro v₁ hv₁ v₂ _ heq
          have hv1ne : v₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hv₁).1).1
          have hmem : v₁ ∈ ({u, v₂} : Finset (Fin (sdCombMan M₀).n)) := by rw [← heq]; simp
          rcases Finset.mem_insert.mp hmem with rfl | h
          · exact absurd rfl hv1ne
          · exact Finset.mem_singleton.mp h
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heE, hue⟩
          rcases Finset.card_eq_two.mp ((hMemBE V e).mp heE).1 with ⟨x, y, hxy, rfl⟩
          have hsub := ((hMemBE V {x, y}).mp heE).2.1
          rcases Finset.mem_insert.mp hue with hux | hy
          · subst x
            exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨hxy.symm, hsub (by simp : y ∈ ({u, y} : Finset _))⟩, heE⟩, rfl⟩
          · rw [Finset.mem_singleton] at hy; subst y
            have hpair : ({u, x} : Finset (Fin (sdCombMan M₀).n)) = {x, u} := Finset.pair_comm u x
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨hxy, hsub (by simp : x ∈ ({x, u} : Finset _))⟩, hpair.symm ▸ heE⟩, hpair⟩
      let T := csus_bce_BlockTris M₀ V
      have hT_split : T.card = (T.filter (fun f => u ∈ f)).card + (T.filter (fun f => u ∉ f)).card :=
        (Finset.card_filter_add_card_filter_not (fun f => u ∈ f)).symm
      have hT_not : T.filter (fun f => u ∉ f) = csus_bce_BlockTris M₀ V' := by
        ext f; simp only [Finset.mem_filter, T, hMemBT]
        exact ⟨fun ⟨⟨hc, hsub, hcomp⟩, hunot⟩ =>
          ⟨hc, fun x hx => Finset.mem_erase.mpr ⟨fun hxu => hunot (hxu ▸ hx), hsub hx⟩, hcomp⟩,
          fun ⟨hc, hsub, hcomp⟩ =>
          ⟨⟨hc, fun x hx => Finset.erase_subset u V (hsub hx), hcomp⟩,
            fun hu_f => (Finset.mem_erase.mp (hsub hu_f)).1 rfl⟩⟩
      have hT_in : (T.filter (fun f => u ∈ f)).card = (csus_bce_BlockEdges M₀ Lu).card := by
        symm
        refine Finset.card_bij (fun e _ => insert u e) ?_ ?_ ?_
        · intro e he
          rcases (hMemBE Lu e).mp he with ⟨hec, hesub, hecomp⟩
          have hunote : u ∉ e := fun hue =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (hesub hue)).1).1 rfl
          refine Finset.mem_filter.mpr ⟨(hMemBT V (insert u e)).mpr
            ⟨by rw [Finset.card_insert_of_notMem hunote, hec], ?_, ?_⟩, Finset.mem_insert_self u e⟩
          · intro x hx; rcases Finset.mem_insert.mp hx with hxu | hxe
            · subst x; exact huV
            · exact Finset.erase_subset u V (Finset.mem_filter.mp (hesub hxe)).1
          · intro x hx y hy
            rcases Finset.mem_insert.mp hx with hxu | hxe <;> rcases Finset.mem_insert.mp hy with hyu | hye
            · subst x y; left; exact Finset.Subset.rfl
            · subst x
              exact ((hMemBE_pair V u y).mp (Finset.mem_filter.mp (hesub hye)).2).2.2.elim
                (fun h => Or.inl h.subset) (fun h => Or.inr h.subset)
            · subst y
              exact ((hMemBE_pair V u x).mp (Finset.mem_filter.mp (hesub hxe)).2).2.2.elim
                (fun h => Or.inr h.subset) (fun h => Or.inl h.subset)
            · exact hecomp x hxe y hye
        · intro e₁ he₁ e₂ he₂ heq
          have hu1 : u ∉ e₁ := fun h =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (((hMemBE Lu e₁).mp he₁).2.1 h)).1).1 rfl
          have hu2 : u ∉ e₂ := fun h =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (((hMemBE Lu e₂).mp he₂).2.1 h)).1).1 rfl
          have := congrArg (fun s => s.erase u) heq
          simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfT, huf⟩
          rcases (hMemBT V f).mp hfT with ⟨hfc, hfsub, hfcomp⟩
          refine ⟨f.erase u, (hMemBE Lu (f.erase u)).mpr ⟨by have := Finset.card_erase_add_one huf; omega, ?_, ?_⟩,
            Finset.insert_erase huf⟩
          · intro v hv
            rcases Finset.mem_erase.mp hv with ⟨hvu, hvf⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvu, hfsub hvf⟩,
              (hMemBE_pair V u v).mpr ⟨huV, hfsub hvf, ?_⟩⟩
            have hne_s : simpOf u ≠ simpOf v := fun hs => hvu.symm (hSimpInj hs)
            exact (hfcomp u huf v hvf).elim
              (fun h => Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne_s⟩))
              (fun h => Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne_s.symm⟩))
          · intro x hx y hy
            exact hfcomp x (Finset.erase_subset u f hx) y (Finset.erase_subset u f hy)
      dsimp only [blockChi]
      have hE_eq : (csus_bce_BlockEdges M₀ V).card = Lu.card + (csus_bce_BlockEdges M₀ V').card := by
        rw [← hE_in, ← hE_not]; exact hE_split
      have hT_eq : (csus_bce_BlockTris M₀ V).card =
          (csus_bce_BlockEdges M₀ Lu).card + (csus_bce_BlockTris M₀ V').card := by
        rw [← hT_in, ← hT_not]; exact hT_split
      omega
    have hIndepBatchChi : ∀ (B S : Finset (Fin (sdCombMan M₀).n)) (c : ℤ),
        Disjoint B S →
        (∀ u₁ ∈ S, ∀ u₂ ∈ S, ({u₁, u₂} : Finset (Fin (sdCombMan M₀).n)) ∉ csus_bce_BlockEdges M₀ (B ∪ S)) →
        (∀ u ∈ S,
          let Lu := B.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ S))
          (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = c) →
        blockChi (B ∪ S) = blockChi B + (1 - c) * (S.card : ℤ) := by
      intro B S c hDisj hIndep hLinkC
      induction S using Finset.induction with
      | empty => simp
      | @insert a S' haS' ih =>
        have haB : a ∉ B := Finset.disjoint_right.mp hDisj (Finset.mem_insert_self a S')
        have hDisj' : Disjoint B S' := Disjoint.mono_right (Finset.subset_insert a S') hDisj
        have haBS' : a ∉ B ∪ S' := by simp [haB, haS']
        have hUnionEq : B ∪ insert a S' = insert a (B ∪ S') := by ext x; simp
        have hEraseEq : (B ∪ insert a S').erase a = B ∪ S' := by rw [hUnionEq, Finset.erase_insert haBS']
        have hStep := hEraseVertChi (B ∪ insert a S') a (by simp)
        dsimp only at hStep; rw [hEraseEq] at hStep
        have hLaEq : (B ∪ S').filter (fun v =>
              ({a, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ insert a S')) =
            B.filter (fun v =>
              ({a, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ insert a S')) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hvB | hvS', he⟩
            · exact ⟨hvB, he⟩
            · exact False.elim (hIndep a (Finset.mem_insert_self a S') v (Finset.mem_insert_of_mem hvS') he)
          · rintro ⟨hvB, he⟩; exact ⟨Or.inl hvB, he⟩
        rw [hLaEq] at hStep
        have haLink := hLinkC a (Finset.mem_insert_self a S'); dsimp only at haLink
        have hIndep' : ∀ u₁ ∈ S', ∀ u₂ ∈ S',
            ({u₁, u₂} : Finset (Fin (sdCombMan M₀).n)) ∉ csus_bce_BlockEdges M₀ (B ∪ S') := by
          intro u₁ hu₁ u₂ hu₂ he
          apply hIndep u₁ (Finset.mem_insert_of_mem hu₁) u₂ (Finset.mem_insert_of_mem hu₂)
          rw [hMemBE_pair] at he ⊢
          exact ⟨Finset.mem_union.mpr ((Finset.mem_union.mp he.1).elim Or.inl (fun h => Or.inr (Finset.mem_insert_of_mem h))),
            Finset.mem_union.mpr ((Finset.mem_union.mp he.2.1).elim Or.inl (fun h => Or.inr (Finset.mem_insert_of_mem h))), he.2.2⟩
        have hLinkC' : ∀ u ∈ S',
            let Lu := B.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ S'))
            (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = c := by
          intro u hu; dsimp only
          have hSame : B.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ S')) =
              B.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B ∪ insert a S')) := by
            ext v; simp only [Finset.mem_filter, hMemBE_pair]
            exact ⟨fun ⟨hvB, _, _, hss⟩ => ⟨hvB, Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hu)),
              Finset.mem_union.mpr (Or.inl hvB), hss⟩,
              fun ⟨hvB, _, _, hss⟩ => ⟨hvB, Finset.mem_union.mpr (Or.inr hu),
              Finset.mem_union.mpr (Or.inl hvB), hss⟩⟩
          rw [hSame]; exact hLinkC u (Finset.mem_insert_of_mem hu)
        rw [hStep, haLink, ih hDisj' hIndep' hLinkC', Finset.card_insert_of_notMem haS']
        push_cast; ring
    have hSimpFlag : ∀ s ∈ sdVertFinset M₀,
        ∃ w₀ w₁ w₂ w₃ : Fin M₀.n,
          s ⊆ {w₀, w₁, w₂, w₃} ∧
          rk w₀ = 0 ∧ rk w₁ = 1 ∧ rk w₂ = 2 ∧ rk w₃ = 3 ∧
          leV w₀ w₁ ∧ leV w₁ w₂ ∧ leV w₂ w₃ ∧
          (∃ t ∈ M₀.tets, tetFinset t = {w₀, w₁, w₂, w₃}) := by
      intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨_, t, ht, hsub⟩
      rcases (hTetIff (tetFinset t)).mp ⟨t, ht, rfl⟩ with
        ⟨w₀, w₁, w₂, w₃, htet, hr0, hr1, hr2, hr3, hl01, hl12, hl23⟩
      exact ⟨w₀, w₁, w₂, w₃, htet ▸ hsub, hr0, hr1, hr2, hr3, hl01, hl12, hl23, t, ht, htet⟩
    have hSimpRkInj : ∀ s ∈ sdVertFinset M₀, ∀ x ∈ s, ∀ y ∈ s, rk x = rk y → x = y := by
      intro s hs x hx y hy hrk
      rcases hSimpFlag s hs with ⟨w₀, w₁, w₂, w₃, hsub, hr0, hr1, hr2, hr3, _⟩
      have hx' := hsub hx; have hy' := hsub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;> omega
    have hEqOfRk4 : ∀ (x₀ x₁ x₂ x₃ z : Fin M₀.n),
        z ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin M₀.n)) →
        rk x₀ = 0 → rk x₁ = 1 → rk x₂ = 2 → rk x₃ = 3 →
        (rk z = 0 → x₀ = z) ∧ (rk z = 1 → x₁ = z) ∧ (rk z = 2 → x₂ = z) ∧ (rk z = 3 → x₃ = z) := by
      intro x₀ x₁ x₂ x₃ z hz hr0 hr1 hr2 hr3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; first | rfl | omega)
    have hSimpCardLe4 : ∀ s ∈ sdVertFinset M₀, s.card ≤ 4 := by
      intro s hs
      rcases hSimpFlag s hs with ⟨w₀, w₁, w₂, w₃, hsub, _⟩
      exact le_trans (Finset.card_le_card hsub) (by
        calc ({w₀, w₁, w₂, w₃} : Finset (Fin M₀.n)).card
          _ ≤ ({w₁, w₂, w₃} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({w₂, w₃} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({w₃} : Finset (Fin M₀.n)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp)
    have hTetCard4 : ∀ t ∈ M₀.tets, (tetFinset t).card = 4 ∧ tetFinset t ∈ sdVertFinset M₀ := by
      intro t ht
      rcases (hTetIff (tetFinset t)).mp ⟨t, ht, rfl⟩ with ⟨w₀, w₁, w₂, w₃, htet, hr0, hr1, hr2, hr3, _⟩
      have h01 : w₀ ≠ w₁ := fun h => by subst h; omega
      have h02 : w₀ ≠ w₂ := fun h => by subst h; omega
      have h03 : w₀ ≠ w₃ := fun h => by subst h; omega
      have h12 : w₁ ≠ w₂ := fun h => by subst h; omega
      have h13 : w₁ ≠ w₃ := fun h => by subst h; omega
      have h23 : w₂ ≠ w₃ := fun h => by subst h; omega
      have hc4 : (tetFinset t).card = 4 := by rw [htet]; simp [h01, h02, h03, h12, h13, h23]
      exact ⟨hc4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), t, ht, Finset.Subset.rfl⟩⟩
    have hSubSd : ∀ s ∈ sdVertFinset M₀, ∀ s' : Finset (Fin M₀.n), s'.Nonempty → s' ⊆ s → s' ∈ sdVertFinset M₀ := by
      intro s hs s' hne hsub
      rcases (Finset.mem_filter.mp hs).2 with ⟨_, t, ht, hst⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, t, ht, hsub.trans hst⟩
    have hFlagSwap0 : ∀ s ∈ sdVertFinset M₀, ∀ v₁ ∈ s, rk v₁ = 1 → (∀ x ∈ s, rk x ≠ 0) →
        ∀ z : Fin M₀.n, rk z = 0 → leV z v₁ → insert z s ∈ sdVertFinset M₀ := by
      intro s hs v₁ hv₁s hrv₁ hno0 z hrz hlzv₁
      rcases hSimpFlag s hs with ⟨w₀, w₁, w₂, w₃, hsub, hr0, hr1, hr2, hr3, _, hl12, hl23, _⟩
      have hw₁eq : w₁ = v₁ := (hEqOfRk4 w₀ w₁ w₂ w₃ v₁ (hsub hv₁s) hr0 hr1 hr2 hr3).2.1 hrv₁
      subst w₁
      rcases (hTetIff {z, v₁, w₂, w₃}).mpr ⟨z, v₁, w₂, w₃, rfl, hrz, hrv₁, hr2, hr3, hlzv₁, hl12, hl23⟩ with
        ⟨t', ht', htet'⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty z s, t', ht', ?_⟩
      rw [htet']
      intro x hx
      rcases Finset.mem_insert.mp hx with hxz | hxs
      · subst x; simp
      · have hx4 := hsub hxs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with h | h | h | h
        · subst x; exact absurd hr0 (hno0 w₀ hxs)
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; exact h
    have hSing1 : ∀ v₁ : Fin M₀.n, ({v₁} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ →
        v₁ ∈ V_S₀ → rk v₁ = 1 → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        blockChi (csus_blockVerts M₀ V_S₀ sideOfSimp sgn {v₁}) = 1 := by
      intro v₁ hv₁sd hv₁VS hrv₁ sgn hsgn
      let V := csus_blockVerts M₀ V_S₀ sideOfSimp sgn {v₁}
      rcases Finset.card_eq_two.mp (hD01 v₁ hrv₁) with ⟨a, b, hab, hD01_eq⟩
      have haD : a ∈ Finset.univ.filter (fun z : Fin M₀.n => rk z = 0 ∧ leV z v₁) := by rw [hD01_eq]; simp
      have hbD : b ∈ Finset.univ.filter (fun z : Fin M₀.n => rk z = 0 ∧ leV z v₁) := by rw [hD01_eq]; simp
      rcases (Finset.mem_filter.mp haD).2 with ⟨hra, hlav₁⟩
      rcases (Finset.mem_filter.mp hbD).2 with ⟨hrb, hlbv₁⟩
      have haVS : a ∈ V_S₀ := hVS0_down v₁ hv₁VS a hlav₁
      have hbVS : b ∈ V_S₀ := hVS0_down v₁ hv₁VS b hlbv₁
      have hav₁_ne : a ≠ v₁ := fun h => by subst h; omega
      have hbv₁_ne : b ≠ v₁ := fun h => by subst h; omega
      have hbv₁_sd : ({b, v₁} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ :=
        hFlagSwap0 {v₁} hv₁sd v₁ (by simp) hrv₁ (by intro x hx; simp at hx; subst hx; omega) b hrb hlbv₁
      have hbv₁_VS : ({b, v₁} : Finset (Fin M₀.n)) ⊆ V_S₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      let B_b := V.filter (fun u => b ∈ simpOf u)
      have hBb_eq : B_b = csus_blockVerts M₀ V_S₀ sideOfSimp sgn {b, v₁} := by
        ext u; simp only [Finset.mem_filter, B_b, V, hMemBV]
        constructor
        · rintro ⟨⟨hv₁u, hne, hnotVS, hside⟩, hbu⟩
          refine ⟨?_, hne, hnotVS, hside⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hbu
          · exact hv₁u (by simp)
        · rintro ⟨hbv₁u, hne, hnotVS, hside⟩
          exact ⟨⟨fun x hx => hbv₁u (by simp at hx; subst x; simp), hne, hnotVS, hside⟩,
            hbv₁u (Finset.mem_insert_self b {v₁})⟩
      have hBb_chi : blockChi B_b = 1 := by
        rw [hBb_eq]
        exact hPair01 b v₁ hbv₁_sd hbv₁_VS hrb hrv₁ sgn hsgn
      have hV_rk0 : ∀ u ∈ V, ∀ x ∈ simpOf u, rk x = 0 → x = a ∨ x = b := by
        intro u hu x hxu hrx0
        have hv₁u : v₁ ∈ simpOf u := ((hMemBV {v₁} sgn u).mp hu).1 (by simp)
        rcases hSimpFlag (simpOf u) (hSimpMem u) with
          ⟨w₀, w₁, w₂, w₃, husub, hr0, hr1, hr2, hr3, hl01, _⟩
        have hw₁ : w₁ = v₁ := (hEqOfRk4 w₀ w₁ w₂ w₃ v₁ (husub hv₁u) hr0 hr1 hr2 hr3).2.1 hrv₁
        have hw₀ : w₀ = x := (hEqOfRk4 w₀ w₁ w₂ w₃ x (husub hxu) hr0 hr1 hr2 hr3).1 hrx0
        subst w₁ w₀
        have hxD : x ∈ Finset.univ.filter (fun z : Fin M₀.n => rk z = 0 ∧ leV z v₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx0, hl01⟩
        rw [hD01_eq] at hxD
        simpa using hxD
      have hV_not_ab : ∀ u ∈ V, ¬ (a ∈ simpOf u ∧ b ∈ simpOf u) := by
        intro u _ ⟨hau, hbu⟩
        exact hab (hSimpRkInj (simpOf u) (hSimpMem u) a hau b hbu (by omega))
      have hV_card_ge2 : ∀ u ∈ V, 2 ≤ (simpOf u).card := by
        intro u hu
        rcases (hMemBV {v₁} sgn u).mp hu with ⟨hv₁u, _, hnotVS, _⟩
        have hne1 : {v₁} ≠ simpOf u := fun heq => hnotVS (heq ▸ Finset.singleton_subset_iff.mpr hv₁VS)
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hv₁u, hne1⟩)
        simp only [Finset.card_singleton] at this
        omega
      have hV_ab_card_ge3 : ∀ u ∈ V, (a ∈ simpOf u ∨ b ∈ simpOf u) → 3 ≤ (simpOf u).card := by
        intro u hu hab_u
        rcases (hMemBV {v₁} sgn u).mp hu with ⟨hv₁u, _, hnotVS, _⟩
        rcases hab_u with hau | hbu
        · have hsub : ({a, v₁} : Finset (Fin M₀.n)) ⊆ simpOf u := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hau
            · exact hv₁u (by simp)
          have hne2 : ({a, v₁} : Finset (Fin M₀.n)) ≠ simpOf u := fun heq => hnotVS (by
            rw [← heq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne2⟩)
          rw [Finset.card_pair hav₁_ne] at this; omega
        · have hsub : ({b, v₁} : Finset (Fin M₀.n)) ⊆ simpOf u := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hbu
            · exact hv₁u (by simp)
          have hne2 : ({b, v₁} : Finset (Fin M₀.n)) ≠ simpOf u := fun heq => hnotVS (by
            rw [← heq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne2⟩)
          rw [Finset.card_pair hbv₁_ne] at this; omega
      have hV_card4_ab : ∀ u ∈ V, (simpOf u).card = 4 → a ∈ simpOf u ∨ b ∈ simpOf u := by
        intro u hu hc4
        rcases hSimpFlag (simpOf u) (hSimpMem u) with ⟨w₀, w₁, w₂, w₃, husub, hr0, _⟩
        have hu_eq : simpOf u = {w₀, w₁, w₂, w₃} := by
          apply Finset.eq_of_subset_of_card_le husub
          calc ({w₀, w₁, w₂, w₃} : Finset (Fin M₀.n)).card
            _ ≤ ({w₁, w₂, w₃} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({w₂, w₃} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({w₃} : Finset (Fin M₀.n)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = (simpOf u).card := by simp [hc4]
        have hw₀_in : w₀ ∈ simpOf u := by rw [hu_eq]; simp
        rcases hV_rk0 u hu w₀ hw₀_in hr0 with h | h
        · left; exact h ▸ hw₀_in
        · right; exact h ▸ hw₀_in
      let U3 := V.filter (fun u => a ∉ simpOf u ∧ b ∉ simpOf u ∧ (simpOf u).card = 3)
      let U2 := V.filter (fun u => a ∉ simpOf u ∧ b ∉ simpOf u ∧ (simpOf u).card = 2)
      let A3 := V.filter (fun u => a ∈ simpOf u ∧ (simpOf u).card = 3)
      let A4 := V.filter (fun u => a ∈ simpOf u ∧ (simpOf u).card = 4)
      let R3 := B_b ∪ U3
      let R2 := R3 ∪ U2
      let R1 := R2 ∪ A3
      have hV_part : R1 ∪ A4 = V := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, R1, R2, R3, B_b, U3, U2, A3, A4]
        constructor
        · rintro ((((⟨huV, _⟩ | ⟨huV, _⟩) | ⟨huV, _⟩) | ⟨huV, _⟩) | ⟨huV, _⟩) <;> exact huV
        · intro huV
          have hge2 := hV_card_ge2 u huV
          have hle4 := hSimpCardLe4 (simpOf u) (hSimpMem u)
          by_cases hbu : b ∈ simpOf u
          · left; left; left; left; exact ⟨huV, hbu⟩
          · by_cases hau : a ∈ simpOf u
            · have hge3 := hV_ab_card_ge3 u huV (Or.inl hau)
              rcases (by omega : (simpOf u).card = 3 ∨ (simpOf u).card = 4) with hc3 | hc4
              · left; right; exact ⟨huV, hau, hc3⟩
              · right; exact ⟨huV, hau, hc4⟩
            · have hne4 : (simpOf u).card ≠ 4 := fun hc4 =>
                (hV_card4_ab u huV hc4).elim hau hbu
              rcases (by omega : (simpOf u).card = 2 ∨ (simpOf u).card = 3) with hc2 | hc3
              · left; left; right; exact ⟨huV, hau, hbu, hc2⟩
              · left; left; left; right; exact ⟨huV, hau, hbu, hc3⟩
      have hDisj_Bb_U3 : Disjoint B_b U3 := by
        rw [Finset.disjoint_left]; intro u huBb huU3
        exact (Finset.mem_filter.mp huU3).2.2.1 (Finset.mem_filter.mp huBb).2
      have hDisj_R3_U2 : Disjoint R3 U2 := by
        rw [Finset.disjoint_left]; intro u huR3 huU2
        rcases Finset.mem_filter.mp huU2 with ⟨_, _, hbu_not, hc2⟩
        rcases Finset.mem_union.mp huR3 with huBb | huU3
        · exact hbu_not (Finset.mem_filter.mp huBb).2
        · have hc3 := (Finset.mem_filter.mp huU3).2.2.2; omega
      have hDisj_R2_A3 : Disjoint R2 A3 := by
        rw [Finset.disjoint_left]; intro u huR2 huA3
        rcases Finset.mem_filter.mp huA3 with ⟨huV, hau, _⟩
        simp only [Finset.mem_union, R2, R3] at huR2
        rcases huR2 with (huBb | huU3) | huU2
        · exact hV_not_ab u huV ⟨hau, (Finset.mem_filter.mp huBb).2⟩
        · exact (Finset.mem_filter.mp huU3).2.1 hau
        · exact (Finset.mem_filter.mp huU2).2.1 hau
      have hDisj_R1_A4 : Disjoint R1 A4 := by
        rw [Finset.disjoint_left]; intro u huR1 huA4
        rcases Finset.mem_filter.mp huA4 with ⟨huV, hau, hc4⟩
        simp only [Finset.mem_union, R1, R2, R3] at huR1
        rcases huR1 with ((huBb | huU3) | huU2) | huA3
        · exact hV_not_ab u huV ⟨hau, (Finset.mem_filter.mp huBb).2⟩
        · exact (Finset.mem_filter.mp huU3).2.1 hau
        · exact (Finset.mem_filter.mp huU2).2.1 hau
        · have hc3 := (Finset.mem_filter.mp huA3).2.2; omega
      have hInsB_mem : ∀ u ∈ V, a ∉ simpOf u → b ∉ simpOf u →
          insert b (simpOf u) ∈ sdVertFinset M₀ ∧
          ∀ hs : insert b (simpOf u) ∈ sdVertFinset M₀, mk1 (insert b (simpOf u)) hs ∈ B_b := by
        intro u huV hau hbu
        rcases (hMemBV {v₁} sgn u).mp huV with ⟨hv₁u, hne, hnotVS, hside⟩
        have hno0 : ∀ x ∈ simpOf u, rk x ≠ 0 := by
          intro x hxu hrx0
          exact (hV_rk0 u huV x hxu hrx0).elim (fun h => hau (h ▸ hxu)) (fun h => hbu (h ▸ hxu))
        have hs : insert b (simpOf u) ∈ sdVertFinset M₀ :=
          hFlagSwap0 (simpOf u) (hSimpMem u) v₁ (hv₁u (by simp)) hrv₁ hno0 b hrb hlbv₁
        refine ⟨hs, fun hs' => Finset.mem_filter.mpr ⟨(hMemBV {v₁} sgn (mk1 (insert b (simpOf u)) hs')).mpr ?_, ?_⟩⟩
        · rw [hSimpMk1]
          refine ⟨hv₁u.trans (Finset.subset_insert b (simpOf u)),
            ⟨v₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (hv₁u (by simp)), hv₁VS⟩⟩,
            fun h => hnotVS ((Finset.subset_insert b (simpOf u)).trans h), ?_⟩
          rw [← hSide_mono (simpOf u) (hSimpMem u) (insert b (simpOf u)) hs'
            (Finset.subset_insert b (simpOf u)) hne hnotVS]
          exact hside
        · rw [hSimpMk1]; exact Finset.mem_insert_self b (simpOf u)
      have hWave4 : blockChi R3 = blockChi B_b := by
        have hBatch := hIndepBatchChi B_b U3 1 hDisj_Bb_U3
          (hIndepConst B_b U3 3 (fun u hu => (Finset.mem_filter.mp hu).2.2.2)) ?_
        · simpa [R3] using hBatch
        · intro z hzU3
          rcases Finset.mem_filter.mp hzU3 with ⟨hzV, haz, hbz, hcz3⟩
          rcases hInsB_mem z hzV haz hbz with ⟨hs_b, hmk_b⟩
          let ub := mk1 (insert b (simpOf z)) hs_b
          have hub_Bb : ub ∈ B_b := hmk_b hs_b
          have hLz_eq : B_b.filter (fun v => ({z, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B_b ∪ U3)) = {ub} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_singleton, hMemBE_pair]
            constructor
            · rintro ⟨hvBb, _, _, hss⟩
              have hbv : b ∈ simpOf v := (Finset.mem_filter.mp hvBb).2
              have hvV : v ∈ V := (Finset.mem_filter.mp hvBb).1
              have hss' : simpOf z ⊂ simpOf v := by
                rcases hss with h1 | h2
                · exact h1
                · exfalso; exact hbz (h2.subset hbv)
              have hins_sub : insert b (simpOf z) ⊆ simpOf v :=
                Finset.insert_subset_iff.mpr ⟨hbv, hss'.subset⟩
              have hc4 : (insert b (simpOf z)).card = 4 := by
                rw [Finset.card_insert_of_notMem hbz, hcz3]
              have hveq : simpOf v = insert b (simpOf z) :=
                (Finset.eq_of_subset_of_card_le hins_sub (by have := hSimpCardLe4 (simpOf v) (hSimpMem v); omega)).symm
              apply hSimpInj; rw [hSimpMk1]; exact hveq
            · rintro rfl
              refine ⟨hub_Bb, Finset.mem_union.mpr (Or.inr hzU3), Finset.mem_union.mpr (Or.inl hub_Bb), Or.inl ?_⟩
              rw [hSimpMk1]
              exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert b (simpOf z),
                fun heq => hbz (heq ▸ Finset.mem_insert_self b (simpOf z))⟩
          dsimp only; rw [hLz_eq]
          have hE0 := hNoEdgesConst {ub} (simpOf ub).card (fun x hx => by simp at hx; subst hx; rfl)
          rw [hE0]; simp
      have hWave3 : blockChi R2 = blockChi R3 := by
        have hBatch := hIndepBatchChi R3 U2 1 hDisj_R3_U2
          (hIndepConst R3 U2 2 (fun u hu => (Finset.mem_filter.mp hu).2.2.2)) ?_
        · simpa [R2] using hBatch
        · intro u huU2
          rcases Finset.mem_filter.mp huU2 with ⟨huV, hau, hbu, hcu2⟩
          let su := simpOf u
          let Lu := R3.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (R3 ∪ U2))
          have hR3_ge3 : ∀ v ∈ R3, 3 ≤ (simpOf v).card := by
            intro v hvR3
            rcases Finset.mem_union.mp hvR3 with hvBb | hvU3
            · exact hV_ab_card_ge3 v (Finset.mem_filter.mp hvBb).1 (Or.inr (Finset.mem_filter.mp hvBb).2)
            · have := (Finset.mem_filter.mp hvU3).2.2.2; omega
          have hLu_mem : ∀ v, v ∈ Lu ↔ v ∈ R3 ∧ su ⊆ simpOf v := by
            intro v; simp only [Finset.mem_filter, Lu, hMemBE_pair]
            constructor
            · rintro ⟨hvR3, _, _, hss⟩
              refine ⟨hvR3, ?_⟩
              rcases hss with h1 | h2
              · exact h1.subset
              · exfalso; have := Finset.card_lt_card h2; have := hR3_ge3 v hvR3; omega
            · rintro ⟨hvR3, hsub⟩
              have hne : su ≠ simpOf v := by
                intro heq; have := hR3_ge3 v hvR3; have : su.card = (simpOf v).card := congrArg Finset.card heq
                dsimp only [su] at this; omega
              exact ⟨hvR3, Finset.mem_union.mpr (Or.inr huU2), Finset.mem_union.mpr (Or.inl hvR3),
                Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)⟩
          have hLu_cards : ∀ v ∈ Lu, (simpOf v).card = 3 ∨ (simpOf v).card = 4 := by
            intro v hvLu
            have hvR3 := (hLu_mem v).mp hvLu |>.1
            have hge3 := hR3_ge3 v hvR3
            have hvV : v ∈ V := by
              rcases Finset.mem_union.mp hvR3 with h | h <;> exact (Finset.mem_filter.mp h).1
            have hle4 := hSimpCardLe4 (simpOf v) (hSimpMem v)
            omega
          have hLu_noTris : csus_bce_BlockTris M₀ Lu = ∅ := hNoTrisTwo Lu 3 hLu_cards
          have hLu_chi_eq : (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = blockChi Lu := by
            dsimp only [blockChi]; rw [hLu_noTris]; simp
          dsimp only; change (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = 1
          rw [hLu_chi_eq]
          let BLu := Lu.filter (fun v => (simpOf v).card = 3)
          let SLu := Lu.filter (fun v => (simpOf v).card = 4)
          have hLu_union : BLu ∪ SLu = Lu := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, BLu, SLu]
            exact ⟨fun h => h.elim And.left And.left,
              fun hv => (hLu_cards v hv).elim (fun hc3 => Or.inl ⟨hv, hc3⟩) (fun hc4 => Or.inr ⟨hv, hc4⟩)⟩
          have hLu_disj : Disjoint BLu SLu := by
            rw [Finset.disjoint_left]; intro v hv3 hv4
            have := (Finset.mem_filter.mp hv3).2; have := (Finset.mem_filter.mp hv4).2; omega
          rcases hInsB_mem u huV hau hbu with ⟨hs_ub, hmk_ub⟩
          let ub := mk1 (insert b su) hs_ub
          have hub_Bb : ub ∈ B_b := hmk_ub hs_ub
          have hub_card3 : (simpOf ub).card = 3 := by
            rw [hSimpMk1, Finset.card_insert_of_notMem hbu]; exact congrArg (· + 1) hcu2
          let Zu := U3.filter (fun z => su ⊆ simpOf z)
          have hub_not_Zu : ub ∉ Zu := by
            intro hmem
            have hb_not := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2.1
            rw [hSimpMk1] at hb_not
            exact hb_not (Finset.mem_insert_self b su)
          have hBLu_eq : BLu = insert ub Zu := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, BLu, Zu, hLu_mem]
            constructor
            · rintro ⟨⟨hvR3, hsub⟩, hc3⟩
              rcases Finset.mem_union.mp hvR3 with hvBb | hvU3
              · left
                have hbv : b ∈ simpOf v := (Finset.mem_filter.mp hvBb).2
                have hins : insert b su ⊆ simpOf v := Finset.insert_subset_iff.mpr ⟨hbv, hsub⟩
                have hc_ins : (insert b su).card = 3 := by
                  rw [Finset.card_insert_of_notMem hbu]; exact congrArg (· + 1) hcu2
                have hveq : simpOf v = insert b su := (Finset.eq_of_subset_of_card_le hins (by omega)).symm
                apply hSimpInj; rw [hSimpMk1]; exact hveq
              · right; exact ⟨hvU3, hsub⟩
            · rintro (h | ⟨hvU3, hsub⟩)
              · subst v
                exact ⟨⟨Finset.mem_union.mpr (Or.inl hub_Bb),
                  by rw [hSimpMk1]; exact Finset.subset_insert b su⟩, hub_card3⟩
              · exact ⟨⟨Finset.mem_union.mpr (Or.inr hvU3), hsub⟩, (Finset.mem_filter.mp hvU3).2.2.2⟩
          have hBLu_card : BLu.card = Zu.card + 1 := by
            rw [hBLu_eq, Finset.card_insert_of_notMem hub_not_Zu]
          have hSLu_card : SLu.card = Zu.card := by
            symm
            refine Finset.card_bij
              (fun z hz => mk1 (insert b (simpOf z))
                (hInsB_mem z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2.1).1)
              ?_ ?_ ?_
            · intro z hz
              rcases Finset.mem_filter.mp hz with ⟨hzU3, hsuz⟩
              rcases Finset.mem_filter.mp hzU3 with ⟨hzV, haz, hbz, hcz3⟩
              rcases hInsB_mem z hzV haz hbz with ⟨hs_z, hmk_z⟩
              refine Finset.mem_filter.mpr ⟨(hLu_mem _).mpr ⟨Finset.mem_union.mpr (Or.inl (hmk_z hs_z)), ?_⟩, ?_⟩
              · rw [hSimpMk1]; exact hsuz.trans (Finset.subset_insert b (simpOf z))
              · rw [hSimpMk1, Finset.card_insert_of_notMem hbz, hcz3]
            · intro z₁ hz₁ z₂ hz₂ heq
              have hbz1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2.2.1
              have hbz2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2.2.1
              have hs_eq : simpOf (mk1 (insert b (simpOf z₁)) _) = simpOf (mk1 (insert b (simpOf z₂)) _) :=
                congrArg simpOf heq
              rw [hSimpMk1, hSimpMk1] at hs_eq
              have her := congrArg (fun s => s.erase b) hs_eq
              rw [Finset.erase_insert hbz1, Finset.erase_insert hbz2] at her
              exact hSimpInj her
            · intro x hxSLu
              rcases Finset.mem_filter.mp hxSLu with ⟨hxLu, hcx4⟩
              rcases (hLu_mem x).mp hxLu with ⟨hxR3, hsux⟩
              have hxBb : x ∈ B_b := by
                rcases Finset.mem_union.mp hxR3 with h | h
                · exact h
                · exfalso; have := (Finset.mem_filter.mp h).2.2.2; omega
              have hxV : x ∈ V := (Finset.mem_filter.mp hxBb).1
              have hbx : b ∈ simpOf x := (Finset.mem_filter.mp hxBb).2
              have hax_not : a ∉ simpOf x := fun hax => hV_not_ab x hxV ⟨hax, hbx⟩
              let sz := (simpOf x).erase b
              have hsuz : su ⊆ sz := by
                intro q hq; exact Finset.mem_erase.mpr ⟨fun hqb => hbu (hqb ▸ hq), hsux hq⟩
              have hsz_card3 : sz.card = 3 := by dsimp only [sz]; have := Finset.card_erase_add_one hbx; omega
              have hsz_sd : sz ∈ sdVertFinset M₀ :=
                hSubSd (simpOf x) (hSimpMem x) sz (Finset.card_pos.mp (by omega)) (Finset.erase_subset b _)
              rcases (hMemBV {v₁} sgn x).mp hxV with ⟨hv₁x, _, hxnotVS, hsidex⟩
              have hv₁sz : ({v₁} : Finset (Fin M₀.n)) ⊆ sz :=
                Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hbv₁_ne.symm, hv₁x (by simp)⟩)
              have hsz_notVS : ¬ (sz ⊆ V_S₀) := by
                intro hsub; apply hxnotVS; rw [← Finset.insert_erase hbx]
                exact Finset.insert_subset_iff.mpr ⟨hbVS, hsub⟩
              have hsz_ne : (sz ∩ V_S₀).Nonempty := ⟨v₁, Finset.mem_inter.mpr ⟨hv₁sz (by simp), hv₁VS⟩⟩
              let z := mk1 sz hsz_sd
              have hzV : z ∈ V := by
                rw [hMemBV, hSimpMk1]
                refine ⟨hv₁sz, hsz_ne, hsz_notVS, ?_⟩
                rw [hSide_mono sz hsz_sd (simpOf x) (hSimpMem x) (Finset.erase_subset b _) hsz_ne hsz_notVS]
                exact hsidex
              have hzZu : z ∈ Zu := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzV, ?_, ?_, ?_⟩, ?_⟩
                · rw [hSimpMk1]; exact fun h => hax_not (Finset.erase_subset b _ h)
                · rw [hSimpMk1]; exact Finset.notMem_erase b _
                · rw [hSimpMk1]; exact hsz_card3
                · rw [hSimpMk1]; exact hsuz
              refine ⟨z, hzZu, ?_⟩
              apply hSimpInj
              rw [hSimpMk1, hSimpMk1]
              exact Finset.insert_erase hbx
          have hInner := hIndepBatchChi BLu SLu 2 hLu_disj
            (hIndepConst BLu SLu 4 (fun x hx => (Finset.mem_filter.mp hx).2)) ?_
          · rw [← hLu_union, hInner, hConstChi BLu 3 (fun v hv => (Finset.mem_filter.mp hv).2),
              hBLu_card, hSLu_card]
            push_cast; ring
          · intro x hxSLu
            rcases Finset.mem_filter.mp hxSLu with ⟨hxLu, hcx4⟩
            rcases (hLu_mem x).mp hxLu with ⟨hxR3, hsux⟩
            have hxBb : x ∈ B_b := by
              rcases Finset.mem_union.mp hxR3 with h | h
              · exact h
              · exfalso; have := (Finset.mem_filter.mp h).2.2.2; omega
            have hxV : x ∈ V := (Finset.mem_filter.mp hxBb).1
            have hbx : b ∈ simpOf x := (Finset.mem_filter.mp hxBb).2
            have hax_not : a ∉ simpOf x := fun hax => hV_not_ab x hxV ⟨hax, hbx⟩
            let sz := (simpOf x).erase b
            have hsz_card3 : sz.card = 3 := by dsimp only [sz]; have := Finset.card_erase_add_one hbx; omega
            have hsz_sd : sz ∈ sdVertFinset M₀ :=
              hSubSd (simpOf x) (hSimpMem x) sz (Finset.card_pos.mp (by omega)) (Finset.erase_subset b _)
            rcases (hMemBV {v₁} sgn x).mp hxV with ⟨hv₁x, _, hxnotVS, hsidex⟩
            have hv₁sz : ({v₁} : Finset (Fin M₀.n)) ⊆ sz :=
              Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hbv₁_ne.symm, hv₁x (by simp)⟩)
            have hsz_notVS : ¬ (sz ⊆ V_S₀) := by
              intro hsub; apply hxnotVS; rw [← Finset.insert_erase hbx]
              exact Finset.insert_subset_iff.mpr ⟨hbVS, hsub⟩
            have hsz_ne : (sz ∩ V_S₀).Nonempty := ⟨v₁, Finset.mem_inter.mpr ⟨hv₁sz (by simp), hv₁VS⟩⟩
            let zx := mk1 sz hsz_sd
            have hzx_Zu : zx ∈ Zu := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
              · rw [hMemBV, hSimpMk1]
                refine ⟨hv₁sz, hsz_ne, hsz_notVS, ?_⟩
                rw [hSide_mono sz hsz_sd (simpOf x) (hSimpMem x) (Finset.erase_subset b _) hsz_ne hsz_notVS]
                exact hsidex
              · rw [hSimpMk1]; exact fun h => hax_not (Finset.erase_subset b _ h)
              · rw [hSimpMk1]; exact Finset.notMem_erase b _
              · rw [hSimpMk1]; exact hsz_card3
              · rw [hSimpMk1]; intro q hq; exact Finset.mem_erase.mpr ⟨fun hqb => hbu (hqb ▸ hq), hsux hq⟩
            have hLx_eq : BLu.filter (fun v => ({x, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (BLu ∪ SLu)) = {ub, zx} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hMemBE_pair]
              constructor
              · rintro ⟨hvBLu, _, _, hss⟩
                have hv_c3 : (simpOf v).card = 3 := (Finset.mem_filter.mp hvBLu).2
                have hss' : simpOf v ⊂ simpOf x := by
                  rcases hss with h1 | h2
                  · exfalso; have := Finset.card_lt_card h1; omega
                  · exact h2
                rw [hBLu_eq] at hvBLu
                rcases Finset.mem_insert.mp hvBLu with hvub | hvZu
                · left; exact hvub
                · right
                  have hbv_not : b ∉ simpOf v := (Finset.mem_filter.mp (Finset.mem_filter.mp hvZu).1).2.2.1
                  have hv_sub_sz : simpOf v ⊆ sz := fun q hq =>
                    Finset.mem_erase.mpr ⟨fun hqb => hbv_not (hqb ▸ hq), hss'.subset hq⟩
                  have hveq : simpOf v = sz := Finset.eq_of_subset_of_card_le hv_sub_sz (by omega)
                  apply hSimpInj; rw [hSimpMk1]; exact hveq
              · rintro (hvub | hvzx)
                · subst v
                  have hub_BLu : ub ∈ BLu := by rw [hBLu_eq]; simp
                  refine ⟨hub_BLu, Finset.mem_union.mpr (Or.inr hxSLu), Finset.mem_union.mpr (Or.inl hub_BLu), Or.inr ?_⟩
                  rw [hSimpMk1]
                  have hins_sub : insert b su ⊆ simpOf x := Finset.insert_subset_iff.mpr ⟨hbx, hsux⟩
                  exact Finset.ssubset_iff_subset_ne.mpr ⟨hins_sub,
                    fun heq => by have : (insert b su).card = (simpOf x).card := congrArg Finset.card heq
                                  rw [Finset.card_insert_of_notMem hbu] at this
                                  change (simpOf u).card + 1 = (simpOf x).card at this
                                  omega⟩
                · subst v
                  have hzx_BLu : zx ∈ BLu := by rw [hBLu_eq]; exact Finset.mem_insert_of_mem hzx_Zu
                  refine ⟨hzx_BLu, Finset.mem_union.mpr (Or.inr hxSLu), Finset.mem_union.mpr (Or.inl hzx_BLu), Or.inr ?_⟩
                  rw [hSimpMk1]
                  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.erase_subset b _,
                    fun heq => by have : sz.card = (simpOf x).card := congrArg Finset.card heq; omega⟩
            dsimp only; rw [hLx_eq]
            have hub_ne_zx : ub ≠ zx := fun heq => hub_not_Zu (heq ▸ hzx_Zu)
            have hE0 := hNoEdgesConst {ub, zx} 3 (by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact hub_card3
              · rw [hSimpMk1]; exact hsz_card3)
            rw [Finset.card_pair hub_ne_zx, hE0]; simp
      have hWave2 : blockChi R1 = blockChi R2 := by
        have hBatch := hIndepBatchChi R2 A3 1 hDisj_R2_A3
          (hIndepConst R2 A3 3 (fun y hy => (Finset.mem_filter.mp hy).2.2)) ?_
        · simpa [R1] using hBatch
        · intro y hyA3
          rcases Finset.mem_filter.mp hyA3 with ⟨hyV, hay, hcy3⟩
          have hby_not : b ∉ simpOf y := fun hby => hV_not_ab y hyV ⟨hay, hby⟩
          rcases (hMemBV {v₁} sgn y).mp hyV with ⟨hv₁y, _, hynotVS, hsidey⟩
          let sy := (simpOf y).erase a
          have hsy_card2 : sy.card = 2 := by dsimp only [sy]; have := Finset.card_erase_add_one hay; omega
          have hsy_sd : sy ∈ sdVertFinset M₀ :=
            hSubSd (simpOf y) (hSimpMem y) sy (Finset.card_pos.mp (by omega)) (Finset.erase_subset a _)
          have hv₁sy : ({v₁} : Finset (Fin M₀.n)) ⊆ sy :=
            Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hav₁_ne.symm, hv₁y (by simp)⟩)
          have hsy_notVS : ¬ (sy ⊆ V_S₀) := by
            intro hsub; apply hynotVS; rw [← Finset.insert_erase hay]
            exact Finset.insert_subset_iff.mpr ⟨haVS, hsub⟩
          have hsy_ne : (sy ∩ V_S₀).Nonempty := ⟨v₁, Finset.mem_inter.mpr ⟨hv₁sy (by simp), hv₁VS⟩⟩
          let uy := mk1 sy hsy_sd
          have huy_U2 : uy ∈ U2 := by
            refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
            · rw [hMemBV, hSimpMk1]
              refine ⟨hv₁sy, hsy_ne, hsy_notVS, ?_⟩
              rw [hSide_mono sy hsy_sd (simpOf y) (hSimpMem y) (Finset.erase_subset a _) hsy_ne hsy_notVS]
              exact hsidey
            · rw [hSimpMk1]; exact Finset.notMem_erase a _
            · rw [hSimpMk1]; exact fun h => hby_not (Finset.erase_subset a _ h)
            · rw [hSimpMk1]; exact hsy_card2
          have huy_R2 : uy ∈ R2 := Finset.mem_union.mpr (Or.inr huy_U2)
          have hLy_eq : R2.filter (fun v => ({y, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (R2 ∪ A3)) = {uy} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_singleton, hMemBE_pair]
            constructor
            · rintro ⟨hvR2, _, _, hss⟩
              have hav_not : a ∉ simpOf v := by
                simp only [Finset.mem_union, R2, R3] at hvR2
                rcases hvR2 with (hvBb | hvU3) | hvU2
                · exact fun hav => hV_not_ab v (Finset.mem_filter.mp hvBb).1 ⟨hav, (Finset.mem_filter.mp hvBb).2⟩
                · exact (Finset.mem_filter.mp hvU3).2.1
                · exact (Finset.mem_filter.mp hvU2).2.1
              have hss' : simpOf v ⊂ simpOf y := by
                rcases hss with h1 | h2
                · exfalso; exact hav_not (h1.subset hay)
                · exact h2
              have hv_sub_sy : simpOf v ⊆ sy := fun q hq =>
                Finset.mem_erase.mpr ⟨fun hqa => hav_not (hqa ▸ hq), hss'.subset hq⟩
              have hvV : v ∈ V := by
                simp only [Finset.mem_union, R2, R3] at hvR2
                rcases hvR2 with (h | h) | h <;> exact (Finset.mem_filter.mp h).1
              have hge2 := hV_card_ge2 v hvV
              have hveq : simpOf v = sy := Finset.eq_of_subset_of_card_le hv_sub_sy (by omega)
              apply hSimpInj; rw [hSimpMk1]; exact hveq
            · rintro rfl
              refine ⟨huy_R2, Finset.mem_union.mpr (Or.inr hyA3), Finset.mem_union.mpr (Or.inl huy_R2), Or.inr ?_⟩
              rw [hSimpMk1]
              exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.erase_subset a _,
                fun heq => by have : sy.card = (simpOf y).card := congrArg Finset.card heq; omega⟩
          dsimp only; rw [hLy_eq]
          have hE0 := hNoEdgesConst {uy} 2 (fun x hx => by simp at hx; subst hx; rw [hSimpMk1]; exact hsy_card2)
          rw [hE0]; simp
      have hWave1 : blockChi V = blockChi R1 := by
        rw [← hV_part]
        have hBatch := hIndepBatchChi R1 A4 1 hDisj_R1_A4
          (hIndepConst R1 A4 4 (fun x hx => (Finset.mem_filter.mp hx).2.2)) ?_
        · simpa using hBatch
        · intro x hxA4
          rcases Finset.mem_filter.mp hxA4 with ⟨hxV, hax, hcx4⟩
          rcases (hMemBV {v₁} sgn x).mp hxV with ⟨hv₁x, _, _, hsidex⟩
          rcases hSimpFlag (simpOf x) (hSimpMem x) with
            ⟨w₀, w₁, w₂, w₃, hxsub, hr0, hr1, hr2, hr3, _⟩
          have hw₀ : w₀ = a := (hEqOfRk4 w₀ w₁ w₂ w₃ a (hxsub hax) hr0 hr1 hr2 hr3).1 hra
          have hw₁ : w₁ = v₁ := (hEqOfRk4 w₀ w₁ w₂ w₃ v₁ (hxsub (hv₁x (by simp))) hr0 hr1 hr2 hr3).2.1 hrv₁
          subst w₀ w₁
          have hx_eq : simpOf x = {a, v₁, w₂, w₃} := by
            apply Finset.eq_of_subset_of_card_le hxsub
            calc ({a, v₁, w₂, w₃} : Finset (Fin M₀.n)).card
              _ ≤ ({v₁, w₂, w₃} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({w₂, w₃} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ ≤ ({w₃} : Finset (Fin M₀.n)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ = (simpOf x).card := by simp [hcx4]
          have hw₃notVS : w₃ ∉ V_S₀ := fun h => by have := hVS0_rk w₃ h; omega
          have haw2 : a ≠ w₂ := fun h => by subst w₂; omega
          have haw3 : a ≠ w₃ := fun h => by subst w₃; omega
          have hv1w2 : v₁ ≠ w₂ := fun h => by subst w₂; omega
          have hv1w3 : v₁ ≠ w₃ := fun h => by subst w₃; omega
          have hw2w3 : w₂ ≠ w₃ := fun h => by subst w₃; omega
          let Lx := R1.filter (fun v => ({x, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (R1 ∪ A4))
          have hLx_mem : ∀ v, v ∈ Lx ↔ v ∈ V ∧ simpOf v ⊂ simpOf x := by
            intro v; simp only [Finset.mem_filter, Lx, hMemBE_pair]
            constructor
            · rintro ⟨hvR1, _, _, hss⟩
              have hvV : v ∈ V := hV_part ▸ Finset.mem_union.mpr (Or.inl hvR1)
              refine ⟨hvV, ?_⟩
              rcases hss with h1 | h2
              · exfalso; have := Finset.card_lt_card h1; have := hSimpCardLe4 (simpOf v) (hSimpMem v); omega
              · exact h2
            · rintro ⟨hvV, hss⟩
              have hvR1 : v ∈ R1 := by
                have hvU : v ∈ R1 ∪ A4 := hV_part.symm ▸ hvV
                rcases Finset.mem_union.mp hvU with h | hvA4
                · exact h
                · exfalso; have := Finset.card_lt_card hss; have := (Finset.mem_filter.mp hvA4).2.2; omega
              exact ⟨hvR1, Finset.mem_union.mpr (Or.inr hxA4), Finset.mem_union.mpr (Or.inl hvR1), Or.inr hss⟩
          have hLx_cards : ∀ v ∈ Lx, (simpOf v).card = 2 ∨ (simpOf v).card = 3 := by
            intro v hvLx
            rcases (hLx_mem v).mp hvLx with ⟨hvV, hss⟩
            have := hV_card_ge2 v hvV
            have := Finset.card_lt_card hss
            omega
          have hLx_noTris : csus_bce_BlockTris M₀ Lx = ∅ := hNoTrisTwo Lx 2 hLx_cards
          have hLx_chi_eq : (Lx.card : ℤ) - ((csus_bce_BlockEdges M₀ Lx).card : ℤ) = blockChi Lx := by
            dsimp only [blockChi]; rw [hLx_noTris]; simp
          dsimp only; change (Lx.card : ℤ) - ((csus_bce_BlockEdges M₀ Lx).card : ℤ) = 1
          rw [hLx_chi_eq]
          have hSubX_mem : ∀ s : Finset (Fin M₀.n), s ⊂ simpOf x → v₁ ∈ s → ¬ (s ⊆ V_S₀) →
              s ∈ sdVertFinset M₀ ∧ ∀ hs : s ∈ sdVertFinset M₀, mk1 s hs ∈ Lx := by
            intro s hss hv₁s hsnotVS
            have hs : s ∈ sdVertFinset M₀ := hSubSd (simpOf x) (hSimpMem x) s ⟨v₁, hv₁s⟩ hss.subset
            refine ⟨hs, fun hs' => (hLx_mem (mk1 s hs')).mpr ⟨?_, by rw [hSimpMk1]; exact hss⟩⟩
            rw [hMemBV, hSimpMk1]
            have hne_s : (s ∩ V_S₀).Nonempty := ⟨v₁, Finset.mem_inter.mpr ⟨hv₁s, hv₁VS⟩⟩
            refine ⟨Finset.singleton_subset_iff.mpr hv₁s, hne_s, hsnotVS, ?_⟩
            rw [hSide_mono s hs' (simpOf x) (hSimpMem x) hss.subset hne_s hsnotVS]
            exact hsidex
          let Lx3 := Lx.filter (fun v => (simpOf v).card = 3)
          let Lx2 := Lx.filter (fun v => (simpOf v).card = 2)
          have hLx_union : Lx3 ∪ Lx2 = Lx := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Lx3, Lx2]
            exact ⟨fun h => h.elim And.left And.left,
              fun hv => (hLx_cards v hv).elim (fun hc2 => Or.inr ⟨hv, hc2⟩) (fun hc3 => Or.inl ⟨hv, hc3⟩)⟩
          have hLx_disj : Disjoint Lx3 Lx2 := by
            rw [Finset.disjoint_left]; intro v hv3 hv2
            have := (Finset.mem_filter.mp hv3).2; have := (Finset.mem_filter.mp hv2).2; omega
          let Zout := ({w₂, w₃} : Finset (Fin M₀.n)).filter (fun z => z ∉ V_S₀)
          have hs_top_ss : ({v₁, w₂, w₃} : Finset (Fin M₀.n)) ⊂ simpOf x := by
            rw [hx_eq]
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
              right; exact hq
            · intro heq
              have ha_mem : a ∈ ({v₁, w₂, w₃} : Finset (Fin M₀.n)) := by rw [heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
              rcases ha_mem with h | h | h
              · exact hav₁_ne h
              · exact haw2 h
              · exact haw3 h
          have hs_top_c3 : ({v₁, w₂, w₃} : Finset (Fin M₀.n)).card = 3 := by simp [hv1w2, hv1w3, hw2w3]
          rcases hSubX_mem {v₁, w₂, w₃} hs_top_ss (by simp) (fun h => hw₃notVS (h (by simp))) with ⟨hs_top, hmk_top⟩
          let utop := mk1 {v₁, w₂, w₃} hs_top
          have hutop_Lx3 : utop ∈ Lx3 := Finset.mem_filter.mpr ⟨hmk_top hs_top, by rw [hSimpMk1]; exact hs_top_c3⟩
          have hZout_props : ∀ z ∈ Zout,
              ({v₁, z} : Finset (Fin M₀.n)) ⊂ simpOf x ∧ ({v₁, z} : Finset (Fin M₀.n)).card = 2 ∧
              ({a, v₁, z} : Finset (Fin M₀.n)) ⊂ simpOf x ∧ ({a, v₁, z} : Finset (Fin M₀.n)).card = 3 ∧
              ¬ (({v₁, z} : Finset (Fin M₀.n)) ⊆ V_S₀) ∧ ¬ (({a, v₁, z} : Finset (Fin M₀.n)) ⊆ V_S₀) := by
            intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hz23, hznotVS⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz23
            rcases hz23 with hzw2 | hzw3
            · subst z
              refine ⟨?_, Finset.card_pair hv1w2, ?_, by simp [hav₁_ne, haw2, hv1w2],
                fun h => hznotVS (h (by simp)), fun h => hznotVS (h (by simp))⟩
              · rw [hx_eq]; refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
                · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                  rcases hq with h | h
                  · right; left; exact h
                  · right; right; left; exact h
                · intro heq; have : ({v₁, w₂} : Finset (Fin M₀.n)).card = ({a, v₁, w₂, w₃} : Finset (Fin M₀.n)).card :=
                    congrArg Finset.card heq
                  rw [Finset.card_pair hv1w2, ← hx_eq, hcx4] at this; omega
              · rw [hx_eq]; refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
                · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                  rcases hq with h | h | h
                  · left; exact h
                  · right; left; exact h
                  · right; right; left; exact h
                · intro heq; have : ({a, v₁, w₂} : Finset (Fin M₀.n)).card = ({a, v₁, w₂, w₃} : Finset (Fin M₀.n)).card :=
                    congrArg Finset.card heq
                  have hc3 : ({a, v₁, w₂} : Finset (Fin M₀.n)).card = 3 := by simp [hav₁_ne, haw2, hv1w2]
                  rw [hc3, ← hx_eq, hcx4] at this; omega
            · subst z
              refine ⟨?_, Finset.card_pair hv1w3, ?_, by simp [hav₁_ne, haw3, hv1w3],
                fun h => hznotVS (h (by simp)), fun h => hznotVS (h (by simp))⟩
              · rw [hx_eq]; refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
                · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                  rcases hq with h | h
                  · right; left; exact h
                  · right; right; right; exact h
                · intro heq; have : ({v₁, w₃} : Finset (Fin M₀.n)).card = ({a, v₁, w₂, w₃} : Finset (Fin M₀.n)).card :=
                    congrArg Finset.card heq
                  rw [Finset.card_pair hv1w3, ← hx_eq, hcx4] at this; omega
              · rw [hx_eq]; refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
                · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                  rcases hq with h | h | h
                  · left; exact h
                  · right; left; exact h
                  · right; right; right; exact h
                · intro heq; have : ({a, v₁, w₃} : Finset (Fin M₀.n)).card = ({a, v₁, w₂, w₃} : Finset (Fin M₀.n)).card :=
                    congrArg Finset.card heq
                  have hc3 : ({a, v₁, w₃} : Finset (Fin M₀.n)).card = 3 := by simp [hav₁_ne, haw3, hv1w3]
                  rw [hc3, ← hx_eq, hcx4] at this; omega
          have hLx2_card : Lx2.card = Zout.card := by
            symm
            refine Finset.card_bij
              (fun z hz => mk1 {v₁, z} (hSubX_mem {v₁, z} (hZout_props z hz).1 (by simp) (hZout_props z hz).2.2.2.2.1).1)
              ?_ ?_ ?_
            · intro z hz
              have hp := hZout_props z hz
              rcases hSubX_mem {v₁, z} hp.1 (by simp) hp.2.2.2.2.1 with ⟨hs_vz, hmk_vz⟩
              exact Finset.mem_filter.mpr ⟨hmk_vz hs_vz, by rw [hSimpMk1]; exact hp.2.1⟩
            · intro z₁ hz₁ z₂ hz₂ heq
              have hv1z1 : v₁ ≠ z₁ := by
                rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz₁).1 with h | h
                · subst z₁; exact hv1w2
                · rw [Finset.mem_singleton] at h; subst z₁; exact hv1w3
              have hv1z2 : v₁ ≠ z₂ := by
                rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz₂).1 with h | h
                · subst z₂; exact hv1w2
                · rw [Finset.mem_singleton] at h; subst z₂; exact hv1w3
              have hs_eq := congrArg simpOf heq
              rw [hSimpMk1, hSimpMk1] at hs_eq
              have her := congrArg (fun s => s.erase v₁) hs_eq
              simp [Finset.erase_insert (Finset.notMem_singleton.mpr hv1z1),
                Finset.erase_insert (Finset.notMem_singleton.mpr hv1z2)] at her
              exact her
            · intro u₂ hu₂
              rcases Finset.mem_filter.mp hu₂ with ⟨hu₂Lx, hcu₂⟩
              rcases (hLx_mem u₂).mp hu₂Lx with ⟨hu₂V, hss₂⟩
              rcases (hMemBV {v₁} sgn u₂).mp hu₂V with ⟨hv₁u₂, _, hu₂notVS, _⟩
              have hdiff1 : (simpOf u₂ \ {v₁}).card = 1 := by
                rw [Finset.card_sdiff_of_subset hv₁u₂, hcu₂]; simp
              rcases Finset.card_eq_one.mp hdiff1 with ⟨z, hzEq⟩
              have hzMem : z ∈ simpOf u₂ \ {v₁} := by rw [hzEq]; simp
              rcases Finset.mem_sdiff.mp hzMem with ⟨hzu₂, hzv₁⟩
              rw [Finset.mem_singleton] at hzv₁
              have hu₂_eq : simpOf u₂ = {v₁, z} := by
                ext q; constructor
                · intro hq
                  by_cases hqv1 : q = v₁
                  · subst q; simp
                  · have hqd : q ∈ simpOf u₂ \ {v₁} := Finset.mem_sdiff.mpr ⟨hq, Finset.notMem_singleton.mpr hqv1⟩
                    rw [hzEq, Finset.mem_singleton] at hqd; subst q; simp
                · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with h | h
                  · subst q; exact hv₁u₂ (by simp)
                  · subst q; exact hzu₂
              have hznotVS : z ∉ V_S₀ := by
                intro hzVS; apply hu₂notVS; rw [hu₂_eq]
                intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with h | h <;> (subst q; assumption)
              have hz_in_x : z ∈ simpOf x := hss₂.subset hzu₂
              rw [hx_eq] at hz_in_x
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in_x
              have hz23 : z ∈ ({w₂, w₃} : Finset (Fin M₀.n)) := by
                rcases hz_in_x with h | h | h | h
                · subst z; exact absurd haVS hznotVS
                · exact absurd h hzv₁
                · subst z; simp
                · subst z; simp
              have hzZ : z ∈ Zout := Finset.mem_filter.mpr ⟨hz23, hznotVS⟩
              refine ⟨z, hzZ, ?_⟩
              apply hSimpInj; rw [hSimpMk1]; exact hu₂_eq.symm
          have hLx3_er_card : (Lx3.erase utop).card = Zout.card := by
            symm
            refine Finset.card_bij
              (fun z hz => mk1 {a, v₁, z}
                (hSubX_mem {a, v₁, z} (hZout_props z hz).2.2.1 (by simp) (hZout_props z hz).2.2.2.2.2).1)
              ?_ ?_ ?_
            · intro z hz
              have hp := hZout_props z hz
              rcases hSubX_mem {a, v₁, z} hp.2.2.1 (by simp) hp.2.2.2.2.2 with ⟨hs_avz, hmk_avz⟩
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hmk_avz hs_avz, by rw [hSimpMk1]; exact hp.2.2.2.1⟩⟩
              intro heq
              have hs_eq := congrArg simpOf heq
              rw [hSimpMk1, hSimpMk1] at hs_eq
              have ha_mem : a ∈ ({v₁, w₂, w₃} : Finset (Fin M₀.n)) := by rw [← hs_eq]; simp
              simp [hav₁_ne, haw2, haw3] at ha_mem
            · intro z₁ hz₁ z₂ hz₂ heq
              have hs_eq := congrArg simpOf heq
              rw [hSimpMk1, hSimpMk1] at hs_eq
              have hz1_mem : z₁ ∈ ({a, v₁, z₂} : Finset (Fin M₀.n)) := by rw [← hs_eq]; simp
              have hz1_23 := (Finset.mem_filter.mp hz₁).1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1_mem hz1_23
              rcases hz1_mem with h1 | h1 | h1
              · rcases hz1_23 with h2 | h2
                · exact absurd (h1.symm.trans h2) haw2
                · exact absurd (h1.symm.trans h2) haw3
              · rcases hz1_23 with h2 | h2
                · exact absurd (h1.symm.trans h2) hv1w2
                · exact absurd (h1.symm.trans h2) hv1w3
              · exact h1
            · intro u₃ hu₃
              rcases Finset.mem_erase.mp hu₃ with ⟨hu₃_ne, hu₃Lx3⟩
              rcases Finset.mem_filter.mp hu₃Lx3 with ⟨hu₃Lx, hcu₃⟩
              rcases (hLx_mem u₃).mp hu₃Lx with ⟨hu₃V, hss₃⟩
              rcases (hMemBV {v₁} sgn u₃).mp hu₃V with ⟨hv₁u₃, _, hu₃notVS, _⟩
              have ha_in_u₃ : a ∈ simpOf u₃ := by
                by_contra ha_not
                have hsub_top : simpOf u₃ ⊆ {v₁, w₂, w₃} := by
                  intro q hq
                  have hqx := hss₃.subset hq
                  rw [hx_eq] at hqx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hqx ⊢
                  rcases hqx with hqa | hrest
                  · subst q; exact absurd hq ha_not
                  · exact hrest
                have heq_top : simpOf u₃ = {v₁, w₂, w₃} :=
                  Finset.eq_of_subset_of_card_le hsub_top (by omega)
                exact hu₃_ne (hSimpInj (by rw [hSimpMk1]; exact heq_top))
              have hav1_sub : ({a, v₁} : Finset (Fin M₀.n)) ⊆ simpOf u₃ := by
                intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with h | h
                · subst q; exact ha_in_u₃
                · subst q; exact hv₁u₃ (by simp)
              have hdiff1 : (simpOf u₃ \ {a, v₁}).card = 1 := by
                rw [Finset.card_sdiff_of_subset hav1_sub, hcu₃, Finset.card_pair hav₁_ne]
              rcases Finset.card_eq_one.mp hdiff1 with ⟨z, hzEq⟩
              have hzMem : z ∈ simpOf u₃ \ {a, v₁} := by rw [hzEq]; simp
              rcases Finset.mem_sdiff.mp hzMem with ⟨hzu₃, hzanot⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzanot
              have hu₃_eq : simpOf u₃ = {a, v₁, z} := by
                ext q; constructor
                · intro hq
                  by_cases hqav : q ∈ ({a, v₁} : Finset (Fin M₀.n))
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hqav ⊢
                    rcases hqav with h | h
                    · left; exact h
                    · right; left; exact h
                  · have hqd : q ∈ simpOf u₃ \ {a, v₁} := Finset.mem_sdiff.mpr ⟨hq, hqav⟩
                    rw [hzEq, Finset.mem_singleton] at hqd; subst q; simp
                · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with h | h | h
                  · subst q; exact ha_in_u₃
                  · subst q; exact hv₁u₃ (by simp)
                  · subst q; exact hzu₃
              have hznotVS : z ∉ V_S₀ := by
                intro hzVS; apply hu₃notVS; rw [hu₃_eq]
                intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with h | h | h <;> (subst q; assumption)
              have hz_in_x : z ∈ simpOf x := hss₃.subset hzu₃
              rw [hx_eq] at hz_in_x
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in_x
              have hz23 : z ∈ ({w₂, w₃} : Finset (Fin M₀.n)) := by
                rcases hz_in_x with h | h | h | h
                · exact absurd h hzanot.1
                · exact absurd h hzanot.2
                · subst z; simp
                · subst z; simp
              refine ⟨z, Finset.mem_filter.mpr ⟨hz23, hznotVS⟩, ?_⟩
              apply hSimpInj; rw [hSimpMk1]; exact hu₃_eq.symm
          have hLx3_card : Lx3.card = Zout.card + 1 := by
            have := Finset.card_erase_add_one hutop_Lx3
            omega
          have hInner := hIndepBatchChi Lx3 Lx2 2 hLx_disj
            (hIndepConst Lx3 Lx2 2 (fun u₂ hu₂ => (Finset.mem_filter.mp hu₂).2)) ?_
          · rw [← hLx_union, hInner, hConstChi Lx3 3 (fun u₃ hu₃ => (Finset.mem_filter.mp hu₃).2),
              hLx3_card, hLx2_card]
            push_cast; ring
          · intro u₂ hu₂Lx2
            rcases Finset.mem_filter.mp hu₂Lx2 with ⟨hu₂Lx, hcu₂⟩
            rcases (hLx_mem u₂).mp hu₂Lx with ⟨hu₂V, hss₂⟩
            rcases (hMemBV {v₁} sgn u₂).mp hu₂V with ⟨hv₁u₂, _, hu₂notVS, _⟩
            have hdiff1 : (simpOf u₂ \ {v₁}).card = 1 := by
              rw [Finset.card_sdiff_of_subset hv₁u₂, hcu₂]; simp
            rcases Finset.card_eq_one.mp hdiff1 with ⟨z, hzEq⟩
            have hzMem : z ∈ simpOf u₂ \ {v₁} := by rw [hzEq]; simp
            rcases Finset.mem_sdiff.mp hzMem with ⟨hzu₂, hzv₁⟩
            rw [Finset.mem_singleton] at hzv₁
            have hu₂_eq : simpOf u₂ = {v₁, z} := by
              ext q; constructor
              · intro hq
                by_cases hqv1 : q = v₁
                · subst q; simp
                · have hqd : q ∈ simpOf u₂ \ {v₁} := Finset.mem_sdiff.mpr ⟨hq, Finset.notMem_singleton.mpr hqv1⟩
                  rw [hzEq, Finset.mem_singleton] at hqd; subst q; simp
              · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with h | h
                · subst q; exact hv₁u₂ (by simp)
                · subst q; exact hzu₂
            have hznotVS : z ∉ V_S₀ := by
              intro hzVS; apply hu₂notVS; rw [hu₂_eq]
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with h | h <;> (subst q; assumption)
            have hz23 : z ∈ ({w₂, w₃} : Finset (Fin M₀.n)) := by
              have hzx := hss₂.subset hzu₂; rw [hx_eq] at hzx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzx
              rcases hzx with h | h | h | h
              · subst z; exact absurd haVS hznotVS
              · exact absurd h hzv₁
              · subst z; simp
              · subst z; simp
            have hzZ : z ∈ Zout := Finset.mem_filter.mpr ⟨hz23, hznotVS⟩
            have hp := hZout_props z hzZ
            rcases hSubX_mem {a, v₁, z} hp.2.2.1 (by simp) hp.2.2.2.2.2 with ⟨hs_avz, hmk_avz⟩
            let u_avz := mk1 {a, v₁, z} hs_avz
            have hu_avz_Lx3 : u_avz ∈ Lx3 :=
              Finset.mem_filter.mpr ⟨hmk_avz hs_avz, by rw [hSimpMk1]; exact hp.2.2.2.1⟩
            have hutop_ne_avz : utop ≠ u_avz := by
              intro heq
              have hs_eq := congrArg simpOf heq
              rw [hSimpMk1, hSimpMk1] at hs_eq
              have ha_mem : a ∈ ({v₁, w₂, w₃} : Finset (Fin M₀.n)) := by rw [hs_eq]; simp
              simp [hav₁_ne, haw2, haw3] at ha_mem
            have hLu₂_eq : Lx3.filter (fun v => ({u₂, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (Lx3 ∪ Lx2)) = {utop, u_avz} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hMemBE_pair]
              constructor
              · rintro ⟨hvLx3, _, _, hss⟩
                have hv_c3 : (simpOf v).card = 3 := (Finset.mem_filter.mp hvLx3).2
                have hss' : simpOf u₂ ⊂ simpOf v := by
                  rcases hss with h1 | h2
                  · exact h1
                  · exfalso; have := Finset.card_lt_card h2; omega
                by_cases hav : a ∈ simpOf v
                · right
                  have havz_sub : ({a, v₁, z} : Finset (Fin M₀.n)) ⊆ simpOf v := by
                    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rcases hq with h | h | h
                    · subst q; exact hav
                    · subst q; exact hss'.subset (by rw [hu₂_eq]; simp)
                    · subst q; exact hss'.subset (by rw [hu₂_eq]; simp)
                  have hveq : simpOf v = {a, v₁, z} :=
                    (Finset.eq_of_subset_of_card_le havz_sub (by have := hp.2.2.2.1; omega)).symm
                  apply hSimpInj; rw [hSimpMk1]; exact hveq
                · left
                  have hv_sub_top : simpOf v ⊆ {v₁, w₂, w₃} := by
                    intro q hq
                    have hqx := ((hLx_mem v).mp (Finset.mem_filter.mp hvLx3).1).2.subset hq
                    rw [hx_eq] at hqx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hqx ⊢
                    rcases hqx with hqa | hrest
                    · subst q; exact absurd hq hav
                    · exact hrest
                  have hveq : simpOf v = {v₁, w₂, w₃} :=
                    Finset.eq_of_subset_of_card_le hv_sub_top (by omega)
                  apply hSimpInj; rw [hSimpMk1]; exact hveq
              · rintro (hvtop | hvavz)
                · subst v
                  refine ⟨hutop_Lx3, Finset.mem_union.mpr (Or.inr hu₂Lx2), Finset.mem_union.mpr (Or.inl hutop_Lx3), Or.inl ?_⟩
                  rw [hu₂_eq, hSimpMk1]
                  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
                  · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                    rcases hq with h | h
                    · left; exact h
                    · right; subst q; simpa using hz23
                  · intro heq; have : ({v₁, z} : Finset (Fin M₀.n)).card = ({v₁, w₂, w₃} : Finset (Fin M₀.n)).card :=
                      congrArg Finset.card heq
                    rw [hp.2.1, hs_top_c3] at this; omega
                · subst v
                  refine ⟨hu_avz_Lx3, Finset.mem_union.mpr (Or.inr hu₂Lx2), Finset.mem_union.mpr (Or.inl hu_avz_Lx3), Or.inl ?_⟩
                  rw [hu₂_eq, hSimpMk1]
                  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
                  · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                    right; exact hq
                  · intro heq; have : ({v₁, z} : Finset (Fin M₀.n)).card = ({a, v₁, z} : Finset (Fin M₀.n)).card :=
                      congrArg Finset.card heq
                    rw [hp.2.1, hp.2.2.2.1] at this; omega
            dsimp only; rw [hLu₂_eq]
            have hE0 := hNoEdgesConst {utop, u_avz} 3 (by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · rw [hSimpMk1]; exact hs_top_c3
              · rw [hSimpMk1]; exact hp.2.2.2.1)
            rw [Finset.card_pair hutop_ne_avz, hE0]; simp
      rw [hWave1, hWave2, hWave3, hWave4, hBb_chi]
    have hCardGe2 : ∀ σ' ∈ sdVertFinset M₀, σ' ⊆ V_S₀ → 2 ≤ σ'.card →
        ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        blockChi (csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ') = 1 := by
      intro σ' hσ' hσ'VS hcard2 sgn hsgn
      by_cases hex2 : ∃ v₂ ∈ σ', rk v₂ = 2
      · exact hRank2 σ' hσ' hσ'VS hex2 sgn hsgn
      · have hex2' : ∀ v₂ ∈ σ', rk v₂ ≠ 2 := fun v₂ hv₂ hr => hex2 ⟨v₂, hv₂, hr⟩
        have hrk01 : ∀ x ∈ σ', rk x = 0 ∨ rk x = 1 := by
          intro x hx
          have hle2 := hVS0_rk x (hσ'VS hx)
          have hne2 := hex2' x hx
          omega
        have hImgSub : σ'.image rk ⊆ {0, 1} := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hrk01 x hx
        have hInjOn : Set.InjOn rk σ' := fun x hx y hy hr => hSimpRkInj σ' hσ' x hx y hy hr
        have hImgCard : (σ'.image rk).card = σ'.card := Finset.card_image_of_injOn hInjOn
        have hle01 : (σ'.image rk).card ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card hImgSub
        have hc01 : ({0, 1} : Finset ℕ).card = 2 := by decide
        have hσ'_c2 : σ'.card = 2 := by omega
        have hImgEq : σ'.image rk = {0, 1} := Finset.eq_of_subset_of_card_le hImgSub (by omega)
        have h0_mem : 0 ∈ σ'.image rk := by rw [hImgEq]; simp
        have h1_mem : 1 ∈ σ'.image rk := by rw [hImgEq]; simp
        rcases Finset.mem_image.mp h0_mem with ⟨v₀, hv₀σ', hrv₀⟩
        rcases Finset.mem_image.mp h1_mem with ⟨v₁, hv₁σ', hrv₁⟩
        have hv01_ne : v₀ ≠ v₁ := fun h => by subst h; omega
        have hsub01 : ({v₀, v₁} : Finset (Fin M₀.n)) ⊆ σ' := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have heq01 : ({v₀, v₁} : Finset (Fin M₀.n)) = σ' :=
          Finset.eq_of_subset_of_card_le hsub01 (by rw [Finset.card_pair hv01_ne]; omega)
        rw [← heq01]
        exact hPair01 v₀ v₁ (heq01.symm ▸ hσ') (heq01.symm ▸ hσ'VS) hrv₀ hrv₁ sgn hsgn
    have hSing0 : ∀ v₀ : Fin M₀.n, ({v₀} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ →
        v₀ ∈ V_S₀ → rk v₀ = 0 → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        blockChi (csus_blockVerts M₀ V_S₀ sideOfSimp sgn {v₀}) = 1 := by
      intro v₀ hv₀sd hv₀VS hrv₀ sgn hsgn
      rcases hCap v₀ hv₀VS hrv₀ sgn hsgn with
        ⟨D_tets, D_verts, D_edges, hDtets, hDverts, hDedges, hCapEq⟩
      let Dhat := (Finset.univ : Finset (Fin (sdCombMan M₀).n)).filter (fun u =>
        v₀ ∈ simpOf u ∧ simpOf u ≠ {v₀} ∧ ∃ t ∈ D_tets, simpOf u ⊆ tetFinset t)
      have hDhat_ge2 : ∀ u ∈ Dhat, 2 ≤ (simpOf u).card := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨hv₀u, hne0, _⟩
        have hss : ({v₀} : Finset (Fin M₀.n)) ⊂ simpOf u :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hv₀u, hne0.symm⟩
        have := Finset.card_lt_card hss; simp at this; omega
      let Dhat2 := Dhat.filter (fun u => (simpOf u).card = 2)
      let Dhat3 := Dhat.filter (fun u => (simpOf u).card = 3)
      let Dhat4 := Dhat.filter (fun u => (simpOf u).card = 4)
      have hDhat_part : (Dhat2 ∪ Dhat3) ∪ Dhat4 = Dhat := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Dhat2, Dhat3, Dhat4]
        constructor
        · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
        · intro hu
          have := hDhat_ge2 u hu; have := hSimpCardLe4 (simpOf u) (hSimpMem u)
          rcases (by omega : (simpOf u).card = 2 ∨ (simpOf u).card = 3 ∨ (simpOf u).card = 4) with h2 | h3 | h4
          · left; left; exact ⟨hu, h2⟩
          · left; right; exact ⟨hu, h3⟩
          · right; exact ⟨hu, h4⟩
      have hDisj_D23 : Disjoint Dhat2 Dhat3 := by
        rw [Finset.disjoint_left]; intro u h2 h3
        have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
      have hDisj_D23_4 : Disjoint (Dhat2 ∪ Dhat3) Dhat4 := by
        rw [Finset.disjoint_left]; intro u h23 h4
        have hc4 := (Finset.mem_filter.mp h4).2
        rcases Finset.mem_union.mp h23 with h2 | h3
        · have := (Finset.mem_filter.mp h2).2; omega
        · have := (Finset.mem_filter.mp h3).2; omega
      have hCard_D2 : Dhat2.card = D_verts.card := by
        symm
        have hvw_sd : ∀ w ∈ D_verts, ({v₀, w} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ := by
          intro w hw
          rcases (hDverts w).mp hw with ⟨_, t, htD, hwt⟩
          rcases (hDtets t).mp htD with ⟨htM, hv₀t, _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, t, htM, ?_⟩
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        refine Finset.card_bij (fun w hw => mk1 {v₀, w} (hvw_sd w hw)) ?_ ?_ ?_
        · intro w hw
          rcases (hDverts w).mp hw with ⟨hwne, t, htD, hwt⟩
          rcases (hDtets t).mp htD with ⟨_, hv₀t, _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
          · rw [hSimpMk1]; simp
          · rw [hSimpMk1]; intro heq
            have : ({v₀, w} : Finset (Fin M₀.n)).card = ({v₀} : Finset (Fin M₀.n)).card := congrArg Finset.card heq
            rw [Finset.card_pair hwne.symm] at this; simp at this
          · rw [hSimpMk1]; refine ⟨t, htD, ?_⟩
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          · rw [hSimpMk1]; exact Finset.card_pair hwne.symm
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw1ne := ((hDverts w₁).mp hw₁).1
          have hw2ne := ((hDverts w₂).mp hw₂).1
          have hs_eq := congrArg simpOf heq
          rw [hSimpMk1, hSimpMk1] at hs_eq
          have her := congrArg (fun s => s.erase v₀) hs_eq
          simp [Finset.erase_insert (Finset.notMem_singleton.mpr hw1ne.symm),
            Finset.erase_insert (Finset.notMem_singleton.mpr hw2ne.symm)] at her
          exact her
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huD, hcu2⟩
          rcases (Finset.mem_filter.mp huD).2 with ⟨hv₀u, _, t, htD, hut⟩
          have hdiff1 : (simpOf u \ {v₀}).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₀u), hcu2]; simp
          rcases Finset.card_eq_one.mp hdiff1 with ⟨w, hwEq⟩
          have hwMem : w ∈ simpOf u \ {v₀} := by rw [hwEq]; simp
          rcases Finset.mem_sdiff.mp hwMem with ⟨hwu, hwne0⟩
          rw [Finset.mem_singleton] at hwne0
          have hu_eq : simpOf u = {v₀, w} := by
            ext q; constructor
            · intro hq
              by_cases hqv0 : q = v₀
              · subst hqv0; simp
              · have hqd : q ∈ simpOf u \ {v₀} := Finset.mem_sdiff.mpr ⟨hq, Finset.notMem_singleton.mpr hqv0⟩
                rw [hwEq, Finset.mem_singleton] at hqd; subst hqd; simp
            · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> assumption
          have hwDv : w ∈ D_verts := (hDverts w).mpr ⟨hwne0, t, htD, hut hwu⟩
          refine ⟨w, hwDv, ?_⟩
          apply hSimpInj; rw [hSimpMk1]; exact hu_eq.symm
      have hCard_D3 : Dhat3.card = D_edges.card := by
        symm
        have he_sd : ∀ e ∈ D_edges, insert v₀ e ∈ sdVertFinset M₀ := by
          intro e he
          rcases (hDedges e).mp he with ⟨_, _, t, htD, het⟩
          rcases (hDtets t).mp htD with ⟨htM, hv₀t, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty v₀ e, t, htM,
            Finset.insert_subset_iff.mpr ⟨hv₀t, het⟩⟩
        refine Finset.card_bij (fun e he => mk1 (insert v₀ e) (he_sd e he)) ?_ ?_ ?_
        · intro e he
          rcases (hDedges e).mp he with ⟨hec2, hv₀not, t, htD, het⟩
          rcases (hDtets t).mp htD with ⟨_, hv₀t, _⟩
          have hc3 : (insert v₀ e).card = 3 := by rw [Finset.card_insert_of_notMem hv₀not, hec2]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
          · rw [hSimpMk1]; exact Finset.mem_insert_self v₀ e
          · rw [hSimpMk1]; intro heq
            have : (insert v₀ e).card = ({v₀} : Finset (Fin M₀.n)).card := congrArg Finset.card heq
            rw [hc3] at this; simp at this
          · rw [hSimpMk1]; exact ⟨t, htD, Finset.insert_subset_iff.mpr ⟨hv₀t, het⟩⟩
          · rw [hSimpMk1]; exact hc3
        · intro e₁ he₁ e₂ he₂ heq
          have hv1 := ((hDedges e₁).mp he₁).2.1
          have hv2 := ((hDedges e₂).mp he₂).2.1
          have hs_eq := congrArg simpOf heq
          rw [hSimpMk1, hSimpMk1] at hs_eq
          have her := congrArg (fun s => s.erase v₀) hs_eq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using her
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huD, hcu3⟩
          rcases (Finset.mem_filter.mp huD).2 with ⟨hv₀u, _, t, htD, hut⟩
          let e := (simpOf u).erase v₀
          have hec2 : e.card = 2 := by dsimp only [e]; have := Finset.card_erase_add_one hv₀u; omega
          have heDe : e ∈ D_edges := (hDedges e).mpr
            ⟨hec2, Finset.notMem_erase v₀ _, t, htD, (Finset.erase_subset v₀ _).trans hut⟩
          refine ⟨e, heDe, ?_⟩
          apply hSimpInj; rw [hSimpMk1]; exact Finset.insert_erase hv₀u
      have hCard_D4 : Dhat4.card = D_tets.card := by
        symm
        refine Finset.card_bij
          (fun t ht => mk1 (tetFinset t) (hTetCard4 t ((hDtets t).mp ht).1).2) ?_ ?_ ?_
        · intro t ht
          rcases (hDtets t).mp ht with ⟨htM, hv₀t, _⟩
          have hc4 := (hTetCard4 t htM).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
          · rw [hSimpMk1]; exact hv₀t
          · rw [hSimpMk1]; intro heq
            have : (tetFinset t).card = ({v₀} : Finset (Fin M₀.n)).card := congrArg Finset.card heq
            rw [hc4] at this; simp at this
          · rw [hSimpMk1]; exact ⟨t, ht, Finset.Subset.rfl⟩
          · rw [hSimpMk1]; exact hc4
        · intro t₁ ht₁ t₂ ht₂ heq
          have hs_eq := congrArg simpOf heq
          rw [hSimpMk1, hSimpMk1] at hs_eq
          exact List.inj_on_of_nodup_map hNodup ((hDtets t₁).mp ht₁).1 ((hDtets t₂).mp ht₂).1 hs_eq
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huD, hcu4⟩
          rcases (Finset.mem_filter.mp huD).2 with ⟨_, _, t, htD, hut⟩
          have htM := ((hDtets t).mp htD).1
          have hc4 := (hTetCard4 t htM).1
          have heq_t : simpOf u = tetFinset t := Finset.eq_of_subset_of_card_le hut (by omega)
          refine ⟨t, htD, ?_⟩
          apply hSimpInj; rw [hSimpMk1]; exact heq_t.symm
      have hD3LinkInSub2 : ∀ (S₂ S₃ : Finset (Fin (sdCombMan M₀).n)),
          S₂ ⊆ Dhat2 → S₃ ⊆ Dhat3 →
          (∀ u ∈ S₃, ∀ s : Finset (Fin M₀.n), s.card = 2 → v₀ ∈ s → s ⊆ simpOf u →
            ∀ hs : s ∈ sdVertFinset M₀, mk1 s hs ∈ S₂) →
          ∀ u ∈ S₃,
            let Lu := S₂.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (S₂ ∪ S₃))
            (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = 2 := by
        intro S₂ S₃ hS₂ hS₃ hSubClosed u huS₃
        rcases Finset.mem_filter.mp (hS₃ huS₃) with ⟨huD, hcu3⟩
        have hv₀u : v₀ ∈ simpOf u := (Finset.mem_filter.mp huD).2.1
        have hec2 : ((simpOf u).erase v₀).card = 2 := by have := Finset.card_erase_add_one hv₀u; omega
        rcases Finset.card_eq_two.mp hec2 with ⟨p, q, hpq, hpq_eq⟩
        have hp_er : p ∈ (simpOf u).erase v₀ := by rw [hpq_eq]; simp
        have hq_er : q ∈ (simpOf u).erase v₀ := by rw [hpq_eq]; simp
        have hp_ne0 : p ≠ v₀ := (Finset.mem_erase.mp hp_er).1
        have hq_ne0 : q ≠ v₀ := (Finset.mem_erase.mp hq_er).1
        have hu_eq : simpOf u = {v₀, p, q} := by
          rw [← Finset.insert_erase hv₀u, hpq_eq]
        have hvp_sub : ({v₀, p} : Finset (Fin M₀.n)) ⊆ simpOf u := by
          rw [hu_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · left; rfl
          · right; left; rfl
        have hvq_sub : ({v₀, q} : Finset (Fin M₀.n)) ⊆ simpOf u := by
          rw [hu_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · left; rfl
          · right; right; rfl
        have hvp_sd : ({v₀, p} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ :=
          hSubSd (simpOf u) (hSimpMem u) {v₀, p} (by simp) hvp_sub
        have hvq_sd : ({v₀, q} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ :=
          hSubSd (simpOf u) (hSimpMem u) {v₀, q} (by simp) hvq_sub
        let up := mk1 {v₀, p} hvp_sd
        let uq := mk1 {v₀, q} hvq_sd
        have hup_S₂ : up ∈ S₂ := hSubClosed u huS₃ {v₀, p} (Finset.card_pair hp_ne0.symm) (by simp) hvp_sub hvp_sd
        have huq_S₂ : uq ∈ S₂ := hSubClosed u huS₃ {v₀, q} (Finset.card_pair hq_ne0.symm) (by simp) hvq_sub hvq_sd
        have hupq_ne : up ≠ uq := by
          intro heq
          have hs_eq := congrArg simpOf heq
          rw [hSimpMk1, hSimpMk1] at hs_eq
          have her := congrArg (fun s => s.erase v₀) hs_eq
          simp [Finset.erase_insert (Finset.notMem_singleton.mpr hp_ne0.symm),
            Finset.erase_insert (Finset.notMem_singleton.mpr hq_ne0.symm)] at her
          exact hpq her
        have hLu_eq : S₂.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (S₂ ∪ S₃)) = {up, uq} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hMemBE_pair]
          constructor
          · rintro ⟨hvS₂, _, _, hss⟩
            rcases Finset.mem_filter.mp (hS₂ hvS₂) with ⟨hvD, hcv2⟩
            have hv₀v : v₀ ∈ simpOf v := (Finset.mem_filter.mp hvD).2.1
            have hss' : simpOf v ⊂ simpOf u := by
              rcases hss with h1 | h2
              · exfalso; have := Finset.card_lt_card h1; omega
              · exact h2
            have hv_er_c1 : ((simpOf v).erase v₀).card = 1 := by
              have := Finset.card_erase_add_one hv₀v; omega
            rcases Finset.card_eq_one.mp hv_er_c1 with ⟨z, hzEq⟩
            have hzMem : z ∈ (simpOf v).erase v₀ := by rw [hzEq]; simp
            have hv_eq : simpOf v = {v₀, z} := by rw [← Finset.insert_erase hv₀v, hzEq]
            have hz_pq : z ∈ (simpOf u).erase v₀ :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzMem).1, hss'.subset (Finset.erase_subset v₀ _ hzMem)⟩
            rw [hpq_eq] at hz_pq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_pq
            rcases hz_pq with rfl | rfl
            · left; apply hSimpInj; rw [hSimpMk1]; exact hv_eq
            · right; apply hSimpInj; rw [hSimpMk1]; exact hv_eq
          · rintro (rfl | rfl)
            · refine ⟨hup_S₂, Finset.mem_union.mpr (Or.inr huS₃), Finset.mem_union.mpr (Or.inl hup_S₂), Or.inr ?_⟩
              rw [hSimpMk1]
              exact Finset.ssubset_iff_subset_ne.mpr ⟨hvp_sub,
                fun heq => by have : ({v₀, p} : Finset (Fin M₀.n)).card = (simpOf u).card := congrArg Finset.card heq
                              rw [Finset.card_pair hp_ne0.symm, hcu3] at this; omega⟩
            · refine ⟨huq_S₂, Finset.mem_union.mpr (Or.inr huS₃), Finset.mem_union.mpr (Or.inl huq_S₂), Or.inr ?_⟩
              rw [hSimpMk1]
              exact Finset.ssubset_iff_subset_ne.mpr ⟨hvq_sub,
                fun heq => by have : ({v₀, q} : Finset (Fin M₀.n)).card = (simpOf u).card := congrArg Finset.card heq
                              rw [Finset.card_pair hq_ne0.symm, hcu3] at this; omega⟩
        dsimp only; rw [hLu_eq]
        have hE0 := hNoEdgesConst {up, uq} 2 (by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · rw [hSimpMk1]; exact Finset.card_pair hp_ne0.symm
          · rw [hSimpMk1]; exact Finset.card_pair hq_ne0.symm)
        rw [Finset.card_pair hupq_ne, hE0]; simp
      have hWaveB : blockChi (Dhat2 ∪ Dhat3) = (Dhat2.card : ℤ) - (Dhat3.card : ℤ) := by
        have hBatch := hIndepBatchChi Dhat2 Dhat3 2 hDisj_D23
          (hIndepConst Dhat2 Dhat3 3 (fun u hu => (Finset.mem_filter.mp hu).2))
          (hD3LinkInSub2 Dhat2 Dhat3 Finset.Subset.rfl Finset.Subset.rfl (by
            intro u hu s hsc2 hv₀s hsu hs
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 with ⟨_, _, t, htD, hut⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
            · rw [hSimpMk1]; exact hv₀s
            · rw [hSimpMk1]; intro heq; have : s.card = ({v₀} : Finset (Fin M₀.n)).card := congrArg Finset.card heq; simp [hsc2] at this
            · rw [hSimpMk1]; exact ⟨t, htD, hsu.trans hut⟩
            · rw [hSimpMk1]; exact hsc2))
        rw [hBatch, hConstChi Dhat2 2 (fun u hu => (Finset.mem_filter.mp hu).2)]
        ring
      have hWaveA : blockChi Dhat = blockChi (Dhat2 ∪ Dhat3) + (Dhat4.card : ℤ) := by
        rw [← hDhat_part]
        have hBatch := hIndepBatchChi (Dhat2 ∪ Dhat3) Dhat4 0 hDisj_D23_4
          (hIndepConst (Dhat2 ∪ Dhat3) Dhat4 4 (fun u hu => (Finset.mem_filter.mp hu).2)) ?_
        · rw [hBatch]; ring
        · intro u hu4
          rcases Finset.mem_filter.mp hu4 with ⟨huD, hcu4⟩
          rcases (Finset.mem_filter.mp huD).2 with ⟨hv₀u, _, t, htD, hut⟩
          let Lu := (Dhat2 ∪ Dhat3).filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ ((Dhat2 ∪ Dhat3) ∪ Dhat4))
          have hLu_mem : ∀ v, v ∈ Lu ↔ v ∈ Dhat ∧ simpOf v ⊂ simpOf u := by
            intro v; simp only [Finset.mem_filter, Lu, hMemBE_pair]
            constructor
            · rintro ⟨hv23, _, _, hss⟩
              have hvD : v ∈ Dhat := hDhat_part ▸ Finset.mem_union.mpr (Or.inl hv23)
              refine ⟨hvD, ?_⟩
              rcases hss with h1 | h2
              · exfalso; have := Finset.card_lt_card h1; have := hSimpCardLe4 (simpOf v) (hSimpMem v); omega
              · exact h2
            · rintro ⟨hvD, hss⟩
              have hv23 : v ∈ Dhat2 ∪ Dhat3 := by
                have hvAll : v ∈ (Dhat2 ∪ Dhat3) ∪ Dhat4 := hDhat_part.symm ▸ hvD
                rcases Finset.mem_union.mp hvAll with h | hv4
                · exact h
                · exfalso; have := Finset.card_lt_card hss; have := (Finset.mem_filter.mp hv4).2; omega
              exact ⟨hv23, Finset.mem_union.mpr (Or.inr hu4), Finset.mem_union.mpr (Or.inl hv23), Or.inr hss⟩
          have hLu_cards : ∀ v ∈ Lu, (simpOf v).card = 2 ∨ (simpOf v).card = 3 := by
            intro v hvLu
            rcases (hLu_mem v).mp hvLu with ⟨hvD, hss⟩
            have := hDhat_ge2 v hvD; have := Finset.card_lt_card hss; omega
          have hLu_noTris : csus_bce_BlockTris M₀ Lu = ∅ := hNoTrisTwo Lu 2 hLu_cards
          dsimp only; change (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = 0
          have hLu_chi : (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = blockChi Lu := by
            dsimp only [blockChi]; rw [hLu_noTris]; simp
          rw [hLu_chi]
          let Lu2 := Lu.filter (fun v => (simpOf v).card = 2)
          let Lu3 := Lu.filter (fun v => (simpOf v).card = 3)
          have hLu_union : Lu2 ∪ Lu3 = Lu := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Lu2, Lu3]
            exact ⟨fun h => h.elim And.left And.left,
              fun hv => (hLu_cards v hv).elim (fun hc2 => Or.inl ⟨hv, hc2⟩) (fun hc3 => Or.inr ⟨hv, hc3⟩)⟩
          have hLu_disj : Disjoint Lu2 Lu3 := by
            rw [Finset.disjoint_left]; intro v h2 h3
            have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
          let E0 := (simpOf u).erase v₀
          have hE0_c3 : E0.card = 3 := by dsimp only [E0]; have := Finset.card_erase_add_one hv₀u; omega
          have hLu2_card : Lu2.card = 3 := by
            rw [← hE0_c3]; symm
            have hvz_sd : ∀ z ∈ E0, ({v₀, z} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ := by
              intro z hz
              refine hSubSd (simpOf u) (hSimpMem u) {v₀, z} (by simp) ?_
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact hv₀u
              · exact Finset.erase_subset v₀ _ hz
            refine Finset.card_bij (fun z hz => mk1 {v₀, z} (hvz_sd z hz)) ?_ ?_ ?_
            · intro z hz
              have hzne0 := (Finset.mem_erase.mp hz).1
              have hc2 : ({v₀, z} : Finset (Fin M₀.n)).card = 2 := Finset.card_pair hzne0.symm
              have hsub : ({v₀, z} : Finset (Fin M₀.n)) ⊆ simpOf u := by
                intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact hv₀u
                · exact Finset.erase_subset v₀ _ hz
              refine Finset.mem_filter.mpr ⟨(hLu_mem _).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
              · rw [hSimpMk1]; simp
              · rw [hSimpMk1]; intro heq; have : ({v₀, z} : Finset (Fin M₀.n)).card = ({v₀} : Finset (Fin M₀.n)).card := congrArg Finset.card heq; simp [hc2] at this
              · rw [hSimpMk1]; exact ⟨t, htD, hsub.trans hut⟩
              · rw [hSimpMk1]; exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub,
                  fun heq => by have : ({v₀, z} : Finset (Fin M₀.n)).card = (simpOf u).card := congrArg Finset.card heq; omega⟩
              · rw [hSimpMk1]; exact hc2
            · intro z₁ hz₁ z₂ hz₂ heq
              have h1 := (Finset.mem_erase.mp hz₁).1; have h2 := (Finset.mem_erase.mp hz₂).1
              have hs_eq := congrArg simpOf heq; rw [hSimpMk1, hSimpMk1] at hs_eq
              have her := congrArg (fun s => s.erase v₀) hs_eq
              simp [Finset.erase_insert (Finset.notMem_singleton.mpr h1.symm),
                Finset.erase_insert (Finset.notMem_singleton.mpr h2.symm)] at her
              exact her
            · intro v hv
              rcases Finset.mem_filter.mp hv with ⟨hvLu, hcv2⟩
              rcases (hLu_mem v).mp hvLu with ⟨hvD, hss⟩
              have hv₀v : v₀ ∈ simpOf v := (Finset.mem_filter.mp hvD).2.1
              have hc1 : ((simpOf v).erase v₀).card = 1 := by have := Finset.card_erase_add_one hv₀v; omega
              rcases Finset.card_eq_one.mp hc1 with ⟨z, hzEq⟩
              have hzMem : z ∈ (simpOf v).erase v₀ := by rw [hzEq]; simp
              have hzE0 : z ∈ E0 := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hzMem).1, hss.subset (Finset.erase_subset v₀ _ hzMem)⟩
              refine ⟨z, hzE0, ?_⟩
              apply hSimpInj; rw [hSimpMk1, ← Finset.insert_erase hv₀v, hzEq]
          have hLu3_card : Lu3.card = 3 := by
            rw [← hE0_c3]; symm
            have her_sd : ∀ z ∈ E0, (simpOf u).erase z ∈ sdVertFinset M₀ := by
              intro z hz
              have hc3 : ((simpOf u).erase z).card = 3 := by
                have := Finset.card_erase_add_one (Finset.erase_subset v₀ _ hz); omega
              exact hSubSd (simpOf u) (hSimpMem u) ((simpOf u).erase z)
                (Finset.card_pos.mp (by omega)) (Finset.erase_subset z _)
            refine Finset.card_bij (fun z hz => mk1 ((simpOf u).erase z) (her_sd z hz)) ?_ ?_ ?_
            · intro z hz
              rcases Finset.mem_erase.mp hz with ⟨hzne0, hzu⟩
              have hc3 : ((simpOf u).erase z).card = 3 := by have := Finset.card_erase_add_one hzu; omega
              refine Finset.mem_filter.mpr ⟨(hLu_mem _).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
              · rw [hSimpMk1]; exact Finset.mem_erase.mpr ⟨hzne0.symm, hv₀u⟩
              · rw [hSimpMk1]; intro heq; have : ((simpOf u).erase z).card = ({v₀} : Finset (Fin M₀.n)).card := congrArg Finset.card heq; simp [hc3] at this
              · rw [hSimpMk1]; exact ⟨t, htD, (Finset.erase_subset z _).trans hut⟩
              · rw [hSimpMk1]; exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.erase_subset z _,
                  fun heq => by have : ((simpOf u).erase z).card = (simpOf u).card := congrArg Finset.card heq; omega⟩
              · rw [hSimpMk1]; exact hc3
            · intro z₁ hz₁ z₂ hz₂ heq
              have hz1u := Finset.erase_subset v₀ _ hz₁
              have hs_eq := congrArg simpOf heq; rw [hSimpMk1, hSimpMk1] at hs_eq
              by_contra hne
              have hz1_er2 : z₁ ∈ (simpOf u).erase z₂ := Finset.mem_erase.mpr ⟨hne, hz1u⟩
              rw [← hs_eq] at hz1_er2
              exact Finset.notMem_erase z₁ _ hz1_er2
            · intro v hv
              rcases Finset.mem_filter.mp hv with ⟨hvLu, hcv3⟩
              rcases (hLu_mem v).mp hvLu with ⟨hvD, hss⟩
              have hv₀v : v₀ ∈ simpOf v := (Finset.mem_filter.mp hvD).2.1
              have hdiff1 : (simpOf u \ simpOf v).card = 1 := by
                rw [Finset.card_sdiff_of_subset hss.subset, hcu4, hcv3]
              rcases Finset.card_eq_one.mp hdiff1 with ⟨z, hzEq⟩
              have hzMem : z ∈ simpOf u \ simpOf v := by rw [hzEq]; simp
              rcases Finset.mem_sdiff.mp hzMem with ⟨hzu, hznotv⟩
              have hzE0 : z ∈ E0 := Finset.mem_erase.mpr ⟨fun hzv0 => hznotv (hzv0 ▸ hv₀v), hzu⟩
              have hv_eq : simpOf v = (simpOf u).erase z := by
                apply Finset.eq_of_subset_of_card_le
                · intro q hq; exact Finset.mem_erase.mpr ⟨fun hqz => hznotv (hqz ▸ hq), hss.subset hq⟩
                · have := Finset.card_erase_add_one hzu; omega
              refine ⟨z, hzE0, ?_⟩
              apply hSimpInj; rw [hSimpMk1]; exact hv_eq.symm
          have hInner := hIndepBatchChi Lu2 Lu3 2 hLu_disj
            (hIndepConst Lu2 Lu3 3 (fun v hv => (Finset.mem_filter.mp hv).2))
            (hD3LinkInSub2 Lu2 Lu3
              (fun v hv => Finset.mem_filter.mpr ⟨((hLu_mem v).mp (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩)
              (fun v hv => Finset.mem_filter.mpr ⟨((hLu_mem v).mp (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩)
              (by
                intro v hv s hsc2 hv₀s hsv hs
                rcases (hLu_mem v).mp (Finset.mem_filter.mp hv).1 with ⟨_, hv_ss_u⟩
                have hs_ss_u : s ⊂ simpOf u := lt_of_le_of_lt hsv hv_ss_u
                refine Finset.mem_filter.mpr ⟨(hLu_mem _).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
                · rw [hSimpMk1]; exact hv₀s
                · rw [hSimpMk1]; intro heq; have : s.card = ({v₀} : Finset (Fin M₀.n)).card := congrArg Finset.card heq; simp [hsc2] at this
                · rw [hSimpMk1]; exact ⟨t, htD, hs_ss_u.subset.trans hut⟩
                · rw [hSimpMk1]; exact hs_ss_u
                · rw [hSimpMk1]; exact hsc2))
          rw [← hLu_union, hInner, hConstChi Lu2 2 (fun v hv => (Finset.mem_filter.mp hv).2),
            hLu2_card, hLu3_card]
          norm_num
      have hDhat_chi1 : blockChi Dhat = 1 := by
        rw [hWaveA, hWaveB, hCard_D2, hCard_D3, hCard_D4, hCapEq]
      let B0 := csus_blockVerts M₀ V_S₀ sideOfSimp sgn {v₀}
      have hB0_eq_Dhat_notVS : Dhat.filter (fun u => ¬ (simpOf u ⊆ V_S₀)) = B0 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Dhat, B0, hMemBV]
        constructor
        · rintro ⟨⟨hv₀u, _, t, htD, hut⟩, hnotVS⟩
          rcases (hDtets t).mp htD with ⟨htM, _, hsidet⟩
          have hne_u : (simpOf u ∩ V_S₀).Nonempty := ⟨v₀, Finset.mem_inter.mpr ⟨hv₀u, hv₀VS⟩⟩
          refine ⟨Finset.singleton_subset_iff.mpr hv₀u, hne_u, hnotVS, ?_⟩
          rw [hSide_mono (simpOf u) (hSimpMem u) (tetFinset t) (hTetCard4 t htM).2 hut hne_u hnotVS]
          exact hsidet
        · rintro ⟨hv₀u, hne_u, hnotVS, hsideu⟩
          have hv₀u' : v₀ ∈ simpOf u := hv₀u (by simp)
          have hne0 : simpOf u ≠ {v₀} := fun heq => hnotVS (heq ▸ Finset.singleton_subset_iff.mpr hv₀VS)
          rcases (Finset.mem_filter.mp (hSimpMem u)).2 with ⟨_, t, htM, hut⟩
          have htD : t ∈ D_tets := by
            rw [hDtets]
            refine ⟨htM, hut hv₀u', ?_⟩
            rw [← hSide_mono (simpOf u) (hSimpMem u) (tetFinset t) (hTetCard4 t htM).2 hut hne_u hnotVS]
            exact hsideu
          exact ⟨⟨hv₀u', hne0, t, htD, hut⟩, hnotVS⟩
      let Ahat3 := Dhat.filter (fun u => simpOf u ⊆ V_S₀ ∧ (simpOf u).card = 3)
      let Ahat2 := Dhat.filter (fun u => simpOf u ⊆ V_S₀ ∧ (simpOf u).card = 2)
      let Q1 := B0 ∪ Ahat3
      have hDhat_VS_lt4 : ∀ u ∈ Dhat, simpOf u ⊆ V_S₀ → (simpOf u).card ≠ 4 := by
        intro u _ hsub hc4
        rcases hSimpFlag (simpOf u) (hSimpMem u) with ⟨w₀, w₁, w₂, w₃, husub, _, _, _, hr3, _⟩
        have hu_eq : simpOf u = {w₀, w₁, w₂, w₃} := by
          apply Finset.eq_of_subset_of_card_le husub
          calc ({w₀, w₁, w₂, w₃} : Finset (Fin M₀.n)).card
            _ ≤ ({w₁, w₂, w₃} : Finset (Fin M₀.n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({w₂, w₃} : Finset (Fin M₀.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({w₃} : Finset (Fin M₀.n)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = (simpOf u).card := by simp [hc4]
        have hw₃VS : w₃ ∈ V_S₀ := hsub (by rw [hu_eq]; simp)
        have := hVS0_rk w₃ hw₃VS; omega
      have hDhat_exc_part : Q1 ∪ Ahat2 = Dhat := by
        ext u; simp only [ Q1, ← hB0_eq_Dhat_notVS, Finset.mem_union, Finset.mem_filter, Ahat3, Ahat2]
        constructor
        · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
        · intro hu
          by_cases hVS : simpOf u ⊆ V_S₀
          · have := hDhat_ge2 u hu; have := hSimpCardLe4 (simpOf u) (hSimpMem u); have := hDhat_VS_lt4 u hu hVS
            rcases (by omega : (simpOf u).card = 2 ∨ (simpOf u).card = 3) with hc2 | hc3
            · right; exact ⟨hu, hVS, hc2⟩
            · left; right; exact ⟨hu, hVS, hc3⟩
          · left; left; exact ⟨hu, hVS⟩
      have hDisj_B0_A3 : Disjoint B0 Ahat3 := by
        rw [← hB0_eq_Dhat_notVS, Finset.disjoint_left]; intro u huB huA
        exact (Finset.mem_filter.mp huB).2 (Finset.mem_filter.mp huA).2.1
      have hDisj_Q1_A2 : Disjoint Q1 Ahat2 := by
        rw [Finset.disjoint_left]; intro u huQ huA2
        rcases Finset.mem_filter.mp huA2 with ⟨_, huVS, hc2⟩
        rcases Finset.mem_union.mp huQ with huB0 | huA3
        · rw [← hB0_eq_Dhat_notVS] at huB0; exact (Finset.mem_filter.mp huB0).2 huVS
        · have hc3 := (Finset.mem_filter.mp huA3).2.2; omega
      have hAhat3Sing : ∀ w ∈ Ahat3,
          ∃ u_max ∈ B0, csus_blockVerts M₀ V_S₀ sideOfSimp sgn (simpOf w) = {u_max} := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwD, hwVS, hcw3⟩
        have hv₀w : v₀ ∈ simpOf w := (Finset.mem_filter.mp hwD).2.1
        have hwSimp : M₀.isSimplexOf (simpOf w) := (Finset.mem_filter.mp (hSimpMem w)).2
        rcases hSide_face (simpOf w) hcw3 hwSimp hwVS sgn hsgn with ⟨t₀, ⟨ht₀M, hwt₀, hsidet₀⟩, ht₀Uniq⟩
        have ht₀_sd := (hTetCard4 t₀ ht₀M).2
        have ht₀_c4 := (hTetCard4 t₀ ht₀M).1
        let u_max := mk1 (tetFinset t₀) ht₀_sd
        have ht₀_notVS : ¬ (tetFinset t₀ ⊆ V_S₀) := by
          intro hsub
          rcases (hTetIff (tetFinset t₀)).mp ⟨t₀, ht₀M, rfl⟩ with ⟨_, _, _, w₃, htet, _, _, _, hr3, _⟩
          have := hVS0_rk w₃ (hsub (by rw [htet]; simp)); omega
        have hu_max_BVw : u_max ∈ csus_blockVerts M₀ V_S₀ sideOfSimp sgn (simpOf w) := by
          rw [hMemBV, hSimpMk1]
          exact ⟨hwt₀, ⟨v₀, Finset.mem_inter.mpr ⟨hwt₀ hv₀w, hv₀VS⟩⟩, ht₀_notVS, hsidet₀⟩
        have hu_max_B0 : u_max ∈ B0 := by
          rw [hMemBV] at hu_max_BVw ⊢
          exact ⟨(Finset.singleton_subset_iff.mpr hv₀w).trans hu_max_BVw.1,
            hu_max_BVw.2.1, hu_max_BVw.2.2.1, hu_max_BVw.2.2.2⟩
        refine ⟨u_max, hu_max_B0, ?_⟩
        ext v; simp only [Finset.mem_singleton]
        constructor
        · intro hv
          rcases (hMemBV (simpOf w) sgn v).mp hv with ⟨hwv, _, hvnotVS, hsidev⟩
          have hne_wv : simpOf w ≠ simpOf v := fun heq => hvnotVS (heq ▸ hwVS)
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hwv, hne_wv⟩)
          have hle4 := hSimpCardLe4 (simpOf v) (hSimpMem v)
          have hcv4 : (simpOf v).card = 4 := by omega
          rcases (Finset.mem_filter.mp (hSimpMem v)).2 with ⟨_, t', ht'M, hvt'⟩
          have hv_eq_t' : simpOf v = tetFinset t' :=
            Finset.eq_of_subset_of_card_le hvt' (by rw [(hTetCard4 t' ht'M).1, hcv4])
          have ht'_eq_t₀ : t' = t₀ :=
            ht₀Uniq t' ⟨ht'M, hv_eq_t' ▸ hwv, hv_eq_t' ▸ hsidev⟩
          apply hSimpInj; rw [hSimpMk1, hv_eq_t', ht'_eq_t₀]
        · rintro rfl; exact hu_max_BVw
      have hWaveD : blockChi Q1 = blockChi B0 := by
        have hBatch := hIndepBatchChi B0 Ahat3 1 hDisj_B0_A3
          (hIndepConst B0 Ahat3 3 (fun w hw => (Finset.mem_filter.mp hw).2.2)) ?_
        · simpa [Q1] using hBatch
        · intro w hw
          rcases hAhat3Sing w hw with ⟨u_max, hu_max_B0, hSingEq⟩
          have hwVS : simpOf w ⊆ V_S₀ := (Finset.mem_filter.mp hw).2.1
          have hLw_eq : B0.filter (fun v => ({w, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (B0 ∪ Ahat3)) = {u_max} := by
            ext v; rw [← hSingEq]
            simp only [Finset.mem_filter, hMemBE_pair, B0, hMemBV]
            constructor
            · rintro ⟨⟨_, hne, hnotVS, hside⟩, _, _, hss⟩
              refine ⟨?_, hne, hnotVS, hside⟩
              rcases hss with h1 | h2
              · exact h1.subset
              · exfalso; exact hnotVS (h2.subset.trans hwVS)
            · rintro ⟨hwv, hne, hnotVS, hside⟩
              have hv₀w : v₀ ∈ simpOf w := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
              have hvB0 : v ∈ B0 := (hMemBV {v₀} sgn v).mpr
                ⟨Finset.singleton_subset_iff.mpr (hwv hv₀w), hne, hnotVS, hside⟩
              exact ⟨⟨Finset.singleton_subset_iff.mpr (hwv hv₀w), hne, hnotVS, hside⟩,
                Finset.mem_union.mpr (Or.inr hw), Finset.mem_union.mpr (Or.inl hvB0),
                Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hwv, fun heq => hnotVS (heq ▸ hwVS)⟩)⟩
          dsimp only; rw [hLw_eq]
          have hE0 := hNoEdgesConst {u_max} (simpOf u_max).card (fun x hx => by simp at hx; subst hx; rfl)
          rw [hE0]; simp
      have hWaveC : blockChi Dhat = blockChi Q1 := by
        rw [← hDhat_exc_part]
        have hBatch := hIndepBatchChi Q1 Ahat2 1 hDisj_Q1_A2
          (hIndepConst Q1 Ahat2 2 (fun u hu => (Finset.mem_filter.mp hu).2.2)) ?_
        · simpa using hBatch
        · intro u huA2
          rcases Finset.mem_filter.mp huA2 with ⟨huD, huVS, hcu2⟩
          let σ₂ := simpOf u
          let Lu := Q1.filter (fun v => ({u, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (Q1 ∪ Ahat2))
          have hLu_mem : ∀ v, v ∈ Lu ↔ v ∈ Q1 ∧ σ₂ ⊂ simpOf v := by
            intro v; simp only [Finset.mem_filter, Lu, hMemBE_pair]
            constructor
            · rintro ⟨hvQ1, _, _, hss⟩
              have hvD : v ∈ Dhat := hDhat_exc_part ▸ Finset.mem_union.mpr (Or.inl hvQ1)
              refine ⟨hvQ1, ?_⟩
              rcases hss with h1 | h2
              · exact h1
              · exfalso; have := Finset.card_lt_card h2; have := hDhat_ge2 v hvD; omega
            · rintro ⟨hvQ1, hss⟩
              exact ⟨hvQ1, Finset.mem_union.mpr (Or.inr huA2), Finset.mem_union.mpr (Or.inl hvQ1), Or.inl hss⟩
          have hLu_cards : ∀ v ∈ Lu, (simpOf v).card = 3 ∨ (simpOf v).card = 4 := by
            intro v hvLu
            rcases (hLu_mem v).mp hvLu with ⟨_, hss⟩
            have hlt := Finset.card_lt_card hss
            dsimp only [σ₂] at hlt
            have := hSimpCardLe4 (simpOf v) (hSimpMem v); omega
          have hLu_noTris : csus_bce_BlockTris M₀ Lu = ∅ := hNoTrisTwo Lu 3 hLu_cards
          dsimp only; change (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = 1
          have hLu_chi : (Lu.card : ℤ) - ((csus_bce_BlockEdges M₀ Lu).card : ℤ) = blockChi Lu := by
            dsimp only [blockChi]; rw [hLu_noTris]; simp
          rw [hLu_chi]
          let Bσ₂ := csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ₂
          let A3σ₂ := Ahat3.filter (fun w => σ₂ ⊆ simpOf w)
          have hLu_split : Bσ₂ ∪ A3σ₂ = Lu := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, hLu_mem, A3σ₂]
            constructor
            · rintro (hvB | ⟨hvA3, hsub⟩)
              · rcases (hMemBV σ₂ sgn v).mp hvB with ⟨hsub, hne, hnotVS, hside⟩
                have hv₀u : v₀ ∈ σ₂ := (Finset.mem_filter.mp huD).2.1
                have hvB0 : v ∈ B0 := (hMemBV {v₀} sgn v).mpr
                  ⟨Finset.singleton_subset_iff.mpr (hsub hv₀u), hne, hnotVS, hside⟩
                exact ⟨Finset.mem_union.mpr (Or.inl hvB0),
                  Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnotVS (heq ▸ huVS)⟩⟩
              · have hc3 := (Finset.mem_filter.mp hvA3).2.2
                exact ⟨Finset.mem_union.mpr (Or.inr hvA3),
                  Finset.ssubset_iff_subset_ne.mpr ⟨hsub,
                    fun heq => by have : σ₂.card = (simpOf v).card := congrArg Finset.card heq
                                  dsimp only [σ₂] at this; omega⟩⟩
            · rintro ⟨hvQ1, hss⟩
              rcases Finset.mem_union.mp hvQ1 with hvB0 | hvA3
              · left
                rcases (hMemBV {v₀} sgn v).mp hvB0 with ⟨_, hne, hnotVS, hside⟩
                exact (hMemBV σ₂ sgn v).mpr ⟨hss.subset, hne, hnotVS, hside⟩
              · right; exact ⟨hvA3, hss.subset⟩
          have hLu_disj : Disjoint Bσ₂ A3σ₂ := by
            rw [Finset.disjoint_left]; intro v hvB hvA3
            exact ((hMemBV σ₂ sgn v).mp hvB).2.2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hvA3).1).2.1
          have hInner := hIndepBatchChi Bσ₂ A3σ₂ 1 hLu_disj
            (hIndepConst Bσ₂ A3σ₂ 3 (fun w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2)) ?_
          · rw [← hLu_split, hInner]
            simpa using hCardGe2 σ₂ (hSimpMem u) huVS (by dsimp only [σ₂]; omega) sgn hsgn
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwA3, hσ₂w⟩
            rcases hAhat3Sing w hwA3 with ⟨u_max, _, hSingEq⟩
            have hwVS : simpOf w ⊆ V_S₀ := (Finset.mem_filter.mp hwA3).2.1
            have hLw_eq : Bσ₂.filter (fun v => ({w, v} : Finset (Fin (sdCombMan M₀).n)) ∈ csus_bce_BlockEdges M₀ (Bσ₂ ∪ A3σ₂)) = {u_max} := by
              ext v; rw [← hSingEq]
              simp only [Finset.mem_filter, hMemBE_pair, Bσ₂, hMemBV]
              constructor
              · rintro ⟨⟨_, hne, hnotVS, hside⟩, _, _, hss⟩
                refine ⟨?_, hne, hnotVS, hside⟩
                rcases hss with h1 | h2
                · exact h1.subset
                · exfalso; exact hnotVS (h2.subset.trans hwVS)
              · rintro ⟨hwv, hne, hnotVS, hside⟩
                have hvB : v ∈ Bσ₂ := (hMemBV σ₂ sgn v).mpr ⟨hσ₂w.trans hwv, hne, hnotVS, hside⟩
                exact ⟨⟨hσ₂w.trans hwv, hne, hnotVS, hside⟩,
                  Finset.mem_union.mpr (Or.inr hw), Finset.mem_union.mpr (Or.inl hvB),
                  Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hwv, fun heq => hnotVS (heq ▸ hwVS)⟩)⟩
            dsimp only; rw [hLw_eq]
            have hE0 := hNoEdgesConst {u_max} (simpOf u_max).card (fun x hx => by simp at hx; subst hx; rfl)
            rw [hE0]; simp
      rw [← hWaveD, ← hWaveC, hDhat_chi1]
    intro σ hσ hσVS sgn hsgn
    change blockChi (csus_blockVerts M₀ V_S₀ sideOfSimp sgn σ) = 1
    by_cases hcard2 : 2 ≤ σ.card
    · exact hCardGe2 σ hσ hσVS hcard2 sgn hsgn
    · have hne : σ.Nonempty := (Finset.mem_filter.mp hσ).2.1
      have hpos : 1 ≤ σ.card := Finset.card_pos.mpr hne
      have hcard1 : σ.card = 1 := by omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨v, rfl⟩
      have hvVS : v ∈ V_S₀ := hσVS (by simp)
      have hrv_le2 : rk v ≤ 2 := hVS0_rk v hvVS
      rcases (by omega : rk v = 0 ∨ rk v = 1 ∨ rk v = 2) with hr0 | hr1 | hr2
      · exact hSing0 v hσ hvVS hr0 sgn hsgn
      · exact hSing1 v hσ hvVS hr1 sgn hsgn
      · exact hRank2 {v} hσ hσVS ⟨v, by simp, hr2⟩ sgn hsgn
  intro hArr hCapEuler V_out O_sub _σ_ori _β_out _β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ _cells_βin _cells_βout
    K K_fcore planes chambers V_S₀ sideOfSimp
    _hc _hδ0 _hδ1 _hr1a _hr1b _hr1c _hr2a _hr2b _hr2c
    hTrim hFlag hLink
  dsimp only
  intro hOrd hConn
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let vertOf : Fin K₀.n → ArrSign planes.length := arrVertOf planes R_box chambers
  let rk : Fin K₀.n → ℕ := fun v => arrRank planes (vertOf v)
  let leV : Fin K₀.n → Fin K₀.n → Prop := fun u v => arrSignLe (vertOf u) (vertOf v)
  let _ : DecidableRel leV := Classical.decRel leV
  have hW_sub_open : compCoreShell V_out O_sub Φ_col r₁ r₂ ⊆ openCube3 R_box := hTrim.2.1
  rcases hFlag with ⟨hGrid, _, hChNe, hChProps, _, _, _, hNodup, _, _, _, _, _, _, _, _, _, _,
    hVS0_rk_raw, hVS0_down, hVS0_pure2, _⟩
  rcases hLink with ⟨_, _, _, _, hSide_mono, hSide_face, _, _, _, hLinkCap⟩
  have hSpec := hArr planes R_box 1 hGrid
  rcases hSpec with ⟨hLeRefl, hLeTrans, hLeAnti, _, _, hFaceSubIff, _, hRkStrict, _, hBaryFace,
    _, _, _, _, _, _, hSpecD01, _, hSpecD13, hSpecD23, hSpecBuild⟩
  have hBuild := hSpecBuild chambers hChNe (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
  dsimp only at hBuild
  rcases hBuild with ⟨hActIff, hVertInj, hVertImg, hVertAct, _, _, _, _, _, _, _, _, hTetMapIff, _⟩
  have hRefl : ∀ x : Fin K₀.n, leV x x := fun x => hLeRefl (vertOf x)
  have hTrans : ∀ x y z : Fin K₀.n, leV x y → leV y z → leV x z :=
    fun x y z h1 h2 => hLeTrans (vertOf x) (vertOf y) (vertOf z) h1 h2
  have hAntisymm : ∀ x y : Fin K₀.n, leV x y → leV y x → x = y :=
    fun x y h1 h2 => hVertInj (hLeAnti (vertOf x) (vertOf y) h1 h2)
  have hVertReal : ∀ v : Fin K₀.n, vertOf v ∈ arrRealizable planes R_box :=
    fun v => ((hActIff (vertOf v)).mp (hVertAct v).1).1
  have hRk3Ch : ∀ v₃ : Fin K₀.n, rk v₃ = 3 → vertOf v₃ ∈ chambers := by
    intro v₃ hr3
    rcases ((hActIff (vertOf v₃)).mp (hVertAct v₃).1).2 with ⟨τ₃, hτ₃, hle⟩
    by_cases heq : vertOf v₃ = τ₃
    · exact heq ▸ hτ₃
    · exfalso
      have hlt := hRkStrict (vertOf v₃) (hVertReal v₃) τ₃ (hChProps τ₃ hτ₃).1 ⟨hle, heq⟩
      have hτ3_rk := (hChProps τ₃ hτ₃).2.1
      dsimp only [rk] at hr3
      omega
  have hTetIff : ∀ s : Finset (Fin K₀.n),
      (∃ t ∈ K₀.tets, tetFinset t = s) ↔
        ∃ w₀ w₁ w₂ w₃ : Fin K₀.n,
          s = {w₀, w₁, w₂, w₃} ∧
          rk w₀ = 0 ∧ rk w₁ = 1 ∧ rk w₂ = 2 ∧ rk w₃ = 3 ∧
          leV w₀ w₁ ∧ leV w₁ w₂ ∧ leV w₂ w₃ := by
    intro s
    rw [← List.mem_map, hTetMapIff]
    constructor
    · rintro ⟨hsc4, F, hF, hsImg⟩
      have hFlagF : IsArrFlag4 planes R_box chambers F := by
        unfold arrFlags at hF
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF |>.2
      rcases hFlagF with ⟨_, _, _, _, hFr0, hFr1, hFr2, hFr3, hFl01, hFl12, hFl23⟩
      have hm0 : F.1 ∈ s.image vertOf := by rw [hsImg]; simp
      have hm1 : F.2.1 ∈ s.image vertOf := by rw [hsImg]; simp
      have hm2 : F.2.2.1 ∈ s.image vertOf := by rw [hsImg]; simp
      have hm3 : F.2.2.2 ∈ s.image vertOf := by rw [hsImg]; simp
      rcases Finset.mem_image.mp hm0 with ⟨w₀, hw₀s, hw₀F⟩
      rcases Finset.mem_image.mp hm1 with ⟨w₁, hw₁s, hw₁F⟩
      rcases Finset.mem_image.mp hm2 with ⟨w₂, hw₂s, hw₂F⟩
      rcases Finset.mem_image.mp hm3 with ⟨w₃, hw₃s, hw₃F⟩
      have hr0 : rk w₀ = 0 := by dsimp only [rk]; rw [hw₀F]; exact hFr0
      have hr1 : rk w₁ = 1 := by dsimp only [rk]; rw [hw₁F]; exact hFr1
      have hr2 : rk w₂ = 2 := by dsimp only [rk]; rw [hw₂F]; exact hFr2
      have hr3 : rk w₃ = 3 := by dsimp only [rk]; rw [hw₃F]; exact hFr3
      have hl01 : leV w₀ w₁ := by dsimp only [leV]; rw [hw₀F, hw₁F]; exact hFl01
      have hl12 : leV w₁ w₂ := by dsimp only [leV]; rw [hw₁F, hw₂F]; exact hFl12
      have hl23 : leV w₂ w₃ := by dsimp only [leV]; rw [hw₂F, hw₃F]; exact hFl23
      have h01 : w₀ ≠ w₁ := fun h => by rw [h] at hr0; omega
      have h02 : w₀ ≠ w₂ := fun h => by rw [h] at hr0; omega
      have h03 : w₀ ≠ w₃ := fun h => by rw [h] at hr0; omega
      have h12 : w₁ ≠ w₂ := fun h => by rw [h] at hr1; omega
      have h13 : w₁ ≠ w₃ := fun h => by rw [h] at hr1; omega
      have h23 : w₂ ≠ w₃ := fun h => by rw [h] at hr2; omega
      have hsub4 : ({w₀, w₁, w₂, w₃} : Finset (Fin K₀.n)) ⊆ s := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({w₀, w₁, w₂, w₃} : Finset (Fin K₀.n)).card = 4 := by
        simp [h01, h02, h03, h12, h13, h23]
      have hsEq : s = {w₀, w₁, w₂, w₃} := (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
      exact ⟨w₀, w₁, w₂, w₃, hsEq, hr0, hr1, hr2, hr3, hl01, hl12, hl23⟩
    · rintro ⟨w₀, w₁, w₂, w₃, hsEq, hr0, hr1, hr2, hr3, hl01, hl12, hl23⟩
      have h01 : w₀ ≠ w₁ := fun h => by rw [h] at hr0; omega
      have h02 : w₀ ≠ w₂ := fun h => by rw [h] at hr0; omega
      have h03 : w₀ ≠ w₃ := fun h => by rw [h] at hr0; omega
      have h12 : w₁ ≠ w₂ := fun h => by rw [h] at hr1; omega
      have h13 : w₁ ≠ w₃ := fun h => by rw [h] at hr1; omega
      have h23 : w₂ ≠ w₃ := fun h => by rw [h] at hr2; omega
      have hsc4 : s.card = 4 := by rw [hsEq]; simp [h01, h02, h03, h12, h13, h23]
      let F := (vertOf w₀, vertOf w₁, vertOf w₂, vertOf w₃)
      have hF : F ∈ arrFlags planes R_box chambers := by
        unfold arrFlags
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
          ⟨hVertReal w₀, hVertReal w₁, hVertReal w₂, hRk3Ch w₃ hr3,
            hr0, hr1, hr2, hr3, hl01, hl12, hl23⟩⟩
      refine ⟨hsc4, F, hF, ?_⟩
      rw [hsEq]
      dsimp only [F, vertOf]
      simp
  have hD01 : ∀ v₁ : Fin K₀.n, rk v₁ = 1 →
      (Finset.univ.filter (fun z : Fin K₀.n => rk z = 0 ∧ leV z v₁)).card = 2 := by
    intro v₁ hr1
    rcases ((hActIff (vertOf v₁)).mp (hVertAct v₁).1).2 with ⟨τ₃, hτ₃, hle13⟩
    refine Eq.trans ?_ (hSpecD01 (vertOf v₁) (hVertReal v₁) hr1)
    refine Finset.card_bij (fun z _ => vertOf z) ?_ ?_ ?_
    · intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨hrz0, hlez⟩
      unfold arrVerts0
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hVertReal z, hrz0, hlez⟩
    · intro z₁ _ z₂ _ heq; exact hVertInj heq
    · intro ν hν
      unfold arrVerts0 at hν
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν with ⟨hνReal, hνr0, hνle⟩
      have hνAct : ν ∈ arrActiveVerts planes R_box chambers :=
        (hActIff ν).mpr ⟨hνReal, τ₃, hτ₃, hLeTrans ν (vertOf v₁) τ₃ hνle hle13⟩
      rw [← hVertImg] at hνAct
      rcases Finset.mem_image.mp hνAct with ⟨z, _, hzEq⟩
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hzEq⟩
      · dsimp only [rk, vertOf]; rw [hzEq]; exact hνr0
      · dsimp only [leV, vertOf]; rw [hzEq]; exact hνle
  have hD13 : ∀ v₁ v₃ : Fin K₀.n, rk v₁ = 1 → rk v₃ = 3 → leV v₁ v₃ →
      (Finset.univ.filter (fun z : Fin K₀.n => rk z = 2 ∧ leV v₁ z ∧ leV z v₃)).card = 2 := by
    intro v₁ v₃ hr1 hr3 hle13
    have hv₃Ch := hRk3Ch v₃ hr3
    refine Eq.trans ?_ (hSpecD13 (vertOf v₁) (hVertReal v₁) (vertOf v₃) (hVertReal v₃) hr1 hr3 hle13)
    refine Finset.card_bij (fun z _ => vertOf z) ?_ ?_ ?_
    · intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨hrz2, hl1z, hlz3⟩
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hVertReal z, hrz2, hl1z, hlz3⟩
    · intro z₁ _ z₂ _ heq; exact hVertInj heq
    · intro τ₂ hτ₂
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂ with ⟨hτ₂Real, hτ₂r2, hl12, hl23⟩
      have hτ₂Act : τ₂ ∈ arrActiveVerts planes R_box chambers :=
        (hActIff τ₂).mpr ⟨hτ₂Real, vertOf v₃, hv₃Ch, hl23⟩
      rw [← hVertImg] at hτ₂Act
      rcases Finset.mem_image.mp hτ₂Act with ⟨z, _, hzEq⟩
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hzEq⟩
      · dsimp only [rk, vertOf]; rw [hzEq]; exact hτ₂r2
      · dsimp only [leV, vertOf]; rw [hzEq]; exact hl12
      · dsimp only [leV, vertOf]; rw [hzEq]; exact hl23
  have hD23 : ∀ v₂ : Fin K₀.n, rk v₂ = 2 →
      (Finset.univ.filter (fun z : Fin K₀.n => rk z = 3 ∧ leV v₂ z)).card ≤ 2 := by
    intro v₂ hr2
    rcases ((hActIff (vertOf v₂)).mp (hVertAct v₂).1).2 with ⟨τ₃, hτ₃, hle23⟩
    have hBaryInFace : arrBary planes R_box (vertOf v₂) ∈ arrClosedFace planes R_box (vertOf v₂) := by
      have hb := hBaryFace (vertOf v₂) (hVertReal v₂)
      rw [hb.2.2.2]
      exact subset_closure hb.2.2.1
    have hFaceSub : arrClosedFace planes R_box (vertOf v₂) ⊆ arrClosedFace planes R_box τ₃ :=
      (hFaceSubIff (vertOf v₂) (hVertReal v₂) τ₃ (hChProps τ₃ hτ₃).1).mpr hle23
    have hBaryOpen : arrBary planes R_box (vertOf v₂) ∈ openCube3 R_box :=
      hW_sub_open ((hChProps τ₃ hτ₃).2.2 (hFaceSub hBaryInFace))
    let S := Finset.univ.filter (fun z : Fin K₀.n => rk z = 3 ∧ leV v₂ z)
    let T := @Finset.filter _ (fun τ : ArrSign planes.length =>
        arrRank planes τ = 3 ∧ arrSignLe (vertOf v₂) τ)
      (Classical.decPred _) (arrRealizable planes R_box)
    have hSub : S.image vertOf ⊆ T := by
      intro τ hτ
      rcases Finset.mem_image.mp hτ with ⟨z, hz, rfl⟩
      rcases (Finset.mem_filter.mp hz).2 with ⟨hrz3, hlez⟩
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hVertReal z, hrz3, hlez⟩
    calc S.card
      _ = (S.image vertOf).card := (Finset.card_image_of_injective S hVertInj).symm
      _ ≤ T.card := Finset.card_le_card hSub
      _ = 2 := hSpecD23 (vertOf v₂) (hVertReal v₂) hr2 hBaryOpen
  have hVS0_rk : ∀ v ∈ V_S₀, rk v ≤ 2 := fun v hv => (hVS0_rk_raw v hv).1
  have hCap : ∀ v₀ ∈ V_S₀, rk v₀ = 0 → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∃ (D_tets : Finset (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n))
        (D_verts : Finset (Fin K₀.n)) (D_edges : Finset (Finset (Fin K₀.n))),
        (∀ t, t ∈ D_tets ↔ t ∈ K₀.tets ∧ v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn) ∧
        (∀ w, w ∈ D_verts ↔ w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t) ∧
        (∀ e, e ∈ D_edges ↔ e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t) ∧
        (D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ) = 1 := by
    intro v₀ hv₀ hrv₀ sgn hsgn
    let D_tets := @List.toFinset _ (Classical.decEq _)
      (K₀.tets.filter (fun t => @decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn) (Classical.propDecidable _)))
    let D_verts := @Finset.filter _ (fun w : Fin K₀.n => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
      (Classical.decPred _) Finset.univ
    let D_edges := @Finset.filter _ (fun e : Finset (Fin K₀.n) => e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t)
      (Classical.decPred _) Finset.univ
    rcases hLinkCap v₀ hv₀ hrv₀ sgn hsgn with ⟨T_cap, hOri, hSurf, hBdry, hChiEq⟩
    have hNeg2 : annNegTwoChi T_cap = -2 := hCapEuler T_cap hOri hSurf hBdry
    have hAlt1 : (D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ) = 1 := by
      rw [hNeg2] at hChiEq
      change (-2 : ℤ) = -2 * ((D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ)) at hChiEq
      omega
    refine ⟨D_tets, D_verts, D_edges, ?_, ?_, ?_, hAlt1⟩
    · intro t; dsimp only [D_tets]
      rw [@List.mem_toFinset _ (Classical.decEq _), List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
    · intro w; dsimp only [D_verts]
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp only [Finset.mem_univ, true_and]; exact Iff.rfl
    · intro e; dsimp only [D_edges]
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp only [Finset.mem_univ, true_and]; exact Iff.rfl
  rcases hStage1 K₀ V_S₀ sideOfSimp rk leV
    hRefl hTrans hAntisymm hTetIff hD13 hD23
    hVS0_rk hVS0_down hVS0_pure2 hSide_mono hSide_face hOrd hConn with ⟨hRank2, hPair01⟩
  exact hStage2 K₀ V_S₀ sideOfSimp rk leV
    hNodup hTetIff hD01 hVS0_rk hVS0_down hSide_mono hSide_face hCap hOrd hRank2 hPair01


theorem csus_mf_mixed_simplex_fubini_and_diamond_euler : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ)
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
      (sgn : ℝ),
      HasCubeGridPlanes planes R_box 1 →
      ArrPosetDiamondAndCarrierSpec planes R_box 1 →
      chambers.Nonempty →
      (∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3) →
      (sgn = 1 ∨ sgn = -1) →
      (let K₀ := arrBuildCombMan3 planes R_box chambers
       let K₁ := sdCombMan K₀
       let V_S₁ := csus_VS1 K₀ V_S₀
       (K₁.tets.map tetFinset).Nodup →
       (∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4) →
       (∀ v ∈ V_S₀, arrRank planes (arrVertOf planes R_box chambers v) ≤ 2) →
       (∀ u ∈ V_S₀, ∀ v : Fin K₀.n,
         arrSignLe (arrVertOf planes R_box chambers v) (arrVertOf planes R_box chambers u) →
         v ∈ V_S₀) →
       (∀ t₁ ∈ K₁.tets, (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
         ∃ sgn' : ℝ, (sgn' = 1 ∨ sgn' = -1) ∧
           ∀ u ∈ tetFinset t₁ \ V_S₁, u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn' ∅) →
       csus_bce_OrderComplexSpec K₀ →
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn' : ℝ, (sgn' = 1 ∨ sgn' = -1) →
         let B₁ := csus_blockVerts K₀ V_S₀ sideOfSimp sgn' σ
         let B₂ := csus_bce_BlockEdges K₀ B₁
         let B₃ := csus_bce_BlockTris K₀ B₁
         (B₁.card : ℤ) - (B₂.card : ℤ) + (B₃.card : ℤ) = 1) →
       letI := Classical.propDecidable
       let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
       let mix1 := ((Finset.univ : Finset (Finset (Fin K₁.n))).filter
         (fun e => e.card = 2 ∧ K₁.isSimplexOf e ∧ (e ∩ V_S₁).Nonempty ∧ (e ∩ L_sgn).Nonempty)).card
       let mix2 := ((Finset.univ : Finset (Finset (Fin K₁.n))).filter
         (fun f => f.card = 3 ∧ K₁.isSimplexOf f ∧ (f ∩ V_S₁).Nonempty ∧ (f ∩ L_sgn).Nonempty)).card
       let mix3 := (K₁.tets.filter
         (fun t => decide ((tetFinset t ∩ V_S₁).Nonempty ∧ (tetFinset t ∩ L_sgn).Nonempty))).length
       let M₀ := csus_mf_rankVerts planes R_box chambers V_S₀ 0
       let M₁ := csus_mf_rankVerts planes R_box chambers V_S₀ 1
       let M₂ := csus_mf_rankVerts planes R_box chambers V_S₀ 2
       (mix1 : ℤ) - (mix2 : ℤ) + (mix3 : ℤ) =
         (M₀.card : ℤ) - (M₁.card : ℤ) + (M₂.card : ℤ)) :=
by
  intro planes R_box chambers V_S₀ sideOfSimp sgn
    _hGrid hArrSpec hCham_ne hCham_rk3 hsgn
  dsimp only
  intro hNodup1 hCard4 hVS0_rk hVS0_down hSep hOrd hBlockChi
  let cfilter : ∀ {α : Type}, Finset α → (α → Prop) → Finset α :=
    fun s p => @Finset.filter _ p (Classical.decPred p) s
  have anyMemFilter : ∀ {α : Type} (p : α → Prop) (inst : DecidablePred p) (s : Finset α) (x : α),
      x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := by
    intro α p inst s x
    let _ : DecidablePred p := inst
    exact Finset.mem_filter
  have mem_cfilter : ∀ {α : Type} {s : Finset α} {p : α → Prop} {x : α},
      x ∈ cfilter s p ↔ x ∈ s ∧ p x :=
    fun {_} {s} {p} {x} => anyMemFilter p (Classical.decPred p) s x
  have anyDecideEqTrue : ∀ (P : Prop) (inst : Decidable P),
      @decide P inst = true ↔ P :=
    fun P inst => @decide_eq_true_iff P inst
  have boolEqOfIff : ∀ {b₁ b₂ : Bool}, (b₁ = true ↔ b₂ = true) → b₁ = b₂ := by
    intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp at h ⊢
  have hCongr3 : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : ℕ}, x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      (x₁ : ℤ) - (y₁ : ℤ) + (z₁ : ℤ) = (x₂ : ℤ) - (y₂ : ℤ) + (z₂ : ℤ) := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have hArrClean :
      (∀ τ₁ τ₂ τ₃ : ArrSign planes.length, arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₃ → arrSignLe τ₁ τ₃) ∧
      (∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
        arrSignLt σ τ → arrRank planes σ < arrRank planes τ) ∧
      (∀ τ ∈ arrRealizable planes R_box, (arrVerts0 planes R_box τ).Nonempty) ∧
      (∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
        arrSignLt σ τ → arrRank planes σ + 1 < arrRank planes τ →
        ∃ τ' ∈ arrRealizable planes R_box,
          arrSignLe σ τ' ∧ arrSignLt τ' τ ∧ arrRank planes τ' + 1 = arrRank planes τ) ∧
      (∀ τ₁ ∈ arrRealizable planes R_box, arrRank planes τ₁ = 1 →
        (arrVerts0 planes R_box τ₁).card = 2) ∧
      (∀ τ₀ ∈ arrRealizable planes R_box, ∀ τ₂ ∈ arrRealizable planes R_box,
        arrRank planes τ₀ = 0 → arrRank planes τ₂ = 2 → arrSignLe τ₀ τ₂ →
        (@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
          arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂)
          (Classical.decPred _) (arrRealizable planes R_box)).card = 2) ∧
      (∀ σ : ArrSign planes.length, σ ∈ arrActiveVerts planes R_box chambers ↔
        (σ ∈ arrRealizable planes R_box ∧ ∃ τ₃ ∈ chambers, arrSignLe σ τ₃)) := by
    obtain ⟨_, hLe_trans, _, _, _, _, _, hLt_rk, _,
      hVerts0_props, _, _, _, _, _, hInterp, hD01, hD02, _, _, hArrComb⟩ := id hArrSpec
    obtain ⟨hAct_iff, _⟩ := hArrComb chambers hCham_ne hCham_rk3
    exact ⟨hLe_trans, hLt_rk, fun τ hτ => (hVerts0_props τ hτ).1, hInterp, hD01, hD02, hAct_iff⟩
  obtain ⟨hLe_trans, hLt_rk, hVerts0_ne, hInterp, hD01, hD02, hAct_iff⟩ := hArrClean
  suffices hGen : ∀ (K₀ : CombMan3) (φ : Fin K₀.n → ArrSign planes.length)
      (V_S₀ : Finset (Fin K₀.n)) (sideOfSimp : Finset (Fin K₀.n) → ℝ),
      ((sdCombMan K₀).tets.map tetFinset).Nodup →
      (∀ t₁ ∈ (sdCombMan K₀).tets, (tetFinset t₁).card = 4) →
      (∀ v ∈ V_S₀, arrRank planes (φ v) ≤ 2) →
      (∀ u ∈ V_S₀, ∀ v : Fin K₀.n, arrSignLe (φ v) (φ u) → v ∈ V_S₀) →
      (∀ t₁ ∈ (sdCombMan K₀).tets,
        (tetFinset t₁ ∩ csus_VS1 K₀ V_S₀).Nonempty →
        ¬ (tetFinset t₁ ⊆ csus_VS1 K₀ V_S₀) →
        ∃ sgn' : ℝ, (sgn' = 1 ∨ sgn' = -1) ∧
          ∀ u ∈ tetFinset t₁ \ csus_VS1 K₀ V_S₀, u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn' ∅) →
      csus_bce_OrderComplexSpec K₀ →
      (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn' : ℝ, (sgn' = 1 ∨ sgn' = -1) →
        ((csus_blockVerts K₀ V_S₀ sideOfSimp sgn' σ).card : ℤ) -
        ((csus_bce_BlockEdges K₀ (csus_blockVerts K₀ V_S₀ sideOfSimp sgn' σ)).card : ℤ) +
        ((csus_bce_BlockTris K₀ (csus_blockVerts K₀ V_S₀ sideOfSimp sgn' σ)).card : ℤ) = 1) →
      Function.Injective φ →
      Finset.univ.image φ = arrActiveVerts planes R_box chambers →
      (∀ v : Fin K₀.n, φ v ∈ arrActiveVerts planes R_box chambers) →
      (∀ v : Fin K₀.n, ∃ t ∈ K₀.tets, v ∈ tetFinset t) →
      (∀ s : Finset (Fin K₀.n), s ∈ K₀.tets.map tetFinset ↔
        (s.card = 4 ∧ ∃ F ∈ arrFlags planes R_box chambers,
          s.image φ = {F.1, F.2.1, F.2.2.1, F.2.2.2})) →
      let K₁ := sdCombMan K₀
      let V_S₁ := csus_VS1 K₀ V_S₀
      let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
      let Mix2 := cfilter (Finset.univ : Finset (Finset (Fin K₁.n)))
        (fun E => E.card = 2 ∧ K₁.isSimplexOf E ∧ (E ∩ V_S₁).Nonempty ∧ (E ∩ L_sgn).Nonempty)
      let Mix3 := cfilter (Finset.univ : Finset (Finset (Fin K₁.n)))
        (fun E => E.card = 3 ∧ K₁.isSimplexOf E ∧ (E ∩ V_S₁).Nonempty ∧ (E ∩ L_sgn).Nonempty)
      let L_tets := K₁.tets.filter
        (fun t => @decide ((tetFinset t ∩ V_S₁).Nonempty ∧ (tetFinset t ∩ L_sgn).Nonempty)
          (Classical.propDecidable _))
      let M₀ := cfilter V_S₀ (fun v => arrRank planes (φ v) = 0)
      let M₁ := cfilter V_S₀ (fun v => arrRank planes (φ v) = 1)
      let M₂ := cfilter V_S₀ (fun v => arrRank planes (φ v) = 2)
      (Mix2.card : ℤ) - (Mix3.card : ℤ) + (L_tets.length : ℤ) =
        (M₀.card : ℤ) - (M₁.card : ℤ) + (M₂.card : ℤ) by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hArrComb⟩ := hArrSpec
    obtain ⟨_, hInj_φ0, hImg_φ0, hMem_φ0, _, _, hVert_tet0, _, _, _, _, _, hTet_iff0, _⟩ :=
      hArrComb chambers hCham_ne hCham_rk3
    have hInst := hGen (arrBuildCombMan3 planes R_box chambers)
      (arrVertOf planes R_box chambers) V_S₀ sideOfSimp
      hNodup1 hCard4 hVS0_rk hVS0_down hSep hOrd hBlockChi
      hInj_φ0 hImg_φ0 (fun v => (hMem_φ0 v).1) hVert_tet0 hTet_iff0
    dsimp only at hInst
    refine Eq.trans ?_ (Eq.trans hInst ?_)
    · refine hCongr3 ?_ ?_ ?_
      · apply congrArg Finset.card; ext E
        rw [anyMemFilter, mem_cfilter]
        simp only [Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]
      · apply congrArg Finset.card; ext E
        rw [anyMemFilter, mem_cfilter]
        simp only [Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]
      · apply congrArg List.length
        apply List.filter_congr; intro t _
        apply boolEqOfIff
        rw [anyDecideEqTrue, anyDecideEqTrue]
        simp only [Finset.Nonempty, Finset.mem_inter]
    · symm
      refine hCongr3 ?_ ?_ ?_ <;> {
        apply congrArg Finset.card; ext v
        unfold csus_mf_rankVerts
        simp only [mem_cfilter, anyMemFilter]
      }
  clear V_S₀ sideOfSimp hNodup1 hCard4 hVS0_rk hVS0_down hSep hOrd hBlockChi
    hArrSpec _hGrid hCham_ne
  intro K₀ φ V_S₀ sideOfSimp hNodup1 hCard4 hVS0_rk hVS0_down hSep hOrd hBlockChi
    hInj_φ hImg_φ hMem_φ hVert_tet hTet_iff
  dsimp only
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
  let M₀ := cfilter V_S₀ (fun v => arrRank planes (φ v) = 0)
  let M₁ := cfilter V_S₀ (fun v => arrRank planes (φ v) = 1)
  let M₂ := cfilter V_S₀ (fun v => arrRank planes (φ v) = 2)
  let f : Fin K₁.n → Finset (Fin K₀.n) := sdSimplexDef K₀

  have hMemSd : ∀ s : Finset (Fin K₀.n),
      s ∈ sdVertFinset K₀ ↔ s.Nonempty ∧ ∃ t ∈ K₀.tets, s ⊆ tetFinset t := by
    intro s; unfold sdVertFinset; simp only [anyMemFilter, Finset.mem_univ, true_and]
  have hMemVS1 : ∀ u : Fin K₁.n, u ∈ V_S₁ ↔ f u ⊆ V_S₀ := by
    intro u; dsimp only [V_S₁, f]; unfold csus_VS1
    simp only [anyMemFilter, Finset.mem_univ, true_and]
  have hMemBlock : ∀ (sgn' : ℝ) (σ : Finset (Fin K₀.n)) (u : Fin K₁.n),
      u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn' σ ↔
        σ ⊆ f u ∧ (f u ∩ V_S₀).Nonempty ∧ ¬ (f u ⊆ V_S₀) ∧ sideOfSimp (f u) = sgn' := by
    intro sgn' σ u
    unfold csus_blockVerts
    rw [anyMemFilter]
    simp only [Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]
    all_goals exact Iff.rfl
  have hMemBlockEdges : ∀ (B_v : Finset (Fin K₁.n)) (e : Finset (Fin K₁.n)),
      e ∈ csus_bce_BlockEdges K₀ B_v ↔ e.card = 2 ∧ K₁.isSimplexOf e ∧ e ⊆ B_v := by
    intro B_v e; unfold csus_bce_BlockEdges
    simp only [anyMemFilter, Finset.mem_univ, true_and]
    all_goals exact Iff.rfl
  have hMemBlockTris : ∀ (B_v : Finset (Fin K₁.n)) (e : Finset (Fin K₁.n)),
      e ∈ csus_bce_BlockTris K₀ B_v ↔ e.card = 3 ∧ K₁.isSimplexOf e ∧ e ⊆ B_v := by
    intro B_v e; unfold csus_bce_BlockTris
    simp only [anyMemFilter, Finset.mem_univ, true_and]
    all_goals exact Iff.rfl
  have hOrd' : ∀ s : Finset (Fin K₁.n),
      K₁.isSimplexOf s ↔ s.Nonempty ∧ ∀ u₁ ∈ s, ∀ u₂ ∈ s, f u₁ ⊆ f u₂ ∨ f u₂ ⊆ f u₁ := hOrd
  have hMemM : ∀ (k : ℕ) (v : Fin K₀.n),
      v ∈ cfilter V_S₀ (fun v => arrRank planes (φ v) = k) ↔
        v ∈ V_S₀ ∧ arrRank planes (φ v) = k :=
    fun _ _ => mem_cfilter
  have hMemFlags : ∀ F,
      F ∈ arrFlags planes R_box chambers ↔ IsArrFlag4 planes R_box chambers F := by
    intro F; unfold arrFlags; simp only [anyMemFilter, Finset.mem_univ, true_and]
  have hMemVerts0 : ∀ τ ν,
      ν ∈ arrVerts0 planes R_box τ ↔
        ν ∈ arrRealizable planes R_box ∧ arrRank planes ν = 0 ∧ arrSignLe ν τ := by
    intro τ ν; unfold arrVerts0; simp only [anyMemFilter]

  
  have hTetCardLe4 : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), (tetFinset t).card ≤ 4 := by
    intro m t
    dsimp only [tetFinset]
    calc ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)).card
        ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({t.2.2.1, t.2.2.2} : Finset (Fin m)).card + 1) + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ((({t.2.2.2} : Finset (Fin m)).card + 1) + 1) + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by rw [Finset.card_singleton]

  have hf_mem : ∀ u : Fin K₁.n, f u ∈ sdVertFinset K₀ :=
    fun u => ((sdVertEquiv K₀).symm u).2
  have hf_ne : ∀ u : Fin K₁.n, (f u).Nonempty :=
    fun u => ((hMemSd (f u)).mp (hf_mem u)).1
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hEq
    exact (sdVertEquiv K₀).symm.injective (Subtype.ext hEq)
  have hf_card_le4 : ∀ u : Fin K₁.n, (f u).card ≤ 4 := by
    intro u
    obtain ⟨_, t₀, _, hsub⟩ := (hMemSd (f u)).mp (hf_mem u)
    exact le_trans (Finset.card_le_card hsub) (hTetCardLe4 t₀)

  have hDisj_VS1_block : ∀ (sgn' : ℝ) (σ : Finset (Fin K₀.n)),
      Disjoint V_S₁ (csus_blockVerts K₀ V_S₀ sideOfSimp sgn' σ) := by
    intro sgn' σ
    rw [Finset.disjoint_left]
    intro u huV huB
    exact ((hMemBlock sgn' σ u).mp huB).2.2.1 ((hMemVS1 u).mp huV)

  have hBlockNe : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
      (csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ).Nonempty := by
    intro σ hσ hσV
    let B₁ := csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ
    have hChi : (B₁.card : ℤ) - ((csus_bce_BlockEdges K₀ B₁).card : ℤ) +
        ((csus_bce_BlockTris K₀ B₁).card : ℤ) = 1 :=
      hBlockChi σ hσ hσV sgn hsgn
    by_contra hNotNe
    have hEmpty1 : B₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNotNe
    have hEmpty2 : csus_bce_BlockEdges K₀ B₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hm := (hMemBlockEdges B₁ e).mp he
      have he0 : e = ∅ := Finset.subset_empty.mp (hEmpty1 ▸ hm.2.2)
      have hc : e.card = 2 := hm.1
      rw [he0, Finset.card_empty] at hc
      omega
    have hEmpty3 : csus_bce_BlockTris K₀ B₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hm := (hMemBlockTris B₁ e).mp he
      have he0 : e = ∅ := Finset.subset_empty.mp (hEmpty1 ▸ hm.2.2)
      have hc : e.card = 3 := hm.1
      rw [he0, Finset.card_empty] at hc
      omega
    rw [hEmpty2, hEmpty3, hEmpty1] at hChi
    simp at hChi

  have hCard3 : ∀ s ∈ sdVertFinset K₀, s ⊆ V_S₀ → s.card ≤ 3 := by
    intro s hs hsV
    obtain ⟨w, hw⟩ := hBlockNe s hs hsV
    have hw_props := (hMemBlock sgn s w).mp hw
    have hs_sub : s ⊆ f w := hw_props.1
    have hfw_nsub : ¬ (f w ⊆ V_S₀) := hw_props.2.2.1
    have hs_ne_fw : s ≠ f w := fun hEq => hfw_nsub (hEq ▸ hsV)
    have hs_lt : s.card < (f w).card :=
      Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hs_sub, hs_ne_fw⟩)
    have hfw_le : (f w).card ≤ 4 := hf_card_le4 w
    omega

  have hSingleSimp1 : ∀ u : Fin K₁.n, K₁.isSimplexOf ({u} : Finset (Fin K₁.n)) := by
    intro u
    refine (hOrd' ({u} : Finset (Fin K₁.n))).mpr ⟨Finset.singleton_nonempty u, ?_⟩
    intro u₁ hu₁ u₂ hu₂
    rw [Finset.mem_singleton] at hu₁ hu₂
    subst hu₁; subst hu₂
    exact Or.inl Finset.Subset.rfl

  
  let Mix : ℕ → Finset (Finset (Fin K₁.n)) := fun m =>
    cfilter (Finset.univ : Finset (Finset (Fin K₁.n)))
      (fun E => E.card = m ∧ K₁.isSimplexOf E ∧ (E ∩ V_S₁).Nonempty ∧ (E ∩ L_sgn).Nonempty)
  let L_tets := K₁.tets.filter
    (fun t => @decide ((tetFinset t ∩ V_S₁).Nonempty ∧ (tetFinset t ∩ L_sgn).Nonempty)
      (Classical.propDecidable _))

  have hMix3_eq : L_tets.length = (Mix 4).card := by
    have hSubL : L_tets.Sublist K₁.tets := List.filter_sublist
    have hNodupL : (L_tets.map tetFinset).Nodup := hNodup1.sublist (hSubL.map tetFinset)
    have hCardToFin : (L_tets.map tetFinset).toFinset.card = L_tets.length := by
      rw [List.toFinset_card_of_nodup hNodupL, List.length_map]
    have hSetEq : (L_tets.map tetFinset).toFinset = Mix 4 := by
      ext E
      simp only [List.mem_toFinset, List.mem_map, Mix, mem_cfilter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, htL, rfl⟩
        have ht_pair := List.mem_filter.mp htL
        have ht_mem : t ∈ K₁.tets := ht_pair.1
        have ht_cond : (tetFinset t ∩ V_S₁).Nonempty ∧ (tetFinset t ∩ L_sgn).Nonempty :=
          (anyDecideEqTrue _ _).mp ht_pair.2
        have hc4 : (tetFinset t).card = 4 := hCard4 t ht_mem
        have hne : (tetFinset t).Nonempty := Finset.card_pos.mp (by omega)
        exact ⟨hc4, ⟨hne, t, ht_mem, Finset.Subset.rfl⟩, ht_cond.1, ht_cond.2⟩
      · rintro ⟨hE4, ⟨_, t₁, ht₁, hSub1⟩, hne1, hne2⟩
        have hc4 : (tetFinset t₁).card = 4 := hCard4 t₁ ht₁
        have hEq : E = tetFinset t₁ := Finset.eq_of_subset_of_card_le hSub1 (by omega)
        subst hEq
        refine ⟨t₁, List.mem_filter.mpr ⟨ht₁, (anyDecideEqTrue _ _).mpr ⟨hne1, hne2⟩⟩, rfl⟩
    rw [← hSetEq, hCardToFin]

  let MixAll : Finset (Finset (Fin K₁.n)) := (Mix 2 ∪ Mix 3) ∪ Mix 4
  have hDisjMix23 : Disjoint (Mix 2) (Mix 3) := by
    rw [Finset.disjoint_left]
    intro E h2 h3
    have hc2 := (mem_cfilter.mp h2).2.1
    have hc3 := (mem_cfilter.mp h3).2.1
    omega
  have hDisjMix23_4 : Disjoint (Mix 2 ∪ Mix 3) (Mix 4) := by
    rw [Finset.disjoint_left]
    intro E h23 h4
    have hc4 := (mem_cfilter.mp h4).2.1
    rcases Finset.mem_union.mp h23 with h2 | h3
    · have hc2 := (mem_cfilter.mp h2).2.1; omega
    · have hc3 := (mem_cfilter.mp h3).2.1; omega

  have hSumMix : ∑ E ∈ MixAll, (-1 : ℤ) ^ E.card =
      ((Mix 2).card : ℤ) - ((Mix 3).card : ℤ) + ((Mix 4).card : ℤ) := by
    rw [Finset.sum_union hDisjMix23_4, Finset.sum_union hDisjMix23]
    have hs2 : ∑ E ∈ Mix 2, (-1 : ℤ) ^ E.card = ((Mix 2).card : ℤ) := by
      have hc : ∀ E ∈ Mix 2, (-1 : ℤ) ^ E.card = 1 := by
        intro E hE; rw [(mem_cfilter.mp hE).2.1]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs3 : ∑ E ∈ Mix 3, (-1 : ℤ) ^ E.card = -((Mix 3).card : ℤ) := by
      have hc : ∀ E ∈ Mix 3, (-1 : ℤ) ^ E.card = -1 := by
        intro E hE; rw [(mem_cfilter.mp hE).2.1]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
    have hs4 : ∑ E ∈ Mix 4, (-1 : ℤ) ^ E.card = ((Mix 4).card : ℤ) := by
      have hc : ∀ E ∈ Mix 4, (-1 : ℤ) ^ E.card = 1 := by
        intro E hE; rw [(mem_cfilter.mp hE).2.1]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hs2, hs3, hs4]
    ring

  let A_all : Finset (Finset (Fin K₁.n)) :=
    cfilter (Finset.univ : Finset (Finset (Fin K₁.n))) (fun α => K₁.isSimplexOf α ∧ α ⊆ V_S₁)
  let σ_of : Finset (Fin K₁.n) → Finset (Fin K₀.n) := fun α => α.biUnion f
  let B_all : Finset (Fin K₀.n) → Finset (Finset (Fin K₁.n)) := fun σ =>
    cfilter (Finset.univ : Finset (Finset (Fin K₁.n)))
      (fun β => K₁.isSimplexOf β ∧ β ⊆ csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ)

  have hSigmaProps : ∀ α ∈ A_all, σ_of α ∈ sdVertFinset K₀ ∧ σ_of α ⊆ V_S₀ := by
    intro α hα
    obtain ⟨hα_simp, hα_sub⟩ := (mem_cfilter.mp hα).2
    obtain ⟨hα_ne, hα_chain⟩ := (hOrd' α).mp hα_simp
    obtain ⟨u_max, hu_max, hmax⟩ :=
      Finset.exists_max_image α (fun u => (f u).card) hα_ne
    have hSubMax : ∀ u ∈ α, f u ⊆ f u_max := by
      intro u hu
      rcases hα_chain u hu u_max hu_max with h1 | h2
      · exact h1
      · have hEq := Finset.eq_of_subset_of_card_le h2 (hmax u hu)
        rw [hEq]
    have hEqMax : σ_of α = f u_max := by
      refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr hSubMax) ?_
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨u_max, hu_max, hx⟩
    rw [hEqMax]
    have hu_VS1 : u_max ∈ V_S₁ := hα_sub hu_max
    have hu_sub0 : f u_max ⊆ V_S₀ := (hMemVS1 u_max).mp hu_VS1
    exact ⟨hf_mem u_max, hu_sub0⟩

  have hCardA_bounds : ∀ α ∈ A_all, 1 ≤ α.card ∧ α.card ≤ 3 := by
    intro α hα
    obtain ⟨hα_simp, hα_sub⟩ := (mem_cfilter.mp hα).2
    have hα_ne : α.Nonempty := hα_simp.1
    have h1 : 1 ≤ α.card := Finset.card_pos.mpr hα_ne
    obtain ⟨hσ_sd, hσ_sub⟩ := hSigmaProps α hα
    obtain ⟨w₀, hw₀⟩ := hBlockNe (σ_of α) hσ_sd hσ_sub
    have hw₀_not_VS1 : w₀ ∉ V_S₁ :=
      Finset.disjoint_right.mp (hDisj_VS1_block sgn (σ_of α)) hw₀
    have hw₀_not_α : w₀ ∉ α := fun hm => hw₀_not_VS1 (hα_sub hm)
    have hσ_sub_w0 : σ_of α ⊆ f w₀ := ((hMemBlock sgn (σ_of α) w₀).mp hw₀).1
    have hu_sub_w0 : ∀ u ∈ α, f u ⊆ f w₀ := by
      intro u hu x hx
      exact hσ_sub_w0 (Finset.mem_biUnion.mpr ⟨u, hu, hx⟩)
    have hIns_simp : K₁.isSimplexOf (insert w₀ α) := by
      refine (hOrd' (insert w₀ α)).mpr ⟨Finset.insert_nonempty w₀ α, ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hxα <;>
        rcases Finset.mem_insert.mp hy with rfl | hyα
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inr (hu_sub_w0 y hyα)
      · exact Or.inl (hu_sub_w0 x hxα)
      · exact ((hOrd' α).mp hα_simp).2 x hxα y hyα
    obtain ⟨_, t₁, ht₁, hIns_sub⟩ := hIns_simp
    have hle4 : (insert w₀ α).card ≤ 4 := by
      rw [← hCard4 t₁ ht₁]
      exact Finset.card_le_card hIns_sub
    rw [Finset.card_insert_of_notMem hw₀_not_α] at hle4
    exact ⟨h1, by omega⟩

  have hPairUnion : ∀ α ∈ A_all, ∀ β ∈ B_all (σ_of α),
      Disjoint α β ∧ K₁.isSimplexOf (α ∪ β) ∧
      1 ≤ β.card ∧ β.card ≤ 3 ∧ α ∪ β ∈ MixAll := by
    intro α hα β hβ
    obtain ⟨hα_simp, hα_sub⟩ := (mem_cfilter.mp hα).2
    obtain ⟨hβ_simp, hβ_sub⟩ := (mem_cfilter.mp hβ).2
    have hDisj : Disjoint α β :=
      (hDisj_VS1_block sgn (σ_of α)).mono hα_sub hβ_sub
    have hu_sub_w : ∀ u ∈ α, ∀ w ∈ β, f u ⊆ f w := by
      intro u hu w hw x hx
      have hσ_w : σ_of α ⊆ f w := ((hMemBlock sgn (σ_of α) w).mp (hβ_sub hw)).1
      exact hσ_w (Finset.mem_biUnion.mpr ⟨u, hu, hx⟩)
    have hUni_simp : K₁.isSimplexOf (α ∪ β) := by
      refine (hOrd' (α ∪ β)).mpr ⟨hα_simp.1.mono Finset.subset_union_left, ?_⟩
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hxα | hxβ <;>
        rcases Finset.mem_union.mp hy with hyα | hyβ
      · exact ((hOrd' α).mp hα_simp).2 x hxα y hyα
      · exact Or.inl (hu_sub_w x hxα y hyβ)
      · exact Or.inr (hu_sub_w y hyα x hxβ)
      · exact ((hOrd' β).mp hβ_simp).2 x hxβ y hyβ
    obtain ⟨_, t₁, ht₁, hUni_sub⟩ := id hUni_simp
    have hUni_le4 : (α ∪ β).card ≤ 4 := by
      rw [← hCard4 t₁ ht₁]
      exact Finset.card_le_card hUni_sub
    have hCardSum : (α ∪ β).card = α.card + β.card := Finset.card_union_of_disjoint hDisj
    have hα_ge1 : 1 ≤ α.card := Finset.card_pos.mpr hα_simp.1
    have hβ_ge1 : 1 ≤ β.card := Finset.card_pos.mpr hβ_simp.1
    have hβ_le3 : β.card ≤ 3 := by omega
    have hInterV : ((α ∪ β) ∩ V_S₁).Nonempty :=
      hα_simp.1.mono (Finset.subset_inter Finset.subset_union_left hα_sub)
    have hSubL : csus_blockVerts K₀ V_S₀ sideOfSimp sgn (σ_of α) ⊆ L_sgn := by
      intro w hw
      have hm := (hMemBlock sgn (σ_of α) w).mp hw
      exact (hMemBlock sgn ∅ w).mpr ⟨Finset.empty_subset _, hm.2.1, hm.2.2.1, hm.2.2.2⟩
    have hInterL : ((α ∪ β) ∩ L_sgn).Nonempty :=
      hβ_simp.1.mono (Finset.subset_inter Finset.subset_union_right (Finset.Subset.trans hβ_sub hSubL))
    have hCardCases : (α ∪ β).card = 2 ∨ (α ∪ β).card = 3 ∨ (α ∪ β).card = 4 := by omega
    have hMemMix : α ∪ β ∈ MixAll := by
      rcases hCardCases with hc2 | hc3 | hc4
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_cfilter.mpr ⟨Finset.mem_univ _, hc2, hUni_simp, hInterV, hInterL⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_cfilter.mpr ⟨Finset.mem_univ _, hc3, hUni_simp, hInterV, hInterL⟩))
      · exact Finset.mem_union_right _
          (mem_cfilter.mpr ⟨Finset.mem_univ _, hc4, hUni_simp, hInterV, hInterL⟩)
    exact ⟨hDisj, hUni_simp, hβ_ge1, hβ_le3, hMemMix⟩

  let SigAB : Finset ((_ : Finset (Fin K₁.n)) × Finset (Fin K₁.n)) :=
    A_all.sigma (fun α => B_all (σ_of α))
  have hMemSigAB : ∀ p, p ∈ SigAB ↔ p.1 ∈ A_all ∧ p.2 ∈ B_all (σ_of p.1) :=
    fun _ => Finset.mem_sigma

  have hSumBij : ∑ p ∈ SigAB, (-1 : ℤ) ^ (p.1 ∪ p.2).card =
      ∑ E ∈ MixAll, (-1 : ℤ) ^ E.card := by
    refine Finset.sum_nbij'
      (fun p => p.1 ∪ p.2)
      (fun E => ⟨E ∩ V_S₁, E \ V_S₁⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hα, hβ⟩ := (hMemSigAB p).mp hp
      exact (hPairUnion p.1 hα p.2 hβ).2.2.2.2
    · intro E hE
      have hProps : K₁.isSimplexOf E ∧ (E ∩ V_S₁).Nonempty ∧ (E ∩ L_sgn).Nonempty := by
        rcases Finset.mem_union.mp hE with h23 | h4
        · rcases Finset.mem_union.mp h23 with h2 | h3
          · have hm := (mem_cfilter.mp h2).2; exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩
          · have hm := (mem_cfilter.mp h3).2; exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩
        · have hm := (mem_cfilter.mp h4).2; exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩
      obtain ⟨hE_simp, hEV_ne, hEL_ne⟩ := hProps
      obtain ⟨_, t₁, ht₁, hE_sub⟩ := id hE_simp
      let α := E ∩ V_S₁
      let β := E \ V_S₁
      have hα_mem : α ∈ A_all :=
        mem_cfilter.mpr ⟨Finset.mem_univ _,
          ⟨hEV_ne, t₁, ht₁, Finset.Subset.trans Finset.inter_subset_left hE_sub⟩,
          Finset.inter_subset_right⟩
      obtain ⟨u_star, hu_star⟩ := hEL_ne
      have hu_star_E : u_star ∈ E := (Finset.mem_inter.mp hu_star).1
      have hu_star_L : u_star ∈ L_sgn := (Finset.mem_inter.mp hu_star).2
      have hu_star_notV : u_star ∉ V_S₁ :=
        Finset.disjoint_right.mp (hDisj_VS1_block sgn ∅) hu_star_L
      have hu_star_β : u_star ∈ β := Finset.mem_sdiff.mpr ⟨hu_star_E, hu_star_notV⟩
      have hβ_simp : K₁.isSimplexOf β :=
        ⟨⟨u_star, hu_star_β⟩, t₁, ht₁, Finset.Subset.trans Finset.sdiff_subset hE_sub⟩
      have ht₁_ne : (tetFinset t₁ ∩ V_S₁).Nonempty :=
        hEV_ne.mono (Finset.inter_subset_inter_right hE_sub)
      have ht₁_nsub : ¬ (tetFinset t₁ ⊆ V_S₁) :=
        fun hsub => hu_star_notV (hsub (hE_sub hu_star_E))
      obtain ⟨sgn', _, hsgn'_all⟩ := hSep t₁ ht₁ ht₁_ne ht₁_nsub
      have hu_star_t1 : u_star ∈ tetFinset t₁ \ V_S₁ :=
        Finset.mem_sdiff.mpr ⟨hE_sub hu_star_E, hu_star_notV⟩
      have hsgn_eq1 : sideOfSimp (f u_star) = sgn' :=
        ((hMemBlock sgn' ∅ u_star).mp (hsgn'_all u_star hu_star_t1)).2.2.2
      have hsgn_eq2 : sideOfSimp (f u_star) = sgn :=
        ((hMemBlock sgn ∅ u_star).mp hu_star_L).2.2.2
      have hsgn_eq : sgn' = sgn := hsgn_eq1.symm.trans hsgn_eq2
      have hβ_sub : β ⊆ csus_blockVerts K₀ V_S₀ sideOfSimp sgn (σ_of α) := by
        intro w hw
        have hw_E : w ∈ E := (Finset.mem_sdiff.mp hw).1
        have hw_notV : w ∉ V_S₁ := (Finset.mem_sdiff.mp hw).2
        have hw_L' : w ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn' ∅ :=
          hsgn'_all w (Finset.mem_sdiff.mpr ⟨hE_sub hw_E, hw_notV⟩)
        rw [hsgn_eq] at hw_L'
        have hm := (hMemBlock sgn ∅ w).mp hw_L'
        have hσ_sub_fw : σ_of α ⊆ f w := by
          refine Finset.biUnion_subset.mpr ?_
          intro u hu
          have hu_E : u ∈ E := (Finset.mem_inter.mp hu).1
          have hu_V : u ∈ V_S₁ := (Finset.mem_inter.mp hu).2
          have hfu_sub : f u ⊆ V_S₀ := (hMemVS1 u).mp hu_V
          rcases ((hOrd' E).mp hE_simp).2 u hu_E w hw_E with h1 | h2
          · exact h1
          · exact absurd (Finset.Subset.trans h2 hfu_sub) hm.2.2.1
        exact (hMemBlock sgn (σ_of α) w).mpr ⟨hσ_sub_fw, hm.2.1, hm.2.2.1, hm.2.2.2⟩
      exact (hMemSigAB ⟨α, β⟩).mpr ⟨hα_mem, mem_cfilter.mpr ⟨Finset.mem_univ _, hβ_simp, hβ_sub⟩⟩
    · intro p hp
      obtain ⟨hα, hβ⟩ := (hMemSigAB p).mp hp
      let α := p.1
      let β := p.2
      have hα_sub : α ⊆ V_S₁ := (mem_cfilter.mp hα).2.2
      have hβ_sub : β ⊆ csus_blockVerts K₀ V_S₀ sideOfSimp sgn (σ_of α) :=
        (mem_cfilter.mp hβ).2.2
      have hDisjBV : Disjoint β V_S₁ :=
        (hDisj_VS1_block sgn (σ_of α)).symm.mono_left hβ_sub
      have h1 : (α ∪ β) ∩ V_S₁ = α := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxV⟩
          · exact hx
          · exact absurd hxV (Finset.disjoint_left.mp hDisjBV hx)
        · intro hx
          exact ⟨Or.inl hx, hα_sub hx⟩
      have h2 : (α ∪ β) \ V_S₁ = β := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxV⟩
          · exact absurd (hα_sub hx) hxV
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, Finset.disjoint_left.mp hDisjBV hx⟩
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro E _
      dsimp only
      rw [Finset.union_comm, Finset.sdiff_union_inter]
    · intro _ _
      rfl

  have hBlockSum1 : ∀ α ∈ A_all,
      ∑ β ∈ B_all (σ_of α), -((-1 : ℤ) ^ β.card) = 1 := by
    intro α hα
    obtain ⟨hσ_sd, hσ_sub⟩ := hSigmaProps α hα
    let B₁ := csus_blockVerts K₀ V_S₀ sideOfSimp sgn (σ_of α)
    let Bc : ℕ → Finset (Finset (Fin K₁.n)) := fun k =>
      cfilter (B_all (σ_of α)) (fun β => β.card = k)
    have hDisj12 : Disjoint (Bc 1) (Bc 2) := by
      rw [Finset.disjoint_left]; intro β h1 h2
      have hc1 := (mem_cfilter.mp h1).2
      have hc2 := (mem_cfilter.mp h2).2
      omega
    have hDisj12_3 : Disjoint (Bc 1 ∪ Bc 2) (Bc 3) := by
      rw [Finset.disjoint_left]; intro β h12 h3
      have hc3 := (mem_cfilter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have hc1 := (mem_cfilter.mp h1).2; omega
      · have hc2 := (mem_cfilter.mp h2).2; omega
    have hPartB : B_all (σ_of α) = (Bc 1 ∪ Bc 2) ∪ Bc 3 := by
      ext β
      simp only [Bc, Finset.mem_union, mem_cfilter]
      constructor
      · intro hβ
        have hb := hPairUnion α hα β hβ
        have hcases : β.card = 1 ∨ β.card = 2 ∨ β.card = 3 := by omega
        rcases hcases with hc1 | hc2 | hc3
        · exact Or.inl (Or.inl ⟨hβ, hc1⟩)
        · exact Or.inl (Or.inr ⟨hβ, hc2⟩)
        · exact Or.inr ⟨hβ, hc3⟩
      · rintro ((⟨hβ, _⟩ | ⟨hβ, _⟩) | ⟨hβ, _⟩) <;> exact hβ
    have hBc1_card : (Bc 1).card = B₁.card := by
      symm
      refine Finset.card_bij (fun w _ => ({w} : Finset (Fin K₁.n))) ?_ ?_ ?_
      · intro w hw
        exact mem_cfilter.mpr ⟨mem_cfilter.mpr ⟨Finset.mem_univ _,
          hSingleSimp1 w, Finset.singleton_subset_iff.mpr hw⟩, Finset.card_singleton w⟩
      · intro w₁ _ w₂ _ hEq
        exact Finset.singleton_injective hEq
      · intro β hβ
        obtain ⟨hβ_mem, hβ_c1⟩ := mem_cfilter.mp hβ
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hβ_c1
        have hw : w ∈ B₁ := Finset.singleton_subset_iff.mp (mem_cfilter.mp hβ_mem).2.2
        exact ⟨w, hw, rfl⟩
    have hBc2_eq : Bc 2 = csus_bce_BlockEdges K₀ B₁ := by
      ext e
      rw [hMemBlockEdges]
      simp only [Bc, B_all, mem_cfilter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hBc3_eq : Bc 3 = csus_bce_BlockTris K₀ B₁ := by
      ext e
      rw [hMemBlockTris]
      simp only [Bc, B_all, mem_cfilter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hPartB, Finset.sum_union hDisj12_3, Finset.sum_union hDisj12]
    have hs1 : ∑ β ∈ Bc 1, -((-1 : ℤ) ^ β.card) = (B₁.card : ℤ) := by
      have hc : ∀ β ∈ Bc 1, -((-1 : ℤ) ^ β.card) = 1 := by
        intro β hβ; rw [(mem_cfilter.mp hβ).2]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one, hBc1_card]
    have hs2 : ∑ β ∈ Bc 2, -((-1 : ℤ) ^ β.card) = -((csus_bce_BlockEdges K₀ B₁).card : ℤ) := by
      have hc : ∀ β ∈ Bc 2, -((-1 : ℤ) ^ β.card) = -1 := by
        intro β hβ; rw [(mem_cfilter.mp hβ).2]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hBc2_eq]; ring
    have hs3 : ∑ β ∈ Bc 3, -((-1 : ℤ) ^ β.card) = ((csus_bce_BlockTris K₀ B₁).card : ℤ) := by
      have hc : ∀ β ∈ Bc 3, -((-1 : ℤ) ^ β.card) = 1 := by
        intro β hβ; rw [(mem_cfilter.mp hβ).2]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one, hBc3_eq]
    rw [hs1, hs2, hs3]
    have hChi : (B₁.card : ℤ) - ((csus_bce_BlockEdges K₀ B₁).card : ℤ) +
        ((csus_bce_BlockTris K₀ B₁).card : ℤ) = 1 :=
      hBlockChi (σ_of α) hσ_sd hσ_sub sgn hsgn
    linarith

  let A_card : ℕ → Finset (Finset (Fin K₁.n)) := fun k =>
    cfilter A_all (fun α => α.card = k)

  have hLayer1 : ((Mix 2).card : ℤ) - ((Mix 3).card : ℤ) + ((Mix 4).card : ℤ) =
      ((A_card 1).card : ℤ) - ((A_card 2).card : ℤ) + ((A_card 3).card : ℤ) := by
    rw [← hSumMix, ← hSumBij]
    have hFactor : ∀ p ∈ SigAB,
        (-1 : ℤ) ^ (p.1 ∪ p.2).card = (-((-1 : ℤ) ^ p.1.card)) * (-((-1 : ℤ) ^ p.2.card)) := by
      intro p hp
      obtain ⟨hα, hβ⟩ := (hMemSigAB p).mp hp
      have hDisj := (hPairUnion p.1 hα p.2 hβ).1
      rw [Finset.card_union_of_disjoint hDisj, pow_add]
      ring
    rw [Finset.sum_congr rfl hFactor]
    change ∑ p ∈ A_all.sigma (fun α => B_all (σ_of α)),
        (-((-1 : ℤ) ^ p.1.card)) * (-((-1 : ℤ) ^ p.2.card)) = _
    rw [Finset.sum_sigma]
    have hInner : ∀ α ∈ A_all,
        ∑ β ∈ B_all (σ_of α), (-((-1 : ℤ) ^ α.card)) * (-((-1 : ℤ) ^ β.card)) =
          -((-1 : ℤ) ^ α.card) := by
      intro α hα
      rw [← Finset.mul_sum, hBlockSum1 α hα, mul_one]
    rw [Finset.sum_congr rfl hInner]
    have hDisjA12 : Disjoint (A_card 1) (A_card 2) := by
      rw [Finset.disjoint_left]; intro α h1 h2
      have hc1 := (mem_cfilter.mp h1).2
      have hc2 := (mem_cfilter.mp h2).2
      omega
    have hDisjA12_3 : Disjoint (A_card 1 ∪ A_card 2) (A_card 3) := by
      rw [Finset.disjoint_left]; intro α h12 h3
      have hc3 := (mem_cfilter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have hc1 := (mem_cfilter.mp h1).2; omega
      · have hc2 := (mem_cfilter.mp h2).2; omega
    have hPartA : A_all = (A_card 1 ∪ A_card 2) ∪ A_card 3 := by
      ext α
      simp only [A_card, Finset.mem_union, mem_cfilter]
      constructor
      · intro hα
        obtain ⟨h1, h3⟩ := hCardA_bounds α hα
        have hcases : α.card = 1 ∨ α.card = 2 ∨ α.card = 3 := by omega
        rcases hcases with hc1 | hc2 | hc3
        · exact Or.inl (Or.inl ⟨hα, hc1⟩)
        · exact Or.inl (Or.inr ⟨hα, hc2⟩)
        · exact Or.inr ⟨hα, hc3⟩
      · rintro ((⟨hα, _⟩ | ⟨hα, _⟩) | ⟨hα, _⟩) <;> exact hα
    rw [hPartA, Finset.sum_union hDisjA12_3, Finset.sum_union hDisjA12]
    have ha1 : ∑ α ∈ A_card 1, -((-1 : ℤ) ^ α.card) = ((A_card 1).card : ℤ) := by
      have hc : ∀ α ∈ A_card 1, -((-1 : ℤ) ^ α.card) = 1 := by
        intro α hα; rw [(mem_cfilter.mp hα).2]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have ha2 : ∑ α ∈ A_card 2, -((-1 : ℤ) ^ α.card) = -((A_card 2).card : ℤ) := by
      have hc : ∀ α ∈ A_card 2, -((-1 : ℤ) ^ α.card) = -1 := by
        intro α hα; rw [(mem_cfilter.mp hα).2]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
    have ha3 : ∑ α ∈ A_card 3, -((-1 : ℤ) ^ α.card) = ((A_card 3).card : ℤ) := by
      have hc : ∀ α ∈ A_card 3, -((-1 : ℤ) ^ α.card) = 1 := by
        intro α hα; rw [(mem_cfilter.mp hα).2]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [ha1, ha2, ha3]
    ring

  clear hDisjMix23 hDisjMix23_4 hSumMix MixAll
    hSigmaProps hCardA_bounds hPairUnion hMemSigAB hSumBij hBlockSum1 SigAB B_all σ_of
    hTetCardLe4 hf_ne hf_card_le4 hDisj_VS1_block hBlockNe
    hNodup1 hCard4 hSep hBlockChi hMemBlock hMemBlockEdges hMemBlockTris

  
  let S₀ : Finset (Finset (Fin K₀.n)) := cfilter (sdVertFinset K₀) (fun s => s ⊆ V_S₀)
  let S_card : ℕ → Finset (Finset (Fin K₀.n)) := fun r => cfilter S₀ (fun s => s.card = r)

  have hS0_sub_closed : ∀ s ∈ S₀, ∀ s' : Finset (Fin K₀.n), s'.Nonempty → s' ⊆ s → s' ∈ S₀ := by
    intro s hs s' hs'_ne hs'_sub
    obtain ⟨hs_sd, hs_V⟩ := mem_cfilter.mp hs
    obtain ⟨_, t₀, ht₀, hs_tet⟩ := (hMemSd s).mp hs_sd
    exact mem_cfilter.mpr ⟨(hMemSd s').mpr
      ⟨hs'_ne, t₀, ht₀, Finset.Subset.trans hs'_sub hs_tet⟩, Finset.Subset.trans hs'_sub hs_V⟩

  have hDisjS12 : Disjoint (S_card 1) (S_card 2) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    have hc1 := (mem_cfilter.mp h1).2
    have hc2 := (mem_cfilter.mp h2).2
    omega
  have hDisjS12_3 : Disjoint (S_card 1 ∪ S_card 2) (S_card 3) := by
    rw [Finset.disjoint_left]; intro s h12 h3
    have hc3 := (mem_cfilter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have hc1 := (mem_cfilter.mp h1).2; omega
    · have hc2 := (mem_cfilter.mp h2).2; omega
  have hPartS0 : S₀ = (S_card 1 ∪ S_card 2) ∪ S_card 3 := by
    ext s
    simp only [S_card, Finset.mem_union, mem_cfilter]
    constructor
    · intro hs
      obtain ⟨hs_sd, hs_V⟩ := mem_cfilter.mp hs
      have h1 : 1 ≤ s.card := Finset.card_pos.mpr ((hMemSd s).mp hs_sd).1
      have h3 : s.card ≤ 3 := hCard3 s hs_sd hs_V
      have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · exact Or.inl (Or.inl ⟨hs, hc1⟩)
      · exact Or.inl (Or.inr ⟨hs, hc2⟩)
      · exact Or.inr ⟨hs, hc3⟩
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs

  have hS0_card : S₀.card = (S_card 1).card + (S_card 2).card + (S_card 3).card := by
    rw [hPartS0, Finset.card_union_of_disjoint hDisjS12_3, Finset.card_union_of_disjoint hDisjS12]

  have hf_maps_S0 : ∀ u ∈ V_S₁, f u ∈ S₀ := by
    intro u hu
    exact mem_cfilter.mpr ⟨hf_mem u, (hMemVS1 u).mp hu⟩

  have hf_surj_S0 : ∀ s ∈ S₀, ∃ u ∈ V_S₁, f u = s := by
    intro s hs
    obtain ⟨hs_sd, hs_V⟩ := mem_cfilter.mp hs
    let u : Fin K₁.n := sdVertEquiv K₀ ⟨s, hs_sd⟩
    have hfu : f u = s := by
      change ((sdVertEquiv K₀).symm (sdVertEquiv K₀ ⟨s, hs_sd⟩)).1 = s
      rw [Equiv.symm_apply_apply]
    have hu_V : u ∈ V_S₁ := (hMemVS1 u).mpr (hfu ▸ hs_V)
    exact ⟨u, hu_V, hfu⟩

  have hA1_card : (A_card 1).card = (S_card 1).card + (S_card 2).card + (S_card 3).card := by
    have h1 : V_S₁.card = S₀.card := by
      refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
      · intro u hu; exact hf_maps_S0 u hu
      · intro u₁ _ u₂ _ hEq; exact hf_inj hEq
      · intro s hs; obtain ⟨u, hu, hEq⟩ := hf_surj_S0 s hs; exact ⟨u, hu, hEq⟩
    have h2 : V_S₁.card = (A_card 1).card := by
      refine Finset.card_bij (fun u _ => ({u} : Finset (Fin K₁.n))) ?_ ?_ ?_
      · intro u hu
        exact mem_cfilter.mpr ⟨mem_cfilter.mpr ⟨Finset.mem_univ _,
          hSingleSimp1 u, Finset.singleton_subset_iff.mpr hu⟩, Finset.card_singleton u⟩
      · intro u₁ _ u₂ _ hEq; exact Finset.singleton_injective hEq
      · intro α hα
        obtain ⟨hα_mem, hα_c1⟩ := mem_cfilter.mp hα
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hα_c1
        exact ⟨u, Finset.singleton_subset_iff.mp (mem_cfilter.mp hα_mem).2.2, rfl⟩
    rw [← h2, h1, hS0_card]

  let C₂_u := cfilter (V_S₁ ×ˢ V_S₁) (fun p => f p.1 ⊂ f p.2)
  let C₂ := cfilter (S₀ ×ˢ S₀) (fun p => p.1 ⊂ p.2)

  have hA2_eq_C2 : (A_card 2).card = C₂.card := by
    have h1 : C₂_u.card = (A_card 2).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin K₁.n))) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_prod, hp_lt⟩ := mem_cfilter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        have hne : p.1 ≠ p.2 := fun hEq => (ssubset_iff_subset_ne.mp hp_lt).2 (congrArg f hEq)
        have hsub12 : f p.1 ⊆ f p.2 := (ssubset_iff_subset_ne.mp hp_lt).1
        have hSimp : K₁.isSimplexOf ({p.1, p.2} : Finset (Fin K₁.n)) := by
          refine (hOrd' {p.1, p.2}).mpr ⟨Finset.insert_nonempty _ _, ?_⟩
          intro x hx y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inl hsub12
          · exact Or.inr hsub12
          · exact Or.inl Finset.Subset.rfl
        have hSubV : ({p.1, p.2} : Finset (Fin K₁.n)) ⊆ V_S₁ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact mem_cfilter.mpr ⟨mem_cfilter.mpr ⟨Finset.mem_univ _, hSimp, hSubV⟩,
          Finset.card_pair hne⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hlt1 : (f p₁.1).card < (f p₁.2).card := Finset.card_lt_card (mem_cfilter.mp hp₁).2
        have hlt2 : (f p₂.1).card < (f p₂.2).card := Finset.card_lt_card (mem_cfilter.mp hp₂).2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin K₁.n)) := by
          rw [← hEq]; simp
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin K₁.n)) := by
          rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with he1 | he1 <;> rcases hm2 with he2 | he2
        · exfalso; rw [he1, he2] at hlt1; omega
        · exact Prod.ext he1 he2
        · exfalso; rw [he1, he2] at hlt1; omega
        · exfalso; rw [he1, he2] at hlt1; omega
      · intro α hα
        obtain ⟨hα_mem, hα_c2⟩ := mem_cfilter.mp hα
        obtain ⟨hα_simp, hα_sub⟩ := (mem_cfilter.mp hα_mem).2
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hα_c2
        have ha : a ∈ V_S₁ := hα_sub (by simp)
        have hb : b ∈ V_S₁ := hα_sub (by simp)
        have hfab : f a ≠ f b := fun h => hab (hf_inj h)
        rcases ((hOrd' {a, b}).mp hα_simp).2 a (by simp) b (by simp) with hsub | hsub
        · refine ⟨(a, b), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
            ssubset_iff_subset_ne.mpr ⟨hsub, hfab⟩⟩, rfl⟩
        · refine ⟨(b, a), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩,
            ssubset_iff_subset_ne.mpr ⟨hsub, hfab.symm⟩⟩, Finset.pair_comm b a⟩
    have h2 : C₂_u.card = C₂.card := by
      refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_prod, hp_lt⟩ := mem_cfilter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        exact mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hf_maps_S0 p.1 hp1, hf_maps_S0 p.2 hp2⟩, hp_lt⟩
      · intro p₁ _ p₂ _ hEq
        exact Prod.ext (hf_inj (Prod.mk.inj hEq).1) (hf_inj (Prod.mk.inj hEq).2)
      · intro q hq
        obtain ⟨hq_prod, hq_lt⟩ := mem_cfilter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
        obtain ⟨u₁, hu₁, heq1⟩ := hf_surj_S0 q.1 hq1
        obtain ⟨u₂, hu₂, heq2⟩ := hf_surj_S0 q.2 hq2
        refine ⟨(u₁, u₂), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, ?_⟩,
          Prod.ext heq1 heq2⟩
        dsimp only; rw [heq1, heq2]; exact hq_lt
    rw [← h1, h2]

  have hC2_card : C₂.card = 2 * (S_card 2).card + 6 * (S_card 3).card := by
    let F_ps : Finset (Fin K₀.n) → Finset (Finset (Fin K₀.n)) :=
      fun s₂ => (s₂.powerset.erase ∅).erase s₂
    have hBi : C₂ = S₀.biUnion (fun s₂ => (F_ps s₂).image (fun s₁ => (s₁, s₂))) := by
      ext p
      rcases p with ⟨s₁, s₂⟩
      simp only [C₂, F_ps, mem_cfilter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hs₁, hs₂⟩, hlt⟩
        obtain ⟨hsub, hne⟩ := ssubset_iff_subset_ne.mp hlt
        have hs₁_ne : s₁ ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ((hMemSd s₁).mp (mem_cfilter.mp hs₁).1).1
        exact ⟨s₂, hs₂, s₁, ⟨hne, hs₁_ne, hsub⟩, rfl⟩
      · rintro ⟨s₂', hs₂', s₁', ⟨hne, hs₁_ne, hsub⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        have hs₁_mem : s₁' ∈ S₀ :=
          hS0_sub_closed s₂' hs₂' s₁' (Finset.nonempty_iff_ne_empty.mpr hs₁_ne) hsub
        exact ⟨⟨hs₁_mem, hs₂'⟩, ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩
    have hDisjBi : (↑S₀ : Set (Finset (Fin K₀.n))).PairwiseDisjoint
        (fun s₂ => (F_ps s₂).image (fun s₁ => (s₁, s₂))) := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro z hzx hzy
      rcases Finset.mem_image.mp hzx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hzy with ⟨_, _, hEq⟩
      exact hxy (Prod.mk.inj hEq).2.symm
    have hFibCard : ∀ s₂ ∈ S₀,
        ((F_ps s₂).image (fun s₁ => (s₁, s₂))).card = (2 ^ s₂.card - 1) - 1 := by
      intro s₂ hs₂
      have hinj : Function.Injective (fun s₁ : Finset (Fin K₀.n) => (s₁, s₂)) :=
        fun _ _ h => (Prod.mk.inj h).1
      rw [Finset.card_image_of_injective _ hinj]
      have hs₂_ne : s₂ ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ((hMemSd s₂).mp (mem_cfilter.mp hs₂).1).1
      have hm_self : s₂ ∈ s₂.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨hs₂_ne, Finset.mem_powerset_self s₂⟩
      have hm_emp : (∅ : Finset (Fin K₀.n)) ∈ s₂.powerset := Finset.empty_mem_powerset s₂
      dsimp only [F_ps]
      rw [Finset.card_erase_of_mem hm_self, Finset.card_erase_of_mem hm_emp, Finset.card_powerset]
    rw [hBi, Finset.card_biUnion hDisjBi, Finset.sum_congr rfl hFibCard]
    rw [hPartS0, Finset.sum_union hDisjS12_3, Finset.sum_union hDisjS12]
    have hs1 : ∑ s ∈ S_card 1, ((2 ^ s.card - 1) - 1) = 0 := by
      have hc : ∀ s ∈ S_card 1, (2 ^ s.card - 1) - 1 = 0 := by
        intro s hs; rw [(mem_cfilter.mp hs).2]; rfl
      rw [Finset.sum_congr rfl hc, Finset.sum_const_zero]
    have hs2 : ∑ s ∈ S_card 2, ((2 ^ s.card - 1) - 1) = 2 * (S_card 2).card := by
      have hc : ∀ s ∈ S_card 2, (2 ^ s.card - 1) - 1 = 2 := by
        intro s hs; rw [(mem_cfilter.mp hs).2]; rfl
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hs3 : ∑ s ∈ S_card 3, ((2 ^ s.card - 1) - 1) = 6 * (S_card 3).card := by
      have hc : ∀ s ∈ S_card 3, (2 ^ s.card - 1) - 1 = 6 := by
        intro s hs; rw [(mem_cfilter.mp hs).2]; rfl
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs1, hs2, hs3]
    omega

  let C₃_u := cfilter (V_S₁ ×ˢ (V_S₁ ×ˢ V_S₁)) (fun q => f q.1 ⊂ f q.2.1 ∧ f q.2.1 ⊂ f q.2.2)
  let C₃ := cfilter (S₀ ×ˢ (S₀ ×ˢ S₀)) (fun q => q.1 ⊂ q.2.1 ∧ q.2.1 ⊂ q.2.2)

  have hC3_cards : ∀ q ∈ C₃, q.1.card = 1 ∧ q.2.1.card = 2 ∧ q.2.2.card = 3 := by
    intro q hq
    obtain ⟨hq_prod, hlt12, hlt23⟩ := mem_cfilter.mp hq
    obtain ⟨hq1, hq23⟩ := Finset.mem_product.mp hq_prod
    obtain ⟨_, hq3⟩ := Finset.mem_product.mp hq23
    have hc1_ge : 1 ≤ q.1.card :=
      Finset.card_pos.mpr ((hMemSd q.1).mp (mem_cfilter.mp hq1).1).1
    obtain ⟨hq3_sd, hq3_V⟩ := mem_cfilter.mp hq3
    have hc3_le : q.2.2.card ≤ 3 := hCard3 q.2.2 hq3_sd hq3_V
    have hlt1 : q.1.card < q.2.1.card := Finset.card_lt_card hlt12
    have hlt2 : q.2.1.card < q.2.2.card := Finset.card_lt_card hlt23
    omega

  have hA3_eq_C3 : (A_card 3).card = C₃.card := by
    have h1 : C₃_u.card = (A_card 3).card := by
      refine Finset.card_bij (fun q _ => ({q.1, q.2.1, q.2.2} : Finset (Fin K₁.n))) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hq_prod, hlt12, hlt23⟩ := mem_cfilter.mp hq
        obtain ⟨hq1, hq23⟩ := Finset.mem_product.mp hq_prod
        obtain ⟨hq2, hq3⟩ := Finset.mem_product.mp hq23
        have hsub12 : f q.1 ⊆ f q.2.1 := (ssubset_iff_subset_ne.mp hlt12).1
        have hsub23 : f q.2.1 ⊆ f q.2.2 := (ssubset_iff_subset_ne.mp hlt23).1
        have hsub13 : f q.1 ⊆ f q.2.2 := Finset.Subset.trans hsub12 hsub23
        have hlt13 : f q.1 ⊂ f q.2.2 := lt_trans hlt12 hlt23
        have hne12 : q.1 ≠ q.2.1 := fun h => (ssubset_iff_subset_ne.mp hlt12).2 (congrArg f h)
        have hne23 : q.2.1 ≠ q.2.2 := fun h => (ssubset_iff_subset_ne.mp hlt23).2 (congrArg f h)
        have hne13 : q.1 ≠ q.2.2 := fun h => (ssubset_iff_subset_ne.mp hlt13).2 (congrArg f h)
        have hSimp : K₁.isSimplexOf ({q.1, q.2.1, q.2.2} : Finset (Fin K₁.n)) := by
          refine (hOrd' {q.1, q.2.1, q.2.2}).mpr ⟨Finset.insert_nonempty _ _, ?_⟩
          intro x hx y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inl hsub12
          · exact Or.inl hsub13
          · exact Or.inr hsub12
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inl hsub23
          · exact Or.inr hsub13
          · exact Or.inr hsub23
          · exact Or.inl Finset.Subset.rfl
        have hSubV : ({q.1, q.2.1, q.2.2} : Finset (Fin K₁.n)) ⊆ V_S₁ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({q.1, q.2.1, q.2.2} : Finset (Fin K₁.n)).card = 3 := by
          simp [hne12, hne13, hne23]
        exact mem_cfilter.mpr ⟨mem_cfilter.mpr ⟨Finset.mem_univ _, hSimp, hSubV⟩, hc3⟩
      · intro q₁ hq₁ q₂ hq₂ hEq
        have hq₁_C3 : (f q₁.1, (f q₁.2.1, f q₁.2.2)) ∈ C₃ := by
          obtain ⟨hp, hl⟩ := mem_cfilter.mp hq₁
          obtain ⟨h1, h23⟩ := Finset.mem_product.mp hp
          obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
          exact mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hf_maps_S0 _ h1,
            Finset.mem_product.mpr ⟨hf_maps_S0 _ h2, hf_maps_S0 _ h3⟩⟩, hl⟩
        have hq₂_C3 : (f q₂.1, (f q₂.2.1, f q₂.2.2)) ∈ C₃ := by
          obtain ⟨hp, hl⟩ := mem_cfilter.mp hq₂
          obtain ⟨h1, h23⟩ := Finset.mem_product.mp hp
          obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
          exact mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hf_maps_S0 _ h1,
            Finset.mem_product.mpr ⟨hf_maps_S0 _ h2, hf_maps_S0 _ h3⟩⟩, hl⟩
        obtain ⟨hc1_1, hc1_2, hc1_3⟩ := hC3_cards _ hq₁_C3
        obtain ⟨hc2_1, hc2_2, hc2_3⟩ := hC3_cards _ hq₂_C3
        dsimp only at hc1_1 hc1_2 hc1_3 hc2_1 hc2_2 hc2_3
        have hm1 : q₁.1 ∈ ({q₂.1, q₂.2.1, q₂.2.2} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
        have hm2 : q₁.2.1 ∈ ({q₂.1, q₂.2.1, q₂.2.2} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
        have hm3 : q₁.2.2 ∈ ({q₂.1, q₂.2.1, q₂.2.2} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
        have he1 : q₁.1 = q₂.1 := by
          rcases hm1 with h | h | h
          · exact h
          · exfalso; rw [h] at hc1_1; omega
          · exfalso; rw [h] at hc1_1; omega
        have he2 : q₁.2.1 = q₂.2.1 := by
          rcases hm2 with h | h | h
          · exfalso; rw [h] at hc1_2; omega
          · exact h
          · exfalso; rw [h] at hc1_2; omega
        have he3 : q₁.2.2 = q₂.2.2 := by
          rcases hm3 with h | h | h
          · exfalso; rw [h] at hc1_3; omega
          · exfalso; rw [h] at hc1_3; omega
          · exact h
        exact Prod.ext he1 (Prod.ext he2 he3)
      · intro α hα
        obtain ⟨hα_mem, hα_c3⟩ := mem_cfilter.mp hα
        obtain ⟨hα_simp, hα_sub⟩ := (mem_cfilter.mp hα_mem).2
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hα_c3
        have ha : a ∈ V_S₁ := hα_sub (by simp)
        have hb : b ∈ V_S₁ := hα_sub (by simp)
        have hc : c ∈ V_S₁ := hα_sub (by simp)
        have hch := ((hOrd' {a, b, c}).mp hα_simp).2
        have hcmp_ab : f a ⊂ f b ∨ f b ⊂ f a := by
          rcases hch a (by simp) b (by simp) with h | h
          · exact Or.inl (ssubset_iff_subset_ne.mpr ⟨h, fun he => hab (hf_inj he)⟩)
          · exact Or.inr (ssubset_iff_subset_ne.mpr ⟨h, fun he => hab.symm (hf_inj he)⟩)
        have hcmp_bc : f b ⊂ f c ∨ f c ⊂ f b := by
          rcases hch b (by simp) c (by simp) with h | h
          · exact Or.inl (ssubset_iff_subset_ne.mpr ⟨h, fun he => hbc (hf_inj he)⟩)
          · exact Or.inr (ssubset_iff_subset_ne.mpr ⟨h, fun he => hbc.symm (hf_inj he)⟩)
        have hcmp_ac : f a ⊂ f c ∨ f c ⊂ f a := by
          rcases hch a (by simp) c (by simp) with h | h
          · exact Or.inl (ssubset_iff_subset_ne.mpr ⟨h, fun he => hac (hf_inj he)⟩)
          · exact Or.inr (ssubset_iff_subset_ne.mpr ⟨h, fun he => hac.symm (hf_inj he)⟩)
        have ins_comm : ∀ (x y : Fin K₁.n) (s : Finset (Fin K₁.n)),
            insert x (insert y s) = insert y (insert x s) := by
          intro x y s; ext z; simp only [Finset.mem_insert]
          exact ⟨by rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h),
                 by rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)⟩
        rcases hcmp_ab with hab' | hba' <;> rcases hcmp_bc with hbc' | hcb' <;>
          rcases hcmp_ac with hac' | hca'
        · exact ⟨(a, (b, c)), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨ha,
            Finset.mem_product.mpr ⟨hb, hc⟩⟩, hab', hbc'⟩, rfl⟩
        · exfalso; exact lt_asymm (lt_trans hab' hbc') hca'
        · exact ⟨(a, (c, b)), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨ha,
            Finset.mem_product.mpr ⟨hc, hb⟩⟩, hac', hcb'⟩, by rw [Finset.pair_comm c b]⟩
        · exact ⟨(c, (a, b)), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hc,
            Finset.mem_product.mpr ⟨ha, hb⟩⟩, hca', hab'⟩,
            by rw [ins_comm c a, Finset.pair_comm c b]⟩
        · exact ⟨(b, (a, c)), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hb,
            Finset.mem_product.mpr ⟨ha, hc⟩⟩, hba', hac'⟩, by rw [ins_comm b a]⟩
        · exact ⟨(b, (c, a)), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hb,
            Finset.mem_product.mpr ⟨hc, ha⟩⟩, hbc', hca'⟩,
            by rw [Finset.pair_comm c a, ins_comm b a]⟩
        · exfalso; exact lt_asymm (lt_trans hcb' hba') hac'
        · exact ⟨(c, (b, a)), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hc,
            Finset.mem_product.mpr ⟨hb, ha⟩⟩, hcb', hba'⟩,
            by rw [ins_comm c b, Finset.pair_comm c a, ins_comm b a]⟩
    have h2 : C₃_u.card = C₃.card := by
      refine Finset.card_bij (fun q _ => (f q.1, (f q.2.1, f q.2.2))) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hp, hl⟩ := mem_cfilter.mp hq
        obtain ⟨h1, h23⟩ := Finset.mem_product.mp hp
        obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
        exact mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hf_maps_S0 _ h1,
          Finset.mem_product.mpr ⟨hf_maps_S0 _ h2, hf_maps_S0 _ h3⟩⟩, hl⟩
      · intro q₁ _ q₂ _ hEq
        obtain ⟨he1, he23⟩ := Prod.mk.inj hEq
        obtain ⟨he2, he3⟩ := Prod.mk.inj he23
        exact Prod.ext (hf_inj he1) (Prod.ext (hf_inj he2) (hf_inj he3))
      · intro q hq
        obtain ⟨hp, hl⟩ := mem_cfilter.mp hq
        obtain ⟨hs1, hs23⟩ := Finset.mem_product.mp hp
        obtain ⟨hs2, hs3⟩ := Finset.mem_product.mp hs23
        obtain ⟨u₁, hu₁, he1⟩ := hf_surj_S0 q.1 hs1
        obtain ⟨u₂, hu₂, he2⟩ := hf_surj_S0 q.2.1 hs2
        obtain ⟨u₃, hu₃, he3⟩ := hf_surj_S0 q.2.2 hs3
        refine ⟨(u₁, (u₂, u₃)), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hu₁,
          Finset.mem_product.mpr ⟨hu₂, hu₃⟩⟩, ?_⟩, Prod.ext he1 (Prod.ext he2 he3)⟩
        dsimp only; rw [he1, he2, he3]; exact hl
    rw [← h1, h2]

  have hC3_card : C₃.card = 6 * (S_card 3).card := by
    let F3 : Finset (Fin K₀.n) →
        Finset (Finset (Fin K₀.n) × (Finset (Fin K₀.n) × Finset (Fin K₀.n))) :=
      fun s₃ => (s₃.powersetCard 2).biUnion
        (fun s₂ => (s₂.powersetCard 1).image (fun s₁ => (s₁, (s₂, s₃))))
    have hBi : C₃ = (S_card 3).biUnion F3 := by
      ext q
      rcases q with ⟨s₁, ⟨s₂, s₃⟩⟩
      simp only [F3, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · intro hq
        obtain ⟨hc1, hc2, hc3⟩ := hC3_cards (s₁, (s₂, s₃)) hq
        obtain ⟨hp, hlt12, hlt23⟩ := mem_cfilter.mp hq
        obtain ⟨_, hp23⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hs₃⟩ := Finset.mem_product.mp hp23
        exact ⟨s₃, mem_cfilter.mpr ⟨hs₃, hc3⟩,
          s₂, ⟨(ssubset_iff_subset_ne.mp hlt23).1, hc2⟩,
          s₁, ⟨(ssubset_iff_subset_ne.mp hlt12).1, hc1⟩, rfl⟩
      · rintro ⟨s₃', hs₃', s₂', ⟨hsub23, hc2⟩, s₁', ⟨hsub12, hc1⟩, hEq⟩
        obtain ⟨rfl, hEq23⟩ := Prod.mk.inj hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq23
        obtain ⟨hs₃_S0, hc3⟩ := mem_cfilter.mp hs₃'
        have hs₂_S0 : s₂' ∈ S₀ :=
          hS0_sub_closed s₃' hs₃_S0 s₂' (Finset.card_pos.mp (by omega)) hsub23
        have hs₁_S0 : s₁' ∈ S₀ :=
          hS0_sub_closed s₂' hs₂_S0 s₁' (Finset.card_pos.mp (by omega)) hsub12
        have hlt12 : s₁' ⊂ s₂' :=
          ssubset_iff_subset_ne.mpr ⟨hsub12, fun h => by rw [h] at hc1; omega⟩
        have hlt23 : s₂' ⊂ s₃' :=
          ssubset_iff_subset_ne.mpr ⟨hsub23, fun h => by rw [h] at hc2; omega⟩
        exact mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hs₁_S0,
          Finset.mem_product.mpr ⟨hs₂_S0, hs₃_S0⟩⟩, hlt12, hlt23⟩
    have hDisjOuter : (↑(S_card 3) : Set (Finset (Fin K₀.n))).PairwiseDisjoint F3 := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro z hzx hzy
      rcases Finset.mem_biUnion.mp hzx with ⟨_, _, hzx'⟩
      rcases Finset.mem_image.mp hzx' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp hzy with ⟨_, _, hzy'⟩
      rcases Finset.mem_image.mp hzy' with ⟨_, _, hEq⟩
      exact hxy (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
    have hFib3 : ∀ s₃ ∈ S_card 3, (F3 s₃).card = 6 := by
      intro s₃ hs₃
      have hc3 : s₃.card = 3 := (mem_cfilter.mp hs₃).2
      have hDisjInner : (↑(s₃.powersetCard 2) : Set (Finset (Fin K₀.n))).PairwiseDisjoint
          (fun s₂ => (s₂.powersetCard 1).image (fun s₁ => (s₁, (s₂, s₃)))) := by
        intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro z hzx hzy
        rcases Finset.mem_image.mp hzx with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hzy with ⟨_, _, hEq⟩
        exact hxy (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
      dsimp only [F3]
      rw [Finset.card_biUnion hDisjInner]
      have hInnerCard : ∀ s₂ ∈ s₃.powersetCard 2,
          ((s₂.powersetCard 1).image (fun s₁ => (s₁, (s₂, s₃)))).card = 2 := by
        intro s₂ hs₂
        have hc2 : s₂.card = 2 := (Finset.mem_powersetCard.mp hs₂).2
        have hinj : Function.Injective
            (fun s₁ : Finset (Fin K₀.n) => (s₁, (s₂, s₃))) :=
          fun _ _ h => (Prod.mk.inj h).1
        rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard, hc2]
        decide
      rw [Finset.sum_congr rfl hInnerCard, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, hc3]
      decide
    rw [hBi, Finset.card_biUnion hDisjOuter, Finset.sum_congr rfl hFib3,
      Finset.sum_const, smul_eq_mul, mul_comm]

  have hLayer2 : ((A_card 1).card : ℤ) - ((A_card 2).card : ℤ) + ((A_card 3).card : ℤ) =
      ((S_card 1).card : ℤ) - ((S_card 2).card : ℤ) + ((S_card 3).card : ℤ) := by
    rw [hA1_card, hA2_eq_C2, hC2_card, hA3_eq_C3, hC3_card]
    push_cast
    ring

  clear hMemVS1 hOrd hOrd' hf_mem hf_inj hSingleSimp1 hCard3
    hS0_sub_closed hDisjS12 hDisjS12_3 hPartS0 hS0_card hf_maps_S0 hf_surj_S0
    hA1_card hA2_eq_C2 hC2_card hC3_cards hA3_eq_C3 hC3_card C₂_u C₂ C₃_u C₃ f

  
  let rk : Fin K₀.n → ℕ := fun v => arrRank planes (φ v)

  have hPhiReal : ∀ v : Fin K₀.n,
      φ v ∈ arrRealizable planes R_box ∧ ∃ τ₃ ∈ chambers, arrSignLe (φ v) τ₃ :=
    fun v => (hAct_iff (φ v)).mp (hMem_φ v)

  have hFlagSub : ∀ (s : Finset (Fin K₀.n)) (F : ArrSign planes.length × ArrSign planes.length ×
      ArrSign planes.length × ArrSign planes.length),
      s.Nonempty → F ∈ arrFlags planes R_box chambers →
      s.image φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} → s ∈ sdVertFinset K₀ := by
    intro s F hs_ne hF hs_img
    have hF_flag : IsArrFlag4 planes R_box chambers F := (hMemFlags F).mp hF
    have hAct0 : F.1 ∈ arrActiveVerts planes R_box chambers :=
      Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have hAct1 : F.2.1 ∈ arrActiveVerts planes R_box chambers :=
      Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have hAct2 : F.2.2.1 ∈ arrActiveVerts planes R_box chambers :=
      Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have hAct3 : F.2.2.2 ∈ arrActiveVerts planes R_box chambers :=
      Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    rw [← hImg_φ] at hAct0 hAct1 hAct2 hAct3
    obtain ⟨w₀, _, hw₀⟩ := Finset.mem_image.mp hAct0
    obtain ⟨w₁, _, hw₁⟩ := Finset.mem_image.mp hAct1
    obtain ⟨w₂, _, hw₂⟩ := Finset.mem_image.mp hAct2
    obtain ⟨w₃, _, hw₃⟩ := Finset.mem_image.mp hAct3
    have hrk0 : rk w₀ = 0 := by dsimp only [rk]; rw [hw₀]; exact hF_flag.2.2.2.2.1
    have hrk1 : rk w₁ = 1 := by dsimp only [rk]; rw [hw₁]; exact hF_flag.2.2.2.2.2.1
    have hrk2 : rk w₂ = 2 := by dsimp only [rk]; rw [hw₂]; exact hF_flag.2.2.2.2.2.2.1
    have hrk3 : rk w₃ = 3 := by dsimp only [rk]; rw [hw₃]; exact hF_flag.2.2.2.2.2.2.2.1
    have hw01 : w₀ ≠ w₁ := fun h => by have := congrArg rk h; omega
    have hw02 : w₀ ≠ w₂ := fun h => by have := congrArg rk h; omega
    have hw03 : w₀ ≠ w₃ := fun h => by have := congrArg rk h; omega
    have hw12 : w₁ ≠ w₂ := fun h => by have := congrArg rk h; omega
    have hw13 : w₁ ≠ w₃ := fun h => by have := congrArg rk h; omega
    have hw23 : w₂ ≠ w₃ := fun h => by have := congrArg rk h; omega
    let s_F : Finset (Fin K₀.n) := {w₀, w₁, w₂, w₃}
    have hsF_card : s_F.card = 4 := by
      simp [s_F, hw01, hw02, hw03, hw12, hw13, hw23]
    have hsF_img : s_F.image φ = {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
      simp [s_F, hw₀, hw₁, hw₂, hw₃]
    have hsF_mem : s_F ∈ K₀.tets.map tetFinset :=
      (hTet_iff s_F).mpr ⟨hsF_card, F, hF, hsF_img⟩
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := List.mem_map.mp hsF_mem
    have hs_sub : s ⊆ tetFinset t₀ := by
      rw [ht₀_eq]
      intro x hx
      have hφx : φ x ∈ s_F.image φ := by
        rw [hsF_img]
        exact hs_img (Finset.mem_image_of_mem φ hx)
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hφx
      rwa [← hInj_φ hy_eq]
    exact (hMemSd s).mpr ⟨hs_ne, t₀, ht₀, hs_sub⟩

  have hSimpFlag : ∀ s ∈ S₀,
      ∃ F ∈ arrFlags planes R_box chambers, s.image φ ⊆ {F.1, F.2.1, F.2.2.1} := by
    intro s hs
    obtain ⟨hs_sd, hs_V⟩ := mem_cfilter.mp hs
    obtain ⟨_, t₀, ht₀, hs_sub⟩ := (hMemSd s).mp hs_sd
    have ht₀_map : tetFinset t₀ ∈ K₀.tets.map tetFinset := List.mem_map_of_mem ht₀
    obtain ⟨_, F, hF, hTet_img⟩ := (hTet_iff (tetFinset t₀)).mp ht₀_map
    have hF_flag : IsArrFlag4 planes R_box chambers F := (hMemFlags F).mp hF
    refine ⟨F, hF, ?_⟩
    intro τ hτ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hτ
    have hx_in4 : φ x ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes.length)) := by
      rw [← hTet_img]
      exact Finset.mem_image_of_mem φ (hs_sub hx)
    have hrk_le2 : arrRank planes (φ x) ≤ 2 := hVS0_rk x (hs_V hx)
    have hrk_F3 : arrRank planes F.2.2.2 = 3 := hF_flag.2.2.2.2.2.2.2.1
    have hne3 : φ x ≠ F.2.2.2 := fun hEq => by rw [hEq] at hrk_le2; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in4 ⊢
    rcases hx_in4 with h0 | h1 | h2 | h3
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · exact absurd h3 hne3

  have hDisjM01 : Disjoint M₀ M₁ := by
    rw [Finset.disjoint_left]; intro v h0 h1
    have hc0 := ((hMemM 0 v).mp h0).2
    have hc1 := ((hMemM 1 v).mp h1).2
    omega
  have hDisjM01_2 : Disjoint (M₀ ∪ M₁) M₂ := by
    rw [Finset.disjoint_left]; intro v h01 h2
    have hc2 := ((hMemM 2 v).mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have hc0 := ((hMemM 0 v).mp h0).2; omega
    · have hc1 := ((hMemM 1 v).mp h1).2; omega
  have hPartVS0 : V_S₀ = (M₀ ∪ M₁) ∪ M₂ := by
    ext v
    simp only [M₀, M₁, M₂, mem_cfilter, Finset.mem_union]
    constructor
    · intro hv
      have hrk : arrRank planes (φ v) ≤ 2 := hVS0_rk v hv
      have hcases : arrRank planes (φ v) = 0 ∨ arrRank planes (φ v) = 1 ∨
          arrRank planes (φ v) = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hv, h0⟩)
      · exact Or.inl (Or.inr ⟨hv, h1⟩)
      · exact Or.inr ⟨hv, h2⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv

  have hS1_card : (S_card 1).card = M₀.card + M₁.card + M₂.card := by
    have hbij : V_S₀.card = (S_card 1).card := by
      refine Finset.card_bij (fun v _ => ({v} : Finset (Fin K₀.n))) ?_ ?_ ?_
      · intro v hv
        obtain ⟨t₀, ht₀, hvt⟩ := hVert_tet v
        exact mem_cfilter.mpr ⟨mem_cfilter.mpr ⟨(hMemSd {v}).mpr
          ⟨Finset.singleton_nonempty v, t₀, ht₀,
            Finset.singleton_subset_iff.mpr hvt⟩, Finset.singleton_subset_iff.mpr hv⟩,
          Finset.card_singleton v⟩
      · intro v₁ _ v₂ _ hEq; exact Finset.singleton_injective hEq
      · intro s hs
        obtain ⟨hs_S0, hs_c1⟩ := mem_cfilter.mp hs
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs_c1
        exact ⟨v, Finset.singleton_subset_iff.mp (mem_cfilter.mp hs_S0).2, rfl⟩
    rw [← hbij, hPartVS0, Finset.card_union_of_disjoint hDisjM01_2,
      Finset.card_union_of_disjoint hDisjM01]

  let E_all := cfilter (V_S₀ ×ˢ V_S₀) (fun p => arrSignLt (φ p.1) (φ p.2))
  let E₀₁ := cfilter (M₀ ×ˢ M₁) (fun p => arrSignLe (φ p.1) (φ p.2))
  let E₀₂ := cfilter (M₀ ×ˢ M₂) (fun p => arrSignLe (φ p.1) (φ p.2))
  let E₁₂ := cfilter (M₁ ×ˢ M₂) (fun p => arrSignLe (φ p.1) (φ p.2))

  have hDisjE01_02 : Disjoint E₀₁ E₀₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hr1 := ((hMemM 1 p.2).mp (Finset.mem_product.mp (mem_cfilter.mp h1).1).2).2
    have hr2 := ((hMemM 2 p.2).mp (Finset.mem_product.mp (mem_cfilter.mp h2).1).2).2
    omega
  have hDisjE0102_12 : Disjoint (E₀₁ ∪ E₀₂) E₁₂ := by
    rw [Finset.disjoint_left]; intro p h12 h3
    have hr3 := ((hMemM 1 p.1).mp (Finset.mem_product.mp (mem_cfilter.mp h3).1).1).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have hr1 := ((hMemM 0 p.1).mp (Finset.mem_product.mp (mem_cfilter.mp h1).1).1).2; omega
    · have hr2 := ((hMemM 0 p.1).mp (Finset.mem_product.mp (mem_cfilter.mp h2).1).1).2; omega

  have hPartE : E_all = (E₀₁ ∪ E₀₂) ∪ E₁₂ := by
    ext p
    rcases p with ⟨a, b⟩
    simp only [E_all, E₀₁, E₀₂, E₁₂, Finset.mem_union, mem_cfilter, Finset.mem_product,
      M₀, M₁, M₂]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt⟩
      have hrk_lt : arrRank planes (φ a) < arrRank planes (φ b) :=
        hLt_rk (φ a) (hPhiReal a).1 (φ b) (hPhiReal b).1 hlt
      have hrk_b : arrRank planes (φ b) ≤ 2 := hVS0_rk b hb
      have hcases : (arrRank planes (φ a) = 0 ∧ arrRank planes (φ b) = 1) ∨
          (arrRank planes (φ a) = 0 ∧ arrRank planes (φ b) = 2) ∨
          (arrRank planes (φ a) = 1 ∧ arrRank planes (φ b) = 2) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨⟨⟨ha, h0⟩, ⟨hb, h1⟩⟩, hlt.1⟩)
      · exact Or.inl (Or.inr ⟨⟨⟨ha, h0⟩, ⟨hb, h2⟩⟩, hlt.1⟩)
      · exact Or.inr ⟨⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩, hlt.1⟩
    · rintro ((⟨⟨⟨ha, h0⟩, ⟨hb, h1⟩⟩, hle⟩ | ⟨⟨⟨ha, h0⟩, ⟨hb, h2⟩⟩, hle⟩) |
        ⟨⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩, hle⟩)
      · exact ⟨⟨ha, hb⟩, hle, fun hEq => by rw [hEq] at h0; omega⟩
      · exact ⟨⟨ha, hb⟩, hle, fun hEq => by rw [hEq] at h0; omega⟩
      · exact ⟨⟨ha, hb⟩, hle, fun hEq => by rw [hEq] at h1; omega⟩

  have hS2_card : (S_card 2).card = E₀₁.card + E₀₂.card + E₁₂.card := by
    have hbij : E_all.card = (S_card 2).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin K₀.n))) ?_ ?_ ?_
      · intro p hp
        have hp' : p ∈ (E₀₁ ∪ E₀₂) ∪ E₁₂ := hPartE ▸ hp
        obtain ⟨hp_prod, hp_lt⟩ := mem_cfilter.mp hp
        obtain ⟨ha_V, hb_V⟩ := Finset.mem_product.mp hp_prod
        have hab : p.1 ≠ p.2 := fun hEq => hp_lt.2 (congrArg φ hEq)
        have hSubV : ({p.1, p.2} : Finset (Fin K₀.n)) ⊆ V_S₀ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        obtain ⟨hReal_a, _⟩ := hPhiReal p.1
        obtain ⟨hReal_b, τ₃, hτ₃_cham, hLe_b3⟩ := hPhiReal p.2
        obtain ⟨hReal_3, hrk_3⟩ := hCham_rk3 τ₃ hτ₃_cham
        have hMemSd2 : ({p.1, p.2} : Finset (Fin K₀.n)) ∈ sdVertFinset K₀ := by
          rcases Finset.mem_union.mp hp' with h0102 | h12
          · rcases Finset.mem_union.mp h0102 with h01 | h02
            · obtain ⟨hp_m, hLe_ab⟩ := mem_cfilter.mp h01
              obtain ⟨ha_m, hb_m⟩ := Finset.mem_product.mp hp_m
              have hrk_a : arrRank planes (φ p.1) = 0 := ((hMemM 0 p.1).mp ha_m).2
              have hrk_b : arrRank planes (φ p.2) = 1 := ((hMemM 1 p.2).mp hb_m).2
              have hLt_b3 : arrSignLt (φ p.2) τ₃ :=
                ⟨hLe_b3, fun hEq => by rw [hEq] at hrk_b; omega⟩
              obtain ⟨τ₂, hReal_2, hLe_b2, hLt_23, hrk_2_succ⟩ :=
                hInterp (φ p.2) hReal_b τ₃ hReal_3 hLt_b3 (by omega)
              let F := (φ p.1, φ p.2, τ₂, τ₃)
              have hF : F ∈ arrFlags planes R_box chambers :=
                (hMemFlags F).mpr ⟨hReal_a, hReal_b, hReal_2, hτ₃_cham,
                  hrk_a, hrk_b, by dsimp only [F]; omega, hrk_3, hLe_ab, hLe_b2, hLt_23.1⟩
              refine hFlagSub {p.1, p.2} F (Finset.insert_nonempty _ _) hF ?_
              intro τ hτ; simp only [F, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton] at hτ ⊢
              rcases hτ with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · obtain ⟨hp_m, hLe_ab⟩ := mem_cfilter.mp h02
              obtain ⟨ha_m, hb_m⟩ := Finset.mem_product.mp hp_m
              have hrk_a : arrRank planes (φ p.1) = 0 := ((hMemM 0 p.1).mp ha_m).2
              have hrk_b : arrRank planes (φ p.2) = 2 := ((hMemM 2 p.2).mp hb_m).2
              obtain ⟨τ₁, hReal_1, hLe_a1, hLt_1b, hrk_1_succ⟩ :=
                hInterp (φ p.1) hReal_a (φ p.2) hReal_b hp_lt (by omega)
              let F := (φ p.1, τ₁, φ p.2, τ₃)
              have hF : F ∈ arrFlags planes R_box chambers :=
                (hMemFlags F).mpr ⟨hReal_a, hReal_1, hReal_b, hτ₃_cham,
                  hrk_a, by dsimp only [F]; omega, hrk_b, hrk_3, hLe_a1, hLt_1b.1, hLe_b3⟩
              refine hFlagSub {p.1, p.2} F (Finset.insert_nonempty _ _) hF ?_
              intro τ hτ; simp only [F, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton] at hτ ⊢
              rcases hτ with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
          · obtain ⟨hp_m, hLe_ab⟩ := mem_cfilter.mp h12
            obtain ⟨ha_m, hb_m⟩ := Finset.mem_product.mp hp_m
            have hrk_a : arrRank planes (φ p.1) = 1 := ((hMemM 1 p.1).mp ha_m).2
            have hrk_b : arrRank planes (φ p.2) = 2 := ((hMemM 2 p.2).mp hb_m).2
            obtain ⟨τ₀, hτ₀_mem⟩ := hVerts0_ne (φ p.1) hReal_a
            obtain ⟨hReal_0, hrk_0, hLe_0a⟩ := (hMemVerts0 (φ p.1) τ₀).mp hτ₀_mem
            let F := (τ₀, φ p.1, φ p.2, τ₃)
            have hF : F ∈ arrFlags planes R_box chambers :=
              (hMemFlags F).mpr ⟨hReal_0, hReal_a, hReal_b, hτ₃_cham,
                hrk_0, hrk_a, hrk_b, hrk_3, hLe_0a, hLe_ab, hLe_b3⟩
            refine hFlagSub {p.1, p.2} F (Finset.insert_nonempty _ _) hF ?_
            intro τ hτ; simp only [F, Finset.image_insert, Finset.image_singleton,
              Finset.mem_insert, Finset.mem_singleton] at hτ ⊢
            rcases hτ with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
        exact mem_cfilter.mpr ⟨mem_cfilter.mpr ⟨hMemSd2, hSubV⟩, Finset.card_pair hab⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hlt1 : rk p₁.1 < rk p₁.2 :=
          hLt_rk _ (hPhiReal p₁.1).1 _ (hPhiReal p₁.2).1 (mem_cfilter.mp hp₁).2
        have hlt2 : rk p₂.1 < rk p₂.2 :=
          hLt_rk _ (hPhiReal p₂.1).1 _ (hPhiReal p₂.2).1 (mem_cfilter.mp hp₂).2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin K₀.n)) := by rw [← hEq]; simp
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin K₀.n)) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with he1 | he1 <;> rcases hm2 with he2 | he2
        · exfalso; rw [he1, he2] at hlt1; omega
        · exact Prod.ext he1 he2
        · exfalso; rw [he1, he2] at hlt1; omega
        · exfalso; rw [he1, he2] at hlt1; omega
      · intro s hs
        obtain ⟨hs_S0, hs_c2⟩ := mem_cfilter.mp hs
        obtain ⟨F, hF, hs_img⟩ := hSimpFlag s hs_S0
        have hF_flag : IsArrFlag4 planes R_box chambers F := (hMemFlags F).mp hF
        have hLe_01 : arrSignLe F.1 F.2.1 := hF_flag.2.2.2.2.2.2.2.2.1
        have hLe_12 : arrSignLe F.2.1 F.2.2.1 := hF_flag.2.2.2.2.2.2.2.2.2.1
        have hLe_02 : arrSignLe F.1 F.2.2.1 := hLe_trans F.1 F.2.1 F.2.2.1 hLe_01 hLe_12
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs_c2
        have hs_V : ({x, y} : Finset (Fin K₀.n)) ⊆ V_S₀ := (mem_cfilter.mp hs_S0).2
        have hxV : x ∈ V_S₀ := hs_V (by simp)
        have hyV : y ∈ V_S₀ := hs_V (by simp)
        have hx_in : φ x ∈ ({F.1, F.2.1, F.2.2.1} : Finset (ArrSign planes.length)) :=
          hs_img (Finset.mem_image_of_mem φ (by simp))
        have hy_in : φ y ∈ ({F.1, F.2.1, F.2.2.1} : Finset (ArrSign planes.length)) :=
          hs_img (Finset.mem_image_of_mem φ (by simp))
        have hφxy : φ x ≠ φ y := fun h => hxy (hInj_φ h)
        have hComp : arrSignLe (φ x) (φ y) ∨ arrSignLe (φ y) (φ x) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
          rcases hx_in with hx0 | hx1 | hx2 <;> rcases hy_in with hy0 | hy1 | hy2
          · exfalso; exact hφxy (hx0.trans hy0.symm)
          · left; rw [hx0, hy1]; exact hLe_01
          · left; rw [hx0, hy2]; exact hLe_02
          · right; rw [hy0, hx1]; exact hLe_01
          · exfalso; exact hφxy (hx1.trans hy1.symm)
          · left; rw [hx1, hy2]; exact hLe_12
          · right; rw [hy0, hx2]; exact hLe_02
          · right; rw [hy1, hx2]; exact hLe_12
          · exfalso; exact hφxy (hx2.trans hy2.symm)
        rcases hComp with hle | hle
        · exact ⟨(x, y), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hxV, hyV⟩, hle, hφxy⟩, rfl⟩
        · exact ⟨(y, x), mem_cfilter.mpr ⟨Finset.mem_product.mpr ⟨hyV, hxV⟩,
            hle, hφxy.symm⟩, Finset.pair_comm y x⟩
    rw [← hbij, hPartE, Finset.card_union_of_disjoint hDisjE0102_12,
      Finset.card_union_of_disjoint hDisjE01_02]

  let T₀₁₂ := cfilter (M₀ ×ˢ (M₁ ×ˢ M₂))
    (fun q => arrSignLe (φ q.1) (φ q.2.1) ∧ arrSignLe (φ q.2.1) (φ q.2.2))

  have hS3_card : (S_card 3).card = T₀₁₂.card := by
    symm
    refine Finset.card_bij (fun q _ => ({q.1, q.2.1, q.2.2} : Finset (Fin K₀.n))) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq_prod, hLe_01, hLe_12⟩ := mem_cfilter.mp hq
      obtain ⟨hv₀, hq12⟩ := Finset.mem_product.mp hq_prod
      obtain ⟨hv₁, hv₂⟩ := Finset.mem_product.mp hq12
      obtain ⟨hv₀_V, hrk0⟩ := (hMemM 0 q.1).mp hv₀
      obtain ⟨hv₁_V, hrk1⟩ := (hMemM 1 q.2.1).mp hv₁
      obtain ⟨hv₂_V, hrk2⟩ := (hMemM 2 q.2.2).mp hv₂
      obtain ⟨hReal_0, _⟩ := hPhiReal q.1
      obtain ⟨hReal_1, _⟩ := hPhiReal q.2.1
      obtain ⟨hReal_2, τ₃, hτ₃_cham, hLe_23⟩ := hPhiReal q.2.2
      obtain ⟨_, hrk3⟩ := hCham_rk3 τ₃ hτ₃_cham
      let F := (φ q.1, φ q.2.1, φ q.2.2, τ₃)
      have hF : F ∈ arrFlags planes R_box chambers :=
        (hMemFlags F).mpr ⟨hReal_0, hReal_1, hReal_2, hτ₃_cham,
          hrk0, hrk1, hrk2, hrk3, hLe_01, hLe_12, hLe_23⟩
      have hMemSd3 : ({q.1, q.2.1, q.2.2} : Finset (Fin K₀.n)) ∈ sdVertFinset K₀ := by
        refine hFlagSub {q.1, q.2.1, q.2.2} F (Finset.insert_nonempty _ _) hF ?_
        intro τ hτ; simp only [F, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton] at hτ ⊢
        rcases hτ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      have hSubV : ({q.1, q.2.1, q.2.2} : Finset (Fin K₀.n)) ⊆ V_S₀ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hne01 : q.1 ≠ q.2.1 := fun h => by rw [h] at hrk0; omega
      have hne02 : q.1 ≠ q.2.2 := fun h => by rw [h] at hrk0; omega
      have hne12 : q.2.1 ≠ q.2.2 := fun h => by rw [h] at hrk1; omega
      have hc3 : ({q.1, q.2.1, q.2.2} : Finset (Fin K₀.n)).card = 3 := by
        simp [hne01, hne02, hne12]
      exact mem_cfilter.mpr ⟨mem_cfilter.mpr ⟨hMemSd3, hSubV⟩, hc3⟩
    · intro q₁ hq₁ q₂ hq₂ hEq
      obtain ⟨hp1, _⟩ := mem_cfilter.mp hq₁
      obtain ⟨hm1_0, hm1_12⟩ := Finset.mem_product.mp hp1
      obtain ⟨hm1_1, hm1_2⟩ := Finset.mem_product.mp hm1_12
      obtain ⟨hp2, _⟩ := mem_cfilter.mp hq₂
      obtain ⟨hm2_0, hm2_12⟩ := Finset.mem_product.mp hp2
      obtain ⟨hm2_1, hm2_2⟩ := Finset.mem_product.mp hm2_12
      have hr1_0 : rk q₁.1 = 0 := ((hMemM 0 q₁.1).mp hm1_0).2
      have hr1_1 : rk q₁.2.1 = 1 := ((hMemM 1 q₁.2.1).mp hm1_1).2
      have hr1_2 : rk q₁.2.2 = 2 := ((hMemM 2 q₁.2.2).mp hm1_2).2
      have hr2_0 : rk q₂.1 = 0 := ((hMemM 0 q₂.1).mp hm2_0).2
      have hr2_1 : rk q₂.2.1 = 1 := ((hMemM 1 q₂.2.1).mp hm2_1).2
      have hr2_2 : rk q₂.2.2 = 2 := ((hMemM 2 q₂.2.2).mp hm2_2).2
      have hin0 : q₁.1 ∈ ({q₂.1, q₂.2.1, q₂.2.2} : Finset (Fin K₀.n)) := by rw [← hEq]; simp
      have hin1 : q₁.2.1 ∈ ({q₂.1, q₂.2.1, q₂.2.2} : Finset (Fin K₀.n)) := by rw [← hEq]; simp
      have hin2 : q₁.2.2 ∈ ({q₂.1, q₂.2.1, q₂.2.2} : Finset (Fin K₀.n)) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin0 hin1 hin2
      have he0 : q₁.1 = q₂.1 := by
        rcases hin0 with h | h | h
        · exact h
        · exfalso; rw [h] at hr1_0; omega
        · exfalso; rw [h] at hr1_0; omega
      have he1 : q₁.2.1 = q₂.2.1 := by
        rcases hin1 with h | h | h
        · exfalso; rw [h] at hr1_1; omega
        · exact h
        · exfalso; rw [h] at hr1_1; omega
      have he2 : q₁.2.2 = q₂.2.2 := by
        rcases hin2 with h | h | h
        · exfalso; rw [h] at hr1_2; omega
        · exfalso; rw [h] at hr1_2; omega
        · exact h
      exact Prod.ext he0 (Prod.ext he1 he2)
    · intro s hs
      obtain ⟨hs_S0, hs_c3⟩ := mem_cfilter.mp hs
      have hs_V : s ⊆ V_S₀ := (mem_cfilter.mp hs_S0).2
      obtain ⟨F, hF, hs_img_sub⟩ := hSimpFlag s hs_S0
      have hF_flag : IsArrFlag4 planes R_box chambers F := (hMemFlags F).mp hF
      have himg_card : (s.image φ).card = 3 := by
        rw [Finset.card_image_of_injective _ hInj_φ, hs_c3]
      have h3_le : ({F.1, F.2.1, F.2.2.1} : Finset (ArrSign planes.length)).card ≤ 3 := by
        calc ({F.1, F.2.1, F.2.2.1} : Finset _).card
            ≤ ({F.2.1, F.2.2.1} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({F.2.2.1} : Finset _).card + 1) + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by rw [Finset.card_singleton]
      have himg_eq : s.image φ = {F.1, F.2.1, F.2.2.1} :=
        Finset.eq_of_subset_of_card_le hs_img_sub (by omega)
      have hm0 : F.1 ∈ s.image φ := by rw [himg_eq]; simp
      have hm1 : F.2.1 ∈ s.image φ := by rw [himg_eq]; simp
      have hm2 : F.2.2.1 ∈ s.image φ := by rw [himg_eq]; simp
      obtain ⟨v₀, hv₀_s, hv₀_eq⟩ := Finset.mem_image.mp hm0
      obtain ⟨v₁, hv₁_s, hv₁_eq⟩ := Finset.mem_image.mp hm1
      obtain ⟨v₂, hv₂_s, hv₂_eq⟩ := Finset.mem_image.mp hm2
      have hrk0 : rk v₀ = 0 := by dsimp only [rk]; rw [hv₀_eq]; exact hF_flag.2.2.2.2.1
      have hrk1 : rk v₁ = 1 := by dsimp only [rk]; rw [hv₁_eq]; exact hF_flag.2.2.2.2.2.1
      have hrk2 : rk v₂ = 2 := by dsimp only [rk]; rw [hv₂_eq]; exact hF_flag.2.2.2.2.2.2.1
      have hne01 : v₀ ≠ v₁ := fun h => by have := congrArg rk h; omega
      have hne02 : v₀ ≠ v₂ := fun h => by have := congrArg rk h; omega
      have hne12 : v₁ ≠ v₂ := fun h => by have := congrArg rk h; omega
      have hsub_s : ({v₀, v₁, v₂} : Finset (Fin K₀.n)) ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hc_sub : ({v₀, v₁, v₂} : Finset (Fin K₀.n)).card = 3 := by
        simp [hne01, hne02, hne12]
      have hs_eq : ({v₀, v₁, v₂} : Finset (Fin K₀.n)) = s :=
        Finset.eq_of_subset_of_card_le hsub_s (by omega)
      have hLe01 : arrSignLe (φ v₀) (φ v₁) := by
        rw [hv₀_eq, hv₁_eq]; exact hF_flag.2.2.2.2.2.2.2.2.1
      have hLe12 : arrSignLe (φ v₁) (φ v₂) := by
        rw [hv₁_eq, hv₂_eq]; exact hF_flag.2.2.2.2.2.2.2.2.2.1
      exact ⟨(v₀, (v₁, v₂)), mem_cfilter.mpr ⟨Finset.mem_product.mpr
        ⟨(hMemM 0 v₀).mpr ⟨hs_V hv₀_s, hrk0⟩, Finset.mem_product.mpr
          ⟨(hMemM 1 v₁).mpr ⟨hs_V hv₁_s, hrk1⟩,
            (hMemM 2 v₂).mpr ⟨hs_V hv₂_s, hrk2⟩⟩⟩, hLe01, hLe12⟩, hs_eq⟩

  
  have hFib0_card : ∀ v₁ ∈ M₁, (cfilter M₀ (fun v₀ => arrSignLe (φ v₀) (φ v₁))).card = 2 := by
    intro v₁ hv₁
    obtain ⟨hv₁_V, hrk1⟩ := (hMemM 1 v₁).mp hv₁
    obtain ⟨hReal_1, τ₃, hτ₃_cham, hLe_13⟩ := hPhiReal v₁
    have hbij : (cfilter M₀ (fun v₀ => arrSignLe (φ v₀) (φ v₁))).card =
        (arrVerts0 planes R_box (φ v₁)).card := by
      refine Finset.card_bij (fun v₀ _ => φ v₀) ?_ ?_ ?_
      · intro v₀ hv₀
        obtain ⟨hv₀_M0, hLe_01⟩ := mem_cfilter.mp hv₀
        have hrk0 : arrRank planes (φ v₀) = 0 := ((hMemM 0 v₀).mp hv₀_M0).2
        exact (hMemVerts0 (φ v₁) (φ v₀)).mpr ⟨(hPhiReal v₀).1, hrk0, hLe_01⟩
      · intro a _ b _ hEq; exact hInj_φ hEq
      · intro ν₀ hν₀
        obtain ⟨hReal_0, hrk0, hLe_01⟩ := (hMemVerts0 (φ v₁) ν₀).mp hν₀
        have hAct0 : ν₀ ∈ arrActiveVerts planes R_box chambers :=
          (hAct_iff ν₀).mpr ⟨hReal_0, τ₃, hτ₃_cham, hLe_trans ν₀ (φ v₁) τ₃ hLe_01 hLe_13⟩
        rw [← hImg_φ] at hAct0
        obtain ⟨v₀, _, hv₀_eq⟩ := Finset.mem_image.mp hAct0
        have hLe_v : arrSignLe (φ v₀) (φ v₁) := by rwa [hv₀_eq]
        have hv₀_V : v₀ ∈ V_S₀ := hVS0_down v₁ hv₁_V v₀ hLe_v
        have hv₀_M0 : v₀ ∈ M₀ := (hMemM 0 v₀).mpr ⟨hv₀_V, by rw [hv₀_eq]; exact hrk0⟩
        exact ⟨v₀, mem_cfilter.mpr ⟨hv₀_M0, hLe_v⟩, hv₀_eq⟩
    rw [hbij, hD01 (φ v₁) hReal_1 hrk1]

  have hE01_card : E₀₁.card = 2 * M₁.card := by
    have hBi : E₀₁ = M₁.biUnion (fun v₁ =>
        (cfilter M₀ (fun v₀ => arrSignLe (φ v₀) (φ v₁))).image (fun v₀ => (v₀, v₁))) := by
      ext p
      rcases p with ⟨v₀, v₁⟩
      simp only [E₀₁, mem_cfilter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hv₀, hv₁⟩, hle⟩
        exact ⟨v₁, hv₁, v₀, ⟨hv₀, hle⟩, rfl⟩
      · rintro ⟨v₁', hv₁', v₀', ⟨hv₀', hle⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨⟨hv₀', hv₁'⟩, hle⟩
    have hDisj : (↑M₁ : Set (Fin K₀.n)).PairwiseDisjoint (fun v₁ =>
        (cfilter M₀ (fun v₀ => arrSignLe (φ v₀) (φ v₁))).image (fun v₀ => (v₀, v₁))) := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro z hzx hzy
      rcases Finset.mem_image.mp hzx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hzy with ⟨_, _, hEq⟩
      exact hxy (Prod.mk.inj hEq).2.symm
    have hImg : ∀ v₁ ∈ M₁,
        ((cfilter M₀ (fun v₀ => arrSignLe (φ v₀) (φ v₁))).image (fun v₀ => (v₀, v₁))).card = 2 := by
      intro v₁ hv₁
      have hinj : Function.Injective (fun v₀ : Fin K₀.n => (v₀, v₁)) :=
        fun _ _ h => (Prod.mk.inj h).1
      rw [Finset.card_image_of_injective _ hinj, hFib0_card v₁ hv₁]
    rw [hBi, Finset.card_biUnion hDisj, Finset.sum_congr rfl hImg,
      Finset.sum_const, smul_eq_mul, mul_comm]

  have hT_eq_2E12 : T₀₁₂.card = 2 * E₁₂.card := by
    have hBi : T₀₁₂ = E₁₂.biUnion (fun p =>
        (cfilter M₀ (fun v₀ => arrSignLe (φ v₀) (φ p.1))).image (fun v₀ => (v₀, p))) := by
      ext q
      rcases q with ⟨v₀, ⟨v₁, v₂⟩⟩
      simp only [T₀₁₂, E₁₂, mem_cfilter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hv₀, hv₁, hv₂⟩, hle01, hle12⟩
        exact ⟨(v₁, v₂), ⟨⟨hv₁, hv₂⟩, hle12⟩, v₀, ⟨hv₀, hle01⟩, rfl⟩
      · rintro ⟨⟨v₁', v₂'⟩, ⟨⟨hv₁', hv₂'⟩, hle12⟩, v₀', ⟨hv₀', hle01⟩, hEq⟩
        obtain ⟨rfl, hEq12⟩ := Prod.mk.inj hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq12
        exact ⟨⟨hv₀', hv₁', hv₂'⟩, hle01, hle12⟩
    have hDisj : (↑E₁₂ : Set (Fin K₀.n × Fin K₀.n)).PairwiseDisjoint (fun p =>
        (cfilter M₀ (fun v₀ => arrSignLe (φ v₀) (φ p.1))).image (fun v₀ => (v₀, p))) := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro z hzx hzy
      rcases Finset.mem_image.mp hzx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hzy with ⟨_, _, hEq⟩
      exact hxy (Prod.mk.inj hEq).2.symm
    have hImg : ∀ p ∈ E₁₂,
        ((cfilter M₀ (fun v₀ => arrSignLe (φ v₀) (φ p.1))).image (fun v₀ => (v₀, p))).card = 2 := by
      intro p hp
      have hv₁ : p.1 ∈ M₁ := (Finset.mem_product.mp (mem_cfilter.mp hp).1).1
      have hinj : Function.Injective (fun v₀ : Fin K₀.n => (v₀, p)) :=
        fun _ _ h => (Prod.mk.inj h).1
      rw [Finset.card_image_of_injective _ hinj, hFib0_card p.1 hv₁]
    rw [hBi, Finset.card_biUnion hDisj, Finset.sum_congr rfl hImg,
      Finset.sum_const, smul_eq_mul, mul_comm]

  have hFib1_card : ∀ p ∈ E₀₂,
      (cfilter M₁ (fun v₁ => arrSignLe (φ p.1) (φ v₁) ∧ arrSignLe (φ v₁) (φ p.2))).card = 2 := by
    intro p hp
    obtain ⟨hp_prod, hLe_02⟩ := mem_cfilter.mp hp
    obtain ⟨hv₀, hv₂⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨_, hrk0⟩ := (hMemM 0 p.1).mp hv₀
    obtain ⟨hv₂_V, hrk2⟩ := (hMemM 2 p.2).mp hv₂
    obtain ⟨hReal_0, _⟩ := hPhiReal p.1
    obtain ⟨hReal_2, τ₃, hτ₃_cham, hLe_23⟩ := hPhiReal p.2
    let D₁ := cfilter (arrRealizable planes R_box) (fun τ₁ : ArrSign planes.length =>
      arrRank planes τ₁ = 1 ∧ arrSignLe (φ p.1) τ₁ ∧ arrSignLe τ₁ (φ p.2))
    have hbij : (cfilter M₁ (fun v₁ => arrSignLe (φ p.1) (φ v₁) ∧
        arrSignLe (φ v₁) (φ p.2))).card = D₁.card := by
      refine Finset.card_bij (fun v₁ _ => φ v₁) ?_ ?_ ?_
      · intro v₁ hv₁
        obtain ⟨hv₁_M1, hLe_01, hLe_12⟩ := mem_cfilter.mp hv₁
        have hrk1 : arrRank planes (φ v₁) = 1 := ((hMemM 1 v₁).mp hv₁_M1).2
        exact mem_cfilter.mpr ⟨(hPhiReal v₁).1, hrk1, hLe_01, hLe_12⟩
      · intro a _ b _ hEq; exact hInj_φ hEq
      · intro τ₁ hτ₁
        obtain ⟨hReal_1, hrk1, hLe_01, hLe_12⟩ := mem_cfilter.mp hτ₁
        have hAct1 : τ₁ ∈ arrActiveVerts planes R_box chambers :=
          (hAct_iff τ₁).mpr ⟨hReal_1, τ₃, hτ₃_cham, hLe_trans τ₁ (φ p.2) τ₃ hLe_12 hLe_23⟩
        rw [← hImg_φ] at hAct1
        obtain ⟨v₁, _, hv₁_eq⟩ := Finset.mem_image.mp hAct1
        have hLe_01' : arrSignLe (φ p.1) (φ v₁) := by rwa [hv₁_eq]
        have hLe_12' : arrSignLe (φ v₁) (φ p.2) := by rwa [hv₁_eq]
        have hv₁_V : v₁ ∈ V_S₀ := hVS0_down p.2 hv₂_V v₁ hLe_12'
        have hv₁_M1 : v₁ ∈ M₁ := (hMemM 1 v₁).mpr ⟨hv₁_V, by rw [hv₁_eq]; exact hrk1⟩
        exact ⟨v₁, mem_cfilter.mpr ⟨hv₁_M1, hLe_01', hLe_12'⟩, hv₁_eq⟩
    rw [hbij, hD02 (φ p.1) hReal_0 (φ p.2) hReal_2 hrk0 hrk2 hLe_02]

  have hT_eq_2E02 : T₀₁₂.card = 2 * E₀₂.card := by
    have hBi : T₀₁₂ = E₀₂.biUnion (fun p =>
        (cfilter M₁ (fun v₁ => arrSignLe (φ p.1) (φ v₁) ∧ arrSignLe (φ v₁) (φ p.2))).image
          (fun v₁ => (p.1, (v₁, p.2)))) := by
      ext q
      rcases q with ⟨v₀, ⟨v₁, v₂⟩⟩
      simp only [T₀₁₂, E₀₂, mem_cfilter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hv₀, hv₁, hv₂⟩, hle01, hle12⟩
        exact ⟨(v₀, v₂), ⟨⟨hv₀, hv₂⟩, hLe_trans (φ v₀) (φ v₁) (φ v₂) hle01 hle12⟩,
          v₁, ⟨hv₁, hle01, hle12⟩, rfl⟩
      · rintro ⟨⟨v₀', v₂'⟩, ⟨⟨hv₀', hv₂'⟩, _⟩, v₁', ⟨hv₁', hle01, hle12⟩, hEq⟩
        obtain ⟨rfl, hEq12⟩ := Prod.mk.inj hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq12
        exact ⟨⟨hv₀', hv₁', hv₂'⟩, hle01, hle12⟩
    have hDisj : (↑E₀₂ : Set (Fin K₀.n × Fin K₀.n)).PairwiseDisjoint (fun p =>
        (cfilter M₁ (fun v₁ => arrSignLe (φ p.1) (φ v₁) ∧ arrSignLe (φ v₁) (φ p.2))).image
          (fun v₁ => (p.1, (v₁, p.2)))) := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro z hzx hzy
      rcases Finset.mem_image.mp hzx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hzy with ⟨_, _, hEq⟩
      obtain ⟨he1, he23⟩ := Prod.mk.inj hEq
      obtain ⟨_, he2⟩ := Prod.mk.inj he23
      exact hxy (Prod.ext he1.symm he2.symm)
    have hImg : ∀ p ∈ E₀₂,
        ((cfilter M₁ (fun v₁ => arrSignLe (φ p.1) (φ v₁) ∧ arrSignLe (φ v₁) (φ p.2))).image
          (fun v₁ => (p.1, (v₁, p.2)))).card = 2 := by
      intro p hp
      have hinj : Function.Injective (fun v₁ : Fin K₀.n => (p.1, (v₁, p.2))) :=
        fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
      rw [Finset.card_image_of_injective _ hinj, hFib1_card p hp]
    rw [hBi, Finset.card_biUnion hDisj, Finset.sum_congr rfl hImg,
      Finset.sum_const, smul_eq_mul, mul_comm]

  have hLayer3 : ((S_card 1).card : ℤ) - ((S_card 2).card : ℤ) + ((S_card 3).card : ℤ) =
      (M₀.card : ℤ) - (M₁.card : ℤ) + (M₂.card : ℤ) := by
    rw [hS1_card, hS2_card, hS3_card]
    omega

  change ((Mix 2).card : ℤ) - ((Mix 3).card : ℤ) + (L_tets.length : ℤ) =
    (M₀.card : ℤ) - (M₁.card : ℤ) + (M₂.card : ℤ)
  rw [hMix3_eq]
  exact (hLayer1.trans hLayer2).trans hLayer3

