import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_kst_orig_vert_links_fc1 : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      IsFC1CombMan3 M →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      let M_cut := kstCutMan M u c
      let π_cut := kstIotaCarr M u c
      (M_cut.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ M_cut.tets, (zhTetFinset t').card = 4) →
      (∀ z : Fin M_cut.n, ∃ t' ∈ M_cut.tets, z ∈ zhTetFinset t') →
      (∀ f : Finset (Fin M_cut.n), f.card = 3 → (∃ t' ∈ M_cut.tets, f ⊆ zhTetFinset t') →
        (M_cut.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (M_cut.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) →
      (∀ t' ∈ M_cut.tets, ∃ t ∈ M.tets,
        π_cut '' zhSimplexCarrier M_cut.n (zhTetFinset t') ⊆
          zhSimplexCarrier M.n (zhTetFinset t)) →
      Set.InjOn π_cut M_cut.carrier →
      π_cut '' M_cut.bdryCarrier =
        {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} →
      (∀ z : Fin M_cut.n, kstIsCut M u c z = false →
        ∀ b : Fin M.n, π_cut (Pi.single z 1) = Pi.single b 1 →
          ((∃ f : Finset (Fin M_cut.n), M_cut.isBdryFace f ∧ z ∈ f) ↔
           (∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ b ∈ f_M))) →
      ∀ z : Fin M_cut.n, kstIsCut M u c z = false →
        let lkTris := (M_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {z})
        ((∀ f : Finset (Fin M_cut.n), M_cut.isBdryFace f → z ∉ f) →
          IsClosedCombSurf2 M_cut.n lkTris ∧
          IsSimpleGraphConn (surf2Verts M_cut.n lkTris) lkTris ∧
          ((surf2Verts M_cut.n lkTris).card : ℤ) - ((surf2Edges M_cut.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((∃ f : Finset (Fin M_cut.n), M_cut.isBdryFace f ∧ z ∈ f) →
          IsCombDisk2 M_cut.n lkTris ∧
          (∀ e : Finset (Fin M_cut.n),
            e ∈ surf2BdryEdges M_cut.n lkTris ↔ (e.card = 2 ∧ z ∉ e ∧ M_cut.isBdryFace (insert z e))) ∧
          M_cut.closedStar z ∩ M_cut.bdryCarrier =
            {w : Fin M_cut.n → ℝ | ∃ f : Finset (Fin M_cut.n),
              M_cut.isBdryFace f ∧ z ∈ f ∧ w ∈ zhSimplexCarrier M_cut.n f}) :=
by
  
  have hCardLe2 : ∀ {α : Type} [DecidableEq α] (x y : α),
      ({x, y} : Finset α).card ≤ 2 := fun x y =>
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))

  have hCard3_of_ne : ∀ {α : Type} [DecidableEq α] {a b d : α},
      a ≠ b → a ≠ d → b ≠ d → ({a, b, d} : Finset α).card = 3 := by
    intro α _ a b d hab had hbd
    simp [hab, had, hbd]

  have hNe_of_card3 : ∀ {α : Type} [DecidableEq α] {a b d : α},
      ({a, b, d} : Finset α).card = 3 → a ≠ b ∧ a ≠ d ∧ b ≠ d := by
    intro α _ a b d hc3
    refine ⟨?_, ?_, ?_⟩
    · intro h; subst h
      have hsub : ({a, a, d} : Finset α) = {a, d} := by ext z; simp
      rw [hsub] at hc3; have := hCardLe2 a d; omega
    · intro h; subst h
      have hsub : ({a, b, a} : Finset α) = {a, b} := by ext z; simp; tauto
      rw [hsub] at hc3; have := hCardLe2 a b; omega
    · intro h; subst h
      have hsub : ({a, b, b} : Finset α) = {a, b} := by ext z; simp
      rw [hsub] at hc3; have := hCardLe2 a b; omega

  have hSub2_of_card3 : ∀ {α : Type} [DecidableEq α] {a b d : α} {e : Finset α},
      e.card = 2 → e ⊆ ({a, b, d} : Finset α) →
      e = {a, b} ∨ e = {a, d} ∨ e = {b, d} := by
    intro α _ a b d e he2 hsub
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hu : u ∈ ({a, b, d} : Finset α) := hsub (by simp)
    have hv : v ∈ ({a, b, d} : Finset α) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl huv
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl huv

  have hBiU2 : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (x y : α) (g : α → Finset β),
      ({x, y} : Finset α).biUnion g = g x ∪ g y := by
    intro α β _ _ x y g; ext z; simp

  have hBiU3 : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (x y w : α) (g : α → Finset β),
      ({x, y, w} : Finset α).biUnion g = g x ∪ (g y ∪ g w) := by
    intro α β _ _ x y w g; ext z; simp

  have hBiUSub : ∀ {α β : Type} [DecidableEq β] {s₁ s₂ : Finset α} (g : α → Finset β),
      s₁ ⊆ s₂ → s₁.biUnion g ⊆ s₂.biUnion g := by
    intro α β _ s₁ s₂ g hsub z hz
    rcases Finset.mem_biUnion.mp hz with ⟨a, ha, hza⟩
    exact Finset.mem_biUnion.mpr ⟨a, hsub ha, hza⟩

  have hListFU_13 : ∀ {α : Type} [DecidableEq α] (a b₀ b₁ b₂ : α),
      ([a] : List α).toFinset ∪ ([b₀, b₁, b₂] : List α).toFinset = {a, b₀, b₁, b₂} := by
    intro α _ a b₀ b₁ b₂; ext v; simp; try tauto

  have hListFU_22 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ([a₀, a₁] : List α).toFinset ∪ ([b₀, b₁] : List α).toFinset = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext v; simp; try tauto

  have hSdiffSing1 : ∀ {α : Type} [DecidableEq α] {x b : α},
      x ≠ b → ({x} : Finset α) \ {b} = {x} := by
    intro α _ x b hne; ext y; simp; rintro rfl; exact hne

  have hSdiffSing2 : ∀ {α : Type} [DecidableEq α] {x b : α},
      x ≠ b → ({x, b} : Finset α) \ {b} = {x} := by
    intro α _ x b hne; ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, h ▸ hne⟩⟩

  have hSdiff4_4 : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      d ≠ a → d ≠ b → d ≠ c → ({a, b, c, d} : Finset α) \ {d} = {a, b, c} := by
    intro α _ a b c d h1 h2 h3; ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnd⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hnd
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h1.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), h2.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h3.symm⟩

  have hSdiff4_3 : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      c ≠ a → c ≠ b → c ≠ d → ({a, b, c, d} : Finset α) \ {c} = {a, b, d} := by
    intro α _ a b c d h1 h2 h3; ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hnc
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h1.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), h2.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h3.symm⟩

  have hSdiff4_2 : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      b ≠ a → b ≠ c → b ≠ d → ({a, b, c, d} : Finset α) \ {b} = {a, c, d} := by
    intro α _ a b c d h1 h2 h3; ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnb⟩
      · exact Or.inl rfl
      · exact absurd rfl hnb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h1.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h3.symm⟩

  have hSdiff4_2_swap : ∀ {α : Type} [DecidableEq α] {a₀ a₁ b₀ b₁ : α},
      b₁ ≠ a₀ → b₁ ≠ a₁ → b₁ ≠ b₀ → ({a₀, a₁, b₀, b₁} : Finset α) \ {b₁} = {b₀, a₀, a₁} := by
    intro α _ a₀ a₁ b₀ b₁ h1 h2 h3
    rw [hSdiff4_4 h1 h2 h3]
    ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

  have hImage3 : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (x y w : α),
      ({x, y, w} : Finset α).image f = {f x, f y, f w} := by
    intro α β _ _ f x y w; ext q; simp

  have hOrientFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N tet posPar
    ext x
    cases posPar <;> simp [kstOrientFix, zhTetFinset] <;> tauto

  have hPrismLkT0 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
      T₀ ≠ B₀ → T₀ ≠ B₁ → T₀ ≠ B₂ → T₀ ≠ T₁ → T₀ ≠ T₂ →
      ((kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).filter
        (fun t' => decide (T₀ ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {T₀}) =
        [{B₀, T₁, T₂}] := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ posPar h0 h1 h2 hT1 hT2
    dsimp only [kstPrism3]
    have hf1 : zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar) = {B₀, B₁, B₂, T₂} := by
      rw [hOrientFinset]; rfl
    have hf2 : zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar) = {B₀, B₁, T₂, T₁} := by
      rw [hOrientFinset]; rfl
    have hf3 : zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar) = {B₀, T₀, T₁, T₂} := by
      rw [hOrientFinset]; rfl
    have hn1 : decide (T₀ ∈ ({B₀, B₁, B₂, T₂} : Finset (Fin N))) = false := by
      simp [h0, h1, h2, hT2]
    have hn2 : decide (T₀ ∈ ({B₀, B₁, T₂, T₁} : Finset (Fin N))) = false := by
      simp [h0, h1, hT2, hT1]
    have hp3 : decide (T₀ ∈ ({B₀, T₀, T₁, T₂} : Finset (Fin N))) = true := by simp
    simp only [List.filter_cons, hf1, hf2, hf3, hn1, hn2, hp3, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.map_cons, List.map_nil]
    congr 1
    exact hSdiff4_2 h0 hT1 hT2

  have hPrismLkT1 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
      T₁ ≠ B₀ → T₁ ≠ B₁ → T₁ ≠ B₂ → T₁ ≠ T₀ → T₁ ≠ T₂ →
      ((kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).filter
        (fun t' => decide (T₁ ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {T₁}) =
        [{B₀, B₁, T₂}, {B₀, T₀, T₂}] := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ posPar h0 h1 h2 hT0 hT2
    dsimp only [kstPrism3]
    have hf1 : zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar) = {B₀, B₁, B₂, T₂} := by
      rw [hOrientFinset]; rfl
    have hf2 : zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar) = {B₀, B₁, T₂, T₁} := by
      rw [hOrientFinset]; rfl
    have hf3 : zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar) = {B₀, T₀, T₁, T₂} := by
      rw [hOrientFinset]; rfl
    have hn1 : decide (T₁ ∈ ({B₀, B₁, B₂, T₂} : Finset (Fin N))) = false := by
      simp [h0, h1, h2, hT2]
    have hp2 : decide (T₁ ∈ ({B₀, B₁, T₂, T₁} : Finset (Fin N))) = true := by simp
    have hp3 : decide (T₁ ∈ ({B₀, T₀, T₁, T₂} : Finset (Fin N))) = true := by simp
    simp only [List.filter_cons, hf1, hf2, hf3, hn1, hp2, hp3, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.map_cons, List.map_nil]
    have hs2 : ({B₀, B₁, T₂, T₁} : Finset (Fin N)) \ {T₁} = {B₀, B₁, T₂} :=
      hSdiff4_4 h0 h1 hT2
    have hs3 : ({B₀, T₀, T₁, T₂} : Finset (Fin N)) \ {T₁} = {B₀, T₀, T₂} :=
      hSdiff4_3 h0 hT0 hT2
    rw [hs2, hs3]

  have hPrismLkT2 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
      T₂ ≠ B₀ → T₂ ≠ B₁ → T₂ ≠ B₂ → T₂ ≠ T₀ → T₂ ≠ T₁ →
      ((kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).filter
        (fun t' => decide (T₂ ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {T₂}) =
        [{B₀, B₁, B₂}, {B₀, B₁, T₁}, {B₀, T₀, T₁}] := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ posPar h0 h1 h2 hT0 hT1
    dsimp only [kstPrism3]
    have hf1 : zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar) = {B₀, B₁, B₂, T₂} := by
      rw [hOrientFinset]; rfl
    have hf2 : zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar) = {B₀, B₁, T₂, T₁} := by
      rw [hOrientFinset]; rfl
    have hf3 : zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar) = {B₀, T₀, T₁, T₂} := by
      rw [hOrientFinset]; rfl
    have hp1 : decide (T₂ ∈ ({B₀, B₁, B₂, T₂} : Finset (Fin N))) = true := by simp
    have hp2 : decide (T₂ ∈ ({B₀, B₁, T₂, T₁} : Finset (Fin N))) = true := by simp
    have hp3 : decide (T₂ ∈ ({B₀, T₀, T₁, T₂} : Finset (Fin N))) = true := by simp
    simp only [List.filter_cons, hf1, hf2, hf3, hp1, hp2, hp3, ↓reduceIte,
      List.filter_nil, List.map_cons, List.map_nil]
    have hs1 : ({B₀, B₁, B₂, T₂} : Finset (Fin N)) \ {T₂} = {B₀, B₁, B₂} :=
      hSdiff4_4 h0 h1 h2
    have hs2 : ({B₀, B₁, T₂, T₁} : Finset (Fin N)) \ {T₂} = {B₀, B₁, T₁} :=
      hSdiff4_3 h0 h1 hT1
    have hs3 : ({B₀, T₀, T₁, T₂} : Finset (Fin N)) \ {T₂} = {B₀, T₀, T₁} :=
      hSdiff4_4 h0 hT0 hT1
    rw [hs1, hs2, hs3]

  have hPrismLkB2 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
      B₂ ≠ B₀ → B₂ ≠ B₁ → B₂ ≠ T₀ → B₂ ≠ T₁ → B₂ ≠ T₂ →
      ((kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).filter
        (fun t' => decide (B₂ ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {B₂}) =
        [{B₀, B₁, T₂}] := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ posPar h0 h1 hT0 hT1 hT2
    dsimp only [kstPrism3]
    have hf1 : zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar) = {B₀, B₁, B₂, T₂} := by
      rw [hOrientFinset]; rfl
    have hf2 : zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar) = {B₀, B₁, T₂, T₁} := by
      rw [hOrientFinset]; rfl
    have hf3 : zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar) = {B₀, T₀, T₁, T₂} := by
      rw [hOrientFinset]; rfl
    have hp1 : decide (B₂ ∈ ({B₀, B₁, B₂, T₂} : Finset (Fin N))) = true := by simp
    have hn2 : decide (B₂ ∈ ({B₀, B₁, T₂, T₁} : Finset (Fin N))) = false := by
      simp [h0, h1, hT2, hT1]
    have hn3 : decide (B₂ ∈ ({B₀, T₀, T₁, T₂} : Finset (Fin N))) = false := by
      simp [h0, hT0, hT1, hT2]
    simp only [List.filter_cons, hf1, hf2, hf3, hp1, hn2, hn3, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.map_cons, List.map_nil]
    have hs1 : ({B₀, B₁, B₂, T₂} : Finset (Fin N)) \ {B₂} = {B₀, B₁, T₂} :=
      hSdiff4_3 h0 h1 hT2
    rw [hs1]

  have hFlatMapFilterZero : ∀ {α β : Type} (l : List α) (p : α → Bool) (g : α → List β),
      (∀ a ∈ l, p a = false → g a = []) →
      l.flatMap g = (l.filter p).flatMap g := by
    intro α β l p g hzero
    induction l with
    | nil => rfl
    | cons a tl ih =>
      have htl : ∀ x ∈ tl, p x = false → g x = [] :=
        fun x hx => hzero x (by simp [hx])
      cases hpa : p a
      · simp [hpa, hzero a (by simp) hpa, ih htl]
      · simp [hpa, ih htl]

  have hFlatMapSing : ∀ {α β : Type} (l : List α) (f : α → β),
      l.flatMap (fun a => [f a]) = l.map f := by
    intro α β l f
    induction l with
    | nil => rfl
    | cons a tl ih => simp [ih]

  have hFilterLenAsSum : ∀ {α : Type} (l : List α) (p : α → Bool),
      (l.filter p).length = (l.map (fun a => if p a = true then (1 : ℕ) else 0)).sum := by
    intro α l p
    induction l with
    | nil => rfl
    | cons a tl ih =>
      cases hpa : p a <;> simp [hpa, ih, Nat.add_comm]

  have hSingleSimp : ∀ {k : ℕ} {s : Finset (Fin k)} {v : Fin k},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier k s := by
    intro k s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = v <;> simp [h]
    · simp
    · intro i hi
      have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hSumSingle : ∀ {k : ℕ} (v : Fin k), ∑ i : Fin k, (Pi.single v 1 : Fin k → ℝ) i = 1 := by
    intro k v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  have hBdrySubCarr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen⟩, hw_f⟩
    have hne : (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))) ≠ [] := by
      intro hnil; rw [hnil] at hlen; exact Nat.zero_ne_one hlen
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at ht_mem
    exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (ht_mem.2 hif))⟩

  have hStarSubCarr : ∀ (K : ZHCombMan3) (v : Fin K.n), K.closedStar v ⊆ K.carrier :=
    fun _ _ _ ⟨t, ht, _, hw⟩ => ⟨t, ht, hw⟩

  have hEvalSingle : ∀ {k : ℕ} (f : Fin k → ℝ) (v : Fin k),
      pecsLinEval f (Pi.single v 1) = f v := by
    intro k f v
    dsimp [pecsLinEval]
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  have hEvalGtOfAllGt : ∀ {k : ℕ} {f_u : Fin k → ℝ} {c₀ : ℝ} {s : Finset (Fin k)} {w : Fin k → ℝ},
      w ∈ zhSimplexCarrier k s → (∀ x ∈ s, c₀ < f_u x) → c₀ < pecsLinEval f_u w := by
    intro k f_u c₀ s w ⟨hw0, hw1, hwsupp⟩ hall
    have hsum_s : ∑ x ∈ s, w x = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ s) fun x _ hx => hwsupp x hx
    have hex_pos : ∃ x₀ ∈ s, 0 < w x₀ := by
      by_contra hnot
      push_neg at hnot
      have hzero : ∑ x ∈ s, w x = 0 :=
        Finset.sum_eq_zero fun x hx => le_antisymm (hnot x hx) (hw0 x)
      linarith
    rcases hex_pos with ⟨x₀, hx₀_s, hwx₀_pos⟩
    have heval_s : pecsLinEval f_u w = ∑ x ∈ s, f_u x * w x := by
      dsimp [pecsLinEval]
      exact (Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by
        rw [hwsupp x hx, mul_zero]).symm
    have hdiff : pecsLinEval f_u w - c₀ = ∑ x ∈ s, (f_u x - c₀) * w x := by
      rw [heval_s]
      calc (∑ x ∈ s, f_u x * w x) - c₀
          = (∑ x ∈ s, f_u x * w x) - c₀ * (∑ x ∈ s, w x) := by rw [hsum_s, mul_one]
        _ = (∑ x ∈ s, f_u x * w x) - ∑ x ∈ s, c₀ * w x := by rw [Finset.mul_sum]
        _ = ∑ x ∈ s, (f_u x - c₀) * w x := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
    have hterm_pos : 0 < (f_u x₀ - c₀) * w x₀ :=
      mul_pos (sub_pos.mpr (hall x₀ hx₀_s)) hwx₀_pos
    have hle_sum : (f_u x₀ - c₀) * w x₀ ≤ ∑ x ∈ s, (f_u x - c₀) * w x :=
      Finset.single_le_sum
        (fun x hx => mul_nonneg (le_of_lt (sub_pos.mpr (hall x hx))) (hw0 x)) hx₀_s
    linarith

  have hCardFiberwise : ∀ {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β),
      (∀ a ∈ S, f a ∈ T) →
      S.card = ∑ b ∈ T, (S.filter (fun a => f a = b)).card := by
    intro α β _ S T f hMaps
    calc S.card
        = ∑ _a ∈ S, (1 : ℕ) := by simp
      _ = ∑ a ∈ S, ∑ b ∈ T, (if f a = b then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_eq_single (f a)
              (fun b _ hb => if_neg (Ne.symm hb))
              (fun hnot => absurd (hMaps a ha) hnot), if_pos rfl]
      _ = ∑ b ∈ T, ∑ a ∈ S, (if f a = b then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ b ∈ T, (S.filter (fun a => f a = b)).card := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.card_filter]

  have hNodupSumToFinset : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (g : α → ℕ),
      (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
    intro α _ l hl g
    induction l with
    | nil => simp
    | cons a tl ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, htl⟩
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using ha), ih htl]

  have hRTG_symm : ∀ {n : ℕ} {cells : List (Finset (Fin n))} {u v : Fin n},
      Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) u v →
      Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) v u := by
    intro n cells u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨c, hc, hb, hd⟩
      exact (Relation.ReflTransGen.single ⟨c, hc, hd, hb⟩).trans ih

  have hConn_of_hub : ∀ {n : ℕ} {verts : Finset (Fin n)} {cells : List (Finset (Fin n))}
      (h₀ : Fin n),
      h₀ ∈ verts →
      (∀ u ∈ verts, Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) u h₀) →
      IsSimpleGraphConn verts cells := by
    intro n verts cells h₀ hh₀ hAll
    refine ⟨⟨h₀, hh₀⟩, fun u hu v hv => ?_⟩
    exact (hAll u hu).trans (hRTG_symm (hAll v hv))

  have hRTG_map : ∀ {N N' : ℕ} (ι : Fin N → Fin N') (cells : List (Finset (Fin N)))
      {u v : Fin N},
      Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) u v →
      Relation.ReflTransGen (fun a b => ∃ c' ∈ cells.map (fun c => c.image ι), a ∈ c' ∧ b ∈ c')
        (ι u) (ι v) := by
    intro N N' ι cells u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨c, hc, hb, hd⟩
      exact ih.tail ⟨c.image ι, List.mem_map.mpr ⟨c, hc, rfl⟩,
        Finset.mem_image_of_mem ι hb, Finset.mem_image_of_mem ι hd⟩

  
  have hGenericLinkSkel : ∀ (K : ZHCombMan3) (z : Fin K.n),
      (K.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ K.tets, (zhTetFinset t').card = 4) →
      (∃ t' ∈ K.tets, z ∈ zhTetFinset t') →
      (∀ f : Finset (Fin K.n), f.card = 3 → (∃ t' ∈ K.tets, f ⊆ zhTetFinset t') →
        (K.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (K.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) →
      let lkTris := (K.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {z})
      lkTris ≠ [] ∧
      lkTris.Nodup ∧
      (∀ f' ∈ lkTris, f'.card = 3) ∧
      (∀ e : Finset (Fin K.n),
        e ∈ surf2BdryEdges K.n lkTris ↔ (e.card = 2 ∧ z ∉ e ∧ K.isBdryFace (insert z e))) ∧
      ((∀ f : Finset (Fin K.n), K.isBdryFace f → z ∉ f) →
        (∀ e' ∈ surf2Edges K.n lkTris,
          (lkTris.filter (fun f' => decide (e' ⊆ f'))).length = 2) ∧
        (∀ v' ∈ surf2Verts K.n lkTris,
          let lkEdges := (lkTris.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2)) := by
    intro K z hNodup hCard4 ⟨t₀, ht₀, hzt₀⟩ hMult lkTris
    have hFiltLen : ∀ s : Finset (Fin K.n), z ∉ s →
        (lkTris.filter (fun f' => decide (s ⊆ f'))).length =
          (K.tets.filter (fun t' => decide (insert z s ⊆ zhTetFinset t'))).length := by
      intro s hzs
      dsimp only [lkTris]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun t' _ => ?_
      dsimp only [Function.comp_apply]
      rw [← Bool.decide_and, decide_eq_decide]
      rw [Finset.insert_subset_iff, Finset.subset_sdiff, Finset.disjoint_singleton_right]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hzs⟩, h.1⟩⟩
    have hNe : lkTris ≠ [] := by
      intro hnil
      have hm : zhTetFinset t₀ \ {z} ∈ lkTris :=
        List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true hzt₀⟩, rfl⟩
      rw [hnil] at hm
      exact List.not_mem_nil hm
    have hLkNodup : lkTris.Nodup := by
      let S_z := (K.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map zhTetFinset
      have hSz_nodup : S_z.Nodup :=
        ((List.filter_sublist (l := K.tets)).map zhTetFinset).nodup hNodup
      have hEqMap : lkTris = S_z.map (fun s => s \ {z}) := by
        dsimp only [lkTris, S_z]
        rw [List.map_map]
        rfl
      rw [hEqMap, List.nodup_map_iff_inj_on hSz_nodup]
      intro s₁ hs₁ s₂ hs₂ heq
      rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
      have hz₁ : z ∈ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
      have hz₂ : z ∈ zhTetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
      rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at heq
      calc zhTetFinset t₁
          = insert z ((zhTetFinset t₁).erase z) := (Finset.insert_erase hz₁).symm
        _ = insert z ((zhTetFinset t₂).erase z) := by rw [heq]
        _ = zhTetFinset t₂ := Finset.insert_erase hz₂
    have hLkCard3 : ∀ f' ∈ lkTris, f'.card = 3 := by
      intro f' hf'
      rcases List.mem_map.mp hf' with ⟨t', ht', rfl⟩
      rcases List.mem_filter.mp ht' with ⟨ht'_mem, hzt'⟩
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (of_decide_eq_true hzt'),
          hCard4 t' ht'_mem]
    have hBdryIff : ∀ e : Finset (Fin K.n),
        e ∈ surf2BdryEdges K.n lkTris ↔ (e.card = 2 ∧ z ∉ e ∧ K.isBdryFace (insert z e)) := by
      intro e
      simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨he2, f', hf', hef'⟩, hlen1⟩
        have hze : z ∉ e := by
          rcases List.mem_map.mp hf' with ⟨t', _, rfl⟩
          intro hze
          exact (Finset.mem_sdiff.mp (hef' hze)).2 (Finset.mem_singleton_self z)
        have hc3 : (insert z e).card = 3 := by
          rw [Finset.card_insert_of_notMem hze, he2]
        rw [hFiltLen e hze] at hlen1
        exact ⟨he2, hze, hc3, hlen1⟩
      · rintro ⟨he2, hze, _, hlen1⟩
        rw [← hFiltLen e hze] at hlen1
        have hne_f : lkTris.filter (fun f => decide (e ⊆ f)) ≠ [] := by
          intro hnil; rw [hnil] at hlen1; exact Nat.zero_ne_one hlen1
        obtain ⟨f', hf'⟩ := List.exists_mem_of_ne_nil _ hne_f
        rcases List.mem_filter.mp hf' with ⟨hf'_mem, hef'⟩
        exact ⟨⟨he2, f', hf'_mem, of_decide_eq_true hef'⟩, hlen1⟩
    refine ⟨hNe, hLkNodup, hLkCard3, hBdryIff, fun hz_int => ?_⟩
    have hEdgeMult2 : ∀ e' ∈ surf2Edges K.n lkTris,
        (lkTris.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      rcases he' with ⟨he'2, f', hf', he'f'⟩
      rcases List.mem_map.mp hf' with ⟨t', ht', rfl⟩
      rcases List.mem_filter.mp ht' with ⟨ht'_mem, hzt'⟩
      have hze' : z ∉ e' := fun h =>
        (Finset.mem_sdiff.mp (he'f' h)).2 (Finset.mem_singleton_self z)
      have hc3 : (insert z e').card = 3 := by
        rw [Finset.card_insert_of_notMem hze', he'2]
      have hsub_t' : insert z e' ⊆ zhTetFinset t' :=
        Finset.insert_subset_iff.mpr
          ⟨of_decide_eq_true hzt', le_trans he'f' Finset.sdiff_subset⟩
      rw [hFiltLen e' hze']
      rcases hMult (insert z e') hc3 ⟨t', ht'_mem, hsub_t'⟩ with h1 | h2
      · exfalso
        exact hz_int (insert z e') ⟨hc3, h1⟩ (Finset.mem_insert_self z e')
      · exact h2
    refine ⟨hEdgeMult2, fun v' _ => ?_⟩
    intro lkEdges lkVerts q hq
    simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨s₀, hs₀, hqs₀⟩
    rcases List.mem_map.mp hs₀ with ⟨f₀, hf₀, rfl⟩
    rcases List.mem_filter.mp hf₀ with ⟨hf₀_mem, hv'f₀⟩
    have hqv' : q ≠ v' := fun h => by
      subst h
      exact (Finset.mem_sdiff.mp hqs₀).2 (Finset.mem_singleton_self q)
    have he_mem : ({v', q} : Finset (Fin K.n)) ∈ surf2Edges K.n lkTris := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.card_pair hqv'.symm, f₀, hf₀_mem, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact of_decide_eq_true hv'f₀
      · rw [Finset.mem_singleton.mp hx']
        exact (Finset.mem_sdiff.mp hqs₀).1
    dsimp only [lkEdges]
    rw [List.filter_map, List.length_map, List.filter_filter]
    have hcongr : lkTris.filter (fun a => ((fun s => decide (q ∈ s)) ∘ fun f => f \ {v'}) a && decide (v' ∈ a)) =
        lkTris.filter (fun f' => decide (({v', q} : Finset (Fin K.n)) ⊆ f')) := by
      refine List.filter_congr fun f' _ => ?_
      dsimp only [Function.comp_apply]
      rw [← Bool.decide_and, decide_eq_decide, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hqf', _⟩, hv'f'⟩ x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv'f'
        · exact Finset.mem_singleton.mp hx' ▸ hqf'
      · intro hsub
        exact ⟨⟨hsub (by simp), hqv'⟩, hsub (by simp)⟩
    rw [hcongr]
    exact hEdgeMult2 {v', q} he_mem

  
  have hCombDisk2_relab : ∀ {N N' : ℕ} (L : List (Finset (Fin N))) (ι : Fin N → Fin N'),
      IsCombDisk2 N L →
      Set.InjOn ι (surf2Verts N L : Set (Fin N)) →
      IsCombDisk2 N' (L.map (fun f => f.image ι)) := by
    intro N N' L ι hDisk hInj
    rcases hDisk with ⟨hNe, hNodup, hCard3, hEdgeMult, hVertLinks, hConn2D, hBdryNe, hBdryConn, hEuler⟩
    set L' := L.map (fun f => f.image ι)
    have hTriSubVerts : ∀ f ∈ L, f ⊆ surf2Verts N L := by
      intro f hf x hx
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f, hf, hx⟩
    have hEdgeSubVerts : ∀ e ∈ surf2Edges N L, e ⊆ surf2Verts N L := by
      intro e he
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨_, f, hf, hef⟩
      exact le_trans hef (hTriSubVerts f hf)
    have hVertsEq : surf2Verts N' L' = (surf2Verts N L).image ι := by
      ext v'
      simp only [surf2Verts, L', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hv'⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        exact ⟨v, ⟨f, hf, hv⟩, rfl⟩
      · rintro ⟨v, ⟨f, hf, hv⟩, rfl⟩
        exact ⟨f.image ι, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem ι hv⟩
    have hSubImageIff : ∀ {s f : Finset (Fin N)},
        s ⊆ surf2Verts N L → f ⊆ surf2Verts N L →
        (s.image ι ⊆ f.image ι ↔ s ⊆ f) := by
      intro s f hs hf
      constructor
      · intro h x hx
        rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem ι hx)) with ⟨y, hy, hyx⟩
        exact hInj (hy |> hf) (hx |> hs) hyx ▸ hy
      · exact Finset.image_subset_image
    have hEqImageIff : ∀ {s₁ s₂ : Finset (Fin N)},
        s₁ ⊆ surf2Verts N L → s₂ ⊆ surf2Verts N L →
        (s₁.image ι = s₂.image ι ↔ s₁ = s₂) := by
      intro s₁ s₂ hs₁ hs₂
      constructor
      · intro h
        exact Finset.Subset.antisymm
          ((hSubImageIff hs₁ hs₂).mp (le_of_eq h))
          ((hSubImageIff hs₂ hs₁).mp (le_of_eq h.symm))
      · intro h; rw [h]
    have hFiltImageLen : ∀ {s : Finset (Fin N)}, s ⊆ surf2Verts N L →
        (L'.filter (fun f' => decide (s.image ι ⊆ f'))).length =
          (L.filter (fun f => decide (s ⊆ f))).length := by
      intro s hs
      dsimp only [L']
      rw [List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun f hf => ?_
      simp only [Function.comp_apply, decide_eq_decide]
      exact hSubImageIff hs (hTriSubVerts f hf)
    have hEdgesEq : surf2Edges N' L' = (surf2Edges N L).image (fun e => e.image ι) := by
      ext e'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨he'2, f', hf', he'f'⟩
        rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        let e := f.filter (fun x => ι x ∈ e')
        have hef : e ⊆ f := Finset.filter_subset _ f
        have he_im : e.image ι = e' := by
          ext y'
          simp only [e, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hxe'⟩, rfl⟩; exact hxe'
          · intro hy'
            rcases Finset.mem_image.mp (he'f' hy') with ⟨x, hxf, rfl⟩
            exact ⟨x, ⟨hxf, hy'⟩, rfl⟩
        have he_inj : Set.InjOn ι (e : Set (Fin N)) :=
          hInj.mono (le_trans hef (hTriSubVerts f hf))
        have he2 : e.card = 2 := by
          have hc := Finset.card_image_of_injOn he_inj
          rw [he_im, he'2] at hc
          exact hc.symm
        exact ⟨e, ⟨he2, f, hf, hef⟩, he_im⟩
      · rintro ⟨e, ⟨he2, f, hf, hef⟩, rfl⟩
        have he_inj : Set.InjOn ι (e : Set (Fin N)) :=
          hInj.mono (le_trans hef (hTriSubVerts f hf))
        exact ⟨(Finset.card_image_of_injOn he_inj).trans he2,
          f.image ι, List.mem_map.mpr ⟨f, hf, rfl⟩, Finset.image_subset_image hef⟩
    have hBdryEdgesEq : surf2BdryEdges N' L' = (surf2BdryEdges N L).image (fun e => e.image ι) := by
      ext e'
      simp only [surf2BdryEdges, Finset.mem_filter, hEdgesEq, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hlen⟩
        rw [hFiltImageLen (hEdgeSubVerts e he)] at hlen
        exact ⟨e, ⟨he, hlen⟩, rfl⟩
      · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, (hFiltImageLen (hEdgeSubVerts e he)).trans hlen⟩
    have hMemImageVertIff : ∀ {v : Fin N} {s : Finset (Fin N)},
        v ∈ surf2Verts N L → s ⊆ surf2Verts N L →
        (ι v ∈ s.image ι ↔ v ∈ s) := by
      intro v s hv hs
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨w, hw, hwv⟩
        exact hInj (hs hw) hv hwv ▸ hw
      · exact Finset.mem_image_of_mem ι
    have hBdryVertIff : ∀ {v : Fin N}, v ∈ surf2Verts N L →
        ((∃ e' ∈ surf2BdryEdges N' L', ι v ∈ e') ↔ (∃ e ∈ surf2BdryEdges N L, v ∈ e)) := by
      intro v hv
      simp only [hBdryEdgesEq, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hmem⟩
        have he_sub : e ⊆ surf2Verts N L :=
          hEdgeSubVerts e (Finset.mem_of_mem_filter e he)
        exact ⟨e, he, (hMemImageVertIff hv he_sub).mp hmem⟩
      · rintro ⟨e, he, hve⟩
        exact ⟨e.image ι, ⟨e, he, rfl⟩, Finset.mem_image_of_mem ι hve⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnil
      exact hNe (List.map_eq_nil_iff.mp hnil)
    · rw [List.nodup_map_iff_inj_on hNodup]
      intro f₁ hf₁ f₂ hf₂ heq
      exact (hEqImageIff (hTriSubVerts f₁ hf₁) (hTriSubVerts f₂ hf₂)).mp heq
    · intro f' hf'
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      exact (Finset.card_image_of_injOn (hInj.mono (hTriSubVerts f hf))).trans (hCard3 f hf)
    · intro e' he'
      rw [hEdgesEq, Finset.mem_image] at he'
      rcases he' with ⟨e, he, rfl⟩
      rw [hFiltImageLen (hEdgeSubVerts e he)]
      exact hEdgeMult e he
    · intro v' hv'
      rw [hVertsEq, Finset.mem_image] at hv'
      rcases hv' with ⟨v, hv, rfl⟩
      rcases hVertLinks v hv with ⟨hLkConn, hLkBdry, hLkInt⟩
      let lkEdges_v := (L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts_v := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_v, u ∈ s)
      intro lkEdges' lkVerts'
      have hLkEdgesEq : lkEdges' = lkEdges_v.map (fun s => s.image ι) := by
        dsimp only [lkEdges', lkEdges_v, L']
        rw [List.filter_map, List.map_map, List.map_map]
        have hflt : L.filter ((fun f => decide (ι v ∈ f)) ∘ fun f => f.image ι) =
            L.filter (fun f => decide (v ∈ f)) := by
          refine List.filter_congr fun f hf => ?_
          simp only [Function.comp_apply, decide_eq_decide]
          exact hMemImageVertIff hv (hTriSubVerts f hf)
        rw [hflt]
        refine List.map_congr_left fun f hf => ?_
        rcases List.mem_filter.mp hf with ⟨hfL, _⟩
        simp only [Function.comp_apply]
        ext y'
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxf, rfl⟩, hne⟩
          exact ⟨x, ⟨hxf, fun hxv => hne (congrArg ι hxv)⟩, rfl⟩
        · rintro ⟨x, ⟨hxf, hxv⟩, rfl⟩
          refine ⟨⟨x, hxf, rfl⟩, fun heq => hxv ?_⟩
          exact hInj (hTriSubVerts f hfL hxf) hv heq
      have hLkVertsSub : lkVerts_v ⊆ surf2Verts N L := by
        intro u hu
        simp only [lkVerts_v, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨s, hs, hus⟩
        rcases List.mem_map.mp hs with ⟨f, hf, rfl⟩
        exact hTriSubVerts f (List.mem_filter.mp hf).1 (Finset.mem_sdiff.mp hus).1
      have hLkVertsEq : lkVerts' = lkVerts_v.image ι := by
        ext y'
        simp only [lkVerts', lkVerts_v, hLkEdgesEq, Finset.mem_filter, Finset.mem_univ,
          true_and, List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, hy'⟩
          rcases Finset.mem_image.mp hy' with ⟨x, hxs, rfl⟩
          exact ⟨x, ⟨s, hs, hxs⟩, rfl⟩
        · rintro ⟨x, ⟨s, hs, hxs⟩, rfl⟩
          exact ⟨s.image ι, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem ι hxs⟩
      have hLkDegEq : ∀ u ∈ lkVerts_v,
          (lkEdges'.filter (fun s' => decide (ι u ∈ s'))).length =
            (lkEdges_v.filter (fun s => decide (u ∈ s))).length := by
        intro u hu
        rw [hLkEdgesEq, List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun s hs => ?_
        rcases List.mem_map.mp hs with ⟨f, hf, rfl⟩
        have hs_sub : f \ {v} ⊆ surf2Verts N L :=
          le_trans Finset.sdiff_subset (hTriSubVerts f (List.mem_filter.mp hf).1)
        simp only [Function.comp_apply, decide_eq_decide]
        exact hMemImageVertIff (hLkVertsSub hu) hs_sub
      refine ⟨?_, ?_, ?_⟩
      · rw [hLkVertsEq, hLkEdgesEq]
        rcases hLkConn with ⟨⟨u₀, hu₀⟩, hWalk⟩
        refine ⟨⟨ι u₀, Finset.mem_image_of_mem ι hu₀⟩, fun a' ha' b' hb' => ?_⟩
        rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
        exact hRTG_map ι lkEdges_v (hWalk a ha b hb)
      · intro hBdryV'
        rcases hLkBdry ((hBdryVertIff hv).mp hBdryV') with ⟨hCardDeg1, hDeg12⟩
        refine ⟨?_, ?_⟩
        · have hSetEq : lkVerts'.filter (fun u' =>
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
              (lkVerts_v.filter (fun u =>
                (lkEdges_v.filter (fun s => decide (u ∈ s))).length = 1)).image ι := by
            ext y'
            simp only [hLkVertsEq, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, h1⟩
              rw [hLkDegEq u hu] at h1
              exact ⟨u, ⟨hu, h1⟩, rfl⟩
            · rintro ⟨u, ⟨hu, h1⟩, rfl⟩
              exact ⟨⟨u, hu, rfl⟩, (hLkDegEq u hu).trans h1⟩
          rw [hSetEq, Finset.card_image_of_injOn
            (hInj.mono (le_trans (Finset.filter_subset _ _) hLkVertsSub))]
          exact hCardDeg1
        · intro u' hu'
          rw [hLkVertsEq, Finset.mem_image] at hu'
          rcases hu' with ⟨u, hu, rfl⟩
          rw [hLkDegEq u hu]
          exact hDeg12 u hu
      · intro hNotBdry' u' hu'
        rw [hLkVertsEq, Finset.mem_image] at hu'
        rcases hu' with ⟨u, hu, rfl⟩
        rw [hLkDegEq u hu]
        exact hLkInt (fun hb => hNotBdry' ((hBdryVertIff hv).mpr hb)) u hu
    · rw [hVertsEq]
      rcases hConn2D with ⟨⟨u₀, hu₀⟩, hWalk⟩
      refine ⟨⟨ι u₀, Finset.mem_image_of_mem ι hu₀⟩, fun a' ha' b' hb' => ?_⟩
      rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      exact hRTG_map ι L (hWalk a ha b hb)
    · rw [hBdryEdgesEq]
      exact hBdryNe.image _
    · intro u' hu' w' hw'
      have hu'_v : u' ∈ surf2Verts N' L' := by
        rcases hu' with ⟨e', he', hu'e'⟩
        rcases Finset.mem_filter.mp (Finset.mem_of_mem_filter e' he') with ⟨_, _, f', hf', he'f'⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f', hf', he'f' hu'e'⟩
      have hw'_v : w' ∈ surf2Verts N' L' := by
        rcases hw' with ⟨e', he', hw'e'⟩
        rcases Finset.mem_filter.mp (Finset.mem_of_mem_filter e' he') with ⟨_, _, f', hf', he'f'⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f', hf', he'f' hw'e'⟩
      rw [hVertsEq, Finset.mem_image] at hu'_v hw'_v
      rcases hu'_v with ⟨u, hu, rfl⟩
      rcases hw'_v with ⟨w, hw, rfl⟩
      have hWalk := hBdryConn u ((hBdryVertIff hu).mp hu') w ((hBdryVertIff hw).mp hw')
      clear hu' hw' hw
      induction hWalk with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he, ha, hb⟩
        exact ih.tail ⟨e.image ι, hBdryEdgesEq ▸ Finset.mem_image_of_mem _ he,
          Finset.mem_image_of_mem ι ha, Finset.mem_image_of_mem ι hb⟩
    · have hCardV : (surf2Verts N' L').card = (surf2Verts N L).card := by
        rw [hVertsEq]
        exact Finset.card_image_of_injOn hInj
      have hInjE : Set.InjOn (fun e : Finset (Fin N) => e.image ι) (surf2Edges N L : Set _) := by
        intro e₁ he₁ e₂ he₂ heq
        exact (hEqImageIff (hEdgeSubVerts e₁ he₁) (hEdgeSubVerts e₂ he₂)).mp heq
      have hCardE : (surf2Edges N' L').card = (surf2Edges N L).card := by
        rw [hEdgesEq]
        exact Finset.card_image_of_injOn hInjE
      have hLenL : L'.length = L.length := List.length_map _
      rw [hCardV, hCardE, hLenL]
      exact hEuler

  
  have hSubdivSphere :
      ∀ (N N' : ℕ) (L : List (Finset (Fin N)))
        (E_sp : Finset (Finset (Fin N)))
        (φ : Fin N → Fin N')
        (mid : Finset (Fin N) → Fin N')
        (emitTri : Finset (Fin N) → List (Finset (Fin N'))),
        IsClosedCombSurf2 N L →
        IsSimpleGraphConn (surf2Verts N L) L →
        ((surf2Verts N L).card : ℤ) - ((surf2Edges N L).card : ℤ) + (L.length : ℤ) = 2 →
        E_sp ⊆ surf2Edges N L →
        (∀ x ∈ surf2Verts N L, ∀ y ∈ surf2Verts N L, φ x = φ y → x = y) →
        (∀ e₁ ∈ E_sp, ∀ e₂ ∈ E_sp, mid e₁ = mid e₂ → e₁ = e₂) →
        (∀ x ∈ surf2Verts N L, ∀ e ∈ E_sp, φ x ≠ mid e) →
        (∀ T ∈ L,
          ((∀ e ∈ E_sp, ¬ (e ⊆ T)) ∧ emitTri T = [T.image φ]) ∨
          (∃ p₀ p₁ q : Fin N,
            T = {p₀, p₁, q} ∧
            ({p₀, p₁} : Finset (Fin N)) ∈ E_sp ∧
            ({p₀, q} : Finset (Fin N)) ∉ E_sp ∧
            ({p₁, q} : Finset (Fin N)) ∉ E_sp ∧
            emitTri T =
              [({mid {p₀, p₁}, φ p₀, φ q} : Finset (Fin N')),
               ({mid {p₀, p₁}, φ p₁, φ q} : Finset (Fin N'))]) ∨
          (∃ w p₀ p₁ : Fin N,
            T = {w, p₀, p₁} ∧
            ({w, p₀} : Finset (Fin N)) ∈ E_sp ∧
            ({w, p₁} : Finset (Fin N)) ∈ E_sp ∧
            ({p₀, p₁} : Finset (Fin N)) ∉ E_sp ∧
            emitTri T =
              [({mid {w, p₀}, mid {w, p₁}, φ w} : Finset (Fin N')),
               ({mid {w, p₀}, mid {w, p₁}, φ p₁} : Finset (Fin N')),
               ({mid {w, p₀}, φ p₀, φ p₁} : Finset (Fin N'))])) →
        let lkTris := L.flatMap emitTri
        (((surf2Verts N' lkTris).card : ℤ) - ((surf2Edges N' lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 2) ∧
        IsSimpleGraphConn (surf2Verts N' lkTris) lkTris ∧
        (∀ v' ∈ surf2Verts N' lkTris,
          let lkEdges := (lkTris.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges) := by
    intro N N' L E_sp φ mid emitTri hClosed hConn hEuler hEsp_sub hPhi_inj hMid_inj hDisj_pm hArms
    rcases hClosed with ⟨_, hL_nodup, hL_card3, hL_edge2, hL_vlinks⟩
    intro lkTris
    have hTriSubV : ∀ T ∈ L, T ⊆ surf2Verts N L := by
      intro T hT x hx
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨T, hT, hx⟩
    have hEdgeProps : ∀ e ∈ surf2Edges N L,
        e.card = 2 ∧ e ⊆ surf2Verts N L ∧ ∃ T ∈ L, e ⊆ T := by
      intro e he
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨he2, T, hT, heT⟩
      exact ⟨he2, le_trans heT (hTriSubV T hT), T, hT, heT⟩
    have hEspProps : ∀ e ∈ E_sp, e.card = 2 ∧ e ⊆ surf2Verts N L ∧ ∃ T ∈ L, e ⊆ T :=
      fun e he => hEdgeProps e (hEsp_sub he)

    
    let sp : Finset (Fin N) → Finset (Finset (Fin N)) := fun T => E_sp.filter (fun e => e ⊆ T)
    have hSpSpec : ∀ T ∈ L,
        ((∀ e ∈ E_sp, ¬ (e ⊆ T)) ∧ sp T = ∅ ∧ emitTri T = [T.image φ]) ∨
        (∃ p₀ p₁ q : Fin N,
          p₀ ≠ p₁ ∧ p₀ ≠ q ∧ p₁ ≠ q ∧ T = {p₀, p₁, q} ∧
          ({p₀, p₁} : Finset (Fin N)) ∈ E_sp ∧
          ({p₀, q} : Finset (Fin N)) ∉ E_sp ∧
          ({p₁, q} : Finset (Fin N)) ∉ E_sp ∧
          sp T = {{p₀, p₁}} ∧
          emitTri T =
            [({mid {p₀, p₁}, φ p₀, φ q} : Finset (Fin N')),
             ({mid {p₀, p₁}, φ p₁, φ q} : Finset (Fin N'))]) ∨
        (∃ w p₀ p₁ : Fin N,
          w ≠ p₀ ∧ w ≠ p₁ ∧ p₀ ≠ p₁ ∧ T = {w, p₀, p₁} ∧
          ({w, p₀} : Finset (Fin N)) ∈ E_sp ∧ ({w, p₁} : Finset (Fin N)) ∈ E_sp ∧
          ({p₀, p₁} : Finset (Fin N)) ∉ E_sp ∧
          ({w, p₀} : Finset (Fin N)) ≠ {w, p₁} ∧
          sp T = {{w, p₀}, {w, p₁}} ∧
          emitTri T =
            [({mid {w, p₀}, mid {w, p₁}, φ w} : Finset (Fin N')),
             ({mid {w, p₀}, mid {w, p₁}, φ p₁} : Finset (Fin N')),
             ({mid {w, p₀}, φ p₀, φ p₁} : Finset (Fin N'))]) := by
      intro T hT
      have hc3 := hL_card3 T hT
      rcases hArms T hT with ⟨h0, hemit⟩ | ⟨p₀, p₁, q, hTeq, he0, hn1, hn2, hemit⟩ |
          ⟨w, p₀, p₁, hTeq, he0, he1, hn2, hemit⟩
      · left
        refine ⟨h0, ?_, hemit⟩
        ext e; simp only [sp, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact h0 e
      · right; left
        rw [hTeq] at hc3
        rcases hNe_of_card3 hc3 with ⟨h01, h0q, h1q⟩
        refine ⟨p₀, p₁, q, h01, h0q, h1q, hTeq, he0, hn1, hn2, ?_, hemit⟩
        ext e
        simp only [sp, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨he_sp, he_sub⟩
          rw [hTeq] at he_sub
          rcases hSub2_of_card3 (hEspProps e he_sp).1 he_sub with rfl | rfl | rfl
          · rfl
          · exact absurd he_sp hn1
          · exact absurd he_sp hn2
        · rintro rfl
          exact ⟨he0, by rw [hTeq]; intro x hx; simp at hx ⊢; tauto⟩
      · right; right
        rw [hTeq] at hc3
        rcases hNe_of_card3 hc3 with ⟨hw0, hw1, h01⟩
        have hpair_ne : ({w, p₀} : Finset (Fin N)) ≠ {w, p₁} := by
          intro heq
          have hp₀ : p₀ ∈ ({w, p₁} : Finset (Fin N)) := heq ▸ (by simp)
          rcases Finset.mem_insert.mp hp₀ with h | h
          · exact hw0 h.symm
          · exact h01 (Finset.mem_singleton.mp h)
        refine ⟨w, p₀, p₁, hw0, hw1, h01, hTeq, he0, he1, hn2, hpair_ne, ?_, hemit⟩
        ext e
        simp only [sp, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨he_sp, he_sub⟩
          rw [hTeq] at he_sub
          rcases hSub2_of_card3 (hEspProps e he_sp).1 he_sub with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd he_sp hn2
        · rintro (rfl | rfl)
          · exact ⟨he0, by rw [hTeq]; intro x hx; simp at hx ⊢; tauto⟩
          · exact ⟨he1, by rw [hTeq]; intro x hx; simp at hx ⊢; tauto⟩

    
    have hEmitLenEq : ∀ T ∈ L, (emitTri T).length = 1 + (sp T).card := by
      intro T hT
      rcases hSpSpec T hT with ⟨_, hsp, hemit⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, hsp, hemit⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, hne, hsp, hemit⟩
      · rw [hemit, hsp]; simp
      · rw [hemit, hsp]; simp
      · rw [hemit, hsp, Finset.card_pair hne]; rfl

    have hTriCard_of_edge : ∀ e ∈ surf2Edges N L,
        (L.toFinset.filter (fun T => e ⊆ T)).card = 2 := by
      intro e he
      have hflt_eq : (L.filter (fun T => decide (e ⊆ T))).toFinset =
          L.toFinset.filter (fun T => e ⊆ T) := by
        ext T; simp
      rw [← hflt_eq, List.toFinset_card_of_nodup (hL_nodup.filter _)]
      exact hL_edge2 e he

    have hSumSpCard : ∑ T ∈ L.toFinset, (sp T).card = 2 * E_sp.card := by
      calc ∑ T ∈ L.toFinset, (sp T).card
          = ∑ T ∈ L.toFinset, ∑ e ∈ E_sp, (if e ⊆ T then (1 : ℕ) else 0) := by
              refine Finset.sum_congr rfl fun T _ => ?_
              dsimp only [sp]
              rw [Finset.card_filter]
        _ = ∑ e ∈ E_sp, ∑ T ∈ L.toFinset, (if e ⊆ T then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ e ∈ E_sp, (L.toFinset.filter (fun T => e ⊆ T)).card := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.card_filter]
        _ = ∑ _e ∈ E_sp, 2 :=
              Finset.sum_congr rfl fun e he => hTriCard_of_edge e (hEsp_sub he)
        _ = 2 * E_sp.card := by simp [Nat.mul_comm]

    have hFaceCount : lkTris.length = L.length + 2 * E_sp.card := by
      dsimp only [lkTris]
      rw [List.length_flatMap, hNodupSumToFinset hL_nodup]
      have hcongr : ∑ x ∈ L.toFinset, (emitTri x).length =
          ∑ x ∈ L.toFinset, (1 + (sp x).card) :=
        Finset.sum_congr rfl fun T hT => hEmitLenEq T (List.mem_toFinset.mp hT)
      rw [hcongr, Finset.sum_add_distrib, hSumSpCard]
      simp [List.toFinset_card_of_nodup hL_nodup]

    
    have hVertsSubdivEq :
        surf2Verts N' lkTris = (surf2Verts N L).image φ ∪ E_sp.image mid := by
      ext v'
      simp only [surf2Verts, lkTris, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_flatMap, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨f', ⟨T, hT, hf'⟩, hv'f'⟩
        rcases hSpSpec T hT with ⟨_, _, hemit⟩ |
            ⟨p₀, p₁, q, _, _, _, hTeq, he0, _, _, _, hemit⟩ |
            ⟨w, p₀, p₁, _, _, _, hTeq, he0, he1, _, _, _, hemit⟩
        · rw [hemit, List.mem_singleton] at hf'
          subst hf'
          rcases Finset.mem_image.mp hv'f' with ⟨x, hxT, rfl⟩
          exact Or.inl ⟨x, ⟨T, hT, hxT⟩, rfl⟩
        · rw [hemit] at hf'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
          rcases hf' with rfl | rfl <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
          · rcases hv'f' with rfl | rfl | rfl
            · exact Or.inr ⟨{p₀, p₁}, he0, rfl⟩
            · exact Or.inl ⟨p₀, ⟨T, hT, by rw [hTeq]; simp⟩, rfl⟩
            · exact Or.inl ⟨q, ⟨T, hT, by rw [hTeq]; simp⟩, rfl⟩
          · rcases hv'f' with rfl | rfl | rfl
            · exact Or.inr ⟨{p₀, p₁}, he0, rfl⟩
            · exact Or.inl ⟨p₁, ⟨T, hT, by rw [hTeq]; simp⟩, rfl⟩
            · exact Or.inl ⟨q, ⟨T, hT, by rw [hTeq]; simp⟩, rfl⟩
        · rw [hemit] at hf'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
          rcases hf' with rfl | rfl | rfl <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
          · rcases hv'f' with rfl | rfl | rfl
            · exact Or.inr ⟨{w, p₀}, he0, rfl⟩
            · exact Or.inr ⟨{w, p₁}, he1, rfl⟩
            · exact Or.inl ⟨w, ⟨T, hT, by rw [hTeq]; simp⟩, rfl⟩
          · rcases hv'f' with rfl | rfl | rfl
            · exact Or.inr ⟨{w, p₀}, he0, rfl⟩
            · exact Or.inr ⟨{w, p₁}, he1, rfl⟩
            · exact Or.inl ⟨p₁, ⟨T, hT, by rw [hTeq]; simp⟩, rfl⟩
          · rcases hv'f' with rfl | rfl | rfl
            · exact Or.inr ⟨{w, p₀}, he0, rfl⟩
            · exact Or.inl ⟨p₀, ⟨T, hT, by rw [hTeq]; simp⟩, rfl⟩
            · exact Or.inl ⟨p₁, ⟨T, hT, by rw [hTeq]; simp⟩, rfl⟩
      · rintro (⟨x, ⟨T, hT, hxT⟩, rfl⟩ | ⟨e, he, rfl⟩)
        · rcases hSpSpec T hT with ⟨_, _, hemit⟩ |
              ⟨p₀, p₁, q, _, _, _, hTeq, _, _, _, _, hemit⟩ |
              ⟨w, p₀, p₁, _, _, _, hTeq, _, _, _, _, _, hemit⟩
          · exact ⟨T.image φ, ⟨T, hT, by rw [hemit]; simp⟩, Finset.mem_image_of_mem φ hxT⟩
          · rw [hTeq] at hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
            rcases hxT with rfl | rfl | rfl
            · exact ⟨{mid {x, p₁}, φ x, φ q}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩
            · exact ⟨{mid {p₀, x}, φ x, φ q}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩
            · exact ⟨{mid {p₀, p₁}, φ p₀, φ x}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩
          · rw [hTeq] at hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
            rcases hxT with rfl | rfl | rfl
            · exact ⟨{mid {x, p₀}, mid {x, p₁}, φ x}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩
            · exact ⟨{mid {w, x}, φ x, φ p₁}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩
            · exact ⟨{mid {w, p₀}, mid {w, x}, φ x}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩
        · obtain ⟨_, _, T, hT, heT⟩ := hEspProps e he
          have he_spT : e ∈ sp T := Finset.mem_filter.mpr ⟨he, heT⟩
          rcases hSpSpec T hT with ⟨h0, _, _⟩ |
              ⟨p₀, p₁, q, _, _, _, _, _, _, _, hsp, hemit⟩ |
              ⟨w, p₀, p₁, _, _, _, _, _, _, _, _, hsp, hemit⟩
          · exact absurd heT (h0 e he)
          · rw [hsp, Finset.mem_singleton] at he_spT
            subst he_spT
            exact ⟨{mid {p₀, p₁}, φ p₀, φ q}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩
          · rw [hsp, Finset.mem_insert, Finset.mem_singleton] at he_spT
            rcases he_spT with rfl | rfl
            · exact ⟨{mid {w, p₀}, mid {w, p₁}, φ w}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩
            · exact ⟨{mid {w, p₀}, mid {w, p₁}, φ w}, ⟨T, hT, by rw [hemit]; simp⟩, by simp⟩

    have hVertCount :
        (surf2Verts N' lkTris).card = (surf2Verts N L).card + E_sp.card := by
      have hDisj : Disjoint ((surf2Verts N L).image φ) (E_sp.image mid) := by
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        rcases Finset.mem_image.mp ha₁ with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp ha₂ with ⟨e, he, hme⟩
        exact hDisj_pm x hx e he hme.symm
      rw [hVertsSubdivEq, Finset.card_union_of_disjoint hDisj,
          Finset.card_image_of_injOn (fun x hx y hy h => hPhi_inj x hx y hy h),
          Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ h => hMid_inj e₁ he₁ e₂ he₂ h)]

    
    obtain ⟨supp2, hSupp2_phi, hSupp2_mid⟩ :
        ∃ supp2 : Fin N' → Finset (Fin N),
          (∀ x ∈ surf2Verts N L, supp2 (φ x) = {x}) ∧
          (∀ e ∈ E_sp, supp2 (mid e) = e) := by
      classical
      let s2 : Fin N' → Finset (Fin N) := fun v' =>
        if hx : ∃ x ∈ surf2Verts N L, φ x = v' then {Classical.choose hx}
        else if he : ∃ e ∈ E_sp, mid e = v' then Classical.choose he
        else ∅
      refine ⟨s2, ?_, ?_⟩
      · intro x hx
        have hex : ∃ y ∈ surf2Verts N L, φ y = φ x := ⟨x, hx, rfl⟩
        dsimp only [s2]
        rw [dif_pos hex]
        congr 1
        exact hPhi_inj _ (Classical.choose_spec hex).1 x hx (Classical.choose_spec hex).2
      · intro e he
        have hnex : ¬ ∃ x ∈ surf2Verts N L, φ x = mid e := by
          rintro ⟨x, hx, hxe⟩
          exact hDisj_pm x hx e he hxe
        have hee : ∃ e' ∈ E_sp, mid e' = mid e := ⟨e, he, rfl⟩
        dsimp only [s2]
        rw [dif_neg hnex, dif_pos hee]
        exact hMid_inj _ (Classical.choose_spec hee).1 e he (Classical.choose_spec hee).2

    have hEmitBiU : ∀ T ∈ L, ∀ f' ∈ emitTri T,
        f'.card = 3 ∧ f'.biUnion supp2 = T := by
      intro T hT f' hf'
      have hTV := hTriSubV T hT
      rcases hSpSpec T hT with ⟨_, _, hemit⟩ |
          ⟨p₀, p₁, q, h01, h0q, h1q, hTeq, he0, _, _, _, hemit⟩ |
          ⟨w, p₀, p₁, hw0, hw1, h01, hTeq, he0, he1, _, hpair_ne, _, hemit⟩
      · rw [hemit, List.mem_singleton] at hf'
        subst hf'
        refine ⟨(Finset.card_image_of_injOn
          (fun x hx y hy h => hPhi_inj x (hTV hx) y (hTV hy) h)).trans (hL_card3 T hT), ?_⟩
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hxT, rfl⟩, hz⟩
          rw [hSupp2_phi x (hTV hxT), Finset.mem_singleton] at hz
          exact hz ▸ hxT
        · intro hzT
          exact ⟨φ z, ⟨z, hzT, rfl⟩, by rw [hSupp2_phi z (hTV hzT)]; simp⟩
      · have hp₀V : p₀ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hp₁V : p₁ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hqV : q ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        rw [hemit] at hf'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
        rcases hf' with rfl | rfl
        · refine ⟨hCard3_of_ne (hDisj_pm p₀ hp₀V _ he0).symm
              (hDisj_pm q hqV _ he0).symm (fun h => h0q (hPhi_inj p₀ hp₀V q hqV h)), ?_⟩
          rw [hBiU3, hSupp2_mid _ he0, hSupp2_phi p₀ hp₀V, hSupp2_phi q hqV, hTeq]
          ext z; simp; try tauto
        · refine ⟨hCard3_of_ne (hDisj_pm p₁ hp₁V _ he0).symm
              (hDisj_pm q hqV _ he0).symm (fun h => h1q (hPhi_inj p₁ hp₁V q hqV h)), ?_⟩
          rw [hBiU3, hSupp2_mid _ he0, hSupp2_phi p₁ hp₁V, hSupp2_phi q hqV, hTeq]
          ext z; simp; try tauto
      · have hwV : w ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hp₀V : p₀ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hp₁V : p₁ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hmid_ne : mid {w, p₀} ≠ mid {w, p₁} :=
          fun h => hpair_ne (hMid_inj _ he0 _ he1 h)
        rw [hemit] at hf'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
        rcases hf' with rfl | rfl | rfl
        · refine ⟨hCard3_of_ne hmid_ne (hDisj_pm w hwV _ he0).symm
              (hDisj_pm w hwV _ he1).symm, ?_⟩
          rw [hBiU3, hSupp2_mid _ he0, hSupp2_mid _ he1, hSupp2_phi w hwV, hTeq]
          ext z; simp; try tauto
        · refine ⟨hCard3_of_ne hmid_ne (hDisj_pm p₁ hp₁V _ he0).symm
              (hDisj_pm p₁ hp₁V _ he1).symm, ?_⟩
          rw [hBiU3, hSupp2_mid _ he0, hSupp2_mid _ he1, hSupp2_phi p₁ hp₁V, hTeq]
          ext z; simp; try tauto
        · refine ⟨hCard3_of_ne (hDisj_pm p₀ hp₀V _ he0).symm
              (hDisj_pm p₁ hp₁V _ he0).symm (fun h => h01 (hPhi_inj p₀ hp₀V p₁ hp₁V h)), ?_⟩
          rw [hBiU3, hSupp2_mid _ he0, hSupp2_phi p₀ hp₀V, hSupp2_phi p₁ hp₁V, hTeq]
          ext z; simp; try tauto

    have hSubEdgeCardDich : ∀ e' ∈ surf2Edges N' lkTris,
        (e'.biUnion supp2).card = 2 ∨ (e'.biUnion supp2).card = 3 := by
      intro e' he'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      rcases he' with ⟨he'2, f', hf', he'f'⟩
      rcases List.mem_flatMap.mp hf' with ⟨T, hT, hf'T⟩
      have hsubT : e'.biUnion supp2 ⊆ T := by
        rw [← (hEmitBiU T hT f' hf'T).2]
        exact hBiUSub supp2 he'f'
      have hle3 : (e'.biUnion supp2).card ≤ 3 :=
        (Finset.card_le_card hsubT).trans (le_of_eq (hL_card3 T hT))
      obtain ⟨u', v', hu'v', rfl⟩ := Finset.card_eq_two.mp he'2
      have hu'V : u' ∈ surf2Verts N' lkTris := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f', hf', he'f' (by simp)⟩
      have hv'V : v' ∈ surf2Verts N' lkTris := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f', hf', he'f' (by simp)⟩
      rw [hVertsSubdivEq] at hu'V hv'V
      have hge2 : 2 ≤ (({u', v'} : Finset (Fin N')).biUnion supp2).card := by
        rcases Finset.mem_union.mp hu'V with hu_phi | hu_mid
        · rcases Finset.mem_union.mp hv'V with hv_phi | hv_mid
          · rcases Finset.mem_image.mp hu_phi with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.mp hv_phi with ⟨y, hy, rfl⟩
            have hxy : x ≠ y := fun h => hu'v' (congrArg φ h)
            rw [hBiU2, hSupp2_phi x hx, hSupp2_phi y hy]
            have hun : ({x} : Finset (Fin N)) ∪ {y} = {x, y} := by ext z; simp
            rw [hun, Finset.card_pair hxy]
          · rcases Finset.mem_image.mp hv_mid with ⟨e₁, he₁, rfl⟩
            have hsub_e₁ : e₁ ⊆ ({u', mid e₁} : Finset (Fin N')).biUnion supp2 := by
              rw [hBiU2, hSupp2_mid e₁ he₁]
              exact Finset.subset_union_right
            exact (hEspProps e₁ he₁).1 ▸ Finset.card_le_card hsub_e₁
        · rcases Finset.mem_image.mp hu_mid with ⟨e₁, he₁, rfl⟩
          have hsub_e₁ : e₁ ⊆ ({mid e₁, v'} : Finset (Fin N')).biUnion supp2 := by
            rw [hBiU2, hSupp2_mid e₁ he₁]
            exact Finset.subset_union_left
          exact (hEspProps e₁ he₁).1 ▸ Finset.card_le_card hsub_e₁
      omega

    let E'_skel := (surf2Edges N' lkTris).filter (fun e' => (e'.biUnion supp2).card = 2)
    let E'_diag := (surf2Edges N' lkTris).filter (fun e' => (e'.biUnion supp2).card = 3)

    have hEdgeSplit :
        (surf2Edges N' lkTris).card = E'_skel.card + E'_diag.card := by
      have hUnion : E'_skel ∪ E'_diag = surf2Edges N' lkTris := by
        ext e'
        simp only [E'_skel, E'_diag, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro he'
          rcases hSubEdgeCardDich e' he' with h2 | h3
          · exact Or.inl ⟨he', h2⟩
          · exact Or.inr ⟨he', h3⟩
      have hDisj : Disjoint E'_skel E'_diag := by
        rw [Finset.disjoint_left]
        intro e' h2 h3
        have hc2 := (Finset.mem_filter.mp h2).2
        have hc3 := (Finset.mem_filter.mp h3).2
        omega
      rw [← hUnion, Finset.card_union_of_disjoint hDisj]

    
    have hSkelMaps : ∀ e' ∈ E'_skel, e'.biUnion supp2 ∈ surf2Edges N L := by
      intro e' he'
      rcases Finset.mem_filter.mp he' with ⟨he'E, hc2⟩
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'E ⊢
      rcases he'E with ⟨_, f', hf', he'f'⟩
      rcases List.mem_flatMap.mp hf' with ⟨T, hT, hf'T⟩
      refine ⟨hc2, T, hT, ?_⟩
      rw [← (hEmitBiU T hT f' hf'T).2]
      exact hBiUSub supp2 he'f'

    have hNoPhiSplitEdge : ∀ e ∈ E_sp, ∀ x y : Fin N, e = {x, y} →
        ({φ x, φ y} : Finset (Fin N')) ∉ surf2Edges N' lkTris := by
      intro e he x y he_xy hmem
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨_, f', hf', hsub_f'⟩
      rcases List.mem_flatMap.mp hf' with ⟨T, hT, hf'T⟩
      have hxV : x ∈ surf2Verts N L := (hEspProps e he).2.1 (by rw [he_xy]; simp)
      have hyV : y ∈ surf2Verts N L := (hEspProps e he).2.1 (by rw [he_xy]; simp)
      have he_sub_T : e ⊆ T := by
        rw [← (hEmitBiU T hT f' hf'T).2]
        have hbi : ({φ x, φ y} : Finset (Fin N')).biUnion supp2 = e := by
          rw [hBiU2, hSupp2_phi x hxV, hSupp2_phi y hyV, he_xy]
          ext z; simp
        rw [← hbi]
        exact hBiUSub supp2 hsub_f'
      have he_spT : e ∈ sp T := Finset.mem_filter.mpr ⟨he, he_sub_T⟩
      have hpx : φ x ∈ f' := hsub_f' (by simp)
      have hpy : φ y ∈ f' := hsub_f' (by simp)
      have hp_pair_sub : ∀ {a b : Fin N}, ({x, y} : Finset (Fin N)) = {a, b} →
          a ∈ surf2Verts N L → b ∈ surf2Verts N L → φ a ∈ f' ∧ φ b ∈ f' := by
        intro a b hab _ _
        have ha : a ∈ ({x, y} : Finset (Fin N)) := hab ▸ (by simp)
        have hb : b ∈ ({x, y} : Finset (Fin N)) := hab ▸ (by simp)
        constructor
        · rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hpx
          · exact Finset.mem_singleton.mp ha' ▸ hpy
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hpx
          · exact Finset.mem_singleton.mp hb' ▸ hpy
      rcases hSpSpec T hT with ⟨h0, _, _⟩ |
          ⟨p₀, p₁, q, h01, h0q, h1q, hTeq, he0, _, _, hsp, hemit⟩ |
          ⟨w, p₀, p₁, hw0, hw1, h01, hTeq, he0, he1, _, _, hsp, hemit⟩
      · exact h0 e he he_sub_T
      · rw [hsp, Finset.mem_singleton] at he_spT
        have hp0V : p₀ ∈ surf2Verts N L := hTriSubV T hT (by rw [hTeq]; simp)
        have hp1V : p₁ ∈ surf2Verts N L := hTriSubV T hT (by rw [hTeq]; simp)
        have hqV : q ∈ surf2Verts N L := hTriSubV T hT (by rw [hTeq]; simp)
        rcases hp_pair_sub (he_xy.symm.trans he_spT) hp0V hp1V with ⟨hp0_f, hp1_f⟩
        rw [hemit] at hf'T
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'T
        rcases hf'T with rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_f
          rcases hp1_f with h | h | h
          · exact hDisj_pm p₁ hp1V _ he0 h
          · exact h01 (hPhi_inj p₀ hp0V p₁ hp1V h.symm)
          · exact h1q (hPhi_inj p₁ hp1V q hqV h)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp0_f
          rcases hp0_f with h | h | h
          · exact hDisj_pm p₀ hp0V _ he0 h
          · exact h01 (hPhi_inj p₀ hp0V p₁ hp1V h)
          · exact h0q (hPhi_inj p₀ hp0V q hqV h)
      · have hwV : w ∈ surf2Verts N L := hTriSubV T hT (by rw [hTeq]; simp)
        have hp0V : p₀ ∈ surf2Verts N L := hTriSubV T hT (by rw [hTeq]; simp)
        have hp1V : p₁ ∈ surf2Verts N L := hTriSubV T hT (by rw [hTeq]; simp)
        rw [hsp, Finset.mem_insert, Finset.mem_singleton] at he_spT
        rw [hemit] at hf'T
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'T
        rcases he_spT with he_eq0 | he_eq1
        · rcases hp_pair_sub (he_xy.symm.trans he_eq0) hwV hp0V with ⟨hw_f, hp0_f⟩
          rcases hf'T with rfl | rfl | rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hp0_f
            rcases hp0_f with h | h | h
            · exact hDisj_pm p₀ hp0V _ he0 h
            · exact hDisj_pm p₀ hp0V _ he1 h
            · exact hw0 (hPhi_inj w hwV p₀ hp0V h.symm)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw_f
            rcases hw_f with h | h | h
            · exact hDisj_pm w hwV _ he0 h
            · exact hDisj_pm w hwV _ he1 h
            · exact hw1 (hPhi_inj w hwV p₁ hp1V h)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw_f
            rcases hw_f with h | h | h
            · exact hDisj_pm w hwV _ he0 h
            · exact hw0 (hPhi_inj w hwV p₀ hp0V h)
            · exact hw1 (hPhi_inj w hwV p₁ hp1V h)
        · rcases hp_pair_sub (he_xy.symm.trans he_eq1) hwV hp1V with ⟨hw_f, hp1_f⟩
          rcases hf'T with rfl | rfl | rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_f
            rcases hp1_f with h | h | h
            · exact hDisj_pm p₁ hp1V _ he0 h
            · exact hDisj_pm p₁ hp1V _ he1 h
            · exact hw1 (hPhi_inj w hwV p₁ hp1V h.symm)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw_f
            rcases hw_f with h | h | h
            · exact hDisj_pm w hwV _ he0 h
            · exact hDisj_pm w hwV _ he1 h
            · exact hw1 (hPhi_inj w hwV p₁ hp1V h)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw_f
            rcases hw_f with h | h | h
            · exact hDisj_pm w hwV _ he0 h
            · exact hw0 (hPhi_inj w hwV p₀ hp0V h)
            · exact hw1 (hPhi_inj w hwV p₁ hp1V h)

    have hSkelFiberCard : ∀ e ∈ surf2Edges N L,
        (E'_skel.filter (fun e' => e'.biUnion supp2 = e)).card =
          1 + (if e ∈ E_sp then 1 else 0) := by
      intro e he
      obtain ⟨he2, heV, T₀, hT₀, heT₀⟩ := hEdgeProps e he
      obtain ⟨x, y, hxy, he_xy⟩ := Finset.card_eq_two.mp he2
      have hxV : x ∈ surf2Verts N L := heV (by rw [he_xy]; simp)
      have hyV : y ∈ surf2Verts N L := heV (by rw [he_xy]; simp)
      have hpxy_ne : φ x ≠ φ y := fun h => hxy (hPhi_inj x hxV y hyV h)
      by_cases he_sp : e ∈ E_sp
      · rw [if_pos he_sp]
        have hSetEq : E'_skel.filter (fun e' => e'.biUnion supp2 = e) =
            {{mid e, φ x}, {mid e, φ y}} := by
          ext e'
          simp only [E'_skel, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨he'E, _⟩, hbi_eq⟩
            have he'2 : e'.card = 2 := (Finset.mem_filter.mp he'E).2.1
            have hf'_ex : ∃ f' ∈ lkTris, e' ⊆ f' := (Finset.mem_filter.mp he'E).2.2
            obtain ⟨u', v', hu'v', rfl⟩ := Finset.card_eq_two.mp he'2
            rcases hf'_ex with ⟨f', hf', hsub_f'⟩
            have hu'V : u' ∈ surf2Verts N' lkTris := by
              simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f', hf', hsub_f' (by simp)⟩
            have hv'V : v' ∈ surf2Verts N' lkTris := by
              simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f', hf', hsub_f' (by simp)⟩
            rw [hVertsSubdivEq] at hu'V hv'V
            rcases Finset.mem_union.mp hu'V with hu_phi | hu_mid <;>
              rcases Finset.mem_union.mp hv'V with hv_phi | hv_mid
            · exfalso
              rcases Finset.mem_image.mp hu_phi with ⟨x₁, hx₁, rfl⟩
              rcases Finset.mem_image.mp hv_phi with ⟨y₁, hy₁, rfl⟩
              rw [hBiU2, hSupp2_phi x₁ hx₁, hSupp2_phi y₁ hy₁] at hbi_eq
              have hpair : ({x₁, y₁} : Finset (Fin N)) = e := by
                rw [← hbi_eq]; ext z; simp
              have him : ({φ x₁, φ y₁} : Finset (Fin N')) = {φ x, φ y} := by
                have h1 : ({x₁, y₁} : Finset (Fin N)).image φ = ({x, y} : Finset (Fin N)).image φ := by
                  rw [hpair, he_xy]
                simpa using h1
              rw [him] at he'E
              exact hNoPhiSplitEdge e he_sp x y he_xy he'E
            · rcases Finset.mem_image.mp hu_phi with ⟨z₀, hz₀, rfl⟩
              rcases Finset.mem_image.mp hv_mid with ⟨e₁, he₁, rfl⟩
              have he₁_sub : e₁ ⊆ e := by
                rw [← hbi_eq, hBiU2, hSupp2_mid e₁ he₁]
                exact Finset.subset_union_right
              have he₁_eq : e₁ = e :=
                Finset.eq_of_subset_of_card_le he₁_sub (by rw [he2, (hEspProps e₁ he₁).1])
              subst he₁_eq
              have hz₀_in : z₀ ∈ ({x, y} : Finset (Fin N)) := by
                rw [← he_xy, ← hbi_eq, hBiU2, hSupp2_phi z₀ hz₀]; simp
              rcases Finset.mem_insert.mp hz₀_in with rfl | hz'
              · exact Or.inl (Finset.pair_comm _ _)
              · rw [Finset.mem_singleton.mp hz']
                exact Or.inr (Finset.pair_comm _ _)
            · rcases Finset.mem_image.mp hu_mid with ⟨e₁, he₁, rfl⟩
              rcases Finset.mem_image.mp hv_phi with ⟨z₀, hz₀, rfl⟩
              have he₁_sub : e₁ ⊆ e := by
                rw [← hbi_eq, hBiU2, hSupp2_mid e₁ he₁]
                exact Finset.subset_union_left
              have he₁_eq : e₁ = e :=
                Finset.eq_of_subset_of_card_le he₁_sub (by rw [he2, (hEspProps e₁ he₁).1])
              subst he₁_eq
              have hz₀_in : z₀ ∈ ({x, y} : Finset (Fin N)) := by
                rw [← he_xy, ← hbi_eq, hBiU2, hSupp2_phi z₀ hz₀]; simp
              rcases Finset.mem_insert.mp hz₀_in with rfl | hz'
              · exact Or.inl rfl
              · rw [Finset.mem_singleton.mp hz']
                exact Or.inr rfl
            · exfalso
              rcases Finset.mem_image.mp hu_mid with ⟨e₁, he₁, rfl⟩
              rcases Finset.mem_image.mp hv_mid with ⟨e₂, he₂, rfl⟩
              have he₁_eq : e₁ = e := Finset.eq_of_subset_of_card_le
                (by rw [← hbi_eq, hBiU2, hSupp2_mid e₁ he₁]; exact Finset.subset_union_left)
                (by rw [he2, (hEspProps e₁ he₁).1])
              have he₂_eq : e₂ = e := Finset.eq_of_subset_of_card_le
                (by rw [← hbi_eq, hBiU2, hSupp2_mid e₂ he₂]; exact Finset.subset_union_right)
                (by rw [he2, (hEspProps e₂ he₂).1])
              exact hu'v' (by rw [he₁_eq, he₂_eq])
          · have hHalfMem : ∀ z₀ ∈ e,
                (({mid e, φ z₀} : Finset (Fin N')) ∈ surf2Edges N' lkTris ∧
                  (({mid e, φ z₀} : Finset (Fin N')).biUnion supp2).card = 2) ∧
                  ({mid e, φ z₀} : Finset (Fin N')).biUnion supp2 = e := by
              intro z₀ hz₀
              have hz₀V : z₀ ∈ surf2Verts N L := heV hz₀
              have hbi : ({mid e, φ z₀} : Finset (Fin N')).biUnion supp2 = e := by
                rw [hBiU2, hSupp2_mid e he_sp, hSupp2_phi z₀ hz₀V]
                ext w; simp only [Finset.mem_union, Finset.mem_singleton]
                exact ⟨fun h => h.elim id (fun hw => hw ▸ hz₀), fun hw => Or.inl hw⟩
              refine ⟨⟨?_, by rw [hbi, he2]⟩, hbi⟩
              simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨Finset.card_pair (hDisj_pm z₀ hz₀V e he_sp).symm, ?_⟩
              have he_spT₀ : e ∈ sp T₀ := Finset.mem_filter.mpr ⟨he_sp, heT₀⟩
              rcases hSpSpec T₀ hT₀ with ⟨h0, _, _⟩ |
                  ⟨p₀, p₁, q, _, _, _, _, _, _, _, hsp, hemit⟩ |
                  ⟨w, p₀, p₁, _, _, _, _, _, _, _, _, hsp, hemit⟩
              · exact absurd heT₀ (h0 e he_sp)
              · rw [hsp, Finset.mem_singleton] at he_spT₀
                subst he_spT₀
                rcases Finset.mem_insert.mp hz₀ with rfl | hz'
                · exact ⟨{mid {z₀, p₁}, φ z₀, φ q},
                    List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                    by intro u hu; simp at hu ⊢; tauto⟩
                · rw [Finset.mem_singleton.mp hz']
                  exact ⟨{mid {p₀, p₁}, φ p₁, φ q},
                    List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                    by intro u hu; simp at hu ⊢; tauto⟩
              · rw [hsp, Finset.mem_insert, Finset.mem_singleton] at he_spT₀
                rcases he_spT₀ with rfl | rfl
                · rcases Finset.mem_insert.mp hz₀ with rfl | hz'
                  · exact ⟨{mid {z₀, p₀}, mid {z₀, p₁}, φ z₀},
                      List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                      by intro u hu; simp at hu ⊢; tauto⟩
                  · rw [Finset.mem_singleton.mp hz']
                    exact ⟨{mid {w, p₀}, φ p₀, φ p₁},
                      List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                      by intro u hu; simp at hu ⊢; tauto⟩
                · rcases Finset.mem_insert.mp hz₀ with rfl | hz'
                  · exact ⟨{mid {z₀, p₀}, mid {z₀, p₁}, φ z₀},
                      List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                      by intro u hu; simp at hu ⊢; tauto⟩
                  · rw [Finset.mem_singleton.mp hz']
                    exact ⟨{mid {w, p₀}, mid {w, p₁}, φ p₁},
                      List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                      by intro u hu; simp at hu ⊢; tauto⟩
            rintro (rfl | rfl)
            · exact hHalfMem x (by rw [he_xy]; simp)
            · exact hHalfMem y (by rw [he_xy]; simp)
        have hHalfNe : ({mid e, φ x} : Finset (Fin N')) ≠ {mid e, φ y} := by
          intro heq
          have hpx : φ x ∈ ({mid e, φ y} : Finset (Fin N')) := heq ▸ (by simp)
          rcases Finset.mem_insert.mp hpx with h | h
          · exact hDisj_pm x hxV e he_sp h
          · exact hpxy_ne (Finset.mem_singleton.mp h)
        rw [hSetEq, Finset.card_pair hHalfNe]
      · rw [if_neg he_sp, Nat.add_zero]
        have hSetEq : E'_skel.filter (fun e' => e'.biUnion supp2 = e) = {{φ x, φ y}} := by
          ext e'
          simp only [E'_skel, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨he'E, _⟩, hbi_eq⟩
            have he'2 : e'.card = 2 := (Finset.mem_filter.mp he'E).2.1
            have hf'_ex : ∃ f' ∈ lkTris, e' ⊆ f' := (Finset.mem_filter.mp he'E).2.2
            obtain ⟨u', v', _, rfl⟩ := Finset.card_eq_two.mp he'2
            rcases hf'_ex with ⟨f', hf', hsub_f'⟩
            have hu'V : u' ∈ surf2Verts N' lkTris := by
              simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f', hf', hsub_f' (by simp)⟩
            have hv'V : v' ∈ surf2Verts N' lkTris := by
              simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f', hf', hsub_f' (by simp)⟩
            rw [hVertsSubdivEq] at hu'V hv'V
            have hu_phi : u' ∈ (surf2Verts N L).image φ := by
              rcases Finset.mem_union.mp hu'V with h | h
              · exact h
              · exfalso
                rcases Finset.mem_image.mp h with ⟨e₁, he₁, rfl⟩
                have he₁_eq : e₁ = e := Finset.eq_of_subset_of_card_le
                  (by rw [← hbi_eq, hBiU2, hSupp2_mid e₁ he₁]; exact Finset.subset_union_left)
                  (by rw [he2, (hEspProps e₁ he₁).1])
                exact he_sp (he₁_eq ▸ he₁)
            have hv_phi : v' ∈ (surf2Verts N L).image φ := by
              rcases Finset.mem_union.mp hv'V with h | h
              · exact h
              · exfalso
                rcases Finset.mem_image.mp h with ⟨e₁, he₁, rfl⟩
                have he₁_eq : e₁ = e := Finset.eq_of_subset_of_card_le
                  (by rw [← hbi_eq, hBiU2, hSupp2_mid e₁ he₁]; exact Finset.subset_union_right)
                  (by rw [he2, (hEspProps e₁ he₁).1])
                exact he_sp (he₁_eq ▸ he₁)
            rcases Finset.mem_image.mp hu_phi with ⟨x₁, hx₁, rfl⟩
            rcases Finset.mem_image.mp hv_phi with ⟨y₁, hy₁, rfl⟩
            rw [hBiU2, hSupp2_phi x₁ hx₁, hSupp2_phi y₁ hy₁] at hbi_eq
            have hpair : ({x₁, y₁} : Finset (Fin N)) = {x, y} := by
              rw [← he_xy, ← hbi_eq]; ext z; simp
            have him : ({x₁, y₁} : Finset (Fin N)).image φ = ({x, y} : Finset (Fin N)).image φ := by
              rw [hpair]
            simpa using him
          · rintro rfl
            have hbi : ({φ x, φ y} : Finset (Fin N')).biUnion supp2 = e := by
              rw [hBiU2, hSupp2_phi x hxV, hSupp2_phi y hyV, he_xy]
              ext z; simp
            refine ⟨⟨?_, by rw [hbi, he2]⟩, hbi⟩
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Finset.card_pair hpxy_ne, ?_⟩
            rcases hSpSpec T₀ hT₀ with ⟨_, _, hemit⟩ |
                ⟨p₀, p₁, q, _, _, _, hTeq, he0, _, _, _, hemit⟩ |
                ⟨w, p₀, p₁, _, _, _, hTeq, he0, he1, _, _, _, hemit⟩
            · exact ⟨T₀.image φ, List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩, by
                intro u hu
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact Finset.mem_image_of_mem φ (heT₀ (by rw [he_xy]; simp))
                · rw [Finset.mem_singleton.mp hu']
                  exact Finset.mem_image_of_mem φ (heT₀ (by rw [he_xy]; simp))⟩
            · rw [hTeq] at heT₀
              rcases hSub2_of_card3 he2 heT₀ with he_eq | he_eq | he_eq
              · exact absurd (he_eq ▸ he0) he_sp
              · have him : ({φ x, φ y} : Finset (Fin N')) = {φ p₀, φ q} := by
                  have h1 : e.image φ = ({p₀, q} : Finset (Fin N)).image φ := by rw [he_eq]
                  rw [he_xy] at h1; simpa using h1
                rw [him]
                exact ⟨{mid {p₀, p₁}, φ p₀, φ q},
                  List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                  by intro u hu; simp at hu ⊢; tauto⟩
              · have him : ({φ x, φ y} : Finset (Fin N')) = {φ p₁, φ q} := by
                  have h1 : e.image φ = ({p₁, q} : Finset (Fin N)).image φ := by rw [he_eq]
                  rw [he_xy] at h1; simpa using h1
                rw [him]
                exact ⟨{mid {p₀, p₁}, φ p₁, φ q},
                  List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                  by intro u hu; simp at hu ⊢; tauto⟩
            · rw [hTeq] at heT₀
              rcases hSub2_of_card3 he2 heT₀ with he_eq | he_eq | he_eq
              · exact absurd (he_eq ▸ he0) he_sp
              · exact absurd (he_eq ▸ he1) he_sp
              · have him : ({φ x, φ y} : Finset (Fin N')) = {φ p₀, φ p₁} := by
                  have h1 : e.image φ = ({p₀, p₁} : Finset (Fin N)).image φ := by rw [he_eq]
                  rw [he_xy] at h1; simpa using h1
                rw [him]
                exact ⟨{mid {w, p₀}, φ p₀, φ p₁},
                  List.mem_flatMap.mpr ⟨T₀, hT₀, by rw [hemit]; simp⟩,
                  by intro u hu; simp at hu ⊢; tauto⟩
        rw [hSetEq]; simp

    have hSkelCount : E'_skel.card = (surf2Edges N L).card + E_sp.card := by
      rw [hCardFiberwise E'_skel (surf2Edges N L) (fun e' => e'.biUnion supp2) hSkelMaps]
      have hcongr : ∑ e ∈ surf2Edges N L, (E'_skel.filter (fun e' => e'.biUnion supp2 = e)).card =
          ∑ e ∈ surf2Edges N L, (1 + (if e ∈ E_sp then (1 : ℕ) else 0)) :=
        Finset.sum_congr rfl fun e he => hSkelFiberCard e he
      rw [hcongr, Finset.sum_add_distrib, ← Finset.card_filter]
      have hflt_sp : (surf2Edges N L).filter (fun e => e ∈ E_sp) = E_sp := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hEsp_sub h, h⟩⟩
      rw [hflt_sp]; simp

    
    have hDiagUniq : ∀ {e' : Finset (Fin N')} {T : Finset (Fin N)} {f' : Finset (Fin N')},
        (e'.biUnion supp2).card = 3 → T ∈ L → f' ∈ emitTri T → e' ⊆ f' →
        e'.biUnion supp2 = T := by
      intro e' T f' hc3 hT hf'T he'f'
      have hsub : e'.biUnion supp2 ⊆ T := by
        rw [← (hEmitBiU T hT f' hf'T).2]
        exact hBiUSub supp2 he'f'
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hL_card3 T hT, hc3])

    have hDiagMaps : ∀ e' ∈ E'_diag, e'.biUnion supp2 ∈ L.toFinset := by
      intro e' he'
      rcases Finset.mem_filter.mp he' with ⟨he'E, hc3⟩
      rcases (Finset.mem_filter.mp he'E).2.2 with ⟨f', hf', he'f'⟩
      rcases List.mem_flatMap.mp hf' with ⟨T, hT, hf'T⟩
      rw [hDiagUniq hc3 hT hf'T he'f']
      exact List.mem_toFinset.mpr hT

    have hDiagFiberCard : ∀ T ∈ L,
        (E'_diag.filter (fun e' => e'.biUnion supp2 = T)).card = (sp T).card := by
      intro T hT
      have hTV := hTriSubV T hT
      have hFibIff : ∀ e' : Finset (Fin N'),
          e' ∈ E'_diag.filter (fun e' => e'.biUnion supp2 = T) ↔
            (e'.card = 2 ∧ (e'.biUnion supp2).card = 3 ∧ ∃ f' ∈ emitTri T, e' ⊆ f') := by
        intro e'
        simp only [E'_diag, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨he'2, f', hf', he'f'⟩, hc3⟩, hbiT⟩
          rcases List.mem_flatMap.mp hf' with ⟨T₁, hT₁, hf'T₁⟩
          have hT₁_eq : T₁ = T := (hDiagUniq hc3 hT₁ hf'T₁ he'f').symm.trans hbiT
          subst hT₁_eq
          exact ⟨he'2, hc3, f', hf'T₁, he'f'⟩
        · rintro ⟨he'2, hc3, f', hf'T, he'f'⟩
          exact ⟨⟨⟨he'2, f', List.mem_flatMap.mpr ⟨T, hT, hf'T⟩, he'f'⟩, hc3⟩,
            hDiagUniq hc3 hT hf'T he'f'⟩
      rcases hSpSpec T hT with ⟨_, hsp, hemit⟩ |
          ⟨p₀, p₁, q, _, _, _, hTeq, he0, _, _, hsp, hemit⟩ |
          ⟨w, p₀, p₁, _, _, _, hTeq, he0, he1, _, hpair_ne, hsp, hemit⟩
      · have hEmpty : E'_diag.filter (fun e' => e'.biUnion supp2 = T) = ∅ := by
          ext e'
          rw [hFibIff]
          simp only [hemit, List.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro he'2 hc3 ⟨f', rfl, he'f'⟩
          obtain ⟨u', v', _, rfl⟩ := Finset.card_eq_two.mp he'2
          rcases Finset.mem_image.mp (he'f' (Finset.mem_insert_self u' {v'})) with ⟨x, hxT, rfl⟩
          rcases Finset.mem_image.mp
            (he'f' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))) with ⟨y, hyT, rfl⟩
          rw [hBiU2, hSupp2_phi x (hTV hxT), hSupp2_phi y (hTV hyT)] at hc3
          have hun : ({x} : Finset (Fin N)) ∪ {y} = {x, y} := by ext z; simp
          rw [hun] at hc3
          have := hCardLe2 x y
          omega
        rw [hEmpty, hsp]; simp
      · have hp0V : p₀ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hp1V : p₁ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hqV : q ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hSing : E'_diag.filter (fun e' => e'.biUnion supp2 = T) =
            {{mid {p₀, p₁}, φ q}} := by
          ext e'
          rw [hFibIff, Finset.mem_singleton]
          constructor
          · rintro ⟨he'2, hc3, f', hf'T, he'f'⟩
            rw [hemit] at hf'T
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'T
            rcases hf'T with rfl | rfl
            · rcases hSub2_of_card3 he'2 he'f' with rfl | rfl | rfl
              · rw [hBiU2, hSupp2_mid _ he0, hSupp2_phi p₀ hp0V] at hc3
                have hun : ({p₀, p₁} : Finset (Fin N)) ∪ {p₀} = {p₀, p₁} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 p₀ p₁; omega
              · rfl
              · rw [hBiU2, hSupp2_phi p₀ hp0V, hSupp2_phi q hqV] at hc3
                have hun : ({p₀} : Finset (Fin N)) ∪ {q} = {p₀, q} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 p₀ q; omega
            · rcases hSub2_of_card3 he'2 he'f' with rfl | rfl | rfl
              · rw [hBiU2, hSupp2_mid _ he0, hSupp2_phi p₁ hp1V] at hc3
                have hun : ({p₀, p₁} : Finset (Fin N)) ∪ {p₁} = {p₀, p₁} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 p₀ p₁; omega
              · rfl
              · rw [hBiU2, hSupp2_phi p₁ hp1V, hSupp2_phi q hqV] at hc3
                have hun : ({p₁} : Finset (Fin N)) ∪ {q} = {p₁, q} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 p₁ q; omega
          · rintro rfl
            have hbi : ({mid {p₀, p₁}, φ q} : Finset (Fin N')).biUnion supp2 = T := by
              rw [hBiU2, hSupp2_mid _ he0, hSupp2_phi q hqV, hTeq]
              ext z; simp; try tauto
            exact ⟨Finset.card_pair (hDisj_pm q hqV _ he0).symm,
              by rw [hbi, hL_card3 T hT],
              {mid {p₀, p₁}, φ p₀, φ q}, by rw [hemit]; simp,
              by intro u hu; simp at hu ⊢; tauto⟩
        rw [hSing, hsp]; simp
      · have hwV : w ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hp0V : p₀ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hp1V : p₁ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
        have hmid_ne : mid {w, p₀} ≠ mid {w, p₁} :=
          fun h => hpair_ne (hMid_inj _ he0 _ he1 h)
        have hPair : E'_diag.filter (fun e' => e'.biUnion supp2 = T) =
            {{mid {w, p₀}, mid {w, p₁}}, {mid {w, p₀}, φ p₁}} := by
          ext e'
          rw [hFibIff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨he'2, hc3, f', hf'T, he'f'⟩
            rw [hemit] at hf'T
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'T
            rcases hf'T with rfl | rfl | rfl
            · rcases hSub2_of_card3 he'2 he'f' with rfl | rfl | rfl
              · exact Or.inl rfl
              · rw [hBiU2, hSupp2_mid _ he0, hSupp2_phi w hwV] at hc3
                have hun : ({w, p₀} : Finset (Fin N)) ∪ {w} = {w, p₀} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 w p₀; omega
              · rw [hBiU2, hSupp2_mid _ he1, hSupp2_phi w hwV] at hc3
                have hun : ({w, p₁} : Finset (Fin N)) ∪ {w} = {w, p₁} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 w p₁; omega
            · rcases hSub2_of_card3 he'2 he'f' with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · rw [hBiU2, hSupp2_mid _ he1, hSupp2_phi p₁ hp1V] at hc3
                have hun : ({w, p₁} : Finset (Fin N)) ∪ {p₁} = {w, p₁} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 w p₁; omega
            · rcases hSub2_of_card3 he'2 he'f' with rfl | rfl | rfl
              · rw [hBiU2, hSupp2_mid _ he0, hSupp2_phi p₀ hp0V] at hc3
                have hun : ({w, p₀} : Finset (Fin N)) ∪ {p₀} = {w, p₀} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 w p₀; omega
              · exact Or.inr rfl
              · rw [hBiU2, hSupp2_phi p₀ hp0V, hSupp2_phi p₁ hp1V] at hc3
                have hun : ({p₀} : Finset (Fin N)) ∪ {p₁} = {p₀, p₁} := by ext z; simp; try tauto
                rw [hun] at hc3; have := hCardLe2 p₀ p₁; omega
          · rintro (rfl | rfl)
            · have hbi : ({mid {w, p₀}, mid {w, p₁}} : Finset (Fin N')).biUnion supp2 = T := by
                rw [hBiU2, hSupp2_mid _ he0, hSupp2_mid _ he1, hTeq]
                ext z; simp; try tauto
              exact ⟨Finset.card_pair hmid_ne, by rw [hbi, hL_card3 T hT],
                {mid {w, p₀}, mid {w, p₁}, φ w}, by rw [hemit]; simp,
                by intro u hu; simp at hu ⊢; tauto⟩
            · have hbi : ({mid {w, p₀}, φ p₁} : Finset (Fin N')).biUnion supp2 = T := by
                rw [hBiU2, hSupp2_mid _ he0, hSupp2_phi p₁ hp1V, hTeq]
                ext z; simp; try tauto
              exact ⟨Finset.card_pair (hDisj_pm p₁ hp1V _ he0).symm, by rw [hbi, hL_card3 T hT],
                {mid {w, p₀}, mid {w, p₁}, φ p₁}, by rw [hemit]; simp,
                by intro u hu; simp at hu ⊢; tauto⟩
        have hDiagNe : ({mid {w, p₀}, mid {w, p₁}} : Finset (Fin N')) ≠ {mid {w, p₀}, φ p₁} := by
          intro heq
          have hm1 : mid {w, p₁} ∈ ({mid {w, p₀}, φ p₁} : Finset (Fin N')) := heq ▸ (by simp)
          rcases Finset.mem_insert.mp hm1 with h | h
          · exact hmid_ne h.symm
          · exact hDisj_pm p₁ hp1V _ he1 (Finset.mem_singleton.mp h).symm
        rw [hPair, hsp, Finset.card_pair hDiagNe, Finset.card_pair hpair_ne]

    have hDiagCount : E'_diag.card = 2 * E_sp.card := by
      rw [hCardFiberwise E'_diag L.toFinset (fun e' => e'.biUnion supp2) hDiagMaps]
      have hcongr : ∑ T ∈ L.toFinset, (E'_diag.filter (fun e' => e'.biUnion supp2 = T)).card =
          ∑ T ∈ L.toFinset, (sp T).card :=
        Finset.sum_congr rfl fun T hT => hDiagFiberCard T (List.mem_toFinset.mp hT)
      rw [hcongr, hSumSpCard]

    have hEulerSubdiv :
        ((surf2Verts N' lkTris).card : ℤ) - ((surf2Edges N' lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 2 := by
      rw [hVertCount, hEdgeSplit, hSkelCount, hDiagCount, hFaceCount]
      push_cast
      linarith

    
    
    have hTriPairConn : ∀ T ∈ L, ∀ f₁ ∈ emitTri T, ∀ f₂ ∈ emitTri T,
        ∀ u' ∈ f₁, ∀ v' ∈ f₂,
          Relation.ReflTransGen (fun a b => ∃ c ∈ lkTris, a ∈ c ∧ b ∈ c) u' v' := by
      intro T hT f₁ hf₁ f₂ hf₂ u' hu' v' hv'
      rcases hSpSpec T hT with ⟨_, _, hemit⟩ |
          ⟨p₀, p₁, q, _, _, _, _, _, _, _, _, hemit⟩ |
          ⟨w, p₀, p₁, _, _, _, _, _, _, _, _, _, hemit⟩
      · rw [hemit, List.mem_singleton] at hf₁ hf₂
        subst hf₁; subst hf₂
        exact Relation.ReflTransGen.single
          ⟨T.image φ, List.mem_flatMap.mpr ⟨T, hT, by rw [hemit]; simp⟩, hu', hv'⟩
      · have hm1 : mid {p₀, p₁} ∈ f₁ := by
          rw [hemit] at hf₁
          rcases List.mem_cons.mp hf₁ with rfl | hf₁'
          · simp
          · rw [List.mem_singleton.mp hf₁']; simp
        have hm2 : mid {p₀, p₁} ∈ f₂ := by
          rw [hemit] at hf₂
          rcases List.mem_cons.mp hf₂ with rfl | hf₂'
          · simp
          · rw [List.mem_singleton.mp hf₂']; simp
        exact (Relation.ReflTransGen.single
          ⟨f₁, List.mem_flatMap.mpr ⟨T, hT, hf₁⟩, hu', hm1⟩).trans
          (Relation.ReflTransGen.single
            ⟨f₂, List.mem_flatMap.mpr ⟨T, hT, hf₂⟩, hm2, hv'⟩)
      · have hm1 : mid {w, p₀} ∈ f₁ := by
          rw [hemit] at hf₁
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf₁
          rcases hf₁ with rfl | rfl | rfl <;> simp
        have hm2 : mid {w, p₀} ∈ f₂ := by
          rw [hemit] at hf₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf₂
          rcases hf₂ with rfl | rfl | rfl <;> simp
        exact (Relation.ReflTransGen.single
          ⟨f₁, List.mem_flatMap.mpr ⟨T, hT, hf₁⟩, hu', hm1⟩).trans
          (Relation.ReflTransGen.single
            ⟨f₂, List.mem_flatMap.mpr ⟨T, hT, hf₂⟩, hm2, hv'⟩)

    have hPhiInEmit : ∀ T ∈ L, ∀ x ∈ T, ∃ f' ∈ emitTri T, φ x ∈ f' := by
      intro T hT x hxT
      rcases hSpSpec T hT with ⟨_, _, hemit⟩ |
          ⟨p₀, p₁, q, _, _, _, hTeq, _, _, _, _, hemit⟩ |
          ⟨w, p₀, p₁, _, _, _, hTeq, _, _, _, _, _, hemit⟩
      · exact ⟨T.image φ, by rw [hemit]; simp, Finset.mem_image_of_mem φ hxT⟩
      · rw [hTeq] at hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl
        · exact ⟨{mid {x, p₁}, φ x, φ q}, by rw [hemit]; simp, by simp⟩
        · exact ⟨{mid {p₀, x}, φ x, φ q}, by rw [hemit]; simp, by simp⟩
        · exact ⟨{mid {p₀, p₁}, φ p₀, φ x}, by rw [hemit]; simp, by simp⟩
      · rw [hTeq] at hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl
        · exact ⟨{mid {x, p₀}, mid {x, p₁}, φ x}, by rw [hemit]; simp, by simp⟩
        · exact ⟨{mid {w, x}, φ x, φ p₁}, by rw [hemit]; simp, by simp⟩
        · exact ⟨{mid {w, p₀}, mid {w, x}, φ x}, by rw [hemit]; simp, by simp⟩

    have hConn2DSubdiv : IsSimpleGraphConn (surf2Verts N' lkTris) lkTris := by
      rcases hConn with ⟨⟨x₀, hx₀⟩, hWalkL⟩
      have hPhiWalk : ∀ x ∈ surf2Verts N L,
          Relation.ReflTransGen (fun a b => ∃ c ∈ lkTris, a ∈ c ∧ b ∈ c) (φ x) (φ x₀) := by
        intro x hx
        have hw := hWalkL x₀ hx₀ x hx
        clear hx
        refine hRTG_symm ?_
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨T, hT, haT, hbT⟩
          obtain ⟨f₁, hf₁, hpa⟩ := hPhiInEmit T hT _ haT
          obtain ⟨f₂, hf₂, hpb⟩ := hPhiInEmit T hT _ hbT
          exact ih.trans (hTriPairConn T hT f₁ hf₁ f₂ hf₂ _ hpa _ hpb)
      refine hConn_of_hub (φ x₀)
        (by rw [hVertsSubdivEq]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ hx₀))
        fun v' hv' => ?_
      rw [hVertsSubdivEq] at hv'
      rcases Finset.mem_union.mp hv' with hv_phi | hv_mid
      · rcases Finset.mem_image.mp hv_phi with ⟨x, hx, rfl⟩
        exact hPhiWalk x hx
      · rcases Finset.mem_image.mp hv_mid with ⟨e, he, rfl⟩
        obtain ⟨he2, heV, T, hT, heT⟩ := hEspProps e he
        obtain ⟨a, _, _, he_ay⟩ := Finset.card_eq_two.mp he2
        have haT : a ∈ T := heT (by rw [he_ay]; simp)
        have haV : a ∈ surf2Verts N L := heV (by rw [he_ay]; simp)
        obtain ⟨f₂, hf₂, hpa⟩ := hPhiInEmit T hT a haT
        have he_spT : e ∈ sp T := Finset.mem_filter.mpr ⟨he, heT⟩
        have hf₁_ex : ∃ f₁ ∈ emitTri T, mid e ∈ f₁ := by
          rcases hSpSpec T hT with ⟨h0, _, _⟩ |
              ⟨p₀, p₁, q, _, _, _, _, _, _, _, hsp, hemit⟩ |
              ⟨w, p₀, p₁, _, _, _, _, _, _, _, _, hsp, hemit⟩
          · exact absurd heT (h0 e he)
          · rw [hsp, Finset.mem_singleton] at he_spT
            subst he_spT
            exact ⟨{mid {p₀, p₁}, φ p₀, φ q}, by rw [hemit]; simp, by simp⟩
          · rw [hsp, Finset.mem_insert, Finset.mem_singleton] at he_spT
            rcases he_spT with rfl | rfl <;>
              exact ⟨{mid {w, p₀}, mid {w, p₁}, φ w}, by rw [hemit]; simp, by simp⟩
        obtain ⟨f₁, hf₁, hme⟩ := hf₁_ex
        exact (hTriPairConn T hT f₁ hf₁ f₂ hf₂ _ hme _ hpa).trans (hPhiWalk a haV)

    
    refine ⟨hEulerSubdiv, hConn2DSubdiv, fun v' hv' => ?_⟩
    intro lkEdges lkVerts
    have hMemLkEdges : ∀ {T : Finset (Fin N)} {f' : Finset (Fin N')},
        T ∈ L → f' ∈ emitTri T → v' ∈ f' → f' \ {v'} ∈ lkEdges := by
      intro T f' hT hf' hv'f'
      exact List.mem_map.mpr ⟨f', List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨T, hT, hf'⟩, decide_eq_true hv'f'⟩, rfl⟩
    have hMemLkVerts : ∀ {s : Finset (Fin N')} {u' : Fin N'},
        s ∈ lkEdges → u' ∈ s → u' ∈ lkVerts := by
      intro s u' hs hu'
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s, hs, hu'⟩
    have hStepLk : ∀ {s : Finset (Fin N')} {a' b' : Fin N'},
        s ∈ lkEdges → a' ∈ s → b' ∈ s →
        Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) a' b' :=
      fun hs ha hb => Relation.ReflTransGen.single ⟨_, hs, ha, hb⟩

    rw [hVertsSubdivEq] at hv'
    rcases Finset.mem_union.mp hv' with hv_phi | hv_mid
    · 
      rcases Finset.mem_image.mp hv_phi with ⟨x, hxV, hv'_eq⟩
      let lkEdges_x := (L.filter (fun T => decide (x ∈ T))).map (fun T => T \ {x})
      let lkVerts_x := Finset.univ.filter (fun q => ∃ s ∈ lkEdges_x, q ∈ s)
      rcases (hL_vlinks x hxV).1 with ⟨⟨q₀, hq₀⟩, hWalk_x⟩
      let ν : Fin N → Fin N' := fun q =>
        if ({x, q} : Finset (Fin N)) ∈ E_sp then mid {x, q} else φ q

      
      have hCornerWedge : ∀ T ∈ L, x ∈ T →
          (∀ q₁ ∈ T \ {x}, ∀ q₂ ∈ T \ {x},
            ν q₁ ∈ lkVerts ∧
            Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) (ν q₁) (ν q₂)) ∧
          (∀ f' ∈ emitTri T, v' ∈ f' → ∀ u' ∈ f' \ {v'},
            ∃ q ∈ T \ {x},
              Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) u' (ν q)) := by
        intro T hT hxT
        have hTV := hTriSubV T hT
        rcases hSpSpec T hT with ⟨h0, _, hemit⟩ |
            ⟨p₀, p₁, q_star, h01, h0q, h1q, hTeq, he0, hn1, hn2, _, hemit⟩ |
            ⟨w, p₀, p₁, hw0, hw1, h01, hTeq, he0, he1, hn2, hpair_ne, _, hemit⟩
        · 
          have hν_eq : ∀ q ∈ T \ {x}, ν q = φ q := by
            intro q hq
            have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
            have hnot : ({x, q} : Finset (Fin N)) ∉ E_sp := fun h =>
              h0 {x, q} h (by intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                              · exact hxT
                              · exact Finset.mem_singleton.mp hz' ▸ hqT)
            dsimp only [ν]; rw [if_neg hnot]
          have hf'_in : T.image φ ∈ emitTri T := by rw [hemit]; simp
          have hv'_in : v' ∈ T.image φ := hv'_eq ▸ Finset.mem_image_of_mem φ hxT
          have hs_mem : T.image φ \ {v'} ∈ lkEdges := hMemLkEdges hT hf'_in hv'_in
          have hmem_s : ∀ q ∈ T \ {x}, φ q ∈ T.image φ \ {v'} := by
            intro q hq
            rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqx⟩
            rw [Finset.mem_singleton] at hqx
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem φ hqT, ?_⟩
            rw [Finset.mem_singleton, ← hv'_eq]
            exact fun h => hqx (hPhi_inj q (hTV hqT) x hxV h)
          refine ⟨fun q₁ hq₁ q₂ hq₂ => ?_, fun f' hf' _ u' hu' => ?_⟩
          · rw [hν_eq q₁ hq₁, hν_eq q₂ hq₂]
            exact ⟨hMemLkVerts hs_mem (hmem_s q₁ hq₁),
              hStepLk hs_mem (hmem_s q₁ hq₁) (hmem_s q₂ hq₂)⟩
          · rw [hemit, List.mem_singleton] at hf'
            subst hf'
            rcases Finset.mem_sdiff.mp hu' with ⟨hu'_im, hu'_ne⟩
            rcases Finset.mem_image.mp hu'_im with ⟨q, hqT, rfl⟩
            have hq_sdiff : q ∈ T \ {x} := by
              refine Finset.mem_sdiff.mpr ⟨hqT, ?_⟩
              rw [Finset.mem_singleton]
              intro hqx; subst hqx
              exact hu'_ne (Finset.mem_singleton.mpr hv'_eq)
            exact ⟨q, hq_sdiff, by rw [hν_eq q hq_sdiff]⟩
        · 
          have hp0V : p₀ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hp1V : p₁ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hqV : q_star ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hx_cases : x = p₀ ∨ x = p₁ ∨ x = q_star := by
            rw [hTeq] at hxT
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hxT
          rcases hx_cases with rfl | rfl | rfl
          · 
            let f₁ : Finset (Fin N') := {mid {x, p₁}, φ x, φ q_star}
            have hf₁_in : f₁ ∈ emitTri T := by rw [hemit]; simp [f₁]
            have hv'_f₁ : v' ∈ f₁ := by rw [← hv'_eq]; simp [f₁]
            have hs₁ : f₁ \ {v'} ∈ lkEdges := hMemLkEdges hT hf₁_in hv'_f₁
            have hm_in : mid {x, p₁} ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₁], (hDisj_pm x hxV _ he0).symm⟩
            have hq_in : φ q_star ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₁], fun h => h0q (hPhi_inj x hxV q_star hqV h.symm)⟩
            have hν_p1 : ν p₁ = mid {x, p₁} := by dsimp [ν]; rw [if_pos he0]
            have hν_q : ν q_star = φ q_star := by dsimp [ν]; rw [if_neg hn1]
            have hν_in : ∀ q ∈ T \ {x}, ν q ∈ f₁ \ {v'} := by
              intro q hq
              rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqx⟩
              rw [hTeq] at hqT
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqT hqx
              rcases hqT with rfl | rfl | rfl
              · exact absurd rfl hqx
              · rw [hν_p1]; exact hm_in
              · rw [hν_q]; exact hq_in
            refine ⟨fun q₁ hq₁ q₂ hq₂ => ⟨hMemLkVerts hs₁ (hν_in q₁ hq₁),
                hStepLk hs₁ (hν_in q₁ hq₁) (hν_in q₂ hq₂)⟩,
              fun f' hf' hv'f' u' hu' => ?_⟩
            have hp1_sdiff : p₁ ∈ T \ {x} := by
              rw [hTeq, Finset.mem_sdiff, Finset.mem_singleton]
              exact ⟨by simp, h01.symm⟩
            rw [hemit] at hf'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl
            · exact ⟨p₁, hp1_sdiff, by rw [hν_p1]; exact hStepLk hs₁ hu' hm_in⟩
            · exfalso
              rw [← hv'_eq] at hv'f'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
              rcases hv'f' with h | h | h
              · exact hDisj_pm x hxV _ he0 h
              · exact h01 (hPhi_inj x hxV p₁ hp1V h)
              · exact h0q (hPhi_inj x hxV q_star hqV h)
          · 
            let f₂ : Finset (Fin N') := {mid {p₀, x}, φ x, φ q_star}
            have hf₂_in : f₂ ∈ emitTri T := by rw [hemit]; simp [f₂]
            have hv'_f₂ : v' ∈ f₂ := by rw [← hv'_eq]; simp [f₂]
            have hs₂ : f₂ \ {v'} ∈ lkEdges := hMemLkEdges hT hf₂_in hv'_f₂
            have hm_in : mid {p₀, x} ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₂], (hDisj_pm x hxV _ he0).symm⟩
            have hq_in : φ q_star ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₂], fun h => h1q (hPhi_inj x hxV q_star hqV h.symm)⟩
            have hν_p0 : ν p₀ = mid {p₀, x} := by
              dsimp [ν]; rw [Finset.pair_comm x p₀, if_pos he0]
            have hν_q : ν q_star = φ q_star := by dsimp [ν]; rw [if_neg hn2]
            have hν_in : ∀ q ∈ T \ {x}, ν q ∈ f₂ \ {v'} := by
              intro q hq
              rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqx⟩
              rw [hTeq] at hqT
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqT hqx
              rcases hqT with rfl | rfl | rfl
              · rw [hν_p0]; exact hm_in
              · exact absurd rfl hqx
              · rw [hν_q]; exact hq_in
            refine ⟨fun q₁ hq₁ q₂ hq₂ => ⟨hMemLkVerts hs₂ (hν_in q₁ hq₁),
                hStepLk hs₂ (hν_in q₁ hq₁) (hν_in q₂ hq₂)⟩,
              fun f' hf' hv'f' u' hu' => ?_⟩
            have hp0_sdiff : p₀ ∈ T \ {x} := by
              rw [hTeq, Finset.mem_sdiff, Finset.mem_singleton]
              exact ⟨by simp, h01⟩
            rw [hemit] at hf'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl
            · exfalso
              rw [← hv'_eq] at hv'f'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
              rcases hv'f' with h | h | h
              · exact hDisj_pm x hxV _ he0 h
              · exact h01 (hPhi_inj p₀ hp0V x hxV h.symm)
              · exact h1q (hPhi_inj x hxV q_star hqV h)
            · exact ⟨p₀, hp0_sdiff, by rw [hν_p0]; exact hStepLk hs₂ hu' hm_in⟩
          · 
            let f₁ : Finset (Fin N') := {mid {p₀, p₁}, φ p₀, φ x}
            let f₂ : Finset (Fin N') := {mid {p₀, p₁}, φ p₁, φ x}
            have hs₁ : f₁ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₁]) (by rw [← hv'_eq]; simp [f₁])
            have hs₂ : f₂ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₂]) (by rw [← hv'_eq]; simp [f₂])
            have hm_s₁ : mid {p₀, p₁} ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₁], (hDisj_pm x hxV _ he0).symm⟩
            have hm_s₂ : mid {p₀, p₁} ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₂], (hDisj_pm x hxV _ he0).symm⟩
            have hp0_s₁ : φ p₀ ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₁], fun h => h0q (hPhi_inj p₀ hp0V x hxV h)⟩
            have hp1_s₂ : φ p₁ ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₂], fun h => h1q (hPhi_inj p₁ hp1V x hxV h)⟩
            have hν_p0 : ν p₀ = φ p₀ := by
              dsimp [ν]; rw [Finset.pair_comm x p₀, if_neg hn1]
            have hν_p1 : ν p₁ = φ p₁ := by
              dsimp [ν]; rw [Finset.pair_comm x p₁, if_neg hn2]
            have hConnMid : ∀ q ∈ T \ {x},
                ν q ∈ lkVerts ∧
                Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c)
                  (ν q) (mid {p₀, p₁}) := by
              intro q hq
              rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqx⟩
              rw [hTeq] at hqT
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqT hqx
              rcases hqT with rfl | rfl | rfl
              · rw [hν_p0]; exact ⟨hMemLkVerts hs₁ hp0_s₁, hStepLk hs₁ hp0_s₁ hm_s₁⟩
              · rw [hν_p1]; exact ⟨hMemLkVerts hs₂ hp1_s₂, hStepLk hs₂ hp1_s₂ hm_s₂⟩
              · exact absurd rfl hqx
            refine ⟨fun q₁ hq₁ q₂ hq₂ => ⟨(hConnMid q₁ hq₁).1,
                (hConnMid q₁ hq₁).2.trans (hRTG_symm (hConnMid q₂ hq₂).2)⟩,
              fun f' hf' _ u' hu' => ?_⟩
            have hp0_sdiff : p₀ ∈ T \ {x} := by
              rw [hTeq, Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨by simp, h0q⟩
            rw [hemit] at hf'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl
            · exact ⟨p₀, hp0_sdiff, by rw [hν_p0]; exact hStepLk hs₁ hu' hp0_s₁⟩
            · exact ⟨p₀, hp0_sdiff, by
                rw [hν_p0]
                exact (hStepLk hs₂ hu' hm_s₂).trans (hStepLk hs₁ hm_s₁ hp0_s₁)⟩
        · 
          have hwV : w ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hp0V : p₀ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hp1V : p₁ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hmid_ne : mid {w, p₀} ≠ mid {w, p₁} :=
            fun h => hpair_ne (hMid_inj _ he0 _ he1 h)
          have hx_cases : x = w ∨ x = p₀ ∨ x = p₁ := by
            rw [hTeq] at hxT
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hxT
          rcases hx_cases with rfl | rfl | rfl
          · 
            let f₁ : Finset (Fin N') := {mid {x, p₀}, mid {x, p₁}, φ x}
            have hs₁ : f₁ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₁]) (by rw [← hv'_eq]; simp [f₁])
            have hm0_s₁ : mid {x, p₀} ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₁], (hDisj_pm x hxV _ he0).symm⟩
            have hm1_s₁ : mid {x, p₁} ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₁], (hDisj_pm x hxV _ he1).symm⟩
            have hν_p0 : ν p₀ = mid {x, p₀} := by dsimp [ν]; rw [if_pos he0]
            have hν_p1 : ν p₁ = mid {x, p₁} := by dsimp [ν]; rw [if_pos he1]
            have hν_in : ∀ q ∈ T \ {x}, ν q ∈ f₁ \ {v'} := by
              intro q hq
              rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqx⟩
              rw [hTeq] at hqT
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqT hqx
              rcases hqT with rfl | rfl | rfl
              · exact absurd rfl hqx
              · rw [hν_p0]; exact hm0_s₁
              · rw [hν_p1]; exact hm1_s₁
            refine ⟨fun q₁ hq₁ q₂ hq₂ => ⟨hMemLkVerts hs₁ (hν_in q₁ hq₁),
                hStepLk hs₁ (hν_in q₁ hq₁) (hν_in q₂ hq₂)⟩,
              fun f' hf' hv'f' u' hu' => ?_⟩
            have hp0_sdiff : p₀ ∈ T \ {x} := by
              rw [hTeq, Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨by simp, hw0.symm⟩
            rw [hemit] at hf'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl | rfl
            · exact ⟨p₀, hp0_sdiff, by rw [hν_p0]; exact hStepLk hs₁ hu' hm0_s₁⟩
            · exfalso
              rw [← hv'_eq] at hv'f'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
              rcases hv'f' with h | h | h
              · exact hDisj_pm x hxV _ he0 h
              · exact hDisj_pm x hxV _ he1 h
              · exact hw1 (hPhi_inj x hxV p₁ hp1V h)
            · exfalso
              rw [← hv'_eq] at hv'f'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
              rcases hv'f' with h | h | h
              · exact hDisj_pm x hxV _ he0 h
              · exact hw0 (hPhi_inj x hxV p₀ hp0V h)
              · exact hw1 (hPhi_inj x hxV p₁ hp1V h)
          · 
            let f₃ : Finset (Fin N') := {mid {w, x}, φ x, φ p₁}
            have hs₃ : f₃ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₃]) (by rw [← hv'_eq]; simp [f₃])
            have hm0_s₃ : mid {w, x} ∈ f₃ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₃], (hDisj_pm x hxV _ he0).symm⟩
            have hp1_s₃ : φ p₁ ∈ f₃ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₃], fun h => h01 (hPhi_inj x hxV p₁ hp1V h.symm)⟩
            have hν_w : ν w = mid {w, x} := by
              dsimp [ν]; rw [Finset.pair_comm x w, if_pos he0]
            have hν_p1 : ν p₁ = φ p₁ := by dsimp [ν]; rw [if_neg hn2]
            have hν_in : ∀ q ∈ T \ {x}, ν q ∈ f₃ \ {v'} := by
              intro q hq
              rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqx⟩
              rw [hTeq] at hqT
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqT hqx
              rcases hqT with rfl | rfl | rfl
              · rw [hν_w]; exact hm0_s₃
              · exact absurd rfl hqx
              · rw [hν_p1]; exact hp1_s₃
            refine ⟨fun q₁ hq₁ q₂ hq₂ => ⟨hMemLkVerts hs₃ (hν_in q₁ hq₁),
                hStepLk hs₃ (hν_in q₁ hq₁) (hν_in q₂ hq₂)⟩,
              fun f' hf' hv'f' u' hu' => ?_⟩
            have hw_sdiff : w ∈ T \ {x} := by
              rw [hTeq, Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨by simp, hw0⟩
            rw [hemit] at hf'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl | rfl
            · exfalso
              rw [← hv'_eq] at hv'f'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
              rcases hv'f' with h | h | h
              · exact hDisj_pm x hxV _ he0 h
              · exact hDisj_pm x hxV _ he1 h
              · exact hw0 (hPhi_inj w hwV x hxV h.symm)
            · exfalso
              rw [← hv'_eq] at hv'f'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
              rcases hv'f' with h | h | h
              · exact hDisj_pm x hxV _ he0 h
              · exact hDisj_pm x hxV _ he1 h
              · exact h01 (hPhi_inj x hxV p₁ hp1V h)
            · exact ⟨w, hw_sdiff, by rw [hν_w]; exact hStepLk hs₃ hu' hm0_s₃⟩
          · 
            let f₂ : Finset (Fin N') := {mid {w, p₀}, mid {w, x}, φ x}
            let f₃ : Finset (Fin N') := {mid {w, p₀}, φ p₀, φ x}
            have hs₂ : f₂ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₂]) (by rw [← hv'_eq]; simp [f₂])
            have hs₃ : f₃ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₃]) (by rw [← hv'_eq]; simp [f₃])
            have hm0_s₂ : mid {w, p₀} ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₂], (hDisj_pm x hxV _ he0).symm⟩
            have hm1_s₂ : mid {w, x} ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₂], (hDisj_pm x hxV _ he1).symm⟩
            have hm0_s₃ : mid {w, p₀} ∈ f₃ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₃], (hDisj_pm x hxV _ he0).symm⟩
            have hp0_s₃ : φ p₀ ∈ f₃ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, ← hv'_eq]
              exact ⟨by simp [f₃], fun h => h01 (hPhi_inj p₀ hp0V x hxV h)⟩
            have hν_w : ν w = mid {w, x} := by
              dsimp [ν]; rw [Finset.pair_comm x w, if_pos he1]
            have hν_p0 : ν p₀ = φ p₀ := by
              dsimp [ν]; rw [Finset.pair_comm x p₀, if_neg hn2]
            have hConnM0 : ∀ q ∈ T \ {x},
                ν q ∈ lkVerts ∧
                Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c)
                  (ν q) (mid {w, p₀}) := by
              intro q hq
              rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqx⟩
              rw [hTeq] at hqT
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqT hqx
              rcases hqT with rfl | rfl | rfl
              · rw [hν_w]; exact ⟨hMemLkVerts hs₂ hm1_s₂, hStepLk hs₂ hm1_s₂ hm0_s₂⟩
              · rw [hν_p0]; exact ⟨hMemLkVerts hs₃ hp0_s₃, hStepLk hs₃ hp0_s₃ hm0_s₃⟩
              · exact absurd rfl hqx
            refine ⟨fun q₁ hq₁ q₂ hq₂ => ⟨(hConnM0 q₁ hq₁).1,
                (hConnM0 q₁ hq₁).2.trans (hRTG_symm (hConnM0 q₂ hq₂).2)⟩,
              fun f' hf' hv'f' u' hu' => ?_⟩
            have hp0_sdiff : p₀ ∈ T \ {x} := by
              rw [hTeq, Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨by simp, h01⟩
            rw [hemit] at hf'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl | rfl
            · exfalso
              rw [← hv'_eq] at hv'f'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
              rcases hv'f' with h | h | h
              · exact hDisj_pm x hxV _ he0 h
              · exact hDisj_pm x hxV _ he1 h
              · exact hw1 (hPhi_inj w hwV x hxV h.symm)
            · exact ⟨p₀, hp0_sdiff, by
                rw [hν_p0]
                exact (hStepLk hs₂ hu' hm0_s₂).trans (hStepLk hs₃ hm0_s₃ hp0_s₃)⟩
            · exact ⟨p₀, hp0_sdiff, by rw [hν_p0]; exact hStepLk hs₃ hu' hp0_s₃⟩

      have hNuWalk : ∀ q ∈ lkVerts_x,
          Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) (ν q) (ν q₀) := by
        intro q hq
        have hw := hWalk_x q₀ hq₀ q hq
        clear hq
        refine hRTG_symm ?_
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, ha_s, hb_s⟩
          rcases List.mem_map.mp hs with ⟨T, hT_flt, rfl⟩
          rcases List.mem_filter.mp hT_flt with ⟨hT, hxT_dec⟩
          exact ih.trans ((hCornerWedge T hT (of_decide_eq_true hxT_dec)).1 _ ha_s _ hb_s).2

      have hνq₀_mem : ν q₀ ∈ lkVerts := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₀
        rcases hq₀ with ⟨s₀, hs₀, hq₀_s₀⟩
        rcases List.mem_map.mp hs₀ with ⟨T₀, hT₀_flt, rfl⟩
        rcases List.mem_filter.mp hT₀_flt with ⟨hT₀, hxT₀_dec⟩
        exact ((hCornerWedge T₀ hT₀ (of_decide_eq_true hxT₀_dec)).1 q₀ hq₀_s₀ q₀ hq₀_s₀).1

      refine hConn_of_hub (ν q₀) hνq₀_mem fun u' hu' => ?_
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      rcases hu' with ⟨s', hs', hu'_s'⟩
      rcases List.mem_map.mp hs' with ⟨f', hf'_flt, rfl⟩
      rcases List.mem_filter.mp hf'_flt with ⟨hf'_lk, hv'f'_dec⟩
      rcases List.mem_flatMap.mp hf'_lk with ⟨T, hT, hf'T⟩
      have hv'f' : v' ∈ f' := of_decide_eq_true hv'f'_dec
      have hxT : x ∈ T := by
        rw [← (hEmitBiU T hT f' hf'T).2]
        exact Finset.mem_biUnion.mpr ⟨v', hv'f', by rw [← hv'_eq, hSupp2_phi x hxV]; simp⟩
      obtain ⟨q, hq_Tx, hu'_νq⟩ := (hCornerWedge T hT hxT).2 f' hf'T hv'f' u' hu'_s'
      have hq_lkx : q ∈ lkVerts_x := by
        simp only [lkVerts_x, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨T \ {x}, List.mem_map.mpr
          ⟨T, List.mem_filter.mpr ⟨hT, decide_eq_true hxT⟩, rfl⟩, hq_Tx⟩
      exact hu'_νq.trans (hNuWalk q hq_lkx)

    · 
      rcases Finset.mem_image.mp hv_mid with ⟨e, he_sp, hv'_eq⟩
      obtain ⟨he2, heV, T₀, hT₀, heT₀⟩ := hEspProps e he_sp
      obtain ⟨a, y, _, he_ay⟩ := Finset.card_eq_two.mp he2
      have ha_e : a ∈ e := by rw [he_ay]; simp

      
      have hMidWedge : ∀ T ∈ L, ∀ f' ∈ emitTri T, v' ∈ f' →
          φ a ∈ lkVerts ∧
          ∀ u' ∈ f' \ {v'},
            Relation.ReflTransGen (fun p q => ∃ c ∈ lkEdges, p ∈ c ∧ q ∈ c) u' (φ a) := by
        intro T hT f' hf'T hv'f'
        have hTV := hTriSubV T hT
        have he_sub_T : e ⊆ T := by
          rw [← (hEmitBiU T hT f' hf'T).2]
          intro z hz
          exact Finset.mem_biUnion.mpr ⟨v', hv'f', by rw [← hv'_eq, hSupp2_mid e he_sp]; exact hz⟩
        have he_spT : e ∈ sp T := Finset.mem_filter.mpr ⟨he_sp, he_sub_T⟩
        rcases hSpSpec T hT with ⟨h0, _, _⟩ |
            ⟨p₀, p₁, q, h01, h0q, h1q, hTeq, he0, _, _, hsp, hemit⟩ |
            ⟨w, p₀, p₁, hw0, hw1, h01, hTeq, he0, he1, _, hpair_ne, hsp, hemit⟩
        · exact absurd he_sub_T (h0 e he_sp)
        · rw [hsp, Finset.mem_singleton] at he_spT
          have hp0V : p₀ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hp1V : p₁ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hqV : q ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          let f₁ : Finset (Fin N') := {mid {p₀, p₁}, φ p₀, φ q}
          let f₂ : Finset (Fin N') := {mid {p₀, p₁}, φ p₁, φ q}
          have hv'_m : v' = mid {p₀, p₁} := by rw [← hv'_eq, he_spT]
          have hs₁ : f₁ \ {v'} ∈ lkEdges :=
            hMemLkEdges hT (by rw [hemit]; simp [f₁]) (by rw [hv'_m]; simp [f₁])
          have hs₂ : f₂ \ {v'} ∈ lkEdges :=
            hMemLkEdges hT (by rw [hemit]; simp [f₂]) (by rw [hv'_m]; simp [f₂])
          have hp0_s₁ : φ p₀ ∈ f₁ \ {v'} := by
            rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
            exact ⟨by simp [f₁], hDisj_pm p₀ hp0V _ he0⟩
          have hq_s₁ : φ q ∈ f₁ \ {v'} := by
            rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
            exact ⟨by simp [f₁], hDisj_pm q hqV _ he0⟩
          have hp1_s₂ : φ p₁ ∈ f₂ \ {v'} := by
            rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
            exact ⟨by simp [f₂], hDisj_pm p₁ hp1V _ he0⟩
          have hq_s₂ : φ q ∈ f₂ \ {v'} := by
            rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
            exact ⟨by simp [f₂], hDisj_pm q hqV _ he0⟩
          have ha_in : a = p₀ ∨ a = p₁ := by
            have hmem : a ∈ ({p₀, p₁} : Finset (Fin N)) := he_spT ▸ ha_e
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
          have hq_to_a : φ a ∈ lkVerts ∧
              Relation.ReflTransGen (fun p r => ∃ c ∈ lkEdges, p ∈ c ∧ r ∈ c) (φ q) (φ a) := by
            rcases ha_in with rfl | rfl
            · exact ⟨hMemLkVerts hs₁ hp0_s₁, hStepLk hs₁ hq_s₁ hp0_s₁⟩
            · exact ⟨hMemLkVerts hs₂ hp1_s₂, hStepLk hs₂ hq_s₂ hp1_s₂⟩
          refine ⟨hq_to_a.1, fun u' hu' => ?_⟩
          rw [hemit] at hf'T
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'T
          rcases hf'T with rfl | rfl
          · exact (hStepLk hs₁ hu' hq_s₁).trans hq_to_a.2
          · exact (hStepLk hs₂ hu' hq_s₂).trans hq_to_a.2
        · have hwV : w ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hp0V : p₀ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hp1V : p₁ ∈ surf2Verts N L := hTV (by rw [hTeq]; simp)
          have hmid_ne : mid {w, p₀} ≠ mid {w, p₁} :=
            fun h => hpair_ne (hMid_inj _ he0 _ he1 h)
          rw [hsp, Finset.mem_insert, Finset.mem_singleton] at he_spT
          rcases he_spT with he_eq0 | he_eq1
          · 
            have hv'_m : v' = mid {w, p₀} := by rw [← hv'_eq, he_eq0]
            let f₁ : Finset (Fin N') := {mid {w, p₀}, mid {w, p₁}, φ w}
            let f₂ : Finset (Fin N') := {mid {w, p₀}, mid {w, p₁}, φ p₁}
            let f₃ : Finset (Fin N') := {mid {w, p₀}, φ p₀, φ p₁}
            have hs₁ : f₁ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₁]) (by rw [hv'_m]; simp [f₁])
            have hs₂ : f₂ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₂]) (by rw [hv'_m]; simp [f₂])
            have hs₃ : f₃ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₃]) (by rw [hv'_m]; simp [f₃])
            have hm1_s₁ : mid {w, p₁} ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₁], hmid_ne.symm⟩
            have hw_s₁ : φ w ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₁], hDisj_pm w hwV _ he0⟩
            have hm1_s₂ : mid {w, p₁} ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₂], hmid_ne.symm⟩
            have hp1_s₂ : φ p₁ ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₂], hDisj_pm p₁ hp1V _ he0⟩
            have hp0_s₃ : φ p₀ ∈ f₃ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₃], hDisj_pm p₀ hp0V _ he0⟩
            have hp1_s₃ : φ p₁ ∈ f₃ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₃], hDisj_pm p₁ hp1V _ he0⟩
            have ha_in : a = w ∨ a = p₀ := by
              have hmem : a ∈ ({w, p₀} : Finset (Fin N)) := he_eq0 ▸ ha_e
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
            have hm1_to_a : φ a ∈ lkVerts ∧
                Relation.ReflTransGen (fun p r => ∃ c ∈ lkEdges, p ∈ c ∧ r ∈ c)
                  (mid {w, p₁}) (φ a) := by
              rcases ha_in with rfl | rfl
              · exact ⟨hMemLkVerts hs₁ hw_s₁, hStepLk hs₁ hm1_s₁ hw_s₁⟩
              · exact ⟨hMemLkVerts hs₃ hp0_s₃,
                  (hStepLk hs₂ hm1_s₂ hp1_s₂).trans (hStepLk hs₃ hp1_s₃ hp0_s₃)⟩
            refine ⟨hm1_to_a.1, fun u' hu' => ?_⟩
            rw [hemit] at hf'T
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'T
            rcases hf'T with rfl | rfl | rfl
            · exact (hStepLk hs₁ hu' hm1_s₁).trans hm1_to_a.2
            · exact (hStepLk hs₂ hu' hm1_s₂).trans hm1_to_a.2
            · exact ((hStepLk hs₃ hu' hp1_s₃).trans (hStepLk hs₂ hp1_s₂ hm1_s₂)).trans hm1_to_a.2
          · 
            have hv'_m : v' = mid {w, p₁} := by rw [← hv'_eq, he_eq1]
            let f₁ : Finset (Fin N') := {mid {w, p₀}, mid {w, p₁}, φ w}
            let f₂ : Finset (Fin N') := {mid {w, p₀}, mid {w, p₁}, φ p₁}
            have hs₁ : f₁ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₁]) (by rw [hv'_m]; simp [f₁])
            have hs₂ : f₂ \ {v'} ∈ lkEdges :=
              hMemLkEdges hT (by rw [hemit]; simp [f₂]) (by rw [hv'_m]; simp [f₂])
            have hm0_s₁ : mid {w, p₀} ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₁], hmid_ne⟩
            have hw_s₁ : φ w ∈ f₁ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₁], hDisj_pm w hwV _ he1⟩
            have hm0_s₂ : mid {w, p₀} ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₂], hmid_ne⟩
            have hp1_s₂ : φ p₁ ∈ f₂ \ {v'} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, hv'_m]
              exact ⟨by simp [f₂], hDisj_pm p₁ hp1V _ he1⟩
            have ha_in : a = w ∨ a = p₁ := by
              have hmem : a ∈ ({w, p₁} : Finset (Fin N)) := he_eq1 ▸ ha_e
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
            have hm0_to_a : φ a ∈ lkVerts ∧
                Relation.ReflTransGen (fun p r => ∃ c ∈ lkEdges, p ∈ c ∧ r ∈ c)
                  (mid {w, p₀}) (φ a) := by
              rcases ha_in with rfl | rfl
              · exact ⟨hMemLkVerts hs₁ hw_s₁, hStepLk hs₁ hm0_s₁ hw_s₁⟩
              · exact ⟨hMemLkVerts hs₂ hp1_s₂, hStepLk hs₂ hm0_s₂ hp1_s₂⟩
            refine ⟨hm0_to_a.1, fun u' hu' => ?_⟩
            rw [hemit] at hf'T
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'T
            rcases hf'T with rfl | rfl | rfl
            · exact (hStepLk hs₁ hu' hm0_s₁).trans hm0_to_a.2
            · exact (hStepLk hs₂ hu' hm0_s₂).trans hm0_to_a.2
            · exfalso
              rw [hv'_m] at hv'f'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'f'
              rcases hv'f' with h | h | h
              · exact hmid_ne h.symm
              · exact hDisj_pm p₀ hp0V _ he1 h.symm
              · exact hDisj_pm p₁ hp1V _ he1 h.symm

      
      have hf₀_ex : ∃ f₀' ∈ emitTri T₀, v' ∈ f₀' := by
        have he_spT₀ : e ∈ sp T₀ := Finset.mem_filter.mpr ⟨he_sp, heT₀⟩
        rcases hSpSpec T₀ hT₀ with ⟨h0, _, _⟩ |
            ⟨p₀, p₁, q, _, _, _, _, _, _, _, hsp, hemit⟩ |
            ⟨w, p₀, p₁, _, _, _, _, _, _, _, _, hsp, hemit⟩
        · exact absurd heT₀ (h0 e he_sp)
        · rw [hsp, Finset.mem_singleton] at he_spT₀
          exact ⟨{mid {p₀, p₁}, φ p₀, φ q}, by rw [hemit]; simp,
            by rw [← hv'_eq, he_spT₀]; simp⟩
        · rw [hsp, Finset.mem_insert, Finset.mem_singleton] at he_spT₀
          rcases he_spT₀ with he_eq0 | he_eq1
          · exact ⟨{mid {w, p₀}, mid {w, p₁}, φ w}, by rw [hemit]; simp,
              by rw [← hv'_eq, he_eq0]; simp⟩
          · exact ⟨{mid {w, p₀}, mid {w, p₁}, φ w}, by rw [hemit]; simp,
              by rw [← hv'_eq, he_eq1]; simp⟩
      obtain ⟨f₀', hf₀'T₀, hv'f₀'⟩ := hf₀_ex
      refine hConn_of_hub (φ a) (hMidWedge T₀ hT₀ f₀' hf₀'T₀ hv'f₀').1 fun u' hu' => ?_
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      rcases hu' with ⟨s', hs', hu'_s'⟩
      rcases List.mem_map.mp hs' with ⟨f', hf'_flt, rfl⟩
      rcases List.mem_filter.mp hf'_flt with ⟨hf'_lk, hv'f'_dec⟩
      rcases List.mem_flatMap.mp hf'_lk with ⟨T, hT, hf'T⟩
      exact (hMidWedge T hT f' hf'T (of_decide_eq_true hv'f'_dec)).2 u' hu'_s'
  
  intro M u c hFC1 hNe hIso
  dsimp only [kstCutMan]
  intro hNodup_cut hCard4_cut hNoOrph_cut hMult_cut hRef_cut hInj_cut hBdry_cut hOrigBdryIff z hcz
  rcases hFC1 with ⟨_, hNodup_M, hCard4_M, hNoOrph_M, _, _, hLinks_M⟩

  let E_cut := kstCutEdges M u c
  let V_orig := kstOrigVerts M u c
  let n_cut := E_cut.length
  let N₀ := kstNumVerts M u c
  let K_cut : ZHCombMan3 := { n := N₀, tets := M.tets.flatMap (kstEmitTets M u c) }

  obtain ⟨hLkNe, hLkNodup, hLkCard3, hLkBdryIff, hLkIntMult⟩ :=
    hGenericLinkSkel K_cut z hNodup_cut hCard4_cut (hNoOrph_cut z) hMult_cut
  dsimp only [K_cut] at hLkNe hLkNodup hLkCard3 hLkBdryIff hLkIntMult

  have hOrigBound : ∀ {q : Fin N₀}, ¬ q.val < n_cut → q.val - n_cut < V_orig.length := by
    intro q hnc
    have hlt : q.val < n_cut + V_orig.length := q.isLt
    omega

  have hDecEq : ∀ (P : Prop), (@decide P (Classical.propDecidable _) = true) ↔ P :=
    fun P => @decide_eq_true_iff P (Classical.propDecidable P)

  have hFindFin : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
      (x : α) (i : Fin l.length),
      kstFindFin l x = some i ↔ l[i.val]'i.isLt = x := by
    intro α _ l hl x i
    unfold kstFindFin
    constructor
    · intro h
      have hp := @List.find?_some _ (fun j : Fin l.length => l[j.val]'j.isLt == x) _ _ h
      exact beq_iff_eq.mp hp
    · intro h
      cases hfind : (List.finRange l.length).find? (fun j : Fin l.length => l[j.val]'j.isLt == x) with
      | none =>
        exfalso
        exact List.find?_eq_none.mp hfind i (List.mem_finRange i) (beq_iff_eq.mpr h)
      | some j =>
        have hp := @List.find?_some _ (fun k : Fin l.length => l[k.val]'k.isLt == x) _ _ hfind
        have hj : l[j.val]'j.isLt = x := beq_iff_eq.mp hp
        have hij : j.val = i.val := (hl.getElem_inj_iff).mp (hj.trans h.symm)
        exact congrArg some (Fin.ext hij)

  have hFindFin_of_mem : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {x : α},
      x ∈ l → ∃ i : Fin l.length, kstFindFin l x = some i := by
    intro α _ l hl x hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨k, hk⟩, (hFindFin hl x ⟨k, hk⟩).mpr hget⟩

  have hVorig_nodup : V_orig.Nodup := (List.nodup_finRange M.n).filter _

  have hVorig_mem : ∀ v : Fin M.n, v ∈ V_orig ↔ c < u v := by
    intro v
    dsimp only [V_orig, kstOrigVerts]
    rw [List.mem_filter, hDecEq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩

  have hProd_nodup :
      ((List.finRange M.n).flatMap fun a => (List.finRange M.n).map fun y => (a, y)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_finRange M.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange M.n)).imp ?_
    intro a₁ a₂ hne x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨b₁, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨b₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

  have hEcut_nodup : E_cut.Nodup := hProd_nodup.filter _

  have hEcut_mem : ∀ ab : Fin M.n × Fin M.n,
      ab ∈ E_cut ↔
        (u ab.1 < c ∧ c < u ab.2 ∧ ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t) := by
    intro ab
    dsimp only [E_cut, kstCutEdges]
    rw [List.mem_filter, hDecEq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [List.mem_flatMap]
    exact ⟨ab.1, List.mem_finRange ab.1,
      List.mem_map.mpr ⟨ab.2, List.mem_finRange ab.2, Prod.eta ab⟩⟩

  have hCutIdx_iff : ∀ (ab : Fin M.n × Fin M.n) (q : Fin N₀),
      kstCutIdx M u c ab = some q ↔ ∃ h : q.val < n_cut, E_cut[q.val]'h = ab := by
    intro ab q
    unfold kstCutIdx
    constructor
    · intro h
      cases hff : kstFindFin E_cut ab with
      | none => rw [hff] at h; cases h
      | some i =>
        rw [hff] at h
        injection h with hq_eq
        have hval : i.val = q.val := congrArg Fin.val hq_eq
        have hq_lt : q.val < n_cut := hval ▸ i.isLt
        have hget : E_cut[i.val]'i.isLt = ab := (hFindFin hEcut_nodup ab i).mp hff
        exact ⟨hq_lt, by simpa [hval] using hget⟩
    · rintro ⟨hq, hget⟩
      have hff : kstFindFin E_cut ab = some ⟨q.val, hq⟩ :=
        (hFindFin hEcut_nodup ab ⟨q.val, hq⟩).mpr hget
      rw [hff]

  have hCutIdx_of_mem : ∀ ab ∈ E_cut, ∃ q : Fin N₀, kstCutIdx M u c ab = some q := by
    intro ab hab
    obtain ⟨i, hi⟩ := hFindFin_of_mem hEcut_nodup hab
    refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, ?_⟩
    unfold kstCutIdx
    rw [hi]

  have hOrigIdx_iff : ∀ (v : Fin M.n) (q : Fin N₀),
      kstOrigIdx M u c v = some q ↔
        ∃ (hnc : ¬ q.val < n_cut) (h' : q.val - n_cut < V_orig.length),
          V_orig[q.val - n_cut]'h' = v := by
    intro v q
    unfold kstOrigIdx
    constructor
    · intro h
      cases hff : kstFindFin V_orig v with
      | none => rw [hff] at h; cases h
      | some j =>
        rw [hff] at h
        injection h with hq_eq
        have hval : n_cut + j.val = q.val := congrArg Fin.val hq_eq
        have hnc : ¬ q.val < n_cut := by omega
        have hsub : q.val - n_cut = j.val := by omega
        have h' : q.val - n_cut < V_orig.length := hsub ▸ j.isLt
        have hget : V_orig[j.val]'j.isLt = v := (hFindFin hVorig_nodup v j).mp hff
        exact ⟨hnc, h', by simpa [hsub] using hget⟩
    · rintro ⟨hnc, h', hget⟩
      have hff : kstFindFin V_orig v = some ⟨q.val - n_cut, h'⟩ :=
        (hFindFin hVorig_nodup v ⟨q.val - n_cut, h'⟩).mpr hget
      rw [hff]
      dsimp only
      congr 1
      apply Fin.ext
      change n_cut + (q.val - n_cut) = q.val
      omega

  have hOrigIdx_of_mem : ∀ v ∈ V_orig, ∃ q : Fin N₀, kstOrigIdx M u c v = some q := by
    intro v hv
    obtain ⟨j, hj⟩ := hFindFin_of_mem hVorig_nodup hv
    refine ⟨⟨n_cut + j.val, Nat.add_lt_add_left j.isLt _⟩, ?_⟩
    unfold kstOrigIdx
    rw [hj]

  
  obtain ⟨suppRaw, hSupp_inj, hSupp_of_cut, hSupp_of_orig, hSupp_isCut_false⟩ :
      ∃ suppRaw : Fin N₀ → Finset (Fin M.n),
        Function.Injective suppRaw ∧
        (∀ (ab : Fin M.n × Fin M.n) (q : Fin N₀),
          kstCutIdx M u c ab = some q → suppRaw q = {ab.1, ab.2}) ∧
        (∀ (v : Fin M.n) (q : Fin N₀),
          kstOrigIdx M u c v = some q → suppRaw q = {v}) ∧
        (∀ q : Fin N₀, kstIsCut M u c q = false →
          ∃ b : Fin M.n,
            c < u b ∧
            kstOrigIdx M u c b = some q ∧
            suppRaw q = {b} ∧
            kstVertCarrier M u c q = Pi.single b 1) := by
    let sr : Fin N₀ → Finset (Fin M.n) := fun q =>
      if hq : q.val < n_cut then
        let ab := E_cut[q.val]'hq
        {ab.1, ab.2}
      else
        have h' : q.val - n_cut < V_orig.length := hOrigBound hq
        {V_orig[q.val - n_cut]'h'}
    refine ⟨sr, ?_, ?_, ?_, ?_⟩
    · intro q₁ q₂ hEq
      by_cases hq₁ : q₁.val < n_cut <;> by_cases hq₂ : q₂.val < n_cut
      · dsimp only [sr] at hEq
        rw [dif_pos hq₁, dif_pos hq₂] at hEq
        set ab₁ := E_cut[q₁.val]'hq₁
        set ab₂ := E_cut[q₂.val]'hq₂
        rcases (hEcut_mem ab₁).mp (List.getElem_mem hq₁) with ⟨ha₁, hb₁, _⟩
        rcases (hEcut_mem ab₂).mp (List.getElem_mem hq₂) with ⟨ha₂, hb₂, _⟩
        have ha₁_in : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by rw [← hEq]; simp
        have hb₁_in : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by rw [← hEq]; simp
        have ha_eq : ab₁.1 = ab₂.1 := by
          rcases Finset.mem_insert.mp ha₁_in with h | h
          · exact h
          · rw [Finset.mem_singleton.mp h] at ha₁; exfalso; linarith
        have hb_eq : ab₁.2 = ab₂.2 := by
          rcases Finset.mem_insert.mp hb₁_in with h | h
          · rw [h] at hb₁; exfalso; linarith
          · exact Finset.mem_singleton.mp h
        exact Fin.ext ((hEcut_nodup.getElem_inj_iff).mp (Prod.ext ha_eq hb_eq))
      · exfalso
        dsimp only [sr] at hEq
        rw [dif_pos hq₁, dif_neg hq₂] at hEq
        set ab₁ := E_cut[q₁.val]'hq₁
        rcases (hEcut_mem ab₁).mp (List.getElem_mem hq₁) with ⟨ha₁, hb₁, _⟩
        have h1 : ab₁.1 ∈ ({ab₁.1, ab₁.2} : Finset (Fin M.n)) := by simp
        have h2 : ab₁.2 ∈ ({ab₁.1, ab₁.2} : Finset (Fin M.n)) := by simp
        rw [hEq] at h1 h2
        have heq12 : ab₁.1 = ab₁.2 :=
          (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
        rw [heq12] at ha₁; linarith
      · exfalso
        dsimp only [sr] at hEq
        rw [dif_neg hq₁, dif_pos hq₂] at hEq
        set ab₂ := E_cut[q₂.val]'hq₂
        rcases (hEcut_mem ab₂).mp (List.getElem_mem hq₂) with ⟨ha₂, hb₂, _⟩
        have h1 : ab₂.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by simp
        have h2 : ab₂.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by simp
        rw [← hEq] at h1 h2
        have heq12 : ab₂.1 = ab₂.2 :=
          (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
        rw [heq12] at ha₂; linarith
      · dsimp only [sr] at hEq
        rw [dif_neg hq₁, dif_neg hq₂] at hEq
        have hb_eq := Finset.singleton_injective hEq
        have hidx_eq := (hVorig_nodup.getElem_inj_iff).mp hb_eq
        apply Fin.ext; omega
    · intro ab q h
      rcases (hCutIdx_iff ab q).mp h with ⟨hq, hget⟩
      dsimp only [sr]; rw [dif_pos hq, hget]
    · intro v q h
      rcases (hOrigIdx_iff v q).mp h with ⟨hnc, _, hget⟩
      dsimp only [sr]; rw [dif_neg hnc]; congr 1
    · intro q hCutF
      have hnc : ¬ q.val < n_cut := by simpa [kstIsCut, n_cut, E_cut] using hCutF
      have h' : q.val - n_cut < V_orig.length := hOrigBound hnc
      let b := V_orig[q.val - n_cut]'h'
      have hb_gt : c < u b := (hVorig_mem b).mp (List.getElem_mem h')
      have hOrig_q : kstOrigIdx M u c b = some q := (hOrigIdx_iff b q).mpr ⟨hnc, h', rfl⟩
      refine ⟨b, hb_gt, hOrig_q, ?_, ?_⟩
      · dsimp only [sr]; rw [dif_neg hnc]
      · unfold kstVertCarrier; rw [dif_neg hnc]

  
  have hSplitAB : ∀ t ∈ M.tets,
      let s := zhTetFinset t
      ((∀ x ∈ s, u x < c) ∧ kstEmitTets M u c t = []) ∨
      ((∀ y ∈ s, c < u y) ∧
        ∃ z₀ z₁ z₂ z₃ : Fin N₀,
          kstOrigIdx M u c t.1 = some z₀ ∧
          kstOrigIdx M u c t.2.1 = some z₁ ∧
          kstOrigIdx M u c t.2.2.1 = some z₂ ∧
          kstOrigIdx M u c t.2.2.2 = some z₃ ∧
          kstEmitTets M u c t = [(z₀, z₁, z₂, z₃)]) ∨
      (∃ (a₀ a₁ a₂ b' : Fin M.n) (e₀ e₁ e₂ zb : Fin N₀) (posPar : Bool),
        a₀ < a₁ ∧ a₁ < a₂ ∧ s = {a₀, a₁, a₂, b'} ∧
        u a₀ < c ∧ u a₁ < c ∧ u a₂ < c ∧ c < u b' ∧
        kstCutIdx M u c (a₀, b') = some e₀ ∧
        kstCutIdx M u c (a₁, b') = some e₁ ∧
        kstCutIdx M u c (a₂, b') = some e₂ ∧
        kstOrigIdx M u c b' = some zb ∧
        kstEmitTets M u c t = [kstOrientFix (e₀, e₁, e₂, zb) posPar]) ∨
      (∃ (a b₀ b₁ b₂ : Fin M.n) (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀) (posPar : Bool),
        b₀ < b₁ ∧ b₁ < b₂ ∧ s = {a, b₀, b₁, b₂} ∧
        u a < c ∧ c < u b₀ ∧ c < u b₁ ∧ c < u b₂ ∧
        kstCutIdx M u c (a, b₀) = some B₀ ∧
        kstCutIdx M u c (a, b₁) = some B₁ ∧
        kstCutIdx M u c (a, b₂) = some B₂ ∧
        kstOrigIdx M u c b₀ = some T₀ ∧
        kstOrigIdx M u c b₁ = some T₁ ∧
        kstOrigIdx M u c b₂ = some T₂ ∧
        kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) ∨
      (∃ (a₀ a₁ b₀ b₁ : Fin M.n) (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀) (posPar : Bool),
        a₀ < a₁ ∧ b₀ < b₁ ∧ s = {a₀, a₁, b₀, b₁} ∧
        u a₀ < c ∧ u a₁ < c ∧ c < u b₀ ∧ c < u b₁ ∧
        kstCutIdx M u c (a₀, b₀) = some B₀ ∧
        kstCutIdx M u c (a₁, b₀) = some B₁ ∧
        kstOrigIdx M u c b₀ = some B₂ ∧
        kstCutIdx M u c (a₀, b₁) = some T₀ ∧
        kstCutIdx M u c (a₁, b₁) = some T₁ ∧
        kstOrigIdx M u c b₁ = some T₂ ∧
        kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) := by
    intro t ht
    set s := zhTetFinset t
    let pA : Fin M.n → Bool := fun v => @decide (v ∈ s ∧ u v < c) (Classical.propDecidable _)
    let pB : Fin M.n → Bool := fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _)
    let A := (List.finRange M.n).filter pA
    let Bp := (List.finRange M.n).filter pB
    have hEmitEq : kstEmitTets M u c t =
        (let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
         match A, Bp with
         | [], [_, _, _, _] =>
             match kstOrigIdx M u c t.1, kstOrigIdx M u c t.2.1,
                   kstOrigIdx M u c t.2.2.1, kstOrigIdx M u c t.2.2.2 with
             | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
             | _, _, _, _ => []
         | [a₀, a₁, a₂], [b'] =>
             let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b'.val % 2)
             match kstCutIdx M u c (a₀, b'), kstCutIdx M u c (a₁, b'),
                   kstCutIdx M u c (a₂, b'), kstOrigIdx M u c b' with
             | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
             | _, _, _, _ => []
         | [a], [b₀, b₁, b₂] =>
             let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
             match kstCutIdx M u c (a, b₀), kstCutIdx M u c (a, b₁),
                   kstCutIdx M u c (a, b₂),
                   kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
             | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                 kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
             | _, _, _, _, _, _ => []
         | [a₀, a₁], [b₀, b₁] =>
             let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
             match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
                   kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
             | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                 kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
             | _, _, _, _, _, _ => []
         | _, _ => []) := rfl
    have hA_nodup : A.Nodup := (List.nodup_finRange M.n).filter pA
    have hBp_nodup : Bp.Nodup := (List.nodup_finRange M.n).filter pB
    have hA_pw : List.Pairwise (· < ·) A := (List.pairwise_lt_finRange M.n).filter pA
    have hBp_pw : List.Pairwise (· < ·) Bp := (List.pairwise_lt_finRange M.n).filter pB
    have hA_mem : ∀ v : Fin M.n, v ∈ A ↔ v ∈ s ∧ u v < c := by
      intro v; dsimp only [A, pA]; rw [List.mem_filter, hDecEq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩
    have hBp_mem : ∀ v : Fin M.n, v ∈ Bp ↔ v ∈ s ∧ c < u v := by
      intro v; dsimp only [Bp, pB]; rw [List.mem_filter, hDecEq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩
    have hDisj : Disjoint A.toFinset Bp.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      rw [List.mem_toFinset, hA_mem] at hvA
      rw [List.mem_toFinset, hBp_mem] at hvB
      linarith
    have hUnion : A.toFinset ∪ Bp.toFinset = s := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hA_mem, hBp_mem]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hvs
        rcases lt_or_gt_of_ne (hNe v) with hlt | hgt
        · exact Or.inl ⟨hvs, hlt⟩
        · exact Or.inr ⟨hvs, hgt⟩
    have hLenSum : A.length + Bp.length = 4 := by
      have hc := congrArg Finset.card hUnion
      rw [Finset.card_union_of_disjoint hDisj,
          List.toFinset_card_of_nodup hA_nodup,
          List.toFinset_card_of_nodup hBp_nodup,
          hCard4_M t ht] at hc
      exact hc
    rcases hA_eq : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, tlA⟩⟩⟩⟩⟩
    · rw [hA_eq] at hLenSum hUnion hEmitEq
      rcases hB_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum
        have htl : tlB = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons, List.length_nil] at hLenSum; omega)
        subst htl
        right; left
        have hAllGt : ∀ y ∈ s, c < u y := by
          intro y hy; rw [← hUnion] at hy
          simp only [List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hy
          exact ((hBp_mem y).mp hy).2
        obtain ⟨z₀, hz₀⟩ := hOrigIdx_of_mem t.1 ((hVorig_mem t.1).mpr (hAllGt t.1 (by simp [s, zhTetFinset])))
        obtain ⟨z₁, hz₁⟩ := hOrigIdx_of_mem t.2.1 ((hVorig_mem t.2.1).mpr (hAllGt t.2.1 (by simp [s, zhTetFinset])))
        obtain ⟨z₂, hz₂⟩ := hOrigIdx_of_mem t.2.2.1 ((hVorig_mem t.2.2.1).mpr (hAllGt t.2.2.1 (by simp [s, zhTetFinset])))
        obtain ⟨z₃, hz₃⟩ := hOrigIdx_of_mem t.2.2.2 ((hVorig_mem t.2.2.2).mpr (hAllGt t.2.2.2 (by simp [s, zhTetFinset])))
        refine ⟨hAllGt, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, ?_⟩
        rw [hEmitEq, hB_eq]; dsimp only; rw [hz₀, hz₁, hz₂, hz₃]
    · rw [hA_eq] at hLenSum hUnion hEmitEq hA_pw
      rcases hB_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlB⟩⟩⟩
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum
        have htl : tlB = [] := List.eq_nil_of_length_eq_zero (by simp at hLenSum; omega)
        subst htl
        right; right; right; left
        rw [hB_eq] at hBp_pw hUnion
        have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hBp_pw).1 b₁ (by simp)
        have hb12 : b₁ < b₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hBp_pw).2).1 b₂ (by simp)
        rcases (hA_mem a₀).mp (by rw [hA_eq]; simp) with ⟨ha₀_s, ha₀_lt⟩
        rcases (hBp_mem b₀).mp (by rw [hB_eq]; simp) with ⟨hb₀_s, hb₀_gt⟩
        rcases (hBp_mem b₁).mp (by rw [hB_eq]; simp) with ⟨hb₁_s, hb₁_gt⟩
        rcases (hBp_mem b₂).mp (by rw [hB_eq]; simp) with ⟨hb₂_s, hb₂_gt⟩
        have hs_eq : s = {a₀, b₀, b₁, b₂} := by rw [← hUnion]; exact hListFU_13 a₀ b₀ b₁ b₂
        obtain ⟨B₀, hB₀⟩ := hCutIdx_of_mem (a₀, b₀) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₀_gt, t, ht, ha₀_s, hb₀_s⟩)
        obtain ⟨B₁, hB₁⟩ := hCutIdx_of_mem (a₀, b₁) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₁_gt, t, ht, ha₀_s, hb₁_s⟩)
        obtain ⟨B₂, hB₂⟩ := hCutIdx_of_mem (a₀, b₂) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₂_gt, t, ht, ha₀_s, hb₂_s⟩)
        obtain ⟨T₀, hT₀⟩ := hOrigIdx_of_mem b₀ ((hVorig_mem _).mpr hb₀_gt)
        obtain ⟨T₁, hT₁⟩ := hOrigIdx_of_mem b₁ ((hVorig_mem _).mpr hb₁_gt)
        obtain ⟨T₂, hT₂⟩ := hOrigIdx_of_mem b₂ ((hVorig_mem _).mpr hb₂_gt)
        refine ⟨a₀, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂,
          decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2),
          hb01, hb12, hs_eq, ha₀_lt, hb₀_gt, hb₁_gt, hb₂_gt,
          hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, ?_⟩
        rw [hEmitEq, hB_eq]; dsimp only; rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
    · rw [hA_eq] at hLenSum hUnion hEmitEq hA_pw
      rcases hB_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, tlB⟩⟩
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum
        have htl : tlB = [] := List.eq_nil_of_length_eq_zero (by simp at hLenSum; omega)
        subst htl
        right; right; right; right
        rw [hB_eq] at hBp_pw hUnion
        have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hA_pw).1 a₁ (by simp)
        have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hBp_pw).1 b₁ (by simp)
        rcases (hA_mem a₀).mp (by rw [hA_eq]; simp) with ⟨ha₀_s, ha₀_lt⟩
        rcases (hA_mem a₁).mp (by rw [hA_eq]; simp) with ⟨ha₁_s, ha₁_lt⟩
        rcases (hBp_mem b₀).mp (by rw [hB_eq]; simp) with ⟨hb₀_s, hb₀_gt⟩
        rcases (hBp_mem b₁).mp (by rw [hB_eq]; simp) with ⟨hb₁_s, hb₁_gt⟩
        have hs_eq : s = {a₀, a₁, b₀, b₁} := by rw [← hUnion]; exact hListFU_22 a₀ a₁ b₀ b₁
        obtain ⟨B₀, hB₀⟩ := hCutIdx_of_mem (a₀, b₀) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₀_gt, t, ht, ha₀_s, hb₀_s⟩)
        obtain ⟨B₁, hB₁⟩ := hCutIdx_of_mem (a₁, b₀) ((hEcut_mem _).mpr ⟨ha₁_lt, hb₀_gt, t, ht, ha₁_s, hb₀_s⟩)
        obtain ⟨B₂, hB₂⟩ := hOrigIdx_of_mem b₀ ((hVorig_mem _).mpr hb₀_gt)
        obtain ⟨T₀, hT₀⟩ := hCutIdx_of_mem (a₀, b₁) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₁_gt, t, ht, ha₀_s, hb₁_s⟩)
        obtain ⟨T₁, hT₁⟩ := hCutIdx_of_mem (a₁, b₁) ((hEcut_mem _).mpr ⟨ha₁_lt, hb₁_gt, t, ht, ha₁_s, hb₁_s⟩)
        obtain ⟨T₂, hT₂⟩ := hOrigIdx_of_mem b₁ ((hVorig_mem _).mpr hb₁_gt)
        refine ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂,
          decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2),
          ha01, hb01, hs_eq, ha₀_lt, ha₁_lt, hb₀_gt, hb₁_gt,
          hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, ?_⟩
        rw [hEmitEq, hB_eq]; dsimp only; rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
    · rw [hA_eq] at hLenSum hUnion hEmitEq hA_pw
      rcases hB_eq : Bp with _ | ⟨b', tlB⟩
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum
        have htl : tlB = [] := List.eq_nil_of_length_eq_zero (by simp at hLenSum; omega)
        subst htl
        right; right; left
        rw [hB_eq] at hUnion
        have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hA_pw).1 a₁ (by simp)
        have ha12 : a₁ < a₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hA_pw).2).1 a₂ (by simp)
        rcases (hA_mem a₀).mp (by rw [hA_eq]; simp) with ⟨ha₀_s, ha₀_lt⟩
        rcases (hA_mem a₁).mp (by rw [hA_eq]; simp) with ⟨ha₁_s, ha₁_lt⟩
        rcases (hA_mem a₂).mp (by rw [hA_eq]; simp) with ⟨ha₂_s, ha₂_lt⟩
        rcases (hBp_mem b').mp (by rw [hB_eq]; simp) with ⟨hb_s, hb_gt⟩
        have hs_eq : s = {a₀, a₁, a₂, b'} := by rw [← hUnion]; ext v; simp
        obtain ⟨e₀, he₀⟩ := hCutIdx_of_mem (a₀, b') ((hEcut_mem _).mpr ⟨ha₀_lt, hb_gt, t, ht, ha₀_s, hb_s⟩)
        obtain ⟨e₁, he₁⟩ := hCutIdx_of_mem (a₁, b') ((hEcut_mem _).mpr ⟨ha₁_lt, hb_gt, t, ht, ha₁_s, hb_s⟩)
        obtain ⟨e₂, he₂⟩ := hCutIdx_of_mem (a₂, b') ((hEcut_mem _).mpr ⟨ha₂_lt, hb_gt, t, ht, ha₂_s, hb_s⟩)
        obtain ⟨zb, hzb⟩ := hOrigIdx_of_mem b' ((hVorig_mem _).mpr hb_gt)
        refine ⟨a₀, a₁, a₂, b', e₀, e₁, e₂, zb,
          decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val a₁.val a₂.val b'.val % 2),
          ha01, ha12, hs_eq, ha₀_lt, ha₁_lt, ha₂_lt, hb_gt,
          he₀, he₁, he₂, hzb, ?_⟩
        rw [hEmitEq, hB_eq]; dsimp only; rw [he₀, he₁, he₂, hzb]
    · rw [hA_eq] at hLenSum hUnion hEmitEq
      have hB_eq : Bp = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, List.length_nil] at hLenSum; omega)
      left
      refine ⟨?_, by rw [hEmitEq, hB_eq]⟩
      intro x hx
      rw [← hUnion, hB_eq] at hx
      simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hx
      rw [← hA_eq] at hx
      exact ((hA_mem x).mp hx).2
    · rw [hA_eq] at hLenSum; simp at hLenSum; omega

  have hPrismMem6 : ∀ {B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀} {posPar : Bool} {τ},
      τ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar →
      ∀ q ∈ zhTetFinset τ, q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin N₀)) := by
    intro B₀ B₁ B₂ T₀ T₁ T₂ posPar τ hτ q hq
    dsimp only [kstPrism3] at hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl <;>
      (rw [hOrientFinset] at hq;
       simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢;
       rcases hq with rfl | rfl | rfl | rfl <;> simp)

  have hEmitSuppSub : ∀ t ∈ M.tets, ∀ τ ∈ kstEmitTets M u c t,
      ∀ q ∈ zhTetFinset τ, suppRaw q ⊆ zhTetFinset t := by
    intro t ht τ hτ q hq
    rcases hSplitAB t ht with ⟨_, hEm⟩ |
        ⟨_, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
        ⟨a₀, a₁, a₂, b', e₀, e₁, e₂, zb, posPar, _, _, hs_eq, _, _, _, _, he₀, he₁, he₂, hzb, hEm⟩ |
        ⟨a, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, posPar, _, _, hs_eq, _, _, _, _,
          hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩ |
        ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, posPar, _, _, hs_eq, _, _, _, _,
          hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩
    · rw [hEm] at hτ; cases hτ
    · rw [hEm, List.mem_singleton] at hτ; subst hτ
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [hSupp_of_orig _ _ hz₀]; simp [zhTetFinset]
      · rw [hSupp_of_orig _ _ hz₁]; simp [zhTetFinset]
      · rw [hSupp_of_orig _ _ hz₂]; simp [zhTetFinset]
      · rw [hSupp_of_orig _ _ hz₃]; simp [zhTetFinset]
    · rw [hEm, List.mem_singleton] at hτ; subst hτ
      rw [hOrientFinset] at hq
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
      rw [hs_eq]
      rcases hq with rfl | rfl | rfl | rfl
      · rw [hSupp_of_cut _ _ he₀]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_cut _ _ he₁]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_cut _ _ he₂]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_orig _ _ hzb]; simp
    · rw [hEm] at hτ
      have hq6 := hPrismMem6 hτ q hq
      rw [hs_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq6
      rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hSupp_of_cut _ _ hB₀]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_cut _ _ hB₁]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_cut _ _ hB₂]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_orig _ _ hT₀]; simp
      · rw [hSupp_of_orig _ _ hT₁]; simp
      · rw [hSupp_of_orig _ _ hT₂]; simp
    · rw [hEm] at hτ
      have hq6 := hPrismMem6 hτ q hq
      rw [hs_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq6
      rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hSupp_of_cut _ _ hB₀]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_cut _ _ hB₁]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_orig _ _ hB₂]; simp
      · rw [hSupp_of_cut _ _ hT₀]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_cut _ _ hT₁]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      · rw [hSupp_of_orig _ _ hT₂]; simp

  
  obtain ⟨b, hb_gt, hOrig_z, hSupp_z, _⟩ := hSupp_isCut_false z hcz

  have hπ_single_orig : ∀ {q : Fin N₀} {x : Fin M.n},
      kstOrigIdx M u c x = some q → kstIotaCarr M u c (Pi.single q 1) = Pi.single x 1 := by
    intro q x hq
    rcases (hOrigIdx_iff x q).mp hq with ⟨hnc, _, hget⟩
    change Fintype.linearCombination ℝ (kstVertCarrier M u c) (Pi.single q 1) = Pi.single x 1
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold kstVertCarrier
    rw [dif_neg hnc]
    dsimp only
    exact congrArg (fun v => Pi.single v (1 : ℝ)) hget

  have hπ_z : kstIotaCarr M u c (Pi.single z 1) = Pi.single b 1 := hπ_single_orig hOrig_z

  have hOrigNeCut : ∀ {q : Fin N₀} {a y : Fin M.n},
      suppRaw q = {a, y} → u a < c → z ≠ q := by
    intro q a y hsq hua heq
    have ha_in : a ∈ ({b} : Finset (Fin M.n)) := by
      rw [← hSupp_z, heq, hsq]; simp
    rw [Finset.mem_singleton.mp ha_in] at hua
    linarith

  have hOrigNeOrig : ∀ {q : Fin N₀} {y : Fin M.n},
      suppRaw q = {y} → b ≠ y → z ≠ q := by
    intro q y hsq hby heq
    apply hby
    exact Finset.singleton_injective (hSupp_z.symm.trans ((congrArg suppRaw heq).trans hsq))

  let g_raw : Fin M.n × Fin M.n × Fin M.n × Fin M.n → List (Finset (Fin N₀)) :=
    fun t => ((kstEmitTets M u c t).filter (fun t' => decide (z ∈ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {z})
  let S_b := M.tets.filter (fun t => decide (b ∈ zhTetFinset t))
  let L_b := S_b.map (fun t => zhTetFinset t \ {b})

  have hLkFlatMapSb :
      ((K_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {z})) = S_b.flatMap g_raw := by
    dsimp only [K_cut]
    rw [List.filter_flatMap, List.map_flatMap]
    refine hFlatMapFilterZero M.tets (fun t => decide (b ∈ zhTetFinset t)) g_raw ?_
    intro t ht hdecF
    have hb_not : b ∉ zhTetFinset t := by simpa using hdecF
    dsimp only [g_raw]
    suffices hnil : (kstEmitTets M u c t).filter (fun t' => decide (z ∈ zhTetFinset t')) = [] by
      rw [hnil]; rfl
    rw [List.filter_eq_nil_iff]
    intro τ hτ hzτ_dec
    have hzτ : z ∈ zhTetFinset τ := of_decide_eq_true hzτ_dec
    have hb_in : b ∈ zhTetFinset t :=
      hEmitSuppSub t ht τ hτ z hzτ (by rw [hSupp_z]; simp)
    exact hb_not hb_in

  have hFlatMapCongr : ∀ {α β : Type} {l : List α} {f₁ f₂ : α → List β},
      (∀ a ∈ l, f₁ a = f₂ a) → l.flatMap f₁ = l.flatMap f₂ := by
    intro α β l f₁ f₂ h
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

  have hUncutTetLk : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n}
      {z₀ z₁ z₂ z₃ : Fin N₀} (fn : Fin M.n → Fin N₀),
      b ∈ zhTetFinset t →
      kstEmitTets M u c t = [(z₀, z₁, z₂, z₃)] →
      fn t.1 = z₀ → fn t.2.1 = z₁ → fn t.2.2.1 = z₂ → fn t.2.2.2 = z₃ →
      fn b = z →
      (∀ x ∈ zhTetFinset t, fn x = z → x = b) →
      g_raw t = [(zhTetFinset t \ {b}).image fn] := by
    intro t z₀ z₁ z₂ z₃ fn hb_t hEm h0 h1 h2 h3 hfb hfn_z
    have htet_im : zhTetFinset (z₀, z₁, z₂, z₃) = (zhTetFinset t).image fn := by
      ext q; simp [zhTetFinset, ← h0, ← h1, ← h2, ← h3]
    have hz_mem : z ∈ zhTetFinset (z₀, z₁, z₂, z₃) := by
      rw [htet_im, ← hfb]; exact Finset.mem_image_of_mem fn hb_t
    have hz_dec : decide (z ∈ zhTetFinset (z₀, z₁, z₂, z₃)) = true := decide_eq_true hz_mem
    dsimp only [g_raw]
    rw [hEm]
    simp only [List.filter_cons, hz_dec, ↓reduceIte, List.filter_nil,
      List.map_cons, List.map_nil]
    rw [htet_im]
    congr 1
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hxt, rfl⟩, hqz⟩
      exact ⟨x, ⟨hxt, fun hxb => hqz (hxb ▸ hfb)⟩, rfl⟩
    · rintro ⟨x, ⟨hxt, hxb⟩, rfl⟩
      exact ⟨⟨x, hxt, rfl⟩, fun hqz => hxb (hfn_z x hxt hqz)⟩

  refine ⟨fun hz_int => ?_, fun hz_bdry => ?_⟩
  · 
    have hb_int : ∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → b ∉ f_M := by
      intro f_M hf_M hb_fM
      rcases (hOrigBdryIff z hcz b hπ_z).mpr ⟨f_M, hf_M, hb_fM⟩ with ⟨f, hf, hzf⟩
      exact hz_int f hf hzf
    rcases (hLinks_M b).1 hb_int with ⟨hClosed_Lb, hConn_Lb, hEuler_Lb⟩
    rcases hLkIntMult hz_int with ⟨hEdgeMult2_cut, hVertDeg2_cut⟩

    let E_sp : Finset (Finset (Fin M.n)) :=
      (surf2Edges M.n L_b).filter (fun e =>
        @decide (∃ a ∈ e, ∃ y ∈ e, u a < c ∧ c < u y ∧ y < b) (Classical.propDecidable _))
    have hEsp_sub : E_sp ⊆ surf2Edges M.n L_b := Finset.filter_subset _ _
    have hEsp_iff : ∀ e : Finset (Fin M.n),
        e ∈ E_sp ↔
          (e ∈ surf2Edges M.n L_b ∧ ∃ a ∈ e, ∃ y ∈ e, u a < c ∧ c < u y ∧ y < b) := by
      intro e; simp only [E_sp, Finset.mem_filter, hDecEq]

    let φ : Fin M.n → Fin N₀ := fun x =>
      if @decide (c < u x) (Classical.propDecidable _) then
        match kstOrigIdx M u c x with | some q => q | none => z
      else
        match kstCutIdx M u c (x, b) with | some q => q | none => z

    have hPhi_orig : ∀ {x : Fin M.n} {q : Fin N₀},
        c < u x → kstOrigIdx M u c x = some q → φ x = q := by
      intro x q hux hq
      dsimp only [φ]
      rw [if_pos ((hDecEq _).mpr hux), hq]

    have hPhi_cut : ∀ {x : Fin M.n} {q : Fin N₀},
        u x < c → kstCutIdx M u c (x, b) = some q → φ x = q := by
      intro x q hux hq
      have hnot : ¬ c < u x := by linarith
      dsimp only [φ]
      rw [if_neg (by rw [hDecEq]; exact hnot), hq]

    have hPhi_supp_sdiff : ∀ x ∈ surf2Verts M.n L_b, suppRaw (φ x) \ {b} = {x} := by
      intro x hx
      simp only [surf2Verts, L_b, S_b, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map] at hx
      rcases hx with ⟨_, ⟨t, ht_flt, rfl⟩, hx_sdiff⟩
      rcases List.mem_filter.mp ht_flt with ⟨ht, hbt_dec⟩
      rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hxt, hxb_sing⟩
      have hxb : x ≠ b := fun h => hxb_sing (Finset.mem_singleton.mpr h)
      have hbt : b ∈ zhTetFinset t := of_decide_eq_true hbt_dec
      rcases lt_or_gt_of_ne (hNe x) with hux_lt | hux_gt
      · obtain ⟨q, hq⟩ := hCutIdx_of_mem (x, b) ((hEcut_mem _).mpr ⟨hux_lt, hb_gt, t, ht, hxt, hbt⟩)
        rw [hPhi_cut hux_lt hq, hSupp_of_cut _ _ hq]
        exact hSdiffSing2 hxb
      · obtain ⟨q, hq⟩ := hOrigIdx_of_mem x ((hVorig_mem _).mpr hux_gt)
        rw [hPhi_orig hux_gt hq, hSupp_of_orig _ _ hq]
        exact hSdiffSing1 hxb

    obtain ⟨mid, hMid_supp_sdiff, hMid_of_cut⟩ :
        ∃ mid : Finset (Fin M.n) → Fin N₀,
          (∀ e ∈ E_sp, suppRaw (mid e) \ {b} = e) ∧
          (∀ (a y : Fin M.n) (q : Fin N₀),
            u a < c → c < u y → kstCutIdx M u c (a, y) = some q → mid {a, y} = q) := by
      classical
      let m_fn : Finset (Fin M.n) → Fin N₀ := fun e =>
        if hex : ∃ q : Fin N₀, ∃ a y : Fin M.n,
            e = {a, y} ∧ u a < c ∧ c < u y ∧ kstCutIdx M u c (a, y) = some q
        then Classical.choose hex
        else z
      have hm_of_cut : ∀ (a y : Fin M.n) (q : Fin N₀),
          u a < c → c < u y → kstCutIdx M u c (a, y) = some q → m_fn {a, y} = q := by
        intro a y q hua huy hq
        dsimp only [m_fn]
        split_ifs with hex
        · rcases Classical.choose_spec hex with ⟨a', y', hpair, _, _, hq'⟩
          apply hSupp_inj
          rw [hSupp_of_cut _ _ hq', hSupp_of_cut _ _ hq, hpair]
        · exact absurd ⟨q, a, y, rfl, hua, huy, hq⟩ hex
      refine ⟨m_fn, ?_, hm_of_cut⟩
      intro e he
      rcases (hEsp_iff e).mp he with ⟨he_surf, a, hae, y, hye, hua, huy, _⟩
      simp only [surf2Edges, L_b, S_b, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map] at he_surf
      rcases he_surf with ⟨he2, _, ⟨t, ht_flt, rfl⟩, he_sub⟩
      rcases List.mem_filter.mp ht_flt with ⟨ht, _⟩
      have hay_ne : a ≠ y := fun h => by subst h; linarith
      have he_eq : e = {a, y} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hae
          · exact Finset.mem_singleton.mp hv' ▸ hye
        · rw [he2, Finset.card_pair hay_ne]
      have hat : a ∈ zhTetFinset t := (Finset.mem_sdiff.mp (he_sub hae)).1
      have hyt : y ∈ zhTetFinset t := (Finset.mem_sdiff.mp (he_sub hye)).1
      have hb_not_e : b ∉ e := fun hbe =>
        (Finset.mem_sdiff.mp (he_sub hbe)).2 (Finset.mem_singleton_self b)
      obtain ⟨q, hq⟩ := hCutIdx_of_mem (a, y) ((hEcut_mem _).mpr ⟨hua, huy, t, ht, hat, hyt⟩)
      rw [he_eq, hm_of_cut a y q hua huy hq, hSupp_of_cut _ _ hq, ← he_eq]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun hve => ⟨hve, fun hvb => hb_not_e (hvb ▸ hve)⟩⟩

    have hPhi_inj : ∀ x ∈ surf2Verts M.n L_b, ∀ y ∈ surf2Verts M.n L_b,
        φ x = φ y → x = y := by
      intro x hx y hy hxy
      have h1 := hPhi_supp_sdiff x hx
      have h2 := hPhi_supp_sdiff y hy
      rw [hxy] at h1
      exact Finset.singleton_injective (h1.symm.trans h2)

    have hMid_inj : ∀ e₁ ∈ E_sp, ∀ e₂ ∈ E_sp, mid e₁ = mid e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hm
      have h1 := hMid_supp_sdiff e₁ he₁
      have h2 := hMid_supp_sdiff e₂ he₂
      rw [hm] at h1
      exact h1.symm.trans h2

    have hDisj_pm : ∀ x ∈ surf2Verts M.n L_b, ∀ e ∈ E_sp, φ x ≠ mid e := by
      intro x hx e he heq
      have h1 := congrArg Finset.card (hPhi_supp_sdiff x hx)
      have h2 := congrArg Finset.card (hMid_supp_sdiff e he)
      have he2 : e.card = 2 := (Finset.mem_filter.mp (hEsp_sub he)).2.1
      rw [heq, h2, he2] at h1
      simp at h1

    have hTetSetInj : ∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets,
        zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
      (List.nodup_map_iff_inj_on (List.Nodup.of_map zhTetFinset hNodup_M)).mp hNodup_M

    obtain ⟨emitTri, hEmitTri_Sb⟩ :
        ∃ emitTri : Finset (Fin M.n) → List (Finset (Fin N₀)),
          ∀ t ∈ S_b, emitTri (zhTetFinset t \ {b}) = g_raw t := by
      classical
      let em : Finset (Fin M.n) → List (Finset (Fin N₀)) := fun T =>
        if hex : ∃ t ∈ S_b, zhTetFinset t \ {b} = T then g_raw (Classical.choose hex) else []
      refine ⟨em, fun t ht => ?_⟩
      dsimp only [em]
      split_ifs with hex
      · rcases Classical.choose_spec hex with ⟨ht', hsdiff_eq⟩
        congr 1
        rcases List.mem_filter.mp ht with ⟨ht_M, hbt⟩
        rcases List.mem_filter.mp ht' with ⟨ht'_M, hbt'⟩
        apply hTetSetInj _ ht'_M _ ht_M
        ext v
        by_cases hvb : v = b
        · subst hvb
          exact ⟨fun _ => of_decide_eq_true hbt, fun _ => of_decide_eq_true hbt'⟩
        · simpa [Finset.mem_sdiff, Finset.mem_singleton, hvb] using
            Finset.ext_iff.mp hsdiff_eq v
      · exact absurd ⟨t, ht, rfl⟩ hex

    have hLkEqEmit :
        ((K_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {z})) = L_b.flatMap emitTri := by
      rw [hLkFlatMapSb]
      dsimp only [L_b]
      rw [List.flatMap_map]
      exact hFlatMapCongr fun t ht => (hEmitTri_Sb t ht).symm

    have hMemEsp_pair : ∀ {T : Finset (Fin M.n)} {a y : Fin M.n},
        T ∈ L_b → a ∈ T → y ∈ T → u a < c → c < u y → y < b →
        ({a, y} : Finset (Fin M.n)) ∈ E_sp ∧ ({y, a} : Finset (Fin M.n)) ∈ E_sp := by
      intro T a y hT haT hyT hua huy hyb
      have hay_ne : a ≠ y := fun h => by subst h; linarith
      have hmem : ({a, y} : Finset (Fin M.n)) ∈ E_sp := by
        rw [hEsp_iff]
        refine ⟨?_, a, by simp, y, by simp, hua, huy, hyb⟩
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.card_pair hay_ne, T, hT, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact haT
        · exact Finset.mem_singleton.mp hv' ▸ hyT
      exact ⟨hmem, Finset.pair_comm a y ▸ hmem⟩

    have hNotEsp_of_no_lt : ∀ {e : Finset (Fin M.n)},
        (∀ x ∈ e, c < u x) → e ∉ E_sp := by
      intro e hall he
      rcases (hEsp_iff e).mp he with ⟨_, a, hae, _, _, hua, _, _⟩
      linarith [hall a hae]

    have hNotEsp_of_no_gt : ∀ {e : Finset (Fin M.n)},
        (∀ x ∈ e, u x < c) → e ∉ E_sp := by
      intro e hall he
      rcases (hEsp_iff e).mp he with ⟨_, _, _, y, hye, _, huy, _⟩
      linarith [hall y hye]

    have hNotEsp_of_gt_ge_b : ∀ {e : Finset (Fin M.n)},
        (∀ y ∈ e, c < u y → ¬ y < b) → e ∉ E_sp := by
      intro e hall he
      rcases (hEsp_iff e).mp he with ⟨_, _, _, y, hye, _, huy, hyb⟩
      exact hall y hye huy hyb

    
    have hArms : ∀ T ∈ L_b,
        ((∀ e ∈ E_sp, ¬ (e ⊆ T)) ∧ emitTri T = [T.image φ]) ∨
        (∃ p₀ p₁ q : Fin M.n,
          T = {p₀, p₁, q} ∧
          ({p₀, p₁} : Finset (Fin M.n)) ∈ E_sp ∧
          ({p₀, q} : Finset (Fin M.n)) ∉ E_sp ∧
          ({p₁, q} : Finset (Fin M.n)) ∉ E_sp ∧
          emitTri T =
            [({mid {p₀, p₁}, φ p₀, φ q} : Finset (Fin N₀)),
             ({mid {p₀, p₁}, φ p₁, φ q} : Finset (Fin N₀))]) ∨
        (∃ w p₀ p₁ : Fin M.n,
          T = {w, p₀, p₁} ∧
          ({w, p₀} : Finset (Fin M.n)) ∈ E_sp ∧
          ({w, p₁} : Finset (Fin M.n)) ∈ E_sp ∧
          ({p₀, p₁} : Finset (Fin M.n)) ∉ E_sp ∧
          emitTri T =
            [({mid {w, p₀}, mid {w, p₁}, φ w} : Finset (Fin N₀)),
             ({mid {w, p₀}, mid {w, p₁}, φ p₁} : Finset (Fin N₀)),
             ({mid {w, p₀}, φ p₀, φ p₁} : Finset (Fin N₀))]) := by
      intro T hT_Lb
      rcases List.mem_map.mp hT_Lb with ⟨t, ht_Sb, hT_def⟩
      rcases List.mem_filter.mp ht_Sb with ⟨ht, hbt_dec⟩
      have hb_t : b ∈ zhTetFinset t := of_decide_eq_true hbt_dec
      have hEmitT : emitTri T = g_raw t := hT_def ▸ hEmitTri_Sb t ht_Sb
      rcases hSplitAB t ht with ⟨hAllLt, _⟩ |
          ⟨hAllGt, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
          ⟨a₀, a₁, a₂, b', e₀, e₁, e₂, zb, posPar, ha01, ha12, hs_eq,
            ha₀, ha₁, ha₂, hb'_gt, he₀, he₁, he₂, hzb, hEm⟩ |
          ⟨a, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, posPar, hb01, hb12, hs_eq,
            ha, hb₀, hb₁, hb₂, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩ |
          ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, posPar, ha01, hb01, hs_eq,
            ha₀, ha₁, hb₀, hb₁, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩
      · 
        linarith [hAllLt b hb_t]
      · 
        left
        refine ⟨fun e he he_sub => hNotEsp_of_no_lt
          (fun x hxe => hAllGt x (hT_def ▸ he_sub hxe |> Finset.mem_sdiff.mp |>.1)) he, ?_⟩
        rw [hEmitT, ← hT_def]
        refine hUncutTetLk φ hb_t hEm
          (hPhi_orig (hAllGt _ (by simp [zhTetFinset])) hz₀)
          (hPhi_orig (hAllGt _ (by simp [zhTetFinset])) hz₁)
          (hPhi_orig (hAllGt _ (by simp [zhTetFinset])) hz₂)
          (hPhi_orig (hAllGt _ (by simp [zhTetFinset])) hz₃)
          (hPhi_orig hb_gt hOrig_z)
          (fun x hxt hpx_z => ?_)
        obtain ⟨qx, hqx⟩ := hOrigIdx_of_mem x ((hVorig_mem _).mpr (hAllGt x hxt))
        have hsq : suppRaw (φ x) = {x} := by
          rw [hPhi_orig (hAllGt x hxt) hqx, hSupp_of_orig _ _ hqx]
        exact Finset.singleton_injective (hsq.symm.trans ((congrArg suppRaw hpx_z).trans hSupp_z))
      · 
        have hb_eq : b = b' := by
          have hb_in : b ∈ ({a₀, a₁, a₂, b'} : Finset (Fin M.n)) := hs_eq ▸ hb_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
          rcases hb_in with rfl | rfl | rfl | rfl <;> try linarith
          rfl
        subst hb_eq
        have hz_zb : z = zb := Option.some.inj (hOrig_z.symm.trans hzb)
        have hTeq : T = {a₀, a₁, a₂} := by
          rw [← hT_def, hs_eq]
          exact hSdiff4_4 (by intro h; subst h; linarith)
            (by intro h; subst h; linarith) (by intro h; subst h; linarith)
        left
        refine ⟨fun e he he_sub => hNotEsp_of_no_gt (fun x hxe => by
            have hx3 := hTeq ▸ he_sub hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
            rcases hx3 with rfl | rfl | rfl <;> assumption) he, ?_⟩
        rw [hEmitT]
        dsimp only [g_raw]
        rw [hEm, hz_zb]
        have hf_eq : zhTetFinset (kstOrientFix (e₀, e₁, e₂, zb) posPar) = {e₀, e₁, e₂, zb} := by
          rw [hOrientFinset]; rfl
        have hz_in : decide (zb ∈ ({e₀, e₁, e₂, zb} : Finset (Fin N₀))) = true := by simp
        simp only [List.filter_cons, hf_eq, hz_in, ↓reduceIte, List.filter_nil,
          List.map_cons, List.map_nil]
        rw [hSdiff4_4 (hz_zb ▸ hOrigNeCut (hSupp_of_cut _ _ he₀) ha₀)
              (hz_zb ▸ hOrigNeCut (hSupp_of_cut _ _ he₁) ha₁)
              (hz_zb ▸ hOrigNeCut (hSupp_of_cut _ _ he₂) ha₂),
            hTeq, hImage3, hPhi_cut ha₀ he₀, hPhi_cut ha₁ he₁, hPhi_cut ha₂ he₂]
      · 
        have hb02 : b₀ < b₂ := lt_trans hb01 hb12
        have hsB0 := hSupp_of_cut _ _ hB₀
        have hsB1 := hSupp_of_cut _ _ hB₁
        have hsB2 := hSupp_of_cut _ _ hB₂
        have hsT0 := hSupp_of_orig _ _ hT₀
        have hsT1 := hSupp_of_orig _ _ hT₁
        have hsT2 := hSupp_of_orig _ _ hT₂
        have hb_cases : b = b₀ ∨ b = b₁ ∨ b = b₂ := by
          have hb_in : b ∈ ({a, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ hb_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
          rcases hb_in with rfl | rfl | rfl | rfl
          · exfalso; linarith
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hb_cases with rfl | rfl | rfl
        · 
          have hz_T0 : z = T₀ := Option.some.inj (hOrig_z.symm.trans hT₀)
          have hTeq : T = {a, b₁, b₂} := by
            rw [← hT_def, hs_eq]
            exact hSdiff4_2 (by intro h; subst h; linarith) (ne_of_lt hb01) (ne_of_lt hb02)
          left
          refine ⟨fun e he he_sub => hNotEsp_of_gt_ge_b (fun y hye huy => by
              have hy3 := hTeq ▸ he_sub hye
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
              rcases hy3 with rfl | rfl | rfl
              · linarith
              · exact not_lt_of_gt hb01
              · exact not_lt_of_gt hb02) he, ?_⟩
          rw [hEmitT]
          dsimp only [g_raw]
          rw [hEm, hz_T0, hPrismLkT0 B₀ B₁ B₂ T₀ T₁ T₂ posPar
            (hz_T0 ▸ hOrigNeCut hsB0 ha) (hz_T0 ▸ hOrigNeCut hsB1 ha)
            (hz_T0 ▸ hOrigNeCut hsB2 ha) (hz_T0 ▸ hOrigNeOrig hsT1 (ne_of_lt hb01))
            (hz_T0 ▸ hOrigNeOrig hsT2 (ne_of_lt hb02)),
            hTeq, hImage3, hPhi_cut ha hB₀, hPhi_orig hb₁ hT₁, hPhi_orig hb₂ hT₂]
        · 
          have hz_T1 : z = T₁ := Option.some.inj (hOrig_z.symm.trans hT₁)
          have hTeq : T = {a, b₀, b₂} := by
            rw [← hT_def, hs_eq]
            exact hSdiff4_3 (by intro h; subst h; linarith) (ne_of_gt hb01) (ne_of_lt hb12)
          right; left
          refine ⟨a, b₀, b₂, hTeq,
            (hMemEsp_pair hT_Lb (by rw [hTeq]; simp) (by rw [hTeq]; simp) ha hb₀ hb01).1,
            hNotEsp_of_gt_ge_b (fun y hye huy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hye
              rcases hye with rfl | rfl
              · linarith
              · exact not_lt_of_gt hb12),
            hNotEsp_of_no_lt (fun y hye => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hye
              rcases hye with rfl | rfl <;> assumption), ?_⟩
          rw [hEmitT]
          dsimp only [g_raw]
          rw [hEm, hz_T1, hPrismLkT1 B₀ B₁ B₂ T₀ T₁ T₂ posPar
            (hz_T1 ▸ hOrigNeCut hsB0 ha) (hz_T1 ▸ hOrigNeCut hsB1 ha)
            (hz_T1 ▸ hOrigNeCut hsB2 ha) (hz_T1 ▸ hOrigNeOrig hsT0 (ne_of_gt hb01))
            (hz_T1 ▸ hOrigNeOrig hsT2 (ne_of_lt hb12)),
            hMid_of_cut a b₀ B₀ ha hb₀ hB₀, hPhi_cut ha hB₁,
            hPhi_orig hb₀ hT₀, hPhi_orig hb₂ hT₂]
        · 
          have hz_T2 : z = T₂ := Option.some.inj (hOrig_z.symm.trans hT₂)
          have hTeq : T = {a, b₀, b₁} := by
            rw [← hT_def, hs_eq]
            exact hSdiff4_4 (by intro h; subst h; linarith) (ne_of_gt hb02) (ne_of_gt hb12)
          right; right
          refine ⟨a, b₀, b₁, hTeq,
            (hMemEsp_pair hT_Lb (by rw [hTeq]; simp) (by rw [hTeq]; simp) ha hb₀ hb02).1,
            (hMemEsp_pair hT_Lb (by rw [hTeq]; simp) (by rw [hTeq]; simp) ha hb₁ hb12).1,
            hNotEsp_of_no_lt (fun y hye => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hye
              rcases hye with rfl | rfl <;> assumption), ?_⟩
          rw [hEmitT]
          dsimp only [g_raw]
          rw [hEm, hz_T2, hPrismLkT2 B₀ B₁ B₂ T₀ T₁ T₂ posPar
            (hz_T2 ▸ hOrigNeCut hsB0 ha) (hz_T2 ▸ hOrigNeCut hsB1 ha)
            (hz_T2 ▸ hOrigNeCut hsB2 ha) (hz_T2 ▸ hOrigNeOrig hsT0 (ne_of_gt hb02))
            (hz_T2 ▸ hOrigNeOrig hsT1 (ne_of_gt hb12)),
            hMid_of_cut a b₀ B₀ ha hb₀ hB₀, hMid_of_cut a b₁ B₁ ha hb₁ hB₁,
            hPhi_cut ha hB₂, hPhi_orig hb₀ hT₀, hPhi_orig hb₁ hT₁]
      · 
        have hsB0 := hSupp_of_cut _ _ hB₀
        have hsB1 := hSupp_of_cut _ _ hB₁
        have hsB2 := hSupp_of_orig _ _ hB₂
        have hsT0 := hSupp_of_cut _ _ hT₀
        have hsT1 := hSupp_of_cut _ _ hT₁
        have hsT2 := hSupp_of_orig _ _ hT₂
        have hb_cases : b = b₀ ∨ b = b₁ := by
          have hb_in : b ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ hb_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
          rcases hb_in with rfl | rfl | rfl | rfl
          · exfalso; linarith
          · exfalso; linarith
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hb_cases with rfl | rfl
        · 
          have hz_B2 : z = B₂ := Option.some.inj (hOrig_z.symm.trans hB₂)
          have hTeq : T = {a₀, a₁, b₁} := by
            rw [← hT_def, hs_eq]
            exact hSdiff4_3 (by intro h; subst h; linarith)
              (by intro h; subst h; linarith) (ne_of_lt hb01)
          left
          refine ⟨fun e he he_sub => hNotEsp_of_gt_ge_b (fun y hye huy => by
              have hy3 := hTeq ▸ he_sub hye
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
              rcases hy3 with rfl | rfl | rfl
              · linarith
              · linarith
              · exact not_lt_of_gt hb01) he, ?_⟩
          rw [hEmitT]
          dsimp only [g_raw]
          rw [hEm, hz_B2, hPrismLkB2 B₀ B₁ B₂ T₀ T₁ T₂ posPar
            (hz_B2 ▸ hOrigNeCut hsB0 ha₀) (hz_B2 ▸ hOrigNeCut hsB1 ha₁)
            (hz_B2 ▸ hOrigNeCut hsT0 ha₀) (hz_B2 ▸ hOrigNeCut hsT1 ha₁)
            (hz_B2 ▸ hOrigNeOrig hsT2 (ne_of_lt hb01)),
            hTeq, hImage3, hPhi_cut ha₀ hB₀, hPhi_cut ha₁ hB₁, hPhi_orig hb₁ hT₂]
        · 
          have hz_T2 : z = T₂ := Option.some.inj (hOrig_z.symm.trans hT₂)
          have hTeq : T = {b₀, a₀, a₁} := by
            rw [← hT_def, hs_eq]
            exact hSdiff4_2_swap (by intro h; subst h; linarith)
              (by intro h; subst h; linarith) (ne_of_gt hb01)
          right; right
          have hm0 : mid {b₀, a₀} = B₀ := by
            rw [Finset.pair_comm b₀ a₀]; exact hMid_of_cut a₀ b₀ B₀ ha₀ hb₀ hB₀
          have hm1 : mid {b₀, a₁} = B₁ := by
            rw [Finset.pair_comm b₀ a₁]; exact hMid_of_cut a₁ b₀ B₁ ha₁ hb₀ hB₁
          refine ⟨b₀, a₀, a₁, hTeq,
            (hMemEsp_pair hT_Lb (by rw [hTeq]; simp) (by rw [hTeq]; simp) ha₀ hb₀ hb01).2,
            (hMemEsp_pair hT_Lb (by rw [hTeq]; simp) (by rw [hTeq]; simp) ha₁ hb₀ hb01).2,
            hNotEsp_of_no_gt (fun y hye => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hye
              rcases hye with rfl | rfl <;> assumption), ?_⟩
          rw [hEmitT]
          dsimp only [g_raw]
          rw [hEm, hz_T2, hPrismLkT2 B₀ B₁ B₂ T₀ T₁ T₂ posPar
            (hz_T2 ▸ hOrigNeCut hsB0 ha₀) (hz_T2 ▸ hOrigNeCut hsB1 ha₁)
            (hz_T2 ▸ hOrigNeOrig hsB2 (ne_of_gt hb01))
            (hz_T2 ▸ hOrigNeCut hsT0 ha₀) (hz_T2 ▸ hOrigNeCut hsT1 ha₁),
            hm0, hm1, hPhi_orig hb₀ hB₂, hPhi_cut ha₀ hT₀, hPhi_cut ha₁ hT₁]

    obtain ⟨hEulerSub, hConn2DSub, hVertConnSub⟩ :=
      hSubdivSphere M.n N₀ L_b E_sp φ mid emitTri hClosed_Lb hConn_Lb hEuler_Lb
        hEsp_sub hPhi_inj hMid_inj hDisj_pm hArms
    rw [← hLkEqEmit] at hEulerSub hConn2DSub hVertConnSub
    exact ⟨⟨hLkNe, hLkNodup, hLkCard3, hEdgeMult2_cut,
        fun v' hv' => ⟨hVertConnSub v' hv', hVertDeg2_cut v' hv'⟩⟩,
      hConn2DSub, hEulerSub⟩

  · 
    obtain ⟨f_M0, hf_M0, hb_fM0⟩ := (hOrigBdryIff z hcz b hπ_z).mp hz_bdry
    rcases (hLinks_M b).2 ⟨f_M0, hf_M0, hb_fM0⟩ with ⟨hDisk_Lb, _, hBdryStar_b⟩

    have hStarAllAbove : ∀ t ∈ M.tets, b ∈ zhTetFinset t → ∀ x ∈ zhTetFinset t, c < u x := by
      intro t ht hb_t x hx
      by_contra hnot
      have hux_lt : u x < c := lt_of_le_of_ne (le_of_not_gt hnot) (hNe x)
      exact hIso t ht ⟨x, hx, hux_lt⟩ ⟨b, hb_t, hb_gt⟩ b hb_t f_M0 hf_M0 hb_fM0

    let ι : Fin M.n → Fin N₀ := fun x =>
      match kstOrigIdx M u c x with | some q => q | none => z

    have hι_of_orig : ∀ {x : Fin M.n} {q : Fin N₀},
        kstOrigIdx M u c x = some q → ι x = q := by
      intro x q hq; dsimp only [ι]; rw [hq]

    have hι_props_above : ∀ {x : Fin M.n}, c < u x →
        kstOrigIdx M u c x = some (ι x) ∧
        suppRaw (ι x) = {x} ∧
        kstIotaCarr M u c (Pi.single (ι x) 1) = Pi.single x 1 := by
      intro x hux
      obtain ⟨q, hq⟩ := hOrigIdx_of_mem x ((hVorig_mem _).mpr hux)
      rw [hι_of_orig hq]
      exact ⟨hq, hSupp_of_orig _ _ hq, hπ_single_orig hq⟩

    have hι_b : ι b = z := hι_of_orig hOrig_z

    have hι_inj_above : ∀ {x y : Fin M.n},
        c < u x → c < u y → ι x = ι y → x = y := by
      intro x y hux huy heq
      have hsx := (hι_props_above hux).2.1
      have hsy := (hι_props_above huy).2.1
      rw [heq] at hsx
      exact Finset.singleton_injective (hsx.symm.trans hsy)

    have hUncutEmit : ∀ t ∈ M.tets, (∀ y ∈ zhTetFinset t, c < u y) →
        kstEmitTets M u c t = [(ι t.1, ι t.2.1, ι t.2.2.1, ι t.2.2.2)] := by
      intro t ht hall
      rcases hSplitAB t ht with ⟨hAllLt, _⟩ |
          ⟨_, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
          ⟨a₀, _, _, _, _, _, _, _, _, _, _, hs_eq, ha₀, _, _, _, _, _, _, _, _⟩ |
          ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, hs_eq, ha, _, _, _, _, _, _, _, _, _, _⟩ |
          ⟨a₀, _, _, _, _, _, _, _, _, _, _, _, _, hs_eq, ha₀, _, _, _, _, _, _, _, _, _, _⟩
      · exfalso; linarith [hAllLt t.1 (by simp [zhTetFinset]), hall t.1 (by simp [zhTetFinset])]
      · rw [hEm, hι_of_orig hz₀, hι_of_orig hz₁, hι_of_orig hz₂, hι_of_orig hz₃]
      · exfalso; linarith [hall a₀ (by rw [hs_eq]; simp)]
      · exfalso; linarith [hall a (by rw [hs_eq]; simp)]
      · exfalso; linarith [hall a₀ (by rw [hs_eq]; simp)]

    have hLkEqMap :
        ((K_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {z})) = L_b.map (fun T => T.image ι) := by
      rw [hLkFlatMapSb]
      have hCongrSb : S_b.flatMap g_raw =
          S_b.flatMap (fun t => [(zhTetFinset t \ {b}).image ι]) := by
        refine hFlatMapCongr fun t ht_Sb => ?_
        rcases List.mem_filter.mp ht_Sb with ⟨ht, hbt_dec⟩
        have hb_t : b ∈ zhTetFinset t := of_decide_eq_true hbt_dec
        have hall := hStarAllAbove t ht hb_t
        exact hUncutTetLk ι hb_t (hUncutEmit t ht hall) rfl rfl rfl rfl hι_b
          (fun x hxt hix => hι_inj_above (hall x hxt) hb_gt (hix.trans hι_b.symm))
      rw [hCongrSb, hFlatMapSing]
      dsimp only [L_b]
      rw [List.map_map]
      rfl

    have hInj_ι_Lb : Set.InjOn ι (surf2Verts M.n L_b : Set (Fin M.n)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, surf2Verts, L_b, S_b, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_map] at hx hy
      rcases hx with ⟨_, ⟨tx, htx_flt, rfl⟩, hx_s⟩
      rcases hy with ⟨_, ⟨ty, hty_flt, rfl⟩, hy_s⟩
      rcases List.mem_filter.mp htx_flt with ⟨htx, hbtx⟩
      rcases List.mem_filter.mp hty_flt with ⟨hty, hbty⟩
      exact hι_inj_above
        (hStarAllAbove tx htx (of_decide_eq_true hbtx) x (Finset.mem_sdiff.mp hx_s).1)
        (hStarAllAbove ty hty (of_decide_eq_true hbty) y (Finset.mem_sdiff.mp hy_s).1) hxy

    have hDisk_cut : IsCombDisk2 N₀
        ((K_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {z})) := by
      rw [hLkEqMap]
      exact hCombDisk2_relab L_b ι hDisk_Lb hInj_ι_Lb

    refine ⟨hDisk_cut, hLkBdryIff, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hw_star, hw_bdry⟩
      rcases hw_star with ⟨t', ht'_cut, hzt', hw_t'⟩
      obtain ⟨t, ht, hRef_t'⟩ := hRef_cut t' ht'_cut
      have hπw_t : kstIotaCarr M u c w ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        hRef_t' (Set.mem_image_of_mem _ hw_t')
      have hπz_t : Pi.single b (1 : ℝ) ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        hπ_z ▸ hRef_t' (Set.mem_image_of_mem _ (hSingleSimp hzt'))
      have hb_t : b ∈ zhTetFinset t := by
        by_contra hbn
        have h0 := hπz_t.2.2 b hbn
        simp at h0
      have hEvalGt : c < pecsLinEval u (kstIotaCarr M u c w) :=
        hEvalGtOfAllGt hπw_t (hStarAllAbove t ht hb_t)
      have hπw_union :
          kstIotaCarr M u c w ∈
            {w' ∈ M.bdryCarrier | c ≤ pecsLinEval u w'} ∪
            {w' ∈ M.carrier | pecsLinEval u w' = c} :=
        (Set.ext_iff.mp hBdry_cut _).mp (Set.mem_image_of_mem _ hw_bdry)
      have hπw_bdryM : kstIotaCarr M u c w ∈ M.bdryCarrier := by
        rcases hπw_union with ⟨hbM, _⟩ | ⟨_, heq_c⟩
        · exact hbM
        · exfalso; linarith
      have hπw_inter : kstIotaCarr M u c w ∈ M.closedStar b ∩ M.bdryCarrier :=
        ⟨⟨t, ht, hb_t, hπw_t⟩, hπw_bdryM⟩
      rw [hBdryStar_b] at hπw_inter
      rcases hπw_inter with ⟨f_M, hf_M_bdry, hb_fM, hπw_fM⟩
      have hfM_ne : M.tets.filter (fun s => decide (f_M ⊆ zhTetFinset s)) ≠ [] := by
        intro hnil; have hlen := hf_M_bdry.2; rw [hnil] at hlen; exact Nat.zero_ne_one hlen
      obtain ⟨s₀, hs₀_flt⟩ := List.exists_mem_of_ne_nil _ hfM_ne
      rcases List.mem_filter.mp hs₀_flt with ⟨hs₀_M, hfM_s₀_dec⟩
      have hfM_s₀ : f_M ⊆ zhTetFinset s₀ := of_decide_eq_true hfM_s₀_dec
      have hfM_above : ∀ x ∈ f_M, c < u x := fun x hx =>
        hStarAllAbove s₀ hs₀_M (hfM_s₀ hb_fM) x (hfM_s₀ hx)
      let f : Finset (Fin N₀) := f_M.image ι
      have hf_card3 : f.card = 3 :=
        (Finset.card_image_of_injOn
          (fun x hx y hy h => hι_inj_above (hfM_above x hx) (hfM_above y hy) h)).trans hf_M_bdry.1
      have hz_f : z ∈ f := hι_b ▸ Finset.mem_image_of_mem ι hb_fM
      have hf_bdry_cut : K_cut.isBdryFace f := by
        refine ⟨hf_card3, ?_⟩
        dsimp only [K_cut, ZHCombMan3.isBdryFace]
        rw [List.filter_flatMap, List.length_flatMap]
        have h1 := hf_M_bdry.2
        rw [hFilterLenAsSum] at h1
        rw [← h1]
        congr 1
        refine List.map_congr_left fun s hs => ?_
        by_cases hsub : f_M ⊆ zhTetFinset s
        · rw [if_pos (decide_eq_true hsub)]
          have hall_s := hStarAllAbove s hs (hsub hb_fM)
          rw [hUncutEmit s hs hall_s]
          have htet_im : zhTetFinset (ι s.1, ι s.2.1, ι s.2.2.1, ι s.2.2.2) =
              (zhTetFinset s).image ι := by ext q; simp [zhTetFinset]
          have hf_sub_im : f ⊆ zhTetFinset (ι s.1, ι s.2.1, ι s.2.2.1, ι s.2.2.2) := by
            rw [htet_im]; exact Finset.image_subset_image hsub
          simp [decide_eq_true hf_sub_im]
        · have hdecF : decide (f_M ⊆ zhTetFinset s) = false := decide_eq_false hsub
          rw [hdecF, if_neg Bool.false_ne_true]
          suffices hnil : (kstEmitTets M u c s).filter
              (fun t' => decide (f ⊆ zhTetFinset t')) = [] by rw [hnil]; rfl
          rw [List.filter_eq_nil_iff]
          intro τ hτ hfτ_dec
          have hfτ : f ⊆ zhTetFinset τ := of_decide_eq_true hfτ_dec
          apply hsub
          intro x hxfM
          have hix_τ : ι x ∈ zhTetFinset τ := hfτ (Finset.mem_image_of_mem ι hxfM)
          have hsupp_sub := hEmitSuppSub s hs τ hτ (ι x) hix_τ
          rw [(hι_props_above (hfM_above x hxfM)).2.1] at hsupp_sub
          exact hsupp_sub (Finset.mem_singleton_self x)
      let w_f : Fin N₀ → ℝ :=
        ∑ x ∈ f_M, (kstIotaCarr M u c w x) • (Pi.single (ι x) (1 : ℝ) : Fin N₀ → ℝ)
      have hwf_simp : w_f ∈ zhSimplexCarrier N₀ f := by
        refine ⟨?_, ?_, ?_⟩
        · intro q
          dsimp only [w_f]
          rw [Finset.sum_apply]
          refine Finset.sum_nonneg fun x _ => ?_
          rw [Pi.smul_apply, smul_eq_mul]
          refine mul_nonneg (hπw_fM.1 x) ?_
          by_cases hq : q = ι x
          · subst hq; simp
          · rw [Pi.single_eq_of_ne hq]
        · dsimp only [w_f]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          have hsum1 : ∑ x ∈ f_M, ∑ y : Fin N₀,
              kstIotaCarr M u c w x * (Pi.single (ι x) (1 : ℝ) : Fin N₀ → ℝ) y =
              ∑ x ∈ f_M, kstIotaCarr M u c w x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum, hSumSingle, mul_one]
          rw [hsum1, ← hπw_fM.2.1]
          exact Finset.sum_subset (Finset.subset_univ f_M) fun x _ hx => hπw_fM.2.2 x hx
        · intro q hqf
          dsimp only [w_f]
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun x hxfM => ?_
          have hq_ne : q ≠ ι x := fun h => hqf (h ▸ Finset.mem_image_of_mem ι hxfM)
          simp [Pi.single_eq_of_ne hq_ne]
      have hLinMapSum : ∀ {α : Type}
          (L_map : (Fin (kstCutMan M u c).n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
          (s : Finset α) (g : α → (Fin (kstCutMan M u c).n → ℝ)),
          L_map (∑ x ∈ s, g x) = ∑ x ∈ s, L_map (g x) :=
        fun _ _ _ => by rw [map_sum]
      have hLinMapSmul : ∀ (L_map : (Fin (kstCutMan M u c).n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
          (r : ℝ) (v : Fin (kstCutMan M u c).n → ℝ),
          L_map (r • v) = r • L_map v :=
        fun _ _ _ => by rw [LinearMap.map_smul]
      have hsum_id_gen : ∀ v_M : Fin M.n → ℝ, v_M ∈ zhSimplexCarrier M.n f_M →
          ∑ x ∈ f_M, (v_M x) • (Pi.single x (1 : ℝ) : Fin M.n → ℝ) = v_M := by
        intro v_M hv_M
        ext y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hy : y ∈ f_M
        · rw [Finset.sum_eq_single y
            (fun x _ hxy => by rw [Pi.single_eq_of_ne (Ne.symm hxy), mul_zero])
            (fun hnot => absurd hy hnot), Pi.single_eq_same, mul_one]
        · refine (Finset.sum_eq_zero fun x hx => ?_).trans (hv_M.2.2 y hy).symm
          have hyx : y ≠ x := fun h => hy (h ▸ hx)
          rw [Pi.single_eq_of_ne hyx, mul_zero]
      have hπ_wf : kstIotaCarr M u c w_f = kstIotaCarr M u c w :=
        (hLinMapSum (kstIotaCarr M u c) f_M
          (fun x => (kstIotaCarr M u c w x) • (Pi.single (ι x) (1 : ℝ) : Fin N₀ → ℝ))).trans
        ((Finset.sum_congr rfl fun x hx =>
          (hLinMapSmul (kstIotaCarr M u c) (kstIotaCarr M u c w x)
            (Pi.single (ι x) (1 : ℝ) : Fin N₀ → ℝ)).trans
          (congrArg ((kstIotaCarr M u c w x) • ·) (hι_props_above (hfM_above x hx)).2.2)).trans
        (hsum_id_gen (kstIotaCarr M u c w) hπw_fM))
      have hw_eq : w = w_f := hInj_cut
        ⟨t', ht'_cut, hw_t'⟩
        (hBdrySubCarr K_cut ⟨f, hf_bdry_cut, hwf_simp⟩)
        hπ_wf.symm
      exact ⟨f, hf_bdry_cut, hz_f, hw_eq ▸ hwf_simp⟩
    · rintro ⟨f, hf_bdry, hzf, hwf⟩
      have hf_ne : K_cut.tets.filter (fun t' => decide (f ⊆ zhTetFinset t')) ≠ [] := by
        intro hnil; have hlen := hf_bdry.2; rw [hnil] at hlen; exact Nat.zero_ne_one hlen
      obtain ⟨t', ht'_flt⟩ := List.exists_mem_of_ne_nil _ hf_ne
      rcases List.mem_filter.mp ht'_flt with ⟨ht'_mem, hft'_dec⟩
      have hft' : f ⊆ zhTetFinset t' := of_decide_eq_true hft'_dec
      exact ⟨⟨t', ht'_mem, hft' hzf,
          hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hft' hif))⟩,
        ⟨f, hf_bdry, hwf⟩⟩


theorem pecs_kst_cut_vert_closed_star_bdry : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      let M_cut := kstCutMan M u c
      let π_cut := kstIotaCarr M u c
      π_cut '' M_cut.bdryCarrier =
        {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} →
      ∀ z : Fin M_cut.n, kstIsCut M u c z = true →
        M_cut.closedStar z ∩ M_cut.bdryCarrier =
          {w : Fin M_cut.n → ℝ | ∃ f : Finset (Fin M_cut.n),
            M_cut.isBdryFace f ∧ z ∈ f ∧ w ∈ zhSimplexCarrier M_cut.n f} :=
by
  have hSimpMono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)} {w : Fin n → ℝ},
      s₁ ⊆ s₂ → w ∈ zhSimplexCarrier n s₁ → w ∈ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ w hsub hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs₁ => hi (hsub hs₁))⟩
  have hSingleSimplex : ∀ {n : ℕ} {x : Fin n} {S : Finset (Fin n)},
      x ∈ S → (Pi.single x (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n S := by
    intro n x S hxS
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases hix : i = x <;> simp [hix]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ x) h
    · have hne : i ≠ x := fun h => hi (h ▸ hxS)
      exact Pi.single_eq_of_ne hne 1
  have hTwoCombSimplex : ∀ {n : ℕ} {x₁ x₂ : Fin n} {S : Finset (Fin n)} {r₁ r₂ : ℝ},
      x₁ ∈ S → x₂ ∈ S → 0 ≤ r₁ → 0 ≤ r₂ → r₁ + r₂ = 1 →
      r₁ • (Pi.single x₁ (1 : ℝ) : Fin n → ℝ) + r₂ • (Pi.single x₂ (1 : ℝ) : Fin n → ℝ) ∈
        zhSimplexCarrier n S := by
    intro n x₁ x₂ S r₁ r₂ hx₁ hx₂ hr₁ hr₂ hsum
    have hs₁ := hSingleSimplex hx₁
    have hs₂ := hSingleSimplex hx₂
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hr₁ (hs₁.1 i)) (mul_nonneg hr₂ (hs₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs₁.2.1, hs₂.2.1]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs₁.2.2 i hi, hs₂.2.2 i hi,
        mul_zero, add_zero]
  have hSimpConv : ∀ {m k : ℕ} (S : Finset (Fin m)) (T : Finset (Fin k))
      (V : Fin m → Fin k → ℝ) (w : Fin m → ℝ),
      w ∈ zhSimplexCarrier m S →
      (∀ y ∈ S, V y ∈ zhSimplexCarrier k T) →
      (∑ y : Fin m, w y • V y) ∈ zhSimplexCarrier k T := by
    intro m k S T V w hw hV
    have hSumRestrict : (∑ y : Fin m, w y • V y) = ∑ y ∈ S, w y • V y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro y _ hy
      rw [hw.2.2 y hy, zero_smul]
    have hwSumS : ∑ y ∈ S, w y = 1 := by
      rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => hw.2.2 y hy)
    rw [hSumRestrict]
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun y hy => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hw.1 y) ((hV y hy).1 i)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ y ∈ S, ∑ i : Fin k, w y * V y i
          = ∑ y ∈ S, w y * (∑ i : Fin k, V y i) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← Finset.mul_sum]
        _ = ∑ y ∈ S, w y * 1 := by
              refine Finset.sum_congr rfl fun y hy => ?_
              rw [(hV y hy).2.1]
        _ = ∑ y ∈ S, w y := by simp
        _ = 1 := hwSumS
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Pi.smul_apply, smul_eq_mul, (hV y hy).2.2 i hi, mul_zero]
  have hSimpExistsPos : ∀ {k : ℕ} {f : Finset (Fin k)} {q : Fin k → ℝ},
      q ∈ zhSimplexCarrier k f → ∃ v₀ ∈ f, q v₀ ≠ 0 := by
    intro k f q hq
    by_contra hall
    have hzero : ∑ i : Fin k, q i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ f
      · by_contra hne
        exact hall ⟨i, hi, hne⟩
      · exact hq.2.2 i hi
    linarith [hq.2.1]
  have hFlatMapFilterSingle : ∀ {α β : Type} (L : List α) (g : α → List β)
      (p : β → Bool) (x₀ : α),
      L.Nodup → x₀ ∈ L → (∀ x ∈ L, x ≠ x₀ → (g x).filter p = []) →
      ((L.flatMap g).filter p).length = ((g x₀).filter p).length := by
    intro α β L g p x₀ hL hx₀ hZero
    induction L with
    | nil => cases hx₀
    | cons a tl ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append]
      rcases List.nodup_cons.mp hL with ⟨ha_not_tl, htl_nodup⟩
      rcases List.mem_cons.mp hx₀ with rfl | hx₀_tl
      · have htl_nil : (tl.flatMap g).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          rcases List.mem_flatMap.mp hy with ⟨x, hx_tl, hy_gx⟩
          have hx_ne : x ≠ x₀ := fun h => ha_not_tl (h ▸ hx_tl)
          have hnil := hZero x (List.mem_cons_of_mem x₀ hx_tl) hx_ne
          exact List.filter_eq_nil_iff.mp hnil y hy_gx
        rw [htl_nil]
        simp
      · have ha_ne : a ≠ x₀ := fun h => ha_not_tl (h ▸ hx₀_tl)
        rw [hZero a List.mem_cons_self ha_ne]
        simp only [List.length_nil, Nat.zero_add]
        exact ih htl_nodup hx₀_tl (fun x hx hne => hZero x (List.mem_cons_of_mem a hx) hne)
  have hCard3 : ∀ {α : Type} [DecidableEq α] {x y w : α},
      x ≠ y → x ≠ w → y ≠ w → ({x, y, w} : Finset α).card = 3 := by
    intro α _ x y w hxy hxw hyw
    have hx_not : x ∉ ({y, w} : Finset α) := by simp [hxy, hxw]
    have hy_not : y ∉ ({w} : Finset α) := by simp [hyw]
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
      Finset.card_singleton]
  have hOrientFixFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N tet posPar
    cases posPar
    · ext x
      simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rfl
  have hFindFinEq : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α) (i : Fin l.length),
      kstFindFin l x = some i → l[i.val]'i.isLt = x := by
    intro α _ l x i hfind
    have hs := List.find?_some hfind
    exact beq_iff_eq.mp hs
  have hLinEvalSingle : ∀ {n : ℕ} (u₀ : Fin n → ℝ) (v : Fin n),
      pecsLinEval u₀ (Pi.single v (1 : ℝ)) = u₀ v := by
    intro n u₀ v
    unfold pecsLinEval
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hLinEvalTwo : ∀ {n : ℕ} (u₀ : Fin n → ℝ) (v₁ v₂ : Fin n) (r₁ r₂ : ℝ),
      pecsLinEval u₀
        (r₁ • (Pi.single v₁ (1 : ℝ) : Fin n → ℝ) + r₂ • (Pi.single v₂ (1 : ℝ) : Fin n → ℝ)) =
        r₁ * u₀ v₁ + r₂ * u₀ v₂ := by
    intro n u₀ v₁ v₂ r₁ r₂
    let s₁ : Fin n → ℝ := Pi.single v₁ (1 : ℝ)
    let s₂ : Fin n → ℝ := Pi.single v₂ (1 : ℝ)
    have h1 : pecsLinEval u₀ s₁ = u₀ v₁ := hLinEvalSingle u₀ v₁
    have h2 : pecsLinEval u₀ s₂ = u₀ v₂ := hLinEvalSingle u₀ v₂
    change pecsLinEval u₀ (r₁ • s₁ + r₂ • s₂) = r₁ * u₀ v₁ + r₂ * u₀ v₂
    unfold pecsLinEval at h1 h2 ⊢
    calc ∑ i : Fin n, u₀ i * (r₁ • s₁ + r₂ • s₂) i
        = ∑ i : Fin n, (r₁ * (u₀ i * s₁ i) + r₂ * (u₀ i * s₂ i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
      _ = r₁ * (∑ i : Fin n, u₀ i * s₁ i) + r₂ * (∑ i : Fin n, u₀ i * s₂ i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = r₁ * u₀ v₁ + r₂ * u₀ v₂ := by rw [h1, h2]

  intro M u c hNodup hCard4 hNe hIso
  dsimp only
  intro hBdry_cut
  change (Fintype.linearCombination ℝ (kstVertCarrier M u c)) ''
      {w : Fin (kstNumVerts M u c) → ℝ |
        ∃ f : Finset (Fin (kstNumVerts M u c)),
          (f.card = 3 ∧
            ((M.tets.flatMap (kstEmitTets M u c)).filter
              (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
          w ∈ zhSimplexCarrier (kstNumVerts M u c) f} =
      {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} at hBdry_cut
  change ∀ z : Fin (kstNumVerts M u c), kstIsCut M u c z = true →
      {w : Fin (kstNumVerts M u c) → ℝ |
        ∃ t ∈ M.tets.flatMap (kstEmitTets M u c),
          z ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier (kstNumVerts M u c) (zhTetFinset t)} ∩
      {w : Fin (kstNumVerts M u c) → ℝ |
        ∃ f : Finset (Fin (kstNumVerts M u c)),
          (f.card = 3 ∧
            ((M.tets.flatMap (kstEmitTets M u c)).filter
              (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
          w ∈ zhSimplexCarrier (kstNumVerts M u c) f} =
      {w : Fin (kstNumVerts M u c) → ℝ |
        ∃ f : Finset (Fin (kstNumVerts M u c)),
          (f.card = 3 ∧
            ((M.tets.flatMap (kstEmitTets M u c)).filter
              (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
          z ∈ f ∧ w ∈ zhSimplexCarrier (kstNumVerts M u c) f}
  intro z hz_cut

  obtain ⟨suppRaw, hCutIdx, hOrigIdx, hVertCarr⟩ :
      ∃ suppRaw : Fin (kstNumVerts M u c) → Finset (Fin M.n),
        (∀ (ab : Fin M.n × Fin M.n) (y : Fin (kstNumVerts M u c)),
          kstCutIdx M u c ab = some y →
            kstIsCut M u c y = true ∧
            suppRaw y = {ab.1, ab.2} ∧
            ∀ (ab₂ : Fin M.n × Fin M.n) (y₂ : Fin (kstNumVerts M u c)),
              kstCutIdx M u c ab₂ = some y₂ → ab ≠ ab₂ → y ≠ y₂) ∧
        (∀ (v : Fin M.n) (y : Fin (kstNumVerts M u c)),
          kstOrigIdx M u c v = some y →
            kstIsCut M u c y = false ∧ suppRaw y = {v}) ∧
        (∀ y : Fin (kstNumVerts M u c),
          (∀ S : Finset (Fin M.n), suppRaw y ⊆ S →
            kstVertCarrier M u c y ∈ zhSimplexCarrier M.n S) ∧
          (kstIsCut M u c y = true →
            ∃ ab : Fin M.n × Fin M.n,
              u ab.1 < c ∧ c < u ab.2 ∧ suppRaw y = {ab.1, ab.2} ∧
              pecsLinEval u (kstVertCarrier M u c y) = c) ∧
          (kstIsCut M u c y = false →
            c < pecsLinEval u (kstVertCarrier M u c y))) := by
    let suppFn : Fin (kstNumVerts M u c) → Finset (Fin M.n) := fun y =>
      if hy : y.val < (kstCutEdges M u c).length then
        let ab := (kstCutEdges M u c)[y.val]'hy
        {ab.1, ab.2}
      else
        have hy' : y.val - (kstCutEdges M u c).length < (kstOrigVerts M u c).length := by
          have hz_lt := y.isLt
          dsimp [kstNumVerts] at hz_lt
          omega
        {(kstOrigVerts M u c)[y.val - (kstCutEdges M u c).length]'hy'}
    have hCutUnpack : ∀ (ab : Fin M.n × Fin M.n) (y : Fin (kstNumVerts M u c)),
        kstCutIdx M u c ab = some y →
          ∃ hy : y.val < (kstCutEdges M u c).length, (kstCutEdges M u c)[y.val]'hy = ab := by
      intro ab y hci
      unfold kstCutIdx at hci
      cases hff : kstFindFin (kstCutEdges M u c) ab with
      | none => simp [hff] at hci
      | some i =>
        simp only [hff, Option.some.injEq] at hci
        subst hci
        exact ⟨i.isLt, hFindFinEq _ _ i hff⟩
    refine ⟨suppFn, ?_, ?_, ?_⟩
    · intro ab y hci
      obtain ⟨hy, helem⟩ := hCutUnpack ab y hci
      refine ⟨?_, ?_, ?_⟩
      · unfold kstIsCut
        exact decide_eq_true hy
      · dsimp only [suppFn]
        simp only [hy, ↓reduceDIte, helem]
      · intro ab₂ y₂ hci₂ hne heq_y
        obtain ⟨hy₂, helem₂⟩ := hCutUnpack ab₂ y₂ hci₂
        subst heq_y
        exact hne (helem.symm.trans helem₂)
    · intro v y hoi
      unfold kstOrigIdx at hoi
      cases hff : kstFindFin (kstOrigVerts M u c) v with
      | none => simp [hff] at hoi
      | some j =>
        simp only [hff, Option.some.injEq] at hoi
        subst hoi
        have hnot_lt : ¬ ((kstCutEdges M u c).length + j.val < (kstCutEdges M u c).length) := by
          omega
        have helem := hFindFinEq _ _ j hff
        refine ⟨?_, ?_⟩
        · unfold kstIsCut
          exact decide_eq_false hnot_lt
        · dsimp only [suppFn]
          simp only [hnot_lt, ↓reduceDIte]
          have hsub : (kstCutEdges M u c).length + j.val - (kstCutEdges M u c).length = j.val :=
            Nat.add_sub_cancel_left _ _
          congr 1
          calc (kstOrigVerts M u c)[(kstCutEdges M u c).length + j.val -
                (kstCutEdges M u c).length]'(by omega)
              = (kstOrigVerts M u c)[j.val]'j.isLt := by simp [hsub]
            _ = v := helem
    · intro y
      by_cases hy : y.val < (kstCutEdges M u c).length
      · have hcut_true : kstIsCut M u c y = true := by
          unfold kstIsCut; exact decide_eq_true hy
        let ab := (kstCutEdges M u c)[y.val]'hy
        have hab_mem : ab ∈ kstCutEdges M u c := List.getElem_mem hy
        unfold kstCutEdges at hab_mem
        have hab_prop := @of_decide_eq_true _ (Classical.propDecidable _)
          (List.mem_filter.mp hab_mem).2
        have hu1 : u ab.1 < c := hab_prop.1
        have hu2 : c < u ab.2 := hab_prop.2.1
        have hden_pos : 0 < u ab.2 - u ab.1 := by linarith
        have hden_ne : u ab.2 - u ab.1 ≠ 0 := ne_of_gt hden_pos
        have hr1 : 0 ≤ (u ab.2 - c) / (u ab.2 - u ab.1) :=
          div_nonneg (by linarith) (le_of_lt hden_pos)
        have hr2 : 0 ≤ (c - u ab.1) / (u ab.2 - u ab.1) :=
          div_nonneg (by linarith) (le_of_lt hden_pos)
        have hr_sum : (u ab.2 - c) / (u ab.2 - u ab.1) + (c - u ab.1) / (u ab.2 - u ab.1) = 1 := by
          field_simp [hden_ne]; ring
        have hvc_eq : kstVertCarrier M u c y =
            ((u ab.2 - c) / (u ab.2 - u ab.1)) • Pi.single ab.1 (1 : ℝ) +
            ((c - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 (1 : ℝ) := by
          unfold kstVertCarrier
          simp only [hy, ↓reduceDIte]; rfl
        have hsupp_eq : suppFn y = {ab.1, ab.2} := by
          dsimp only [suppFn]; simp only [hy, ↓reduceDIte]; rfl
        refine ⟨?_, ?_, ?_⟩
        · intro S hsub
          rw [hsupp_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
          rw [hvc_eq]
          exact hTwoCombSimplex hsub.1 hsub.2 hr1 hr2 hr_sum
        · intro _
          refine ⟨ab, hu1, hu2, hsupp_eq, ?_⟩
          rw [hvc_eq, hLinEvalTwo]
          field_simp [hden_ne]
          ring
        · intro hfalse
          rw [hcut_true] at hfalse
          contradiction
      · have hcut_false : kstIsCut M u c y = false := by
          unfold kstIsCut; exact decide_eq_false hy
        have hy' : y.val - (kstCutEdges M u c).length < (kstOrigVerts M u c).length := by
          have hz_lt := y.isLt; dsimp [kstNumVerts] at hz_lt; omega
        let v := (kstOrigVerts M u c)[y.val - (kstCutEdges M u c).length]'hy'
        have hv_mem : v ∈ kstOrigVerts M u c := List.getElem_mem hy'
        unfold kstOrigVerts at hv_mem
        have hv_gt : c < u v := @of_decide_eq_true _ (Classical.propDecidable _)
          (List.mem_filter.mp hv_mem).2
        have hvc_eq : kstVertCarrier M u c y = Pi.single v (1 : ℝ) := by
          unfold kstVertCarrier
          simp only [hy, ↓reduceDIte]; rfl
        have hsupp_eq : suppFn y = {v} := by
          dsimp only [suppFn]; simp only [hy, ↓reduceDIte]; rfl
        refine ⟨?_, ?_, ?_⟩
        · intro S hsub
          rw [hsupp_eq, Finset.singleton_subset_iff] at hsub
          rw [hvc_eq]
          exact hSingleSimplex hsub
        · intro htrue
          rw [hcut_false] at htrue
          contradiction
        · intro _
          rw [hvc_eq, hLinEvalSingle]
          exact hv_gt

  obtain ⟨A_of, Bp_of, hAB_props, hUnpackEmit⟩ :
      ∃ (A_of Bp_of : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (Fin M.n)),
        (∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          (A_of t).Nodup ∧ (Bp_of t).Nodup ∧
          (∀ v ∈ A_of t, v ∈ zhTetFinset t ∧ u v < c) ∧
          (∀ v ∈ Bp_of t, v ∈ zhTetFinset t ∧ c < u v) ∧
          (∀ v ∈ zhTetFinset t, v ∈ A_of t ∨ v ∈ Bp_of t)) ∧
        (∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
           (τ : Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) ×
                Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c)),
          τ ∈ kstEmitTets M u c t →
            (∃ z₀ z₁ z₂ z₃,
              kstOrigIdx M u c t.1 = some z₀ ∧
              kstOrigIdx M u c t.2.1 = some z₁ ∧
              kstOrigIdx M u c t.2.2.1 = some z₂ ∧
              kstOrigIdx M u c t.2.2.2 = some z₃ ∧
              kstEmitTets M u c t = [(z₀, z₁, z₂, z₃)]) ∨
            (∃ a₀ a₁ a₂ b e₀ e₁ e₂ zb posPar,
              A_of t = [a₀, a₁, a₂] ∧ Bp_of t = [b] ∧
              kstCutIdx M u c (a₀, b) = some e₀ ∧
              kstCutIdx M u c (a₁, b) = some e₁ ∧
              kstCutIdx M u c (a₂, b) = some e₂ ∧
              kstOrigIdx M u c b = some zb ∧
              kstEmitTets M u c t = [kstOrientFix (e₀, e₁, e₂, zb) posPar]) ∨
            (∃ a b₀ b₁ b₂ B₀ B₁ B₂ T₀ T₁ T₂ posPar,
              A_of t = [a] ∧ Bp_of t = [b₀, b₁, b₂] ∧
              kstCutIdx M u c (a, b₀) = some B₀ ∧
              kstCutIdx M u c (a, b₁) = some B₁ ∧
              kstCutIdx M u c (a, b₂) = some B₂ ∧
              kstOrigIdx M u c b₀ = some T₀ ∧
              kstOrigIdx M u c b₁ = some T₁ ∧
              kstOrigIdx M u c b₂ = some T₂ ∧
              kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) ∨
            (∃ a₀ a₁ b₀ b₁ B₀ B₁ B₂ T₀ T₁ T₂ posPar,
              A_of t = [a₀, a₁] ∧ Bp_of t = [b₀, b₁] ∧
              kstCutIdx M u c (a₀, b₀) = some B₀ ∧
              kstCutIdx M u c (a₁, b₀) = some B₁ ∧
              kstOrigIdx M u c b₀ = some B₂ ∧
              kstCutIdx M u c (a₀, b₁) = some T₀ ∧
              kstCutIdx M u c (a₁, b₁) = some T₁ ∧
              kstOrigIdx M u c b₁ = some T₂ ∧
              kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar)) := by
    let Af := fun t : Fin M.n × Fin M.n × Fin M.n × Fin M.n =>
      (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _))
    let Bpf := fun t : Fin M.n × Fin M.n × Fin M.n × Fin M.n =>
      (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _))
    refine ⟨Af, Bpf, ?_, ?_⟩
    · intro t
      refine ⟨(List.nodup_finRange M.n).filter _, (List.nodup_finRange M.n).filter _,
        fun v hv => @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2,
        fun v hv => @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2,
        ?_⟩
      intro v hv_t
      rcases lt_or_gt_of_ne (hNe v) with hlt | hgt
      · left
        exact List.mem_filter.mpr
          ⟨List.mem_finRange v, @decide_eq_true _ (Classical.propDecidable _) ⟨hv_t, hlt⟩⟩
      · right
        exact List.mem_filter.mpr
          ⟨List.mem_finRange v, @decide_eq_true _ (Classical.propDecidable _) ⟨hv_t, hgt⟩⟩
    · intro t τ hτ
      have hEmitEq : kstEmitTets M u c t =
          (let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
           match Af t, Bpf t with
           | [], [_, _, _, _] =>
               match kstOrigIdx M u c t.1, kstOrigIdx M u c t.2.1,
                     kstOrigIdx M u c t.2.2.1, kstOrigIdx M u c t.2.2.2 with
               | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
               | _, _, _, _ => []
           | [a₀, a₁, a₂], [b] =>
               let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
               match kstCutIdx M u c (a₀, b), kstCutIdx M u c (a₁, b),
                     kstCutIdx M u c (a₂, b), kstOrigIdx M u c b with
               | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
               | _, _, _, _ => []
           | [a], [b₀, b₁, b₂] =>
               let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
               match kstCutIdx M u c (a, b₀), kstCutIdx M u c (a, b₁),
                     kstCutIdx M u c (a, b₂),
                     kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
               | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                   kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
               | _, _, _, _, _, _ => []
           | [a₀, a₁], [b₀, b₁] =>
               let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
               match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
                     kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
               | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                   kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
               | _, _, _, _, _, _ => []
           | _, _ => []) := rfl
      rcases hA : Af t with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tlA⟩⟩⟩⟩
      · rcases hBp : Bpf t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, tlBp⟩⟩⟩⟩⟩
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hA, hBp] at hEmitEq
          dsimp only at hEmitEq
          rcases hz₀ : kstOrigIdx M u c t.1 with _ | z₀
          · rw [hz₀] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
          · rcases hz₁ : kstOrigIdx M u c t.2.1 with _ | z₁
            · rw [hz₀, hz₁] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
            · rcases hz₂ : kstOrigIdx M u c t.2.2.1 with _ | z₂
              · rw [hz₀, hz₁, hz₂] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
              · rcases hz₃ : kstOrigIdx M u c t.2.2.2 with _ | z₃
                · rw [hz₀, hz₁, hz₂, hz₃] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
                · rw [hz₀, hz₁, hz₂, hz₃] at hEmitEq
                  exact Or.inl ⟨z₀, z₁, z₂, z₃, rfl, rfl, rfl, rfl, hEmitEq⟩
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
      · rcases hBp : Bpf t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlBp⟩⟩⟩⟩
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hA, hBp] at hEmitEq
          dsimp only at hEmitEq
          rcases hB₀ : kstCutIdx M u c (a₀, b₀) with _ | B₀
          · rw [hB₀] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
          · rcases hB₁ : kstCutIdx M u c (a₀, b₁) with _ | B₁
            · rw [hB₀, hB₁] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
            · rcases hB₂ : kstCutIdx M u c (a₀, b₂) with _ | B₂
              · rw [hB₀, hB₁, hB₂] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
              · rcases hT₀ : kstOrigIdx M u c b₀ with _ | T₀
                · rw [hB₀, hB₁, hB₂, hT₀] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
                · rcases hT₁ : kstOrigIdx M u c b₁ with _ | T₁
                  · rw [hB₀, hB₁, hB₂, hT₀, hT₁] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
                  · rcases hT₂ : kstOrigIdx M u c b₂ with _ | T₂
                    · rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
                    · rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂] at hEmitEq
                      exact Or.inr (Or.inr (Or.inl
                        ⟨a₀, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, _,
                          rfl, rfl, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEmitEq⟩))
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
      · rcases hBp : Bpf t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlBp⟩⟩⟩
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hA, hBp] at hEmitEq
          dsimp only at hEmitEq
          rcases hB₀ : kstCutIdx M u c (a₀, b₀) with _ | B₀
          · rw [hB₀] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
          · rcases hB₁ : kstCutIdx M u c (a₁, b₀) with _ | B₁
            · rw [hB₀, hB₁] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
            · rcases hB₂ : kstOrigIdx M u c b₀ with _ | B₂
              · rw [hB₀, hB₁, hB₂] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
              · rcases hT₀ : kstCutIdx M u c (a₀, b₁) with _ | T₀
                · rw [hB₀, hB₁, hB₂, hT₀] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
                · rcases hT₁ : kstCutIdx M u c (a₁, b₁) with _ | T₁
                  · rw [hB₀, hB₁, hB₂, hT₀, hT₁] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
                  · rcases hT₂ : kstOrigIdx M u c b₁ with _ | T₂
                    · rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
                    · rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂] at hEmitEq
                      exact Or.inr (Or.inr (Or.inr
                        ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, _,
                          rfl, rfl, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEmitEq⟩))
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
      · rcases hBp : Bpf t with _ | ⟨b, _ | ⟨b₁, tlBp⟩⟩
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
        · rw [hA, hBp] at hEmitEq
          dsimp only at hEmitEq
          rcases he₀ : kstCutIdx M u c (a₀, b) with _ | e₀
          · rw [he₀] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
          · rcases he₁ : kstCutIdx M u c (a₁, b) with _ | e₁
            · rw [he₀, he₁] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
            · rcases he₂ : kstCutIdx M u c (a₂, b) with _ | e₂
              · rw [he₀, he₁, he₂] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
              · rcases hzb : kstOrigIdx M u c b with _ | zb
                · rw [he₀, he₁, he₂, hzb] at hEmitEq; rw [hEmitEq] at hτ; cases hτ
                · rw [he₀, he₁, he₂, hzb] at hEmitEq
                  exact Or.inr (Or.inl ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb, _,
                    rfl, rfl, he₀, he₁, he₂, hzb, hEmitEq⟩)
        · rw [hEmitEq, hA, hBp] at hτ; cases hτ
      · rw [hEmitEq, hA] at hτ; cases hτ

  have hEmitSuppSub : ∀ t ∈ M.tets, ∀ τ ∈ kstEmitTets M u c t,
      ∀ y ∈ zhTetFinset τ, suppRaw y ⊆ zhTetFinset t := by
    intro t _ht τ hτ y hy
    have hAB := hAB_props t
    rcases hUnpackEmit t τ hτ with
      ⟨z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEq⟩ |
      ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb, posPar, hA, hBp, he₀, he₁, he₂, hzb, hEq⟩ |
      ⟨a, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, posPar, hA, hBp, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEq⟩ |
      ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, posPar, hA, hBp, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEq⟩
    · rw [hEq, List.mem_singleton] at hτ
      subst hτ
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [(hOrigIdx _ _ hz₀).2]; simp [zhTetFinset]
      · rw [(hOrigIdx _ _ hz₁).2]; simp [zhTetFinset]
      · rw [(hOrigIdx _ _ hz₂).2]; simp [zhTetFinset]
      · rw [(hOrigIdx _ _ hz₃).2]; simp [zhTetFinset]
    · rw [hEq, List.mem_singleton] at hτ
      subst hτ
      rw [hOrientFixFinset] at hy
      have ha₀ : a₀ ∈ zhTetFinset t := (hAB.2.2.1 a₀ (by rw [hA]; simp)).1
      have ha₁ : a₁ ∈ zhTetFinset t := (hAB.2.2.1 a₁ (by rw [hA]; simp)).1
      have ha₂ : a₂ ∈ zhTetFinset t := (hAB.2.2.1 a₂ (by rw [hA]; simp)).1
      have hb : b ∈ zhTetFinset t := (hAB.2.2.2.1 b (by rw [hBp]; simp)).1
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [(hCutIdx _ _ he₀).2.1]
        exact Finset.insert_subset_iff.mpr ⟨ha₀, Finset.singleton_subset_iff.mpr hb⟩
      · rw [(hCutIdx _ _ he₁).2.1]
        exact Finset.insert_subset_iff.mpr ⟨ha₁, Finset.singleton_subset_iff.mpr hb⟩
      · rw [(hCutIdx _ _ he₂).2.1]
        exact Finset.insert_subset_iff.mpr ⟨ha₂, Finset.singleton_subset_iff.mpr hb⟩
      · rw [(hOrigIdx _ _ hzb).2]
        exact Finset.singleton_subset_iff.mpr hb
    · rw [hEq] at hτ
      have ha : a ∈ zhTetFinset t := (hAB.2.2.1 a (by rw [hA]; simp)).1
      have hb₀ : b₀ ∈ zhTetFinset t := (hAB.2.2.2.1 b₀ (by rw [hBp]; simp)).1
      have hb₁ : b₁ ∈ zhTetFinset t := (hAB.2.2.2.1 b₁ (by rw [hBp]; simp)).1
      have hb₂ : b₂ ∈ zhTetFinset t := (hAB.2.2.2.1 b₂ (by rw [hBp]; simp)).1
      have hSub6 : ∀ q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin (kstNumVerts M u c))),
          suppRaw q ⊆ zhTetFinset t := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [(hCutIdx _ _ hB₀).2.1]
          exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb₀⟩
        · rw [(hCutIdx _ _ hB₁).2.1]
          exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb₁⟩
        · rw [(hCutIdx _ _ hB₂).2.1]
          exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb₂⟩
        · rw [(hOrigIdx _ _ hT₀).2]; exact Finset.singleton_subset_iff.mpr hb₀
        · rw [(hOrigIdx _ _ hT₁).2]; exact Finset.singleton_subset_iff.mpr hb₁
        · rw [(hOrigIdx _ _ hT₂).2]; exact Finset.singleton_subset_iff.mpr hb₂
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl <;>
        (rw [hOrientFixFinset] at hy;
         simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy;
         rcases hy with rfl | rfl | rfl | rfl <;> exact hSub6 _ (by simp))
    · rw [hEq] at hτ
      have ha₀ : a₀ ∈ zhTetFinset t := (hAB.2.2.1 a₀ (by rw [hA]; simp)).1
      have ha₁ : a₁ ∈ zhTetFinset t := (hAB.2.2.1 a₁ (by rw [hA]; simp)).1
      have hb₀ : b₀ ∈ zhTetFinset t := (hAB.2.2.2.1 b₀ (by rw [hBp]; simp)).1
      have hb₁ : b₁ ∈ zhTetFinset t := (hAB.2.2.2.1 b₁ (by rw [hBp]; simp)).1
      have hSub6 : ∀ q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin (kstNumVerts M u c))),
          suppRaw q ⊆ zhTetFinset t := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [(hCutIdx _ _ hB₀).2.1]
          exact Finset.insert_subset_iff.mpr ⟨ha₀, Finset.singleton_subset_iff.mpr hb₀⟩
        · rw [(hCutIdx _ _ hB₁).2.1]
          exact Finset.insert_subset_iff.mpr ⟨ha₁, Finset.singleton_subset_iff.mpr hb₀⟩
        · rw [(hOrigIdx _ _ hB₂).2]; exact Finset.singleton_subset_iff.mpr hb₀
        · rw [(hCutIdx _ _ hT₀).2.1]
          exact Finset.insert_subset_iff.mpr ⟨ha₀, Finset.singleton_subset_iff.mpr hb₁⟩
        · rw [(hCutIdx _ _ hT₁).2.1]
          exact Finset.insert_subset_iff.mpr ⟨ha₁, Finset.singleton_subset_iff.mpr hb₁⟩
        · rw [(hOrigIdx _ _ hT₂).2]; exact Finset.singleton_subset_iff.mpr hb₁
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl <;>
        (rw [hOrientFixFinset] at hy;
         simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy;
         rcases hy with rfl | rfl | rfl | rfl <;> exact hSub6 _ (by simp))

  have hIsBdryOfLocal : ∀ (t₀ : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (f : Finset (Fin (kstNumVerts M u c))),
      t₀ ∈ M.tets →
      f.card = 3 →
      zhTetFinset t₀ ⊆ f.biUnion suppRaw →
      ((kstEmitTets M u c t₀).filter (fun τ₂ => decide (f ⊆ zhTetFinset τ₂))).length = 1 →
      (kstCutMan M u c).isBdryFace f := by
    intro t₀ f ht₀ hf_card hf_supp hloc_len
    refine ⟨hf_card, ?_⟩
    change ((M.tets.flatMap (kstEmitTets M u c)).filter
      (fun τ₂ => decide (f ⊆ zhTetFinset τ₂))).length = 1
    have hNodupTets : M.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup
    rw [hFlatMapFilterSingle M.tets (kstEmitTets M u c)
      (fun τ₂ => decide (f ⊆ zhTetFinset τ₂)) t₀ hNodupTets ht₀]
    · exact hloc_len
    · intro t₂ ht₂ hne
      rw [List.filter_eq_nil_iff]
      intro τ₂ hτ₂ hdec
      have hf_sub_τ₂ : f ⊆ zhTetFinset τ₂ := of_decide_eq_true hdec
      have hsub_t : zhTetFinset t₀ ⊆ zhTetFinset t₂ := by
        intro v hv
        have hv_bi : v ∈ f.biUnion suppRaw := hf_supp hv
        rcases Finset.mem_biUnion.mp hv_bi with ⟨y, hy_f, hv_supp⟩
        exact hEmitSuppSub t₂ ht₂ τ₂ hτ₂ y (hf_sub_τ₂ hy_f) hv_supp
      have hEqFinset : zhTetFinset t₀ = zhTetFinset t₂ :=
        Finset.eq_of_subset_of_card_le hsub_t (by rw [hCard4 t₀ ht₀, hCard4 t₂ ht₂])
      exact hne (List.inj_on_of_nodup_map hNodup ht₂ ht₀ hEqFinset.symm)

  ext w
  constructor
  · rintro ⟨⟨τ, hτ_cut, hz_τ, hw_τ⟩, hw_bdry⟩
    rcases List.mem_flatMap.mp hτ_cut with ⟨t₀, ht₀, hτ⟩
    set C_cut : Finset (Fin (kstNumVerts M u c)) :=
      (zhTetFinset τ).filter (fun y => kstIsCut M u c y) with hCcut_def

    
    have hw_Ccut : w ∈ zhSimplexCarrier (kstNumVerts M u c) C_cut := by
      obtain ⟨ab_z, hu_ab1, hu_ab2, hsupp_z, _⟩ := (hVertCarr z).2.1 hz_cut
      have hz_supp_t₀ : suppRaw z ⊆ zhTetFinset t₀ := hEmitSuppSub t₀ ht₀ τ hτ z hz_τ
      rw [hsupp_z, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hz_supp_t₀
      have hWit1 : ∃ v₁ ∈ zhTetFinset t₀, u v₁ < c := ⟨ab_z.1, hz_supp_t₀.1, hu_ab1⟩
      have hWit2 : ∃ v₂ ∈ zhTetFinset t₀, c < u v₂ := ⟨ab_z.2, hz_supp_t₀.2, hu_ab2⟩
      let q : Fin M.n → ℝ := (Fintype.linearCombination ℝ (kstVertCarrier M u c)) w
      have hq_sum_eq : q = ∑ y : Fin (kstNumVerts M u c), w y • kstVertCarrier M u c y := by
        dsimp only [q]
        exact Fintype.linearCombination_apply ℝ (kstVertCarrier M u c) w
      have hq_t₀ : q ∈ zhSimplexCarrier M.n (zhTetFinset t₀) := by
        rw [hq_sum_eq]
        refine hSimpConv (zhTetFinset τ) (zhTetFinset t₀) (kstVertCarrier M u c) w hw_τ ?_
        intro y hy
        exact (hVertCarr y).1 (zhTetFinset t₀) (hEmitSuppSub t₀ ht₀ τ hτ y hy)
      have hq_not_bdryM : q ∉ M.bdryCarrier := by
        rintro ⟨f_M, hfM_bdry, hq_fM⟩
        obtain ⟨v₀, hv₀_fM, hqv₀_ne⟩ := hSimpExistsPos hq_fM
        have hv₀_t₀ : v₀ ∈ zhTetFinset t₀ := by
          by_contra hv₀_not
          exact hqv₀_ne (hq_t₀.2.2 v₀ hv₀_not)
        exact hIso t₀ ht₀ hWit1 hWit2 v₀ hv₀_t₀ f_M hfM_bdry hv₀_fM
      have hq_img : q ∈ (Fintype.linearCombination ℝ (kstVertCarrier M u c)) ''
          {w' : Fin (kstNumVerts M u c) → ℝ |
            ∃ f : Finset (Fin (kstNumVerts M u c)),
              (f.card = 3 ∧
                ((M.tets.flatMap (kstEmitTets M u c)).filter
                  (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
              w' ∈ zhSimplexCarrier (kstNumVerts M u c) f} :=
        ⟨w, hw_bdry, rfl⟩
      rw [hBdry_cut] at hq_img
      have hq_eval_eq_c : pecsLinEval u q = c := by
        rcases hq_img with ⟨hq_bm, _⟩ | ⟨_, heval⟩
        · exact False.elim (hq_not_bdryM hq_bm)
        · exact heval
      have hw_sum_S : ∑ y ∈ zhTetFinset τ, w y = 1 := by
        rw [← hw_τ.2.1]
        exact Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => hw_τ.2.2 y hy)
      have hq_restrict : q = ∑ y ∈ zhTetFinset τ, w y • kstVertCarrier M u c y := by
        rw [hq_sum_eq]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        rw [hw_τ.2.2 y hy, zero_smul]
      have hEvalExpand : pecsLinEval u q =
          ∑ y ∈ zhTetFinset τ, w y * pecsLinEval u (kstVertCarrier M u c y) := by
        rw [hq_restrict]
        unfold pecsLinEval
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ i : Fin M.n, u i * ∑ y ∈ zhTetFinset τ, w y * kstVertCarrier M u c y i
            = ∑ i : Fin M.n, ∑ y ∈ zhTetFinset τ, w y * (u i * kstVertCarrier M u c y i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
          _ = ∑ y ∈ zhTetFinset τ, ∑ i : Fin M.n, w y * (u i * kstVertCarrier M u c y i) :=
                Finset.sum_comm
          _ = ∑ y ∈ zhTetFinset τ, w y * ∑ i : Fin M.n, u i * kstVertCarrier M u c y i := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [← Finset.mul_sum]
      have hDiffZero :
          ∑ y ∈ zhTetFinset τ, w y * (pecsLinEval u (kstVertCarrier M u c y) - c) = 0 := by
        calc ∑ y ∈ zhTetFinset τ, w y * (pecsLinEval u (kstVertCarrier M u c y) - c)
            = (∑ y ∈ zhTetFinset τ, w y * pecsLinEval u (kstVertCarrier M u c y)) -
                (∑ y ∈ zhTetFinset τ, w y) * c := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun y _ => by ring
          _ = pecsLinEval u q - 1 * c := by rw [← hEvalExpand, hw_sum_S]
          _ = 0 := by linarith [hq_eval_eq_c]
      have hTermNonneg : ∀ y ∈ zhTetFinset τ,
          0 ≤ w y * (pecsLinEval u (kstVertCarrier M u c y) - c) := by
        intro y _hy
        refine mul_nonneg (hw_τ.1 y) ?_
        cases hcy : kstIsCut M u c y
        · have hgt := (hVertCarr y).2.2 hcy
          linarith
        · obtain ⟨_, _, _, _, heqc⟩ := (hVertCarr y).2.1 hcy
          linarith
      have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg hTermNonneg).mp hDiffZero
      refine ⟨hw_τ.1, hw_τ.2.1, fun y hy_not_C => ?_⟩
      by_cases hy_τ : y ∈ zhTetFinset τ
      · have hnot_cut : ¬ (kstIsCut M u c y = true) := fun hct =>
          hy_not_C (Finset.mem_filter.mpr ⟨hy_τ, hct⟩)
        have hcy_false : kstIsCut M u c y = false := Bool.eq_false_iff.mpr hnot_cut
        have hgt := (hVertCarr y).2.2 hcy_false
        have hprod0 := hTermZero y hy_τ
        rcases mul_eq_zero.mp hprod0 with hwy0 | hdiff0
        · exact hwy0
        · linarith
      · exact hw_τ.2.2 y hy_τ

    
    have hExistsEnv : ∃ f : Finset (Fin (kstNumVerts M u c)),
        C_cut ⊆ f ∧ (kstCutMan M u c).isBdryFace f := by
      have hAB := hAB_props t₀
      rcases hUnpackEmit t₀ τ hτ with
        ⟨z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEq⟩ |
        ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb, posPar, hA, hBp, he₀, he₁, he₂, hzb, hEq⟩ |
        ⟨a, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
          hA, hBp, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEq⟩ |
        ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
          hA, hBp, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEq⟩
      · 
        exfalso
        rw [hEq, List.mem_singleton] at hτ
        subst hτ
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz_τ
        rcases hz_τ with rfl | rfl | rfl | rfl
        · rw [(hOrigIdx _ _ hz₀).1] at hz_cut; contradiction
        · rw [(hOrigIdx _ _ hz₁).1] at hz_cut; contradiction
        · rw [(hOrigIdx _ _ hz₂).1] at hz_cut; contradiction
        · rw [(hOrigIdx _ _ hz₃).1] at hz_cut; contradiction
      · 
        have hA_nodup : ([a₀, a₁, a₂] : List (Fin M.n)).Nodup := hA ▸ hAB.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hA_nodup
        rcases hA_nodup with ⟨⟨ha01, ha02⟩, ha12, _⟩
        have he01 : e₀ ≠ e₁ := (hCutIdx _ _ he₀).2.2 _ _ he₁ (fun h => ha01 (Prod.mk.inj h).1)
        have he02 : e₀ ≠ e₂ := (hCutIdx _ _ he₀).2.2 _ _ he₂ (fun h => ha02 (Prod.mk.inj h).1)
        have he12 : e₁ ≠ e₂ := (hCutIdx _ _ he₁).2.2 _ _ he₂ (fun h => ha12 (Prod.mk.inj h).1)
        let f : Finset (Fin (kstNumVerts M u c)) := {e₀, e₁, e₂}
        refine ⟨f, ?_, ?_⟩
        · rw [hEq, List.mem_singleton] at hτ
          subst hτ
          intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hy_tet, hy_cut⟩
          rw [hOrientFixFinset] at hy_tet
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_tet
          rcases hy_tet with rfl | rfl | rfl | rfl
          · simp [f]
          · simp [f]
          · simp [f]
          · rw [(hOrigIdx _ _ hzb).1] at hy_cut; contradiction
        · refine hIsBdryOfLocal t₀ f ht₀ (hCard3 he01 he02 he12) ?_ ?_
          · intro v hv
            rcases hAB.2.2.2.2 v hv with hvA | hvBp
            · rw [hA] at hvA
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hvA
              rcases hvA with rfl | rfl | rfl
              · exact Finset.mem_biUnion.mpr ⟨e₀, by simp [f], by rw [(hCutIdx _ _ he₀).2.1]; simp⟩
              · exact Finset.mem_biUnion.mpr ⟨e₁, by simp [f], by rw [(hCutIdx _ _ he₁).2.1]; simp⟩
              · exact Finset.mem_biUnion.mpr ⟨e₂, by simp [f], by rw [(hCutIdx _ _ he₂).2.1]; simp⟩
            · rw [hBp, List.mem_singleton] at hvBp
              subst hvBp
              exact Finset.mem_biUnion.mpr ⟨e₀, by simp [f], by rw [(hCutIdx _ _ he₀).2.1]; simp⟩
          · rw [hEq]
            have hf_sub : f ⊆ zhTetFinset (kstOrientFix (e₀, e₁, e₂, zb) posPar) := by
              rw [hOrientFixFinset]
              intro y hy
              simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
              rcases hy with rfl | rfl | rfl <;> simp
            simp [hf_sub]
      · 
        have hBp_nodup : ([b₀, b₁, b₂] : List (Fin M.n)).Nodup := hBp ▸ hAB.2.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hBp_nodup
        rcases hBp_nodup with ⟨⟨hb01, hb02⟩, hb12, _⟩
        have hB01 : B₀ ≠ B₁ := (hCutIdx _ _ hB₀).2.2 _ _ hB₁ (fun h => hb01 (Prod.mk.inj h).2)
        have hB02 : B₀ ≠ B₂ := (hCutIdx _ _ hB₀).2.2 _ _ hB₂ (fun h => hb02 (Prod.mk.inj h).2)
        have hB12 : B₁ ≠ B₂ := (hCutIdx _ _ hB₁).2.2 _ _ hB₂ (fun h => hb12 (Prod.mk.inj h).2)
        have hB2_cut : kstIsCut M u c B₂ = true := (hCutIdx _ _ hB₂).1
        have hT0_nc : kstIsCut M u c T₀ = false := (hOrigIdx _ _ hT₀).1
        have hT1_nc : kstIsCut M u c T₁ = false := (hOrigIdx _ _ hT₁).1
        have hT2_nc : kstIsCut M u c T₂ = false := (hOrigIdx _ _ hT₂).1
        let f : Finset (Fin (kstNumVerts M u c)) := {B₀, B₁, B₂}
        refine ⟨f, ?_, ?_⟩
        · rw [hEq] at hτ
          intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hy_tet, hy_cut⟩
          have hy_6 : y ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin (kstNumVerts M u c))) := by
            simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
            rcases hτ with rfl | rfl | rfl <;>
              (rw [hOrientFixFinset] at hy_tet;
               simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_tet ⊢;
               rcases hy_tet with rfl | rfl | rfl | rfl <;> simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_6
          rcases hy_6 with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [f]
          · simp [f]
          · simp [f]
          · rw [hT0_nc] at hy_cut; contradiction
          · rw [hT1_nc] at hy_cut; contradiction
          · rw [hT2_nc] at hy_cut; contradiction
        · refine hIsBdryOfLocal t₀ f ht₀ (hCard3 hB01 hB02 hB12) ?_ ?_
          · intro v hv
            rcases hAB.2.2.2.2 v hv with hvA | hvBp
            · rw [hA, List.mem_singleton] at hvA
              subst hvA
              exact Finset.mem_biUnion.mpr ⟨B₀, by simp [f], by rw [(hCutIdx _ _ hB₀).2.1]; simp⟩
            · rw [hBp] at hvBp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBp
              rcases hvBp with rfl | rfl | rfl
              · exact Finset.mem_biUnion.mpr ⟨B₀, by simp [f], by rw [(hCutIdx _ _ hB₀).2.1]; simp⟩
              · exact Finset.mem_biUnion.mpr ⟨B₁, by simp [f], by rw [(hCutIdx _ _ hB₁).2.1]; simp⟩
              · exact Finset.mem_biUnion.mpr ⟨B₂, by simp [f], by rw [(hCutIdx _ _ hB₂).2.1]; simp⟩
          · rw [hEq]
            dsimp only [kstPrism3]
            have h0 : f ⊆ zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar) := by
              rw [hOrientFixFinset]
              intro y hy
              simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
              rcases hy with rfl | rfl | rfl <;> simp
            have h1 : ¬ (f ⊆ zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar)) := by
              rw [hOrientFixFinset]
              intro hsub
              have hmem := hsub (by simp [f] : B₂ ∈ f)
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hEq0 | hEq1 | hEq2 | hEq3
              · exact hB02 hEq0.symm
              · exact hB12 hEq1.symm
              · rw [hEq2, hT2_nc] at hB2_cut; contradiction
              · rw [hEq3, hT1_nc] at hB2_cut; contradiction
            have h2 : ¬ (f ⊆ zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar)) := by
              rw [hOrientFixFinset]
              intro hsub
              have hmem := hsub (by simp [f] : B₂ ∈ f)
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hEq0 | hEq1 | hEq2 | hEq3
              · exact hB02 hEq0.symm
              · rw [hEq1, hT0_nc] at hB2_cut; contradiction
              · rw [hEq2, hT1_nc] at hB2_cut; contradiction
              · rw [hEq3, hT2_nc] at hB2_cut; contradiction
            simp [h0, h1, h2]
      · 
        have hA_nodup : ([a₀, a₁] : List (Fin M.n)).Nodup := hA ▸ hAB.1
        have hBp_nodup : ([b₀, b₁] : List (Fin M.n)).Nodup := hBp ▸ hAB.2.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hA_nodup hBp_nodup
        have ha01 : a₀ ≠ a₁ := hA_nodup.1
        have hb01 : b₀ ≠ b₁ := hBp_nodup.1
        have hB0_B1 : B₀ ≠ B₁ := (hCutIdx _ _ hB₀).2.2 _ _ hB₁ (fun h => ha01 (Prod.mk.inj h).1)
        have hB0_T0 : B₀ ≠ T₀ := (hCutIdx _ _ hB₀).2.2 _ _ hT₀ (fun h => hb01 (Prod.mk.inj h).2)
        have hB0_T1 : B₀ ≠ T₁ := (hCutIdx _ _ hB₀).2.2 _ _ hT₁ (fun h => ha01 (Prod.mk.inj h).1)
        have hB1_T0 : B₁ ≠ T₀ := (hCutIdx _ _ hB₁).2.2 _ _ hT₀ (fun h => hb01 (Prod.mk.inj h).2)
        have hB1_T1 : B₁ ≠ T₁ := (hCutIdx _ _ hB₁).2.2 _ _ hT₁ (fun h => hb01 (Prod.mk.inj h).2)
        have hT0_T1 : T₀ ≠ T₁ := (hCutIdx _ _ hT₀).2.2 _ _ hT₁ (fun h => ha01 (Prod.mk.inj h).1)
        have hB1_cut : kstIsCut M u c B₁ = true := (hCutIdx _ _ hB₁).1
        have hT0_cut : kstIsCut M u c T₀ = true := (hCutIdx _ _ hT₀).1
        have hT1_cut : kstIsCut M u c T₁ = true := (hCutIdx _ _ hT₁).1
        have hB2_nc : kstIsCut M u c B₂ = false := (hOrigIdx _ _ hB₂).1
        have hT2_nc : kstIsCut M u c T₂ = false := (hOrigIdx _ _ hT₂).1
        rw [hEq] at hτ
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · 
          let f : Finset (Fin (kstNumVerts M u c)) := {B₀, B₁, T₁}
          refine ⟨f, ?_, ?_⟩
          · intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hy_tet, hy_cut⟩
            rw [hOrientFixFinset] at hy_tet
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_tet
            rcases hy_tet with rfl | rfl | rfl | rfl
            · simp [f]
            · simp [f]
            · rw [hB2_nc] at hy_cut; contradiction
            · rw [hT2_nc] at hy_cut; contradiction
          · refine hIsBdryOfLocal t₀ f ht₀ (hCard3 hB0_B1 hB0_T1 hB1_T1) ?_ ?_
            · intro v hv
              rcases hAB.2.2.2.2 v hv with hvA | hvBp
              · rw [hA] at hvA
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hvA
                rcases hvA with rfl | rfl
                · exact Finset.mem_biUnion.mpr ⟨B₀, by simp [f], by rw [(hCutIdx _ _ hB₀).2.1]; simp⟩
                · exact Finset.mem_biUnion.mpr ⟨B₁, by simp [f], by rw [(hCutIdx _ _ hB₁).2.1]; simp⟩
              · rw [hBp] at hvBp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBp
                rcases hvBp with rfl | rfl
                · exact Finset.mem_biUnion.mpr ⟨B₀, by simp [f], by rw [(hCutIdx _ _ hB₀).2.1]; simp⟩
                · exact Finset.mem_biUnion.mpr ⟨T₁, by simp [f], by rw [(hCutIdx _ _ hT₁).2.1]; simp⟩
            · rw [hEq]
              dsimp only [kstPrism3]
              have h0 : ¬ (f ⊆ zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar)) := by
                rw [hOrientFixFinset]
                intro hsub
                have hmem := hsub (by simp [f] : T₁ ∈ f)
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq0 | hEq1 | hEq2 | hEq3
                · exact hB0_T1 hEq0.symm
                · exact hB1_T1 hEq1.symm
                · rw [hEq2, hB2_nc] at hT1_cut; contradiction
                · rw [hEq3, hT2_nc] at hT1_cut; contradiction
              have h1 : f ⊆ zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar) := by
                rw [hOrientFixFinset]
                intro y hy
                simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
                rcases hy with rfl | rfl | rfl <;> simp
              have h2 : ¬ (f ⊆ zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar)) := by
                rw [hOrientFixFinset]
                intro hsub
                have hmem := hsub (by simp [f] : B₁ ∈ f)
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq0 | hEq1 | hEq2 | hEq3
                · exact hB0_B1 hEq0.symm
                · exact hB1_T0 hEq1
                · exact hB1_T1 hEq2
                · rw [hEq3, hT2_nc] at hB1_cut; contradiction
              simp [h0, h1, h2]
        · 
          let f : Finset (Fin (kstNumVerts M u c)) := {B₀, B₁, T₁}
          refine ⟨f, ?_, ?_⟩
          · intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hy_tet, hy_cut⟩
            rw [hOrientFixFinset] at hy_tet
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_tet
            rcases hy_tet with rfl | rfl | rfl | rfl
            · simp [f]
            · simp [f]
            · rw [hT2_nc] at hy_cut; contradiction
            · simp [f]
          · refine hIsBdryOfLocal t₀ f ht₀ (hCard3 hB0_B1 hB0_T1 hB1_T1) ?_ ?_
            · intro v hv
              rcases hAB.2.2.2.2 v hv with hvA | hvBp
              · rw [hA] at hvA
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hvA
                rcases hvA with rfl | rfl
                · exact Finset.mem_biUnion.mpr ⟨B₀, by simp [f], by rw [(hCutIdx _ _ hB₀).2.1]; simp⟩
                · exact Finset.mem_biUnion.mpr ⟨B₁, by simp [f], by rw [(hCutIdx _ _ hB₁).2.1]; simp⟩
              · rw [hBp] at hvBp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBp
                rcases hvBp with rfl | rfl
                · exact Finset.mem_biUnion.mpr ⟨B₀, by simp [f], by rw [(hCutIdx _ _ hB₀).2.1]; simp⟩
                · exact Finset.mem_biUnion.mpr ⟨T₁, by simp [f], by rw [(hCutIdx _ _ hT₁).2.1]; simp⟩
            · rw [hEq]
              dsimp only [kstPrism3]
              have h0 : ¬ (f ⊆ zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar)) := by
                rw [hOrientFixFinset]
                intro hsub
                have hmem := hsub (by simp [f] : T₁ ∈ f)
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq0 | hEq1 | hEq2 | hEq3
                · exact hB0_T1 hEq0.symm
                · exact hB1_T1 hEq1.symm
                · rw [hEq2, hB2_nc] at hT1_cut; contradiction
                · rw [hEq3, hT2_nc] at hT1_cut; contradiction
              have h1 : f ⊆ zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar) := by
                rw [hOrientFixFinset]
                intro y hy
                simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
                rcases hy with rfl | rfl | rfl <;> simp
              have h2 : ¬ (f ⊆ zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar)) := by
                rw [hOrientFixFinset]
                intro hsub
                have hmem := hsub (by simp [f] : B₁ ∈ f)
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq0 | hEq1 | hEq2 | hEq3
                · exact hB0_B1 hEq0.symm
                · exact hB1_T0 hEq1
                · exact hB1_T1 hEq2
                · rw [hEq3, hT2_nc] at hB1_cut; contradiction
              simp [h0, h1, h2]
        · 
          let f : Finset (Fin (kstNumVerts M u c)) := {B₀, T₀, T₁}
          refine ⟨f, ?_, ?_⟩
          · intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hy_tet, hy_cut⟩
            rw [hOrientFixFinset] at hy_tet
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_tet
            rcases hy_tet with rfl | rfl | rfl | rfl
            · simp [f]
            · simp [f]
            · simp [f]
            · rw [hT2_nc] at hy_cut; contradiction
          · refine hIsBdryOfLocal t₀ f ht₀ (hCard3 hB0_T0 hB0_T1 hT0_T1) ?_ ?_
            · intro v hv
              rcases hAB.2.2.2.2 v hv with hvA | hvBp
              · rw [hA] at hvA
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hvA
                rcases hvA with rfl | rfl
                · exact Finset.mem_biUnion.mpr ⟨B₀, by simp [f], by rw [(hCutIdx _ _ hB₀).2.1]; simp⟩
                · exact Finset.mem_biUnion.mpr ⟨T₁, by simp [f], by rw [(hCutIdx _ _ hT₁).2.1]; simp⟩
              · rw [hBp] at hvBp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBp
                rcases hvBp with rfl | rfl
                · exact Finset.mem_biUnion.mpr ⟨B₀, by simp [f], by rw [(hCutIdx _ _ hB₀).2.1]; simp⟩
                · exact Finset.mem_biUnion.mpr ⟨T₀, by simp [f], by rw [(hCutIdx _ _ hT₀).2.1]; simp⟩
            · rw [hEq]
              dsimp only [kstPrism3]
              have h0 : ¬ (f ⊆ zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar)) := by
                rw [hOrientFixFinset]
                intro hsub
                have hmem := hsub (by simp [f] : T₀ ∈ f)
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq0 | hEq1 | hEq2 | hEq3
                · exact hB0_T0 hEq0.symm
                · exact hB1_T0 hEq1.symm
                · rw [hEq2, hB2_nc] at hT0_cut; contradiction
                · rw [hEq3, hT2_nc] at hT0_cut; contradiction
              have h1 : ¬ (f ⊆ zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar)) := by
                rw [hOrientFixFinset]
                intro hsub
                have hmem := hsub (by simp [f] : T₀ ∈ f)
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq0 | hEq1 | hEq2 | hEq3
                · exact hB0_T0 hEq0.symm
                · exact hB1_T0 hEq1.symm
                · rw [hEq2, hT2_nc] at hT0_cut; contradiction
                · exact hT0_T1 hEq3
              have h2 : f ⊆ zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar) := by
                rw [hOrientFixFinset]
                intro y hy
                simp only [f, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
                rcases hy with rfl | rfl | rfl <;> simp
              simp [h0, h1, h2]

    obtain ⟨f, hC_sub_f, hf_bdry⟩ := hExistsEnv
    have hz_Ccut : z ∈ C_cut := Finset.mem_filter.mpr ⟨hz_τ, hz_cut⟩
    exact ⟨f, hf_bdry, hC_sub_f hz_Ccut, hSimpMono hC_sub_f hw_Ccut⟩

  · rintro ⟨f, hf_bdry, hz_f, hw_f⟩
    have hne : (M.tets.flatMap (kstEmitTets M u c)).filter
        (fun τ => decide (f ⊆ zhTetFinset τ)) ≠ [] := by
      intro hnil
      have hlen1 := hf_bdry.2
      rw [hnil] at hlen1
      contradiction
    obtain ⟨τ, hτ_filt⟩ := List.exists_mem_of_ne_nil _ hne
    simp only [List.mem_filter, decide_eq_true_eq] at hτ_filt
    rcases hτ_filt with ⟨hτ_mem, hf_sub⟩
    exact ⟨⟨τ, hτ_mem, hf_sub hz_f, hSimpMono hf_sub hw_f⟩, ⟨f, hf_bdry, hw_f⟩⟩

