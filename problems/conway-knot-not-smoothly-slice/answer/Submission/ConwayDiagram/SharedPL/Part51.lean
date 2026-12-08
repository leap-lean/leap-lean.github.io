import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem sd_tiefree_carrier_bijection : ∀ (M : Set R3) (K₀ : CombMan3),
      IsValidCombMan3 M K₀ →
      let K₁ := sdCombMan K₀
      let ι_sd := sdInclusion K₀
      let Ψ_sd := sdPsi K₀
      Continuous Ψ_sd ∧
      Set.MapsTo ι_sd K₁.carrier K₀.carrier ∧
      Set.MapsTo Ψ_sd K₀.carrier K₁.carrier ∧
      (∀ w ∈ K₁.carrier, Ψ_sd (ι_sd w) = w) ∧
      (∀ z ∈ K₀.carrier, ι_sd (Ψ_sd z) = z) ∧
      (∀ w : Fin K₁.n → ℝ, K₀.geomMap (ι_sd w) = K₁.geomMap w) ∧
      (∀ q ∈ K₁.tets, ∃ t ∈ K₀.tets,
        ι_sd '' (simplexCarrier K₁.n (tetFinset q)) ⊆ simplexCarrier K₀.n (tetFinset t)) ∧
      (∀ u : Fin K₁.n, ∃ v₀ : Fin K₀.n, Set.MapsTo ι_sd (K₁.closedStar u) (K₀.closedStar v₀)) :=
by
  intro M K₀ hValid₀
  dsimp only

  let ιFun : (Fin (sdVertCard K₀) → ℝ) → (Fin K₀.n → ℝ) := fun w i =>
    ∑ u : Fin (sdVertCard K₀), w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i
  let ψFun : (Fin K₀.n → ℝ) → (Fin (sdVertCard K₀) → ℝ) := sdPsi K₀

  
  have hCont : Continuous (sdPsi K₀) := by
    refine continuous_pi fun u => ?_
    let u' : Fin (sdVertCard K₀) := u
    let s : Finset (Fin K₀.n) := sdSimplexDef K₀ u'
    let hs : s.Nonempty := (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u').2).2.1
    have h_inf : Continuous (fun z : Fin K₀.n → ℝ => s.inf' hs z) :=
      Continuous.finset_inf'_apply hs fun i _ => continuous_apply i
    have h_out : Continuous (fun z : Fin K₀.n → ℝ => sdOutMax K₀.n s z) := by
      by_cases h : (Finset.univ \ s).Nonempty
      · have hEq : (fun z : Fin K₀.n → ℝ => sdOutMax K₀.n s z) =
            fun z => max (0 : ℝ) ((Finset.univ \ s).sup' h z) := by
          funext z
          simp only [sdOutMax, h, ↓reduceDIte]
        rw [hEq]
        exact continuous_const.max (Continuous.finset_sup'_apply h fun j _ => continuous_apply j)
      · have hEq : (fun z : Fin K₀.n → ℝ => sdOutMax K₀.n s z) = fun _ => (0 : ℝ) := by
          funext z
          simp only [sdOutMax, h, ↓reduceDIte]
        rw [hEq]
        exact continuous_const
    exact continuous_const.mul (continuous_const.max (h_inf.sub h_out))

  
  have hGeom : ∀ w : Fin (sdCombMan K₀).n → ℝ,
      K₀.geomMap (sdInclusion K₀ w) = (sdCombMan K₀).geomMap w := by
    intro w
    let w' : Fin (sdVertCard K₀) → ℝ := w
    change ∑ i : Fin K₀.n,
        (∑ u : Fin (sdVertCard K₀), w' u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) • K₀.pos i =
      ∑ u : Fin (sdVertCard K₀),
        w' u • (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef K₀ u) i • K₀.pos i)
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.smul_sum]

  
  have hInjSimplex : Function.Injective (sdSimplexDef K₀) :=
    Subtype.val_injective.comp (sdVertEquiv K₀).symm.injective
  have hSimpNe : ∀ u : Fin (sdVertCard K₀), (sdSimplexDef K₀ u).Nonempty :=
    fun u => (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2.1
  have hBaryNonneg : ∀ (s : Finset (Fin K₀.n)) (i : Fin K₀.n), 0 ≤ simpBarycenter K₀.n s i := by
    intro s i
    unfold simpBarycenter
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hBarySum : ∀ (s : Finset (Fin K₀.n)), s.Nonempty →
      ∑ i : Fin K₀.n, simpBarycenter K₀.n s i = 1 := by
    intro s hs
    have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hs.card_pos)
    unfold simpBarycenter
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one_div, div_self hcard_ne]
  have hMass : ∀ w : Fin (sdVertCard K₀) → ℝ,
      ∑ i : Fin K₀.n, ιFun w i = ∑ u : Fin (sdVertCard K₀), w u := by
    intro w
    dsimp only [ιFun]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, hBarySum (sdSimplexDef K₀ u) (hSimpNe u), mul_one]
  have hMkSimp : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t →
      sdSimplexDef K₀ (sdMkInTet K₀ t ht s) = s := by
    intro t ht s hs_ne hs_sub
    have hs_mem : s ∈ sdVertFinset K₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht, hs_sub⟩
    unfold sdSimplexDef sdMkInTet
    simp only [hs_mem, ↓reduceDIte, Equiv.symm_apply_apply]

  
  have hDet₀ := hValid₀.2.2.2.1
  have hTetDistinct : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n), t ∈ K₀.tets →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hpos := hDet₀ t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h, sub_self] at hpos; simp [det3Vec] at hpos
    · intro h; rw [h, sub_self] at hpos; simp [det3Vec] at hpos
    · intro h; rw [h, sub_self] at hpos; simp [det3Vec] at hpos
    · intro h; rw [h] at hpos; unfold det3Vec at hpos; linarith
    · intro h; rw [h] at hpos; unfold det3Vec at hpos; linarith
    · intro h; rw [h] at hpos; unfold det3Vec at hpos; linarith

  have hNodup4 : ∀ {a b c d : Fin K₀.n}, [a, b, c, d].Nodup →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
    tauto

  have hOdFinset : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, d, c) = ({a, b, c, d} : Finset (Fin n)) := by
    intro n a b c d
    ext u
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
    tauto

  have hEmitChar : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (q : Fin (sdVertCard K₀) × Fin (sdVertCard K₀) ×
        Fin (sdVertCard K₀) × Fin (sdVertCard K₀)), q ∈ sdTetEmit K₀ t ht →
      let mk := sdMkInTet K₀ t ht
      ∃ x₀ x₁ x₂ x₃ : Fin K₀.n,
        [x₀, x₁, x₂, x₃].Nodup ∧
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t ∧
        tetFinset q = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} := by
    intro t ht q hq
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDistinct t ht
    have hba := hab.symm; have hca := hac.symm; have hda := had.symm
    have hcb := hbc.symm; have hdb := hbd.symm; have hdc := hcd.symm
    have hPerm : ∀ (x₀ x₁ x₂ x₃ : Fin K₀.n),
        (x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) →
        [x₀, x₁, x₂, x₃].Nodup := by
      intro x₀ x₁ x₂ x₃ hd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil]
      tauto
    unfold sdTetEmit at hq
    dsimp only at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, hPerm _ _ _ _ ⟨hab, hac, had, hbc, hbd, hcd⟩, rfl, rfl⟩
    · exact ⟨t.1, t.2.2.1, t.2.2.2, t.2.1, hPerm _ _ _ _ ⟨hac, had, hab, hcd, hcb, hdb⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.1, t.2.2.2, t.2.1, t.2.2.1, hPerm _ _ _ _ ⟨had, hab, hac, hdb, hdc, hbc⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.1, t.1, t.2.2.2, t.2.2.1, hPerm _ _ _ _ ⟨hba, hbd, hbc, had, hac, hdc⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.1, t.2.2.1, t.1, t.2.2.2, hPerm _ _ _ _ ⟨hbc, hba, hbd, hca, hcd, had⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.1, t.2.2.2, t.2.2.1, t.1, hPerm _ _ _ _ ⟨hbd, hbc, hba, hdc, hda, hca⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.2.1, t.1, t.2.1, t.2.2.2, hPerm _ _ _ _ ⟨hca, hcb, hcd, hab, had, hbd⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.2.1, t.2.1, t.2.2.2, t.1, hPerm _ _ _ _ ⟨hcb, hcd, hca, hbd, hba, hda⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.2.1, t.2.2.2, t.1, t.2.1, hPerm _ _ _ _ ⟨hcd, hca, hcb, hda, hdb, hab⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.2.2, t.1, t.2.2.1, t.2.1, hPerm _ _ _ _ ⟨hda, hdc, hdb, hac, hab, hcb⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.2.2, t.2.1, t.1, t.2.2.1, hPerm _ _ _ _ ⟨hdb, hda, hdc, hba, hbc, hac⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.2.2.2, t.2.2.1, t.2.1, t.1, hPerm _ _ _ _ ⟨hdc, hdb, hda, hcb, hca, hba⟩, by ext v; simp [tetFinset]; tauto, rfl⟩
    · exact ⟨t.1, t.2.1, t.2.2.2, t.2.2.1, hPerm _ _ _ _ ⟨hab, had, hac, hbd, hbc, hdc⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.1, t.2.2.2, t.2.2.1, t.2.1, hPerm _ _ _ _ ⟨had, hac, hab, hdc, hdb, hcb⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.1, t.2.2.1, t.2.1, t.2.2.2, hPerm _ _ _ _ ⟨hac, hab, had, hcb, hcd, hbd⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.1, t.1, t.2.2.1, t.2.2.2, hPerm _ _ _ _ ⟨hba, hbc, hbd, hac, had, hcd⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.1, t.2.2.2, t.1, t.2.2.1, hPerm _ _ _ _ ⟨hbd, hba, hbc, hda, hdc, hac⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.1, t.2.2.1, t.2.2.2, t.1, hPerm _ _ _ _ ⟨hbc, hbd, hba, hcd, hca, hda⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.2.1, t.1, t.2.2.2, t.2.1, hPerm _ _ _ _ ⟨hca, hcd, hcb, had, hab, hdb⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.2.1, t.2.2.2, t.2.1, t.1, hPerm _ _ _ _ ⟨hcd, hcb, hca, hdb, hda, hba⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.2.1, t.2.1, t.1, t.2.2.2, hPerm _ _ _ _ ⟨hcb, hca, hcd, hba, hbd, had⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.2.2, t.1, t.2.1, t.2.2.1, hPerm _ _ _ _ ⟨hda, hdb, hdc, hab, hac, hbc⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.2.2, t.2.2.1, t.1, t.2.1, hPerm _ _ _ _ ⟨hdc, hda, hdb, hca, hcb, hab⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩
    · exact ⟨t.2.2.2, t.2.1, t.2.2.1, t.1, hPerm _ _ _ _ ⟨hdb, hdc, hda, hbc, hba, hca⟩, by ext v; simp [tetFinset]; tauto, hOdFinset _ _ _ _⟩

  have hSort4 : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (z : Fin K₀.n → ℝ),
      let mk := sdMkInTet K₀ t ht
      ∃ (x₀ x₁ x₂ x₃ : Fin K₀.n)
        (q : Fin (sdVertCard K₀) × Fin (sdVertCard K₀) ×
          Fin (sdVertCard K₀) × Fin (sdVertCard K₀)),
        q ∈ sdTetEmit K₀ t ht ∧
        [x₀, x₁, x₂, x₃].Nodup ∧
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t ∧
        tetFinset q = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} ∧
        z x₃ ≤ z x₂ ∧ z x₂ ≤ z x₁ ∧ z x₁ ≤ z x₀ := by
    intro t ht z
    let mk := sdMkInTet K₀ t ht
    let ValidQ : Fin K₀.n → Fin K₀.n → Fin K₀.n → Fin K₀.n → Prop := fun x₀ x₁ x₂ x₃ =>
      ∃ q ∈ sdTetEmit K₀ t ht,
        [x₀, x₁, x₂, x₃].Nodup ∧
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t ∧
        tetFinset q = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}}
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDistinct t ht
    have hba := hab.symm; have hca := hac.symm; have hda := had.symm
    have hcb := hbc.symm; have hdb := hbd.symm; have hdc := hcd.symm
    have hSortTail : ∀ (u₀ u₁ u₂ u₃ : Fin K₀.n),
        z u₁ ≤ z u₀ → z u₂ ≤ z u₀ → z u₃ ≤ z u₀ →
        ValidQ u₀ u₁ u₂ u₃ → ValidQ u₀ u₁ u₃ u₂ →
        ValidQ u₀ u₂ u₁ u₃ → ValidQ u₀ u₂ u₃ u₁ →
        ValidQ u₀ u₃ u₁ u₂ → ValidQ u₀ u₃ u₂ u₁ →
        ∃ (x₀ x₁ x₂ x₃ : Fin K₀.n)
          (q : Fin (sdVertCard K₀) × Fin (sdVertCard K₀) ×
            Fin (sdVertCard K₀) × Fin (sdVertCard K₀)),
          q ∈ sdTetEmit K₀ t ht ∧
          [x₀, x₁, x₂, x₃].Nodup ∧
          ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t ∧
          tetFinset q = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} ∧
          z x₃ ≤ z x₂ ∧ z x₂ ≤ z x₁ ∧ z x₁ ≤ z x₀ := by
      intro u₀ u₁ u₂ u₃ hu1 hu2 hu3 h123 h132 h213 h231 h312 h321
      rcases le_total (z u₁) (z u₂) with h12 | h21
      · rcases le_total (z u₂) (z u₃) with h23 | h32
        · obtain ⟨q, hq, hnd, hset, htf⟩ := h321
          exact ⟨u₀, u₃, u₂, u₁, q, hq, hnd, hset, htf, h12, h23, hu3⟩
        · rcases le_total (z u₁) (z u₃) with h13 | h31
          · obtain ⟨q, hq, hnd, hset, htf⟩ := h231
            exact ⟨u₀, u₂, u₃, u₁, q, hq, hnd, hset, htf, h13, h32, hu2⟩
          · obtain ⟨q, hq, hnd, hset, htf⟩ := h213
            exact ⟨u₀, u₂, u₁, u₃, q, hq, hnd, hset, htf, h31, h12, hu2⟩
      · rcases le_total (z u₁) (z u₃) with h13 | h31
        · obtain ⟨q, hq, hnd, hset, htf⟩ := h312
          exact ⟨u₀, u₃, u₁, u₂, q, hq, hnd, hset, htf, h21, h13, hu3⟩
        · rcases le_total (z u₂) (z u₃) with h23 | h32
          · obtain ⟨q, hq, hnd, hset, htf⟩ := h132
            exact ⟨u₀, u₁, u₃, u₂, q, hq, hnd, hset, htf, h23, h31, hu1⟩
          · obtain ⟨q, hq, hnd, hset, htf⟩ := h123
            exact ⟨u₀, u₁, u₂, u₃, q, hq, hnd, hset, htf, h32, h21, hu1⟩
    let ev := fun x₀ x₁ x₂ x₃ => (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃})
    let od := fun x₀ x₁ x₂ x₃ => (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂})
    let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
    have hMem : ∀ q ∈ ([ev a b c d, ev a c d b, ev a d b c,
        ev b a d c, ev b c a d, ev b d c a,
        ev c a b d, ev c b d a, ev c d a b,
        ev d a c b, ev d b a c, ev d c b a,
        od a b d c, od a d c b, od a c b d,
        od b a c d, od b d a c, od b c d a,
        od c a d b, od c d b a, od c b a d,
        od d a b c, od d c a b, od d b c a] : List _), q ∈ sdTetEmit K₀ t ht := fun _ h => h
    rcases le_total (max (z c) (z d)) (max (z a) (z b)) with hcd_ab | hab_cd
    · rcases le_total (z b) (z a) with hba_z | hab_z
      · have hmax : max (z a) (z b) = z a := max_eq_left hba_z
        have hca_z : z c ≤ z a := le_trans (le_max_left _ _) (hmax ▸ hcd_ab)
        have hda_z : z d ≤ z a := le_trans (le_max_right _ _) (hmax ▸ hcd_ab)
        refine hSortTail a b c d hba_z hca_z hda_z ?_ ?_ ?_ ?_ ?_ ?_
        · exact ⟨ev a b c d, hMem _ (by simp), by simp [a, b, c, d, hab, hac, had, hbc, hbd, hcd], rfl, rfl⟩
        · exact ⟨od a b d c, hMem _ (by simp), by simp [a, b, c, d, hab, hac, had, hbc, hbd, hdc], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨od a c b d, hMem _ (by simp), by simp [a, b, c, d, hab, hac, had, hcb, hcd, hbd], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨ev a c d b, hMem _ (by simp), by simp [a, b, c, d, hab, hac, had, hcd, hcb, hdb], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨ev a d b c, hMem _ (by simp), by simp [a, b, c, d, hab, hac, had, hdb, hdc, hbc], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨od a d c b, hMem _ (by simp), by simp [a, b, c, d, hab, hac, had, hdc, hdb, hcb], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
      · have hmax : max (z a) (z b) = z b := max_eq_right hab_z
        have hcb_z : z c ≤ z b := le_trans (le_max_left _ _) (hmax ▸ hcd_ab)
        have hdb_z : z d ≤ z b := le_trans (le_max_right _ _) (hmax ▸ hcd_ab)
        refine hSortTail b a c d hab_z hcb_z hdb_z ?_ ?_ ?_ ?_ ?_ ?_
        · exact ⟨od b a c d, hMem _ (by simp), by simp [a, b, c, d, hba, hbc, hbd, hac, had, hcd], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨ev b a d c, hMem _ (by simp), by simp [a, b, c, d, hba, hbd, hbc, had, hac, hdc], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨ev b c a d, hMem _ (by simp), by simp [a, b, c, d, hbc, hba, hbd, hca, hcd, had], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨od b c d a, hMem _ (by simp), by simp [a, b, c, d, hbc, hbd, hba, hcd, hca, hda], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨od b d a c, hMem _ (by simp), by simp [a, b, c, d, hbd, hba, hbc, hda, hdc, hac], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨ev b d c a, hMem _ (by simp), by simp [a, b, c, d, hbd, hbc, hba, hdc, hda, hca], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
    · rcases le_total (z d) (z c) with hdc_z | hcd_z
      · have hmax : max (z c) (z d) = z c := max_eq_left hdc_z
        have hac_z : z a ≤ z c := le_trans (le_max_left _ _) (hmax ▸ hab_cd)
        have hbc_z : z b ≤ z c := le_trans (le_max_right _ _) (hmax ▸ hab_cd)
        refine hSortTail c a b d hac_z hbc_z hdc_z ?_ ?_ ?_ ?_ ?_ ?_
        · exact ⟨ev c a b d, hMem _ (by simp), by simp [a, b, c, d, hca, hcb, hcd, hab, had, hbd], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨od c a d b, hMem _ (by simp), by simp [a, b, c, d, hca, hcd, hcb, had, hab, hdb], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨od c b a d, hMem _ (by simp), by simp [a, b, c, d, hcb, hca, hcd, hba, hbd, had], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨ev c b d a, hMem _ (by simp), by simp [a, b, c, d, hcb, hcd, hca, hbd, hba, hda], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨ev c d a b, hMem _ (by simp), by simp [a, b, c, d, hcd, hca, hcb, hda, hdb, hab], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨od c d b a, hMem _ (by simp), by simp [a, b, c, d, hcd, hcb, hca, hdb, hda, hba], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
      · have hmax : max (z c) (z d) = z d := max_eq_right hcd_z
        have had_z : z a ≤ z d := le_trans (le_max_left _ _) (hmax ▸ hab_cd)
        have hbd_z : z b ≤ z d := le_trans (le_max_right _ _) (hmax ▸ hab_cd)
        refine hSortTail d a b c had_z hbd_z hcd_z ?_ ?_ ?_ ?_ ?_ ?_
        · exact ⟨od d a b c, hMem _ (by simp), by simp [a, b, c, d, hda, hdb, hdc, hab, hac, hbc], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨ev d a c b, hMem _ (by simp), by simp [a, b, c, d, hda, hdc, hdb, hac, hab, hcb], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨ev d b a c, hMem _ (by simp), by simp [a, b, c, d, hdb, hda, hdc, hba, hbc, hac], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩
        · exact ⟨od d b c a, hMem _ (by simp), by simp [a, b, c, d, hdb, hdc, hda, hbc, hba, hca], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨od d c a b, hMem _ (by simp), by simp [a, b, c, d, hdc, hda, hdb, hca, hcb, hab], by ext v; simp [a, b, c, d, tetFinset]; tauto, hOdFinset _ _ _ _⟩
        · exact ⟨ev d c b a, hMem _ (by simp), by simp [a, b, c, d, hdc, hdb, hda, hcb, hca, hba], by ext v; simp [a, b, c, d, tetFinset]; tauto, rfl⟩

  
  have hSimpSubStrong : ∀ q ∈ sdTets K₀, ∃ t ∈ K₀.tets,
      (∀ u ∈ tetFinset q, sdSimplexDef K₀ u ⊆ tetFinset t) ∧
      ∀ w : Fin (sdVertCard K₀) → ℝ,
        w ∈ simplexCarrier (sdVertCard K₀) (tetFinset q) →
        ιFun w ∈ simplexCarrier K₀.n (tetFinset t) := by
    intro q hq
    unfold sdTets at hq
    rcases List.mem_flatMap.mp hq with ⟨⟨t, ht⟩, _, hq_emit⟩
    obtain ⟨x₀, x₁, x₂, x₃, _, hx_set, hq_fin⟩ := hEmitChar t ht q hq_emit
    have hs1_sub : ({x₀} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hx_set]; intro v hv; simp at hv ⊢; tauto
    have hs2_sub : ({x₀, x₁} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hx_set]; intro v hv; simp at hv ⊢; tauto
    have hs3_sub : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hx_set]; intro v hv; simp at hv ⊢; tauto
    have hs4_sub : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hx_set]
    have h_u_sub : ∀ u ∈ tetFinset q, sdSimplexDef K₀ u ⊆ tetFinset t := by
      intro u hu
      rw [hq_fin] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [hMkSimp t ht {x₀} ⟨x₀, by simp⟩ hs1_sub]; exact hs1_sub
      · rw [hMkSimp t ht {x₀, x₁} ⟨x₀, by simp⟩ hs2_sub]; exact hs2_sub
      · rw [hMkSimp t ht {x₀, x₁, x₂} ⟨x₀, by simp⟩ hs3_sub]; exact hs3_sub
      · rw [hMkSimp t ht {x₀, x₁, x₂, x₃} ⟨x₀, by simp⟩ hs4_sub]; exact hs4_sub
    refine ⟨t, ht, h_u_sub, ?_⟩
    rintro w ⟨hw_nonneg, hw_sum, hw_supp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact Finset.sum_nonneg fun u _ => mul_nonneg (hw_nonneg u) (hBaryNonneg _ i)
    · rw [hMass w, hw_sum]
    · intro i hi_not
      dsimp only [ιFun]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ tetFinset q
      · have hi_not_u : i ∉ sdSimplexDef K₀ u := fun hi_u => hi_not (h_u_sub u hu hi_u)
        simp [simpBarycenter, hi_not_u]
      · rw [hw_supp u hu, zero_mul]

  have hSimpSub : ∀ q ∈ (sdCombMan K₀).tets, ∃ t ∈ K₀.tets,
      sdInclusion K₀ '' (simplexCarrier (sdCombMan K₀).n (tetFinset q)) ⊆
        simplexCarrier K₀.n (tetFinset t) := by
    change ∀ q ∈ sdTets K₀, ∃ t ∈ K₀.tets,
      ιFun '' (simplexCarrier (sdVertCard K₀) (tetFinset q)) ⊆
        simplexCarrier K₀.n (tetFinset t)
    intro q hq
    obtain ⟨t, ht, _, hsub⟩ := hSimpSubStrong q hq
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hsub w hw

  have hMapsIota : Set.MapsTo (sdInclusion K₀) (sdCombMan K₀).carrier K₀.carrier := by
    change ∀ w : Fin (sdVertCard K₀) → ℝ,
      (∃ q ∈ sdTets K₀, w ∈ simplexCarrier (sdVertCard K₀) (tetFinset q)) →
      ιFun w ∈ K₀.carrier
    rintro w ⟨q, hq, hw⟩
    obtain ⟨t, ht, _, hsub⟩ := hSimpSubStrong q hq
    exact ⟨t, ht, hsub w hw⟩

  have hStar : ∀ u : Fin (sdCombMan K₀).n, ∃ v₀ : Fin K₀.n,
      Set.MapsTo (sdInclusion K₀) ((sdCombMan K₀).closedStar u) (K₀.closedStar v₀) := by
    change ∀ u : Fin (sdVertCard K₀), ∃ v₀ : Fin K₀.n,
      ∀ w : Fin (sdVertCard K₀) → ℝ,
        (∃ q ∈ sdTets K₀, u ∈ tetFinset q ∧ w ∈ simplexCarrier (sdVertCard K₀) (tetFinset q)) →
        ιFun w ∈ K₀.closedStar v₀
    intro u
    obtain ⟨v₀, hv₀⟩ := hSimpNe u
    refine ⟨v₀, ?_⟩
    rintro w ⟨q, hq, hu_q, hw_q⟩
    obtain ⟨t, ht, h_u_sub, hsub⟩ := hSimpSubStrong q hq
    exact ⟨t, ht, h_u_sub u hu_q hv₀, hsub w hw_q⟩

  
  have hOutNonneg : ∀ (s : Finset (Fin K₀.n)) (z : Fin K₀.n → ℝ),
      0 ≤ sdOutMax K₀.n s z := by
    intro s z
    unfold sdOutMax
    split_ifs with h
    · exact le_max_left 0 _
    · exact le_rfl

  have hLeOut : ∀ (s : Finset (Fin K₀.n)) (z : Fin K₀.n → ℝ) (j : Fin K₀.n),
      j ∉ s → z j ≤ sdOutMax K₀.n s z := by
    intro s z j hj
    have hj_sdiff : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    have h : (Finset.univ \ s).Nonempty := ⟨j, hj_sdiff⟩
    simp only [sdOutMax, h, ↓reduceDIte]
    exact le_trans (Finset.le_sup' z hj_sdiff) (le_max_right 0 _)

  have hOutLe : ∀ (s : Finset (Fin K₀.n)) (z : Fin K₀.n → ℝ) (α : ℝ),
      0 ≤ α → (∀ j : Fin K₀.n, j ∉ s → z j ≤ α) → sdOutMax K₀.n s z ≤ α := by
    intro s z α hα hbound
    unfold sdOutMax
    split_ifs with h
    · exact max_le hα (Finset.sup'_le h z fun j hj => hbound j (Finset.mem_sdiff.mp hj).2)
    · exact hα

  have hChainMaster : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (x₀ x₁ x₂ x₃ : Fin K₀.n),
      [x₀, x₁, x₂, x₃].Nodup →
      ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t →
      let mk := sdMkInTet K₀ t ht
      let u₁ : Fin (sdVertCard K₀) := mk {x₀}
      let u₂ : Fin (sdVertCard K₀) := mk {x₀, x₁}
      let u₃ : Fin (sdVertCard K₀) := mk {x₀, x₁, x₂}
      let u₄ : Fin (sdVertCard K₀) := mk {x₀, x₁, x₂, x₃}
      (∀ w : Fin (sdVertCard K₀) → ℝ,
        (∀ u : Fin (sdVertCard K₀),
          u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin (sdVertCard K₀))) → w u = 0) →
        ιFun w x₃ = w u₄ / 4 ∧
        ιFun w x₂ = w u₃ / 3 + w u₄ / 4 ∧
        ιFun w x₁ = w u₂ / 2 + w u₃ / 3 + w u₄ / 4 ∧
        ιFun w x₀ = w u₁ + w u₂ / 2 + w u₃ / 3 + w u₄ / 4 ∧
        (∀ j : Fin K₀.n, j ∉ tetFinset t → ιFun w j = 0)) ∧
      (∀ z : Fin K₀.n → ℝ,
        0 ≤ z x₃ → z x₃ ≤ z x₂ → z x₂ ≤ z x₁ → z x₁ ≤ z x₀ →
        (∀ j : Fin K₀.n, j ∉ tetFinset t → z j = 0) →
        ψFun z u₁ = z x₀ - z x₁ ∧
        ψFun z u₂ = 2 * (z x₁ - z x₂) ∧
        ψFun z u₃ = 3 * (z x₂ - z x₃) ∧
        ψFun z u₄ = 4 * z x₃ ∧
        (∀ u : Fin (sdVertCard K₀),
          u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin (sdVertCard K₀))) → ψFun z u = 0)) := by
    intro t ht x₀ x₁ x₂ x₃ hnd hx_set
    obtain ⟨hx01, hx02, hx03, hx12, hx13, hx23⟩ := hNodup4 hnd
    have hx10 : x₁ ≠ x₀ := hx01.symm
    have hx20 : x₂ ≠ x₀ := hx02.symm
    have hx30 : x₃ ≠ x₀ := hx03.symm
    have hx21 : x₂ ≠ x₁ := hx12.symm
    have hx31 : x₃ ≠ x₁ := hx13.symm
    have hx32 : x₃ ≠ x₂ := hx23.symm
    let mk := sdMkInTet K₀ t ht
    let s₁ : Finset (Fin K₀.n) := {x₀}
    let s₂ : Finset (Fin K₀.n) := {x₀, x₁}
    let s₃ : Finset (Fin K₀.n) := {x₀, x₁, x₂}
    let s₄ : Finset (Fin K₀.n) := {x₀, x₁, x₂, x₃}
    let u₁ : Fin (sdVertCard K₀) := mk s₁
    let u₂ : Fin (sdVertCard K₀) := mk s₂
    let u₃ : Fin (sdVertCard K₀) := mk s₃
    let u₄ : Fin (sdVertCard K₀) := mk s₄
    have hs1_card : s₁.card = 1 := Finset.card_singleton x₀
    have hs2_card : s₂.card = 2 := by
      change (insert x₀ ({x₁} : Finset _)).card = 2
      rw [Finset.card_insert_of_notMem (by simp [hx01]), Finset.card_singleton]
    have hs3_card : s₃.card = 3 := by
      change (insert x₀ (insert x₁ ({x₂} : Finset _))).card = 3
      rw [Finset.card_insert_of_notMem (by simp [hx01, hx02]),
          Finset.card_insert_of_notMem (by simp [hx12]), Finset.card_singleton]
    have hs4_card : s₄.card = 4 := by
      change (insert x₀ (insert x₁ (insert x₂ ({x₃} : Finset _)))).card = 4
      rw [Finset.card_insert_of_notMem (by simp [hx01, hx02, hx03]),
          Finset.card_insert_of_notMem (by simp [hx12, hx13]),
          Finset.card_insert_of_notMem (by simp [hx23]), Finset.card_singleton]
    have hs1_sub : s₁ ⊆ tetFinset t := by rw [← hx_set]; intro v hv; simp [s₁] at hv ⊢; tauto
    have hs2_sub : s₂ ⊆ tetFinset t := by rw [← hx_set]; intro v hv; simp [s₂] at hv ⊢; tauto
    have hs3_sub : s₃ ⊆ tetFinset t := by rw [← hx_set]; intro v hv; simp [s₃] at hv ⊢; tauto
    have hs4_sub : s₄ ⊆ tetFinset t := by rw [← hx_set]
    have hu1_s : sdSimplexDef K₀ u₁ = s₁ := hMkSimp t ht s₁ ⟨x₀, by simp [s₁]⟩ hs1_sub
    have hu2_s : sdSimplexDef K₀ u₂ = s₂ := hMkSimp t ht s₂ ⟨x₀, by simp [s₂]⟩ hs2_sub
    have hu3_s : sdSimplexDef K₀ u₃ = s₃ := hMkSimp t ht s₃ ⟨x₀, by simp [s₃]⟩ hs3_sub
    have hu4_s : sdSimplexDef K₀ u₄ = s₄ := hMkSimp t ht s₄ ⟨x₀, by simp [s₄]⟩ hs4_sub
    have hu12 : u₁ ≠ u₂ := fun h => by
      have hc := congrArg (fun u => (sdSimplexDef K₀ u).card) h
      rw [hu1_s, hu2_s, hs1_card, hs2_card] at hc; omega
    have hu13 : u₁ ≠ u₃ := fun h => by
      have hc := congrArg (fun u => (sdSimplexDef K₀ u).card) h
      rw [hu1_s, hu3_s, hs1_card, hs3_card] at hc; omega
    have hu14 : u₁ ≠ u₄ := fun h => by
      have hc := congrArg (fun u => (sdSimplexDef K₀ u).card) h
      rw [hu1_s, hu4_s, hs1_card, hs4_card] at hc; omega
    have hu23 : u₂ ≠ u₃ := fun h => by
      have hc := congrArg (fun u => (sdSimplexDef K₀ u).card) h
      rw [hu2_s, hu3_s, hs2_card, hs3_card] at hc; omega
    have hu24 : u₂ ≠ u₄ := fun h => by
      have hc := congrArg (fun u => (sdSimplexDef K₀ u).card) h
      rw [hu2_s, hu4_s, hs2_card, hs4_card] at hc; omega
    have hu34 : u₃ ≠ u₄ := fun h => by
      have hc := congrArg (fun u => (sdSimplexDef K₀ u).card) h
      rw [hu3_s, hu4_s, hs3_card, hs4_card] at hc; omega
    refine ⟨?_, ?_⟩
    · intro w hw_supp
      have hw_sum : ∀ i : Fin K₀.n,
          ιFun w i =
            w u₁ * simpBarycenter K₀.n s₁ i +
            w u₂ * simpBarycenter K₀.n s₂ i +
            w u₃ * simpBarycenter K₀.n s₃ i +
            w u₄ * simpBarycenter K₀.n s₄ i := by
        intro i
        dsimp only [ιFun]
        rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂, u₃, u₄} : Finset (Fin (sdVertCard K₀))))
          (fun u _ hu => by rw [hw_supp u hu, zero_mul])]
        rw [Finset.sum_insert (by simp [hu12, hu13, hu14]),
            Finset.sum_insert (by simp [hu23, hu24]),
            Finset.sum_insert (by simp [hu34]),
            Finset.sum_singleton,
            hu1_s, hu2_s, hu3_s, hu4_s]
        ring
      have hBaryMem : ∀ (s : Finset (Fin K₀.n)) (v : Fin K₀.n) (r : ℕ),
          v ∈ s → s.card = r → simpBarycenter K₀.n s v = (1 : ℝ) / (r : ℝ) := by
        intro s v r hv hcard
        simp only [simpBarycenter, hv, ↓reduceIte, hcard]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hw_sum x₃]
        have h1 : simpBarycenter K₀.n s₁ x₃ = 0 := by simp [simpBarycenter, s₁, hx30]
        have h2 : simpBarycenter K₀.n s₂ x₃ = 0 := by simp [simpBarycenter, s₂, hx30, hx31]
        have h3 : simpBarycenter K₀.n s₃ x₃ = 0 := by simp [simpBarycenter, s₃, hx30, hx31, hx32]
        have h4 := hBaryMem s₄ x₃ 4 (by simp [s₄]) hs4_card
        rw [h1, h2, h3, h4]; ring
      · rw [hw_sum x₂]
        have h1 : simpBarycenter K₀.n s₁ x₂ = 0 := by simp [simpBarycenter, s₁, hx20]
        have h2 : simpBarycenter K₀.n s₂ x₂ = 0 := by simp [simpBarycenter, s₂, hx20, hx21]
        have h3 := hBaryMem s₃ x₂ 3 (by simp [s₃]) hs3_card
        have h4 := hBaryMem s₄ x₂ 4 (by simp [s₄]) hs4_card
        rw [h1, h2, h3, h4]; ring
      · rw [hw_sum x₁]
        have h1 : simpBarycenter K₀.n s₁ x₁ = 0 := by simp [simpBarycenter, s₁, hx10]
        have h2 := hBaryMem s₂ x₁ 2 (by simp [s₂]) hs2_card
        have h3 := hBaryMem s₃ x₁ 3 (by simp [s₃]) hs3_card
        have h4 := hBaryMem s₄ x₁ 4 (by simp [s₄]) hs4_card
        rw [h1, h2, h3, h4]; ring
      · rw [hw_sum x₀]
        have h1 := hBaryMem s₁ x₀ 1 (by simp [s₁]) hs1_card
        have h2 := hBaryMem s₂ x₀ 2 (by simp [s₂]) hs2_card
        have h3 := hBaryMem s₃ x₀ 3 (by simp [s₃]) hs3_card
        have h4 := hBaryMem s₄ x₀ 4 (by simp [s₄]) hs4_card
        rw [h1, h2, h3, h4]; ring
      · intro j hj
        have hj1 : j ∉ s₁ := fun h => hj (hs1_sub h)
        have hj2 : j ∉ s₂ := fun h => hj (hs2_sub h)
        have hj3 : j ∉ s₃ := fun h => hj (hs3_sub h)
        have hj4 : j ∉ s₄ := fun h => hj (hs4_sub h)
        rw [hw_sum j]
        simp [simpBarycenter, hj1, hj2, hj3, hj4]
    · intro z hz3 hz32 hz21 hz10 hz_out
      have hz2 : 0 ≤ z x₂ := le_trans hz3 hz32
      have hz1 : 0 ≤ z x₁ := le_trans hz2 hz21
      have hz0 : 0 ≤ z x₀ := le_trans hz1 hz10
      have hj_cases : ∀ j : Fin K₀.n, j = x₀ ∨ j = x₁ ∨ j = x₂ ∨ j = x₃ ∨ z j = 0 := by
        intro j
        by_cases hj : j ∈ tetFinset t
        · rw [← hx_set] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj_eq | hj_eq | hj_eq | hj_eq
          · exact Or.inl hj_eq
          · exact Or.inr (Or.inl hj_eq)
          · exact Or.inr (Or.inr (Or.inl hj_eq))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hj_eq)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hz_out j hj))))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · 
        let hs : (sdSimplexDef K₀ u₁).Nonempty := hSimpNe u₁
        change ((sdSimplexDef K₀ u₁).card : ℝ) *
          max (0 : ℝ) ((sdSimplexDef K₀ u₁).inf' hs z - sdOutMax K₀.n (sdSimplexDef K₀ u₁) z) =
          z x₀ - z x₁
        have h_inf : (sdSimplexDef K₀ u₁).inf' hs z = z x₀ := by
          refine le_antisymm (Finset.inf'_le z (by rw [hu1_s]; simp [s₁]))
            (Finset.le_inf' hs z fun i hi => ?_)
          rw [hu1_s] at hi; simp [s₁] at hi; rw [hi]
        have h_out : sdOutMax K₀.n (sdSimplexDef K₀ u₁) z = z x₁ := by
          rw [hu1_s]
          refine le_antisymm (hOutLe s₁ z (z x₁) hz1 fun j hj => ?_)
            (hLeOut s₁ z x₁ (by simp [s₁, hx10]))
          rcases hj_cases j with hj_eq | hj_eq | hj_eq | hj_eq | hz0_j
          · rw [hj_eq] at hj; exact absurd (Finset.mem_singleton_self x₀) hj
          · rw [hj_eq]
          · rw [hj_eq]; exact hz21
          · rw [hj_eq]; exact le_trans hz32 hz21
          · linarith
        rw [h_inf, h_out, hu1_s, hs1_card, max_eq_right (by linarith)]
        norm_num
      · 
        let hs : (sdSimplexDef K₀ u₂).Nonempty := hSimpNe u₂
        change ((sdSimplexDef K₀ u₂).card : ℝ) *
          max (0 : ℝ) ((sdSimplexDef K₀ u₂).inf' hs z - sdOutMax K₀.n (sdSimplexDef K₀ u₂) z) =
          2 * (z x₁ - z x₂)
        have h_inf : (sdSimplexDef K₀ u₂).inf' hs z = z x₁ := by
          refine le_antisymm (Finset.inf'_le z (by rw [hu2_s]; simp [s₂]))
            (Finset.le_inf' hs z fun i hi => ?_)
          rw [hu2_s] at hi
          simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> linarith
        have h_out : sdOutMax K₀.n (sdSimplexDef K₀ u₂) z = z x₂ := by
          rw [hu2_s]
          refine le_antisymm (hOutLe s₂ z (z x₂) hz2 fun j hj => ?_)
            (hLeOut s₂ z x₂ (by simp [s₂, hx20, hx21]))
          rcases hj_cases j with hj_eq | hj_eq | hj_eq | hj_eq | hz0_j
          · rw [hj_eq] at hj; exact absurd (by simp [s₂]) hj
          · rw [hj_eq] at hj; exact absurd (by simp [s₂]) hj
          · rw [hj_eq]
          · rw [hj_eq]; exact hz32
          · linarith
        rw [h_inf, h_out, hu2_s, hs2_card, max_eq_right (by linarith)]
        norm_num
      · 
        let hs : (sdSimplexDef K₀ u₃).Nonempty := hSimpNe u₃
        change ((sdSimplexDef K₀ u₃).card : ℝ) *
          max (0 : ℝ) ((sdSimplexDef K₀ u₃).inf' hs z - sdOutMax K₀.n (sdSimplexDef K₀ u₃) z) =
          3 * (z x₂ - z x₃)
        have h_inf : (sdSimplexDef K₀ u₃).inf' hs z = z x₂ := by
          refine le_antisymm (Finset.inf'_le z (by rw [hu3_s]; simp [s₃]))
            (Finset.le_inf' hs z fun i hi => ?_)
          rw [hu3_s] at hi
          simp only [s₃, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> linarith
        have h_out : sdOutMax K₀.n (sdSimplexDef K₀ u₃) z = z x₃ := by
          rw [hu3_s]
          refine le_antisymm (hOutLe s₃ z (z x₃) hz3 fun j hj => ?_)
            (hLeOut s₃ z x₃ (by simp [s₃, hx30, hx31, hx32]))
          rcases hj_cases j with hj_eq | hj_eq | hj_eq | hj_eq | hz0_j
          · rw [hj_eq] at hj; exact absurd (by simp [s₃]) hj
          · rw [hj_eq] at hj; exact absurd (by simp [s₃]) hj
          · rw [hj_eq] at hj; exact absurd (by simp [s₃]) hj
          · rw [hj_eq]
          · linarith
        rw [h_inf, h_out, hu3_s, hs3_card, max_eq_right (by linarith)]
        norm_num
      · 
        let hs : (sdSimplexDef K₀ u₄).Nonempty := hSimpNe u₄
        change ((sdSimplexDef K₀ u₄).card : ℝ) *
          max (0 : ℝ) ((sdSimplexDef K₀ u₄).inf' hs z - sdOutMax K₀.n (sdSimplexDef K₀ u₄) z) =
          4 * z x₃
        have h_inf : (sdSimplexDef K₀ u₄).inf' hs z = z x₃ := by
          refine le_antisymm (Finset.inf'_le z (by rw [hu4_s]; simp [s₄]))
            (Finset.le_inf' hs z fun i hi => ?_)
          rw [hu4_s] at hi
          simp only [s₄, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> linarith
        have h_out : sdOutMax K₀.n (sdSimplexDef K₀ u₄) z = 0 := by
          rw [hu4_s]
          refine le_antisymm (hOutLe s₄ z 0 le_rfl fun j hj => ?_) (hOutNonneg s₄ z)
          have hj_not_tet : j ∉ tetFinset t := by rwa [← hx_set]
          linarith [hz_out j hj_not_tet]
        rw [h_inf, h_out, hu4_s, hs4_card, sub_zero, max_eq_right hz3]
        norm_num
      · 
        intro u hu_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        rcases hu_not with ⟨hne1, hne2, hne3, hne4⟩
        let s := sdSimplexDef K₀ u
        let hs : s.Nonempty := hSimpNe u
        have hs_ne1 : s ≠ s₁ := fun h => hne1 (hInjSimplex (h.trans hu1_s.symm))
        have hs_ne2 : s ≠ s₂ := fun h => hne2 (hInjSimplex (h.trans hu2_s.symm))
        have hs_ne3 : s ≠ s₃ := fun h => hne3 (hInjSimplex (h.trans hu3_s.symm))
        have hs_ne4 : s ≠ s₄ := fun h => hne4 (hInjSimplex (h.trans hu4_s.symm))
        have h_le : s.inf' hs z ≤ sdOutMax K₀.n s z := by
          by_cases hsub4 : s ⊆ s₄
          · by_cases hx3_in : x₃ ∈ s
            · by_cases hx0_in : x₀ ∈ s
              · by_cases hx1_in : x₁ ∈ s
                · by_cases hx2_in : x₂ ∈ s
                  · exfalso
                    refine hs_ne4 (Finset.Subset.antisymm hsub4 ?_)
                    intro v hv
                    simp only [s₄, Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl | rfl | rfl <;> assumption
                  · exact le_trans (Finset.inf'_le z hx3_in)
                      (le_trans hz32 (hLeOut s z x₂ hx2_in))
                · exact le_trans (Finset.inf'_le z hx3_in)
                    (le_trans (le_trans hz32 hz21) (hLeOut s z x₁ hx1_in))
              · exact le_trans (Finset.inf'_le z hx3_in)
                  (le_trans (le_trans hz32 (le_trans hz21 hz10)) (hLeOut s z x₀ hx0_in))
            · have hsub3 : s ⊆ s₃ := by
                intro v hv
                have hv4 := hsub4 hv
                simp only [s₄, s₃, Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
                rcases hv4 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd hv hx3_in
              by_cases hx2_in : x₂ ∈ s
              · by_cases hx0_in : x₀ ∈ s
                · by_cases hx1_in : x₁ ∈ s
                  · exfalso
                    refine hs_ne3 (Finset.Subset.antisymm hsub3 ?_)
                    intro v hv
                    simp only [s₃, Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl | rfl <;> assumption
                  · exact le_trans (Finset.inf'_le z hx2_in)
                      (le_trans hz21 (hLeOut s z x₁ hx1_in))
                · exact le_trans (Finset.inf'_le z hx2_in)
                    (le_trans (le_trans hz21 hz10) (hLeOut s z x₀ hx0_in))
              · have hsub2 : s ⊆ s₂ := by
                  intro v hv
                  have hv3 := hsub3 hv
                  simp only [s₃, s₂, Finset.mem_insert, Finset.mem_singleton] at hv3 ⊢
                  rcases hv3 with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact absurd hv hx2_in
                by_cases hx1_in : x₁ ∈ s
                · by_cases hx0_in : x₀ ∈ s
                  · exfalso
                    refine hs_ne2 (Finset.Subset.antisymm hsub2 ?_)
                    intro v hv
                    simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl <;> assumption
                  · exact le_trans (Finset.inf'_le z hx1_in)
                      (le_trans hz10 (hLeOut s z x₀ hx0_in))
                · exfalso
                  have hsub1 : s ⊆ s₁ := by
                    intro v hv
                    have hv2 := hsub2 hv
                    simp only [s₂, s₁, Finset.mem_insert, Finset.mem_singleton] at hv2 ⊢
                    rcases hv2 with rfl | rfl
                    · rfl
                    · exact absurd hv hx1_in
                  obtain ⟨v₀, hv₀⟩ := hs
                  have hv₀_eq : v₀ = x₀ := Finset.mem_singleton.mp (hsub1 hv₀)
                  refine hs_ne1 (Finset.Subset.antisymm hsub1 ?_)
                  intro v hv
                  rw [Finset.mem_singleton.mp hv, ← hv₀_eq]
                  exact hv₀
          · obtain ⟨j, hj_in, hj_not4⟩ := Finset.not_subset.mp hsub4
            have hj_not_tet : j ∉ tetFinset t := by rwa [← hx_set]
            have hzj : z j = 0 := hz_out j hj_not_tet
            exact le_trans (Finset.inf'_le z hj_in) (hzj ▸ hOutNonneg s z)
        change (s.card : ℝ) * max (0 : ℝ) (s.inf' hs z - sdOutMax K₀.n s z) = 0
        rw [max_eq_left (by linarith), mul_zero]

  
  have hRightAndMapsPsi :
      (∀ z ∈ K₀.carrier, sdInclusion K₀ (sdPsi K₀ z) = z) ∧
      Set.MapsTo (sdPsi K₀) K₀.carrier (sdCombMan K₀).carrier := by
    have hBoth : ∀ z ∈ K₀.carrier,
        ιFun (ψFun z) = z ∧
        (∃ q ∈ sdTets K₀, ψFun z ∈ simplexCarrier (sdVertCard K₀) (tetFinset q)) := by
      rintro z ⟨t, ht, hz_nonneg, hz_sum, hz_supp⟩
      obtain ⟨x₀, x₁, x₂, x₃, q, hq_emit, hnd, hx_set, hq_fin, hz32, hz21, hz10⟩ :=
        hSort4 t ht z
      obtain ⟨hIncl, hPsi⟩ := hChainMaster t ht x₀ x₁ x₂ x₃ hnd hx_set
      obtain ⟨hu1_eq, hu2_eq, hu3_eq, hu4_eq, hu_off⟩ :=
        hPsi z (hz_nonneg x₃) hz32 hz21 hz10 hz_supp
      obtain ⟨hx3_eq, hx2_eq, hx1_eq, hx0_eq, hj_off⟩ := hIncl (ψFun z) hu_off
      have hRight : ιFun (ψFun z) = z := by
        funext i
        by_cases hi : i ∈ tetFinset t
        · rw [← hx_set] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · rw [hx0_eq, hu1_eq, hu2_eq, hu3_eq, hu4_eq]; ring
          · rw [hx1_eq, hu2_eq, hu3_eq, hu4_eq]; ring
          · rw [hx2_eq, hu3_eq, hu4_eq]; ring
          · rw [hx3_eq, hu4_eq]; ring
        · rw [hj_off i hi, hz_supp i hi]
      refine ⟨hRight, ?_⟩
      have hq_tets : q ∈ sdTets K₀ :=
        List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, hq_emit⟩
      refine ⟨q, hq_tets, ?_, ?_, ?_⟩
      · intro u
        exact mul_nonneg (Nat.cast_nonneg _) (le_max_left 0 _)
      · rw [← hMass (ψFun z), hRight, hz_sum]
      · intro u hu
        rw [hq_fin] at hu
        exact hu_off u hu
    exact ⟨fun z hz => (hBoth z hz).1, fun z hz => (hBoth z hz).2⟩

  have hLeft : ∀ w ∈ (sdCombMan K₀).carrier, sdPsi K₀ (sdInclusion K₀ w) = w := by
    change ∀ w : Fin (sdVertCard K₀) → ℝ,
      (∃ q ∈ sdTets K₀, w ∈ simplexCarrier (sdVertCard K₀) (tetFinset q)) →
      ψFun (ιFun w) = w
    rintro w ⟨q, hq_tets, hw_nonneg, _, hw_supp⟩
    unfold sdTets at hq_tets
    rcases List.mem_flatMap.mp hq_tets with ⟨⟨t, ht⟩, _, hq_emit⟩
    obtain ⟨x₀, x₁, x₂, x₃, hnd, hx_set, hq_fin⟩ := hEmitChar t ht q hq_emit
    obtain ⟨hIncl, hPsi⟩ := hChainMaster t ht x₀ x₁ x₂ x₃ hnd hx_set
    let mk := sdMkInTet K₀ t ht
    let u₁ : Fin (sdVertCard K₀) := mk {x₀}
    let u₂ : Fin (sdVertCard K₀) := mk {x₀, x₁}
    let u₃ : Fin (sdVertCard K₀) := mk {x₀, x₁, x₂}
    let u₄ : Fin (sdVertCard K₀) := mk {x₀, x₁, x₂, x₃}
    have hw_off : ∀ u : Fin (sdVertCard K₀),
        u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin (sdVertCard K₀))) → w u = 0 := by
      intro u hu
      exact hw_supp u (by rwa [hq_fin])
    obtain ⟨hx3_eq, hx2_eq, hx1_eq, hx0_eq, hj_off⟩ := hIncl w hw_off
    have hw1_nn := hw_nonneg u₁
    have hw2_nn := hw_nonneg u₂
    have hw3_nn := hw_nonneg u₃
    have hw4_nn := hw_nonneg u₄
    obtain ⟨hu1_psi, hu2_psi, hu3_psi, hu4_psi, hu_off_psi⟩ :=
      hPsi (ιFun w) (by linarith) (by linarith) (by linarith) (by linarith) hj_off
    funext u
    by_cases hu : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin (sdVertCard K₀)))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · linarith
    · rw [hu_off_psi u hu, hw_off u hu]

  exact ⟨hCont, hMapsIota, hRightAndMapsPsi.2, hLeft, hRightAndMapsPsi.1,
    hGeom, hSimpSub, hStar⟩


theorem sd_face_degrees_bdry_and_edge_links : ∀ (M : Set R3) (K₀ : CombMan3),
      IsValidCombMan3 M K₀ →
      let K₁ := sdCombMan K₀
      let ι_sd := sdInclusion K₀
      (∀ F : Finset (Fin K₁.n), F.card = 3 → K₁.isSimplexOf F →
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 1 ∨
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 2) ∧
      (∀ w ∈ K₁.carrier, ι_sd w ∈ K₀.bdryCarrier ↔ w ∈ K₁.bdryCarrier) ∧
      (∀ E : Finset (Fin K₁.n), E.card = 2 → K₁.isSimplexOf E →
        let lkEdges := (K₁.tets.filter (fun q => decide (E ⊆ tetFinset q))).map (fun q => tetFinset q \ E)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) :=
by
  have hFilterCard : ∀ {N : ℕ} (L : List (Finset (Fin N))) (hN : L.Nodup) (u : Fin N),
      (L.filter (fun s => decide (u ∈ s))).length = (L.toFinset.filter (fun s => u ∈ s)).card := by
    intro N L hN u
    rw [← List.toFinset_card_of_nodup (hN.filter _)]
    congr 1
    ext s
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  have hConnViaHub : ∀ {N : ℕ} (V : Finset (Fin N)) (L : List (Finset (Fin N))) (b₀ : Fin N),
      b₀ ∈ V →
      (∀ u ∈ V, Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) u b₀) →
      IsSimpleGraphConn V L := by
    intro N V L b₀ hb₀ hToHub
    have hRev : ∀ x y : Fin N,
        Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) x y →
        Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) y x := by
      intro x y hxy
      refine Relation.ReflTransGen.head_induction_on hxy Relation.ReflTransGen.refl ?_
      rintro p q ⟨c, hc, hp, hq⟩ _ ih
      exact ih.trans (Relation.ReflTransGen.single ⟨c, hc, hq, hp⟩)
    exact ⟨⟨b₀, hb₀⟩, fun u hu v hv => (hToHub u hu).trans (hRev v b₀ (hToHub v hv))⟩
  have hCardSingFilter : ∀ {N : ℕ} (S : Finset (Finset (Fin N))) (u : Fin N) (e₁ : Finset (Fin N)),
      (∀ s : Finset (Fin N), (s ∈ S ∧ u ∈ s) ↔ s = e₁) →
      (S.filter (fun s => u ∈ s)).card = 1 := by
    intro N S u e₁ hIff
    have hEq : S.filter (fun s => u ∈ s) = {e₁} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton, hIff]
    rw [hEq, Finset.card_singleton]
  have hCardPairFilter : ∀ {N : ℕ} (S : Finset (Finset (Fin N))) (u : Fin N)
      (e₁ e₂ : Finset (Fin N)),
      e₁ ≠ e₂ →
      (∀ s : Finset (Fin N), (s ∈ S ∧ u ∈ s) ↔ (s = e₁ ∨ s = e₂)) →
      (S.filter (fun s => u ∈ s)).card = 2 := by
    intro N S u e₁ e₂ hNe hIff
    have hEq : S.filter (fun s => u ∈ s) = {e₁, e₂} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hIff]
    rw [hEq, Finset.card_pair hNe]
  have hMidSubsets : ∀ {α : Type} [DecidableEq α] {A B : Finset α} {w₀ w₁ : α},
      A ⊆ B → B \ A = {w₀, w₁} → w₀ ≠ w₁ →
      insert w₀ A ≠ insert w₁ A ∧
      (insert w₀ A).card = A.card + 1 ∧ A ⊆ insert w₀ A ∧ insert w₀ A ⊆ B ∧
      (insert w₁ A).card = A.card + 1 ∧ A ⊆ insert w₁ A ∧ insert w₁ A ⊆ B ∧
      ∀ S : Finset α,
        (S.card = A.card + 1 ∧ A ⊆ S ∧ S ⊆ B) ↔
          (S = insert w₀ A ∨ S = insert w₁ A) := by
    intro α _ A B w₀ w₁ hAB hDiff hw01
    have hw0_mem : w₀ ∈ B \ A := by rw [hDiff]; simp
    have hw1_mem : w₁ ∈ B \ A := by rw [hDiff]; simp
    rcases Finset.mem_sdiff.mp hw0_mem with ⟨hw0B, hw0nA⟩
    rcases Finset.mem_sdiff.mp hw1_mem with ⟨hw1B, hw1nA⟩
    have hNe : insert w₀ A ≠ insert w₁ A := by
      intro hEq
      have hIn : w₀ ∈ insert w₁ A := hEq ▸ Finset.mem_insert_self w₀ A
      rcases Finset.mem_insert.mp hIn with h | hA
      · exact hw01 h
      · exact hw0nA hA
    have hC0 : (insert w₀ A).card = A.card + 1 := Finset.card_insert_of_notMem hw0nA
    have hC1 : (insert w₁ A).card = A.card + 1 := Finset.card_insert_of_notMem hw1nA
    have hSub0 : insert w₀ A ⊆ B := Finset.insert_subset hw0B hAB
    have hSub1 : insert w₁ A ⊆ B := Finset.insert_subset hw1B hAB
    refine ⟨hNe, hC0, Finset.subset_insert w₀ A, hSub0, hC1, Finset.subset_insert w₁ A, hSub1, ?_⟩
    intro S
    constructor
    · rintro ⟨hCardS, hAS, hSB⟩
      have hDiffCard : (S \ A).card = 1 := by
        have hAdd := Finset.card_sdiff_add_card_eq_card hAS
        omega
      obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hDiffCard
      have hx_sdiff : x ∈ S \ A := by rw [hxEq]; simp
      have hx_in_BA : x ∈ B \ A :=
        Finset.mem_sdiff.mpr ⟨hSB (Finset.mem_sdiff.mp hx_sdiff).1, (Finset.mem_sdiff.mp hx_sdiff).2⟩
      rw [hDiff, Finset.mem_insert, Finset.mem_singleton] at hx_in_BA
      have hSEq : S = insert x A := by
        calc S = (S \ A) ∪ A := (Finset.sdiff_union_of_subset hAS).symm
          _ = {x} ∪ A := by rw [hxEq]
          _ = insert x A := Finset.singleton_union x A
      rcases hx_in_BA with hx | hx <;> (rw [hx] at hSEq; simp [hSEq])
    · rintro (rfl | rfl)
      · exact ⟨hC0, Finset.subset_insert w₀ A, hSub0⟩
      · exact ⟨hC1, Finset.subset_insert w₁ A, hSub1⟩
  have hChain2Of3 : ∀ {α : Type} [DecidableEq α] {A B : Finset α} {w₀ w₁ w₂ : α},
      A ⊆ B → B \ A = {w₀, w₁, w₂} → w₀ ≠ w₁ → w₀ ≠ w₂ → w₁ ≠ w₂ →
      let X₀ := insert w₀ A
      let X₁ := insert w₁ A
      let X₂ := insert w₂ A
      let Y₀₁ := insert w₁ (insert w₀ A)
      let Y₁₂ := insert w₂ (insert w₁ A)
      let Y₂₀ := insert w₀ (insert w₂ A)
      List.Nodup [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀] ∧
      (∀ Z ∈ [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀], Z.Nonempty ∧ Z ⊆ B) ∧
      ∀ X Y : Finset α,
        (X.card = A.card + 1 ∧ Y.card = A.card + 2 ∧ A ⊆ X ∧ X ⊆ Y ∧ Y ⊆ B) ↔
          ((X = X₀ ∧ Y = Y₀₁) ∨ (X = X₁ ∧ Y = Y₀₁) ∨
           (X = X₁ ∧ Y = Y₁₂) ∨ (X = X₂ ∧ Y = Y₁₂) ∨
           (X = X₂ ∧ Y = Y₂₀) ∨ (X = X₀ ∧ Y = Y₂₀)) := by
    intro α _ A B w₀ w₁ w₂ hAB hDiff hw01 hw02 hw12
      X₀ X₁ X₂ Y₀₁ Y₁₂ Y₂₀
    have hw0_mem : w₀ ∈ B \ A := by rw [hDiff]; simp
    have hw1_mem : w₁ ∈ B \ A := by rw [hDiff]; simp
    have hw2_mem : w₂ ∈ B \ A := by rw [hDiff]; simp
    rcases Finset.mem_sdiff.mp hw0_mem with ⟨hw0B, hw0nA⟩
    rcases Finset.mem_sdiff.mp hw1_mem with ⟨hw1B, hw1nA⟩
    rcases Finset.mem_sdiff.mp hw2_mem with ⟨hw2B, hw2nA⟩
    have hCX0 : X₀.card = A.card + 1 := Finset.card_insert_of_notMem hw0nA
    have hCX1 : X₁.card = A.card + 1 := Finset.card_insert_of_notMem hw1nA
    have hCX2 : X₂.card = A.card + 1 := Finset.card_insert_of_notMem hw2nA
    have hw1nX0 : w₁ ∉ X₀ := by
      simp only [X₀, Finset.mem_insert, not_or]; exact ⟨hw01.symm, hw1nA⟩
    have hw2nX1 : w₂ ∉ X₁ := by
      simp only [X₁, Finset.mem_insert, not_or]; exact ⟨hw12.symm, hw2nA⟩
    have hw0nX2 : w₀ ∉ X₂ := by
      simp only [X₂, Finset.mem_insert, not_or]; exact ⟨hw02, hw0nA⟩
    have hCY01 : Y₀₁.card = A.card + 2 := by
      change (insert w₁ X₀).card = A.card + 2
      rw [Finset.card_insert_of_notMem hw1nX0, hCX0]
    have hCY12 : Y₁₂.card = A.card + 2 := by
      change (insert w₂ X₁).card = A.card + 2
      rw [Finset.card_insert_of_notMem hw2nX1, hCX1]
    have hCY20 : Y₂₀.card = A.card + 2 := by
      change (insert w₀ X₂).card = A.card + 2
      rw [Finset.card_insert_of_notMem hw0nX2, hCX2]
    have hNeXY : ∀ U V : Finset α, U.card = A.card + 1 → V.card = A.card + 2 → U ≠ V := by
      intro U V hU hV hEq; rw [hEq] at hU; omega
    have hX01 : X₀ ≠ X₁ := by
      intro h
      have hIn : w₀ ∈ X₁ := h ▸ Finset.mem_insert_self w₀ A
      rcases Finset.mem_insert.mp hIn with hw | hA; exact hw01 hw; exact hw0nA hA
    have hX02 : X₀ ≠ X₂ := by
      intro h
      have hIn : w₀ ∈ X₂ := h ▸ Finset.mem_insert_self w₀ A
      rcases Finset.mem_insert.mp hIn with hw | hA; exact hw02 hw; exact hw0nA hA
    have hX12 : X₁ ≠ X₂ := by
      intro h
      have hIn : w₁ ∈ X₂ := h ▸ Finset.mem_insert_self w₁ A
      rcases Finset.mem_insert.mp hIn with hw | hA; exact hw12 hw; exact hw1nA hA
    have hw2nY01 : w₂ ∉ Y₀₁ := by
      simp only [Y₀₁, Finset.mem_insert, not_or]; exact ⟨hw12.symm, hw02.symm, hw2nA⟩
    have hw0nY12 : w₀ ∉ Y₁₂ := by
      simp only [Y₁₂, Finset.mem_insert, not_or]; exact ⟨hw02, hw01, hw0nA⟩
    have hY01_12 : Y₀₁ ≠ Y₁₂ := by
      intro h; exact hw2nY01 (h.symm ▸ Finset.mem_insert_self w₂ X₁)
    have hY01_20 : Y₀₁ ≠ Y₂₀ := by
      intro h; exact hw2nY01 (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ A))
    have hY12_20 : Y₁₂ ≠ Y₂₀ := by
      intro h; exact hw0nY12 (h.symm ▸ Finset.mem_insert_self w₀ X₂)
    have hNodup6 : List.Nodup [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀] := by
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hNeXY _ _ hCX0 hCY01, hX01, hNeXY _ _ hCX0 hCY12, hX02, hNeXY _ _ hCX0 hCY20⟩,
        ⟨(hNeXY _ _ hCX1 hCY01).symm, hY01_12, (hNeXY _ _ hCX2 hCY01).symm, hY01_20⟩,
        ⟨hNeXY _ _ hCX1 hCY12, hX12, hNeXY _ _ hCX1 hCY20⟩,
        ⟨(hNeXY _ _ hCX2 hCY12).symm, hY12_20⟩,
        hNeXY _ _ hCX2 hCY20⟩
    have hSubX0 : X₀ ⊆ B := Finset.insert_subset hw0B hAB
    have hSubX1 : X₁ ⊆ B := Finset.insert_subset hw1B hAB
    have hSubX2 : X₂ ⊆ B := Finset.insert_subset hw2B hAB
    have hSubY01 : Y₀₁ ⊆ B := Finset.insert_subset hw1B hSubX0
    have hSubY12 : Y₁₂ ⊆ B := Finset.insert_subset hw2B hSubX1
    have hSubY20 : Y₂₀ ⊆ B := Finset.insert_subset hw0B hSubX2
    refine ⟨hNodup6, ?_, ?_⟩
    · intro Z hZ
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hZ
      rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨Finset.insert_nonempty _ _, hSubX0⟩
      · exact ⟨Finset.insert_nonempty _ _, hSubY01⟩
      · exact ⟨Finset.insert_nonempty _ _, hSubX1⟩
      · exact ⟨Finset.insert_nonempty _ _, hSubY12⟩
      · exact ⟨Finset.insert_nonempty _ _, hSubX2⟩
      · exact ⟨Finset.insert_nonempty _ _, hSubY20⟩
    · intro X Y
      constructor
      · rintro ⟨hCX, hCY, hAX, hXY, hYB⟩
        have hCardXA : (X \ A).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hAX; omega
        obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hCardXA
        have hx_sdiff : x ∈ X \ A := by rw [hxEq]; simp
        have hx_BA : x ∈ B \ A :=
          Finset.mem_sdiff.mpr ⟨hYB (hXY (Finset.mem_sdiff.mp hx_sdiff).1),
            (Finset.mem_sdiff.mp hx_sdiff).2⟩
        have hXEq : X = insert x A := by
          calc X = (X \ A) ∪ A := (Finset.sdiff_union_of_subset hAX).symm
            _ = {x} ∪ A := by rw [hxEq]
            _ = insert x A := Finset.singleton_union x A
        have hCardYX : (Y \ X).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hXY; omega
        obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp hCardYX
        have hy_sdiff : y ∈ Y \ X := by rw [hyEq]; simp
        rcases Finset.mem_sdiff.mp hy_sdiff with ⟨hyY, hynX⟩
        have hy_ne_x : y ≠ x := by
          intro hyx; exact hynX (by rw [hXEq, hyx]; exact Finset.mem_insert_self x A)
        have hynA : y ∉ A := fun hyA => hynX (hAX hyA)
        have hy_BA : y ∈ B \ A := Finset.mem_sdiff.mpr ⟨hYB hyY, hynA⟩
        have hYEq : Y = insert y (insert x A) := by
          calc Y = (Y \ X) ∪ X := (Finset.sdiff_union_of_subset hXY).symm
            _ = {y} ∪ X := by rw [hyEq]
            _ = insert y X := Finset.singleton_union y X
            _ = insert y (insert x A) := by rw [hXEq]
        rw [hDiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx_BA hy_BA
        rcases hx_BA with hx | hx | hx <;> rcases hy_BA with hy | hy | hy <;> subst x <;> subst y
        · exact absurd rfl hy_ne_x
        · exact Or.inl ⟨hXEq, hYEq⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hXEq, by rw [hYEq, Finset.insert_comm]⟩))))
        · exact Or.inr (Or.inl ⟨hXEq, by rw [hYEq, Finset.insert_comm]⟩)
        · exact absurd rfl hy_ne_x
        · exact Or.inr (Or.inr (Or.inl ⟨hXEq, hYEq⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hXEq, hYEq⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hXEq, by rw [hYEq, Finset.insert_comm]⟩)))
        · exact absurd rfl hy_ne_x
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hCX0, hCY01, Finset.subset_insert _ _, Finset.subset_insert _ _, hSubY01⟩
        · refine ⟨hCX1, hCY01, Finset.subset_insert _ _, ?_, hSubY01⟩
          change insert w₁ A ⊆ insert w₁ (insert w₀ A)
          rw [Finset.insert_comm]
          exact Finset.subset_insert _ _
        · exact ⟨hCX1, hCY12, Finset.subset_insert _ _, Finset.subset_insert _ _, hSubY12⟩
        · refine ⟨hCX2, hCY12, Finset.subset_insert _ _, ?_, hSubY12⟩
          change insert w₂ A ⊆ insert w₂ (insert w₁ A)
          rw [Finset.insert_comm]
          exact Finset.subset_insert _ _
        · exact ⟨hCX2, hCY20, Finset.subset_insert _ _, Finset.subset_insert _ _, hSubY20⟩
        · refine ⟨hCX0, hCY20, Finset.subset_insert _ _, ?_, hSubY20⟩
          change insert w₀ A ⊆ insert w₀ (insert w₂ A)
          rw [Finset.insert_comm]
          exact Finset.subset_insert _ _
  have hGraphK21 : ∀ {N : ℕ} (lkEdges : List (Finset (Fin N))) (isBdry : Prop)
      (A₀ A₁ B₀ : Fin N),
      lkEdges.Nodup →
      A₀ ≠ A₁ → A₀ ≠ B₀ → A₁ ≠ B₀ →
      isBdry →
      lkEdges.toFinset = {{A₀, B₀}, {A₁, B₀}} →
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      (isBdry →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N lkEdges isBdry A₀ A₁ B₀ hNodup hA01 hA0B hA1B hBdry hSet lkVerts
    have hMem : ∀ s : Finset (Fin N), s ∈ lkEdges ↔ s = {A₀, B₀} ∨ s = {A₁, B₀} := by
      intro s
      rw [← List.mem_toFinset, hSet, Finset.mem_insert, Finset.mem_singleton]
    have hVertsEq : lkVerts = {A₀, A₁, B₀} := by
      ext u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hMem,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl, hu⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hu <;> tauto
      · rintro (hu | hu | hu) <;> subst u
        · exact ⟨{A₀, B₀}, Or.inl rfl, by simp⟩
        · exact ⟨{A₁, B₀}, Or.inr rfl, by simp⟩
        · exact ⟨{A₀, B₀}, Or.inl rfl, by simp⟩
    have hEdgeNe : ({A₀, B₀} : Finset (Fin N)) ≠ {A₁, B₀} := by
      intro hEq
      have hIn : A₀ ∈ ({A₁, B₀} : Finset (Fin N)) := hEq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
      rcases hIn with h | h; exact hA01 h; exact hA0B h
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      refine hConnViaHub lkVerts lkEdges B₀ (by rw [hVertsEq]; simp) ?_
      intro u hu
      rw [hVertsEq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu <;> subst u
      · exact Relation.ReflTransGen.single ⟨{A₀, B₀}, (hMem _).mpr (Or.inl rfl), by simp, by simp⟩
      · exact Relation.ReflTransGen.single ⟨{A₁, B₀}, (hMem _).mpr (Or.inr rfl), by simp, by simp⟩
      · exact Relation.ReflTransGen.refl
    have hDegA0 : (lkEdges.filter (fun s => decide (A₀ ∈ s))).length = 1 := by
      rw [hFilterCard lkEdges hNodup A₀]
      refine hCardSingFilter lkEdges.toFinset A₀ {A₀, B₀} (fun s => ?_)
      rw [hSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hu⟩
        · rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h; exact absurd h hA01; exact absurd h hA0B
      · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
    have hDegA1 : (lkEdges.filter (fun s => decide (A₁ ∈ s))).length = 1 := by
      rw [hFilterCard lkEdges hNodup A₁]
      refine hCardSingFilter lkEdges.toFinset A₁ {A₁, B₀} (fun s => ?_)
      rw [hSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hu⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h; exact absurd h.symm hA01; exact absurd h hA1B
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, by simp⟩
    have hDegB0 : (lkEdges.filter (fun s => decide (B₀ ∈ s))).length = 2 := by
      rw [hFilterCard lkEdges hNodup B₀]
      refine hCardPairFilter lkEdges.toFinset B₀ {A₀, B₀} {A₁, B₀} hEdgeNe (fun s => ?_)
      rw [hSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro (rfl | rfl) <;> simp
    refine ⟨hConn, fun _ => ⟨?_, ?_⟩, fun hn => absurd hBdry hn⟩
    · have hFiltEq : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
          {A₀, A₁} := by
        ext u
        simp only [Finset.mem_filter, hVertsEq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu | hu | hu, h1⟩ <;> subst u
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rw [hDegB0] at h1; omega
        · rintro (hu | hu) <;> subst u
          · exact ⟨Or.inl rfl, hDegA0⟩
          · exact ⟨Or.inr (Or.inl rfl), hDegA1⟩
      rw [hFiltEq, Finset.card_pair hA01]
    · intro u hu
      rw [hVertsEq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu <;> subst u
      · exact Or.inl hDegA0
      · exact Or.inl hDegA1
      · exact Or.inr hDegB0
  have hGraphK22 : ∀ {N : ℕ} (lkEdges : List (Finset (Fin N))) (isBdry : Prop)
      (A₀ A₁ B₀ B₁ : Fin N),
      lkEdges.Nodup →
      A₀ ≠ A₁ → B₀ ≠ B₁ → A₀ ≠ B₀ → A₀ ≠ B₁ → A₁ ≠ B₀ → A₁ ≠ B₁ →
      ¬ isBdry →
      lkEdges.toFinset = {{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} →
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      (isBdry →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N lkEdges isBdry A₀ A₁ B₀ B₁ hNodup hA01 hB01 hA0B0 hA0B1 hA1B0 hA1B1 hnBdry hSet lkVerts
    have hMem : ∀ s : Finset (Fin N), s ∈ lkEdges ↔
        s = {A₀, B₀} ∨ s = {A₀, B₁} ∨ s = {A₁, B₀} ∨ s = {A₁, B₁} := by
      intro s
      rw [← List.mem_toFinset, hSet]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hVertsEq : lkVerts = {A₀, A₁, B₀, B₁} := by
      ext u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hMem,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl | rfl | rfl, hu⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu <;> tauto
      · rintro (hu | hu | hu | hu) <;> subst u
        · exact ⟨{A₀, B₀}, Or.inl rfl, by simp⟩
        · exact ⟨{A₁, B₀}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
        · exact ⟨{A₀, B₀}, Or.inl rfl, by simp⟩
        · exact ⟨{A₀, B₁}, Or.inr (Or.inl rfl), by simp⟩
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      refine hConnViaHub lkVerts lkEdges A₀ (by rw [hVertsEq]; simp) ?_
      intro u hu
      rw [hVertsEq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu <;> subst u
      · exact Relation.ReflTransGen.refl
      · have hStepA1B0 : Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) A₁ B₀ :=
          Relation.ReflTransGen.single ⟨{A₁, B₀}, (hMem _).mpr (Or.inr (Or.inr (Or.inl rfl))), by simp, by simp⟩
        have hStepB0A0 : Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) B₀ A₀ :=
          Relation.ReflTransGen.single ⟨{A₀, B₀}, (hMem _).mpr (Or.inl rfl), by simp, by simp⟩
        exact hStepA1B0.trans hStepB0A0
      · exact Relation.ReflTransGen.single ⟨{A₀, B₀}, (hMem _).mpr (Or.inl rfl), by simp, by simp⟩
      · exact Relation.ReflTransGen.single ⟨{A₀, B₁}, (hMem _).mpr (Or.inr (Or.inl rfl)), by simp, by simp⟩
    have hK22Deg : ∀ (x y z₁ z₂ : Fin N) (S : Finset (Finset (Fin N))),
        x ≠ y → x ≠ z₁ → x ≠ z₂ → z₁ ≠ z₂ →
        S = {{x, z₁}, {x, z₂}, {y, z₁}, {y, z₂}} →
        (S.filter (fun s => x ∈ s)).card = 2 := by
      intro x y z₁ z₂ S hxy hxz1 hxz2 hz12 hSEq
      have hNe : ({x, z₁} : Finset (Fin N)) ≠ {x, z₂} := by
        intro h
        have hIn : z₁ ∈ ({x, z₂} : Finset (Fin N)) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with hz | hz; exact hxz1 hz.symm; exact hz12 hz
      refine hCardPairFilter S x {x, z₁} {x, z₂} hNe (fun s => ?_)
      rw [hSEq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
      · rintro (rfl | rfl) <;> simp
    refine ⟨hConn, fun h => absurd h hnBdry, fun _ u hu => ?_⟩
    rw [hFilterCard lkEdges hNodup u]
    rw [hVertsEq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu <;> subst u
    · exact hK22Deg A₀ A₁ B₀ B₁ lkEdges.toFinset hA01 hA0B0 hA0B1 hB01 hSet
    · refine hK22Deg A₁ A₀ B₀ B₁ lkEdges.toFinset hA01.symm hA1B0 hA1B1 hB01 ?_
      rw [hSet]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine hK22Deg B₀ B₁ A₀ A₁ lkEdges.toFinset hB01 hA0B0.symm hA1B0.symm hA01 ?_
      rw [hSet, Finset.pair_comm A₀ B₀, Finset.pair_comm A₁ B₀,
          Finset.pair_comm A₀ B₁, Finset.pair_comm A₁ B₁]
      ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine hK22Deg B₁ B₀ A₀ A₁ lkEdges.toFinset hB01.symm hA0B1.symm hA1B1.symm hA01 ?_
      rw [hSet, Finset.pair_comm A₀ B₀, Finset.pair_comm A₁ B₀,
          Finset.pair_comm A₀ B₁, Finset.pair_comm A₁ B₁]
      ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hGraphC6 : ∀ {N : ℕ} (lkEdges : List (Finset (Fin N))) (isBdry : Prop)
      (v₀ v₁ v₂ v₃ v₄ v₅ : Fin N),
      lkEdges.Nodup →
      List.Nodup [v₀, v₁, v₂, v₃, v₄, v₅] →
      ¬ isBdry →
      lkEdges.toFinset = {{v₀, v₁}, {v₁, v₂}, {v₂, v₃}, {v₃, v₄}, {v₄, v₅}, {v₅, v₀}} →
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      (isBdry →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N lkEdges isBdry v₀ v₁ v₂ v₃ v₄ v₅ hNodup hNodupV hnBdry hSet lkVerts
    have hMem : ∀ s : Finset (Fin N), s ∈ lkEdges ↔
        s = {v₀, v₁} ∨ s = {v₁, v₂} ∨ s = {v₂, v₃} ∨
        s = {v₃, v₄} ∨ s = {v₄, v₅} ∨ s = {v₅, v₀} := by
      intro s
      rw [← List.mem_toFinset, hSet]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hVertsEq : lkVerts = {v₀, v₁, v₂, v₃, v₄, v₅} := by
      ext u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hMem,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl | rfl | rfl | rfl | rfl, hu⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu <;> tauto
      · rintro (hu | hu | hu | hu | hu | hu) <;> subst u
        · exact ⟨{v₀, v₁}, Or.inl rfl, by simp⟩
        · exact ⟨{v₁, v₂}, Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨{v₂, v₃}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
        · exact ⟨{v₃, v₄}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
        · exact ⟨{v₄, v₅}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
        · exact ⟨{v₅, v₀}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp⟩
    have h01 : Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) v₁ v₀ :=
      Relation.ReflTransGen.single ⟨{v₀, v₁}, (hMem _).mpr (Or.inl rfl), by simp, by simp⟩
    have h12 : Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) v₂ v₁ :=
      Relation.ReflTransGen.single ⟨{v₁, v₂}, (hMem _).mpr (Or.inr (Or.inl rfl)), by simp, by simp⟩
    have h23 : Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) v₃ v₂ :=
      Relation.ReflTransGen.single ⟨{v₂, v₃}, (hMem _).mpr (Or.inr (Or.inr (Or.inl rfl))), by simp, by simp⟩
    have h50 : Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) v₅ v₀ :=
      Relation.ReflTransGen.single
        ⟨{v₅, v₀}, (hMem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), by simp, by simp⟩
    have h45 : Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) v₄ v₅ :=
      Relation.ReflTransGen.single
        ⟨{v₄, v₅}, (hMem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by simp, by simp⟩
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      refine hConnViaHub lkVerts lkEdges v₀ (by rw [hVertsEq]; simp) ?_
      intro u hu
      rw [hVertsEq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu | hu | hu <;> subst u
      · exact Relation.ReflTransGen.refl
      · exact h01
      · exact h12.trans h01
      · exact h23.trans (h12.trans h01)
      · exact h45.trans h50
      · exact h50
    have hC6First : ∀ (x₀ x₁ x₂ x₃ x₄ x₅ : Fin N) (S : Finset (Finset (Fin N))),
        List.Nodup [x₀, x₁, x₂, x₃, x₄, x₅] →
        S = {{x₀, x₁}, {x₁, x₂}, {x₂, x₃}, {x₃, x₄}, {x₄, x₅}, {x₅, x₀}} →
        (S.filter (fun s => x₀ ∈ s)).card = 2 := by
      intro x₀ x₁ x₂ x₃ x₄ x₅ S hND hSEq
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hND
      rcases hND with ⟨⟨hx01, hx02, hx03, hx04, hx05⟩, ⟨_, _, _, hx15⟩, _, _, _⟩
      have hNe : ({x₀, x₁} : Finset (Fin N)) ≠ {x₅, x₀} := by
        intro h
        have hIn : x₁ ∈ ({x₅, x₀} : Finset (Fin N)) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with hx | hx; exact hx15 hx; exact hx01 hx.symm
      refine hCardPairFilter S x₀ {x₀, x₁} {x₅, x₀} hNe (fun s => ?_)
      rw [hSEq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> simp
    have hND' := hNodupV
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hND'
    refine ⟨hConn, fun h => absurd h hnBdry, fun _ u hu => ?_⟩
    rw [hFilterCard lkEdges hNodup u]
    rw [hVertsEq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu | hu | hu <;> subst u
    · exact hC6First v₀ v₁ v₂ v₃ v₄ v₅ lkEdges.toFinset hNodupV hSet
    · refine hC6First v₁ v₂ v₃ v₄ v₅ v₀ lkEdges.toFinset ?_ ?_
      · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]; tauto
      · rw [hSet]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine hC6First v₂ v₃ v₄ v₅ v₀ v₁ lkEdges.toFinset ?_ ?_
      · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]; tauto
      · rw [hSet]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine hC6First v₃ v₄ v₅ v₀ v₁ v₂ lkEdges.toFinset ?_ ?_
      · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]; tauto
      · rw [hSet]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine hC6First v₄ v₅ v₀ v₁ v₂ v₃ lkEdges.toFinset ?_ ?_
      · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]; tauto
      · rw [hSet]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine hC6First v₅ v₀ v₁ v₂ v₃ v₄ lkEdges.toFinset ?_ ?_
      · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]; tauto
      · rw [hSet]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  
  have hGraphSubdiv1D : ∀ {N₀ N₁ : ℕ}
      (lkEdges₀ : List (Finset (Fin N₀)))
      (lkEdges : List (Finset (Fin N₁)))
      (cMap : Fin N₀ → Fin N₁)
      (dMap : Finset (Fin N₀) → Fin N₁)
      (isBdry : Prop),
      let lkVerts₀ := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      lkEdges₀.Nodup →
      (∀ s₀ ∈ lkEdges₀, s₀.card = 2) →
      lkEdges.Nodup →
      Set.InjOn cMap (lkVerts₀ : Set (Fin N₀)) →
      Set.InjOn dMap (lkEdges₀.toFinset : Set (Finset (Fin N₀))) →
      (∀ w ∈ lkVerts₀, ∀ s₀ ∈ lkEdges₀, cMap w ≠ dMap s₀) →
      (∀ e₁ : Finset (Fin N₁), e₁ ∈ lkEdges ↔ ∃ s₀ ∈ lkEdges₀, ∃ w ∈ s₀, e₁ = {cMap w, dMap s₀}) →
      IsSimpleGraphConn lkVerts₀ lkEdges₀ →
      (isBdry →
        (lkVerts₀.filter (fun w => (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 1)).card = 2 ∧
        ∀ w ∈ lkVerts₀, (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 1 ∨
          (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 2) →
      (¬ isBdry →
        ∀ w ∈ lkVerts₀, (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 2) →
      IsSimpleGraphConn lkVerts lkEdges ∧
      (isBdry →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N₀ N₁ lkEdges₀ lkEdges cMap dMap isBdry lkVerts₀ lkVerts
      hNodup₀ hCard2₀ hNodup₁ hInjC hInjD hDisjCD hEdgesChar hConn₀ hBdry₀ hInt₀
    have hMemV₀ : ∀ w : Fin N₀, w ∈ lkVerts₀ ↔ ∃ s₀ ∈ lkEdges₀, w ∈ s₀ := by
      intro w; simp only [lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and]
    have hMemV₁ : ∀ u : Fin N₁, u ∈ lkVerts ↔
        (∃ w ∈ lkVerts₀, u = cMap w) ∨ (∃ s₀ ∈ lkEdges₀, u = dMap s₀) := by
      intro u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e₁, he₁, hu⟩
        obtain ⟨s₀, hs₀, w, hw, rfl⟩ := (hEdgesChar e₁).mp he₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Or.inl ⟨w, (hMemV₀ w).mpr ⟨s₀, hs₀, hw⟩, rfl⟩
        · exact Or.inr ⟨s₀, hs₀, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩)
        · obtain ⟨s₀, hs₀, hws₀⟩ := (hMemV₀ w).mp hw
          exact ⟨{cMap w, dMap s₀}, (hEdgesChar _).mpr ⟨s₀, hs₀, w, hws₀, rfl⟩, by simp⟩
        · have hne : s₀.Nonempty := Finset.card_pos.mp (by rw [hCard2₀ s₀ hs₀]; omega)
          obtain ⟨w, hws₀⟩ := hne
          exact ⟨{cMap w, dMap s₀}, (hEdgesChar _).mpr ⟨s₀, hs₀, w, hws₀, rfl⟩, by simp⟩
    have hLiftPath : ∀ a b : Fin N₀,
        Relation.ReflTransGen (fun x y => ∃ s₀ ∈ lkEdges₀, x ∈ s₀ ∧ y ∈ s₀) a b →
        Relation.ReflTransGen (fun x y => ∃ e₁ ∈ lkEdges, x ∈ e₁ ∧ y ∈ e₁) (cMap a) (cMap b) := by
      intro a b hRel
      refine Relation.ReflTransGen.head_induction_on hRel Relation.ReflTransGen.refl ?_
      rintro x y ⟨s₀, hs₀, hx, hy⟩ _ ih
      have hStep1 : Relation.ReflTransGen (fun p q => ∃ e₁ ∈ lkEdges, p ∈ e₁ ∧ q ∈ e₁)
          (cMap x) (dMap s₀) :=
        Relation.ReflTransGen.single
          ⟨{cMap x, dMap s₀}, (hEdgesChar _).mpr ⟨s₀, hs₀, x, hx, rfl⟩, by simp, by simp⟩
      have hStep2 : Relation.ReflTransGen (fun p q => ∃ e₁ ∈ lkEdges, p ∈ e₁ ∧ q ∈ e₁)
          (dMap s₀) (cMap y) :=
        Relation.ReflTransGen.single
          ⟨{cMap y, dMap s₀}, (hEdgesChar _).mpr ⟨s₀, hs₀, y, hy, rfl⟩, by simp, by simp⟩
      exact hStep1.trans (hStep2.trans ih)
    have hConn₁ : IsSimpleGraphConn lkVerts lkEdges := by
      obtain ⟨w_base, hw_base⟩ := hConn₀.1
      refine hConnViaHub lkVerts lkEdges (cMap w_base)
        ((hMemV₁ _).mpr (Or.inl ⟨w_base, hw_base, rfl⟩)) ?_
      intro u hu
      rcases (hMemV₁ u).mp hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩
      · exact hLiftPath w w_base (hConn₀.2 w hw w_base hw_base)
      · have hne : s₀.Nonempty := Finset.card_pos.mp (by rw [hCard2₀ s₀ hs₀]; omega)
        obtain ⟨w, hws₀⟩ := hne
        have hw : w ∈ lkVerts₀ := (hMemV₀ w).mpr ⟨s₀, hs₀, hws₀⟩
        have hStep : Relation.ReflTransGen (fun p q => ∃ e₁ ∈ lkEdges, p ∈ e₁ ∧ q ∈ e₁)
            (dMap s₀) (cMap w) :=
          Relation.ReflTransGen.single
            ⟨{cMap w, dMap s₀}, (hEdgesChar _).mpr ⟨s₀, hs₀, w, hws₀, rfl⟩, by simp, by simp⟩
        exact hStep.trans (hLiftPath w w_base (hConn₀.2 w hw w_base hw_base))
    have hDegD : ∀ s₀ ∈ lkEdges₀,
        (lkEdges.filter (fun s => decide (dMap s₀ ∈ s))).length = 2 := by
      intro s₀ hs₀
      rw [hFilterCard lkEdges hNodup₁ (dMap s₀)]
      obtain ⟨w₁, w₂, hw12, hs0Eq⟩ := Finset.card_eq_two.mp (hCard2₀ s₀ hs₀)
      have hw1V : w₁ ∈ lkVerts₀ := (hMemV₀ w₁).mpr ⟨s₀, hs₀, by rw [hs0Eq]; simp⟩
      have hw2V : w₂ ∈ lkVerts₀ := (hMemV₀ w₂).mpr ⟨s₀, hs₀, by rw [hs0Eq]; simp⟩
      have hEdgeNe : ({cMap w₁, dMap s₀} : Finset (Fin N₁)) ≠ {cMap w₂, dMap s₀} := by
        intro hEq
        have hIn : cMap w₁ ∈ ({cMap w₂, dMap s₀} : Finset (Fin N₁)) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with hC | hCD
        · exact hw12 (hInjC hw1V hw2V hC)
        · exact hDisjCD w₁ hw1V s₀ hs₀ hCD
      refine hCardPairFilter lkEdges.toFinset (dMap s₀) {cMap w₁, dMap s₀} {cMap w₂, dMap s₀}
        hEdgeNe (fun e₁ => ?_)
      rw [List.mem_toFinset, hEdgesChar]
      constructor
      · rintro ⟨⟨s₀', hs₀', w', hw', rfl⟩, hIn⟩
        have hw'V : w' ∈ lkVerts₀ := (hMemV₀ w').mpr ⟨s₀', hs₀', hw'⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with hDC | hDD
        · exact absurd hDC.symm (hDisjCD w' hw'V s₀ hs₀)
        · have hsEq : s₀ = s₀' :=
            hInjD (List.mem_toFinset.mpr hs₀) (List.mem_toFinset.mpr hs₀') hDD
          subst s₀'
          rw [hs0Eq, Finset.mem_insert, Finset.mem_singleton] at hw'
          rcases hw' with hw' | hw' <;> subst w'
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨s₀, hs₀, w₁, by rw [hs0Eq]; simp, rfl⟩, by simp⟩
        · exact ⟨⟨s₀, hs₀, w₂, by rw [hs0Eq]; simp, rfl⟩, by simp⟩
    have hDegC : ∀ w ∈ lkVerts₀,
        (lkEdges.filter (fun s => decide (cMap w ∈ s))).length =
        (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length := by
      intro w hw
      rw [hFilterCard lkEdges hNodup₁ (cMap w), hFilterCard lkEdges₀ hNodup₀ w]
      let F₀ := lkEdges₀.toFinset.filter (fun s₀ => w ∈ s₀)
      let φ : Finset (Fin N₀) → Finset (Fin N₁) := fun s₀ => {cMap w, dMap s₀}
      have hImgEq : lkEdges.toFinset.filter (fun s => cMap w ∈ s) = F₀.image φ := by
        ext e₁
        simp only [Finset.mem_filter, List.mem_toFinset, hEdgesChar, Finset.mem_image, F₀, φ]
        constructor
        · rintro ⟨⟨s₀', hs₀', w', hw', rfl⟩, hIn⟩
          have hw'V : w' ∈ lkVerts₀ := (hMemV₀ w').mpr ⟨s₀', hs₀', hw'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
          rcases hIn with hCC | hCD
          · have hww' : w = w' := hInjC hw hw'V hCC
            subst w'
            exact ⟨s₀', ⟨hs₀', hw'⟩, rfl⟩
          · exact absurd hCD (hDisjCD w hw s₀' hs₀')
        · rintro ⟨s₀', ⟨hs₀', hws₀'⟩, rfl⟩
          exact ⟨⟨s₀', hs₀', w, hws₀', rfl⟩, by simp⟩
      have hInjPhi : Set.InjOn φ (F₀ : Set (Finset (Fin N₀))) := by
        intro s₁ hs₁ s₂ hs₂ hEq
        dsimp only [φ] at hEq
        have hs₁_mem : s₁ ∈ lkEdges₀.toFinset := (Finset.mem_filter.mp hs₁).1
        have hs₂_mem : s₂ ∈ lkEdges₀.toFinset := (Finset.mem_filter.mp hs₂).1
        have hIn : dMap s₁ ∈ ({cMap w, dMap s₂} : Finset (Fin N₁)) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with hDC | hDD
        · exact absurd hDC.symm (hDisjCD w hw s₁ (List.mem_toFinset.mp hs₁_mem))
        · exact hInjD hs₁_mem hs₂_mem hDD
      rw [hImgEq, Finset.card_image_of_injOn hInjPhi]
    refine ⟨hConn₁, ?_, ?_⟩
    · intro hB
      obtain ⟨hCard2B, hDegB⟩ := hBdry₀ hB
      refine ⟨?_, ?_⟩
      · let V₀_1 := lkVerts₀.filter (fun w => (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 1)
        have hFiltEq :
            lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              V₀_1.image cMap := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_image, V₀_1]
          constructor
          · rintro ⟨huV, hDeg1⟩
            rcases (hMemV₁ u).mp huV with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩
            · rw [hDegC w hw] at hDeg1
              exact ⟨w, ⟨hw, hDeg1⟩, rfl⟩
            · rw [hDegD s₀ hs₀] at hDeg1; omega
          · rintro ⟨w, ⟨hw, hDeg1⟩, rfl⟩
            exact ⟨(hMemV₁ _).mpr (Or.inl ⟨w, hw, rfl⟩), (hDegC w hw).trans hDeg1⟩
        have hInjSub : Set.InjOn cMap (V₀_1 : Set (Fin N₀)) :=
          hInjC.mono (fun w hw => (Finset.mem_filter.mp hw).1)
        rw [hFiltEq, Finset.card_image_of_injOn hInjSub]
        exact hCard2B
      · intro u hu
        rcases (hMemV₁ u).mp hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩
        · rw [hDegC w hw]; exact hDegB w hw
        · exact Or.inr (hDegD s₀ hs₀)
    · intro hnB u hu
      rcases (hMemV₁ u).mp hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩
      · rw [hDegC w hw]; exact hInt₀ hnB w hw
      · exact hDegD s₀ hs₀
  
  have hRank4Pin : ∀ {β : Type} (rk : β → ℕ) [DecidableEq β] (u₁ u₂ u₃ u₄ : β),
      rk u₁ = 1 → rk u₂ = 2 → rk u₃ = 3 → rk u₄ = 4 →
      ({u₁, u₂, u₃, u₄} : Finset β).card = 4 ∧
      ∀ v ∈ ({u₁, u₂, u₃, u₄} : Finset β),
        (rk v = 1 → v = u₁) ∧ (rk v = 2 → v = u₂) ∧
        (rk v = 3 → v = u₃) ∧ (rk v = 4 → v = u₄) := by
    intro β rk _ u₁ u₂ u₃ u₄ h1 h2 h3 h4
    have h12 : u₁ ≠ u₂ := fun h => by rw [h, h2] at h1; omega
    have h13 : u₁ ≠ u₃ := fun h => by rw [h, h3] at h1; omega
    have h14 : u₁ ≠ u₄ := fun h => by rw [h, h4] at h1; omega
    have h23 : u₂ ≠ u₃ := fun h => by rw [h, h3] at h2; omega
    have h24 : u₂ ≠ u₄ := fun h => by rw [h, h4] at h2; omega
    have h34 : u₃ ≠ u₄ := fun h => by rw [h, h4] at h3; omega
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_insert_of_notMem (by simp [h34]),
          Finset.card_singleton]
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv | hv <;> subst v
      · exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
  have hSub3Of4 : ∀ {β : Type} (u₁ u₂ u₃ u₄ : β) [DecidableEq β] (F : Finset β),
      ({u₁, u₂, u₃, u₄} : Finset β).card = 4 →
      F ⊆ {u₁, u₂, u₃, u₄} → F.card = 3 →
      F = {u₂, u₃, u₄} ∨ F = {u₁, u₃, u₄} ∨ F = {u₁, u₂, u₄} ∨ F = {u₁, u₂, u₃} := by
    intro β u₁ u₂ u₃ u₄ _ F hQ4 hSub hF3
    have hCard3Le : ∀ a b c : β, ({a, b, c} : Finset β).card ≤ 3 := by
      intro a b c
      have h1 := Finset.card_insert_le a ({b, c} : Finset β)
      have h2 := Finset.card_insert_le b ({c} : Finset β)
      have h3 : ({c} : Finset β).card = 1 := Finset.card_singleton c
      omega
    have h12 : u₁ ≠ u₂ := by
      intro h; rw [h] at hQ4
      have hEq : ({u₂, u₂, u₃, u₄} : Finset β) = {u₂, u₃, u₄} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have := hCard3Le u₂ u₃ u₄; rw [hEq] at hQ4; omega
    have h13 : u₁ ≠ u₃ := by
      intro h; rw [← h] at hQ4
      have hEq : ({u₁, u₂, u₁, u₄} : Finset β) = {u₁, u₂, u₄} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have := hCard3Le u₁ u₂ u₄; rw [hEq] at hQ4; omega
    have h14 : u₁ ≠ u₄ := by
      intro h; rw [← h] at hQ4
      have hEq : ({u₁, u₂, u₃, u₁} : Finset β) = {u₁, u₂, u₃} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have := hCard3Le u₁ u₂ u₃; rw [hEq] at hQ4; omega
    have h23 : u₂ ≠ u₃ := by
      intro h; rw [← h] at hQ4
      have hEq : ({u₁, u₂, u₂, u₄} : Finset β) = {u₁, u₂, u₄} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have := hCard3Le u₁ u₂ u₄; rw [hEq] at hQ4; omega
    have h24 : u₂ ≠ u₄ := by
      intro h; rw [← h] at hQ4
      have hEq : ({u₁, u₂, u₃, u₂} : Finset β) = {u₁, u₂, u₃} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have := hCard3Le u₁ u₂ u₃; rw [hEq] at hQ4; omega
    have h34 : u₃ ≠ u₄ := by
      intro h; rw [← h] at hQ4
      have hEq : ({u₁, u₂, u₃, u₃} : Finset β) = {u₁, u₂, u₃} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have := hCard3Le u₁ u₂ u₃; rw [hEq] at hQ4; omega
    have hDiff1 : (({u₁, u₂, u₃, u₄} : Finset β) \ F).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hSub; omega
    obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hDiff1
    have hx_mem : x ∈ ({u₁, u₂, u₃, u₄} : Finset β) \ F := by rw [hxEq]; simp
    rcases Finset.mem_sdiff.mp hx_mem with ⟨hxQ, hxnF⟩
    have hInF : ∀ z ∈ ({u₁, u₂, u₃, u₄} : Finset β), z ≠ x → z ∈ F := by
      intro z hz hzx
      by_contra hznF
      have hzDiff : z ∈ ({u₁, u₂, u₃, u₄} : Finset β) \ F := Finset.mem_sdiff.mpr ⟨hz, hznF⟩
      rw [hxEq, Finset.mem_singleton] at hzDiff
      exact hzx hzDiff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ
    rcases hxQ with hx | hx | hx | hx <;> subst x
    · left; refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz <;> subst z
        · exact hInF _ (by simp) h12.symm
        · exact hInF _ (by simp) h13.symm
        · exact hInF _ (by simp) h14.symm
      · rw [hF3, Finset.card_insert_of_notMem (by simp [h23, h24]),
            Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    · right; left; refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz <;> subst z
        · exact hInF _ (by simp) h12
        · exact hInF _ (by simp) h23.symm
        · exact hInF _ (by simp) h24.symm
      · rw [hF3, Finset.card_insert_of_notMem (by simp [h13, h14]),
            Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    · right; right; left; refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz <;> subst z
        · exact hInF _ (by simp) h13
        · exact hInF _ (by simp) h23
        · exact hInF _ (by simp) h34.symm
      · rw [hF3, Finset.card_insert_of_notMem (by simp [h12, h14]),
            Finset.card_insert_of_notMem (by simp [h24]), Finset.card_singleton]
    · right; right; right; refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz <;> subst z
        · exact hInF _ (by simp) h14
        · exact hInF _ (by simp) h24
        · exact hInF _ (by simp) h34
      · rw [hF3, Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hCompl2Of4 : ∀ {β : Type} (a b c d : β) [DecidableEq β],
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (({a, b, c, d} : Finset β) \ {a, b} = {c, d}) ∧
      (({a, b, c, d} : Finset β) \ {a, c} = {b, d}) ∧
      (({a, b, c, d} : Finset β) \ {a, d} = {b, c}) ∧
      (({a, b, c, d} : Finset β) \ {b, c} = {a, d}) ∧
      (({a, b, c, d} : Finset β) \ {b, d} = {a, c}) ∧
      (({a, b, c, d} : Finset β) \ {c, d} = {a, b}) := by
    intro β a b c d _ hab hac had hbc hbd hcd
    have hOne : ∀ (p q r s : β), p ≠ r → p ≠ s → q ≠ r → q ≠ s →
        ({p, q, r, s} : Finset β) \ {p, q} = {r, s} := by
      intro p q r s hpr hps hqr hqs
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz | hz | hz | hz, hn⟩ <;> subst z
        · exact absurd (Or.inl rfl) hn
        · exact absurd (Or.inr rfl) hn
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (hz | hz) <;> subst z
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => h.elim hpr.symm hqr.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => h.elim hps.symm hqs.symm⟩
    refine ⟨hOne a b c d hac had hbc hbd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show ({a, b, c, d} : Finset β) = {a, c, b, d} by ext z; simp; tauto]
      exact hOne a c b d hab had hbc.symm hcd
    · rw [show ({a, b, c, d} : Finset β) = {a, d, b, c} by ext z; simp; tauto]
      exact hOne a d b c hab hac hbd.symm hcd.symm
    · rw [show ({a, b, c, d} : Finset β) = {b, c, a, d} by ext z; simp; tauto]
      exact hOne b c a d hab.symm hbd hac.symm hcd
    · rw [show ({a, b, c, d} : Finset β) = {b, d, a, c} by ext z; simp; tauto]
      exact hOne b d a c hab.symm hbc had.symm hcd.symm
    · rw [show ({a, b, c, d} : Finset β) = {c, d, a, b} by ext z; simp; tauto]
      exact hOne c d a b hac.symm hbc.symm had.symm hbd.symm
  have hTetFilterCard : ∀ (K : CombMan3),
      (K.tets.map tetFinset).Nodup →
      ∀ S : Finset (Fin K.n),
        (K.tets.filter (fun q => decide (S ⊆ tetFinset q))).length =
          ((K.tets.map tetFinset).toFinset.filter (fun Q => S ⊆ Q)).card := by
    intro K hNodup S
    have hMap : (K.tets.map tetFinset).filter (fun Q => decide (S ⊆ Q)) =
        (K.tets.filter (fun q => decide (S ⊆ tetFinset q))).map tetFinset := by
      rw [List.filter_map]; rfl
    calc (K.tets.filter (fun q => decide (S ⊆ tetFinset q))).length
        = ((K.tets.filter (fun q => decide (S ⊆ tetFinset q))).map tetFinset).length :=
          (List.length_map _).symm
      _ = ((K.tets.map tetFinset).filter (fun Q => decide (S ⊆ Q))).length := by rw [← hMap]
      _ = ((K.tets.map tetFinset).filter (fun Q => decide (S ⊆ Q))).toFinset.card :=
          (List.toFinset_card_of_nodup (hNodup.filter _)).symm
      _ = ((K.tets.map tetFinset).toFinset.filter (fun Q => S ⊆ Q)).card := by
          congr 1; ext Q
          simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  have hLkEdgesNodup : ∀ (K : CombMan3),
      (K.tets.map tetFinset).Nodup →
      ∀ e : Finset (Fin K.n),
        let lk := (K.tets.filter (fun q => decide (e ⊆ tetFinset q))).map (fun q => tetFinset q \ e)
        lk.Nodup ∧
        ∀ s : Finset (Fin K.n), s ∈ lk ↔ ∃ Q ∈ K.tets.map tetFinset, e ⊆ Q ∧ s = Q \ e := by
    intro K hNodup e
    dsimp only
    have hEq : (K.tets.filter (fun q => decide (e ⊆ tetFinset q))).map (fun q => tetFinset q \ e) =
        ((K.tets.map tetFinset).filter (fun Q => decide (e ⊆ Q))).map (fun Q => Q \ e) := by
      rw [List.filter_map, List.map_map]; rfl
    rw [hEq]
    refine ⟨?_, ?_⟩
    · refine (List.nodup_map_iff_inj_on (hNodup.filter _)).mpr ?_
      intro Q₁ hQ₁ Q₂ hQ₂ hDiffEq
      have he₁ : e ⊆ Q₁ := of_decide_eq_true (List.mem_filter.mp hQ₁).2
      have he₂ : e ⊆ Q₂ := of_decide_eq_true (List.mem_filter.mp hQ₂).2
      calc Q₁ = (Q₁ \ e) ∪ e := (Finset.sdiff_union_of_subset he₁).symm
        _ = (Q₂ \ e) ∪ e := by rw [hDiffEq]
        _ = Q₂ := Finset.sdiff_union_of_subset he₂
    · intro s
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨Q, ⟨hQ, heQ⟩, hEqS⟩; exact ⟨Q, hQ, heQ, hEqS.symm⟩
      · rintro ⟨Q, hQ, heQ, rfl⟩; exact ⟨Q, ⟨hQ, heQ⟩, rfl⟩

  
  have hPosetMain : ∀ (M : Set R3) (K₀ K₁ : CombMan3)
      (Φ : Fin K₁.n → Finset (Fin K₀.n))
      (mkV : Finset (Fin K₀.n) → Fin K₁.n)
      (ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
      IsValidCombMan3 M K₀ →
      (∀ t ∈ K₀.tets, (tetFinset t).card = 4) →
      Function.Injective Φ →
      (∀ u : Fin K₁.n, K₀.isSimplexOf (Φ u)) →
      (∀ s : Finset (Fin K₀.n), K₀.isSimplexOf s → Φ (mkV s) = s) →
      (K₁.tets.map tetFinset).Nodup →
      (∀ Q : Finset (Fin K₁.n),
        Q ∈ K₁.tets.map tetFinset ↔
          ∃ u₁ u₂ u₃ u₄ : Fin K₁.n,
            Q = {u₁, u₂, u₃, u₄} ∧
            (Φ u₁).card = 1 ∧ (Φ u₂).card = 2 ∧ (Φ u₃).card = 3 ∧ (Φ u₄).card = 4 ∧
            Φ u₁ ⊆ Φ u₂ ∧ Φ u₂ ⊆ Φ u₃ ∧
            ∃ t ∈ K₀.tets, Φ u₄ = tetFinset t ∧ Φ u₃ ⊆ tetFinset t) →
      (∀ w : Fin K₁.n → ℝ, ∀ i : Fin K₀.n,
        ι_sd w i = ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (Φ u) i) →
      (∀ F : Finset (Fin K₁.n), F.card = 3 → K₁.isSimplexOf F →
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 1 ∨
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 2) ∧
      (∀ w ∈ K₁.carrier, ι_sd w ∈ K₀.bdryCarrier ↔ w ∈ K₁.bdryCarrier) ∧
      (∀ E : Finset (Fin K₁.n), E.card = 2 → K₁.isSimplexOf E →
        let lkEdges := (K₁.tets.filter (fun q => decide (E ⊆ tetFinset q))).map (fun q => tetFinset q \ E)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) := by
    intro M K₀ K₁ Φ mkV ι_sd hValid₀ hCard4_0 hInjΦ hSimpΦ hMkV hNodup1 hTetFlag hIota
    have hNodup0 : (K₀.tets.map tetFinset).Nodup := hValid₀.2.1
    have hFaceDeg0 := hValid₀.2.2.2.2.2.1
    have hEdgeLk0 := hValid₀.2.2.2.2.2.2.1
    let T₀ := (K₀.tets.map tetFinset).toFinset
    let T₁ := (K₁.tets.map tetFinset).toFinset
    let rk : Fin K₁.n → ℕ := fun u => (Φ u).card
    have hFlagDistinct : ∀ (u₁ u₂ u₃ u₄ : Fin K₁.n),
        (Φ u₁).card = 1 → (Φ u₂).card = 2 → (Φ u₃).card = 3 → (Φ u₄).card = 4 →
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄ ∧ u₃ ≠ u₄ := by
      intro u₁ u₂ u₃ u₄ h1 h2 h3 h4
      refine ⟨fun h => by rw [h, h2] at h1; omega,
              fun h => by rw [h, h3] at h1; omega,
              fun h => by rw [h, h4] at h1; omega,
              fun h => by rw [h, h3] at h2; omega,
              fun h => by rw [h, h4] at h2; omega,
              fun h => by rw [h, h4] at h3; omega⟩

    
    have hCount123 : ∀ u₁ u₂ u₃ : Fin K₁.n,
        (Φ u₁).card = 1 → (Φ u₂).card = 2 → (Φ u₃).card = 3 →
        Φ u₁ ⊆ Φ u₂ → Φ u₂ ⊆ Φ u₃ →
        (K₁.tets.filter (fun q => decide (({u₁, u₂, u₃} : Finset (Fin K₁.n)) ⊆ tetFinset q))).length =
          (K₀.tets.filter (fun t => decide (Φ u₃ ⊆ tetFinset t))).length := by
      intro u₁ u₂ u₃ hc1 hc2 hc3 h12 h23
      rw [hTetFilterCard K₁ hNodup1 _, hTetFilterCard K₀ hNodup0 _]
      let ψ : Finset (Fin K₀.n) → Finset (Fin K₁.n) := fun S₄ => {u₁, u₂, u₃, mkV S₄}
      have hImgEq : T₁.filter (fun Q => ({u₁, u₂, u₃} : Finset (Fin K₁.n)) ⊆ Q) =
          (T₀.filter (fun S₄ => Φ u₃ ⊆ S₄)).image ψ := by
        ext Q
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, T₁, T₀, ψ]
        constructor
        · rintro ⟨hQ, hSub⟩
          obtain ⟨v₁, v₂, v₃, v₄, rfl, hv1, hv2, hv3, hv4, _, _, t, ht, hv4t, hv3t⟩ :=
            (hTetFlag _).mp hQ
          have hPin := (hRank4Pin rk v₁ v₂ v₃ v₄ hv1 hv2 hv3 hv4).2
          have hu1 : u₁ = v₁ := (hPin u₁ (hSub (by simp))).1 hc1
          have hu2 : u₂ = v₂ := (hPin u₂ (hSub (by simp))).2.1 hc2
          have hu3 : u₃ = v₃ := (hPin u₃ (hSub (by simp))).2.2.1 hc3
          subst hu1; subst hu2; subst hu3
          have hSimp4 : K₀.isSimplexOf (tetFinset t) :=
            ⟨Finset.card_pos.mp (by rw [hCard4_0 t ht]; omega), t, ht, Finset.Subset.rfl⟩
          have hMk4 : mkV (tetFinset t) = v₄ :=
            hInjΦ ((hMkV _ hSimp4).trans hv4t.symm)
          exact ⟨tetFinset t, ⟨List.mem_map_of_mem ht, hv3t⟩, by rw [hMk4]⟩
        · rintro ⟨S₄, ⟨hS₄, hu3S₄⟩, rfl⟩
          rcases List.mem_map.mp hS₄ with ⟨t, ht, rfl⟩
          have hSimp4 : K₀.isSimplexOf (tetFinset t) :=
            ⟨Finset.card_pos.mp (by rw [hCard4_0 t ht]; omega), t, ht, Finset.Subset.rfl⟩
          have hΦmk : Φ (mkV (tetFinset t)) = tetFinset t := hMkV _ hSimp4
          refine ⟨(hTetFlag _).mpr ⟨u₁, u₂, u₃, mkV (tetFinset t), rfl,
            hc1, hc2, hc3, by rw [hΦmk, hCard4_0 t ht], h12, h23, t, ht, hΦmk, hu3S₄⟩, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hInjPsi : Set.InjOn ψ ↑(T₀.filter (fun S₄ => Φ u₃ ⊆ S₄)) := by
        intro S₄ hS₄ S₄' hS₄' hEq
        have hS4_mem : S₄ ∈ K₀.tets.map tetFinset :=
          List.mem_toFinset.mp (Finset.mem_filter.mp hS₄).1
        have hS4'_mem : S₄' ∈ K₀.tets.map tetFinset :=
          List.mem_toFinset.mp (Finset.mem_filter.mp hS₄').1
        rcases List.mem_map.mp hS4_mem with ⟨t, ht, rfl⟩
        rcases List.mem_map.mp hS4'_mem with ⟨t', ht', rfl⟩
        have hSimp : K₀.isSimplexOf (tetFinset t) :=
          ⟨Finset.card_pos.mp (by rw [hCard4_0 t ht]; omega), t, ht, Finset.Subset.rfl⟩
        have hSimp' : K₀.isSimplexOf (tetFinset t') :=
          ⟨Finset.card_pos.mp (by rw [hCard4_0 t' ht']; omega), t', ht', Finset.Subset.rfl⟩
        have hΦ4 : (Φ (mkV (tetFinset t))).card = 4 := by rw [hMkV _ hSimp, hCard4_0 t ht]
        have hΦ4' : (Φ (mkV (tetFinset t'))).card = 4 := by rw [hMkV _ hSimp', hCard4_0 t' ht']
        have hPin := (hRank4Pin rk u₁ u₂ u₃ (mkV (tetFinset t')) hc1 hc2 hc3 hΦ4').2
        have hIn : mkV (tetFinset t) ∈ ({u₁, u₂, u₃, mkV (tetFinset t')} : Finset (Fin K₁.n)) := by
          change mkV (tetFinset t) ∈ ψ (tetFinset t')
          rw [← hEq]; simp [ψ]
        have hMkEq : mkV (tetFinset t) = mkV (tetFinset t') := (hPin _ hIn).2.2.2 hΦ4
        calc tetFinset t = Φ (mkV (tetFinset t)) := (hMkV _ hSimp).symm
          _ = Φ (mkV (tetFinset t')) := by rw [hMkEq]
          _ = tetFinset t' := hMkV _ hSimp'
      rw [hImgEq, Finset.card_image_of_injOn hInjPsi]

    
    have hFaceDegAll : ∀ F : Finset (Fin K₁.n), F.card = 3 → K₁.isSimplexOf F →
        ((∃ u₁ u₂ u₃ : Fin K₁.n,
            F = {u₁, u₂, u₃} ∧ (Φ u₁).card = 1 ∧ (Φ u₂).card = 2 ∧ (Φ u₃).card = 3 ∧
            Φ u₁ ⊆ Φ u₂ ∧ Φ u₂ ⊆ Φ u₃ ∧
            (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length =
              (K₀.tets.filter (fun t => decide (Φ u₃ ⊆ tetFinset t))).length) ∨
         (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 2) := by
      intro F hF3 ⟨_, q₀, hq₀, hF_sub⟩
      obtain ⟨u1_0, u2_0, u3_0, u4_0, hQ₀, hc1, hc2, hc3, hc4, h12, h23, t₀, ht₀, h4t₀, h3t₀⟩ :=
        (hTetFlag (tetFinset q₀)).mp (List.mem_map_of_mem hq₀)
      rw [hQ₀] at hF_sub
      have hQ4 := (hRank4Pin rk u1_0 u2_0 u3_0 u4_0 hc1 hc2 hc3 hc4).1
      rcases hSub3Of4 u1_0 u2_0 u3_0 u4_0 F hQ4 hF_sub hF3 with rfl | rfl | rfl | rfl
      · 
        right
        rw [hTetFilterCard K₁ hNodup1 _]
        obtain ⟨v₀, v₁, hv01, hvEq⟩ := Finset.card_eq_two.mp hc2
        have hDiff : Φ u2_0 \ (∅ : Finset (Fin K₀.n)) = {v₀, v₁} := by simp [hvEq]
        obtain ⟨hNeSet, hC0, _, hSub0, hC1, _, hSub1, hMidIff⟩ :=
          hMidSubsets (Finset.empty_subset (Φ u2_0)) hDiff hv01
        simp only [Finset.card_empty, zero_add] at hC0 hC1 hMidIff
        have hSimp0 : K₀.isSimplexOf ({v₀} : Finset (Fin K₀.n)) :=
          ⟨Finset.singleton_nonempty v₀, t₀, ht₀, hSub0.trans (h23.trans h3t₀)⟩
        have hSimp1 : K₀.isSimplexOf ({v₁} : Finset (Fin K₀.n)) :=
          ⟨Finset.singleton_nonempty v₁, t₀, ht₀, hSub1.trans (h23.trans h3t₀)⟩
        let a₀ := mkV {v₀}
        let a₁ := mkV {v₁}
        have hΦa0 : Φ a₀ = {v₀} := hMkV _ hSimp0
        have hΦa1 : Φ a₁ = {v₁} := hMkV _ hSimp1
        let Q_a : Finset (Fin K₁.n) := {a₀, u2_0, u3_0, u4_0}
        let Q_b : Finset (Fin K₁.n) := {a₁, u2_0, u3_0, u4_0}
        have hQa_ne_Qb : Q_a ≠ Q_b := by
          intro hEq
          have hPin := (hRank4Pin rk a₁ u2_0 u3_0 u4_0 (by dsimp only [rk]; rw [hΦa1]; simp) hc2 hc3 hc4).2
          have ha0_eq : a₀ = a₁ := (hPin a₀ (by change a₀ ∈ Q_b; rw [← hEq]; simp [Q_a])).1
            (by dsimp only [rk]; rw [hΦa0]; simp)
          exact hv01 (Finset.singleton_inj.mp (by rw [← hΦa0, ← hΦa1, ha0_eq]))
        have hFiltEq : T₁.filter (fun Q => ({u2_0, u3_0, u4_0} : Finset (Fin K₁.n)) ⊆ Q) =
            {Q_a, Q_b} := by
          ext Q
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, T₁]
          constructor
          · rintro ⟨hQ, hSub⟩
            obtain ⟨v₁', v₂', v₃', v₄', rfl, hv1', hv2', hv3', hv4', hv12', _, _, _, _, _⟩ :=
              (hTetFlag _).mp hQ
            have hPin := (hRank4Pin rk v₁' v₂' v₃' v₄' hv1' hv2' hv3' hv4').2
            have hv2_eq : u2_0 = v₂' := (hPin u2_0 (hSub (by simp))).2.1 hc2
            have hv3_eq : u3_0 = v₃' := (hPin u3_0 (hSub (by simp))).2.2.1 hc3
            have hv4_eq : u4_0 = v₄' := (hPin u4_0 (hSub (by simp))).2.2.2 hc4
            subst hv2_eq; subst hv3_eq; subst hv4_eq
            rcases (hMidIff (Φ v₁')).mp ⟨hv1', Finset.empty_subset _, hv12'⟩ with hS0 | hS1
            · left; have : v₁' = a₀ := hInjΦ (by simpa using hS0.trans hΦa0.symm); subst this; rfl
            · right; have : v₁' = a₁ := hInjΦ (by simpa using hS1.trans hΦa1.symm); subst this; rfl
          · rintro (rfl | rfl)
            · exact ⟨(hTetFlag _).mpr ⟨a₀, u2_0, u3_0, u4_0, rfl,
                by rw [hΦa0]; simp, hc2, hc3, hc4, by rw [hΦa0]; exact hSub0, h23, t₀, ht₀, h4t₀, h3t₀⟩,
                by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Q_a] at hz ⊢; tauto⟩
            · exact ⟨(hTetFlag _).mpr ⟨a₁, u2_0, u3_0, u4_0, rfl,
                by rw [hΦa1]; simp, hc2, hc3, hc4, by rw [hΦa1]; exact hSub1, h23, t₀, ht₀, h4t₀, h3t₀⟩,
                by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Q_b] at hz ⊢; tauto⟩
        rw [hFiltEq, Finset.card_pair hQa_ne_Qb]
      · 
        right
        rw [hTetFilterCard K₁ hNodup1 _]
        have hCardDiff : (Φ u3_0 \ Φ u1_0).card = 2 := by
          have := Finset.card_sdiff_add_card_eq_card (h12.trans h23); omega
        obtain ⟨w₀, w₁, hw01, hwEq⟩ := Finset.card_eq_two.mp hCardDiff
        obtain ⟨hNeSet, hC0, hSubA0, hSubB0, hC1, hSubA1, hSubB1, hMidIff⟩ :=
          hMidSubsets (h12.trans h23) hwEq hw01
        rw [hc1] at hC0 hC1
        have hSimp0 : K₀.isSimplexOf (insert w₀ (Φ u1_0)) :=
          ⟨Finset.insert_nonempty _ _, t₀, ht₀, hSubB0.trans h3t₀⟩
        have hSimp1 : K₀.isSimplexOf (insert w₁ (Φ u1_0)) :=
          ⟨Finset.insert_nonempty _ _, t₀, ht₀, hSubB1.trans h3t₀⟩
        let b₀ := mkV (insert w₀ (Φ u1_0))
        let b₁ := mkV (insert w₁ (Φ u1_0))
        have hΦb0 : Φ b₀ = insert w₀ (Φ u1_0) := hMkV _ hSimp0
        have hΦb1 : Φ b₁ = insert w₁ (Φ u1_0) := hMkV _ hSimp1
        let Q_a : Finset (Fin K₁.n) := {u1_0, b₀, u3_0, u4_0}
        let Q_b : Finset (Fin K₁.n) := {u1_0, b₁, u3_0, u4_0}
        have hQa_ne_Qb : Q_a ≠ Q_b := by
          intro hEq
          have hPin := (hRank4Pin rk u1_0 b₁ u3_0 u4_0 hc1 (by dsimp only [rk]; rw [hΦb1]; exact hC1) hc3 hc4).2
          have hb0_eq : b₀ = b₁ := (hPin b₀ (by change b₀ ∈ Q_b; rw [← hEq]; simp [Q_a])).2.1
            (by dsimp only [rk]; rw [hΦb0]; exact hC0)
          exact hNeSet (by rw [← hΦb0, ← hΦb1, hb0_eq])
        have hFiltEq : T₁.filter (fun Q => ({u1_0, u3_0, u4_0} : Finset (Fin K₁.n)) ⊆ Q) =
            {Q_a, Q_b} := by
          ext Q
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, T₁]
          constructor
          · rintro ⟨hQ, hSub⟩
            obtain ⟨v₁', v₂', v₃', v₄', rfl, hv1', hv2', hv3', hv4', hv12', hv23', _, _, _, _⟩ :=
              (hTetFlag _).mp hQ
            have hPin := (hRank4Pin rk v₁' v₂' v₃' v₄' hv1' hv2' hv3' hv4').2
            have hv1_eq : u1_0 = v₁' := (hPin u1_0 (hSub (by simp))).1 hc1
            have hv3_eq : u3_0 = v₃' := (hPin u3_0 (hSub (by simp))).2.2.1 hc3
            have hv4_eq : u4_0 = v₄' := (hPin u4_0 (hSub (by simp))).2.2.2 hc4
            subst hv1_eq; subst hv3_eq; subst hv4_eq
            rcases (hMidIff (Φ v₂')).mp ⟨by rw [hc1]; exact hv2', hv12', hv23'⟩ with hS0 | hS1
            · left; have : v₂' = b₀ := hInjΦ (hS0.trans hΦb0.symm); subst this; rfl
            · right; have : v₂' = b₁ := hInjΦ (hS1.trans hΦb1.symm); subst this; rfl
          · rintro (rfl | rfl)
            · exact ⟨(hTetFlag _).mpr ⟨u1_0, b₀, u3_0, u4_0, rfl,
                hc1, by rw [hΦb0]; exact hC0, hc3, hc4,
                by rw [hΦb0]; exact hSubA0, by rw [hΦb0]; exact hSubB0, t₀, ht₀, h4t₀, h3t₀⟩,
                by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Q_a] at hz ⊢; tauto⟩
            · exact ⟨(hTetFlag _).mpr ⟨u1_0, b₁, u3_0, u4_0, rfl,
                hc1, by rw [hΦb1]; exact hC1, hc3, hc4,
                by rw [hΦb1]; exact hSubA1, by rw [hΦb1]; exact hSubB1, t₀, ht₀, h4t₀, h3t₀⟩,
                by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Q_b] at hz ⊢; tauto⟩
        rw [hFiltEq, Finset.card_pair hQa_ne_Qb]
      · 
        right
        rw [hTetFilterCard K₁ hNodup1 _]
        have h24 : Φ u2_0 ⊆ Φ u4_0 := h23.trans (h4t₀ ▸ h3t₀)
        have hCardDiff : (Φ u4_0 \ Φ u2_0).card = 2 := by
          have := Finset.card_sdiff_add_card_eq_card h24; omega
        obtain ⟨w₀, w₁, hw01, hwEq⟩ := Finset.card_eq_two.mp hCardDiff
        obtain ⟨hNeSet, hC0, hSubA0, hSubB0, hC1, hSubA1, hSubB1, hMidIff⟩ :=
          hMidSubsets h24 hwEq hw01
        rw [hc2] at hC0 hC1
        have hSimp0 : K₀.isSimplexOf (insert w₀ (Φ u2_0)) :=
          ⟨Finset.insert_nonempty _ _, t₀, ht₀, h4t₀ ▸ hSubB0⟩
        have hSimp1 : K₀.isSimplexOf (insert w₁ (Φ u2_0)) :=
          ⟨Finset.insert_nonempty _ _, t₀, ht₀, h4t₀ ▸ hSubB1⟩
        let c₀ := mkV (insert w₀ (Φ u2_0))
        let c₁ := mkV (insert w₁ (Φ u2_0))
        have hΦc0 : Φ c₀ = insert w₀ (Φ u2_0) := hMkV _ hSimp0
        have hΦc1 : Φ c₁ = insert w₁ (Φ u2_0) := hMkV _ hSimp1
        let Q_a : Finset (Fin K₁.n) := {u1_0, u2_0, c₀, u4_0}
        let Q_b : Finset (Fin K₁.n) := {u1_0, u2_0, c₁, u4_0}
        have hQa_ne_Qb : Q_a ≠ Q_b := by
          intro hEq
          have hPin := (hRank4Pin rk u1_0 u2_0 c₁ u4_0 hc1 hc2 (by dsimp only [rk]; rw [hΦc1]; exact hC1) hc4).2
          have hc0_eq : c₀ = c₁ := (hPin c₀ (by change c₀ ∈ Q_b; rw [← hEq]; simp [Q_a])).2.2.1
            (by dsimp only [rk]; rw [hΦc0]; exact hC0)
          exact hNeSet (by rw [← hΦc0, ← hΦc1, hc0_eq])
        have hFiltEq : T₁.filter (fun Q => ({u1_0, u2_0, u4_0} : Finset (Fin K₁.n)) ⊆ Q) =
            {Q_a, Q_b} := by
          ext Q
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, T₁]
          constructor
          · rintro ⟨hQ, hSub⟩
            obtain ⟨v₁', v₂', v₃', v₄', rfl, hv1', hv2', hv3', hv4', _, hv23', t', _, hv4t', hv3t'⟩ :=
              (hTetFlag _).mp hQ
            have hPin := (hRank4Pin rk v₁' v₂' v₃' v₄' hv1' hv2' hv3' hv4').2
            have hv1_eq : u1_0 = v₁' := (hPin u1_0 (hSub (by simp))).1 hc1
            have hv2_eq : u2_0 = v₂' := (hPin u2_0 (hSub (by simp))).2.1 hc2
            have hv4_eq : u4_0 = v₄' := (hPin u4_0 (hSub (by simp))).2.2.2 hc4
            subst hv1_eq; subst hv2_eq; subst hv4_eq
            have hv34' : Φ v₃' ⊆ Φ u4_0 := hv4t' ▸ hv3t'
            rcases (hMidIff (Φ v₃')).mp ⟨by rw [hc2]; exact hv3', hv23', hv34'⟩ with hS0 | hS1
            · left; have : v₃' = c₀ := hInjΦ (hS0.trans hΦc0.symm); subst this; rfl
            · right; have : v₃' = c₁ := hInjΦ (hS1.trans hΦc1.symm); subst this; rfl
          · rintro (rfl | rfl)
            · exact ⟨(hTetFlag _).mpr ⟨u1_0, u2_0, c₀, u4_0, rfl,
                hc1, hc2, by rw [hΦc0]; exact hC0, hc4,
                h12, by rw [hΦc0]; exact hSubA0, t₀, ht₀, h4t₀, by rw [hΦc0, ← h4t₀]; exact hSubB0⟩,
                by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Q_a] at hz ⊢; tauto⟩
            · exact ⟨(hTetFlag _).mpr ⟨u1_0, u2_0, c₁, u4_0, rfl,
                hc1, hc2, by rw [hΦc1]; exact hC1, hc4,
                h12, by rw [hΦc1]; exact hSubA1, t₀, ht₀, h4t₀, by rw [hΦc1, ← h4t₀]; exact hSubB1⟩,
                by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Q_b] at hz ⊢; tauto⟩
        rw [hFiltEq, Finset.card_pair hQa_ne_Qb]
      · 
        exact Or.inl ⟨u1_0, u2_0, u3_0, rfl, hc1, hc2, hc3, h12, h23,
          hCount123 u1_0 u2_0 u3_0 hc1 hc2 hc3 h12 h23⟩

    
    have hConj1 : ∀ F : Finset (Fin K₁.n), F.card = 3 → K₁.isSimplexOf F →
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 1 ∨
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 2 := by
      intro F hF3 hSimpF
      rcases hFaceDegAll F hF3 hSimpF with ⟨u₁, u₂, u₃, rfl, _, _, hc3, _, _, hEqLen⟩ | hLen2
      · rw [hEqLen]
        exact hFaceDeg0 (Φ u₃) hc3 (hSimpΦ u₃)
      · exact Or.inr hLen2

    
    have hBdryFace : ∀ F : Finset (Fin K₁.n),
        K₁.isBdryFace F ↔
          ∃ u₁ u₂ u₃ : Fin K₁.n,
            F = {u₁, u₂, u₃} ∧ (Φ u₁).card = 1 ∧ (Φ u₂).card = 2 ∧ (Φ u₃).card = 3 ∧
            Φ u₁ ⊆ Φ u₂ ∧ Φ u₂ ⊆ Φ u₃ ∧ K₀.isBdryFace (Φ u₃) := by
      intro F
      constructor
      · rintro ⟨hF3, hLen1⟩
        have hSimpF : K₁.isSimplexOf F := by
          refine ⟨Finset.card_pos.mp (by omega), ?_⟩
          cases hL : K₁.tets.filter (fun q => decide (F ⊆ tetFinset q)) with
          | nil => rw [hL] at hLen1; simp at hLen1
          | cons q rest =>
            have hq : q ∈ K₁.tets.filter (fun q => decide (F ⊆ tetFinset q)) := by
              rw [hL]; exact List.mem_cons_self
            exact ⟨q, (List.mem_filter.mp hq).1, of_decide_eq_true (List.mem_filter.mp hq).2⟩
        rcases hFaceDegAll F hF3 hSimpF with ⟨u₁, u₂, u₃, hFEq, hc1, hc2, hc3, h12, h23, hEqLen⟩ | hLen2
        · exact ⟨u₁, u₂, u₃, hFEq, hc1, hc2, hc3, h12, h23, hc3, hEqLen.symm.trans hLen1⟩
        · rw [hLen2] at hLen1; omega
      · rintro ⟨u₁, u₂, u₃, rfl, hc1, hc2, hc3, h12, h23, hBdry0⟩
        have h12_ne : u₁ ≠ u₂ := fun h => by rw [h, hc2] at hc1; omega
        have h13_ne : u₁ ≠ u₃ := fun h => by rw [h, hc3] at hc1; omega
        have h23_ne : u₂ ≠ u₃ := fun h => by rw [h, hc3] at hc2; omega
        have hCard3 : ({u₁, u₂, u₃} : Finset (Fin K₁.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne]),
              Finset.card_insert_of_notMem (by simp [h23_ne]),
              Finset.card_singleton]
        exact ⟨hCard3, (hCount123 u₁ u₂ u₃ hc1 hc2 hc3 h12 h23).trans hBdry0.2⟩

    
    have hBaryProps : ∀ u : Fin K₁.n,
        (∀ i : Fin K₀.n, 0 ≤ simpBarycenter K₀.n (Φ u) i) ∧
        (∑ i : Fin K₀.n, simpBarycenter K₀.n (Φ u) i = 1) := by
      intro u
      have hc_pos : 0 < (Φ u).card := Finset.card_pos.mpr (hSimpΦ u).1
      have hcr_pos : (0 : ℝ) < ((Φ u).card : ℝ) := Nat.cast_pos.mpr hc_pos
      refine ⟨fun i => ?_, ?_⟩
      · simp only [simpBarycenter]
        split_ifs
        · exact div_nonneg zero_le_one (le_of_lt hcr_pos)
        · exact le_rfl
      · simp only [simpBarycenter]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcr_pos)]
    have hConj2 : ∀ w ∈ K₁.carrier, ι_sd w ∈ K₀.bdryCarrier ↔ w ∈ K₁.bdryCarrier := by
      rintro w ⟨q₀, hq₀, hw_nonneg, hw_sum, hw_supp⟩
      have hIota_nonneg : ∀ i : Fin K₀.n, 0 ≤ ι_sd w i := by
        intro i
        rw [hIota]
        exact Finset.sum_nonneg (fun u _ => mul_nonneg (hw_nonneg u) ((hBaryProps u).1 i))
      have hIota_sum : ∑ i : Fin K₀.n, ι_sd w i = 1 := by
        calc ∑ i : Fin K₀.n, ι_sd w i
            = ∑ i : Fin K₀.n, ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (Φ u) i := by
              refine Finset.sum_congr rfl (fun i _ => hIota w i)
          _ = ∑ u : Fin K₁.n, ∑ i : Fin K₀.n, w u * simpBarycenter K₀.n (Φ u) i := Finset.sum_comm
          _ = ∑ u : Fin K₁.n, w u * (∑ i : Fin K₀.n, simpBarycenter K₀.n (Φ u) i) := by
              refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
          _ = ∑ u : Fin K₁.n, w u := by
              refine Finset.sum_congr rfl (fun u _ => by rw [(hBaryProps u).2, mul_one])
          _ = 1 := hw_sum
      have hPosSupp : ∀ u : Fin K₁.n, w u ≠ 0 → ∀ i ∈ Φ u, 0 < ι_sd w i := by
        intro u hwu i hi
        have hwu_pos : 0 < w u := lt_of_le_of_ne (hw_nonneg u) (Ne.symm hwu)
        have hcr_pos : (0 : ℝ) < ((Φ u).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (hSimpΦ u).1)
        have hb_pos : 0 < simpBarycenter K₀.n (Φ u) i := by
          simp only [simpBarycenter, hi, ↓reduceIte]
          exact div_pos one_pos hcr_pos
        have hterm_pos : 0 < w u * simpBarycenter K₀.n (Φ u) i := mul_pos hwu_pos hb_pos
        have hle : w u * simpBarycenter K₀.n (Φ u) i ≤ ι_sd w i := by
          rw [hIota]
          exact Finset.single_le_sum
            (fun v _ => mul_nonneg (hw_nonneg v) ((hBaryProps v).1 i)) (Finset.mem_univ u)
        exact lt_of_lt_of_le hterm_pos hle
      constructor
      · 
        rintro ⟨f, hBdry_f, _, _, hz_supp⟩
        have hSimp_f : K₀.isSimplexOf f := by
          refine ⟨Finset.card_pos.mp (by rw [hBdry_f.1]; omega), ?_⟩
          cases hL : K₀.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
          | nil => have h1 := hBdry_f.2; rw [hL] at h1; simp at h1
          | cons t_f rest =>
            have ht_f : t_f ∈ K₀.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
              rw [hL]; exact List.mem_cons_self
            exact ⟨t_f, (List.mem_filter.mp ht_f).1, of_decide_eq_true (List.mem_filter.mp ht_f).2⟩
        have hSub_f : ∀ u : Fin K₁.n, w u ≠ 0 → Φ u ⊆ f := by
          intro u hwu i hi
          by_contra hif
          exact (ne_of_gt (hPosSupp u hwu i hi)) (hz_supp i hif)
        obtain ⟨u1_0, u2_0, u3_0, u4_0, hQ₀, hc1, hc2, hc3, hc4, h12, h23, _, _, _, _⟩ :=
          (hTetFlag (tetFinset q₀)).mp (List.mem_map_of_mem hq₀)
        have hwu4 : w u4_0 = 0 := by
          by_contra hne
          have hle := Finset.card_le_card (hSub_f u4_0 hne)
          rw [hc4, hBdry_f.1] at hle; omega
        by_cases hwu3 : w u3_0 = 0
        · by_cases hwu2 : w u2_0 = 0
          · 
            have hwu1 : w u1_0 ≠ 0 := by
              intro hwu1_0
              have hAll0 : ∀ u : Fin K₁.n, w u = 0 := by
                intro u
                by_cases huQ : u ∈ tetFinset q₀
                · rw [hQ₀] at huQ
                  simp only [Finset.mem_insert, Finset.mem_singleton] at huQ
                  rcases huQ with hu | hu | hu | hu <;> subst u
                  · exact hwu1_0
                  · exact hwu2
                  · exact hwu3
                  · exact hwu4
                · exact hw_supp u huQ
              have hSum0 : ∑ u : Fin K₁.n, w u = 0 :=
                Finset.sum_eq_zero (fun u _ => hAll0 u)
              linarith
            have h1f : Φ u1_0 ⊆ f := hSub_f u1_0 hwu1
            have hDiffPos : 0 < (f \ Φ u1_0).card := by
              have := Finset.card_sdiff_add_card_eq_card h1f
              rw [hc1, hBdry_f.1] at this; omega
            obtain ⟨v_mid, hv_mid⟩ := Finset.card_pos.mp hDiffPos
            rcases Finset.mem_sdiff.mp hv_mid with ⟨hvm_f, hvm_n1⟩
            let s₂' : Finset (Fin K₀.n) := insert v_mid (Φ u1_0)
            have hs2'_card : s₂'.card = 2 := by
              rw [Finset.card_insert_of_notMem hvm_n1, hc1]
            have hs2'_sub_f : s₂' ⊆ f := Finset.insert_subset hvm_f h1f
            have hSimp_s2' : K₀.isSimplexOf s₂' := by
              obtain ⟨_, t_f, ht_f, hf_tf⟩ := hSimp_f
              exact ⟨Finset.insert_nonempty _ _, t_f, ht_f, hs2'_sub_f.trans hf_tf⟩
            let u₂' := mkV s₂'
            let u_f := mkV f
            have hΦ2' : Φ u₂' = s₂' := hMkV _ hSimp_s2'
            have hΦf : Φ u_f = f := hMkV _ hSimp_f
            refine ⟨{u1_0, u₂', u_f},
              (hBdryFace _).mpr ⟨u1_0, u₂', u_f, rfl, hc1, by rw [hΦ2']; exact hs2'_card,
                by rw [hΦf]; exact hBdry_f.1,
                by rw [hΦ2']; exact Finset.subset_insert _ _,
                by rw [hΦ2', hΦf]; exact hs2'_sub_f,
                by rw [hΦf]; exact hBdry_f⟩,
              hw_nonneg, hw_sum, ?_⟩
            intro u huNot
            by_cases huQ : u ∈ tetFinset q₀
            · rw [hQ₀] at huQ
              simp only [Finset.mem_insert, Finset.mem_singleton] at huQ
              rcases huQ with hu | hu | hu | hu <;> subst u
              · exact absurd (by simp) huNot
              · exact hwu2
              · exact hwu3
              · exact hwu4
            · exact hw_supp u huQ
          · 
            have h2f : Φ u2_0 ⊆ f := hSub_f u2_0 hwu2
            let u_f := mkV f
            have hΦf : Φ u_f = f := hMkV _ hSimp_f
            refine ⟨{u1_0, u2_0, u_f},
              (hBdryFace _).mpr ⟨u1_0, u2_0, u_f, rfl, hc1, hc2,
                by rw [hΦf]; exact hBdry_f.1, h12,
                by rw [hΦf]; exact h2f, by rw [hΦf]; exact hBdry_f⟩,
              hw_nonneg, hw_sum, ?_⟩
            intro u huNot
            by_cases huQ : u ∈ tetFinset q₀
            · rw [hQ₀] at huQ
              simp only [Finset.mem_insert, Finset.mem_singleton] at huQ
              rcases huQ with hu | hu | hu | hu <;> subst u
              · exact absurd (by simp) huNot
              · exact absurd (by simp) huNot
              · exact hwu3
              · exact hwu4
            · exact hw_supp u huQ
        · 
          have h3f_eq : Φ u3_0 = f :=
            Finset.eq_of_subset_of_card_le (hSub_f u3_0 hwu3) (by rw [hc3, hBdry_f.1])
          refine ⟨{u1_0, u2_0, u3_0},
            (hBdryFace _).mpr ⟨u1_0, u2_0, u3_0, rfl, hc1, hc2, hc3, h12, h23, h3f_eq ▸ hBdry_f⟩,
            hw_nonneg, hw_sum, ?_⟩
          intro u huNot
          by_cases huQ : u ∈ tetFinset q₀
          · rw [hQ₀] at huQ
            simp only [Finset.mem_insert, Finset.mem_singleton] at huQ
            rcases huQ with hu | hu | hu | hu <;> subst u
            · exact absurd (by simp) huNot
            · exact absurd (by simp) huNot
            · exact absurd (by simp) huNot
            · exact hwu4
          · exact hw_supp u huQ
      · 
        rintro ⟨F, hBdryF, _, _, hwF_supp⟩
        obtain ⟨u₁, u₂, u₃, rfl, _, _, _, h12, h23, hBdry_s3⟩ := (hBdryFace F).mp hBdryF
        refine ⟨Φ u₃, hBdry_s3, hIota_nonneg, hIota_sum, ?_⟩
        intro i hiNot
        rw [hIota]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        by_cases huF : u ∈ ({u₁, u₂, u₃} : Finset (Fin K₁.n))
        · have huSub : Φ u ⊆ Φ u₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at huF
            rcases huF with hu | hu | hu <;> subst u
            · exact h12.trans h23
            · exact h23
            · exact Finset.Subset.rfl
          have hiNot_u : i ∉ Φ u := fun hi_u => hiNot (huSub hi_u)
          simp [simpBarycenter, hiNot_u]
        · rw [hwF_supp u huF, zero_mul]

    
    have hOrderedEdgeLk : ∀ (u_a u_b : Fin K₁.n),
        1 ≤ (Φ u_a).card → (Φ u_a).card < (Φ u_b).card → (Φ u_b).card ≤ 4 →
        Φ u_a ⊆ Φ u_b →
        let E : Finset (Fin K₁.n) := {u_a, u_b}
        let lkEdges := (K₁.tets.filter (fun q => decide (E ⊆ tetFinset q))).map (fun q => tetFinset q \ E)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro u_a u_b hca_lo hcab hcb_hi hSub_ab E lkEdges lkVerts
      let isBdry : Prop := ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F
      obtain ⟨hNodupLk, hMemLk⟩ := hLkEdgesNodup K₁ hNodup1 E
      by_cases hcb4 : (Φ u_b).card = 4
      · 
        have hnBdry : ¬ isBdry := by
          rintro ⟨F, hBF, hEF⟩
          obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3, _, _, _⟩ := (hBdryFace F).mp hBF
          have hubF : u_b ∈ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) := hEF (by simp [E])
          simp only [Finset.mem_insert, Finset.mem_singleton] at hubF
          rcases hubF with h | h | h <;> rw [h] at hcb4 <;> omega
        obtain ⟨_, t₀, ht₀, hub_t₀⟩ := hSimpΦ u_b
        have hub_eq_t₀ : Φ u_b = tetFinset t₀ :=
          Finset.eq_of_subset_of_card_le hub_t₀ (by rw [hCard4_0 t₀ ht₀, hcb4])
        have hCasesA : (Φ u_a).card = 3 ∨ (Φ u_a).card = 2 ∨ (Φ u_a).card = 1 := by omega
        rcases hCasesA with hca3 | hca2 | hca1
        · 
          obtain ⟨w₀, w₁, w₂, hw01, hw02, hw12, hwEq⟩ := Finset.card_eq_three.mp hca3
          have hDiff : Φ u_a \ (∅ : Finset (Fin K₀.n)) = {w₀, w₁, w₂} := by simp [hwEq]
          obtain ⟨hND6, hSimp6, hChainIff⟩ :=
            hChain2Of3 (Finset.empty_subset (Φ u_a)) hDiff hw01 hw02 hw12
          simp only [Finset.card_empty, zero_add] at hChainIff
          let X₀ : Finset (Fin K₀.n) := insert w₀ ∅
          let X₁ : Finset (Fin K₀.n) := insert w₁ ∅
          let X₂ : Finset (Fin K₀.n) := insert w₂ ∅
          let Y₀₁ : Finset (Fin K₀.n) := insert w₁ (insert w₀ ∅)
          let Y₁₂ : Finset (Fin K₀.n) := insert w₂ (insert w₁ ∅)
          let Y₂₀ : Finset (Fin K₀.n) := insert w₀ (insert w₂ ∅)
          have hMk6 : ∀ Z ∈ [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀], Φ (mkV Z) = Z := by
            intro Z hZ
            obtain ⟨hneZ, hSubZ⟩ := hSimp6 Z hZ
            exact hMkV Z ⟨hneZ, t₀, ht₀, hSubZ.trans (hSub_ab.trans hub_t₀)⟩
          have hND_mk : List.Nodup ([X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀].map mkV) := by
            refine (List.nodup_map_iff_inj_on hND6).mpr ?_
            intro Z₁ hZ₁ Z₂ hZ₂ hEq
            rw [← hMk6 Z₁ hZ₁, ← hMk6 Z₂ hZ₂, hEq]
          let p₀ := mkV X₀; let p₁ := mkV Y₀₁; let p₂ := mkV X₁
          let p₃ := mkV Y₁₂; let p₄ := mkV X₂; let p₅ := mkV Y₂₀
          have hSetEq : lkEdges.toFinset =
              {{p₀, p₁}, {p₁, p₂}, {p₂, p₃}, {p₃, p₄}, {p₄, p₅}, {p₅, p₀}} := by
            ext s
            rw [List.mem_toFinset, hMemLk]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨Q, hQ, hEQ, rfl⟩
              obtain ⟨v₁, v₂, v₃, v₄, rfl, hv1, hv2, hv3, hv4, hv12, hv23, _, _, _, _⟩ :=
                (hTetFlag _).mp hQ
              have hPin := (hRank4Pin rk v₁ v₂ v₃ v₄ hv1 hv2 hv3 hv4).2
              have hv3_eq : u_a = v₃ := (hPin u_a (hEQ (by simp [E]))).2.2.1 hca3
              have hv4_eq : u_b = v₄ := (hPin u_b (hEQ (by simp [E]))).2.2.2 hcb4
              subst hv3_eq; subst hv4_eq
              obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := hFlagDistinct v₁ v₂ u_a u_b hv1 hv2 hca3 hcb4
              have hSdiff : ({v₁, v₂, u_a, u_b} : Finset (Fin K₁.n)) \ {u_a, u_b} = {v₁, v₂} :=
                (hCompl2Of4 v₁ v₂ u_a u_b hd12 hd13 hd14 hd23 hd24 hd34).2.2.2.2.2
              rw [hSdiff]
              rcases (hChainIff (Φ v₁) (Φ v₂)).mp ⟨hv1, hv2, Finset.empty_subset _, hv12, hv23⟩ with
                ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
              · left
                have : v₁ = p₀ := hInjΦ (hX.trans (hMk6 X₀ (by simp)).symm)
                have : v₂ = p₁ := hInjΦ (hY.trans (hMk6 Y₀₁ (by simp)).symm)
                subst_vars; rfl
              · right; left
                have : v₁ = p₂ := hInjΦ (hX.trans (hMk6 X₁ (by simp)).symm)
                have : v₂ = p₁ := hInjΦ (hY.trans (hMk6 Y₀₁ (by simp)).symm)
                subst_vars; exact Finset.pair_comm _ _
              · right; right; left
                have : v₁ = p₂ := hInjΦ (hX.trans (hMk6 X₁ (by simp)).symm)
                have : v₂ = p₃ := hInjΦ (hY.trans (hMk6 Y₁₂ (by simp)).symm)
                subst_vars; rfl
              · right; right; right; left
                have : v₁ = p₄ := hInjΦ (hX.trans (hMk6 X₂ (by simp)).symm)
                have : v₂ = p₃ := hInjΦ (hY.trans (hMk6 Y₁₂ (by simp)).symm)
                subst_vars; exact Finset.pair_comm _ _
              · right; right; right; right; left
                have : v₁ = p₄ := hInjΦ (hX.trans (hMk6 X₂ (by simp)).symm)
                have : v₂ = p₅ := hInjΦ (hY.trans (hMk6 Y₂₀ (by simp)).symm)
                subst_vars; rfl
              · right; right; right; right; right
                have : v₁ = p₀ := hInjΦ (hX.trans (hMk6 X₀ (by simp)).symm)
                have : v₂ = p₅ := hInjΦ (hY.trans (hMk6 Y₂₀ (by simp)).symm)
                subst_vars; exact Finset.pair_comm _ _
            · have hMakeEdge : ∀ (X Y : Finset (Fin K₀.n)),
                  X ∈ [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀] →
                  Y ∈ [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀] →
                  X.card = 1 → Y.card = 2 → X ⊆ Y → Y ⊆ Φ u_a →
                  ∃ Q ∈ K₁.tets.map tetFinset, E ⊆ Q ∧ ({mkV X, mkV Y} : Finset (Fin K₁.n)) = Q \ E := by
                intro X Y hXM hYM hcX hcY hXY hYSub
                have hΦX : Φ (mkV X) = X := hMk6 X hXM
                have hΦY : Φ (mkV Y) = Y := hMk6 Y hYM
                have hcX' : (Φ (mkV X)).card = 1 := by rw [hΦX]; exact hcX
                have hcY' : (Φ (mkV Y)).card = 2 := by rw [hΦY]; exact hcY
                obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
                  hFlagDistinct (mkV X) (mkV Y) u_a u_b hcX' hcY' hca3 hcb4
                refine ⟨{mkV X, mkV Y, u_a, u_b},
                  (hTetFlag _).mpr ⟨mkV X, mkV Y, u_a, u_b, rfl, hcX', hcY', hca3, hcb4,
                    by rw [hΦX, hΦY]; exact hXY, by rw [hΦY]; exact hYSub,
                    t₀, ht₀, hub_eq_t₀, hub_eq_t₀ ▸ hSub_ab⟩,
                  by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto,
                  ((hCompl2Of4 (mkV X) (mkV Y) u_a u_b hd12 hd13 hd14 hd23 hd24 hd34).2.2.2.2.2).symm⟩
              rintro (rfl | rfl | rfl | rfl | rfl | rfl)
              · obtain ⟨hCX, hCY, _, hXY, hYB⟩ := (hChainIff X₀ Y₀₁).mpr (Or.inl ⟨rfl, rfl⟩)
                exact hMakeEdge X₀ Y₀₁ (by simp) (by simp) hCX hCY hXY hYB
              · rw [Finset.pair_comm p₁ p₂]
                obtain ⟨hCX, hCY, _, hXY, hYB⟩ := (hChainIff X₁ Y₀₁).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                exact hMakeEdge X₁ Y₀₁ (by simp) (by simp) hCX hCY hXY hYB
              · obtain ⟨hCX, hCY, _, hXY, hYB⟩ := (hChainIff X₁ Y₁₂).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                exact hMakeEdge X₁ Y₁₂ (by simp) (by simp) hCX hCY hXY hYB
              · rw [Finset.pair_comm p₃ p₄]
                obtain ⟨hCX, hCY, _, hXY, hYB⟩ := (hChainIff X₂ Y₁₂).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
                exact hMakeEdge X₂ Y₁₂ (by simp) (by simp) hCX hCY hXY hYB
              · obtain ⟨hCX, hCY, _, hXY, hYB⟩ := (hChainIff X₂ Y₂₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
                exact hMakeEdge X₂ Y₂₀ (by simp) (by simp) hCX hCY hXY hYB
              · rw [Finset.pair_comm p₅ p₀]
                obtain ⟨hCX, hCY, _, hXY, hYB⟩ := (hChainIff X₀ Y₂₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
                exact hMakeEdge X₀ Y₂₀ (by simp) (by simp) hCX hCY hXY hYB
          exact hGraphC6 lkEdges isBdry p₀ p₁ p₂ p₃ p₄ p₅ hNodupLk hND_mk hnBdry hSetEq
        · 
          obtain ⟨v₀, v₁, hv01, hvEq⟩ := Finset.card_eq_two.mp hca2
          have hDiffA : Φ u_a \ (∅ : Finset (Fin K₀.n)) = {v₀, v₁} := by simp [hvEq]
          obtain ⟨hNeA, hCA0, _, hSubA0, hCA1, _, hSubA1, hMidA⟩ :=
            hMidSubsets (Finset.empty_subset (Φ u_a)) hDiffA hv01
          simp only [Finset.card_empty, zero_add] at hCA0 hCA1 hMidA
          have hCardDiffB : (Φ u_b \ Φ u_a).card = 2 := by
            have := Finset.card_sdiff_add_card_eq_card hSub_ab; omega
          obtain ⟨w₀, w₁, hw01, hwEq⟩ := Finset.card_eq_two.mp hCardDiffB
          obtain ⟨hNeB, hCB0, hSubBA0, hSubBB0, hCB1, hSubBA1, hSubBB1, hMidB⟩ :=
            hMidSubsets hSub_ab hwEq hw01
          rw [hca2] at hCB0 hCB1
          have hSimpA0 : K₀.isSimplexOf ({v₀} : Finset (Fin K₀.n)) :=
            ⟨Finset.singleton_nonempty _, t₀, ht₀, hSubA0.trans (hSub_ab.trans hub_t₀)⟩
          have hSimpA1 : K₀.isSimplexOf ({v₁} : Finset (Fin K₀.n)) :=
            ⟨Finset.singleton_nonempty _, t₀, ht₀, hSubA1.trans (hSub_ab.trans hub_t₀)⟩
          have hSimpB0 : K₀.isSimplexOf (insert w₀ (Φ u_a)) :=
            ⟨Finset.insert_nonempty _ _, t₀, ht₀, hSubBB0.trans hub_t₀⟩
          have hSimpB1 : K₀.isSimplexOf (insert w₁ (Φ u_a)) :=
            ⟨Finset.insert_nonempty _ _, t₀, ht₀, hSubBB1.trans hub_t₀⟩
          let A₀ := mkV {v₀}; let A₁ := mkV {v₁}
          let B₀ := mkV (insert w₀ (Φ u_a)); let B₁ := mkV (insert w₁ (Φ u_a))
          have hΦA0 : Φ A₀ = {v₀} := hMkV _ hSimpA0
          have hΦA1 : Φ A₁ = {v₁} := hMkV _ hSimpA1
          have hΦB0 : Φ B₀ = insert w₀ (Φ u_a) := hMkV _ hSimpB0
          have hΦB1 : Φ B₁ = insert w₁ (Φ u_a) := hMkV _ hSimpB1
          have hcA0 : (Φ A₀).card = 1 := by rw [hΦA0]; simp
          have hcA1 : (Φ A₁).card = 1 := by rw [hΦA1]; simp
          have hcB0 : (Φ B₀).card = 3 := by rw [hΦB0]; exact hCB0
          have hcB1 : (Φ B₁).card = 3 := by rw [hΦB1]; exact hCB1
          have hA01_ne : A₀ ≠ A₁ := fun h => hNeA (by simpa [hΦA0, hΦA1] using congrArg Φ h)
          have hB01_ne : B₀ ≠ B₁ := fun h => hNeB (by rw [← hΦB0, ← hΦB1, h])
          have hAB_ne : ∀ x y : Fin K₁.n, (Φ x).card = 1 → (Φ y).card = 3 → x ≠ y :=
            fun x y hx hy h => by rw [h, hy] at hx; omega
          have hSetEq : lkEdges.toFinset = {{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} := by
            ext s
            rw [List.mem_toFinset, hMemLk]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨Q, hQ, hEQ, rfl⟩
              obtain ⟨v₁', v₂', v₃', v₄', rfl, hv1', hv2', hv3', hv4', hv12', hv23', t', _, hv4t', hv3t'⟩ :=
                (hTetFlag _).mp hQ
              have hPin := (hRank4Pin rk v₁' v₂' v₃' v₄' hv1' hv2' hv3' hv4').2
              have hv2_eq : u_a = v₂' := (hPin u_a (hEQ (by simp [E]))).2.1 hca2
              have hv4_eq : u_b = v₄' := (hPin u_b (hEQ (by simp [E]))).2.2.2 hcb4
              subst hv2_eq; subst hv4_eq
              obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := hFlagDistinct v₁' u_a v₃' u_b hv1' hca2 hv3' hcb4
              have hSdiff : ({v₁', u_a, v₃', u_b} : Finset (Fin K₁.n)) \ {u_a, u_b} = {v₁', v₃'} :=
                (hCompl2Of4 v₁' u_a v₃' u_b hd12 hd13 hd14 hd23 hd24 hd34).2.2.2.2.1
              rw [hSdiff]
              have hv1_cases : v₁' = A₀ ∨ v₁' = A₁ := by
                rcases (hMidA (Φ v₁')).mp ⟨hv1', Finset.empty_subset _, hv12'⟩ with h0 | h1
                · exact Or.inl (hInjΦ (by rw [h0, hΦA0]; simp))
                · exact Or.inr (hInjΦ (by rw [h1, hΦA1]; simp))
              have hv3_cases : v₃' = B₀ ∨ v₃' = B₁ := by
                rcases (hMidB (Φ v₃')).mp ⟨by rw [hca2]; exact hv3', hv23', hv4t' ▸ hv3t'⟩ with h0 | h1
                · exact Or.inl (hInjΦ (h0.trans hΦB0.symm))
                · exact Or.inr (hInjΦ (h1.trans hΦB1.symm))
              rcases hv1_cases with rfl | rfl <;> rcases hv3_cases with rfl | rfl <;> tauto
            · have hMake : ∀ (x y : Fin K₁.n),
                  (Φ x).card = 1 → (Φ y).card = 3 → Φ x ⊆ Φ u_a → Φ u_a ⊆ Φ y → Φ y ⊆ Φ u_b →
                  ∃ Q ∈ K₁.tets.map tetFinset, E ⊆ Q ∧ ({x, y} : Finset (Fin K₁.n)) = Q \ E := by
                intro x y hx hy hxSub hySub1 hySub2
                obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := hFlagDistinct x u_a y u_b hx hca2 hy hcb4
                exact ⟨{x, u_a, y, u_b},
                  (hTetFlag _).mpr ⟨x, u_a, y, u_b, rfl, hx, hca2, hy, hcb4, hxSub, hySub1,
                    t₀, ht₀, hub_eq_t₀, hub_eq_t₀ ▸ hySub2⟩,
                  by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto,
                  ((hCompl2Of4 x u_a y u_b hd12 hd13 hd14 hd23 hd24 hd34).2.2.2.2.1).symm⟩
              rintro (rfl | rfl | rfl | rfl)
              · exact hMake A₀ B₀ hcA0 hcB0 (by rw [hΦA0]; exact hSubA0) (by rw [hΦB0]; exact hSubBA0) (by rw [hΦB0]; exact hSubBB0)
              · exact hMake A₀ B₁ hcA0 hcB1 (by rw [hΦA0]; exact hSubA0) (by rw [hΦB1]; exact hSubBA1) (by rw [hΦB1]; exact hSubBB1)
              · exact hMake A₁ B₀ hcA1 hcB0 (by rw [hΦA1]; exact hSubA1) (by rw [hΦB0]; exact hSubBA0) (by rw [hΦB0]; exact hSubBB0)
              · exact hMake A₁ B₁ hcA1 hcB1 (by rw [hΦA1]; exact hSubA1) (by rw [hΦB1]; exact hSubBA1) (by rw [hΦB1]; exact hSubBB1)
          exact hGraphK22 lkEdges isBdry A₀ A₁ B₀ B₁ hNodupLk hA01_ne hB01_ne
            (hAB_ne _ _ hcA0 hcB0) (hAB_ne _ _ hcA0 hcB1)
            (hAB_ne _ _ hcA1 hcB0) (hAB_ne _ _ hcA1 hcB1) hnBdry hSetEq
        · 
          have hCardDiff : (Φ u_b \ Φ u_a).card = 3 := by
            have := Finset.card_sdiff_add_card_eq_card hSub_ab; omega
          obtain ⟨w₀, w₁, w₂, hw01, hw02, hw12, hwEq⟩ := Finset.card_eq_three.mp hCardDiff
          obtain ⟨hND6, hSimp6, hChainIff⟩ := hChain2Of3 hSub_ab hwEq hw01 hw02 hw12
          rw [hca1] at hChainIff
          let X₀ : Finset (Fin K₀.n) := insert w₀ (Φ u_a)
          let X₁ : Finset (Fin K₀.n) := insert w₁ (Φ u_a)
          let X₂ : Finset (Fin K₀.n) := insert w₂ (Φ u_a)
          let Y₀₁ : Finset (Fin K₀.n) := insert w₁ (insert w₀ (Φ u_a))
          let Y₁₂ : Finset (Fin K₀.n) := insert w₂ (insert w₁ (Φ u_a))
          let Y₂₀ : Finset (Fin K₀.n) := insert w₀ (insert w₂ (Φ u_a))
          have hMk6 : ∀ Z ∈ [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀], Φ (mkV Z) = Z := by
            intro Z hZ
            obtain ⟨hneZ, hSubZ⟩ := hSimp6 Z hZ
            exact hMkV Z ⟨hneZ, t₀, ht₀, hSubZ.trans hub_t₀⟩
          have hND_mk : List.Nodup ([X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀].map mkV) := by
            refine (List.nodup_map_iff_inj_on hND6).mpr ?_
            intro Z₁ hZ₁ Z₂ hZ₂ hEq
            rw [← hMk6 Z₁ hZ₁, ← hMk6 Z₂ hZ₂, hEq]
          let p₀ := mkV X₀; let p₁ := mkV Y₀₁; let p₂ := mkV X₁
          let p₃ := mkV Y₁₂; let p₄ := mkV X₂; let p₅ := mkV Y₂₀
          have hSetEq : lkEdges.toFinset =
              {{p₀, p₁}, {p₁, p₂}, {p₂, p₃}, {p₃, p₄}, {p₄, p₅}, {p₅, p₀}} := by
            ext s
            rw [List.mem_toFinset, hMemLk]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨Q, hQ, hEQ, rfl⟩
              obtain ⟨v₁, v₂, v₃, v₄, rfl, hv1, hv2, hv3, hv4, hv12, hv23, t', _, hv4t', hv3t'⟩ :=
                (hTetFlag _).mp hQ
              have hPin := (hRank4Pin rk v₁ v₂ v₃ v₄ hv1 hv2 hv3 hv4).2
              have hv1_eq : u_a = v₁ := (hPin u_a (hEQ (by simp [E]))).1 hca1
              have hv4_eq : u_b = v₄ := (hPin u_b (hEQ (by simp [E]))).2.2.2 hcb4
              subst hv1_eq; subst hv4_eq
              obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := hFlagDistinct u_a v₂ v₃ u_b hca1 hv2 hv3 hcb4
              have hSdiff : ({u_a, v₂, v₃, u_b} : Finset (Fin K₁.n)) \ {u_a, u_b} = {v₂, v₃} :=
                (hCompl2Of4 u_a v₂ v₃ u_b hd12 hd13 hd14 hd23 hd24 hd34).2.2.1
              rw [hSdiff]
              rcases (hChainIff (Φ v₂) (Φ v₃)).mp ⟨hv2, hv3, hv12, hv23, hv4t' ▸ hv3t'⟩ with
                ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
              · left
                have : v₂ = p₀ := hInjΦ (hX.trans (hMk6 X₀ (by simp)).symm)
                have : v₃ = p₁ := hInjΦ (hY.trans (hMk6 Y₀₁ (by simp)).symm)
                subst_vars; rfl
              · right; left
                have : v₂ = p₂ := hInjΦ (hX.trans (hMk6 X₁ (by simp)).symm)
                have : v₃ = p₁ := hInjΦ (hY.trans (hMk6 Y₀₁ (by simp)).symm)
                subst_vars; exact Finset.pair_comm _ _
              · right; right; left
                have : v₂ = p₂ := hInjΦ (hX.trans (hMk6 X₁ (by simp)).symm)
                have : v₃ = p₃ := hInjΦ (hY.trans (hMk6 Y₁₂ (by simp)).symm)
                subst_vars; rfl
              · right; right; right; left
                have : v₂ = p₄ := hInjΦ (hX.trans (hMk6 X₂ (by simp)).symm)
                have : v₃ = p₃ := hInjΦ (hY.trans (hMk6 Y₁₂ (by simp)).symm)
                subst_vars; exact Finset.pair_comm _ _
              · right; right; right; right; left
                have : v₂ = p₄ := hInjΦ (hX.trans (hMk6 X₂ (by simp)).symm)
                have : v₃ = p₅ := hInjΦ (hY.trans (hMk6 Y₂₀ (by simp)).symm)
                subst_vars; rfl
              · right; right; right; right; right
                have : v₂ = p₀ := hInjΦ (hX.trans (hMk6 X₀ (by simp)).symm)
                have : v₃ = p₅ := hInjΦ (hY.trans (hMk6 Y₂₀ (by simp)).symm)
                subst_vars; exact Finset.pair_comm _ _
            · have hMakeEdge : ∀ (X Y : Finset (Fin K₀.n)),
                  X ∈ [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀] →
                  Y ∈ [X₀, Y₀₁, X₁, Y₁₂, X₂, Y₂₀] →
                  X.card = 2 → Y.card = 3 → Φ u_a ⊆ X → X ⊆ Y → Y ⊆ Φ u_b →
                  ∃ Q ∈ K₁.tets.map tetFinset, E ⊆ Q ∧ ({mkV X, mkV Y} : Finset (Fin K₁.n)) = Q \ E := by
                intro X Y hXM hYM hcX hcY hAX hXY hYSub
                have hΦX : Φ (mkV X) = X := hMk6 X hXM
                have hΦY : Φ (mkV Y) = Y := hMk6 Y hYM
                have hcX' : (Φ (mkV X)).card = 2 := by rw [hΦX]; exact hcX
                have hcY' : (Φ (mkV Y)).card = 3 := by rw [hΦY]; exact hcY
                obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
                  hFlagDistinct u_a (mkV X) (mkV Y) u_b hca1 hcX' hcY' hcb4
                refine ⟨{u_a, mkV X, mkV Y, u_b},
                  (hTetFlag _).mpr ⟨u_a, mkV X, mkV Y, u_b, rfl, hca1, hcX', hcY', hcb4,
                    by rw [hΦX]; exact hAX, by rw [hΦX, hΦY]; exact hXY,
                    t₀, ht₀, hub_eq_t₀, hub_eq_t₀ ▸ (by rw [hΦY]; exact hYSub)⟩,
                  by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto,
                  ((hCompl2Of4 u_a (mkV X) (mkV Y) u_b hd12 hd13 hd14 hd23 hd24 hd34).2.2.1).symm⟩
              rintro (rfl | rfl | rfl | rfl | rfl | rfl)
              · obtain ⟨hCX, hCY, hAX, hXY, hYB⟩ := (hChainIff X₀ Y₀₁).mpr (Or.inl ⟨rfl, rfl⟩)
                exact hMakeEdge X₀ Y₀₁ (by simp) (by simp) hCX hCY hAX hXY hYB
              · rw [Finset.pair_comm p₁ p₂]
                obtain ⟨hCX, hCY, hAX, hXY, hYB⟩ := (hChainIff X₁ Y₀₁).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                exact hMakeEdge X₁ Y₀₁ (by simp) (by simp) hCX hCY hAX hXY hYB
              · obtain ⟨hCX, hCY, hAX, hXY, hYB⟩ := (hChainIff X₁ Y₁₂).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                exact hMakeEdge X₁ Y₁₂ (by simp) (by simp) hCX hCY hAX hXY hYB
              · rw [Finset.pair_comm p₃ p₄]
                obtain ⟨hCX, hCY, hAX, hXY, hYB⟩ := (hChainIff X₂ Y₁₂).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
                exact hMakeEdge X₂ Y₁₂ (by simp) (by simp) hCX hCY hAX hXY hYB
              · obtain ⟨hCX, hCY, hAX, hXY, hYB⟩ := (hChainIff X₂ Y₂₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
                exact hMakeEdge X₂ Y₂₀ (by simp) (by simp) hCX hCY hAX hXY hYB
              · rw [Finset.pair_comm p₅ p₀]
                obtain ⟨hCX, hCY, hAX, hXY, hYB⟩ := (hChainIff X₀ Y₂₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
                exact hMakeEdge X₀ Y₂₀ (by simp) (by simp) hCX hCY hAX hXY hYB
          exact hGraphC6 lkEdges isBdry p₀ p₁ p₂ p₃ p₄ p₅ hNodupLk hND_mk hnBdry hSetEq
      · by_cases hcb3 : (Φ u_b).card = 3
        · 
          have hBdryIff : isBdry ↔ K₀.isBdryFace (Φ u_b) := by
            constructor
            · rintro ⟨F, hBF, hEF⟩
              obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3, _, _, hB0⟩ := (hBdryFace F).mp hBF
              have hubF : u_b ∈ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) := hEF (by simp [E])
              simp only [Finset.mem_insert, Finset.mem_singleton] at hubF
              rcases hubF with h | h | h
              · rw [h] at hcb3; omega
              · rw [h] at hcb3; omega
              · rw [h]; exact hB0
            · intro hB0
              obtain ⟨_, t₀, ht₀, hub_t₀⟩ := hSimpΦ u_b
              have hCasesA : (Φ u_a).card = 1 ∨ (Φ u_a).card = 2 := by omega
              rcases hCasesA with hca1 | hca2
              · have hDiffPos : 0 < (Φ u_b \ Φ u_a).card := by
                  have := Finset.card_sdiff_add_card_eq_card hSub_ab; omega
                obtain ⟨w, hw⟩ := Finset.card_pos.mp hDiffPos
                rcases Finset.mem_sdiff.mp hw with ⟨hwb, hwna⟩
                let s₂ := insert w (Φ u_a)
                have hSimp2 : K₀.isSimplexOf s₂ :=
                  ⟨Finset.insert_nonempty _ _, t₀, ht₀, (Finset.insert_subset hwb hSub_ab).trans hub_t₀⟩
                have hΦ2 : Φ (mkV s₂) = s₂ := hMkV _ hSimp2
                exact ⟨{u_a, mkV s₂, u_b},
                  (hBdryFace _).mpr ⟨u_a, mkV s₂, u_b, rfl, hca1,
                    by rw [hΦ2, Finset.card_insert_of_notMem hwna, hca1], hcb3,
                    by rw [hΦ2]; exact Finset.subset_insert _ _,
                    by rw [hΦ2]; exact Finset.insert_subset hwb hSub_ab, hB0⟩,
                  by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto⟩
              · obtain ⟨v, hv⟩ := (hSimpΦ u_a).1
                have hSimp1 : K₀.isSimplexOf ({v} : Finset (Fin K₀.n)) :=
                  ⟨Finset.singleton_nonempty v, t₀, ht₀,
                    (Finset.singleton_subset_iff.mpr hv).trans (hSub_ab.trans hub_t₀)⟩
                have hΦ1 : Φ (mkV {v}) = {v} := hMkV _ hSimp1
                exact ⟨{mkV {v}, u_a, u_b},
                  (hBdryFace _).mpr ⟨mkV {v}, u_a, u_b, rfl,
                    by rw [hΦ1]; simp, hca2, hcb3,
                    by rw [hΦ1]; exact Finset.singleton_subset_iff.mpr hv, hSub_ab, hB0⟩,
                  by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto⟩
          
          have hLower2 : ∃ A₀ A₁ : Fin K₁.n,
              A₀ ≠ A₁ ∧ (Φ A₀).card < 4 ∧ (Φ A₁).card < 4 ∧
              ∀ s : Finset (Fin K₁.n),
                (∃ Q ∈ K₁.tets.map tetFinset, E ⊆ Q ∧ s = Q \ E) ↔
                  ∃ S₄ ∈ T₀.filter (fun S₄ => Φ u_b ⊆ S₄),
                    s = {A₀, mkV S₄} ∨ s = {A₁, mkV S₄} := by
            obtain ⟨_, t₀, ht₀, hub_t₀⟩ := hSimpΦ u_b
            have hCasesA : (Φ u_a).card = 1 ∨ (Φ u_a).card = 2 := by omega
            rcases hCasesA with hca1 | hca2
            · 
              have hCardDiff : (Φ u_b \ Φ u_a).card = 2 := by
                have := Finset.card_sdiff_add_card_eq_card hSub_ab; omega
              obtain ⟨w₀, w₁, hw01, hwEq⟩ := Finset.card_eq_two.mp hCardDiff
              obtain ⟨hNeA, hCA0, hSubA0a, hSubA0b, hCA1, hSubA1a, hSubA1b, hMidA⟩ :=
                hMidSubsets hSub_ab hwEq hw01
              rw [hca1] at hCA0 hCA1
              have hSimp0 : K₀.isSimplexOf (insert w₀ (Φ u_a)) :=
                ⟨Finset.insert_nonempty _ _, t₀, ht₀, hSubA0b.trans hub_t₀⟩
              have hSimp1 : K₀.isSimplexOf (insert w₁ (Φ u_a)) :=
                ⟨Finset.insert_nonempty _ _, t₀, ht₀, hSubA1b.trans hub_t₀⟩
              let A₀ := mkV (insert w₀ (Φ u_a))
              let A₁ := mkV (insert w₁ (Φ u_a))
              have hΦA0 : Φ A₀ = insert w₀ (Φ u_a) := hMkV _ hSimp0
              have hΦA1 : Φ A₁ = insert w₁ (Φ u_a) := hMkV _ hSimp1
              have hcA0 : (Φ A₀).card = 2 := by rw [hΦA0]; exact hCA0
              have hcA1 : (Φ A₁).card = 2 := by rw [hΦA1]; exact hCA1
              refine ⟨A₀, A₁, fun h => hNeA (by rw [← hΦA0, ← hΦA1, h]),
                by omega, by omega, fun s => ?_⟩
              constructor
              · rintro ⟨Q, hQ, hEQ, rfl⟩
                obtain ⟨v₁, v₂, v₃, v₄, rfl, hv1, hv2, hv3, hv4, hv12, hv23, t', ht', hv4t', hv3t'⟩ :=
                  (hTetFlag _).mp hQ
                have hPin := (hRank4Pin rk v₁ v₂ v₃ v₄ hv1 hv2 hv3 hv4).2
                have hv1_eq : u_a = v₁ := (hPin u_a (hEQ (by simp [E]))).1 hca1
                have hv3_eq : u_b = v₃ := (hPin u_b (hEQ (by simp [E]))).2.2.1 hcb3
                subst hv1_eq; subst hv3_eq
                obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := hFlagDistinct u_a v₂ u_b v₄ hca1 hv2 hcb3 hv4
                rw [(hCompl2Of4 u_a v₂ u_b v₄ hd12 hd13 hd14 hd23 hd24 hd34).2.1]
                have hSimp4 : K₀.isSimplexOf (tetFinset t') :=
                  ⟨Finset.card_pos.mp (by rw [hCard4_0 t' ht']; omega), t', ht', Finset.Subset.rfl⟩
                have hv4_mk : v₄ = mkV (tetFinset t') := hInjΦ (hv4t'.trans (hMkV _ hSimp4).symm)
                subst hv4_mk
                refine ⟨tetFinset t', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht'), hv3t'⟩, ?_⟩
                rcases (hMidA (Φ v₂)).mp ⟨by rw [hca1]; exact hv2, hv12, hv23⟩ with h0 | h1
                · left; have : v₂ = A₀ := hInjΦ (h0.trans hΦA0.symm); subst this; rfl
                · right; have : v₂ = A₁ := hInjΦ (h1.trans hΦA1.symm); subst this; rfl
              · rintro ⟨S₄, hS₄, rfl | rfl⟩
                · rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hS₄).1) with ⟨t', ht', rfl⟩
                  have hub_t' : Φ u_b ⊆ tetFinset t' := (Finset.mem_filter.mp hS₄).2
                  have hSimp4 : K₀.isSimplexOf (tetFinset t') :=
                    ⟨Finset.card_pos.mp (by rw [hCard4_0 t' ht']; omega), t', ht', Finset.Subset.rfl⟩
                  have hΦ4 : Φ (mkV (tetFinset t')) = tetFinset t' := hMkV _ hSimp4
                  have hc4' : (Φ (mkV (tetFinset t'))).card = 4 := by rw [hΦ4, hCard4_0 t' ht']
                  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
                    hFlagDistinct u_a A₀ u_b (mkV (tetFinset t')) hca1 hcA0 hcb3 hc4'
                  exact ⟨{u_a, A₀, u_b, mkV (tetFinset t')},
                    (hTetFlag _).mpr ⟨u_a, A₀, u_b, mkV (tetFinset t'), rfl, hca1, hcA0, hcb3, hc4',
                      by rw [hΦA0]; exact hSubA0a, by rw [hΦA0]; exact hSubA0b, t', ht', hΦ4, hub_t'⟩,
                    by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto,
                    ((hCompl2Of4 u_a A₀ u_b (mkV (tetFinset t')) hd12 hd13 hd14 hd23 hd24 hd34).2.1).symm⟩
                · rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hS₄).1) with ⟨t', ht', rfl⟩
                  have hub_t' : Φ u_b ⊆ tetFinset t' := (Finset.mem_filter.mp hS₄).2
                  have hSimp4 : K₀.isSimplexOf (tetFinset t') :=
                    ⟨Finset.card_pos.mp (by rw [hCard4_0 t' ht']; omega), t', ht', Finset.Subset.rfl⟩
                  have hΦ4 : Φ (mkV (tetFinset t')) = tetFinset t' := hMkV _ hSimp4
                  have hc4' : (Φ (mkV (tetFinset t'))).card = 4 := by rw [hΦ4, hCard4_0 t' ht']
                  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
                    hFlagDistinct u_a A₁ u_b (mkV (tetFinset t')) hca1 hcA1 hcb3 hc4'
                  exact ⟨{u_a, A₁, u_b, mkV (tetFinset t')},
                    (hTetFlag _).mpr ⟨u_a, A₁, u_b, mkV (tetFinset t'), rfl, hca1, hcA1, hcb3, hc4',
                      by rw [hΦA1]; exact hSubA1a, by rw [hΦA1]; exact hSubA1b, t', ht', hΦ4, hub_t'⟩,
                    by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto,
                    ((hCompl2Of4 u_a A₁ u_b (mkV (tetFinset t')) hd12 hd13 hd14 hd23 hd24 hd34).2.1).symm⟩
            · 
              obtain ⟨v₀, v₁, hv01, hvEq⟩ := Finset.card_eq_two.mp hca2
              have hDiffA : Φ u_a \ (∅ : Finset (Fin K₀.n)) = {v₀, v₁} := by simp [hvEq]
              obtain ⟨hNeA, hCA0, _, hSubA0, hCA1, _, hSubA1, hMidA⟩ :=
                hMidSubsets (Finset.empty_subset (Φ u_a)) hDiffA hv01
              simp only [Finset.card_empty, zero_add] at hCA0 hCA1 hMidA
              have hSimp0 : K₀.isSimplexOf ({v₀} : Finset (Fin K₀.n)) :=
                ⟨Finset.singleton_nonempty _, t₀, ht₀, hSubA0.trans (hSub_ab.trans hub_t₀)⟩
              have hSimp1 : K₀.isSimplexOf ({v₁} : Finset (Fin K₀.n)) :=
                ⟨Finset.singleton_nonempty _, t₀, ht₀, hSubA1.trans (hSub_ab.trans hub_t₀)⟩
              let A₀ := mkV {v₀}; let A₁ := mkV {v₁}
              have hΦA0 : Φ A₀ = {v₀} := hMkV _ hSimp0
              have hΦA1 : Φ A₁ = {v₁} := hMkV _ hSimp1
              have hcA0 : (Φ A₀).card = 1 := by rw [hΦA0]; simp
              have hcA1 : (Φ A₁).card = 1 := by rw [hΦA1]; simp
              refine ⟨A₀, A₁, fun h => hNeA (by simpa [hΦA0, hΦA1] using congrArg Φ h),
                by omega, by omega, fun s => ?_⟩
              constructor
              · rintro ⟨Q, hQ, hEQ, rfl⟩
                obtain ⟨v₁', v₂', v₃', v₄', rfl, hv1', hv2', hv3', hv4', hv12', _, t', ht', hv4t', hv3t'⟩ :=
                  (hTetFlag _).mp hQ
                have hPin := (hRank4Pin rk v₁' v₂' v₃' v₄' hv1' hv2' hv3' hv4').2
                have hv2_eq : u_a = v₂' := (hPin u_a (hEQ (by simp [E]))).2.1 hca2
                have hv3_eq : u_b = v₃' := (hPin u_b (hEQ (by simp [E]))).2.2.1 hcb3
                subst hv2_eq; subst hv3_eq
                obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := hFlagDistinct v₁' u_a u_b v₄' hv1' hca2 hcb3 hv4'
                rw [(hCompl2Of4 v₁' u_a u_b v₄' hd12 hd13 hd14 hd23 hd24 hd34).2.2.2.1]
                have hSimp4 : K₀.isSimplexOf (tetFinset t') :=
                  ⟨Finset.card_pos.mp (by rw [hCard4_0 t' ht']; omega), t', ht', Finset.Subset.rfl⟩
                have hv4_mk : v₄' = mkV (tetFinset t') := hInjΦ (hv4t'.trans (hMkV _ hSimp4).symm)
                subst hv4_mk
                refine ⟨tetFinset t', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht'), hv3t'⟩, ?_⟩
                rcases (hMidA (Φ v₁')).mp ⟨hv1', Finset.empty_subset _, hv12'⟩ with h0 | h1
                · left; have : v₁' = A₀ := hInjΦ (by rw [h0, hΦA0]; simp); subst this; rfl
                · right; have : v₁' = A₁ := hInjΦ (by rw [h1, hΦA1]; simp); subst this; rfl
              · rintro ⟨S₄, hS₄, rfl | rfl⟩
                · rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hS₄).1) with ⟨t', ht', rfl⟩
                  have hub_t' : Φ u_b ⊆ tetFinset t' := (Finset.mem_filter.mp hS₄).2
                  have hSimp4 : K₀.isSimplexOf (tetFinset t') :=
                    ⟨Finset.card_pos.mp (by rw [hCard4_0 t' ht']; omega), t', ht', Finset.Subset.rfl⟩
                  have hΦ4 : Φ (mkV (tetFinset t')) = tetFinset t' := hMkV _ hSimp4
                  have hc4' : (Φ (mkV (tetFinset t'))).card = 4 := by rw [hΦ4, hCard4_0 t' ht']
                  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
                    hFlagDistinct A₀ u_a u_b (mkV (tetFinset t')) hcA0 hca2 hcb3 hc4'
                  exact ⟨{A₀, u_a, u_b, mkV (tetFinset t')},
                    (hTetFlag _).mpr ⟨A₀, u_a, u_b, mkV (tetFinset t'), rfl, hcA0, hca2, hcb3, hc4',
                      by rw [hΦA0]; exact hSubA0, hSub_ab, t', ht', hΦ4, hub_t'⟩,
                    by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto,
                    ((hCompl2Of4 A₀ u_a u_b (mkV (tetFinset t')) hd12 hd13 hd14 hd23 hd24 hd34).2.2.2.1).symm⟩
                · rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hS₄).1) with ⟨t', ht', rfl⟩
                  have hub_t' : Φ u_b ⊆ tetFinset t' := (Finset.mem_filter.mp hS₄).2
                  have hSimp4 : K₀.isSimplexOf (tetFinset t') :=
                    ⟨Finset.card_pos.mp (by rw [hCard4_0 t' ht']; omega), t', ht', Finset.Subset.rfl⟩
                  have hΦ4 : Φ (mkV (tetFinset t')) = tetFinset t' := hMkV _ hSimp4
                  have hc4' : (Φ (mkV (tetFinset t'))).card = 4 := by rw [hΦ4, hCard4_0 t' ht']
                  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
                    hFlagDistinct A₁ u_a u_b (mkV (tetFinset t')) hcA1 hca2 hcb3 hc4'
                  exact ⟨{A₁, u_a, u_b, mkV (tetFinset t')},
                    (hTetFlag _).mpr ⟨A₁, u_a, u_b, mkV (tetFinset t'), rfl, hcA1, hca2, hcb3, hc4',
                      by rw [hΦA1]; exact hSubA1, hSub_ab, t', ht', hΦ4, hub_t'⟩,
                    by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto,
                    ((hCompl2Of4 A₁ u_a u_b (mkV (tetFinset t')) hd12 hd13 hd14 hd23 hd24 hd34).2.2.2.1).symm⟩
          obtain ⟨A₀, A₁, hA01_ne, hcA0_lt, hcA1_lt, hLkIff⟩ := hLower2
          have hDeg0 := hFaceDeg0 (Φ u_b) hcb3 (hSimpΦ u_b)
          rw [hTetFilterCard K₀ hNodup0 _] at hDeg0
          rcases hDeg0 with hCard1 | hCard2
          · 
            have hB0 : K₀.isBdryFace (Φ u_b) := by
              refine ⟨hcb3, ?_⟩
              rw [hTetFilterCard K₀ hNodup0 _]; exact hCard1
            obtain ⟨S4_0, hT0Eq⟩ := Finset.card_eq_one.mp hCard1
            have hS4_in : S4_0 ∈ T₀.filter (fun S₄ => Φ u_b ⊆ S₄) := by rw [hT0Eq]; simp
            rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hS4_in).1) with ⟨t', ht', hEqS4⟩
            have hcB0 : (Φ (mkV S4_0)).card = 4 := by
              have hSimp4 : K₀.isSimplexOf S4_0 := by
                rw [← hEqS4]
                exact ⟨Finset.card_pos.mp (by rw [hCard4_0 t' ht']; omega), t', ht', Finset.Subset.rfl⟩
              rw [hMkV _ hSimp4, ← hEqS4, hCard4_0 t' ht']
            let B₀ := mkV S4_0
            have hA0B : A₀ ≠ B₀ := fun h => by rw [h, hcB0] at hcA0_lt; omega
            have hA1B : A₁ ≠ B₀ := fun h => by rw [h, hcB0] at hcA1_lt; omega
            have hSetEq : lkEdges.toFinset = {{A₀, B₀}, {A₁, B₀}} := by
              ext s
              rw [List.mem_toFinset, hMemLk, hLkIff, hT0Eq]
              simp only [Finset.mem_singleton, exists_eq_left]
              simp only [Finset.mem_insert, Finset.mem_singleton, B₀]
            exact hGraphK21 lkEdges isBdry A₀ A₁ B₀ hNodupLk hA01_ne hA0B hA1B
              (hBdryIff.mpr hB0) hSetEq
          · 
            have hnB0 : ¬ K₀.isBdryFace (Φ u_b) := by
              rintro ⟨_, h1⟩
              rw [hTetFilterCard K₀ hNodup0 _] at h1; omega
            obtain ⟨S4_0, S4_1, hS01_ne, hT0Eq⟩ := Finset.card_eq_two.mp hCard2
            have hS0_in : S4_0 ∈ T₀.filter (fun S₄ => Φ u_b ⊆ S₄) := by rw [hT0Eq]; simp
            have hS1_in : S4_1 ∈ T₀.filter (fun S₄ => Φ u_b ⊆ S₄) := by rw [hT0Eq]; simp
            rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hS0_in).1) with ⟨t₀', ht₀', hEqS0⟩
            rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hS1_in).1) with ⟨t₁', ht₁', hEqS1⟩
            have hSimpS0 : K₀.isSimplexOf S4_0 := by
              rw [← hEqS0]; exact ⟨Finset.card_pos.mp (by rw [hCard4_0 t₀' ht₀']; omega), t₀', ht₀', Finset.Subset.rfl⟩
            have hSimpS1 : K₀.isSimplexOf S4_1 := by
              rw [← hEqS1]; exact ⟨Finset.card_pos.mp (by rw [hCard4_0 t₁' ht₁']; omega), t₁', ht₁', Finset.Subset.rfl⟩
            let B₀ := mkV S4_0; let B₁ := mkV S4_1
            have hΦB0 : Φ B₀ = S4_0 := hMkV _ hSimpS0
            have hΦB1 : Φ B₁ = S4_1 := hMkV _ hSimpS1
            have hcB0 : (Φ B₀).card = 4 := by rw [hΦB0, ← hEqS0, hCard4_0 t₀' ht₀']
            have hcB1 : (Φ B₁).card = 4 := by rw [hΦB1, ← hEqS1, hCard4_0 t₁' ht₁']
            have hB01_ne : B₀ ≠ B₁ := fun h => hS01_ne (by rw [← hΦB0, ← hΦB1, h])
            have hSetEq : lkEdges.toFinset = {{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} := by
              ext s
              rw [List.mem_toFinset, hMemLk, hLkIff, hT0Eq]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨S₄, hS | hS, hOr⟩ <;> subst S₄ <;> rcases hOr with rfl | rfl <;> tauto
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨S4_0, Or.inl rfl, Or.inl rfl⟩
                · exact ⟨S4_1, Or.inr rfl, Or.inl rfl⟩
                · exact ⟨S4_0, Or.inl rfl, Or.inr rfl⟩
                · exact ⟨S4_1, Or.inr rfl, Or.inr rfl⟩
            exact hGraphK22 lkEdges isBdry A₀ A₁ B₀ B₁ hNodupLk hA01_ne hB01_ne
              (fun h => by rw [h, hcB0] at hcA0_lt; omega)
              (fun h => by rw [h, hcB1] at hcA0_lt; omega)
              (fun h => by rw [h, hcB0] at hcA1_lt; omega)
              (fun h => by rw [h, hcB1] at hcA1_lt; omega)
              (fun h => hnB0 (hBdryIff.mp h)) hSetEq
        · 
          have hca1 : (Φ u_a).card = 1 := by omega
          have hcb2 : (Φ u_b).card = 2 := by omega
          let e₀ : Finset (Fin K₀.n) := Φ u_b
          have he0_card : e₀.card = 2 := hcb2
          have he0_simp : K₀.isSimplexOf e₀ := hSimpΦ u_b
          have hBdryIff : isBdry ↔ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e₀ ⊆ f := by
            constructor
            · rintro ⟨F, hBF, hEF⟩
              obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3, _, hv23, hB0⟩ := (hBdryFace F).mp hBF
              have hubF : u_b ∈ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) := hEF (by simp [E])
              simp only [Finset.mem_insert, Finset.mem_singleton] at hubF
              rcases hubF with h | h | h
              · rw [h] at hcb2; omega
              · exact ⟨Φ v₃, hB0, by dsimp only [e₀]; rwa [h]⟩
              · rw [h] at hcb2; omega
            · rintro ⟨f, hBf, he0_f⟩
              have hSimpf : K₀.isSimplexOf f := by
                refine ⟨Finset.card_pos.mp (by rw [hBf.1]; omega), ?_⟩
                cases hL : K₀.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
                | nil => have h1 := hBf.2; rw [hL] at h1; simp at h1
                | cons t_f rest =>
                  have ht_f : t_f ∈ K₀.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
                    rw [hL]; exact List.mem_cons_self
                  exact ⟨t_f, (List.mem_filter.mp ht_f).1, of_decide_eq_true (List.mem_filter.mp ht_f).2⟩
              have hΦf : Φ (mkV f) = f := hMkV _ hSimpf
              exact ⟨{u_a, u_b, mkV f},
                (hBdryFace _).mpr ⟨u_a, u_b, mkV f, rfl, hca1, hcb2,
                  by rw [hΦf]; exact hBf.1, hSub_ab,
                  by rw [hΦf]; exact he0_f, by rw [hΦf]; exact hBf⟩,
                by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto⟩
          let lkEdges₀ := (K₀.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
          let lkVerts₀ := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)
          obtain ⟨hNodupLk0, hMemLk0⟩ := hLkEdgesNodup K₀ hNodup0 e₀
          have hs0Props : ∀ s₀ ∈ lkEdges₀,
              s₀.card = 2 ∧
              (∀ w ∈ s₀, w ∉ e₀) ∧
              e₀ ∪ s₀ ∈ K₀.tets.map tetFinset ∧
              K₀.isSimplexOf (e₀ ∪ s₀) ∧
              (e₀ ∪ s₀).card = 4 ∧
              ((e₀ ∪ s₀) \ e₀ = s₀) ∧
              ∀ w ∈ s₀, K₀.isSimplexOf (insert w e₀) ∧ (insert w e₀).card = 3 := by
            intro s₀ hs₀
            obtain ⟨Q₀, hQ₀, he0_Q0, rfl⟩ := (hMemLk0 s₀).mp hs₀
            rcases List.mem_map.mp hQ₀ with ⟨t, ht, rfl⟩
            have ht4 : (tetFinset t).card = 4 := hCard4_0 t ht
            have hc2 : (tetFinset t \ e₀).card = 2 := by
              have := Finset.card_sdiff_add_card_eq_card he0_Q0; omega
            have hUnion : e₀ ∪ (tetFinset t \ e₀) = tetFinset t := by
              rw [Finset.union_comm, Finset.sdiff_union_of_subset he0_Q0]
            refine ⟨hc2, fun w hw => (Finset.mem_sdiff.mp hw).2,
              by rw [hUnion]; exact List.mem_map_of_mem ht,
              by rw [hUnion]; exact ⟨Finset.card_pos.mp (by omega), t, ht, Finset.Subset.rfl⟩,
              by rw [hUnion]; exact ht4,
              by rw [hUnion],
              fun w hw => ?_⟩
            rcases Finset.mem_sdiff.mp hw with ⟨hwt, hwne0⟩
            exact ⟨⟨Finset.insert_nonempty _ _, t, ht, Finset.insert_subset hwt he0_Q0⟩,
              by rw [Finset.card_insert_of_notMem hwne0, he0_card]⟩
          let cMap : Fin K₀.n → Fin K₁.n := fun w => mkV (insert w e₀)
          let dMap : Finset (Fin K₀.n) → Fin K₁.n := fun s₀ => mkV (e₀ ∪ s₀)
          have hC_props : ∀ w ∈ lkVerts₀,
              w ∉ e₀ ∧ Φ (cMap w) = insert w e₀ ∧ (Φ (cMap w)).card = 3 := by
            intro w hw
            obtain ⟨s₀, hs₀, hws₀⟩ := (Finset.mem_filter.mp hw).2
            obtain ⟨_, hwne, _, _, _, _, hIns⟩ := hs0Props s₀ hs₀
            obtain ⟨hSimpIns, hCardIns⟩ := hIns w hws₀
            exact ⟨hwne w hws₀, hMkV _ hSimpIns, by rw [hMkV _ hSimpIns]; exact hCardIns⟩
          have hD_props : ∀ s₀ ∈ lkEdges₀,
              Φ (dMap s₀) = e₀ ∪ s₀ ∧ (Φ (dMap s₀)).card = 4 := by
            intro s₀ hs₀
            obtain ⟨_, _, _, hSimpU, hCardU, _, _⟩ := hs0Props s₀ hs₀
            exact ⟨hMkV _ hSimpU, by rw [hMkV _ hSimpU]; exact hCardU⟩
          have hInjC : Set.InjOn cMap (lkVerts₀ : Set (Fin K₀.n)) := by
            intro w₁ hw₁ w₂ hw₂ hEq
            obtain ⟨hw1ne, hΦ1, _⟩ := hC_props w₁ hw₁
            obtain ⟨hw2ne, hΦ2, _⟩ := hC_props w₂ hw₂
            have hInsEq : insert w₁ e₀ = insert w₂ e₀ := by rw [← hΦ1, ← hΦ2, hEq]
            have hIn : w₁ ∈ insert w₂ e₀ := hInsEq ▸ Finset.mem_insert_self w₁ e₀
            rcases Finset.mem_insert.mp hIn with h | he0
            · exact h
            · exact absurd he0 hw1ne
          have hInjD : Set.InjOn dMap (lkEdges₀.toFinset : Set (Finset (Fin K₀.n))) := by
            intro s₁ hs₁ s₂ hs₂ hEq
            have hs1L : s₁ ∈ lkEdges₀ := List.mem_toFinset.mp hs₁
            have hs2L : s₂ ∈ lkEdges₀ := List.mem_toFinset.mp hs₂
            have hUEq : e₀ ∪ s₁ = e₀ ∪ s₂ := by
              rw [← (hD_props s₁ hs1L).1, ← (hD_props s₂ hs2L).1, hEq]
            calc s₁ = (e₀ ∪ s₁) \ e₀ := (hs0Props s₁ hs1L).2.2.2.2.2.1.symm
              _ = (e₀ ∪ s₂) \ e₀ := by rw [hUEq]
              _ = s₂ := (hs0Props s₂ hs2L).2.2.2.2.2.1
          have hDisjCD : ∀ w ∈ lkVerts₀, ∀ s₀ ∈ lkEdges₀, cMap w ≠ dMap s₀ := by
            intro w hw s₀ hs₀ hEq
            have hc3 := (hC_props w hw).2.2
            have hd4 := (hD_props s₀ hs₀).2
            rw [hEq, hd4] at hc3; omega
          have hEdgesChar : ∀ e₁ : Finset (Fin K₁.n),
              e₁ ∈ lkEdges ↔ ∃ s₀ ∈ lkEdges₀, ∃ w ∈ s₀, e₁ = {cMap w, dMap s₀} := by
            intro e₁
            rw [hMemLk]
            constructor
            · rintro ⟨Q, hQ, hEQ, rfl⟩
              obtain ⟨v₁, v₂, v₃, v₄, rfl, hv1, hv2, hv3, hv4, hv12, hv23, t, ht, hv4t, hv3t⟩ :=
                (hTetFlag _).mp hQ
              have hPin := (hRank4Pin rk v₁ v₂ v₃ v₄ hv1 hv2 hv3 hv4).2
              have hv1_eq : u_a = v₁ := (hPin u_a (hEQ (by simp [E]))).1 hca1
              have hv2_eq : u_b = v₂ := (hPin u_b (hEQ (by simp [E]))).2.1 hcb2
              subst hv1_eq; subst hv2_eq
              obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := hFlagDistinct u_a u_b v₃ v₄ hca1 hcb2 hv3 hv4
              rw [(hCompl2Of4 u_a u_b v₃ v₄ hd12 hd13 hd14 hd23 hd24 hd34).1]
              let s₀ : Finset (Fin K₀.n) := tetFinset t \ e₀
              have he0_t : e₀ ⊆ tetFinset t := hv23.trans hv3t
              have hs0_mem : s₀ ∈ lkEdges₀ :=
                (hMemLk0 s₀).mpr ⟨tetFinset t, List.mem_map_of_mem ht, he0_t, rfl⟩
              have hCardDiff1 : (Φ v₃ \ e₀).card = 1 := by
                dsimp only [e₀]
                have := Finset.card_sdiff_add_card_eq_card hv23; omega
              obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hCardDiff1
              have hw_v3 : w ∈ Φ v₃ \ e₀ := by rw [hwEq]; simp
              have hw_s0 : w ∈ s₀ :=
                Finset.mem_sdiff.mpr ⟨hv3t (Finset.mem_sdiff.mp hw_v3).1, (Finset.mem_sdiff.mp hw_v3).2⟩
              have hw_V0 : w ∈ lkVerts₀ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ w, s₀, hs0_mem, hw_s0⟩
              have hv3_Phi : Φ v₃ = insert w e₀ := by
                calc Φ v₃ = (Φ v₃ \ e₀) ∪ e₀ := (Finset.sdiff_union_of_subset hv23).symm
                  _ = {w} ∪ e₀ := by rw [hwEq]
                  _ = insert w e₀ := Finset.singleton_union w e₀
              have hv3_eq : v₃ = cMap w := hInjΦ (hv3_Phi.trans (hC_props w hw_V0).2.1.symm)
              have hv4_Phi : Φ v₄ = e₀ ∪ s₀ := by
                rw [hv4t, ← Finset.sdiff_union_of_subset he0_t, Finset.union_comm]
              have hv4_eq : v₄ = dMap s₀ := hInjΦ (hv4_Phi.trans (hD_props s₀ hs0_mem).1.symm)
              exact ⟨s₀, hs0_mem, w, hw_s0, by rw [hv3_eq, hv4_eq]⟩
            · rintro ⟨s₀, hs₀, w, hws₀, rfl⟩
              have hw_V0 : w ∈ lkVerts₀ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ w, s₀, hs₀, hws₀⟩
              obtain ⟨_, hΦc, hc3⟩ := hC_props w hw_V0
              obtain ⟨hΦd, hd4⟩ := hD_props s₀ hs₀
              obtain ⟨_, _, hUMem, _, _, _, _⟩ := hs0Props s₀ hs₀
              rcases List.mem_map.mp hUMem with ⟨t, ht, htEq⟩
              obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
                hFlagDistinct u_a u_b (cMap w) (dMap s₀) hca1 hcb2 hc3 hd4
              have hc_sub_d : insert w e₀ ⊆ tetFinset t := by
                rw [htEq]
                exact Finset.insert_subset (Finset.mem_union_right _ hws₀) Finset.subset_union_left
              refine ⟨{u_a, u_b, cMap w, dMap s₀},
                (hTetFlag _).mpr ⟨u_a, u_b, cMap w, dMap s₀, rfl, hca1, hcb2, hc3, hd4,
                  hSub_ab, by rw [hΦc]; exact Finset.subset_insert w e₀,
                  t, ht, hΦd.trans htEq.symm, by rw [hΦc]; exact hc_sub_d⟩,
                by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, E] at hz ⊢; tauto,
                ((hCompl2Of4 u_a u_b (cMap w) (dMap s₀) hd12 hd13 hd14 hd23 hd24 hd34).1).symm⟩
          obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hEdgeLk0 e₀ he0_card he0_simp
          exact hGraphSubdiv1D lkEdges₀ lkEdges cMap dMap isBdry
            hNodupLk0 (fun s₀ hs₀ => (hs0Props s₀ hs₀).1) hNodupLk
            hInjC hInjD hDisjCD hEdgesChar hConn₀
            (fun hB => hBdry₀ (hBdryIff.mp hB))
            (fun hnB => hInt₀ (fun h => hnB (hBdryIff.mpr h)))

    have hConj3 : ∀ E : Finset (Fin K₁.n), E.card = 2 → K₁.isSimplexOf E →
        let lkEdges := (K₁.tets.filter (fun q => decide (E ⊆ tetFinset q))).map (fun q => tetFinset q \ E)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro E hE2 ⟨_, q₀, hq₀, hE_sub⟩
      obtain ⟨u1_0, u2_0, u3_0, u4_0, hQ₀, hc1, hc2, hc3, hc4, h12, h23, _, _, h4t₀, h3t₀⟩ :=
        (hTetFlag (tetFinset q₀)).mp (List.mem_map_of_mem hq₀)
      have h34 : Φ u3_0 ⊆ Φ u4_0 := h4t₀ ▸ h3t₀
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hE2
      have hxQ : x ∈ ({u1_0, u2_0, u3_0, u4_0} : Finset (Fin K₁.n)) := hQ₀ ▸ hE_sub (by simp)
      have hyQ : y ∈ ({u1_0, u2_0, u3_0, u4_0} : Finset (Fin K₁.n)) := hQ₀ ▸ hE_sub (by simp)
      have hChainMem : ∀ z ∈ ({u1_0, u2_0, u3_0, u4_0} : Finset (Fin K₁.n)),
          1 ≤ (Φ z).card ∧ (Φ z).card ≤ 4 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz | hz <;> subst z <;> omega
      have hChainComp : ∀ a ∈ ({u1_0, u2_0, u3_0, u4_0} : Finset (Fin K₁.n)),
          ∀ b ∈ ({u1_0, u2_0, u3_0, u4_0} : Finset (Fin K₁.n)),
          (Φ a).card ≤ (Φ b).card → Φ a ⊆ Φ b := by
        intro a ha b hb hle
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> subst a <;> subst b
        · exact Finset.Subset.rfl
        · exact h12
        · exact h12.trans h23
        · exact h12.trans (h23.trans h34)
        · omega
        · exact Finset.Subset.rfl
        · exact h23
        · exact h23.trans h34
        · omega
        · omega
        · exact Finset.Subset.rfl
        · exact h34
        · omega
        · omega
        · omega
        · exact Finset.Subset.rfl
      have hCardNe : (Φ x).card ≠ (Φ y).card := by
        intro hEq
        have hSub1 := hChainComp x hxQ y hyQ (le_of_eq hEq)
        have hSub2 := hChainComp y hyQ x hxQ (le_of_eq hEq.symm)
        exact hxy (hInjΦ (Finset.Subset.antisymm hSub1 hSub2))
      rcases Nat.lt_or_gt_of_ne hCardNe with hlt | hgt
      · exact hOrderedEdgeLk x y (hChainMem x hxQ).1 hlt (hChainMem y hyQ).2
          (hChainComp x hxQ y hyQ (le_of_lt hlt))
      · dsimp only
        simp only [Finset.pair_comm x y]
        exact hOrderedEdgeLk y x (hChainMem y hyQ).1 hgt (hChainMem x hxQ).2
          (hChainComp y hyQ x hxQ (le_of_lt hgt))
    exact ⟨hConj1, hConj2, hConj3⟩

  
  let perm4List {α : Type} (a b c d : α) : List (α × α × α × α) :=
    [(a, b, c, d), (a, c, d, b), (a, d, b, c),
     (b, a, d, c), (b, c, a, d), (b, d, c, a),
     (c, a, b, d), (c, b, d, a), (c, d, a, b),
     (d, a, c, b), (d, b, a, c), (d, c, b, a),
     (a, b, d, c), (a, d, c, b), (a, c, b, d),
     (b, a, c, d), (b, d, a, c), (b, c, d, a),
     (c, a, d, b), (c, d, b, a), (c, b, a, d),
     (d, a, b, c), (d, c, a, b), (d, b, c, a)]
  have hP4_nodup : (perm4List (0 : Fin 4) 1 2 3).Nodup := by decide
  have hP4_fwd : ∀ q ∈ perm4List (0 : Fin 4) 1 2 3,
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hP4_bwd : ∀ i₀ i₁ i₂ i₃ : Fin 4,
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      (i₀, i₁, i₂, i₃) ∈ perm4List (0 : Fin 4) 1 2 3 := by decide
  have hPerm4Spec : ∀ {α : Type} (a b c d : α) [DecidableEq α],
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (perm4List a b c d).Nodup ∧
      ∀ x₀ x₁ x₂ x₃ : α,
        (x₀, x₁, x₂, x₃) ∈ perm4List a b c d ↔
          (x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
           ({x₀, x₁, x₂, x₃} : Finset α) = {a, b, c, d}) := by
    intro α a b c d _ hab hac had hbc hbd hcd
    let idx4 : Fin 4 → α := fun i =>
      if i = 0 then a else if i = 1 then b else if i = 2 then c else d
    have hInjIdx : Function.Injective idx4 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [idx4] at hij ⊢ <;> tauto
    let map4 : Fin 4 × Fin 4 × Fin 4 × Fin 4 → α × α × α × α :=
      fun q => (idx4 q.1, idx4 q.2.1, idx4 q.2.2.1, idx4 q.2.2.2)
    have hInjMap4 : Function.Injective map4 := by
      intro p q hpq
      rcases p with ⟨p0, p1, p2, p3⟩
      rcases q with ⟨q0, q1, q2, q3⟩
      simp only [map4, Prod.mk.injEq] at hpq
      rw [hInjIdx hpq.1, hInjIdx hpq.2.1, hInjIdx hpq.2.2.1, hInjIdx hpq.2.2.2]
    have hMapEq : perm4List a b c d = (perm4List (0 : Fin 4) 1 2 3).map map4 := rfl
    refine ⟨hMapEq ▸ hP4_nodup.map hInjMap4, fun x₀ x₁ x₂ x₃ => ?_⟩
    rw [hMapEq, List.mem_map]
    constructor
    · rintro ⟨q, hq, hEq⟩
      obtain ⟨hq01, hq02, hq03, hq12, hq13, hq23, hqSet⟩ := hP4_fwd q hq
      simp only [map4, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨hInjIdx.ne hq01, hInjIdx.ne hq02, hInjIdx.ne hq03,
              hInjIdx.ne hq12, hInjIdx.ne hq13, hInjIdx.ne hq23, ?_⟩
      have hImg := congrArg (Finset.image idx4) hqSet
      have hi0 : idx4 0 = a := rfl
      have hi1 : idx4 1 = b := rfl
      have hi2 : idx4 2 = c := rfl
      have hi3 : idx4 3 = d := rfl
      simpa only [Finset.image_insert, Finset.image_singleton, hi0, hi1, hi2, hi3] using hImg
    · rintro ⟨hx01, hx02, hx03, hx12, hx13, hx23, hxSet⟩
      have hPre : ∀ x ∈ ({a, b, c, d} : Finset α), ∃ i : Fin 4, idx4 i = x := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx | hx <;> subst x
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨i₀, hi₀⟩ := hPre x₀ (hxSet ▸ by simp)
      obtain ⟨i₁, hi₁⟩ := hPre x₁ (hxSet ▸ by simp)
      obtain ⟨i₂, hi₂⟩ := hPre x₂ (hxSet ▸ by simp)
      obtain ⟨i₃, hi₃⟩ := hPre x₃ (hxSet ▸ by simp)
      refine ⟨(i₀, i₁, i₂, i₃), hP4_bwd i₀ i₁ i₂ i₃
        (fun h => hx01 (by rw [← hi₀, ← hi₁, h]))
        (fun h => hx02 (by rw [← hi₀, ← hi₂, h]))
        (fun h => hx03 (by rw [← hi₀, ← hi₃, h]))
        (fun h => hx12 (by rw [← hi₁, ← hi₂, h]))
        (fun h => hx13 (by rw [← hi₁, ← hi₃, h]))
        (fun h => hx23 (by rw [← hi₂, ← hi₃, h])), ?_⟩
      simp only [map4, hi₀, hi₁, hi₂, hi₃]

  intro M K₀ hValid₀
  have hDetDistinct : ∀ t ∈ K₀.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hDet := hValid₀.2.2.2.1 t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at hDet
      have h0 : det3Vec (K₀.pos t.2.1 - K₀.pos t.2.1) (K₀.pos t.2.2.1 - K₀.pos t.2.1)
          (K₀.pos t.2.2.2 - K₀.pos t.2.1) = 0 := by
        unfold det3Vec; simp only [PiLp.sub_apply]; ring
      linarith
    · intro h; rw [h] at hDet
      have h0 : det3Vec (K₀.pos t.2.1 - K₀.pos t.2.2.1) (K₀.pos t.2.2.1 - K₀.pos t.2.2.1)
          (K₀.pos t.2.2.2 - K₀.pos t.2.2.1) = 0 := by
        unfold det3Vec; simp only [PiLp.sub_apply]; ring
      linarith
    · intro h; rw [h] at hDet
      have h0 : det3Vec (K₀.pos t.2.1 - K₀.pos t.2.2.2) (K₀.pos t.2.2.1 - K₀.pos t.2.2.2)
          (K₀.pos t.2.2.2 - K₀.pos t.2.2.2) = 0 := by
        unfold det3Vec; simp only [PiLp.sub_apply]; ring
      linarith
    · intro h; rw [h] at hDet
      have h0 : det3Vec (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
          (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    · intro h; rw [h] at hDet
      have h0 : det3Vec (K₀.pos t.2.2.2 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
          (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    · intro h; rw [h] at hDet
      have h0 : det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)
          (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
  have hCard4_0 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := by
    intro t ht
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDetDistinct t ht
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]
  obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K₀.tets hValid₀.1
  have hInjΦ : Function.Injective (sdSimplexDef K₀) := by
    intro u v huv
    exact (sdVertEquiv K₀).symm.injective (Subtype.ext huv)
  have hSimpΦ : ∀ u : Fin (sdVertCard K₀), K₀.isSimplexOf (sdSimplexDef K₀ u) :=
    fun u => (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2
  have hMkAny : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (s : Finset (Fin K₀.n)),
      K₀.isSimplexOf s → sdSimplexDef K₀ (sdMkInTet K₀ t ht s) = s := by
    intro t ht s hs
    have hs_mem : s ∈ sdVertFinset K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
    dsimp only [sdMkInTet, sdSimplexDef]
    rw [dif_pos hs_mem, Equiv.symm_apply_apply]
  let chainSet := fun (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) =>
    let mk := sdMkInTet K₀ t ht
    ({mk {p.1}, mk {p.1, p.2.1}, mk {p.1, p.2.1, p.2.2.1},
      mk {p.1, p.2.1, p.2.2.1, p.2.2.2}} : Finset (Fin (sdVertCard K₀)))
  have hEmitMap : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
      (sdTetEmit K₀ t ht).map tetFinset =
        (perm4List t.1 t.2.1 t.2.2.1 t.2.2.2).map (chainSet t ht) := by
    intro t ht
    dsimp only [sdTetEmit, tetFinset, perm4List, chainSet, List.map]
    simp only [Finset.pair_comm]
  have hChainTupleProps : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4List t.1 t.2.1 t.2.2.1 t.2.2.2 →
      let mk := sdMkInTet K₀ t ht
      sdSimplexDef K₀ (mk {p.1}) = {p.1} ∧
      (sdSimplexDef K₀ (mk {p.1})).card = 1 ∧
      sdSimplexDef K₀ (mk {p.1, p.2.1}) = {p.1, p.2.1} ∧
      (sdSimplexDef K₀ (mk {p.1, p.2.1})).card = 2 ∧
      sdSimplexDef K₀ (mk {p.1, p.2.1, p.2.2.1}) = {p.1, p.2.1, p.2.2.1} ∧
      (sdSimplexDef K₀ (mk {p.1, p.2.1, p.2.2.1})).card = 3 ∧
      sdSimplexDef K₀ (mk {p.1, p.2.1, p.2.2.1, p.2.2.2}) = tetFinset t ∧
      (sdSimplexDef K₀ (mk {p.1, p.2.1, p.2.2.1, p.2.2.2})).card = 4 := by
    intro t ht p hp
    obtain ⟨da, db, dc, dd, de, df⟩ := hDetDistinct t ht
    obtain ⟨_, hMemP⟩ := hPerm4Spec t.1 t.2.1 t.2.2.1 t.2.2.2 da db dc dd de df
    rcases p with ⟨x₀, x₁, x₂, x₃⟩
    obtain ⟨hx01, hx02, hx03, hx12, hx13, hx23, hxSet⟩ := (hMemP x₀ x₁ x₂ x₃).mp hp
    have hSub4 : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t := hxSet
    have hSimp1 : K₀.isSimplexOf ({x₀} : Finset (Fin K₀.n)) :=
      ⟨Finset.singleton_nonempty _, t, ht, hSub4 ▸ by intro z hz; simp at hz ⊢; tauto⟩
    have hSimp2 : K₀.isSimplexOf ({x₀, x₁} : Finset (Fin K₀.n)) :=
      ⟨Finset.insert_nonempty _ _, t, ht, hSub4 ▸ by intro z hz; simp at hz ⊢; tauto⟩
    have hSimp3 : K₀.isSimplexOf ({x₀, x₁, x₂} : Finset (Fin K₀.n)) :=
      ⟨Finset.insert_nonempty _ _, t, ht, hSub4 ▸ by intro z hz; simp at hz ⊢; tauto⟩
    have hSimp4 : K₀.isSimplexOf ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) :=
      ⟨Finset.insert_nonempty _ _, t, ht, hSub4 ▸ Finset.Subset.rfl⟩
    have h1 := hMkAny t ht {x₀} hSimp1
    have h2 := hMkAny t ht {x₀, x₁} hSimp2
    have h3 := hMkAny t ht {x₀, x₁, x₂} hSimp3
    have h4 := (hMkAny t ht {x₀, x₁, x₂, x₃} hSimp4).trans hSub4
    refine ⟨h1, by rw [h1]; simp,
            h2, by rw [h2, Finset.card_pair hx01],
            h3, by rw [h3, Finset.card_insert_of_notMem (by simp [hx01, hx02]), Finset.card_pair hx12],
            h4, by rw [h4, hCard4_0 t ht]⟩
  have hNodup1 : ((sdTets K₀).map tetFinset).Nodup := by
    dsimp only [sdTets]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩ _
      rw [hEmitMap t ht]
      obtain ⟨da, db, dc, dd, de, df⟩ := hDetDistinct t ht
      obtain ⟨hNodupP, hMemP⟩ := hPerm4Spec t.1 t.2.1 t.2.2.1 t.2.2.2 da db dc dd de df
      refine (List.nodup_map_iff_inj_on hNodupP).mpr ?_
      intro p hp q hq hChainEq
      rcases p with ⟨x₀, x₁, x₂, x₃⟩
      rcases q with ⟨y₀, y₁, y₂, y₃⟩
      obtain ⟨hp1, hcp1, hp2, hcp2, hp3, hcp3, hp4, hcp4⟩ := hChainTupleProps t ht (x₀, x₁, x₂, x₃) hp
      obtain ⟨hq1, hcq1, hq2, hcq2, hq3, hcq3, hq4, hcq4⟩ := hChainTupleProps t ht (y₀, y₁, y₂, y₃) hq
      obtain ⟨hx01, hx02, hx03, hx12, hx13, hx23, hxSet⟩ := (hMemP x₀ x₁ x₂ x₃).mp hp
      obtain ⟨hy01, hy02, hy03, hy12, hy13, hy23, hySet⟩ := (hMemP y₀ y₁ y₂ y₃).mp hq
      let rk₀ : Fin (sdVertCard K₀) → ℕ := fun u => (sdSimplexDef K₀ u).card
      let mk := sdMkInTet K₀ t ht
      have hPin := (hRank4Pin rk₀ (mk {y₀}) (mk {y₀, y₁}) (mk {y₀, y₁, y₂}) (mk {y₀, y₁, y₂, y₃})
        hcq1 hcq2 hcq3 hcq4).2
      have hInChain : ∀ u ∈ chainSet t ht (x₀, x₁, x₂, x₃),
          u ∈ ({mk {y₀}, mk {y₀, y₁}, mk {y₀, y₁, y₂}, mk {y₀, y₁, y₂, y₃}} : Finset (Fin (sdVertCard K₀))) := by
        intro u hu
        change u ∈ chainSet t ht (y₀, y₁, y₂, y₃)
        rwa [← hChainEq]
      have hEq1 : mk {x₀} = mk {y₀} := (hPin _ (hInChain _ (by simp [chainSet, mk]))).1 hcp1
      have hEq2 : mk {x₀, x₁} = mk {y₀, y₁} := (hPin _ (hInChain _ (by simp [chainSet, mk]))).2.1 hcp2
      have hEq3 : mk {x₀, x₁, x₂} = mk {y₀, y₁, y₂} := (hPin _ (hInChain _ (by simp [chainSet, mk]))).2.2.1 hcp3
      have hs1 : ({x₀} : Finset (Fin K₀.n)) = {y₀} :=
        hp1.symm.trans ((congrArg (sdSimplexDef K₀) hEq1).trans hq1)
      have hx0y0 : x₀ = y₀ := Finset.singleton_inj.mp hs1
      subst hx0y0
      have hs2 : ({x₀, x₁} : Finset (Fin K₀.n)) = {x₀, y₁} :=
        hp2.symm.trans ((congrArg (sdSimplexDef K₀) hEq2).trans hq2)
      have hx1_in : x₁ ∈ ({x₀, y₁} : Finset (Fin K₀.n)) := hs2 ▸ by simp
      have hx1y1 : x₁ = y₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_in
        rcases hx1_in with h | h
        · exact absurd h.symm hx01
        · exact h
      subst hx1y1
      have hs3 : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) = {x₀, x₁, y₂} :=
        hp3.symm.trans ((congrArg (sdSimplexDef K₀) hEq3).trans hq3)
      have hx2_in : x₂ ∈ ({x₀, x₁, y₂} : Finset (Fin K₀.n)) := hs3 ▸ by simp
      have hx2y2 : x₂ = y₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2_in
        rcases hx2_in with h | h | h
        · exact absurd h.symm hx02
        · exact absurd h.symm hx12
        · exact h
      subst hx2y2
      have hs4 : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = {x₀, x₁, x₂, y₃} := hxSet.trans hySet.symm
      have hx3_in : x₃ ∈ ({x₀, x₁, x₂, y₃} : Finset (Fin K₀.n)) := hs4 ▸ by simp
      have hx3y3 : x₃ = y₃ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx3_in
        rcases hx3_in with h | h | h | h
        · exact absurd h.symm hx03
        · exact absurd h.symm hx13
        · exact absurd h.symm hx23
        · exact h
      rw [hx3y3]
    · have hAttachND : K₀.tets.attach.Nodup :=
        (List.Nodup.of_map tetFinset hValid₀.2.1).attach
      rw [List.nodup_iff_pairwise_ne] at hAttachND
      refine hAttachND.imp ?_
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hNe
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro Q hQ₁ hQ₂
      rw [hEmitMap t₁ ht₁, List.mem_map] at hQ₁
      rw [hEmitMap t₂ ht₂, List.mem_map] at hQ₂
      rcases hQ₁ with ⟨p₁, hp₁, hEq₁⟩
      rcases hQ₂ with ⟨p₂, hp₂, hEq₂⟩
      obtain ⟨_, hc1_1, _, hc1_2, _, hc1_3, hp1_4, hc1_4⟩ := hChainTupleProps t₁ ht₁ p₁ hp₁
      obtain ⟨_, _, _, _, _, _, hp2_4, hc2_4⟩ := hChainTupleProps t₂ ht₂ p₂ hp₂
      let rk₀ : Fin (sdVertCard K₀) → ℕ := fun u => (sdSimplexDef K₀ u).card
      have hPin := (hRank4Pin rk₀
        (sdMkInTet K₀ t₁ ht₁ {p₁.1})
        (sdMkInTet K₀ t₁ ht₁ {p₁.1, p₁.2.1})
        (sdMkInTet K₀ t₁ ht₁ {p₁.1, p₁.2.1, p₁.2.2.1})
        (sdMkInTet K₀ t₁ ht₁ {p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2})
        hc1_1 hc1_2 hc1_3 hc1_4).2
      have hInQ₁ : sdMkInTet K₀ t₂ ht₂ {p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2} ∈ chainSet t₁ ht₁ p₁ := by
        rw [hEq₁, ← hEq₂]; simp [chainSet]
      have hMkEq : sdMkInTet K₀ t₂ ht₂ {p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2} =
          sdMkInTet K₀ t₁ ht₁ {p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2} := (hPin _ hInQ₁).2.2.2 hc2_4
      have htSetEq : tetFinset t₂ = tetFinset t₁ :=
        hp2_4.symm.trans ((congrArg (sdSimplexDef K₀) hMkEq).trans hp1_4)
      have htEq : t₂ = t₁ :=
        (List.nodup_map_iff_inj_on (List.Nodup.of_map tetFinset hValid₀.2.1)).mp
          hValid₀.2.1 t₂ ht₂ t₁ ht₁ htSetEq
      exact hNe (Subtype.ext htEq.symm)

  have hTetFlag : ∀ Q : Finset (Fin (sdVertCard K₀)),
      Q ∈ (sdTets K₀).map tetFinset ↔
        ∃ u₁ u₂ u₃ u₄ : Fin (sdVertCard K₀),
          Q = {u₁, u₂, u₃, u₄} ∧
          (sdSimplexDef K₀ u₁).card = 1 ∧
          (sdSimplexDef K₀ u₂).card = 2 ∧
          (sdSimplexDef K₀ u₃).card = 3 ∧
          (sdSimplexDef K₀ u₄).card = 4 ∧
          sdSimplexDef K₀ u₁ ⊆ sdSimplexDef K₀ u₂ ∧
          sdSimplexDef K₀ u₂ ⊆ sdSimplexDef K₀ u₃ ∧
          ∃ t ∈ K₀.tets,
            sdSimplexDef K₀ u₄ = tetFinset t ∧
            sdSimplexDef K₀ u₃ ⊆ tetFinset t := by
    intro Q
    dsimp only [sdTets]
    rw [List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨⟨t, ht⟩, _, hQ⟩
      rw [hEmitMap t ht, List.mem_map] at hQ
      rcases hQ with ⟨p, hp, rfl⟩
      obtain ⟨h1, hc1, h2, hc2, h3, hc3, h4, hc4⟩ := hChainTupleProps t ht p hp
      let mk := sdMkInTet K₀ t ht
      refine ⟨mk {p.1}, mk {p.1, p.2.1}, mk {p.1, p.2.1, p.2.2.1}, mk {p.1, p.2.1, p.2.2.1, p.2.2.2},
        rfl, hc1, hc2, hc3, hc4, ?_, ?_, t, ht, h4, ?_⟩
      · rw [h1, h2]; intro z hz; simp at hz ⊢; exact Or.inl hz
      · rw [h2, h3]; intro z hz; simp at hz ⊢; tauto
      · obtain ⟨da, db, dc, dd, de, df⟩ := hDetDistinct t ht
        obtain ⟨_, hMemP⟩ := hPerm4Spec t.1 t.2.1 t.2.2.1 t.2.2.2 da db dc dd de df
        have hxSet : ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) = tetFinset t :=
          ((hMemP p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp).2.2.2.2.2.2
        rw [h3, ← hxSet]
        intro z hz; simp at hz ⊢; tauto
    · rintro ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hc4, h12, h23, t, ht, h4t, h3t⟩
      obtain ⟨x₀, hx0Eq⟩ := Finset.card_eq_one.mp hc1
      have hDiff2 : (sdSimplexDef K₀ u₂ \ sdSimplexDef K₀ u₁).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card h12; omega
      obtain ⟨x₁, hx1Eq⟩ := Finset.card_eq_one.mp hDiff2
      have hx1_mem : x₁ ∈ sdSimplexDef K₀ u₂ \ sdSimplexDef K₀ u₁ := by rw [hx1Eq]; simp
      have hx01 : x₀ ≠ x₁ := by
        intro h; exact (Finset.mem_sdiff.mp hx1_mem).2 (by rw [hx0Eq, ← h]; simp)
      have hu2Eq : sdSimplexDef K₀ u₂ = {x₀, x₁} := by
        calc sdSimplexDef K₀ u₂ = (sdSimplexDef K₀ u₂ \ sdSimplexDef K₀ u₁) ∪ sdSimplexDef K₀ u₁ :=
              (Finset.sdiff_union_of_subset h12).symm
          _ = {x₁} ∪ {x₀} := by rw [hx1Eq, hx0Eq]
          _ = {x₀, x₁} := by rw [Finset.singleton_union x₁ {x₀}, Finset.pair_comm]
      have hDiff3 : (sdSimplexDef K₀ u₃ \ sdSimplexDef K₀ u₂).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card h23; omega
      obtain ⟨x₂, hx2Eq⟩ := Finset.card_eq_one.mp hDiff3
      have hx2_mem : x₂ ∈ sdSimplexDef K₀ u₃ \ sdSimplexDef K₀ u₂ := by rw [hx2Eq]; simp
      have hx2_not2 : x₂ ∉ ({x₀, x₁} : Finset (Fin K₀.n)) :=
        hu2Eq ▸ (Finset.mem_sdiff.mp hx2_mem).2
      have hx02 : x₀ ≠ x₂ := fun h => hx2_not2 (by rw [← h]; simp)
      have hx12 : x₁ ≠ x₂ := fun h => hx2_not2 (by rw [← h]; simp)
      have hu3Eq : sdSimplexDef K₀ u₃ = {x₀, x₁, x₂} := by
        calc sdSimplexDef K₀ u₃ = (sdSimplexDef K₀ u₃ \ sdSimplexDef K₀ u₂) ∪ sdSimplexDef K₀ u₂ :=
              (Finset.sdiff_union_of_subset h23).symm
          _ = {x₂} ∪ {x₀, x₁} := by rw [hx2Eq, hu2Eq]
          _ = {x₀, x₁, x₂} := by ext z; simp; tauto
      have hDiff4 : (tetFinset t \ sdSimplexDef K₀ u₃).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card h3t
        rw [hCard4_0 t ht, hc3] at this; omega
      obtain ⟨x₃, hx3Eq⟩ := Finset.card_eq_one.mp hDiff4
      have hx3_mem : x₃ ∈ tetFinset t \ sdSimplexDef K₀ u₃ := by rw [hx3Eq]; simp
      have hx3_not3 : x₃ ∉ ({x₀, x₁, x₂} : Finset (Fin K₀.n)) :=
        hu3Eq ▸ (Finset.mem_sdiff.mp hx3_mem).2
      have hx03 : x₀ ≠ x₃ := fun h => hx3_not3 (by rw [← h]; simp)
      have hx13 : x₁ ≠ x₃ := fun h => hx3_not3 (by rw [← h]; simp)
      have hx23 : x₂ ≠ x₃ := fun h => hx3_not3 (by rw [← h]; simp)
      have htEq : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t := by
        symm
        calc tetFinset t = (tetFinset t \ sdSimplexDef K₀ u₃) ∪ sdSimplexDef K₀ u₃ :=
              (Finset.sdiff_union_of_subset h3t).symm
          _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hx3Eq, hu3Eq]
          _ = {x₀, x₁, x₂, x₃} := by ext z; simp; tauto
      obtain ⟨da, db, dc, dd, de, df⟩ := hDetDistinct t ht
      obtain ⟨_, hMemP⟩ := hPerm4Spec t.1 t.2.1 t.2.2.1 t.2.2.2 da db dc dd de df
      have hp_mem : (x₀, x₁, x₂, x₃) ∈ perm4List t.1 t.2.1 t.2.2.1 t.2.2.2 :=
        (hMemP x₀ x₁ x₂ x₃).mpr ⟨hx01, hx02, hx03, hx12, hx13, hx23, htEq⟩
      obtain ⟨hp1, _, hp2, _, hp3, _, hp4, _⟩ := hChainTupleProps t ht (x₀, x₁, x₂, x₃) hp_mem
      have hm1 : sdMkInTet K₀ t ht {x₀} = u₁ := hInjΦ (hp1.trans hx0Eq.symm)
      have hm2 : sdMkInTet K₀ t ht {x₀, x₁} = u₂ := hInjΦ (hp2.trans hu2Eq.symm)
      have hm3 : sdMkInTet K₀ t ht {x₀, x₁, x₂} = u₃ := hInjΦ (hp3.trans hu3Eq.symm)
      have hm4 : sdMkInTet K₀ t ht {x₀, x₁, x₂, x₃} = u₄ := hInjΦ (hp4.trans h4t.symm)
      refine ⟨⟨t, ht⟩, List.mem_attach _ _, ?_⟩
      rw [hEmitMap t ht, List.mem_map]
      refine ⟨(x₀, x₁, x₂, x₃), hp_mem, ?_⟩
      dsimp only [chainSet]
      rw [hm1, hm2, hm3, hm4]

  exact hPosetMain M K₀ (sdCombMan K₀) (sdSimplexDef K₀) (sdMkInTet K₀ t₀ ht₀) (sdInclusion K₀)
    hValid₀ hCard4_0 hInjΦ hSimpΦ (hMkAny t₀ ht₀) hNodup1 hTetFlag (fun _ _ => rfl)

