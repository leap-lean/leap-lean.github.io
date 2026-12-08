import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem c2a_rel_join_coherent_orientation : ∀ {N_W : ℕ} (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      K₁.tets ≠ [] →
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, t₁ ≠ t₂ → ∀ a b c : Fin K₁.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) →
      C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      ∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' → ∀ a b c : Fin K'.n,
        ¬ (zhTetHasOrientedFace t₁' a b c = true ∧ zhTetHasOrientedFace t₂' a b c = true) :=
by
  
  have hFilterMem : ∀ {α : Type} {p : α → Prop} {inst : DecidablePred p}
      {s : Finset α} {a : α},
      a ∈ @Finset.filter α p inst s → a ∈ s ∧ p a :=
    fun {_} {_} {inst} {_} {_} h => (@Finset.mem_filter _ _ inst _ _).mp h

  have hNodupMapNe : ∀ {α β : Type} (L : List α) (f : α → β) (a b : α),
      (L.map f).Nodup → a ∈ L → b ∈ L → a ≠ b → f a ≠ f b := by
    intro α β L f a b hNodup ha hb hne hEq
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
    have hi' : i < (L.map f).length := by simpa using hi
    have hj' : j < (L.map f).length := by simpa using hj
    have hMapEq : (L.map f)[i]'hi' = (L.map f)[j]'hj' := by simpa using hEq
    have hij : i = j := (List.Nodup.getElem_inj_iff hNodup).mp hMapEq
    subst hij
    exact hne rfl

  have hSumFour : ∀ {M : Type} [AddCommMonoid M] {m : ℕ}
      (q₀ q₁ q₂ q₃ : Fin m) (s : Finset (Fin m)) (f : Fin m → M),
      q₀ ≠ q₁ → q₀ ≠ q₂ → q₀ ≠ q₃ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      s = {q₀, q₁, q₂, q₃} →
      (∀ q : Fin m, q ∉ s → f q = 0) →
      (∑ q : Fin m, f q) = f q₀ + f q₁ + f q₂ + f q₃ := by
    intro M _ m q₀ q₁ q₂ q₃ s f h01 h02 h03 h12 h13 h23 hs hZero
    have hSub : (∑ q : Fin m, f q) = ∑ q ∈ s, f q :=
      (Finset.sum_subset (Finset.subset_univ s) (fun q _ hq => hZero q hq)).symm
    rw [hSub, hs]
    have hn0 : q₀ ∉ ({q₁, q₂, q₃} : Finset (Fin m)) := by simp [h01, h02, h03]
    have hn1 : q₁ ∉ ({q₂, q₃} : Finset (Fin m)) := by simp [h12, h13]
    have hn2 : q₂ ∉ ({q₃} : Finset (Fin m)) := by simp [h23]
    rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
      Finset.sum_singleton]
    simp only [add_assoc]

  have hCard4Dist : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro m ⟨q₀, q₁, q₂, q₃⟩ h4
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst h
      have hSub : zhTetFinset (q₀, q₀, q₂, q₃) = {q₀, q₂, q₃} := by
        ext z; simp [zhTetFinset]
      have hle : (zhTetFinset (q₀, q₀, q₂, q₃)).card ≤ 3 := hSub ▸ Finset.card_le_three
      omega
    · intro h; subst h
      have hSub : zhTetFinset (q₀, q₁, q₀, q₃) = {q₀, q₁, q₃} := by
        ext z; simp [zhTetFinset]; tauto
      have hle : (zhTetFinset (q₀, q₁, q₀, q₃)).card ≤ 3 := hSub ▸ Finset.card_le_three
      omega
    · intro h; subst h
      have hSub : zhTetFinset (q₀, q₁, q₂, q₀) = {q₀, q₁, q₂} := by
        ext z; simp [zhTetFinset]; tauto
      have hle : (zhTetFinset (q₀, q₁, q₂, q₀)).card ≤ 3 := hSub ▸ Finset.card_le_three
      omega
    · intro h; subst h
      have hSub : zhTetFinset (q₀, q₁, q₁, q₃) = {q₀, q₁, q₃} := by
        ext z; simp [zhTetFinset]
      have hle : (zhTetFinset (q₀, q₁, q₁, q₃)).card ≤ 3 := hSub ▸ Finset.card_le_three
      omega
    · intro h; subst h
      have hSub : zhTetFinset (q₀, q₁, q₂, q₁) = {q₀, q₁, q₂} := by
        ext z; simp [zhTetFinset]; tauto
      have hle : (zhTetFinset (q₀, q₁, q₂, q₁)).card ≤ 3 := hSub ▸ Finset.card_le_three
      omega
    · intro h; subst h
      have hSub : zhTetFinset (q₀, q₁, q₂, q₂) = {q₀, q₁, q₂} := by
        ext z; simp [zhTetFinset]
      have hle : (zhTetFinset (q₀, q₁, q₂, q₂)).card ≤ 3 := hSub ▸ Finset.card_le_three
      omega

  have hFourDist : ∀ {α : Type} (f : α → R3) (q₀ q₁ q₂ q₃ : α),
      det3Vec (f q₁ - f q₀) (f q₂ - f q₀) (f q₃ - f q₀) ≠ 0 →
      q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₀ ≠ q₃ ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ := by
    intro α f q₀ q₁ q₂ q₃ hDet
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hDet <;> subst h <;>
      simp only [det3Vec, PiLp.sub_apply] <;> ring

  have hFaceSign : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m)
      (a b c : Fin m) (x : Fin m → R3),
      zhTetHasOrientedFace t a b c = true →
      ∃ d : Fin m,
        zhTetFinset t = {a, b, c, d} ∧
        det3Vec (x b - x a) (x c - x a) (x d - x a) =
          - det3Vec (x t.2.1 - x t.1) (x t.2.2.1 - x t.1) (x t.2.2.2 - x t.1) := by
    intro m ⟨q₀, q₁, q₂, q₃⟩ a b c x hFace
    unfold zhTetHasOrientedFace zhEvenCycle3 at hFace
    simp only [Bool.or_eq_true, decide_eq_true_iff] at hFace
    rcases hFace with ((h1 | h2) | h3) | h4
    · refine ⟨q₀, ?_⟩
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by ext z; simp [zhTetFinset]; tauto,
               by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨q₁, ?_⟩
      rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by ext z; simp [zhTetFinset]; tauto,
               by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨q₂, ?_⟩
      rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by ext z; simp [zhTetFinset]; tauto,
               by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨q₃, ?_⟩
      rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by ext z; simp [zhTetFinset]; tauto,
               by simp only [det3Vec, PiLp.sub_apply]; ring⟩

  have hEvenDichot : ∀ {m : ℕ} (x y z v₀ v₁ v₂ : Fin m),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      ({x, y, z} : Finset (Fin m)) = {v₀, v₁, v₂} →
      zhEvenCycle3 x y z v₀ v₁ v₂ = true ∨ zhEvenCycle3 x y z v₀ v₂ v₁ = true := by
    intro m x y z v₀ v₁ v₂ hv01 hv02 hv12 hSet
    have hm0 : v₀ ∈ ({x, y, z} : Finset (Fin m)) := by rw [hSet]; simp
    have hm1 : v₁ ∈ ({x, y, z} : Finset (Fin m)) := by rw [hSet]; simp
    have hm2 : v₂ ∈ ({x, y, z} : Finset (Fin m)) := by rw [hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
    unfold zhEvenCycle3
    simp only [decide_eq_true_iff]
    rcases hm0 with rfl | rfl | rfl
    · rcases hm1 with rfl | rfl | rfl
      · exact False.elim (hv01 rfl)
      · rcases hm2 with rfl | rfl | rfl
        · exact False.elim (hv02 rfl)
        · exact False.elim (hv12 rfl)
        · exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
      · rcases hm2 with rfl | rfl | rfl
        · exact False.elim (hv02 rfl)
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact False.elim (hv12 rfl)
    · rcases hm1 with rfl | rfl | rfl
      · rcases hm2 with rfl | rfl | rfl
        · exact False.elim (hv12 rfl)
        · exact False.elim (hv02 rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact False.elim (hv01 rfl)
      · rcases hm2 with rfl | rfl | rfl
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact False.elim (hv02 rfl)
        · exact False.elim (hv12 rfl)
    · rcases hm1 with rfl | rfl | rfl
      · rcases hm2 with rfl | rfl | rfl
        · exact False.elim (hv12 rfl)
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        · exact False.elim (hv02 rfl)
      · rcases hm2 with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        · exact False.elim (hv12 rfl)
        · exact False.elim (hv02 rfl)
      · exact False.elim (hv01 rfl)

  have hFaceDichot : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m)
      (v₀ v₁ v₂ u : Fin m),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      u ∉ ({v₀, v₁, v₂} : Finset (Fin m)) →
      zhTetFinset t = {v₀, v₁, v₂, u} →
      zhTetHasOrientedFace t v₀ v₁ v₂ = true ∨
      zhTetHasOrientedFace t v₀ v₂ v₁ = true := by
    intro m ⟨q₀, q₁, q₂, q₃⟩ v₀ v₁ v₂ u hv01 hv02 hv12 huNot hSet
    have hu0 : u ≠ v₀ := fun h => huNot (by simp [h])
    have hu1 : u ≠ v₁ := fun h => huNot (by simp [h])
    have hu2 : u ≠ v₂ := fun h => huNot (by simp [h])
    have hc4 : (zhTetFinset (q₀, q₁, q₂, q₃)).card = 4 := by
      rw [hSet]
      rw [Finset.card_insert_of_notMem (by simp [hv01, hv02, hu0.symm])]
      rw [Finset.card_insert_of_notMem (by simp [hv12, hu1.symm])]
      rw [Finset.card_insert_of_notMem (by simp [hu2.symm])]
      simp
    rcases hCard4Dist (q₀, q₁, q₂, q₃) hc4 with ⟨hq01, hq02, hq03, hq12, hq13, hq23⟩
    have huMem : u ∈ zhTetFinset (q₀, q₁, q₂, q₃) := by rw [hSet]; simp
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at huMem
    unfold zhTetHasOrientedFace
    simp only [Bool.or_eq_true]
    rcases huMem with rfl | rfl | rfl | rfl
    · have h3 : ({q₁, q₂, q₃} : Finset (Fin m)) = {v₀, v₁, v₂} := by
        ext z
        have hz := iff_of_eq (congrArg (z ∈ ·) hSet)
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        by_cases hzu : z = u
        · subst hzu; simp [hq01, hq02, hq03, hu0, hu1, hu2]
        · tauto
      rcases hEvenDichot q₁ q₂ q₃ v₀ v₁ v₂ hv01 hv02 hv12 h3 with hL | hR
      · exact Or.inl (Or.inl (Or.inl (Or.inl hL)))
      · exact Or.inr (Or.inl (Or.inl (Or.inl hR)))
    · have h3 : ({q₀, q₃, q₂} : Finset (Fin m)) = {v₀, v₁, v₂} := by
        ext z
        have hz := iff_of_eq (congrArg (z ∈ ·) hSet)
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        by_cases hzu : z = u
        · subst hzu; simp [hq01.symm, hq12, hq13, hu0, hu1, hu2]
        · tauto
      rcases hEvenDichot q₀ q₃ q₂ v₀ v₁ v₂ hv01 hv02 hv12 h3 with hL | hR
      · exact Or.inl (Or.inl (Or.inl (Or.inr hL)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hR)))
    · have h3 : ({q₀, q₁, q₃} : Finset (Fin m)) = {v₀, v₁, v₂} := by
        ext z
        have hz := iff_of_eq (congrArg (z ∈ ·) hSet)
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        by_cases hzu : z = u
        · subst hzu; simp [hq02.symm, hq12.symm, hq23, hu0, hu1, hu2]
        · tauto
      rcases hEvenDichot q₀ q₁ q₃ v₀ v₁ v₂ hv01 hv02 hv12 h3 with hL | hR
      · exact Or.inl (Or.inl (Or.inr hL))
      · exact Or.inr (Or.inl (Or.inr hR))
    · have h3 : ({q₀, q₂, q₁} : Finset (Fin m)) = {v₀, v₁, v₂} := by
        ext z
        have hz := iff_of_eq (congrArg (z ∈ ·) hSet)
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        by_cases hzu : z = u
        · subst hzu; simp [hq03.symm, hq13.symm, hq23.symm, hu0, hu1, hu2]
        · tauto
      rcases hEvenDichot q₀ q₂ q₁ v₀ v₁ v₂ hv01 hv02 hv12 h3 with hL | hR
      · exact Or.inl (Or.inr hL)
      · exact Or.inr (Or.inr hR)

  have hDetLinComb : ∀ (A₁ A₂ A₃ u v w : R3),
      det3Vec (u 0 • A₁ + u 1 • A₂ + u 2 • A₃)
              (v 0 • A₁ + v 1 • A₂ + v 2 • A₃)
              (w 0 • A₁ + w 1 • A₂ + w 2 • A₃) =
        det3Vec A₁ A₂ A₃ * det3Vec u v w := by
    intro A₁ A₂ A₃ u v w
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hCramerInt : ∀ (x_a x_b x_c y₁ y₂ : R3),
      det3Vec (x_b - x_a) (x_c - x_a) (y₁ - x_a) < 0 →
      det3Vec (x_b - x_a) (x_c - x_a) (y₂ - x_a) < 0 →
      ∃ (lam₁ lam₂ : Fin 4 → ℝ),
        (∀ j : Fin 4, 0 < lam₁ j) ∧
        (∑ j : Fin 4, lam₁ j = 1) ∧
        (∀ j : Fin 4, 0 < lam₂ j) ∧
        (∑ j : Fin 4, lam₂ j = 1) ∧
        lam₁ 0 • x_a + lam₁ 1 • x_b + lam₁ 2 • x_c + lam₁ 3 • y₁ =
          lam₂ 0 • x_a + lam₂ 1 • x_b + lam₂ 2 • x_c + lam₂ 3 • y₂ := by
    intro x_a x_b x_c y₁ y₂ hD₁ hD₂
    let e₁ : R3 := x_b - x_a
    let e₂ : R3 := x_c - x_a
    let v₁ : R3 := y₁ - x_a
    let v₂ : R3 := y₂ - x_a
    let D₁ : ℝ := det3Vec e₁ e₂ v₁
    let D₂ : ℝ := det3Vec e₁ e₂ v₂
    have hD₁_ne : D₁ ≠ 0 := ne_of_lt hD₁
    let N₁ : ℝ := det3Vec v₂ e₂ v₁
    let N₂ : ℝ := det3Vec e₁ v₂ v₁
    let α₁ : ℝ := N₁ / D₁
    let α₂ : ℝ := N₂ / D₁
    let γ : ℝ := D₂ / D₁
    have hγ_pos : 0 < γ := div_pos_of_neg_of_neg hD₂ hD₁
    have hv₂_eq : ∀ i : Fin 3, α₁ * e₁ i + α₂ * e₂ i + γ * v₁ i = v₂ i := by
      intro i
      apply mul_left_cancel₀ hD₁_ne
      have hMul : D₁ * (α₁ * e₁ i + α₂ * e₂ i + γ * v₁ i) =
          N₁ * e₁ i + N₂ * e₂ i + D₂ * v₁ i := by
        dsimp only [α₁, α₂, γ]
        calc D₁ * ((N₁ / D₁) * e₁ i + (N₂ / D₁) * e₂ i + (D₂ / D₁) * v₁ i)
            = (D₁ * (N₁ / D₁)) * e₁ i + (D₁ * (N₂ / D₁)) * e₂ i +
              (D₁ * (D₂ / D₁)) * v₁ i := by ring
          _ = N₁ * e₁ i + N₂ * e₂ i + D₂ * v₁ i := by
              rw [mul_div_cancel₀ N₁ hD₁_ne, mul_div_cancel₀ N₂ hD₁_ne,
                mul_div_cancel₀ D₂ hD₁_ne]
      rw [hMul]
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl <;> simp only [N₁, N₂, D₁, D₂, det3Vec] <;> ring
    let α₀ : ℝ := 1 - α₁ - α₂ - γ
    have hy₂_eq : ∀ i : Fin 3,
        α₀ * x_a i + α₁ * x_b i + α₂ * x_c i + γ * y₁ i = y₂ i := by
      intro i
      have hi := hv₂_eq i
      dsimp only [e₁, e₂, v₁, v₂] at hi
      simp only [PiLp.sub_apply] at hi
      dsimp only [α₀]
      linarith
    let M : ℝ := 1 + |α₀| + |α₁| + |α₂|
    have hM_ge1 : 1 ≤ M := by
      dsimp only [M]
      linarith [abs_nonneg α₀, abs_nonneg α₁, abs_nonneg α₂]
    have hM_pos : 0 < M := by linarith
    have h4M_pos : 0 < 4 * M := by linarith
    let ε : ℝ := 1 / (4 * M)
    have hε_pos : 0 < ε := one_div_pos.mpr h4M_pos
    have hεM : ε * M = 1 / 4 := by
      dsimp only [ε]
      have h4M_ne : 4 * M ≠ 0 := ne_of_gt h4M_pos
      calc (1 / (4 * M)) * M = (4 * M) * (1 / (4 * M)) / 4 := by ring
        _ = 1 / 4 := by rw [mul_one_div_cancel h4M_ne]
    have hε_le : ε ≤ 1 / 4 := by
      have h1 : ε * 1 ≤ ε * M := mul_le_mul_of_nonneg_left hM_ge1 (le_of_lt hε_pos)
      linarith [hεM]
    have hBound : ∀ c : ℝ, |c| < M → 0 < (1 - ε) / 3 + ε * c := by
      intro c hc
      have hmc : -M < c := by linarith [neg_le_abs c]
      have hmul : ε * (-M) < ε * c := mul_lt_mul_of_pos_left hmc hε_pos
      linarith [hεM, hε_le]
    let lam₁ : Fin 4 → ℝ :=
      ![(1 - ε) / 3 + ε * α₀, (1 - ε) / 3 + ε * α₁, (1 - ε) / 3 + ε * α₂, ε * γ]
    let lam₂ : Fin 4 → ℝ := ![(1 - ε) / 3, (1 - ε) / 3, (1 - ε) / 3, ε]
    refine ⟨lam₁, lam₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj4 with rfl | rfl | rfl | rfl
      · exact hBound α₀ (by dsimp only [M]; linarith [abs_nonneg α₁, abs_nonneg α₂])
      · exact hBound α₁ (by dsimp only [M]; linarith [abs_nonneg α₀, abs_nonneg α₂])
      · exact hBound α₂ (by dsimp only [M]; linarith [abs_nonneg α₀, abs_nonneg α₁])
      · exact mul_pos hε_pos hγ_pos
    · rw [Fin.sum_univ_four]
      dsimp only [lam₁, α₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · intro j
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj4 with rfl | rfl | rfl | rfl <;>
        dsimp only [lam₂] <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        linarith
    · rw [Fin.sum_univ_four]
      simp only [lam₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · ext i
      simp only [lam₁, lam₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination ε * hy₂_eq i

  have hArrPtSignComb2 : ∀ (planes : List (R3 × ℝ)) (p q : R3) (α β : ℝ),
      arrSignLe (arrPtSign planes p) (arrPtSign planes q) →
      0 ≤ α → 0 < β → α + β = 1 →
      arrPtSign planes (α • p + β • q) = arrPtSign planes q := by
    intro planes p q α β hle hα hβ hαβ
    funext i
    have hi := hle i
    unfold arrPtSign at hi ⊢
    dsimp only at hi ⊢
    set pl := planes[i.val]'i.isLt
    have hInner : inner ℝ pl.1 (α • p + β • q) =
        α * inner ℝ pl.1 p + β * inner ℝ pl.1 q := by
      simp only [inner_add_right, inner_smul_right]
    rw [hInner]
    have hUnit : α * pl.2 + β * pl.2 = pl.2 := by linear_combination pl.2 * hαβ
    by_cases hq_lt : inner ℝ pl.1 q < pl.2
    · simp only [hq_lt, ↓reduceIte] at hi ⊢
      have hp_le : inner ℝ pl.1 p ≤ pl.2 := by
        by_contra hp_gt
        push_neg at hp_gt
        have hp_nlt : ¬ inner ℝ pl.1 p < pl.2 := not_lt_of_ge (le_of_lt hp_gt)
        have hp_neq : inner ℝ pl.1 p ≠ pl.2 := ne_of_gt hp_gt
        simp only [hp_nlt, hp_neq, ↓reduceIte] at hi
        rcases hi with h20 | h21
        · exact absurd h20 (by decide)
        · exact absurd h21 (by decide)
      have h1 : α * inner ℝ pl.1 p ≤ α * pl.2 := mul_le_mul_of_nonneg_left hp_le hα
      have h2 : β * inner ℝ pl.1 q < β * pl.2 := mul_lt_mul_of_pos_left hq_lt hβ
      have hCombLt : α * inner ℝ pl.1 p + β * inner ℝ pl.1 q < pl.2 := by linarith
      simp only [hCombLt, ↓reduceIte]
    · simp only [hq_lt, ↓reduceIte] at hi ⊢
      by_cases hq_eq : inner ℝ pl.1 q = pl.2
      · simp only [hq_eq, ↓reduceIte] at hi ⊢
        have hp1 : (if inner ℝ pl.1 p < pl.2 then (0 : Fin 3)
            else if inner ℝ pl.1 p = pl.2 then 1 else 2) = 1 := by
          rcases hi with h | h <;> exact h
        have hp_eq : inner ℝ pl.1 p = pl.2 := by
          by_cases hp_lt : inner ℝ pl.1 p < pl.2
          · simp only [hp_lt, ↓reduceIte] at hp1
            exact absurd hp1 (by decide)
          · simp only [hp_lt, ↓reduceIte] at hp1
            by_cases hp_e : inner ℝ pl.1 p = pl.2
            · exact hp_e
            · simp only [hp_e, ↓reduceIte] at hp1
              exact absurd hp1 (by decide)
        rw [hp_eq, hUnit]
        simp
      · simp only [hq_eq, ↓reduceIte] at hi ⊢
        have hq_gt : pl.2 < inner ℝ pl.1 q :=
          lt_of_le_of_ne (not_lt.mp hq_lt) (Ne.symm hq_eq)
        have hp_ge : pl.2 ≤ inner ℝ pl.1 p := by
          by_contra hp_lt
          push_neg at hp_lt
          simp only [hp_lt, ↓reduceIte] at hi
          rcases hi with h02 | h01
          · exact absurd h02 (by decide)
          · exact absurd h01 (by decide)
        have h1 : α * pl.2 ≤ α * inner ℝ pl.1 p := mul_le_mul_of_nonneg_left hp_ge hα
        have h2 : β * pl.2 < β * inner ℝ pl.1 q := mul_lt_mul_of_pos_left hq_gt hβ
        have hCombGt : pl.2 < α * inner ℝ pl.1 p + β * inner ℝ pl.1 q := by linarith
        simp only [not_lt_of_gt hCombGt, ne_of_gt hCombGt, ↓reduceIte]

  have hPeelTop : ∀ (planes : List (R3 × ℝ))
      (τ τ' : ArrSign planes.length) (p p' : R3) (β β' : ℝ),
      arrPtSign planes (arrBary planes 2 τ) = τ →
      arrPtSign planes (arrBary planes 2 τ') = τ' →
      arrSignLe (arrPtSign planes p) τ →
      arrPtSign planes p ≠ τ →
      arrSignLe (arrPtSign planes p') τ' →
      arrPtSign planes p' ≠ τ' →
      0 < β → β < 1 →
      0 < β' → β' < 1 →
      (1 - β) • p + β • arrBary planes 2 τ = (1 - β') • p' + β' • arrBary planes 2 τ' →
      τ = τ' ∧ β = β' ∧ p = p' := by
    intro planes τ τ' p p' β β' hSignτ hSignτ' hLe hNe hLe' hNe' hβ0 hβ1 hβ'0 hβ'1 hEq
    have hLHS : arrPtSign planes ((1 - β) • p + β • arrBary planes 2 τ) = τ := by
      have h1 := hArrPtSignComb2 planes p (arrBary planes 2 τ) (1 - β) β
        (by rwa [hSignτ]) (by linarith) hβ0 (by ring)
      rwa [hSignτ] at h1
    have hRHS : arrPtSign planes ((1 - β') • p' + β' • arrBary planes 2 τ') = τ' := by
      have h2 := hArrPtSignComb2 planes p' (arrBary planes 2 τ') (1 - β') β'
        (by rwa [hSignτ']) (by linarith) hβ'0 (by ring)
      rwa [hSignτ'] at h2
    have hτEq : τ = τ' := by rw [← hLHS, hEq, hRHS]
    subst hτEq
    have hβEq : β = β' := by
      rcases lt_trichotomy β β' with hlt | heq | hgt
      · exfalso
        have h1β : 0 < 1 - β := by linarith
        have h1β_ne : 1 - β ≠ 0 := ne_of_gt h1β
        let α'' : ℝ := (1 - β') / (1 - β)
        let β'' : ℝ := (β' - β) / (1 - β)
        have hpEq : p = α'' • p' + β'' • arrBary planes 2 τ := by
          ext i
          have hi := congrArg (fun v : R3 => v i) hEq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          apply mul_left_cancel₀ h1β_ne
          have hCancel : (1 - β) * (α'' * p' i + β'' * arrBary planes 2 τ i) =
              (1 - β') * p' i + (β' - β) * arrBary planes 2 τ i := by
            dsimp only [α'', β'']
            calc (1 - β) * (((1 - β') / (1 - β)) * p' i + ((β' - β) / (1 - β)) * arrBary planes 2 τ i)
                = ((1 - β) * ((1 - β') / (1 - β))) * p' i +
                  ((1 - β) * ((β' - β) / (1 - β))) * arrBary planes 2 τ i := by ring
              _ = (1 - β') * p' i + (β' - β) * arrBary planes 2 τ i := by
                  rw [mul_div_cancel₀ _ h1β_ne, mul_div_cancel₀ _ h1β_ne]
          rw [hCancel]
          linarith
        have hSignP : arrPtSign planes p = τ := by
          rw [hpEq]
          have hc := hArrPtSignComb2 planes p' (arrBary planes 2 τ) α'' β''
            (by rwa [hSignτ]) (div_nonneg (by linarith) (le_of_lt h1β))
            (div_pos (by linarith) h1β)
            (by dsimp only [α'', β'']; rw [← add_div, show 1 - β' + (β' - β) = 1 - β by ring,
                  div_self h1β_ne])
          rwa [hSignτ] at hc
        exact hNe hSignP
      · exact heq
      · exfalso
        have h1β' : 0 < 1 - β' := by linarith
        have h1β'_ne : 1 - β' ≠ 0 := ne_of_gt h1β'
        let α'' : ℝ := (1 - β) / (1 - β')
        let β'' : ℝ := (β - β') / (1 - β')
        have hp'Eq : p' = α'' • p + β'' • arrBary planes 2 τ := by
          ext i
          have hi := congrArg (fun v : R3 => v i) hEq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          apply mul_left_cancel₀ h1β'_ne
          have hCancel : (1 - β') * (α'' * p i + β'' * arrBary planes 2 τ i) =
              (1 - β) * p i + (β - β') * arrBary planes 2 τ i := by
            dsimp only [α'', β'']
            calc (1 - β') * (((1 - β) / (1 - β')) * p i + ((β - β') / (1 - β')) * arrBary planes 2 τ i)
                = ((1 - β') * ((1 - β) / (1 - β'))) * p i +
                  ((1 - β') * ((β - β') / (1 - β'))) * arrBary planes 2 τ i := by ring
              _ = (1 - β) * p i + (β - β') * arrBary planes 2 τ i := by
                  rw [mul_div_cancel₀ _ h1β'_ne, mul_div_cancel₀ _ h1β'_ne]
          rw [hCancel]
          linarith
        have hSignP' : arrPtSign planes p' = τ := by
          rw [hp'Eq]
          have hc := hArrPtSignComb2 planes p (arrBary planes 2 τ) α'' β''
            (by rwa [hSignτ]) (div_nonneg (by linarith) (le_of_lt h1β'))
            (div_pos (by linarith) h1β')
            (by dsimp only [α'', β'']; rw [← add_div, show 1 - β + (β - β') = 1 - β' by ring,
                  div_self h1β'_ne])
          rwa [hSignτ] at hc
        exact hNe' hSignP'
    subst hβEq
    refine ⟨rfl, rfl, ?_⟩
    have h1β_ne : 1 - β ≠ 0 := by linarith
    ext i
    have hi := congrArg (fun v : R3 => v i) hEq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ h1β_ne (by linarith)

  
  intro N_W K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ hArr _hTetsNe hNodup_K1 hCard4_K1
    hCoherent_K1 hLocalGlue
  dsimp only [c2aBuildCombMan]
  let N := c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ
  change ∀ t₁' ∈ K₁.tets.attach.flatMap (fun ⟨t, ht⟩ => c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht),
    ∀ t₂' ∈ K₁.tets.attach.flatMap (fun ⟨t, ht⟩ => c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht),
    t₁' ≠ t₂' → ∀ a b c : Fin N,
    ¬ (zhTetHasOrientedFace t₁' a b c = true ∧ zhTetHasOrientedFace t₂' a b c = true)
  intro t₁' ht₁' t₂' ht₂' hne' a b c ⟨hFace₁, hFace₂⟩

  have hGridPlanes := hLocalGlue.2.2.2.2.1
  have hVertOmega := hLocalGlue.2.2.2.2.2.2.2.2.1
  have hIotaOld := hLocalGlue.2.2.2.2.2.2.2.2.2.1
  have hFreeSpec := hLocalGlue.2.2.2.2.2.2.2.2.2.2.2.1
  have hSlot1Spec := hLocalGlue.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSlot2Spec := hLocalGlue.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hLocalGlue

  
  have hVertShell : ∀ (s : Fin K₁.n) (hs : s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1),
      c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ s hs) =
        Pi.single s (1 : ℝ) := by
    intro s hs
    unfold c2aVertPt c2aEmbShell
    rw [Fin.addCases_left]
    simp

  have hVertOld : ∀ v : Fin K₁.n,
      c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
        (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ v) = Pi.single v (1 : ℝ) := by
    intro v
    have h := hIotaOld v
    unfold c2aIotaRef at h
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h
    let q := c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ v
    have hSum : (∑ u : Fin N,
        (Pi.single q (1 : ℝ) : Fin N → ℝ) u • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ u) =
        c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro u _ huq
        simp [Pi.single_eq_of_ne huq]
      · intro hq
        exact False.elim (hq (Finset.mem_univ q))
    rwa [hSum] at h

  
  have hTetEmbedProps : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (zhTetFinset t).card = 4 →
      (∀ u : R3, c2aTetCoordProj t (zhStdTetEmbed K₁.n t u) = u) ∧
      (∀ u ∈ stdTetSet3,
        zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        zhStdTetEmbed K₁.n t (c2aTetCoordProj t w) = w) ∧
      (∀ r : Fin 4,
        c2aStdCorner r ∈ stdTetSet3 ∧
        Pi.single (c2aTetSlot t r) (1 : ℝ) = zhStdTetEmbed K₁.n t (c2aStdCorner r)) := by
    intro t ht4
    rcases hCard4Dist t ht4 with ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      ext i
      fin_cases i <;>
        simp [c2aTetCoordProj, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          hd01.symm, hd02.symm, hd03.symm, hd12, hd12.symm, hd13, hd13.symm, hd23, hd23.symm]
    · intro u hu
      rcases hu with ⟨hu0, hu1, hu2, huSum⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj0 : j = t.1
        · subst hj0; simp [hd01, hd02, hd03]; linarith
        · by_cases hj1 : j = t.2.1
          · subst hj1; simp [hd01.symm, hd12, hd13]; linarith
          · by_cases hj2 : j = t.2.2.1
            · subst hj2; simp [hd02.symm, hd12.symm, hd23]; linarith
            · by_cases hj3 : j = t.2.2.2
              · subst hj3; simp [hd03.symm, hd13.symm, hd23.symm]; linarith
              · simp [hj0, hj1, hj2, hj3]
      · have hZeroOut : ∀ j : Fin K₁.n, j ∉ zhTetFinset t →
            zhStdTetEmbed K₁.n t u j = 0 := by
          intro j hj
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rcases hj with ⟨hj0, hj1, hj2, hj3⟩
          simp [zhStdTetEmbed, zhTetBaryComb, hj0, hj1, hj2, hj3]
        rw [hSumFour t.1 t.2.1 t.2.2.1 t.2.2.2 (zhTetFinset t)
          (zhStdTetEmbed K₁.n t u) hd01 hd02 hd03 hd12 hd13 hd23 rfl hZeroOut]
        simp [zhStdTetEmbed, zhTetBaryComb,
          hd01, hd01.symm, hd02, hd02.symm, hd03, hd03.symm,
          hd12, hd12.symm, hd13, hd13.symm, hd23, hd23.symm]
        ring
      · intro j hj
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rcases hj with ⟨hj0, hj1, hj2, hj3⟩
        simp [zhStdTetEmbed, zhTetBaryComb, hj0, hj1, hj2, hj3]
    · intro w ⟨_, hwSum, hwOut⟩
      have hw4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
        rw [← hSumFour t.1 t.2.1 t.2.2.1 t.2.2.2 (zhTetFinset t) w
          hd01 hd02 hd03 hd12 hd13 hd23 rfl hwOut]
        exact hwSum
      funext j
      simp only [zhStdTetEmbed, zhTetBaryComb, c2aTetCoordProj, LinearMap.coe_mk, AddHom.coe_mk,
        BraidClosure.mkR3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj0 : j = t.1
      · subst hj0
        simp [hd01, hd02, hd03]
        linarith
      · by_cases hj1 : j = t.2.1
        · subst hj1; simp [hd01.symm, hd12, hd13]
        · by_cases hj2 : j = t.2.2.1
          · subst hj2; simp [hd02.symm, hd12.symm, hd23]
          · by_cases hj3 : j = t.2.2.2
            · subst hj3; simp [hd03.symm, hd13.symm, hd23.symm]
            · have hjNot : j ∉ zhTetFinset t := by
                simp [zhTetFinset, hj0, hj1, hj2, hj3]
              rw [hwOut j hjNot]
              simp [hj0, hj1, hj2, hj3]
    · intro r
      fin_cases r <;> refine ⟨?_, ?_⟩
      · simp [c2aStdCorner, stdTetSet3, BraidClosure.mkR3]
      · funext j
        simp [c2aTetSlot, c2aStdCorner, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb]
      · simp [c2aStdCorner, stdTetSet3, BraidClosure.mkR3]
      · funext j
        simp [c2aTetSlot, c2aStdCorner, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb]
      · simp [c2aStdCorner, stdTetSet3, BraidClosure.mkR3]
      · funext j
        simp [c2aTetSlot, c2aStdCorner, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb]
      · simp [c2aStdCorner, stdTetSet3, BraidClosure.mkR3]
      · funext j
        simp [c2aTetSlot, c2aStdCorner, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb]

  have hStdBaryCorner : ∀ r s : Fin 4,
      c2aStdBary (c2aStdCorner r) s = if r = s then 1 else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [c2aStdBary, c2aStdCorner, BraidClosure.mkR3]

  have hStdBaryAff4 : ∀ (c₀ c₁ c₂ c₃ : ℝ) (p₀ p₁ p₂ p₃ : R3) (s : Fin 4),
      c₀ + c₁ + c₂ + c₃ = 1 →
      c2aStdBary (c₀ • p₀ + c₁ • p₁ + c₂ • p₂ + c₃ • p₃) s =
        c₀ * c2aStdBary p₀ s + c₁ * c2aStdBary p₁ s +
        c₂ * c2aStdBary p₂ s + c₃ * c2aStdBary p₃ s := by
    intro c₀ c₁ c₂ c₃ p₀ p₁ p₂ p₃ s hc
    fin_cases s <;>
      simp [c2aStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      linarith

  have hOrientInStdProps : ∀ (x : Fin N → R3) (q₀ q₁ q₂ q₃ : Fin N),
      det3Vec (x q₁ - x q₀) (x q₂ - x q₀) (x q₃ - x q₀) ≠ 0 →
      let t' := c2aOrientInStd (x q₀) (x q₁) (x q₂) (x q₃) (q₀, q₁, q₂, q₃)
      zhTetFinset t' = {q₀, q₁, q₂, q₃} ∧
      0 < det3Vec (x t'.2.1 - x t'.1) (x t'.2.2.1 - x t'.1) (x t'.2.2.2 - x t'.1) := by
    intro x q₀ q₁ q₂ q₃ hNe
    dsimp only [c2aOrientInStd]
    split_ifs with hPos
    · exact ⟨rfl, hPos⟩
    · refine ⟨by
          ext z
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩,
        ?_⟩
      have hNeg : det3Vec (x q₁ - x q₀) (x q₂ - x q₀) (x q₃ - x q₀) < 0 :=
        lt_of_le_of_ne (not_lt.mp hPos) hNe
      have hSwap : det3Vec (x q₂ - x q₀) (x q₁ - x q₀) (x q₃ - x q₀) =
          - det3Vec (x q₁ - x q₀) (x q₂ - x q₀) (x q₃ - x q₀) := by
        simp only [det3Vec]; ring
      linarith

  obtain ⟨xOf, hxOf⟩ :
      ∃ xOf : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin N → R3,
        ∀ t q, xOf t q = c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q) :=
    ⟨fun t q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q), fun _ _ => rfl⟩

  
  have hSingleTet : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      (∀ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
        (∀ q ∈ zhTetFinset t',
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) ∧
          xOf t q ∈ stdTetSet3) ∧
        0 < det3Vec (xOf t t'.2.1 - xOf t t'.1)
              (xOf t t'.2.2.1 - xOf t t'.1) (xOf t t'.2.2.2 - xOf t t'.1)) ∧
      (∀ t₁' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
       ∀ t₂' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
        t₁' ≠ t₂' →
        ∀ z₁ z₂ : Fin N → ℝ,
          z₁ ∈ zhSimplexCarrier N (zhTetFinset t₁') →
          (∀ q ∈ zhTetFinset t₁', 0 < z₁ q) →
          z₂ ∈ zhSimplexCarrier N (zhTetFinset t₂') →
          (∀ q ∈ zhTetFinset t₂', 0 < z₂ q) →
          (∑ q : Fin N, z₁ q • xOf t q) ≠ (∑ q : Fin N, z₂ q • xOf t q)) := by
    intro t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have ht4 : (zhTetFinset t).card = 4 := hCard4_K1 t ht
    rcases hTetEmbedProps t ht4 with ⟨hProjEmbed, hEmbedCarr, _, hCornerProps⟩
    have hSpec_t : ArrPosetDiamondAndCarrierSpec planes_t 2 (2 * M_grid) :=
      hArr planes_t 2 (2 * M_grid) (hGridPlanes t ht ht4)
    have hClosedIff := hSpec_t.2.2.2.2.1
    have hBaryRel := hSpec_t.2.2.2.2.2.2.2.2.2.1
    have hCombBuilder :=
      hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hBarySign : ∀ τ ∈ arrRealizable planes_t 2,
        arrPtSign planes_t (arrBary planes_t 2 τ) = τ :=
      fun τ hτ => (hBaryRel τ hτ).2.2.1.2

    unfold c2aEmitTet
    dsimp only
    split
    · 
      rename_i hS
      let K_t := zhRefTetComb M_grid ℒ t
      let emb_t := c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht hS
      rcases hFreeSpec t ht hS with ⟨hChNe, hChProps, _, hInjEmb⟩
      have hComb := hCombBuilder (zhRefTetChambers M_grid ℒ t) hChNe
        (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
      have hActIff := hComb.1
      have hPosEq : ∀ u : Fin K_t.n,
          arrVertOf planes_t 2 (zhRefTetChambers M_grid ℒ t) u ∈
            arrActiveVerts planes_t 2 (zhRefTetChambers M_grid ℒ t) ∧
          K_t.pos u = arrBary planes_t 2
            (arrVertOf planes_t 2 (zhRefTetChambers M_grid ℒ t) u) := hComb.2.2.2.1
      have hNodupKt : (K_t.tets.map tetFinset).Nodup := hComb.2.2.2.2.2.1
      have hDetKt : ∀ s ∈ K_t.tets,
          0 < det3Vec (K_t.pos s.2.1 - K_t.pos s.1)
                (K_t.pos s.2.2.1 - K_t.pos s.1) (K_t.pos s.2.2.2 - K_t.pos s.1) :=
        hComb.2.2.2.2.2.2.2.1
      have hInjGeomKt : Set.InjOn K_t.geomMap K_t.carrier := hComb.2.2.2.2.2.2.2.2.1
      have hEmbVert : ∀ u : Fin K_t.n,
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (emb_t u) =
            zhStdTetEmbed K₁.n t (K_t.pos u) ∧
          xOf t (emb_t u) = K_t.pos u ∧
          K_t.pos u ∈ stdTetSet3 := by
        intro u
        let wu := zhStdTetEmbed K₁.n t (K_t.pos u)
        have hw_mem : wu ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
        have hVPt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (emb_t u) = wu :=
          hVertOmega wu hw_mem _
        have hxEq : xOf t (emb_t u) = K_t.pos u := by
          rw [hxOf, hVPt, hProjEmbed]
        rcases hPosEq u with ⟨hAct, hPosBary⟩
        rcases (hActIff _).mp hAct with ⟨hReal, τ₃, hτ₃, hLeτ₃⟩
        have hRel_u : K_t.pos u ∈ arrRelInt planes_t 2
            (arrVertOf planes_t 2 (zhRefTetChambers M_grid ℒ t) u) := by
          rw [hPosBary]
          exact (hBaryRel _ hReal).2.2.1
        have hInCl₃ : K_t.pos u ∈ arrClosedFace planes_t 2 τ₃ := by
          rw [hClosedIff τ₃ (hChProps τ₃ hτ₃).1 (K_t.pos u) hRel_u.1, hRel_u.2]
          exact hLeτ₃
        exact ⟨hVPt, hxEq, (hChProps τ₃ hτ₃).2.2.2 hInCl₃⟩
      constructor
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨s, hs, rfl⟩
        refine ⟨?_, ?_⟩
        · intro q hq
          simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨by rw [(hEmbVert s.1).1]; exact hEmbedCarr _ (hEmbVert s.1).2.2,
                   by rw [(hEmbVert s.1).2.1]; exact (hEmbVert s.1).2.2⟩
          · exact ⟨by rw [(hEmbVert s.2.1).1]; exact hEmbedCarr _ (hEmbVert s.2.1).2.2,
                   by rw [(hEmbVert s.2.1).2.1]; exact (hEmbVert s.2.1).2.2⟩
          · exact ⟨by rw [(hEmbVert s.2.2.1).1]; exact hEmbedCarr _ (hEmbVert s.2.2.1).2.2,
                   by rw [(hEmbVert s.2.2.1).2.1]; exact (hEmbVert s.2.2.1).2.2⟩
          · exact ⟨by rw [(hEmbVert s.2.2.2).1]; exact hEmbedCarr _ (hEmbVert s.2.2.2).2.2,
                   by rw [(hEmbVert s.2.2.2).2.1]; exact (hEmbVert s.2.2.2).2.2⟩
        · simp only [zhRefMapTet4]
          rw [(hEmbVert s.1).2.1, (hEmbVert s.2.1).2.1,
              (hEmbVert s.2.2.1).2.1, (hEmbVert s.2.2.2).2.1]
          exact hDetKt s hs
      · intro t₁' ht₁'_m t₂' ht₂'_m hne12 z₁ z₂ hz₁ hz₁_pos hz₂ hz₂_pos hSumEq
        rcases List.mem_map.mp ht₁'_m with ⟨s₁, hs₁, rfl⟩
        rcases List.mem_map.mp ht₂'_m with ⟨s₂, hs₂, rfl⟩
        have hs_ne : s₁ ≠ s₂ := fun h => hne12 (by rw [h])
        have hSet_ne : tetFinset s₁ ≠ tetFinset s₂ :=
          hNodupMapNe K_t.tets tetFinset s₁ s₂ hNodupKt hs₁ hs₂ hs_ne
        have hMapFinset : ∀ s : Fin K_t.n × Fin K_t.n × Fin K_t.n × Fin K_t.n,
            zhTetFinset (zhRefMapTet4 emb_t s) = (tetFinset s).image emb_t := by
          intro s; ext q; simp [zhTetFinset, tetFinset, zhRefMapTet4]
        have hPull : ∀ (s : Fin K_t.n × Fin K_t.n × Fin K_t.n × Fin K_t.n) (hs : s ∈ K_t.tets)
            (z : Fin N → ℝ),
            z ∈ zhSimplexCarrier N (zhTetFinset (zhRefMapTet4 emb_t s)) →
            (∀ q ∈ zhTetFinset (zhRefMapTet4 emb_t s), 0 < z q) →
            let z_loc : Fin K_t.n → ℝ := fun u => z (emb_t u)
            z_loc ∈ K_t.carrier ∧
            K_t.geomMap z_loc = (∑ q : Fin N, z q • xOf t q) ∧
            (∀ u : Fin K_t.n, u ∈ tetFinset s ↔ 0 < z_loc u) := by
          intro s hs z ⟨hz_nn, hz_sum, hz_out⟩ hz_pos
          dsimp only
          have hOutLoc : ∀ u : Fin K_t.n, u ∉ tetFinset s → z (emb_t u) = 0 := by
            intro u hu
            apply hz_out
            rw [hMapFinset, Finset.mem_image]
            rintro ⟨u', hu', hEq⟩
            exact hu (hInjEmb hEq ▸ hu')
          have hSumLoc : (∑ u : Fin K_t.n, z (emb_t u)) = 1 := by
            calc (∑ u : Fin K_t.n, z (emb_t u))
                = ∑ u ∈ tetFinset s, z (emb_t u) :=
                  (Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hOutLoc u hu)).symm
              _ = ∑ q ∈ (tetFinset s).image emb_t, z q :=
                  (Finset.sum_image (fun a _ b _ hab => hInjEmb hab)).symm
              _ = ∑ q ∈ zhTetFinset (zhRefMapTet4 emb_t s), z q := by rw [hMapFinset]
              _ = ∑ q : Fin N, z q :=
                  Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hz_out q hq)
              _ = 1 := hz_sum
          have hGeomEq : K_t.geomMap (fun u => z (emb_t u)) = ∑ q : Fin N, z q • xOf t q := by
            unfold CombMan3.geomMap
            calc (∑ u : Fin K_t.n, z (emb_t u) • K_t.pos u)
                = ∑ u ∈ tetFinset s, z (emb_t u) • K_t.pos u :=
                  (Finset.sum_subset (Finset.subset_univ _)
                    (fun u _ hu => by rw [hOutLoc u hu, zero_smul])).symm
              _ = ∑ u ∈ tetFinset s, z (emb_t u) • xOf t (emb_t u) :=
                  Finset.sum_congr rfl (fun u _ => by rw [(hEmbVert u).2.1])
              _ = ∑ q ∈ (tetFinset s).image emb_t, z q • xOf t q :=
                  (Finset.sum_image (f := fun q => z q • xOf t q)
                    (fun a _ b _ hab => hInjEmb hab)).symm
              _ = ∑ q ∈ zhTetFinset (zhRefMapTet4 emb_t s), z q • xOf t q := by rw [hMapFinset]
              _ = ∑ q : Fin N, z q • xOf t q :=
                  Finset.sum_subset (Finset.subset_univ _)
                    (fun q _ hq => by rw [hz_out q hq, zero_smul])
          refine ⟨⟨s, hs, fun u => hz_nn (emb_t u), hSumLoc, hOutLoc⟩, hGeomEq, ?_⟩
          intro u
          constructor
          · intro hu
            exact hz_pos (emb_t u) (by rw [hMapFinset]; exact Finset.mem_image_of_mem _ hu)
          · intro hpos
            by_contra hu
            linarith [hOutLoc u hu]
        rcases hPull s₁ hs₁ z₁ hz₁ hz₁_pos with ⟨hc₁, hg₁, hsupp₁⟩
        rcases hPull s₂ hs₂ z₂ hz₂ hz₂_pos with ⟨hc₂, hg₂, hsupp₂⟩
        have hzLocEq : (fun u => z₁ (emb_t u)) = (fun u => z₂ (emb_t u)) :=
          hInjGeomKt hc₁ hc₂ (by rw [hg₁, hg₂, hSumEq])
        apply hSet_ne
        ext u
        rw [hsupp₁ u, hsupp₂ u, hzLocEq]

    · 
      rename_i r₀ hS
      rcases hSlot1Spec t ht r₀ hS with ⟨_, _, _, hFl3Spec⟩
      have hr₀ : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀
      have hb₀_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀ =
          zhStdTetEmbed K₁.n t (c2aStdCorner r₀) := by
        rw [hVertShell, (hCornerProps r₀).2]
      have hxb₀ : xOf t b₀ = c2aStdCorner r₀ := by
        rw [hxOf, hb₀_pt, hProjEmbed]
      have hFl3VPts : ∀ (fl : ArrSign planes_t.length × ArrSign planes_t.length ×
            ArrSign planes_t.length) (hfl : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t)
          (hω₀ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ)
          (hω₁ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ)
          (hω₂ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ),
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₀) =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1) ∧
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₁) =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1) ∧
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₂) =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2) := by
        intro fl hfl hω₀ hω₁ hω₂
        let w₀ := zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)
        let w₁ := zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1)
        let w₂ := zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2)
        have hw_mem : ∀ w ∈ [w₀, w₁, w₂], w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        exact ⟨hVertOmega w₀ (hw_mem w₀ (by simp)) hω₀,
               hVertOmega w₁ (hw_mem w₁ (by simp)) hω₁,
               hVertOmega w₂ (hw_mem w₂ (by simp)) hω₂⟩
      have hPeel3 : ∀ (fl₁ fl₂ : ArrSign planes_t.length × ArrSign planes_t.length ×
            ArrSign planes_t.length),
          fl₁ ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t →
          fl₂ ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t →
          ∀ (α₀ α₁ α₂ β₀ β₁ β₂ : ℝ),
            0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
            0 < β₀ → 0 < β₁ → 0 < β₂ → β₀ + β₁ + β₂ = 1 →
            α₀ • arrBary planes_t 2 fl₁.1 + α₁ • arrBary planes_t 2 fl₁.2.1 +
              α₂ • arrBary planes_t 2 fl₁.2.2 =
            β₀ • arrBary planes_t 2 fl₂.1 + β₁ • arrBary planes_t 2 fl₂.2.1 +
              β₂ • arrBary planes_t 2 fl₂.2.2 →
            fl₁ = fl₂ := by
        intro fl₁ fl₂ hfl₁ hfl₂ α₀ α₁ α₂ β₀ β₁ β₂ hα0 hα1 hα2 hαs hβ0 hβ1 hβ2 hβs hCombEq
        unfold c2aFlags3 at hfl₁ hfl₂
        rcases (hFilterMem hfl₁).2 with
          ⟨hr10, hr11, hch12, hrk10, hrk11, hle101, hle112⟩
        rcases (hFilterMem hfl₂).2 with
          ⟨hr20, hr21, hch22, hrk20, hrk21, hle201, hle212⟩
        unfold c2aCh2 at hch12 hch22
        rcases hFilterMem hch12 with ⟨hr12, hrk12, _⟩
        rcases hFilterMem hch22 with ⟨hr22, hrk22, _⟩
        have h1α2 : 0 < 1 - α₂ := by linarith
        have h1β2 : 0 < 1 - β₂ := by linarith
        have h1α2_ne : 1 - α₂ ≠ 0 := ne_of_gt h1α2
        have h1β2_ne : 1 - β₂ ≠ 0 := ne_of_gt h1β2
        let p₁ : R3 := (α₀ / (1 - α₂)) • arrBary planes_t 2 fl₁.1 +
          (α₁ / (1 - α₂)) • arrBary planes_t 2 fl₁.2.1
        let p₂ : R3 := (β₀ / (1 - β₂)) • arrBary planes_t 2 fl₂.1 +
          (β₁ / (1 - β₂)) • arrBary planes_t 2 fl₂.2.1
        have hp₁_sign : arrPtSign planes_t p₁ = fl₁.2.1 := by
          have hc := hArrPtSignComb2 planes_t (arrBary planes_t 2 fl₁.1)
            (arrBary planes_t 2 fl₁.2.1) (α₀ / (1 - α₂)) (α₁ / (1 - α₂))
            (by rw [hBarySign _ hr10, hBarySign _ hr11]; exact hle101)
            (div_nonneg (le_of_lt hα0) (le_of_lt h1α2)) (div_pos hα1 h1α2)
            (by rw [← add_div, show α₀ + α₁ = 1 - α₂ by linarith, div_self h1α2_ne])
          rwa [hBarySign _ hr11] at hc
        have hp₂_sign : arrPtSign planes_t p₂ = fl₂.2.1 := by
          have hc := hArrPtSignComb2 planes_t (arrBary planes_t 2 fl₂.1)
            (arrBary planes_t 2 fl₂.2.1) (β₀ / (1 - β₂)) (β₁ / (1 - β₂))
            (by rw [hBarySign _ hr20, hBarySign _ hr21]; exact hle201)
            (div_nonneg (le_of_lt hβ0) (le_of_lt h1β2)) (div_pos hβ1 h1β2)
            (by rw [← add_div, show β₀ + β₁ = 1 - β₂ by linarith, div_self h1β2_ne])
          rwa [hBarySign _ hr21] at hc
        have hRewr : (1 - α₂) • p₁ + α₂ • arrBary planes_t 2 fl₁.2.2 =
            (1 - β₂) • p₂ + β₂ • arrBary planes_t 2 fl₂.2.2 := by
          have hL : (1 - α₂) • p₁ =
              α₀ • arrBary planes_t 2 fl₁.1 + α₁ • arrBary planes_t 2 fl₁.2.1 := by
            ext i
            dsimp only [p₁]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc (1 - α₂) * ((α₀ / (1 - α₂)) * arrBary planes_t 2 fl₁.1 i +
                  (α₁ / (1 - α₂)) * arrBary planes_t 2 fl₁.2.1 i)
                = ((1 - α₂) * (α₀ / (1 - α₂))) * arrBary planes_t 2 fl₁.1 i +
                  ((1 - α₂) * (α₁ / (1 - α₂))) * arrBary planes_t 2 fl₁.2.1 i := by ring
              _ = α₀ * arrBary planes_t 2 fl₁.1 i + α₁ * arrBary planes_t 2 fl₁.2.1 i := by
                  rw [mul_div_cancel₀ _ h1α2_ne, mul_div_cancel₀ _ h1α2_ne]
          have hR : (1 - β₂) • p₂ =
              β₀ • arrBary planes_t 2 fl₂.1 + β₁ • arrBary planes_t 2 fl₂.2.1 := by
            ext i
            dsimp only [p₂]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc (1 - β₂) * ((β₀ / (1 - β₂)) * arrBary planes_t 2 fl₂.1 i +
                  (β₁ / (1 - β₂)) * arrBary planes_t 2 fl₂.2.1 i)
                = ((1 - β₂) * (β₀ / (1 - β₂))) * arrBary planes_t 2 fl₂.1 i +
                  ((1 - β₂) * (β₁ / (1 - β₂))) * arrBary planes_t 2 fl₂.2.1 i := by ring
              _ = β₀ * arrBary planes_t 2 fl₂.1 i + β₁ * arrBary planes_t 2 fl₂.2.1 i := by
                  rw [mul_div_cancel₀ _ h1β2_ne, mul_div_cancel₀ _ h1β2_ne]
          rw [hL, hR, hCombEq]
        rcases hPeelTop planes_t fl₁.2.2 fl₂.2.2 p₁ p₂ α₂ β₂
            (hBarySign _ hr12) (hBarySign _ hr22)
            (by rw [hp₁_sign]; exact hle112)
            (by rw [hp₁_sign]; intro h
                have hR := congrArg (arrRank (zhRefTetPlanes M_grid ℒ t)) h
                rw [hrk11, hrk12] at hR; omega)
            (by rw [hp₂_sign]; exact hle212)
            (by rw [hp₂_sign]; intro h
                have hR := congrArg (arrRank (zhRefTetPlanes M_grid ℒ t)) h
                rw [hrk21, hrk22] at hR; omega)
            hα2 (by linarith) hβ2 (by linarith) hRewr with ⟨heq2, _, hpEq⟩
        have hRewr2 : (1 - α₁ / (1 - α₂)) • arrBary planes_t 2 fl₁.1 +
            (α₁ / (1 - α₂)) • arrBary planes_t 2 fl₁.2.1 =
            (1 - β₁ / (1 - β₂)) • arrBary planes_t 2 fl₂.1 +
            (β₁ / (1 - β₂)) • arrBary planes_t 2 fl₂.2.1 := by
          have hc1 : 1 - α₁ / (1 - α₂) = α₀ / (1 - α₂) := by
            rw [sub_div' h1α2_ne]; congr 1; linarith
          have hc2 : 1 - β₁ / (1 - β₂) = β₀ / (1 - β₂) := by
            rw [sub_div' h1β2_ne]; congr 1; linarith
          rw [hc1, hc2]
          exact hpEq
        rcases hPeelTop planes_t fl₁.2.1 fl₂.2.1 (arrBary planes_t 2 fl₁.1)
            (arrBary planes_t 2 fl₂.1) (α₁ / (1 - α₂)) (β₁ / (1 - β₂))
            (hBarySign _ hr11) (hBarySign _ hr21)
            (by rw [hBarySign _ hr10]; exact hle101)
            (by rw [hBarySign _ hr10]; intro h
                have hR := congrArg (arrRank (zhRefTetPlanes M_grid ℒ t)) h
                rw [hrk10, hrk11] at hR; omega)
            (by rw [hBarySign _ hr20]; exact hle201)
            (by rw [hBarySign _ hr20]; intro h
                have hR := congrArg (arrRank (zhRefTetPlanes M_grid ℒ t)) h
                rw [hrk20, hrk21] at hR; omega)
            (div_pos hα1 h1α2) ((div_lt_one h1α2).mpr (by linarith))
            (div_pos hβ1 h1β2) ((div_lt_one h1β2).mpr (by linarith)) hRewr2
          with ⟨heq1, _, hu0Eq⟩
        have heq0 : fl₁.1 = fl₂.1 := by
          rw [← hBarySign _ hr10, hu0Eq, hBarySign _ hr20]
        exact Prod.ext heq0 (Prod.ext heq1 heq2)
      have hSubTet2 : ∀ (fl : ArrSign planes_t.length × ArrSign planes_t.length ×
            ArrSign planes_t.length) (hfl : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t)
          (hω₀ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ)
          (hω₁ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ)
          (hω₂ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ),
          let v₀ : Fin N := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₀
          let v₁ : Fin N := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₁
          let v₂ : Fin N := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₂
          let t_fl := c2aOrientInStd (c2aStdCorner r₀) (arrBary planes_t 2 fl.1)
            (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2) (b₀, v₀, v₁, v₂)
          ((∀ q ∈ zhTetFinset t_fl,
              c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) ∧
              xOf t q ∈ stdTetSet3) ∧
            0 < det3Vec (xOf t t_fl.2.1 - xOf t t_fl.1)
                  (xOf t t_fl.2.2.1 - xOf t t_fl.1) (xOf t t_fl.2.2.2 - xOf t t_fl.1)) ∧
          (∀ z : Fin N → ℝ,
            z ∈ zhSimplexCarrier N (zhTetFinset t_fl) →
            (∀ q ∈ zhTetFinset t_fl, 0 < z q) →
            ∃ (c₀ c₁ c₂ : ℝ),
              0 < z b₀ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
              z b₀ + c₀ + c₁ + c₂ = 1 ∧
              c2aStdBary (∑ q : Fin N, z q • xOf t q) r₀ = z b₀ ∧
              (∑ q : Fin N, z q • xOf t q) =
                z b₀ • c2aStdCorner r₀ +
                c₀ • arrBary planes_t 2 fl.1 +
                c₁ • arrBary planes_t 2 fl.2.1 +
                c₂ • arrBary planes_t 2 fl.2.2) := by
        intro fl hfl hω₀ hω₁ hω₂ v₀ v₁ v₂ t_fl
        rcases hFl3Spec fl hfl with ⟨hu0F, hu1F, hu2F, hDetNe⟩
        rcases hFl3VPts fl hfl hω₀ hω₁ hω₂ with ⟨hv0_pt, hv1_pt, hv2_pt⟩
        have hxv0 : xOf t v₀ = arrBary planes_t 2 fl.1 := by rw [hxOf, hv0_pt, hProjEmbed]
        have hxv1 : xOf t v₁ = arrBary planes_t 2 fl.2.1 := by rw [hxOf, hv1_pt, hProjEmbed]
        have hxv2 : xOf t v₂ = arrBary planes_t 2 fl.2.2 := by rw [hxOf, hv2_pt, hProjEmbed]
        have hDetX : det3Vec (xOf t v₀ - xOf t b₀) (xOf t v₁ - xOf t b₀)
            (xOf t v₂ - xOf t b₀) ≠ 0 := by
          rwa [hxb₀, hxv0, hxv1, hxv2]
        have hOr := hOrientInStdProps (xOf t) b₀ v₀ v₁ v₂ hDetX
        dsimp only at hOr
        rw [hxb₀, hxv0, hxv1, hxv2] at hOr
        have hSetEq : zhTetFinset t_fl = {b₀, v₀, v₁, v₂} := hOr.1
        constructor
        · refine ⟨?_, hOr.2⟩
          intro q hq
          rw [hSetEq] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨by rw [hb₀_pt]; exact hEmbedCarr _ (hCornerProps r₀).1,
                   by rw [hxb₀]; exact (hCornerProps r₀).1⟩
          · exact ⟨by rw [hv0_pt]; exact hEmbedCarr _ hu0F.1,
                   by rw [hxv0]; exact hu0F.1⟩
          · exact ⟨by rw [hv1_pt]; exact hEmbedCarr _ hu1F.1,
                   by rw [hxv1]; exact hu1F.1⟩
          · exact ⟨by rw [hv2_pt]; exact hEmbedCarr _ hu2F.1,
                   by rw [hxv2]; exact hu2F.1⟩
        · intro z ⟨_, hz_sum, hz_out⟩ hz_pos
          rcases hFourDist (xOf t) b₀ v₀ v₁ v₂ hDetX with ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩
          have hSumZ : z b₀ + z v₀ + z v₁ + z v₂ = 1 := by
            rw [← hSumFour b₀ v₀ v₁ v₂ (zhTetFinset t_fl) z
              hd01 hd02 hd03 hd12 hd13 hd23 hSetEq hz_out]
            exact hz_sum
          have hSumPt : (∑ q : Fin N, z q • xOf t q) =
              z b₀ • c2aStdCorner r₀ + z v₀ • arrBary planes_t 2 fl.1 +
              z v₁ • arrBary planes_t 2 fl.2.1 + z v₂ • arrBary planes_t 2 fl.2.2 := by
            rw [hSumFour b₀ v₀ v₁ v₂ (zhTetFinset t_fl) (fun q => z q • xOf t q)
              hd01 hd02 hd03 hd12 hd13 hd23 hSetEq
              (fun q hq => by rw [hz_out q hq, zero_smul])]
            rw [hxb₀, hxv0, hxv1, hxv2]
          have hBaryR0 : c2aStdBary (∑ q : Fin N, z q • xOf t q) r₀ = z b₀ := by
            rw [hSumPt, hStdBaryAff4 _ _ _ _ _ _ _ _ r₀ hSumZ,
              hStdBaryCorner r₀ r₀, if_pos rfl, hu0F.2, hu1F.2, hu2F.2]
            ring
          exact ⟨z v₀, z v₁, z v₂,
            hz_pos b₀ (by rw [hSetEq]; simp),
            hz_pos v₀ (by rw [hSetEq]; simp),
            hz_pos v₁ (by rw [hSetEq]; simp),
            hz_pos v₂ (by rw [hSetEq]; simp),
            hSumZ, hBaryR0, hSumPt⟩
      constructor
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, rfl⟩
        exact (hSubTet2 fl hfl _ _ _).1
      · intro t₁' ht₁'_m t₂' ht₂'_m hne12 z₁ z₂ hz₁ hz₁_pos hz₂ hz₂_pos hSumEq
        rcases List.mem_map.mp ht₁'_m with ⟨⟨fl₁, hfl₁⟩, _, rfl⟩
        rcases List.mem_map.mp ht₂'_m with ⟨⟨fl₂, hfl₂⟩, _, rfl⟩
        have hfl_ne : fl₁ ≠ fl₂ := fun h => hne12 (by subst h; rfl)
        rcases (hSubTet2 fl₁ hfl₁ _ _ _).2 z₁ hz₁ hz₁_pos with
          ⟨c10, c11, c12, hzb1, hc10, hc11, hc12, hsum1, hbary1, hpt1⟩
        rcases (hSubTet2 fl₂ hfl₂ _ _ _).2 z₂ hz₂ hz₂_pos with
          ⟨c20, c21, c22, hzb2, hc20, hc21, hc22, hsum2, hbary2, hpt2⟩
        have hzb_eq : z₁ b₀ = z₂ b₀ := by rw [← hbary1, hSumEq, hbary2]
        have hRem_pos : 0 < 1 - z₁ b₀ := by linarith
        have hRem_ne : 1 - z₁ b₀ ≠ 0 := ne_of_gt hRem_pos
        have hRescaled :
            (c10 / (1 - z₁ b₀)) • arrBary planes_t 2 fl₁.1 +
            (c11 / (1 - z₁ b₀)) • arrBary planes_t 2 fl₁.2.1 +
            (c12 / (1 - z₁ b₀)) • arrBary planes_t 2 fl₁.2.2 =
            (c20 / (1 - z₁ b₀)) • arrBary planes_t 2 fl₂.1 +
            (c21 / (1 - z₁ b₀)) • arrBary planes_t 2 fl₂.2.1 +
            (c22 / (1 - z₁ b₀)) • arrBary planes_t 2 fl₂.2.2 := by
          ext i
          have hi := congrArg (fun v : R3 => v i) (hpt1.symm.trans (hSumEq.trans hpt2))
          rw [hzb_eq] at hi ⊢
          have hRem2_ne : 1 - z₂ b₀ ≠ 0 := hzb_eq ▸ hRem_ne
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          apply mul_left_cancel₀ hRem2_ne
          have hL : (1 - z₂ b₀) * ((c10 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₁.1 i +
              (c11 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₁.2.1 i +
              (c12 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₁.2.2 i) =
              c10 * arrBary planes_t 2 fl₁.1 i + c11 * arrBary planes_t 2 fl₁.2.1 i +
              c12 * arrBary planes_t 2 fl₁.2.2 i := by
            calc (1 - z₂ b₀) * ((c10 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₁.1 i +
                  (c11 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₁.2.1 i +
                  (c12 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₁.2.2 i)
                = ((1 - z₂ b₀) * (c10 / (1 - z₂ b₀))) * arrBary planes_t 2 fl₁.1 i +
                  ((1 - z₂ b₀) * (c11 / (1 - z₂ b₀))) * arrBary planes_t 2 fl₁.2.1 i +
                  ((1 - z₂ b₀) * (c12 / (1 - z₂ b₀))) * arrBary planes_t 2 fl₁.2.2 i := by ring
              _ = _ := by
                  rw [mul_div_cancel₀ _ hRem2_ne, mul_div_cancel₀ _ hRem2_ne,
                    mul_div_cancel₀ _ hRem2_ne]
          have hR : (1 - z₂ b₀) * ((c20 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₂.1 i +
              (c21 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₂.2.1 i +
              (c22 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₂.2.2 i) =
              c20 * arrBary planes_t 2 fl₂.1 i + c21 * arrBary planes_t 2 fl₂.2.1 i +
              c22 * arrBary planes_t 2 fl₂.2.2 i := by
            calc (1 - z₂ b₀) * ((c20 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₂.1 i +
                  (c21 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₂.2.1 i +
                  (c22 / (1 - z₂ b₀)) * arrBary planes_t 2 fl₂.2.2 i)
                = ((1 - z₂ b₀) * (c20 / (1 - z₂ b₀))) * arrBary planes_t 2 fl₂.1 i +
                  ((1 - z₂ b₀) * (c21 / (1 - z₂ b₀))) * arrBary planes_t 2 fl₂.2.1 i +
                  ((1 - z₂ b₀) * (c22 / (1 - z₂ b₀))) * arrBary planes_t 2 fl₂.2.2 i := by ring
              _ = _ := by
                  rw [mul_div_cancel₀ _ hRem2_ne, mul_div_cancel₀ _ hRem2_ne,
                    mul_div_cancel₀ _ hRem2_ne]
          rw [hL, hR]
          linarith
        exact hfl_ne (hPeel3 fl₁ fl₂ hfl₁ hfl₂
          (c10 / (1 - z₁ b₀)) (c11 / (1 - z₁ b₀)) (c12 / (1 - z₁ b₀))
          (c20 / (1 - z₁ b₀)) (c21 / (1 - z₁ b₀)) (c22 / (1 - z₁ b₀))
          (div_pos hc10 hRem_pos) (div_pos hc11 hRem_pos) (div_pos hc12 hRem_pos)
          (by rw [← add_div, ← add_div, show c10 + c11 + c12 = 1 - z₁ b₀ by linarith,
                div_self hRem_ne])
          (div_pos hc20 hRem_pos) (div_pos hc21 hRem_pos) (div_pos hc22 hRem_pos)
          (by rw [← add_div, ← add_div, show c20 + c21 + c22 = 1 - z₁ b₀ by linarith,
                div_self hRem_ne])
          hRescaled)

    · 
      rename_i r₀ r₁ hS
      rcases hSlot2Spec t ht r₀ r₁ hS with ⟨_, _, _, hFl2Spec⟩
      have hr01_ne : r₀ ≠ r₁ := by
        have hNodupS : (c2aSSlots K₁ v_r2_1 v_r3_1 t).Nodup :=
          List.Nodup.filter _ (List.nodup_finRange 4)
        rw [hS] at hNodupS
        exact (List.nodup_cons.mp hNodupS).1 |> List.ne_of_not_mem_cons
      have hr₀ : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁ : c2aTetSlot t r₁ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₁ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀
      let b₁ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁
      have hb₀_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀ =
          zhStdTetEmbed K₁.n t (c2aStdCorner r₀) := by
        rw [hVertShell, (hCornerProps r₀).2]
      have hb₁_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₁ =
          zhStdTetEmbed K₁.n t (c2aStdCorner r₁) := by
        rw [hVertShell, (hCornerProps r₁).2]
      have hxb₀ : xOf t b₀ = c2aStdCorner r₀ := by rw [hxOf, hb₀_pt, hProjEmbed]
      have hxb₁ : xOf t b₁ = c2aStdCorner r₁ := by rw [hxOf, hb₁_pt, hProjEmbed]
      have hFl2VPts : ∀ (fl : ArrSign planes_t.length × ArrSign planes_t.length)
          (hfl : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t)
          (hω₀ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ)
          (hω₁ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ),
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₀) =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1) ∧
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₁) =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2) := by
        intro fl hfl hω₀ hω₁
        let w₀ := zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)
        let w₁ := zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2)
        have hw_mem : ∀ w ∈ [w₀, w₁], w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        exact ⟨hVertOmega w₀ (hw_mem w₀ (by simp)) hω₀,
               hVertOmega w₁ (hw_mem w₁ (by simp)) hω₁⟩
      have hSubTet3 : ∀ (fl : ArrSign planes_t.length × ArrSign planes_t.length)
          (hfl : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t)
          (hω₀ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ)
          (hω₁ : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2)) ∈
            c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ),
          let v₀ : Fin N := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₀
          let v₁ : Fin N := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hω₁
          let t_fl := c2aOrientInStd (c2aStdCorner r₀) (c2aStdCorner r₁)
            (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2) (b₀, b₁, v₀, v₁)
          ((∀ q ∈ zhTetFinset t_fl,
              c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) ∧
              xOf t q ∈ stdTetSet3) ∧
            0 < det3Vec (xOf t t_fl.2.1 - xOf t t_fl.1)
                  (xOf t t_fl.2.2.1 - xOf t t_fl.1) (xOf t t_fl.2.2.2 - xOf t t_fl.1)) ∧
          (∀ z : Fin N → ℝ,
            z ∈ zhSimplexCarrier N (zhTetFinset t_fl) →
            (∀ q ∈ zhTetFinset t_fl, 0 < z q) →
            ∃ (c₀ c₁ : ℝ),
              0 < z b₀ ∧ 0 < z b₁ ∧ 0 < c₀ ∧ 0 < c₁ ∧
              z b₀ + z b₁ + c₀ + c₁ = 1 ∧
              c2aStdBary (∑ q : Fin N, z q • xOf t q) r₀ = z b₀ ∧
              c2aStdBary (∑ q : Fin N, z q • xOf t q) r₁ = z b₁ ∧
              (∑ q : Fin N, z q • xOf t q) =
                z b₀ • c2aStdCorner r₀ + z b₁ • c2aStdCorner r₁ +
                c₀ • arrBary planes_t 2 fl.1 + c₁ • arrBary planes_t 2 fl.2) := by
        intro fl hfl hω₀ hω₁ v₀ v₁ t_fl
        rcases hFl2Spec fl hfl with ⟨hu0E, hu1E, hDetNe⟩
        rcases hFl2VPts fl hfl hω₀ hω₁ with ⟨hv0_pt, hv1_pt⟩
        have hxv0 : xOf t v₀ = arrBary planes_t 2 fl.1 := by rw [hxOf, hv0_pt, hProjEmbed]
        have hxv1 : xOf t v₁ = arrBary planes_t 2 fl.2 := by rw [hxOf, hv1_pt, hProjEmbed]
        have hDetX : det3Vec (xOf t b₁ - xOf t b₀) (xOf t v₀ - xOf t b₀)
            (xOf t v₁ - xOf t b₀) ≠ 0 := by
          rwa [hxb₀, hxb₁, hxv0, hxv1]
        have hOr := hOrientInStdProps (xOf t) b₀ b₁ v₀ v₁ hDetX
        dsimp only at hOr
        rw [hxb₀, hxb₁, hxv0, hxv1] at hOr
        have hSetEq : zhTetFinset t_fl = {b₀, b₁, v₀, v₁} := hOr.1
        constructor
        · refine ⟨?_, hOr.2⟩
          intro q hq
          rw [hSetEq] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨by rw [hb₀_pt]; exact hEmbedCarr _ (hCornerProps r₀).1,
                   by rw [hxb₀]; exact (hCornerProps r₀).1⟩
          · exact ⟨by rw [hb₁_pt]; exact hEmbedCarr _ (hCornerProps r₁).1,
                   by rw [hxb₁]; exact (hCornerProps r₁).1⟩
          · exact ⟨by rw [hv0_pt]; exact hEmbedCarr _ hu0E.1,
                   by rw [hxv0]; exact hu0E.1⟩
          · exact ⟨by rw [hv1_pt]; exact hEmbedCarr _ hu1E.1,
                   by rw [hxv1]; exact hu1E.1⟩
        · intro z ⟨_, hz_sum, hz_out⟩ hz_pos
          rcases hFourDist (xOf t) b₀ b₁ v₀ v₁ hDetX with ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩
          have hSumZ : z b₀ + z b₁ + z v₀ + z v₁ = 1 := by
            rw [← hSumFour b₀ b₁ v₀ v₁ (zhTetFinset t_fl) z
              hd01 hd02 hd03 hd12 hd13 hd23 hSetEq hz_out]
            exact hz_sum
          have hSumPt : (∑ q : Fin N, z q • xOf t q) =
              z b₀ • c2aStdCorner r₀ + z b₁ • c2aStdCorner r₁ +
              z v₀ • arrBary planes_t 2 fl.1 + z v₁ • arrBary planes_t 2 fl.2 := by
            rw [hSumFour b₀ b₁ v₀ v₁ (zhTetFinset t_fl) (fun q => z q • xOf t q)
              hd01 hd02 hd03 hd12 hd13 hd23 hSetEq
              (fun q hq => by rw [hz_out q hq, zero_smul])]
            rw [hxb₀, hxb₁, hxv0, hxv1]
          have hBaryR0 : c2aStdBary (∑ q : Fin N, z q • xOf t q) r₀ = z b₀ := by
            rw [hSumPt, hStdBaryAff4 _ _ _ _ _ _ _ _ r₀ hSumZ,
              hStdBaryCorner r₀ r₀, if_pos rfl,
              hStdBaryCorner r₁ r₀, if_neg hr01_ne.symm, hu0E.2.1, hu1E.2.1]
            ring
          have hBaryR1 : c2aStdBary (∑ q : Fin N, z q • xOf t q) r₁ = z b₁ := by
            rw [hSumPt, hStdBaryAff4 _ _ _ _ _ _ _ _ r₁ hSumZ,
              hStdBaryCorner r₀ r₁, if_neg hr01_ne,
              hStdBaryCorner r₁ r₁, if_pos rfl, hu0E.2.2, hu1E.2.2]
            ring
          exact ⟨z v₀, z v₁,
            hz_pos b₀ (by rw [hSetEq]; simp),
            hz_pos b₁ (by rw [hSetEq]; simp),
            hz_pos v₀ (by rw [hSetEq]; simp),
            hz_pos v₁ (by rw [hSetEq]; simp),
            hSumZ, hBaryR0, hBaryR1, hSumPt⟩
      constructor
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, rfl⟩
        exact (hSubTet3 fl hfl _ _).1
      · intro t₁' ht₁'_m t₂' ht₂'_m hne12 z₁ z₂ hz₁ hz₁_pos hz₂ hz₂_pos hSumEq
        rcases List.mem_map.mp ht₁'_m with ⟨⟨fl₁, hfl₁⟩, _, rfl⟩
        rcases List.mem_map.mp ht₂'_m with ⟨⟨fl₂, hfl₂⟩, _, rfl⟩
        have hfl_ne : fl₁ ≠ fl₂ := fun h => hne12 (by subst h; rfl)
        rcases (hSubTet3 fl₁ hfl₁ _ _).2 z₁ hz₁ hz₁_pos with
          ⟨c10, c11, _, _, hc10, hc11, hsum1, hb10, hb11, hpt1⟩
        rcases (hSubTet3 fl₂ hfl₂ _ _).2 z₂ hz₂ hz₂_pos with
          ⟨c20, c21, _, _, hc20, hc21, hsum2, hb20, hb21, hpt2⟩
        have hzb0_eq : z₁ b₀ = z₂ b₀ := by rw [← hb10, hSumEq, hb20]
        have hzb1_eq : z₁ b₁ = z₂ b₁ := by rw [← hb11, hSumEq, hb21]
        have hRem_pos : 0 < 1 - z₁ b₀ - z₁ b₁ := by linarith
        have hRem_ne : 1 - z₁ b₀ - z₁ b₁ ≠ 0 := ne_of_gt hRem_pos
        let S := 1 - z₁ b₀ - z₁ b₁
        have hRescaled2 :
            (1 - c11 / S) • arrBary planes_t 2 fl₁.1 + (c11 / S) • arrBary planes_t 2 fl₁.2 =
            (1 - c21 / S) • arrBary planes_t 2 fl₂.1 + (c21 / S) • arrBary planes_t 2 fl₂.2 := by
          have hc1_eq : 1 - c11 / S = c10 / S := by
            rw [sub_div' hRem_ne]; congr 1; linarith
          have hc2_eq : 1 - c21 / S = c20 / S := by
            rw [sub_div' hRem_ne]; congr 1; linarith
          rw [hc1_eq, hc2_eq]
          ext i
          have hi := congrArg (fun v : R3 => v i) (hpt1.symm.trans (hSumEq.trans hpt2))
          rw [hzb0_eq, hzb1_eq] at hi
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          apply mul_left_cancel₀ hRem_ne
          have hL : S * ((c10 / S) * arrBary planes_t 2 fl₁.1 i +
              (c11 / S) * arrBary planes_t 2 fl₁.2 i) =
              c10 * arrBary planes_t 2 fl₁.1 i + c11 * arrBary planes_t 2 fl₁.2 i := by
            calc S * ((c10 / S) * arrBary planes_t 2 fl₁.1 i +
                  (c11 / S) * arrBary planes_t 2 fl₁.2 i)
                = (S * (c10 / S)) * arrBary planes_t 2 fl₁.1 i +
                  (S * (c11 / S)) * arrBary planes_t 2 fl₁.2 i := by ring
              _ = _ := by rw [mul_div_cancel₀ _ hRem_ne, mul_div_cancel₀ _ hRem_ne]
          have hR : S * ((c20 / S) * arrBary planes_t 2 fl₂.1 i +
              (c21 / S) * arrBary planes_t 2 fl₂.2 i) =
              c20 * arrBary planes_t 2 fl₂.1 i + c21 * arrBary planes_t 2 fl₂.2 i := by
            calc S * ((c20 / S) * arrBary planes_t 2 fl₂.1 i +
                  (c21 / S) * arrBary planes_t 2 fl₂.2 i)
                = (S * (c20 / S)) * arrBary planes_t 2 fl₂.1 i +
                  (S * (c21 / S)) * arrBary planes_t 2 fl₂.2 i := by ring
              _ = _ := by rw [mul_div_cancel₀ _ hRem_ne, mul_div_cancel₀ _ hRem_ne]
          rw [hL, hR]
          linarith
        have hfl₁_in := hfl₁
        have hfl₂_in := hfl₂
        unfold c2aFlags2 at hfl₁_in hfl₂_in
        rcases (hFilterMem hfl₁_in).2 with ⟨hr10, hch11, hrk10, hle101⟩
        rcases (hFilterMem hfl₂_in).2 with ⟨hr20, hch21, hrk20, hle201⟩
        unfold c2aCh1 at hch11 hch21
        rcases hFilterMem hch11 with ⟨hr11, hrk11, _⟩
        rcases hFilterMem hch21 with ⟨hr21, hrk21, _⟩
        rcases hPeelTop planes_t fl₁.2 fl₂.2
            (arrBary planes_t 2 fl₁.1) (arrBary planes_t 2 fl₂.1) (c11 / S) (c21 / S)
            (hBarySign _ hr11) (hBarySign _ hr21)
            (by rw [hBarySign _ hr10]; exact hle101)
            (by rw [hBarySign _ hr10]; intro h
                have hR := congrArg (arrRank (zhRefTetPlanes M_grid ℒ t)) h
                rw [hrk10, hrk11] at hR; omega)
            (by rw [hBarySign _ hr20]; exact hle201)
            (by rw [hBarySign _ hr20]; intro h
                have hR := congrArg (arrRank (zhRefTetPlanes M_grid ℒ t)) h
                rw [hrk20, hrk21] at hR; omega)
            (div_pos hc11 hRem_pos) ((div_lt_one hRem_pos).mpr (by linarith))
            (div_pos hc21 hRem_pos) ((div_lt_one hRem_pos).mpr (by linarith))
            hRescaled2 with ⟨heq1, _, hu0Eq⟩
        have heq0 : fl₁.1 = fl₂.1 := by
          rw [← hBarySign _ hr10, hu0Eq, hBarySign _ hr20]
        exact hfl_ne (Prod.ext heq0 heq1)

    · 
      constructor
      · intro t' ht'
        simp only [List.mem_singleton] at ht'
        subst ht'
        have hm : ∀ r : Fin 4,
            c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
              (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r)) =
              zhStdTetEmbed K₁.n t (c2aStdCorner r) ∧
            xOf t (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r)) =
              c2aStdCorner r := by
          intro r
          have hp : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
              (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r)) =
              zhStdTetEmbed K₁.n t (c2aStdCorner r) := by
            rw [hVertOld, (hCornerProps r).2]
          exact ⟨hp, by rw [hxOf, hp, hProjEmbed]⟩
        have hm0 : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ t.1) =
            zhStdTetEmbed K₁.n t (c2aStdCorner 0) ∧
            xOf t (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ t.1) = c2aStdCorner 0 := hm 0
        have hm1 : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ t.2.1) =
            zhStdTetEmbed K₁.n t (c2aStdCorner 1) ∧
            xOf t (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ t.2.1) = c2aStdCorner 1 := hm 1
        have hm2 : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ t.2.2.1) =
            zhStdTetEmbed K₁.n t (c2aStdCorner 2) ∧
            xOf t (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ t.2.2.1) = c2aStdCorner 2 := hm 2
        have hm3 : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
            (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ t.2.2.2) =
            zhStdTetEmbed K₁.n t (c2aStdCorner 3) ∧
            xOf t (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ t.2.2.2) = c2aStdCorner 3 := hm 3
        refine ⟨?_, ?_⟩
        · intro q hq
          simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨by rw [hm0.1]; exact hEmbedCarr _ (hCornerProps 0).1,
                   by rw [hm0.2]; exact (hCornerProps 0).1⟩
          · exact ⟨by rw [hm1.1]; exact hEmbedCarr _ (hCornerProps 1).1,
                   by rw [hm1.2]; exact (hCornerProps 1).1⟩
          · exact ⟨by rw [hm2.1]; exact hEmbedCarr _ (hCornerProps 2).1,
                   by rw [hm2.2]; exact (hCornerProps 2).1⟩
          · exact ⟨by rw [hm3.1]; exact hEmbedCarr _ (hCornerProps 3).1,
                   by rw [hm3.2]; exact (hCornerProps 3).1⟩
        · simp only [zhRefMapTet4, hm0.2, hm1.2, hm2.2, hm3.2, c2aStdCorner, det3Vec,
            PiLp.sub_apply, BraidClosure.mkR3]
          norm_num
      · intro t₁' ht₁'_m t₂' ht₂'_m hne12
        simp only [List.mem_singleton] at ht₁'_m ht₂'_m
        exact False.elim (hne12 (ht₁'_m.trans ht₂'_m.symm))

  
  rcases List.mem_flatMap.mp ht₁' with ⟨⟨t₁, ht₁⟩, _, ht₁'_em⟩
  rcases List.mem_flatMap.mp ht₂' with ⟨⟨t₂, ht₂⟩, _, ht₂'_em⟩
  rcases hSingleTet t₁ ht₁ with ⟨hPos₁, hDisj₁⟩
  rcases hSingleTet t₂ ht₂ with ⟨hPos₂, _⟩
  let x₁ : Fin N → R3 := xOf t₁
  let x₂ : Fin N → R3 := xOf t₂
  rcases hPos₁ t₁' ht₁'_em with ⟨hCarr₁, hVol₁⟩
  rcases hPos₂ t₂' ht₂'_em with ⟨hCarr₂, hVol₂⟩
  rcases hFaceSign t₁' a b c x₁ hFace₁ with ⟨d₁, hSet₁', hDetEq₁⟩
  rcases hFaceSign t₂' a b c x₂ hFace₂ with ⟨d₂, hSet₂', hDetEq₂⟩
  have hNeg₁ : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₁ - x₁ a) < 0 := by
    linarith [hDetEq₁, hVol₁]
  have hNeg₂ : det3Vec (x₂ b - x₂ a) (x₂ c - x₂ a) (x₂ d₂ - x₂ a) < 0 := by
    linarith [hDetEq₂, hVol₂]

  by_cases hEq_t : t₁ = t₂
  · 
    subst hEq_t
    have hxEq : x₂ = x₁ := rfl
    rw [hxEq] at hNeg₂
    rcases hFourDist x₁ a b c d₁ (ne_of_lt hNeg₁) with
      ⟨hab, hac, had₁, hbc, hbd₁, hcd₁⟩
    rcases hFourDist x₁ a b c d₂ (ne_of_lt hNeg₂) with
      ⟨_, _, had₂, _, hbd₂, hcd₂⟩
    rcases hCramerInt (x₁ a) (x₁ b) (x₁ c) (x₁ d₁) (x₁ d₂) hNeg₁ hNeg₂ with
      ⟨lam₁, lam₂, hlam₁_pos, hlam₁_sum, hlam₂_pos, hlam₂_sum, hCombEq⟩
    let z₁ : Fin N → ℝ :=
      lam₁ 0 • Pi.single a 1 + lam₁ 1 • Pi.single b 1 +
      lam₁ 2 • Pi.single c 1 + lam₁ 3 • Pi.single d₁ 1
    let z₂ : Fin N → ℝ :=
      lam₂ 0 • Pi.single a 1 + lam₂ 1 • Pi.single b 1 +
      lam₂ 2 • Pi.single c 1 + lam₂ 3 • Pi.single d₂ 1
    have hBuildZ : ∀ (d : Fin N) (t' : Fin N × Fin N × Fin N × Fin N) (lam : Fin 4 → ℝ),
        a ≠ d → b ≠ d → c ≠ d →
        zhTetFinset t' = {a, b, c, d} →
        (∀ j : Fin 4, 0 < lam j) →
        (∑ j : Fin 4, lam j = 1) →
        let z : Fin N → ℝ :=
          lam 0 • Pi.single a 1 + lam 1 • Pi.single b 1 +
          lam 2 • Pi.single c 1 + lam 3 • Pi.single d 1
        z ∈ zhSimplexCarrier N (zhTetFinset t') ∧
        (∀ q ∈ zhTetFinset t', 0 < z q) ∧
        (∑ q : Fin N, z q • x₁ q) =
          lam 0 • x₁ a + lam 1 • x₁ b + lam 2 • x₁ c + lam 3 • x₁ d := by
      intro d t' lam had hbd hcd hSet hlam_pos hlam_sum z
      have hza : z a = lam 0 := by simp [z, hab, hac, had]
      have hzb : z b = lam 1 := by simp [z, hab.symm, hbc, hbd]
      have hzc : z c = lam 2 := by simp [z, hac.symm, hbc.symm, hcd]
      have hzd : z d = lam 3 := by simp [z, had.symm, hbd.symm, hcd.symm]
      have hzOut : ∀ q : Fin N, q ∉ zhTetFinset t' → z q = 0 := by
        intro q hq
        rw [hSet] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rcases hq with ⟨hqa, hqb, hqc, hqd⟩
        simp [z, hqa, hqb, hqc, hqd]
      have hzPos : ∀ q ∈ zhTetFinset t', 0 < z q := by
        intro q hq
        rw [hSet] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hza]; exact hlam_pos 0
        · rw [hzb]; exact hlam_pos 1
        · rw [hzc]; exact hlam_pos 2
        · rw [hzd]; exact hlam_pos 3
      have hzNn : ∀ q : Fin N, 0 ≤ z q := by
        intro q
        by_cases hq : q ∈ zhTetFinset t'
        · exact le_of_lt (hzPos q hq)
        · rw [hzOut q hq]
      have hzSum : ∑ q : Fin N, z q = 1 := by
        rw [hSumFour a b c d (zhTetFinset t') z hab hac had hbc hbd hcd hSet hzOut,
          hza, hzb, hzc, hzd]
        rw [Fin.sum_univ_four] at hlam_sum
        exact hlam_sum
      have hzPt : (∑ q : Fin N, z q • x₁ q) =
          lam 0 • x₁ a + lam 1 • x₁ b + lam 2 • x₁ c + lam 3 • x₁ d := by
        rw [hSumFour a b c d (zhTetFinset t') (fun q => z q • x₁ q)
          hab hac had hbc hbd hcd hSet (fun q hq => by rw [hzOut q hq, zero_smul])]
        rw [hza, hzb, hzc, hzd]
      exact ⟨⟨hzNn, hzSum, hzOut⟩, hzPos, hzPt⟩
    rcases hBuildZ d₁ t₁' lam₁ had₁ hbd₁ hcd₁ hSet₁' hlam₁_pos hlam₁_sum with
      ⟨hz₁_carr, hz₁_pos, hz₁_pt⟩
    rcases hBuildZ d₂ t₂' lam₂ had₂ hbd₂ hcd₂ hSet₂' hlam₂_pos hlam₂_sum with
      ⟨hz₂_carr, hz₂_pos, hz₂_pt⟩
    exact hDisj₁ t₁' ht₁'_em t₂' ht₂'_em hne' z₁ z₂ hz₁_carr hz₁_pos hz₂_carr hz₂_pos
      (by rw [hz₁_pt, hz₂_pt, hCombEq])

  · 
    let w_a := c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ a
    let w_b := c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b
    let w_c := c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ c
    let w_d₁ := c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ d₁
    let w_d₂ := c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ d₂
    have hwa₁ : w_a ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      (hCarr₁ a (by rw [hSet₁']; simp)).1
    have hwb₁ : w_b ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      (hCarr₁ b (by rw [hSet₁']; simp)).1
    have hwc₁ : w_c ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      (hCarr₁ c (by rw [hSet₁']; simp)).1
    have hwd₁ : w_d₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      (hCarr₁ d₁ (by rw [hSet₁']; simp)).1
    have hwa₂ : w_a ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) :=
      (hCarr₂ a (by rw [hSet₂']; simp)).1
    have hwb₂ : w_b ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) :=
      (hCarr₂ b (by rw [hSet₂']; simp)).1
    have hwc₂ : w_c ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) :=
      (hCarr₂ c (by rw [hSet₂']; simp)).1
    have hwd₂ : w_d₂ ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) :=
      (hCarr₂ d₂ (by rw [hSet₂']; simp)).1

    let σ : Finset (Fin K₁.n) := zhTetFinset t₁ ∩ zhTetFinset t₂
    have ht₁_c4 : (zhTetFinset t₁).card = 4 := hCard4_K1 t₁ ht₁
    have ht₂_c4 : (zhTetFinset t₂).card = 4 := hCard4_K1 t₂ ht₂
    have hSet_ne12 : zhTetFinset t₁ ≠ zhTetFinset t₂ :=
      hNodupMapNe K₁.tets zhTetFinset t₁ t₂ hNodup_K1 ht₁ ht₂ hEq_t

    have hOutσ : ∀ w : Fin K₁.n → ℝ,
        w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
        w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
        ∀ j : Fin K₁.n, j ∉ σ → w j = 0 := by
      intro w hw1 hw2 j hj
      simp only [σ, Finset.mem_inter, not_and_or] at hj
      rcases hj with hj1 | hj2
      · exact hw1.2.2 j hj1
      · exact hw2.2.2 j hj2

    have hCardσ_le3 : σ.card ≤ 3 := by
      have hle4 : σ.card ≤ 4 :=
        ht₁_c4 ▸ Finset.card_le_card Finset.inter_subset_left
      by_contra hgt3
      have heq4 : σ.card = 4 := by omega
      have h1 : σ = zhTetFinset t₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : σ = zhTetFinset t₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hSet_ne12 (h1.symm.trans h2)

    have hCardσ_eq3 : σ.card = 3 := by
      have hc0 : σ.card ≠ 0 := by
        intro hc0
        have hEmpty : σ = ∅ := Finset.card_eq_zero.mp hc0
        have h1 := hwa₁.2.1
        have h0 : (∑ j : Fin K₁.n, w_a j) = ∑ j ∈ σ, w_a j :=
          (Finset.sum_subset (Finset.subset_univ σ)
            (fun j _ hj => hOutσ w_a hwa₁ hwa₂ j hj)).symm
        rw [h0, hEmpty, Finset.sum_empty] at h1
        norm_num at h1
      have hc1 : σ.card ≠ 1 := by
        intro hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨v₀, hv₀⟩
        have hEqW : ∀ w : Fin K₁.n → ℝ,
            w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
            w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
            w = Pi.single v₀ 1 := by
          intro w hw1 hw2
          have hwv0 : w v₀ = 1 := by
            have h1 := hw1.2.1
            have h0 : (∑ j : Fin K₁.n, w j) = ∑ j ∈ σ, w j :=
              (Finset.sum_subset (Finset.subset_univ σ)
                (fun j _ hj => hOutσ w hw1 hw2 j hj)).symm
            rw [h0, hv₀, Finset.sum_singleton] at h1
            exact h1
          funext j
          by_cases hj : j = v₀
          · subst hj; simp [hwv0]
          · rw [hOutσ w hw1 hw2 j (by simp [hv₀, hj]), Pi.single_eq_of_ne hj]
        have hwb_eq_wa : w_b = w_a := (hEqW w_b hwb₁ hwb₂).trans (hEqW w_a hwa₁ hwa₂).symm
        have hx_eq : x₁ b = x₁ a := by
          dsimp only [x₁]
          rw [hxOf, hxOf]
          exact congrArg (c2aTetCoordProj t₁) hwb_eq_wa
        have hZeroDet : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₁ - x₁ a) = 0 := by
          rw [hx_eq]; simp [det3Vec]
        linarith [hNeg₁, hZeroDet]
      have hc2 : σ.card ≠ 2 := by
        intro hc2
        rcases Finset.card_eq_two.mp hc2 with ⟨v₀, v₁, hv01, hv01_set⟩
        have hPairSum : ∀ w : Fin K₁.n → ℝ,
            w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
            w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
            w = Pi.single v₀ 1 + w v₁ • (Pi.single v₁ 1 - Pi.single v₀ 1) := by
          intro w hw1 hw2
          have h2sum : w v₀ + w v₁ = 1 := by
            have h0 : (∑ j : Fin K₁.n, w j) = ∑ j ∈ σ, w j :=
              (Finset.sum_subset (Finset.subset_univ σ)
                (fun j _ hj => hOutσ w hw1 hw2 j hj)).symm
            have h1 := hw1.2.1
            rw [h0, hv01_set, Finset.sum_pair hv01] at h1
            exact h1
          funext j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          by_cases hj0 : j = v₀
          · subst hj0; simp [hv01]; linarith
          · by_cases hj1 : j = v₁
            · subst hj1; simp [hv01.symm]
            · rw [hOutσ w hw1 hw2 j (by simp [hv01_set, hj0, hj1])]
              simp [hj0, hj1]
        let e_dir : Fin K₁.n → ℝ :=
          (Pi.single v₁ (1 : ℝ) : Fin K₁.n → ℝ) - Pi.single v₀ (1 : ℝ)
        let dir : R3 := c2aTetCoordProj t₁ e_dir
        have hxb_dir : x₁ b - x₁ a = (w_b v₁ - w_a v₁) • dir := by
          dsimp only [x₁, dir]
          rw [hxOf, hxOf, ← map_sub]
          have hsub : w_b - w_a = (w_b v₁ - w_a v₁) • e_dir := by
            conv_lhs => rw [hPairSum w_b hwb₁ hwb₂, hPairSum w_a hwa₁ hwa₂]
            ext j
            dsimp only [e_dir]
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          change c2aTetCoordProj t₁ (w_b - w_a) = (w_b v₁ - w_a v₁) • c2aTetCoordProj t₁ e_dir
          rw [hsub, map_smul]
        have hxc_dir : x₁ c - x₁ a = (w_c v₁ - w_a v₁) • dir := by
          dsimp only [x₁, dir]
          rw [hxOf, hxOf, ← map_sub]
          have hsub : w_c - w_a = (w_c v₁ - w_a v₁) • e_dir := by
            conv_lhs => rw [hPairSum w_c hwc₁ hwc₂, hPairSum w_a hwa₁ hwa₂]
            ext j
            dsimp only [e_dir]
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          change c2aTetCoordProj t₁ (w_c - w_a) = (w_c v₁ - w_a v₁) • c2aTetCoordProj t₁ e_dir
          rw [hsub, map_smul]
        have hZeroDet : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₁ - x₁ a) = 0 := by
          rw [hxb_dir, hxc_dir]
          simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
          ring
        linarith [hNeg₁, hZeroDet]
      omega

    rcases Finset.card_eq_three.mp hCardσ_eq3 with ⟨v₀, v₁, v₂, hv01, hv02, hv12, hσ_eq⟩
    have hDiff1 : (zhTetFinset t₁ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, ht₁_c4, hCardσ_eq3]
    have hDiff2 : (zhTetFinset t₂ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, ht₂_c4, hCardσ_eq3]
    rcases Finset.card_eq_one.mp hDiff1 with ⟨u₁, hu₁_eq⟩
    rcases Finset.card_eq_one.mp hDiff2 with ⟨u₂, hu₂_eq⟩
    have hu₁_mem : u₁ ∈ zhTetFinset t₁ \ σ := by rw [hu₁_eq]; simp
    have hu₂_mem : u₂ ∈ zhTetFinset t₂ \ σ := by rw [hu₂_eq]; simp
    have hu₁_not : u₁ ∉ ({v₀, v₁, v₂} : Finset (Fin K₁.n)) := by
      rw [← hσ_eq]; exact (Finset.mem_sdiff.mp hu₁_mem).2
    have hu₂_not : u₂ ∉ ({v₀, v₁, v₂} : Finset (Fin K₁.n)) := by
      rw [← hσ_eq]; exact (Finset.mem_sdiff.mp hu₂_mem).2
    have hSet_t₁ : zhTetFinset t₁ = {v₀, v₁, v₂, u₁} := by
      ext z
      by_cases hz : z ∈ σ
      · have h1 : z ∈ zhTetFinset t₁ := Finset.inter_subset_left hz
        rw [hσ_eq] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        exact ⟨fun _ => by
            rcases hz with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h)),
          fun _ => h1⟩
      · constructor
        · intro hzt1
          have hzs : z ∈ zhTetFinset t₁ \ σ := Finset.mem_sdiff.mpr ⟨hzt1, hz⟩
          rw [hu₁_eq, Finset.mem_singleton] at hzs
          simp [hzs]
        · intro hzR
          rw [hσ_eq] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz hzR
          rcases hzR with rfl | rfl | rfl | rfl
          · exact False.elim (hz (Or.inl rfl))
          · exact False.elim (hz (Or.inr (Or.inl rfl)))
          · exact False.elim (hz (Or.inr (Or.inr rfl)))
          · exact (Finset.mem_sdiff.mp hu₁_mem).1
    have hSet_t₂ : zhTetFinset t₂ = {v₀, v₁, v₂, u₂} := by
      ext z
      by_cases hz : z ∈ σ
      · have h2 : z ∈ zhTetFinset t₂ := Finset.inter_subset_right hz
        rw [hσ_eq] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        exact ⟨fun _ => by
            rcases hz with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h)),
          fun _ => h2⟩
      · constructor
        · intro hzt2
          have hzs : z ∈ zhTetFinset t₂ \ σ := Finset.mem_sdiff.mpr ⟨hzt2, hz⟩
          rw [hu₂_eq, Finset.mem_singleton] at hzs
          simp [hzs]
        · intro hzR
          rw [hσ_eq] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz hzR
          rcases hzR with rfl | rfl | rfl | rfl
          · exact False.elim (hz (Or.inl rfl))
          · exact False.elim (hz (Or.inr (Or.inl rfl)))
          · exact False.elim (hz (Or.inr (Or.inr rfl)))
          · exact (Finset.mem_sdiff.mp hu₂_mem).1
    have hu12_ne : u₁ ≠ u₂ := fun h => hSet_ne12 (by rw [hSet_t₁, hSet_t₂, h])
    have hu₁_ne0 : u₁ ≠ v₀ := fun h => hu₁_not (by simp [h])
    have hu₁_ne1 : u₁ ≠ v₁ := fun h => hu₁_not (by simp [h])
    have hu₁_ne2 : u₁ ≠ v₂ := fun h => hu₁_not (by simp [h])
    have hu₂_ne0 : u₂ ≠ v₀ := fun h => hu₂_not (by simp [h])
    have hu₂_ne1 : u₂ ≠ v₁ := fun h => hu₂_not (by simp [h])
    have hu₂_ne2 : u₂ ≠ v₂ := fun h => hu₂_not (by simp [h])

    have hDich₁ := hFaceDichot t₁ v₀ v₁ v₂ u₁ hv01 hv02 hv12 hu₁_not hSet_t₁
    have hDich₂ := hFaceDichot t₂ v₀ v₁ v₂ u₂ hv01 hv02 hv12 hu₂_not hSet_t₂
    let s₁ : ℝ := if zhTetHasOrientedFace t₁ v₀ v₁ v₂ = true then -1 else 1
    let s₂ : ℝ := if zhTetHasOrientedFace t₂ v₀ v₁ v₂ = true then -1 else 1
    have hs_prod : s₁ * s₂ = -1 := by
      dsimp only [s₁, s₂]
      by_cases ho1 : zhTetHasOrientedFace t₁ v₀ v₁ v₂ = true <;>
        by_cases ho2 : zhTetHasOrientedFace t₂ v₀ v₁ v₂ = true
      · exact False.elim (hCoherent_K1 t₁ ht₁ t₂ ht₂ hEq_t v₀ v₁ v₂ ⟨ho1, ho2⟩)
      · simp [ho1, ho2]
      · simp [ho1, ho2]
      · rcases hDich₁ with h1L | h1R
        · exact False.elim (ho1 h1L)
        · rcases hDich₂ with h2L | h2R
          · exact False.elim (ho2 h2L)
          · exact False.elim (hCoherent_K1 t₁ ht₁ t₂ ht₂ hEq_t v₀ v₂ v₁ ⟨h1R, h2R⟩)

    let E : (Fin K₁.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => BraidClosure.mkR3 (w v₁) (w v₂) (s₁ * w u₁ + s₂ * w u₂)
        map_add' := fun p q => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply] <;> ring
        map_smul' := fun r p => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring }
    let xE : Fin K₁.n → R3 := fun q => E (Pi.single q 1)
    have hxE_v0 : xE v₀ = BraidClosure.mkR3 0 0 0 := by
      ext i; fin_cases i <;>
        simp [xE, E, BraidClosure.mkR3, hv01, hv02, hu₁_ne0.symm, hu₂_ne0.symm]
    have hxE_v1 : xE v₁ = BraidClosure.mkR3 1 0 0 := by
      ext i; fin_cases i <;>
        simp [xE, E, BraidClosure.mkR3, hv12, hu₁_ne1.symm, hu₂_ne1.symm]
    have hxE_v2 : xE v₂ = BraidClosure.mkR3 0 1 0 := by
      ext i; fin_cases i <;>
        simp [xE, E, BraidClosure.mkR3, hv12.symm, hu₁_ne2.symm, hu₂_ne2.symm]
    have hxE_u1 : xE u₁ = BraidClosure.mkR3 0 0 s₁ := by
      ext i; fin_cases i <;>
        simp [xE, E, BraidClosure.mkR3, hu₁_ne1, hu₁_ne2, hu12_ne]
    have hxE_u2 : xE u₂ = BraidClosure.mkR3 0 0 s₂ := by
      ext i; fin_cases i <;>
        simp [xE, E, BraidClosure.mkR3, hu₂_ne1, hu₂_ne2, hu12_ne.symm]

    have hEDetUnit : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : Fin K₁.n) (s : ℝ),
        u ∉ ({v₀, v₁, v₂} : Finset (Fin K₁.n)) →
        zhTetFinset t = {v₀, v₁, v₂, u} →
        (zhTetHasOrientedFace t v₀ v₁ v₂ = true ∨ zhTetHasOrientedFace t v₀ v₂ v₁ = true) →
        s = (if zhTetHasOrientedFace t v₀ v₁ v₂ = true then -1 else 1) →
        xE u = BraidClosure.mkR3 0 0 s →
        det3Vec (xE t.2.1 - xE t.1) (xE t.2.2.1 - xE t.1) (xE t.2.2.2 - xE t.1) = 1 := by
      intro t u s hu_not hSet_t hDich hs_def hxE_u
      by_cases ho : zhTetHasOrientedFace t v₀ v₁ v₂ = true
      · rcases hFaceSign t v₀ v₁ v₂ xE ho with ⟨d, hd_set, hd_det⟩
        have hdu : u = d := by
          have hum : u ∈ ({v₀, v₁, v₂, d} : Finset (Fin K₁.n)) := by
            rw [← hd_set, hSet_t]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hum
          rcases hum with rfl | rfl | rfl | rfl
          · exact False.elim (hu_not (by simp))
          · exact False.elim (hu_not (by simp))
          · exact False.elim (hu_not (by simp))
          · rfl
        subst hdu
        have hs_val : s = -1 := by rw [hs_def, if_pos ho]
        have hLHS : det3Vec (xE v₁ - xE v₀) (xE v₂ - xE v₀) (xE u - xE v₀) = -1 := by
          rw [hxE_v0, hxE_v1, hxE_v2, hxE_u, hs_val]
          simp only [det3Vec, PiLp.sub_apply, BraidClosure.mkR3]
          norm_num
        linarith [hd_det, hLHS]
      · have ho' : zhTetHasOrientedFace t v₀ v₂ v₁ = true := by
          rcases hDich with hL | hR
          · exact False.elim (ho hL)
          · exact hR
        rcases hFaceSign t v₀ v₂ v₁ xE ho' with ⟨d, hd_set, hd_det⟩
        have hdu : u = d := by
          have hum : u ∈ ({v₀, v₂, v₁, d} : Finset (Fin K₁.n)) := by
            rw [← hd_set, hSet_t]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hum
          rcases hum with rfl | rfl | rfl | rfl
          · exact False.elim (hu_not (by simp))
          · exact False.elim (hu_not (by simp))
          · exact False.elim (hu_not (by simp))
          · rfl
        subst hdu
        have hs_val : s = 1 := by rw [hs_def, if_neg ho]
        have hLHS : det3Vec (xE v₂ - xE v₀) (xE v₁ - xE v₀) (xE u - xE v₀) = -1 := by
          rw [hxE_v0, hxE_v1, hxE_v2, hxE_u, hs_val]
          simp only [det3Vec, PiLp.sub_apply, BraidClosure.mkR3]
          norm_num
        linarith [hd_det, hLHS]

    have hAmbDetEq : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (w_d : Fin K₁.n → ℝ),
        (zhTetFinset t).card = 4 →
        det3Vec (xE t.2.1 - xE t.1) (xE t.2.2.1 - xE t.1) (xE t.2.2.2 - xE t.1) = 1 →
        w_a ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
        w_b ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
        w_c ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
        w_d ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
        let π := c2aTetCoordProj t
        det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d - E w_a) =
          det3Vec (π w_b - π w_a) (π w_c - π w_a) (π w_d - π w_a) := by
      intro t w_d ht4 hDet1 ha_in hb_in hc_in hd_in π
      dsimp only [π]
      have hInv := (hTetEmbedProps t ht4).2.2.1
      have hDiff : ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
          E w - E w_a =
            (c2aTetCoordProj t w - c2aTetCoordProj t w_a) 0 • (xE t.2.1 - xE t.1) +
            (c2aTetCoordProj t w - c2aTetCoordProj t w_a) 1 • (xE t.2.2.1 - xE t.1) +
            (c2aTetCoordProj t w - c2aTetCoordProj t w_a) 2 • (xE t.2.2.2 - xE t.1) := by
        intro w hw
        have hw_eq : w - w_a =
            (c2aTetCoordProj t w - c2aTetCoordProj t w_a) 0 •
              ((Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) - Pi.single t.1 1) +
            (c2aTetCoordProj t w - c2aTetCoordProj t w_a) 1 •
              ((Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) - Pi.single t.1 1) +
            (c2aTetCoordProj t w - c2aTetCoordProj t w_a) 2 •
              ((Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ) - Pi.single t.1 1) := by
          conv_lhs => rw [← hInv w hw, ← hInv w_a ha_in]
          ext j
          simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            PiLp.sub_apply]
          ring
        rw [← map_sub, hw_eq]
        simp only [map_add, map_smul, map_sub, xE]
      rw [hDiff w_b hb_in, hDiff w_c hc_in, hDiff w_d hd_in, hDetLinComb, hDet1, one_mul]

    have hUnit₁ : det3Vec (xE t₁.2.1 - xE t₁.1) (xE t₁.2.2.1 - xE t₁.1)
        (xE t₁.2.2.2 - xE t₁.1) = 1 :=
      hEDetUnit t₁ u₁ s₁ hu₁_not hSet_t₁ hDich₁ rfl hxE_u1
    have hUnit₂ : det3Vec (xE t₂.2.1 - xE t₂.1) (xE t₂.2.2.1 - xE t₂.1)
        (xE t₂.2.2.2 - xE t₂.1) = 1 :=
      hEDetUnit t₂ u₂ s₂ hu₂_not hSet_t₂ hDich₂ rfl hxE_u2

    have hAmb₁_neg : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₁ - E w_a) < 0 := by
      rw [hAmbDetEq t₁ w_d₁ ht₁_c4 hUnit₁ hwa₁ hwb₁ hwc₁ hwd₁]
      dsimp only [x₁] at hNeg₁
      rwa [hxOf, hxOf, hxOf, hxOf] at hNeg₁
    have hAmb₂_neg : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₂ - E w_a) < 0 := by
      rw [hAmbDetEq t₂ w_d₂ ht₂_c4 hUnit₂ hwa₂ hwb₂ hwc₂ hwd₂]
      dsimp only [x₂] at hNeg₂
      rwa [hxOf, hxOf, hxOf, hxOf] at hNeg₂

    have hu₁_not_σ : u₁ ∉ σ := by rw [hσ_eq]; exact hu₁_not
    have hu₂_not_σ : u₂ ∉ σ := by rw [hσ_eq]; exact hu₂_not
    have hEa2 : (E w_a) 2 = 0 := by
      simp [E, BraidClosure.mkR3, hOutσ w_a hwa₁ hwa₂ u₁ hu₁_not_σ,
        hOutσ w_a hwa₁ hwa₂ u₂ hu₂_not_σ]
    have hEb2 : (E w_b) 2 = 0 := by
      simp [E, BraidClosure.mkR3, hOutσ w_b hwb₁ hwb₂ u₁ hu₁_not_σ,
        hOutσ w_b hwb₁ hwb₂ u₂ hu₂_not_σ]
    have hEc2 : (E w_c) 2 = 0 := by
      simp [E, BraidClosure.mkR3, hOutσ w_c hwc₁ hwc₂ u₁ hu₁_not_σ,
        hOutσ w_c hwc₁ hwc₂ u₂ hu₂_not_σ]
    have hEd₁2 : (E w_d₁) 2 = s₁ * w_d₁ u₁ := by
      have hu2_out1 : u₂ ∉ zhTetFinset t₁ := by
        rw [hSet_t₁]
        simp [hu₂_ne0, hu₂_ne1, hu₂_ne2, hu12_ne.symm]
      simp [E, BraidClosure.mkR3, hwd₁.2.2 u₂ hu2_out1]
    have hEd₂2 : (E w_d₂) 2 = s₂ * w_d₂ u₂ := by
      have hu1_out2 : u₁ ∉ zhTetFinset t₂ := by
        rw [hSet_t₂]
        simp [hu₁_ne0, hu₁_ne1, hu₁_ne2, hu12_ne]
      simp [E, BraidClosure.mkR3, hwd₂.2.2 u₁ hu1_out2]

    let J_abc : ℝ :=
      ((E w_b) 0 - (E w_a) 0) * ((E w_c) 1 - (E w_a) 1) -
      ((E w_b) 1 - (E w_a) 1) * ((E w_c) 0 - (E w_a) 0)
    have hFac₁ : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₁ - E w_a) =
        J_abc * (s₁ * w_d₁ u₁) := by
      simp only [det3Vec, PiLp.sub_apply, hEa2, hEb2, hEc2, hEd₁2, J_abc]
      ring
    have hFac₂ : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₂ - E w_a) =
        J_abc * (s₂ * w_d₂ u₂) := by
      simp only [det3Vec, PiLp.sub_apply, hEa2, hEb2, hEc2, hEd₂2, J_abc]
      ring

    have hProdPos : 0 < det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₁ - E w_a) *
        det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₂ - E w_a) :=
      mul_pos_of_neg_of_neg hAmb₁_neg hAmb₂_neg
    have hProdEq : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₁ - E w_a) *
        det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₂ - E w_a) =
        -(J_abc ^ 2 * w_d₁ u₁ * w_d₂ u₂) := by
      rw [hFac₁, hFac₂]
      linear_combination (J_abc ^ 2 * w_d₁ u₁ * w_d₂ u₂) * hs_prod
    have hNonneg : 0 ≤ J_abc ^ 2 * w_d₁ u₁ * w_d₂ u₂ :=
      mul_nonneg (mul_nonneg (sq_nonneg J_abc) (hwd₁.1 u₁)) (hwd₂.1 u₂)
    linarith


theorem c2a_radial_single_vert_star_chart_pullback : ∀ (K₁ : ZHCombMan3)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
        IsPolyCellPartition X cells →
        ∃ cells' : List PolyCell3,
          IsPolyCellPartition X cells' ∧
          (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
          (∀ Q ∈ cells', ∀ p ∈ planes,
            (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x))) →
      ((∀ (T : Tet3), 0 < tetDet T →
        (∀ y : R3, y ∈ polyCellSet (tetCell T) ↔
          (∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q) ∧ ∑ q : Fin 4, pssTetBaryVec T y q = 1) ∧
        (∀ y : R3, y ∈ interior (polyCellSet (tetCell T)) ↔
          ∀ q : Fin 4, 0 < pssTetBaryVec T y q) ∧
        (∀ b : Fin 4 → ℝ, ∑ q : Fin 4, b q = 1 → pssTetBaryVec T (pssTetEval T b) = b) ∧
        (∀ y : R3, pssTetEval T (pssTetBaryVec T y) = y)) ∧
       (∀ (m : ℕ) (pos : Fin m → R3) (τ : Fin m × Fin m × Fin m × Fin m)
          (Y : Set R3) (F : R3 → R3),
         0 < tetDet (pos τ.1, pos τ.2.1, pos τ.2.2.1, pos τ.2.2.2) →
         Convex ℝ Y →
         pos τ.1 ∈ Y → pos τ.2.1 ∈ Y → pos τ.2.2.1 ∈ Y → pos τ.2.2.2 ∈ Y →
         IsPiecewiseAffineMapOn Y F →
         IsPiecewiseAffineMapOn stdTetSet3
           (F ∘ (Fintype.linearCombination ℝ pos) ∘ zhStdTetEmbed m τ))) →
      IsZHOrientablePLMan3 K₁ →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_ref := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
      (∀ q : Fin K'.n, c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q ∈ K₁.carrier) →
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
         (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht →
        let pos_t : Fin K'.n → R3 :=
          fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)
        let T' : Tet3 := (pos_t t'.1, pos_t t'.2.1, pos_t t'.2.2.1, pos_t t'.2.2.2)
        0 < tetDet T' ∧
        pos_t t'.1 ∈ stdTetSet3 ∧ pos_t t'.2.1 ∈ stdTetSet3 ∧
        pos_t t'.2.2.1 ∈ stdTetSet3 ∧ pos_t t'.2.2.2 ∈ stdTetSet3 ∧
        (∀ q ∈ zhTetFinset t', ι_ref (Pi.single q 1) = zhStdTetEmbed K₁.n t (pos_t q)) ∧
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          ι_ref w = zhStdTetEmbed K₁.n t (Fintype.linearCombination ℝ pos_t w) ∧
          ι_ref w ∈ zhSimplexCarrier K₁.n (zhTetFinset t))) →
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) →
      (∀ q : Fin K'.n, ∃ t' ∈ K'.tets, q ∈ zhTetFinset t') →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      ι_ref '' K'.bdryCarrier = K₁.bdryCarrier →
      ∀ (v' : Fin K'.n) (s : Fin K₁.n),
        ι_ref (Pi.single v' 1) = Pi.single s 1 →
        ((∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → s ∉ f) →
          ∃ (φ_v : (Fin K'.n → ℝ) → R3) (ψ_v : R3 → (Fin K'.n → ℝ)),
            ContinuousOn φ_v (K'.closedStar v') ∧
            IsZHChartPAOn (closedCube3 1) ψ_v ∧
            (∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t')) ∧
            Set.MapsTo φ_v (K'.closedStar v') (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (K'.closedStar v') ∧
            (∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v' 1) = 0 ∧
            φ_v '' {w ∈ K'.closedStar v' | w v' = 0} = closedCube3 1 \ openCube3 1) ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ s ∈ f) →
          (∀ w : Fin K'.n → ℝ, (ι_ref w) s = w v') →
          ∃ (φ_v : (Fin K'.n → ℝ) → R3) (ψ_v : R3 → (Fin K'.n → ℝ)),
            let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
            ContinuousOn φ_v (K'.closedStar v') ∧
            IsZHChartPAOn H_plus ψ_v ∧
            (∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t')) ∧
            Set.MapsTo φ_v (K'.closedStar v') H_plus ∧
            Set.MapsTo ψ_v H_plus (K'.closedStar v') ∧
            (∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w) ∧
            (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v' 1) = 0 ∧
            φ_v '' (K'.closedStar v' ∩ K'.bdryCarrier) =
              {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
            φ_v '' {w ∈ K'.closedStar v' | w v' = 0} =
              {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) :=
by
  classical
  intro K₁ v_r2_1 v_r3_1 M_grid ℒ hSplitCells hTetPull hMan_K1
    K' ι_ref_raw hVertCarr hEmitRad hCard4_K' hHasTet_K' hInj_ref_raw hImg_ref_raw hBdry_ref_raw
    v' s hp_eq_raw
  obtain ⟨_, hNodup_K1, hCard4_K1, hHasTet_K1, _, _, hCharts_K1⟩ := id hMan_K1

  
  let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := ι_ref_raw
  have hInj_ref : Set.InjOn ι_ref K'.carrier := hInj_ref_raw
  have hImg_ref : ι_ref '' K'.carrier = K₁.carrier := hImg_ref_raw
  have hBdry_ref : ι_ref '' K'.bdryCarrier = K₁.bdryCarrier := hBdry_ref_raw
  have hp_eq : ι_ref (Pi.single v' (1 : ℝ)) = Pi.single s (1 : ℝ) := hp_eq_raw

  
  
  
  have hIotaVert : ∀ q : Fin K'.n, ι_ref (Pi.single q (1 : ℝ)) ∈ K₁.carrier := by
    intro q
    have hEq : ι_ref (Pi.single q (1 : ℝ)) = c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q := by
      change ∑ v : Fin K'.n, (Pi.single q (1 : ℝ) : Fin K'.n → ℝ) v •
        c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v = _
      rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_smul]
      · intro habs
        exact False.elim (habs (Finset.mem_univ q))
    rw [hEq]
    exact hVertCarr q

  have hMemTets_K' : ∀ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
      t' ∈ K'.tets ↔
        ∃ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
          t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht := by
    intro t'
    change t' ∈ K₁.tets.attach.flatMap
      (fun ⟨t, ht⟩ => c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨t, ht⟩, _, ht'⟩
      exact ⟨t, ht, ht'⟩
    · rintro ⟨t, ht, ht'⟩
      exact ⟨⟨t, ht⟩, List.mem_attach _ ⟨t, ht⟩, ht'⟩

  have hSingleSimp : ∀ {m : ℕ} {f : Finset (Fin m)} {q : Fin m},
      q ∈ f → Pi.single q (1 : ℝ) ∈ zhSimplexCarrier m f := by
    intro m f q hqf
    refine ⟨?_, Fintype.sum_pi_single' q (1 : ℝ), ?_⟩
    · intro i; by_cases h : i = q <;> simp [h]
    · intro i hi
      have hne : i ≠ q := fun h => hi (h ▸ hqf)
      exact Pi.single_eq_of_ne hne 1

  have hSingleCarr' : ∀ q : Fin K'.n, Pi.single q (1 : ℝ) ∈ K'.carrier := by
    intro q
    obtain ⟨t', ht', hqt'⟩ := hHasTet_K' q
    exact ⟨t', ht', hSingleSimp hqt'⟩

  have hSingleStar' : Pi.single v' (1 : ℝ) ∈ K'.closedStar v' := by
    obtain ⟨t', ht', hv'⟩ := hHasTet_K' v'
    exact ⟨t', ht', hv', hSingleSimp hv'⟩

  have hStarSubCarr : ∀ (M : ZHCombMan3) (v : Fin M.n),
      M.closedStar v ⊆ M.carrier := by
    intro M v w ⟨t, ht, _, hw⟩
    exact ⟨t, ht, hw⟩

  have hBdrySubCarr : ∀ M : ZHCombMan3, M.bdryCarrier ⊆ M.carrier := by
    intro M w ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := decide_eq_true_eq.mp hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hSimpCoordBound : ∀ {m : ℕ} {f : Finset (Fin m)} {z : Fin m → ℝ},
      z ∈ zhSimplexCarrier m f → ∀ j : Fin m, 0 ≤ z j ∧ z j ≤ 1 := by
    intro m f z hz j
    refine ⟨hz.1 j, ?_⟩
    have hle : z j ≤ ∑ i : Fin m, z i :=
      Finset.single_le_sum (fun i _ => hz.1 i) (Finset.mem_univ j)
    linarith [hz.2.1]

  have hSimpEqSingle : ∀ {m : ℕ} {f : Finset (Fin m)} {z : Fin m → ℝ} {j₀ : Fin m},
      z ∈ zhSimplexCarrier m f → z j₀ = 1 → z = Pi.single j₀ (1 : ℝ) := by
    intro m f z j₀ hz hj₀
    have hOther : ∀ j : Fin m, j ≠ j₀ → z j = 0 := by
      intro j hj
      have hpair : z j₀ + z j ≤ ∑ i : Fin m, z i := by
        rw [← Finset.sum_pair hj.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hz.1 i)
      linarith [hz.1 j, hz.2.1, hj₀]
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [hj₀]
    · rw [hOther j hj, Pi.single_eq_of_ne hj]

  have hConvSimp : ∀ {m : ℕ} (f : Finset (Fin m)), Convex ℝ (zhSimplexCarrier m f) := by
    intro m f x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  have hSimpCompact : ∀ {m : ℕ} (f : Finset (Fin m)), IsCompact (zhSimplexCarrier m f) := by
    intro m f
    let Box : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)
    have hBoxCompact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (zhSimplexCarrier m f) := by
      have hEq : zhSimplexCarrier m f =
          (((⋂ i : Fin m, {w : Fin m → ℝ | (0 : ℝ) ≤ w i}) ∩
            {w : Fin m → ℝ | ∑ i : Fin m, w i = (1 : ℝ)}) ∩
           (⋂ i : Fin m, ⋂ (_ : i ∉ f), {w : Fin m → ℝ | w i = (0 : ℝ)})) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i =>
          isClosed_le (continuous_const : Continuous fun _ : Fin m → ℝ => (0 : ℝ))
            (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          (continuous_const : Continuous fun _ : Fin m → ℝ => (1 : ℝ)))).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i)
            (continuous_const : Continuous fun _ : Fin m → ℝ => (0 : ℝ)))
    exact IsCompact.of_isClosed_subset hBoxCompact hClosedSimp
      (fun w hw i _ => hSimpCoordBound hw i)

  
  
  
  let p_q : Fin K'.n → (Fin K₁.n → ℝ) := fun q => ι_ref (Pi.single q (1 : ℝ))
  let α_q : Fin K'.n → ℝ := fun q => p_q q s

  have hIotaSum : ∀ w : Fin K'.n → ℝ, ι_ref w = ∑ q : Fin K'.n, w q • p_q q := by
    intro w
    have hw_basis : w = ∑ q : Fin K'.n, w q • (Pi.single q (1 : ℝ) : Fin K'.n → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc ι_ref w
        = ι_ref (∑ q : Fin K'.n, w q • (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)) :=
          congrArg ι_ref hw_basis
      _ = ∑ q : Fin K'.n, w q • p_q q := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun q _ => map_smul ι_ref (w q) _

  have hp_q_props : ∀ q : Fin K'.n,
      (∀ j : Fin K₁.n, 0 ≤ p_q q j) ∧ (∑ j : Fin K₁.n, p_q q j = 1) ∧
      0 ≤ α_q q ∧ α_q q ≤ 1 := by
    intro q
    obtain ⟨t, _, hsimp⟩ := hIotaVert q
    obtain ⟨h0, h1⟩ := hSimpCoordBound hsimp s
    exact ⟨hsimp.1, hsimp.2.1, h0, h1⟩

  have h1α_pos : ∀ q : Fin K'.n, q ≠ v' → 0 < 1 - α_q q := by
    intro q hqv
    have hle : α_q q ≤ 1 := (hp_q_props q).2.2.2
    have hne1 : α_q q ≠ 1 := by
      intro hEq1
      obtain ⟨t, _, hsimp⟩ := hIotaVert q
      have hp_eq_s : p_q q = Pi.single s (1 : ℝ) := hSimpEqSingle hsimp hEq1
      have hInjEq :=
        hInj_ref (hSingleCarr' q) (hSingleCarr' v') (hp_eq_s.trans hp_eq.symm)
      have heval := congr_fun hInjEq q
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hqv] at heval
      norm_num at heval
    linarith [lt_of_le_of_ne hle hne1]

  let g_vert : Fin K'.n → (Fin K₁.n → ℝ) := fun q =>
    if q = v' then Pi.single s (1 : ℝ)
    else (1 - α_q q)⁻¹ • (p_q q - α_q q • Pi.single s (1 : ℝ))

  let g_v : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) :=
    Fintype.linearCombination ℝ g_vert

  have hg_single : ∀ q : Fin K'.n, g_v (Pi.single q (1 : ℝ)) = g_vert q := by
    intro q
    simp [g_v, Fintype.linearCombination_apply_single]

  have hg_v' : g_v (Pi.single v' (1 : ℝ)) = Pi.single s (1 : ℝ) := by
    rw [hg_single v']
    simp [g_vert]

  have hg_other : ∀ q : Fin K'.n, q ≠ v' →
      g_vert q = Pi.single s (1 : ℝ) + (1 - α_q q)⁻¹ • (p_q q - Pi.single s (1 : ℝ)) ∧
      p_q q = α_q q • Pi.single s (1 : ℝ) + (1 - α_q q) • g_vert q ∧
      g_vert q s = 0 ∧
      (∀ j : Fin K₁.n, 0 ≤ g_vert q j) ∧
      ∑ j : Fin K₁.n, g_vert q j = 1 := by
    intro q hqv
    have hd_pos : 0 < 1 - α_q q := h1α_pos q hqv
    have hd_ne : 1 - α_q q ≠ 0 := ne_of_gt hd_pos
    have hgv_def : g_vert q = (1 - α_q q)⁻¹ • (p_q q - α_q q • Pi.single s (1 : ℝ)) :=
      ite_cond_eq_false _ _ (eq_false hqv)
    have h1 : g_vert q = Pi.single s (1 : ℝ) + (1 - α_q q)⁻¹ • (p_q q - Pi.single s (1 : ℝ)) := by
      rw [hgv_def]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hd_ne]
      ring
    have h2 : p_q q = α_q q • Pi.single s (1 : ℝ) + (1 - α_q q) • g_vert q := by
      rw [hgv_def]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hd_ne]
      ring
    have h3 : g_vert q s = 0 := by
      rw [hgv_def]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      change (1 - α_q q)⁻¹ * (α_q q - α_q q) = 0
      ring
    have h4 : ∀ j : Fin K₁.n, 0 ≤ g_vert q j := by
      intro j
      by_cases hjs : j = s
      · subst hjs; linarith [h3]
      · rw [hgv_def]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_of_ne hjs,
          mul_zero, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)) ((hp_q_props q).1 j)
    have h5 : ∑ j : Fin K₁.n, g_vert q j = 1 := by
      rw [hgv_def]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, (hp_q_props q).2.1, Fintype.sum_pi_single', mul_one]
      exact inv_mul_cancel₀ hd_ne
    exact ⟨h1, h2, h3, h4, h5⟩

  have hg_coord : ∀ w : Fin K'.n → ℝ, (g_v w) s = w v' := by
    intro w
    change (∑ q : Fin K'.n, w q • g_vert q) s = w v'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single v']
    · simp [g_vert]
    · intro q _ hqv
      rw [(hg_other q hqv).2.2.1, mul_zero]
    · intro habs
      exact False.elim (habs (Finset.mem_univ v'))

  have hg_simp : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      v' ∈ zhTetFinset t' →
      ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t) →
      s ∈ zhTetFinset t ∧
      g_v '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t t' hv' hSub
    have hs_simp : Pi.single s (1 : ℝ) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
      rw [← hp_eq]
      exact hSub ⟨Pi.single v' (1 : ℝ), hSingleSimp hv', rfl⟩
    have hs_in : s ∈ zhTetFinset t := by
      by_contra hns
      have h0 := hs_simp.2.2 s hns
      simp at h0
    have hVertIn : ∀ q ∈ zhTetFinset t', g_vert q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
      intro q hq
      by_cases hqv : q = v'
      · subst hqv
        simp only [g_vert, ↓reduceIte]
        exact hs_simp
      · obtain ⟨_, _, _, hnn, hsum⟩ := hg_other q hqv
        have hp_in : p_q q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
          hSub ⟨Pi.single q (1 : ℝ), hSingleSimp hq, rfl⟩
        refine ⟨hnn, hsum, fun j hj => ?_⟩
        have hjs : j ≠ s := fun h => hj (h ▸ hs_in)
        have hgv_def : g_vert q = (1 - α_q q)⁻¹ • (p_q q - α_q q • Pi.single s (1 : ℝ)) :=
          ite_cond_eq_false _ _ (eq_false hqv)
        rw [hgv_def]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hp_in.2.2 j hj,
          Pi.single_eq_of_ne hjs, mul_zero, sub_zero]
    refine ⟨hs_in, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hLinEq : g_v w = ∑ q ∈ zhTetFinset t', w q • g_vert q := by
      change ∑ q : Fin K'.n, w q • g_vert q = _
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => ?_
      rw [hw.2.2 q hq_not, zero_smul]
    have hw_sum : ∑ q ∈ zhTetFinset t', w q = 1 := by
      have hSubSum : ∑ q ∈ zhTetFinset t', w q = ∑ q : Fin K'.n, w q :=
        Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => hw.2.2 q hq_not
      rw [hSubSum, hw.2.1]
    rw [hLinEq]
    exact (hConvSimp (zhTetFinset t)).sum_mem (fun q _ => hw.1 q) hw_sum hVertIn

  have hg_maps : Set.MapsTo g_v (K'.closedStar v') (K₁.closedStar s) := by
    rintro w ⟨t', ht', hv', hw⟩
    obtain ⟨t, ht, ht'_emit⟩ := (hMemTets_K' t').mp ht'
    have hSub : ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ((hEmitRad t ht t' ht'_emit).2.2.2.2.2.2 z hz).2
    obtain ⟨hs_t, hg_sub⟩ := hg_simp t t' hv' hSub
    exact ⟨t, ht, hs_t, hg_sub ⟨w, hw, rfl⟩⟩

  have hIotaExpand : ∀ w : Fin K'.n → ℝ,
      ι_ref w =
        (w v' + ∑ q ∈ Finset.univ.erase v', w q * α_q q) • Pi.single s (1 : ℝ) +
        ∑ q ∈ Finset.univ.erase v', (w q * (1 - α_q q)) • g_vert q := by
    intro w
    rw [hIotaSum w, ← Finset.add_sum_erase Finset.univ (fun q => w q • p_q q) (Finset.mem_univ v')]
    have hv'_term : w v' • p_q v' = w v' • Pi.single s (1 : ℝ) := by
      dsimp [p_q]; rw [hp_eq]
    have hRest : ∑ q ∈ Finset.univ.erase v', w q • p_q q =
        ∑ q ∈ Finset.univ.erase v',
          ((w q * α_q q) • Pi.single s (1 : ℝ) + (w q * (1 - α_q q)) • g_vert q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqv : q ≠ v' := Finset.ne_of_mem_erase hq
      rw [(hg_other q hqv).2.1, smul_add, smul_smul, smul_smul]
    rw [hv'_term, hRest, Finset.sum_add_distrib, ← Finset.sum_smul, ← add_assoc, ← add_smul]

  have hg_inj : Set.InjOn g_v (K'.closedStar v') := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rcases hw₁ with ⟨t'₁, ht'₁, hv'₁, hw₁_simp⟩
    rcases hw₂ with ⟨t'₂, ht'₂, hv'₂, hw₂_simp⟩
    let lam : ℝ := w₁ v'
    have hlam2 : w₂ v' = lam := by
      dsimp [lam]
      rw [← hg_coord w₁, ← hg_coord w₂, hEq]
    have hlam_le : lam ≤ 1 := (hSimpCoordBound hw₁_simp v').2
    by_cases hlam1 : lam = 1
    · have hw1_eq : w₁ = Pi.single v' (1 : ℝ) := hSimpEqSingle hw₁_simp hlam1
      have hw2_eq : w₂ = Pi.single v' (1 : ℝ) := hSimpEqSingle hw₂_simp (hlam2.trans hlam1)
      exact hw1_eq.trans hw2_eq.symm
    · have h1lam_pos : 0 < 1 - lam := by linarith [lt_of_le_of_ne hlam_le hlam1]
      have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
      let wh₁ : Fin K'.n → ℝ := fun q => if q = v' then 0 else (1 - lam)⁻¹ * w₁ q
      let wh₂ : Fin K'.n → ℝ := fun q => if q = v' then 0 else (1 - lam)⁻¹ * w₂ q
      have hDecomp_w : ∀ (w wh : Fin K'.n → ℝ),
          w v' = lam →
          (∀ q, wh q = if q = v' then 0 else (1 - lam)⁻¹ * w q) →
          w = lam • Pi.single v' (1 : ℝ) + (1 - lam) • wh := by
        intro w wh hwl hwh
        ext q
        by_cases hqv : q = v'
        · subst hqv; simp [hwh, hwl]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hqv,
            mul_zero, zero_add, hwh q, ite_cond_eq_false _ _ (eq_false hqv)]
          field_simp [h1lam_ne]
      have hw₁_dec : w₁ = lam • Pi.single v' (1 : ℝ) + (1 - lam) • wh₁ :=
        hDecomp_w w₁ wh₁ rfl (fun _ => rfl)
      have hw₂_dec : w₂ = lam • Pi.single v' (1 : ℝ) + (1 - lam) • wh₂ :=
        hDecomp_w w₂ wh₂ hlam2 (fun _ => rfl)
      have hwh_props : ∀ (w wh : Fin K'.n → ℝ) (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          v' ∈ zhTetFinset t' →
          w ∈ zhSimplexCarrier K'.n (zhTetFinset t') →
          w = lam • Pi.single v' (1 : ℝ) + (1 - lam) • wh →
          (∀ q, wh q = if q = v' then 0 else (1 - lam)⁻¹ * w q) →
          (∀ q, 0 ≤ wh q) ∧
          ∑ q ∈ Finset.univ.erase v', wh q = 1 ∧
          (∀ q ∉ zhTetFinset t', wh q = 0) := by
        intro w wh t' hv' hw hdec hwh
        have hnn : ∀ q, 0 ≤ wh q := by
          intro q; rw [hwh q]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1lam_pos)) (hw.1 q)
        have hsum_all : ∑ q : Fin K'.n, wh q = 1 := by
          have hw_sum := hw.2.1
          rw [hdec] at hw_sum
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Fintype.sum_pi_single', mul_one] at hw_sum
          exact mul_left_cancel₀ h1lam_ne (by linarith)
        have hsum_er : ∑ q ∈ Finset.univ.erase v', wh q = 1 := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ v'), hsum_all, hwh v']
          simp
        have hsupp : ∀ q ∉ zhTetFinset t', wh q = 0 := by
          intro q hq
          have hqv : q ≠ v' := fun h => hq (h ▸ hv')
          rw [hwh q, ite_cond_eq_false _ _ (eq_false hqv), hw.2.2 q hq, mul_zero]
        exact ⟨hnn, hsum_er, hsupp⟩
      obtain ⟨hwh₁_nn, hwh₁_sum, hwh₁_supp⟩ := hwh_props w₁ wh₁ t'₁ hv'₁ hw₁_simp hw₁_dec (fun _ => rfl)
      obtain ⟨hwh₂_nn, hwh₂_sum, hwh₂_supp⟩ := hwh_props w₂ wh₂ t'₂ hv'₂ hw₂_simp hw₂_dec (fun _ => rfl)
      have hgv_wh_eq : g_v wh₁ = g_v wh₂ := by
        have h1 : g_v w₁ = lam • g_v (Pi.single v' (1 : ℝ)) + (1 - lam) • g_v wh₁ := by
          rw [hw₁_dec, map_add, map_smul, map_smul]
        have h2 : g_v w₂ = lam • g_v (Pi.single v' (1 : ℝ)) + (1 - lam) • g_v wh₂ := by
          rw [hw₂_dec, map_add, map_smul, map_smul]
        rw [h1, h2] at hEq
        ext j
        have hj := congr_fun hEq j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
        exact mul_left_cancel₀ h1lam_ne (by linarith)
      let D₁ : ℝ := ∑ q ∈ Finset.univ.erase v', wh₁ q * (1 - α_q q)⁻¹
      let D₂ : ℝ := ∑ q ∈ Finset.univ.erase v', wh₂ q * (1 - α_q q)⁻¹
      have hD_ge1 : ∀ (wh : Fin K'.n → ℝ),
          (∀ q, 0 ≤ wh q) → ∑ q ∈ Finset.univ.erase v', wh q = 1 →
          1 ≤ ∑ q ∈ Finset.univ.erase v', wh q * (1 - α_q q)⁻¹ := by
        intro wh hnn hsum
        calc (1 : ℝ)
            = ∑ q ∈ Finset.univ.erase v', wh q := hsum.symm
          _ ≤ ∑ q ∈ Finset.univ.erase v', wh q * (1 - α_q q)⁻¹ := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqv : q ≠ v' := Finset.ne_of_mem_erase hq
              have hd_pos : 0 < 1 - α_q q := h1α_pos q hqv
              have hd_le1 : 1 - α_q q ≤ 1 := by linarith [(hp_q_props q).2.2.1]
              have hprod_nn : 0 ≤ wh q * (1 - α_q q)⁻¹ :=
                mul_nonneg (hnn q) (inv_nonneg.mpr (le_of_lt hd_pos))
              calc wh q = (wh q * (1 - α_q q)⁻¹) * (1 - α_q q) := by
                    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hd_pos), mul_one]
                _ ≤ (wh q * (1 - α_q q)⁻¹) * 1 := mul_le_mul_of_nonneg_left hd_le1 hprod_nn
                _ = wh q * (1 - α_q q)⁻¹ := mul_one _
      have hD₁_pos : 0 < D₁ := lt_of_lt_of_le one_pos (hD_ge1 wh₁ hwh₁_nn hwh₁_sum)
      have hD₂_pos : 0 < D₂ := lt_of_lt_of_le one_pos (hD_ge1 wh₂ hwh₂_nn hwh₂_sum)
      let ε : ℝ := min (1 / (2 * D₁)) (1 / (2 * D₂))
      have hε_pos : 0 < ε := lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith))
      let W₁ : Fin K'.n → ℝ := fun q => if q = v' then 1 - ε * D₁ else ε * wh₁ q * (1 - α_q q)⁻¹
      let W₂ : Fin K'.n → ℝ := fun q => if q = v' then 1 - ε * D₂ else ε * wh₂ q * (1 - α_q q)⁻¹
      have hW_props : ∀ (wh W : Fin K'.n → ℝ) (D : ℝ)
          (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          t' ∈ K'.tets → v' ∈ zhTetFinset t' →
          0 < D → ε ≤ 1 / (2 * D) →
          wh v' = 0 →
          (∀ q, 0 ≤ wh q) →
          ∑ q ∈ Finset.univ.erase v', wh q = 1 →
          (∀ q ∉ zhTetFinset t', wh q = 0) →
          D = ∑ q ∈ Finset.univ.erase v', wh q * (1 - α_q q)⁻¹ →
          (∀ q, W q = if q = v' then 1 - ε * D else ε * wh q * (1 - α_q q)⁻¹) →
          W ∈ K'.carrier ∧ ι_ref W = (1 - ε) • Pi.single s (1 : ℝ) + ε • g_v wh := by
        intro wh W D t' ht' hv' hD_pos hε_le hwh_v' hwh_nn hwh_sum hwh_supp hD_eq hW_def
        have hεD_le : ε * D ≤ 1 / 2 := by
          calc ε * D ≤ (1 / (2 * D)) * D := mul_le_mul_of_nonneg_right hε_le (le_of_lt hD_pos)
            _ = 1 / 2 := by field_simp [ne_of_gt hD_pos]
        have hW_carr : W ∈ K'.carrier := by
          refine ⟨t', ht', ?_, ?_, ?_⟩
          · intro q; rw [hW_def q]
            split_ifs with hqv
            · linarith
            · exact mul_nonneg (mul_nonneg (le_of_lt hε_pos) (hwh_nn q))
                (inv_nonneg.mpr (le_of_lt (h1α_pos q hqv)))
          · rw [← Finset.add_sum_erase Finset.univ W (Finset.mem_univ v')]
            have hEr : ∑ q ∈ Finset.univ.erase v', W q = ε * D := by
              rw [hD_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q hq => ?_
              have hqv : q ≠ v' := Finset.ne_of_mem_erase hq
              rw [hW_def q, ite_cond_eq_false _ _ (eq_false hqv), mul_assoc]
            rw [hW_def v', hEr]
            simp only [↓reduceIte]
            ring
          · intro q hq
            have hqv : q ≠ v' := fun h => hq (h ▸ hv')
            rw [hW_def q, ite_cond_eq_false _ _ (eq_false hqv), hwh_supp q hq, mul_zero, zero_mul]
        have hIotaW : ι_ref W = (1 - ε) • Pi.single s (1 : ℝ) + ε • g_v wh := by
          rw [hIotaExpand W]
          have hCoeff : W v' + ∑ q ∈ Finset.univ.erase v', W q * α_q q = 1 - ε := by
            have hSub : ∑ q ∈ Finset.univ.erase v', W q * α_q q =
                ε * D - ε * (∑ q ∈ Finset.univ.erase v', wh q) := by
              rw [hD_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun q hq => ?_
              have hqv : q ≠ v' := Finset.ne_of_mem_erase hq
              have hd_ne : 1 - α_q q ≠ 0 := ne_of_gt (h1α_pos q hqv)
              rw [hW_def q, ite_cond_eq_false _ _ (eq_false hqv)]
              field_simp [hd_ne]
              ring
            rw [hW_def v', hSub, hwh_sum]
            simp only [↓reduceIte]
            ring
          have hVec : ∑ q ∈ Finset.univ.erase v', (W q * (1 - α_q q)) • g_vert q = ε • g_v wh := by
            have hgv_er : g_v wh = ∑ q ∈ Finset.univ.erase v', wh q • g_vert q := by
              change ∑ q : Fin K'.n, wh q • g_vert q = _
              rw [← Finset.add_sum_erase Finset.univ (fun q => wh q • g_vert q) (Finset.mem_univ v'),
                hwh_v', zero_smul, zero_add]
            rw [hgv_er, Finset.smul_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqv : q ≠ v' := Finset.ne_of_mem_erase hq
            have hd_ne : 1 - α_q q ≠ 0 := ne_of_gt (h1α_pos q hqv)
            rw [hW_def q, ite_cond_eq_false _ _ (eq_false hqv), smul_smul]
            congr 1
            field_simp [hd_ne]
          rw [hCoeff, hVec]
        exact ⟨hW_carr, hIotaW⟩
      obtain ⟨hW₁_carr, hIotaW₁⟩ :=
        hW_props wh₁ W₁ D₁ t'₁ ht'₁ hv'₁ hD₁_pos (min_le_left _ _) (by simp [wh₁])
          hwh₁_nn hwh₁_sum hwh₁_supp rfl (fun _ => rfl)
      obtain ⟨hW₂_carr, hIotaW₂⟩ :=
        hW_props wh₂ W₂ D₂ t'₂ ht'₂ hv'₂ hD₂_pos (min_le_right _ _) (by simp [wh₂])
          hwh₂_nn hwh₂_sum hwh₂_supp rfl (fun _ => rfl)
      have hIotaEq : ι_ref W₁ = ι_ref W₂ := by rw [hIotaW₁, hIotaW₂, hgv_wh_eq]
      have hW_eq : W₁ = W₂ := hInj_ref hW₁_carr hW₂_carr hIotaEq
      have hwh_eq : wh₁ = wh₂ := by
        ext q
        by_cases hqv : q = v'
        · subst hqv; simp [wh₁, wh₂]
        · have hWq := congr_fun hW_eq q
          dsimp [W₁, W₂] at hWq
          rw [ite_cond_eq_false _ _ (eq_false hqv), ite_cond_eq_false _ _ (eq_false hqv)] at hWq
          have hpos : 0 < ε * (1 - α_q q)⁻¹ :=
            mul_pos hε_pos (inv_pos.mpr (h1α_pos q hqv))
          nlinarith
      rw [hw₁_dec, hw₂_dec, hwh_eq]

  have hCompact_K' : IsCompact K'.carrier := by
    have hEq : K'.carrier =
        ⋃ t' ∈ K'.tets.toFinset, zhSimplexCarrier K'.n (zhTetFinset t') := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K'.tets.toFinset.finite_toSet.isCompact_biUnion
      (fun t' _ => hSimpCompact (zhTetFinset t'))

  have hCompact_star : IsCompact (K'.closedStar v') := by
    let S_star := (K'.tets.filter (fun t' => decide (v' ∈ zhTetFinset t'))).toFinset
    have hEq : K'.closedStar v' =
        ⋃ t' ∈ S_star, zhSimplexCarrier K'.n (zhTetFinset t') := by
      ext w
      simp [ZHCombMan3.closedStar, S_star, and_assoc]
    rw [hEq]
    exact S_star.finite_toSet.isCompact_biUnion (fun t' _ => hSimpCompact (zhTetFinset t'))

  have hg_surj : g_v '' K'.closedStar v' = K₁.closedStar s := by
    refine Set.Subset.antisymm hg_maps.image_subset ?_
    let Z_v' : Set (Fin K'.n → ℝ) := K'.carrier ∩ {w : Fin K'.n → ℝ | w v' = 0}
    have hCompact_Z : IsCompact Z_v' :=
      hCompact_K'.inter_right (isClosed_eq (continuous_apply v') continuous_const)
    let Y_bad : Set (Fin K₁.n → ℝ) := ι_ref '' Z_v'
    have hClosed_Ybad : IsClosed Y_bad :=
      (hCompact_Z.image ι_ref.continuous_of_finiteDimensional).isClosed
    have hs_not_bad : Pi.single s (1 : ℝ) ∉ Y_bad := by
      rintro ⟨w, ⟨hw_carr, hw0⟩, hw_eq⟩
      have hw0' : w v' = 0 := hw0
      have hw_single : w = Pi.single v' (1 : ℝ) :=
        hInj_ref hw_carr (hSingleCarr' v') (hw_eq.trans hp_eq.symm)
      rw [hw_single, Pi.single_eq_same] at hw0'
      norm_num at hw0'
    obtain ⟨r_bad, hr_bad_pos, hr_bad_ball⟩ :=
      Metric.isOpen_iff.mp hClosed_Ybad.isOpen_compl (Pi.single s (1 : ℝ)) hs_not_bad
    rintro z ⟨t, ht, hs_t, hz_simp⟩
    let μ : ℝ := z s
    have hμ_nn : 0 ≤ μ := hz_simp.1 s
    have hμ_le : μ ≤ 1 := (hSimpCoordBound hz_simp s).2
    by_cases hμ1 : μ = 1
    · have hz_eq : z = Pi.single s (1 : ℝ) := hSimpEqSingle hz_simp hμ1
      exact ⟨Pi.single v' (1 : ℝ), hSingleStar', by rw [hg_v', hz_eq]⟩
    · have h1μ_pos : 0 < 1 - μ := by linarith [lt_of_le_of_ne hμ_le hμ1]
      have h1μ_ne : 1 - μ ≠ 0 := ne_of_gt h1μ_pos
      let y : Fin K₁.n → ℝ := fun j => if j = s then 0 else (1 - μ)⁻¹ * z j
      have hy_s : y s = 0 := by simp [y]
      have hz_dec : z = μ • Pi.single s (1 : ℝ) + (1 - μ) • y := by
        ext j
        by_cases hjs : j = s
        · subst hjs; simp [y, μ]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hjs,
            mul_zero, zero_add, y, ite_cond_eq_false _ _ (eq_false hjs)]
          field_simp [h1μ_ne]
      have hy_simp : y ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
        refine ⟨?_, ?_, ?_⟩
        · intro j; dsimp [y]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1μ_pos)) (hz_simp.1 j)
        · have hz_sum := hz_simp.2.1
          rw [hz_dec] at hz_sum
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Fintype.sum_pi_single', mul_one] at hz_sum
          exact mul_left_cancel₀ h1μ_ne (by linarith)
        · intro j hj
          have hjs : j ≠ s := fun h => hj (h ▸ hs_t)
          dsimp [y]
          rw [ite_cond_eq_false _ _ (eq_false hjs), hz_simp.2.2 j hj, mul_zero]
      let denom_y : ℝ := 2 * (‖y - Pi.single s (1 : ℝ)‖ + 1)
      have hdenom_pos : 0 < denom_y := by
        dsimp [denom_y]; linarith [norm_nonneg (y - Pi.single s (1 : ℝ))]
      let θ : ℝ := min (1 / 2) (r_bad / denom_y)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr_bad_pos hdenom_pos)
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
      have h1θ_nn : 0 ≤ 1 - θ := by
        have hle : θ ≤ 1 / 2 := min_le_left _ _
        linarith
      let z_θ : Fin K₁.n → ℝ := (1 - θ) • Pi.single s (1 : ℝ) + θ • y
      have hz_θ_simp : z_θ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hConvSimp (zhTetFinset t) (hSingleSimp hs_t) hy_simp h1θ_nn (le_of_lt hθ_pos) (by ring)
      have hz_θ_carr : z_θ ∈ K₁.carrier := ⟨t, ht, hz_θ_simp⟩
      have hz_θ_ball : z_θ ∈ Metric.ball (Pi.single s (1 : ℝ)) r_bad := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : z_θ - Pi.single s (1 : ℝ) = θ • (y - Pi.single s (1 : ℝ)) := by
          ext j; simp only [z_θ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have hle1 : θ ≤ r_bad / denom_y := min_le_right _ _
        have hlt2 : ‖y - Pi.single s (1 : ℝ)‖ < denom_y := by
          dsimp [denom_y]; linarith [norm_nonneg (y - Pi.single s (1 : ℝ))]
        calc θ * ‖y - Pi.single s (1 : ℝ)‖
            ≤ (r_bad / denom_y) * ‖y - Pi.single s (1 : ℝ)‖ :=
              mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
          _ < (r_bad / denom_y) * denom_y :=
              mul_lt_mul_of_pos_left hlt2 (div_pos hr_bad_pos hdenom_pos)
          _ = r_bad := div_mul_cancel₀ r_bad (ne_of_gt hdenom_pos)
      have hz_θ_not_bad : z_θ ∉ Y_bad := hr_bad_ball hz_θ_ball
      rw [← hImg_ref] at hz_θ_carr
      rcases hz_θ_carr with ⟨w_θ, hw_θ_carr, hw_θ_eq⟩
      have hw_θ_v_ne : w_θ v' ≠ 0 := by
        intro h0
        exact hz_θ_not_bad ⟨w_θ, ⟨hw_θ_carr, h0⟩, hw_θ_eq⟩
      obtain ⟨t'_θ, ht'_θ, hw_θ_simp⟩ := hw_θ_carr
      have hv'_tθ : v' ∈ zhTetFinset t'_θ := by
        by_contra hnv
        exact hw_θ_v_ne (hw_θ_simp.2.2 v' hnv)
      have hExp := hIotaExpand w_θ
      rw [hw_θ_eq] at hExp
      have hCoeff_s : w_θ v' + ∑ q ∈ Finset.univ.erase v', w_θ q * α_q q = 1 - θ := by
        have heval_s := congr_fun hExp s
        simp only [z_θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          mul_one, hy_s, mul_zero, add_zero, Finset.sum_apply] at heval_s
        have hZeroSum : ∑ q ∈ Finset.univ.erase v', w_θ q * (1 - α_q q) * g_vert q s = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [(hg_other q (Finset.ne_of_mem_erase hq)).2.2.1, mul_zero]
        linarith
      have hDenom_θ : ∑ q ∈ Finset.univ.erase v', w_θ q * (1 - α_q q) = θ := by
        have hw_sum : ∑ q : Fin K'.n, w_θ q = 1 := hw_θ_simp.2.1
        rw [← Finset.add_sum_erase Finset.univ w_θ (Finset.mem_univ v')] at hw_sum
        have hSub : ∑ q ∈ Finset.univ.erase v', w_θ q * (1 - α_q q) =
            (∑ q ∈ Finset.univ.erase v', w_θ q) -
            (∑ q ∈ Finset.univ.erase v', w_θ q * α_q q) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
        linarith
      let wh : Fin K'.n → ℝ :=
        fun q => if q = v' then 0 else θ⁻¹ * (w_θ q * (1 - α_q q))
      have hwh_simp : wh ∈ zhSimplexCarrier K'.n (zhTetFinset t'_θ) := by
        refine ⟨?_, ?_, ?_⟩
        · intro q; dsimp [wh]
          split_ifs with hqv
          · exact le_rfl
          · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hθ_pos))
              (mul_nonneg (hw_θ_simp.1 q) (le_of_lt (h1α_pos q hqv)))
        · rw [← Finset.add_sum_erase Finset.univ wh (Finset.mem_univ v')]
          have hEr : ∑ q ∈ Finset.univ.erase v', wh q =
              θ⁻¹ * ∑ q ∈ Finset.univ.erase v', w_θ q * (1 - α_q q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqv : q ≠ v' := Finset.ne_of_mem_erase hq
            dsimp [wh]; rw [ite_cond_eq_false _ _ (eq_false hqv)]
          dsimp [wh]
          simp only [↓reduceIte, zero_add]
          rw [hEr, hDenom_θ, inv_mul_cancel₀ hθ_ne]
        · intro q hq
          have hqv : q ≠ v' := fun h => hq (h ▸ hv'_tθ)
          dsimp [wh]; rw [ite_cond_eq_false _ _ (eq_false hqv), hw_θ_simp.2.2 q hq, zero_mul, mul_zero]
      have hgv_wh : g_v wh = y := by
        have hgv_er : g_v wh =
            ∑ q ∈ Finset.univ.erase v', (θ⁻¹ * (w_θ q * (1 - α_q q))) • g_vert q := by
          change ∑ q : Fin K'.n, wh q • g_vert q = _
          rw [← Finset.add_sum_erase Finset.univ (fun q => wh q • g_vert q) (Finset.mem_univ v')]
          have hv0 : wh v' = 0 := by simp [wh]
          rw [hv0, zero_smul, zero_add]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqv : q ≠ v' := Finset.ne_of_mem_erase hq
          dsimp [wh]; rw [ite_cond_eq_false _ _ (eq_false hqv)]
        rw [hCoeff_s] at hExp
        ext j
        have hj := congr_fun hExp j
        simp only [z_θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hj
        have hsum_j : ∑ x ∈ Finset.univ.erase v', w_θ x * (1 - α_q x) * g_vert x j = θ * y j := by
          linarith
        rw [hgv_er]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hmul : ∑ q ∈ Finset.univ.erase v', θ⁻¹ * (w_θ q * (1 - α_q q)) * g_vert q j =
            θ⁻¹ * ∑ q ∈ Finset.univ.erase v', w_θ q * (1 - α_q q) * g_vert q j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        rw [hmul, hsum_j]
        field_simp [hθ_ne]
      let w : Fin K'.n → ℝ := μ • Pi.single v' (1 : ℝ) + (1 - μ) • wh
      have hw_simp : w ∈ zhSimplexCarrier K'.n (zhTetFinset t'_θ) :=
        hConvSimp (zhTetFinset t'_θ) (hSingleSimp hv'_tθ) hwh_simp hμ_nn (le_of_lt h1μ_pos) (by ring)
      refine ⟨w, ⟨t'_θ, ht'_θ, hv'_tθ, hw_simp⟩, ?_⟩
      dsimp [w]
      rw [map_add, map_smul, map_smul, hg_v', hgv_wh, ← hz_dec]

  have _ : CompactSpace ↥(K'.closedStar v') := isCompact_iff_compactSpace.mp hCompact_star
  let e_star : ↥(K'.closedStar v') ≃ ↥(K₁.closedStar s) :=
    Equiv.ofBijective
      (fun x => ⟨g_v x.1, hg_maps x.2⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hg_inj x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨z, hz⟩ => by
         rw [← hg_surj] at hz
         rcases hz with ⟨w, hw, rfl⟩
         exact ⟨⟨w, hw⟩, rfl⟩⟩

  have hCont_gv : Continuous ⇑g_v := g_v.continuous_of_finiteDimensional
  have hCont_estar : Continuous ⇑e_star :=
    (hCont_gv.comp continuous_subtype_val).subtype_mk _
  have hCont_estar_symm : Continuous ⇑e_star.symm :=
    hCont_estar.continuous_symm_of_equiv_compact_to_t2

  let g_inv : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun z =>
    if hz : z ∈ K₁.closedStar s then (e_star.symm ⟨z, hz⟩).1 else 0

  have hg_inv_cont : ContinuousOn g_inv (K₁.closedStar s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : (K₁.closedStar s).domRestrict g_inv =
        fun q : ↥(K₁.closedStar s) => (e_star.symm q).1 := by
      funext ⟨q, hq⟩
      simp [Set.domRestrict, g_inv, hq]
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_estar_symm

  have hg_inv_maps : Set.MapsTo g_inv (K₁.closedStar s) (K'.closedStar v') := by
    intro z hz
    simp only [g_inv, hz, ↓reduceDIte]
    exact (e_star.symm ⟨z, hz⟩).2

  have hg_left : ∀ w ∈ K'.closedStar v', g_inv (g_v w) = w := by
    intro w hw
    have hz : g_v w ∈ K₁.closedStar s := hg_maps hw
    simp only [g_inv, hz, ↓reduceDIte]
    exact congrArg Subtype.val (e_star.symm_apply_apply ⟨w, hw⟩)

  have hg_right : ∀ z ∈ K₁.closedStar s, g_v (g_inv z) = z := by
    intro z hz
    simp only [g_inv, hz, ↓reduceDIte]
    exact congrArg Subtype.val (e_star.apply_symm_apply ⟨z, hz⟩)

  have hg_link : g_v '' {w ∈ K'.closedStar v' | w v' = 0} =
      {z ∈ K₁.closedStar s | z s = 0} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw_star, hw0⟩, rfl⟩
      exact ⟨hg_maps hw_star, (hg_coord w).trans hw0⟩
    · rintro ⟨hz_star, hz0⟩
      refine ⟨g_inv z, ⟨hg_inv_maps hz_star, ?_⟩, hg_right z hz_star⟩
      rw [← hg_coord (g_inv z), hg_right z hz_star, hz0]

  have hg_bdry : (∀ w : Fin K'.n → ℝ, (ι_ref w) s = w v') →
      g_v '' (K'.closedStar v' ∩ K'.bdryCarrier) =
        K₁.closedStar s ∩ K₁.bdryCarrier := by
    intro hCoord_s
    have hgv_eq_iota : ∀ w : Fin K'.n → ℝ, g_v w = ι_ref w := by
      intro w
      have hVertEq : ∀ q : Fin K'.n, g_vert q = p_q q := by
        intro q
        by_cases hqv : q = v'
        · subst hqv; simp [g_vert, p_q, hp_eq]
        · have hα0 : α_q q = 0 := by
            change (ι_ref (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)) s = 0
            rw [hCoord_s (Pi.single q (1 : ℝ)), Pi.single_eq_of_ne (Ne.symm hqv)]
          dsimp [g_vert]
          rw [ite_cond_eq_false _ _ (eq_false hqv), hα0, sub_zero, inv_one,
            zero_smul, sub_zero, one_smul]
      have h1 : g_v w = ∑ q : Fin K'.n, w q • p_q q := by
        change ∑ q : Fin K'.n, w q • g_vert q = _
        exact Finset.sum_congr rfl fun q _ => by rw [hVertEq q]
      exact h1.trans (hIotaSum w).symm
    ext z
    constructor
    · rintro ⟨w, ⟨hw_star, hw_bdry⟩, rfl⟩
      refine ⟨hg_maps hw_star, ?_⟩
      rw [hgv_eq_iota w, ← hBdry_ref]
      exact ⟨w, hw_bdry, rfl⟩
    · rintro ⟨hz_star, hz_bdry⟩
      let w := g_inv z
      have hw_star : w ∈ K'.closedStar v' := hg_inv_maps hz_star
      have hgw : g_v w = z := hg_right z hz_star
      have hiw : ι_ref w = z := (hgv_eq_iota w).symm.trans hgw
      rw [← hBdry_ref] at hz_bdry
      rcases hz_bdry with ⟨w₂, hw₂_bdry, hw₂_eq⟩
      have hw_eq_w2 : w = w₂ :=
        hInj_ref (hStarSubCarr K' v' hw_star) (hBdrySubCarr K' hw₂_bdry) (hiw.trans hw₂_eq.symm)
      exact ⟨w, ⟨hw_star, hw_eq_w2 ▸ hw₂_bdry⟩, hgw⟩

  
  
  
  have hCard3_le : ∀ {m : ℕ} (a b c : Fin m), ({a, b, c} : Finset (Fin m)).card ≤ 3 := by
    intro m a b c
    calc ({a, b, c} : Finset (Fin m)).card
        ≤ ({b, c} : Finset (Fin m)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin m)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hDistinct4 : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset τ).card = 4 →
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2.1 ∧ τ.1 ≠ τ.2.2.2 ∧
      τ.2.1 ≠ τ.2.2.1 ∧ τ.2.1 ≠ τ.2.2.2 ∧ τ.2.2.1 ≠ τ.2.2.2 := by
    intro m τ h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have hsub : zhTetFinset τ = {τ.2.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.2.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.2.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.2.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.2.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.2.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.1, τ.2.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.1 τ.2.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset τ = {τ.1, τ.2.1, τ.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le τ.1 τ.2.1 τ.2.2.2; rw [← hsub, h4] at hle; omega

  have hBaryCombMem : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (lam : Fin 4 → ℝ),
      (∀ r : Fin 4, 0 ≤ lam r) → (∑ r : Fin 4, lam r = 1) →
      zhTetBaryComb m τ lam ∈ zhSimplexCarrier m (zhTetFinset τ) := by
    intro m τ lam hnonneg hsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : 0 ≤ (Pi.single τ.1 (1 : ℝ) : Fin m → ℝ) i := by by_cases h : i = τ.1 <;> simp [h]
      have h1 : 0 ≤ (Pi.single τ.2.1 (1 : ℝ) : Fin m → ℝ) i := by by_cases h : i = τ.2.1 <;> simp [h]
      have h2 : 0 ≤ (Pi.single τ.2.2.1 (1 : ℝ) : Fin m → ℝ) i := by by_cases h : i = τ.2.2.1 <;> simp [h]
      have h3 : 0 ≤ (Pi.single τ.2.2.2 (1 : ℝ) : Fin m → ℝ) i := by by_cases h : i = τ.2.2.2 <;> simp [h]
      nlinarith [hnonneg 0, hnonneg 1, hnonneg 2, hnonneg 3]
    · simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      rw [Fin.sum_univ_four] at hsum
      exact hsum
    · intro i hi
      have hi0 : i ≠ τ.1 := fun h => hi (by simp [zhTetFinset, h])
      have hi1 : i ≠ τ.2.1 := fun h => hi (by simp [zhTetFinset, h])
      have hi2 : i ≠ τ.2.2.1 := fun h => hi (by simp [zhTetFinset, h])
      have hi3 : i ≠ τ.2.2.2 := fun h => hi (by simp [zhTetFinset, h])
      simp [zhTetBaryComb, hi0, hi1, hi2, hi3]

  have hStdEmbedMem : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) {u : R3},
      u ∈ stdTetSet3 → zhStdTetEmbed m τ u ∈ zhSimplexCarrier m (zhTetFinset τ) := by
    intro m τ u ⟨hu0, hu1, hu2, husum⟩
    refine hBaryCombMem τ ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] ?_ ?_
    · intro r; fin_cases r <;> dsimp <;> linarith
    · rw [Fin.sum_univ_four]; dsimp; ring

  have hCoordProjEmbed : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset τ).card = 4 → ∀ u : R3, c2aTetCoordProj τ (zhStdTetEmbed m τ u) = u := by
    intro m τ h4 u
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 τ h4
    ext i
    fin_cases i <;>
      simp [c2aTetCoordProj, zhStdTetEmbed, zhTetBaryComb, BraidClosure.mkR3,
        h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03,
        Ne.symm h12, Ne.symm h13, Ne.symm h23]

  have hSimpToStdEmbed : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset τ).card = 4 → ∀ z ∈ zhSimplexCarrier m (zhTetFinset τ),
        c2aTetCoordProj τ z ∈ stdTetSet3 ∧
        zhStdTetEmbed m τ (c2aTetCoordProj τ z) = z := by
    intro m τ h4 z hz
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 τ h4
    have hSubSum : ∑ j ∈ zhTetFinset τ, z j = ∑ j : Fin m, z j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hz.2.2 j hj
    have h4sum : z τ.1 + z τ.2.1 + z τ.2.2.1 + z τ.2.2.2 = 1 := by
      have hMem1 : τ.1 ∉ ({τ.2.1, τ.2.2.1, τ.2.2.2} : Finset (Fin m)) := by
        simp [h01, h02, h03]
      have hMem2 : τ.2.1 ∉ ({τ.2.2.1, τ.2.2.2} : Finset (Fin m)) := by
        simp [h12, h13]
      have hMem3 : τ.2.2.1 ∉ ({τ.2.2.2} : Finset (Fin m)) := by
        simp [h23]
      have hexp : ∑ j ∈ zhTetFinset τ, z j = z τ.1 + (z τ.2.1 + (z τ.2.2.1 + z τ.2.2.2)) := by
        dsimp [zhTetFinset]
        rw [Finset.sum_insert hMem1, Finset.sum_insert hMem2, Finset.sum_insert hMem3,
          Finset.sum_singleton]
      linarith [hSubSum, hz.2.1]
    have hu0 : (c2aTetCoordProj τ z) 0 = z τ.2.1 := by simp [c2aTetCoordProj, BraidClosure.mkR3]
    have hu1 : (c2aTetCoordProj τ z) 1 = z τ.2.2.1 := by simp [c2aTetCoordProj, BraidClosure.mkR3]
    have hu2 : (c2aTetCoordProj τ z) 2 = z τ.2.2.2 := by simp [c2aTetCoordProj, BraidClosure.mkR3]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hu0]; exact hz.1 τ.2.1
    · rw [hu1]; exact hz.1 τ.2.2.1
    · rw [hu2]; exact hz.1 τ.2.2.2
    · rw [hu0, hu1, hu2]; linarith [hz.1 τ.1]
    · ext j
      simp only [zhStdTetEmbed, zhTetBaryComb, hu0, hu1, hu2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have htau1 : 1 - z τ.2.1 - z τ.2.2.1 - z τ.2.2.2 = z τ.1 := by linarith
      rw [htau1]
      by_cases hj : j ∈ zhTetFinset τ
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;>
          simp [h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03,
            Ne.symm h12, Ne.symm h13, Ne.symm h23]
      · have hj0 : j ≠ τ.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj1 : j ≠ τ.2.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj2 : j ≠ τ.2.2.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj3 : j ≠ τ.2.2.2 := fun h => hj (by simp [zhTetFinset, h])
        simp [hj0, hj1, hj2, hj3, hz.2.2 j hj]

  have hStdEmbedAffComb : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m)
      (P₀ P₁ P₂ P₃ : R3) (b₀ b₁ b₂ b₃ : ℝ),
      b₀ + b₁ + b₂ + b₃ = 1 →
      zhStdTetEmbed m τ (b₀ • P₀ + b₁ • P₁ + b₂ • P₂ + b₃ • P₃) =
        b₀ • zhStdTetEmbed m τ P₀ + b₁ • zhStdTetEmbed m τ P₁ +
        b₂ • zhStdTetEmbed m τ P₂ + b₃ • zhStdTetEmbed m τ P₃ := by
    intro m τ P₀ P₁ P₂ P₃ b₀ b₁ b₂ b₃ hb
    ext j
    simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : 1 - (b₀ * P₀ 0 + b₁ * P₁ 0 + b₂ * P₂ 0 + b₃ * P₃ 0) -
        (b₀ * P₀ 1 + b₁ * P₁ 1 + b₂ * P₂ 1 + b₃ * P₃ 1) -
        (b₀ * P₀ 2 + b₁ * P₁ 2 + b₂ * P₂ 2 + b₃ * P₃ 2) =
        b₀ * (1 - P₀ 0 - P₀ 1 - P₀ 2) + b₁ * (1 - P₁ 0 - P₁ 1 - P₁ 2) +
        b₂ * (1 - P₂ 0 - P₂ 1 - P₂ 2) + b₃ * (1 - P₃ 0 - P₃ 1 - P₃ 2) := by
      calc 1 - (b₀ * P₀ 0 + b₁ * P₁ 0 + b₂ * P₂ 0 + b₃ * P₃ 0) -
            (b₀ * P₀ 1 + b₁ * P₁ 1 + b₂ * P₂ 1 + b₃ * P₃ 1) -
            (b₀ * P₀ 2 + b₁ * P₁ 2 + b₂ * P₂ 2 + b₃ * P₃ 2)
          = (b₀ + b₁ + b₂ + b₃) - (b₀ * P₀ 0 + b₁ * P₁ 0 + b₂ * P₂ 0 + b₃ * P₃ 0) -
              (b₀ * P₀ 1 + b₁ * P₁ 1 + b₂ * P₂ 1 + b₃ * P₃ 1) -
              (b₀ * P₀ 2 + b₁ * P₁ 2 + b₂ * P₂ 2 + b₃ * P₃ 2) := by rw [hb]
        _ = _ := by ring
    rw [h1]
    ring

  let pos_rad : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K'.n → R3 :=
    fun t q => c2aTetCoordProj t (g_v (Pi.single q (1 : ℝ)))

  let scale : Fin K'.n → ℝ := fun q => if q = v' then 1 else (1 - α_q q)⁻¹

  have hScalePos : ∀ q : Fin K'.n, 0 < scale q := by
    intro q; dsimp [scale]
    split_ifs with hqv
    · exact one_pos
    · exact inv_pos.mpr (h1α_pos q hqv)

  have hRadGeom : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
      (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht →
      v' ∈ zhTetFinset t' →
      let T_rad : Tet3 :=
        (pos_rad t t'.1, pos_rad t t'.2.1, pos_rad t t'.2.2.1, pos_rad t t'.2.2.2)
      s ∈ zhTetFinset t ∧
      0 < tetDet T_rad ∧
      pos_rad t t'.1 ∈ stdTetSet3 ∧ pos_rad t t'.2.1 ∈ stdTetSet3 ∧
      pos_rad t t'.2.2.1 ∈ stdTetSet3 ∧ pos_rad t t'.2.2.2 ∈ stdTetSet3 ∧
      (∀ u : R3, g_v (zhStdTetEmbed K'.n t' u) =
        zhStdTetEmbed K₁.n t
          ((Fintype.linearCombination ℝ (pos_rad t)) (zhStdTetEmbed K'.n t' u))) := by
    intro t ht t' ht' hv'
    dsimp only
    have h4_t : (zhTetFinset t).card = 4 := hCard4_K1 t ht
    obtain ⟨hDet_t', _, _, _, _, hIotaVert_t', hIotaSimp_t'⟩ := hEmitRad t ht t' ht'
    have hSub : ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t) := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hIotaSimp_t' w hw).2
    obtain ⟨hs_t, hg_sub⟩ := hg_simp t t' hv' hSub
    have hRadVert : ∀ q ∈ zhTetFinset t',
        pos_rad t q ∈ stdTetSet3 ∧
        zhStdTetEmbed K₁.n t (pos_rad t q) = g_v (Pi.single q (1 : ℝ)) := by
      intro q hq
      have hgv_mem : g_v (Pi.single q (1 : ℝ)) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hg_sub ⟨Pi.single q (1 : ℝ), hSingleSimp hq, rfl⟩
      exact hSimpToStdEmbed t h4_t (g_v (Pi.single q (1 : ℝ))) hgv_mem
    let pos_t : Fin K'.n → R3 :=
      fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)
    have hProjIota : ∀ q ∈ zhTetFinset t', c2aTetCoordProj t (p_q q) = pos_t q := by
      intro q hq
      change c2aTetCoordProj t (ι_ref_raw (Pi.single q 1)) = pos_t q
      rw [hIotaVert_t' q hq]
      exact hCoordProjEmbed t h4_t (pos_t q)
    have hRadScale : ∀ q ∈ zhTetFinset t',
        pos_rad t q = pos_t v' + scale q • (pos_t q - pos_t v') := by
      intro q hq
      by_cases hqv : q = v'
      · subst hqv
        dsimp [pos_rad]
        rw [hg_v', ← hp_eq, hProjIota q hq, sub_self, smul_zero, add_zero]
      · dsimp [pos_rad, scale]
        rw [ite_cond_eq_false _ _ (eq_false hqv), hg_single q, (hg_other q hqv).1,
          map_add, map_smul, map_sub, ← hp_eq, hProjIota v' hv', hProjIota q hq]
    have hDetPos : 0 < tetDet
        (pos_rad t t'.1, pos_rad t t'.2.1, pos_rad t t'.2.2.1, pos_rad t t'.2.2.2) := by
      have hm0 : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
      have hm1 : t'.2.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
      have hm2 : t'.2.2.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
      have hm3 : t'.2.2.2 ∈ zhTetFinset t' := by simp [zhTetFinset]
      rw [hRadScale t'.1 hm0, hRadScale t'.2.1 hm1, hRadScale t'.2.2.1 hm2, hRadScale t'.2.2.2 hm3]
      have hc0 : 0 < scale t'.1 := hScalePos t'.1
      have hc1 : 0 < scale t'.2.1 := hScalePos t'.2.1
      have hc2 : 0 < scale t'.2.2.1 := hScalePos t'.2.2.1
      have hc3 : 0 < scale t'.2.2.2 := hScalePos t'.2.2.2
      have hv_cases : v' = t'.1 ∨ v' = t'.2.1 ∨ v' = t'.2.2.1 ∨ v' = t'.2.2.2 := by
        simpa [zhTetFinset] using hv'
      rcases hv_cases with hEq | hEq | hEq | hEq
      · rw [hEq]
        have hId : tetDet
            (pos_t t'.1 + scale t'.1 • (pos_t t'.1 - pos_t t'.1),
             pos_t t'.1 + scale t'.2.1 • (pos_t t'.2.1 - pos_t t'.1),
             pos_t t'.1 + scale t'.2.2.1 • (pos_t t'.2.2.1 - pos_t t'.1),
             pos_t t'.1 + scale t'.2.2.2 • (pos_t t'.2.2.2 - pos_t t'.1)) =
            scale t'.2.1 * scale t'.2.2.1 * scale t'.2.2.2 *
              tetDet (pos_t t'.1, pos_t t'.2.1, pos_t t'.2.2.1, pos_t t'.2.2.2) := by
          unfold tetDet det3Vec
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hId]
        exact mul_pos (mul_pos (mul_pos hc1 hc2) hc3) hDet_t'
      · rw [hEq]
        have hId : tetDet
            (pos_t t'.2.1 + scale t'.1 • (pos_t t'.1 - pos_t t'.2.1),
             pos_t t'.2.1 + scale t'.2.1 • (pos_t t'.2.1 - pos_t t'.2.1),
             pos_t t'.2.1 + scale t'.2.2.1 • (pos_t t'.2.2.1 - pos_t t'.2.1),
             pos_t t'.2.1 + scale t'.2.2.2 • (pos_t t'.2.2.2 - pos_t t'.2.1)) =
            scale t'.1 * scale t'.2.2.1 * scale t'.2.2.2 *
              tetDet (pos_t t'.1, pos_t t'.2.1, pos_t t'.2.2.1, pos_t t'.2.2.2) := by
          unfold tetDet det3Vec
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hId]
        exact mul_pos (mul_pos (mul_pos hc0 hc2) hc3) hDet_t'
      · rw [hEq]
        have hId : tetDet
            (pos_t t'.2.2.1 + scale t'.1 • (pos_t t'.1 - pos_t t'.2.2.1),
             pos_t t'.2.2.1 + scale t'.2.1 • (pos_t t'.2.1 - pos_t t'.2.2.1),
             pos_t t'.2.2.1 + scale t'.2.2.1 • (pos_t t'.2.2.1 - pos_t t'.2.2.1),
             pos_t t'.2.2.1 + scale t'.2.2.2 • (pos_t t'.2.2.2 - pos_t t'.2.2.1)) =
            scale t'.1 * scale t'.2.1 * scale t'.2.2.2 *
              tetDet (pos_t t'.1, pos_t t'.2.1, pos_t t'.2.2.1, pos_t t'.2.2.2) := by
          unfold tetDet det3Vec
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hId]
        exact mul_pos (mul_pos (mul_pos hc0 hc1) hc3) hDet_t'
      · rw [hEq]
        have hId : tetDet
            (pos_t t'.2.2.2 + scale t'.1 • (pos_t t'.1 - pos_t t'.2.2.2),
             pos_t t'.2.2.2 + scale t'.2.1 • (pos_t t'.2.1 - pos_t t'.2.2.2),
             pos_t t'.2.2.2 + scale t'.2.2.1 • (pos_t t'.2.2.1 - pos_t t'.2.2.2),
             pos_t t'.2.2.2 + scale t'.2.2.2 • (pos_t t'.2.2.2 - pos_t t'.2.2.2)) =
            scale t'.1 * scale t'.2.1 * scale t'.2.2.1 *
              tetDet (pos_t t'.1, pos_t t'.2.1, pos_t t'.2.2.1, pos_t t'.2.2.2) := by
          unfold tetDet det3Vec
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hId]
        exact mul_pos (mul_pos (mul_pos hc0 hc1) hc2) hDet_t'
    refine ⟨hs_t, hDetPos,
      (hRadVert t'.1 (by simp [zhTetFinset])).1,
      (hRadVert t'.2.1 (by simp [zhTetFinset])).1,
      (hRadVert t'.2.2.1 (by simp [zhTetFinset])).1,
      (hRadVert t'.2.2.2 (by simp [zhTetFinset])).1,
      fun u => ?_⟩
    have hLinComb : (Fintype.linearCombination ℝ (pos_rad t)) (zhStdTetEmbed K'.n t' u) =
        (1 - u 0 - u 1 - u 2) • pos_rad t t'.1 +
        u 0 • pos_rad t t'.2.1 +
        u 1 • pos_rad t t'.2.2.1 +
        u 2 • pos_rad t t'.2.2.2 := by
      dsimp [zhStdTetEmbed, zhTetBaryComb]
      simp only [map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]
    rw [hLinComb, hStdEmbedAffComb t (pos_rad t t'.1) (pos_rad t t'.2.1)
      (pos_rad t t'.2.2.1) (pos_rad t t'.2.2.2)
      (1 - u 0 - u 1 - u 2) (u 0) (u 1) (u 2) (by ring)]
    rw [(hRadVert t'.1 (by simp [zhTetFinset])).2,
        (hRadVert t'.2.1 (by simp [zhTetFinset])).2,
        (hRadVert t'.2.2.1 (by simp [zhTetFinset])).2,
        (hRadVert t'.2.2.2 (by simp [zhTetFinset])).2]
    dsimp [zhStdTetEmbed, zhTetBaryComb]
    simp only [map_add, map_smul]

  have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext y; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {y : R3 | inner ℝ p.1 y ≤ p.2} ∩ polyCellSet ps := by
        ext y; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le ((continuous_const : Continuous fun _ : R3 => p.1).inner continuous_id)
        continuous_const).inter ih

  have hRadTile : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      s ∈ zhTetFinset t →
      ∀ u ∈ stdTetSet3,
        ∃ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
          v' ∈ zhTetFinset t' ∧
          u ∈ polyCellSet (tetCell
            (pos_rad t t'.1, pos_rad t t'.2.1, pos_rad t t'.2.2.1, pos_rad t t'.2.2.2)) := by
    intro t ht hs_t
    let E_v' : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
      (c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht).filter
        (fun t' => decide (v' ∈ zhTetFinset t'))
    let U_cov : Set R3 :=
      ⋃ t' ∈ E_v'.toFinset, polyCellSet (tetCell
        (pos_rad t t'.1, pos_rad t t'.2.1, pos_rad t t'.2.2.1, pos_rad t t'.2.2.2))
    have hClosed_U : IsClosed U_cov :=
      E_v'.toFinset.finite_toSet.isClosed_biUnion (fun t' _ => hPolyClosed _)
    have hOpenSub : wtOpenTet3 ⊆ U_cov := by
      intro u ⟨hu0, hu1, hu2, husum⟩
      have hu_std : u ∈ stdTetSet3 := ⟨le_of_lt hu0, le_of_lt hu1, le_of_lt hu2, le_of_lt husum⟩
      let z := zhStdTetEmbed K₁.n t u
      have h4_t : (zhTetFinset t).card = 4 := hCard4_K1 t ht
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 t h4_t
      have hz_pos : ∀ x ∈ zhTetFinset t, 0 < z x := by
        intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · have hz0 : z t.1 = 1 - u 0 - u 1 - u 2 := by
            simp [z, zhStdTetEmbed, zhTetBaryComb, h01, h02, h03,
              Ne.symm h01, Ne.symm h02, Ne.symm h03]
          linarith
        · have hz1 : z t.2.1 = u 0 := by
            simp [z, zhStdTetEmbed, zhTetBaryComb, h01, h12, h13,
              Ne.symm h01, Ne.symm h12, Ne.symm h13]
          linarith
        · have hz2 : z t.2.2.1 = u 1 := by
            simp [z, zhStdTetEmbed, zhTetBaryComb, h02, h12, h23,
              Ne.symm h02, Ne.symm h12, Ne.symm h23]
          linarith
        · have hz3 : z t.2.2.2 = u 2 := by
            simp [z, zhStdTetEmbed, zhTetBaryComb, h03, h13, h23,
              Ne.symm h03, Ne.symm h13, Ne.symm h23]
          linarith
      have hz_star : z ∈ K₁.closedStar s := ⟨t, ht, hs_t, hStdEmbedMem t hu_std⟩
      rw [← hg_surj] at hz_star
      obtain ⟨w, ⟨t', ht'_mem, hv'_t', hw_simp⟩, hgw⟩ := hz_star
      obtain ⟨t₁, ht₁, ht'_emit⟩ := (hMemTets_K' t').mp ht'_mem
      have hSub1 : ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
        rintro _ ⟨w', hw', rfl⟩
        exact ((hEmitRad t₁ ht₁ t' ht'_emit).2.2.2.2.2.2 w' hw').2
      have hz_in_t1 : z ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
        rw [← hgw]
        exact (hg_simp t₁ t' hv'_t' hSub1).2 ⟨w, hw_simp, rfl⟩
      have hSubFin : zhTetFinset t ⊆ zhTetFinset t₁ := by
        intro x hx
        by_contra hnx
        have h0 := hz_in_t1.2.2 x hnx
        linarith [hz_pos x hx]
      have hEqFin : zhTetFinset t = zhTetFinset t₁ :=
        Finset.eq_of_subset_of_card_le hSubFin
          (by rw [hCard4_K1 t₁ ht₁, h4_t])
      have ht_eq : t = t₁ := List.inj_on_of_nodup_map hNodup_K1 ht ht₁ hEqFin
      subst ht_eq
      have ht'_Ev : t' ∈ E_v'.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht'_emit, decide_eq_true_eq.mpr hv'_t'⟩)
      obtain ⟨_, hDet_rad, _, _, _, _, hFact_rad⟩ := hRadGeom t ht t' ht'_emit hv'_t'
      obtain ⟨hu'_std, hw_eq⟩ := hSimpToStdEmbed t' (hCard4_K' t' ht'_mem) w hw_simp
      let u' := c2aTetCoordProj t' w
      let b' : Fin 4 → ℝ := ![1 - u' 0 - u' 1 - u' 2, u' 0, u' 1, u' 2]
      let T_rad : Tet3 :=
        (pos_rad t t'.1, pos_rad t t'.2.1, pos_rad t t'.2.2.1, pos_rad t t'.2.2.2)
      have hb'_nn : ∀ q : Fin 4, 0 ≤ b' q := by
        intro q; fin_cases q <;> dsimp [b'] <;> linarith [hu'_std.1, hu'_std.2.1, hu'_std.2.2.1, hu'_std.2.2.2]
      have hb'_sum : ∑ q : Fin 4, b' q = 1 := by
        rw [Fin.sum_univ_four]; dsimp [b']; ring
      have hEvalEq : (Fintype.linearCombination ℝ (pos_rad t)) (zhStdTetEmbed K'.n t' u') =
          pssTetEval T_rad b' := by
        dsimp [zhStdTetEmbed, zhTetBaryComb, pssTetEval, T_rad, b']
        simp only [map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]
      have hu_eq_eval : u = pssTetEval T_rad b' := by
        have hEmbEq : zhStdTetEmbed K₁.n t u = zhStdTetEmbed K₁.n t (pssTetEval T_rad b') := by
          change z = _
          rw [← hgw, ← hw_eq, hFact_rad u', hEvalEq]
        have hProj := congrArg (c2aTetCoordProj t) hEmbEq
        rwa [hCoordProjEmbed t h4_t u, hCoordProjEmbed t h4_t (pssTetEval T_rad b')] at hProj
      obtain ⟨hCellIff, _, hBaryEval, _⟩ := hTetPull.1 T_rad hDet_rad
      have hu_cell : u ∈ polyCellSet (tetCell T_rad) := by
        rw [hCellIff u, hu_eq_eval, hBaryEval b' hb'_sum]
        exact ⟨hb'_nn, hb'_sum⟩
      exact Set.mem_biUnion ht'_Ev hu_cell
    intro u hu_std
    have hu_in_U : u ∈ U_cov := by
      rw [← hClosed_U.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let b_cent : R3 := BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 4)
      let denom : ℝ := 2 * (‖b_cent - u‖ + 1)
      have hdenom_pos : 0 < denom := by dsimp [denom]; linarith [norm_nonneg (b_cent - u)]
      let θ : ℝ := min (1 / 2) (ε / denom)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε hdenom_pos)
      have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
      have h1θ_pos : 0 < 1 - θ := by linarith
      let u_θ : R3 := (1 - θ) • u + θ • b_cent
      have hu_θ_open : u_θ ∈ wtOpenTet3 := by
        have hc0 : b_cent 0 = 1 / 4 := by simp [b_cent, BraidClosure.mkR3]
        have hc1 : b_cent 1 = 1 / 4 := by simp [b_cent, BraidClosure.mkR3]
        have hc2 : b_cent 2 = 1 / 4 := by simp [b_cent, BraidClosure.mkR3]
        have hp0 : u_θ 0 = (1 - θ) * u 0 + θ * (1 / 4) := by
          simp [u_θ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0]
        have hp1 : u_θ 1 = (1 - θ) * u 1 + θ * (1 / 4) := by
          simp [u_θ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc1]
        have hp2 : u_θ 2 = (1 - θ) * u 2 + θ * (1 / 4) := by
          simp [u_θ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc2]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hp0]; nlinarith [hu_std.1]
        · rw [hp1]; nlinarith [hu_std.2.1]
        · rw [hp2]; nlinarith [hu_std.2.2.1]
        · rw [hp0, hp1, hp2]; nlinarith [hu_std.2.2.2]
      refine ⟨u_θ, hOpenSub hu_θ_open, ?_⟩
      rw [dist_eq_norm]
      have hdiff : u - u_θ = (-θ) • (b_cent - u) := by
        ext i; simp only [u_θ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hθ_pos]
      have hle1 : θ ≤ ε / denom := min_le_right _ _
      have hlt2 : ‖b_cent - u‖ < denom := by dsimp [denom]; linarith [norm_nonneg (b_cent - u)]
      calc θ * ‖b_cent - u‖
          ≤ (ε / denom) * ‖b_cent - u‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ < (ε / denom) * denom := mul_lt_mul_of_pos_left hlt2 (div_pos hε hdenom_pos)
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hdenom_pos)
    rcases Set.mem_iUnion₂.mp hu_in_U with ⟨t', ht'_fin, hu_cell⟩
    obtain ⟨ht'_emit, hv'_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht'_fin)
    have hv'_in : v' ∈ zhTetFinset t' := by simpa using hv'_dec
    exact ⟨t', ht'_emit, hv'_in, hu_cell⟩

  
  
  
  have hConvStd : Convex ℝ stdTetSet3 := by
    intro x hx y hy a b ha hb hab
    have hp0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp [PiLp.add_apply, PiLp.smul_apply]
    have hp1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp [PiLp.add_apply, PiLp.smul_apply]
    have hp2 : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp [PiLp.add_apply, PiLp.smul_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp0]; nlinarith [hx.1, hy.1]
    · rw [hp1]; nlinarith [hx.2.1, hy.2.1]
    · rw [hp2]; nlinarith [hx.2.2.1, hy.2.2.1]
    · rw [hp0, hp1, hp2]
      calc a * x 0 + b * y 0 + (a * x 1 + b * y 1) + (a * x 2 + b * y 2)
          = a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha)
              (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
        _ = 1 := by linarith

  have hBindDisj : ∀ (cells : List PolyCell3) (sub : PolyCell3 → List PolyCell3),
      (∀ i j : Fin cells.length, i ≠ j →
        Disjoint (interior (polyCellSet cells[i])) (interior (polyCellSet cells[j]))) →
      (∀ H ∈ cells,
        (∀ a b : Fin (sub H).length, a ≠ b →
          Disjoint (interior (polyCellSet (sub H)[a])) (interior (polyCellSet (sub H)[b]))) ∧
        (∀ Q ∈ sub H, polyCellSet Q ⊆ polyCellSet H)) →
      ∀ i j : Fin (cells.flatMap sub).length, i ≠ j →
        Disjoint (interior (polyCellSet (cells.flatMap sub)[i]))
                 (interior (polyCellSet (cells.flatMap sub)[j])) := by
    intro cells sub
    induction cells with
    | nil =>
      intro _ _ i
      exact Fin.elim0 i
    | cons c cs ih =>
      intro hDisj hSub
      simp only [List.flatMap_cons]
      intro i j hij
      have hc_props := hSub c List.mem_cons_self
      have hcs_props : ∀ H ∈ cs,
          (∀ a b : Fin (sub H).length, a ≠ b →
            Disjoint (interior (polyCellSet (sub H)[a])) (interior (polyCellSet (sub H)[b]))) ∧
          (∀ Q ∈ sub H, polyCellSet Q ⊆ polyCellSet H) :=
        fun H hH => hSub H (List.mem_cons_of_mem c hH)
      have hcs_disj : ∀ a b : Fin cs.length, a ≠ b →
          Disjoint (interior (polyCellSet cs[a])) (interior (polyCellSet cs[b])) := by
        intro a b hab
        have hne : (⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ : Fin (c :: cs).length) ≠
            ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ := by
          intro h; apply hab; ext; exact Nat.succ.inj (Fin.ext_iff.mp h)
        exact hDisj ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ hne
      have hc_cs_disj : ∀ H ∈ cs,
          Disjoint (interior (polyCellSet c)) (interior (polyCellSet H)) := by
        intro H hH
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hH
        exact hDisj ⟨0, Nat.zero_lt_succ _⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩
          (fun h => Nat.zero_ne_add_one k (Fin.ext_iff.mp h))
      let L₁ := (sub c).length
      have hlen : (sub c ++ cs.flatMap sub).length = L₁ + (cs.flatMap sub).length :=
        List.length_append
      have hi_tot : i.val < L₁ + (cs.flatMap sub).length := hlen ▸ i.isLt
      have hj_tot : j.val < L₁ + (cs.flatMap sub).length := hlen ▸ j.isLt
      change Disjoint
        (interior (polyCellSet ((sub c ++ cs.flatMap sub)[i.val]'i.isLt)))
        (interior (polyCellSet ((sub c ++ cs.flatMap sub)[j.val]'j.isLt)))
      by_cases hi : i.val < L₁ <;> by_cases hj : j.val < L₁
      · rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hc_props.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => ?_)
        have hval := congrArg (@Fin.val L₁) h
        exact hij (Fin.ext hval)
      · have hj' : L₁ ≤ j.val := Nat.le_of_not_lt hj
        have hj_lt : j.val - L₁ < (cs.flatMap sub).length := by omega
        rw [List.getElem_append_left hi, List.getElem_append_right hj']
        have hQi_mem : (sub c)[i.val] ∈ sub c := List.getElem_mem hi
        have hQj_mem : (cs.flatMap sub)[j.val - L₁] ∈ cs.flatMap sub := List.getElem_mem hj_lt
        obtain ⟨H, hH_cs, hQj_H⟩ := List.mem_flatMap.mp hQj_mem
        exact (hc_cs_disj H hH_cs).mono
          (interior_mono (hc_props.2 _ hQi_mem))
          (interior_mono ((hcs_props H hH_cs).2 _ hQj_H))
      · have hi' : L₁ ≤ i.val := Nat.le_of_not_lt hi
        have hi_lt : i.val - L₁ < (cs.flatMap sub).length := by omega
        rw [List.getElem_append_right hi', List.getElem_append_left hj]
        have hQi_mem : (cs.flatMap sub)[i.val - L₁] ∈ cs.flatMap sub := List.getElem_mem hi_lt
        have hQj_mem : (sub c)[j.val] ∈ sub c := List.getElem_mem hj
        obtain ⟨H, hH_cs, hQi_H⟩ := List.mem_flatMap.mp hQi_mem
        exact (hc_cs_disj H hH_cs).symm.mono
          (interior_mono ((hcs_props H hH_cs).2 _ hQi_H))
          (interior_mono (hc_props.2 _ hQj_mem))
      · have hi' : L₁ ≤ i.val := Nat.le_of_not_lt hi
        have hj' : L₁ ≤ j.val := Nat.le_of_not_lt hj
        have hi_lt : i.val - L₁ < (cs.flatMap sub).length := by omega
        have hj_lt : j.val - L₁ < (cs.flatMap sub).length := by omega
        rw [List.getElem_append_right hi', List.getElem_append_right hj']
        have hne_sub : (⟨i.val - L₁, hi_lt⟩ : Fin (cs.flatMap sub).length) ≠ ⟨j.val - L₁, hj_lt⟩ := by
          intro h; apply hij; ext; have := Fin.ext_iff.mp h; dsimp at this; omega
        exact ih hcs_disj hcs_props ⟨i.val - L₁, hi_lt⟩ ⟨j.val - L₁, hj_lt⟩ hne_sub

  have hBindPart : ∀ {X : Set R3} (cells : List PolyCell3) (sub : PolyCell3 → List PolyCell3),
      IsPolyCellPartition X cells →
      (∀ H ∈ cells, IsPolyCellPartition (polyCellSet H) (sub H)) →
      IsPolyCellPartition X (cells.flatMap sub) := by
    intro X cells sub hPart hSub
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨H, hH, hQ_H⟩ := List.mem_flatMap.mp hQ
      exact (hSub H hH).1 Q hQ_H
    · refine hBindDisj cells sub hPart.2.1 fun H hH => ⟨(hSub H hH).2.1, fun Q hQ x hx => ?_⟩
      rw [(hSub H hH).2.2]
      exact ⟨Q, hQ, hx⟩
    · rw [hPart.2.2]
      ext x
      simp only [Set.mem_ofPred_eq, List.mem_flatMap]
      constructor
      · rintro ⟨H, hH, hxH⟩
        rw [(hSub H hH).2.2] at hxH
        rcases hxH with ⟨Q, hQ, hxQ⟩
        exact ⟨Q, ⟨H, hH, hQ⟩, hxQ⟩
      · rintro ⟨Q, ⟨H, hH, hQ⟩, hxQ⟩
        refine ⟨H, hH, ?_⟩
        rw [(hSub H hH).2.2]
        exact ⟨Q, hQ, hxQ⟩

  have hAvoidBall : ∀ (ps : List (R3 × ℝ)) (c : R3) (ρ : ℝ), 0 < ρ →
      ∃ c' : R3, ∃ ρ' : ℝ, 0 < ρ' ∧ Metric.ball c' ρ' ⊆ Metric.ball c ρ ∧
        ∀ p ∈ ps, p.1 ≠ 0 → ∀ y ∈ Metric.ball c' ρ', inner ℝ p.1 y ≠ p.2 := by
    intro ps
    induction ps with
    | nil =>
      intro c ρ hρ
      exact ⟨c, ρ, hρ, Set.Subset.rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons p rest ih =>
      intro c ρ hρ
      obtain ⟨c₁, ρ₁, hρ₁, hSub₁, hAvoid₁⟩ := ih c ρ hρ
      by_cases hp0 : p.1 = 0
      · refine ⟨c₁, ρ₁, hρ₁, hSub₁, fun q hq hq0 y hy => ?_⟩
        rcases List.mem_cons.mp hq with hqp | hq_rest
        · rw [hqp] at hq0; exact False.elim (hq0 hp0)
        · exact hAvoid₁ q hq_rest hq0 y hy
      · have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
        have hnorm_ne : ‖p.1‖ ≠ 0 := ne_of_gt hnorm_pos
        by_cases hval : inner ℝ p.1 c₁ = p.2
        · let t : ℝ := ρ₁ / (2 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hρ₁ (by linarith)
          let c₂ : R3 := c₁ + t • p.1
          let ρ₂ : ℝ := ρ₁ / 4
          have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; linarith
          have hSub₂ : Metric.ball c₂ ρ₂ ⊆ Metric.ball c₁ ρ₁ := by
            intro y hy
            rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
            have hstep_norm : ‖c₂ - c₁‖ = ρ₁ / 2 := by
              have hsub : c₂ - c₁ = t • p.1 := by dsimp [c₂]; abel
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
              dsimp [t]; field_simp [hnorm_ne]
            have htri : ‖y - c₁‖ ≤ ‖y - c₂‖ + ‖c₂ - c₁‖ := by
              simpa using norm_add_le (y - c₂) (c₂ - c₁)
            dsimp [ρ₂] at hy
            linarith
          refine ⟨c₂, ρ₂, hρ₂_pos, hSub₂.trans hSub₁, fun q hq hq0 y hy => ?_⟩
          rcases List.mem_cons.mp hq with hqp | hq_rest
          · rw [hqp]
            have hy_dist : ‖y - c₂‖ < ρ₁ / 4 := by
              simpa [Metric.mem_ball, dist_eq_norm, ρ₂] using hy
            have hc₂_val : inner ℝ p.1 c₂ - p.2 = (ρ₁ * ‖p.1‖) / 2 := by
              dsimp [c₂]
              rw [inner_add_right, inner_smul_right, hval, real_inner_self_eq_norm_sq]
              dsimp [t]; field_simp [hnorm_ne]; ring
            have hcs : |inner ℝ p.1 (y - c₂)| ≤ ‖p.1‖ * ‖y - c₂‖ :=
              abs_real_inner_le_norm p.1 (y - c₂)
            have hlt : |inner ℝ p.1 (y - c₂)| < (ρ₁ * ‖p.1‖) / 4 := by
              calc |inner ℝ p.1 (y - c₂)| ≤ ‖p.1‖ * ‖y - c₂‖ := hcs
                _ < ‖p.1‖ * (ρ₁ / 4) := mul_lt_mul_of_pos_left hy_dist hnorm_pos
                _ = (ρ₁ * ‖p.1‖) / 4 := by ring
            have heq_y : inner ℝ p.1 y - p.2 = (inner ℝ p.1 c₂ - p.2) + inner ℝ p.1 (y - c₂) := by
              rw [inner_sub_right]; ring
            intro hEq_p
            rw [hEq_p, sub_self, hc₂_val] at heq_y
            have hpos_prod : 0 < ρ₁ * ‖p.1‖ := mul_pos hρ₁ hnorm_pos
            linarith [(abs_lt.mp hlt).1]
          · exact hAvoid₁ q hq_rest hq0 y (hSub₂ hy)
        · let g : ℝ := |inner ℝ p.1 c₁ - p.2|
          have hg_pos : 0 < g := abs_pos.mpr (sub_ne_zero.mpr hval)
          let ρ₂ : ℝ := min (ρ₁ / 2) (g / (2 * ‖p.1‖))
          have hρ₂_pos : 0 < ρ₂ :=
            lt_min (by linarith) (div_pos hg_pos (by linarith))
          have hSub₂ : Metric.ball c₁ ρ₂ ⊆ Metric.ball c₁ ρ₁ := by
            intro y hy
            rw [Metric.mem_ball] at hy ⊢
            have hle : ρ₂ ≤ ρ₁ / 2 := min_le_left _ _
            linarith
          refine ⟨c₁, ρ₂, hρ₂_pos, hSub₂.trans hSub₁, fun q hq hq0 y hy => ?_⟩
          rcases List.mem_cons.mp hq with hqp | hq_rest
          · rw [hqp]
            rw [Metric.mem_ball, dist_eq_norm] at hy
            have hle : ρ₂ ≤ g / (2 * ‖p.1‖) := min_le_right _ _
            have hcs : |inner ℝ p.1 (y - c₁)| ≤ ‖p.1‖ * ‖y - c₁‖ :=
              abs_real_inner_le_norm p.1 (y - c₁)
            have hlt : |inner ℝ p.1 (y - c₁)| < g / 2 := by
              calc |inner ℝ p.1 (y - c₁)| ≤ ‖p.1‖ * ‖y - c₁‖ := hcs
                _ < ‖p.1‖ * (g / (2 * ‖p.1‖)) :=
                    mul_lt_mul_of_pos_left (lt_of_lt_of_le hy hle) hnorm_pos
                _ = g / 2 := by field_simp [hnorm_ne]
            intro hEq_p
            have hdiff : inner ℝ p.1 (y - c₁) = -(inner ℝ p.1 c₁ - p.2) := by
              rw [inner_sub_right, hEq_p]; ring
            have habs_eq : |inner ℝ p.1 (y - c₁)| = g := by
              rw [hdiff, abs_neg]
            linarith
          · exact hAvoid₁ q hq_rest hq0 y (hSub₂ hy)

  let T_std : Tet3 :=
    (BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0, BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1)

  have hEvalTstd : ∀ b : Fin 4 → ℝ, pssTetEval T_std b = BraidClosure.mkR3 (b 1) (b 2) (b 3) := by
    intro b
    ext i
    fin_cases i <;> simp [pssTetEval, T_std, BraidClosure.mkR3]

  have hTetAffEqEval : ∀ (T S : Tet3) (y : R3),
      tetAffineMap T S y = pssTetEval S (pssTetBaryVec T y) := by
    intro T S y
    have hLinSub : tetLinearPart T S y + (S.1 - tetLinearPart T S T.1) =
        S.1 + tetLinearPart T S (y - T.1) := by
      rw [map_sub]
      abel
    change (tetLinearPart T S y + (S.1 - tetLinearPart T S T.1)) = _
    rw [hLinSub]
    have hCoeff : tetLinearPart T S (y - T.1) =
        tetBary1 T y • (S.2.1 - S.1) +
        tetBary2 T y • (S.2.2.1 - S.1) +
        tetBary3 T y • (S.2.2.2 - S.1) := rfl
    rw [hCoeff]
    ext i
    unfold pssTetEval pssTetBaryVec tetBary0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  let zhStdTetEmbedLin (m : ℕ) (τ : Fin m × Fin m × Fin m × Fin m) : R3 →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u =>
        u 0 • (Pi.single τ.2.1 (1 : ℝ) - Pi.single τ.1 (1 : ℝ)) +
        u 1 • (Pi.single τ.2.2.1 (1 : ℝ) - Pi.single τ.1 (1 : ℝ)) +
        u 2 • (Pi.single τ.2.2.2 (1 : ℝ) - Pi.single τ.1 (1 : ℝ))
      map_add' := fun x y => by
        ext j
        simp only [PiLp.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun c x => by
        ext j
        simp only [PiLp.smul_apply, RingHom.id_apply, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        ring }

  let zhStdTetEmbedAff (m : ℕ) (τ : Fin m × Fin m × Fin m × Fin m) : R3 →ᵃ[ℝ] (Fin m → ℝ) :=
    { toFun := zhStdTetEmbed m τ
      linear := zhStdTetEmbedLin m τ
      map_vadd' := fun p v => by
        ext j
        simp only [vadd_eq_add, zhStdTetEmbed, zhTetBaryComb, zhStdTetEmbedLin,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, PiLp.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        ring }

  have hAffShift : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (f : R3 →ᵃ[ℝ] E) (y d : R3) (c : ℝ),
      f (y + c • d) = f y + c • f.linear d := by
    intro E _ _ f y d c
    have h1 : f.linear (y + c • d) = f (y + c • d) - f 0 :=
      congr_fun (AffineMap.decomp' f) (y + c • d)
    have h2 : f.linear y = f y - f 0 :=
      congr_fun (AffineMap.decomp' f) y
    rw [map_add, map_smul, h2] at h1
    calc f (y + c • d) = (f (y + c • d) - f 0) + f 0 := (sub_add_cancel _ _).symm
      _ = (f y - f 0 + c • f.linear d) + f 0 := by rw [← h1]
      _ = f y + c • f.linear d := by abel

  have hPullbackEngine : ∀ (X_dom Y_link : Set R3)
      (φ_s : (Fin K₁.n → ℝ) → R3) (ψ_s : R3 → (Fin K₁.n → ℝ)),
      ContinuousOn φ_s (K₁.closedStar s) →
      IsZHChartPAOn X_dom ψ_s →
      (∀ t ∈ K₁.tets, s ∈ zhTetFinset t →
        IsPiecewiseAffineMapOn stdTetSet3 (φ_s ∘ zhStdTetEmbed K₁.n t)) →
      Set.MapsTo φ_s (K₁.closedStar s) X_dom →
      Set.MapsTo ψ_s X_dom (K₁.closedStar s) →
      (∀ z ∈ K₁.closedStar s, ψ_s (φ_s z) = z) →
      (∀ x ∈ X_dom, φ_s (ψ_s x) = x) →
      φ_s (Pi.single s 1) = 0 →
      φ_s '' {z ∈ K₁.closedStar s | z s = 0} = Y_link →
      let φ_v : (Fin K'.n → ℝ) → R3 := φ_s ∘ g_v
      let ψ_v : R3 → (Fin K'.n → ℝ) := g_inv ∘ ψ_s
      ContinuousOn φ_v (K'.closedStar v') ∧
      IsZHChartPAOn X_dom ψ_v ∧
      (∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
        IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t')) ∧
      Set.MapsTo φ_v (K'.closedStar v') X_dom ∧
      Set.MapsTo ψ_v X_dom (K'.closedStar v') ∧
      (∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w) ∧
      (∀ x ∈ X_dom, φ_v (ψ_v x) = x) ∧
      φ_v (Pi.single v' 1) = 0 ∧
      φ_v '' {w ∈ K'.closedStar v' | w v' = 0} = Y_link := by
    intro X_dom Y_link φ_s ψ_s hCont_phis hPA_psis hPA_fwd_s
      hMaps_phis hMaps_psis hLeft_s hRight_s hZero_s hLink_s
    dsimp only
    let φ_v : (Fin K'.n → ℝ) → R3 := φ_s ∘ g_v
    let ψ_v : R3 → (Fin K'.n → ℝ) := g_inv ∘ ψ_s
    have hCont_phiv : ContinuousOn φ_v (K'.closedStar v') :=
      hCont_phis.comp hCont_gv.continuousOn hg_maps
    have hMaps_phiv : Set.MapsTo φ_v (K'.closedStar v') X_dom :=
      hMaps_phis.comp hg_maps
    have hMaps_psiv : Set.MapsTo ψ_v X_dom (K'.closedStar v') :=
      hg_inv_maps.comp hMaps_psis
    have hLeft_v : ∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w := by
      intro w hw
      change g_inv (ψ_s (φ_s (g_v w))) = w
      rw [hLeft_s (g_v w) (hg_maps hw), hg_left w hw]
    have hRight_v : ∀ x ∈ X_dom, φ_v (ψ_v x) = x := by
      intro x hx
      change φ_s (g_v (g_inv (ψ_s x))) = x
      rw [hg_right (ψ_s x) (hMaps_psis hx), hRight_s x hx]
    have hZero_v : φ_v (Pi.single v' 1) = 0 := by
      change φ_s (g_v (Pi.single v' (1 : ℝ))) = 0
      rw [hg_v', hZero_s]
    have hLink_v : φ_v '' {w ∈ K'.closedStar v' | w v' = 0} = Y_link := by
      change (φ_s ∘ g_v) '' {w ∈ K'.closedStar v' | w v' = 0} = Y_link
      rw [Set.image_comp, hg_link, hLink_s]
    have hPA_fwd_v : ∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
        IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t') := by
      intro t' ht' hv'
      obtain ⟨t, ht, ht'_emit⟩ := (hMemTets_K' t').mp ht'
      obtain ⟨hs_t, hDet_rad, hc0, hc1, hc2, hc3, hFact_rad⟩ := hRadGeom t ht t' ht'_emit hv'
      have hFunEq : φ_v ∘ zhStdTetEmbed K'.n t' =
          (φ_s ∘ zhStdTetEmbed K₁.n t) ∘
            (Fintype.linearCombination ℝ (pos_rad t)) ∘ zhStdTetEmbed K'.n t' := by
        funext u
        change φ_s (g_v (zhStdTetEmbed K'.n t' u)) =
          φ_s (zhStdTetEmbed K₁.n t ((Fintype.linearCombination ℝ (pos_rad t)) (zhStdTetEmbed K'.n t' u)))
        rw [hFact_rad u]
      rw [hFunEq]
      exact hTetPull.2 K'.n (pos_rad t) t' stdTetSet3 (φ_s ∘ zhStdTetEmbed K₁.n t)
        hDet_rad hConvStd hc0 hc1 hc2 hc3 (hPA_fwd_s t ht hs_t)

    
    obtain ⟨hCont_psis, cells_X, hPart_X, hAff_X⟩ := hPA_psis
    have hCont_psiv : ContinuousOn ψ_v X_dom :=
      hg_inv_cont.comp hCont_psis hMaps_psis
    have hCellSubEx : ∀ C ∈ cells_X,
        ∃ sub_C : List PolyCell3,
          IsPolyCellPartition (polyCellSet C) sub_C ∧
          ∀ Q ∈ sub_C, ∃ A_Q : R3 →ᵃ[ℝ] (Fin K'.n → ℝ),
            Set.EqOn ψ_v A_Q (polyCellSet Q) := by
      intro C hC
      have hC_sub_X : polyCellSet C ⊆ X_dom := by
        intro x hx
        rw [hPart_X.2.2]
        exact ⟨C, hC, hx⟩
      obtain ⟨B_C, hEq_BC⟩ := hAff_X C hC
      obtain ⟨y_st, hy_st_int⟩ := hPart_X.1 C hC
      obtain ⟨r_ball, hr_ball_pos, hr_ball_sub⟩ :=
        Metric.isOpen_iff.mp isOpen_interior y_st hy_st_int
      have hy_st_C : y_st ∈ polyCellSet C := interior_subset hy_st_int
      have hy_st_star : B_C y_st ∈ K₁.closedStar s := by
        rw [← hEq_BC hy_st_C]
        exact hMaps_psis (hC_sub_X hy_st_C)
      obtain ⟨t_C, ht_C, hs_tC, hy_st_simp⟩ := hy_st_star
      have h4_tC : (zhTetFinset t_C).card = 4 := hCard4_K1 t_C ht_C

      
      have hTrap : ∀ x ∈ polyCellSet C, B_C x ∈ zhSimplexCarrier K₁.n (zhTetFinset t_C) := by
        intro x hxC
        have hx_star : B_C x ∈ K₁.closedStar s := by
          rw [← hEq_BC hxC]
          exact hMaps_psis (hC_sub_X hxC)
        obtain ⟨_, _, _, hx_simp_any⟩ := hx_star
        refine ⟨hx_simp_any.1, hx_simp_any.2.1, fun j hj_not => ?_⟩
        have hy_st_j : B_C y_st j = 0 := hy_st_simp.2.2 j hj_not
        have hx_nn : 0 ≤ B_C x j := hx_simp_any.1 j
        by_contra hne0
        have hx_pos : 0 < B_C x j := lt_of_le_of_ne hx_nn (Ne.symm hne0)
        let denom : ℝ := 2 * (‖x - y_st‖ + 1)
        have hdenom_pos : 0 < denom := by dsimp [denom]; linarith [norm_nonneg (x - y_st)]
        let step : ℝ := r_ball / denom
        have hstep_pos : 0 < step := div_pos hr_ball_pos hdenom_pos
        let y' : R3 := y_st + (-step) • (x - y_st)
        have hy'_ball : y' ∈ Metric.ball y_st r_ball := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y' - y_st = (-step) • (x - y_st) := by dsimp [y']; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hstep_pos]
          have hlt : ‖x - y_st‖ < denom := by dsimp [denom]; linarith [norm_nonneg (x - y_st)]
          calc step * ‖x - y_st‖ < step * denom := mul_lt_mul_of_pos_left hlt hstep_pos
            _ = r_ball := div_mul_cancel₀ r_ball (ne_of_gt hdenom_pos)
        have hy'_C : y' ∈ polyCellSet C := interior_subset (hr_ball_sub hy'_ball)
        have hy'_nn : 0 ≤ B_C y' j := by
          have hy'_star : B_C y' ∈ K₁.closedStar s := by
            rw [← hEq_BC hy'_C]; exact hMaps_psis (hC_sub_X hy'_C)
          obtain ⟨_, _, _, hs_y'⟩ := hy'_star
          exact hs_y'.1 j
        have hLinDiff : B_C.linear (x - y_st) = B_C x - B_C y_st := by
          have h1 := hAffShift B_C y_st (x - y_st) 1
          have hadd : y_st + (1 : ℝ) • (x - y_st) = x := by rw [one_smul]; abel
          rw [hadd, one_smul] at h1
          exact eq_sub_of_add_eq' h1.symm
        have hy'_val : B_C y' j = -step * B_C x j := by
          have hsh := congr_fun (hAffShift B_C y_st (x - y_st) (-step)) j
          rw [hLinDiff] at hsh
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy_st_j] at hsh
          linarith
        nlinarith [mul_pos hstep_pos hx_pos]

      
      let M_C : R3 →ᵃ[ℝ] R3 := (c2aTetCoordProj t_C).toAffineMap.comp B_C
      have hMC_props : ∀ x ∈ polyCellSet C,
          M_C x ∈ stdTetSet3 ∧ zhStdTetEmbed K₁.n t_C (M_C x) = ψ_s x := by
        intro x hxC
        obtain ⟨hstd, hemb⟩ := hSimpToStdEmbed t_C h4_tC (B_C x) (hTrap x hxC)
        exact ⟨hstd, hemb.trans (hEq_BC hxC).symm⟩
      have hInj_MC : Function.Injective M_C.linear := by
        intro d₁ d₂ hd_eq
        let d : R3 := d₁ - d₂
        have hd_lin : M_C.linear d = 0 := by
          dsimp [d]; rw [map_sub, hd_eq, sub_self]
        suffices hd0 : d = 0 by exact sub_eq_zero.mp hd0
        by_contra hd_ne
        have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        let η : ℝ := r_ball / (2 * ‖d‖)
        have hη_pos : 0 < η := div_pos hr_ball_pos (by linarith)
        let y₁ : R3 := y_st + η • d
        have hy₁_ball : y₁ ∈ Metric.ball y_st r_ball := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y₁ - y_st = η • d := by dsimp [y₁]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
          have : η * ‖d‖ = r_ball / 2 := by dsimp [η]; field_simp [ne_of_gt hd_pos]
          linarith
        have hy₁_C : y₁ ∈ polyCellSet C := interior_subset (hr_ball_sub hy₁_ball)
        have hMC_eq : M_C y₁ = M_C y_st := by
          dsimp [y₁]
          rw [hAffShift M_C y_st d η, hd_lin, smul_zero, add_zero]
        have hpsis_eq : ψ_s y₁ = ψ_s y_st := by
          rw [← (hMC_props y₁ hy₁_C).2, ← (hMC_props y_st hy_st_C).2, hMC_eq]
        have hy₁_eq : y₁ = y_st := by
          calc y₁ = φ_s (ψ_s y₁) := (hRight_s y₁ (hC_sub_X hy₁_C)).symm
            _ = φ_s (ψ_s y_st) := congrArg φ_s hpsis_eq
            _ = y_st := hRight_s y_st (hC_sub_X hy_st_C)
        have hηd0 : η • d = 0 := by
          calc η • d = y₁ - y_st := by dsimp [y₁]; abel
            _ = 0 := by rw [hy₁_eq, sub_self]
        rcases smul_eq_zero.mp hηd0 with hη0 | hd0
        · linarith
        · exact hd_ne hd0

      let e_MC : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo M_C.linear hInj_MC
      have hPullDiff : ∀ (p : R3 × ℝ) (x : R3),
          inner ℝ (pullbackPlane3 M_C p).1 x - (pullbackPlane3 M_C p).2 =
            inner ℝ p.1 (M_C x) - p.2 := by
        intro p x
        have hMC0 : M_C x = M_C 0 + M_C.linear x := by
          have h1 := hAffShift M_C 0 x 1
          simpa using h1
        dsimp [pullbackPlane3]
        rw [LinearMap.adjoint_inner_left, hMC0, inner_add_right]
        ring
      have hPullNeZero : ∀ p : R3 × ℝ, p.1 ≠ 0 → (pullbackPlane3 M_C p).1 ≠ 0 := by
        intro p hp_ne h0
        dsimp [pullbackPlane3] at h0
        have hin := congrArg (fun v => inner ℝ v (e_MC.symm p.1)) h0
        simp only [inner_zero_left] at hin
        rw [LinearMap.adjoint_inner_left] at hin
        have heval : M_C.linear (e_MC.symm p.1) = p.1 := by
          change (LinearEquiv.ofInjectiveEndo M_C.linear hInj_MC) (e_MC.symm p.1) = p.1
          exact e_MC.apply_symm_apply p.1
        rw [heval, inner_self_eq_zero] at hin
        exact hp_ne hin

      
      let emit_tC := (c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t_C ht_C).filter
        (fun t' => decide (v' ∈ zhTetFinset t'))
      let T_rad_of : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Tet3 :=
        fun t' => (pos_rad t_C t'.1, pos_rad t_C t'.2.1, pos_rad t_C t'.2.2.1, pos_rad t_C t'.2.2.2)
      let planes_C : List (R3 × ℝ) :=
        (emit_tC.flatMap (fun t' => tetCell (T_rad_of t'))).map (pullbackPlane3 M_C)
      have hPart_single : IsPolyCellPartition (polyCellSet C) [C] := by
        refine ⟨?_, ?_, ?_⟩
        · intro H hH
          rw [List.mem_singleton.mp hH]
          exact ⟨y_st, hy_st_int⟩
        · intro i j hij
          have hi0 : i.val < 1 := i.isLt
          have hj0 : j.val < 1 := j.isLt
          exact False.elim (hij (Fin.ext (by omega)))
        · ext x; simp
      obtain ⟨sub_C, hPart_sub, hSub_C_list, hSign_sub⟩ :=
        hSplitCells (polyCellSet C) [C] planes_C hPart_single
      refine ⟨sub_C, hPart_sub, fun Q hQ => ?_⟩
      have hQ_sub_C : polyCellSet Q ⊆ polyCellSet C := by
        obtain ⟨H, hH_mem, hSubQ⟩ := hSub_C_list Q hQ
        rwa [List.mem_singleton.mp hH_mem] at hSubQ
      obtain ⟨c_Q, hc_Q_int⟩ := hPart_sub.1 Q hQ
      obtain ⟨ρ_Q, hρ_Q_pos, hρ_Q_sub⟩ :=
        Metric.isOpen_iff.mp isOpen_interior c_Q hc_Q_int
      obtain ⟨x_st, _, hx_st_ρ, hx_st_ball, hAvoid_xst⟩ := hAvoidBall planes_C c_Q ρ_Q hρ_Q_pos
      have hx_st_Q : x_st ∈ polyCellSet Q :=
        interior_subset (hρ_Q_sub (hx_st_ball (Metric.mem_ball_self hx_st_ρ)))
      have hx_st_C : x_st ∈ polyCellSet C := hQ_sub_C hx_st_Q
      obtain ⟨t_Q, ht_Q_emit, hv'_tQ, hx_st_cell⟩ :=
        hRadTile t_C ht_C hs_tC (M_C x_st) (hMC_props x_st hx_st_C).1
      have ht_Q_filt : t_Q ∈ emit_tC :=
        List.mem_filter.mpr ⟨ht_Q_emit, decide_eq_true_eq.mpr hv'_tQ⟩
      let T_Q : Tet3 := T_rad_of t_Q
      have hAllInTQ : ∀ x ∈ polyCellSet Q, M_C x ∈ polyCellSet (tetCell T_Q) := by
        intro x hxQ p hp
        have hxst_le : inner ℝ p.1 (M_C x_st) ≤ p.2 := hx_st_cell p hp
        by_cases hp0 : p.1 = 0
        · rw [hp0, inner_zero_left] at hxst_le ⊢
          exact hxst_le
        · let q_pl := pullbackPlane3 M_C p
          have hq_mem : q_pl ∈ planes_C :=
            List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨t_Q, ht_Q_filt, hp⟩, rfl⟩
          have hq_ne : q_pl.1 ≠ 0 := hPullNeZero p hp0
          have hxst_ne_q : inner ℝ q_pl.1 x_st ≠ q_pl.2 :=
            hAvoid_xst q_pl hq_mem hq_ne x_st (Metric.mem_ball_self hx_st_ρ)
          have hxst_le_q : inner ℝ q_pl.1 x_st ≤ q_pl.2 := by
            linarith [hPullDiff p x_st]
          have hxst_lt_q : inner ℝ q_pl.1 x_st < q_pl.2 :=
            lt_of_le_of_ne hxst_le_q hxst_ne_q
          rcases hSign_sub Q hQ q_pl hq_mem with hLeAll | hGeAll
          · have hx_le_q := hLeAll x hxQ
            linarith [hPullDiff p x]
          · linarith [hGeAll x_st hx_st_Q]

      let A_Q : R3 →ᵃ[ℝ] (Fin K'.n → ℝ) :=
        (zhStdTetEmbedAff K'.n t_Q).comp ((tetAffineMap T_Q T_std).comp M_C)
      refine ⟨A_Q, fun x hxQ => ?_⟩
      have hxC : x ∈ polyCellSet C := hQ_sub_C hxQ
      obtain ⟨_, hDet_TQ, _, _, _, _, hFact_TQ⟩ := hRadGeom t_C ht_C t_Q ht_Q_emit hv'_tQ
      obtain ⟨hCellIff_TQ, _, _, hEvalBary_TQ⟩ := hTetPull.1 T_Q hDet_TQ
      let y := M_C x
      have hy_TQ : y ∈ polyCellSet (tetCell T_Q) := hAllInTQ x hxQ
      obtain ⟨hb_nn, hb_sum⟩ := (hCellIff_TQ y).mp hy_TQ
      let b := pssTetBaryVec T_Q y
      have hb_sum4 : b 0 + b 1 + b 2 + b 3 = 1 := by
        have h := hb_sum; rw [Fin.sum_univ_four] at h; exact h
      let u_x : R3 := tetAffineMap T_Q T_std y
      have hu_x_eq : u_x = BraidClosure.mkR3 (b 1) (b 2) (b 3) :=
        (hTetAffEqEval T_Q T_std y).trans (hEvalTstd b)
      have hu_x_0 : u_x 0 = b 1 := by rw [hu_x_eq]; simp [BraidClosure.mkR3]
      have hu_x_1 : u_x 1 = b 2 := by rw [hu_x_eq]; simp [BraidClosure.mkR3]
      have hu_x_2 : u_x 2 = b 3 := by rw [hu_x_eq]; simp [BraidClosure.mkR3]
      have hu_x_std : u_x ∈ stdTetSet3 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hu_x_0]; exact hb_nn 1
        · rw [hu_x_1]; exact hb_nn 2
        · rw [hu_x_2]; exact hb_nn 3
        · rw [hu_x_0, hu_x_1, hu_x_2]; linarith [hb_nn 0]
      have hAQ_val : A_Q x = zhStdTetEmbed K'.n t_Q u_x := rfl
      have ht_Q_tets : t_Q ∈ K'.tets := (hMemTets_K' t_Q).mpr ⟨t_C, ht_C, ht_Q_emit⟩
      have hAQ_star : A_Q x ∈ K'.closedStar v' := by
        rw [hAQ_val]
        exact ⟨t_Q, ht_Q_tets, hv'_tQ, hStdEmbedMem t_Q hu_x_std⟩
      have hLinUx : (Fintype.linearCombination ℝ (pos_rad t_C)) (zhStdTetEmbed K'.n t_Q u_x) = y := by
        have h1 : (Fintype.linearCombination ℝ (pos_rad t_C)) (zhStdTetEmbed K'.n t_Q u_x) =
            pssTetEval T_Q b := by
          dsimp [zhStdTetEmbed, zhTetBaryComb, pssTetEval, T_Q, T_rad_of]
          simp only [map_add, map_smul, Fintype.linearCombination_apply_single, one_smul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hu_x_0, hu_x_1, hu_x_2]
          have hb0 : 1 - b 1 - b 2 - b 3 = b 0 := by linarith
          rw [hb0]
        exact h1.trans (hEvalBary_TQ y)
      have hgv_AQ : g_v (A_Q x) = ψ_s x := by
        rw [hAQ_val, hFact_TQ u_x, hLinUx]
        exact (hMC_props x hxC).2
      change g_inv (ψ_s x) = A_Q x
      rw [← hgv_AQ]
      exact hg_left (A_Q x) hAQ_star

    let sub_of : PolyCell3 → List PolyCell3 :=
      fun C => if hC : C ∈ cells_X then Classical.choose (hCellSubEx C hC) else []
    have hSubPart : ∀ C ∈ cells_X, IsPolyCellPartition (polyCellSet C) (sub_of C) := by
      intro C hC
      simp only [sub_of, hC, ↓reduceDIte]
      exact (Classical.choose_spec (hCellSubEx C hC)).1
    have hSubAff : ∀ Q ∈ cells_X.flatMap sub_of,
        ∃ A_Q : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn ψ_v A_Q (polyCellSet Q) := by
      intro Q hQ
      obtain ⟨C, hC, hQ_sub⟩ := List.mem_flatMap.mp hQ
      simp only [sub_of, hC, ↓reduceDIte] at hQ_sub
      exact (Classical.choose_spec (hCellSubEx C hC)).2 Q hQ_sub
    have hPA_psiv : IsZHChartPAOn X_dom ψ_v :=
      ⟨hCont_psiv, cells_X.flatMap sub_of, hBindPart cells_X sub_of hPart_X hSubPart, hSubAff⟩

    exact ⟨hCont_phiv, hPA_psiv, hPA_fwd_v, hMaps_phiv, hMaps_psiv,
      hLeft_v, hRight_v, hZero_v, hLink_v⟩

  
  
  
  refine ⟨fun hInt_s => ?_, fun hBdry_s hCoord_s => ?_⟩
  · obtain ⟨φ_s, ψ_s, hCont_phis, hPA_psis, hPA_fwd_s, hMaps_phis, hMaps_psis,
        hLeft_s, hRight_s, hZero_s, hLink_s⟩ := (hCharts_K1 s).1 hInt_s
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hPullbackEngine (closedCube3 1) (closedCube3 1 \ openCube3 1) φ_s ψ_s
        hCont_phis hPA_psis hPA_fwd_s hMaps_phis hMaps_psis hLeft_s hRight_s hZero_s hLink_s
    exact ⟨φ_s ∘ g_v, g_inv ∘ ψ_s, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · obtain ⟨φ_s, ψ_s, hCont_phis, hPA_psis, hPA_fwd_s, hMaps_phis, hMaps_psis,
        hLeft_s, hRight_s, hZero_s, hBdry_s_img, hLink_s⟩ := (hCharts_K1 s).2 hBdry_s
    let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
    let Y_link_plus := {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hPullbackEngine H_plus Y_link_plus φ_s ψ_s
        hCont_phis hPA_psis hPA_fwd_s hMaps_phis hMaps_psis hLeft_s hRight_s hZero_s hLink_s
    have hBdry_v_img : (φ_s ∘ g_v) '' (K'.closedStar v' ∩ K'.bdryCarrier) =
        {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
      rw [Set.image_comp, hg_bdry hCoord_s, hBdry_s_img]
    exact ⟨φ_s ∘ g_v, g_inv ∘ ψ_s, h1, h2, h3, h4, h5, h6, h7, h8, hBdry_v_img, h9⟩


theorem c2a_free_star_flat_linear_witnesses : ∀ {N_W : ℕ} (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
      (φ_star : Fin K₁.n → (Fin K₁.n → ℝ) → R3)
      (cells_vt : Fin K₁.n → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ →
      (∀ v : Fin K₁.n,
        ((∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → v ∉ f) →
          ContinuousOn (φ_star v) (K₁.closedStar v) ∧
          Set.InjOn (φ_star v) (K₁.closedStar v) ∧
          Set.MapsTo (φ_star v) (K₁.closedStar v) (closedCube3 1) ∧
          (∃ ψ_v : R3 → (Fin K₁.n → ℝ),
            ContinuousOn ψ_v (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (K₁.closedStar v) ∧
            (∀ w ∈ K₁.closedStar v, ψ_v (φ_star v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_star v (ψ_v x) = x)) ∧
          φ_star v (Pi.single v 1) = 0 ∧
          φ_star v '' {w ∈ K₁.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn (φ_star v) (K₁.closedStar v) ∧
          Set.InjOn (φ_star v) (K₁.closedStar v) ∧
          Set.MapsTo (φ_star v) (K₁.closedStar v) H_plus ∧
          (∃ ψ_v : R3 → (Fin K₁.n → ℝ),
            ContinuousOn ψ_v H_plus ∧
            Set.MapsTo ψ_v H_plus (K₁.closedStar v) ∧
            (∀ w ∈ K₁.closedStar v, ψ_v (φ_star v w) = w) ∧
            (∀ x ∈ H_plus, φ_star v (ψ_v x) = x)) ∧
          φ_star v (Pi.single v 1) = 0 ∧
          φ_star v '' (K₁.closedStar v ∩ K₁.bdryCarrier) =
            {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_star v '' {w ∈ K₁.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) ∧
        (∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, v ∈ zhTetFinset t →
          IsPolyCellPartition stdTetSet3 (cells_vt v t) ∧
          ∀ H ∈ cells_vt v t, ∃ A : R3 →ᵃ[ℝ] R3,
            Set.EqOn (φ_star v ∘ zhStdTetEmbed K₁.n t) A (polyCellSet H))) →
      (∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, ∀ v ∈ zhTetFinset t,
        ∀ H ∈ cells_vt v t, ∀ p ∈ H, p.1 ≠ 0 → p ∈ zhRefTetPlanes M_grid ℒ t) →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_ref := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
         (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht →
        let pos_t : Fin K'.n → R3 :=
          fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)
        (∀ q ∈ zhTetFinset t', ι_ref (Pi.single q 1) = zhStdTetEmbed K₁.n t (pos_t q)) ∧
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          ι_ref w = zhStdTetEmbed K₁.n t (Fintype.linearCombination ℝ pos_t w) ∧
          ι_ref w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
        (t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 →
          ∃ τ₃ ∈ zhRefTetChambers M_grid ℒ t,
            ∀ q ∈ zhTetFinset t', pos_t q ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃)) →
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      ι_ref '' K'.bdryCarrier = K₁.bdryCarrier →
      (∀ v' : Fin K'.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          ι_ref (Pi.single v' 1) ∈ K₁.bdryCarrier) →
      ∀ v' : Fin K'.n,
        (¬ ∃ t_col ∈ K₁.tets, t_col ∉ c2aFreeTets K₁ v_r2_1 v_r3_1 ∧
            ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t_col)) →
        ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v' ∉ f') →
          ∃ (L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
            0 < δ ∧
            L_v (Pi.single v' 1) = 0 ∧
            Set.InjOn L_v (K'.closedStar v') ∧
            closedCube3 δ ⊆ L_v '' K'.closedStar v') ∧
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') →
          ∃ (L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
            0 < δ ∧
            L_v (Pi.single v' 1) = 0 ∧
            Set.InjOn L_v (K'.closedStar v') ∧
            L_v '' K'.closedStar v' ⊆ {x : R3 | 0 ≤ x 2} ∧
            {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K'.closedStar v' ∧
            K'.closedStar v' ∩ K'.bdryCarrier =
              {w ∈ K'.closedStar v' | (L_v w) 2 = 0}) :=
by
  classical
  intro N_W K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ φ_star cells_vt
    hArr hLoc hPhiStar hCellPlanesIn
    K' ι_ref
    hEmitFree hHasTet_K' hInj_ref hImg_ref hBdry_ref hBdryVertIff
    v' hNoCol
  obtain ⟨_, hM_ge1, _, _, _, _, _, _, _, _, _, hLocFree, _, _, _⟩ := id hLoc

  
  have hSingleSimp : ∀ {m : ℕ} {s : Finset (Fin m)} {q : Fin m},
      q ∈ s → (Pi.single q (1 : ℝ) : Fin m → ℝ) ∈ zhSimplexCarrier m s := by
    intro m s q hq
    refine ⟨?_, by simp, ?_⟩
    · intro i; by_cases h : i = q <;> simp [h]
    · intro i hi
      have hne : i ≠ q := fun h => hi (h ▸ hq)
      exact Pi.single_eq_of_ne hne 1

  
  have hBdrySubCarr : ∀ (M : ZHCombMan3), M.bdryCarrier ⊆ M.carrier := by
    rintro M w ⟨f, ⟨_, hlen1⟩, hwf⟩
    cases hL : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => rw [hL] at hlen1; simp at hlen1
    | cons t rest =>
      have ht_mem : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
      exact ⟨t, ht_mem.1, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hBdryIff_K' : ∀ {w : Fin K'.n → ℝ}, w ∈ K'.carrier →
      (w ∈ K'.bdryCarrier ↔ ι_ref w ∈ K₁.bdryCarrier) := by
    intro w hw_carr
    constructor
    · intro hw_b
      rw [← hBdry_ref]
      exact ⟨w, hw_b, rfl⟩
    · intro hι_b
      rw [← hBdry_ref] at hι_b
      rcases hι_b with ⟨w_b, hw_b, h_eq⟩
      exact hInj_ref (hBdrySubCarr K' hw_b) hw_carr h_eq ▸ hw_b

  
  have hPolyConvex : ∀ (H : PolyCell3), Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx_le := hx p hp
    have hy_le := hy p hp
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hCubeNormLe : ∀ {δ : ℝ}, 0 ≤ δ → ∀ {x : R3}, x ∈ closedCube3 δ → ‖x‖ ≤ 2 * δ := by
    intro δ hδ x hx
    have h0 : (x 0) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hx 0)
    have h1 : (x 1) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hx 1)
    have h2 : (x 2) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hx 2)
    have hsq : ‖x‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]

  
  have hGridPlanes : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) := by
    intro t
    refine ⟨by norm_num, by omega, ?_, ?_⟩
    · intro p hp
      dsimp [zhRefTetPlanes] at hp
      rcases List.mem_append.mp hp with hgrid | hpull
      · dsimp [arrGridPlanes] at hgrid
        rcases List.mem_flatMap.mp hgrid with ⟨j, _, hk⟩
        rcases List.mem_map.mp hk with ⟨k, _, rfl⟩
        intro hzero
        have hj : (arrAxisVec j) j = (0 : R3) j := congrArg (fun x : R3 => x j) hzero
        fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
      · have hdec := (List.mem_filter.mp hpull).2
        exact @of_decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hdec
    · intro p hp
      exact List.mem_append_left _ hp

  
  have hSimpCompact : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (zhSimplexCarrier m s) := by
    intro m s
    let Box : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)
    have hBoxCompact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (zhSimplexCarrier m s) := by
      have hEq : zhSimplexCarrier m s =
          (((⋂ i : Fin m, {w : Fin m → ℝ | (0 : ℝ) ≤ w i}) ∩
            {w : Fin m → ℝ | ∑ i : Fin m, w i = (1 : ℝ)}) ∩
           (⋂ i : Fin m, ⋂ (_ : i ∉ s), {w : Fin m → ℝ | w i = (0 : ℝ)})) := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      exact ((isClosed_iInter fun i =>
          isClosed_le (continuous_const : Continuous fun _ : Fin m → ℝ => (0 : ℝ))
            (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          (continuous_const : Continuous fun _ : Fin m → ℝ => (1 : ℝ)))).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i)
            (continuous_const : Continuous fun _ : Fin m → ℝ => (0 : ℝ)))
    have hSubBox : zhSimplexCarrier m s ⊆ Box := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin m, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    exact IsCompact.of_isClosed_subset hBoxCompact hClosedSimp hSubBox

  have hStarCompact : ∀ (M : ZHCombMan3) (v : Fin M.n), IsCompact (M.closedStar v) := by
    intro M v
    let S := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset
    have hEq : M.closedStar v = ⋃ t ∈ S, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w; simp [S, ZHCombMan3.closedStar, and_assoc]
    rw [hEq]
    exact S.finite_toSet.isCompact_biUnion (fun t _ => hSimpCompact M.n (zhTetFinset t))

  obtain ⟨t'_v, ht'_v, hv'_in_tv⟩ := hHasTet_K' v'
  have hv'_carr : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier :=
    ⟨t'_v, ht'_v, hSingleSimp hv'_in_tv⟩
  let p_v' : Fin K₁.n → ℝ := ι_ref (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ)
  have hp_carr : p_v' ∈ K₁.carrier := by
    rw [← hImg_ref]; exact ⟨_, hv'_carr, rfl⟩

  let S_non := (K'.tets.filter (fun t' => decide (v' ∉ zhTetFinset t'))).toFinset
  let Z_v' : Set (Fin K'.n → ℝ) := ⋃ t' ∈ S_non, zhSimplexCarrier K'.n (zhTetFinset t')
  have hZ_compact : IsCompact Z_v' :=
    S_non.finite_toSet.isCompact_biUnion (fun t' _ => hSimpCompact K'.n (zhTetFinset t'))
  have hZ_sub : Z_v' ⊆ K'.carrier := by
    intro w hw
    simp only [Z_v', S_non, Set.mem_iUnion, List.mem_toFinset, List.mem_filter] at hw
    rcases hw with ⟨t', ⟨ht', _⟩, hwt'⟩
    exact ⟨t', ht', hwt'⟩
  have hv'_not_Z : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) ∉ Z_v' := by
    intro hmem
    simp only [Z_v', S_non, Set.mem_iUnion, List.mem_toFinset, List.mem_filter] at hmem
    rcases hmem with ⟨t', ⟨_, hdec⟩, hwt'⟩
    have hnin : v' ∉ zhTetFinset t' := of_decide_eq_true hdec
    have h0 := hwt'.2.2 v' hnin
    simp at h0
  have hp_not_imgZ : p_v' ∉ ι_ref '' Z_v' := by
    rintro ⟨z, hz, hzeq⟩
    exact hv'_not_Z (hInj_ref (hZ_sub hz) hv'_carr hzeq ▸ hz)
  have hNotZToStar : ∀ {w : Fin K'.n → ℝ}, w ∈ K'.carrier → w ∉ Z_v' → w ∈ K'.closedStar v' := by
    rintro w ⟨t', ht', hwt'⟩ hnotZ
    by_cases hv_in : v' ∈ zhTetFinset t'
    · exact ⟨t', ht', hv_in, hwt'⟩
    · exfalso; apply hnotZ
      simp only [Z_v', S_non, Set.mem_iUnion, List.mem_toFinset, List.mem_filter]
      exact ⟨t', ⟨ht', decide_eq_true hv_in⟩, hwt'⟩

  
  rcases hp_carr with ⟨t_p, ht_p, hp_simp_tp⟩
  have hv0_ex : ∃ v₀ : Fin K₁.n, 0 < p_v' v₀ := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ i : Fin K₁.n, p_v' i ≤ 0 :=
      Finset.sum_nonpos (fun i _ => hall i)
    linarith [hp_simp_tp.2.1]
  obtain ⟨v₀, hv₀_pos⟩ := hv0_ex
  have hv₀_in_tp : v₀ ∈ zhTetFinset t_p := by
    by_contra hnin
    linarith [hp_simp_tp.2.2 v₀ hnin]
  have hp_in_star0 : p_v' ∈ K₁.closedStar v₀ := ⟨t_p, ht_p, hv₀_in_tp, hp_simp_tp⟩

  have hContInj_phi0 :
      ContinuousOn (φ_star v₀) (K₁.closedStar v₀) ∧
      Set.InjOn (φ_star v₀) (K₁.closedStar v₀) := by
    by_cases hb₀ : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v₀ ∈ f
    · have h := (hPhiStar v₀).2.1 hb₀
      exact ⟨h.1, h.2.1⟩
    · have h := (hPhiStar v₀).1 (fun f hf hvf => hb₀ ⟨f, hf, hvf⟩)
      exact ⟨h.1, h.2.1⟩
  obtain ⟨hCont_phi0, hInj_phi0⟩ := hContInj_phi0

  let y₀ : R3 := φ_star v₀ p_v'
  have hCont_ref : Continuous ⇑ι_ref := ι_ref.continuous_of_finiteDimensional
  let S_bad : Set (Fin K₁.n → ℝ) := K₁.closedStar v₀ ∩ (ι_ref '' Z_v')
  have hSbad_compact : IsCompact S_bad :=
    (hZ_compact.image hCont_ref).inter_left (hStarCompact K₁ v₀).isClosed
  let Y_bad : Set R3 := φ_star v₀ '' S_bad
  have hYbad_closed : IsClosed Y_bad :=
    (hSbad_compact.image_of_continuousOn
      (hCont_phi0.mono Set.inter_subset_left)).isClosed
  have hy₀_not_Ybad : y₀ ∉ Y_bad := by
    rintro ⟨q, ⟨hq_s0, hq_Z⟩, hq_eq⟩
    have hqp := hInj_phi0 hq_s0 hp_in_star0 hq_eq
    exact hp_not_imgZ (hqp ▸ hq_Z)

  
  let L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := fun w => ∑ q : Fin K'.n, w q • (φ_star v₀ (ι_ref (Pi.single q 1)) - y₀)
    map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
  }
  have hLv_single : ∀ q : Fin K'.n,
      L_v (Pi.single q (1 : ℝ) : Fin K'.n → ℝ) = φ_star v₀ (ι_ref (Pi.single q 1)) - y₀ := by
    intro q
    change ∑ j : Fin K'.n, (Pi.single q (1 : ℝ) : Fin K'.n → ℝ) j • _ = _
    rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hjq; rw [Pi.single_eq_of_ne hjq, zero_smul]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hLv_v : L_v (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) = 0 := by
    rw [hLv_single v']; exact sub_self y₀

  have hLv_on_star : ∀ w ∈ K'.closedStar v',
      ι_ref w ∈ K₁.closedStar v₀ ∧ L_v w = φ_star v₀ (ι_ref w) - y₀ := by
    rintro w ⟨t', ht', hv'_in_t', hwt'⟩
    dsimp [K', c2aBuildCombMan] at ht'
    rcases List.mem_flatMap.mp ht' with ⟨⟨t, ht⟩, _, ht'_emit⟩
    let pos_t : Fin K'.n → R3 :=
      fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)
    obtain ⟨hCorner_t', hLin_t', hFreeCh_t'⟩ := hEmitFree t ht t' ht'_emit
    have hp_in_t : p_v' ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
      (hLin_t' _ (hSingleSimp hv'_in_t')).2
    have hv₀_in_t : v₀ ∈ zhTetFinset t := by
      by_contra hnin
      linarith [hp_in_t.2.2 v₀ hnin]
    have ht_free : t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 := by
      by_contra hnot
      exact hNoCol ⟨t, ht, hnot, hp_in_t⟩
    have hS0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = [] := by
      have hdisj : Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1) :=
        of_decide_eq_true (List.mem_filter.mp ht_free).2
      rw [List.eq_nil_iff_forall_not_mem]
      intro r hr
      have hslot_sh : c2aTetSlot t r ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 :=
        of_decide_eq_true (List.mem_filter.mp hr).2
      have hslot_in_t : c2aTetSlot t r ∈ zhTetFinset t := by
        fin_cases r <;> simp [c2aTetSlot, zhTetFinset]
      exact Finset.disjoint_left.mp hdisj hslot_in_t hslot_sh
    obtain ⟨τ₃, hτ₃_ch, hPosCh⟩ := hFreeCh_t' ht_free
    let planes_t := zhRefTetPlanes M_grid ℒ t
    obtain ⟨_, hChSpec, _, _⟩ := hLocFree t ht hS0
    obtain ⟨hτ₃_real, hτ₃_rk3, hb₃_open, _⟩ := hChSpec τ₃ hτ₃_ch
    rcases hArr planes_t 2 (2 * M_grid) (hGridPlanes t) with
      ⟨_, _, _, _, _, _, _, _, _, hA_bary, _, hA_rk3, _, _, _, _, _, _, _, _, _⟩
    let b₃ := arrBary planes_t 2 τ₃
    have hb₃_std : b₃ ∈ stdTetSet3 :=
      ⟨le_of_lt hb₃_open.1, le_of_lt hb₃_open.2.1, le_of_lt hb₃_open.2.2.1, le_of_lt hb₃_open.2.2.2⟩
    have hb₃_rel : b₃ ∈ arrRelInt planes_t 2 τ₃ := (hA_bary τ₃ hτ₃_real).2.2.1
    have hτ₃_no1 : ∀ i : Fin planes_t.length, τ₃ i ≠ 1 := (hA_rk3 τ₃ hτ₃_real hτ₃_rk3).1
    obtain ⟨hPart_vt, hAff_vt⟩ := (hPhiStar v₀).2.2 t ht_free hv₀_in_t
    have hb₃_part : b₃ ∈ {x : R3 | ∃ H ∈ cells_vt v₀ t, x ∈ polyCellSet H} := by
      rwa [← hPart_vt.2.2]
    rcases hb₃_part with ⟨H_star, hH_star, hb₃_H⟩
    have hChSubH : arrClosedFace planes_t 2 τ₃ ⊆ polyCellSet H_star := by
      intro x hx p hp
      by_cases hp0 : p.1 = 0
      · have hb_le := hb₃_H p hp
        rw [hp0, inner_zero_left] at hb_le ⊢
        exact hb_le
      · have hp_in_pl : p ∈ planes_t :=
          hCellPlanesIn t ht_free v₀ hv₀_in_t H_star hH_star p hp hp0
        obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp_in_pl
        let idx : Fin planes_t.length := ⟨i, hi⟩
        have hb_le : inner ℝ p.1 b₃ ≤ p.2 := hb₃_H p hp
        have hsign_idx : arrPtSign planes_t b₃ idx = τ₃ idx := congrFun hb₃_rel.2 idx
        have hne1 : τ₃ idx ≠ 1 := hτ₃_no1 idx
        have hlt : inner ℝ p.1 b₃ < p.2 := by
          apply lt_of_le_of_ne hb_le
          intro heq
          apply hne1
          rw [← hsign_idx]
          dsimp [arrPtSign, idx]
          rw [hp_eq, heq, if_neg (lt_irrefl _), if_pos rfl]
        have hτ0 : τ₃ idx = 0 := by
          rw [← hsign_idx]; dsimp [arrPtSign, idx]; rw [hp_eq, if_pos hlt]
        have hx_le := (hx.2 idx).1 (by rw [hτ0]; decide)
        simpa [idx, hp_eq] using hx_le
    obtain ⟨A_H, hEq_AH⟩ := hAff_vt H_star hH_star
    let S' : Finset (Fin K'.n) := zhTetFinset t'
    have hPosInH : ∀ q ∈ S', pos_t q ∈ polyCellSet H_star :=
      fun q hq => hChSubH (hPosCh q hq)
    have hw_sum_S' : ∑ q ∈ S', w q = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ S') (fun q _ hq => hwt'.2.2 q hq)]
      exact hwt'.2.1
    let u_w : R3 := Fintype.linearCombination ℝ pos_t w
    have hu_w_eq : u_w = ∑ q ∈ S', w q • pos_t q := by
      dsimp [u_w]
      rw [Fintype.linearCombination_apply]
      exact (Finset.sum_subset (Finset.subset_univ S')
        (fun q _ hq => by rw [hwt'.2.2 q hq, zero_smul])).symm
    have hu_w_in_H : u_w ∈ polyCellSet H_star := by
      rw [hu_w_eq]
      exact (hPolyConvex H_star).sum_mem (fun q _ => hwt'.1 q) hw_sum_S' hPosInH
    have hAH_uw : A_H u_w = ∑ q ∈ S', w q • A_H (pos_t q) := by
      rw [hu_w_eq, ← Finset.affineCombination_eq_linear_combination S' pos_t w hw_sum_S',
          Finset.map_affineCombination S' pos_t w hw_sum_S' A_H,
          Finset.affineCombination_eq_linear_combination S' (⇑A_H ∘ pos_t) w hw_sum_S']
      rfl
    have hLv_w : L_v w = ∑ q ∈ S', w q • (A_H (pos_t q) - y₀) := by
      change ∑ q : Fin K'.n, w q • (φ_star v₀ (ι_ref (Pi.single q 1)) - y₀) = _
      rw [← Finset.sum_subset (Finset.subset_univ S')
        (fun q _ hq => by rw [hwt'.2.2 q hq, zero_smul])]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hphi_q : φ_star v₀ (ι_ref (Pi.single q 1)) = A_H (pos_t q) := by
        rw [hCorner_t' q hq]
        exact hEq_AH (hPosInH q hq)
      rw [hphi_q]
    refine ⟨⟨t, ht, hv₀_in_t, (hLin_t' w hwt').2⟩, ?_⟩
    calc L_v w
        = ∑ q ∈ S', w q • (A_H (pos_t q) - y₀) := hLv_w
      _ = (∑ q ∈ S', w q • A_H (pos_t q)) - (∑ q ∈ S', w q • y₀) := by
          simp only [smul_sub, Finset.sum_sub_distrib]
      _ = A_H u_w - (∑ q ∈ S', w q) • y₀ := by
          rw [← hAH_uw, ← Finset.sum_smul]
      _ = A_H u_w - y₀ := by
          rw [hw_sum_S', one_smul]
      _ = φ_star v₀ (zhStdTetEmbed K₁.n t u_w) - y₀ :=
          congrArg (fun z => z - y₀) (hEq_AH hu_w_in_H).symm
      _ = φ_star v₀ (ι_ref w) - y₀ := by
          rw [← (hLin_t' w hwt').1]

  have hInj_Lv : Set.InjOn L_v (K'.closedStar v') := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨h1_s0, h1_eq⟩ := hLv_on_star w₁ hw₁
    obtain ⟨h2_s0, h2_eq⟩ := hLv_on_star w₂ hw₂
    rw [h1_eq, h2_eq, sub_left_inj] at heq
    have hw₁_c : w₁ ∈ K'.carrier := by rcases hw₁ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
    have hw₂_c : w₂ ∈ K'.carrier := by rcases hw₂ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
    exact hInj_ref hw₁_c hw₂_c (hInj_phi0 h1_s0 h2_s0 heq)

  have hLiftPt : ∀ {x : R3} {z_x : Fin K₁.n → ℝ},
      z_x ∈ K₁.closedStar v₀ →
      φ_star v₀ z_x = y₀ + x →
      y₀ + x ∉ Y_bad →
      x ∈ L_v '' K'.closedStar v' := by
    intro x z_x hzx_s0 hphi_zx hy_not_bad
    have hzx_c : z_x ∈ K₁.carrier := by
      rcases hzx_s0 with ⟨t, ht, _, hz⟩
      exact ⟨t, ht, hz⟩
    rw [← hImg_ref] at hzx_c
    rcases hzx_c with ⟨w_x, hwx_c, hι_wx⟩
    have hwx_not_Z : w_x ∉ Z_v' := by
      intro hwZ
      exact hy_not_bad ⟨z_x, ⟨hzx_s0, ⟨w_x, hwZ, hι_wx⟩⟩, hphi_zx⟩
    have hwx_star : w_x ∈ K'.closedStar v' := hNotZToStar hwx_c hwx_not_Z
    refine ⟨w_x, hwx_star, ?_⟩
    rw [(hLv_on_star w_x hwx_star).2, hι_wx, hphi_zx, add_sub_cancel_left]

  constructor
  · 
    intro hInt
    have hp_nbdry : p_v' ∉ K₁.bdryCarrier := by
      intro hp_b
      obtain ⟨f', hf', hv'f⟩ := (hBdryVertIff v').mpr hp_b
      exact hInt f' hf' hv'f
    by_cases hb₀ : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v₀ ∈ f
    · 
      let H_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
      obtain ⟨_, _, hMaps_phi0, ⟨ψ₀, _, hMaps_psi0, _, hRight0⟩, _, hBdryImg0, hLink0⟩ :=
        (hPhiStar v₀).2.1 hb₀
      have hy₀_H : y₀ ∈ H_plus := hMaps_phi0 hp_in_star0
      have hy₀_open : y₀ ∈ openCube3 1 := by
        by_contra hnot
        have hy₀_lk : y₀ ∈ {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} :=
          ⟨⟨hy₀_H.1, hnot⟩, hy₀_H.2⟩
        rw [← hLink0] at hy₀_lk
        rcases hy₀_lk with ⟨w₀, ⟨hw₀_star, hw₀_zero⟩, hw₀_eq⟩
        have hpeq := hInj_phi0 hw₀_star hp_in_star0 hw₀_eq
        linarith [show p_v' v₀ = 0 from hpeq ▸ hw₀_zero]
      have hy₀_pos2 : 0 < y₀ 2 := by
        apply lt_of_le_of_ne hy₀_H.2
        intro heq0
        have hy₀_b : y₀ ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := ⟨hy₀_H.1, heq0.symm⟩
        rw [← hBdryImg0] at hy₀_b
        rcases hy₀_b with ⟨z_b, ⟨hz_s0, hz_b1⟩, hz_eq⟩
        have hpeq := hInj_phi0 hz_s0 hp_in_star0 hz_eq
        exact hp_nbdry (hpeq ▸ hz_b1)
      let U_plus : Set R3 := (openCube3 1 ∩ {z : R3 | 0 < z 2}) \ Y_bad
      have hOpen_Uplus : IsOpen U_plus :=
        (hOpenCube1.inter (isOpen_lt continuous_const (hCont_coord 2))).sdiff hYbad_closed
      obtain ⟨ε, hε_pos, hBallU⟩ :=
        Metric.isOpen_iff.mp hOpen_Uplus y₀ ⟨⟨hy₀_open, hy₀_pos2⟩, hy₀_not_Ybad⟩
      let δ : ℝ := ε / 4
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      refine ⟨L_v, δ, hδ_pos, hLv_v, hInj_Lv, ?_⟩
      intro x hx
      have hx_norm : ‖x‖ < ε := by
        have := hCubeNormLe (le_of_lt hδ_pos) hx
        dsimp [δ] at this; linarith
      have hy_good : y₀ + x ∈ U_plus := by
        apply hBallU
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hx_norm
      have hy_H : y₀ + x ∈ H_plus :=
        ⟨fun i => le_of_lt (hy_good.1.1 i), le_of_lt hy_good.1.2⟩
      exact hLiftPt (hMaps_psi0 hy_H) (hRight0 (y₀ + x) hy_H) hy_good.2
    · 
      obtain ⟨_, _, hMaps_phi0, ⟨ψ₀, _, hMaps_psi0, _, hRight0⟩, _, hLink0⟩ :=
        (hPhiStar v₀).1 (fun f hf hvf => hb₀ ⟨f, hf, hvf⟩)
      have hy₀_open : y₀ ∈ openCube3 1 := by
        by_contra hnot
        have hy₀_lk : y₀ ∈ closedCube3 1 \ openCube3 1 := ⟨hMaps_phi0 hp_in_star0, hnot⟩
        rw [← hLink0] at hy₀_lk
        rcases hy₀_lk with ⟨w₀, ⟨hw₀_star, hw₀_zero⟩, hw₀_eq⟩
        have hpeq := hInj_phi0 hw₀_star hp_in_star0 hw₀_eq
        linarith [show p_v' v₀ = 0 from hpeq ▸ hw₀_zero]
      have hOpenGood : IsOpen (openCube3 1 \ Y_bad) := hOpenCube1.sdiff hYbad_closed
      obtain ⟨ε, hε_pos, hBallGood⟩ :=
        Metric.isOpen_iff.mp hOpenGood y₀ ⟨hy₀_open, hy₀_not_Ybad⟩
      let δ : ℝ := ε / 4
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      refine ⟨L_v, δ, hδ_pos, hLv_v, hInj_Lv, ?_⟩
      intro x hx
      have hx_norm : ‖x‖ < ε := by
        have := hCubeNormLe (le_of_lt hδ_pos) hx
        dsimp [δ] at this; linarith
      have hy_good : y₀ + x ∈ openCube3 1 \ Y_bad := by
        apply hBallGood
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hx_norm
      have hy_closed : y₀ + x ∈ closedCube3 1 := fun i => le_of_lt (hy_good.1 i)
      exact hLiftPt (hMaps_psi0 hy_closed) (hRight0 (y₀ + x) hy_closed) hy_good.2

  · 
    intro hBdry
    have hp_bdry : p_v' ∈ K₁.bdryCarrier := (hBdryVertIff v').mp hBdry
    have hb₀ : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v₀ ∈ f := by
      rcases hp_bdry with ⟨f_b, hf_b, hp_fb⟩
      have hv₀_fb : v₀ ∈ f_b := by
        by_contra hnin
        linarith [hp_fb.2.2 v₀ hnin]
      exact ⟨f_b, hf_b, hv₀_fb⟩
    let H_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
    obtain ⟨_, _, hMaps_phi0, ⟨ψ₀, _, hMaps_psi0, _, hRight0⟩, _, hBdryImg0, hLink0⟩ :=
      (hPhiStar v₀).2.1 hb₀
    have hy₀_bdry_img : y₀ ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
      rw [← hBdryImg0]
      exact ⟨p_v', ⟨hp_in_star0, hp_bdry⟩, rfl⟩
    have hy₀_2 : y₀ 2 = 0 := hy₀_bdry_img.2
    have hy₀_open : y₀ ∈ openCube3 1 := by
      by_contra hnot
      have hy₀_lk : y₀ ∈ {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} :=
        ⟨⟨hy₀_bdry_img.1, hnot⟩, le_of_eq hy₀_2.symm⟩
      rw [← hLink0] at hy₀_lk
      rcases hy₀_lk with ⟨w₀, ⟨hw₀_star, hw₀_zero⟩, hw₀_eq⟩
      have hpeq := hInj_phi0 hw₀_star hp_in_star0 hw₀_eq
      linarith [show p_v' v₀ = 0 from hpeq ▸ hw₀_zero]
    have hOpenGood : IsOpen (openCube3 1 \ Y_bad) := hOpenCube1.sdiff hYbad_closed
    obtain ⟨ε, hε_pos, hBallGood⟩ :=
      Metric.isOpen_iff.mp hOpenGood y₀ ⟨hy₀_open, hy₀_not_Ybad⟩
    let δ : ℝ := ε / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    refine ⟨L_v, δ, hδ_pos, hLv_v, hInj_Lv, ?_, ?_, ?_⟩
    · 
      rintro x ⟨w, hw_star, rfl⟩
      obtain ⟨hι_s0, hLv_eq⟩ := hLv_on_star w hw_star
      have hphi_H : φ_star v₀ (ι_ref w) ∈ H_plus := hMaps_phi0 hι_s0
      change 0 ≤ (L_v w) 2
      rw [hLv_eq]
      simp only [PiLp.sub_apply, hy₀_2, sub_zero]
      exact hphi_H.2
    · 
      rintro x ⟨hx_cube, hx_2⟩
      have hx_norm : ‖x‖ < ε := by
        have := hCubeNormLe (le_of_lt hδ_pos) hx_cube
        dsimp [δ] at this; linarith
      have hy_good : y₀ + x ∈ openCube3 1 \ Y_bad := by
        apply hBallGood
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hx_norm
      have hy_H : y₀ + x ∈ H_plus := by
        refine ⟨fun i => le_of_lt (hy_good.1 i), ?_⟩
        simp only [PiLp.add_apply, hy₀_2, zero_add]
        exact hx_2
      exact hLiftPt (hMaps_psi0 hy_H) (hRight0 (y₀ + x) hy_H) hy_good.2
    · 
      ext w
      constructor
      · rintro ⟨hw_star, hw_bdry⟩
        refine ⟨hw_star, ?_⟩
        have hw_carr : w ∈ K'.carrier := by
          rcases hw_star with ⟨t', ht', _, hw⟩
          exact ⟨t', ht', hw⟩
        have hι_bdry : ι_ref w ∈ K₁.bdryCarrier := (hBdryIff_K' hw_carr).mp hw_bdry
        obtain ⟨hι_s0, hLv_eq⟩ := hLv_on_star w hw_star
        have hphi_zero : φ_star v₀ (ι_ref w) ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
          rw [← hBdryImg0]
          exact ⟨ι_ref w, ⟨hι_s0, hι_bdry⟩, rfl⟩
        rw [hLv_eq]
        simp only [PiLp.sub_apply, hphi_zero.2, hy₀_2, sub_self]
      · rintro ⟨hw_star, hLv2_zero⟩
        refine ⟨hw_star, ?_⟩
        have hw_carr : w ∈ K'.carrier := by
          rcases hw_star with ⟨t', ht', _, hw⟩
          exact ⟨t', ht', hw⟩
        obtain ⟨hι_s0, hLv_eq⟩ := hLv_on_star w hw_star
        have hphi_H : φ_star v₀ (ι_ref w) ∈ H_plus := hMaps_phi0 hι_s0
        have hphi2_zero : (φ_star v₀ (ι_ref w)) 2 = 0 := by
          rw [hLv_eq] at hLv2_zero
          simp only [PiLp.sub_apply, hy₀_2, sub_zero] at hLv2_zero
          exact hLv2_zero
        have hphi_mem : φ_star v₀ (ι_ref w) ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} :=
          ⟨hphi_H.1, hphi2_zero⟩
        rw [← hBdryImg0] at hphi_mem
        rcases hphi_mem with ⟨z_b, ⟨hz_s0, hz_b1⟩, hz_eq⟩
        have hzeq := hInj_phi0 hz_s0 hι_s0 hz_eq
        exact (hBdryIff_K' hw_carr).mpr (hzeq ▸ hz_b1)


theorem c2a_collar_diamond_and_bipyramid_witnesses : ∀ (K₁ K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
        let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
        E_c.Nonempty →
        (∀ e ∈ E_c, e.card = 2) →
        (∀ u ∈ V_c, ∀ v ∈ V_c,
          Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
        (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
        ∃ cyc : List (Fin N),
          3 ≤ cyc.length ∧
          cyc.Nodup ∧
          (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
          (∀ k : Fin cyc.length,
            ({cyc[k.val]'k.isLt,
              cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin N)) ∈ E_c)) →
      IsFC1CombMan3 K₁ →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      (∀ t' ∈ K'.tets,
        ∃ t ∈ K₁.tets,
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t)) →
      ∀ v' : Fin K'.n,
        (∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') →
        let p_v := ι_ref (Pi.single v' 1)
        let σ : Finset (Fin K₁.n) :=
          @Finset.filter _ (fun j : Fin K₁.n => 0 < p_v j) (Classical.decPred _) Finset.univ
        (σ.card = 2 ∨ σ.card = 3) →
        (∀ u ∈ σ, ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → u ∉ f_b) →
        ∃ (L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
          0 < δ ∧
          L_v (Pi.single v' 1) = 0 ∧
          Set.InjOn L_v (K'.closedStar v') ∧
          closedCube3 δ ⊆ L_v '' K'.closedStar v' :=
by
  
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hR3Ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hR3SumCoord : ∀ {m : ℕ} (s : Finset (Fin m)) (c : Fin m → ℝ) (P : Fin m → R3) (i : Fin 3),
      (∑ r ∈ s, c r • P r) i = ∑ r ∈ s, c r * P r i := by
    intro m s c P i
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ih]
  have hSingleNonneg : ∀ (n : ℕ) (v i : Fin n), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n → ℝ) i := by
    intro n v i
    by_cases h : i = v <;> simp [h]
  have hSingleMem : ∀ (n : ℕ) (s : Finset (Fin n)) (v : Fin n),
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => hSingleNonneg n v i, Fintype.sum_pi_single' v (1 : ℝ), fun i hi => ?_⟩
    have hne : i ≠ v := fun h => hi (h ▸ hv)
    exact Pi.single_eq_of_ne hne 1
  have hBary4Mem : ∀ (n : ℕ) (s : Finset (Fin n)) (v₀ v₁ v₂ v₃ : Fin n) (c₀ c₁ c₂ c₃ : ℝ),
      v₀ ∈ s → v₁ ∈ s → v₂ ∈ s → v₃ ∈ s →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
      c₀ + c₁ + c₂ + c₃ = 1 →
      c₀ • Pi.single v₀ (1 : ℝ) + c₁ • Pi.single v₁ (1 : ℝ) +
        c₂ • Pi.single v₂ (1 : ℝ) + c₃ • Pi.single v₃ (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v₀ v₁ v₂ v₃ c₀ c₁ c₂ c₃ hv₀ hv₁ hv₂ hv₃ hc₀ hc₁ hc₂ hc₃ hsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have p0 := mul_nonneg hc₀ (hSingleNonneg n v₀ i)
      have p1 := mul_nonneg hc₁ (hSingleNonneg n v₁ i)
      have p2 := mul_nonneg hc₂ (hSingleNonneg n v₂ i)
      have p3 := mul_nonneg hc₃ (hSingleNonneg n v₃ i)
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      exact hsum
    · intro i hi
      have hne0 : i ≠ v₀ := fun h => hi (h ▸ hv₀)
      have hne1 : i ≠ v₁ := fun h => hi (h ▸ hv₁)
      have hne2 : i ≠ v₂ := fun h => hi (h ▸ hv₂)
      have hne3 : i ≠ v₃ := fun h => hi (h ▸ hv₃)
      simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
        Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3]

  
  have hLiftBridge : ∀ (K₁ K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      (∀ t' ∈ K'.tets,
        ∃ t ∈ K₁.tets,
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t)) →
      ∀ (v' : Fin K'.n) (σ : Finset (Fin K₁.n)),
        (∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') →
        let p_v := ι_ref (Pi.single v' 1)
        (∀ j : Fin K₁.n, j ∈ σ ↔ 0 < p_v j) →
        let D_σ : Set (Fin K₁.n → ℝ) :=
          {z : Fin K₁.n → ℝ | ∃ t ∈ K₁.tets,
            σ ⊆ zhTetFinset t ∧ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}
        (∃ t₀ ∈ K₁.tets, σ ⊆ zhTetFinset t₀ ∧
          p_v ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀)) ∧
        (∀ (E : (Fin K₁.n → ℝ) →ₗ[ℝ] R3) (η : ℝ),
          0 < η →
          Set.InjOn E D_σ →
          (∀ x ∈ closedCube3 η, E p_v + x ∈ E '' D_σ) →
          ∃ (L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
            0 < δ ∧
            L_v (Pi.single v' 1) = 0 ∧
            Set.InjOn L_v (K'.closedStar v') ∧
            closedCube3 δ ⊆ L_v '' K'.closedStar v') := by
    intro K₁ K' ι_ref hInj_ref hImg_ref hParentTet v' σ hv'
    dsimp only
    intro hσ_iff
    let p_v : Fin K₁.n → ℝ := ι_ref (Pi.single v' 1)
    let D_σ : Set (Fin K₁.n → ℝ) :=
      {z : Fin K₁.n → ℝ | ∃ t ∈ K₁.tets,
        σ ⊆ zhTetFinset t ∧ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}
    obtain ⟨t'₀, ht'₀, hv'₀⟩ := hv'
    have he_v'_mem₀ : Pi.single v' (1 : ℝ) ∈ zhSimplexCarrier K'.n (zhTetFinset t'₀) :=
      hSingleMem K'.n (zhTetFinset t'₀) v' hv'₀
    have he_v'_carr : Pi.single v' (1 : ℝ) ∈ K'.carrier := ⟨t'₀, ht'₀, he_v'_mem₀⟩
    have hSub_σ : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        p_v ∈ zhSimplexCarrier K₁.n (zhTetFinset t) → σ ⊆ zhTetFinset t := by
      intro t hp_t u hu
      have hu_pos : 0 < p_v u := (hσ_iff u).mp hu
      by_contra hnu
      have h0 : p_v u = 0 := hp_t.2.2 u hnu
      linarith
    obtain ⟨t₀, ht₀, hSub₀⟩ := hParentTet t'₀ ht'₀
    have hp_t₀ : p_v ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) :=
      hSub₀ (Set.mem_image_of_mem ι_ref he_v'_mem₀)
    have hσ_t₀ : σ ⊆ zhTetFinset t₀ := hSub_σ t₀ hp_t₀
    have hp_in_D : p_v ∈ D_σ := ⟨t₀, ht₀, hσ_t₀, hp_t₀⟩
    have hStarInD : ∀ w ∈ K'.closedStar v', w ∈ K'.carrier ∧ ι_ref w ∈ D_σ := by
      rintro w ⟨t', ht', hv'_t', hw_t'⟩
      refine ⟨⟨t', ht', hw_t'⟩, ?_⟩
      obtain ⟨t, ht, hSub_t⟩ := hParentTet t' ht'
      have hp_t : p_v ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hSub_t (Set.mem_image_of_mem ι_ref (hSingleMem K'.n (zhTetFinset t') v' hv'_t'))
      have hw_img : ι_ref w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hSub_t (Set.mem_image_of_mem ι_ref hw_t')
      exact ⟨t, ht, hSub_σ t hp_t, hw_img⟩
    refine ⟨⟨t₀, ht₀, hσ_t₀, hp_t₀⟩, ?_⟩
    intro E η hη hInjE hCubeE
    let y₀ : R3 := E p_v
    let L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => E (ι_ref w) - (∑ q : Fin K'.n, w q) • y₀
        map_add' := fun w₁ w₂ => by
          simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, add_smul]
          abel
        map_smul' := fun r w => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum, mul_smul, smul_sub] }
    have hLv_zero : L_v (Pi.single v' 1) = 0 := by
      change E p_v - (∑ q : Fin K'.n, (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) q) • y₀ = 0
      rw [Fintype.sum_pi_single' v' (1 : ℝ), one_smul, sub_self]
    have hLv_carr : ∀ w ∈ K'.carrier, L_v w = E (ι_ref w) - y₀ := by
      rintro w ⟨t', _, hw_t'⟩
      change E (ι_ref w) - (∑ q : Fin K'.n, w q) • y₀ = E (ι_ref w) - y₀
      rw [hw_t'.2.1, one_smul]
    have hInjLv : Set.InjOn L_v (K'.closedStar v') := by
      intro w₁ hw₁ w₂ hw₂ hEq
      obtain ⟨hw₁_c, hw₁_D⟩ := hStarInD w₁ hw₁
      obtain ⟨hw₂_c, hw₂_D⟩ := hStarInD w₂ hw₂
      rw [hLv_carr w₁ hw₁_c, hLv_carr w₂ hw₂_c] at hEq
      have hEqE : E (ι_ref w₁) = E (ι_ref w₂) := sub_left_inj.mp hEq
      exact hInj_ref hw₁_c hw₂_c (hInjE hw₁_D hw₂_D hEqE)
    
    have hCompSimplex : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
      intro n s
      let C : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
      have hCompC : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed1 : IsClosed {w : Fin n → ℝ | ∀ i : Fin n, 0 ≤ w i} := by
        have hEq : {w : Fin n → ℝ | ∀ i : Fin n, 0 ≤ w i} = ⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i} := by
          ext w; simp
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have hClosed2 : IsClosed {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} :=
        isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
      have hClosed3 : IsClosed {w : Fin n → ℝ | ∀ i : Fin n, i ∉ s → w i = 0} := by
        have hEq : {w : Fin n → ℝ | ∀ i : Fin n, i ∉ s → w i = 0} =
            ⋂ i : Fin n, ⋂ (_ : i ∉ s), {w : Fin n → ℝ | w i = 0} := by
          ext w; simp
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      have hClosedS : IsClosed (zhSimplexCarrier n s) := by
        have hEq : zhSimplexCarrier n s =
            {w : Fin n → ℝ | ∀ i : Fin n, 0 ≤ w i} ∩
            ({w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
             {w : Fin n → ℝ | ∀ i : Fin n, i ∉ s → w i = 0}) := rfl
        rw [hEq]
        exact hClosed1.inter (hClosed2.inter hClosed3)
      refine IsCompact.of_isClosed_subset hCompC hClosedS ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin n, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    have hCompTetList : ∀ (n : ℕ) (L : List (Fin n × Fin n × Fin n × Fin n)),
        IsCompact {w : Fin n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier n (zhTetFinset t)} := by
      intro n L
      induction L with
      | nil =>
        have hEq : {w : Fin n → ℝ | ∃ t ∈ ([] : List _), w ∈ zhSimplexCarrier n (zhTetFinset t)} = ∅ := by
          ext w; simp
        rw [hEq]; exact isCompact_empty
      | cons a tl ih =>
        have hEq : {w : Fin n → ℝ | ∃ t ∈ a :: tl, w ∈ zhSimplexCarrier n (zhTetFinset t)} =
            zhSimplexCarrier n (zhTetFinset a) ∪
            {w : Fin n → ℝ | ∃ t ∈ tl, w ∈ zhSimplexCarrier n (zhTetFinset t)} := by
          ext w; simp [or_and_right, exists_or]
        rw [hEq]
        exact (hCompSimplex n (zhTetFinset a)).union ih
    have hCompCarrK' : IsCompact K'.carrier := hCompTetList K'.n K'.tets
    have hCompD : IsCompact D_σ := by
      have hEqD : D_σ = {z : Fin K₁.n → ℝ |
          ∃ t ∈ K₁.tets.filter (fun t => decide (σ ⊆ zhTetFinset t)),
            z ∈ zhSimplexCarrier K₁.n (zhTetFinset t)} := by
        ext z
        simp only [D_σ, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
        tauto
      rw [hEqD]
      exact hCompTetList K₁.n _
    let Z_v' : Set (Fin K'.n → ℝ) := K'.carrier ∩ {w : Fin K'.n → ℝ | w v' = 0}
    have hCompZ : IsCompact Z_v' :=
      hCompCarrK'.inter_right (isClosed_eq (continuous_apply v') continuous_const)
    have hCont_ι : Continuous ι_ref := LinearMap.continuous_of_finiteDimensional ι_ref
    have hCont_E : Continuous E := LinearMap.continuous_of_finiteDimensional E
    let B_bad : Set R3 := E '' (D_σ ∩ (ι_ref '' Z_v'))
    have hCompBbad : IsCompact B_bad :=
      ((hCompZ.image hCont_ι).inter_left hCompD.isClosed).image hCont_E
    have hOpenCompl : IsOpen B_badᶜ := hCompBbad.isClosed.isOpen_compl
    have hy₀_not_bad : y₀ ∈ B_badᶜ := by
      rintro ⟨z, ⟨hz_D, ⟨w, ⟨hw_c, hw_zero⟩, rfl⟩⟩, hEz⟩
      have hzw : ι_ref w = p_v := hInjE hz_D hp_in_D hEz
      have hw_eq : w = Pi.single v' (1 : ℝ) := hInj_ref hw_c he_v'_carr hzw
      have h1 : w v' = 1 := by rw [hw_eq]; simp
      linarith [show w v' = 0 from hw_zero]
    obtain ⟨ε, hε_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpenCompl y₀ hy₀_not_bad
    let δ : ℝ := min η (ε / 4)
    have hδ_pos : 0 < δ := lt_min hη (by linarith)
    refine ⟨L_v, δ, hδ_pos, hLv_zero, hInjLv, ?_⟩
    intro x hx
    have hx_η : x ∈ closedCube3 η := fun i => le_trans (hx i) (min_le_left _ _)
    obtain ⟨z_x, hz_x_D, hEz_x⟩ := hCubeE x hx_η
    have hz_x_carr : z_x ∈ K₁.carrier := by
      rcases hz_x_D with ⟨t, ht, _, hz_t⟩
      exact ⟨t, ht, hz_t⟩
    rw [← hImg_ref] at hz_x_carr
    obtain ⟨w_x, hw_x_carr, hw_x_eq⟩ := hz_x_carr
    have hx_norm_lt : ‖x‖ < ε := by
      have hδ_le_ε4 : δ ≤ ε / 4 := min_le_right _ _
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (ε / 4) ^ 2 := by
        intro i
        have hi : |x i| ≤ ε / 4 := le_trans (hx i) hδ_le_ε4
        have h0 : 0 ≤ |x i| := abs_nonneg _
        nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0
      have hsq1 := hsq 1
      have hsq2 := hsq 2
      have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    have hy_in_ball : y₀ + x ∈ Metric.ball y₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hx_norm_lt
    have hy_not_bad : y₀ + x ∉ B_bad := hBall_sub hy_in_ball
    have hwx_nz : w_x v' ≠ 0 := by
      intro hzero
      apply hy_not_bad
      rw [← hEz_x]
      exact ⟨z_x, ⟨hz_x_D, ⟨w_x, ⟨hw_x_carr, hzero⟩, hw_x_eq⟩⟩, rfl⟩
    have hwx_star : w_x ∈ K'.closedStar v' := by
      rcases hw_x_carr with ⟨t', ht', hw_t'⟩
      have hv'_in : v' ∈ zhTetFinset t' := by
        by_contra hnv
        exact hwx_nz (hw_t'.2.2 v' hnv)
      exact ⟨t', ht', hv'_in, hw_t'⟩
    refine ⟨w_x, hwx_star, ?_⟩
    rw [hLv_carr w_x hw_x_carr, hw_x_eq, hEz_x, add_sub_cancel_left]

  
  have hFace3Diamond : ∀ (K₁ : ZHCombMan3)
      (t₀ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (p_v : Fin K₁.n → ℝ)
      (σ : Finset (Fin K₁.n)),
      IsFC1CombMan3 K₁ →
      t₀ ∈ K₁.tets →
      σ ⊆ zhTetFinset t₀ →
      p_v ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) →
      (∀ j : Fin K₁.n, j ∈ σ ↔ 0 < p_v j) →
      σ.card = 3 →
      (∀ u ∈ σ, ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → u ∉ f_b) →
      let D_σ : Set (Fin K₁.n → ℝ) :=
        {z : Fin K₁.n → ℝ | ∃ t ∈ K₁.tets,
          σ ⊆ zhTetFinset t ∧ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}
      ∃ (E_3 : (Fin K₁.n → ℝ) →ₗ[ℝ] R3) (η_3 : ℝ),
        0 < η_3 ∧
        Set.InjOn E_3 D_σ ∧
        (∀ x ∈ closedCube3 η_3, E_3 p_v + x ∈ E_3 '' D_σ) := by
    intro K₁ t₀ p_v σ hFC1 ht₀ hσ_t₀ hp_t₀ hσ_iff hCard3 hInt_σ
    dsimp only
    let D_σ : Set (Fin K₁.n → ℝ) :=
      {z : Fin K₁.n → ℝ | ∃ t ∈ K₁.tets,
        σ ⊆ zhTetFinset t ∧ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}
    obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hσ_eq⟩ := Finset.card_eq_three.mp hCard3
    have hu₀_in : u₀ ∈ σ := by rw [hσ_eq]; simp
    have hu₁_in : u₁ ∈ σ := by rw [hσ_eq]; simp
    have hu₂_in : u₂ ∈ σ := by rw [hσ_eq]; simp
    let lam0 : ℝ := p_v u₀
    let lam1 : ℝ := p_v u₁
    let lam2 : ℝ := p_v u₂
    have hlam0_pos : 0 < lam0 := (hσ_iff u₀).mp hu₀_in
    have hlam1_pos : 0 < lam1 := (hσ_iff u₁).mp hu₁_in
    have hlam2_pos : 0 < lam2 := (hσ_iff u₂).mp hu₂_in
    have hp_zero_out : ∀ j : Fin K₁.n, j ∉ σ → p_v j = 0 := by
      intro j hj
      have hle : p_v j ≤ 0 := le_of_not_gt (fun hpos => hj ((hσ_iff j).mpr hpos))
      exact le_antisymm hle (hp_t₀.1 j)
    have hlam_sum : lam0 + lam1 + lam2 = 1 := by
      have hSub : ∑ j ∈ σ, p_v j = ∑ j : Fin K₁.n, p_v j :=
        Finset.sum_subset (Finset.subset_univ σ) (fun j _ hj => hp_zero_out j hj)
      rw [hp_t₀.2.1] at hSub
      rw [hσ_eq, Finset.sum_insert (by simp [hu01, hu02]),
        Finset.sum_insert (by simp [hu12]), Finset.sum_singleton] at hSub
      dsimp [lam0, lam1, lam2]
      linarith
    have hNodup_K1 : (K₁.tets.map zhTetFinset).Nodup := hFC1.2.1
    have hCard4_K1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
    let L_σ := K₁.tets.filter (fun t => decide (σ ⊆ zhTetFinset t))
    have hMult12 := hFC1.2.2.2.2.1 σ hCard3 ⟨t₀, ht₀, hσ_t₀⟩
    have hLen2 : L_σ.length = 2 := by
      rcases hMult12 with hLen1 | hLen2
      · exfalso
        have hBdry : K₁.isBdryFace σ := ⟨hCard3, hLen1⟩
        exact hInt_σ u₀ hu₀_in σ hBdry hu₀_in
      · exact hLen2
    obtain ⟨t₁, t₂, hL_eq⟩ := List.length_eq_two.mp hLen2
    have hMemL : ∀ t, (t ∈ K₁.tets ∧ σ ⊆ zhTetFinset t) ↔ (t = t₁ ∨ t = t₂) := by
      intro t
      have hiff : (t ∈ K₁.tets ∧ σ ⊆ zhTetFinset t) ↔ t ∈ L_σ := by
        simp [L_σ]
      rw [hiff, hL_eq]
      simp
    have ht₁_mem : t₁ ∈ K₁.tets ∧ σ ⊆ zhTetFinset t₁ := (hMemL t₁).mpr (Or.inl rfl)
    have ht₂_mem : t₂ ∈ K₁.tets ∧ σ ⊆ zhTetFinset t₂ := (hMemL t₂).mpr (Or.inr rfl)
    have hTetNe : zhTetFinset t₁ ≠ zhTetFinset t₂ := by
      have hSubL : L_σ.Sublist K₁.tets := List.filter_sublist
      have hNodupL : (L_σ.map zhTetFinset).Nodup :=
        hNodup_K1.sublist (hSubL.map zhTetFinset)
      rw [hL_eq] at hNodupL
      simpa using hNodupL
    have hCardSdiff1 : (zhTetFinset t₁ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset ht₁_mem.2, hCard4_K1 t₁ ht₁_mem.1, hCard3]
    have hCardSdiff2 : (zhTetFinset t₂ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset ht₂_mem.2, hCard4_K1 t₂ ht₂_mem.1, hCard3]
    obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hCardSdiff1
    obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hCardSdiff2
    have hx₁_mem : x₁ ∈ zhTetFinset t₁ \ σ := by rw [hx₁_eq]; simp
    have hx₂_mem : x₂ ∈ zhTetFinset t₂ \ σ := by rw [hx₂_eq]; simp
    have hx₁_not_σ : x₁ ∉ σ := (Finset.mem_sdiff.mp hx₁_mem).2
    have hx₂_not_σ : x₂ ∉ σ := (Finset.mem_sdiff.mp hx₂_mem).2
    have ht₁_set : zhTetFinset t₁ = insert x₁ σ := by
      calc zhTetFinset t₁ = (zhTetFinset t₁ \ σ) ∪ σ :=
            (Finset.sdiff_union_of_subset ht₁_mem.2).symm
        _ = {x₁} ∪ σ := by rw [hx₁_eq]
        _ = insert x₁ σ := by simp
    have ht₂_set : zhTetFinset t₂ = insert x₂ σ := by
      calc zhTetFinset t₂ = (zhTetFinset t₂ \ σ) ∪ σ :=
            (Finset.sdiff_union_of_subset ht₂_mem.2).symm
        _ = {x₂} ∪ σ := by rw [hx₂_eq]
        _ = insert x₂ σ := by simp
    have hx12_ne : x₁ ≠ x₂ := by
      intro hEq
      apply hTetNe
      rw [ht₁_set, ht₂_set, hEq]
    let E_3 : (Fin K₁.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun z => BraidClosure.mkR3 (z u₁) (z u₂) (z x₁ - z x₂)
        map_add' := fun z₁ z₂ => by
          apply hR3Ext
          · simp [BraidClosure.mkR3, Pi.add_apply]
          · simp [BraidClosure.mkR3, Pi.add_apply]
          · simp [BraidClosure.mkR3, Pi.add_apply]; ring
        map_smul' := fun r z => by
          apply hR3Ext
          · simp [BraidClosure.mkR3, Pi.smul_apply, smul_eq_mul]
          · simp [BraidClosure.mkR3, Pi.smul_apply, smul_eq_mul]
          · simp [BraidClosure.mkR3, Pi.smul_apply, smul_eq_mul]; ring }
    
    let V₅ : Finset (Fin K₁.n) := insert x₁ (insert x₂ σ)
    have hx₁_n2 : x₁ ∉ insert x₂ σ := by
      simp only [Finset.mem_insert]
      rintro (hEq | hIn)
      · exact hx12_ne hEq
      · exact hx₁_not_σ hIn
    have hRec : ∀ z ∈ D_σ,
        z u₁ = (E_3 z) 0 ∧
        z u₂ = (E_3 z) 1 ∧
        z x₁ = max ((E_3 z) 2) 0 ∧
        z x₂ = max (- (E_3 z) 2) 0 ∧
        z u₀ = 1 - (E_3 z) 0 - (E_3 z) 1 - max ((E_3 z) 2) 0 - max (- (E_3 z) 2) 0 ∧
        (∀ j : Fin K₁.n, j ∉ V₅ → z j = 0) := by
      rintro z ⟨t, ht, hσ_t, hz_t⟩
      have ht12 : t = t₁ ∨ t = t₂ := (hMemL t).mp ⟨ht, hσ_t⟩
      have hy0 : (E_3 z) 0 = z u₁ := hMkR3_0 _ _ _
      have hy1 : (E_3 z) 1 = z u₂ := hMkR3_1 _ _ _
      have hy2 : (E_3 z) 2 = z x₁ - z x₂ := hMkR3_2 _ _ _
      have hx_cases : z x₁ = max ((E_3 z) 2) 0 ∧ z x₂ = max (- (E_3 z) 2) 0 ∧
          (∀ j : Fin K₁.n, j ∉ V₅ → z j = 0) := by
        rcases ht12 with ht_eq | ht_eq
        · rw [ht_eq] at hz_t
          have hx₂_out : x₂ ∉ zhTetFinset t₁ := by
            rw [ht₁_set, Finset.mem_insert]
            rintro (hEq | hIn)
            · exact hx12_ne hEq.symm
            · exact hx₂_not_σ hIn
          have hzx₂ : z x₂ = 0 := hz_t.2.2 x₂ hx₂_out
          have hzx₁_nn : 0 ≤ z x₁ := hz_t.1 x₁
          have hc_eq : (E_3 z) 2 = z x₁ := by linarith
          refine ⟨?_, ?_, ?_⟩
          · rw [hc_eq, max_eq_left hzx₁_nn]
          · rw [hc_eq, hzx₂, max_eq_right (by linarith)]
          · intro j hj
            apply hz_t.2.2 j
            rw [ht₁_set]
            intro hj_in
            apply hj
            rcases Finset.mem_insert.mp hj_in with hj_eq | hj_σ
            · rw [hj_eq]; exact Finset.mem_insert_self x₁ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj_σ)
        · rw [ht_eq] at hz_t
          have hx₁_out : x₁ ∉ zhTetFinset t₂ := by
            rw [ht₂_set]
            exact hx₁_n2
          have hzx₁ : z x₁ = 0 := hz_t.2.2 x₁ hx₁_out
          have hzx₂_nn : 0 ≤ z x₂ := hz_t.1 x₂
          have hc_eq : (E_3 z) 2 = - z x₂ := by linarith
          refine ⟨?_, ?_, ?_⟩
          · rw [hc_eq, hzx₁, max_eq_right (by linarith)]
          · rw [hc_eq, neg_neg, max_eq_left hzx₂_nn]
          · intro j hj
            apply hz_t.2.2 j
            rw [ht₂_set]
            intro hj_in
            apply hj
            exact Finset.mem_insert_of_mem hj_in
      have hSumV5 : ∑ j ∈ V₅, z j = 1 := by
        have hSub : ∑ j ∈ V₅, z j = ∑ j : Fin K₁.n, z j :=
          Finset.sum_subset (Finset.subset_univ V₅) (fun j _ hj => hx_cases.2.2 j hj)
        rw [hSub, hz_t.2.1]
      rw [Finset.sum_insert hx₁_n2, Finset.sum_insert hx₂_not_σ, hσ_eq,
        Finset.sum_insert (by simp [hu01, hu02]),
        Finset.sum_insert (by simp [hu12]), Finset.sum_singleton] at hSumV5
      refine ⟨hy0.symm, hy1.symm, hx_cases.1, hx_cases.2.1, ?_, hx_cases.2.2⟩
      linarith [hy0, hy1, hx_cases.1, hx_cases.2.1, hSumV5]
    have hInjE3 : Set.InjOn E_3 D_σ := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨h1_u1, h1_u2, h1_x1, h1_x2, h1_u0, h1_out⟩ := hRec z₁ hz₁
      obtain ⟨h2_u1, h2_u2, h2_x1, h2_x2, h2_u0, h2_out⟩ := hRec z₂ hz₂
      funext j
      by_cases hj : j ∈ V₅
      · simp only [V₅, hσ_eq, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · rw [h1_x1, h2_x1, hEq]
        · rw [h1_x2, h2_x2, hEq]
        · rw [h1_u0, h2_u0, hEq]
        · rw [h1_u1, h2_u1, hEq]
        · rw [h1_u2, h2_u2, hEq]
      · rw [h1_out j hj, h2_out j hj]
    let η_3 : ℝ := min lam0 (min lam1 lam2) / 4
    have hη3_pos : 0 < η_3 := by
      have hm : 0 < min lam0 (min lam1 lam2) := lt_min hlam0_pos (lt_min hlam1_pos hlam2_pos)
      dsimp [η_3]; linarith
    refine ⟨E_3, η_3, hη3_pos, hInjE3, ?_⟩
    intro d hd
    have hd0 := abs_le.mp (hd 0)
    have hd1 := abs_le.mp (hd 1)
    have hd2 := hd 2
    have hη_le0 : η_3 ≤ lam0 / 4 := by
      dsimp [η_3]; linarith [min_le_left lam0 (min lam1 lam2)]
    have hη_le1 : η_3 ≤ lam1 / 4 := by
      dsimp [η_3]; linarith [min_le_right lam0 (min lam1 lam2), min_le_left lam1 lam2]
    have hη_le2 : η_3 ≤ lam2 / 4 := by
      dsimp [η_3]; linarith [min_le_right lam0 (min lam1 lam2), min_le_right lam1 lam2]
    let b₁ : ℝ := lam1 + d 0
    let b₂ : ℝ := lam2 + d 1
    let b₀ : ℝ := lam0 - d 0 - d 1 - |d 2|
    have hb₁_nn : 0 ≤ b₁ := by dsimp [b₁]; linarith [hd0.1]
    have hb₂_nn : 0 ≤ b₂ := by dsimp [b₂]; linarith [hd1.1]
    have hb₀_nn : 0 ≤ b₀ := by dsimp [b₀]; linarith [hd0.2, hd1.2, hd2]
    have hSum4 : b₀ + b₁ + b₂ + |d 2| = 1 := by dsimp [b₀, b₁, b₂]; linarith [hlam_sum]
    have hE3_u0 : E_3 (Pi.single u₀ 1) = BraidClosure.mkR3 0 0 0 := by
      have hne_x1 : u₀ ≠ x₁ := fun h => hx₁_not_σ (h ▸ hu₀_in)
      have hne_x2 : u₀ ≠ x₂ := fun h => hx₂_not_σ (h ▸ hu₀_in)
      apply hR3Ext <;>
        simp [E_3, BraidClosure.mkR3, Pi.single_eq_of_ne (Ne.symm hu01),
          Pi.single_eq_of_ne (Ne.symm hu02), Pi.single_eq_of_ne (Ne.symm hne_x1),
          Pi.single_eq_of_ne (Ne.symm hne_x2)]
    have hE3_u1 : E_3 (Pi.single u₁ 1) = BraidClosure.mkR3 1 0 0 := by
      have hne_x1 : u₁ ≠ x₁ := fun h => hx₁_not_σ (h ▸ hu₁_in)
      have hne_x2 : u₁ ≠ x₂ := fun h => hx₂_not_σ (h ▸ hu₁_in)
      apply hR3Ext <;>
        simp [E_3, BraidClosure.mkR3, Pi.single_eq_of_ne (Ne.symm hu12),
          Pi.single_eq_of_ne (Ne.symm hne_x1), Pi.single_eq_of_ne (Ne.symm hne_x2)]
    have hE3_u2 : E_3 (Pi.single u₂ 1) = BraidClosure.mkR3 0 1 0 := by
      have hne_x1 : u₂ ≠ x₁ := fun h => hx₁_not_σ (h ▸ hu₂_in)
      have hne_x2 : u₂ ≠ x₂ := fun h => hx₂_not_σ (h ▸ hu₂_in)
      apply hR3Ext <;>
        simp [E_3, BraidClosure.mkR3, Pi.single_eq_of_ne hu12,
          Pi.single_eq_of_ne (Ne.symm hne_x1), Pi.single_eq_of_ne (Ne.symm hne_x2)]
    have hE3_x1 : E_3 (Pi.single x₁ 1) = BraidClosure.mkR3 0 0 1 := by
      have hne_u1 : u₁ ≠ x₁ := fun h => hx₁_not_σ (h ▸ hu₁_in)
      have hne_u2 : u₂ ≠ x₂ := fun h => hx₂_not_σ (h ▸ hu₂_in)
      have hne_u2_x1 : u₂ ≠ x₁ := fun h => hx₁_not_σ (h ▸ hu₂_in)
      apply hR3Ext <;>
        simp [E_3, BraidClosure.mkR3, Pi.single_eq_of_ne hne_u1,
          Pi.single_eq_of_ne hne_u2_x1, Pi.single_eq_of_ne (Ne.symm hx12_ne)]
    have hE3_x2 : E_3 (Pi.single x₂ 1) = BraidClosure.mkR3 0 0 (-1) := by
      have hne_u1 : u₁ ≠ x₂ := fun h => hx₂_not_σ (h ▸ hu₁_in)
      have hne_u2 : u₂ ≠ x₂ := fun h => hx₂_not_σ (h ▸ hu₂_in)
      apply hR3Ext <;>
        simp [E_3, BraidClosure.mkR3, Pi.single_eq_of_ne hne_u1,
          Pi.single_eq_of_ne hne_u2, Pi.single_eq_of_ne hx12_ne]
    have hE3_pv : E_3 p_v = BraidClosure.mkR3 lam1 lam2 0 := by
      apply hR3Ext <;>
        simp [E_3, BraidClosure.mkR3, lam1, lam2, hp_zero_out x₁ hx₁_not_σ, hp_zero_out x₂ hx₂_not_σ]
    by_cases hd2_nn : 0 ≤ d 2
    · have habs2 : |d 2| = d 2 := abs_of_nonneg hd2_nn
      let z : Fin K₁.n → ℝ :=
        b₀ • Pi.single u₀ (1 : ℝ) + b₁ • Pi.single u₁ (1 : ℝ) +
          b₂ • Pi.single u₂ (1 : ℝ) + (d 2) • Pi.single x₁ (1 : ℝ)
      have hz_mem : z ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
        rw [ht₁_set]
        exact hBary4Mem K₁.n (insert x₁ σ) u₀ u₁ u₂ x₁ b₀ b₁ b₂ (d 2)
          (Finset.mem_insert_of_mem hu₀_in) (Finset.mem_insert_of_mem hu₁_in)
          (Finset.mem_insert_of_mem hu₂_in) (Finset.mem_insert_self x₁ σ)
          hb₀_nn hb₁_nn hb₂_nn hd2_nn (by linarith [hSum4, habs2])
      refine ⟨z, ⟨t₁, ht₁_mem.1, ht₁_mem.2, hz_mem⟩, ?_⟩
      dsimp only [z]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hE3_u0, hE3_u1, hE3_u2, hE3_x1, hE3_pv]
      apply hR3Ext <;> simp [BraidClosure.mkR3, b₁, b₂]
    · have hd2_neg : d 2 < 0 := lt_of_not_ge hd2_nn
      have habs2 : |d 2| = - d 2 := abs_of_neg hd2_neg
      let z : Fin K₁.n → ℝ :=
        b₀ • Pi.single u₀ (1 : ℝ) + b₁ • Pi.single u₁ (1 : ℝ) +
          b₂ • Pi.single u₂ (1 : ℝ) + (- d 2) • Pi.single x₂ (1 : ℝ)
      have hz_mem : z ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) := by
        rw [ht₂_set]
        exact hBary4Mem K₁.n (insert x₂ σ) u₀ u₁ u₂ x₂ b₀ b₁ b₂ (- d 2)
          (Finset.mem_insert_of_mem hu₀_in) (Finset.mem_insert_of_mem hu₁_in)
          (Finset.mem_insert_of_mem hu₂_in) (Finset.mem_insert_self x₂ σ)
          hb₀_nn hb₁_nn hb₂_nn (by linarith) (by linarith [hSum4, habs2])
      refine ⟨z, ⟨t₂, ht₂_mem.1, ht₂_mem.2, hz_mem⟩, ?_⟩
      dsimp only [z]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hE3_u0, hE3_u1, hE3_u2, hE3_x2, hE3_pv]
      apply hR3Ext <;> simp [BraidClosure.mkR3, b₁, b₂]

  
  have hEdgeCycleDecomp : ∀ (K₁ : ZHCombMan3)
      (t₀ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (u₀ u₁ : Fin K₁.n),
      (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
        let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
        E_c.Nonempty →
        (∀ e ∈ E_c, e.card = 2) →
        (∀ u ∈ V_c, ∀ v ∈ V_c,
          Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
        (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
        ∃ cyc : List (Fin N),
          3 ≤ cyc.length ∧
          cyc.Nodup ∧
          (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
          (∀ k : Fin cyc.length,
            ({cyc[k.val]'k.isLt,
              cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin N)) ∈ E_c)) →
      IsFC1CombMan3 K₁ →
      t₀ ∈ K₁.tets →
      u₀ ≠ u₁ →
      ({u₀, u₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₀ →
      (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → u₀ ∉ f_b) →
      ∃ (m : ℕ) (hm : 3 ≤ m) (z : Fin m → Fin K₁.n),
        Function.Injective z ∧
        (∀ k : Fin m, z k ≠ u₀ ∧ z k ≠ u₁) ∧
        {w : Fin K₁.n → ℝ | ∃ t ∈ K₁.tets,
          ({u₀, u₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t ∧
          w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)} =
        {w : Fin K₁.n → ℝ | ∃ k : Fin m,
          let k_next : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          w ∈ zhSimplexCarrier K₁.n ({u₀, u₁, z k, z k_next} : Finset (Fin K₁.n))} := by
    intro K₁ t₀ u₀ u₁ hCycleWalk hFC1 ht₀ hu_ne hu01_t₀ hInt_u₀
    let lkTris := (K₁.tets.filter (fun t => decide (u₀ ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {u₀})
    have hSurf : IsClosedCombSurf2 K₁.n lkTris := ((hFC1.2.2.2.2.2.2 u₀).1 hInt_u₀).1
    obtain ⟨_, hTris_nodup, hTris_card3, _, hSurf_lk⟩ := hSurf
    have hu₀_not_f : ∀ f ∈ lkTris, u₀ ∉ f := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨t, _, rfl⟩
      simp
    have hu₀_t₀ : u₀ ∈ zhTetFinset t₀ := hu01_t₀ (by simp)
    have hu₁_t₀ : u₁ ∈ zhTetFinset t₀ := hu01_t₀ (by simp)
    let f₀ : Finset (Fin K₁.n) := zhTetFinset t₀ \ {u₀}
    have hf₀_mem : f₀ ∈ lkTris :=
      List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true hu₀_t₀⟩, rfl⟩
    have hu₁_f₀ : u₁ ∈ f₀ :=
      Finset.mem_sdiff.mpr ⟨hu₁_t₀, Finset.notMem_singleton.mpr hu_ne.symm⟩
    have hu₁_surf : u₁ ∈ surf2Verts K₁.n lkTris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, ⟨f₀, hf₀_mem, hu₁_f₀⟩⟩
    let lkEdges := (lkTris.filter (fun f => decide (u₁ ∈ f))).map (fun f => f \ {u₁})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    obtain ⟨hConn_lk, hDeg2_lk⟩ := hSurf_lk u₁ hu₁_surf
    have hEdges_nodup : lkEdges.Nodup := by
      refine List.Nodup.map_on ?_ (hTris_nodup.filter _)
      intro f₁ hf₁ f₂ hf₂ hEq
      have hu₁_1 : u₁ ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hu₁_2 : u₁ ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      ext x
      by_cases hx : x = u₁
      · subst hx; simp [hu₁_1, hu₁_2]
      · have hiff : x ∈ f₁ \ {u₁} ↔ x ∈ f₂ \ {u₁} := by rw [hEq]
        simpa [hx] using hiff
    let E_c : Finset (Finset (Fin K₁.n)) := lkEdges.toFinset
    let V_c : Finset (Fin K₁.n) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
    have hVc_eq : V_c = lkVerts := by
      ext v
      simp [V_c, lkVerts, E_c]
    have hEc_ne : E_c.Nonempty := by
      refine ⟨f₀ \ {u₁}, List.mem_toFinset.mpr ?_⟩
      exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_mem, decide_eq_true hu₁_f₀⟩, rfl⟩
    have hEc_props : ∀ e ∈ E_c, e.card = 2 ∧ u₀ ∉ e ∧ u₁ ∉ e := by
      intro e he
      rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨f, hf_filt, rfl⟩
      obtain ⟨hf_mem, hu₁_dec⟩ := List.mem_filter.mp hf_filt
      have hu₁_in_f : u₁ ∈ f := of_decide_eq_true hu₁_dec
      have hcard : (f \ {u₁}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu₁_in_f),
          hTris_card3 f hf_mem, Finset.card_singleton]
      exact ⟨hcard, fun h0 => hu₀_not_f f hf_mem (Finset.sdiff_subset h0), by simp⟩
    have hEc_conn : ∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v := by
      intro u hu v hv
      rw [hVc_eq] at hu hv
      have hRelEq : (fun a b : Fin K₁.n => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) =
          (fun a b : Fin K₁.n => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) := by
        funext a b
        simp [E_c]
      rw [hRelEq]
      exact hConn_lk.2 u hu v hv
    have hEc_deg2 : ∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2 := by
      intro v hv
      rw [hVc_eq] at hv
      have hFiltEq : E_c.filter (fun e => v ∈ e) =
          (lkEdges.filter (fun s => decide (v ∈ s))).toFinset := by
        ext e
        simp [E_c]
      rw [hFiltEq, List.toFinset_card_of_nodup (hEdges_nodup.filter _)]
      exact hDeg2_lk v hv
    obtain ⟨cyc, hm3, hcyc_nodup, hcyc_mem, hcyc_edge⟩ :=
      hCycleWalk K₁.n E_c hEc_ne (fun e he => (hEc_props e he).1) hEc_conn hEc_deg2
    let m : ℕ := cyc.length
    have hm_pos : 0 < m := by omega
    let z : Fin m → Fin K₁.n := fun k => cyc[k.val]'k.isLt
    let k_next : Fin m → Fin m := fun k => ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    have hz_inj : Function.Injective z := by
      intro k₁ k₂ hEq
      exact Fin.ext ((hcyc_nodup.getElem_inj_iff).mp hEq)
    have hz_in_Vc : ∀ k : Fin m, z k ∈ V_c := by
      intro k
      exact (hcyc_mem (z k)).mp (List.getElem_mem _)
    have hz_ne : ∀ k : Fin m, z k ≠ u₀ ∧ z k ≠ u₁ := by
      intro k
      have hk_Vc := hz_in_Vc k
      rcases (Finset.mem_filter.mp hk_Vc).2 with ⟨e, he_Ec, hzk_e⟩
      obtain ⟨_, hu0_ne, hu1_ne⟩ := hEc_props e he_Ec
      exact ⟨fun h => hu0_ne (h ▸ hzk_e), fun h => hu1_ne (h ▸ hzk_e)⟩
    have hVc_card : V_c.card = m := by
      have hVc_toFin : V_c = cyc.toFinset := by
        ext v
        simp only [List.mem_toFinset]
        exact (hcyc_mem v).symm
      rw [hVc_toFin, List.toFinset_card_of_nodup hcyc_nodup]
    
    let e_cyc : Fin m → Finset (Fin K₁.n) := fun k => {z k, z (k_next k)}
    have he_inj : Function.Injective e_cyc := by
      intro k₁ k₂ hEq
      have hmem1 : z k₁ ∈ ({z k₂, z (k_next k₂)} : Finset (Fin K₁.n)) := by
        change z k₁ ∈ e_cyc k₂
        rw [← hEq]; simp [e_cyc]
      have hmem2 : z (k_next k₁) ∈ ({z k₂, z (k_next k₂)} : Finset (Fin K₁.n)) := by
        change z (k_next k₁) ∈ e_cyc k₂
        rw [← hEq]; simp [e_cyc]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h1 | h1
      · exact hz_inj h1
      · have hk1_eq : k₁ = k_next k₂ := hz_inj h1
        exfalso
        rcases hmem2 with h2 | h2
        · have hk2_eq : k_next k₁ = k₂ := hz_inj h2
          have hv1 : k₁.val = (k₂.val + 1) % m := congrArg Fin.val hk1_eq
          have hv2 : (k₁.val + 1) % m = k₂.val := congrArg Fin.val hk2_eq
          have hk1_lt : k₁.val < m := k₁.isLt
          have hk2_lt : k₂.val < m := k₂.isLt
          by_cases hlt1 : k₁.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlt1] at hv2
            by_cases hlt2 : k₂.val + 1 < m
            · rw [Nat.mod_eq_of_lt hlt2] at hv1
              omega
            · have h2m : k₂.val + 1 = m := by omega
              rw [h2m, Nat.mod_self] at hv1
              omega
          · have h1m : k₁.val + 1 = m := by omega
            rw [h1m, Nat.mod_self] at hv2
            have hlt2 : k₂.val + 1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt2] at hv1
            omega
        · have hkn_eq : k_next k₁ = k₁ := (hz_inj h2).trans hk1_eq.symm
          have hv : (k₁.val + 1) % m = k₁.val := congrArg Fin.val hkn_eq
          have hk1_lt : k₁.val < m := k₁.isLt
          by_cases hlt : k₁.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have h1m : k₁.val + 1 = m := by omega
            rw [h1m, Nat.mod_self] at hv; omega
    have hImgSub : Finset.univ.image e_cyc ⊆ E_c := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      exact hcyc_edge k
    have hEc_card : E_c.card = m := by
      have hSum1 : (∑ v ∈ V_c, ∑ e ∈ E_c, if v ∈ e then (1 : ℕ) else 0) = m * 2 := by
        have hEachV : ∀ v ∈ V_c, (∑ e ∈ E_c, if v ∈ e then (1 : ℕ) else 0) = 2 := by
          intro v hv
          rw [← Finset.card_filter, hEc_deg2 v hv]
        rw [Finset.sum_congr rfl hEachV, Finset.sum_const, smul_eq_mul, hVc_card]
      have hSum2 : (∑ v ∈ V_c, ∑ e ∈ E_c, if v ∈ e then (1 : ℕ) else 0) = E_c.card * 2 := by
        rw [Finset.sum_comm]
        have hEachE : ∀ e ∈ E_c, (∑ v ∈ V_c, if v ∈ e then (1 : ℕ) else 0) = 2 := by
          intro e he
          rw [← Finset.card_filter]
          have hFiltE : V_c.filter (fun v => v ∈ e) = e := by
            ext v
            simp only [Finset.mem_filter, V_c, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro hve
            exact ⟨e, he, hve⟩
          rw [hFiltE, (hEc_props e he).1]
        rw [Finset.sum_congr rfl hEachE, Finset.sum_const, smul_eq_mul]
      omega
    have hImgEq : Finset.univ.image e_cyc = E_c := by
      refine Finset.eq_of_subset_of_card_le hImgSub ?_
      rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin, hEc_card]
    refine ⟨m, hm3, z, hz_inj, hz_ne, ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, hu01_t, hw_t⟩
      have hu0_t : u₀ ∈ zhTetFinset t := hu01_t (by simp)
      have hu1_t : u₁ ∈ zhTetFinset t := hu01_t (by simp)
      let f : Finset (Fin K₁.n) := zhTetFinset t \ {u₀}
      have hf_lk : f ∈ lkTris :=
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hu0_t⟩, rfl⟩
      have hu1_f : u₁ ∈ f :=
        Finset.mem_sdiff.mpr ⟨hu1_t, Finset.notMem_singleton.mpr hu_ne.symm⟩
      have he_Ec : f \ {u₁} ∈ E_c :=
        List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_lk, decide_eq_true hu1_f⟩, rfl⟩)
      rw [← hImgEq] at he_Ec
      rcases Finset.mem_image.mp he_Ec with ⟨k, _, hk_eq⟩
      have hSetEq : zhTetFinset t = {u₀, u₁, z k, z (k_next k)} := by
        ext x
        by_cases hx0 : x = u₀
        · subst hx0; simp [hu0_t]
        · by_cases hx1 : x = u₁
          · subst hx1; simp [hu1_t]
          · have hiff : x ∈ (zhTetFinset t \ {u₀}) \ {u₁} ↔ x ∈ e_cyc k := by
              rw [hk_eq]
            simp only [e_cyc, Finset.mem_sdiff, Finset.mem_singleton, hx0, hx1,
              not_false_eq_true, and_true, Finset.mem_insert] at hiff ⊢
            tauto
      rw [hSetEq] at hw_t
      exact ⟨k, hw_t⟩
    · rintro ⟨k, hw_k⟩
      have he_mem : e_cyc k ∈ E_c := hcyc_edge k
      rcases List.mem_map.mp (List.mem_toFinset.mp he_mem) with ⟨f, hf_filt, hf_eq⟩
      obtain ⟨hf_lk, hu1_dec⟩ := List.mem_filter.mp hf_filt
      have hu1_f : u₁ ∈ f := of_decide_eq_true hu1_dec
      rcases List.mem_map.mp hf_lk with ⟨t, ht_filt, ht_eq⟩
      obtain ⟨ht_mem, hu0_dec⟩ := List.mem_filter.mp ht_filt
      have hu0_t : u₀ ∈ zhTetFinset t := of_decide_eq_true hu0_dec
      have hu1_t : u₁ ∈ zhTetFinset t := by
        rw [← ht_eq] at hu1_f
        exact (Finset.mem_sdiff.mp hu1_f).1
      have hu01_sub : ({u₀, u₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hu0_t
        · rw [Finset.mem_singleton.mp hx1]; exact hu1_t
      have hSetEq : zhTetFinset t = {u₀, u₁, z k, z (k_next k)} := by
        ext x
        by_cases hx0 : x = u₀
        · subst hx0; simp [hu0_t]
        · by_cases hx1 : x = u₁
          · subst hx1; simp [hu1_t]
          · have hiff : x ∈ (zhTetFinset t \ {u₀}) \ {u₁} ↔ x ∈ e_cyc k := by
              rw [ht_eq, hf_eq]
            simp only [e_cyc, Finset.mem_sdiff, Finset.mem_singleton, hx0, hx1,
              not_false_eq_true, and_true, Finset.mem_insert] at hiff ⊢
            tauto
      refine ⟨t, ht_mem, hu01_sub, ?_⟩
      rwa [hSetEq]

  
  have hBipyramidFlatten : ∀ (N m : ℕ),
      3 ≤ m →
      ∀ (u₀ u₁ : Fin N) (z : Fin m → Fin N) (p_v : Fin N → ℝ),
        u₀ ≠ u₁ →
        Function.Injective z →
        (∀ k : Fin m, z k ≠ u₀ ∧ z k ≠ u₁) →
        0 < p_v u₀ →
        0 < p_v u₁ →
        p_v u₀ + p_v u₁ = 1 →
        (∀ j : Fin N, j ≠ u₀ → j ≠ u₁ → p_v j = 0) →
        let B : Set (Fin N → ℝ) :=
          {w : Fin N → ℝ | ∃ k : Fin m,
            let k_next : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
            w ∈ zhSimplexCarrier N ({u₀, u₁, z k, z k_next} : Finset (Fin N))}
        ∃ (E_2 : (Fin N → ℝ) →ₗ[ℝ] R3) (η_2 : ℝ),
          0 < η_2 ∧
          Set.InjOn E_2 B ∧
          (∀ x ∈ closedCube3 η_2, E_2 p_v + x ∈ E_2 '' B) := by
    intro N m hm3 u₀ u₁ z p_v hu_ne hz_inj hz_ne hp_u0 hp_u1 hp_sum hp_zero
    dsimp only
    let B : Set (Fin N → ℝ) :=
      {w : Fin N → ℝ | ∃ k : Fin m,
        let k_next : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        w ∈ zhSimplexCarrier N ({u₀, u₁, z k, z k_next} : Finset (Fin N))}
    have hm_pos : 0 < m := by omega
    have hm_r_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_r_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_r_pos
    let α : ℝ := Real.pi / (m : ℝ)
    have hα_pos : 0 < α := div_pos Real.pi_pos hm_r_pos
    have hα_le_pi3 : α ≤ Real.pi / 3 := by
      dsimp [α]
      rw [div_le_div_iff₀ hm_r_pos (by norm_num)]
      nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos α := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    have hsin2_pos : 0 < Real.sin (2 * α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hmα : (m : ℝ) * α = Real.pi := by
      dsimp [α]; exact mul_div_cancel₀ Real.pi hm_r_ne
    have h2mα : 2 * (m : ℝ) * α = 2 * Real.pi := by linarith [hmα]
    let Q : ℝ → R3 := fun t => BraidClosure.mkR3 (Real.cos t) (Real.sin t) 0
    have hQ_add_2pi : ∀ t : ℝ, Q (t + 2 * Real.pi) = Q t := by
      intro t
      apply hR3Ext <;> simp [Q, BraidClosure.mkR3, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hQ_sub_2pi : ∀ t : ℝ, Q (t - 2 * Real.pi) = Q t := by
      intro t
      apply hR3Ext <;> simp [Q, BraidClosure.mkR3, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    have hInnerQ : ∀ t₁ t₂ : ℝ, inner ℝ (Q t₁) (Q t₂) = Real.cos (t₁ - t₂) := by
      intro t₁ t₂
      rw [hInnerR3]
      simp only [Q, hMkR3_0, hMkR3_1, hMkR3_2, mul_zero, add_zero]
      rw [Real.cos_sub]
    let k_next : Fin m → Fin m := fun k => ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    let k_prev : Fin m → Fin m := fun k => ⟨(k.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
    have hk_ne_next : ∀ k : Fin m, k ≠ k_next k := by
      intro k hEq
      have hv : k.val = (k.val + 1) % m := congrArg Fin.val hEq
      have hk_lt : k.val < m := k.isLt
      by_cases hlt : k.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hkm : k.val + 1 = m := by omega
        rw [hkm, Nat.mod_self] at hv; omega
    let P : Fin m → R3 := fun k => Q (2 * (k.val : ℝ) * α)
    let M : Fin m → R3 := fun k => Q ((2 * (k.val : ℝ) + 1) * α)
    have hP_next : ∀ k : Fin m, P (k_next k) = Q (2 * ((k.val : ℝ) + 1) * α) := by
      intro k
      dsimp only [P, k_next]
      have hk_lt : k.val < m := k.isLt
      by_cases hlt : k.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
      · have hkm : k.val + 1 = m := by omega
        have hkm_r : (k.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hkm
        rw [hkm, Nat.mod_self, Nat.cast_zero, hkm_r]
        have hEqAngle : 2 * (m : ℝ) * α = 0 + 2 * Real.pi := by linarith [h2mα]
        rw [hEqAngle, hQ_add_2pi, mul_zero, zero_mul]
    have hM_next : ∀ k : Fin m, M (k_next k) = Q ((2 * (k.val : ℝ) + 3) * α) := by
      intro k
      dsimp only [M, k_next]
      have hk_lt : k.val < m := k.isLt
      by_cases hlt : k.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
        congr 1; ring
      · have hkm : k.val + 1 = m := by omega
        have hkm_r : (k.val : ℝ) = (m : ℝ) - 1 := by
          have h1 : (k.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hkm
          linarith
        rw [hkm, Nat.mod_self, Nat.cast_zero, hkm_r]
        have hEqAngle : (2 * ((m : ℝ) - 1) + 3) * α = (2 * (0 : ℝ) + 1) * α + 2 * Real.pi := by
          linarith [h2mα]
        rw [hEqAngle, hQ_add_2pi]
    have hM_prev : ∀ k : Fin m, M (k_prev k) = Q ((2 * (k.val : ℝ) - 1) * α) := by
      intro k
      dsimp only [M, k_prev]
      have hk_lt : k.val < m := k.isLt
      by_cases hpos : 0 < k.val
      · have hmod : (k.val + m - 1) % m = k.val - 1 := by
          have h1 : k.val + m - 1 = (k.val - 1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.cast_sub hpos, Nat.cast_one]
        congr 1; ring
      · have hk0 : k.val = 0 := by omega
        have hsub : k.val + m - 1 = m - 1 := by omega
        have hmod : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hsub, hmod, hk0, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_zero]
        have hEqAngle : (2 * ((m : ℝ) - 1) + 1) * α = (2 * (0 : ℝ) - 1) * α + 2 * Real.pi := by
          linarith [h2mα]
        rw [hEqAngle, hQ_add_2pi]
    
    have hPM_self : ∀ k : Fin m, inner ℝ (P k) (M k) = Real.cos α := by
      intro k
      dsimp only [P, M]
      rw [hInnerQ]
      have harg : 2 * (k.val : ℝ) * α - (2 * (k.val : ℝ) + 1) * α = -α := by ring
      rw [harg, Real.cos_neg]
    have hPM_next : ∀ k : Fin m, inner ℝ (P (k_next k)) (M k) = Real.cos α := by
      intro k
      rw [hP_next k]
      dsimp only [M]
      rw [hInnerQ]
      have harg : 2 * ((k.val : ℝ) + 1) * α - (2 * (k.val : ℝ) + 1) * α = α := by ring
      rw [harg]
    have hPM_other_lt : ∀ k r : Fin m, r ≠ k → r ≠ k_next k →
        inner ℝ (P r) (M k) < Real.cos α := by
      intro k r hr_ne_k hr_ne_next
      let d : ℕ := (r.val + m - k.val) % m
      have hd_shift : 2 ≤ d ∧ d ≤ m - 1 ∧ P r = Q (2 * ((k.val : ℝ) + (d : ℝ)) * α) := by
        have hk_lt : k.val < m := k.isLt
        have hr_lt : r.val < m := r.isLt
        have hr_val_ne : r.val ≠ k.val := fun h => hr_ne_k (Fin.ext h)
        have hr_val_ne_next : r.val ≠ (k.val + 1) % m := fun h => hr_ne_next (Fin.ext h)
        by_cases hkr : k.val ≤ r.val
        · have hd_eq : d = r.val - k.val := by
            dsimp [d]
            have h1 : r.val + m - k.val = (r.val - k.val) + m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hd_ne1 : d ≠ 1 := by
            intro hd1
            have hr1 : r.val = k.val + 1 := by omega
            have hlt1 : k.val + 1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt1] at hr_val_ne_next
            exact hr_val_ne_next hr1
          have hd_ge2 : 2 ≤ d := by omega
          have hd_le : d ≤ m - 1 := by omega
          have hkd : k.val + d = r.val := by omega
          have hkd_r : (k.val : ℝ) + (d : ℝ) = (r.val : ℝ) := by exact_mod_cast hkd
          refine ⟨hd_ge2, hd_le, ?_⟩
          dsimp [P]
          rw [hkd_r]
        · have hd_eq : d = r.val + m - k.val := by
            dsimp [d]
            exact Nat.mod_eq_of_lt (by omega)
          have hd_ne1 : d ≠ 1 := by
            intro hd1
            have hkm : k.val + 1 = m := by omega
            have hr0 : r.val = 0 := by omega
            rw [hkm, Nat.mod_self] at hr_val_ne_next
            exact hr_val_ne_next hr0
          have hd_ge2 : 2 ≤ d := by omega
          have hd_le : d ≤ m - 1 := by omega
          have hkd : k.val + d = r.val + m := by omega
          have hkd_r : (k.val : ℝ) + (d : ℝ) = (r.val : ℝ) + (m : ℝ) := by exact_mod_cast hkd
          refine ⟨hd_ge2, hd_le, ?_⟩
          dsimp [P]
          rw [hkd_r]
          have hEqAngle : 2 * ((r.val : ℝ) + (m : ℝ)) * α = 2 * (r.val : ℝ) * α + 2 * Real.pi := by
            linarith [h2mα]
          rw [hEqAngle, hQ_add_2pi]
      obtain ⟨hd_ge2, hd_le, hPr_eq⟩ := hd_shift
      rw [hPr_eq]
      dsimp only [M]
      rw [hInnerQ]
      let θ : ℝ := (2 * (d : ℝ) - 1) * α
      have harg : 2 * ((k.val : ℝ) + (d : ℝ)) * α - (2 * (k.val : ℝ) + 1) * α = θ := by
        dsimp [θ]; ring
      rw [harg]
      have hd_r_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      have hd_r_le : (d : ℝ) ≤ (m : ℝ) - 1 := by
        have h1 : d + 1 ≤ m := by omega
        have h2 : (d : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
        linarith
      have hθ_lo : 3 * α ≤ θ := by dsimp [θ]; nlinarith
      have hθ_hi : θ ≤ 2 * Real.pi - 3 * α := by
        dsimp [θ]
        nlinarith [h2mα]
      have hα_mem : α ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_of_lt hα_pos, by linarith [Real.pi_pos]⟩
      by_cases hθ_pi : θ ≤ Real.pi
      · exact Real.strictAntiOn_cos hα_mem ⟨by linarith, hθ_pi⟩ (by linarith)
      · rw [← Real.cos_two_pi_sub θ]
        exact Real.strictAntiOn_cos hα_mem ⟨by linarith, by linarith⟩ (by linarith)
    have hPM_le : ∀ k r : Fin m, inner ℝ (P r) (M k) ≤ Real.cos α := by
      intro k r
      by_cases hrk : r = k
      · rw [hrk, hPM_self k]
      · by_cases hrn : r = k_next k
        · rw [hrn, hPM_next k]
        · exact le_of_lt (hPM_other_lt k r hrk hrn)
    
    let V_bot : R3 := BraidClosure.mkR3 0 0 (-1)
    let V_top : R3 := BraidClosure.mkR3 0 0 1
    let E_2 : (Fin N → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => w u₀ • V_bot + w u₁ • V_top + ∑ r : Fin m, w (z r) • P r
        map_add' := fun w₁ w₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        map_smul' := fun c w => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
            Finset.smul_sum, smul_add] }
    have hE2_coord0 : ∀ w : Fin N → ℝ, (E_2 w) 0 = ∑ r : Fin m, w (z r) * (P r) 0 := by
      intro w
      change (w u₀ • V_bot + w u₁ • V_top + ∑ r ∈ Finset.univ, w (z r) • P r) 0 = _
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        hR3SumCoord Finset.univ (fun r => w (z r)) P 0]
      simp [V_bot, V_top, BraidClosure.mkR3]
    have hE2_coord1 : ∀ w : Fin N → ℝ, (E_2 w) 1 = ∑ r : Fin m, w (z r) * (P r) 1 := by
      intro w
      change (w u₀ • V_bot + w u₁ • V_top + ∑ r ∈ Finset.univ, w (z r) • P r) 1 = _
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        hR3SumCoord Finset.univ (fun r => w (z r)) P 1]
      simp [V_bot, V_top, BraidClosure.mkR3]
    have hE2_coord2 : ∀ w : Fin N → ℝ, (E_2 w) 2 = w u₁ - w u₀ := by
      intro w
      change (w u₀ • V_bot + w u₁ • V_top + ∑ r ∈ Finset.univ, w (z r) • P r) 2 = _
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        hR3SumCoord Finset.univ (fun r => w (z r)) P 2]
      have hP2_zero : ∑ r : Fin m, w (z r) * (P r) 2 = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [P, Q, BraidClosure.mkR3]
      rw [hP2_zero]
      simp [V_bot, V_top, BraidClosure.mkR3]
      ring
    have hE2_dotM : ∀ (w : Fin N → ℝ) (k : Fin m),
        inner ℝ (E_2 w) (M k) = ∑ r : Fin m, w (z r) * inner ℝ (P r) (M k) := by
      intro w k
      rw [hInnerR3, hE2_coord0, hE2_coord1]
      have hMk2 : (M k) 2 = 0 := by simp [M, Q, BraidClosure.mkR3]
      rw [hMk2, mul_zero, add_zero, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hInnerR3 (P r) (M k), hMk2]
      ring
    
    have hSimpBProps : ∀ (w : Fin N → ℝ) (k : Fin m),
        w ∈ zhSimplexCarrier N ({u₀, u₁, z k, z (k_next k)} : Finset (Fin N)) →
        (∀ r : Fin m, r ≠ k → r ≠ k_next k → w (z r) = 0) ∧
        ∑ r : Fin m, w (z r) = w (z k) + w (z (k_next k)) ∧
        inner ℝ (E_2 w) (M k) = (∑ r : Fin m, w (z r)) * Real.cos α ∧
        w u₀ + w u₁ + ∑ r : Fin m, w (z r) = 1 ∧
        (∀ v : Fin N, v ≠ u₀ → v ≠ u₁ → (∀ r : Fin m, v ≠ z r) → w v = 0) := by
      intro w k hw
      have hOutZ : ∀ r : Fin m, r ≠ k → r ≠ k_next k → w (z r) = 0 := by
        intro r hrk hrn
        apply hw.2.2 (z r)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h0 | h1 | hk0 | hk1)
        · exact (hz_ne r).1 h0
        · exact (hz_ne r).2 h1
        · exact hrk (hz_inj hk0)
        · exact hrn (hz_inj hk1)
      have hSumZ : ∑ r : Fin m, w (z r) = w (z k) + w (z (k_next k)) := by
        have hSub : ∑ r ∈ ({k, k_next k} : Finset (Fin m)), w (z r) = ∑ r : Fin m, w (z r) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          exact hOutZ r hr.1 hr.2
        rw [← hSub, Finset.sum_pair (hk_ne_next k)]
      have hDotM : inner ℝ (E_2 w) (M k) = (∑ r : Fin m, w (z r)) * Real.cos α := by
        rw [hE2_dotM]
        have hSub : ∑ r ∈ ({k, k_next k} : Finset (Fin m)), w (z r) * inner ℝ (P r) (M k) =
            ∑ r : Fin m, w (z r) * inner ℝ (P r) (M k) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [hOutZ r hr.1 hr.2, zero_mul]
        rw [← hSub, Finset.sum_pair (hk_ne_next k), hPM_self k, hPM_next k, hSumZ]
        ring
      have hOutAll : ∀ v : Fin N, v ≠ u₀ → v ≠ u₁ → (∀ r : Fin m, v ≠ z r) → w v = 0 := by
        intro v hv0 hv1 hvz
        apply hw.2.2 v
        simp [hv0, hv1, hvz k, hvz (k_next k)]
      have hSumAll : w u₀ + w u₁ + ∑ r : Fin m, w (z r) = 1 := by
        let S₄ : Finset (Fin N) := {u₀, u₁, z k, z (k_next k)}
        have hSub4 : ∑ v ∈ S₄, w v = ∑ v : Fin N, w v :=
          Finset.sum_subset (Finset.subset_univ S₄) (fun v _ hv => hw.2.2 v hv)
        rw [hw.2.1] at hSub4
        have hzk_ne_zkn : z k ≠ z (k_next k) := fun h => hk_ne_next k (hz_inj h)
        have hu0_nS : u₀ ∉ ({u₁, z k, z (k_next k)} : Finset (Fin N)) := by
          simp [hu_ne, (hz_ne k).1.symm, (hz_ne (k_next k)).1.symm]
        have hu1_nS : u₁ ∉ ({z k, z (k_next k)} : Finset (Fin N)) := by
          simp [(hz_ne k).2.symm, (hz_ne (k_next k)).2.symm]
        dsimp [S₄] at hSub4
        rw [Finset.sum_insert hu0_nS, Finset.sum_insert hu1_nS,
          Finset.sum_pair hzk_ne_zkn] at hSub4
        linarith [hSumZ, hSub4]
      exact ⟨hOutZ, hSumZ, hDotM, hSumAll, hOutAll⟩
    
    have hInjE2 : Set.InjOn E_2 B := by
      rintro w ⟨k, hwk⟩ w' ⟨j, hw'j⟩ hEq
      obtain ⟨hw_outZ, hw_sumZ, hw_dotM, hw_sumAll, hw_outAll⟩ := hSimpBProps w k hwk
      obtain ⟨_, _, hw'_dotMj, hw'_sumAll, hw'_outAll⟩ := hSimpBProps w' j hw'j
      let S : ℝ := ∑ r : Fin m, w (z r)
      let S' : ℝ := ∑ r : Fin m, w' (z r)
      have hLe1 : S * Real.cos α ≤ S' * Real.cos α := by
        calc S * Real.cos α = inner ℝ (E_2 w) (M k) := hw_dotM.symm
          _ = inner ℝ (E_2 w') (M k) := by rw [hEq]
          _ = ∑ r : Fin m, w' (z r) * inner ℝ (P r) (M k) := hE2_dotM w' k
          _ ≤ ∑ r : Fin m, w' (z r) * Real.cos α :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hPM_le k r) (hw'j.1 (z r))
          _ = S' * Real.cos α := by rw [← Finset.sum_mul]
      have hLe2 : S' * Real.cos α ≤ S * Real.cos α := by
        calc S' * Real.cos α = inner ℝ (E_2 w') (M j) := hw'_dotMj.symm
          _ = inner ℝ (E_2 w) (M j) := by rw [← hEq]
          _ = ∑ r : Fin m, w (z r) * inner ℝ (P r) (M j) := hE2_dotM w j
          _ ≤ ∑ r : Fin m, w (z r) * Real.cos α :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hPM_le j r) (hwk.1 (z r))
          _ = S * Real.cos α := by rw [← Finset.sum_mul]
      have hS_eq : S = S' := by nlinarith
      have hDiffZero : ∑ r : Fin m, w' (z r) * (Real.cos α - inner ℝ (P r) (M k)) = 0 := by
        have hSplit : ∑ r : Fin m, w' (z r) * (Real.cos α - inner ℝ (P r) (M k)) =
            (∑ r : Fin m, w' (z r)) * Real.cos α -
              ∑ r : Fin m, w' (z r) * inner ℝ (P r) (M k) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
        rw [hSplit, ← hE2_dotM w' k, ← hEq, hw_dotM]
        dsimp [S, S'] at hS_eq
        linarith
      have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
        mul_nonneg (hw'j.1 (z r)) (sub_nonneg.mpr (hPM_le k r)))).mp hDiffZero
      have hw'_outZ : ∀ r : Fin m, r ≠ k → r ≠ k_next k → w' (z r) = 0 := by
        intro r hrk hrn
        have h0 := hTermZero r (Finset.mem_univ r)
        have hgap : 0 < Real.cos α - inner ℝ (P r) (M k) :=
          sub_pos.mpr (hPM_other_lt k r hrk hrn)
        nlinarith
      have hw'_sumZ : S' = w' (z k) + w' (z (k_next k)) := by
        dsimp [S']
        have hSub : ∑ r ∈ ({k, k_next k} : Finset (Fin m)), w' (z r) = ∑ r : Fin m, w' (z r) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          exact hw'_outZ r hr.1 hr.2
        rw [← hSub, Finset.sum_pair (hk_ne_next k)]
      
      let θ_k : ℝ := 2 * (k.val : ℝ) * α
      have hPk0 : (P k) 0 = Real.cos θ_k := hMkR3_0 _ _ _
      have hPk1 : (P k) 1 = Real.sin θ_k := hMkR3_1 _ _ _
      have hPkn0 : (P (k_next k)) 0 = Real.cos (θ_k + 2 * α) := by
        rw [hP_next k]
        have harg : 2 * ((k.val : ℝ) + 1) * α = θ_k + 2 * α := by dsimp [θ_k]; ring
        rw [harg]
        exact hMkR3_0 _ _ _
      have hPkn1 : (P (k_next k)) 1 = Real.sin (θ_k + 2 * α) := by
        rw [hP_next k]
        have harg : 2 * ((k.val : ℝ) + 1) * α = θ_k + 2 * α := by dsimp [θ_k]; ring
        rw [harg]
        exact hMkR3_1 _ _ _
      have hCoordSum2 : ∀ (u : Fin N → ℝ),
          (∀ r : Fin m, r ≠ k → r ≠ k_next k → u (z r) = 0) →
          (E_2 u) 0 = u (z k) * Real.cos θ_k + u (z (k_next k)) * Real.cos (θ_k + 2 * α) ∧
          (E_2 u) 1 = u (z k) * Real.sin θ_k + u (z (k_next k)) * Real.sin (θ_k + 2 * α) := by
        intro u hu_out
        have hSub0 : ∑ r ∈ ({k, k_next k} : Finset (Fin m)), u (z r) * (P r) 0 =
            ∑ r : Fin m, u (z r) * (P r) 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [hu_out r hr.1 hr.2, zero_mul]
        have hSub1 : ∑ r ∈ ({k, k_next k} : Finset (Fin m)), u (z r) * (P r) 1 =
            ∑ r : Fin m, u (z r) * (P r) 1 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [hu_out r hr.1 hr.2, zero_mul]
        refine ⟨?_, ?_⟩
        · rw [hE2_coord0, ← hSub0, Finset.sum_pair (hk_ne_next k), hPk0, hPkn0]
        · rw [hE2_coord1, ← hSub1, Finset.sum_pair (hk_ne_next k), hPk1, hPkn1]
      obtain ⟨hw0_eq, hw1_eq⟩ := hCoordSum2 w hw_outZ
      obtain ⟨hw'0_eq, hw'1_eq⟩ := hCoordSum2 w' hw'_outZ
      have hEq0 : (E_2 w) 0 = (E_2 w') 0 := congrArg (fun v : R3 => v 0) hEq
      have hEq1 : (E_2 w) 1 = (E_2 w') 1 := congrArg (fun v : R3 => v 1) hEq
      have hEq2 : (E_2 w) 2 = (E_2 w') 2 := congrArg (fun v : R3 => v 2) hEq
      rw [hw0_eq, hw'0_eq] at hEq0
      rw [hw1_eq, hw'1_eq] at hEq1
      have hSinDet : Real.sin (2 * α) =
          Real.sin (θ_k + 2 * α) * Real.cos θ_k - Real.cos (θ_k + 2 * α) * Real.sin θ_k := by
        calc Real.sin (2 * α) = Real.sin ((θ_k + 2 * α) - θ_k) := by congr 1; ring
          _ = Real.sin (θ_k + 2 * α) * Real.cos θ_k - Real.cos (θ_k + 2 * α) * Real.sin θ_k :=
              Real.sin_sub _ _
      have hd0_mul : (w (z k) - w' (z k)) * Real.sin (2 * α) = 0 := by
        rw [hSinDet]
        have hLin0 : (w (z k) - w' (z k)) * Real.cos θ_k +
            (w (z (k_next k)) - w' (z (k_next k))) * Real.cos (θ_k + 2 * α) = 0 := by
          linarith [hEq0]
        have hLin1 : (w (z k) - w' (z k)) * Real.sin θ_k +
            (w (z (k_next k)) - w' (z (k_next k))) * Real.sin (θ_k + 2 * α) = 0 := by
          linarith [hEq1]
        calc (w (z k) - w' (z k)) *
              (Real.sin (θ_k + 2 * α) * Real.cos θ_k - Real.cos (θ_k + 2 * α) * Real.sin θ_k)
            = ((w (z k) - w' (z k)) * Real.cos θ_k +
                (w (z (k_next k)) - w' (z (k_next k))) * Real.cos (θ_k + 2 * α)) *
                  Real.sin (θ_k + 2 * α) -
              ((w (z k) - w' (z k)) * Real.sin θ_k +
                (w (z (k_next k)) - w' (z (k_next k))) * Real.sin (θ_k + 2 * α)) *
                  Real.cos (θ_k + 2 * α) := by ring
          _ = 0 := by rw [hLin0, hLin1]; ring
      have hzk_eq : w (z k) = w' (z k) := by nlinarith [hsin2_pos]
      have hzkn_eq : w (z (k_next k)) = w' (z (k_next k)) := by
        dsimp [S] at hw_sumZ hS_eq
        linarith [hw_sumZ, hw'_sumZ, hS_eq, hzk_eq]
      have hz_all_eq : ∀ r : Fin m, w (z r) = w' (z r) := by
        intro r
        by_cases hrk : r = k
        · rw [hrk, hzk_eq]
        · by_cases hrn : r = k_next k
          · rw [hrn, hzkn_eq]
          · rw [hw_outZ r hrk hrn, hw'_outZ r hrk hrn]
      rw [hE2_coord2, hE2_coord2] at hEq2
      have hSumU : w u₀ + w u₁ = w' u₀ + w' u₁ := by
        dsimp [S, S'] at hS_eq
        linarith [hw_sumAll, hw'_sumAll, hS_eq]
      have hu0_eq : w u₀ = w' u₀ := by linarith [hEq2, hSumU]
      have hu1_eq : w u₁ = w' u₁ := by linarith [hEq2, hSumU]
      funext v
      by_cases hv0 : v = u₀
      · rw [hv0, hu0_eq]
      · by_cases hv1 : v = u₁
        · rw [hv1, hu1_eq]
        · by_cases hvz : ∃ r : Fin m, v = z r
          · rcases hvz with ⟨r, rfl⟩
            exact hz_all_eq r
          · simp only [not_exists] at hvz
            rw [hw_outAll v hv0 hv1 hvz, hw'_outAll v hv0 hv1 hvz]
    
    let lam0 : ℝ := p_v u₀
    let lam1 : ℝ := p_v u₁
    let η_2 : ℝ := min lam0 lam1 * Real.cos α / 4
    have hη2_pos : 0 < η_2 := by
      have hm_min : 0 < min lam0 lam1 := lt_min hp_u0 hp_u1
      exact div_pos (mul_pos hm_min hcos_pos) (by norm_num)
    have hE2_pv : E_2 p_v = BraidClosure.mkR3 0 0 (lam1 - lam0) := by
      have hp_z_zero : ∀ r : Fin m, p_v (z r) = 0 :=
        fun r => hp_zero (z r) (hz_ne r).1 (hz_ne r).2
      apply hR3Ext
      · rw [hE2_coord0, hMkR3_0]
        exact Finset.sum_eq_zero fun r _ => by rw [hp_z_zero r, zero_mul]
      · rw [hE2_coord1, hMkR3_1]
        exact Finset.sum_eq_zero fun r _ => by rw [hp_z_zero r, zero_mul]
      · rw [hE2_coord2, hMkR3_2]
    have hE2_u0 : E_2 (Pi.single u₀ 1) = V_bot := by
      let e0 : Fin N → ℝ := Pi.single u₀ 1
      change e0 u₀ • V_bot + e0 u₁ • V_top + ∑ r : Fin m, e0 (z r) • P r = V_bot
      have hSum0 : ∑ r : Fin m, e0 (z r) • P r = 0 :=
        Finset.sum_eq_zero fun r _ => by
          dsimp [e0]; rw [Pi.single_eq_of_ne (hz_ne r).1, zero_smul]
      rw [hSum0]
      dsimp [e0]
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hu_ne.symm, one_smul, zero_smul,
        add_zero, add_zero]
    have hE2_u1 : E_2 (Pi.single u₁ 1) = V_top := by
      let e1 : Fin N → ℝ := Pi.single u₁ 1
      change e1 u₀ • V_bot + e1 u₁ • V_top + ∑ r : Fin m, e1 (z r) • P r = V_top
      have hSum0 : ∑ r : Fin m, e1 (z r) • P r = 0 :=
        Finset.sum_eq_zero fun r _ => by
          dsimp [e1]; rw [Pi.single_eq_of_ne (hz_ne r).2, zero_smul]
      rw [hSum0]
      dsimp [e1]
      rw [Pi.single_eq_of_ne hu_ne, Pi.single_eq_same, zero_smul, one_smul,
        zero_add, add_zero]
    have hE2_zr : ∀ r₀ : Fin m, E_2 (Pi.single (z r₀) 1) = P r₀ := by
      intro r₀
      let ez : Fin N → ℝ := Pi.single (z r₀) 1
      change ez u₀ • V_bot + ez u₁ • V_top + ∑ r : Fin m, ez (z r) • P r = P r₀
      have hSumR : ∑ r : Fin m, ez (z r) • P r = P r₀ := by
        rw [Finset.sum_eq_single r₀]
        · dsimp [ez]; simp
        · intro r _ hr_ne
          have hzr_ne : z r ≠ z r₀ := fun h => hr_ne (hz_inj h)
          dsimp [ez]; rw [Pi.single_eq_of_ne hzr_ne, zero_smul]
        · intro habs; exact False.elim (habs (Finset.mem_univ r₀))
      rw [hSumR]
      dsimp [ez]
      rw [Pi.single_eq_of_ne (hz_ne r₀).1.symm, Pi.single_eq_of_ne (hz_ne r₀).2.symm,
        zero_smul, zero_smul, add_zero, zero_add]
    refine ⟨E_2, η_2, hη2_pos, hInjE2, ?_⟩
    intro x hx
    let x_xy : R3 := BraidClosure.mkR3 (x 0) (x 1) 0
    have hUnivNe : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk_max⟩ :=
      Finset.exists_max_image Finset.univ (fun r : Fin m => inner ℝ x_xy (M r)) hUnivNe
    let θ_k : ℝ := 2 * (k.val : ℝ) * α
    let b_k : ℝ :=
      (x 0 * Real.sin (θ_k + 2 * α) - x 1 * Real.cos (θ_k + 2 * α)) / Real.sin (2 * α)
    let b_next : ℝ :=
      (- x 0 * Real.sin θ_k + x 1 * Real.cos θ_k) / Real.sin (2 * α)
    have hsin2_ne : Real.sin (2 * α) ≠ 0 := ne_of_gt hsin2_pos
    have hSinDet : Real.sin (2 * α) =
        Real.sin (θ_k + 2 * α) * Real.cos θ_k - Real.cos (θ_k + 2 * α) * Real.sin θ_k := by
      calc Real.sin (2 * α) = Real.sin ((θ_k + 2 * α) - θ_k) := by congr 1; ring
        _ = Real.sin (θ_k + 2 * α) * Real.cos θ_k - Real.cos (θ_k + 2 * α) * Real.sin θ_k :=
            Real.sin_sub _ _
    have hPk_eq : P k = Q θ_k := rfl
    have hPkn_eq : P (k_next k) = Q (θ_k + 2 * α) := by
      rw [hP_next k]
      congr 1; dsimp [θ_k]; ring
    have hRecXY : b_k • P k + b_next • P (k_next k) = x_xy := by
      rw [hPk_eq, hPkn_eq]
      apply hR3Ext
      · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        simp only [Q, hMkR3_0, smul_eq_mul, x_xy]
        dsimp [b_k, b_next]
        field_simp [hsin2_ne]
        rw [hSinDet]
        ring
      · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        simp only [Q, hMkR3_1, smul_eq_mul, x_xy]
        dsimp [b_k, b_next]
        field_simp [hsin2_ne]
        rw [hSinDet]
        ring
      · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        simp [Q, x_xy, BraidClosure.mkR3]
    
    have hDiffNext_nn : 0 ≤ inner ℝ x_xy (M k) - inner ℝ x_xy (M (k_next k)) :=
      sub_nonneg.mpr (hk_max (k_next k) (Finset.mem_univ _))
    have hDiffPrev_nn : 0 ≤ inner ℝ x_xy (M k) - inner ℝ x_xy (M (k_prev k)) :=
      sub_nonneg.mpr (hk_max (k_prev k) (Finset.mem_univ _))
    have hMk_eq : M k = Q (θ_k + α) := by
      dsimp [M, θ_k]; congr 1; ring
    have hMkn_eq : M (k_next k) = Q (θ_k + 3 * α) := by
      rw [hM_next k]; congr 1; dsimp [θ_k]; ring
    have hMkp_eq : M (k_prev k) = Q (θ_k - α) := by
      rw [hM_prev k]; congr 1; dsimp [θ_k]; ring
    have hDiffNext_id :
        inner ℝ x_xy (M k) - inner ℝ x_xy (M (k_next k)) =
          (2 * Real.sin α * Real.sin (2 * α)) * b_k := by
      let φ_k : ℝ := θ_k + 2 * α
      have h1 : M k = Q (φ_k - α) := by
        rw [hMk_eq]; congr 1; dsimp [φ_k]; ring
      have h2 : M (k_next k) = Q (φ_k + α) := by
        rw [hMkn_eq]; congr 1; dsimp [φ_k]; ring
      rw [h1, h2, hInnerR3, hInnerR3]
      simp only [x_xy, Q, hMkR3_0, hMkR3_1, hMkR3_2, zero_mul, add_zero]
      rw [Real.cos_sub φ_k α, Real.cos_add φ_k α, Real.sin_sub φ_k α, Real.sin_add φ_k α]
      have hb_eq : b_k = (x 0 * Real.sin φ_k - x 1 * Real.cos φ_k) / Real.sin (2 * α) := rfl
      rw [hb_eq]
      field_simp [hsin2_ne]
      ring
    have hDiffPrev_id :
        inner ℝ x_xy (M k) - inner ℝ x_xy (M (k_prev k)) =
          (2 * Real.sin α * Real.sin (2 * α)) * b_next := by
      rw [hMk_eq, hMkp_eq, hInnerR3, hInnerR3]
      simp only [x_xy, Q, hMkR3_0, hMkR3_1, hMkR3_2, zero_mul, add_zero]
      rw [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
      dsimp [b_next]
      field_simp [hsin2_ne]
      ring
    have hProdSin_pos : 0 < 2 * Real.sin α * Real.sin (2 * α) :=
      mul_pos (mul_pos (by norm_num) hsin_pos) hsin2_pos
    have hbk_nn : 0 ≤ b_k := by nlinarith [hDiffNext_nn, hDiffNext_id, hProdSin_pos]
    have hbnext_nn : 0 ≤ b_next := by nlinarith [hDiffPrev_nn, hDiffPrev_id, hProdSin_pos]
    
    let S : ℝ := b_k + b_next
    have hScos_eq : S * Real.cos α = inner ℝ x_xy (M k) := by
      rw [← hRecXY, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial, hPM_self k, hPM_next k]
      dsimp [S]; ring
    have hDotMk_le : inner ℝ x_xy (M k) ≤ 2 * η_2 := by
      rw [hMk_eq, hInnerR3]
      simp only [x_xy, Q, hMkR3_0, hMkR3_1, hMkR3_2, zero_mul, add_zero]
      have h1 : x 0 * Real.cos (θ_k + α) + x 1 * Real.sin (θ_k + α) ≤
          |x 0 * Real.cos (θ_k + α) + x 1 * Real.sin (θ_k + α)| := le_abs_self _
      have h2 : |x 0 * Real.cos (θ_k + α) + x 1 * Real.sin (θ_k + α)| ≤
          |x 0 * Real.cos (θ_k + α)| + |x 1 * Real.sin (θ_k + α)| := abs_add_le _ _
      have h3 : |x 0 * Real.cos (θ_k + α)| ≤ |x 0| := by
        rw [abs_mul]
        calc |x 0| * |Real.cos (θ_k + α)| ≤ |x 0| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |x 0| := mul_one _
      have h4 : |x 1 * Real.sin (θ_k + α)| ≤ |x 1| := by
        rw [abs_mul]
        calc |x 1| * |Real.sin (θ_k + α)| ≤ |x 1| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |x 1| := mul_one _
      linarith [hx 0, hx 1]
    have hS_le : S ≤ min lam0 lam1 / 2 := by
      have hScos_le : S * Real.cos α ≤ (min lam0 lam1 / 2) * Real.cos α := by
        rw [hScos_eq]
        have hEqEta : 2 * η_2 = (min lam0 lam1 / 2) * Real.cos α := by dsimp [η_2]; ring
        linarith [hDotMk_le, hEqEta]
      nlinarith [hcos_pos, hScos_le]
    have hx2_abs_le : |x 2| ≤ min lam0 lam1 / 4 := by
      have hmin_nn : 0 ≤ min lam0 lam1 := le_of_lt (lt_min hp_u0 hp_u1)
      have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
      have hη_le : η_2 ≤ min lam0 lam1 / 4 := by
        dsimp [η_2]; nlinarith
      exact le_trans (hx 2) hη_le
    obtain ⟨hx2_lo, hx2_hi⟩ := abs_le.mp hx2_abs_le
    let c₀ : ℝ := lam0 - (x 2 + S) / 2
    let c₁ : ℝ := lam1 + (x 2 - S) / 2
    have hc₀_nn : 0 ≤ c₀ := by
      dsimp [c₀]; linarith [min_le_left lam0 lam1, hS_le, hx2_hi]
    have hc₁_nn : 0 ≤ c₁ := by
      dsimp [c₁]; linarith [min_le_right lam0 lam1, hS_le, hx2_lo]
    have hSumW : c₀ + c₁ + b_k + b_next = 1 := by
      dsimp [c₀, c₁, S, lam0, lam1]; linarith [hp_sum]
    let w : Fin N → ℝ :=
      c₀ • Pi.single u₀ (1 : ℝ) + c₁ • Pi.single u₁ (1 : ℝ) +
        b_k • Pi.single (z k) (1 : ℝ) + b_next • Pi.single (z (k_next k)) (1 : ℝ)
    have hw_mem : w ∈ zhSimplexCarrier N ({u₀, u₁, z k, z (k_next k)} : Finset (Fin N)) :=
      hBary4Mem N ({u₀, u₁, z k, z (k_next k)} : Finset (Fin N))
        u₀ u₁ (z k) (z (k_next k)) c₀ c₁ b_k b_next
        (by simp) (by simp) (by simp) (by simp)
        hc₀_nn hc₁_nn hbk_nn hbnext_nn hSumW
    refine ⟨w, ⟨k, hw_mem⟩, ?_⟩
    dsimp only [w]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hE2_u0, hE2_u1, hE2_zr k, hE2_zr (k_next k),
      add_assoc (c₀ • V_bot + c₁ • V_top), hRecXY, hE2_pv]
    apply hR3Ext
    · simp [V_bot, V_top, x_xy, BraidClosure.mkR3]
    · simp [V_bot, V_top, x_xy, BraidClosure.mkR3]
    · simp [V_bot, V_top, x_xy, BraidClosure.mkR3, c₀, c₁]; ring

  
  intro K₁ K' ι_ref hCycleWalk hFC1 hInj_ref hImg_ref hParentTet v' hv' p_v σ hCard23 hInt_σ
  have hσ_iff : ∀ j : Fin K₁.n, j ∈ σ ↔ 0 < p_v j := by
    intro j
    simp [σ]
  obtain ⟨⟨t₀, ht₀, hσ_t₀, hp_t₀⟩, hLift⟩ :=
    hLiftBridge K₁ K' ι_ref hInj_ref hImg_ref hParentTet v' σ hv' hσ_iff
  rcases hCard23 with hCard2 | hCard3
  · obtain ⟨u₀, u₁, hu_ne, hσ_eq⟩ := Finset.card_eq_two.mp hCard2
    have hu₀_in : u₀ ∈ σ := by rw [hσ_eq]; simp
    have hu₁_in : u₁ ∈ σ := by rw [hσ_eq]; simp
    have hp_u0 : 0 < p_v u₀ := (hσ_iff u₀).mp hu₀_in
    have hp_u1 : 0 < p_v u₁ := (hσ_iff u₁).mp hu₁_in
    have hp_zero : ∀ j : Fin K₁.n, j ≠ u₀ → j ≠ u₁ → p_v j = 0 := by
      intro j hj0 hj1
      have hj_not : j ∉ σ := by
        rw [hσ_eq]; simp [hj0, hj1]
      have hle : p_v j ≤ 0 := le_of_not_gt (fun hpos => hj_not ((hσ_iff j).mpr hpos))
      exact le_antisymm hle (hp_t₀.1 j)
    have hp_sum : p_v u₀ + p_v u₁ = 1 := by
      have hSub : ∑ j ∈ σ, p_v j = ∑ j : Fin K₁.n, p_v j := by
        refine Finset.sum_subset (Finset.subset_univ σ) fun j _ hj => ?_
        have hj0 : j ≠ u₀ := fun h => hj (h ▸ hu₀_in)
        have hj1 : j ≠ u₁ := fun h => hj (h ▸ hu₁_in)
        exact hp_zero j hj0 hj1
      rw [hp_t₀.2.1] at hSub
      rw [hσ_eq, Finset.sum_pair hu_ne] at hSub
      exact hSub
    have hu01_t₀ : ({u₀, u₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₀ := by
      rwa [← hσ_eq]
    obtain ⟨m, hm3, z, hz_inj, hz_ne, hD_eq⟩ :=
      hEdgeCycleDecomp K₁ t₀ u₀ u₁ hCycleWalk hFC1 ht₀ hu_ne hu01_t₀ (hInt_σ u₀ hu₀_in)
    obtain ⟨E_2, η_2, hη_2, hInj2, hCube2⟩ :=
      hBipyramidFlatten K₁.n m hm3 u₀ u₁ z p_v hu_ne hz_inj hz_ne hp_u0 hp_u1 hp_sum hp_zero
    have hD_σ_eq : {w : Fin K₁.n → ℝ | ∃ t ∈ K₁.tets,
        σ ⊆ zhTetFinset t ∧ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)} =
      {w : Fin K₁.n → ℝ | ∃ k : Fin m,
        let k_next : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        w ∈ zhSimplexCarrier K₁.n ({u₀, u₁, z k, z k_next} : Finset (Fin K₁.n))} := by
      rw [hσ_eq]; exact hD_eq
    rw [← hD_σ_eq] at hInj2 hCube2
    exact hLift E_2 η_2 hη_2 hInj2 hCube2
  · obtain ⟨E_3, η_3, hη_3, hInj3, hCube3⟩ :=
      hFace3Diamond K₁ t₀ p_v σ hFC1 ht₀ hσ_t₀ hp_t₀ hσ_iff hCard3 hInt_σ
    exact hLift E_3 η_3 hη_3 hInj3 hCube3

