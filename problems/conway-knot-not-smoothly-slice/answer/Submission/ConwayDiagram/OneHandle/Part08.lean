import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem flag_surf_triples_geom_carrier_and_simplices (planes_core : List (R3 × ℝ)) (R_box : ℝ)
    (K_core : List AnnTri3)
    (chambers_W : Finset (ArrSign planes_core.length))
    (hChW_ne : chambers_W.Nonempty)
    (hChW_rk3 : ∀ τ ∈ chambers_W,
      τ ∈ arrRealizable planes_core R_box ∧ arrRank planes_core τ = 3)
    (hPoset : ArrPosetDiamondAndCarrierSpec planes_core R_box 1)
    (hSubAct : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ annSurfCarrier K_core →
      σ ∈ arrActiveVerts planes_core R_box chambers_W)
    (hTriNorm : ∀ Δ ∈ K_core,
      let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      n ≠ 0 ∧ ∀ y ∈ annTriSet Δ, inner ℝ n y = inner ℝ n Δ.1)
    (hTriDisj : ∀ Δ₁ ∈ K_core, ∀ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ →
      Disjoint
        (annTriSet Δ₁ \ (segment ℝ Δ₁.1 Δ₁.2.1 ∪ segment ℝ Δ₁.2.1 Δ₁.2.2 ∪ segment ℝ Δ₁.2.2 Δ₁.1))
        (annTriSet Δ₂ \ (segment ℝ Δ₂.1 Δ₂.2.1 ∪ segment ℝ Δ₂.2.1 Δ₂.2.2 ∪ segment ℝ Δ₂.2.2 Δ₂.1)))
    (hTriCover : ∀ Δ ∈ K_core,
      let F₂ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let bdryΔ := segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
      (∀ σ ∈ arrRealizable planes_core R_box, arrBary planes_core R_box σ ∈ annTriSet Δ →
        arrClosedFace planes_core R_box σ ⊆ annTriSet Δ ∧
        arrRank planes_core σ ≤ 2 ∧
        (arrBary planes_core R_box σ ∈ bdryΔ → arrRank planes_core σ ≤ 1)) ∧
      annTriSet Δ = (⋃ τ₂ ∈ F₂, arrClosedFace planes_core R_box τ₂)) :
    let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
    let Φ := arrVertOf planes_core R_box chambers_W
    let V_S₀ : Finset (Fin K₀.n) :=
      Finset.univ.filter (fun v =>
        @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
    ∃ S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n),
      let S₀' := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
      Function.Injective K₀.pos ∧
      (S₀.map dTriFinset).Nodup ∧
      S₀'.Nodup ∧
      (∀ τ ∈ S₀, ∃ (u₀ u₁ u₂ : Fin K₀.n) (Δ : AnnTri3),
        Δ ∈ K_core ∧
        arrRank planes_core (Φ u₀) = 0 ∧
        arrRank planes_core (Φ u₁) = 1 ∧
        arrRank planes_core (Φ u₂) = 2 ∧
        arrSignLe (Φ u₀) (Φ u₁) ∧
        arrSignLe (Φ u₁) (Φ u₂) ∧
        u₀ ∈ V_S₀ ∧ u₁ ∈ V_S₀ ∧ u₂ ∈ V_S₀ ∧
        K₀.pos u₂ ∈ annTriSet Δ \
          (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1) ∧
        ((τ = (u₀, u₁, u₂) ∧
            0 < inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
              (crossR3 (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀))) ∨
         (τ = (u₀, u₂, u₁) ∧
            inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
              (crossR3 (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀)) < 0))) ∧
      (∀ u₀ u₁ u₂ : Fin K₀.n,
        arrRank planes_core (Φ u₀) = 0 →
        arrRank planes_core (Φ u₁) = 1 →
        arrRank planes_core (Φ u₂) = 2 →
        arrSignLe (Φ u₀) (Φ u₁) →
        arrSignLe (Φ u₁) (Φ u₂) →
        u₂ ∈ V_S₀ →
        ∃ τ ∈ S₀, dTriFinset τ = {u₀, u₁, u₂}) ∧
      (∀ t ∈ S₀', ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
      (∀ t₁ ∈ S₀', ∀ t₂ ∈ S₀',
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) ∧
      annSurfCarrier S₀' = annSurfCarrier K_core ∧
      (∀ τ ∈ S₀, (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀) ∧
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) :=
by
  have _ := hTriDisj
  have hCard3 : ∀ {α : Type} [DecidableEq α] (rk : α → ℕ) (u₀ u₁ u₂ : α),
      rk u₀ = 0 → rk u₁ = 1 → rk u₂ = 2 → ({u₀, u₁, u₂} : Finset α).card = 3 := by
    intro α _ rk u₀ u₁ u₂ h0 h1 h2
    have h01 : u₀ ≠ u₁ := fun h => by have := congrArg rk h; omega
    have h02 : u₀ ≠ u₂ := fun h => by have := congrArg rk h; omega
    have h12 : u₁ ≠ u₂ := fun h => by have := congrArg rk h; omega
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hCard4 : ∀ {α : Type} [DecidableEq α] (rk : α → ℕ) (u₀ u₁ u₂ u₃ : α),
      rk u₀ = 0 → rk u₁ = 1 → rk u₂ = 2 → rk u₃ = 3 → ({u₀, u₁, u₂, u₃} : Finset α).card = 4 := by
    intro α _ rk u₀ u₁ u₂ u₃ h0 h1 h2 h3
    have h01 : u₀ ≠ u₁ := fun h => by have := congrArg rk h; omega
    have h02 : u₀ ≠ u₂ := fun h => by have := congrArg rk h; omega
    have h03 : u₀ ≠ u₃ := fun h => by have := congrArg rk h; omega
    have hc3 : ({u₁, u₂, u₃} : Finset α).card = 3 :=
      hCard3 (fun x => rk x - 1) u₁ u₂ u₃ (by omega) (by omega) (by omega)
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]), hc3]
  have hSub34 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hImg4 : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (g : α → β) (a b c d : α),
      ({a, b, c, d} : Finset α).image g = {g a, g b, g c, g d} := by
    intro α β _ _ g a b c d
    simp only [Finset.image_insert, Finset.image_singleton]
  have hMem3rd : ∀ {α : Type} [DecidableEq α] (a b c : α),
      c ∈ ({a, b, c} : Finset α) := by
    intro α _ a b c
    simp
  have hSubTriple : ∀ {α : Type} [DecidableEq α] {s : Finset α} {a b c : α},
      a ∈ s → b ∈ s → c ∈ s → ({a, b, c} : Finset α) ⊆ s := by
    intro α _ s a b c ha hb hc x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hSub3Of4 : ∀ {β : Type} [DecidableEq β] (s : Finset β) (a b c d : β),
      s ⊆ {a, b, c, d} → d ∉ s → s.card = 3 → s = {a, b, c} := by
    intro β _ s a b c d hsub hd hcard
    have hsub3 : s ⊆ {a, b, c} := by
      intro x hx
      have hx4 := hsub hx
      have hne : x ≠ d := fun h => hd (h ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hne rfl)
    have hle : ({a, b, c} : Finset β).card ≤ 3 := by
      calc ({a, b, c} : Finset β).card
          ≤ ({b, c} : Finset β).card + 1 := Finset.card_insert_le a {b, c}
        _ ≤ ({c} : Finset β).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
        _ = 3 := by simp
    exact Finset.eq_of_subset_of_card_le hsub3 (by omega)
  have hImgRkTriple : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (f : Finset α) (g : α → β) (rk : β → ℕ) (a b c : β),
      f.card = 3 → f.image g = {a, b, c} → rk a = 0 → rk b = 1 → rk c = 2 →
      ∃ u₀ u₁ u₂ : α, f = {u₀, u₁, u₂} ∧ g u₀ = a ∧ g u₁ = b ∧ g u₂ = c := by
    intro α β _ _ f g rk a b c hf himg ha hb hc
    have ha_in : a ∈ f.image g := by rw [himg]; simp
    have hb_in : b ∈ f.image g := by rw [himg]; simp
    have hc_in : c ∈ f.image g := by rw [himg]; simp
    obtain ⟨u₀, hu₀, hgu₀⟩ := Finset.mem_image.mp ha_in
    obtain ⟨u₁, hu₁, hgu₁⟩ := Finset.mem_image.mp hb_in
    obtain ⟨u₂, hu₂, hgu₂⟩ := Finset.mem_image.mp hc_in
    have hsub : ({u₀, u₁, u₂} : Finset α) ⊆ f := hSubTriple hu₀ hu₁ hu₂
    have hcard : ({u₀, u₁, u₂} : Finset α).card = 3 :=
      hCard3 (fun x => rk (g x)) u₀ u₁ u₂ (by rw [hgu₀, ha]) (by rw [hgu₁, hb]) (by rw [hgu₂, hc])
    exact ⟨u₀, u₁, u₂, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm, hgu₀, hgu₁, hgu₂⟩
  have hTripleEqOfSet : ∀ {α : Type} [DecidableEq α] (rk : α → ℕ) (u₀ u₁ u₂ w₀ w₁ w₂ : α),
      rk u₀ = 0 → rk u₁ = 1 → rk u₂ = 2 →
      rk w₀ = 0 → rk w₁ = 1 → rk w₂ = 2 →
      ({u₀, u₁, u₂} : Finset α) = {w₀, w₁, w₂} →
      (u₀, u₁, u₂) = (w₀, w₁, w₂) := by
    intro α _ rk u₀ u₁ u₂ w₀ w₁ w₂ hu0 hu1 hu2 hw0 hw1 hw2 heq
    have hm0 : u₀ ∈ ({w₀, w₁, w₂} : Finset α) := by rw [← heq]; simp
    have hm1 : u₁ ∈ ({w₀, w₁, w₂} : Finset α) := by rw [← heq]; simp
    have hm2 : u₂ ∈ ({w₀, w₁, w₂} : Finset α) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
    have e0 : u₀ = w₀ := by
      rcases hm0 with rfl | rfl | rfl
      · rfl
      · omega
      · omega
    have e1 : u₁ = w₁ := by
      rcases hm1 with rfl | rfl | rfl
      · omega
      · rfl
      · omega
    have e2 : u₂ = w₂ := by
      rcases hm2 with rfl | rfl | rfl
      · omega
      · omega
      · rfl
    exact Prod.ext e0 (Prod.ext e1 e2)
  have hGeom3D : ∀ (N p₀ p₁ p₂ w : R3) (c : ℝ),
      N ≠ 0 →
      inner ℝ N p₁ = inner ℝ N p₀ →
      inner ℝ N p₂ = inner ℝ N p₀ →
      p₀ ≠ p₁ →
      inner ℝ w p₀ = c →
      inner ℝ w p₁ = c →
      inner ℝ w p₂ ≠ c →
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) ∧
      ¬ Collinear ℝ ({p₀, p₂, p₁} : Set R3) ∧
      inner ℝ N (crossR3 (p₁ - p₀) (p₂ - p₀)) ≠ 0 := by
    intro N p₀ p₁ p₂ w c hN_ne hCopl₁ hCopl₂ hne₀₁ hw₀ hw₁ hw₂
    have hInner : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      intro x y; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
    have hMk : ∀ a b d : ℝ,
        (BraidClosure.mkR3 a b d) 0 = a ∧
        (BraidClosure.mkR3 a b d) 1 = b ∧
        (BraidClosure.mkR3 a b d) 2 = d := fun _ _ _ => ⟨rfl, rfl, rfl⟩
    have hPosInner : ∀ x : R3, x ≠ 0 → 0 < inner ℝ x x := by
      intro x hx
      rw [hInner]
      by_contra hle
      have h0 : x 0 = 0 := by nlinarith
      have h1 : x 1 = 0 := by nlinarith
      have h2 : x 2 = 0 := by nlinarith
      apply hx
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hNC₁ : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) := by
      intro hCol
      rw [collinear_iff_of_mem (Set.mem_insert p₀ {p₁, p₂})] at hCol
      obtain ⟨d, hd⟩ := hCol
      obtain ⟨r₁, hr₁⟩ := hd p₁ (by simp)
      obtain ⟨r₂, hr₂⟩ := hd p₂ (by simp)
      rw [vadd_eq_add] at hr₁ hr₂
      have hr₁_ne : r₁ ≠ 0 := by
        intro hr0
        rw [hr0, zero_smul, zero_add] at hr₁
        exact hne₀₁ hr₁.symm
      have hsub₁ : r₁ • d = p₁ - p₀ := eq_sub_of_add_eq hr₁.symm
      have hwd : inner ℝ w d = 0 := by
        have h1 : inner ℝ w (r₁ • d) = inner ℝ w (p₁ - p₀) := congrArg (inner ℝ w) hsub₁
        rw [inner_smul_right, inner_sub_right, hw₁, hw₀, sub_self] at h1
        exact (mul_eq_zero.mp h1).resolve_left hr₁_ne
      have hw2_eq : inner ℝ w p₂ = c := by
        rw [hr₂, inner_add_right, inner_smul_right, hwd, mul_zero, zero_add, hw₀]
      exact hw₂ hw2_eq
    have hSetEq : ({p₀, p₂, p₁} : Set R3) = {p₀, p₁, p₂} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hNC₂ : ¬ Collinear ℝ ({p₀, p₂, p₁} : Set R3) := by
      rw [hSetEq]; exact hNC₁
    have hLagrange : ∀ x y : R3,
        inner ℝ (crossR3 x y) (crossR3 x y) + (inner ℝ x y) ^ 2 =
          inner ℝ x x * inner ℝ y y := by
      intro x y
      rw [hInner, hInner, hInner, hInner]
      dsimp only [crossR3]
      rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
      ring
    have hBacCab : ∀ a x y : R3,
        crossR3 a (crossR3 x y) = (inner ℝ a y) • x - (inner ℝ a x) • y := by
      intro a x y
      rw [hInner, hInner]
      ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
    let u := p₁ - p₀
    let v := p₂ - p₀
    let c_vec := crossR3 u v
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne₀₁.symm
    have hu_pos : 0 < inner ℝ u u := hPosInner u hu_ne
    have hc_ne : c_vec ≠ 0 := by
      intro hc0
      have hLag := hLagrange u v
      change inner ℝ c_vec c_vec + (inner ℝ u v) ^ 2 = inner ℝ u u * inner ℝ v v at hLag
      rw [hc0, inner_zero_right, zero_add] at hLag
      let z : R3 := (inner ℝ u u) • v - (inner ℝ u v) • u
      have hzz : inner ℝ z z = 0 := by
        have hLag' := hLag
        rw [hInner u u, hInner v v, hInner u v] at hLag'
        rw [hInner z z]
        simp only [z, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hInner u u, hInner u v]
        linear_combination (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * hLag'.symm
      have hz0 : z = 0 := by
        by_contra hzne
        exact ne_of_gt (hPosInner z hzne) hzz
      have hv_eq : (inner ℝ u u) • v = (inner ℝ u v) • u := sub_eq_zero.mp hz0
      have hw_eq : inner ℝ w ((inner ℝ u u) • v) = inner ℝ w ((inner ℝ u v) • u) :=
        congrArg (inner ℝ w) hv_eq
      rw [inner_smul_right, inner_smul_right] at hw_eq
      have hwu : inner ℝ w u = 0 := by
        dsimp only [u]; rw [inner_sub_right, hw₁, hw₀, sub_self]
      have hwv : inner ℝ w v = inner ℝ w p₂ - c := by
        dsimp only [v]; rw [inner_sub_right, hw₀]
      rw [hwu, hwv, mul_zero] at hw_eq
      have hw2_sub : inner ℝ w p₂ - c = 0 :=
        (mul_eq_zero.mp hw_eq).resolve_left (ne_of_gt hu_pos)
      exact hw₂ (sub_eq_zero.mp hw2_sub)
    have hNu : inner ℝ N u = 0 := by
      dsimp only [u]; rw [inner_sub_right, hCopl₁, sub_self]
    have hNv : inner ℝ N v = 0 := by
      dsimp only [v]; rw [inner_sub_right, hCopl₂, sub_self]
    have hNc_cross : crossR3 N c_vec = 0 := by
      dsimp only [c_vec]
      rw [hBacCab N u v, hNv, hNu, zero_smul, zero_smul, sub_self]
    have hLagN := hLagrange N c_vec
    rw [hNc_cross, inner_zero_right, zero_add] at hLagN
    have hN_pos : 0 < inner ℝ N N := hPosInner N hN_ne
    have hc_pos : 0 < inner ℝ c_vec c_vec := hPosInner c_vec hc_ne
    refine ⟨hNC₁, hNC₂, ?_⟩
    intro hNc0
    change inner ℝ N c_vec = 0 at hNc0
    rw [hNc0] at hLagN
    nlinarith
  have hCombHull : ∀ (K : CombMan3),
      Function.Injective K.pos →
      Set.InjOn K.geomMap K.carrier →
      (∀ s : Finset (Fin K.n),
        K.geomMap '' simplexCarrier K.n s = convexHull ℝ (K.pos '' (s : Set (Fin K.n)))) ∧
      (∀ τ₁ τ₂ : Fin K.n × Fin K.n × Fin K.n,
        K.isSimplexOf (dTriFinset τ₁) →
        K.isSimplexOf (dTriFinset τ₂) →
        let t₁ : AnnTri3 := (K.pos τ₁.1, K.pos τ₁.2.1, K.pos τ₁.2.2)
        let t₂ : AnnTri3 := (K.pos τ₂.1, K.pos τ₂.2.1, K.pos τ₂.2.2)
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) := by
    intro K hInj_pos_K hInj_gm_K
    have hHull : ∀ s : Finset (Fin K.n),
        K.geomMap '' simplexCarrier K.n s = convexHull ℝ (K.pos '' (s : Set (Fin K.n))) := by
      intro s
      apply Set.Subset.antisymm
      · rintro _ ⟨w, ⟨hw0, hw1, hws⟩, rfl⟩
        have hSumEq : K.geomMap w = ∑ i ∈ s, w i • K.pos i := by
          dsimp [CombMan3.geomMap]
          exact (Finset.sum_subset (Finset.subset_univ s)
            (fun i _ hi => by rw [hws i hi, zero_smul])).symm
        have hSum1 : ∑ i ∈ s, w i = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hws i hi)]
          exact hw1
        rw [hSumEq]
        exact (convex_convexHull ℝ (K.pos '' (s : Set (Fin K.n)))).sum_mem
          (fun i _ => hw0 i) hSum1
          (fun i hi => subset_convexHull ℝ _ (Set.mem_image_of_mem K.pos hi))
      · refine convexHull_min ?_ ?_
        · rintro _ ⟨v, hv, rfl⟩
          refine ⟨Pi.single v (1 : ℝ), ⟨fun i => ?_, by simp, fun i hi => ?_⟩, ?_⟩
          · by_cases h : i = v <;> simp [h]
          · have hne : i ≠ v := fun h => hi (h ▸ hv)
            simp [hne]
          · simp [CombMan3.geomMap, Pi.single_apply]
        · rintro _ ⟨w₁, ⟨hw₁0, hw₁1, hw₁s⟩, rfl⟩ _ ⟨w₂, ⟨hw₂0, hw₂1, hw₂s⟩, rfl⟩ a b ha hb hab
          refine ⟨fun i => a * w₁ i + b * w₂ i, ⟨fun i => ?_, ?_, fun i hi => ?_⟩, ?_⟩
          · exact add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i))
          · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
          · simp [hw₁s i hi, hw₂s i hi]
          · dsimp [CombMan3.geomMap]
            simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    refine ⟨hHull, ?_⟩
    intro τ₁ τ₂ hS₁ hS₂ t₁ t₂
    have hTriImg : ∀ τ : Fin K.n × Fin K.n × Fin K.n,
        K.pos '' ((dTriFinset τ : Finset (Fin K.n)) : Set (Fin K.n)) =
          ({K.pos τ.1, K.pos τ.2.1, K.pos τ.2.2} : Set R3) := by
      intro τ
      simp [dTriFinset]
    have hSubCar : ∀ f : Finset (Fin K.n), K.isSimplexOf f → simplexCarrier K.n f ⊆ K.carrier := by
      rintro f ⟨_, tet, htet, hf_sub⟩ w ⟨hw0, hw1, hwf⟩
      exact ⟨tet, htet, hw0, hw1, fun i hi => hwf i (fun hif => hi (hf_sub hif))⟩
    have hInterCar : ∀ f₁ f₂ : Finset (Fin K.n),
        simplexCarrier K.n f₁ ∩ simplexCarrier K.n f₂ = simplexCarrier K.n (f₁ ∩ f₂) := by
      intro f₁ f₂
      ext w
      simp only [Set.mem_inter_iff, simplexCarrier, Set.mem_ofPred_eq, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hw0, hw1, hwf1⟩, ⟨_, _, hwf2⟩⟩
        refine ⟨hw0, hw1, fun i hi => ?_⟩
        by_cases h1 : i ∈ f₁
        · exact hwf2 i (fun h2 => hi ⟨h1, h2⟩)
        · exact hwf1 i h1
      · rintro ⟨hw0, hw1, hwf12⟩
        exact ⟨⟨hw0, hw1, fun i hi => hwf12 i (fun h => hi h.1)⟩,
               ⟨hw0, hw1, fun i hi => hwf12 i (fun h => hi h.2)⟩⟩
    have hEq₁ : annTriSet t₁ = K.geomMap '' simplexCarrier K.n (dTriFinset τ₁) := by
      dsimp [annTriSet, t₁]
      rw [← hTriImg τ₁, ← hHull (dTriFinset τ₁)]
    have hEq₂ : annTriSet t₂ = K.geomMap '' simplexCarrier K.n (dTriFinset τ₂) := by
      dsimp [annTriSet, t₂]
      rw [← hTriImg τ₂, ← hHull (dTriFinset τ₂)]
    rw [hEq₁, hEq₂,
        ← Set.InjOn.image_inter hInj_gm_K (hSubCar _ hS₁) (hSubCar _ hS₂),
        hInterCar, hHull, Finset.coe_inter, Set.image_inter hInj_pos_K,
        hTriImg τ₁, hTriImg τ₂]
  intro K₀ Φ V_S₀
  rcases hPoset with ⟨hLe_refl, hLe_trans, _hLe_anti, _hPtSign, _hMemFace_iff, hSubFace_iff,
    _hFaceProps, _hLt_rk, _hBall, hBaryProps, _, _, _, _, _, _, _, _, _, _, hCombBundle⟩
  obtain ⟨hAct_iff, hInj_Φ, hImg_Φ, hPos_v, _hTets_ne, _hTets_nodup, _hVert_tet,
      _hDet_pos, hInj_gm, _hImg_gm, _hNewBdry, _hOldBdry_iff, hTetFlags, hFace2Tri⟩ :=
    hCombBundle chambers_W hChW_ne hChW_rk3
  have hMemVS : ∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ annSurfCarrier K_core := by
    intro v
    simp only [V_S₀, Finset.mem_filter, Finset.mem_univ, true_and, @decide_eq_true_eq]
  have hVertReal : ∀ v : Fin K₀.n, Φ v ∈ arrRealizable planes_core R_box :=
    fun v => ((hAct_iff (Φ v)).mp (hPos_v v).1).1
  have hBaryInFace : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ arrClosedFace planes_core R_box σ := by
    intro σ hσ
    have hrel := (hBaryProps σ hσ).2.2.1
    rw [(hBaryProps σ hσ).2.2.2]
    exact subset_closure hrel
  have hPtSignPos : ∀ v : Fin K₀.n, arrPtSign planes_core (K₀.pos v) = Φ v := by
    intro v
    rw [(hPos_v v).2]
    exact ((hBaryProps (Φ v) (hVertReal v)).2.2.1).2
  have hInj_pos : Function.Injective K₀.pos := by
    intro u w hEq
    apply hInj_Φ
    change Φ u = Φ w
    rw [← hPtSignPos u, ← hPtSignPos w, hEq]
  obtain ⟨hSimpHull, hConformPair⟩ := hCombHull K₀ hInj_pos hInj_gm
  have hPtSignEq1 : ∀ (x : R3) (i : Fin planes_core.length),
      arrPtSign planes_core x i = 1 ↔
        inner ℝ (planes_core[i.val]'i.isLt).1 x = (planes_core[i.val]'i.isLt).2 := by
    intro x i
    dsimp only [arrPtSign]
    split_ifs with hlt heq
    · simp [ne_of_lt hlt]
    · simp [heq]
    · simp [heq]
  have hFlagFwd : ∀ u₀ u₁ u₂ : Fin K₀.n,
      arrRank planes_core (Φ u₀) = 0 →
      arrRank planes_core (Φ u₁) = 1 →
      arrRank planes_core (Φ u₂) = 2 →
      arrSignLe (Φ u₀) (Φ u₁) →
      arrSignLe (Φ u₁) (Φ u₂) →
      u₂ ∈ V_S₀ →
      u₀ ∈ V_S₀ ∧ u₁ ∈ V_S₀ ∧
      K₀.isSimplexOf ({u₀, u₁, u₂} : Finset (Fin K₀.n)) ∧
      (∀ Δ ∈ K_core, K₀.pos u₂ ∈ annTriSet Δ →
        K₀.pos u₀ ∈ annTriSet Δ ∧
        K₀.pos u₁ ∈ annTriSet Δ ∧
        K₀.pos u₂ ∈ annTriSet Δ \
          (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1)) ∧
      (∃ q : R3 × ℝ,
        inner ℝ q.1 (K₀.pos u₀) = q.2 ∧
        inner ℝ q.1 (K₀.pos u₁) = q.2 ∧
        inner ℝ q.1 (K₀.pos u₂) ≠ q.2) := by
    intro u₀ u₁ u₂ hrk0 hrk1 hrk2 hle01 hle12 hu₂
    have hConfΔ : ∀ Δ ∈ K_core, K₀.pos u₂ ∈ annTriSet Δ →
        K₀.pos u₀ ∈ annTriSet Δ ∧
        K₀.pos u₁ ∈ annTriSet Δ ∧
        K₀.pos u₂ ∈ annTriSet Δ \
          (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1) := by
      intro Δ hΔ hp₂_Δ
      have hb₂_Δ : arrBary planes_core R_box (Φ u₂) ∈ annTriSet Δ := by
        rwa [← (hPos_v u₂).2]
      obtain ⟨hFace₂_Δ, _, hBdryRk⟩ := (hTriCover Δ hΔ).1 (Φ u₂) (hVertReal u₂) hb₂_Δ
      have hle02 : arrSignLe (Φ u₀) (Φ u₂) := hLe_trans _ _ _ hle01 hle12
      have hSub₀₂ : arrClosedFace planes_core R_box (Φ u₀) ⊆
          arrClosedFace planes_core R_box (Φ u₂) :=
        (hSubFace_iff (Φ u₀) (hVertReal u₀) (Φ u₂) (hVertReal u₂)).mpr hle02
      have hSub₁₂ : arrClosedFace planes_core R_box (Φ u₁) ⊆
          arrClosedFace planes_core R_box (Φ u₂) :=
        (hSubFace_iff (Φ u₁) (hVertReal u₁) (Φ u₂) (hVertReal u₂)).mpr hle12
      have hp₀_Δ : K₀.pos u₀ ∈ annTriSet Δ := by
        rw [(hPos_v u₀).2]
        exact hFace₂_Δ (hSub₀₂ (hBaryInFace (Φ u₀) (hVertReal u₀)))
      have hp₁_Δ : K₀.pos u₁ ∈ annTriSet Δ := by
        rw [(hPos_v u₁).2]
        exact hFace₂_Δ (hSub₁₂ (hBaryInFace (Φ u₁) (hVertReal u₁)))
      have hp₂_not_bdry : K₀.pos u₂ ∉
          (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1) := by
        intro hbdry
        rw [(hPos_v u₂).2] at hbdry
        have hrk_le1 := hBdryRk hbdry
        omega
      exact ⟨hp₀_Δ, hp₁_Δ, ⟨hp₂_Δ, hp₂_not_bdry⟩⟩
    obtain ⟨Δ₀, hΔ₀, hp₂_Δ₀⟩ := (hMemVS u₂).mp hu₂
    obtain ⟨hp₀_Δ₀, hp₁_Δ₀, _⟩ := hConfΔ Δ₀ hΔ₀ hp₂_Δ₀
    have hu₀ : u₀ ∈ V_S₀ := (hMemVS u₀).mpr ⟨Δ₀, hΔ₀, hp₀_Δ₀⟩
    have hu₁ : u₁ ∈ V_S₀ := (hMemVS u₁).mpr ⟨Δ₀, hΔ₀, hp₁_Δ₀⟩
    have hSimp : K₀.isSimplexOf ({u₀, u₁, u₂} : Finset (Fin K₀.n)) := by
      obtain ⟨_, τ₃, hτ₃_ch, hle23⟩ := (hAct_iff (Φ u₂)).mp (hPos_v u₂).1
      obtain ⟨hτ₃_real, hrk3⟩ := hChW_rk3 τ₃ hτ₃_ch
      have hτ₃_act : τ₃ ∈ arrActiveVerts planes_core R_box chambers_W :=
        (hAct_iff τ₃).mpr ⟨hτ₃_real, τ₃, hτ₃_ch, hLe_refl τ₃⟩
      rw [← hImg_Φ] at hτ₃_act
      obtain ⟨u₃, _, hu₃_eq⟩ := Finset.mem_image.mp hτ₃_act
      change Φ u₃ = τ₃ at hu₃_eq
      let s₄ : Finset (Fin K₀.n) := {u₀, u₁, u₂, u₃}
      let F₄ := (Φ u₀, Φ u₁, Φ u₂, Φ u₃)
      have hF₄_flag : IsArrFlag4 planes_core R_box chambers_W F₄ :=
        ⟨hVertReal u₀, hVertReal u₁, hVertReal u₂,
         by dsimp only [F₄]; rw [hu₃_eq]; exact hτ₃_ch,
         hrk0, hrk1, hrk2,
         by dsimp only [F₄]; rw [hu₃_eq, hrk3],
         hle01, hle12,
         by dsimp only [F₄]; rw [hu₃_eq]; exact hle23⟩
      have hF₄_mem : F₄ ∈ arrFlags planes_core R_box chambers_W :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hF₄_flag⟩
      have hs₄_card : s₄.card = 4 :=
        hCard4 (fun v => arrRank planes_core (Φ v)) u₀ u₁ u₂ u₃ hrk0 hrk1 hrk2
          (by rw [hu₃_eq, hrk3])
      have hs₄_img : s₄.image Φ = {F₄.1, F₄.2.1, F₄.2.2.1, F₄.2.2.2} :=
        hImg4 Φ u₀ u₁ u₂ u₃
      have hs₄_tet : s₄ ∈ K₀.tets.map tetFinset :=
        (hTetFlags s₄).mpr ⟨hs₄_card, F₄, hF₄_mem, hs₄_img⟩
      obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hs₄_tet
      refine ⟨⟨u₀, Finset.mem_insert_self u₀ _⟩, t, ht_mem, ?_⟩
      rw [ht_eq]
      exact hSub34 u₀ u₁ u₂ u₃
    have hSep : ∃ q : R3 × ℝ,
        inner ℝ q.1 (K₀.pos u₀) = q.2 ∧
        inner ℝ q.1 (K₀.pos u₁) = q.2 ∧
        inner ℝ q.1 (K₀.pos u₂) ≠ q.2 := by
      have hne12 : Φ u₁ ≠ Φ u₂ := fun h => by rw [h, hrk2] at hrk1; omega
      obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp hne12
      have hi1 : Φ u₁ i = 1 := (hle12 i).resolve_left hi_ne
      have hi2 : Φ u₂ i ≠ 1 := fun h => hi_ne (hi1.trans h.symm)
      have hi0 : Φ u₀ i = 1 := by
        rcases hle01 i with h01 | h01
        · exact h01.trans hi1
        · exact h01
      refine ⟨planes_core[i.val]'i.isLt, ?_, ?_, ?_⟩
      · exact (hPtSignEq1 (K₀.pos u₀) i).mp (by rw [hPtSignPos u₀, hi0])
      · exact (hPtSignEq1 (K₀.pos u₁) i).mp (by rw [hPtSignPos u₁, hi1])
      · intro h2eq
        exact hi2 ((hPtSignPos u₂ ▸ (hPtSignEq1 (K₀.pos u₂) i).mpr h2eq))
    exact ⟨hu₀, hu₁, hSimp, hConfΔ, hSep⟩
  have hSimpRev : ∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
      ∃ u₀ u₁ u₂ : Fin K₀.n,
        f = {u₀, u₁, u₂} ∧
        arrRank planes_core (Φ u₀) = 0 ∧
        arrRank planes_core (Φ u₁) = 1 ∧
        arrRank planes_core (Φ u₂) = 2 ∧
        arrSignLe (Φ u₀) (Φ u₁) ∧
        arrSignLe (Φ u₁) (Φ u₂) ∧
        u₂ ∈ V_S₀ := by
    rintro f hf_card ⟨_, t, ht_mem, hf_tet⟩ hf_sub
    obtain ⟨_, F, hF_mem, hTetImg⟩ :=
      (hTetFlags (tetFinset t)).mp (List.mem_map_of_mem ht_mem)
    obtain ⟨_, _, _, _, hrkF0, hrkF1, hrkF2, hrkF3, hleF01, hleF12, _⟩ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_mem).2
    have hf_img_sub : f.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
      rw [← hTetImg]
      exact Finset.image_subset_image hf_tet
    have hf_img_card : (f.image Φ).card = 3 := by
      rw [Finset.card_image_of_injective f hInj_Φ, hf_card]
    have hNot3 : F.2.2.2 ∉ f.image Φ := by
      intro hmem3
      obtain ⟨v, hv_f, hΦv⟩ := Finset.mem_image.mp hmem3
      obtain ⟨Δ, hΔ, hpv_Δ⟩ := (hMemVS v).mp (hf_sub hv_f)
      rw [(hPos_v v).2] at hpv_Δ
      have hrk_le2 := ((hTriCover Δ hΔ).1 (Φ v) (hVertReal v) hpv_Δ).2.1
      rw [hΦv, hrkF3] at hrk_le2
      omega
    have hf_img_eq : f.image Φ = {F.1, F.2.1, F.2.2.1} :=
      hSub3Of4 (f.image Φ) F.1 F.2.1 F.2.2.1 F.2.2.2 hf_img_sub hNot3 hf_img_card
    obtain ⟨u₀, u₁, u₂, rfl, hgu₀, hgu₁, hgu₂⟩ :=
      hImgRkTriple f Φ (arrRank planes_core) F.1 F.2.1 F.2.2.1
        hf_card hf_img_eq hrkF0 hrkF1 hrkF2
    refine ⟨u₀, u₁, u₂, rfl, ?_, ?_, ?_, ?_, ?_, hf_sub (hMem3rd u₀ u₁ u₂)⟩
    · rw [hgu₀, hrkF0]
    · rw [hgu₁, hrkF1]
    · rw [hgu₂, hrkF2]
    · rw [hgu₀, hgu₁]; exact hleF01
    · rw [hgu₁, hgu₂]; exact hleF12
  have hCarCov : ∀ y ∈ annSurfCarrier K_core,
      ∃ u₀ u₁ u₂ : Fin K₀.n,
        arrRank planes_core (Φ u₀) = 0 ∧
        arrRank planes_core (Φ u₁) = 1 ∧
        arrRank planes_core (Φ u₂) = 2 ∧
        arrSignLe (Φ u₀) (Φ u₁) ∧
        arrSignLe (Φ u₁) (Φ u₂) ∧
        u₂ ∈ V_S₀ ∧
        y ∈ K₀.geomMap '' simplexCarrier K₀.n ({u₀, u₁, u₂} : Finset (Fin K₀.n)) := by
    rintro y ⟨Δ, hΔ, hy_Δ⟩
    rw [(hTriCover Δ hΔ).2] at hy_Δ
    obtain ⟨τ₂, hτ₂_F₂, hy_face⟩ := Set.mem_iUnion₂.mp hy_Δ
    simp only [Finset.mem_filter, @decide_eq_true_eq] at hτ₂_F₂
    obtain ⟨hτ₂_real, hrk2, hb₂_Δ⟩ := hτ₂_F₂
    have hτ₂_act : τ₂ ∈ arrActiveVerts planes_core R_box chambers_W :=
      hSubAct τ₂ hτ₂_real ⟨Δ, hΔ, hb₂_Δ⟩
    rw [hFace2Tri τ₂ hτ₂_act hrk2] at hy_face
    obtain ⟨f, hf_card, ⟨τ₀, _, τ₁, _, hrk0, hrk1, hle01, hle12, hf_img⟩, hy_gm⟩ := hy_face
    obtain ⟨u₀, u₁, u₂, rfl, hgu₀, hgu₁, hgu₂⟩ :=
      hImgRkTriple f Φ (arrRank planes_core) τ₀ τ₁ τ₂ hf_card hf_img hrk0 hrk1 hrk2
    have hu₂_VS : u₂ ∈ V_S₀ := by
      rw [hMemVS, (hPos_v u₂).2]
      change arrBary planes_core R_box (Φ u₂) ∈ annSurfCarrier K_core
      rw [hgu₂]
      exact ⟨Δ, hΔ, hb₂_Δ⟩
    refine ⟨u₀, u₁, u₂, ?_, ?_, ?_, ?_, ?_, hu₂_VS, hy_gm⟩
    · rw [hgu₀, hrk0]
    · rw [hgu₁, hrk1]
    · rw [hgu₂, hrk2]
    · rw [hgu₀, hgu₁]; exact hle01
    · rw [hgu₁, hgu₂]; exact hle12
  let isSurfFlag (F : Fin K₀.n × Fin K₀.n × Fin K₀.n) : Prop :=
    arrRank planes_core (Φ F.1) = 0 ∧
    arrRank planes_core (Φ F.2.1) = 1 ∧
    arrRank planes_core (Φ F.2.2) = 2 ∧
    arrSignLe (Φ F.1) (Φ F.2.1) ∧
    arrSignLe (Φ F.2.1) (Φ F.2.2) ∧
    F.2.2 ∈ V_S₀
  let flagSet : Finset (Fin K₀.n × Fin K₀.n × Fin K₀.n) :=
    Finset.univ.filter (fun F => @decide (isSurfFlag F) (Classical.propDecidable _))
  have hMemFlagSet : ∀ F, F ∈ flagSet ↔ isSurfFlag F := by
    intro F
    simp only [flagSet, Finset.mem_filter, Finset.mem_univ, true_and, @decide_eq_true_eq]
  let orientFlag (F : Fin K₀.n × Fin K₀.n × Fin K₀.n) : Fin K₀.n × Fin K₀.n × Fin K₀.n :=
    @dite _ (∃ Δ ∈ K_core, K₀.pos F.2.2 ∈ annTriSet Δ) (Classical.propDecidable _)
      (fun h =>
        let Δ := Classical.choose h
        let N := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
        let c := crossR3 (K₀.pos F.2.1 - K₀.pos F.1) (K₀.pos F.2.2 - K₀.pos F.1)
        @ite _ (0 < inner ℝ N c) (Classical.propDecidable _) F (F.1, F.2.2, F.2.1))
      (fun _ => F)
  let S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n) := flagSet.toList.map orientFlag
  have hDTri : ∀ F, dTriFinset (orientFlag F) = {F.1, F.2.1, F.2.2} := by
    intro F
    dsimp only [orientFlag]
    split_ifs
    · rfl
    · exact congrArg (insert F.1) (Finset.pair_comm F.2.2 F.2.1)
    · rfl
  let mapPos (τ : Fin K₀.n × Fin K₀.n × Fin K₀.n) : AnnTri3 :=
    (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2)
  have hNodup_dTri : (S₀.map dTriFinset).Nodup := by
    dsimp only [S₀]
    rw [List.map_map, List.nodup_map_iff_inj_on flagSet.nodup_toList]
    rintro ⟨a₀, a₁, a₂⟩ ha ⟨b₀, b₁, b₂⟩ hb heq
    dsimp only [Function.comp_apply] at heq
    rw [hDTri, hDTri] at heq
    obtain ⟨ha0, ha1, ha2, _, _, _⟩ := (hMemFlagSet (a₀, a₁, a₂)).mp (Finset.mem_toList.mp ha)
    obtain ⟨hb0, hb1, hb2, _, _, _⟩ := (hMemFlagSet (b₀, b₁, b₂)).mp (Finset.mem_toList.mp hb)
    exact hTripleEqOfSet (fun v => arrRank planes_core (Φ v)) a₀ a₁ a₂ b₀ b₁ b₂
      ha0 ha1 ha2 hb0 hb1 hb2 heq
  have hNodup_S₀ : S₀.Nodup := List.Nodup.of_map dTriFinset hNodup_dTri
  have hInj_mapPos : Function.Injective mapPos := by
    rintro ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ heq
    dsimp only [mapPos] at heq
    rcases Prod.mk.inj heq with ⟨h0, h12⟩
    rcases Prod.mk.inj h12 with ⟨h1, h2⟩
    exact Prod.ext (hInj_pos h0) (Prod.ext (hInj_pos h1) (hInj_pos h2))
  have hNodup_S₀' : (S₀.map mapPos).Nodup := hNodup_S₀.map hInj_mapPos
  have hCoreOrientAndNC : ∀ τ ∈ S₀,
      (∃ (u₀ u₁ u₂ : Fin K₀.n) (Δ : AnnTri3),
        Δ ∈ K_core ∧
        arrRank planes_core (Φ u₀) = 0 ∧
        arrRank planes_core (Φ u₁) = 1 ∧
        arrRank planes_core (Φ u₂) = 2 ∧
        arrSignLe (Φ u₀) (Φ u₁) ∧
        arrSignLe (Φ u₁) (Φ u₂) ∧
        u₀ ∈ V_S₀ ∧ u₁ ∈ V_S₀ ∧ u₂ ∈ V_S₀ ∧
        K₀.pos u₂ ∈ annTriSet Δ \
          (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1) ∧
        K₀.pos u₀ ∈ annTriSet Δ ∧
        K₀.pos u₁ ∈ annTriSet Δ ∧
        ((τ = (u₀, u₁, u₂) ∧
            0 < inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
              (crossR3 (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀))) ∨
         (τ = (u₀, u₂, u₁) ∧
            inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
              (crossR3 (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀)) < 0))) ∧
      ¬ Collinear ℝ ({(mapPos τ).1, (mapPos τ).2.1, (mapPos τ).2.2} : Set R3) := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨⟨u₀, u₁, u₂⟩, hF_list, hτ_eq⟩
    obtain ⟨hrk0, hrk1, hrk2, hle01, hle12, hu₂⟩ :=
      (hMemFlagSet (u₀, u₁, u₂)).mp (Finset.mem_toList.mp hF_list)
    have hex : ∃ Δ ∈ K_core, K₀.pos u₂ ∈ annTriSet Δ := (hMemVS u₂).mp hu₂
    let Δ := Classical.choose hex
    obtain ⟨hΔ_mem, hp₂_Δ⟩ := Classical.choose_spec hex
    obtain ⟨hu₀, hu₁, _, hConfΔ, ⟨q, hq₀, hq₁, hq₂⟩⟩ :=
      hFlagFwd u₀ u₁ u₂ hrk0 hrk1 hrk2 hle01 hle12 hu₂
    obtain ⟨hp₀_Δ, hp₁_Δ, hp₂_open⟩ := hConfΔ Δ hΔ_mem hp₂_Δ
    obtain ⟨hN_ne, hN_const⟩ := hTriNorm Δ hΔ_mem
    let N := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
    let c := crossR3 (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀)
    have hCopl₁ : inner ℝ N (K₀.pos u₁) = inner ℝ N (K₀.pos u₀) :=
      (hN_const _ hp₁_Δ).trans (hN_const _ hp₀_Δ).symm
    have hCopl₂ : inner ℝ N (K₀.pos u₂) = inner ℝ N (K₀.pos u₀) :=
      (hN_const _ hp₂_Δ).trans (hN_const _ hp₀_Δ).symm
    have hu01_ne : u₀ ≠ u₁ := fun h => by rw [h, hrk1] at hrk0; omega
    have hp01_ne : K₀.pos u₀ ≠ K₀.pos u₁ := hInj_pos.ne hu01_ne
    obtain ⟨hNC₁, hNC₂, hDotNe⟩ :=
      hGeom3D N (K₀.pos u₀) (K₀.pos u₁) (K₀.pos u₂) q.1 q.2
        hN_ne hCopl₁ hCopl₂ hp01_ne hq₀ hq₁ hq₂
    dsimp only [orientFlag] at hτ_eq
    split_ifs at hτ_eq with hpos
    · subst hτ_eq
      exact ⟨⟨u₀, u₁, u₂, Δ, hΔ_mem, hrk0, hrk1, hrk2, hle01, hle12, hu₀, hu₁, hu₂,
        hp₂_open, hp₀_Δ, hp₁_Δ, Or.inl ⟨rfl, hpos⟩⟩, hNC₁⟩
    · subst hτ_eq
      have hneg : inner ℝ N c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hDotNe
      exact ⟨⟨u₀, u₁, u₂, Δ, hΔ_mem, hrk0, hrk1, hrk2, hle01, hle12, hu₀, hu₁, hu₂,
        hp₂_open, hp₀_Δ, hp₁_Δ, Or.inr ⟨rfl, hneg⟩⟩, hNC₂⟩
  have hS₀_bwd : ∀ u₀ u₁ u₂ : Fin K₀.n,
      arrRank planes_core (Φ u₀) = 0 →
      arrRank planes_core (Φ u₁) = 1 →
      arrRank planes_core (Φ u₂) = 2 →
      arrSignLe (Φ u₀) (Φ u₁) →
      arrSignLe (Φ u₁) (Φ u₂) →
      u₂ ∈ V_S₀ →
      ∃ τ ∈ S₀, dTriFinset τ = {u₀, u₁, u₂} := by
    intro u₀ u₁ u₂ hrk0 hrk1 hrk2 hle01 hle12 hu₂
    have hmem : (u₀, u₁, u₂) ∈ flagSet.toList :=
      Finset.mem_toList.mpr ((hMemFlagSet (u₀, u₁, u₂)).mpr
        ⟨hrk0, hrk1, hrk2, hle01, hle12, hu₂⟩)
    exact ⟨orientFlag (u₀, u₁, u₂), List.mem_map_of_mem hmem, hDTri (u₀, u₁, u₂)⟩
  have hC10 : ∀ τ ∈ S₀,
      (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀ := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨⟨u₀, u₁, u₂⟩, hF_list, rfl⟩
    obtain ⟨hrk0, hrk1, hrk2, hle01, hle12, hu₂⟩ :=
      (hMemFlagSet (u₀, u₁, u₂)).mp (Finset.mem_toList.mp hF_list)
    obtain ⟨hu₀, hu₁, hSimp, _, _⟩ := hFlagFwd u₀ u₁ u₂ hrk0 hrk1 hrk2 hle01 hle12 hu₂
    rw [hDTri (u₀, u₁, u₂)]
    exact ⟨hCard3 (fun v => arrRank planes_core (Φ v)) u₀ u₁ u₂ hrk0 hrk1 hrk2,
           hSimp, hSubTriple hu₀ hu₁ hu₂⟩
  refine ⟨S₀, hInj_pos, hNodup_dTri, hNodup_S₀', ?_, hS₀_bwd, ?_, ?_, ?_, hC10, ?_⟩
  · intro τ hτ
    obtain ⟨⟨u₀, u₁, u₂, Δ, hΔ, hrk0, hrk1, hrk2, hle01, hle12, hu₀, hu₁, hu₂,
      hp₂_open, _, _, hori⟩, _⟩ := hCoreOrientAndNC τ hτ
    exact ⟨u₀, u₁, u₂, Δ, hΔ, hrk0, hrk1, hrk2, hle01, hle12, hu₀, hu₁, hu₂, hp₂_open, hori⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
    exact (hCoreOrientAndNC τ hτ).2
  · intro t₁ ht₁ t₂ ht₂
    rcases List.mem_map.mp ht₁ with ⟨τ₁, hτ₁, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨τ₂, hτ₂, rfl⟩
    exact hConformPair τ₁ τ₂ (hC10 τ₁ hτ₁).2.1 (hC10 τ₂ hτ₂).2.1
  · apply Set.Subset.antisymm
    · rintro y ⟨t, ht, hy_t⟩
      rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
      obtain ⟨⟨u₀, u₁, u₂, Δ, hΔ, _, _, _, _, _, _, _, _, hp₂_open, hp₀_Δ, hp₁_Δ, hori⟩, _⟩ :=
        hCoreOrientAndNC τ hτ
      have hSubΔ : annTriSet (mapPos τ) ⊆ annTriSet Δ := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hori with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rcases hz with rfl | rfl | rfl
          · exact hp₀_Δ
          · exact hp₁_Δ
          · exact hp₂_open.1
        · rcases hz with rfl | rfl | rfl
          · exact hp₀_Δ
          · exact hp₂_open.1
          · exact hp₁_Δ
      exact ⟨Δ, hΔ, hSubΔ hy_t⟩
    · intro y hy
      obtain ⟨u₀, u₁, u₂, hrk0, hrk1, hrk2, hle01, hle12, hu₂, hy_gm⟩ := hCarCov y hy
      obtain ⟨τ, hτ_mem, hτ_eq⟩ := hS₀_bwd u₀ u₁ u₂ hrk0 hrk1 hrk2 hle01 hle12 hu₂
      rw [← hτ_eq, hSimpHull (dTriFinset τ)] at hy_gm
      have hTriImg : K₀.pos '' ((dTriFinset τ : Finset (Fin K₀.n)) : Set (Fin K₀.n)) =
          ({(mapPos τ).1, (mapPos τ).2.1, (mapPos τ).2.2} : Set R3) := by
        simp [dTriFinset, mapPos]
      rw [hTriImg] at hy_gm
      exact ⟨mapPos τ, List.mem_map_of_mem hτ_mem, hy_gm⟩
  · intro f hf_card hf_simp
    constructor
    · intro hf_sub
      obtain ⟨u₀, u₁, u₂, rfl, hrk0, hrk1, hrk2, hle01, hle12, hu₂⟩ :=
        hSimpRev f hf_card hf_simp hf_sub
      exact hS₀_bwd u₀ u₁ u₂ hrk0 hrk1 hrk2 hle01 hle12 hu₂
    · rintro ⟨τ, hτ, rfl⟩
      exact (hC10 τ hτ).2.2


theorem flag_surf_dir_edges_nodup_bdry_and_f_counts (planes_core : List (R3 × ℝ)) (R_box : ℝ)
    (K_core : List AnnTri3)
    (chambers_W : Finset (ArrSign planes_core.length))
    (hChW_ne : chambers_W.Nonempty)
    (hChW_rk3 : ∀ τ ∈ chambers_W,
      τ ∈ arrRealizable planes_core R_box ∧ arrRank planes_core τ = 3)
    (hPoset : ArrPosetDiamondAndCarrierSpec planes_core R_box 1)
    (hSubAct : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ annSurfCarrier K_core →
      σ ∈ arrActiveVerts planes_core R_box chambers_W)
    (hTriNorm : ∀ Δ ∈ K_core,
      let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      n ≠ 0 ∧ ∀ y ∈ annTriSet Δ, inner ℝ n y = inner ℝ n Δ.1)
    (hSurfStrata :
      let undirEdges := (annBdryEdges K_core) ++
        (annDirEdges K_core).filter (fun e =>
          @decide ((e.2, e.1) ∈ annDirEdges K_core ∧ lexLeR3 e.1 e.2)
            (Classical.propDecidable _))
      let triOpen (Δ : AnnTri3) : Set R3 :=
        annTriSet Δ \ (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1)
      undirEdges.Nodup ∧
      annNegTwoChi K_core =
        -2 * (((annSurfVerts K_core).length : ℤ) - (undirEdges.length : ℤ) + (K_core.length : ℤ)) ∧
      (∀ Δ₁ ∈ K_core, ∀ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ →
        ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) ≠ {Δ₂.1, Δ₂.2.1, Δ₂.2.2} ∧
        annTriSet Δ₁ ∩ annTriSet Δ₂ ⊆
          segment ℝ Δ₁.1 Δ₁.2.1 ∪ segment ℝ Δ₁.2.1 Δ₁.2.2 ∪ segment ℝ Δ₁.2.2 Δ₁.1 ∧
        Disjoint (triOpen Δ₁) (triOpen Δ₂)) ∧
      (∀ z ∈ annSurfCarrier K_core,
        (z ∈ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∃! e : R3 × R3, e ∈ undirEdges ∧ z ∈ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∃! Δ : AnnTri3, Δ ∈ K_core ∧ z ∈ triOpen Δ))) ∧
      (∀ e ∈ annDirEdges K_core,
        (e ∈ annBdryEdges K_core →
          ∃ Δ ∈ K_core,
            e ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] ∧
            (∀ Δ' ∈ K_core, (annTriSet Δ' ∩ openSegment ℝ e.1 e.2).Nonempty → Δ' = Δ)) ∧
        (e ∉ annBdryEdges K_core →
          (e.2, e.1) ∈ annDirEdges K_core ∧
          ∃ Δ₁ ∈ K_core, ∃ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ ∧
            e ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] ∧
            (e.2, e.1) ∈ [(Δ₂.1, Δ₂.2.1), (Δ₂.2.1, Δ₂.2.2), (Δ₂.2.2, Δ₂.1)] ∧
            (∀ Δ₃ ∈ K_core, (annTriSet Δ₃ ∩ openSegment ℝ e.1 e.2).Nonempty →
              Δ₃ = Δ₁ ∨ Δ₃ = Δ₂) ∧
            (∀ p₀ ∈ segment ℝ e.1 e.2, ∀ p₁ ∈ segment ℝ e.1 e.2, p₀ ≠ p₁ →
              ∀ q₁ ∈ annTriSet Δ₁ \ segment ℝ e.1 e.2,
              ∀ q₂ ∈ annTriSet Δ₂ \ segment ℝ e.1 e.2,
                inner ℝ (crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1))
                  (crossR3 (p₁ - p₀) (q₁ - p₀)) *
                inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1))
                  (crossR3 (p₁ - p₀) (q₂ - p₀)) < 0))))
    (hCoplanarSign : ∀ (A B Q₁ Q₂ N : R3),
      inner ℝ N (B - A) = 0 → inner ℝ N (Q₁ - A) = 0 → inner ℝ N (Q₂ - A) = 0 →
      inner ℝ N (crossR3 (B - A) (Q₁ - A)) ≠ 0 →
      inner ℝ N (crossR3 (B - A) (Q₂ - A)) ≠ 0 →
      annTriSet (A, B, Q₁) ∩ annTriSet (A, B, Q₂) ⊆ segment ℝ A B →
      inner ℝ N (crossR3 (B - A) (Q₁ - A)) *
        inner ℝ N (crossR3 (B - A) (Q₂ - A)) < 0)
    (hTriSubdiv : ∀ Δ ∈ K_core,
      let F₀ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₁ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₂ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let bdryΔ := segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
      (∀ σ ∈ arrRealizable planes_core R_box, arrBary planes_core R_box σ ∈ annTriSet Δ →
        arrClosedFace planes_core R_box σ ⊆ annTriSet Δ ∧
        arrRank planes_core σ ≤ 2 ∧
        (arrBary planes_core R_box σ ∈ bdryΔ → arrRank planes_core σ ≤ 1)) ∧
      annTriSet Δ = (⋃ τ₂ ∈ F₂, arrClosedFace planes_core R_box τ₂) ∧
      (∀ σ ∈ F₀ ∪ F₁, ∃ τ₂ ∈ F₂, arrSignLe σ τ₂) ∧
      (∀ x ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3),
        ∃! ν : ArrSign planes_core.length, ν ∈ F₀ ∧ arrBary planes_core R_box ν = x) ∧
      (∀ p q : R3, (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
        let F₀_seg := F₀.filter (fun σ =>
          @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        let F₁_seg := F₁.filter (fun σ =>
          @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        segment ℝ p q = (⋃ τ₁ ∈ F₁_seg, arrClosedFace planes_core R_box τ₁) ∧
        F₁_seg.card = F₀_seg.card + 1 ∧
        (∀ τ₀ ∈ F₀, arrBary planes_core R_box τ₀ ∈ segment ℝ p q →
          ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁)) ∧
      (∀ τ₁ ∈ F₁,
        (arrBary planes_core R_box τ₁ ∈ bdryΔ →
          (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 1) ∧
        (arrBary planes_core R_box τ₁ ∉ bdryΔ →
          (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 2)))
    (S₀ : List (Fin (arrBuildCombMan3 planes_core R_box chambers_W).n ×
                 Fin (arrBuildCombMan3 planes_core R_box chambers_W).n ×
                 Fin (arrBuildCombMan3 planes_core R_box chambers_W).n))
    (hInj_pos : Function.Injective (arrBuildCombMan3 planes_core R_box chambers_W).pos)
    (hNodup_dTri : (S₀.map dTriFinset).Nodup)
    (hS₀_fwd :
      let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
      let Φ := arrVertOf planes_core R_box chambers_W
      let V_S₀ : Finset (Fin K₀.n) :=
        Finset.univ.filter (fun v =>
          @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
      ∀ τ ∈ S₀, ∃ (u₀ u₁ u₂ : Fin K₀.n) (Δ : AnnTri3),
        Δ ∈ K_core ∧
        arrRank planes_core (Φ u₀) = 0 ∧
        arrRank planes_core (Φ u₁) = 1 ∧
        arrRank planes_core (Φ u₂) = 2 ∧
        arrSignLe (Φ u₀) (Φ u₁) ∧
        arrSignLe (Φ u₁) (Φ u₂) ∧
        u₀ ∈ V_S₀ ∧ u₁ ∈ V_S₀ ∧ u₂ ∈ V_S₀ ∧
        K₀.pos u₂ ∈ annTriSet Δ \
          (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1) ∧
        ((τ = (u₀, u₁, u₂) ∧
            0 < inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
              (crossR3 (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀))) ∨
         (τ = (u₀, u₂, u₁) ∧
            inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
              (crossR3 (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀)) < 0)))
    (hS₀_bwd :
      let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
      let Φ := arrVertOf planes_core R_box chambers_W
      let V_S₀ : Finset (Fin K₀.n) :=
        Finset.univ.filter (fun v =>
          @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
      ∀ u₀ u₁ u₂ : Fin K₀.n,
        arrRank planes_core (Φ u₀) = 0 →
        arrRank planes_core (Φ u₁) = 1 →
        arrRank planes_core (Φ u₂) = 2 →
        arrSignLe (Φ u₀) (Φ u₁) →
        arrSignLe (Φ u₁) (Φ u₂) →
        u₂ ∈ V_S₀ →
        ∃ τ ∈ S₀, dTriFinset τ = {u₀, u₁, u₂})
    (hConform :
      let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
      let S₀' := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
      ∀ t₁ ∈ S₀', ∀ t₂ ∈ S₀',
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) :
    let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
    let S₀' := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
    let G₀ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
        (Classical.propDecidable _))
    let G₁ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
        (Classical.propDecidable _))
    let G₂ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
        (Classical.propDecidable _))
    (annDirEdges S₀').Nodup ∧
    annBdryCarrier S₀' = annBdryCarrier K_core ∧
    annNegTwoChi S₀' = -2 * ((G₀.card : ℤ) - (G₁.card : ℤ) + (G₂.card : ℤ)) :=
by
  
  rcases hPoset with ⟨hLe_refl, hLe_trans, _hLe_anti, _hPtSign, _hMemFace_iff, hSubFace_iff,
    _hFaceProps, _hRankLt, _hLocRelInt, hBaryProps, hRank0, _hRank3, _hBaryOpen, _hDiam,
    hDown, hBetween, hD01, hD02, _hD13, _hD23, hCombBundle⟩
  obtain ⟨hAct_iff, hInj_Φ, hImg_Φ, hPos_v, _hCombRest⟩ := hCombBundle chambers_W hChW_ne hChW_rk3
  clear hCombBundle _hCombRest
  dsimp only at hS₀_fwd hS₀_bwd hConform hPos_v ⊢
  generalize hΦ_def : arrVertOf planes_core R_box chambers_W = Φ at hInj_Φ hImg_Φ hPos_v hS₀_fwd hS₀_bwd
  clear hΦ_def
  revert S₀ hInj_pos hNodup_dTri hConform Φ hInj_Φ hImg_Φ hPos_v hS₀_fwd hS₀_bwd
  generalize hK₀_def : arrBuildCombMan3 planes_core R_box chambers_W = K₀
  clear hK₀_def
  intro S₀ hInj_pos hNodup_dTri hConform Φ hInj_Φ hImg_Φ hPos_v hS₀_fwd hS₀_bwd
  let S₀' := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
  let G₀ := (arrRealizable planes_core R_box).filter (fun σ =>
    @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
      (Classical.propDecidable _))
  let G₁ := (arrRealizable planes_core R_box).filter (fun σ =>
    @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
      (Classical.propDecidable _))
  let G₂ := (arrRealizable planes_core R_box).filter (fun σ =>
    @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
      (Classical.propDecidable _))
  let V_S₀ : Finset (Fin K₀.n) :=
    Finset.univ.filter (fun v =>
      @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
  let G₁_bdry := G₁.filter (fun τ₁ =>
    @decide (∃ e₀ ∈ annBdryEdges K_core, arrBary planes_core R_box τ₁ ∈ openSegment ℝ e₀.1 e₀.2)
      (Classical.propDecidable _))
  let S₂ (τ₁ : ArrSign planes_core.length) : Finset (ArrSign planes_core.length) :=
    G₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))
  let bdryOf (Δ : AnnTri3) : Set R3 :=
    segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
  let triOpen (Δ : AnnTri3) : Set R3 := annTriSet Δ \ bdryOf Δ
  let oriVal (Δ : AnnTri3) (u₀ u₁ u₂ : Fin K₀.n) : ℝ :=
    inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
      (crossR3 (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀))
  let idxEdges (τ : Fin K₀.n × Fin K₀.n × Fin K₀.n) : List (Fin K₀.n × Fin K₀.n) :=
    [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
  let triEdges (τ : Fin K₀.n × Fin K₀.n × Fin K₀.n) : List (R3 × R3) :=
    (idxEdges τ).map (fun p => (K₀.pos p.1, K₀.pos p.2))
  
  have hCrossSkew : ∀ u v : R3, crossR3 v u = - crossR3 u v := by
    clear hChW_ne hChW_rk3 hSubAct hTriNorm hSurfStrata hCoplanarSign
      hTriSubdiv hInj_pos hNodup_dTri hS₀_fwd hS₀_bwd hConform
      hLe_refl hLe_trans hSubFace_iff hBaryProps hRank0 hDown hBetween hD01 hD02
      hAct_iff hInj_Φ hImg_Φ hPos_v
    intro u v
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCrossMid : ∀ p₀ p₀' p₁ p₂ : R3,
      p₁ = (2 : ℝ)⁻¹ • (p₀ + p₀') →
      crossR3 (p₁ - p₀') (p₂ - p₀') = - crossR3 (p₁ - p₀) (p₂ - p₀) := by
    clear hChW_ne hChW_rk3 hSubAct hTriNorm hSurfStrata hCoplanarSign
      hTriSubdiv hInj_pos hNodup_dTri hS₀_fwd hS₀_bwd hConform hCrossSkew
      hLe_refl hLe_trans hSubFace_iff hBaryProps hRank0 hDown hBetween hD01 hD02
      hAct_iff hInj_Φ hImg_Φ hPos_v
    intro p₀ p₀' p₁ p₂ hp₁
    subst hp₁
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hSegOfPairEq : ∀ {a b c d : R3}, ({a, b} : Set R3) = {c, d} →
      segment ℝ a b = segment ℝ c d := by
    intro a b c d hEq
    rw [← convexHull_pair (𝕜 := ℝ), hEq, convexHull_pair (𝕜 := ℝ)]
  have hSideSubBdryAndTri : ∀ (Δ : AnnTri3), bdryOf Δ ⊆ annTriSet Δ ∧
      ∀ e ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)], segment ℝ e.1 e.2 ⊆ bdryOf Δ := by
    clear hChW_ne hChW_rk3 hSubAct hTriNorm hSurfStrata hCoplanarSign
      hTriSubdiv hInj_pos hNodup_dTri hS₀_fwd hS₀_bwd hConform
      hLe_refl hLe_trans hSubFace_iff hBaryProps hRank0 hDown hBetween hD01 hD02
      hAct_iff hInj_Φ hImg_Φ hPos_v
    intro Δ
    have hConvΔ : Convex ℝ (annTriSet Δ) := convex_convexHull ℝ _
    have hv1 : Δ.1 ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp)
    have hv2 : Δ.2.1 ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp)
    have hv3 : Δ.2.2 ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp)
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases hz with (h12 | h23) | h31
      · exact hConvΔ.segment_subset hv1 hv2 h12
      · exact hConvΔ.segment_subset hv2 hv3 h23
      · exact hConvΔ.segment_subset hv3 hv1 h31
    · intro e he z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
  have hVertReal : ∀ v : Fin K₀.n, Φ v ∈ arrRealizable planes_core R_box :=
    fun v => ((hAct_iff (Φ v)).mp (hPos_v v).1).1
  have hBaryPtSign : ∀ σ ∈ arrRealizable planes_core R_box,
      arrPtSign planes_core (arrBary planes_core R_box σ) = σ :=
    fun σ hσ => ((hBaryProps σ hσ).2.2.1).2
  have hInj_bary : ∀ {σ₁ σ₂ : ArrSign planes_core.length},
      σ₁ ∈ arrRealizable planes_core R_box →
      σ₂ ∈ arrRealizable planes_core R_box →
      arrBary planes_core R_box σ₁ = arrBary planes_core R_box σ₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ h₁ h₂ hEq
    rw [← hBaryPtSign σ₁ h₁, ← hBaryPtSign σ₂ h₂, hEq]
  have hBaryInFace : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ arrClosedFace planes_core R_box σ := by
    intro σ hσ
    rw [(hBaryProps σ hσ).2.2.2]
    exact subset_closure (hBaryProps σ hσ).2.2.1
  have hDownTri : ∀ {σ τ : ArrSign planes_core.length} {Δ : AnnTri3},
      Δ ∈ K_core →
      σ ∈ arrRealizable planes_core R_box →
      τ ∈ arrRealizable planes_core R_box →
      arrSignLe σ τ →
      arrBary planes_core R_box τ ∈ annTriSet Δ →
      arrBary planes_core R_box σ ∈ annTriSet Δ := by
    intro σ τ Δ hΔ hσ hτ hle hbτ
    exact ((hTriSubdiv Δ hΔ).1 τ hτ hbτ).1
      (((hSubFace_iff σ hσ τ hτ).mpr hle) (hBaryInFace σ hσ))
  have hDownSurf : ∀ {σ τ : ArrSign planes_core.length},
      σ ∈ arrRealizable planes_core R_box →
      τ ∈ arrRealizable planes_core R_box →
      arrSignLe σ τ →
      arrBary planes_core R_box τ ∈ annSurfCarrier K_core →
      arrBary planes_core R_box σ ∈ annSurfCarrier K_core := by
    rintro σ τ hσ hτ hle ⟨Δ, hΔ, hbτ⟩
    exact ⟨Δ, hΔ, hDownTri hΔ hσ hτ hle hbτ⟩
  have hMemVS₀ : ∀ v : Fin K₀.n,
      v ∈ V_S₀ ↔ arrBary planes_core R_box (Φ v) ∈ annSurfCarrier K_core := by
    intro v
    simp only [V_S₀, Finset.mem_filter, Finset.mem_univ, true_and, @decide_eq_true_eq]
    rw [(hPos_v v).2]
  have hLiftSurf : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ annSurfCarrier K_core →
      ∃ u : Fin K₀.n, Φ u = σ ∧ u ∈ V_S₀ := by
    intro σ hσ hb
    have hact : σ ∈ arrActiveVerts planes_core R_box chambers_W := hSubAct σ hσ hb
    rw [← hImg_Φ] at hact
    rcases Finset.mem_image.mp hact with ⟨u, _, hΦu⟩
    refine ⟨u, hΦu, ?_⟩
    rwa [hMemVS₀, hΦu]
  have hMemVerts0 : ∀ {τ ν : ArrSign planes_core.length},
      ν ∈ arrVerts0 planes_core R_box τ ↔
        ν ∈ arrRealizable planes_core R_box ∧ arrRank planes_core ν = 0 ∧ arrSignLe ν τ := by
    intro τ ν
    exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
  have hMemG₀ : ∀ {σ : ArrSign planes_core.length},
      σ ∈ G₀ ↔ σ ∈ arrRealizable planes_core R_box ∧
        arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core := by
    intro σ
    simp only [G₀, Finset.mem_filter, @decide_eq_true_eq]
  have hMemG₁ : ∀ {σ : ArrSign planes_core.length},
      σ ∈ G₁ ↔ σ ∈ arrRealizable planes_core R_box ∧
        arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core := by
    intro σ
    simp only [G₁, Finset.mem_filter, @decide_eq_true_eq]
  have hMemG₂ : ∀ {σ : ArrSign planes_core.length},
      σ ∈ G₂ ↔ σ ∈ arrRealizable planes_core R_box ∧
        arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core := by
    intro σ
    simp only [G₂, Finset.mem_filter, @decide_eq_true_eq]
  have hMemG₁_bdry : ∀ {τ₁ : ArrSign planes_core.length},
      τ₁ ∈ G₁_bdry ↔ τ₁ ∈ G₁ ∧
        ∃ e₀ ∈ annBdryEdges K_core, arrBary planes_core R_box τ₁ ∈ openSegment ℝ e₀.1 e₀.2 := by
    intro τ₁
    simp only [G₁_bdry, Finset.mem_filter, @decide_eq_true_eq]
  have hMemS₂ : ∀ {τ₁ τ₂ : ArrSign planes_core.length},
      τ₂ ∈ S₂ τ₁ ↔ τ₂ ∈ G₂ ∧ arrSignLe τ₁ τ₂ := by
    intro τ₁ τ₂
    simp only [S₂, Finset.mem_filter, @decide_eq_true_eq]
  have hRepEqBary : ∀ ν ∈ arrRealizable planes_core R_box, arrRank planes_core ν = 0 →
      arrRepPt planes_core R_box ν = arrBary planes_core R_box ν := by
    intro ν hν hrk0
    have hRelSingleton : arrRelInt planes_core R_box ν = {arrBary planes_core R_box ν} :=
      (hRank0 ν hν hrk0).1
    have hne : (arrRelInt planes_core R_box ν).Nonempty := by
      rw [hRelSingleton]
      exact Set.singleton_nonempty _
    have hmem : arrRepPt planes_core R_box ν ∈ arrRelInt planes_core R_box ν := by
      unfold arrRepPt
      split_ifs
      exact Classical.choose_spec hne
    rwa [hRelSingleton, Set.mem_singleton_iff] at hmem
  have hRank1Pair : ∀ τ₁ ∈ arrRealizable planes_core R_box, arrRank planes_core τ₁ = 1 →
      ∃ τ₀ τ₀' : ArrSign planes_core.length,
        τ₀ ≠ τ₀' ∧
        arrVerts0 planes_core R_box τ₁ = {τ₀, τ₀'} ∧
        arrClosedFace planes_core R_box τ₁ =
          segment ℝ (arrBary planes_core R_box τ₀) (arrBary planes_core R_box τ₀') ∧
        arrBary planes_core R_box τ₁ =
          (2 : ℝ)⁻¹ • (arrBary planes_core R_box τ₀ + arrBary planes_core R_box τ₀') := by
    intro τ₁ hτ₁ hrk1
    have hcard2 : (arrVerts0 planes_core R_box τ₁).card = 2 := hD01 τ₁ hτ₁ hrk1
    obtain ⟨τ₀, τ₀', hne, hV0⟩ := Finset.card_eq_two.mp hcard2
    have hτ₀_in : τ₀ ∈ arrVerts0 planes_core R_box τ₁ := by rw [hV0]; simp
    have hτ₀'_in : τ₀' ∈ arrVerts0 planes_core R_box τ₁ := by rw [hV0]; simp
    obtain ⟨hτ₀_real, hrk0_0, _⟩ := hMemVerts0.mp hτ₀_in
    obtain ⟨hτ₀'_real, hrk0_0', _⟩ := hMemVerts0.mp hτ₀'_in
    have hrep0 : arrRepPt planes_core R_box τ₀ = arrBary planes_core R_box τ₀ :=
      hRepEqBary τ₀ hτ₀_real hrk0_0
    have hrep0' : arrRepPt planes_core R_box τ₀' = arrBary planes_core R_box τ₀' :=
      hRepEqBary τ₀' hτ₀'_real hrk0_0'
    refine ⟨τ₀, τ₀', hne, hV0, ?_, ?_⟩
    · rw [(hBaryProps τ₁ hτ₁).2.1, hV0, Finset.coe_insert, Finset.coe_singleton,
        Set.image_pair, hrep0, hrep0', convexHull_pair]
    · conv_lhs => dsimp only [arrBary]
      rw [hcard2, hV0, Finset.sum_pair hne, hrep0, hrep0']
      norm_num
  have hParentTriOpen : ∀ {τ₂ : ArrSign planes_core.length} {Δ : AnnTri3},
      τ₂ ∈ arrRealizable planes_core R_box → arrRank planes_core τ₂ = 2 →
      Δ ∈ K_core → arrBary planes_core R_box τ₂ ∈ annTriSet Δ →
      arrBary planes_core R_box τ₂ ∈ triOpen Δ := by
    intro τ₂ Δ hτ₂ hrk2 hΔ hb
    refine ⟨hb, fun hbd => ?_⟩
    have hle1 : arrRank planes_core τ₂ ≤ 1 := ((hTriSubdiv Δ hΔ).1 τ₂ hτ₂ hb).2.2 hbd
    omega
  have hParentTriUniq : ∀ {τ₂ : ArrSign planes_core.length} {Δ₁ Δ₂ : AnnTri3},
      τ₂ ∈ arrRealizable planes_core R_box → arrRank planes_core τ₂ = 2 →
      Δ₁ ∈ K_core → Δ₂ ∈ K_core →
      arrBary planes_core R_box τ₂ ∈ annTriSet Δ₁ →
      arrBary planes_core R_box τ₂ ∈ annTriSet Δ₂ → Δ₁ = Δ₂ := by
    intro τ₂ Δ₁ Δ₂ hτ₂ hrk2 hΔ₁ hΔ₂ hb₁ hb₂
    by_contra hne
    exact Set.disjoint_left.mp (hSurfStrata.2.2.1 Δ₁ hΔ₁ Δ₂ hΔ₂ hne).2.2
      (hParentTriOpen hτ₂ hrk2 hΔ₁ hb₁) (hParentTriOpen hτ₂ hrk2 hΔ₂ hb₂)
  
  have hFlagUniq : ∀ {u₀ u₁ u₂ v₀ v₁ v₂ : Fin K₀.n},
      ({u₀, u₁, u₂} : Finset (Fin K₀.n)) = {v₀, v₁, v₂} →
      arrRank planes_core (Φ u₀) = 0 → arrRank planes_core (Φ u₁) = 1 →
      arrRank planes_core (Φ u₂) = 2 →
      arrRank planes_core (Φ v₀) = 0 → arrRank planes_core (Φ v₁) = 1 →
      arrRank planes_core (Φ v₂) = 2 →
      u₀ = v₀ ∧ u₁ = v₁ ∧ u₂ = v₂ := by
    intro u₀ u₁ u₂ v₀ v₁ v₂ hEq hu0 hu1 hu2 hv0 hv1 hv2
    have hm0 : u₀ ∈ ({v₀, v₁, v₂} : Finset (Fin K₀.n)) := by rw [← hEq]; simp
    have hm1 : u₁ ∈ ({v₀, v₁, v₂} : Finset (Fin K₀.n)) := by rw [← hEq]; simp
    have hm2 : u₂ ∈ ({v₀, v₁, v₂} : Finset (Fin K₀.n)) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
    refine ⟨?_, ?_, ?_⟩
    · rcases hm0 with rfl | rfl | rfl <;> omega
    · rcases hm1 with rfl | rfl | rfl <;> omega
    · rcases hm2 with rfl | rfl | rfl <;> omega
  have hIdxEdgeParity : ∀ {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n} {u₀ u₁ u₂ a b : Fin K₀.n}
      {S : ℝ},
      arrRank planes_core (Φ u₀) = 0 →
      arrRank planes_core (Φ u₁) = 1 →
      arrRank planes_core (Φ u₂) = 2 →
      ((τ = (u₀, u₁, u₂) ∧ 0 < S) ∨ (τ = (u₀, u₂, u₁) ∧ S < 0)) →
      (a, b) ∈ idxEdges τ →
      a ∈ ({u₀, u₁, u₂} : Finset (Fin K₀.n)) ∧
      b ∈ ({u₀, u₁, u₂} : Finset (Fin K₀.n)) ∧
      arrRank planes_core (Φ a) ≠ arrRank planes_core (Φ b) ∧
      (0 < S ↔ (arrRank planes_core (Φ a) + 1) % 3 = arrRank planes_core (Φ b)) := by
    intro τ u₀ u₁ u₂ a b S hu0 hu1 hu2 hori hab
    rcases hori with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
    · simp only [idxEdges, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with hab | hab | hab <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      · refine ⟨by simp, by simp, by omega, ⟨fun _ => by omega, fun _ => hpos⟩⟩
      · refine ⟨by simp, by simp, by omega, ⟨fun _ => by omega, fun _ => hpos⟩⟩
      · refine ⟨by simp, by simp, by omega, ⟨fun _ => by omega, fun _ => hpos⟩⟩
    · simp only [idxEdges, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with hab | hab | hab <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      · refine ⟨by simp, by simp, by omega, ⟨fun h => by linarith, fun h => by omega⟩⟩
      · refine ⟨by simp, by simp, by omega, ⟨fun h => by linarith, fun h => by omega⟩⟩
      · refine ⟨by simp, by simp, by omega, ⟨fun h => by linarith, fun h => by omega⟩⟩
  have hPartnerRev : ∀ {τ_a τ_b : Fin K₀.n × Fin K₀.n × Fin K₀.n}
      {u₀ u₁ u₂ v₀ v₁ v₂ a b : Fin K₀.n} {S_a S_b : ℝ},
      arrRank planes_core (Φ u₀) = 0 → arrRank planes_core (Φ u₁) = 1 →
      arrRank planes_core (Φ u₂) = 2 →
      arrRank planes_core (Φ v₀) = 0 → arrRank planes_core (Φ v₁) = 1 →
      arrRank planes_core (Φ v₂) = 2 →
      ((τ_a = (u₀, u₁, u₂) ∧ 0 < S_a) ∨ (τ_a = (u₀, u₂, u₁) ∧ S_a < 0)) →
      ((τ_b = (v₀, v₁, v₂) ∧ 0 < S_b) ∨ (τ_b = (v₀, v₂, v₁) ∧ S_b < 0)) →
      (a, b) ∈ idxEdges τ_a →
      a ∈ ({v₀, v₁, v₂} : Finset (Fin K₀.n)) →
      b ∈ ({v₀, v₁, v₂} : Finset (Fin K₀.n)) →
      S_a * S_b < 0 →
      (b, a) ∈ idxEdges τ_b := by
    intro τ_a τ_b u₀ u₁ u₂ v₀ v₁ v₂ a b S_a S_b
      hu0 hu1 hu2 hv0 hv1 hv2 hori_a hori_b hab ha_vb hb_vb hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_vb hb_vb
    rcases hori_a with ⟨rfl, hpos_a⟩ | ⟨rfl, hneg_a⟩
    · have hori_b_neg : τ_b = (v₀, v₂, v₁) := by
        rcases hori_b with ⟨_, hpos_b⟩ | ⟨hEq, _⟩
        · linarith [mul_pos hpos_a hpos_b]
        · exact hEq
      subst hori_b_neg
      simp only [idxEdges, List.mem_cons, List.not_mem_nil, or_false] at hab ⊢
      rcases hab with hab | hab | hab <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab.symm
      · have ha' : u₀ = v₀ := by rcases ha_vb with rfl | rfl | rfl <;> omega
        have hb' : u₁ = v₁ := by rcases hb_vb with rfl | rfl | rfl <;> omega
        subst ha' hb'; exact Or.inr (Or.inr rfl)
      · have ha' : u₁ = v₁ := by rcases ha_vb with rfl | rfl | rfl <;> omega
        have hb' : u₂ = v₂ := by rcases hb_vb with rfl | rfl | rfl <;> omega
        subst ha' hb'; exact Or.inr (Or.inl rfl)
      · have ha' : u₂ = v₂ := by rcases ha_vb with rfl | rfl | rfl <;> omega
        have hb' : u₀ = v₀ := by rcases hb_vb with rfl | rfl | rfl <;> omega
        subst ha' hb'; exact Or.inl rfl
    · have hori_b_pos : τ_b = (v₀, v₁, v₂) := by
        rcases hori_b with ⟨hEq, _⟩ | ⟨_, hneg_b⟩
        · exact hEq
        · linarith [mul_pos_of_neg_of_neg hneg_a hneg_b]
      subst hori_b_pos
      simp only [idxEdges, List.mem_cons, List.not_mem_nil, or_false] at hab ⊢
      rcases hab with hab | hab | hab <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab.symm
      · have ha' : u₀ = v₀ := by rcases ha_vb with rfl | rfl | rfl <;> omega
        have hb' : u₂ = v₂ := by rcases hb_vb with rfl | rfl | rfl <;> omega
        subst ha' hb'; exact Or.inr (Or.inr rfl)
      · have ha' : u₂ = v₂ := by rcases ha_vb with rfl | rfl | rfl <;> omega
        have hb' : u₁ = v₁ := by rcases hb_vb with rfl | rfl | rfl <;> omega
        subst ha' hb'; exact Or.inr (Or.inl rfl)
      · have ha' : u₁ = v₁ := by rcases ha_vb with rfl | rfl | rfl <;> omega
        have hb' : u₀ = v₀ := by rcases hb_vb with rfl | rfl | rfl <;> omega
        subst ha' hb'; exact Or.inl rfl
  have hCoplanarHelper : ∀ {τ_a τ_b : Fin K₀.n × Fin K₀.n × Fin K₀.n}
      {a b q₁ q₂ : Fin K₀.n} {Δ : AnnTri3},
      τ_a ∈ S₀ → τ_b ∈ S₀ → Δ ∈ K_core →
      q₁ ≠ q₂ →
      a ∉ ({q₁, q₂} : Set (Fin K₀.n)) →
      b ∉ ({q₁, q₂} : Set (Fin K₀.n)) →
      ({τ_a.1, τ_a.2.1, τ_a.2.2} : Set (Fin K₀.n)) = {a, b, q₁} →
      ({τ_b.1, τ_b.2.1, τ_b.2.2} : Set (Fin K₀.n)) = {a, b, q₂} →
      K₀.pos a ∈ annTriSet Δ → K₀.pos b ∈ annTriSet Δ →
      K₀.pos q₁ ∈ annTriSet Δ → K₀.pos q₂ ∈ annTriSet Δ →
      inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
        (crossR3 (K₀.pos b - K₀.pos a) (K₀.pos q₁ - K₀.pos a)) ≠ 0 →
      inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
        (crossR3 (K₀.pos b - K₀.pos a) (K₀.pos q₂ - K₀.pos a)) ≠ 0 →
      inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
        (crossR3 (K₀.pos b - K₀.pos a) (K₀.pos q₁ - K₀.pos a)) *
      inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1))
        (crossR3 (K₀.pos b - K₀.pos a) (K₀.pos q₂ - K₀.pos a)) < 0 := by
    intro τ_a τ_b a b q₁ q₂ Δ hτ_a hτ_b hΔ hq_ne ha_not hb_not hSet_a hSet_b
      hpa hpb hpq₁ hpq₂ hnz₁ hnz₂
    let N := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
    have hNormEq := (hTriNorm Δ hΔ).2
    have hOrth : ∀ y ∈ annTriSet Δ, inner ℝ N (y - K₀.pos a) = 0 := by
      intro y hy
      rw [inner_sub_right, hNormEq y hy, hNormEq (K₀.pos a) hpa, sub_self]
    let t_a : AnnTri3 := (K₀.pos τ_a.1, K₀.pos τ_a.2.1, K₀.pos τ_a.2.2)
    let t_b : AnnTri3 := (K₀.pos τ_b.1, K₀.pos τ_b.2.1, K₀.pos τ_b.2.2)
    have ht_a_mem : t_a ∈ S₀' := List.mem_map_of_mem hτ_a
    have ht_b_mem : t_b ∈ S₀' := List.mem_map_of_mem hτ_b
    have hVertSet_a : ({t_a.1, t_a.2.1, t_a.2.2} : Set R3) =
        {K₀.pos a, K₀.pos b, K₀.pos q₁} := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ K₀.pos '' ({τ_a.1, τ_a.2.1, τ_a.2.2} : Set (Fin K₀.n)) := by
          rcases hx with rfl | rfl | rfl
          · exact ⟨τ_a.1, by simp, rfl⟩
          · exact ⟨τ_a.2.1, by simp, rfl⟩
          · exact ⟨τ_a.2.2, by simp, rfl⟩
        rw [hSet_a] at hx'
        rcases hx' with ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
      · intro hx
        have hx' : x ∈ K₀.pos '' ({a, b, q₁} : Set (Fin K₀.n)) := by
          rcases hx with rfl | rfl | rfl
          · exact ⟨a, by simp, rfl⟩
          · exact ⟨b, by simp, rfl⟩
          · exact ⟨q₁, by simp, rfl⟩
        rw [← hSet_a] at hx'
        rcases hx' with ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp [t_a]
    have hVertSet_b : ({t_b.1, t_b.2.1, t_b.2.2} : Set R3) =
        {K₀.pos a, K₀.pos b, K₀.pos q₂} := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ K₀.pos '' ({τ_b.1, τ_b.2.1, τ_b.2.2} : Set (Fin K₀.n)) := by
          rcases hx with rfl | rfl | rfl
          · exact ⟨τ_b.1, by simp, rfl⟩
          · exact ⟨τ_b.2.1, by simp, rfl⟩
          · exact ⟨τ_b.2.2, by simp, rfl⟩
        rw [hSet_b] at hx'
        rcases hx' with ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
      · intro hx
        have hx' : x ∈ K₀.pos '' ({a, b, q₂} : Set (Fin K₀.n)) := by
          rcases hx with rfl | rfl | rfl
          · exact ⟨a, by simp, rfl⟩
          · exact ⟨b, by simp, rfl⟩
          · exact ⟨q₂, by simp, rfl⟩
        rw [← hSet_b] at hx'
        rcases hx' with ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp [t_b]
    have hInterSub : annTriSet (K₀.pos a, K₀.pos b, K₀.pos q₁) ∩
        annTriSet (K₀.pos a, K₀.pos b, K₀.pos q₂) ⊆ segment ℝ (K₀.pos a) (K₀.pos b) := by
      have hEqA : annTriSet (K₀.pos a, K₀.pos b, K₀.pos q₁) = annTriSet t_a := by
        unfold annTriSet; rw [hVertSet_a]
      have hEqB : annTriSet (K₀.pos a, K₀.pos b, K₀.pos q₂) = annTriSet t_b := by
        unfold annTriSet; rw [hVertSet_b]
      rw [hEqA, hEqB, hConform t_a ht_a_mem t_b ht_b_mem, hVertSet_a, hVertSet_b]
      refine convexHull_min ?_ (convex_segment _ _)
      rintro x ⟨hx₁, hx₂⟩
      rcases hx₁ with rfl | rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
      · rcases hx₂ with h1 | h2 | h3
        · exact False.elim (ha_not (Or.inl (hInj_pos h1.symm)))
        · exact False.elim (hb_not (Or.inl (hInj_pos h2.symm)))
        · exact False.elim (hq_ne (hInj_pos h3))
    exact hCoplanarSign (K₀.pos a) (K₀.pos b) (K₀.pos q₁) (K₀.pos q₂) N
      (hOrth _ hpb) (hOrth _ hpq₁) (hOrth _ hpq₂) hnz₁ hnz₂ hInterSub
  
  have hOpp12 : ∀ {u₀ v₀ u₁ u₂ : Fin K₀.n} {Δ_a Δ_b : AnnTri3},
      u₀ ≠ v₀ → Δ_a ∈ K_core → Δ_b ∈ K_core →
      arrRank planes_core (Φ u₀) = 0 → arrRank planes_core (Φ v₀) = 0 →
      arrRank planes_core (Φ u₁) = 1 → arrRank planes_core (Φ u₂) = 2 →
      arrSignLe (Φ u₀) (Φ u₁) → arrSignLe (Φ v₀) (Φ u₁) →
      K₀.pos u₂ ∈ annTriSet Δ_a → K₀.pos u₂ ∈ annTriSet Δ_b →
      oriVal Δ_a u₀ u₁ u₂ ≠ 0 →
      oriVal Δ_a u₀ u₁ u₂ * oriVal Δ_b v₀ u₁ u₂ < 0 := by
    intro u₀ v₀ u₁ u₂ Δ_a Δ_b huv₀ hΔ_a hΔ_b hrk0_u hrk0_v hrk1 hrk2 hle_u hle_v hpu2_a hpu2_b hnz
    have hb2_a : arrBary planes_core R_box (Φ u₂) ∈ annTriSet Δ_a := (hPos_v u₂).2 ▸ hpu2_a
    have hb2_b : arrBary planes_core R_box (Φ u₂) ∈ annTriSet Δ_b := (hPos_v u₂).2 ▸ hpu2_b
    have hΔ_eq : Δ_b = Δ_a := hParentTriUniq (hVertReal u₂) hrk2 hΔ_b hΔ_a hb2_b hb2_a
    subst Δ_b
    obtain ⟨τ₀, τ₀', hne_pair, hV0_eq, _, hMid⟩ := hRank1Pair (Φ u₁) (hVertReal u₁) hrk1
    have hu0_mem : Φ u₀ ∈ arrVerts0 planes_core R_box (Φ u₁) :=
      hMemVerts0.mpr ⟨hVertReal u₀, hrk0_u, hle_u⟩
    have hv0_mem : Φ v₀ ∈ arrVerts0 planes_core R_box (Φ u₁) :=
      hMemVerts0.mpr ⟨hVertReal v₀, hrk0_v, hle_v⟩
    have hΦ_ne : Φ u₀ ≠ Φ v₀ := fun h => huv₀ (hInj_Φ h)
    have hSubPair : ({Φ u₀, Φ v₀} : Finset (ArrSign planes_core.length)) ⊆
        arrVerts0 planes_core R_box (Φ u₁) := by
      intro σ hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl <;> assumption
    have hPairEq : ({Φ u₀, Φ v₀} : Finset (ArrSign planes_core.length)) =
        arrVerts0 planes_core R_box (Φ u₁) := by
      refine Finset.eq_of_subset_of_card_le hSubPair ?_
      rw [hD01 (Φ u₁) (hVertReal u₁) hrk1, Finset.card_pair hΦ_ne]
    have hMid_uv : K₀.pos u₁ = (2 : ℝ)⁻¹ • (K₀.pos u₀ + K₀.pos v₀) := by
      have hV0_uv : arrVerts0 planes_core R_box (Φ u₁) = {Φ u₀, Φ v₀} := hPairEq.symm
      rw [(hPos_v u₁).2, (hPos_v u₀).2, (hPos_v v₀).2]
      conv_lhs => dsimp only [arrBary]
      rw [hD01 (Φ u₁) (hVertReal u₁) hrk1, hV0_uv, Finset.sum_pair hΦ_ne,
        hRepEqBary (Φ u₀) (hVertReal u₀) hrk0_u, hRepEqBary (Φ v₀) (hVertReal v₀) hrk0_v]
      norm_num
    have hNegVal : oriVal Δ_a v₀ u₁ u₂ = - oriVal Δ_a u₀ u₁ u₂ := by
      dsimp only [oriVal]
      rw [hCrossMid (K₀.pos u₀) (K₀.pos v₀) (K₀.pos u₁) (K₀.pos u₂) hMid_uv, inner_neg_right]
    rw [hNegVal]
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · nlinarith
    · nlinarith
  
  have hOpp02 : ∀ {τ_a τ_b : Fin K₀.n × Fin K₀.n × Fin K₀.n}
      {u₀ u₁ v₁ u₂ : Fin K₀.n} {Δ_a Δ_b : AnnTri3},
      τ_a ∈ S₀ → τ_b ∈ S₀ → u₁ ≠ v₁ → Δ_a ∈ K_core → Δ_b ∈ K_core →
      arrRank planes_core (Φ u₀) = 0 → arrRank planes_core (Φ u₁) = 1 →
      arrRank planes_core (Φ v₁) = 1 → arrRank planes_core (Φ u₂) = 2 →
      arrSignLe (Φ u₀) (Φ u₁) → arrSignLe (Φ u₁) (Φ u₂) → arrSignLe (Φ v₁) (Φ u₂) →
      ({τ_a.1, τ_a.2.1, τ_a.2.2} : Set (Fin K₀.n)) = {u₀, u₂, u₁} →
      ({τ_b.1, τ_b.2.1, τ_b.2.2} : Set (Fin K₀.n)) = {u₀, u₂, v₁} →
      K₀.pos u₂ ∈ annTriSet Δ_a → K₀.pos u₂ ∈ annTriSet Δ_b →
      oriVal Δ_a u₀ u₁ u₂ ≠ 0 → oriVal Δ_b u₀ v₁ u₂ ≠ 0 →
      oriVal Δ_a u₀ u₁ u₂ * oriVal Δ_b u₀ v₁ u₂ < 0 := by
    intro τ_a τ_b u₀ u₁ v₁ u₂ Δ_a Δ_b hτ_a hτ_b huv₁ hΔ_a hΔ_b
      hrk0 hrk1_u hrk1_v hrk2 hle01_u hle12_u hle12_v hSet_a hSet_b hpu2_a hpu2_b hnz_a hnz_b
    have hb2_a : arrBary planes_core R_box (Φ u₂) ∈ annTriSet Δ_a := (hPos_v u₂).2 ▸ hpu2_a
    have hb2_b : arrBary planes_core R_box (Φ u₂) ∈ annTriSet Δ_b := (hPos_v u₂).2 ▸ hpu2_b
    have hΔ_eq : Δ_b = Δ_a := hParentTriUniq (hVertReal u₂) hrk2 hΔ_b hΔ_a hb2_b hb2_a
    subst Δ_b
    have hp1_u : K₀.pos u₁ ∈ annTriSet Δ_a := by
      rw [(hPos_v u₁).2]; exact hDownTri hΔ_a (hVertReal u₁) (hVertReal u₂) hle12_u hb2_a
    have hp1_v : K₀.pos v₁ ∈ annTriSet Δ_a := by
      rw [(hPos_v v₁).2]; exact hDownTri hΔ_a (hVertReal v₁) (hVertReal u₂) hle12_v hb2_a
    have hp0 : K₀.pos u₀ ∈ annTriSet Δ_a := by
      rw [(hPos_v u₀).2]
      exact hDownTri hΔ_a (hVertReal u₀) (hVertReal u₂) (hLe_trans _ _ _ hle01_u hle12_u) hb2_a
    have hu0_not : u₀ ∉ ({u₁, v₁} : Set (Fin K₀.n)) := by
      rintro (rfl | rfl) <;> omega
    have hu2_not : u₂ ∉ ({u₁, v₁} : Set (Fin K₀.n)) := by
      rintro (rfl | rfl) <;> omega
    have hSkewA : inner ℝ (crossR3 (Δ_a.2.1 - Δ_a.1) (Δ_a.2.2 - Δ_a.1))
        (crossR3 (K₀.pos u₂ - K₀.pos u₀) (K₀.pos u₁ - K₀.pos u₀)) = - oriVal Δ_a u₀ u₁ u₂ := by
      dsimp only [oriVal]
      rw [hCrossSkew (K₀.pos u₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀), inner_neg_right]
    have hSkewB : inner ℝ (crossR3 (Δ_a.2.1 - Δ_a.1) (Δ_a.2.2 - Δ_a.1))
        (crossR3 (K₀.pos u₂ - K₀.pos u₀) (K₀.pos v₁ - K₀.pos u₀)) = - oriVal Δ_a u₀ v₁ u₂ := by
      dsimp only [oriVal]
      rw [hCrossSkew (K₀.pos v₁ - K₀.pos u₀) (K₀.pos u₂ - K₀.pos u₀), inner_neg_right]
    have hProd := hCoplanarHelper hτ_a hτ_b hΔ_a huv₁ hu0_not hu2_not hSet_a hSet_b
      hp0 hpu2_a hp1_u hp1_v
      (by rw [hSkewA]; exact neg_ne_zero.mpr hnz_a)
      (by rw [hSkewB]; exact neg_ne_zero.mpr hnz_b)
    rw [hSkewA, hSkewB, neg_mul_neg] at hProd
    exact hProd
  
  have hG₁_not_vert : ∀ τ₁ ∈ G₁, arrBary planes_core R_box τ₁ ∉ annSurfVerts K_core := by
    intro τ₁ hτ₁ hmem
    obtain ⟨hτ₁_real, hrk1, _⟩ := hMemG₁.mp hτ₁
    unfold annSurfVerts at hmem
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hmem
    rcases hmem with ⟨Δ, hΔ, h_in_list⟩
    have h_in_set : arrBary planes_core R_box τ₁ ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in_list
      rcases h_in_list with h | h | h <;> simp [h]
    obtain ⟨ν, ⟨hν_F₀, hν_eq⟩, _⟩ := (hTriSubdiv Δ hΔ).2.2.2.1 _ h_in_set
    simp only [Finset.mem_filter, @decide_eq_true_eq] at hν_F₀
    have hEq : ν = τ₁ := hInj_bary hν_F₀.1 hτ₁_real hν_eq
    subst hEq
    omega
  have hFib_bdry : ∀ τ₁ ∈ G₁_bdry, (S₂ τ₁).card = 1 := by
    intro τ₁ hτ₁_b
    obtain ⟨hτ₁_G₁, e₀, he₀_bdry, hp₁_open⟩ := hMemG₁_bdry.mp hτ₁_b
    obtain ⟨hτ₁_real, hrk1, _⟩ := hMemG₁.mp hτ₁_G₁
    have he₀_dir : e₀ ∈ annDirEdges K_core := (List.mem_filter.mp he₀_bdry).1
    obtain ⟨Δ, hΔ, he₀_side, hUniqΔ⟩ := (hSurfStrata.2.2.2.2 e₀ he₀_dir).1 he₀_bdry
    have hp₁_bdry : arrBary planes_core R_box τ₁ ∈ bdryOf Δ :=
      (hSideSubBdryAndTri Δ).2 e₀ he₀_side (openSegment_subset_segment ℝ _ _ hp₁_open)
    have hp₁_Δ : arrBary planes_core R_box τ₁ ∈ annTriSet Δ :=
      (hSideSubBdryAndTri Δ).1 hp₁_bdry
    let F₁_Δ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₂_Δ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    have hτ₁_F₁ : τ₁ ∈ F₁_Δ := by
      simp only [F₁_Δ, Finset.mem_filter, @decide_eq_true_eq]
      exact ⟨hτ₁_real, hrk1, hp₁_Δ⟩
    have hS₂_eq : S₂ τ₁ = F₂_Δ.filter (fun τ₂ =>
        @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _)) := by
      ext τ₂
      simp only [hMemS₂, hMemG₂, F₂_Δ, Finset.mem_filter, @decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hτ₂_real, hrk2, Δ', hΔ', hb₂⟩, hle⟩
        have hb₁_Δ' : arrBary planes_core R_box τ₁ ∈ annTriSet Δ' :=
          hDownTri hΔ' hτ₁_real hτ₂_real hle hb₂
        have hEqΔ : Δ' = Δ := hUniqΔ Δ' hΔ' ⟨_, hb₁_Δ', hp₁_open⟩
        subst hEqΔ
        exact ⟨⟨hτ₂_real, hrk2, hb₂⟩, hle⟩
      · rintro ⟨⟨hτ₂_real, hrk2, hb₂⟩, hle⟩
        exact ⟨⟨hτ₂_real, hrk2, Δ, hΔ, hb₂⟩, hle⟩
    rw [hS₂_eq]
    exact ((hTriSubdiv Δ hΔ).2.2.2.2.2 τ₁ hτ₁_F₁).1 hp₁_bdry
  have hG₁_int_props : ∀ τ₁ ∈ G₁, τ₁ ∉ G₁_bdry →
      (S₂ τ₁).card = 2 ∧
      ∀ {τ_a τ_b : Fin K₀.n × Fin K₀.n × Fin K₀.n}
        {u₀ u₁ u₂ v₂ : Fin K₀.n} {Δ_a Δ_b : AnnTri3},
        Φ u₁ = τ₁ → τ_a ∈ S₀ → τ_b ∈ S₀ → u₂ ≠ v₂ →
        Δ_a ∈ K_core → Δ_b ∈ K_core →
        arrRank planes_core (Φ u₀) = 0 →
        arrRank planes_core (Φ u₂) = 2 → arrRank planes_core (Φ v₂) = 2 →
        arrSignLe (Φ u₀) (Φ u₁) → arrSignLe (Φ u₁) (Φ u₂) → arrSignLe (Φ u₁) (Φ v₂) →
        ({τ_a.1, τ_a.2.1, τ_a.2.2} : Set (Fin K₀.n)) = {u₀, u₁, u₂} →
        ({τ_b.1, τ_b.2.1, τ_b.2.2} : Set (Fin K₀.n)) = {u₀, u₁, v₂} →
        K₀.pos u₂ ∈ triOpen Δ_a → K₀.pos v₂ ∈ triOpen Δ_b →
        oriVal Δ_a u₀ u₁ u₂ ≠ 0 → oriVal Δ_b u₀ u₁ v₂ ≠ 0 →
        oriVal Δ_a u₀ u₁ u₂ * oriVal Δ_b u₀ u₁ v₂ < 0 := by
    intro τ₁ hτ₁ hnot_b
    obtain ⟨hτ₁_real, hrk1, hp₁_surf⟩ := hMemG₁.mp hτ₁
    rcases hSurfStrata.2.2.2.1 (arrBary planes_core R_box τ₁) hp₁_surf with
      ⟨hVert, _, _⟩ | ⟨_, ⟨e₀, ⟨he₀_undir, hp₁_open⟩, _⟩, _⟩ | ⟨_, _, ⟨Δ, ⟨hΔ, hp₁_openΔ⟩, _⟩⟩
    · exact False.elim (hG₁_not_vert τ₁ hτ₁ hVert)
    · 
      have he₀_nb : e₀ ∉ annBdryEdges K_core := fun hb =>
        hnot_b (hMemG₁_bdry.mpr ⟨hτ₁, e₀, hb, hp₁_open⟩)
      have he₀_dir : e₀ ∈ annDirEdges K_core := by
        rcases List.mem_append.mp he₀_undir with hb | hf
        · exact False.elim (he₀_nb hb)
        · exact (List.mem_filter.mp hf).1
      obtain ⟨_, Δ₁, hΔ₁, Δ₂, hΔ₂, hΔ₁₂_ne, he₀_side₁, he₀rev_side₂, hOnly12, hCreaseSign⟩ :=
        (hSurfStrata.2.2.2.2 e₀ he₀_dir).2 he₀_nb
      have hp₁_seg : arrBary planes_core R_box τ₁ ∈ segment ℝ e₀.1 e₀.2 :=
        openSegment_subset_segment ℝ _ _ hp₁_open
      have hp₁_bdry₁ : arrBary planes_core R_box τ₁ ∈ bdryOf Δ₁ :=
        (hSideSubBdryAndTri Δ₁).2 e₀ he₀_side₁ hp₁_seg
      have hp₁_Δ₁ : arrBary planes_core R_box τ₁ ∈ annTriSet Δ₁ :=
        (hSideSubBdryAndTri Δ₁).1 hp₁_bdry₁
      have hp₁_seg_rev : arrBary planes_core R_box τ₁ ∈ segment ℝ e₀.2 e₀.1 :=
        segment_symm ℝ e₀.1 e₀.2 ▸ hp₁_seg
      have hp₁_bdry₂ : arrBary planes_core R_box τ₁ ∈ bdryOf Δ₂ :=
        (hSideSubBdryAndTri Δ₂).2 (e₀.2, e₀.1) he₀rev_side₂ hp₁_seg_rev
      have hp₁_Δ₂ : arrBary planes_core R_box τ₁ ∈ annTriSet Δ₂ :=
        (hSideSubBdryAndTri Δ₂).1 hp₁_bdry₂
      let F₁_of (D : AnnTri3) := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet D)
          (Classical.propDecidable _))
      let F₂_of (D : AnnTri3) := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet D)
          (Classical.propDecidable _))
      have hτ₁_F₁_1 : τ₁ ∈ F₁_of Δ₁ := by
        simp only [F₁_of, Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨hτ₁_real, hrk1, hp₁_Δ₁⟩
      have hτ₁_F₁_2 : τ₁ ∈ F₁_of Δ₂ := by
        simp only [F₁_of, Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨hτ₁_real, hrk1, hp₁_Δ₂⟩
      have hCard1_1 : (F₂_of Δ₁ |>.filter (fun τ₂ =>
          @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 1 :=
        ((hTriSubdiv Δ₁ hΔ₁).2.2.2.2.2 τ₁ hτ₁_F₁_1).1 hp₁_bdry₁
      have hCard1_2 : (F₂_of Δ₂ |>.filter (fun τ₂ =>
          @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 1 :=
        ((hTriSubdiv Δ₂ hΔ₂).2.2.2.2.2 τ₁ hτ₁_F₁_2).1 hp₁_bdry₂
      obtain ⟨σ₂_1, hF₂_1_eq⟩ := Finset.card_eq_one.mp hCard1_1
      obtain ⟨σ₂_2, hF₂_2_eq⟩ := Finset.card_eq_one.mp hCard1_2
      have hσ₂_1_in : σ₂_1 ∈ F₂_of Δ₁ ∧ arrSignLe τ₁ σ₂_1 := by
        have hm : σ₂_1 ∈ (F₂_of Δ₁).filter (fun τ₂ =>
            @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _)) := by rw [hF₂_1_eq]; simp
        simpa only [Finset.mem_filter, @decide_eq_true_eq] using hm
      have hσ₂_2_in : σ₂_2 ∈ F₂_of Δ₂ ∧ arrSignLe τ₁ σ₂_2 := by
        have hm : σ₂_2 ∈ (F₂_of Δ₂).filter (fun τ₂ =>
            @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _)) := by rw [hF₂_2_eq]; simp
        simpa only [Finset.mem_filter, @decide_eq_true_eq] using hm
      have hσ₂_1_props : σ₂_1 ∈ arrRealizable planes_core R_box ∧ arrRank planes_core σ₂_1 = 2 ∧
          arrBary planes_core R_box σ₂_1 ∈ annTriSet Δ₁ := by
        simpa only [F₂_of, Finset.mem_filter, @decide_eq_true_eq] using hσ₂_1_in.1
      have hσ₂_2_props : σ₂_2 ∈ arrRealizable planes_core R_box ∧ arrRank planes_core σ₂_2 = 2 ∧
          arrBary planes_core R_box σ₂_2 ∈ annTriSet Δ₂ := by
        simpa only [F₂_of, Finset.mem_filter, @decide_eq_true_eq] using hσ₂_2_in.1
      have hσ_ne : σ₂_1 ≠ σ₂_2 := by
        intro hEq
        subst hEq
        exact hΔ₁₂_ne (hParentTriUniq hσ₂_1_props.1 hσ₂_1_props.2.1 hΔ₁ hΔ₂
          hσ₂_1_props.2.2 hσ₂_2_props.2.2)
      have hS₂_pair : S₂ τ₁ = {σ₂_1, σ₂_2} := by
        ext τ₂
        simp only [hMemS₂, hMemG₂, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hτ₂_real, hrk2, Δ₃, hΔ₃, hb₂⟩, hle⟩
          have hb₁_Δ₃ : arrBary planes_core R_box τ₁ ∈ annTriSet Δ₃ :=
            hDownTri hΔ₃ hτ₁_real hτ₂_real hle hb₂
          rcases hOnly12 Δ₃ hΔ₃ ⟨_, hb₁_Δ₃, hp₁_open⟩ with hEq3 | hEq3 <;> subst Δ₃
          · left
            have hm : τ₂ ∈ (F₂_of Δ₁).filter (fun σ =>
                @decide (arrSignLe τ₁ σ) (Classical.propDecidable _)) := by
              simp only [F₂_of, Finset.mem_filter, @decide_eq_true_eq]
              exact ⟨⟨hτ₂_real, hrk2, hb₂⟩, hle⟩
            rwa [hF₂_1_eq, Finset.mem_singleton] at hm
          · right
            have hm : τ₂ ∈ (F₂_of Δ₂).filter (fun σ =>
                @decide (arrSignLe τ₁ σ) (Classical.propDecidable _)) := by
              simp only [F₂_of, Finset.mem_filter, @decide_eq_true_eq]
              exact ⟨⟨hτ₂_real, hrk2, hb₂⟩, hle⟩
            rwa [hF₂_2_eq, Finset.mem_singleton] at hm
        · rintro (rfl | rfl)
          · exact ⟨⟨hσ₂_1_props.1, hσ₂_1_props.2.1, Δ₁, hΔ₁, hσ₂_1_props.2.2⟩, hσ₂_1_in.2⟩
          · exact ⟨⟨hσ₂_2_props.1, hσ₂_2_props.2.1, Δ₂, hΔ₂, hσ₂_2_props.2.2⟩, hσ₂_2_in.2⟩
      refine ⟨by rw [hS₂_pair, Finset.card_pair hσ_ne], ?_⟩
      intro τ_a τ_b u₀ u₁ u₂ v₂ Δ_a Δ_b hΦu₁ _hτ_a _hτ_b huv₂ hΔ_a hΔ_b
        hrk0 hrk2_u hrk2_v hle01 hle12_u hle12_v _hSet_a _hSet_b hpu2_open hpv2_open _hnz_a _hnz_b
      have hrk1_u : arrRank planes_core (Φ u₁) = 1 := hΦu₁ ▸ hrk1
      have hFaceSubSeg : arrClosedFace planes_core R_box τ₁ ⊆ segment ℝ e₀.1 e₀.2 := by
        have hSegEq := ((hTriSubdiv Δ₁ hΔ₁).2.2.2.2.1 e₀.1 e₀.2 he₀_side₁).1
        rw [hSegEq]
        intro z hz
        refine Set.mem_iUnion₂.mpr ⟨τ₁, ?_, hz⟩
        simp only [Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨⟨hτ₁_real, hrk1, hp₁_Δ₁⟩, hp₁_open⟩
      have hp₀_seg : K₀.pos u₀ ∈ segment ℝ e₀.1 e₀.2 := by
        rw [(hPos_v u₀).2]
        exact hFaceSubSeg (((hSubFace_iff (Φ u₀) (hVertReal u₀) τ₁ hτ₁_real).mpr
          (hΦu₁ ▸ hle01)) (hBaryInFace (Φ u₀) (hVertReal u₀)))
      have hp₁_seg' : K₀.pos u₁ ∈ segment ℝ e₀.1 e₀.2 := by
        rw [(hPos_v u₁).2, hΦu₁]; exact hp₁_seg
      have hp₀₁_ne : K₀.pos u₀ ≠ K₀.pos u₁ := by
        intro hEq; have := hInj_pos hEq; subst this; omega
      have hb₁_a : arrBary planes_core R_box τ₁ ∈ annTriSet Δ_a :=
        hDownTri hΔ_a hτ₁_real (hVertReal u₂) (hΦu₁ ▸ hle12_u) ((hPos_v u₂).2 ▸ hpu2_open.1)
      have hb₁_b : arrBary planes_core R_box τ₁ ∈ annTriSet Δ_b :=
        hDownTri hΔ_b hτ₁_real (hVertReal v₂) (hΦu₁ ▸ hle12_v) ((hPos_v v₂).2 ▸ hpv2_open.1)
      have hΔ_a_or : Δ_a = Δ₁ ∨ Δ_a = Δ₂ := hOnly12 Δ_a hΔ_a ⟨_, hb₁_a, hp₁_open⟩
      have hΔ_b_or : Δ_b = Δ₁ ∨ Δ_b = Δ₂ := hOnly12 Δ_b hΔ_b ⟨_, hb₁_b, hp₁_open⟩
      have hΔ_ab_ne : Δ_a ≠ Δ_b := by
        intro hEq
        subst Δ_b
        have hCard_le1 : ((F₂_of Δ_a).filter (fun σ =>
            @decide (arrSignLe τ₁ σ) (Classical.propDecidable _))).card ≤ 1 := by
          rcases hΔ_a_or with hE | hE <;> subst Δ_a <;> omega
        have hm_u : Φ u₂ ∈ (F₂_of Δ_a).filter (fun σ =>
            @decide (arrSignLe τ₁ σ) (Classical.propDecidable _)) := by
          simp only [F₂_of, Finset.mem_filter, @decide_eq_true_eq]
          exact ⟨⟨hVertReal u₂, hrk2_u, (hPos_v u₂).2 ▸ hpu2_open.1⟩, hΦu₁ ▸ hle12_u⟩
        have hm_v : Φ v₂ ∈ (F₂_of Δ_a).filter (fun σ =>
            @decide (arrSignLe τ₁ σ) (Classical.propDecidable _)) := by
          simp only [F₂_of, Finset.mem_filter, @decide_eq_true_eq]
          exact ⟨⟨hVertReal v₂, hrk2_v, (hPos_v v₂).2 ▸ hpv2_open.1⟩, hΦu₁ ▸ hle12_v⟩
        exact huv₂ (hInj_Φ (Finset.card_le_one.mp hCard_le1 _ hm_u _ hm_v))
      have hNotSeg₁ : ∀ q ∈ triOpen Δ₁, q ∈ annTriSet Δ₁ \ segment ℝ e₀.1 e₀.2 :=
        fun q hq => ⟨hq.1, fun hs => hq.2 ((hSideSubBdryAndTri Δ₁).2 e₀ he₀_side₁ hs)⟩
      have hNotSeg₂ : ∀ q ∈ triOpen Δ₂, q ∈ annTriSet Δ₂ \ segment ℝ e₀.1 e₀.2 := by
        intro q hq
        refine ⟨hq.1, fun hs => hq.2 ?_⟩
        exact (hSideSubBdryAndTri Δ₂).2 (e₀.2, e₀.1) he₀rev_side₂ (segment_symm ℝ e₀.1 e₀.2 ▸ hs)
      rcases hΔ_a_or with hEa | hEa <;> rcases hΔ_b_or with hEb | hEb <;> subst Δ_a <;> subst Δ_b
      · exact False.elim (hΔ_ab_ne rfl)
      · exact hCreaseSign (K₀.pos u₀) hp₀_seg (K₀.pos u₁) hp₁_seg' hp₀₁_ne
          (K₀.pos u₂) (hNotSeg₁ _ hpu2_open) (K₀.pos v₂) (hNotSeg₂ _ hpv2_open)
      · rw [mul_comm]
        exact hCreaseSign (K₀.pos u₀) hp₀_seg (K₀.pos u₁) hp₁_seg' hp₀₁_ne
          (K₀.pos v₂) (hNotSeg₁ _ hpv2_open) (K₀.pos u₂) (hNotSeg₂ _ hpu2_open)
      · exact False.elim (hΔ_ab_ne rfl)
    · 
      let F₁_Δ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₂_Δ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      have hUniqOpenΔ : ∀ Δ' ∈ K_core, arrBary planes_core R_box τ₁ ∈ annTriSet Δ' → Δ' = Δ := by
        intro Δ' hΔ' hb'
        by_contra hne
        exact hp₁_openΔ.2 ((hSurfStrata.2.2.1 Δ hΔ Δ' hΔ' (Ne.symm hne)).2.1 ⟨hp₁_openΔ.1, hb'⟩)
      have hτ₁_F₁ : τ₁ ∈ F₁_Δ := by
        simp only [F₁_Δ, Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨hτ₁_real, hrk1, hp₁_openΔ.1⟩
      have hS₂_eq : S₂ τ₁ = F₂_Δ.filter (fun τ₂ =>
          @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _)) := by
        ext τ₂
        simp only [hMemS₂, hMemG₂, F₂_Δ, Finset.mem_filter, @decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hτ₂_real, hrk2, Δ', hΔ', hb₂⟩, hle⟩
          have hEqΔ : Δ' = Δ := hUniqOpenΔ Δ' hΔ' (hDownTri hΔ' hτ₁_real hτ₂_real hle hb₂)
          subst Δ'
          exact ⟨⟨hτ₂_real, hrk2, hb₂⟩, hle⟩
        · rintro ⟨⟨hτ₂_real, hrk2, hb₂⟩, hle⟩
          exact ⟨⟨hτ₂_real, hrk2, Δ, hΔ, hb₂⟩, hle⟩
      refine ⟨by rw [hS₂_eq]; exact ((hTriSubdiv Δ hΔ).2.2.2.2.2 τ₁ hτ₁_F₁).2 hp₁_openΔ.2, ?_⟩
      intro τ_a τ_b u₀ u₁ u₂ v₂ Δ_a Δ_b hΦu₁ hτ_a hτ_b huv₂ hΔ_a hΔ_b
        hrk0 hrk2_u hrk2_v hle01 hle12_u hle12_v hSet_a hSet_b hpu2_open hpv2_open hnz_a hnz_b
      have hrk1_u : arrRank planes_core (Φ u₁) = 1 := hΦu₁ ▸ hrk1
      have hEq_a : Δ_a = Δ :=
        hUniqOpenΔ Δ_a hΔ_a (hDownTri hΔ_a hτ₁_real (hVertReal u₂) (hΦu₁ ▸ hle12_u)
          ((hPos_v u₂).2 ▸ hpu2_open.1))
      have hEq_b : Δ_b = Δ :=
        hUniqOpenΔ Δ_b hΔ_b (hDownTri hΔ_b hτ₁_real (hVertReal v₂) (hΦu₁ ▸ hle12_v)
          ((hPos_v v₂).2 ▸ hpv2_open.1))
      subst Δ_a; subst Δ_b
      have hp1 : K₀.pos u₁ ∈ annTriSet Δ := by rw [(hPos_v u₁).2, hΦu₁]; exact hp₁_openΔ.1
      have hp0 : K₀.pos u₀ ∈ annTriSet Δ := by
        rw [(hPos_v u₀).2]
        exact hDownTri hΔ (hVertReal u₀) (hVertReal u₁) hle01 ((hPos_v u₁).2 ▸ hp1)
      have hu0_not : u₀ ∉ ({u₂, v₂} : Set (Fin K₀.n)) := by rintro (rfl | rfl) <;> omega
      have hu1_not : u₁ ∉ ({u₂, v₂} : Set (Fin K₀.n)) := by rintro (rfl | rfl) <;> omega
      exact hCoplanarHelper hτ_a hτ_b hΔ huv₂ hu0_not hu1_not hSet_a hSet_b
        hp0 hp1 hpu2_open.1 hpv2_open.1 hnz_a hnz_b
  
  have hTriVertSet : ∀ {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n} {u₀ u₁ u₂ : Fin K₀.n},
      (τ = (u₀, u₁, u₂) ∨ τ = (u₀, u₂, u₁)) →
      dTriFinset τ = {u₀, u₁, u₂} ∧
      ({τ.1, τ.2.1, τ.2.2} : Set (Fin K₀.n)) = {u₀, u₁, u₂} ∧
      ({τ.1, τ.2.1, τ.2.2} : Set (Fin K₀.n)) = {u₀, u₂, u₁} := by
    intro τ u₀ u₁ u₂ hori
    rcases hori with rfl | rfl
    · refine ⟨rfl, rfl, ?_⟩
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · refine ⟨congrArg (insert u₀) (Finset.pair_comm u₂ u₁), ?_, rfl⟩
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  
  have hDirEdgesEq : annDirEdges S₀' = S₀.flatMap triEdges := by
    dsimp only [annDirEdges, S₀', triEdges, idxEdges]
    rw [List.flatMap_map]
    rfl
  have hNodup_dir : (annDirEdges S₀').Nodup := by
    rw [hDirEdgesEq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro τ hτ
      obtain ⟨u₀, u₁, u₂, _Δ, _hΔ, hrk0, hrk1, hrk2, _, _, _, _, _, _, hori⟩ := hS₀_fwd τ hτ
      have hp01 : K₀.pos u₀ ≠ K₀.pos u₁ := fun h => by have := hInj_pos h; subst this; omega
      have hp12 : K₀.pos u₁ ≠ K₀.pos u₂ := fun h => by have := hInj_pos h; subst this; omega
      have hp20 : K₀.pos u₂ ≠ K₀.pos u₀ := fun h => by have := hInj_pos h; subst this; omega
      rcases hori with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · dsimp only [triEdges, idxEdges, List.map]
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, by simp, List.nodup_nil⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
          exact ⟨fun h => hp01 h.1, fun h => hp20.symm h.1⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          exact fun h => hp12 h.1
      · dsimp only [triEdges, idxEdges, List.map]
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, by simp, List.nodup_nil⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
          exact ⟨fun h => hp20.symm h.1, fun h => hp01 h.1⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          exact fun h => hp12.symm h.1
    · have hPw := List.pairwise_map.mp hNodup_dTri
      refine List.Pairwise.imp_of_mem ?_ hPw
      intro τ_a τ_b hτ_a hτ_b hFin_ne e he_a he_b
      rcases List.mem_map.mp he_a with ⟨⟨a, b⟩, hab_a, rfl⟩
      have hab_b : (a, b) ∈ idxEdges τ_b := by
        rcases List.mem_map.mp he_b with ⟨⟨a', b'⟩, hab', hEq⟩
        obtain ⟨ha, hb⟩ := Prod.mk.inj hEq
        dsimp only at ha hb
        rwa [hInj_pos ha, hInj_pos hb] at hab'
      obtain ⟨u₀, u₁, u₂, Δ_a, hΔ_a, hrk0_u, hrk1_u, hrk2_u, hle01_u, hle12_u,
        _, hu1_VS, hu2_VS, hopen_a, hori_a⟩ := hS₀_fwd τ_a hτ_a
      obtain ⟨v₀, v₁, v₂, Δ_b, hΔ_b, hrk0_v, hrk1_v, hrk2_v, hle01_v, hle12_v,
        _, _, _, hopen_b, hori_b⟩ := hS₀_fwd τ_b hτ_b
      have hSet_a := hTriVertSet (hori_a.imp And.left And.left)
      have hSet_b := hTriVertSet (hori_b.imp And.left And.left)
      have hPar_a := hIdxEdgeParity hrk0_u hrk1_u hrk2_u hori_a hab_a
      have hPar_b := hIdxEdgeParity hrk0_v hrk1_v hrk2_v hori_b hab_b
      have hnz_a : oriVal Δ_a u₀ u₁ u₂ ≠ 0 := by
        rcases hori_a with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have hnz_b : oriVal Δ_b v₀ v₁ v₂ ≠ 0 := by
        rcases hori_b with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have hSameSign : 0 < oriVal Δ_a u₀ u₁ u₂ * oriVal Δ_b v₀ v₁ v₂ := by
        rcases hori_a with ⟨_, hpos_a⟩ | ⟨_, hneg_a⟩
        · have hpos_b : 0 < oriVal Δ_b v₀ v₁ v₂ := hPar_b.2.2.2.mpr (hPar_a.2.2.2.mp hpos_a)
          exact mul_pos hpos_a hpos_b
        · have hnot_pos_b : ¬ (0 < oriVal Δ_b v₀ v₁ v₂) := fun hpos_b =>
            by linarith [hPar_a.2.2.2.mpr (hPar_b.2.2.2.mp hpos_b)]
          have hneg_b : oriVal Δ_b v₀ v₁ v₂ < 0 := lt_of_le_of_ne (le_of_not_gt hnot_pos_b) hnz_b
          exact mul_pos_of_neg_of_neg hneg_a hneg_b
      have ha_u := hPar_a.1; have hb_u := hPar_a.2.1; have hrk_ab := hPar_a.2.2.1
      have ha_v := hPar_b.1; have hb_v := hPar_b.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_u hb_u ha_v hb_v
      
      have hOppSign : oriVal Δ_a u₀ u₁ u₂ * oriVal Δ_b v₀ v₁ v₂ < 0 := by
        by_cases h0_in : arrRank planes_core (Φ a) = 0 ∨ arrRank planes_core (Φ b) = 0
        · have huv0 : u₀ = v₀ := by
            rcases h0_in with h0 | h0
            · have ha1 : a = u₀ := by rcases ha_u with rfl | rfl | rfl <;> omega
              have ha2 : a = v₀ := by rcases ha_v with rfl | rfl | rfl <;> omega
              exact ha1.symm.trans ha2
            · have hb1 : b = u₀ := by rcases hb_u with rfl | rfl | rfl <;> omega
              have hb2 : b = v₀ := by rcases hb_v with rfl | rfl | rfl <;> omega
              exact hb1.symm.trans hb2
          subst huv0
          by_cases h1_in : arrRank planes_core (Φ a) = 1 ∨ arrRank planes_core (Φ b) = 1
          · 
            have huv1 : u₁ = v₁ := by
              rcases h1_in with h1 | h1
              · have ha1 : a = u₁ := by rcases ha_u with rfl | rfl | rfl <;> omega
                have ha2 : a = v₁ := by rcases ha_v with rfl | rfl | rfl <;> omega
                exact ha1.symm.trans ha2
              · have hb1 : b = u₁ := by rcases hb_u with rfl | rfl | rfl <;> omega
                have hb2 : b = v₁ := by rcases hb_v with rfl | rfl | rfl <;> omega
                exact hb1.symm.trans hb2
            subst huv1
            have huv2_ne : u₂ ≠ v₂ := fun h => by
              subst h; exact hFin_ne (hSet_a.1.trans hSet_b.1.symm)
            have hΦu₁_G₁ : Φ u₁ ∈ G₁ :=
              hMemG₁.mpr ⟨hVertReal u₁, hrk1_u, (hMemVS₀ u₁).mp hu1_VS⟩
            have hΦu₁_not_b : Φ u₁ ∉ G₁_bdry := by
              intro hb_mem
              have hCard1 := hFib_bdry (Φ u₁) hb_mem
              have hm_u : Φ u₂ ∈ S₂ (Φ u₁) := hMemS₂.mpr
                ⟨hMemG₂.mpr ⟨hVertReal u₂, hrk2_u, (hMemVS₀ u₂).mp hu2_VS⟩, hle12_u⟩
              have hm_v : Φ v₂ ∈ S₂ (Φ u₁) := by
                refine hMemS₂.mpr ⟨hMemG₂.mpr ⟨hVertReal v₂, hrk2_v, ?_⟩, hle12_v⟩
                exact ⟨Δ_b, hΔ_b, (hPos_v v₂).2 ▸ hopen_b.1⟩
              exact huv2_ne (hInj_Φ (Finset.card_le_one.mp (le_of_eq hCard1) _ hm_u _ hm_v))
            exact (hG₁_int_props (Φ u₁) hΦu₁_G₁ hΦu₁_not_b).2 rfl hτ_a hτ_b huv2_ne hΔ_a hΔ_b
              hrk0_u hrk2_u hrk2_v hle01_u hle12_u hle12_v
              hSet_a.2.1 hSet_b.2.1 hopen_a hopen_b hnz_a hnz_b
          · 
            have h2_in : arrRank planes_core (Φ a) = 2 ∨ arrRank planes_core (Φ b) = 2 := by
              rcases ha_u with rfl | rfl | rfl <;> rcases hb_u with rfl | rfl | rfl <;> omega
            have huv2 : u₂ = v₂ := by
              rcases h2_in with h2 | h2
              · have ha1 : a = u₂ := by rcases ha_u with rfl | rfl | rfl <;> omega
                have ha2 : a = v₂ := by rcases ha_v with rfl | rfl | rfl <;> omega
                exact ha1.symm.trans ha2
              · have hb1 : b = u₂ := by rcases hb_u with rfl | rfl | rfl <;> omega
                have hb2 : b = v₂ := by rcases hb_v with rfl | rfl | rfl <;> omega
                exact hb1.symm.trans hb2
            subst huv2
            have huv1_ne : u₁ ≠ v₁ := fun h => by
              subst h; exact hFin_ne (hSet_a.1.trans hSet_b.1.symm)
            exact hOpp02 hτ_a hτ_b huv1_ne hΔ_a hΔ_b hrk0_u hrk1_u hrk1_v hrk2_u
              hle01_u hle12_u hle12_v hSet_a.2.2 hSet_b.2.2 hopen_a.1 hopen_b.1 hnz_a hnz_b
        · 
          have h12 : (arrRank planes_core (Φ a) = 1 ∧ arrRank planes_core (Φ b) = 2) ∨
              (arrRank planes_core (Φ a) = 2 ∧ arrRank planes_core (Φ b) = 1) := by
            rcases ha_u with rfl | rfl | rfl <;> rcases hb_u with rfl | rfl | rfl <;> omega
          have huv12 : u₁ = v₁ ∧ u₂ = v₂ := by
            rcases h12 with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · refine ⟨?_, ?_⟩
              · have ha1 : a = u₁ := by rcases ha_u with rfl | rfl | rfl <;> omega
                have ha2 : a = v₁ := by rcases ha_v with rfl | rfl | rfl <;> omega
                exact ha1.symm.trans ha2
              · have hb1 : b = u₂ := by rcases hb_u with rfl | rfl | rfl <;> omega
                have hb2 : b = v₂ := by rcases hb_v with rfl | rfl | rfl <;> omega
                exact hb1.symm.trans hb2
            · refine ⟨?_, ?_⟩
              · have hb1 : b = u₁ := by rcases hb_u with rfl | rfl | rfl <;> omega
                have hb2 : b = v₁ := by rcases hb_v with rfl | rfl | rfl <;> omega
                exact hb1.symm.trans hb2
              · have ha1 : a = u₂ := by rcases ha_u with rfl | rfl | rfl <;> omega
                have ha2 : a = v₂ := by rcases ha_v with rfl | rfl | rfl <;> omega
                exact ha1.symm.trans ha2
          rcases huv12 with ⟨rfl, rfl⟩
          have huv0_ne : u₀ ≠ v₀ := fun h => by
            subst h; exact hFin_ne (hSet_a.1.trans hSet_b.1.symm)
          exact hOpp12 huv0_ne hΔ_a hΔ_b hrk0_u hrk0_v hrk1_u hrk2_u
            hle01_u hle01_v hopen_a.1 hopen_b.1 hnz_a
      linarith
  
  have hBdry_fwd : ∀ e ∈ annBdryEdges S₀',
      ∃ τ₁ ∈ G₁_bdry, ∃ τ₀ ∈ arrVerts0 planes_core R_box τ₁,
        ({e.1, e.2} : Set R3) = {arrBary planes_core R_box τ₀, arrBary planes_core R_box τ₁} := by
    intro e he_bdry
    obtain ⟨he_dir, hno_rev_dec⟩ := List.mem_filter.mp he_bdry
    have hno_rev : (e.2, e.1) ∉ annDirEdges S₀' :=
      @of_decide_eq_true _ (Classical.propDecidable _) hno_rev_dec
    rw [hDirEdgesEq] at he_dir hno_rev
    rcases List.mem_flatMap.mp he_dir with ⟨τ_a, hτ_a, he_tri⟩
    rcases List.mem_map.mp he_tri with ⟨⟨a, b⟩, hab_a, rfl⟩
    obtain ⟨u₀, u₁, u₂, Δ_a, hΔ_a, hrk0, hrk1, hrk2, hle01, hle12,
      hu0_VS, hu1_VS, hu2_VS, hopen_a, hori_a⟩ := hS₀_fwd τ_a hτ_a
    have hSet_a := hTriVertSet (hori_a.imp And.left And.left)
    have hPar_a := hIdxEdgeParity hrk0 hrk1 hrk2 hori_a hab_a
    have hnz_a : oriVal Δ_a u₀ u₁ u₂ ≠ 0 := by
      rcases hori_a with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hEmitRevFalse : ∀ {τ_b : Fin K₀.n × Fin K₀.n × Fin K₀.n}
        {v₀ v₁ v₂ : Fin K₀.n} {Δ_b : AnnTri3},
        τ_b ∈ S₀ →
        arrRank planes_core (Φ v₀) = 0 → arrRank planes_core (Φ v₁) = 1 →
        arrRank planes_core (Φ v₂) = 2 →
        ((τ_b = (v₀, v₁, v₂) ∧ 0 < oriVal Δ_b v₀ v₁ v₂) ∨
         (τ_b = (v₀, v₂, v₁) ∧ oriVal Δ_b v₀ v₁ v₂ < 0)) →
        a ∈ ({v₀, v₁, v₂} : Finset (Fin K₀.n)) →
        b ∈ ({v₀, v₁, v₂} : Finset (Fin K₀.n)) →
        oriVal Δ_a u₀ u₁ u₂ * oriVal Δ_b v₀ v₁ v₂ < 0 → False := by
      intro τ_b v₀ v₁ v₂ Δ_b hτ_b hv0 hv1 hv2 hori_b ha_vb hb_vb hprod
      have hba := hPartnerRev hrk0 hrk1 hrk2 hv0 hv1 hv2 hori_a hori_b hab_a ha_vb hb_vb hprod
      exact hno_rev (List.mem_flatMap.mpr ⟨τ_b, hτ_b, List.mem_map.mpr ⟨(b, a), hba, rfl⟩⟩)
    
    have hu₂_not_ab : u₂ ≠ a ∧ u₂ ≠ b := by
      have ha_u := hPar_a.1; have hb_u := hPar_a.2.1; have hrk_ab := hPar_a.2.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_u hb_u
      have hNot12 : ¬ ((a = u₁ ∧ b = u₂) ∨ (a = u₂ ∧ b = u₁)) := by
        intro h12
        obtain ⟨τ₀_x, τ₀_y, hne_xy, hV0_eq, _, _⟩ := hRank1Pair (Φ u₁) (hVertReal u₁) hrk1
        have hu0_in : Φ u₀ ∈ ({τ₀_x, τ₀_y} : Finset _) := by
          rw [← hV0_eq]; exact hMemVerts0.mpr ⟨hVertReal u₀, hrk0, hle01⟩
        obtain ⟨σ₀', hσ₀'_in, hσ₀'_ne⟩ : ∃ σ₀' ∈ arrVerts0 planes_core R_box (Φ u₁),
            σ₀' ≠ Φ u₀ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu0_in
          rcases hu0_in with rfl | rfl
          · exact ⟨τ₀_y, by rw [hV0_eq]; simp, hne_xy.symm⟩
          · exact ⟨τ₀_x, by rw [hV0_eq]; simp, hne_xy⟩
        obtain ⟨hσ₀'_real, hrk0_σ', hle_σ'⟩ := hMemVerts0.mp hσ₀'_in
        have hb_σ' : arrBary planes_core R_box σ₀' ∈ annSurfCarrier K_core :=
          hDownSurf hσ₀'_real (hVertReal u₁) hle_σ' ((hMemVS₀ u₁).mp hu1_VS)
        obtain ⟨v₀', hΦv₀', _⟩ := hLiftSurf σ₀' hσ₀'_real hb_σ'
        have huv₀_ne : u₀ ≠ v₀' := fun h => hσ₀'_ne (hΦv₀' ▸ congrArg Φ h.symm)
        obtain ⟨τ_b, hτ_b, hdTri_b⟩ :=
          hS₀_bwd v₀' u₁ u₂ (hΦv₀' ▸ hrk0_σ') hrk1 hrk2 (hΦv₀' ▸ hle_σ') hle12 hu2_VS
        obtain ⟨w₀, w₁, w₂, Δ_b, hΔ_b, hw0, hw1, hw2, _, _, _, _, _, hopen_b, hori_b⟩ :=
          hS₀_fwd τ_b hτ_b
        have hw_eq := hFlagUniq ((hTriVertSet (hori_b.imp And.left And.left)).1.symm.trans hdTri_b)
          hw0 hw1 hw2 (hΦv₀' ▸ hrk0_σ') hrk1 hrk2
        rcases hw_eq with ⟨rfl, rfl, rfl⟩
        have hprod := hOpp12 huv₀_ne hΔ_a hΔ_b hrk0 (hΦv₀' ▸ hrk0_σ') hrk1 hrk2
          hle01 (hΦv₀' ▸ hle_σ') hopen_a.1 hopen_b.1 hnz_a
        rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hEmitRevFalse hτ_b (hΦv₀' ▸ hrk0_σ') hrk1 hrk2 hori_b (by simp) (by simp) hprod
        · exact hEmitRevFalse hτ_b (hΦv₀' ▸ hrk0_σ') hrk1 hrk2 hori_b (by simp) (by simp) hprod
      have hNot02 : ¬ ((a = u₀ ∧ b = u₂) ∨ (a = u₂ ∧ b = u₀)) := by
        intro h02
        have hle02 : arrSignLe (Φ u₀) (Φ u₂) := hLe_trans _ _ _ hle01 hle12
        let midSet := @Finset.filter _ (fun τ₁ : ArrSign planes_core.length =>
          arrRank planes_core τ₁ = 1 ∧ arrSignLe (Φ u₀) τ₁ ∧ arrSignLe τ₁ (Φ u₂))
          (Classical.decPred _) (arrRealizable planes_core R_box)
        have hCard2 : midSet.card = 2 :=
          hD02 (Φ u₀) (hVertReal u₀) (Φ u₂) (hVertReal u₂) hrk0 hrk2 hle02
        obtain ⟨m₁, m₂, hm_ne, hMid_eq⟩ := Finset.card_eq_two.mp hCard2
        have hu1_mid : Φ u₁ ∈ ({m₁, m₂} : Finset _) := by
          rw [← hMid_eq]
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hVertReal u₁, hrk1, hle01, hle12⟩
        obtain ⟨σ₁', hσ₁'_mid, hσ₁'_ne⟩ : ∃ σ₁' ∈ midSet, σ₁' ≠ Φ u₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_mid
          rcases hu1_mid with rfl | rfl
          · exact ⟨m₂, by rw [hMid_eq]; simp, hm_ne.symm⟩
          · exact ⟨m₁, by rw [hMid_eq]; simp, hm_ne⟩
        obtain ⟨hσ₁'_real, hrk1_σ', hle01_σ', hle12_σ'⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ₁'_mid
        have hb_σ' : arrBary planes_core R_box σ₁' ∈ annSurfCarrier K_core :=
          hDownSurf hσ₁'_real (hVertReal u₂) hle12_σ' ((hMemVS₀ u₂).mp hu2_VS)
        obtain ⟨v₁', hΦv₁', _⟩ := hLiftSurf σ₁' hσ₁'_real hb_σ'
        have huv₁_ne : u₁ ≠ v₁' := fun h => hσ₁'_ne (hΦv₁' ▸ congrArg Φ h.symm)
        obtain ⟨τ_b, hτ_b, hdTri_b⟩ :=
          hS₀_bwd u₀ v₁' u₂ hrk0 (hΦv₁' ▸ hrk1_σ') hrk2
            (hΦv₁' ▸ hle01_σ') (hΦv₁' ▸ hle12_σ') hu2_VS
        obtain ⟨w₀, w₁, w₂, Δ_b, hΔ_b, hw0, hw1, hw2, _, _, _, _, _, hopen_b, hori_b⟩ :=
          hS₀_fwd τ_b hτ_b
        have hSet_b := hTriVertSet (hori_b.imp And.left And.left)
        obtain ⟨hw0_eq, hw1_eq, hw2_eq⟩ := hFlagUniq (hSet_b.1.symm.trans hdTri_b)
          hw0 hw1 hw2 hrk0 (hΦv₁' ▸ hrk1_σ') hrk2
        subst w₀; subst w₁; subst w₂
        have hnz_b : oriVal Δ_b u₀ v₁' u₂ ≠ 0 := by
          rcases hori_b with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hprod := hOpp02 hτ_a hτ_b huv₁_ne hΔ_a hΔ_b hrk0 hrk1 (hΦv₁' ▸ hrk1_σ') hrk2
          hle01 hle12 (hΦv₁' ▸ hle12_σ') hSet_a.2.2 hSet_b.2.2 hopen_a.1 hopen_b.1 hnz_a hnz_b
        rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hEmitRevFalse hτ_b hrk0 (hΦv₁' ▸ hrk1_σ') hrk2 hori_b (by simp) (by simp) hprod
        · exact hEmitRevFalse hτ_b hrk0 (hΦv₁' ▸ hrk1_σ') hrk2 hori_b (by simp) (by simp) hprod
      refine ⟨?_, ?_⟩
      · rintro rfl
        rcases hb_u with rfl | rfl | rfl
        · exact hNot02 (Or.inr ⟨rfl, rfl⟩)
        · exact hNot12 (Or.inr ⟨rfl, rfl⟩)
        · omega
      · rintro rfl
        rcases ha_u with rfl | rfl | rfl
        · exact hNot02 (Or.inl ⟨rfl, rfl⟩)
        · exact hNot12 (Or.inl ⟨rfl, rfl⟩)
        · omega
    have hab_01 : (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀) := by
      have ha_u := hPar_a.1; have hb_u := hPar_a.2.1; have hrk_ab := hPar_a.2.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_u hb_u
      rcases ha_u with rfl | rfl | rfl <;> rcases hb_u with rfl | rfl | rfl
      · omega
      · exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim (hu₂_not_ab.2 rfl)
      · exact Or.inr ⟨rfl, rfl⟩
      · omega
      · exact False.elim (hu₂_not_ab.2 rfl)
      · exact False.elim (hu₂_not_ab.1 rfl)
      · exact False.elim (hu₂_not_ab.1 rfl)
      · omega
    have hΦu₁_G₁ : Φ u₁ ∈ G₁ :=
      hMemG₁.mpr ⟨hVertReal u₁, hrk1, (hMemVS₀ u₁).mp hu1_VS⟩
    have hΦu₁_bdry : Φ u₁ ∈ G₁_bdry := by
      by_contra hnot_b
      obtain ⟨hCard2, hOppInt⟩ := hG₁_int_props (Φ u₁) hΦu₁_G₁ hnot_b
      obtain ⟨m₁, m₂, hm_ne, hS₂_eq⟩ := Finset.card_eq_two.mp hCard2
      have hu2_in : Φ u₂ ∈ ({m₁, m₂} : Finset _) := by
        rw [← hS₂_eq]
        exact hMemS₂.mpr ⟨hMemG₂.mpr ⟨hVertReal u₂, hrk2, (hMemVS₀ u₂).mp hu2_VS⟩, hle12⟩
      obtain ⟨σ₂', hσ₂'_in, hσ₂'_ne⟩ : ∃ σ₂' ∈ S₂ (Φ u₁), σ₂' ≠ Φ u₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in
        rcases hu2_in with rfl | rfl
        · exact ⟨m₂, by rw [hS₂_eq]; simp, hm_ne.symm⟩
        · exact ⟨m₁, by rw [hS₂_eq]; simp, hm_ne⟩
      obtain ⟨hσ₂'_G₂, hle12_σ'⟩ := hMemS₂.mp hσ₂'_in
      obtain ⟨hσ₂'_real, hrk2_σ', hb_σ'⟩ := hMemG₂.mp hσ₂'_G₂
      obtain ⟨v₂', hΦv₂', hv₂'_VS⟩ := hLiftSurf σ₂' hσ₂'_real hb_σ'
      have huv₂_ne : u₂ ≠ v₂' := fun h => hσ₂'_ne (hΦv₂' ▸ congrArg Φ h.symm)
      obtain ⟨τ_b, hτ_b, hdTri_b⟩ :=
        hS₀_bwd u₀ u₁ v₂' hrk0 hrk1 (hΦv₂' ▸ hrk2_σ') hle01 (hΦv₂' ▸ hle12_σ') hv₂'_VS
      obtain ⟨w₀, w₁, w₂, Δ_b, hΔ_b, hw0, hw1, hw2, _, _, _, _, _, hopen_b, hori_b⟩ :=
        hS₀_fwd τ_b hτ_b
      have hSet_b := hTriVertSet (hori_b.imp And.left And.left)
      obtain ⟨hw0_eq, hw1_eq, hw2_eq⟩ := hFlagUniq (hSet_b.1.symm.trans hdTri_b)
        hw0 hw1 hw2 hrk0 hrk1 (hΦv₂' ▸ hrk2_σ')
      subst w₀; subst w₁; subst w₂
      have hnz_b : oriVal Δ_b u₀ u₁ v₂' ≠ 0 := by
        rcases hori_b with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have hprod := hOppInt rfl hτ_a hτ_b huv₂_ne hΔ_a hΔ_b hrk0 hrk2 (hΦv₂' ▸ hrk2_σ')
        hle01 hle12 (hΦv₂' ▸ hle12_σ') hSet_a.2.1 hSet_b.2.1 hopen_a hopen_b hnz_a hnz_b
      rcases hab_01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hEmitRevFalse hτ_b hrk0 hrk1 (hΦv₂' ▸ hrk2_σ') hori_b (by simp) (by simp) hprod
      · exact hEmitRevFalse hτ_b hrk0 hrk1 (hΦv₂' ▸ hrk2_σ') hori_b (by simp) (by simp) hprod
    refine ⟨Φ u₁, hΦu₁_bdry, Φ u₀, hMemVerts0.mpr ⟨hVertReal u₀, hrk0, hle01⟩, ?_⟩
    dsimp only
    rw [← (hPos_v u₀).2, ← (hPos_v u₁).2]
    rcases hab_01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Set.pair_comm _ _
  have hBdry_bwd : ∀ τ₁ ∈ G₁_bdry, ∀ τ₀ ∈ arrVerts0 planes_core R_box τ₁,
      ∃ e ∈ annBdryEdges S₀',
        ({e.1, e.2} : Set R3) = {arrBary planes_core R_box τ₀, arrBary planes_core R_box τ₁} := by
    intro τ₁ hτ₁_b τ₀ hτ₀_in
    obtain ⟨hτ₁_G₁, _⟩ := hMemG₁_bdry.mp hτ₁_b
    obtain ⟨hτ₁_real, hrk1, hb₁_surf⟩ := hMemG₁.mp hτ₁_G₁
    obtain ⟨hτ₀_real, hrk0, hle01⟩ := hMemVerts0.mp hτ₀_in
    obtain ⟨τ₂, hS₂_eq⟩ := Finset.card_eq_one.mp (hFib_bdry τ₁ hτ₁_b)
    have hτ₂_in : τ₂ ∈ S₂ τ₁ := by rw [hS₂_eq]; simp
    obtain ⟨hτ₂_G₂, hle12⟩ := hMemS₂.mp hτ₂_in
    obtain ⟨hτ₂_real, hrk2, hb₂_surf⟩ := hMemG₂.mp hτ₂_G₂
    have hb₀_surf : arrBary planes_core R_box τ₀ ∈ annSurfCarrier K_core :=
      hDownSurf hτ₀_real hτ₁_real hle01 hb₁_surf
    obtain ⟨u₀, hΦu₀, _⟩ := hLiftSurf τ₀ hτ₀_real hb₀_surf
    obtain ⟨u₁, hΦu₁, _⟩ := hLiftSurf τ₁ hτ₁_real hb₁_surf
    obtain ⟨u₂, hΦu₂, hu₂_VS⟩ := hLiftSurf τ₂ hτ₂_real hb₂_surf
    have hrk0_u : arrRank planes_core (Φ u₀) = 0 := hΦu₀ ▸ hrk0
    have hrk1_u : arrRank planes_core (Φ u₁) = 1 := hΦu₁ ▸ hrk1
    have hrk2_u : arrRank planes_core (Φ u₂) = 2 := hΦu₂ ▸ hrk2
    obtain ⟨τ_a, hτ_a, hdTri_a⟩ := hS₀_bwd u₀ u₁ u₂
      hrk0_u hrk1_u hrk2_u
      (hΦu₀ ▸ hΦu₁ ▸ hle01) (hΦu₁ ▸ hΦu₂ ▸ hle12) hu₂_VS
    obtain ⟨w₀, w₁, w₂, Δ_a, hΔ_a, hw0, hw1, hw2, _, _, _, _, _, hopen_a, hori_a⟩ :=
      hS₀_fwd τ_a hτ_a
    have hSet_a := hTriVertSet (hori_a.imp And.left And.left)
    obtain ⟨hw0_eq, hw1_eq, hw2_eq⟩ := hFlagUniq (hSet_a.1.symm.trans hdTri_a)
      hw0 hw1 hw2 hrk0_u hrk1_u hrk2_u
    subst w₀; subst w₁; subst w₂
    let ab : Fin K₀.n × Fin K₀.n :=
      if @decide (0 < oriVal Δ_a u₀ u₁ u₂) (Classical.propDecidable _) then (u₀, u₁) else (u₁, u₀)
    have hab_idx : ab ∈ idxEdges τ_a ∧ ((ab = (u₀, u₁)) ∨ (ab = (u₁, u₀))) := by
      rcases hori_a with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
      · have hd : @decide (0 < oriVal Δ_a u₀ u₁ u₂) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hpos
        rw [show ab = (u₀, u₁) by simp [ab, hd]]
        simp [idxEdges]
      · have hd : @decide (0 < oriVal Δ_a u₀ u₁ u₂) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) (by linarith)
        rw [show ab = (u₁, u₀) by simp [ab, hd]]
        simp [idxEdges]
    let e : R3 × R3 := (K₀.pos ab.1, K₀.pos ab.2)
    have he_dir : e ∈ annDirEdges S₀' := by
      rw [hDirEdgesEq]
      exact List.mem_flatMap.mpr ⟨τ_a, hτ_a, List.mem_map.mpr ⟨ab, hab_idx.1, rfl⟩⟩
    have hno_rev : (e.2, e.1) ∉ annDirEdges S₀' := by
      rw [hDirEdgesEq]
      intro hrev
      rcases List.mem_flatMap.mp hrev with ⟨τ_b, hτ_b, hrev_tri⟩
      have hba_b : (ab.2, ab.1) ∈ idxEdges τ_b := by
        rcases List.mem_map.mp hrev_tri with ⟨⟨a', b'⟩, hab', hEq⟩
        obtain ⟨ha, hb⟩ := Prod.mk.inj hEq
        dsimp only [e] at ha hb
        rwa [hInj_pos ha, hInj_pos hb] at hab'
      obtain ⟨v₀, v₁, v₂, Δ_b, hΔ_b, hv0, hv1, hv2, _, hle12_v, _, _, hv2_VS, hopen_b, hori_b⟩ :=
        hS₀_fwd τ_b hτ_b
      have hPar_a := @hIdxEdgeParity τ_a u₀ u₁ u₂ ab.1 ab.2 _ hw0 hw1 hw2 hori_a hab_idx.1
      have hPar_b := hIdxEdgeParity hv0 hv1 hv2 hori_b hba_b
      have hvw01 : v₀ = u₀ ∧ v₁ = u₁ := by
        have hb1 := hPar_b.1; have hb2 := hPar_b.2.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb1 hb2
        rcases hab_idx.2 with hEq | hEq
        · rw [hEq] at hb1 hb2
          dsimp only at hb1 hb2
          refine ⟨?_, ?_⟩
          · rcases hb2 with h | h | h
            · exact h.symm
            · subst h; omega
            · subst h; omega
          · rcases hb1 with h | h | h
            · subst h; omega
            · exact h.symm
            · subst h; omega
        · rw [hEq] at hb1 hb2
          dsimp only at hb1 hb2
          refine ⟨?_, ?_⟩
          · rcases hb1 with h | h | h
            · exact h.symm
            · subst h; omega
            · subst h; omega
          · rcases hb2 with h | h | h
            · subst h; omega
            · exact h.symm
            · subst h; omega
      rcases hvw01 with ⟨hv0_eq, hv1_eq⟩
      subst v₀; subst v₁
      have hΦv₂_in : Φ v₂ ∈ S₂ τ₁ := by
        rw [← hΦu₁]
        exact hMemS₂.mpr ⟨hMemG₂.mpr ⟨hVertReal v₂, hv2, (hMemVS₀ v₂).mp hv2_VS⟩, hle12_v⟩
      rw [hS₂_eq, Finset.mem_singleton, ← hΦu₂] at hΦv₂_in
      have hv₂_eq : v₂ = u₂ := hInj_Φ hΦv₂_in
      subst v₂
      have hΔ_eq : Δ_b = Δ_a := hParentTriUniq (hVertReal u₂) hrk2_u hΔ_b hΔ_a
        ((hPos_v u₂).2 ▸ hopen_b.1) ((hPos_v u₂).2 ▸ hopen_a.1)
      subst Δ_b
      rcases hab_idx.2 with hEq | hEq
      · rw [hEq] at hPar_a hPar_b
        dsimp only at hPar_a hPar_b
        rcases hori_a with ⟨_, hpos⟩ | ⟨_, hneg⟩
        · have h2 := hPar_b.2.2.2.mp hpos
          omega
        · have hpos' : 0 < oriVal Δ_a u₀ u₁ u₂ := hPar_a.2.2.2.mpr (by omega)
          linarith
      · rw [hEq] at hPar_a hPar_b
        dsimp only at hPar_a hPar_b
        rcases hori_a with ⟨_, hpos⟩ | ⟨_, hneg⟩
        · have h1 := hPar_a.2.2.2.mp hpos
          omega
        · have hpos' : 0 < oriVal Δ_a u₀ u₁ u₂ := hPar_b.2.2.2.mpr (by omega)
          linarith
    refine ⟨e, List.mem_filter.mpr ⟨he_dir, @decide_eq_true _ (Classical.propDecidable _) hno_rev⟩, ?_⟩
    dsimp only [e]
    rw [← hΦu₀, ← hΦu₁, ← (hPos_v u₀).2, ← (hPos_v u₁).2]
    rcases hab_idx.2 with hEq | hEq
    · rw [hEq]
    · rw [hEq]; exact Set.pair_comm _ _
  
  have hBdryCar : annBdryCarrier S₀' = annBdryCarrier K_core := by
    ext y
    constructor
    · rintro ⟨e, he, hy⟩
      obtain ⟨τ₁, hτ₁_b, τ₀, hτ₀_in, hPair⟩ := hBdry_fwd e he
      rw [hSegOfPairEq hPair] at hy
      obtain ⟨hτ₁_G₁, e₀, he₀_b, hp₁_open⟩ := hMemG₁_bdry.mp hτ₁_b
      obtain ⟨hτ₁_real, hrk1, _⟩ := hMemG₁.mp hτ₁_G₁
      obtain ⟨hτ₀_real, _, hle01⟩ := hMemVerts0.mp hτ₀_in
      have he₀_dir : e₀ ∈ annDirEdges K_core := (List.mem_filter.mp he₀_b).1
      obtain ⟨Δ, hΔ, he₀_side, _⟩ := (hSurfStrata.2.2.2.2 e₀ he₀_dir).1 he₀_b
      have hp₁_Δ : arrBary planes_core R_box τ₁ ∈ annTriSet Δ :=
        (hSideSubBdryAndTri Δ).1
          ((hSideSubBdryAndTri Δ).2 e₀ he₀_side (openSegment_subset_segment ℝ _ _ hp₁_open))
      have hFaceSubSeg : arrClosedFace planes_core R_box τ₁ ⊆ segment ℝ e₀.1 e₀.2 := by
        rw [((hTriSubdiv Δ hΔ).2.2.2.2.1 e₀.1 e₀.2 he₀_side).1]
        intro z hz
        refine Set.mem_iUnion₂.mpr ⟨τ₁, ?_, hz⟩
        simp only [Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨⟨hτ₁_real, hrk1, hp₁_Δ⟩, hp₁_open⟩
      have hp₁_seg : arrBary planes_core R_box τ₁ ∈ segment ℝ e₀.1 e₀.2 :=
        hFaceSubSeg (hBaryInFace τ₁ hτ₁_real)
      have hp₀_seg : arrBary planes_core R_box τ₀ ∈ segment ℝ e₀.1 e₀.2 :=
        hFaceSubSeg (((hSubFace_iff τ₀ hτ₀_real τ₁ hτ₁_real).mpr hle01) (hBaryInFace τ₀ hτ₀_real))
      exact ⟨e₀, he₀_b, (convex_segment e₀.1 e₀.2).segment_subset hp₀_seg hp₁_seg hy⟩
    · rintro ⟨e₀, he₀_b, hy⟩
      have he₀_dir : e₀ ∈ annDirEdges K_core := (List.mem_filter.mp he₀_b).1
      obtain ⟨Δ, hΔ, he₀_side, _⟩ := (hSurfStrata.2.2.2.2 e₀ he₀_dir).1 he₀_b
      rw [((hTriSubdiv Δ hΔ).2.2.2.2.1 e₀.1 e₀.2 he₀_side).1] at hy
      rcases Set.mem_iUnion₂.mp hy with ⟨τ₁, hτ₁_seg, hy_face⟩
      simp only [Finset.mem_filter, @decide_eq_true_eq] at hτ₁_seg
      obtain ⟨⟨hτ₁_real, hrk1, hb₁_Δ⟩, hp₁_open⟩ := hτ₁_seg
      have hτ₁_b : τ₁ ∈ G₁_bdry :=
        hMemG₁_bdry.mpr ⟨hMemG₁.mpr ⟨hτ₁_real, hrk1, Δ, hΔ, hb₁_Δ⟩, e₀, he₀_b, hp₁_open⟩
      obtain ⟨τ₀, τ₀', _, hV0_eq, hFaceEq, hMid⟩ := hRank1Pair τ₁ hτ₁_real hrk1
      have hτ₀_in : τ₀ ∈ arrVerts0 planes_core R_box τ₁ := by rw [hV0_eq]; simp
      have hτ₀'_in : τ₀' ∈ arrVerts0 planes_core R_box τ₁ := by rw [hV0_eq]; simp
      rw [hFaceEq] at hy_face
      rcases hy_face with ⟨a, b, ha, hb, hab, rfl⟩
      let p₀ := arrBary planes_core R_box τ₀
      let p₀' := arrBary planes_core R_box τ₀'
      let p₁ := arrBary planes_core R_box τ₁
      by_cases hb_half : b ≤ 1 / 2
      · obtain ⟨e, he, hPair⟩ := hBdry_bwd τ₁ hτ₁_b τ₀ hτ₀_in
        refine ⟨e, he, ?_⟩
        rw [hSegOfPairEq hPair]
        refine ⟨1 - 2 * b, 2 * b, by linarith, by linarith, by ring, ?_⟩
        change (1 - 2 * b) • p₀ + (2 * b) • p₁ = a • p₀ + b • p₀'
        have hp₁_def : p₁ = (2 : ℝ)⁻¹ • (p₀ + p₀') := hMid
        have ha_eq : a = 1 - b := by linarith
        rw [hp₁_def, ha_eq]
        ext i; simp; ring
      · obtain ⟨e', he', hPair'⟩ := hBdry_bwd τ₁ hτ₁_b τ₀' hτ₀'_in
        refine ⟨e', he', ?_⟩
        rw [hSegOfPairEq hPair']
        refine ⟨1 - 2 * a, 2 * a, by linarith, by linarith, by ring, ?_⟩
        change (1 - 2 * a) • p₀' + (2 * a) • p₁ = a • p₀ + b • p₀'
        have hp₁_def : p₁ = (2 : ℝ)⁻¹ • (p₀ + p₀') := hMid
        have hb_eq : b = 1 - a := by linarith
        rw [hp₁_def, hb_eq]
        ext i; simp; ring
  
  
  have hVertLen : (annSurfVerts S₀').length = G₀.card + G₁.card + G₂.card := by
    letI : DecidableEq R3 := Classical.decEq R3
    have hDisj01 : Disjoint G₀ G₁ := Finset.disjoint_left.mpr (fun σ h0 h1 => by
      have := (hMemG₀.mp h0).2.1; have := (hMemG₁.mp h1).2.1; omega)
    have hDisj01_2 : Disjoint (G₀ ∪ G₁) G₂ := Finset.disjoint_left.mpr (fun σ h01 h2 => by
      have := (hMemG₂.mp h2).2.1
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (hMemG₀.mp h0).2.1; omega
      · have := (hMemG₁.mp h1).2.1; omega)
    have hUnionCard : (G₀ ∪ G₁ ∪ G₂).card = G₀.card + G₁.card + G₂.card := by
      rw [Finset.card_union_of_disjoint hDisj01_2, Finset.card_union_of_disjoint hDisj01]
    have hNdVerts : (annSurfVerts S₀').Nodup := by
      unfold annSurfVerts
      exact List.nodup_dedup _
    rw [← List.toFinset_card_of_nodup hNdVerts, ← hUnionCard]
    symm
    refine Finset.card_bij (fun σ _ => arrBary planes_core R_box σ) ?_ ?_ ?_
    · 
      intro σ hσ_mem
      have hFlagExt : ∃ τ₀ τ₁ τ₂ : ArrSign planes_core.length,
          τ₀ ∈ arrRealizable planes_core R_box ∧
          τ₁ ∈ arrRealizable planes_core R_box ∧
          τ₂ ∈ arrRealizable planes_core R_box ∧
          arrRank planes_core τ₀ = 0 ∧
          arrRank planes_core τ₁ = 1 ∧
          arrRank planes_core τ₂ = 2 ∧
          arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂ ∧
          arrBary planes_core R_box τ₂ ∈ annSurfCarrier K_core ∧
          (σ = τ₀ ∨ σ = τ₁ ∨ σ = τ₂) := by
        rcases Finset.mem_union.mp hσ_mem with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · 
            obtain ⟨hσ_real, hrk0, Δ, hΔ, hb_Δ⟩ := hMemG₀.mp h0
            have hσ_F01 : σ ∈ (arrRealizable planes_core R_box).filter (fun ν =>
                @decide (arrRank planes_core ν = 0 ∧ arrBary planes_core R_box ν ∈ annTriSet Δ)
                  (Classical.propDecidable _)) ∪
                (arrRealizable planes_core R_box).filter (fun ν =>
                @decide (arrRank planes_core ν = 1 ∧ arrBary planes_core R_box ν ∈ annTriSet Δ)
                  (Classical.propDecidable _)) := by
              refine Finset.mem_union_left _ ?_
              simp only [Finset.mem_filter, @decide_eq_true_eq]
              exact ⟨hσ_real, hrk0, hb_Δ⟩
            obtain ⟨τ₂, hτ₂_F₂, hle02⟩ := (hTriSubdiv Δ hΔ).2.2.1 σ hσ_F01
            simp only [Finset.mem_filter, @decide_eq_true_eq] at hτ₂_F₂
            obtain ⟨hτ₂_real, hrk2, hb₂_Δ⟩ := hτ₂_F₂
            have hlt02 : arrSignLt σ τ₂ := ⟨hle02, fun h => by subst h; omega⟩
            obtain ⟨τ₁, hτ₁_real, hle01, hlt12, hrk1_add⟩ :=
              hBetween σ hσ_real τ₂ hτ₂_real hlt02 (by omega)
            exact ⟨σ, τ₁, τ₂, hσ_real, hτ₁_real, hτ₂_real, hrk0, by omega, hrk2,
              hle01, hlt12.1, ⟨Δ, hΔ, hb₂_Δ⟩, Or.inl rfl⟩
          · 
            obtain ⟨hσ_real, hrk1, Δ, hΔ, hb_Δ⟩ := hMemG₁.mp h1
            have hσ_F01 : σ ∈ (arrRealizable planes_core R_box).filter (fun ν =>
                @decide (arrRank planes_core ν = 0 ∧ arrBary planes_core R_box ν ∈ annTriSet Δ)
                  (Classical.propDecidable _)) ∪
                (arrRealizable planes_core R_box).filter (fun ν =>
                @decide (arrRank planes_core ν = 1 ∧ arrBary planes_core R_box ν ∈ annTriSet Δ)
                  (Classical.propDecidable _)) := by
              refine Finset.mem_union_right _ ?_
              simp only [Finset.mem_filter, @decide_eq_true_eq]
              exact ⟨hσ_real, hrk1, hb_Δ⟩
            obtain ⟨τ₂, hτ₂_F₂, hle12⟩ := (hTriSubdiv Δ hΔ).2.2.1 σ hσ_F01
            simp only [Finset.mem_filter, @decide_eq_true_eq] at hτ₂_F₂
            obtain ⟨hτ₂_real, hrk2, hb₂_Δ⟩ := hτ₂_F₂
            obtain ⟨τ₀, hτ₀_real, hlt01, hrk0_add⟩ := hDown σ hσ_real (by omega)
            exact ⟨τ₀, σ, τ₂, hτ₀_real, hσ_real, hτ₂_real, by omega, hrk1, hrk2,
              hlt01.1, hle12, ⟨Δ, hΔ, hb₂_Δ⟩, Or.inr (Or.inl rfl)⟩
        · 
          obtain ⟨hσ_real, hrk2, hb₂_surf⟩ := hMemG₂.mp h2
          obtain ⟨τ₁, hτ₁_real, hlt12, hrk1_add⟩ := hDown σ hσ_real (by omega)
          obtain ⟨τ₀, hτ₀_real, hlt01, hrk0_add⟩ := hDown τ₁ hτ₁_real (by omega)
          exact ⟨τ₀, τ₁, σ, hτ₀_real, hτ₁_real, hσ_real, by omega, by omega, hrk2,
            hlt01.1, hlt12.1, hb₂_surf, Or.inr (Or.inr rfl)⟩
      obtain ⟨τ₀, τ₁, τ₂, hτ₀_r, hτ₁_r, hτ₂_r, hrk0, hrk1, hrk2, hle01, hle12, hb₂, hσ_which⟩ :=
        hFlagExt
      have hb₁ : arrBary planes_core R_box τ₁ ∈ annSurfCarrier K_core :=
        hDownSurf hτ₁_r hτ₂_r hle12 hb₂
      have hb₀ : arrBary planes_core R_box τ₀ ∈ annSurfCarrier K_core :=
        hDownSurf hτ₀_r hτ₁_r hle01 hb₁
      obtain ⟨u₀, hΦu₀, _⟩ := hLiftSurf τ₀ hτ₀_r hb₀
      obtain ⟨u₁, hΦu₁, _⟩ := hLiftSurf τ₁ hτ₁_r hb₁
      obtain ⟨u₂, hΦu₂, hu₂_VS⟩ := hLiftSurf τ₂ hτ₂_r hb₂
      obtain ⟨τ, hτ, hdTri⟩ := hS₀_bwd u₀ u₁ u₂
        (hΦu₀ ▸ hrk0) (hΦu₁ ▸ hrk1) (hΦu₂ ▸ hrk2)
        (hΦu₀ ▸ hΦu₁ ▸ hle01) (hΦu₁ ▸ hΦu₂ ▸ hle12) hu₂_VS
      obtain ⟨w, hw_in, hpos_w⟩ : ∃ w ∈ dTriFinset τ, K₀.pos w = arrBary planes_core R_box σ := by
        rw [hdTri]
        rcases hσ_which with rfl | rfl | rfl
        · exact ⟨u₀, by simp, by rw [(hPos_v u₀).2, hΦu₀]⟩
        · exact ⟨u₁, by simp, by rw [(hPos_v u₁).2, hΦu₁]⟩
        · exact ⟨u₂, by simp, by rw [(hPos_v u₂).2, hΦu₂]⟩
      rw [List.mem_toFinset]
      unfold annSurfVerts
      rw [List.mem_dedup, List.mem_flatMap]
      refine ⟨(K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2), List.mem_map_of_mem hτ, ?_⟩
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl <;> simp [← hpos_w]
    · 
      intro σ₁ h₁ σ₂ h₂ hEq
      simp only [Finset.mem_union] at h₁ h₂
      have h₁_r : σ₁ ∈ arrRealizable planes_core R_box := by
        rcases h₁ with (h0 | h1) | h2
        · exact (hMemG₀.mp h0).1
        · exact (hMemG₁.mp h1).1
        · exact (hMemG₂.mp h2).1
      have h₂_r : σ₂ ∈ arrRealizable planes_core R_box := by
        rcases h₂ with (h0 | h1) | h2
        · exact (hMemG₀.mp h0).1
        · exact (hMemG₁.mp h1).1
        · exact (hMemG₂.mp h2).1
      exact hInj_bary h₁_r h₂_r hEq
    · 
      intro z hz
      rw [List.mem_toFinset] at hz
      unfold annSurfVerts at hz
      rw [List.mem_dedup, List.mem_flatMap] at hz
      rcases hz with ⟨t, ht_S₀', hz_t⟩
      rcases List.mem_map.mp ht_S₀' with ⟨τ, hτ, rfl⟩
      obtain ⟨w, hw_dTri, rfl⟩ : ∃ w ∈ dTriFinset τ, K₀.pos w = z := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_t
        rcases hz_t with rfl | rfl | rfl
        · exact ⟨τ.1, by simp [dTriFinset], rfl⟩
        · exact ⟨τ.2.1, by simp [dTriFinset], rfl⟩
        · exact ⟨τ.2.2, by simp [dTriFinset], rfl⟩
      obtain ⟨u₀, u₁, u₂, _, _, hrk0, hrk1, hrk2, _, _, hu0_VS, hu1_VS, hu2_VS, _, hori⟩ :=
        hS₀_fwd τ hτ
      have hdTri := (hTriVertSet (hori.imp And.left And.left)).1
      rw [hdTri] at hw_dTri
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_dTri
      refine ⟨Φ w, ?_, ((hPos_v w).2).symm⟩
      rcases hw_dTri with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (hMemG₀.mpr ⟨hVertReal w, hrk0, (hMemVS₀ w).mp hu0_VS⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (hMemG₁.mpr ⟨hVertReal w, hrk1, (hMemVS₀ w).mp hu1_VS⟩))
      · exact Finset.mem_union_right _
          (hMemG₂.mpr ⟨hVertReal w, hrk2, (hMemVS₀ w).mp hu2_VS⟩)
  
  have hBdryEdgeLen : (annBdryEdges S₀').length = 2 * G₁_bdry.card := by
    letI : DecidableEq R3 := Classical.decEq R3
    have hNdBdry : (annBdryEdges S₀').Nodup := hNodup_dir.filter _
    rw [← List.toFinset_card_of_nodup hNdBdry]
    let B₀₁ : Finset (ArrSign planes_core.length × ArrSign planes_core.length) :=
      G₁_bdry.biUnion (fun τ₁ =>
        (arrVerts0 planes_core R_box τ₁).image (fun τ₀ => (τ₀, τ₁)))
    have hB₀₁_card : B₀₁.card = 2 * G₁_bdry.card := by
      have hPwDisj : (G₁_bdry : Set (ArrSign planes_core.length)).PairwiseDisjoint
          (fun τ₁ => (arrVerts0 planes_core R_box τ₁).image (fun τ₀ => (τ₀, τ₁))) := by
        intro a _ b _ hab
        refine Finset.disjoint_left.mpr (fun p hpa hpb => ?_)
        rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hpb with ⟨_, _, hEq⟩
        exact hab (Prod.mk.inj hEq).2.symm
      rw [Finset.card_biUnion hPwDisj]
      have hEach2 : ∀ τ₁ ∈ G₁_bdry,
          ((arrVerts0 planes_core R_box τ₁).image (fun τ₀ => (τ₀, τ₁))).card = 2 := by
        intro τ₁ hτ₁_b
        obtain ⟨hτ₁_r, hrk1, _⟩ := hMemG₁.mp (hMemG₁_bdry.mp hτ₁_b).1
        rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
          hD01 τ₁ hτ₁_r hrk1]
      rw [Finset.sum_const_nat hEach2, mul_comm]
    rw [← hB₀₁_card]
    let gMap (e : R3 × R3) : ArrSign planes_core.length × ArrSign planes_core.length :=
      if arrRank planes_core (arrPtSign planes_core e.1) = 0 then
        (arrPtSign planes_core e.1, arrPtSign planes_core e.2)
      else
        (arrPtSign planes_core e.2, arrPtSign planes_core e.1)
    have hgEval : ∀ {e : R3 × R3} {τ₀ τ₁ : ArrSign planes_core.length},
        τ₁ ∈ G₁_bdry → τ₀ ∈ arrVerts0 planes_core R_box τ₁ →
        ({e.1, e.2} : Set R3) = {arrBary planes_core R_box τ₀, arrBary planes_core R_box τ₁} →
        gMap e = (τ₀, τ₁) ∧
        (e = (arrBary planes_core R_box τ₀, arrBary planes_core R_box τ₁) ∨
         e = (arrBary planes_core R_box τ₁, arrBary planes_core R_box τ₀)) := by
      intro e τ₀ τ₁ hτ₁_b hτ₀_in hPair
      obtain ⟨hτ₁_r, hrk1, _⟩ := hMemG₁.mp (hMemG₁_bdry.mp hτ₁_b).1
      obtain ⟨hτ₀_r, hrk0, _⟩ := hMemVerts0.mp hτ₀_in
      have hp01_ne : arrBary planes_core R_box τ₀ ≠ arrBary planes_core R_box τ₁ := fun h => by
        have := hInj_bary hτ₀_r hτ₁_r h; subst this; omega
      have he1_in : e.1 ∈ ({arrBary planes_core R_box τ₀, arrBary planes_core R_box τ₁} : Set R3) := by
        rw [← hPair]; simp
      have hp1_in : arrBary planes_core R_box τ₁ ∈ ({e.1, e.2} : Set R3) := by rw [hPair]; simp
      have hp0_in : arrBary planes_core R_box τ₀ ∈ ({e.1, e.2} : Set R3) := by rw [hPair]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1_in hp1_in hp0_in
      rcases he1_in with he1 | he1
      · have he2 : e.2 = arrBary planes_core R_box τ₁ := by
          rcases hp1_in with h | h
          · exact False.elim (hp01_ne (he1.symm.trans h.symm))
          · exact h.symm
        have he_eq : e = (arrBary planes_core R_box τ₀, arrBary planes_core R_box τ₁) :=
          Prod.ext he1 he2
        refine ⟨?_, Or.inl he_eq⟩
        dsimp only [gMap]
        rw [he1, he2, hBaryPtSign τ₀ hτ₀_r, hBaryPtSign τ₁ hτ₁_r, hrk0]
        simp
      · have he2 : e.2 = arrBary planes_core R_box τ₀ := by
          rcases hp0_in with h | h
          · exact False.elim (hp01_ne (h.trans he1))
          · exact h.symm
        have he_eq : e = (arrBary planes_core R_box τ₁, arrBary planes_core R_box τ₀) :=
          Prod.ext he1 he2
        refine ⟨?_, Or.inr he_eq⟩
        dsimp only [gMap]
        rw [he1, he2, hBaryPtSign τ₁ hτ₁_r, hBaryPtSign τ₀ hτ₀_r, hrk1]
        simp
    refine Finset.card_bij (fun e _ => gMap e) ?_ ?_ ?_
    · intro e he
      rw [List.mem_toFinset] at he
      obtain ⟨τ₁, hτ₁_b, τ₀, hτ₀_in, hPair⟩ := hBdry_fwd e he
      rw [(hgEval hτ₁_b hτ₀_in hPair).1]
      exact Finset.mem_biUnion.mpr ⟨τ₁, hτ₁_b, Finset.mem_image_of_mem _ hτ₀_in⟩
    · intro e₁ he₁ e₂ he₂ hgEq
      rw [List.mem_toFinset] at he₁ he₂
      obtain ⟨τ₁, hτ₁_b, τ₀, hτ₀_in, hPair₁⟩ := hBdry_fwd e₁ he₁
      obtain ⟨τ₁', hτ₁'_b, τ₀', hτ₀'_in, hPair₂⟩ := hBdry_fwd e₂ he₂
      obtain ⟨hg₁, hor₁⟩ := hgEval hτ₁_b hτ₀_in hPair₁
      obtain ⟨hg₂, hor₂⟩ := hgEval hτ₁'_b hτ₀'_in hPair₂
      rw [hg₁, hg₂] at hgEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgEq
      rcases hor₁ with rfl | rfl <;> rcases hor₂ with rfl | rfl
      · rfl
      · exfalso
        have he₁_dir := (List.mem_filter.mp he₁).1
        have he₂_norev : _ ∉ annDirEdges S₀' :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he₂).2
        exact he₂_norev he₁_dir
      · exfalso
        have he₁_dir := (List.mem_filter.mp he₁).1
        have he₂_norev : _ ∉ annDirEdges S₀' :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he₂).2
        exact he₂_norev he₁_dir
      · rfl
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨τ₁, hτ₁_b, hp_img⟩
      rcases Finset.mem_image.mp hp_img with ⟨τ₀, hτ₀_in, rfl⟩
      obtain ⟨e, he, hPair⟩ := hBdry_bwd τ₁ hτ₁_b τ₀ hτ₀_in
      exact ⟨e, List.mem_toFinset.mpr he, (hgEval hτ₁_b hτ₀_in hPair).1⟩
  
  have hTriLen : S₀'.length = 4 * (G₁ \ G₁_bdry).card + 2 * G₁_bdry.card := by
    have hLenEq : S₀'.length = (S₀.map dTriFinset).toFinset.card := by
      rw [List.toFinset_card_of_nodup hNodup_dTri, List.length_map, List.length_map]
    rw [hLenEq]
    let Flags_G : Finset (ArrSign planes_core.length ×
        ArrSign planes_core.length × ArrSign planes_core.length) :=
      G₁.biUnion (fun τ₁ =>
        (arrVerts0 planes_core R_box τ₁).biUnion (fun τ₀ =>
          (S₂ τ₁).image (fun τ₂ => (τ₀, τ₁, τ₂))))
    have hFlagsCard : Flags_G.card = 4 * (G₁ \ G₁_bdry).card + 2 * G₁_bdry.card := by
      have hPwOuter : (G₁ : Set (ArrSign planes_core.length)).PairwiseDisjoint (fun τ₁ =>
          (arrVerts0 planes_core R_box τ₁).biUnion (fun τ₀ =>
            (S₂ τ₁).image (fun τ₂ => (τ₀, τ₁, τ₂)))) := by
        intro a _ b _ hab
        refine Finset.disjoint_left.mpr (fun q hqa hqb => ?_)
        rcases Finset.mem_biUnion.mp hqa with ⟨_, _, hqa'⟩
        rcases Finset.mem_image.mp hqa' with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.mp hqb with ⟨_, _, hqb'⟩
        rcases Finset.mem_image.mp hqb' with ⟨_, _, hEq⟩
        exact hab (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
      rw [Finset.card_biUnion hPwOuter]
      have hInnerCard : ∀ τ₁ ∈ G₁,
          ((arrVerts0 planes_core R_box τ₁).biUnion (fun τ₀ =>
            (S₂ τ₁).image (fun τ₂ => (τ₀, τ₁, τ₂)))).card = 2 * (S₂ τ₁).card := by
        intro τ₁ hτ₁
        obtain ⟨hτ₁_r, hrk1, _⟩ := hMemG₁.mp hτ₁
        have hPwMid : (arrVerts0 planes_core R_box τ₁ : Set (ArrSign planes_core.length)).PairwiseDisjoint
            (fun τ₀ => (S₂ τ₁).image (fun τ₂ => (τ₀, τ₁, τ₂))) := by
          intro a _ b _ hab
          refine Finset.disjoint_left.mpr (fun q hqa hqb => ?_)
          rcases Finset.mem_image.mp hqa with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hqb with ⟨_, _, hEq⟩
          exact hab (Prod.mk.inj hEq).1.symm
        rw [Finset.card_biUnion hPwMid]
        have hEach : ∀ τ₀ ∈ arrVerts0 planes_core R_box τ₁,
            ((S₂ τ₁).image (fun τ₂ => (τ₀, τ₁, τ₂))).card = (S₂ τ₁).card :=
          fun τ₀ _ => Finset.card_image_of_injective _
            (fun x y h => (Prod.mk.inj (Prod.mk.inj h).2).2)
        rw [Finset.sum_const_nat hEach, hD01 τ₁ hτ₁_r hrk1]
      rw [Finset.sum_congr rfl hInnerCard]
      have hSubBdry : G₁_bdry ⊆ G₁ := Finset.filter_subset _ G₁
      conv_lhs =>
        rw [← Finset.sdiff_union_of_subset hSubBdry,
          Finset.sum_union Finset.sdiff_disjoint]
      have hSumInt : ∑ τ₁ ∈ G₁ \ G₁_bdry, 2 * (S₂ τ₁).card = 4 * (G₁ \ G₁_bdry).card := by
        have h4 : ∀ τ₁ ∈ G₁ \ G₁_bdry, 2 * (S₂ τ₁).card = 4 := by
          intro τ₁ hm
          obtain ⟨hτ₁, hnb⟩ := Finset.mem_sdiff.mp hm
          rw [(hG₁_int_props τ₁ hτ₁ hnb).1]
        rw [Finset.sum_const_nat h4, mul_comm]
      have hSumBdry : ∑ τ₁ ∈ G₁_bdry, 2 * (S₂ τ₁).card = 2 * G₁_bdry.card := by
        have h2 : ∀ τ₁ ∈ G₁_bdry, 2 * (S₂ τ₁).card = 2 := by
          intro τ₁ hm
          rw [hFib_bdry τ₁ hm]
        rw [Finset.sum_const_nat h2, mul_comm]
      rw [hSumInt, hSumBdry]
    rw [← hFlagsCard]
    symm
    let φMap (fl : ArrSign planes_core.length ×
        ArrSign planes_core.length × ArrSign planes_core.length) : Finset (Fin K₀.n) :=
      Finset.univ.filter (fun u =>
        @decide (Φ u = fl.1 ∨ Φ u = fl.2.1 ∨ Φ u = fl.2.2) (Classical.propDecidable _))
    have hφEval : ∀ {fl : ArrSign planes_core.length ×
        ArrSign planes_core.length × ArrSign planes_core.length},
        fl ∈ Flags_G →
        ∃ u₀ u₁ u₂ : Fin K₀.n,
          Φ u₀ = fl.1 ∧ Φ u₁ = fl.2.1 ∧ Φ u₂ = fl.2.2 ∧
          arrRank planes_core (Φ u₀) = 0 ∧
          arrRank planes_core (Φ u₁) = 1 ∧
          arrRank planes_core (Φ u₂) = 2 ∧
          arrSignLe (Φ u₀) (Φ u₁) ∧ arrSignLe (Φ u₁) (Φ u₂) ∧
          u₂ ∈ V_S₀ ∧ φMap fl = {u₀, u₁, u₂} := by
      intro fl hfl
      rcases Finset.mem_biUnion.mp hfl with ⟨τ₁, hτ₁_G₁, hfl_mid⟩
      rcases Finset.mem_biUnion.mp hfl_mid with ⟨τ₀, hτ₀_in, hfl_img⟩
      rcases Finset.mem_image.mp hfl_img with ⟨τ₂, hτ₂_S₂, rfl⟩
      obtain ⟨hτ₁_r, hrk1, hb₁⟩ := hMemG₁.mp hτ₁_G₁
      obtain ⟨hτ₀_r, hrk0, hle01⟩ := hMemVerts0.mp hτ₀_in
      obtain ⟨hτ₂_G₂, hle12⟩ := hMemS₂.mp hτ₂_S₂
      obtain ⟨hτ₂_r, hrk2, hb₂⟩ := hMemG₂.mp hτ₂_G₂
      have hb₀ : arrBary planes_core R_box τ₀ ∈ annSurfCarrier K_core :=
        hDownSurf hτ₀_r hτ₁_r hle01 hb₁
      obtain ⟨u₀, hΦu₀, _⟩ := hLiftSurf τ₀ hτ₀_r hb₀
      obtain ⟨u₁, hΦu₁, _⟩ := hLiftSurf τ₁ hτ₁_r hb₁
      obtain ⟨u₂, hΦu₂, hu₂_VS⟩ := hLiftSurf τ₂ hτ₂_r hb₂
      refine ⟨u₀, u₁, u₂, hΦu₀, hΦu₁, hΦu₂, hΦu₀ ▸ hrk0, hΦu₁ ▸ hrk1, hΦu₂ ▸ hrk2,
        hΦu₀ ▸ hΦu₁ ▸ hle01, hΦu₁ ▸ hΦu₂ ▸ hle12, hu₂_VS, ?_⟩
      ext u
      simp only [φMap, Finset.mem_filter, Finset.mem_univ, true_and, @decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton, ← hΦu₀, ← hΦu₁, ← hΦu₂, hInj_Φ.eq_iff]
    refine Finset.card_bij (fun fl _ => φMap fl) ?_ ?_ ?_
    · intro fl hfl
      obtain ⟨u₀, u₁, u₂, _, _, _, hrk0, hrk1, hrk2, hle01, hle12, hu₂_VS, hφEq⟩ := hφEval hfl
      obtain ⟨τ, hτ, hdTri⟩ := hS₀_bwd u₀ u₁ u₂ hrk0 hrk1 hrk2 hle01 hle12 hu₂_VS
      rw [hφEq, ← hdTri, List.mem_toFinset]
      exact List.mem_map_of_mem hτ
    · intro fl₁ hfl₁ fl₂ hfl₂ hφEq
      obtain ⟨u₀, u₁, u₂, h10, h11, h12, hrk0_1, hrk1_1, hrk2_1, _, _, _, hEq₁⟩ := hφEval hfl₁
      obtain ⟨v₀, v₁, v₂, h20, h21, h22, hrk0_2, hrk1_2, hrk2_2, _, _, _, hEq₂⟩ := hφEval hfl₂
      rw [hEq₁, hEq₂] at hφEq
      obtain ⟨rfl, rfl, rfl⟩ := hFlagUniq hφEq hrk0_1 hrk1_1 hrk2_1 hrk0_2 hrk1_2 hrk2_2
      exact Prod.ext (h10.symm.trans h20) (Prod.ext (h11.symm.trans h21) (h12.symm.trans h22))
    · intro f hf
      rw [List.mem_toFinset] at hf
      rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
      obtain ⟨u₀, u₁, u₂, _, _, hrk0, hrk1, hrk2, hle01, hle12, _, hu1_VS, hu2_VS, _, hori⟩ :=
        hS₀_fwd τ hτ
      have hdTri := (hTriVertSet (hori.imp And.left And.left)).1
      have hfl_mem : (Φ u₀, Φ u₁, Φ u₂) ∈ Flags_G := by
        refine Finset.mem_biUnion.mpr
          ⟨Φ u₁, hMemG₁.mpr ⟨hVertReal u₁, hrk1, (hMemVS₀ u₁).mp hu1_VS⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨Φ u₀, hMemVerts0.mpr ⟨hVertReal u₀, hrk0, hle01⟩, ?_⟩
        exact Finset.mem_image_of_mem _
          (hMemS₂.mpr ⟨hMemG₂.mpr ⟨hVertReal u₂, hrk2, (hMemVS₀ u₂).mp hu2_VS⟩, hle12⟩)
      refine ⟨(Φ u₀, Φ u₁, Φ u₂), hfl_mem, ?_⟩
      rw [hdTri]
      ext u
      simp only [φMap, Finset.mem_filter, Finset.mem_univ, true_and, @decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton, hInj_Φ.eq_iff]
  have hChi : annNegTwoChi S₀' = -2 * ((G₀.card : ℤ) - (G₁.card : ℤ) + (G₂.card : ℤ)) := by
    have hG₁_split : (G₁ \ G₁_bdry).card + G₁_bdry.card = G₁.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ G₁)
    unfold annNegTwoChi
    rw [hTriLen, hBdryEdgeLen, hVertLen]
    omega
  exact ⟨hNodup_dir, hBdryCar, hChi⟩


theorem flag_surf_all_ranks_vertex_fans (planes_core : List (R3 × ℝ)) (R_box : ℝ)
    (K_core : List AnnTri3)
    (chambers_W : Finset (ArrSign planes_core.length))
    (hChW_ne : chambers_W.Nonempty)
    (hChW_rk3 : ∀ τ ∈ chambers_W,
      τ ∈ arrRealizable planes_core R_box ∧ arrRank planes_core τ = 3)
    (hPoset : ArrPosetDiamondAndCarrierSpec planes_core R_box 1)
    (hEuler : ArrPolytopeAndCentralEulerSpec planes_core R_box)
    (hOri_Kc : IsOrientedTriSurf2 K_core)
    (hSubAct : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ annSurfCarrier K_core →
      σ ∈ arrActiveVerts planes_core R_box chambers_W)
    (hSurfStrata :
      let undirEdges := (annBdryEdges K_core) ++
        (annDirEdges K_core).filter (fun e =>
          @decide ((e.2, e.1) ∈ annDirEdges K_core ∧ lexLeR3 e.1 e.2)
            (Classical.propDecidable _))
      let triOpen (Δ : AnnTri3) : Set R3 :=
        annTriSet Δ \ (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1)
      undirEdges.Nodup ∧
      annNegTwoChi K_core =
        -2 * (((annSurfVerts K_core).length : ℤ) - (undirEdges.length : ℤ) + (K_core.length : ℤ)) ∧
      (∀ Δ₁ ∈ K_core, ∀ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ →
        ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) ≠ {Δ₂.1, Δ₂.2.1, Δ₂.2.2} ∧
        annTriSet Δ₁ ∩ annTriSet Δ₂ ⊆
          segment ℝ Δ₁.1 Δ₁.2.1 ∪ segment ℝ Δ₁.2.1 Δ₁.2.2 ∪ segment ℝ Δ₁.2.2 Δ₁.1 ∧
        Disjoint (triOpen Δ₁) (triOpen Δ₂)) ∧
      (∀ z ∈ annSurfCarrier K_core,
        (z ∈ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∃! e : R3 × R3, e ∈ undirEdges ∧ z ∈ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∃! Δ : AnnTri3, Δ ∈ K_core ∧ z ∈ triOpen Δ))) ∧
      (∀ e ∈ annDirEdges K_core,
        (e ∈ annBdryEdges K_core →
          ∃ Δ ∈ K_core,
            e ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] ∧
            (∀ Δ' ∈ K_core, (annTriSet Δ' ∩ openSegment ℝ e.1 e.2).Nonempty → Δ' = Δ)) ∧
        (e ∉ annBdryEdges K_core →
          (e.2, e.1) ∈ annDirEdges K_core ∧
          ∃ Δ₁ ∈ K_core, ∃ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ ∧
            e ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] ∧
            (e.2, e.1) ∈ [(Δ₂.1, Δ₂.2.1), (Δ₂.2.1, Δ₂.2.2), (Δ₂.2.2, Δ₂.1)] ∧
            (∀ Δ₃ ∈ K_core, (annTriSet Δ₃ ∩ openSegment ℝ e.1 e.2).Nonempty →
              Δ₃ = Δ₁ ∨ Δ₃ = Δ₂) ∧
            (∀ p₀ ∈ segment ℝ e.1 e.2, ∀ p₁ ∈ segment ℝ e.1 e.2, p₀ ≠ p₁ →
              ∀ q₁ ∈ annTriSet Δ₁ \ segment ℝ e.1 e.2,
              ∀ q₂ ∈ annTriSet Δ₂ \ segment ℝ e.1 e.2,
                inner ℝ (crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1))
                  (crossR3 (p₁ - p₀) (q₁ - p₀)) *
                inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1))
                  (crossR3 (p₁ - p₀) (q₂ - p₀)) < 0))))
    (hFanCrit : ∀ (arrows : List (R3 × R3)) (v : R3),
      arrows ≠ [] →
      (∀ e ∈ arrows, e.1 ≠ e.2 ∧ v ≠ e.1 ∧ v ≠ e.2) →
      (arrows.map Prod.fst).Nodup →
      (arrows.map Prod.snd).Nodup →
      (∀ e ∈ arrows, (e.2, e.1) ∉ arrows) →
      (∀ u₁ ∈ arrows.map Prod.fst ++ arrows.map Prod.snd,
       ∀ u₂ ∈ arrows.map Prod.fst ++ arrows.map Prod.snd,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ arrows ∨ (y, x) ∈ arrows) u₁ u₂) →
      IsValidVertexFan arrows v)
    (hTriSubdiv : ∀ Δ ∈ K_core,
      let F₀ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₁ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₂ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let bdryΔ := segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
      (∀ σ ∈ arrRealizable planes_core R_box, arrBary planes_core R_box σ ∈ annTriSet Δ →
        arrClosedFace planes_core R_box σ ⊆ annTriSet Δ ∧
        arrRank planes_core σ ≤ 2 ∧
        (arrBary planes_core R_box σ ∈ bdryΔ → arrRank planes_core σ ≤ 1)) ∧
      (∀ σ ∈ F₀ ∪ F₁, ∃ τ₂ ∈ F₂, arrSignLe σ τ₂) ∧
      (∀ p q : R3, (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
        let F₀_seg := F₀.filter (fun σ =>
          @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        let F₁_seg := F₁.filter (fun σ =>
          @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        segment ℝ p q = (⋃ τ₁ ∈ F₁_seg, arrClosedFace planes_core R_box τ₁) ∧
        F₁_seg.card = F₀_seg.card + 1 ∧
        (∀ τ₀ ∈ F₀, arrBary planes_core R_box τ₀ ∈ segment ℝ p q →
          ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁)) ∧
      (∀ τ₀ ∈ F₀, ∀ τ₂_a ∈ F₂, ∀ τ₂_b ∈ F₂,
        arrSignLe τ₀ τ₂_a → arrSignLe τ₀ τ₂_b →
        Relation.ReflTransGen (fun x y =>
          x ∈ F₂ ∧ y ∈ F₂ ∧ arrSignLe τ₀ x ∧ arrSignLe τ₀ y ∧
          ∃ τ₁ ∈ F₁, arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ x ∧ arrSignLe τ₁ y) τ₂_a τ₂_b))
    (S₀ : List (Fin (arrBuildCombMan3 planes_core R_box chambers_W).n ×
                 Fin (arrBuildCombMan3 planes_core R_box chambers_W).n ×
                 Fin (arrBuildCombMan3 planes_core R_box chambers_W).n))
    (hInj_pos : Function.Injective (arrBuildCombMan3 planes_core R_box chambers_W).pos)
    (hNodup_dTri : (S₀.map dTriFinset).Nodup)
    (hNodup_dir :
      let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
      (annDirEdges (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2)))).Nodup)
    (hS₀_iff :
      let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
      let Φ := arrVertOf planes_core R_box chambers_W
      let V_S₀ : Finset (Fin K₀.n) :=
        Finset.univ.filter (fun v =>
          @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
      ∀ f : Finset (Fin K₀.n),
        (∃ τ ∈ S₀, dTriFinset τ = f) ↔
          ∃ u₀ u₁ u₂ : Fin K₀.n,
            f = {u₀, u₁, u₂} ∧
            arrRank planes_core (Φ u₀) = 0 ∧
            arrRank planes_core (Φ u₁) = 1 ∧
            arrRank planes_core (Φ u₂) = 2 ∧
            arrSignLe (Φ u₀) (Φ u₁) ∧
            arrSignLe (Φ u₁) (Φ u₂) ∧
            u₂ ∈ V_S₀) :
    let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
    let S₀' := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
    ∀ v ∈ annSurfVerts S₀', IsValidVertexFan (annLinkArrows S₀' v) v :=
by
  
  have hRTG_symm : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ {a b : α},
      Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hSymm a b h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hxy _ ih => exact ih.tail (hSymm _ _ hxy)
  have hRTG_map : ∀ {α β : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop} (f : α → β),
      (∀ x y, R₁ x y → R₂ (f x) (f y)) → ∀ {a b : α},
      Relation.ReflTransGen R₁ a b → Relation.ReflTransGen R₂ (f a) (f b) := by
    intro α β R₁ R₂ f hMap a b h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hxy _ ih => exact (Relation.ReflTransGen.single (hMap _ _ hxy)).trans ih
  have hCard3_dist : ∀ {β : Type} [DecidableEq β] {x y z : β},
      ({x, y, z} : Finset β).card = 3 → x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    intro β _ x y z hcard
    have hPairId : ∀ w : β, ({w, w} : Finset β) = {w} := fun w => by ext u; simp
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hle : ({x, x, z} : Finset β).card ≤ 2 := by
        rw [Finset.insert_idem]
        exact Finset.card_le_two
      omega
    · rintro rfl
      have hle : ({x, y, y} : Finset β).card ≤ 2 := by
        rw [hPairId y]
        exact Finset.card_le_two
      omega
    · rintro rfl
      have hle : ({x, y, x} : Finset β).card ≤ 2 := by
        rw [Finset.insert_comm x y {x}, hPairId x]
        exact Finset.card_le_two
      omega
  have hCard3_of_dist : ∀ {β : Type} [DecidableEq β] {x y z : β},
      x ≠ y → y ≠ z → x ≠ z → ({x, y, z} : Finset β).card = 3 := by
    intro β _ x y z hxy hyz hxz
    have hx : x ∉ ({y, z} : Finset β) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy, hxz⟩
    have hy : y ∉ ({z} : Finset β) := by
      simp only [Finset.mem_singleton]
      exact hyz
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_singleton]
  have hMatchPair : ∀ {β : Type} [DecidableEq β] {u b c x y : β},
      ({u, b, c} : Finset β) = {u, x, y} →
      u ≠ b → u ≠ c → b ≠ c →
      (b = x ∧ c = y) ∨ (b = y ∧ c = x) := by
    intro β _ u b c x y hEq hub huc hbc
    have hb_mem : b ∈ ({u, x, y} : Finset β) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})
    have hc_mem : c ∈ ({u, x, y} : Finset β) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem hc_mem
    rcases hb_mem with rfl | rfl | rfl
    · exact False.elim (hub rfl)
    · rcases hc_mem with rfl | rfl | rfl
      · exact False.elim (huc rfl)
      · exact False.elim (hbc rfl)
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hc_mem with rfl | rfl | rfl
      · exact False.elim (huc rfl)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hbc rfl)
  let linkOpt (v : R3) (t : AnnTri3) : Option (R3 × R3) :=
    if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
    else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
    else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
    else none
  have hLinkOpt_of_corners : ∀ (v : R3) (t : AnnTri3),
      t.1 ≠ t.2.1 → t.2.1 ≠ t.2.2 → t.1 ≠ t.2.2 →
      (v = t.1 → linkOpt v t = some (t.2.1, t.2.2)) ∧
      (v = t.2.1 → linkOpt v t = some (t.2.2, t.1)) ∧
      (v = t.2.2 → linkOpt v t = some (t.1, t.2.1)) := by
    intro v t h12 _h23 h13
    refine ⟨?_, ?_, ?_⟩
    · intro hv
      have hd1 : @decide (v = t.1) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hv
      dsimp only [linkOpt]
      rw [hd1]; rfl
    · intro hv
      have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (hv ▸ h12.symm)
      have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hv
      dsimp only [linkOpt]
      rw [hd1, hd2]; rfl
    · intro hv
      have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (hv ▸ h13.symm)
      have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (hv ▸ _h23.symm)
      have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hv
      dsimp only [linkOpt]
      rw [hd1, hd2, hd3]; rfl
  have hLinkOpt_cases : ∀ (v : R3) (t : AnnTri3) (e : R3 × R3),
      linkOpt v t = some e →
      (v = t.1 ∧ e = (t.2.1, t.2.2)) ∨
      (v = t.2.1 ∧ e = (t.2.2, t.1)) ∨
      (v = t.2.2 ∧ e = (t.1, t.2.1)) := by
    intro v t e hopt
    dsimp only [linkOpt] at hopt
    by_cases h1 : v = t.1
    · rw [@decide_eq_true _ (Classical.propDecidable _) h1] at hopt
      exact Or.inl ⟨h1, (Option.some.inj hopt).symm⟩
    · rw [@decide_eq_false _ (Classical.propDecidable _) h1] at hopt
      by_cases h2 : v = t.2.1
      · rw [@decide_eq_true _ (Classical.propDecidable _) h2] at hopt
        exact Or.inr (Or.inl ⟨h2, (Option.some.inj hopt).symm⟩)
      · rw [@decide_eq_false _ (Classical.propDecidable _) h2] at hopt
        by_cases h3 : v = t.2.2
        · rw [@decide_eq_true _ (Classical.propDecidable _) h3] at hopt
          exact Or.inr (Or.inr ⟨h3, (Option.some.inj hopt).symm⟩)
        · rw [@decide_eq_false _ (Classical.propDecidable _) h3] at hopt
          nomatch hopt
  have hSideSub : ∀ (Δ : AnnTri3) (p q : R3),
      (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
      segment ℝ p q ⊆ annTriSet Δ := by
    intro Δ p q hpq
    rw [← convexHull_pair p q]
    apply convexHull_mono
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hpq with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl

  
  have h_s3 : ∀ (n : ℕ) (pos : Fin n → R3)
      (S : List (Fin n × Fin n × Fin n)),
      Function.Injective pos →
      (∀ τ ∈ S, (dTriFinset τ).card = 3) →
      (S.map dTriFinset).Nodup →
      (annDirEdges (S.map (fun τ => (pos τ.1, pos τ.2.1, pos τ.2.2)))).Nodup →
      (∀ (u_v a b : Fin n),
        (∃ c₁ : Fin n, ∃ τ₁ ∈ S, dTriFinset τ₁ = {u_v, a, c₁}) →
        (∃ c₂ : Fin n, ∃ τ₂ ∈ S, dTriFinset τ₂ = {u_v, b, c₂}) →
        Relation.ReflTransGen
          (fun x y : Fin n => ∃ τ ∈ S, dTriFinset τ = {u_v, x, y}) a b) →
      let S' := S.map (fun τ => (pos τ.1, pos τ.2.1, pos τ.2.2))
      ∀ v ∈ annSurfVerts S', IsValidVertexFan (annLinkArrows S' v) v := by
    clear hChW_ne hChW_rk3 hPoset hEuler hOri_Kc hSubAct hSurfStrata hTriSubdiv
      S₀ hInj_pos hNodup_dTri hNodup_dir hS₀_iff
    intro n pos S hInj hCard3 hNodup_d hNodup_e hIdxConn S' v hv
    let mapPos (τ : Fin n × Fin n × Fin n) : AnnTri3 := (pos τ.1, pos τ.2.1, pos τ.2.2)
    have hS'_eq : S' = S.map mapPos := rfl
    let arrows := annLinkArrows S' v
    have hArrows_eq : arrows = S'.filterMap (linkOpt v) := rfl
    have hTriDist : ∀ τ ∈ S,
        τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.1 ≠ τ.2.2 ∧
        pos τ.1 ≠ pos τ.2.1 ∧ pos τ.2.1 ≠ pos τ.2.2 ∧ pos τ.1 ≠ pos τ.2.2 := by
      intro τ hτ
      obtain ⟨h12, h23, h13⟩ := hCard3_dist (hCard3 τ hτ)
      exact ⟨h12, h23, h13, hInj.ne h12, hInj.ne h23, hInj.ne h13⟩
    have hv_ex : ∃ u_v : Fin n, ∃ τ₀ ∈ S, u_v ∈ dTriFinset τ₀ ∧ v = pos u_v := by
      let _ : DecidableEq R3 := Classical.decEq R3
      have hv' : v ∈ (S'.flatMap fun t => [t.1, t.2.1, t.2.2]).dedup := hv
      rw [List.mem_dedup, List.mem_flatMap] at hv'
      rcases hv' with ⟨t₀, ht₀, hv_t₀⟩
      rcases List.mem_map.mp ht₀ with ⟨τ₀, hτ₀, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t₀
      rcases hv_t₀ with rfl | rfl | rfl
      · exact ⟨τ₀.1, τ₀, hτ₀, by simp [dTriFinset], rfl⟩
      · exact ⟨τ₀.2.1, τ₀, hτ₀, by simp [dTriFinset], rfl⟩
      · exact ⟨τ₀.2.2, τ₀, hτ₀, by simp [dTriFinset], rfl⟩
    obtain ⟨u_v, τ₀, hτ₀, hu_v_τ₀, hv_pos⟩ := hv_ex
    have hNe_arrows : arrows ≠ [] := by
      obtain ⟨_, _, _, hp12, hp23, hp13⟩ := hTriDist τ₀ hτ₀
      have hCorners := hLinkOpt_of_corners v (mapPos τ₀) hp12 hp23 hp13
      have hex_e : ∃ e₀, linkOpt v (mapPos τ₀) = some e₀ := by
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_v_τ₀
        rcases hu_v_τ₀ with rfl | rfl | rfl
        · exact ⟨_, hCorners.1 hv_pos⟩
        · exact ⟨_, hCorners.2.1 hv_pos⟩
        · exact ⟨_, hCorners.2.2 hv_pos⟩
      obtain ⟨e₀, he₀⟩ := hex_e
      have hmem : e₀ ∈ arrows := by
        rw [hArrows_eq, List.mem_filterMap]
        exact ⟨mapPos τ₀, List.mem_map_of_mem hτ₀, he₀⟩
      exact List.ne_nil_of_mem hmem
    have hArrowData : ∀ e ∈ arrows,
        (e.1 ≠ e.2 ∧ v ≠ e.1 ∧ v ≠ e.2) ∧
        ∃ τ ∈ S, ∃ a c : Fin n,
          linkOpt v (mapPos τ) = some e ∧
          e = (pos a, pos c) ∧
          dTriFinset τ = {u_v, a, c} := by
      intro e he
      rw [hArrows_eq, List.mem_filterMap] at he
      rcases he with ⟨t, ht, hopt⟩
      rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
      obtain ⟨_, _, _, hp12, hp23, hp13⟩ := hTriDist τ hτ
      rcases hLinkOpt_cases v (mapPos τ) e hopt with ⟨hv1, rfl⟩ | ⟨hv2, rfl⟩ | ⟨hv3, rfl⟩
      · have huv : u_v = τ.1 := hInj (hv_pos.symm.trans hv1)
        subst huv
        exact ⟨⟨hp23, hv1 ▸ hp12, hv1 ▸ hp13⟩,
          τ, hτ, τ.2.1, τ.2.2, hopt, rfl, rfl⟩
      · have huv : u_v = τ.2.1 := hInj (hv_pos.symm.trans hv2)
        subst huv
        have hdf : dTriFinset τ = {τ.2.1, τ.2.2, τ.1} := by
          dsimp only [dTriFinset]
          rw [Finset.insert_comm τ.1 τ.2.1 {τ.2.2}, Finset.pair_comm τ.1 τ.2.2]
        exact ⟨⟨hp13.symm, hv2 ▸ hp23, hv2 ▸ hp12.symm⟩,
          τ, hτ, τ.2.2, τ.1, hopt, rfl, hdf⟩
      · have huv : u_v = τ.2.2 := hInj (hv_pos.symm.trans hv3)
        subst huv
        have hdf : dTriFinset τ = {τ.2.2, τ.1, τ.2.1} := by
          dsimp only [dTriFinset]
          rw [Finset.pair_comm τ.2.1 τ.2.2, Finset.insert_comm τ.1 τ.2.2 {τ.2.1}]
        exact ⟨⟨hp12, hv3 ▸ hp13.symm, hv3 ▸ hp23.symm⟩,
          τ, hτ, τ.1, τ.2.1, hopt, rfl, hdf⟩
    have hSublist1 : ∀ {α : Type} {x a b c : α}, x ∈ [a, b, c] → [x].Sublist [a, b, c] := by
      intro α x a b c hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact List.Sublist.cons_cons x (List.nil_sublist _)
      · exact List.Sublist.cons a (List.Sublist.cons_cons x (List.nil_sublist _))
      · exact List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons_cons x (List.nil_sublist _)))
    let fstEdge (t : AnnTri3) : List (R3 × R3) :=
      match linkOpt v t with
      | some e => [(v, e.1)]
      | none => []
    let sndEdge (t : AnnTri3) : List (R3 × R3) :=
      match linkOpt v t with
      | some e => [(e.2, v)]
      | none => []
    have hFstEq : ∀ l : List AnnTri3,
        ((l.filterMap (linkOpt v)).map Prod.fst).map (Prod.mk v) = l.flatMap fstEdge := by
      intro l
      induction l with
      | nil => rfl
      | cons t ts ih =>
        cases h : linkOpt v t with
        | none => simp [List.filterMap_cons_none h, fstEdge, h, ih]
        | some e => simp [List.filterMap_cons_some h, fstEdge, h, ih]
    have hSndEq : ∀ l : List AnnTri3,
        ((l.filterMap (linkOpt v)).map Prod.snd).map (fun y => (y, v)) = l.flatMap sndEdge := by
      intro l
      induction l with
      | nil => rfl
      | cons t ts ih =>
        cases h : linkOpt v t with
        | none => simp [List.filterMap_cons_none h, sndEdge, h, ih]
        | some e => simp [List.filterMap_cons_some h, sndEdge, h, ih]
    have hNodup_fst : (arrows.map Prod.fst).Nodup := by
      apply List.Nodup.of_map (Prod.mk v)
      rw [hArrows_eq, hFstEq S']
      refine List.Nodup.sublist (List.Sublist.flatMap_right S' ?_) hNodup_e
      intro t _ht
      cases h : linkOpt v t with
      | none => simp [fstEdge, h]
      | some e =>
        change (match linkOpt v t with | some e => [(v, e.1)] | none => []).Sublist _
        rw [h]
        dsimp only
        apply hSublist1
        rcases hLinkOpt_cases v t e h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hNodup_snd : (arrows.map Prod.snd).Nodup := by
      apply List.Nodup.of_map (fun y => (y, v))
      rw [hArrows_eq, hSndEq S']
      refine List.Nodup.sublist (List.Sublist.flatMap_right S' ?_) hNodup_e
      intro t _ht
      cases h : linkOpt v t with
      | none => simp [sndEdge, h]
      | some e =>
        change (match linkOpt v t with | some e => [(e.2, v)] | none => []).Sublist _
        rw [h]
        dsimp only
        apply hSublist1
        rcases hLinkOpt_cases v t e h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hNoRev : ∀ e ∈ arrows, (e.2, e.1) ∉ arrows := by
      intro e he hrev
      obtain ⟨⟨hne_e, _, _⟩, τ₁, hτ₁, a₁, c₁, hopt₁, he_eq, hdf₁⟩ := hArrowData e he
      obtain ⟨_, τ₂, hτ₂, a₂, c₂, hopt₂, hrev_eq, hdf₂⟩ := hArrowData (e.2, e.1) hrev
      have ha₂ : a₂ = c₁ := hInj (by have := congrArg Prod.fst hrev_eq; rw [he_eq] at this; exact this.symm)
      have hc₂ : c₂ = a₁ := hInj (by have := congrArg Prod.snd hrev_eq; rw [he_eq] at this; exact this.symm)
      have hdf_eq : dTriFinset τ₁ = dTriFinset τ₂ := by
        rw [hdf₁, hdf₂, ha₂, hc₂, Finset.pair_comm a₁ c₁]
      have hτ_eq : τ₁ = τ₂ := List.inj_on_of_nodup_map hNodup_d hτ₁ hτ₂ hdf_eq
      subst hτ_eq
      have he_swap : e = (e.2, e.1) := Option.some.inj (hopt₁.symm.trans hopt₂)
      exact hne_e (congrArg Prod.fst he_swap)
    have hStepBwd : ∀ x y : Fin n,
        (∃ τ ∈ S, dTriFinset τ = {u_v, x, y}) →
        (pos x, pos y) ∈ arrows ∨ (pos y, pos x) ∈ arrows := by
      rintro x y ⟨τ, hτ, hdf⟩
      obtain ⟨h12, h23, h13, hp12, hp23, hp13⟩ := hTriDist τ hτ
      have hCorners := hLinkOpt_of_corners v (mapPos τ) hp12 hp23 hp13
      have huv_in : u_v ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin n)) := by
        change u_v ∈ dTriFinset τ
        rw [hdf]
        exact Finset.mem_insert_self u_v {x, y}
      simp only [Finset.mem_insert, Finset.mem_singleton] at huv_in
      rcases huv_in with rfl | rfl | rfl
      · rcases hMatchPair hdf h12 h13 h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (List.mem_filterMap.mpr ⟨mapPos τ, List.mem_map_of_mem hτ, hCorners.1 hv_pos⟩)
        · exact Or.inr (List.mem_filterMap.mpr ⟨mapPos τ, List.mem_map_of_mem hτ, hCorners.1 hv_pos⟩)
      · have hdf' : ({τ.2.1, τ.2.2, τ.1} : Finset (Fin n)) = {τ.2.1, x, y} := by
          rw [← hdf]
          dsimp only [dTriFinset]
          rw [Finset.pair_comm τ.2.2 τ.1, Finset.insert_comm τ.2.1 τ.1 {τ.2.2}]
        rcases hMatchPair hdf' h23 h12.symm h13.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (List.mem_filterMap.mpr ⟨mapPos τ, List.mem_map_of_mem hτ, hCorners.2.1 hv_pos⟩)
        · exact Or.inr (List.mem_filterMap.mpr ⟨mapPos τ, List.mem_map_of_mem hτ, hCorners.2.1 hv_pos⟩)
      · have hdf' : ({τ.2.2, τ.1, τ.2.1} : Finset (Fin n)) = {τ.2.2, x, y} := by
          rw [← hdf]
          dsimp only [dTriFinset]
          rw [Finset.insert_comm τ.2.2 τ.1 {τ.2.1}, Finset.pair_comm τ.2.2 τ.2.1]
        rcases hMatchPair hdf' h13.symm h23.symm h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (List.mem_filterMap.mpr ⟨mapPos τ, List.mem_map_of_mem hτ, hCorners.2.2 hv_pos⟩)
        · exact Or.inr (List.mem_filterMap.mpr ⟨mapPos τ, List.mem_map_of_mem hτ, hCorners.2.2 hv_pos⟩)
    have hEndpointLift : ∀ p ∈ arrows.map Prod.fst ++ arrows.map Prod.snd,
        ∃ u : Fin n, p = pos u ∧ ∃ w : Fin n, ∃ τ ∈ S, dTriFinset τ = {u_v, u, w} := by
      intro p hp
      rw [List.mem_append, List.mem_map, List.mem_map] at hp
      rcases hp with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · obtain ⟨_, τ, hτ, a, c, _, rfl, hdf⟩ := hArrowData e he
        exact ⟨a, rfl, c, τ, hτ, hdf⟩
      · obtain ⟨_, τ, hτ, a, c, _, rfl, hdf⟩ := hArrowData e he
        exact ⟨c, rfl, a, τ, hτ, hdf.trans (congrArg (insert u_v) (Finset.pair_comm a c))⟩
    refine hFanCrit arrows v hNe_arrows (fun e he => (hArrowData e he).1)
      hNodup_fst hNodup_snd hNoRev ?_
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨u₁, rfl, hw₁⟩ := hEndpointLift p₁ hp₁
    obtain ⟨u₂, rfl, hw₂⟩ := hEndpointLift p₂ hp₂
    exact hRTG_map pos hStepBwd (hIdxConn u_v u₁ u₂ hw₁ hw₂)

  
  let R_side (v : R3) (Δ₁ Δ₂ : AnnTri3) : Prop :=
    Δ₁ ∈ K_core ∧ Δ₂ ∈ K_core ∧
    ∃ p q : R3,
      (p, q) ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] ∧
      openSegment ℝ p q ⊆ annTriSet Δ₂ ∧
      v ∈ segment ℝ p q
  have h_s4 : ∀ (v : R3) (Δ_a : AnnTri3), Δ_a ∈ K_core →
      ∀ (Δ_b : AnnTri3), Δ_b ∈ K_core →
      v ∈ annTriSet Δ_a → v ∈ annTriSet Δ_b →
      Relation.ReflTransGen (R_side v) Δ_a Δ_b := by
    clear hChW_ne hChW_rk3 hPoset hEuler hSubAct hFanCrit hTriSubdiv
      S₀ hInj_pos hNodup_dTri hNodup_dir hS₀_iff h_s3
    intro v Δ_a hΔ_a Δ_b hΔ_b hv_a hv_b
    have hTwoWay : ∀ (Δ₁ Δ₂ : AnnTri3), Δ₁ ∈ K_core → Δ₂ ∈ K_core →
        ∀ p q : R3,
          (p, q) ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] →
          (q, p) ∈ [(Δ₂.1, Δ₂.2.1), (Δ₂.2.1, Δ₂.2.2), (Δ₂.2.2, Δ₂.1)] →
          v ∈ segment ℝ p q →
          R_side v Δ₁ Δ₂ ∧ R_side v Δ₂ Δ₁ := by
      intro Δ₁ Δ₂ h1 h2 p q hpq hqp hv_pq
      refine ⟨⟨h1, h2, p, q, hpq, ?_, hv_pq⟩, ⟨h2, h1, q, p, hqp, ?_, ?_⟩⟩
      · rw [openSegment_symm ℝ p q]
        exact (openSegment_subset_segment ℝ q p).trans (hSideSub Δ₂ q p hqp)
      · rw [openSegment_symm ℝ q p]
        exact (openSegment_subset_segment ℝ p q).trans (hSideSub Δ₁ p q hpq)
      · rwa [segment_symm ℝ q p]
    by_cases hEq : Δ_a = Δ_b
    · subst hEq; exact Relation.ReflTransGen.refl
    · obtain ⟨_, _, hPair, hStrata, hEdge⟩ := hSurfStrata
      have hv_car : v ∈ annSurfCarrier K_core := ⟨Δ_a, hΔ_a, hv_a⟩
      rcases hStrata v hv_car with ⟨hv_vert, _, _⟩ | ⟨_, ⟨e₀, ⟨he₀_u, hv_open⟩, _⟩, _⟩ |
          ⟨_, _, ⟨Δ₀, ⟨hΔ₀, hv_open⟩, _⟩⟩
      · 
        have hNotOppSeg : ∀ a b c : R3,
            ¬ Collinear ℝ ({a, b, c} : Set R3) → a ∉ segment ℝ b c := by
          intro a b c hNC ha_seg
          apply hNC
          rcases ha_seg with ⟨α, β, _, _, hαβ, ha_eq⟩
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨b, c - b, ?_⟩
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl
          · refine ⟨β, ?_⟩
            rw [vadd_eq_add, ← ha_eq]
            have hα : α = 1 - β := by linarith
            rw [hα, sub_smul, one_smul, smul_sub]
            abel
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp [vadd_eq_add]⟩
        have hNCDist : ∀ Δ ∈ K_core, Δ.1 ≠ Δ.2.1 ∧ Δ.2.1 ≠ Δ.2.2 ∧ Δ.1 ≠ Δ.2.2 := by
          intro Δ hΔ
          have hNC1 := hOri_Kc.2.2.1 Δ hΔ
          have hNC2 : ¬ Collinear ℝ ({Δ.2.1, Δ.2.2, Δ.1} : Set R3) := by
            have hset : ({Δ.2.1, Δ.2.2, Δ.1} : Set R3) = {Δ.1, Δ.2.1, Δ.2.2} := by
              ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rwa [hset]
          exact ⟨fun h => hNotOppSeg Δ.1 Δ.2.1 Δ.2.2 hNC1 (h ▸ left_mem_segment ℝ Δ.2.1 Δ.2.2),
            fun h => hNotOppSeg Δ.2.1 Δ.2.2 Δ.1 hNC2 (h ▸ left_mem_segment ℝ Δ.2.2 Δ.1),
            fun h => hNotOppSeg Δ.1 Δ.2.1 Δ.2.2 hNC1 (h ▸ right_mem_segment ℝ Δ.2.1 Δ.2.2)⟩
        have hVertInTri : ∀ Δ ∈ K_core, v ∈ annTriSet Δ →
            v ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) := by
          intro Δ hΔ hv_Δ
          let _ : DecidableEq R3 := Classical.decEq R3
          have hv' : v ∈ (K_core.flatMap fun t => [t.1, t.2.1, t.2.2]).dedup := hv_vert
          rw [List.mem_dedup, List.mem_flatMap] at hv'
          rcases hv' with ⟨Δ₀, hΔ₀, hv_Δ₀⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_Δ₀
          have hv_set₀ : v ∈ ({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            exact hv_Δ₀
          have hv_inter : v ∈ annTriSet Δ₀ ∩ annTriSet Δ :=
            ⟨subset_convexHull ℝ ({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) hv_set₀, hv_Δ⟩
          rw [hOri_Kc.2.2.2.1 Δ₀ hΔ₀ Δ hΔ] at hv_inter
          by_contra hv_not
          have hNC₀ := hOri_Kc.2.2.1 Δ₀ hΔ₀
          rcases hv_Δ₀ with rfl | rfl | rfl
          · have hsub : (({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) ∩ {Δ.1, Δ.2.1, Δ.2.2}) ⊆
                {Δ₀.2.1, Δ₀.2.2} := by
              rintro z ⟨hz₀, hz⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀ ⊢
              rcases hz₀ with rfl | hrest
              · exact False.elim (hv_not hz)
              · exact hrest
            have hseg : Δ₀.1 ∈ segment ℝ Δ₀.2.1 Δ₀.2.2 := by
              rw [← convexHull_pair Δ₀.2.1 Δ₀.2.2]
              exact convexHull_mono hsub hv_inter
            exact hNotOppSeg Δ₀.1 Δ₀.2.1 Δ₀.2.2 hNC₀ hseg
          · have hsub : (({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) ∩ {Δ.1, Δ.2.1, Δ.2.2}) ⊆
                {Δ₀.2.2, Δ₀.1} := by
              rintro z ⟨hz₀, hz⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀ ⊢
              rcases hz₀ with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact False.elim (hv_not hz)
              · exact Or.inl rfl
            have hseg : Δ₀.2.1 ∈ segment ℝ Δ₀.2.2 Δ₀.1 := by
              rw [← convexHull_pair Δ₀.2.2 Δ₀.1]
              exact convexHull_mono hsub hv_inter
            have hNC' : ¬ Collinear ℝ ({Δ₀.2.1, Δ₀.2.2, Δ₀.1} : Set R3) := by
              have hset : ({Δ₀.2.1, Δ₀.2.2, Δ₀.1} : Set R3) = {Δ₀.1, Δ₀.2.1, Δ₀.2.2} := by
                ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              rwa [hset]
            exact hNotOppSeg Δ₀.2.1 Δ₀.2.2 Δ₀.1 hNC' hseg
          · have hsub : (({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) ∩ {Δ.1, Δ.2.1, Δ.2.2}) ⊆
                {Δ₀.1, Δ₀.2.1} := by
              rintro z ⟨hz₀, hz⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀ ⊢
              rcases hz₀ with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hv_not hz)
            have hseg : Δ₀.2.2 ∈ segment ℝ Δ₀.1 Δ₀.2.1 := by
              rw [← convexHull_pair Δ₀.1 Δ₀.2.1]
              exact convexHull_mono hsub hv_inter
            have hNC' : ¬ Collinear ℝ ({Δ₀.2.2, Δ₀.1, Δ₀.2.1} : Set R3) := by
              have hset : ({Δ₀.2.2, Δ₀.1, Δ₀.2.1} : Set R3) = {Δ₀.1, Δ₀.2.1, Δ₀.2.2} := by
                ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              rwa [hset]
            exact hNotOppSeg Δ₀.2.2 Δ₀.1 Δ₀.2.1 hNC' hseg
        have hEmitProps : ∀ (Δ : AnnTri3) (e : R3 × R3),
            linkOpt v Δ = some e →
            (v, e.1) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] ∧
            (e.2, v) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] ∧
            ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) = {v, e.1, e.2} := by
          intro Δ e hopt
          rcases hLinkOpt_cases v Δ e hopt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨by simp, by simp, rfl⟩
          · refine ⟨by simp, by simp, ?_⟩
            ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          · refine ⟨by simp, by simp, ?_⟩
            ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hEmitUniq : ∀ Δ₁ ∈ K_core, ∀ Δ₂ ∈ K_core, ∀ e : R3 × R3,
            linkOpt v Δ₁ = some e → linkOpt v Δ₂ = some e → Δ₁ = Δ₂ := by
          intro Δ₁ h1 Δ₂ h2 e hopt1 hopt2
          by_contra hne'
          have hv1 := (hEmitProps Δ₁ e hopt1).2.2
          have hv2 := (hEmitProps Δ₂ e hopt2).2.2
          exact (hPair Δ₁ h1 Δ₂ h2 hne').1 (hv1.trans hv2.symm)
        have hEmitEx : ∀ Δ ∈ K_core, v ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) →
            ∃ e : R3 × R3, linkOpt v Δ = some e := by
          intro Δ hΔ hv_c
          obtain ⟨hd12, hd23, hd13⟩ := hNCDist Δ hΔ
          have hC := hLinkOpt_of_corners v Δ hd12 hd23 hd13
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_c
          rcases hv_c with h1 | h2 | h3
          · exact ⟨_, hC.1 h1⟩
          · exact ⟨_, hC.2.1 h2⟩
          · exact ⟨_, hC.2.2 h3⟩
        have hFanLin : ∃ (M : ℕ) (arrowAt : Fin M → R3 × R3),
            (annLinkArrows K_core v).Perm ((List.finRange M).map arrowAt) ∧
            ∀ (k : ℕ) (hk1 : k + 1 < M),
              (arrowAt ⟨k, Nat.lt_of_succ_lt hk1⟩).2 = (arrowAt ⟨k + 1, hk1⟩).1 := by
          obtain ⟨us, _, _, hBranch⟩ := hOri_Kc.2.2.2.2 v hv_vert
          rcases hBranch with ⟨_, hPerm⟩ | ⟨_, hPerm⟩
          · refine ⟨us.length,
              fun i => (us[i.val]'i.isLt,
                us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))),
              hPerm, ?_⟩
            intro k hk1
            dsimp only
            simp only [Nat.mod_eq_of_lt hk1]
          · refine ⟨us.length - 1,
              fun i => (us[i.val]'(by omega), us[i.val + 1]'(by omega)),
              hPerm, ?_⟩
            intro k hk1
            rfl
        obtain ⟨M, arrowAt, hPerm, hChain⟩ := hFanLin
        have hArrowMem : ∀ i : Fin M, ∃ Δ ∈ K_core, linkOpt v Δ = some (arrowAt i) := by
          intro i
          have hmem : arrowAt i ∈ annLinkArrows K_core v :=
            hPerm.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange i))
          exact List.mem_filterMap.mp hmem
        let triAt (i : Fin M) : AnnTri3 := Classical.choose (hArrowMem i)
        have hTriAt_mem : ∀ i : Fin M, triAt i ∈ K_core :=
          fun i => (Classical.choose_spec (hArrowMem i)).1
        have hTriAt_opt : ∀ i : Fin M, linkOpt v (triAt i) = some (arrowAt i) :=
          fun i => (Classical.choose_spec (hArrowMem i)).2
        have hFindIdx : ∀ Δ ∈ K_core, v ∈ annTriSet Δ → ∃ i : Fin M, triAt i = Δ := by
          intro Δ hΔ hv_Δ
          obtain ⟨e, hopt⟩ := hEmitEx Δ hΔ (hVertInTri Δ hΔ hv_Δ)
          have he_mem : e ∈ annLinkArrows K_core v :=
            List.mem_filterMap.mpr ⟨Δ, hΔ, hopt⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp he_mem) with ⟨i, _, hi_eq⟩
          exact ⟨i, hEmitUniq (triAt i) (hTriAt_mem i) Δ hΔ (arrowAt i)
            (hTriAt_opt i) (hi_eq.symm ▸ hopt)⟩
        obtain ⟨i_a, hia_eq⟩ := hFindIdx Δ_a hΔ_a hv_a
        obtain ⟨i_b, hib_eq⟩ := hFindIdx Δ_b hΔ_b hv_b
        have hAdjStep : ∀ (k : ℕ) (hk1 : k + 1 < M),
            let i₀ : Fin M := ⟨k, Nat.lt_of_succ_lt hk1⟩
            let i₁ : Fin M := ⟨k + 1, hk1⟩
            R_side v (triAt i₀) (triAt i₁) ∧ R_side v (triAt i₁) (triAt i₀) := by
          intro k hk1 i₀ i₁
          let z : R3 := (arrowAt i₀).2
          have hz1 : (arrowAt i₁).1 = z := (hChain k hk1).symm
          have hS0 : (z, v) ∈ [((triAt i₀).1, (triAt i₀).2.1),
              ((triAt i₀).2.1, (triAt i₀).2.2), ((triAt i₀).2.2, (triAt i₀).1)] :=
            (hEmitProps (triAt i₀) (arrowAt i₀) (hTriAt_opt i₀)).2.1
          have hS1 : (v, z) ∈ [((triAt i₁).1, (triAt i₁).2.1),
              ((triAt i₁).2.1, (triAt i₁).2.2), ((triAt i₁).2.2, (triAt i₁).1)] := by
            rw [← hz1]
            exact (hEmitProps (triAt i₁) (arrowAt i₁) (hTriAt_opt i₁)).1
          exact hTwoWay (triAt i₀) (triAt i₁) (hTriAt_mem i₀) (hTriAt_mem i₁) z v
            hS0 hS1 (right_mem_segment ℝ z v)
        have hFwd : ∀ (d a : ℕ) (had : a + d < M),
            Relation.ReflTransGen (R_side v) (triAt ⟨a, by omega⟩) (triAt ⟨a + d, had⟩) := by
          intro d
          induction d with
          | zero =>
            intro a had
            have hfin : (⟨a + 0, had⟩ : Fin M) = ⟨a, by omega⟩ := by ext; simp
            exact hfin ▸ Relation.ReflTransGen.refl
          | succ d ih =>
            intro a had
            exact (ih a (by omega)).tail (hAdjStep (a + d) had).1
        have hBwd : ∀ (d a : ℕ) (had : a + d < M),
            Relation.ReflTransGen (R_side v) (triAt ⟨a + d, had⟩) (triAt ⟨a, by omega⟩) := by
          intro d
          induction d with
          | zero =>
            intro a had
            have hfin : (⟨a + 0, had⟩ : Fin M) = ⟨a, by omega⟩ := by ext; simp
            exact hfin ▸ Relation.ReflTransGen.refl
          | succ d ih =>
            intro a had
            exact (Relation.ReflTransGen.single (hAdjStep (a + d) had).2).trans (ih a (by omega))
        rw [← hia_eq, ← hib_eq]
        by_cases hle : i_a.val ≤ i_b.val
        · have hsum : i_a.val + (i_b.val - i_a.val) = i_b.val := by omega
          have had : i_a.val + (i_b.val - i_a.val) < M := by omega
          have h1 := hFwd (i_b.val - i_a.val) i_a.val had
          have hf1 : (⟨i_a.val, by omega⟩ : Fin M) = i_a := Fin.ext rfl
          have hf2 : (⟨i_a.val + (i_b.val - i_a.val), had⟩ : Fin M) = i_b := Fin.ext hsum
          rwa [hf1, hf2] at h1
        · have hsum : i_b.val + (i_a.val - i_b.val) = i_a.val := by omega
          have had : i_b.val + (i_a.val - i_b.val) < M := by omega
          have h1 := hBwd (i_a.val - i_b.val) i_b.val had
          have hf1 : (⟨i_b.val + (i_a.val - i_b.val), had⟩ : Fin M) = i_a := Fin.ext hsum
          have hf2 : (⟨i_b.val, by omega⟩ : Fin M) = i_b := Fin.ext rfl
          rwa [hf1, hf2] at h1
      · 
        have he₀_dir : e₀ ∈ annDirEdges K_core := by
          rw [List.mem_append] at he₀_u
          rcases he₀_u with hbdry | hfilt
          · exact (List.mem_filter.mp hbdry).1
          · exact (List.mem_filter.mp hfilt).1
        have hne_a : (annTriSet Δ_a ∩ openSegment ℝ e₀.1 e₀.2).Nonempty := ⟨v, hv_a, hv_open⟩
        have hne_b : (annTriSet Δ_b ∩ openSegment ℝ e₀.1 e₀.2).Nonempty := ⟨v, hv_b, hv_open⟩
        by_cases he₀_bdry : e₀ ∈ annBdryEdges K_core
        · obtain ⟨Δ, _, _, hUniq⟩ := (hEdge e₀ he₀_dir).1 he₀_bdry
          exact False.elim (hEq ((hUniq Δ_a hΔ_a hne_a).trans (hUniq Δ_b hΔ_b hne_b).symm))
        · obtain ⟨_, Δ₁, hΔ₁, Δ₂, hΔ₂, _, he₁, he₂, hTwo, _⟩ := (hEdge e₀ he₀_dir).2 he₀_bdry
          have hv_seg : v ∈ segment ℝ e₀.1 e₀.2 := openSegment_subset_segment ℝ e₀.1 e₀.2 hv_open
          have hBoth := hTwoWay Δ₁ Δ₂ hΔ₁ hΔ₂ e₀.1 e₀.2 he₁ he₂ hv_seg
          rcases hTwo Δ_a hΔ_a hne_a with rfl | rfl <;> rcases hTwo Δ_b hΔ_b hne_b with rfl | rfl
          · exact False.elim (hEq rfl)
          · exact Relation.ReflTransGen.single hBoth.1
          · exact Relation.ReflTransGen.single hBoth.2
          · exact False.elim (hEq rfl)
      · 
        have hEqΔ₀ : ∀ Δ' ∈ K_core, v ∈ annTriSet Δ' → Δ₀ = Δ' := by
          intro Δ' hΔ' hv_Δ'
          by_contra hne'
          exact hv_open.2 ((hPair Δ₀ hΔ₀ Δ' hΔ' hne').2.1 ⟨hv_open.1, hv_Δ'⟩)
        exact False.elim (hEq ((hEqΔ₀ Δ_a hΔ_a hv_a).symm.trans (hEqΔ₀ Δ_b hΔ_b hv_b)))

  
  let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
  let Φ := arrVertOf planes_core R_box chambers_W
  let AdjIdx (u_v x y : Fin K₀.n) : Prop := ∃ τ ∈ S₀, dTriFinset τ = {u_v, x, y}
  let ConnIdx (u_v x y : Fin K₀.n) : Prop := Relation.ReflTransGen (AdjIdx u_v) x y
  let IsRk2In (u_v w : Fin K₀.n) (Δ : AnnTri3) : Prop :=
    Δ ∈ K_core ∧ arrRank planes_core (Φ w) = 2 ∧
    arrSignLe (Φ u_v) (Φ w) ∧ K₀.pos w ∈ annTriSet Δ
  have hAdj_symm : ∀ (u_v x y : Fin K₀.n), AdjIdx u_v x y → AdjIdx u_v y x := by
    rintro u_v x y ⟨τ, hτ, hdf⟩
    exact ⟨τ, hτ, hdf.trans (congrArg (insert u_v) (Finset.pair_comm x y))⟩
  have hConn_symm : ∀ {u_v a b : Fin K₀.n}, ConnIdx u_v a b → ConnIdx u_v b a :=
    fun {u_v _ _} h => hRTG_symm (hAdj_symm u_v) h
  have h_s5 :
      (∀ τ ∈ S₀, (dTriFinset τ).card = 3) ∧
      (∀ u_v a b : Fin K₀.n, 1 ≤ arrRank planes_core (Φ u_v) →
        (∃ c₁ : Fin K₀.n, AdjIdx u_v a c₁) →
        (∃ c₂ : Fin K₀.n, AdjIdx u_v b c₂) →
        ConnIdx u_v a b) ∧
      (∀ u_v a : Fin K₀.n, arrRank planes_core (Φ u_v) = 0 →
        (∃ c : Fin K₀.n, AdjIdx u_v a c) →
        ∃ (w : Fin K₀.n) (Δ : AnnTri3),
          IsRk2In u_v w Δ ∧ K₀.pos u_v ∈ annTriSet Δ ∧ ConnIdx u_v a w) ∧
      (∀ (u_v w₁ w₂ : Fin K₀.n) (Δ : AnnTri3),
        arrRank planes_core (Φ u_v) = 0 →
        IsRk2In u_v w₁ Δ → IsRk2In u_v w₂ Δ →
        ConnIdx u_v w₁ w₂) ∧
      (∀ (u_v : Fin K₀.n) (Δ₁ Δ₂ : AnnTri3),
        arrRank planes_core (Φ u_v) = 0 →
        Δ₁ ∈ K_core → Δ₂ ∈ K_core →
        (∃ p q : R3, (p, q) ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] ∧
          openSegment ℝ p q ⊆ annTriSet Δ₂ ∧ K₀.pos u_v ∈ segment ℝ p q) →
        ∃ w₁ w₂ : Fin K₀.n,
          IsRk2In u_v w₁ Δ₁ ∧ IsRk2In u_v w₂ Δ₂ ∧ ConnIdx u_v w₁ w₂) := by
    clear hOri_Kc hSurfStrata hFanCrit hInj_pos hNodup_dTri hNodup_dir h_s3 h_s4
    rcases hPoset with ⟨_hLe_refl, hLe_trans, _hLe_anti, _hPtSign, _hMemFace_iff, hSubFace_iff,
      _hFaceProps, _hLt_rk, _hBall, hBaryProps, _, _, _, _, _, _, _, _, _, _, hCombBundle⟩
    obtain ⟨hAct_iff, hInj_Φ, hImg_Φ, hPos_v, _⟩ := hCombBundle chambers_W hChW_ne hChW_rk3
    let V_S₀ : Finset (Fin K₀.n) :=
      Finset.univ.filter (fun v =>
        @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
    have hMemVS : ∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ annSurfCarrier K_core := by
      intro v
      simp only [V_S₀, Finset.mem_filter, Finset.mem_univ, true_and, @decide_eq_true_eq]
    have hVertReal : ∀ v : Fin K₀.n, Φ v ∈ arrRealizable planes_core R_box :=
      fun v => ((hAct_iff (Φ v)).mp (hPos_v v).1).1
    have hBaryInFace : ∀ σ ∈ arrRealizable planes_core R_box,
        arrBary planes_core R_box σ ∈ arrClosedFace planes_core R_box σ := by
      intro σ hσ
      rw [(hBaryProps σ hσ).2.2.2]
      exact subset_closure (hBaryProps σ hσ).2.2.1
    have hActDown : ∀ {σ τ : ArrSign planes_core.length},
        σ ∈ arrRealizable planes_core R_box →
        τ ∈ arrActiveVerts planes_core R_box chambers_W →
        arrSignLe σ τ →
        σ ∈ arrActiveVerts planes_core R_box chambers_W := by
      intro σ τ hσ hτ hle
      obtain ⟨_, τ₃, hτ₃, hle₃⟩ := (hAct_iff τ).mp hτ
      exact (hAct_iff σ).mpr ⟨hσ, τ₃, hτ₃, hLe_trans _ _ _ hle hle₃⟩
    have hLiftAct : ∀ σ ∈ arrActiveVerts planes_core R_box chambers_W,
        ∃ u : Fin K₀.n, Φ u = σ := by
      intro σ hσ
      rw [← hImg_Φ] at hσ
      rcases Finset.mem_image.mp hσ with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    have hFlagEx : ∀ (τ₀ τ₁ τ₂ : ArrSign planes_core.length),
        τ₀ ∈ arrRealizable planes_core R_box →
        τ₁ ∈ arrRealizable planes_core R_box →
        τ₂ ∈ arrRealizable planes_core R_box →
        arrRank planes_core τ₀ = 0 →
        arrRank planes_core τ₁ = 1 →
        arrRank planes_core τ₂ = 2 →
        arrSignLe τ₀ τ₁ →
        arrSignLe τ₁ τ₂ →
        arrBary planes_core R_box τ₂ ∈ annSurfCarrier K_core →
        ∃ u₀ u₁ u₂ : Fin K₀.n,
          Φ u₀ = τ₀ ∧ Φ u₁ = τ₁ ∧ Φ u₂ = τ₂ ∧
          ∃ τ ∈ S₀, dTriFinset τ = {u₀, u₁, u₂} := by
      intro τ₀ τ₁ τ₂ h0r h1r h2r hr0 hr1 hr2 hle01 hle12 hsurf2
      have h2_act : τ₂ ∈ arrActiveVerts planes_core R_box chambers_W := hSubAct τ₂ h2r hsurf2
      have h1_act : τ₁ ∈ arrActiveVerts planes_core R_box chambers_W := hActDown h1r h2_act hle12
      have h0_act : τ₀ ∈ arrActiveVerts planes_core R_box chambers_W := hActDown h0r h1_act hle01
      obtain ⟨u₀, hu₀⟩ := hLiftAct τ₀ h0_act
      obtain ⟨u₁, hu₁⟩ := hLiftAct τ₁ h1_act
      obtain ⟨u₂, hu₂⟩ := hLiftAct τ₂ h2_act
      have hu₂_VS : u₂ ∈ V_S₀ := by
        rw [hMemVS, (hPos_v u₂).2]
        change arrBary planes_core R_box (Φ u₂) ∈ annSurfCarrier K_core
        rw [hu₂]
        exact hsurf2
      refine ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂,
        (hS₀_iff {u₀, u₁, u₂}).mpr ⟨u₀, u₁, u₂, rfl,
          by change arrRank planes_core (Φ u₀) = 0; rw [hu₀]; exact hr0,
          by change arrRank planes_core (Φ u₁) = 1; rw [hu₁]; exact hr1,
          by change arrRank planes_core (Φ u₂) = 2; rw [hu₂]; exact hr2,
          by change arrSignLe (Φ u₀) (Φ u₁); rw [hu₀, hu₁]; exact hle01,
          by change arrSignLe (Φ u₁) (Φ u₂); rw [hu₁, hu₂]; exact hle12,
          hu₂_VS⟩⟩
    have hCard3 : ∀ τ ∈ S₀, (dTriFinset τ).card = 3 := by
      intro τ hτ
      obtain ⟨u₀, u₁, u₂, hdf, hr0, hr1, hr2, _, _, _⟩ :=
        (hS₀_iff (dTriFinset τ)).mp ⟨τ, hτ, rfl⟩
      rw [hdf]
      refine hCard3_of_dist ?_ ?_ ?_
      · intro h; rw [h, hr1] at hr0; omega
      · intro h; rw [h, hr2] at hr1; omega
      · intro h; rw [h, hr2] at hr0; omega
    have hUvInTri : ∀ {u_v w : Fin K₀.n} {Δ : AnnTri3},
        IsRk2In u_v w Δ → K₀.pos u_v ∈ annTriSet Δ := by
      rintro u_v w Δ ⟨hΔ, _, hle, hw_Δ⟩
      have hbw : arrBary planes_core R_box (Φ w) ∈ annTriSet Δ := by
        rwa [← (hPos_v w).2]
      have hSubΔ : arrClosedFace planes_core R_box (Φ w) ⊆ annTriSet Δ :=
        ((hTriSubdiv Δ hΔ).1 (Φ w) (hVertReal w) hbw).1
      have hSubFace : arrClosedFace planes_core R_box (Φ u_v) ⊆
          arrClosedFace planes_core R_box (Φ w) :=
        (hSubFace_iff (Φ u_v) (hVertReal u_v) (Φ w) (hVertReal w)).mpr hle
      rw [(hPos_v u_v).2]
      exact hSubΔ (hSubFace (hBaryInFace (Φ u_v) (hVertReal u_v)))
    have hPosRk : ∀ u_v a b : Fin K₀.n, 1 ≤ arrRank planes_core (Φ u_v) →
        (∃ c₁ : Fin K₀.n, AdjIdx u_v a c₁) →
        (∃ c₂ : Fin K₀.n, AdjIdx u_v b c₂) →
        ConnIdx u_v a b := by
      rintro u_v a b hrk_ge ⟨c₁, τ_a, hτ_a, hEq_a⟩ ⟨c₂, τ_b, hτ_b, hEq_b⟩
      obtain ⟨ha_ne, hac₁, huv_c₁⟩ := hCard3_dist (hEq_a ▸ hCard3 τ_a hτ_a)
      obtain ⟨hb_ne, hbc₂, huv_c₂⟩ := hCard3_dist (hEq_b ▸ hCard3 τ_b hτ_b)
      obtain ⟨u₀, u₁, u₂, hf_a, hr0, hr1, hr2, hle01, hle12, hu₂_VS⟩ :=
        (hS₀_iff {u_v, a, c₁}).mp ⟨τ_a, hτ_a, hEq_a⟩
      obtain ⟨u₀', u₁', u₂', hf_b, hr0', hr1', hr2', hle01', hle12', hu₂'_VS⟩ :=
        (hS₀_iff {u_v, b, c₂}).mp ⟨τ_b, hτ_b, hEq_b⟩
      have huv_mem_a : u_v ∈ ({u₀, u₁, u₂} : Finset (Fin K₀.n)) :=
        hf_a ▸ Finset.mem_insert_self u_v {a, c₁}
      have huv_mem_b : u_v ∈ ({u₀', u₁', u₂'} : Finset (Fin K₀.n)) :=
        hf_b ▸ Finset.mem_insert_self u_v {b, c₂}
      simp only [Finset.mem_insert, Finset.mem_singleton] at huv_mem_a huv_mem_b
      rcases huv_mem_a with huv0 | huv1 | huv2
      · rw [huv0] at hrk_ge
        change 1 ≤ arrRank planes_core (arrVertOf planes_core R_box chambers_W u₀) at hrk_ge
        omega
      · 
        rw [huv1] at hEq_a hEq_b hf_a hf_b ha_ne huv_c₁ hb_ne huv_c₂ huv_mem_b ⊢
        have hu1'_eq : u₁ = u₁' := by
          rcases huv_mem_b with h | h | h
          · rw [h, hr0'] at hr1; omega
          · exact h
          · rw [h, hr2'] at hr1; omega
        have hf_a' : ({u₁, a, c₁} : Finset (Fin K₀.n)) = {u₁, u₀, u₂} :=
          hf_a.trans (Finset.insert_comm u₀ u₁ {u₂})
        have hConn_a : ConnIdx u₁ a u₀ := by
          rcases hMatchPair hf_a' ha_ne huv_c₁ hac₁ with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨τ_a, hτ_a, hEq_a⟩
        have hf_b' : ({u₁, b, c₂} : Finset (Fin K₀.n)) = {u₁, u₀', u₂'} := by
          rw [hf_b, ← hu1'_eq]
          exact Finset.insert_comm u₀' u₁ {u₂'}
        have hConn_b : ConnIdx u₁ b u₂' := by
          rcases hMatchPair hf_b' hb_ne huv_c₂ hbc₂ with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · exact Relation.ReflTransGen.single ⟨τ_b, hτ_b, hEq_b⟩
          · exact Relation.ReflTransGen.refl
        have hBridge : AdjIdx u₁ u₀ u₂' :=
          (hS₀_iff {u₁, u₀, u₂'}).mpr ⟨u₀, u₁, u₂',
            Finset.insert_comm u₁ u₀ {u₂'},
            hr0, hr1, hr2', hle01, hu1'_eq ▸ hle12', hu₂'_VS⟩
        exact hConn_a.trans ((Relation.ReflTransGen.single hBridge).trans (hConn_symm hConn_b))
      · 
        rw [huv2] at hEq_a hEq_b hf_a hf_b ha_ne huv_c₁ hb_ne huv_c₂ huv_mem_b ⊢
        have hu2'_eq : u₂ = u₂' := by
          rcases huv_mem_b with h | h | h
          · rw [h, hr0'] at hr2; omega
          · rw [h, hr1'] at hr2; omega
          · exact h
        have hf_a' : ({u₂, a, c₁} : Finset (Fin K₀.n)) = {u₂, u₀, u₁} := by
          rw [hf_a, Finset.pair_comm u₁ u₂, Finset.insert_comm u₀ u₂ {u₁}]
        have hConn_a : ConnIdx u₂ a u₀ := by
          rcases hMatchPair hf_a' ha_ne huv_c₁ hac₁ with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨τ_a, hτ_a, hEq_a⟩
        have hf_b' : ({u₂, b, c₂} : Finset (Fin K₀.n)) = {u₂, u₀', u₁'} := by
          rw [hf_b, ← hu2'_eq, Finset.pair_comm u₁' u₂, Finset.insert_comm u₀' u₂ {u₁'}]
        have hConn_b : ConnIdx u₂ b u₀' := by
          rcases hMatchPair hf_b' hb_ne huv_c₂ hbc₂ with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨τ_b, hτ_b, hEq_b⟩
        have hSurf_u₂ : arrBary planes_core R_box (Φ u₂) ∈ annSurfCarrier K_core := by
          change arrBary planes_core R_box (arrVertOf planes_core R_box chambers_W u₂) ∈ _
          rw [← (hPos_v u₂).2]
          exact (hMemVS u₂).mp hu₂_VS
        let V₀ := @Finset.filter _ (fun σ : ArrSign planes_core.length =>
          arrRank planes_core σ = 0 ∧ arrSignLe σ (Φ u₂))
          (Classical.decPred _) (arrRealizable planes_core R_box)
        let E₁ := @Finset.filter _ (fun σ : ArrSign planes_core.length =>
          arrRank planes_core σ = 1 ∧ arrSignLe σ (Φ u₂))
          (Classical.decPred _) (arrRealizable planes_core R_box)
        have hu₀_V0 : Φ u₀ ∈ V₀ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hVertReal u₀, hr0, hLe_trans _ _ _ hle01 hle12⟩
        have hu₀'_V0 : Φ u₀' ∈ V₀ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hVertReal u₀', hr0', hu2'_eq ▸ hLe_trans _ _ _ hle01' hle12'⟩
        have hPolyWalk := (hEuler.2.1 (Φ u₂) (hVertReal u₂) hr2).2 (Φ u₀) hu₀_V0 (Φ u₀') hu₀'_V0
        have hLiftWalk : ∀ {α_cur : ArrSign planes_core.length},
            Relation.ReflTransGen (fun a b =>
              a ∈ V₀ ∧ b ∈ V₀ ∧ ∃ e ∈ E₁, arrSignLe a e ∧ arrSignLe b e) α_cur (Φ u₀') →
            ∀ z : Fin K₀.n, Φ z = α_cur → ConnIdx u₂ z u₀' := by
          intro α_cur hW
          induction hW using Relation.ReflTransGen.head_induction_on with
          | refl =>
            intro z hz
            exact (hInj_Φ hz) ▸ Relation.ReflTransGen.refl
          | @head α_cur β_nxt hStep _ ih =>
            intro z hz
            rcases hStep with ⟨hα_V0, hβ_V0, e, he_E1, hle_αe, hle_βe⟩
            obtain ⟨hα_r, hrk_α, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hα_V0
            obtain ⟨hβ_r, hrk_β, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hβ_V0
            obtain ⟨he_r, hrk_e, hle_e2⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_E1
            obtain ⟨u_α, u_e, u_2, hu_α, hu_e, hu_2, τ₁, hτ₁, hdf₁⟩ :=
              hFlagEx α_cur e (Φ u₂) hα_r he_r (hVertReal u₂) hrk_α hrk_e hr2 hle_αe hle_e2 hSurf_u₂
            obtain ⟨u_β, u_e', u_2', hu_β, hu_e', hu_2', τ₂, hτ₂, hdf₂⟩ :=
              hFlagEx β_nxt e (Φ u₂) hβ_r he_r (hVertReal u₂) hrk_β hrk_e hr2 hle_βe hle_e2 hSurf_u₂
            have hz_eq : u_α = z := hInj_Φ (hu_α.trans hz.symm)
            have hu2_eq1 : u_2 = u₂ := hInj_Φ hu_2
            have hue_eq : u_e' = u_e := hInj_Φ (hu_e'.trans hu_e.symm)
            have hu2_eq2 : u_2' = u₂ := hInj_Φ hu_2'
            have hAdj1 : AdjIdx u₂ z u_e := by
              refine ⟨τ₁, hτ₁, ?_⟩
              rw [hdf₁, hz_eq, hu2_eq1, Finset.pair_comm u_e u₂, Finset.insert_comm z u₂ {u_e}]
            have hAdj2 : AdjIdx u₂ u_e u_β := by
              refine ⟨τ₂, hτ₂, ?_⟩
              rw [hdf₂, hue_eq, hu2_eq2, Finset.pair_comm u_e u₂,
                  Finset.insert_comm u_β u₂ {u_e}, Finset.pair_comm u_β u_e]
            exact (Relation.ReflTransGen.single hAdj1).trans
              ((Relation.ReflTransGen.single hAdj2).trans (ih u_β hu_β))
        exact hConn_a.trans ((hLiftWalk hPolyWalk u₀ rfl).trans (hConn_symm hConn_b))
    have hRk0ToRk2 : ∀ u_v a : Fin K₀.n, arrRank planes_core (Φ u_v) = 0 →
        (∃ c : Fin K₀.n, AdjIdx u_v a c) →
        ∃ (w : Fin K₀.n) (Δ : AnnTri3),
          IsRk2In u_v w Δ ∧ K₀.pos u_v ∈ annTriSet Δ ∧ ConnIdx u_v a w := by
      rintro u_v a hrk0_uv ⟨c, τ, hτ, hEq⟩
      obtain ⟨ha_ne, hac, huv_c⟩ := hCard3_dist (hEq ▸ hCard3 τ hτ)
      obtain ⟨u₀, u₁, u₂, hf, hr0, hr1, hr2, hle01, hle12, hu₂_VS⟩ :=
        (hS₀_iff {u_v, a, c}).mp ⟨τ, hτ, hEq⟩
      have huv_mem : u_v ∈ ({u₀, u₁, u₂} : Finset (Fin K₀.n)) :=
        hf ▸ Finset.mem_insert_self u_v {a, c}
      simp only [Finset.mem_insert, Finset.mem_singleton] at huv_mem
      have huv_eq : u_v = u₀ := by
        rcases huv_mem with h | h | h
        · exact h
        · rw [h] at hrk0_uv
          change arrRank planes_core (arrVertOf planes_core R_box chambers_W u₁) = 0 at hrk0_uv
          omega
        · rw [h] at hrk0_uv
          change arrRank planes_core (arrVertOf planes_core R_box chambers_W u₂) = 0 at hrk0_uv
          omega
      rw [huv_eq] at hEq hf ha_ne huv_c ⊢
      have hConn : ConnIdx u₀ a u₂ := by
        rcases hMatchPair hf ha_ne huv_c hac with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
        · exact Relation.ReflTransGen.single ⟨τ, hτ, hEq⟩
        · exact Relation.ReflTransGen.refl
      rcases (hMemVS u₂).mp hu₂_VS with ⟨Δ, hΔ, hu₂_Δ⟩
      have hRk2 : IsRk2In u₀ u₂ Δ := ⟨hΔ, hr2, hLe_trans _ _ _ hle01 hle12, hu₂_Δ⟩
      exact ⟨u₂, Δ, hRk2, hUvInTri hRk2, hConn⟩
    have hRk0Intra : ∀ (u_v w₁ w₂ : Fin K₀.n) (Δ : AnnTri3),
        arrRank planes_core (Φ u_v) = 0 →
        IsRk2In u_v w₁ Δ → IsRk2In u_v w₂ Δ →
        ConnIdx u_v w₁ w₂ := by
      rintro u_v w₁ w₂ Δ hrk0_uv hw₁ hw₂
      have huv_Δ : arrBary planes_core R_box (Φ u_v) ∈ annTriSet Δ := by
        rw [← (hPos_v u_v).2]
        exact hUvInTri hw₁
      rcases hw₁ with ⟨hΔ, hrk2_1, hle_1, hpos_1⟩
      rcases hw₂ with ⟨_, hrk2_2, hle_2, hpos_2⟩
      let F₀ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₁ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₂ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      have hF0 : Φ u_v ∈ F₀ := by
        simp only [F₀, Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨hVertReal u_v, hrk0_uv, huv_Δ⟩
      have hF2_1 : Φ w₁ ∈ F₂ := by
        simp only [F₂, Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨hVertReal w₁, hrk2_1, by rwa [← (hPos_v w₁).2]⟩
      have hF2_2 : Φ w₂ ∈ F₂ := by
        simp only [F₂, Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨hVertReal w₂, hrk2_2, by rwa [← (hPos_v w₂).2]⟩
      have hSecWalk :=
        (hTriSubdiv Δ hΔ).2.2.2 (Φ u_v) hF0 (Φ w₁) hF2_1 (Φ w₂) hF2_2 hle_1 hle_2
      have hLiftSec : ∀ {σ_cur : ArrSign planes_core.length},
          Relation.ReflTransGen (fun x y =>
            x ∈ F₂ ∧ y ∈ F₂ ∧ arrSignLe (Φ u_v) x ∧ arrSignLe (Φ u_v) y ∧
            ∃ τ₁ ∈ F₁, arrSignLe (Φ u_v) τ₁ ∧ arrSignLe τ₁ x ∧ arrSignLe τ₁ y) σ_cur (Φ w₂) →
          ∀ z : Fin K₀.n, Φ z = σ_cur → ConnIdx u_v z w₂ := by
        intro σ_cur hSW
        induction hSW using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro z hz
          exact (hInj_Φ hz) ▸ Relation.ReflTransGen.refl
        | @head σ_cur σ_nxt hStep _ ih =>
          intro z hz
          rcases hStep with ⟨hx_F2, hy_F2, _, _, τ₁, hτ₁_F1, hle_01, hle_1x, hle_1y⟩
          simp only [F₂, Finset.mem_filter, @decide_eq_true_eq] at hx_F2 hy_F2
          simp only [F₁, Finset.mem_filter, @decide_eq_true_eq] at hτ₁_F1
          obtain ⟨u₀_a, u₁_a, u₂_a, hu₀_a, hu₁_a, hu₂_a, τ_a, hτ_a, hdf_a⟩ :=
            hFlagEx (Φ u_v) τ₁ σ_cur (hVertReal u_v) hτ₁_F1.1 hx_F2.1
              hrk0_uv hτ₁_F1.2.1 hx_F2.2.1 hle_01 hle_1x ⟨Δ, hΔ, hx_F2.2.2⟩
          obtain ⟨u₀_b, u₁_b, u₂_b, hu₀_b, hu₁_b, hu₂_b, τ_b, hτ_b, hdf_b⟩ :=
            hFlagEx (Φ u_v) τ₁ σ_nxt (hVertReal u_v) hτ₁_F1.1 hy_F2.1
              hrk0_uv hτ₁_F1.2.1 hy_F2.2.1 hle_01 hle_1y ⟨Δ, hΔ, hy_F2.2.2⟩
          have hu₀a : u₀_a = u_v := hInj_Φ hu₀_a
          have hu₂a : u₂_a = z := hInj_Φ (hu₂_a.trans hz.symm)
          have hu₀b : u₀_b = u_v := hInj_Φ hu₀_b
          have hu₁b : u₁_b = u₁_a := hInj_Φ (hu₁_b.trans hu₁_a.symm)
          have hAdj1 : AdjIdx u_v z u₁_a := by
            refine ⟨τ_a, hτ_a, ?_⟩
            rw [hdf_a, hu₀a, hu₂a, Finset.pair_comm u₁_a z]
          have hAdj2 : AdjIdx u_v u₁_a u₂_b := by
            refine ⟨τ_b, hτ_b, ?_⟩
            rw [hdf_b, hu₀b, hu₁b]
          exact (Relation.ReflTransGen.single hAdj1).trans
            ((Relation.ReflTransGen.single hAdj2).trans (ih u₂_b hu₂_b))
      exact hLiftSec hSecWalk w₁ rfl
    have hRk0Side : ∀ (u_v : Fin K₀.n) (Δ₁ Δ₂ : AnnTri3),
        arrRank planes_core (Φ u_v) = 0 →
        Δ₁ ∈ K_core → Δ₂ ∈ K_core →
        (∃ p q : R3, (p, q) ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] ∧
          openSegment ℝ p q ⊆ annTriSet Δ₂ ∧ K₀.pos u_v ∈ segment ℝ p q) →
        ∃ w₁ w₂ : Fin K₀.n,
          IsRk2In u_v w₁ Δ₁ ∧ IsRk2In u_v w₂ Δ₂ ∧ ConnIdx u_v w₁ w₂ := by
      rintro u_v Δ₁ Δ₂ hrk0_uv hΔ₁ hΔ₂ ⟨p, q, hpq, hOpenSub, huv_seg⟩
      have hb_seg : arrBary planes_core R_box (Φ u_v) ∈ segment ℝ p q := by
        rwa [← (hPos_v u_v).2]
      have hb_Δ₁ : arrBary planes_core R_box (Φ u_v) ∈ annTriSet Δ₁ :=
        hSideSub Δ₁ p q hpq hb_seg
      let F₀_1 := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ₁)
          (Classical.propDecidable _))
      let F₁_1 := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ₁)
          (Classical.propDecidable _))
      let F₂_1 := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ₁)
          (Classical.propDecidable _))
      let F₁_2 := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ₂)
          (Classical.propDecidable _))
      let F₂_2 := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ₂)
          (Classical.propDecidable _))
      have hF0_1 : Φ u_v ∈ F₀_1 := by
        simp only [F₀_1, Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨hVertReal u_v, hrk0_uv, hb_Δ₁⟩
      obtain ⟨τ₁, hτ₁_seg, hle_01⟩ :=
        ((hTriSubdiv Δ₁ hΔ₁).2.2.1 p q hpq).2.2 (Φ u_v) hF0_1 hb_seg
      have hτ₁_unp : (τ₁ ∈ arrRealizable planes_core R_box ∧
          arrRank planes_core τ₁ = 1 ∧ arrBary planes_core R_box τ₁ ∈ annTriSet Δ₁) ∧
          arrBary planes_core R_box τ₁ ∈ openSegment ℝ p q := by
        simpa only [Finset.mem_filter, @decide_eq_true_eq] using hτ₁_seg
      have hτ₁_props := hτ₁_unp.1
      have hτ₁_F1_1 : τ₁ ∈ F₁_1 := by
        simp only [F₁_1, Finset.mem_filter, @decide_eq_true_eq]
        exact hτ₁_props
      have hτ₁_F1_2 : τ₁ ∈ F₁_2 := by
        simp only [F₁_2, Finset.mem_filter, @decide_eq_true_eq]
        exact ⟨hτ₁_props.1, hτ₁_props.2.1, hOpenSub hτ₁_unp.2⟩
      obtain ⟨σ₂_1, hσ₂_1, hle_1_21⟩ :=
        (hTriSubdiv Δ₁ hΔ₁).2.1 τ₁ (Finset.mem_union_right _ hτ₁_F1_1)
      obtain ⟨σ₂_2, hσ₂_2, hle_1_22⟩ :=
        (hTriSubdiv Δ₂ hΔ₂).2.1 τ₁ (Finset.mem_union_right _ hτ₁_F1_2)
      have hσ₂_1_p : σ₂_1 ∈ arrRealizable planes_core R_box ∧
          arrRank planes_core σ₂_1 = 2 ∧ arrBary planes_core R_box σ₂_1 ∈ annTriSet Δ₁ := by
        simpa only [F₂_1, Finset.mem_filter, @decide_eq_true_eq] using hσ₂_1
      have hσ₂_2_p : σ₂_2 ∈ arrRealizable planes_core R_box ∧
          arrRank planes_core σ₂_2 = 2 ∧ arrBary planes_core R_box σ₂_2 ∈ annTriSet Δ₂ := by
        simpa only [F₂_2, Finset.mem_filter, @decide_eq_true_eq] using hσ₂_2
      obtain ⟨u₀_1, u₁_1, w₁, hu₀_1, hu₁_1, hw₁_Φ, τ_1, hτ_1, hdf_1⟩ :=
        hFlagEx (Φ u_v) τ₁ σ₂_1 (hVertReal u_v) hτ₁_props.1 hσ₂_1_p.1
          hrk0_uv hτ₁_props.2.1 hσ₂_1_p.2.1 hle_01 hle_1_21 ⟨Δ₁, hΔ₁, hσ₂_1_p.2.2⟩
      obtain ⟨u₀_2, u₁_2, w₂, hu₀_2, hu₁_2, hw₂_Φ, τ_2, hτ_2, hdf_2⟩ :=
        hFlagEx (Φ u_v) τ₁ σ₂_2 (hVertReal u_v) hτ₁_props.1 hσ₂_2_p.1
          hrk0_uv hτ₁_props.2.1 hσ₂_2_p.2.1 hle_01 hle_1_22 ⟨Δ₂, hΔ₂, hσ₂_2_p.2.2⟩
      have hu₀1 : u₀_1 = u_v := hInj_Φ hu₀_1
      have hu₀2 : u₀_2 = u_v := hInj_Φ hu₀_2
      have hu₁2 : u₁_2 = u₁_1 := hInj_Φ (hu₁_2.trans hu₁_1.symm)
      have hRk2_w₁ : IsRk2In u_v w₁ Δ₁ :=
        ⟨hΔ₁, hw₁_Φ.symm ▸ hσ₂_1_p.2.1, hw₁_Φ.symm ▸ hLe_trans _ _ _ hle_01 hle_1_21,
          by rw [(hPos_v w₁).2]; change arrBary planes_core R_box (Φ w₁) ∈ _; rw [hw₁_Φ]; exact hσ₂_1_p.2.2⟩
      have hRk2_w₂ : IsRk2In u_v w₂ Δ₂ :=
        ⟨hΔ₂, hw₂_Φ.symm ▸ hσ₂_2_p.2.1, hw₂_Φ.symm ▸ hLe_trans _ _ _ hle_01 hle_1_22,
          by rw [(hPos_v w₂).2]; change arrBary planes_core R_box (Φ w₂) ∈ _; rw [hw₂_Φ]; exact hσ₂_2_p.2.2⟩
      have hAdj1 : AdjIdx u_v w₁ u₁_1 := by
        refine ⟨τ_1, hτ_1, ?_⟩
        rw [hdf_1, hu₀1, Finset.pair_comm u₁_1 w₁]
      have hAdj2 : AdjIdx u_v u₁_1 w₂ := by
        refine ⟨τ_2, hτ_2, ?_⟩
        rw [hdf_2, hu₀2, hu₁2]
      exact ⟨w₁, w₂, hRk2_w₁, hRk2_w₂,
        (Relation.ReflTransGen.single hAdj1).trans (Relation.ReflTransGen.single hAdj2)⟩
    exact ⟨hCard3, hPosRk, hRk0ToRk2, hRk0Intra, hRk0Side⟩

  
  obtain ⟨hCard3, hPosRk, hRk0ToRk2, hRk0Intra, hRk0Side⟩ := h_s5
  refine h_s3 K₀.n K₀.pos S₀ hInj_pos hCard3 hNodup_dTri hNodup_dir ?_
  intro u_v a b ha hb
  by_cases hrk : 1 ≤ arrRank planes_core (Φ u_v)
  · exact hPosRk u_v a b hrk ha hb
  · have hrk0 : arrRank planes_core (Φ u_v) = 0 := by omega
    obtain ⟨w_a, Δ_a, hw_a, huv_a, hConn_a⟩ := hRk0ToRk2 u_v a hrk0 ha
    obtain ⟨w_b, Δ_b, hw_b, huv_b, hConn_b⟩ := hRk0ToRk2 u_v b hrk0 hb
    have hSideWalk := h_s4 (K₀.pos u_v) Δ_a hw_a.1 Δ_b hw_b.1 huv_a huv_b
    have hWalkRk2 : ∀ {Δ_cur : AnnTri3},
        Relation.ReflTransGen (R_side (K₀.pos u_v)) Δ_cur Δ_b →
        ∀ w : Fin K₀.n, IsRk2In u_v w Δ_cur → ConnIdx u_v w w_b := by
      intro Δ_cur hSW
      induction hSW using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro w hw
        exact hRk0Intra u_v w w_b Δ_b hrk0 hw hw_b
      | @head Δ₁ Δ₂ hStep _ ih =>
        intro w hw
        obtain ⟨z₁, z₂, hz₁, hz₂, hBr⟩ :=
          hRk0Side u_v Δ₁ Δ₂ hrk0 hStep.1 hStep.2.1 hStep.2.2
        exact (hRk0Intra u_v w z₁ Δ₁ hrk0 hw hz₁).trans (hBr.trans (ih z₂ hz₂))
    exact hConn_a.trans ((hWalkRk2 hSideWalk w_a hw_a).trans (hConn_symm hConn_b))


theorem arr_surf_strata_euler_sum_eq_neg_two_chi (planes_core : List (R3 × ℝ)) (R_box : ℝ)
    (K_core : List AnnTri3)
    (hPoset : ArrPosetDiamondAndCarrierSpec planes_core R_box 1)
    (hOri_Kc : IsOrientedTriSurf2 K_core)
    (hSurfStrata :
      let undirEdges := (annBdryEdges K_core) ++
        (annDirEdges K_core).filter (fun e =>
          @decide ((e.2, e.1) ∈ annDirEdges K_core ∧ lexLeR3 e.1 e.2)
            (Classical.propDecidable _))
      let triOpen (Δ : AnnTri3) : Set R3 :=
        annTriSet Δ \ (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1)
      undirEdges.Nodup ∧
      annNegTwoChi K_core =
        -2 * (((annSurfVerts K_core).length : ℤ) - (undirEdges.length : ℤ) + (K_core.length : ℤ)) ∧
      (∀ z ∈ annSurfCarrier K_core,
        (z ∈ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∃! e : R3 × R3, e ∈ undirEdges ∧ z ∈ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∃! Δ : AnnTri3, Δ ∈ K_core ∧ z ∈ triOpen Δ))))
    (hTriSubdiv : ∀ Δ ∈ K_core,
      let F₀ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₁ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₂ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let bdryΔ := segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
      (∀ σ ∈ arrRealizable planes_core R_box, arrBary planes_core R_box σ ∈ annTriSet Δ →
        arrClosedFace planes_core R_box σ ⊆ annTriSet Δ ∧
        arrRank planes_core σ ≤ 2 ∧
        (arrBary planes_core R_box σ ∈ bdryΔ → arrRank planes_core σ ≤ 1)) ∧
      (∀ x ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3),
        ∃! ν : ArrSign planes_core.length, ν ∈ F₀ ∧ arrBary planes_core R_box ν = x) ∧
      (∀ p q : R3, (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
        let F₀_seg := F₀.filter (fun σ =>
          @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        let F₁_seg := F₁.filter (fun σ =>
          @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        segment ℝ p q = (⋃ τ₁ ∈ F₁_seg, arrClosedFace planes_core R_box τ₁) ∧
        F₁_seg.card = F₀_seg.card + 1 ∧
        (∀ τ₀ ∈ F₀, arrBary planes_core R_box τ₀ ∈ segment ℝ p q →
          ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁)) ∧
      ((F₀.card : ℤ) - (F₁.card : ℤ) + (F₂.card : ℤ) = 1)) :
    let G₀ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
        (Classical.propDecidable _))
    let G₁ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
        (Classical.propDecidable _))
    let G₂ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
        (Classical.propDecidable _))
    annNegTwoChi K_core = -2 * ((G₀.card : ℤ) - (G₁.card : ℤ) + (G₂.card : ℤ)) :=
by
  intro G₀ G₁ G₂
  rcases hPoset with ⟨_, _, _, _, _, _, _, _, _, hBaryProps, _⟩
  have hBary_inj : ∀ σ₁ ∈ arrRealizable planes_core R_box,
      ∀ σ₂ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ₁ = arrBary planes_core R_box σ₂ → σ₁ = σ₂ := by
    intro σ₁ hσ₁ σ₂ hσ₂ hEq
    calc σ₁ = arrPtSign planes_core (arrBary planes_core R_box σ₁) :=
          ((hBaryProps σ₁ hσ₁).2.2.1.2).symm
      _ = arrPtSign planes_core (arrBary planes_core R_box σ₂) := by rw [hEq]
      _ = σ₂ := (hBaryProps σ₂ hσ₂).2.2.1.2
  have hNodup_Kc : K_core.Nodup := hOri_Kc.1
  have hNonCol_Kc : ∀ Δ ∈ K_core, ¬ Collinear ℝ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) := hOri_Kc.2.2.1
  let undirEdges := (annBdryEdges K_core) ++
    (annDirEdges K_core).filter (fun e =>
      @decide ((e.2, e.1) ∈ annDirEdges K_core ∧ lexLeR3 e.1 e.2)
        (Classical.propDecidable _))
  let triOpen (Δ : AnnTri3) : Set R3 :=
    annTriSet Δ \ (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1)
  change undirEdges.Nodup ∧
    annNegTwoChi K_core =
      -2 * (((annSurfVerts K_core).length : ℤ) - (undirEdges.length : ℤ) + (K_core.length : ℤ)) ∧
    (∀ z ∈ annSurfCarrier K_core,
      (z ∈ annSurfVerts K_core ∧
        (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
        (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
      (z ∉ annSurfVerts K_core ∧
        (∃! e : R3 × R3, e ∈ undirEdges ∧ z ∈ openSegment ℝ e.1 e.2) ∧
        (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
      (z ∉ annSurfVerts K_core ∧
        (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
        (∃! Δ : AnnTri3, Δ ∈ K_core ∧ z ∈ triOpen Δ))) at hSurfStrata
  rcases hSurfStrata with ⟨hNodup_undir, hChi_Kc_old, hStrata⟩
  have hNodup_verts : (annSurfVerts K_core).Nodup := by
    dsimp [annSurfVerts]
    exact @List.nodup_dedup R3 (Classical.decEq R3) _
  have hMemSurfVerts : ∀ v : R3,
      v ∈ annSurfVerts K_core ↔ ∃ Δ ∈ K_core, v ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) := by
    intro v
    dsimp [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp
  classical
  have hUndirInDir : ∀ e ∈ undirEdges, e ∈ annDirEdges K_core := by
    intro e he
    rcases List.mem_append.mp he with hb | hi
    · exact (List.mem_filter.mp hb).1
    · exact (List.mem_filter.mp hi).1
  have hSideSubBdry : ∀ (Δ : AnnTri3) (p q : R3),
      (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
      segment ℝ p q ⊆ segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1 := by
    intro Δ p q hpq z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inl (Or.inl hz)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inl (Or.inr hz)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr hz
  have hSideSubTri : ∀ (Δ : AnnTri3) (p q : R3),
      (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
      segment ℝ p q ⊆ annTriSet Δ := by
    intro Δ p q hpq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact segment_subset_convexHull (by simp) (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact segment_subset_convexHull (by simp) (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact segment_subset_convexHull (by simp) (by simp)
  let G (r : ℕ) : Finset (ArrSign planes_core.length) :=
    (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = r ∧ arrBary planes_core R_box σ ∈ annSurfCarrier K_core)
        (Classical.propDecidable _))
  have hMemG : ∀ (r : ℕ) (σ : ArrSign planes_core.length),
      σ ∈ G r ↔ σ ∈ arrRealizable planes_core R_box ∧
        arrRank planes_core σ = r ∧
        arrBary planes_core R_box σ ∈ annSurfCarrier K_core := by
    intro r σ
    simp only [G, Finset.mem_filter, @decide_eq_true_eq]
  let G_V (r : ℕ) : Finset (ArrSign planes_core.length) :=
    (G r).filter (fun σ => arrBary planes_core R_box σ ∈ annSurfVerts K_core)
  let G_E_fiber (r : ℕ) (e : R3 × R3) : Finset (ArrSign planes_core.length) :=
    (G r).filter (fun σ => arrBary planes_core R_box σ ∈ openSegment ℝ e.1 e.2)
  let G_E (r : ℕ) : Finset (ArrSign planes_core.length) :=
    undirEdges.toFinset.biUnion (G_E_fiber r)
  let G_T_fiber (r : ℕ) (Δ : AnnTri3) : Finset (ArrSign planes_core.length) :=
    (G r).filter (fun σ => arrBary planes_core R_box σ ∈ triOpen Δ)
  let G_T (r : ℕ) : Finset (ArrSign planes_core.length) :=
    K_core.toFinset.biUnion (G_T_fiber r)
  have hCardG : ∀ r : ℕ,
      (G r).card = (G_V r).card +
        (∑ e ∈ undirEdges.toFinset, (G_E_fiber r e).card) +
        (∑ Δ ∈ K_core.toFinset, (G_T_fiber r Δ).card) := by
    intro r
    have hUnion : G r = (G_V r ∪ G_E r) ∪ G_T r := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
        G_V, G_E, G_T, G_E_fiber, G_T_fiber, Finset.mem_filter]
      constructor
      · intro hσ
        have hz : arrBary planes_core R_box σ ∈ annSurfCarrier K_core := ((hMemG r σ).mp hσ).2.2
        rcases hStrata _ hz with ⟨hzV, _, _⟩ | ⟨_, ⟨e, ⟨he, hze⟩, _⟩, _⟩ | ⟨_, _, ⟨Δ, ⟨hΔ, hzΔ⟩, _⟩⟩
        · exact Or.inl (Or.inl ⟨hσ, hzV⟩)
        · exact Or.inl (Or.inr ⟨e, he, hσ, hze⟩)
        · exact Or.inr ⟨Δ, hΔ, hσ, hzΔ⟩
      · rintro ((⟨hσ, _⟩ | ⟨_, _, hσ, _⟩) | ⟨_, _, hσ, _⟩) <;> exact hσ
    have hDisj_VE : Disjoint (G_V r) (G_E r) := by
      rw [Finset.disjoint_left]
      intro σ hσV hσE
      rcases Finset.mem_filter.mp hσV with ⟨hσ, hzV⟩
      rcases Finset.mem_biUnion.mp hσE with ⟨e, he_fin, hσEe⟩
      have he : e ∈ undirEdges := List.mem_toFinset.mp he_fin
      have hze : arrBary planes_core R_box σ ∈ openSegment ℝ e.1 e.2 :=
        (Finset.mem_filter.mp hσEe).2
      have hz : arrBary planes_core R_box σ ∈ annSurfCarrier K_core := ((hMemG r σ).mp hσ).2.2
      rcases hStrata _ hz with ⟨_, hnoE, _⟩ | ⟨hnzV, _, _⟩ | ⟨hnzV, _, _⟩
      · exact hnoE e he hze
      · exact hnzV hzV
      · exact hnzV hzV
    have hDisj_VET : Disjoint (G_V r ∪ G_E r) (G_T r) := by
      rw [Finset.disjoint_left]
      intro σ hσVE hσT
      rcases Finset.mem_biUnion.mp hσT with ⟨Δ, hΔ_fin, hσTΔ⟩
      have hΔ : Δ ∈ K_core := List.mem_toFinset.mp hΔ_fin
      rcases Finset.mem_filter.mp hσTΔ with ⟨hσ, hzΔ⟩
      have hz : arrBary planes_core R_box σ ∈ annSurfCarrier K_core := ((hMemG r σ).mp hσ).2.2
      rcases hStrata _ hz with ⟨_, _, hnoT⟩ | ⟨_, _, hnoT⟩ | ⟨hnzV, hnoE, _⟩
      · exact hnoT Δ hΔ hzΔ
      · exact hnoT Δ hΔ hzΔ
      · rcases Finset.mem_union.mp hσVE with hσV | hσE
        · exact hnzV (Finset.mem_filter.mp hσV).2
        · rcases Finset.mem_biUnion.mp hσE with ⟨e, he_fin, hσEe⟩
          exact hnoE e (List.mem_toFinset.mp he_fin) (Finset.mem_filter.mp hσEe).2
    have hPW_E : (↑undirEdges.toFinset : Set (R3 × R3)).PairwiseDisjoint (G_E_fiber r) := by
      intro e₁ he₁_set e₂ he₂_set hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ hσ1 hσ2
      have he₁ : e₁ ∈ undirEdges := List.mem_toFinset.mp (Finset.mem_coe.mp he₁_set)
      have he₂ : e₂ ∈ undirEdges := List.mem_toFinset.mp (Finset.mem_coe.mp he₂_set)
      rcases Finset.mem_filter.mp hσ1 with ⟨hσ, hz1⟩
      have hz2 : arrBary planes_core R_box σ ∈ openSegment ℝ e₂.1 e₂.2 :=
        (Finset.mem_filter.mp hσ2).2
      have hz : arrBary planes_core R_box σ ∈ annSurfCarrier K_core := ((hMemG r σ).mp hσ).2.2
      rcases hStrata _ hz with ⟨_, hnoE, _⟩ | ⟨_, ⟨e₀, _, hUniq⟩, _⟩ | ⟨_, hnoE, _⟩
      · exact hnoE e₁ he₁ hz1
      · exact hne ((hUniq e₁ ⟨he₁, hz1⟩).trans (hUniq e₂ ⟨he₂, hz2⟩).symm)
      · exact hnoE e₁ he₁ hz1
    have hPW_T : (↑K_core.toFinset : Set AnnTri3).PairwiseDisjoint (G_T_fiber r) := by
      intro Δ₁ hΔ₁_set Δ₂ hΔ₂_set hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ hσ1 hσ2
      have hΔ₁ : Δ₁ ∈ K_core := List.mem_toFinset.mp (Finset.mem_coe.mp hΔ₁_set)
      have hΔ₂ : Δ₂ ∈ K_core := List.mem_toFinset.mp (Finset.mem_coe.mp hΔ₂_set)
      rcases Finset.mem_filter.mp hσ1 with ⟨hσ, hz1⟩
      have hz2 : arrBary planes_core R_box σ ∈ triOpen Δ₂ :=
        (Finset.mem_filter.mp hσ2).2
      have hz : arrBary planes_core R_box σ ∈ annSurfCarrier K_core := ((hMemG r σ).mp hσ).2.2
      rcases hStrata _ hz with ⟨_, _, hnoT⟩ | ⟨_, _, hnoT⟩ | ⟨_, _, ⟨Δ₀, _, hUniq⟩⟩
      · exact hnoT Δ₁ hΔ₁ hz1
      · exact hnoT Δ₁ hΔ₁ hz1
      · exact hne ((hUniq Δ₁ ⟨hΔ₁, hz1⟩).trans (hUniq Δ₂ ⟨hΔ₂, hz2⟩).symm)
    rw [hUnion, Finset.card_union_of_disjoint hDisj_VET, Finset.card_union_of_disjoint hDisj_VE,
        Finset.card_biUnion hPW_E, Finset.card_biUnion hPW_T]
  have hVertPreimg : ∀ x ∈ annSurfVerts K_core,
      ∃ ν ∈ G 0, arrBary planes_core R_box ν = x := by
    intro x hxV
    rcases (hMemSurfVerts x).mp hxV with ⟨Δ, hΔ, hxΔ_verts⟩
    have hx_tri : x ∈ annTriSet Δ := subset_convexHull ℝ _ hxΔ_verts
    have hx_car : x ∈ annSurfCarrier K_core := ⟨Δ, hΔ, hx_tri⟩
    obtain ⟨ν, ⟨hν_F₀, hν_bary⟩, _⟩ := (hTriSubdiv Δ hΔ).2.1 x hxΔ_verts
    have hν_F₀' : ν ∈ arrRealizable planes_core R_box ∧
        (arrRank planes_core ν = 0 ∧ arrBary planes_core R_box ν ∈ annTriSet Δ) := by
      simpa only [Finset.mem_filter, @decide_eq_true_eq] using hν_F₀
    refine ⟨ν, (hMemG 0 ν).mpr ⟨hν_F₀'.1, hν_F₀'.2.1, ?_⟩, hν_bary⟩
    rw [hν_bary]
    exact hx_car
  have hVertRank0 : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ annSurfVerts K_core →
      arrRank planes_core σ = 0 := by
    intro σ hσ hbV
    obtain ⟨ν, hνG0, hν_bary⟩ := hVertPreimg _ hbV
    rcases (hMemG 0 ν).mp hνG0 with ⟨hν_real, hν_rk0, _⟩
    have hEq : σ = ν := hBary_inj σ hσ ν hν_real hν_bary.symm
    rw [hEq]
    exact hν_rk0
  have hGV_1 : (G_V 1).card = 0 := by
    rw [Finset.card_filter_eq_zero_iff]
    intro σ hσ hbV
    rcases (hMemG 1 σ).mp hσ with ⟨hσ_real, hσ_rk1, _⟩
    have hr0 := hVertRank0 σ hσ_real hbV
    omega
  have hGV_2 : (G_V 2).card = 0 := by
    rw [Finset.card_filter_eq_zero_iff]
    intro σ hσ hbV
    rcases (hMemG 2 σ).mp hσ with ⟨hσ_real, hσ_rk2, _⟩
    have hr0 := hVertRank0 σ hσ_real hbV
    omega
  have hGV_0 : (G_V 0).card = (annSurfVerts K_core).length := by
    rw [← List.toFinset_card_of_nodup hNodup_verts]
    refine Finset.card_bij (fun σ _ => arrBary planes_core R_box σ) ?_ ?_ ?_
    · intro σ hσ
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hσ).2
    · intro σ₁ hσ₁ σ₂ hσ₂ hEq
      exact hBary_inj σ₁ ((hMemG 0 σ₁).mp (Finset.mem_filter.mp hσ₁).1).1
                      σ₂ ((hMemG 0 σ₂).mp (Finset.mem_filter.mp hσ₂).1).1 hEq
    · intro x hx_fin
      have hxV : x ∈ annSurfVerts K_core := List.mem_toFinset.mp hx_fin
      obtain ⟨ν, hνG0, hν_bary⟩ := hVertPreimg x hxV
      refine ⟨ν, Finset.mem_filter.mpr ⟨hνG0, ?_⟩, hν_bary⟩
      rw [hν_bary]
      exact hxV
  have hGE_fiber : ∀ e ∈ undirEdges.toFinset,
      (G_E_fiber 1 e).card = (G_E_fiber 0 e).card + 1 ∧
      (G_E_fiber 2 e).card = 0 := by
    intro e he_fin
    have he_undir : e ∈ undirEdges := List.mem_toFinset.mp he_fin
    have he_dir : e ∈ annDirEdges K_core := hUndirInDir e he_undir
    rcases List.mem_flatMap.mp he_dir with ⟨Δ, hΔ, he_side⟩
    obtain ⟨hSub₁, _, hSub₃, _⟩ := hTriSubdiv Δ hΔ
    have hOpenInBdry : ∀ z ∈ openSegment ℝ e.1 e.2,
        z ∈ segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1 :=
      fun z hz => hSideSubBdry Δ e.1 e.2 he_side (openSegment_subset_segment ℝ e.1 e.2 hz)
    have hOpenInTri : ∀ z ∈ openSegment ℝ e.1 e.2, z ∈ annTriSet Δ :=
      fun z hz => hSideSubTri Δ e.1 e.2 he_side (openSegment_subset_segment ℝ e.1 e.2 hz)
    let F₀_Δ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₁_Δ := (arrRealizable planes_core R_box).filter (fun σ =>
      @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₀_seg := F₀_Δ.filter (fun σ =>
      @decide (arrBary planes_core R_box σ ∈ openSegment ℝ e.1 e.2) (Classical.propDecidable _))
    let F₁_seg := F₁_Δ.filter (fun σ =>
      @decide (arrBary planes_core R_box σ ∈ openSegment ℝ e.1 e.2) (Classical.propDecidable _))
    have hEq0 : G_E_fiber 0 e = F₀_seg := by
      ext σ
      simp only [G_E_fiber, G, F₀_seg, F₀_Δ, Finset.mem_filter, @decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hσ_real, hrk, _⟩, hopen⟩
        exact ⟨⟨hσ_real, hrk, hOpenInTri _ hopen⟩, hopen⟩
      · rintro ⟨⟨hσ_real, hrk, hb_tri⟩, hopen⟩
        exact ⟨⟨hσ_real, hrk, ⟨Δ, hΔ, hb_tri⟩⟩, hopen⟩
    have hEq1 : G_E_fiber 1 e = F₁_seg := by
      ext σ
      simp only [G_E_fiber, G, F₁_seg, F₁_Δ, Finset.mem_filter, @decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hσ_real, hrk, _⟩, hopen⟩
        exact ⟨⟨hσ_real, hrk, hOpenInTri _ hopen⟩, hopen⟩
      · rintro ⟨⟨hσ_real, hrk, hb_tri⟩, hopen⟩
        exact ⟨⟨hσ_real, hrk, ⟨Δ, hΔ, hb_tri⟩⟩, hopen⟩
    have hSegCard : F₁_seg.card = F₀_seg.card + 1 :=
      (hSub₃ e.1 e.2 he_side).2.1
    refine ⟨by rw [hEq1, hEq0, hSegCard], ?_⟩
    rw [Finset.card_filter_eq_zero_iff]
    intro σ hσ hopen
    rcases (hMemG 2 σ).mp hσ with ⟨hσ_real, hrk2, _⟩
    have hrk_le1 : arrRank planes_core σ ≤ 1 :=
      (hSub₁ σ hσ_real (hOpenInTri _ hopen)).2.2 (hOpenInBdry _ hopen)
    omega
  have hTriDist : ∀ a b c : R3, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro a b c hnc
    refine ⟨?_, ?_, ?_⟩
    · intro h; subst h; apply hnc
      rw [show ({a, a, c} : Set R3) = {a, c} by ext; simp]
      exact collinear_pair ℝ a c
    · intro h; subst h; apply hnc
      rw [show ({a, b, b} : Set R3) = {a, b} by ext; simp]
      exact collinear_pair ℝ a b
    · intro h; subst h; apply hnc
      rw [show ({c, b, c} : Set R3) = {c, b} by ext; simp [or_comm]]
      exact collinear_pair ℝ c b
  have hNotOppSeg : ∀ u₀ u₁ u₂ : R3, ¬ Collinear ℝ ({u₀, u₁, u₂} : Set R3) →
      u₂ ∉ segment ℝ u₀ u₁ := by
    intro u₀ u₁ u₂ hnc hu₂_seg
    rw [segment_eq_image] at hu₂_seg
    rcases hu₂_seg with ⟨t, _, htu⟩
    dsimp only at htu
    apply hnc
    rw [collinear_iff_of_mem (Set.mem_insert u₀ _)]
    refine ⟨u₁ - u₀, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨t, ?_⟩
      rw [← htu, vadd_eq_add]
      module
  have hOpenAdjDisj : ∀ u₀ u₁ u₂ : R3, ¬ Collinear ℝ ({u₀, u₁, u₂} : Set R3) →
      ∀ z : R3, z ∈ openSegment ℝ u₀ u₁ → z ∈ openSegment ℝ u₁ u₂ → False := by
    intro u₀ u₁ u₂ hnc z hz₁ hz₂
    rcases hz₁ with ⟨α₁, β₁, hα₁, _, hαβ₁, hz₁_eq⟩
    rcases hz₂ with ⟨α₂, β₂, _, _, hαβ₂, hz₂_eq⟩
    have hα₁_ne : α₁ ≠ 0 := ne_of_gt hα₁
    let r : ℝ := β₂ / α₁
    have hmul_r : α₁ * r = β₂ := mul_div_cancel₀ β₂ hα₁_ne
    have hmul_1r : α₁ * (1 - r) = α₂ - β₁ := by linarith
    have hScale : α₁ • u₀ = α₁ • (r • (u₂ - u₁) + u₁) := by
      calc α₁ • u₀ = (α₁ • u₀ + β₁ • u₁) - β₁ • u₁ := by abel
        _ = (α₂ • u₁ + β₂ • u₂) - β₁ • u₁ := by rw [hz₁_eq, hz₂_eq]
        _ = (α₂ - β₁) • u₁ + β₂ • u₂ := by module
        _ = (α₁ * (1 - r)) • u₁ + (α₁ * r) • u₂ := by rw [← hmul_1r, ← hmul_r]
        _ = α₁ • (r • (u₂ - u₁) + u₁) := by module
    have hu₀_eq : u₀ = r • (u₂ - u₁) + u₁ := by
      have h1 := congrArg (α₁⁻¹ • ·) hScale
      simpa only [inv_smul_smul₀ hα₁_ne] using h1
    apply hnc
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem u₀ (Set.mem_insert u₁ _))]
    refine ⟨u₂ - u₁, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨r, by rw [vadd_eq_add, hu₀_eq]⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have hBdry6 : ∀ a b c : R3, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      (a ≠ b ∧ b ≠ c ∧ c ≠ a) ∧
      (∀ x ∈ ({a, b, c} : Set R3),
        x ∉ openSegment ℝ a b ∧ x ∉ openSegment ℝ b c ∧ x ∉ openSegment ℝ c a) ∧
      (∀ z : R3,
        (z ∈ openSegment ℝ a b → z ∉ openSegment ℝ b c) ∧
        (z ∈ openSegment ℝ b c → z ∉ openSegment ℝ c a) ∧
        (z ∈ openSegment ℝ c a → z ∉ openSegment ℝ a b)) ∧
      (∀ z : R3,
        z ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a ↔
          z ∈ ({a, b, c} : Set R3) ∨
          z ∈ openSegment ℝ a b ∨ z ∈ openSegment ℝ b c ∨ z ∈ openSegment ℝ c a) := by
    intro a b c hnc
    obtain ⟨hab, hbc, hca⟩ := hTriDist a b c hnc
    have hnc_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by
      intro hc; apply hnc; convert hc using 1; ext; simp [or_comm, or_left_comm]
    have hnc_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by
      intro hc; apply hnc; convert hc using 1; ext; simp [or_comm, or_left_comm]
    refine ⟨⟨hab, hbc, hca⟩, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxa | hxb | hxc
      · rw [hxa]
        exact ⟨fun h => hab (left_mem_openSegment_iff.mp h),
               fun h => hNotOppSeg b c a hnc_bca (openSegment_subset_segment ℝ b c h),
               fun h => hca (right_mem_openSegment_iff.mp h)⟩
      · rw [hxb]
        exact ⟨fun h => hab (right_mem_openSegment_iff.mp h),
               fun h => hbc (left_mem_openSegment_iff.mp h),
               fun h => hNotOppSeg c a b hnc_cab (openSegment_subset_segment ℝ c a h)⟩
      · rw [hxc]
        exact ⟨fun h => hNotOppSeg a b c hnc (openSegment_subset_segment ℝ a b h),
               fun h => hbc (right_mem_openSegment_iff.mp h),
               fun h => hca (left_mem_openSegment_iff.mp h)⟩
    · intro z
      exact ⟨hOpenAdjDisj a b c hnc z,
             hOpenAdjDisj b c a hnc_bca z,
             hOpenAdjDisj c a b hnc_cab z⟩
    · intro z
      rw [← insert_endpoints_openSegment ℝ a b,
          ← insert_endpoints_openSegment ℝ b c,
          ← insert_endpoints_openSegment ℝ c a]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  have hGT_fiber : ∀ Δ ∈ K_core.toFinset,
      ((G_T_fiber 0 Δ).card : ℤ) - ((G_T_fiber 1 Δ).card : ℤ) +
        ((G_T_fiber 2 Δ).card : ℤ) = 1 := by
    intro Δ hΔ_fin
    have hΔ : Δ ∈ K_core := List.mem_toFinset.mp hΔ_fin
    let a := Δ.1
    let b := Δ.2.1
    let c := Δ.2.2
    let bdryΔ : Set R3 := segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a
    obtain ⟨⟨hab, hbc, hca⟩, hVertNoOpen, hAdjDisj, hBdryIff⟩ := hBdry6 a b c (hNonCol_Kc Δ hΔ)
    obtain ⟨hSub₁, hSub₂, hSub₃, hSub₄⟩ := hTriSubdiv Δ hΔ
    let F (r : ℕ) : Finset (ArrSign planes_core.length) :=
      (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = r ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
    let B (r : ℕ) : Finset (ArrSign planes_core.length) :=
      (F r).filter (fun σ => arrBary planes_core R_box σ ∈ bdryΔ)
    have hSplitF : ∀ r : ℕ, (F r).card = (B r).card + (G_T_fiber r Δ).card := by
      intro r
      have hU : F r = B r ∪ G_T_fiber r Δ := by
        ext σ
        simp only [F, B, G_T_fiber, G, Finset.mem_union, Finset.mem_filter, @decide_eq_true_eq]
        constructor
        · rintro ⟨hσ_real, hrk, hb_tri⟩
          by_cases hb_bdry : arrBary planes_core R_box σ ∈ bdryΔ
          · exact Or.inl ⟨⟨hσ_real, hrk, hb_tri⟩, hb_bdry⟩
          · exact Or.inr ⟨⟨hσ_real, hrk, ⟨Δ, hΔ, hb_tri⟩⟩, ⟨hb_tri, hb_bdry⟩⟩
        · rintro (⟨hF, _⟩ | ⟨⟨hσ_real, hrk, _⟩, ⟨hb_tri, _⟩⟩)
          · exact hF
          · exact ⟨hσ_real, hrk, hb_tri⟩
      have hD : Disjoint (B r) (G_T_fiber r Δ) := by
        rw [Finset.disjoint_left]
        intro σ hσB hσT
        exact (Finset.mem_filter.mp hσT).2.2 (Finset.mem_filter.mp hσB).2
      rw [hU, Finset.card_union_of_disjoint hD]
    have hB2 : (B 2).card = 0 := by
      rw [Finset.card_filter_eq_zero_iff]
      intro σ hσF hb_bdry
      have hσF' : σ ∈ arrRealizable planes_core R_box ∧
          (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ) := by
        simpa only [F, Finset.mem_filter, @decide_eq_true_eq] using hσF
      have hrk_le1 : arrRank planes_core σ ≤ 1 :=
        (hSub₁ σ hσF'.1 hσF'.2.2).2.2 hb_bdry
      omega
    let B₀_V : Finset (ArrSign planes_core.length) :=
      (F 0).filter (fun σ => arrBary planes_core R_box σ ∈ ({a, b, c} : Set R3))
    let F_seg (r : ℕ) (p q : R3) : Finset (ArrSign planes_core.length) :=
      (F r).filter (fun σ =>
        @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
    have hB0_V_card : B₀_V.card = 3 := by
      have hCard3 : ({a, b, c} : Finset R3).card = 3 := by
        have ha_not : a ∉ ({b, c} : Finset R3) := by simp [hab, hca.symm]
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc]
      rw [← hCard3]
      refine Finset.card_bij (fun σ _ => arrBary planes_core R_box σ) ?_ ?_ ?_
      · intro σ hσ
        have hx : arrBary planes_core R_box σ ∈ ({a, b, c} : Set R3) :=
          (Finset.mem_filter.mp hσ).2
        simpa only [Finset.mem_insert, Finset.mem_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] using hx
      · intro σ₁ hσ₁ σ₂ hσ₂ hEq
        have h1 : σ₁ ∈ arrRealizable planes_core R_box :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₁).1).1
        have h2 : σ₂ ∈ arrRealizable planes_core R_box :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₂).1).1
        exact hBary_inj σ₁ h1 σ₂ h2 hEq
      · intro x hx_fin
        have hx_set : x ∈ ({a, b, c} : Set R3) := by
          simpa only [Finset.mem_insert, Finset.mem_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff] using hx_fin
        obtain ⟨ν, ⟨hν_F₀, hν_bary⟩, _⟩ := hSub₂ x hx_set
        refine ⟨ν, Finset.mem_filter.mpr ⟨hν_F₀, ?_⟩, hν_bary⟩
        rw [hν_bary]
        exact hx_set
    have hB0_union : B 0 = ((B₀_V ∪ F_seg 0 a b) ∪ F_seg 0 b c) ∪ F_seg 0 c a := by
      ext σ
      simp only [B, B₀_V, F_seg, Finset.mem_union, Finset.mem_filter, @decide_eq_true_eq,
        bdryΔ, hBdryIff]
      tauto
    have hDisj0_1 : Disjoint B₀_V (F_seg 0 a b) := by
      rw [Finset.disjoint_left]
      intro σ hV hS
      have hxV : arrBary planes_core R_box σ ∈ ({a, b, c} : Set R3) := (Finset.mem_filter.mp hV).2
      have hxS : arrBary planes_core R_box σ ∈ openSegment ℝ a b :=
        of_decide_eq_true (Finset.mem_filter.mp hS).2
      exact (hVertNoOpen _ hxV).1 hxS
    have hDisj0_2 : Disjoint (B₀_V ∪ F_seg 0 a b) (F_seg 0 b c) := by
      rw [Finset.disjoint_left]
      intro σ h12 hS
      have hx_bc : arrBary planes_core R_box σ ∈ openSegment ℝ b c :=
        of_decide_eq_true (Finset.mem_filter.mp hS).2
      rcases Finset.mem_union.mp h12 with hV | h_ab
      · exact (hVertNoOpen _ (Finset.mem_filter.mp hV).2).2.1 hx_bc
      · exact (hAdjDisj _).1 (of_decide_eq_true (Finset.mem_filter.mp h_ab).2) hx_bc
    have hDisj0_3 : Disjoint ((B₀_V ∪ F_seg 0 a b) ∪ F_seg 0 b c) (F_seg 0 c a) := by
      rw [Finset.disjoint_left]
      intro σ h123 hS
      have hx_ca : arrBary planes_core R_box σ ∈ openSegment ℝ c a :=
        of_decide_eq_true (Finset.mem_filter.mp hS).2
      rcases Finset.mem_union.mp h123 with h12 | h_bc
      · rcases Finset.mem_union.mp h12 with hV | h_ab
        · exact (hVertNoOpen _ (Finset.mem_filter.mp hV).2).2.2 hx_ca
        · exact (hAdjDisj _).2.2 hx_ca (of_decide_eq_true (Finset.mem_filter.mp h_ab).2)
      · exact (hAdjDisj _).2.1 (of_decide_eq_true (Finset.mem_filter.mp h_bc).2) hx_ca
    have hB0_card : (B 0).card = 3 + (F_seg 0 a b).card + (F_seg 0 b c).card + (F_seg 0 c a).card := by
      rw [hB0_union, Finset.card_union_of_disjoint hDisj0_3,
          Finset.card_union_of_disjoint hDisj0_2,
          Finset.card_union_of_disjoint hDisj0_1, hB0_V_card]
    have hF1_no_vert : ∀ σ ∈ F 1, arrBary planes_core R_box σ ∉ ({a, b, c} : Set R3) := by
      intro σ hσF1 hx_set
      have hσF1' : σ ∈ arrRealizable planes_core R_box ∧
          (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ) := by
        simpa only [F, Finset.mem_filter, @decide_eq_true_eq] using hσF1
      obtain ⟨ν, ⟨hν_F₀, hν_bary⟩, _⟩ := hSub₂ _ hx_set
      have hν_F₀' : ν ∈ arrRealizable planes_core R_box ∧
          (arrRank planes_core ν = 0 ∧ arrBary planes_core R_box ν ∈ annTriSet Δ) := by
        simpa only [Finset.mem_filter, @decide_eq_true_eq] using hν_F₀
      have hEq : σ = ν := hBary_inj σ hσF1'.1 ν hν_F₀'.1 hν_bary.symm
      rw [hEq] at hσF1'
      omega
    have hB1_union : B 1 = (F_seg 1 a b ∪ F_seg 1 b c) ∪ F_seg 1 c a := by
      ext σ
      simp only [B, F_seg, Finset.mem_union, Finset.mem_filter, @decide_eq_true_eq,
        bdryΔ, hBdryIff]
      constructor
      · rintro ⟨hσF1, hx_vert | hx_ab | hx_bc | hx_ca⟩
        · exact False.elim (hF1_no_vert σ hσF1 hx_vert)
        · exact Or.inl (Or.inl ⟨hσF1, hx_ab⟩)
        · exact Or.inl (Or.inr ⟨hσF1, hx_bc⟩)
        · exact Or.inr ⟨hσF1, hx_ca⟩
      · rintro ((⟨hσF1, hx_ab⟩ | ⟨hσF1, hx_bc⟩) | ⟨hσF1, hx_ca⟩)
        · exact ⟨hσF1, Or.inr (Or.inl hx_ab)⟩
        · exact ⟨hσF1, Or.inr (Or.inr (Or.inl hx_bc))⟩
        · exact ⟨hσF1, Or.inr (Or.inr (Or.inr hx_ca))⟩
    have hDisj1_1 : Disjoint (F_seg 1 a b) (F_seg 1 b c) := by
      rw [Finset.disjoint_left]
      intro σ h_ab h_bc
      exact (hAdjDisj _).1 (of_decide_eq_true (Finset.mem_filter.mp h_ab).2)
                           (of_decide_eq_true (Finset.mem_filter.mp h_bc).2)
    have hDisj1_2 : Disjoint (F_seg 1 a b ∪ F_seg 1 b c) (F_seg 1 c a) := by
      rw [Finset.disjoint_left]
      intro σ h_ab_bc h_ca
      have hx_ca := of_decide_eq_true (Finset.mem_filter.mp h_ca).2
      rcases Finset.mem_union.mp h_ab_bc with h_ab | h_bc
      · exact (hAdjDisj _).2.2 hx_ca (of_decide_eq_true (Finset.mem_filter.mp h_ab).2)
      · exact (hAdjDisj _).2.1 (of_decide_eq_true (Finset.mem_filter.mp h_bc).2) hx_ca
    have hB1_card : (B 1).card = (F_seg 1 a b).card + (F_seg 1 b c).card + (F_seg 1 c a).card := by
      rw [hB1_union, Finset.card_union_of_disjoint hDisj1_2, Finset.card_union_of_disjoint hDisj1_1]
    have hSeg_ab : (F_seg 1 a b).card = (F_seg 0 a b).card + 1 := (hSub₃ a b (by simp [a, b])).2.1
    have hSeg_bc : (F_seg 1 b c).card = (F_seg 0 b c).card + 1 := (hSub₃ b c (by simp [b, c])).2.1
    have hSeg_ca : (F_seg 1 c a).card = (F_seg 0 c a).card + 1 := (hSub₃ c a (by simp [c, a])).2.1
    have hB1_eq_B0 : (B 1).card = (B 0).card := by omega
    have hF0_split := hSplitF 0
    have hF1_split := hSplitF 1
    have hF2_split := hSplitF 2
    change ((F 0).card : ℤ) - ((F 1).card : ℤ) + ((F 2).card : ℤ) = 1 at hSub₄
    rw [hF0_split, hF1_split, hF2_split, hB1_eq_B0, hB2] at hSub₄
    push_cast at hSub₄
    linarith
  have hC0 : (G₀.card : ℤ) = ((G_V 0).card : ℤ) +
      (∑ e ∈ undirEdges.toFinset, ((G_E_fiber 0 e).card : ℤ)) +
      (∑ Δ ∈ K_core.toFinset, ((G_T_fiber 0 Δ).card : ℤ)) := by
    have h := congrArg (Nat.cast (R := ℤ)) (hCardG 0)
    push_cast at h
    exact h
  have hC1 : (G₁.card : ℤ) = ((G_V 1).card : ℤ) +
      (∑ e ∈ undirEdges.toFinset, ((G_E_fiber 1 e).card : ℤ)) +
      (∑ Δ ∈ K_core.toFinset, ((G_T_fiber 1 Δ).card : ℤ)) := by
    have h := congrArg (Nat.cast (R := ℤ)) (hCardG 1)
    push_cast at h
    exact h
  have hC2 : (G₂.card : ℤ) = ((G_V 2).card : ℤ) +
      (∑ e ∈ undirEdges.toFinset, ((G_E_fiber 2 e).card : ℤ)) +
      (∑ Δ ∈ K_core.toFinset, ((G_T_fiber 2 Δ).card : ℤ)) := by
    have h := congrArg (Nat.cast (R := ℤ)) (hCardG 2)
    push_cast at h
    exact h
  have hSumE :
      (∑ e ∈ undirEdges.toFinset, ((G_E_fiber 0 e).card : ℤ)) -
      (∑ e ∈ undirEdges.toFinset, ((G_E_fiber 1 e).card : ℤ)) +
      (∑ e ∈ undirEdges.toFinset, ((G_E_fiber 2 e).card : ℤ)) =
      -(undirEdges.length : ℤ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hCongr : ∑ e ∈ undirEdges.toFinset,
        (((G_E_fiber 0 e).card : ℤ) - ((G_E_fiber 1 e).card : ℤ) + ((G_E_fiber 2 e).card : ℤ)) =
        ∑ _e ∈ undirEdges.toFinset, (-1 : ℤ) := by
      refine Finset.sum_congr rfl ?_
      intro e he
      obtain ⟨h10, h2⟩ := hGE_fiber e he
      rw [h10, h2]
      push_cast
      ring
    rw [hCongr, Finset.sum_const, List.toFinset_card_of_nodup hNodup_undir, nsmul_eq_mul]
    ring
  have hSumT :
      (∑ Δ ∈ K_core.toFinset, ((G_T_fiber 0 Δ).card : ℤ)) -
      (∑ Δ ∈ K_core.toFinset, ((G_T_fiber 1 Δ).card : ℤ)) +
      (∑ Δ ∈ K_core.toFinset, ((G_T_fiber 2 Δ).card : ℤ)) =
      (K_core.length : ℤ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hCongr : ∑ Δ ∈ K_core.toFinset,
        (((G_T_fiber 0 Δ).card : ℤ) - ((G_T_fiber 1 Δ).card : ℤ) + ((G_T_fiber 2 Δ).card : ℤ)) =
        ∑ _Δ ∈ K_core.toFinset, (1 : ℤ) :=
      Finset.sum_congr rfl hGT_fiber
    rw [hCongr, Finset.sum_const, List.toFinset_card_of_nodup hNodup_Kc, nsmul_eq_mul]
    ring
  rw [hChi_Kc_old, hC0, hC1, hC2, hGV_0, hGV_1, hGV_2]
  push_cast
  linarith [hSumE, hSumT]


theorem flag_surf_orientation_carriers_and_chi_assembly (planes_core : List (R3 × ℝ)) (R_box : ℝ)
    (K_core : List AnnTri3)
    (chambers_W : Finset (ArrSign planes_core.length))
    (hChW_ne : chambers_W.Nonempty)
    (hChW_rk3 : ∀ τ ∈ chambers_W,
      τ ∈ arrRealizable planes_core R_box ∧ arrRank planes_core τ = 3)
    (hGrid : HasCubeGridPlanes planes_core R_box 1)
    (hPoset : ArrPosetDiamondAndCarrierSpec planes_core R_box 1)
    (hEuler : ArrPolytopeAndCentralEulerSpec planes_core R_box)
    (hOri_Kc : IsOrientedTriSurf2 K_core)
    (hNe_Kc : K_core ≠ [])
    (hInBox_Kc : ∀ Δ ∈ K_core, annTriSet Δ ⊆ openCube3 R_box)
    (hSubAct : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ annSurfCarrier K_core →
      σ ∈ arrActiveVerts planes_core R_box chambers_W)
    (hTriNorm : ∀ Δ ∈ K_core,
      let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      n ≠ 0 ∧ ∀ y ∈ annTriSet Δ, inner ℝ n y = inner ℝ n Δ.1)
    (hSurfStrata :
      let undirEdges := (annBdryEdges K_core) ++
        (annDirEdges K_core).filter (fun e =>
          @decide ((e.2, e.1) ∈ annDirEdges K_core ∧ lexLeR3 e.1 e.2)
            (Classical.propDecidable _))
      let triOpen (Δ : AnnTri3) : Set R3 :=
        annTriSet Δ \ (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1)
      undirEdges.Nodup ∧
      annNegTwoChi K_core =
        -2 * (((annSurfVerts K_core).length : ℤ) - (undirEdges.length : ℤ) + (K_core.length : ℤ)) ∧
      (∀ Δ₁ ∈ K_core, ∀ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ →
        ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) ≠ {Δ₂.1, Δ₂.2.1, Δ₂.2.2} ∧
        annTriSet Δ₁ ∩ annTriSet Δ₂ ⊆
          segment ℝ Δ₁.1 Δ₁.2.1 ∪ segment ℝ Δ₁.2.1 Δ₁.2.2 ∪ segment ℝ Δ₁.2.2 Δ₁.1 ∧
        Disjoint (triOpen Δ₁) (triOpen Δ₂)) ∧
      (∀ z ∈ annSurfCarrier K_core,
        (z ∈ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∃! e : R3 × R3, e ∈ undirEdges ∧ z ∈ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∃! Δ : AnnTri3, Δ ∈ K_core ∧ z ∈ triOpen Δ))) ∧
      (∀ e ∈ annDirEdges K_core,
        (e ∈ annBdryEdges K_core →
          ∃ Δ ∈ K_core,
            e ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] ∧
            (∀ Δ' ∈ K_core, (annTriSet Δ' ∩ openSegment ℝ e.1 e.2).Nonempty → Δ' = Δ)) ∧
        (e ∉ annBdryEdges K_core →
          (e.2, e.1) ∈ annDirEdges K_core ∧
          ∃ Δ₁ ∈ K_core, ∃ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ ∧
            e ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] ∧
            (e.2, e.1) ∈ [(Δ₂.1, Δ₂.2.1), (Δ₂.2.1, Δ₂.2.2), (Δ₂.2.2, Δ₂.1)] ∧
            (∀ Δ₃ ∈ K_core, (annTriSet Δ₃ ∩ openSegment ℝ e.1 e.2).Nonempty →
              Δ₃ = Δ₁ ∨ Δ₃ = Δ₂) ∧
            (∀ p₀ ∈ segment ℝ e.1 e.2, ∀ p₁ ∈ segment ℝ e.1 e.2, p₀ ≠ p₁ →
              ∀ q₁ ∈ annTriSet Δ₁ \ segment ℝ e.1 e.2,
              ∀ q₂ ∈ annTriSet Δ₂ \ segment ℝ e.1 e.2,
                inner ℝ (crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1))
                  (crossR3 (p₁ - p₀) (q₁ - p₀)) *
                inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1))
                  (crossR3 (p₁ - p₀) (q₂ - p₀)) < 0))))
    (hCoplanarSign : ∀ (A B Q₁ Q₂ N : R3),
      inner ℝ N (B - A) = 0 → inner ℝ N (Q₁ - A) = 0 → inner ℝ N (Q₂ - A) = 0 →
      inner ℝ N (crossR3 (B - A) (Q₁ - A)) ≠ 0 →
      inner ℝ N (crossR3 (B - A) (Q₂ - A)) ≠ 0 →
      annTriSet (A, B, Q₁) ∩ annTriSet (A, B, Q₂) ⊆ segment ℝ A B →
      inner ℝ N (crossR3 (B - A) (Q₁ - A)) *
        inner ℝ N (crossR3 (B - A) (Q₂ - A)) < 0)
    (hFanCrit : ∀ (arrows : List (R3 × R3)) (v : R3),
      arrows ≠ [] →
      (∀ e ∈ arrows, e.1 ≠ e.2 ∧ v ≠ e.1 ∧ v ≠ e.2) →
      (arrows.map Prod.fst).Nodup →
      (arrows.map Prod.snd).Nodup →
      (∀ e ∈ arrows, (e.2, e.1) ∉ arrows) →
      (∀ u₁ ∈ arrows.map Prod.fst ++ arrows.map Prod.snd,
       ∀ u₂ ∈ arrows.map Prod.fst ++ arrows.map Prod.snd,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ arrows ∨ (y, x) ∈ arrows) u₁ u₂) →
      IsValidVertexFan arrows v)
    (hTriSubdiv : ∀ Δ ∈ K_core,
      let F₀ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 0 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₁ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 1 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₂ := (arrRealizable planes_core R_box).filter (fun σ =>
        @decide (arrRank planes_core σ = 2 ∧ arrBary planes_core R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let bdryΔ := segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
      (∀ σ ∈ arrRealizable planes_core R_box, arrBary planes_core R_box σ ∈ annTriSet Δ →
        arrClosedFace planes_core R_box σ ⊆ annTriSet Δ ∧
        arrRank planes_core σ ≤ 2 ∧
        (arrBary planes_core R_box σ ∈ bdryΔ → arrRank planes_core σ ≤ 1)) ∧
      annTriSet Δ = (⋃ τ₂ ∈ F₂, arrClosedFace planes_core R_box τ₂) ∧
      (∀ σ ∈ F₀ ∪ F₁, ∃ τ₂ ∈ F₂, arrSignLe σ τ₂) ∧
      (∀ x ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3),
        ∃! ν : ArrSign planes_core.length, ν ∈ F₀ ∧ arrBary planes_core R_box ν = x) ∧
      (∀ p q : R3, (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
        let F₀_seg := F₀.filter (fun σ =>
          @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        let F₁_seg := F₁.filter (fun σ =>
          @decide (arrBary planes_core R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        segment ℝ p q = (⋃ τ₁ ∈ F₁_seg, arrClosedFace planes_core R_box τ₁) ∧
        F₁_seg.card = F₀_seg.card + 1 ∧
        (∀ τ₀ ∈ F₀, arrBary planes_core R_box τ₀ ∈ segment ℝ p q →
          ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁)) ∧
      (∀ τ₁ ∈ F₁,
        (arrBary planes_core R_box τ₁ ∈ bdryΔ →
          (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 1) ∧
        (arrBary planes_core R_box τ₁ ∉ bdryΔ →
          (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 2)) ∧
      (∀ τ₀ ∈ F₀, ∀ τ₂_a ∈ F₂, ∀ τ₂_b ∈ F₂,
        arrSignLe τ₀ τ₂_a → arrSignLe τ₀ τ₂_b →
        Relation.ReflTransGen (fun x y =>
          x ∈ F₂ ∧ y ∈ F₂ ∧ arrSignLe τ₀ x ∧ arrSignLe τ₀ y ∧
          ∃ τ₁ ∈ F₁, arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ x ∧ arrSignLe τ₁ y) τ₂_a τ₂_b) ∧
      ((F₀.card : ℤ) - (F₁.card : ℤ) + (F₂.card : ℤ) = 1)) :
    let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
    let V_S₀ : Finset (Fin K₀.n) :=
      Finset.univ.filter (fun v =>
        @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
    ∃ S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n),
      let S₀' := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
      IsOrientedTriSurf2 S₀' ∧
      annSurfCarrier S₀' = annSurfCarrier K_core ∧
      annBdryCarrier S₀' = annBdryCarrier K_core ∧
      annNegTwoChi S₀' = annNegTwoChi K_core ∧
      (∀ τ ∈ S₀, (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀) ∧
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) :=
by
  obtain ⟨S₀, hInj_pos, hNodup_dTri, hNodup_S₀', hS₀_fwd, hS₀_bwd, hNonCol_S₀',
      hConform_S₀', hSurfCar, hC10, hC11⟩ :=
    flag_surf_triples_geom_carrier_and_simplices planes_core R_box K_core chambers_W
      hChW_ne hChW_rk3 hPoset hSubAct hTriNorm
      (fun Δ₁ h₁ Δ₂ h₂ hne => (hSurfStrata.2.2.1 Δ₁ h₁ Δ₂ h₂ hne).2.2)
      (fun Δ hΔ => ⟨(hTriSubdiv Δ hΔ).1, (hTriSubdiv Δ hΔ).2.1⟩)
  obtain ⟨hNodup_dir, hBdryCar, hChi_S₀'⟩ :=
    flag_surf_dir_edges_nodup_bdry_and_f_counts planes_core R_box K_core chambers_W
      hChW_ne hChW_rk3 hPoset hSubAct hTriNorm hSurfStrata hCoplanarSign
      (fun Δ hΔ => ⟨(hTriSubdiv Δ hΔ).1, (hTriSubdiv Δ hΔ).2.1, (hTriSubdiv Δ hΔ).2.2.1,
        (hTriSubdiv Δ hΔ).2.2.2.1, (hTriSubdiv Δ hΔ).2.2.2.2.1, (hTriSubdiv Δ hΔ).2.2.2.2.2.1⟩)
      S₀ hInj_pos hNodup_dTri hS₀_fwd hS₀_bwd hConform_S₀'
  have hS₀_iff :
      let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
      let Φ := arrVertOf planes_core R_box chambers_W
      let V_S₀ : Finset (Fin K₀.n) :=
        Finset.univ.filter (fun v =>
          @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
      ∀ f : Finset (Fin K₀.n),
        (∃ τ ∈ S₀, dTriFinset τ = f) ↔
          ∃ u₀ u₁ u₂ : Fin K₀.n,
            f = {u₀, u₁, u₂} ∧
            arrRank planes_core (Φ u₀) = 0 ∧
            arrRank planes_core (Φ u₁) = 1 ∧
            arrRank planes_core (Φ u₂) = 2 ∧
            arrSignLe (Φ u₀) (Φ u₁) ∧
            arrSignLe (Φ u₁) (Φ u₂) ∧
            u₂ ∈ V_S₀ := by
    intro K₀ Φ V_S₀ f
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨u₀, u₁, u₂, _Δ, _hΔ, hrk0, hrk1, hrk2, hle01, hle12, _hu0, _hu1, hu2, _hopen, hori⟩ :=
        hS₀_fwd τ hτ
      refine ⟨u₀, u₁, u₂, ?_, hrk0, hrk1, hrk2, hle01, hle12, hu2⟩
      rcases hori with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact congrArg (insert u₀) (Finset.pair_comm u₂ u₁)
    · rintro ⟨u₀, u₁, u₂, rfl, hrk0, hrk1, hrk2, hle01, hle12, hu2⟩
      exact hS₀_bwd u₀ u₁ u₂ hrk0 hrk1 hrk2 hle01 hle12 hu2
  have hFans_S₀' :=
    flag_surf_all_ranks_vertex_fans planes_core R_box K_core chambers_W
      hChW_ne hChW_rk3 hPoset hEuler hOri_Kc hSubAct hSurfStrata hFanCrit
      (fun Δ hΔ => ⟨(hTriSubdiv Δ hΔ).1, (hTriSubdiv Δ hΔ).2.2.1,
        (hTriSubdiv Δ hΔ).2.2.2.2.1, (hTriSubdiv Δ hΔ).2.2.2.2.2.2.1⟩)
      S₀ hInj_pos hNodup_dTri hNodup_dir hS₀_iff
  have hChi_Kc :=
    arr_surf_strata_euler_sum_eq_neg_two_chi planes_core R_box K_core hPoset hOri_Kc
      ⟨hSurfStrata.1, hSurfStrata.2.1, hSurfStrata.2.2.2.1⟩
      (fun Δ hΔ => ⟨(hTriSubdiv Δ hΔ).1, (hTriSubdiv Δ hΔ).2.2.2.1,
        (hTriSubdiv Δ hΔ).2.2.2.2.1, (hTriSubdiv Δ hΔ).2.2.2.2.2.2.2⟩)
  exact ⟨S₀, ⟨hNodup_S₀', hNodup_dir, hNonCol_S₀', hConform_S₀', hFans_S₀'⟩,
    hSurfCar, hBdryCar, hChi_S₀'.trans hChi_Kc.symm, hC10, hC11⟩

