import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part34

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ext_homotopy_to_step_propagation (L L' : CheckerboardLink)
    (hL : IsValidCheckerboardLink L)
    (hL' : IsValidCheckerboardLink L')
    (hEquiv : ValidExtHomotopyEquiv L L') :
    HasStepLeePropagation L L' 0 :=
by
  
  let isValidLinkOriBool : CheckerboardLink → (List Bool × List Bool) → Bool := fun M o =>
    let n := M.crossings.length
    (o.1.length == 4 * n) &&
    (o.2.length == M.numFree) &&
    (List.range (4 * n)).all (fun p =>
      o.1.getD (sigmaArcFlat M.crossings p) false == (!o.1.getD p false)) &&
    (List.range n).all (fun r =>
      (List.range 4).all (fun j =>
        o.1.getD (4 * r + (j + 2) % 4) false == (!o.1.getD (4 * r + j) false)))

  let allValidLinkOris : CheckerboardLink → List (List Bool × List Bool) := fun M =>
    ((allBoolLists (4 * M.crossings.length)) ×ˢ (allBoolLists M.numFree)).filter
      (isValidLinkOriBool M)

  let stripFreeLink : CheckerboardLink → CheckerboardLink := fun M =>
    { crossings := M.crossings
      numFree := 0
      cornerColor := M.cornerColor
      freeRightColor := []
      numSecondComps := 0
      portSurfComp := List.replicate (4 * M.crossings.length) 0
      freeSurfComp := [] }

  let oriOfAltColoring : CheckerboardLink → List Bool → List Bool → List Bool × List Bool :=
    fun M κ κF =>
      ((List.range (4 * M.crossings.length)).map (fun p =>
          κ.getD p false == M.cornerColor.getD p false),
       (List.range M.numFree).map (fun u =>
          κF.getD u false == M.freeRightColor.getD u false))

  let sliceFree : List Bool → (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun ff w g =>
    if g.2.2 == [] then w (g.1, g.2.1, ff) else 0

  let liftFree : List Bool → (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun ff u₀ g =>
    if g.2.2 == ff then u₀ (g.1, g.2.1, []) else 0

  let canonicalProj : CheckerboardLink → (List Bool × List Bool) → (LinkLeeGen → ℚ) → ℚ :=
    fun N o z =>
      innerLinkLee N (canonicalCocycle N o) z /
        innerLinkLee N (canonicalCocycle N o) (canonicalCocycle N o)

  
  have h_rat_list_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro α c xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]

  have h_list_sum_zero_of_all_zero : ∀ {α : Type} (xs : List α) (f : α → ℚ),
      (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
    intro α xs f hzero
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
        exact ih (fun x hx => hzero x (by simp [hx]))

  have h_int_list_sum_zero : ∀ {α : Type} (xs : List α) (f : α → ℤ),
      (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
    intro α xs f hzero
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
        exact ih (fun x hx => hzero x (by simp [hx]))

  have h_list_sum_eq_single : ∀ {α : Type} [DecidableEq α] (xs : List α) (x₀ : α) (f : α → ℚ),
      xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → f x = 0) →
      (xs.map f).sum = f x₀ := by
    intro α _ xs x₀ f hnodup hx₀ hzero
    induction xs with
    | nil => cases hx₀
    | cons hd tl ih =>
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨hhd_not_mem, htl_nodup⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases h_eq : x₀ = hd
        · subst h_eq
          have h_tl_zero : (tl.map f).sum = 0 :=
            h_list_sum_zero_of_all_zero tl f (fun x hx =>
              hzero x (by simp [hx]) (fun h => hhd_not_mem (h ▸ hx)))
          rw [h_tl_zero, add_zero]
        · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left h_eq
          rw [hzero hd (by simp) (Ne.symm h_eq), zero_add]
          exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

  have h_vec_sum_zero_of_all_zero : ∀ {α : Type} (xs : List α) (f : α → LinkLeeGen → ℚ),
      (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
    intro α xs f hzero
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
        exact ih (fun x hx => hzero x (by simp [hx]))

  have h_vec_sum_eq_single : ∀ {α : Type} [DecidableEq α] (xs : List α) (x₀ : α)
      (f : α → LinkLeeGen → ℚ),
      xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → f x = 0) →
      (xs.map f).sum = f x₀ := by
    intro α _ xs x₀ f hnodup hx₀ hzero
    induction xs with
    | nil => cases hx₀
    | cons hd tl ih =>
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨hhd_not_mem, htl_nodup⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases h_eq : x₀ = hd
        · subst h_eq
          have h_tl_zero : (tl.map f).sum = 0 :=
            h_vec_sum_zero_of_all_zero tl f (fun x hx =>
              hzero x (by simp [hx]) (fun h => hhd_not_mem (h ▸ hx)))
          rw [h_tl_zero, add_zero]
        · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left h_eq
          rw [hzero hd (by simp) (Ne.symm h_eq), zero_add]
          exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

  have h_vec_sum_apply : ∀ {α : Type} (xs : List α) (f : α → LinkLeeGen → ℚ) (g : LinkLeeGen),
      (xs.map f).sum g = (xs.map (fun x => f x g)).sum := by
    intro α xs f g
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

  have h_vec_sum_smul : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → LinkLeeGen → ℚ),
      (xs.map (fun x => c • f x)).sum = c • (xs.map f).sum := by
    intro α c xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [smul_add, ih]

  have h_sum_flatMap : ∀ {α β : Type} (xs : List α) (ys : α → List β) (h : β → ℚ),
      ((xs.flatMap ys).map h).sum = (xs.map (fun x => ((ys x).map h).sum)).sum := by
    intro α β xs ys h
    induction xs with
    | nil => rfl
    | cons x tl ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, ih]

  have h_inner_comm : ∀ (N : CheckerboardLink) (u w : LinkLeeGen → ℚ),
      innerLinkLee N u w = innerLinkLee N w u := by
    intro N u w
    unfold innerLinkLee
    congr 1
    apply List.map_congr_left
    intro g _
    exact mul_comm (u g) (w g)

  have h_inner_zero_right : ∀ (N : CheckerboardLink) (u : LinkLeeGen → ℚ),
      innerLinkLee N u 0 = 0 := by
    intro N u
    unfold innerLinkLee
    exact h_list_sum_zero_of_all_zero _ _ (fun _ _ => mul_zero _)

  have h_inner_zero_left : ∀ (N : CheckerboardLink) (w : LinkLeeGen → ℚ),
      innerLinkLee N 0 w = 0 := by
    intro N w
    rw [h_inner_comm N, h_inner_zero_right]

  have h_inner_add_right : ∀ (N : CheckerboardLink) (u w₁ w₂ : LinkLeeGen → ℚ),
      innerLinkLee N u (w₁ + w₂) = innerLinkLee N u w₁ + innerLinkLee N u w₂ := by
    intro N u w₁ w₂
    unfold innerLinkLee
    simp only [Pi.add_apply, mul_add, List.sum_map_add]

  have h_inner_add_left : ∀ (N : CheckerboardLink) (u₁ u₂ w : LinkLeeGen → ℚ),
      innerLinkLee N (u₁ + u₂) w = innerLinkLee N u₁ w + innerLinkLee N u₂ w := by
    intro N u₁ u₂ w
    rw [h_inner_comm N, h_inner_add_right, h_inner_comm N w u₁, h_inner_comm N w u₂]

  have h_inner_smul_right : ∀ (N : CheckerboardLink) (u : LinkLeeGen → ℚ) (c : ℚ)
      (w : LinkLeeGen → ℚ),
      innerLinkLee N u (c • w) = c * innerLinkLee N u w := by
    intro N u c w
    unfold innerLinkLee
    have h_fn : (fun g => u g * (c • w) g) = (fun g => c * (u g * w g)) := by
      funext g
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h_fn]
    exact h_rat_list_sum_mul c (allValidLinkLeeGens N) (fun g => u g * w g)

  have h_inner_smul_left : ∀ (N : CheckerboardLink) (c : ℚ) (u w : LinkLeeGen → ℚ),
      innerLinkLee N (c • u) w = c * innerLinkLee N u w := by
    intro N c u w
    rw [h_inner_comm N, h_inner_smul_right, h_inner_comm N w u]

  have h_inner_list_sum_right : ∀ {α : Type} (N : CheckerboardLink) (u : LinkLeeGen → ℚ)
      (xs : List α) (f : α → LinkLeeGen → ℚ),
      innerLinkLee N u (xs.map f).sum = (xs.map (fun x => innerLinkLee N u (f x))).sum := by
    intro α N u xs f
    induction xs with
    | nil => exact h_inner_zero_right N u
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [h_inner_add_right, ih]

  have h_inner_list_sum_left : ∀ {α : Type} (N : CheckerboardLink) (xs : List α)
      (f : α → LinkLeeGen → ℚ) (w : LinkLeeGen → ℚ),
      innerLinkLee N (xs.map f).sum w = (xs.map (fun x => innerLinkLee N (f x) w)).sum := by
    intro α N xs f w
    rw [h_inner_comm N, h_inner_list_sum_right]
    congr 1
    apply List.map_congr_left
    intro x _
    exact h_inner_comm N w (f x)

  have h_sq_sum_zero : ∀ (gs : List LinkLeeGen) (u : LinkLeeGen → ℚ),
      (gs.map (fun g => u g * u g)).sum = 0 → ∀ g ∈ gs, u g = 0 := by
    intro gs u
    induction gs with
    | nil => intro _ g hg; cases hg
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        intro hsum g hg
        have h_hd_nonneg : 0 ≤ u hd * u hd := mul_self_nonneg (u hd)
        have h_tl_nonneg : 0 ≤ (tl.map (fun x => u x * u x)).sum := by
          clear hsum hg ih
          induction tl with
          | nil => simp
          | cons x xs ih2 =>
              simp only [List.map_cons, List.sum_cons]
              exact add_nonneg (mul_self_nonneg (u x)) ih2
        have h_hd_sq : u hd * u hd = 0 := by linarith
        have h_tl_sum : (tl.map (fun x => u x * u x)).sum = 0 := by linarith
        rcases hg with rfl | hmem
        · exact mul_self_eq_zero.mp h_hd_sq
        · exact ih h_tl_sum g hmem

  have h_eq_zero_of_inner_self : ∀ (N : CheckerboardLink) (u : LinkLeeGen → ℚ),
      (∀ g : LinkLeeGen, (allValidLinkLeeGens N).contains g = false → u g = 0) →
      innerLinkLee N u u = 0 → u = 0 := by
    intro N u hsupp hself
    funext g
    simp only [Pi.zero_apply]
    cases hcont : (allValidLinkLeeGens N).contains g with
    | false => exact hsupp g hcont
    | true => exact h_sq_sum_zero (allValidLinkLeeGens N) u hself g (List.contains_iff_mem.mp hcont)

  have h_diff_zero : ∀ N : CheckerboardLink, linkLeeDiff N 0 = 0 := by
    intro N
    funext g'
    simp only [linkLeeDiff, Pi.zero_apply, zero_mul]
    split_ifs
    · exact h_list_sum_zero_of_all_zero _ _ (fun _ _ => rfl)
    · rfl

  have h_diff_add : ∀ (N : CheckerboardLink) (u v : LinkLeeGen → ℚ),
      linkLeeDiff N (u + v) = linkLeeDiff N u + linkLeeDiff N v := by
    intro N u v
    funext g'
    simp only [linkLeeDiff, Pi.add_apply]
    split_ifs
    · simp only [add_mul, List.sum_map_add]
    · simp

  have h_diff_smul : ∀ (N : CheckerboardLink) (c : ℚ) (u : LinkLeeGen → ℚ),
      linkLeeDiff N (c • u) = c • linkLeeDiff N u := by
    intro N c u
    funext g'
    simp only [linkLeeDiff, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [mul_assoc]
      exact h_rat_list_sum_mul c (allValidLinkLeeGens N)
        (fun g => u g * (linkLeeDiffCoeffInt N g g' : ℚ))
    · simp

  have h_diff_list_sum : ∀ {α : Type} (N : CheckerboardLink) (xs : List α)
      (f : α → LinkLeeGen → ℚ),
      linkLeeDiff N (xs.map f).sum = (xs.map (fun x => linkLeeDiff N (f x))).sum := by
    intro α N xs f
    induction xs with
    | nil => exact h_diff_zero N
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [h_diff_add, ih]

  have h_chain_zero : ∀ (N : CheckerboardLink) (i : ℤ), IsLinkLeeChain N i 0 :=
    fun _ _ _ hg => False.elim (hg rfl)

  have h_chain_add : ∀ (N : CheckerboardLink) (i : ℤ) (u v : LinkLeeGen → ℚ),
      IsLinkLeeChain N i u → IsLinkLeeChain N i v → IsLinkLeeChain N i (u + v) := by
    intro N i u v hu hv g hne
    by_cases hug : u g = 0
    · simp only [Pi.add_apply, hug, zero_add] at hne
      exact hv g hne
    · exact hu g hug

  have h_chain_smul : ∀ (N : CheckerboardLink) (i : ℤ) (c : ℚ) (u : LinkLeeGen → ℚ),
      IsLinkLeeChain N i u → IsLinkLeeChain N i (c • u) := by
    intro N i c u hu g hne
    apply hu g
    intro hug
    simp [Pi.smul_apply, hug] at hne

  have h_chain_list_sum : ∀ {α : Type} (N : CheckerboardLink) (i : ℤ) (xs : List α)
      (f : α → LinkLeeGen → ℚ),
      (∀ x ∈ xs, IsLinkLeeChain N i (f x)) → IsLinkLeeChain N i (xs.map f).sum := by
    intro α N i xs f hxs
    induction xs with
    | nil => exact h_chain_zero N i
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact h_chain_add N i _ _ (hxs hd (by simp)) (ih (fun x hx => hxs x (by simp [hx])))

  have h_allBoolLists_nodup : ∀ k : ℕ, (allBoolLists k).Nodup := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        unfold allBoolLists
        rw [List.nodup_append]
        refine ⟨List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih,
                List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih, ?_⟩
        intro a ha b hb hab
        rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
        cases hab

  have h_allBoolLists_mem : ∀ (k : ℕ) (bs : List Bool),
      bs ∈ allBoolLists k ↔ bs.length = k := by
    intro k
    induction k with
    | zero =>
        intro bs
        unfold allBoolLists
        simp only [List.mem_singleton, List.length_eq_zero_iff]
    | succ k ih =>
        intro bs
        unfold allBoolLists
        rw [List.mem_append, List.mem_map, List.mem_map]
        cases bs with
        | nil => simp
        | cons b tl => cases b <;> simp [ih tl]

  have h_getD_map_range : ∀ {α : Type} (m : ℕ) (f : ℕ → α) (p : ℕ) (d : α),
      p < m → ((List.range m).map f).getD p d = f p := by
    intro α m f p d hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    rfl

  have h_getD_replicate : ∀ {α : Type} (m : ℕ) (a : α) (p : ℕ),
      (List.replicate m a).getD p a = a := by
    intro α m a p
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

  have h_getD_set : ∀ (xs : List Bool) (r p : ℕ) (val : Bool),
      r < xs.length →
      (xs.set r val).getD p false = if r = p then val else xs.getD p false := by
    intro xs r p val hr
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases heq : r = p
    · subst p; simp [hr]
    · simp [heq]

  have h_list_eq_of_getD : ∀ (l₁ l₂ : List Bool),
      l₁.length = l₂.length →
      (∀ i < l₁.length, l₁.getD i false = l₂.getD i false) →
      l₁ = l₂ := by
    intro l₁ l₂ hlen hget
    apply List.ext_getElem hlen
    intro i h₁ h₂
    have h := hget i h₁
    rw [List.getD_eq_getElem l₁ false h₁, List.getD_eq_getElem l₂ false h₂] at h
    exact h

  have h_set_true_of_getD_true : ∀ (v : List Bool) (r : ℕ),
      r < v.length → v.getD r false = true → (v.set r false).set r true = v := by
    intro v r hr htrue
    apply h_list_eq_of_getD
    · simp
    · intro i hi
      simp only [List.length_set] at hi
      rw [h_getD_set (v.set r false) r i true (by simp [hr]),
          h_getD_set v r i false hr]
      split_ifs with heq
      · subst heq; exact htrue.symm
      · rfl

  have h_set_true_inj_of_false : ∀ (v₁ v₂ : List Bool) (r : ℕ),
      r < v₁.length → r < v₂.length →
      v₁.getD r false = false → v₂.getD r false = false →
      v₁.set r true = v₂.set r true → v₁ = v₂ := by
    intro v₁ v₂ r hr₁ hr₂ hf₁ hf₂ heq
    have hlen : v₁.length = v₂.length := by
      have := congrArg List.length heq
      simpa using this
    apply h_list_eq_of_getD v₁ v₂ hlen
    intro i hi
    by_cases hir : r = i
    · subst hir; exact hf₁.trans hf₂.symm
    · have hget := congrArg (fun l => l.getD i false) heq
      rw [h_getD_set v₁ r i true hr₁, h_getD_set v₂ r i true hr₂] at hget
      simp only [hir, ↓reduceIte] at hget
      exact hget

  have h_sigmaArc_lt : ∀ (D : PlanarDiagram) (p : ℕ),
      p < 4 * D.length → sigmaArcFlat D p < 4 * D.length := by
    intro D p hp
    unfold sigmaArcFlat
    dsimp only
    split
    · next q hfind => exact List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    · exact hp

  have h_sigmaRes_eval : ∀ (v : List Bool) (r : ℕ),
      sigmaResFlat v (4 * r) = 4 * r + (if v.getD r false then 3 else 1) ∧
      sigmaResFlat v (4 * r + 1) = 4 * r + (if v.getD r false then 2 else 0) ∧
      sigmaResFlat v (4 * r + 2) = 4 * r + (if v.getD r false then 1 else 3) ∧
      sigmaResFlat v (4 * r + 3) = 4 * r + (if v.getD r false then 0 else 2) := by
    intro v r
    have d0 : (4 * r) / 4 = r ∧ (4 * r) % 4 = 0 := by omega
    have d1 : (4 * r + 1) / 4 = r ∧ (4 * r + 1) % 4 = 1 := by omega
    have d2 : (4 * r + 2) / 4 = r ∧ (4 * r + 2) % 4 = 2 := by omega
    have d3 : (4 * r + 3) / 4 = r ∧ (4 * r + 3) % 4 = 3 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold sigmaResFlat; dsimp only; rw [d0.1, d0.2]; cases v.getD r false <;> rfl
    · unfold sigmaResFlat; dsimp only; rw [d1.1, d1.2]; cases v.getD r false <;> rfl
    · unfold sigmaResFlat; dsimp only; rw [d2.1, d2.2]; cases v.getD r false <;> rfl
    · unfold sigmaResFlat; dsimp only; rw [d3.1, d3.2]; cases v.getD r false <;> rfl

  have h_sigmaRes_lt : ∀ (v : List Bool) (n p : ℕ),
      p < 4 * n → sigmaResFlat v p < 4 * n := by
    intro v n p hp
    have hr : p / 4 < n := by omega
    have hev := h_sigmaRes_eval v (p / 4)
    have hj : p = 4 * (p / 4) ∨ p = 4 * (p / 4) + 1 ∨
              p = 4 * (p / 4) + 2 ∨ p = 4 * (p / 4) + 3 := by omega
    rcases hj with hp0 | hp1 | hp2 | hp3
    · rw [hp0, hev.1]; cases v.getD (p / 4) false <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    · rw [hp1, hev.2.1]; cases v.getD (p / 4) false <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    · rw [hp2, hev.2.2.1]; cases v.getD (p / 4) false <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    · rw [hp3, hev.2.2.2]; cases v.getD (p / 4) false <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)

  have h_filter_set_true : ∀ (v : List Bool) (r : ℕ),
      r < v.length → v.getD r false = false →
      ((v.set r true).filter (fun b => b)).length = (v.filter (fun b => b)).length + 1 := by
    intro v
    induction v with
    | nil => intro r hr; simp at hr
    | cons b tl ih =>
        intro r hr hget
        cases r with
        | zero =>
            have hb : b = false := by simpa [List.getD_eq_getElem?_getD] using hget
            subst hb
            simp
        | succ r =>
            have hr' : r < tl.length := Nat.lt_of_succ_lt_succ hr
            have hget' : tl.getD r false = false := by
              simpa [List.getD_eq_getElem?_getD] using hget
            cases b
            · simpa using ih r hr' hget'
            · simp only [List.set_cons_succ, List.filter_cons_of_pos, List.length_cons,
                ih r hr' hget']

  have h_mu_zero : ∀ (D : PlanarDiagram) (x κ : List Bool) (r : ℕ),
      (x.getD r false = true ∨ (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = true) →
      muEdgeCoeff D x κ r = 0 := by
    intro D x κ r hor
    unfold muEdgeCoeff
    by_cases h1 : r < D.length
    · have hcond : (x.getD r false || (κ.getD (4 * r) false != κ.getD (4 * r + 2) false)) = true := by
        rcases hor with hx | hκ
        · rw [hx, Bool.true_or]
        · rw [hκ, Bool.or_true]
      simp only [h1, ↓reduceIte, hcond]
    · simp [h1]

  have h_gens_nf0 : ∀ (N₀ : CheckerboardLink), N₀.numFree = 0 →
      allValidLinkLeeGens N₀ =
        (allValidLeeGens N₀.crossings).map (fun g₀ => (g₀.1, g₀.2, ([] : List Bool))) := by
    intro N₀ hnf
    unfold allValidLinkLeeGens
    rw [hnf]
    change (allValidLeeGens N₀.crossings).flatMap (fun g₀ => [(g₀.1, g₀.2, ([] : List Bool))]) = _
    induction (allValidLeeGens N₀.crossings) with
    | nil => rfl
    | cons hd tl ih => simp [ih]

  have h_mem_linkLeeGens : ∀ (N : CheckerboardLink) (g : LinkLeeGen),
      (allValidLinkLeeGens N).contains g = true ↔
        (g.1, g.2.1) ∈ allValidLeeGens N.crossings ∧ g.2.2 ∈ allBoolLists N.numFree := by
    intro N ⟨v, fp, ff⟩
    rw [List.contains_iff_mem]
    unfold allValidLinkLeeGens
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨v₀, fp₀⟩, hg₀, hmap⟩
      rcases List.mem_map.mp hmap with ⟨ff₀, hff₀, heq⟩
      cases heq
      exact ⟨hg₀, hff₀⟩
    · rintro ⟨hg₀, hff⟩
      exact ⟨(v, fp), hg₀, List.mem_map.mpr ⟨ff, hff, rfl⟩⟩

  
  have h_link_props : ∀ (M : CheckerboardLink), IsValidCheckerboardLink M →
      (1 ≤ M.crossings.length → IsValidCheckerboardLink (stripFreeLink M)) ∧
      ((allValidLinkOris M).Nodup ∧
        ∀ o : List Bool × List Bool, o ∈ allValidLinkOris M ↔ IsValidLinkOri M o) ∧
      (∀ (rootPos : Bool) (σ : List Bool), IsValidLinkOri M (permissibleOri M rootPos σ)) ∧
      (∀ (v κ κF : List Bool),
        isValidLeeGen M.crossings (v, κ) = true →
        isAlternatingColoring M.crossings κ = true →
        IsValidLinkOri M (oriOfAltColoring M κ κF) ∧
        leeStateVec M v (fun p => κ.getD p false) (fun u => κF.getD u false) =
          canonicalCocycle M (oriOfAltColoring M κ κF)) ∧
      (∀ (j : ℤ) (w : LinkLeeGen → ℚ),
        IsLinkLeeChain M j w → IsLinkLeeChain M (j + 1) (linkLeeDiff M w)) ∧
      (∀ ff ∈ allBoolLists M.numFree, ∀ u₀ : LinkLeeGen → ℚ,
        linkLeeDiff M (liftFree ff u₀) =
          liftFree ff (linkLeeDiff (stripFreeLink M) u₀)) ∧
      (∀ ff ∈ allBoolLists M.numFree, ∀ w : LinkLeeGen → ℚ,
        linkLeeDiff (stripFreeLink M) (sliceFree ff w) =
          sliceFree ff (linkLeeDiff M w)) ∧
      (∀ o : List Bool × List Bool, IsValidLinkOri M o →
        IsLinkLeeChain M (linkLeeHomGrading M (oriRes M o)) (canonicalCocycle M o) ∧
        linkLeeDiff M (canonicalCocycle M o) = 0) := by
    intro M hM
    rcases hM with ⟨hM_diag, hM_cclen, _, _, _,
      hCB1, hCB2, hPS_arc, hPS_opp, _, _, _⟩

    have h_cb_add3 : ∀ r < M.crossings.length, ∀ j < 4,
        M.cornerColor.getD (4 * r + (j + 3) % 4) false =
          !M.cornerColor.getD (4 * r + j) false := by
      intro r hr j hj
      have hj3 : (j + 3) % 4 < 4 := by omega
      have h_step := hCB1 r hr ((j + 3) % 4) hj3
      have h_mod : ((j + 3) % 4 + 1) % 4 = j := by omega
      rw [h_mod] at h_step
      have h_not := congrArg not h_step
      simpa using h_not.symm

    have h_cb_add2 : ∀ r < M.crossings.length, ∀ j < 4,
        M.cornerColor.getD (4 * r + (j + 2) % 4) false =
          M.cornerColor.getD (4 * r + j) false := by
      intro r hr j hj
      have hj1 : (j + 1) % 4 < 4 := by omega
      have h1 := hCB1 r hr ((j + 1) % 4) hj1
      have h2 := hCB1 r hr j hj
      have h_mod : ((j + 1) % 4 + 1) % 4 = (j + 2) % 4 := by omega
      rw [h_mod, h2, Bool.not_not] at h1
      exact h1

    have h_cb_arc : ∀ p < 4 * M.crossings.length,
        M.cornerColor.getD (sigmaArcFlat M.crossings p) false =
          !M.cornerColor.getD p false := by
      intro p hp
      have hr : p / 4 < M.crossings.length := by omega
      have hj : p % 4 < 4 := by omega
      have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
      have h1 := hCB2 (p / 4) hr (p % 4) hj
      have h2 := h_cb_add3 (p / 4) hr (p % 4) hj
      rw [hp_eq] at h1 h2
      exact h1.trans h2

    have h_cb_res : ∀ (v : List Bool) (p : ℕ), p < 4 * M.crossings.length →
        M.cornerColor.getD (sigmaResFlat v p) false = !M.cornerColor.getD p false := by
      intro v p hp
      have hr : p / 4 < M.crossings.length := by omega
      have hev := h_sigmaRes_eval v (p / 4)
      have h01 := hCB1 (p / 4) hr 0 (by omega)
      have h12 := hCB1 (p / 4) hr 1 (by omega)
      have h23 := hCB1 (p / 4) hr 2 (by omega)
      have h30 := hCB1 (p / 4) hr 3 (by omega)
      have h03 := h_cb_add3 (p / 4) hr 0 (by omega)
      have h10 := h_cb_add3 (p / 4) hr 1 (by omega)
      have h21 := h_cb_add3 (p / 4) hr 2 (by omega)
      have h32 := h_cb_add3 (p / 4) hr 3 (by omega)
      simp only [Nat.add_zero] at h01 h30 h03 h10
      have hj : p = 4 * (p / 4) ∨ p = 4 * (p / 4) + 1 ∨
                p = 4 * (p / 4) + 2 ∨ p = 4 * (p / 4) + 3 := by omega
      rcases hj with hp0 | hp1 | hp2 | hp3
      · rw [hp0, hev.1]; cases v.getD (p / 4) false
        · exact h01
        · exact h03
      · rw [hp1, hev.2.1]; cases v.getD (p / 4) false
        · simpa [Nat.add_zero] using h10
        · exact h12
      · rw [hp2, hev.2.2.1]; cases v.getD (p / 4) false
        · exact h23
        · exact h21
      · rw [hp3, hev.2.2.2]; cases v.getD (p / 4) false
        · exact h32
        · simpa [Nat.add_zero] using h30

    have h_portRightCol_eq : ∀ (o : List Bool × List Bool) (p : ℕ),
        p < 4 * M.crossings.length →
        portRightCol M o p = (o.1.getD p false == M.cornerColor.getD p false) := by
      intro o p hp
      have hr : p / 4 < M.crossings.length := by omega
      have hj : p % 4 < 4 := by omega
      have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
      unfold portRightCol
      rw [h_cb_add3 (p / 4) hr (p % 4) hj, hp_eq]
      cases o.1.getD p false <;> cases M.cornerColor.getD p false <;> rfl

    have h_strip_valid : 1 ≤ M.crossings.length → IsValidCheckerboardLink (stripFreeLink M) := by
      intro hn
      have h_wf : IsWellFormedDiagram M.crossings ∧
          ∀ p < 4 * M.crossings.length,
            refPortIn M.crossings (sigmaArcFlat M.crossings p) = !refPortIn M.crossings p := by
        rcases hM_diag with ⟨hn0, _⟩ | hwf
        · omega
        · exact hwf
      refine ⟨Or.inr h_wf, hM_cclen, rfl, List.length_replicate .., rfl,
        hCB1, hCB2, ?_, ?_, ?_, ?_, ?_⟩
      · intro p _
        dsimp only [stripFreeLink]
        simp only [h_getD_replicate]
      · intro r _ j _
        dsimp only [stripFreeLink]
        simp only [h_getD_replicate]
      · intro α hα
        dsimp only [stripFreeLink] at hα ⊢
        exact Nat.le_zero.mpr (List.eq_of_mem_replicate hα)
      · intro α hα
        cases hα
      · intro α hα
        dsimp only [stripFreeLink] at hα ⊢
        simp only [List.append_nil]
        rw [Nat.le_zero.mp hα]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩

    have h_oris_spec : (allValidLinkOris M).Nodup ∧
        ∀ o : List Bool × List Bool, o ∈ allValidLinkOris M ↔ IsValidLinkOri M o := by
      have h_bool_iff : ∀ o : List Bool × List Bool,
          isValidLinkOriBool M o = true ↔ IsValidLinkOri M o := by
        intro o
        dsimp only [isValidLinkOriBool]
        unfold IsValidLinkOri
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
        exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
               fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      refine ⟨List.Nodup.filter _
        (List.Nodup.product (h_allBoolLists_nodup _) (h_allBoolLists_nodup _)), ?_⟩
      intro ⟨o1, o2⟩
      dsimp only [allValidLinkOris]
      rw [List.mem_filter, List.mem_product, h_allBoolLists_mem, h_allBoolLists_mem, h_bool_iff]
      exact ⟨fun h => h.2, fun ho => ⟨⟨ho.1, ho.2.1⟩, ho⟩⟩

    have h_perm_valid : ∀ (rootPos : Bool) (σ : List Bool),
        IsValidLinkOri M (permissibleOri M rootPos σ) := by
      intro rootPos σ
      let signs := rootPos :: σ
      refine ⟨by simp [permissibleOri], by simp [permissibleOri], ?_, ?_⟩
      · intro p hp
        have hn : 1 ≤ M.crossings.length := by omega
        have h_wf : ∀ q < 4 * M.crossings.length,
            refPortIn M.crossings (sigmaArcFlat M.crossings q) = !refPortIn M.crossings q := by
          rcases hM_diag with ⟨hn0, _⟩ | ⟨_, href⟩
          · omega
          · exact href
        have hq : sigmaArcFlat M.crossings p < 4 * M.crossings.length :=
          h_sigmaArc_lt M.crossings p hp
        simp only [permissibleOri]
        rw [h_getD_map_range _ _ _ false hq, h_getD_map_range _ _ _ false hp,
          h_wf p hp, hPS_arc p hp]
        cases refPortIn M.crossings p <;> cases signs.getD (M.portSurfComp.getD p 0) false <;> rfl
      · intro r hr j hj
        have hp1 : 4 * r + (j + 2) % 4 < 4 * M.crossings.length := by omega
        have hp2 : 4 * r + j < 4 * M.crossings.length := by omega
        have h_ref_opp : refPortIn M.crossings (4 * r + (j + 2) % 4) =
            !refPortIn M.crossings (4 * r + j) := by
          unfold refPortIn
          have hd1 : (4 * r + (j + 2) % 4) / 4 = r := by omega
          have hm1 : (4 * r + (j + 2) % 4) % 4 = (j + 2) % 4 := by omega
          have hd2 : (4 * r + j) / 4 = r := by omega
          have hm2 : (4 * r + j) % 4 = j := by omega
          dsimp only
          rw [hd1, hm1, hd2, hm2]
          have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj4 with rfl | rfl | rfl | rfl
          · rfl
          · cases (if h : r < M.crossings.length then crossingIsPos (M.crossings[r]'h) else true) <;> rfl
          · rfl
          · rfl
        simp only [permissibleOri]
        rw [h_getD_map_range _ _ _ false hp1, h_getD_map_range _ _ _ false hp2,
          h_ref_opp, hPS_opp r hr j hj]
        cases refPortIn M.crossings (4 * r + j) <;>
          cases signs.getD (M.portSurfComp.getD (4 * r + j) 0) false <;> rfl

    have h_alt_ori : ∀ (v κ κF : List Bool),
        isValidLeeGen M.crossings (v, κ) = true →
        isAlternatingColoring M.crossings κ = true →
        IsValidLinkOri M (oriOfAltColoring M κ κF) ∧
        leeStateVec M v (fun p => κ.getD p false) (fun u => κF.getD u false) =
          canonicalCocycle M (oriOfAltColoring M κ κF) := by
      intro v κ κF hv hAlt
      have hv_unfold := hv
      unfold isValidLeeGen at hv_unfold
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv_unfold
      rcases hv_unfold with ⟨⟨hv_len, _⟩, hκ_inv⟩
      have hAlt_unfold := hAlt
      unfold isAlternatingColoring at hAlt_unfold
      simp only [List.all_eq_true, List.mem_range, bne_iff_ne] at hAlt_unfold
      have hκ_opp02 : ∀ r < M.crossings.length,
          κ.getD (4 * r + 2) false = !κ.getD (4 * r) false := by
        intro r hr
        have hne := hAlt_unfold r hr
        cases h0 : κ.getD (4 * r) false <;> cases h2 : κ.getD (4 * r + 2) false
        · exact False.elim (hne (h0.trans h2.symm))
        · rfl
        · rfl
        · exact False.elim (hne (h0.trans h2.symm))
      have hκ_opp13 : ∀ r < M.crossings.length,
          κ.getD (4 * r + 3) false = !κ.getD (4 * r + 1) false := by
        intro r hr
        have hev := h_sigmaRes_eval v r
        have h0 := (hκ_inv (4 * r) (by omega)).2
        have h1 := (hκ_inv (4 * r + 1) (by omega)).2
        have h2 := (hκ_inv (4 * r + 2) (by omega)).2
        have hopp := hκ_opp02 r hr
        rw [hev.1] at h0
        rw [hev.2.1] at h1
        rw [hev.2.2.1] at h2
        cases hvr : v.getD r false
        · simp only [hvr, Bool.false_eq_true, ↓reduceIte] at h0 h2
          rw [h2, hopp, ← h0]
        · simp only [hvr, ↓reduceIte] at h0 h1
          rw [h0, ← h1, hopp, Bool.not_not]
      let o := oriOfAltColoring M κ κF
      have ho_valid : IsValidLinkOri M o := by
        refine ⟨by simp [o, oriOfAltColoring], by simp [o, oriOfAltColoring], ?_, ?_⟩
        · intro p hp
          have hq : sigmaArcFlat M.crossings p < 4 * M.crossings.length :=
            h_sigmaArc_lt M.crossings p hp
          dsimp only [o, oriOfAltColoring]
          rw [h_getD_map_range _ _ _ false hq, h_getD_map_range _ _ _ false hp,
            (hκ_inv p hp).1, h_cb_arc p hp]
          cases κ.getD p false <;> cases M.cornerColor.getD p false <;> rfl
        · intro r hr j hj
          have hp1 : 4 * r + (j + 2) % 4 < 4 * M.crossings.length := by omega
          have hp2 : 4 * r + j < 4 * M.crossings.length := by omega
          have hκ_j : κ.getD (4 * r + (j + 2) % 4) false = !κ.getD (4 * r + j) false := by
            have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
            rcases hj4 with rfl | rfl | rfl | rfl
            · exact hκ_opp02 r hr
            · exact hκ_opp13 r hr
            · simpa [Bool.not_not] using congrArg not (hκ_opp02 r hr).symm
            · simpa [Bool.not_not] using congrArg not (hκ_opp13 r hr).symm
          dsimp only [o, oriOfAltColoring]
          rw [h_getD_map_range _ _ _ false hp1, h_getD_map_range _ _ _ false hp2,
            hκ_j, h_cb_add2 r hr j hj]
          cases κ.getD (4 * r + j) false <;> cases M.cornerColor.getD (4 * r + j) false <;> rfl
      have horiRes_eq : oriRes M o = v := by
        apply h_list_eq_of_getD
        · simp [oriRes, hv_len]
        · intro r hr
          simp only [oriRes, List.length_map, List.length_range] at hr
          unfold oriRes
          rw [h_getD_map_range _ _ _ false hr]
          dsimp only [o, oriOfAltColoring]
          rw [h_getD_map_range _ _ _ false (by omega : 4 * r < 4 * M.crossings.length),
              h_getD_map_range _ _ _ false (by omega : 4 * r + 1 < 4 * M.crossings.length)]
          have hcb1 := hCB1 r hr 0 (by omega)
          simp only [Nat.add_zero] at hcb1
          have hev := h_sigmaRes_eval v r
          have hres0 := (hκ_inv (4 * r) (by omega)).2
          have hres1 := (hκ_inv (4 * r + 1) (by omega)).2
          have hopp := hκ_opp02 r hr
          rw [hev.1] at hres0
          rw [hev.2.1] at hres1
          cases hvr : v.getD r false
          · simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hres0
            rw [hres0, hcb1]
            cases κ.getD (4 * r) false <;> cases M.cornerColor.getD (4 * r) false <;> rfl
          · simp only [hvr, ↓reduceIte] at hres1
            rw [← hres1, hopp, hcb1]
            cases κ.getD (4 * r) false <;> cases M.cornerColor.getD (4 * r) false <;> rfl
      refine ⟨ho_valid, ?_⟩
      funext g
      unfold leeStateVec canonicalCocycle
      rw [horiRes_eq]
      split_ifs with hg
      · dsimp only
        congr 1
        · congr 1
          apply List.map_congr_left
          intro p hp_rep
          have hp_lt : p < 4 * M.crossings.length :=
            List.mem_range.mp (List.mem_filter.mp hp_rep).1
          have hprc : portRightCol M o p = κ.getD p false := by
            rw [h_portRightCol_eq o p hp_lt]
            dsimp only [o, oriOfAltColoring]
            rw [h_getD_map_range _ _ _ false hp_lt]
            cases κ.getD p false <;> cases M.cornerColor.getD p false <;> rfl
          rw [hprc]
        · congr 1
          apply List.map_congr_left
          intro u hu_mem
          have hu_lt : u < M.numFree := List.mem_range.mp hu_mem
          have hfrc : freeRightCol M o u = κF.getD u false := by
            unfold freeRightCol
            dsimp only [o, oriOfAltColoring]
            rw [h_getD_map_range _ _ _ false hu_lt]
            cases κF.getD u false <;> cases M.freeRightColor.getD u false <;> rfl
          rw [hfrc]
      · rfl

    have h_diff_deg : ∀ (j : ℤ) (w : LinkLeeGen → ℚ),
        IsLinkLeeChain M j w → IsLinkLeeChain M (j + 1) (linkLeeDiff M w) := by
      intro j w hw g' hne
      unfold linkLeeDiff at hne
      split_ifs at hne with hg'_cont
      · have hex : ∃ g ∈ allValidLinkLeeGens M,
            w g * (linkLeeDiffCoeffInt M g g' : ℚ) ≠ 0 := by
          by_contra hall
          exact hne (h_list_sum_zero_of_all_zero _ _
            (fun g hg => Decidable.byContradiction (fun h => hall ⟨g, hg, h⟩)))
        rcases hex with ⟨g, _, hprod_ne⟩
        have hwg_ne : w g ≠ 0 := fun h0 => hprod_ne (by simp [h0])
        have hcoeff_ne : linkLeeDiffCoeffInt M g g' ≠ 0 := fun h0 => hprod_ne (by simp [h0])
        have hgr_g : linkLeeHomGrading M g.1 = j := (hw g hwg_ne).2
        unfold linkLeeDiffCoeffInt at hcoeff_ne
        split_ifs at hcoeff_ne with hff_eq
        · unfold leeDiffCoeffInt at hcoeff_ne
          split_ifs at hcoeff_ne with hg_val
          · have hv_len : g.1.length = M.crossings.length := by
              unfold isValidLeeGen at hg_val
              simp only [Bool.and_eq_true, beq_iff_eq] at hg_val
              exact hg_val.1.1
            have hex_r : ∃ r ∈ List.range M.crossings.length,
                leeEdgeCoeffInt M.crossings (g.1, g.2.1) (g'.1, g'.2.1) r ≠ 0 := by
              by_contra hall_r
              exact hcoeff_ne (h_int_list_sum_zero _ _
                (fun r hr => Decidable.byContradiction (fun h => hall_r ⟨r, hr, h⟩)))
            rcases hex_r with ⟨r, hr_mem, hedge_ne⟩
            have hr : r < g.1.length := hv_len ▸ List.mem_range.mp hr_mem
            have h_edge_step : g'.1 = g.1.set r true ∧ g.1.getD r false = false := by
              unfold leeEdgeCoeffInt at hedge_ne
              dsimp only at hedge_ne
              cases hvr : g.1.getD r false
              · simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hedge_ne
                refine ⟨?_, rfl⟩
                by_contra hne1
                have hbeq_f : ∀ fout : List Bool,
                    ((g'.1, g'.2.1) == (g.1.set r true, fout)) = false :=
                  fun fout => beq_false_of_ne (fun h => hne1 (Prod.mk.inj h).1)
                simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte, add_zero] at hedge_ne
                split_ifs at hedge_ne <;> exact hedge_ne rfl
              · simp only [hvr, ↓reduceIte] at hedge_ne
                exact False.elim (hedge_ne rfl)
            refine ⟨hg'_cont, ?_⟩
            unfold linkLeeHomGrading leeHomGrading at hgr_g ⊢
            rw [h_edge_step.1, h_filter_set_true g.1 r hr h_edge_step.2]
            omega
          · exact False.elim (hcoeff_ne rfl)
        · exact False.elim (hcoeff_ne rfl)
      · exact False.elim (hne rfl)

    let M₀ := stripFreeLink M
    have h_diff_lift : ∀ ff ∈ allBoolLists M.numFree, ∀ u₀ : LinkLeeGen → ℚ,
        linkLeeDiff M (liftFree ff u₀) = liftFree ff (linkLeeDiff M₀ u₀) := by
      intro ff hff u₀
      funext ⟨v', fp', ff'⟩
      by_cases hff_eq : ff' = ff
      · subst ff'
        dsimp only [liftFree]
        simp only [beq_self_eq_true, ↓reduceIte]
        have h_cont_eq : (allValidLinkLeeGens M).contains (v', fp', ff) =
            (allValidLinkLeeGens M₀).contains (v', fp', []) := by
          apply Bool.eq_iff_iff.mpr
          rw [h_mem_linkLeeGens M, h_mem_linkLeeGens M₀]
          have hnil : ([] : List Bool) ∈ allBoolLists 0 := by decide
          exact ⟨fun h => ⟨h.1, hnil⟩, fun h => ⟨h.1, hff⟩⟩
        unfold linkLeeDiff
        rw [h_cont_eq]
        split_ifs with hcont
        · rw [h_gens_nf0 M₀ rfl, List.map_map]
          unfold allValidLinkLeeGens
          rw [h_sum_flatMap]
          apply congrArg List.sum
          apply List.map_congr_left
          intro ⟨v, fp⟩ _
          rw [List.map_map]
          simp only [Function.comp_def]
          have h_single := h_list_sum_eq_single (allBoolLists M.numFree) ff
            (fun ff₁ => liftFree ff u₀ (v, fp, ff₁) *
              (linkLeeDiffCoeffInt M (v, fp, ff₁) (v', fp', ff) : ℚ))
            (h_allBoolLists_nodup M.numFree) hff
            (fun ff₁ _ hne => by simp [liftFree, hne])
          rw [h_single]
          simp [liftFree, linkLeeDiffCoeffInt, M₀, stripFreeLink]
        · rfl
      · have hbeq_f : (ff' == ff) = false := beq_false_of_ne hff_eq
        dsimp only [liftFree]
        simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte]
        unfold linkLeeDiff
        split_ifs with hcont
        · apply h_list_sum_zero_of_all_zero
          intro ⟨v, fp, ff₁⟩ _
          by_cases h1 : ff₁ = ff
          · subst ff₁
            have hne' : (ff == ff') = false := beq_false_of_ne (Ne.symm hff_eq)
            simp [linkLeeDiffCoeffInt, hne']
          · simp [h1]
        · rfl

    have h_diff_slice : ∀ ff ∈ allBoolLists M.numFree, ∀ w : LinkLeeGen → ℚ,
        linkLeeDiff M₀ (sliceFree ff w) = sliceFree ff (linkLeeDiff M w) := by
      intro ff hff w
      funext ⟨v', fp', ff₀'⟩
      by_cases hnil : ff₀' = []
      · subst ff₀'
        dsimp only [sliceFree]
        simp only [beq_self_eq_true, ↓reduceIte]
        have h_cont_eq : (allValidLinkLeeGens M₀).contains (v', fp', []) =
            (allValidLinkLeeGens M).contains (v', fp', ff) := by
          apply Bool.eq_iff_iff.mpr
          rw [h_mem_linkLeeGens M₀, h_mem_linkLeeGens M]
          have hnil_mem : ([] : List Bool) ∈ allBoolLists 0 := by decide
          exact ⟨fun h => ⟨h.1, hff⟩, fun h => ⟨h.1, hnil_mem⟩⟩
        unfold linkLeeDiff
        rw [h_cont_eq]
        split_ifs with hcont
        · rw [h_gens_nf0 M₀ rfl, List.map_map]
          unfold allValidLinkLeeGens
          rw [h_sum_flatMap]
          apply congrArg List.sum
          apply List.map_congr_left
          intro ⟨v, fp⟩ _
          rw [List.map_map]
          simp only [Function.comp_def]
          have h_single := h_list_sum_eq_single (allBoolLists M.numFree) ff
            (fun ff₁ => w (v, fp, ff₁) * (linkLeeDiffCoeffInt M (v, fp, ff₁) (v', fp', ff) : ℚ))
            (h_allBoolLists_nodup M.numFree) hff
            (fun ff₁ _ hne => by simp [linkLeeDiffCoeffInt, hne])
          rw [h_single]
          simp [linkLeeDiffCoeffInt, M₀, stripFreeLink]
        · rfl
      · have hbeq_f : (ff₀' == []) = false := beq_false_of_ne hnil
        dsimp only [sliceFree]
        simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte]
        unfold linkLeeDiff
        have hcont_f : (allValidLinkLeeGens M₀).contains (v', fp', ff₀') = false := by
          apply Bool.eq_false_iff.mpr
          intro hcont
          have hmem := (h_mem_linkLeeGens M₀ (v', fp', ff₀')).mp hcont
          have hlen := (h_allBoolLists_mem 0 ff₀').mp hmem.2
          exact hnil (List.eq_nil_of_length_eq_zero hlen)
        rw [hcont_f]
        rfl

    have h_cocycle_closed : ∀ o : List Bool × List Bool, IsValidLinkOri M o →
        IsLinkLeeChain M (linkLeeHomGrading M (oriRes M o)) (canonicalCocycle M o) ∧
        linkLeeDiff M (canonicalCocycle M o) = 0 := by
      intro o ho
      have h_ch : IsLinkLeeChain M (linkLeeHomGrading M (oriRes M o)) (canonicalCocycle M o) := by
        intro g hne
        unfold canonicalCocycle at hne
        split_ifs at hne with hg
        · simp only [Bool.and_eq_true, beq_iff_eq] at hg
          exact ⟨hg.1, hg.2 ▸ rfl⟩
        · exact False.elim (hne rfl)
      refine ⟨h_ch, ?_⟩
      by_cases hn0 : M.crossings.length = 0
      · funext g'
        simp only [linkLeeDiff, Pi.zero_apply]
        split_ifs
        · apply h_list_sum_zero_of_all_zero
          intro g _
          have h_coeff0 : linkLeeDiffCoeffInt M g g' = 0 := by
            unfold linkLeeDiffCoeffInt leeDiffCoeffInt
            rw [hn0]
            simp
          simp [h_coeff0]
        · rfl
      · have hn : 1 ≤ M.crossings.length := Nat.one_le_iff_ne_zero.mpr hn0
        have hM₀_val : IsValidCheckerboardLink M₀ := h_strip_valid hn
        obtain ⟨_, _, _, _, h_psi_diff⟩ := psi_basis_hadamard_and_diff M₀ hM₀_val rfl hn
        let v_o := oriRes M o
        let κ_o := (List.range (4 * M.crossings.length)).map (portRightCol M o)
        rcases ho with ⟨_, _, ho_arc, ho_opp⟩
        have hv_o_val : isValidLeeGen M.crossings (v_o, κ_o) = true := by
          unfold isValidLeeGen
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
          refine ⟨⟨by simp [v_o, oriRes], by simp [κ_o]⟩, ?_⟩
          intro p hp
          constructor
          · have hq : sigmaArcFlat M.crossings p < 4 * M.crossings.length :=
              h_sigmaArc_lt M.crossings p hp
            simp only [κ_o]
            rw [h_getD_map_range _ _ _ false hq, h_getD_map_range _ _ _ false hp,
              h_portRightCol_eq o _ hq, h_portRightCol_eq o p hp,
              ho_arc p hp, h_cb_arc p hp]
            cases o.1.getD p false <;> cases M.cornerColor.getD p false <;> rfl
          · have hq : sigmaResFlat v_o p < 4 * M.crossings.length :=
              h_sigmaRes_lt v_o M.crossings.length p hp
            simp only [κ_o]
            rw [h_getD_map_range _ _ _ false hq, h_getD_map_range _ _ _ false hp,
              h_portRightCol_eq o _ hq, h_portRightCol_eq o p hp, h_cb_res v_o p hp]
            have hr : p / 4 < M.crossings.length := by omega
            have hvr_eq : v_o.getD (p / 4) false =
                (o.1.getD (4 * (p / 4)) false == o.1.getD (4 * (p / 4) + 1) false) := by
              simp only [v_o, oriRes]
              exact h_getD_map_range _ _ _ false hr
            have hopp0 := ho_opp (p / 4) hr 0 (by omega)
            have hopp1 := ho_opp (p / 4) hr 1 (by omega)
            simp only [Nat.add_zero] at hopp0
            have ho_res : o.1.getD (sigmaResFlat v_o p) false = !o.1.getD p false := by
              have hev := h_sigmaRes_eval v_o (p / 4)
              have hj : p = 4 * (p / 4) ∨ p = 4 * (p / 4) + 1 ∨
                        p = 4 * (p / 4) + 2 ∨ p = 4 * (p / 4) + 3 := by omega
              rcases hj with hp0 | hp1 | hp2 | hp3
              · rw [hp0, hev.1, hvr_eq]
                cases h0 : o.1.getD (4 * (p / 4)) false <;>
                  cases h1 : o.1.getD (4 * (p / 4) + 1) false
                · simp only [Bool.false_beq, Bool.not_false, ↓reduceIte]; rw [hopp1, h1]; rfl
                · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h1]; rfl
                · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]; rw [h1]; rfl
                · simp only [Bool.true_beq, ↓reduceIte]; rw [hopp1, h1]
              · rw [hp1, hev.2.1, hvr_eq]
                cases h0 : o.1.getD (4 * (p / 4)) false <;>
                  cases h1 : o.1.getD (4 * (p / 4) + 1) false
                · simp only [Bool.false_beq, Bool.not_false, ↓reduceIte]; rw [hopp0, h0]; rfl
                · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  simpa [Nat.add_zero] using h0
                · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                  simpa [Nat.add_zero] using h0
                · simp only [Bool.true_beq, ↓reduceIte]; rw [hopp0, h0]
              · rw [hp2, hev.2.2.1, hvr_eq, hopp0, Bool.not_not]
                cases h0 : o.1.getD (4 * (p / 4)) false <;>
                  cases h1 : o.1.getD (4 * (p / 4) + 1) false
                · simp only [Bool.false_beq, Bool.not_false, ↓reduceIte]; exact h1
                · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [hopp1, h1]; rfl
                · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                  rw [hopp1, h1]; rfl
                · simp only [Bool.true_beq, ↓reduceIte]; exact h1
              · rw [hp3, hev.2.2.2, hvr_eq, hopp1, Bool.not_not]
                cases h0 : o.1.getD (4 * (p / 4)) false <;>
                  cases h1 : o.1.getD (4 * (p / 4) + 1) false
                · simp only [Bool.false_beq, Bool.not_false, ↓reduceIte]
                  simpa [Nat.add_zero] using h0
                · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [hopp0, h0]; rfl
                · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                  rw [hopp0, h0]; rfl
                · simp only [Bool.true_beq, ↓reduceIte]
                  simpa [Nat.add_zero] using h0
            rw [ho_res]
            cases o.1.getD p false <;> cases M.cornerColor.getD p false <;> rfl
        have hκ_o_alt : isAlternatingColoring M.crossings κ_o = true := by
          unfold isAlternatingColoring
          simp only [List.all_eq_true, List.mem_range]
          intro r hr
          simp only [κ_o]
          rw [h_getD_map_range _ _ _ false (by omega : 4 * r < 4 * M.crossings.length),
              h_getD_map_range _ _ _ false (by omega : 4 * r + 2 < 4 * M.crossings.length),
              h_portRightCol_eq o (4 * r) (by omega),
              h_portRightCol_eq o (4 * r + 2) (by omega)]
          have hopp0 := ho_opp r hr 0 (by omega)
          have hcb0 := h_cb_add2 r hr 0 (by omega)
          simp only [Nat.add_zero] at hopp0 hcb0
          rw [hopp0, hcb0]
          cases o.1.getD (4 * r) false <;> cases M.cornerColor.getD (4 * r) false <;> rfl
        have h_psi0 : linkLeeDiff M₀ (psiBasis M₀ v_o κ_o) = 0 := by
          have hd := (h_psi_diff v_o κ_o hv_o_val).1
          rw [hd]
          apply h_vec_sum_zero_of_all_zero
          intro r hr_mem
          have hbne : (κ_o.getD (4 * r) false != κ_o.getD (4 * r + 2) false) = true := by
            unfold isAlternatingColoring at hκ_o_alt
            rw [List.all_eq_true] at hκ_o_alt
            exact hκ_o_alt r hr_mem
          rw [h_mu_zero M₀.crossings v_o κ_o r (Or.inr hbne), zero_smul]
        let fProd : List Bool → ℚ := fun ff =>
          ((List.range M.numFree).map (fun u =>
            if (!freeRightCol M o u) && ff.getD u false then (-1 : ℚ) else 1)).prod
        have h_decomp : canonicalCocycle M o =
            ((allBoolLists M.numFree).map (fun ff =>
              fProd ff • liftFree ff (psiBasis M₀ v_o κ_o))).sum := by
          funext ⟨v, fp, ff⟩
          rw [h_vec_sum_apply]
          by_cases hff : ff ∈ allBoolLists M.numFree
          · have h_single := h_list_sum_eq_single (allBoolLists M.numFree) ff
              (fun ff₁ => (fProd ff₁ • liftFree ff₁ (psiBasis M₀ v_o κ_o)) (v, fp, ff))
              (h_allBoolLists_nodup M.numFree) hff
              (fun ff₁ _ hne => by simp [Pi.smul_apply, liftFree, Ne.symm hne])
            rw [h_single]
            simp only [Pi.smul_apply, smul_eq_mul, liftFree, beq_self_eq_true, ↓reduceIte]
            have h_cont_eq : (allValidLinkLeeGens M).contains (v, fp, ff) =
                (allValidLinkLeeGens M₀).contains (v, fp, []) := by
              apply Bool.eq_iff_iff.mpr
              rw [h_mem_linkLeeGens M, h_mem_linkLeeGens M₀]
              have hnil_mem : ([] : List Bool) ∈ allBoolLists 0 := by decide
              exact ⟨fun h => ⟨h.1, hnil_mem⟩, fun h => ⟨h.1, hff⟩⟩
            unfold canonicalCocycle psiBasis
            rw [h_cont_eq]
            change (if ((allValidLinkLeeGens M₀).contains (v, fp, []) && (v == v_o)) = true then
                ((circleRepsFlat M.crossings v).map (fun p =>
                  if (!portRightCol M o p) && fp.getD p false then (-1 : ℚ) else 1)).prod * fProd ff
              else 0) =
              fProd ff * (if ((allValidLinkLeeGens M₀).contains (v, fp, []) && (v == v_o)) = true then
                ((circleRepsFlat M.crossings v_o).map (fun p =>
                  if (!κ_o.getD p false) && fp.getD p false then (-1 : ℚ) else 1)).prod
              else 0)
            split_ifs with hg
            · simp only [Bool.and_eq_true, beq_iff_eq] at hg
              rcases hg with ⟨_, rfl⟩
              rw [mul_comm]
              congr 1
              congr 1
              apply List.map_congr_left
              intro p hp_rep
              have hp_lt : p < 4 * M.crossings.length :=
                List.mem_range.mp (List.mem_filter.mp hp_rep).1
              simp only [κ_o, h_getD_map_range _ _ _ false hp_lt]
            · ring
          · have h_rhs0 : ((allBoolLists M.numFree).map (fun ff₁ =>
                (fProd ff₁ • liftFree ff₁ (psiBasis M₀ v_o κ_o)) (v, fp, ff))).sum = 0 := by
              apply h_list_sum_zero_of_all_zero
              intro ff₁ hff₁
              have hne : ff ≠ ff₁ := fun heq => hff (heq ▸ hff₁)
              simp [Pi.smul_apply, liftFree, hne]
            rw [h_rhs0]
            have hcont_f : (allValidLinkLeeGens M).contains (v, fp, ff) = false := by
              apply Bool.eq_false_iff.mpr
              intro hcont
              exact hff ((h_mem_linkLeeGens M (v, fp, ff)).mp hcont).2
            unfold canonicalCocycle
            rw [hcont_f]
            rfl
        rw [h_decomp, h_diff_list_sum]
        apply h_vec_sum_zero_of_all_zero
        intro ff hff
        rw [h_diff_smul, h_diff_lift ff hff, h_psi0]
        have h_lift0 : liftFree ff 0 = 0 := by funext g; simp [liftFree]
        rw [h_lift0, smul_zero]

    exact ⟨h_strip_valid, h_oris_spec, h_perm_valid, h_alt_ori, h_diff_deg,
      h_diff_lift, h_diff_slice, h_cocycle_closed⟩

  obtain ⟨_, hL_oris, hL_perm, _, _, _, _, hL_cocycle⟩ := h_link_props L hL
  obtain ⟨hL'_strip, hL'_oris, hL'_perm, hL'_alt_ori, hL'_diff_deg,
    hL'_diff_lift, hL'_diff_slice, _⟩ := h_link_props L' hL'

  obtain ⟨hL_pos, hL_orth, hL_harm⟩ := canonical_cocycle_inner_orthogonality L hL
  obtain ⟨hL'_pos, hL'_orth, hL'_harm⟩ := canonical_cocycle_inner_orthogonality L' hL'

  have h_proj_zero : ∀ (N : CheckerboardLink) (o : List Bool × List Bool),
      canonicalProj N o 0 = 0 := by
    intro N o
    dsimp only [canonicalProj]
    rw [h_inner_zero_right, zero_div]

  have h_proj_add : ∀ (N : CheckerboardLink) (o : List Bool × List Bool)
      (z₁ z₂ : LinkLeeGen → ℚ),
      canonicalProj N o (z₁ + z₂) = canonicalProj N o z₁ + canonicalProj N o z₂ := by
    intro N o z₁ z₂
    dsimp only [canonicalProj]
    rw [h_inner_add_right, add_div]

  have h_proj_smul : ∀ (N : CheckerboardLink) (o : List Bool × List Bool)
      (c : ℚ) (z : LinkLeeGen → ℚ),
      canonicalProj N o (c • z) = c * canonicalProj N o z := by
    intro N o c z
    dsimp only [canonicalProj]
    rw [h_inner_smul_right, mul_div_assoc]

  have h_proj_list_sum : ∀ {α : Type} (N : CheckerboardLink) (o : List Bool × List Bool)
      (xs : List α) (f : α → LinkLeeGen → ℚ),
      canonicalProj N o (xs.map f).sum = (xs.map (fun x => canonicalProj N o (f x))).sum := by
    intro α N o xs f
    induction xs with
    | nil => exact h_proj_zero N o
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [h_proj_add, ih]

  have h_proj_deg_mismatch : ∀ (N : CheckerboardLink) (i : ℤ) (o : List Bool × List Bool)
      (z : LinkLeeGen → ℚ),
      IsLinkLeeChain N i z → linkLeeHomGrading N (oriRes N o) ≠ i →
      canonicalProj N o z = 0 := by
    intro N i o z hz hne_gr
    dsimp only [canonicalProj]
    suffices h0 : innerLinkLee N (canonicalCocycle N o) z = 0 by rw [h0, zero_div]
    unfold innerLinkLee
    apply h_list_sum_zero_of_all_zero
    intro g _
    by_cases hzg : z g = 0
    · rw [hzg, mul_zero]
    · have hgr : linkLeeHomGrading N g.1 = i := (hz g hzg).2
      have hne_v : (g.1 == oriRes N o) = false :=
        beq_false_of_ne (fun heq => hne_gr (heq ▸ hgr))
      unfold canonicalCocycle
      rw [hne_v, Bool.and_false]
      simp

  rcases hEquiv with ⟨hd'sq, hq_eq, F₀, G₀, K, hF₀_lin, hG₀_lin, hK_lin,
    hF₀_ch, _, _, hF₀_diff, hG₀_diff, hF₀_q, hGF_hom, h_orth_ext⟩

  
  have h_span_L' : ∀ (i : ℤ) (z : LinkLeeGen → ℚ),
      IsLinkLeeChain L' i z → linkLeeDiff L' z = 0 →
      ∃ u : LinkLeeGen → ℚ,
        IsLinkLeeChain L' (i - 1) u ∧
        z = ((allValidLinkOris L').map (fun o₂ =>
          canonicalProj L' o₂ z • canonicalCocycle L' o₂)).sum + linkLeeDiff L' u := by
    let InCanonicalSpan : (LinkLeeGen → ℚ) → Prop := fun y =>
      ∃ α : (List Bool × List Bool) → ℚ,
        y = ((allValidLinkOris L').map (fun o₂ => α o₂ • canonicalCocycle L' o₂)).sum
    have h_cspan_zero : InCanonicalSpan 0 := by
      refine ⟨fun _ => 0, ?_⟩
      symm
      exact h_vec_sum_zero_of_all_zero _ _ (fun _ _ => zero_smul _ _)
    have h_cspan_add : ∀ y₁ y₂, InCanonicalSpan y₁ → InCanonicalSpan y₂ →
        InCanonicalSpan (y₁ + y₂) := by
      rintro y₁ y₂ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
      refine ⟨fun o => α₁ o + α₂ o, ?_⟩
      rw [← List.sum_map_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro o _
      exact (add_smul (α₁ o) (α₂ o) (canonicalCocycle L' o)).symm
    have h_cspan_smul : ∀ (c : ℚ) y, InCanonicalSpan y → InCanonicalSpan (c • y) := by
      rintro c y ⟨α, rfl⟩
      refine ⟨fun o => c * α o, ?_⟩
      rw [← h_vec_sum_smul]
      apply congrArg List.sum
      apply List.map_congr_left
      intro o _
      exact smul_smul c (α o) (canonicalCocycle L' o)
    have h_cspan_list_sum : ∀ {β : Type} (xs : List β) (f : β → LinkLeeGen → ℚ),
        (∀ x ∈ xs, InCanonicalSpan (f x)) → InCanonicalSpan (xs.map f).sum := by
      intro β xs f hxs
      induction xs with
      | nil => exact h_cspan_zero
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact h_cspan_add _ _ (hxs hd (by simp)) (ih (fun x hx => hxs x (by simp [hx])))
    have h_cspan_single : ∀ ω : List Bool × List Bool,
        IsValidLinkOri L' ω → InCanonicalSpan (canonicalCocycle L' ω) := by
      intro ω hω
      refine ⟨fun o₂ => if o₂ = ω then 1 else 0, ?_⟩
      symm
      have h_single := h_vec_sum_eq_single (allValidLinkOris L') ω
        (fun o₂ => (if o₂ = ω then (1 : ℚ) else 0) • canonicalCocycle L' o₂)
        hL'_oris.1 ((hL'_oris.2 ω).mpr hω)
        (fun o₂ _ hne => by simp [hne])
      rw [h_single]
      simp

    suffices h_raw : ∀ (i : ℤ) (z : LinkLeeGen → ℚ),
        IsLinkLeeChain L' i z → linkLeeDiff L' z = 0 →
        ∃ y u : LinkLeeGen → ℚ,
          InCanonicalSpan y ∧ IsLinkLeeChain L' (i - 1) u ∧ z = y + linkLeeDiff L' u by
      intro i z hz_ch hz_ker
      obtain ⟨y, u, ⟨α, rfl⟩, hu_ch, hz_eq⟩ := h_raw i z hz_ch hz_ker
      refine ⟨u, hu_ch, ?_⟩
      rw [hz_eq]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro o₀ ho₀_mem
      have ho₀_val : IsValidLinkOri L' o₀ := (hL'_oris.2 o₀).mp ho₀_mem
      have h_proj_eq : canonicalProj L' o₀
          (((allValidLinkOris L').map (fun o₂ => α o₂ • canonicalCocycle L' o₂)).sum +
            linkLeeDiff L' u) = α o₀ := by
        rw [h_proj_add, h_proj_list_sum]
        have h_harm0 : canonicalProj L' o₀ (linkLeeDiff L' u) = 0 := by
          dsimp only [canonicalProj]
          rw [hL'_harm o₀ u ho₀_val, zero_div]
        rw [h_harm0, add_zero]
        have h_single := h_list_sum_eq_single (allValidLinkOris L') o₀
          (fun o₂ => canonicalProj L' o₀ (α o₂ • canonicalCocycle L' o₂))
          hL'_oris.1 ho₀_mem
          (fun o₂ ho₂_mem hne => by
            rw [h_proj_smul]
            dsimp only [canonicalProj]
            rw [hL'_orth o₀ o₂ ho₀_val ((hL'_oris.2 o₂).mp ho₂_mem) (Ne.symm hne),
                zero_div, mul_zero])
        rw [h_single, h_proj_smul]
        dsimp only [canonicalProj]
        rw [div_self (ne_of_gt (hL'_pos o₀ ho₀_val)), mul_one]
      rw [h_proj_eq]

    let freeChar : ℕ → List Bool → List Bool → ℚ := fun m κF ff =>
      ((List.range m).map (fun u =>
        if (!κF.getD u false) && ff.getD u false then (-1 : ℚ) else 1)).prod
    have h_freeChar_cons : ∀ (k : ℕ) (c b : Bool) (κF t : List Bool),
        freeChar (k + 1) (c :: κF) (b :: t) =
          (if (!c) && b then (-1 : ℚ) else 1) * freeChar k κF t := by
      intro k c b κF t
      dsimp only [freeChar]
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
      rfl
    have h_freeChar_orth : ∀ (m : ℕ) (ff₀ ff₁ : List Bool),
        ff₀.length = m → ff₁.length = m →
        ((allBoolLists m).map (fun κF => freeChar m κF ff₀ * freeChar m κF ff₁)).sum =
          if ff₀ = ff₁ then (2 : ℚ) ^ m else 0 := by
      intro m
      induction m with
      | zero =>
          intro ff₀ ff₁ h0 h1
          rw [List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero h1]
          simp [allBoolLists, freeChar]
      | succ k ih =>
          intro ff₀ ff₁ h0 h1
          cases ff₀ with
          | nil => simp at h0
          | cons b₀ t₀ =>
              cases ff₁ with
              | nil => simp at h1
              | cons b₁ t₁ =>
                  have ht₀ : t₀.length = k := Nat.succ.inj h0
                  have ht₁ : t₁.length = k := Nat.succ.inj h1
                  unfold allBoolLists
                  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
                  simp only [Function.comp_def, h_freeChar_cons]
                  have h_factor_f :
                      ((allBoolLists k).map (fun bs =>
                        ((if (!false) && b₀ then (-1 : ℚ) else 1) * freeChar k bs t₀) *
                        ((if (!false) && b₁ then (-1 : ℚ) else 1) * freeChar k bs t₁))).sum =
                      ((if (!false) && b₀ then (-1 : ℚ) else 1) *
                       (if (!false) && b₁ then (-1 : ℚ) else 1)) *
                      ((allBoolLists k).map (fun bs => freeChar k bs t₀ * freeChar k bs t₁)).sum := by
                    rw [← h_rat_list_sum_mul]
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro bs _
                    ring
                  have h_factor_t :
                      ((allBoolLists k).map (fun bs =>
                        ((if (!true) && b₀ then (-1 : ℚ) else 1) * freeChar k bs t₀) *
                        ((if (!true) && b₁ then (-1 : ℚ) else 1) * freeChar k bs t₁))).sum =
                      ((if (!true) && b₀ then (-1 : ℚ) else 1) *
                       (if (!true) && b₁ then (-1 : ℚ) else 1)) *
                      ((allBoolLists k).map (fun bs => freeChar k bs t₀ * freeChar k bs t₁)).sum := by
                    rw [← h_rat_list_sum_mul]
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro bs _
                    ring
                  rw [h_factor_f, h_factor_t, ← add_mul, ih t₀ t₁ ht₀ ht₁]
                  by_cases hb : b₀ = b₁
                  · subst hb
                    have h_head : (if (!false) && b₀ then (-1 : ℚ) else 1) *
                        (if (!false) && b₀ then (-1 : ℚ) else 1) +
                        (if (!true) && b₀ then (-1 : ℚ) else 1) *
                        (if (!true) && b₀ then (-1 : ℚ) else 1) = 2 := by
                      cases b₀ <;> norm_num
                    rw [h_head]
                    by_cases ht : t₀ = t₁
                    · subst ht
                      simp [pow_succ, mul_comm]
                    · simp [ht]
                  · have h_head : (if (!false) && b₀ then (-1 : ℚ) else 1) *
                        (if (!false) && b₁ then (-1 : ℚ) else 1) +
                        (if (!true) && b₀ then (-1 : ℚ) else 1) *
                        (if (!true) && b₁ then (-1 : ℚ) else 1) = 0 := by
                      cases b₀ <;> cases b₁
                      · exact False.elim (hb rfl)
                      · norm_num
                      · norm_num
                      · exact False.elim (hb rfl)
                    rw [h_head, zero_mul]
                    simp [hb]

    have h_two_pow_ne : ∀ m : ℕ, ((2 : ℚ) ^ m) ≠ 0 := fun m => pow_ne_zero m (by norm_num)

    intro i z hz_ch hz_ker
    by_cases hn'0 : L'.crossings.length = 0
    · have hD'_nil : L'.crossings = [] := List.eq_nil_of_length_eq_zero hn'0
      have h_lee_nil : allValidLeeGens L'.crossings = [([], [])] := by
        rw [hD'_nil]; rfl
      by_cases hi0 : i = 0
      · subst hi0
        let f' := L'.numFree
        let deltaFree : List Bool → LinkLeeGen → ℚ := fun ff₀ =>
          (((2 : ℚ) ^ f')⁻¹) • ((allBoolLists f').map (fun κF =>
            freeChar f' κF ff₀ • leeStateVec L' [] (fun p => ([] : List Bool).getD p false)
              (fun u => κF.getD u false))).sum
        have h_delta_cspan : ∀ ff₀ ∈ allBoolLists f', InCanonicalSpan (deltaFree ff₀) := by
          intro ff₀ _
          apply h_cspan_smul
          apply h_cspan_list_sum
          intro κF _
          apply h_cspan_smul
          have hv_nil : isValidLeeGen L'.crossings ([], []) = true := by rw [hD'_nil]; rfl
          have halt_nil : isAlternatingColoring L'.crossings [] = true := by rw [hD'_nil]; rfl
          obtain ⟨ho_val, hstate_eq⟩ := hL'_alt_ori [] [] κF hv_nil halt_nil
          rw [hstate_eq]
          exact h_cspan_single _ ho_val
        have hz_eq_sum : z = ((allBoolLists f').map (fun ff₀ =>
            z ([], [], ff₀) • deltaFree ff₀)).sum := by
          funext ⟨v, fp, ff⟩
          rw [h_vec_sum_apply]
          cases hcont : (allValidLinkLeeGens L').contains (v, fp, ff) with
          | true =>
              have hmem := (h_mem_linkLeeGens L' (v, fp, ff)).mp hcont
              rw [h_lee_nil, List.mem_singleton] at hmem
              rcases hmem with ⟨hpair, hff_mem⟩
              injection hpair with hv_eq hfp_eq
              subst hv_eq hfp_eq
              have hff_len : ff.length = f' := (h_allBoolLists_mem f' ff).mp hff_mem
              have h_eval : ∀ ff₀ ∈ allBoolLists f',
                  deltaFree ff₀ ([], [], ff) = if ff₀ = ff then 1 else 0 := by
                intro ff₀ hff₀
                have hff₀_len : ff₀.length = f' := (h_allBoolLists_mem f' ff₀).mp hff₀
                dsimp only [deltaFree]
                simp only [Pi.smul_apply, smul_eq_mul]
                rw [h_vec_sum_apply]
                have h_map : (allBoolLists f').map (fun κF =>
                      (freeChar f' κF ff₀ •
                        leeStateVec L' [] (fun p => ([] : List Bool).getD p false)
                          (fun u => κF.getD u false)) ([], [], ff)) =
                    (allBoolLists f').map (fun κF => freeChar f' κF ff₀ * freeChar f' κF ff) := by
                  apply List.map_congr_left
                  intro κF _
                  simp only [Pi.smul_apply, smul_eq_mul, leeStateVec, hcont, beq_self_eq_true,
                    Bool.and_self, ↓reduceIte]
                  have hreps_nil : circleRepsFlat L'.crossings [] = [] := by rw [hD'_nil]; rfl
                  rw [hreps_nil]
                  simp [freeChar, f']
                rw [h_map, h_freeChar_orth f' ff₀ ff hff₀_len hff_len]
                by_cases heq : ff₀ = ff
                · subst heq
                  simp only [↓reduceIte]
                  exact inv_mul_cancel₀ (h_two_pow_ne f')
                · simp [heq]
              have h_single := h_list_sum_eq_single (allBoolLists f') ff
                (fun ff₀ => (z ([], [], ff₀) • deltaFree ff₀) ([], [], ff))
                (h_allBoolLists_nodup f') hff_mem
                (fun ff₀ hff₀ hne => by
                  simp [Pi.smul_apply, smul_eq_mul, h_eval ff₀ hff₀, hne])
              rw [h_single]
              simp only [Pi.smul_apply, smul_eq_mul, h_eval ff hff_mem, ↓reduceIte, mul_one]
          | false =>
              have hzg0 : z (v, fp, ff) = 0 := by
                by_contra hne
                have hc := (hz_ch (v, fp, ff) hne).1
                rw [hcont] at hc
                cases hc
              rw [hzg0]
              symm
              apply h_list_sum_zero_of_all_zero
              intro ff₀ _
              simp only [Pi.smul_apply, smul_eq_mul, deltaFree]
              rw [h_vec_sum_apply]
              have h_in0 : ((allBoolLists f').map (fun κF =>
                  (freeChar f' κF ff₀ •
                    leeStateVec L' [] (fun p => ([] : List Bool).getD p false)
                      (fun u => κF.getD u false)) (v, fp, ff))).sum = 0 := by
                apply h_list_sum_zero_of_all_zero
                intro κF _
                simp only [Pi.smul_apply, smul_eq_mul]
                unfold leeStateVec
                rw [hcont]
                simp
              rw [h_in0, mul_zero, mul_zero]
        refine ⟨z, 0, ?_, h_chain_zero L' _, ?_⟩
        · rw [hz_eq_sum]
          exact h_cspan_list_sum _ _ (fun ff₀ hff₀ => h_cspan_smul _ _ (h_delta_cspan ff₀ hff₀))
        · rw [h_diff_zero, add_zero]
      · have hz0 : z = 0 := by
          funext g
          by_contra hne
          obtain ⟨hcont, hgr⟩ := hz_ch g hne
          have hmem := (h_mem_linkLeeGens L' g).mp hcont
          rw [h_lee_nil, List.mem_singleton] at hmem
          have hg1 : g.1 = [] := (Prod.mk.inj hmem.1).1
          have hgr0 : linkLeeHomGrading L' g.1 = 0 := by
            unfold linkLeeHomGrading leeHomGrading numNegCrossings
            rw [hg1, hD'_nil]
            rfl
          exact hi0 (hgr.symm.trans hgr0)
        refine ⟨0, 0, h_cspan_zero, h_chain_zero L' _, ?_⟩
        rw [hz0, h_diff_zero, add_zero]
    · have hn' : 1 ≤ L'.crossings.length := Nat.one_le_iff_ne_zero.mpr hn'0
      let L'₀ := stripFreeLink L'
      let D' := L'.crossings
      let f' := L'.numFree
      have hL'₀_val : IsValidCheckerboardLink L'₀ := hL'_strip hn'
      obtain ⟨_, h_psi_ch, h_psi_orth, h_hadamard, h_psi_diff⟩ :=
        psi_basis_hadamard_and_diff L'₀ hL'₀_val rfl hn'

      have hd₀_sq : ∀ u₀ : LinkLeeGen → ℚ, linkLeeDiff L'₀ (linkLeeDiff L'₀ u₀) = 0 := by
        intro u₀
        let ff_rep := List.replicate f' false
        have hff_rep : ff_rep ∈ allBoolLists f' :=
          (h_allBoolLists_mem f' ff_rep).mpr (List.length_replicate ..)
        have h_lift_sq : liftFree ff_rep (linkLeeDiff L'₀ (linkLeeDiff L'₀ u₀)) = 0 := by
          rw [← hL'_diff_lift ff_rep hff_rep, ← hL'_diff_lift ff_rep hff_rep]
          exact hd'sq (liftFree ff_rep u₀)
        funext ⟨v, fp, ff₀⟩
        by_cases hnil : ff₀ = []
        · subst hnil
          have h_at := congrFun h_lift_sq (v, fp, ff_rep)
          simpa [liftFree] using h_at
        · unfold linkLeeDiff
          have hcont_f : (allValidLinkLeeGens L'₀).contains (v, fp, ff₀) = false := by
            apply Bool.eq_false_iff.mpr
            intro hcont
            have hmem := (h_mem_linkLeeGens L'₀ (v, fp, ff₀)).mp hcont
            have hlen := (h_allBoolLists_mem 0 ff₀).mp hmem.2
            exact hnil (List.eq_nil_of_length_eq_zero hlen)
          rw [hcont_f]
          rfl

      
      have h_nonalt_contract : ∀ (κ : List Bool) (α : List Bool → ℚ),
          isAlternatingColoring D' κ = false →
          let V_i := (allBoolLists D'.length).filter (fun v =>
            isValidLeeGen D' (v, κ) && (leeHomGrading D' v == i))
          let zκ := (V_i.map (fun v => α v • psiBasis L'₀ v κ)).sum
          linkLeeDiff L'₀ zκ = 0 →
          ∃ bκ : LinkLeeGen → ℚ, IsLinkLeeChain L'₀ (i - 1) bκ ∧ zκ = linkLeeDiff L'₀ bκ := by
        intro κ α h_nonalt V_i zκ hzκ_ker
        have h_nonalt' := h_nonalt
        unfold isAlternatingColoring at h_nonalt'
        rcases List.all_eq_false.mp h_nonalt' with ⟨r₀, hr₀_mem, hnot_bne⟩
        have hr₀ : r₀ < D'.length := List.mem_range.mp hr₀_mem
        have hκ_mono : κ.getD (4 * r₀) false = κ.getD (4 * r₀ + 2) false := by
          by_contra hne
          exact hnot_bne (bne_iff_ne.mpr hne)
        have h_mu_ne : ∀ x : List Bool, x.getD r₀ false = false →
            muEdgeCoeff D' x κ r₀ ≠ 0 := by
          intro x hx_f
          unfold muEdgeCoeff
          have hbne_f : (κ.getD (4 * r₀) false != κ.getD (4 * r₀ + 2) false) = false :=
            bne_eq_false_iff_eq.mpr hκ_mono
          have hsgn_ne : (koszulSignInt x r₀ : ℚ) ≠ 0 := by
            unfold koszulSignInt
            dsimp only
            split_ifs <;> norm_num
          simp only [hr₀, ↓reduceIte, hx_f, hbne_f, Bool.or_self, Bool.false_eq_true]
          split_ifs
          · exact mul_ne_zero hsgn_ne (by norm_num)
          · exact mul_ne_zero hsgn_ne (by norm_num)
          · exact hsgn_ne
        have h_edge_orth : ∀ (w u : List Bool) (r : ℕ),
            isValidLeeGen D' (w, κ) = true →
            isValidLeeGen D' (u, κ) = true →
            r < D'.length →
            w.set r true ≠ u →
            innerLinkLee L'₀ (muEdgeCoeff D' w κ r • psiBasis L'₀ (w.set r true) κ)
              (psiBasis L'₀ u κ) = 0 := by
          intro w u r hw_val hu_val hr hne_wu
          by_cases hwr : w.getD r false = true
          · rw [h_mu_zero D' w κ r (Or.inl hwr), zero_smul, h_inner_zero_left]
          · have hwr_f : w.getD r false = false := Bool.eq_false_iff.mpr hwr
            by_cases hκr : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
            · have hw_set : isValidLeeGen D' (w.set r true, κ) = true :=
                ((h_psi_diff w κ hw_val).2 r hr hwr_f hκr).1
              rw [h_inner_smul_left, h_psi_orth (w.set r true) κ u κ hw_set hu_val]
              simp [hne_wu]
            · rw [h_mu_zero D' w κ r (Or.inr (bne_iff_ne.mpr hκr)),
                  zero_smul, h_inner_zero_left]

        have h_down_valid : ∀ v₁ : List Bool,
            isValidLeeGen D' (v₁, κ) = true →
            v₁.getD r₀ false = true →
            isValidLeeGen D' (v₁.set r₀ false, κ) = true := by
          intro v₁ hv₁ hv₁_t
          have hv₁_u := hv₁
          unfold isValidLeeGen at hv₁_u
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv₁_u
          rcases hv₁_u with ⟨⟨hv₁_len, hκ_len⟩, hv₁_inv⟩
          have hev₁ := h_sigmaRes_eval v₁ r₀
          have hres0 := (hv₁_inv (4 * r₀) (by omega)).2
          have hres1 := (hv₁_inv (4 * r₀ + 1) (by omega)).2
          rw [hev₁.1] at hres0
          rw [hev₁.2.1] at hres1
          simp only [hv₁_t, ↓reduceIte] at hres0 hres1
          have hκ2 : κ.getD (4 * r₀ + 2) false = κ.getD (4 * r₀) false := hκ_mono.symm
          have hκ1 : κ.getD (4 * r₀ + 1) false = κ.getD (4 * r₀) false :=
            hres1.symm.trans hκ2
          have hκ3 : κ.getD (4 * r₀ + 3) false = κ.getD (4 * r₀) false := hres0
          let w := v₁.set r₀ false
          have hw_r₀ : w.getD r₀ false = false := by
            dsimp only [w]
            rw [h_getD_set v₁ r₀ r₀ false (hv₁_len ▸ hr₀)]
            simp
          unfold isValidLeeGen
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
          refine ⟨⟨by simp [hv₁_len], hκ_len⟩, ?_⟩
          intro p hp
          refine ⟨(hv₁_inv p hp).1, ?_⟩
          by_cases hpr : p / 4 = r₀
          · have hevw := h_sigmaRes_eval w r₀
            have hj : p = 4 * r₀ ∨ p = 4 * r₀ + 1 ∨
                      p = 4 * r₀ + 2 ∨ p = 4 * r₀ + 3 := by omega
            rcases hj with rfl | rfl | rfl | rfl
            · rw [hevw.1, hw_r₀]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hκ1
            · rw [hevw.2.1, hw_r₀]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact hκ1.symm
            · rw [hevw.2.2.1, hw_r₀]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hκ3.trans hκ2.symm
            · rw [hevw.2.2.2, hw_r₀]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hκ2.trans hκ3.symm
          · have hw_eq : w.getD (p / 4) false = v₁.getD (p / 4) false := by
              dsimp only [w]
              rw [h_getD_set v₁ r₀ (p / 4) false (hv₁_len ▸ hr₀)]
              have hne' : r₀ ≠ p / 4 := Ne.symm hpr
              simp [hne']
            have hres_eq : sigmaResFlat w p = sigmaResFlat v₁ p := by
              unfold sigmaResFlat
              dsimp only
              rw [hw_eq]
            rw [hres_eq]
            exact (hv₁_inv p hp).2

        have hVi_nodup : V_i.Nodup := List.Nodup.filter _ (h_allBoolLists_nodup D'.length)
        have hVi_spec : ∀ v ∈ V_i,
            v.length = D'.length ∧ isValidLeeGen D' (v, κ) = true ∧ leeHomGrading D' v = i := by
          intro v hv
          rcases List.mem_filter.mp hv with ⟨hv_len_mem, hv_flt⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hv_flt
          exact ⟨(h_allBoolLists_mem D'.length v).mp hv_len_mem, hv_flt.1, hv_flt.2⟩

        let vsPos := V_i.filter (fun v => v.getD r₀ false)
        have hvsPos_nodup : vsPos.Nodup := List.Nodup.filter _ hVi_nodup
        let bκ : LinkLeeGen → ℚ :=
          (vsPos.map (fun v₁ =>
            (α v₁ / muEdgeCoeff D' (v₁.set r₀ false) κ r₀) •
              psiBasis L'₀ (v₁.set r₀ false) κ)).sum

        have hbκ_ch : IsLinkLeeChain L'₀ (i - 1) bκ := by
          apply h_chain_list_sum
          intro v₁ hv₁_pos
          rcases List.mem_filter.mp hv₁_pos with ⟨hv₁_Vi, hv₁_t⟩
          obtain ⟨hv₁_len, hv₁_val, hv₁_gr⟩ := hVi_spec v₁ hv₁_Vi
          let w := v₁.set r₀ false
          have hw_val : isValidLeeGen D' (w, κ) = true := h_down_valid v₁ hv₁_val hv₁_t
          have hw_r₀ : w.getD r₀ false = false := by
            dsimp only [w]
            rw [h_getD_set v₁ r₀ r₀ false (hv₁_len ▸ hr₀)]
            simp
          have hw_set : w.set r₀ true = v₁ :=
            h_set_true_of_getD_true v₁ r₀ (hv₁_len ▸ hr₀) hv₁_t
          have hw_gr : leeHomGrading D' w = i - 1 := by
            have hflt := h_filter_set_true w r₀ (by simp [w, hv₁_len, hr₀]) hw_r₀
            rw [hw_set] at hflt
            unfold leeHomGrading at hv₁_gr ⊢
            omega
          apply h_chain_smul
          rw [← hw_gr]
          exact h_psi_ch w κ hw_val

        let InViSpan : (LinkLeeGen → ℚ) → Prop := fun u =>
          ∃ γ : List Bool → ℚ, u = (V_i.map (fun v => γ v • psiBasis L'₀ v κ)).sum
        have h_vispan_zero : InViSpan 0 := by
          refine ⟨fun _ => 0, ?_⟩
          symm
          exact h_vec_sum_zero_of_all_zero _ _ (fun _ _ => zero_smul _ _)
        have h_vispan_add : ∀ u₁ u₂, InViSpan u₁ → InViSpan u₂ → InViSpan (u₁ + u₂) := by
          rintro u₁ u₂ ⟨γ₁, rfl⟩ ⟨γ₂, rfl⟩
          refine ⟨fun v => γ₁ v + γ₂ v, ?_⟩
          rw [← List.sum_map_add]
          apply congrArg List.sum
          apply List.map_congr_left
          intro v _
          exact (add_smul (γ₁ v) (γ₂ v) (psiBasis L'₀ v κ)).symm
        have h_vispan_smul : ∀ (c : ℚ) u, InViSpan u → InViSpan (c • u) := by
          rintro c u ⟨γ, rfl⟩
          refine ⟨fun v => c * γ v, ?_⟩
          rw [← h_vec_sum_smul]
          apply congrArg List.sum
          apply List.map_congr_left
          intro v _
          exact smul_smul c (γ v) (psiBasis L'₀ v κ)
        have h_vispan_list_sum : ∀ {β : Type} (xs : List β) (f : β → LinkLeeGen → ℚ),
            (∀ x ∈ xs, InViSpan (f x)) → InViSpan (xs.map f).sum := by
          intro β xs f hxs
          induction xs with
          | nil => exact h_vispan_zero
          | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons]
              exact h_vispan_add _ _ (hxs hd (by simp)) (ih (fun x hx => hxs x (by simp [hx])))
        have h_vispan_single : ∀ v₀ ∈ V_i, InViSpan (psiBasis L'₀ v₀ κ) := by
          intro v₀ hv₀
          refine ⟨fun v => if v = v₀ then 1 else 0, ?_⟩
          symm
          have h_s := h_vec_sum_eq_single V_i v₀
            (fun v => (if v = v₀ then (1 : ℚ) else 0) • psiBasis L'₀ v κ)
            hVi_nodup hv₀ (fun v _ hne => by simp [hne])
          rw [h_s]
          simp

        have h_diff_bκ_span : InViSpan (linkLeeDiff L'₀ bκ) := by
          dsimp only [bκ]
          rw [h_diff_list_sum]
          apply h_vispan_list_sum
          intro v₁ hv₁_pos
          rcases List.mem_filter.mp hv₁_pos with ⟨hv₁_Vi, hv₁_t⟩
          obtain ⟨hv₁_len, hv₁_val, hv₁_gr⟩ := hVi_spec v₁ hv₁_Vi
          let w := v₁.set r₀ false
          have hw_val : isValidLeeGen D' (w, κ) = true := h_down_valid v₁ hv₁_val hv₁_t
          have hw_r₀ : w.getD r₀ false = false := by
            dsimp only [w]
            rw [h_getD_set v₁ r₀ r₀ false (hv₁_len ▸ hr₀)]
            simp
          have hw_set : w.set r₀ true = v₁ :=
            h_set_true_of_getD_true v₁ r₀ (hv₁_len ▸ hr₀) hv₁_t
          have hw_gr : leeHomGrading D' w = i - 1 := by
            have hflt := h_filter_set_true w r₀ (by simp [w, hv₁_len, hr₀]) hw_r₀
            rw [hw_set] at hflt
            unfold leeHomGrading at hv₁_gr ⊢
            omega
          rw [h_diff_smul, (h_psi_diff w κ hw_val).1]
          apply h_vispan_smul
          apply h_vispan_list_sum
          intro r hr_mem
          have hr : r < D'.length := List.mem_range.mp hr_mem
          by_cases hwr : w.getD r false = true
          · change InViSpan (muEdgeCoeff D' w κ r • psiBasis L'₀ (w.set r true) κ)
            rw [h_mu_zero D' w κ r (Or.inl hwr), zero_smul]
            exact h_vispan_zero
          · have hwr_f : w.getD r false = false := Bool.eq_false_iff.mpr hwr
            by_cases hκr : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
            · have hw_up_val : isValidLeeGen D' (w.set r true, κ) = true :=
                ((h_psi_diff w κ hw_val).2 r hr hwr_f hκr).1
              have hw_up_gr : leeHomGrading D' (w.set r true) = i := by
                have hflt := h_filter_set_true w r (by simp [w, hv₁_len, hr]) hwr_f
                unfold leeHomGrading at hw_gr ⊢
                omega
              have hw_up_Vi : w.set r true ∈ V_i := by
                refine List.mem_filter.mpr ⟨?_, ?_⟩
                · rw [h_allBoolLists_mem]
                  simp [w, hv₁_len]
                · simp [hw_up_val, hw_up_gr]
              exact h_vispan_smul _ _ (h_vispan_single (w.set r true) hw_up_Vi)
            · change InViSpan (muEdgeCoeff D' w κ r • psiBasis L'₀ (w.set r true) κ)
              rw [h_mu_zero D' w κ r (Or.inr (bne_iff_ne.mpr hκr)), zero_smul]
              exact h_vispan_zero

        let Δ := zκ + (-1 : ℚ) • linkLeeDiff L'₀ bκ
        obtain ⟨γ, hΔ_eq⟩ : InViSpan Δ :=
          h_vispan_add zκ _ ⟨α, rfl⟩ (h_vispan_smul (-1) _ h_diff_bκ_span)

        have hΔ_ip : ∀ v ∈ V_i,
            innerLinkLee L'₀ Δ (psiBasis L'₀ v κ) =
              γ v * ((2 : ℚ) ^ (circleRepsFlat D' v).length) := by
          intro v hv
          have hv_val := (hVi_spec v hv).2.1
          rw [hΔ_eq, h_inner_list_sum_left]
          have h_s := h_list_sum_eq_single V_i v
            (fun v' => innerLinkLee L'₀ (γ v' • psiBasis L'₀ v' κ) (psiBasis L'₀ v κ))
            hVi_nodup hv
            (fun v' hv' hne => by
              rw [h_inner_smul_left, h_psi_orth v' κ v κ (hVi_spec v' hv').2.1 hv_val]
              simp [hne])
          rw [h_s, h_inner_smul_left, h_psi_orth v κ v κ hv_val hv_val]
          simp [L'₀, stripFreeLink, D']

        have hγ_pos : ∀ v ∈ V_i, v.getD r₀ false = true → γ v = 0 := by
          intro v hv hv_t
          obtain ⟨_, hv_val, _⟩ := hVi_spec v hv
          have hv_in_pos : v ∈ vsPos := List.mem_filter.mpr ⟨hv, hv_t⟩
          have hip_zκ : innerLinkLee L'₀ zκ (psiBasis L'₀ v κ) =
              α v * ((2 : ℚ) ^ (circleRepsFlat D' v).length) := by
            dsimp only [zκ]
            rw [h_inner_list_sum_left]
            have h_s := h_list_sum_eq_single V_i v
              (fun v' => innerLinkLee L'₀ (α v' • psiBasis L'₀ v' κ) (psiBasis L'₀ v κ))
              hVi_nodup hv
              (fun v' hv' hne => by
                rw [h_inner_smul_left, h_psi_orth v' κ v κ (hVi_spec v' hv').2.1 hv_val]
                simp [hne])
            rw [h_s, h_inner_smul_left, h_psi_orth v κ v κ hv_val hv_val]
            simp [L'₀, stripFreeLink, D']
          have hip_db : innerLinkLee L'₀ (linkLeeDiff L'₀ bκ) (psiBasis L'₀ v κ) =
              α v * ((2 : ℚ) ^ (circleRepsFlat D' v).length) := by
            dsimp only [bκ]
            rw [h_diff_list_sum, h_inner_list_sum_left]
            have h_s_outer := h_list_sum_eq_single vsPos v
              (fun v₁ => innerLinkLee L'₀
                (linkLeeDiff L'₀ ((α v₁ / muEdgeCoeff D' (v₁.set r₀ false) κ r₀) •
                  psiBasis L'₀ (v₁.set r₀ false) κ)) (psiBasis L'₀ v κ))
              hvsPos_nodup hv_in_pos
              (fun v₁ hv₁_pos hne_v₁ => by
                rcases List.mem_filter.mp hv₁_pos with ⟨hv₁_Vi, hv₁_t⟩
                obtain ⟨hv₁_len, hv₁_val, _⟩ := hVi_spec v₁ hv₁_Vi
                let w := v₁.set r₀ false
                have hw_val : isValidLeeGen D' (w, κ) = true := h_down_valid v₁ hv₁_val hv₁_t
                rw [h_diff_smul, (h_psi_diff w κ hw_val).1, h_inner_smul_left, h_inner_list_sum_left]
                have h_in0 : ((List.range D'.length).map (fun r =>
                    innerLinkLee L'₀ (muEdgeCoeff D' w κ r • psiBasis L'₀ (w.set r true) κ)
                      (psiBasis L'₀ v κ))).sum = 0 := by
                  apply h_list_sum_zero_of_all_zero
                  intro r hr_mem
                  have hr : r < D'.length := List.mem_range.mp hr_mem
                  have hne_wu : w.set r true ≠ v := by
                    by_cases hrr : r = r₀
                    · subst r
                      rw [h_set_true_of_getD_true v₁ r₀ (hv₁_len ▸ hr₀) hv₁_t]
                      exact hne_v₁
                    · intro heq
                      have hget := congrArg (fun l => l.getD r₀ false) heq
                      rw [h_getD_set w r r₀ true (by simp [w, hv₁_len, hr])] at hget
                      simp only [hrr, ↓reduceIte, w] at hget
                      rw [h_getD_set v₁ r₀ r₀ false (hv₁_len ▸ hr₀), hv_t] at hget
                      simp at hget
                  exact h_edge_orth w v r hw_val hv_val hr hne_wu
                rw [h_in0, mul_zero])
            rw [h_s_outer]
            obtain ⟨hv_len, _, _⟩ := hVi_spec v hv
            let wv := v.set r₀ false
            have hwv_val : isValidLeeGen D' (wv, κ) = true := h_down_valid v hv_val hv_t
            have hwv_r₀ : wv.getD r₀ false = false := by
              dsimp only [wv]
              rw [h_getD_set v r₀ r₀ false (hv_len ▸ hr₀)]
              simp
            rw [h_diff_smul, (h_psi_diff wv κ hwv_val).1, h_inner_smul_left, h_inner_list_sum_left]
            have h_s_inner := h_list_sum_eq_single (List.range D'.length) r₀
              (fun r => innerLinkLee L'₀ (muEdgeCoeff D' wv κ r • psiBasis L'₀ (wv.set r true) κ)
                (psiBasis L'₀ v κ))
              List.nodup_range (List.mem_range.mpr hr₀)
              (fun r hr_mem hne_r => by
                have hr : r < D'.length := List.mem_range.mp hr_mem
                have hne_wu : wv.set r true ≠ v := by
                  intro heq
                  have hget := congrArg (fun l => l.getD r₀ false) heq
                  rw [h_getD_set wv r r₀ true (by simp [wv, hv_len, hr])] at hget
                  simp only [hne_r, ↓reduceIte, hwv_r₀, hv_t] at hget
                  cases hget
                exact h_edge_orth wv v r hwv_val hv_val hr hne_wu)
            rw [h_s_inner, h_inner_smul_left,
                h_set_true_of_getD_true v r₀ (hv_len ▸ hr₀) hv_t,
                h_psi_orth v κ v κ hv_val hv_val]
            simp only [and_self, ↓reduceIte, ← mul_assoc]
            dsimp only [L'₀, stripFreeLink, D']
            rw [div_mul_cancel₀ _ (h_mu_ne wv hwv_r₀)]
          have hip0 : innerLinkLee L'₀ Δ (psiBasis L'₀ v κ) = 0 := by
            dsimp only [Δ]
            rw [h_inner_add_left, h_inner_smul_left, hip_zκ, hip_db]
            ring
          rw [hΔ_ip v hv] at hip0
          exact (mul_eq_zero.mp hip0).resolve_right (h_two_pow_ne _)

        have hΔ_ker : linkLeeDiff L'₀ Δ = 0 := by
          dsimp only [Δ]
          rw [h_diff_add, h_diff_smul, hzκ_ker, hd₀_sq bκ, smul_zero, add_zero]

        have hγ_all : ∀ v₀ ∈ V_i, γ v₀ = 0 := by
          intro v₀ hv₀
          by_cases hv₀_t : v₀.getD r₀ false = true
          · exact hγ_pos v₀ hv₀ hv₀_t
          · have hv₀_f : v₀.getD r₀ false = false := Bool.eq_false_iff.mpr hv₀_t
            obtain ⟨hv₀_len, hv₀_val, _⟩ := hVi_spec v₀ hv₀
            let v₀_up := v₀.set r₀ true
            have hv₀_up_val : isValidLeeGen D' (v₀_up, κ) = true :=
              ((h_psi_diff v₀ κ hv₀_val).2 r₀ hr₀ hv₀_f hκ_mono).1
            have hv₀_up_t : v₀_up.getD r₀ false = true := by
              dsimp only [v₀_up]
              rw [h_getD_set v₀ r₀ r₀ true (hv₀_len ▸ hr₀)]
              simp
            have hip_dΔ : innerLinkLee L'₀ (linkLeeDiff L'₀ Δ) (psiBasis L'₀ v₀_up κ) = 0 := by
              rw [hΔ_ker, h_inner_zero_left]
            rw [hΔ_eq, h_diff_list_sum, h_inner_list_sum_left] at hip_dΔ
            have h_s_outer := h_list_sum_eq_single V_i v₀
              (fun v => innerLinkLee L'₀ (linkLeeDiff L'₀ (γ v • psiBasis L'₀ v κ))
                (psiBasis L'₀ v₀_up κ))
              hVi_nodup hv₀
              (fun v hv hne_v => by
                by_cases hv_t : v.getD r₀ false = true
                · rw [hγ_pos v hv hv_t, zero_smul, h_diff_zero, h_inner_zero_left]
                · have hv_f : v.getD r₀ false = false := Bool.eq_false_iff.mpr hv_t
                  obtain ⟨hv_len, hv_val, _⟩ := hVi_spec v hv
                  rw [h_diff_smul, (h_psi_diff v κ hv_val).1, h_inner_smul_left,
                      h_inner_list_sum_left]
                  have h_in0 : ((List.range D'.length).map (fun r =>
                      innerLinkLee L'₀ (muEdgeCoeff D' v κ r • psiBasis L'₀ (v.set r true) κ)
                        (psiBasis L'₀ v₀_up κ))).sum = 0 := by
                    apply h_list_sum_zero_of_all_zero
                    intro r hr_mem
                    have hr : r < D'.length := List.mem_range.mp hr_mem
                    have hne_up : v.set r true ≠ v₀_up := by
                      by_cases hrr : r = r₀
                      · subst r
                        intro heq
                        exact hne_v (h_set_true_inj_of_false v v₀ r₀
                          (hv_len ▸ hr₀) (hv₀_len ▸ hr₀) hv_f hv₀_f heq)
                      · intro heq
                        have hget := congrArg (fun l => l.getD r₀ false) heq
                        rw [h_getD_set v r r₀ true (hv_len ▸ hr)] at hget
                        simp only [hrr, ↓reduceIte, hv_f, hv₀_up_t] at hget
                        cases hget
                    exact h_edge_orth v v₀_up r hv_val hv₀_up_val hr hne_up
                  rw [h_in0, mul_zero])
            rw [h_s_outer, h_diff_smul, (h_psi_diff v₀ κ hv₀_val).1, h_inner_smul_left,
                h_inner_list_sum_left] at hip_dΔ
            have h_s_inner := h_list_sum_eq_single (List.range D'.length) r₀
              (fun r => innerLinkLee L'₀ (muEdgeCoeff D' v₀ κ r • psiBasis L'₀ (v₀.set r true) κ)
                (psiBasis L'₀ v₀_up κ))
              List.nodup_range (List.mem_range.mpr hr₀)
              (fun r hr_mem hne_r => by
                have hr : r < D'.length := List.mem_range.mp hr_mem
                have hne_up : v₀.set r true ≠ v₀_up := by
                  intro heq
                  have hget := congrArg (fun l => l.getD r₀ false) heq
                  rw [h_getD_set v₀ r r₀ true (hv₀_len ▸ hr)] at hget
                  simp only [hne_r, ↓reduceIte, hv₀_f, hv₀_up_t] at hget
                  cases hget
                exact h_edge_orth v₀ v₀_up r hv₀_val hv₀_up_val hr hne_up)
            rw [h_s_inner, h_inner_smul_left,
                h_psi_orth v₀_up κ v₀_up κ hv₀_up_val hv₀_up_val] at hip_dΔ
            simp only [and_self, ↓reduceIte] at hip_dΔ
            have h_rhs_ne : muEdgeCoeff D' v₀ κ r₀ *
                ((2 : ℚ) ^ (circleRepsFlat D' v₀_up).length) ≠ 0 :=
              mul_ne_zero (h_mu_ne v₀ hv₀_f) (h_two_pow_ne _)
            exact (mul_eq_zero.mp hip_dΔ).resolve_right h_rhs_ne

        have hΔ0 : Δ = 0 := by
          rw [hΔ_eq]
          exact h_vec_sum_zero_of_all_zero _ _ (fun v hv => by rw [hγ_all v hv, zero_smul])
        refine ⟨bκ, hbκ_ch, ?_⟩
        funext g
        have h_at := congrFun hΔ0 g
        simp only [Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_at
        linarith

      
      have hz_slices : z = ((allBoolLists f').map (fun ff =>
          liftFree ff (sliceFree ff z))).sum := by
        funext ⟨v, fp, ff⟩
        rw [h_vec_sum_apply]
        by_cases hff : ff ∈ allBoolLists f'
        · have h_s := h_list_sum_eq_single (allBoolLists f') ff
            (fun ff₁ => liftFree ff₁ (sliceFree ff₁ z) (v, fp, ff))
            (h_allBoolLists_nodup f') hff
            (fun ff₁ _ hne => by simp [liftFree, Ne.symm hne])
          rw [h_s]
          simp [liftFree, sliceFree]
        · have h0 : z (v, fp, ff) = 0 := by
            by_contra hne
            have hcont := (hz_ch (v, fp, ff) hne).1
            exact hff ((h_mem_linkLeeGens L' (v, fp, ff)).mp hcont).2
          rw [h0]
          symm
          apply h_list_sum_zero_of_all_zero
          intro ff₁ hff₁
          have hne : ff ≠ ff₁ := fun heq => hff (heq ▸ hff₁)
          simp [liftFree, hne]

      have h_slice_each : ∀ ff ∈ allBoolLists f',
          ∃ y_ff u_ff : LinkLeeGen → ℚ,
            InCanonicalSpan y_ff ∧
            IsLinkLeeChain L' (i - 1) u_ff ∧
            liftFree ff (sliceFree ff z) = y_ff + linkLeeDiff L' u_ff := by
        intro ff hff
        have hff_len : ff.length = f' := (h_allBoolLists_mem f' ff).mp hff
        let z_ff := sliceFree ff z
        have hz_ff_ch : IsLinkLeeChain L'₀ i z_ff := by
          intro ⟨v, fp, ff₀⟩ hne
          dsimp only [z_ff, sliceFree] at hne
          by_cases hnil : ff₀ = []
          · subst hnil
            simp only [beq_self_eq_true, ↓reduceIte] at hne
            obtain ⟨hcont, hgr⟩ := hz_ch (v, fp, ff) hne
            have hmem := (h_mem_linkLeeGens L' (v, fp, ff)).mp hcont
            have hnil_mem : ([] : List Bool) ∈ allBoolLists 0 := by decide
            exact ⟨(h_mem_linkLeeGens L'₀ (v, fp, [])).mpr ⟨hmem.1, hnil_mem⟩, hgr⟩
          · simp [hnil] at hne
        have hz_ff_ker : linkLeeDiff L'₀ z_ff = 0 := by
          rw [hL'_diff_slice ff hff z, hz_ker]
          funext g; simp [sliceFree]

        let kappas : List (List Bool) := ((allValidLeeGens D').map Prod.snd).dedup
        have hkappas_nodup : kappas.Nodup := List.nodup_dedup _
        let zPart : List Bool → LinkLeeGen → ℚ := fun κ =>
          (((allBoolLists D'.length).filter (fun v =>
            isValidLeeGen D' (v, κ) && (leeHomGrading D' v == i))).map (fun v =>
              hadamardCoeff L'₀ z_ff v κ • psiBasis L'₀ v κ)).sum
        have hz_ff_sum : z_ff = (kappas.map zPart).sum := h_hadamard i z_ff hz_ff_ch

        let InPsiSpan : List Bool → (LinkLeeGen → ℚ) → Prop := fun κ u =>
          (∀ g : LinkLeeGen, (allValidLinkLeeGens L'₀).contains g = false → u g = 0) ∧
          (∀ (v' κ' : List Bool), isValidLeeGen D' (v', κ') = true → κ ≠ κ' →
            innerLinkLee L'₀ u (psiBasis L'₀ v' κ') = 0) ∧
          (∀ w : LinkLeeGen → ℚ,
            (∀ v' : List Bool, isValidLeeGen D' (v', κ) = true →
              innerLinkLee L'₀ w (psiBasis L'₀ v' κ) = 0) →
            innerLinkLee L'₀ w u = 0)
        have h_pspan_zero : ∀ κ, InPsiSpan κ 0 :=
          fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ => h_inner_zero_left L'₀ _,
            fun _ _ => h_inner_zero_right L'₀ _⟩
        have h_pspan_add : ∀ κ u₁ u₂, InPsiSpan κ u₁ → InPsiSpan κ u₂ →
            InPsiSpan κ (u₁ + u₂) := by
          intro κ u₁ u₂ hu₁ hu₂
          refine ⟨fun g hg => by simp [hu₁.1 g hg, hu₂.1 g hg], ?_, ?_⟩
          · intro v' κ' hv' hne
            rw [h_inner_add_left, hu₁.2.1 v' κ' hv' hne, hu₂.2.1 v' κ' hv' hne, add_zero]
          · intro w hw
            rw [h_inner_add_right, hu₁.2.2 w hw, hu₂.2.2 w hw, add_zero]
        have h_pspan_smul : ∀ κ (c : ℚ) u, InPsiSpan κ u → InPsiSpan κ (c • u) := by
          intro κ c u hu
          refine ⟨fun g hg => by simp [hu.1 g hg], ?_, ?_⟩
          · intro v' κ' hv' hne
            rw [h_inner_smul_left, hu.2.1 v' κ' hv' hne, mul_zero]
          · intro w hw
            rw [h_inner_smul_right, hu.2.2 w hw, mul_zero]
        have h_pspan_list_sum : ∀ {β : Type} κ (xs : List β) (f : β → LinkLeeGen → ℚ),
            (∀ x ∈ xs, InPsiSpan κ (f x)) → InPsiSpan κ (xs.map f).sum := by
          intro β κ xs f hxs
          induction xs with
          | nil => exact h_pspan_zero κ
          | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons]
              exact h_pspan_add κ _ _ (hxs hd (by simp)) (ih (fun x hx => hxs x (by simp [hx])))
        have h_pspan_psi : ∀ κ v', isValidLeeGen D' (v', κ) = true →
            InPsiSpan κ (psiBasis L'₀ v' κ) := by
          intro κ v' hv'
          refine ⟨fun g hg => by unfold psiBasis; rw [hg]; rfl, ?_, fun w hw => hw v' hv'⟩
          intro v₂ κ₂ hv₂ hne
          rw [h_psi_orth v' κ v₂ κ₂ hv' hv₂]
          simp [hne]
        have h_diff_zPart_span : ∀ κ, InPsiSpan κ (linkLeeDiff L'₀ (zPart κ)) := by
          intro κ
          dsimp only [zPart]
          rw [h_diff_list_sum]
          apply h_pspan_list_sum
          intro v hv_mem
          have hv_val : isValidLeeGen D' (v, κ) = true := by
            have hflt := (List.mem_filter.mp hv_mem).2
            simp only [Bool.and_eq_true] at hflt
            exact hflt.1
          rw [h_diff_smul, (h_psi_diff v κ hv_val).1]
          apply h_pspan_smul
          apply h_pspan_list_sum
          intro r hr_mem
          have hr : r < D'.length := List.mem_range.mp hr_mem
          by_cases hvr : v.getD r false = true
          · change InPsiSpan κ (muEdgeCoeff D' v κ r • psiBasis L'₀ (v.set r true) κ)
            rw [h_mu_zero D' v κ r (Or.inl hvr), zero_smul]
            exact h_pspan_zero κ
          · have hvr_f : v.getD r false = false := Bool.eq_false_iff.mpr hvr
            by_cases hκr : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
            · exact h_pspan_smul κ _ _
                (h_pspan_psi κ (v.set r true) (((h_psi_diff v κ hv_val).2 r hr hvr_f hκr).1))
            · change InPsiSpan κ (muEdgeCoeff D' v κ r • psiBasis L'₀ (v.set r true) κ)
              rw [h_mu_zero D' v κ r (Or.inr (bne_iff_ne.mpr hκr)), zero_smul]
              exact h_pspan_zero κ

        have h_zPart_ker : ∀ κ₀ ∈ kappas, linkLeeDiff L'₀ (zPart κ₀) = 0 := by
          intro κ₀ hκ₀
          apply h_eq_zero_of_inner_self L'₀ _ (h_diff_zPart_span κ₀).1
          apply (h_diff_zPart_span κ₀).2.2 (linkLeeDiff L'₀ (zPart κ₀))
          intro v' hv'
          have hip0 : innerLinkLee L'₀ (kappas.map (fun κ => linkLeeDiff L'₀ (zPart κ))).sum
              (psiBasis L'₀ v' κ₀) = 0 := by
            rw [← h_diff_list_sum, ← hz_ff_sum, hz_ff_ker, h_inner_zero_left]
          rw [h_inner_list_sum_left] at hip0
          have h_s := h_list_sum_eq_single kappas κ₀
            (fun κ => innerLinkLee L'₀ (linkLeeDiff L'₀ (zPart κ)) (psiBasis L'₀ v' κ₀))
            hkappas_nodup hκ₀
            (fun κ _ hne => (h_diff_zPart_span κ).2.1 v' κ₀ hv' hne)
          rw [h_s] at hip0
          exact hip0

        have h_lift_sum : ∀ {β : Type} (xs : List β) (f : β → LinkLeeGen → ℚ),
            liftFree ff (xs.map f).sum = (xs.map (fun x => liftFree ff (f x))).sum := by
          intro β xs f
          funext g
          rw [h_vec_sum_apply]
          dsimp only [liftFree]
          split_ifs
          · rw [h_vec_sum_apply]
          · symm; exact h_list_sum_zero_of_all_zero _ _ (fun _ _ => rfl)

        have h_lift_smul : ∀ (c : ℚ) (u₀ : LinkLeeGen → ℚ),
            liftFree ff (c • u₀) = c • liftFree ff u₀ := by
          intro c u₀
          funext g
          dsimp only [liftFree]
          simp only [Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring

        have h_each_κ : ∀ κ ∈ kappas,
            ∃ y_κ u_κ : LinkLeeGen → ℚ,
              InCanonicalSpan y_κ ∧
              IsLinkLeeChain L' (i - 1) u_κ ∧
              liftFree ff (zPart κ) = y_κ + linkLeeDiff L' u_κ := by
          intro κ hκ
          cases h_alt : isAlternatingColoring D' κ with
          | false =>
              obtain ⟨bκ, hbκ_ch, hbκ_eq⟩ :=
                h_nonalt_contract κ (fun v => hadamardCoeff L'₀ z_ff v κ) h_alt (h_zPart_ker κ hκ)
              have hu_ch : IsLinkLeeChain L' (i - 1) (liftFree ff bκ) := by
                intro ⟨v, fp, ff₁⟩ hne
                dsimp only [liftFree] at hne
                by_cases heq : ff₁ = ff
                · subst ff₁
                  simp only [beq_self_eq_true, ↓reduceIte] at hne
                  obtain ⟨hcont₀, hgr₀⟩ := hbκ_ch (v, fp, []) hne
                  have hmem₀ := (h_mem_linkLeeGens L'₀ (v, fp, [])).mp hcont₀
                  exact ⟨(h_mem_linkLeeGens L' (v, fp, ff)).mpr ⟨hmem₀.1, hff⟩, hgr₀⟩
                · simp [heq] at hne
              refine ⟨0, liftFree ff bκ, h_cspan_zero, hu_ch, ?_⟩
              rw [zero_add, hL'_diff_lift ff hff bκ, ← hbκ_eq]
          | true =>
              have h_lift_psi : ∀ v : List Bool, isValidLeeGen D' (v, κ) = true →
                  InCanonicalSpan (liftFree ff (psiBasis L'₀ v κ)) := by
                intro v hv_val
                have h_eq : liftFree ff (psiBasis L'₀ v κ) =
                    (((2 : ℚ) ^ f')⁻¹) • ((allBoolLists f').map (fun κF =>
                      freeChar f' κF ff •
                        leeStateVec L' v (fun p => κ.getD p false) (fun u => κF.getD u false))).sum := by
                  funext ⟨v', fp', ff'⟩
                  simp only [Pi.smul_apply, smul_eq_mul]
                  rw [h_vec_sum_apply]
                  cases hcont : (allValidLinkLeeGens L').contains (v', fp', ff') with
                  | true =>
                      obtain ⟨hlee_mem, hff'_mem⟩ :=
                        (h_mem_linkLeeGens L' (v', fp', ff')).mp hcont
                      have hff'_len : ff'.length = f' := (h_allBoolLists_mem f' ff').mp hff'_mem
                      have hnil_mem : ([] : List Bool) ∈ allBoolLists 0 := by decide
                      have hcont₀ : (allValidLinkLeeGens L'₀).contains (v', fp', []) = true :=
                        (h_mem_linkLeeGens L'₀ (v', fp', [])).mpr ⟨hlee_mem, hnil_mem⟩
                      by_cases hv_eq : v' = v
                      · subst v'
                        let pProd : ℚ := ((circleRepsFlat D' v).map (fun p =>
                          if (!κ.getD p false) && fp'.getD p false then (-1 : ℚ) else 1)).prod
                        have h_map : (allBoolLists f').map (fun κF =>
                              (freeChar f' κF ff •
                                leeStateVec L' v (fun p => κ.getD p false)
                                  (fun u => κF.getD u false)) (v, fp', ff')) =
                            (allBoolLists f').map (fun κF =>
                              pProd * (freeChar f' κF ff * freeChar f' κF ff')) := by
                          apply List.map_congr_left
                          intro κF _
                          simp only [Pi.smul_apply, smul_eq_mul, leeStateVec, hcont,
                            beq_self_eq_true, Bool.and_self, ↓reduceIte]
                          dsimp only [pProd, freeChar, D', f']
                          ring
                        rw [h_map, h_rat_list_sum_mul, h_freeChar_orth f' ff ff' hff_len hff'_len]
                        dsimp only [liftFree]
                        unfold psiBasis
                        rw [hcont₀]
                        by_cases hff_eq : ff' = ff
                        · subst ff'
                          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                          dsimp only [pProd, D', L'₀, stripFreeLink]
                          have hinv := inv_mul_cancel₀ (h_two_pow_ne f')
                          linear_combination -pProd * hinv
                        · have hne' : ff ≠ ff' := Ne.symm hff_eq
                          simp [hff_eq, hne']
                      · dsimp only [liftFree]
                        unfold psiBasis
                        have hv_beq : (v' == v) = false := beq_false_of_ne hv_eq
                        have h_rhs0 : ((allBoolLists f').map (fun κF =>
                            (freeChar f' κF ff •
                              leeStateVec L' v (fun p => κ.getD p false)
                                (fun u => κF.getD u false)) (v', fp', ff'))).sum = 0 := by
                          apply h_list_sum_zero_of_all_zero
                          intro κF _
                          simp only [Pi.smul_apply, smul_eq_mul]
                          unfold leeStateVec
                          change freeChar f' κF ff *
                            (if ((allValidLinkLeeGens L').contains (v', fp', ff') && (v' == v)) = true then _ else 0) = 0
                          rw [hv_beq, Bool.and_false]
                          simp
                        rw [h_rhs0, mul_zero]
                        change (if (ff' == ff) = true then
                            if ((allValidLinkLeeGens L'₀).contains (v', fp', []) && (v' == v)) = true then _ else 0
                          else 0) = 0
                        rw [hv_beq, Bool.and_false]
                        simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
                  | false =>
                      have h_rhs0 : ((allBoolLists f').map (fun κF =>
                          (freeChar f' κF ff •
                            leeStateVec L' v (fun p => κ.getD p false)
                              (fun u => κF.getD u false)) (v', fp', ff'))).sum = 0 := by
                        apply h_list_sum_zero_of_all_zero
                        intro κF _
                        simp only [Pi.smul_apply, smul_eq_mul]
                        unfold leeStateVec
                        rw [hcont]
                        simp
                      rw [h_rhs0, mul_zero]
                      dsimp only [liftFree]
                      unfold psiBasis
                      by_cases hff_eq : ff' = ff
                      · subst ff'
                        have hcont₀_f : (allValidLinkLeeGens L'₀).contains (v', fp', []) = false := by
                          apply Bool.eq_false_iff.mpr
                          intro hcont₀
                          have hmem₀ := (h_mem_linkLeeGens L'₀ (v', fp', [])).mp hcont₀
                          have hc := (h_mem_linkLeeGens L' (v', fp', ff)).mpr ⟨hmem₀.1, hff⟩
                          rw [hcont] at hc
                          cases hc
                        rw [hcont₀_f]
                        simp
                      · simp [hff_eq]
                rw [h_eq]
                apply h_cspan_smul
                apply h_cspan_list_sum
                intro κF _
                apply h_cspan_smul
                obtain ⟨ho_val, hstate_eq⟩ := hL'_alt_ori v κ κF hv_val h_alt
                rw [hstate_eq]
                exact h_cspan_single _ ho_val
              refine ⟨liftFree ff (zPart κ), 0, ?_, h_chain_zero L' _, ?_⟩
              · dsimp only [zPart]
                rw [h_lift_sum]
                apply h_cspan_list_sum
                intro v hv_mem
                have hv_val : isValidLeeGen D' (v, κ) = true := by
                  have hflt := (List.mem_filter.mp hv_mem).2
                  simp only [Bool.and_eq_true] at hflt
                  exact hflt.1
                rw [h_lift_smul]
                exact h_cspan_smul _ _ (h_lift_psi v hv_val)
              · rw [h_diff_zero, add_zero]

        have h_combine_κ : ∀ ks : List (List Bool),
            (∀ κ ∈ ks, ∃ y_κ u_κ,
              InCanonicalSpan y_κ ∧ IsLinkLeeChain L' (i - 1) u_κ ∧
              liftFree ff (zPart κ) = y_κ + linkLeeDiff L' u_κ) →
            ∃ y_s u_s,
              InCanonicalSpan y_s ∧ IsLinkLeeChain L' (i - 1) u_s ∧
              (ks.map (fun κ => liftFree ff (zPart κ))).sum = y_s + linkLeeDiff L' u_s := by
          intro ks hks
          induction ks with
          | nil =>
              refine ⟨0, 0, h_cspan_zero, h_chain_zero L' _, ?_⟩
              simp [h_diff_zero]
          | cons κ tl ih =>
              obtain ⟨y₁, u₁, hy₁, hu₁, heq₁⟩ := hks κ (by simp)
              obtain ⟨y₂, u₂, hy₂, hu₂, heq₂⟩ := ih (fun κ' hκ' => hks κ' (by simp [hκ']))
              refine ⟨y₁ + y₂, u₁ + u₂, h_cspan_add _ _ hy₁ hy₂,
                h_chain_add L' (i - 1) u₁ u₂ hu₁ hu₂, ?_⟩
              simp only [List.map_cons, List.sum_cons, heq₁, heq₂, h_diff_add]
              abel
        obtain ⟨y_ff, u_ff, hy_ff, hu_ff, hsum_eq⟩ := h_combine_κ kappas h_each_κ
        refine ⟨y_ff, u_ff, hy_ff, hu_ff, ?_⟩
        change liftFree ff z_ff = _
        rw [hz_ff_sum, h_lift_sum, hsum_eq]

      have h_combine_ff : ∀ ffs : List (List Bool),
          (∀ ff ∈ ffs, ∃ y_ff u_ff,
            InCanonicalSpan y_ff ∧ IsLinkLeeChain L' (i - 1) u_ff ∧
            liftFree ff (sliceFree ff z) = y_ff + linkLeeDiff L' u_ff) →
          ∃ y_tot u_tot,
            InCanonicalSpan y_tot ∧ IsLinkLeeChain L' (i - 1) u_tot ∧
            (ffs.map (fun ff => liftFree ff (sliceFree ff z))).sum =
              y_tot + linkLeeDiff L' u_tot := by
        intro ffs hffs
        induction ffs with
        | nil =>
            refine ⟨0, 0, h_cspan_zero, h_chain_zero L' _, ?_⟩
            simp [h_diff_zero]
        | cons ff tl ih =>
            obtain ⟨y₁, u₁, hy₁, hu₁, heq₁⟩ := hffs ff (by simp)
            obtain ⟨y₂, u₂, hy₂, hu₂, heq₂⟩ := ih (fun ff' hff' => hffs ff' (by simp [hff']))
            refine ⟨y₁ + y₂, u₁ + u₂, h_cspan_add _ _ hy₁ hy₂,
              h_chain_add L' (i - 1) u₁ u₂ hu₁ hu₂, ?_⟩
            simp only [List.map_cons, List.sum_cons, heq₁, heq₂, h_diff_add]
            abel
      obtain ⟨y_tot, u_tot, hy_tot, hu_tot, htot_eq⟩ :=
        h_combine_ff (allBoolLists f') h_slice_each
      exact ⟨y_tot, u_tot, hy_tot, hu_tot, hz_slices.trans htot_eq⟩

  
  have hF₀_zero : F₀ 0 = 0 := by simpa using hF₀_lin 0 0 0 0
  have hG₀_add : ∀ u v, G₀ (u + v) = G₀ u + G₀ v := fun u v => by simpa using hG₀_lin u v 1 1
  have hG₀_smul : ∀ (c : ℚ) u, G₀ (c • u) = c • G₀ u := fun c u => by simpa using hG₀_lin u 0 c 0
  have hK_zero : K 0 = 0 := by simpa using hK_lin 0 0 0 0

  have h_F₀_cocycle_span : ∀ o : List Bool × List Bool, IsValidLinkOri L o →
      ∃ u : LinkLeeGen → ℚ,
        IsLinkLeeChain L' (linkLeeHomGrading L (oriRes L o) - 1) u ∧
        F₀ (canonicalCocycle L o) =
          ((allValidLinkOris L').map (fun o₂ =>
            canonicalProj L' o₂ (F₀ (canonicalCocycle L o)) • canonicalCocycle L' o₂)).sum +
            linkLeeDiff L' u := by
    intro o ho
    obtain ⟨hs_ch, hs_ker⟩ := hL_cocycle o ho
    have hFs_ch := hF₀_ch _ _ hs_ch
    have hFs_ker : linkLeeDiff L' (F₀ (canonicalCocycle L o)) = 0 := by
      rw [hF₀_diff, hs_ker, hF₀_zero]
    exact h_span_L' _ _ hFs_ch hFs_ker

  classical
  let uOf : (List Bool × List Bool) → LinkLeeGen → ℚ := fun o =>
    if ho : IsValidLinkOri L o then Classical.choose (h_F₀_cocycle_span o ho) else 0

  have huOf_spec : ∀ o : List Bool × List Bool, IsValidLinkOri L o →
      IsLinkLeeChain L' (linkLeeHomGrading L (oriRes L o) - 1) (uOf o) ∧
      F₀ (canonicalCocycle L o) =
        ((allValidLinkOris L').map (fun o₂ =>
          canonicalProj L' o₂ (F₀ (canonicalCocycle L o)) • canonicalCocycle L' o₂)).sum +
          linkLeeDiff L' (uOf o) := by
    intro o ho
    dsimp only [uOf]
    simp only [ho, ↓reduceDIte]
    exact Classical.choose_spec (h_F₀_cocycle_span o ho)

  have h_perm_img : ∀ (rootPos : Bool) (σ : List Bool),
      σ.length = L.numSecondComps →
      let o_σ := permissibleOri L rootPos σ
      let o'_σ := permissibleOri L' rootPos σ
      let lam := canonicalProj L' o'_σ (F₀ (canonicalCocycle L o_σ))
      lam ≠ 0 ∧
      F₀ (canonicalCocycle L o_σ) =
        lam • canonicalCocycle L' o'_σ + linkLeeDiff L' (uOf o_σ) := by
    intro rootPos σ hσ o_σ o'_σ lam
    have ho_σ : IsValidLinkOri L o_σ := hL_perm rootPos σ
    have ho'_σ : IsValidLinkOri L' o'_σ := hL'_perm rootPos σ
    obtain ⟨_, hF_eq⟩ := huOf_spec o_σ ho_σ
    have h_sum_col : ((allValidLinkOris L').map (fun o₂ =>
          canonicalProj L' o₂ (F₀ (canonicalCocycle L o_σ)) • canonicalCocycle L' o₂)).sum =
        lam • canonicalCocycle L' o'_σ := by
      exact h_vec_sum_eq_single (allValidLinkOris L') o'_σ
        (fun o₂ => canonicalProj L' o₂ (F₀ (canonicalCocycle L o_σ)) • canonicalCocycle L' o₂)
        hL'_oris.1 ((hL'_oris.2 o'_σ).mpr ho'_σ)
        (fun o₂ ho₂_mem hne => by
          have ho₂_val : IsValidLinkOri L' o₂ := (hL'_oris.2 o₂).mp ho₂_mem
          have horth := h_orth_ext rootPos σ hσ o₂ ho₂_val hne
          have hproj0 : canonicalProj L' o₂ (F₀ (canonicalCocycle L o_σ)) = 0 := by
            dsimp only [canonicalProj]
            rw [horth, zero_div]
          rw [hproj0, zero_smul])
    have hF_single : F₀ (canonicalCocycle L o_σ) =
        lam • canonicalCocycle L' o'_σ + linkLeeDiff L' (uOf o_σ) := by
      rw [hF_eq, h_sum_col]
    refine ⟨?_, hF_single⟩
    obtain ⟨hs_ch, hs_ker⟩ := hL_cocycle o_σ ho_σ
    have hGF1 : G₀ (F₀ (canonicalCocycle L o_σ)) =
        lam • G₀ (canonicalCocycle L' o'_σ) + linkLeeDiff L (G₀ (uOf o_σ)) := by
      rw [hF_single, hG₀_add, hG₀_smul, ← hG₀_diff]
    have hGF2 : G₀ (F₀ (canonicalCocycle L o_σ)) =
        canonicalCocycle L o_σ + (-1 : ℚ) • linkLeeDiff L (K (canonicalCocycle L o_σ)) := by
      rw [hGF_hom _ _ hs_ch, hs_ker, hK_zero, sub_zero, sub_eq_add_neg, ← neg_one_smul ℚ]
    have h_eq_proj := congrArg (canonicalProj L o_σ) (hGF1.symm.trans hGF2)
    have h_harm1 : canonicalProj L o_σ (linkLeeDiff L (G₀ (uOf o_σ))) = 0 := by
      dsimp only [canonicalProj]; rw [hL_harm o_σ _ ho_σ, zero_div]
    have h_harm2 : canonicalProj L o_σ (linkLeeDiff L (K (canonicalCocycle L o_σ))) = 0 := by
      dsimp only [canonicalProj]; rw [hL_harm o_σ _ ho_σ, zero_div]
    have h_self : canonicalProj L o_σ (canonicalCocycle L o_σ) = 1 := by
      dsimp only [canonicalProj]; exact div_self (ne_of_gt (hL_pos o_σ ho_σ))
    rw [h_proj_add, h_proj_smul, h_harm1, add_zero,
        h_proj_add, h_proj_smul, h_harm2, mul_zero, add_zero, h_self] at h_eq_proj
    intro hlam0
    rw [hlam0, zero_mul] at h_eq_proj
    exact zero_ne_one h_eq_proj

  let nonZeroOris := (allValidLinkOris L).filter (fun o =>
    linkLeeHomGrading L (oriRes L o) != 0)
  have hnz_nodup : nonZeroOris.Nodup := List.Nodup.filter _ hL_oris.1

  let H : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun z =>
    (nonZeroOris.map (fun o => canonicalProj L o z • uOf o)).sum
  let Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun z =>
    F₀ z + (-1 : ℚ) • linkLeeDiff L' (H z)

  have hH_lin : ∀ (g₁ g₂ : LinkLeeGen → ℚ) (a b : ℚ),
      H (a • g₁ + b • g₂) = a • H g₁ + b • H g₂ := by
    intro g₁ g₂ a b
    dsimp only [H]
    rw [← h_vec_sum_smul, ← h_vec_sum_smul, ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro o _
    rw [h_proj_add, h_proj_smul, h_proj_smul, add_smul, smul_smul, smul_smul]

  have hΦ_lin : ∀ (g₁ g₂ : LinkLeeGen → ℚ) (a b : ℚ),
      Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂ := by
    intro g₁ g₂ a b
    dsimp only [Φ]
    rw [hF₀_lin, hH_lin, h_diff_add, h_diff_smul, h_diff_smul, smul_add,
        smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm (-1 : ℚ) a,
        mul_comm (-1 : ℚ) b]
    abel

  have hΦ_add : ∀ u v, Φ (u + v) = Φ u + Φ v := fun u v => by simpa using hΦ_lin u v 1 1
  have hΦ_smul : ∀ (c : ℚ) u, Φ (c • u) = c • Φ u := fun c u => by simpa using hΦ_lin u 0 c 0
  have hΦ_zero : Φ 0 = 0 := by simpa using hΦ_lin 0 0 0 0
  have hΦ_list_sum : ∀ {α : Type} (xs : List α) (f : α → LinkLeeGen → ℚ),
      Φ (xs.map f).sum = (xs.map (fun x => Φ (f x))).sum := by
    intro α xs f
    induction xs with
    | nil => exact hΦ_zero
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, hΦ_add, ih]

  refine ⟨Φ, hΦ_lin, ?_, ?_, ?_, ?_⟩
  · 
    intro i z hz
    have hH_ch : IsLinkLeeChain L' (i - 1) (H z) := by
      apply h_chain_list_sum
      intro o ho_nz
      have ho_val : IsValidLinkOri L o := (hL_oris.2 o).mp (List.mem_filter.mp ho_nz).1
      by_cases hgr : linkLeeHomGrading L (oriRes L o) = i
      · apply h_chain_smul
        rw [← hgr]
        exact (huOf_spec o ho_val).1
      · rw [h_proj_deg_mismatch L i o z hz hgr, zero_smul]
        exact h_chain_zero L' (i - 1)
    have hdH_ch : IsLinkLeeChain L' i (linkLeeDiff L' (H z)) := by
      have h1 := hL'_diff_deg (i - 1) (H z) hH_ch
      have hi_eq : i - 1 + 1 = i := by omega
      rw [hi_eq] at h1
      exact h1
    exact h_chain_add L' i _ _ (hF₀_ch i z hz) (h_chain_smul L' i (-1) _ hdH_ch)
  · 
    intro z
    have hH_diff0 : H (linkLeeDiff L z) = 0 := by
      dsimp only [H]
      apply h_vec_sum_zero_of_all_zero
      intro o ho_nz
      have ho_val : IsValidLinkOri L o := (hL_oris.2 o).mp (List.mem_filter.mp ho_nz).1
      have hproj0 : canonicalProj L o (linkLeeDiff L z) = 0 := by
        dsimp only [canonicalProj]; rw [hL_harm o z ho_val, zero_div]
      rw [hproj0, zero_smul]
    dsimp only [Φ]
    rw [h_diff_add, h_diff_smul, hd'sq (H z), smul_zero, add_zero,
        hH_diff0, h_diff_zero, smul_zero, add_zero, hF₀_diff]
  · 
    intro q₀ z hz hq g' hg'
    have hH0 : H z = 0 := by
      dsimp only [H]
      apply h_vec_sum_zero_of_all_zero
      intro o ho_nz
      have hne0 : linkLeeHomGrading L (oriRes L o) ≠ 0 :=
        bne_iff_ne.mp (List.mem_filter.mp ho_nz).2
      rw [h_proj_deg_mismatch L 0 o z hz hne0, zero_smul]
    have hΦ_eq_F₀ : Φ z = F₀ z := by
      dsimp only [Φ]
      rw [hH0, h_diff_zero, smul_zero, add_zero]
    rw [hΦ_eq_F₀] at hg'
    simpa using hF₀_q q₀ z hz hq g' hg'
  · 
    intro rootPos coeffs hcoeffs
    let coeffs' : List Bool → ℚ := fun σ =>
      coeffs σ * canonicalProj L' (permissibleOri L' rootPos σ)
        (F₀ (canonicalCocycle L (permissibleOri L rootPos σ)))
    let w : LinkLeeGen → ℚ :=
      ((allBoolLists L.numSecondComps).map (fun σ =>
        if linkLeeHomGrading L (oriRes L (permissibleOri L rootPos σ)) = 0 then
          coeffs σ • uOf (permissibleOri L rootPos σ)
        else 0)).sum
    refine ⟨coeffs', w, ?_, ?_, ?_⟩
    · intro σ' hσ'
      have hσ_L : σ'.length = L.numSecondComps := hσ'.trans hq_eq.symm
      exact mul_ne_zero (hcoeffs σ' hσ_L) (h_perm_img rootPos σ' hσ_L).1
    · apply h_chain_list_sum
      intro σ _
      split_ifs with hgr0
      · apply h_chain_smul
        have hu_ch := (huOf_spec (permissibleOri L rootPos σ) (hL_perm rootPos σ)).1
        rw [hgr0] at hu_ch
        simpa using hu_ch
      · exact h_chain_zero L' (-1)
    · rw [← hq_eq, hΦ_list_sum]
      dsimp only [w]
      rw [h_diff_list_sum, ← List.sum_map_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro σ hσ_mem
      have hσ : σ.length = L.numSecondComps := (h_allBoolLists_mem _ σ).mp hσ_mem
      let o_σ := permissibleOri L rootPos σ
      let o'_σ := permissibleOri L' rootPos σ
      have ho_σ : IsValidLinkOri L o_σ := hL_perm rootPos σ
      have hF_img := (h_perm_img rootPos σ hσ).2
      rw [hΦ_smul]
      split_ifs with hgr0
      · have hH_s0 : H (canonicalCocycle L o_σ) = 0 := by
          dsimp only [H]
          apply h_vec_sum_zero_of_all_zero
          intro o ho_nz
          rcases List.mem_filter.mp ho_nz with ⟨ho_mem, ho_bne⟩
          have ho_val : IsValidLinkOri L o := (hL_oris.2 o).mp ho_mem
          have hne_o : o ≠ o_σ := by
            intro heq
            subst heq
            exact (bne_iff_ne.mp ho_bne) hgr0
          have hproj0 : canonicalProj L o (canonicalCocycle L o_σ) = 0 := by
            dsimp only [canonicalProj]
            rw [hL_orth o o_σ ho_val ho_σ hne_o, zero_div]
          rw [hproj0, zero_smul]
        have hΦ_s : Φ (canonicalCocycle L o_σ) = F₀ (canonicalCocycle L o_σ) := by
          dsimp only [Φ]
          rw [hH_s0, h_diff_zero, smul_zero, add_zero]
        rw [hΦ_s, hF_img, smul_add, smul_smul, h_diff_smul]
      · have ho_σ_nz : o_σ ∈ nonZeroOris :=
          List.mem_filter.mpr ⟨(hL_oris.2 o_σ).mpr ho_σ, bne_iff_ne.mpr hgr0⟩
        have hH_s : H (canonicalCocycle L o_σ) = uOf o_σ := by
          dsimp only [H]
          have h_s := h_vec_sum_eq_single nonZeroOris o_σ
            (fun o => canonicalProj L o (canonicalCocycle L o_σ) • uOf o)
            hnz_nodup ho_σ_nz
            (fun o ho_nz hne_o => by
              have ho_val : IsValidLinkOri L o := (hL_oris.2 o).mp (List.mem_filter.mp ho_nz).1
              have hproj0 : canonicalProj L o (canonicalCocycle L o_σ) = 0 := by
                dsimp only [canonicalProj]
                rw [hL_orth o o_σ ho_val ho_σ hne_o, zero_div]
              rw [hproj0, zero_smul])
          rw [h_s]
          have h_self : canonicalProj L o_σ (canonicalCocycle L o_σ) = 1 := by
            dsimp only [canonicalProj]; exact div_self (ne_of_gt (hL_pos o_σ ho_σ))
          rw [h_self, one_smul]
        have hΦ_s : Φ (canonicalCocycle L o_σ) =
            canonicalProj L' o'_σ (F₀ (canonicalCocycle L o_σ)) • canonicalCocycle L' o'_σ := by
          dsimp only [Φ]
          rw [hH_s]
          nth_rw 1 [hF_img]
          funext g
          dsimp only [o_σ, o'_σ]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hΦ_s, h_diff_zero, add_zero, smul_smul]


theorem valid_link_lee_gens_and_circles (M : CheckerboardLink)
    (hM : IsValidCheckerboardLink M) :
    LinkDiagramCombinatorics M :=
by
  dsimp only [LinkDiagramCombinatorics]
  let D : PlanarDiagram := M.crossings
  let n : ℕ := D.length
  rcases hM with ⟨hM_diag, hlen_cc, hlen_frc, hlen_psc, hlen_fsc,
    hCB1, hCB2, hPSC_arc, hPSC_opp, hPSC_ub, hFSC_ub, hSurf_surj⟩

  
  have h_getD_lt : ∀ {α : Type} (xs : List α) (d : α) (i : ℕ) (hi : i < xs.length),
      xs.getD i d = xs[i]'hi := by
    intro α xs d i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have h_getD_ge : ∀ {α : Type} (xs : List α) (d : α) (i : ℕ),
      xs.length ≤ i → xs.getD i d = d := by
    intro α xs d i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
    rfl
  have h_getD_range_map : ∀ {α : Type} (m : ℕ) (g : ℕ → α) (d : α) (i : ℕ),
      i < m → ((List.range m).map g).getD i d = g i := by
    intro α m g d i hi
    have hlen : i < ((List.range m).map g).length := by simp [hi]
    rw [h_getD_lt _ d i hlen]
    simp
  have h_not_beq_eq : ∀ b s : Bool, ((!b) == s) = !(b == s) := by
    intro b s; cases b <;> cases s <;> rfl
  have h_not_beq_not : ∀ a b : Bool, ((!a) == (!b)) = (a == b) := by
    intro a b; cases a <;> cases b <;> rfl
  have h_ite_eq_beq : ∀ a b : Bool, (if a then b else !b) = (a == b) := by
    intro a b; cases a <;> cases b <;> rfl

  
  
  
  have hc1_gen : ∀ D' : PlanarDiagram, (diagramAllArcsFlat D').length = 4 * D'.length := by
    intro D'
    induction D' with
    | nil => rfl
    | cons c tl ih =>
        have hcons : diagramAllArcsFlat (c :: tl) =
            [c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl := rfl
        rw [hcons, List.length_append, ih]
        simp only [List.length_cons, List.length_nil]
        omega
  have hc1 : (diagramAllArcsFlat D).length = 4 * n := hc1_gen D

  have hc5 : ∀ (v : List Bool) (p : ℕ),
      sigmaResFlat v (sigmaResFlat v p) = p ∧ (p < 4 * n ↔ sigmaResFlat v p < 4 * n) := by
    intro v p
    let r := p / 4
    let j := p % 4
    have hr_eq : p / 4 = r := rfl
    have hj_eq : p % 4 = j := rfl
    have hj_lt : j < 4 := Nat.mod_lt p (by decide)
    have hp_decomp : 4 * r + j = p := by omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    cases hb : v.getD r false
    · rcases hj_cases with hj | hj | hj | hj
      · have hs1 : sigmaResFlat v p = 4 * r + 1 := by
          unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
        have hd : (4 * r + 1) / 4 = r := by omega
        have hm : (4 * r + 1) % 4 = 1 := by omega
        have hs2 : sigmaResFlat v (4 * r + 1) = 4 * r + 0 := by
          unfold sigmaResFlat; dsimp only; rw [hd, hm, hb]; rfl
        rw [hs1, hs2]; omega
      · have hs1 : sigmaResFlat v p = 4 * r + 0 := by
          unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
        have hd : (4 * r + 0) / 4 = r := by omega
        have hm : (4 * r + 0) % 4 = 0 := by omega
        have hs2 : sigmaResFlat v (4 * r + 0) = 4 * r + 1 := by
          unfold sigmaResFlat; dsimp only; rw [hd, hm, hb]; rfl
        rw [hs1, hs2]; omega
      · have hs1 : sigmaResFlat v p = 4 * r + 3 := by
          unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
        have hd : (4 * r + 3) / 4 = r := by omega
        have hm : (4 * r + 3) % 4 = 3 := by omega
        have hs2 : sigmaResFlat v (4 * r + 3) = 4 * r + 2 := by
          unfold sigmaResFlat; dsimp only; rw [hd, hm, hb]; rfl
        rw [hs1, hs2]; omega
      · have hs1 : sigmaResFlat v p = 4 * r + 2 := by
          unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
        have hd : (4 * r + 2) / 4 = r := by omega
        have hm : (4 * r + 2) % 4 = 2 := by omega
        have hs2 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by
          unfold sigmaResFlat; dsimp only; rw [hd, hm, hb]; rfl
        rw [hs1, hs2]; omega
    · rcases hj_cases with hj | hj | hj | hj
      · have hs1 : sigmaResFlat v p = 4 * r + 3 := by
          unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
        have hd : (4 * r + 3) / 4 = r := by omega
        have hm : (4 * r + 3) % 4 = 3 := by omega
        have hs2 : sigmaResFlat v (4 * r + 3) = 4 * r + 0 := by
          unfold sigmaResFlat; dsimp only; rw [hd, hm, hb]; rfl
        rw [hs1, hs2]; omega
      · have hs1 : sigmaResFlat v p = 4 * r + 2 := by
          unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
        have hd : (4 * r + 2) / 4 = r := by omega
        have hm : (4 * r + 2) % 4 = 2 := by omega
        have hs2 : sigmaResFlat v (4 * r + 2) = 4 * r + 1 := by
          unfold sigmaResFlat; dsimp only; rw [hd, hm, hb]; rfl
        rw [hs1, hs2]; omega
      · have hs1 : sigmaResFlat v p = 4 * r + 1 := by
          unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
        have hd : (4 * r + 1) / 4 = r := by omega
        have hm : (4 * r + 1) % 4 = 1 := by omega
        have hs2 : sigmaResFlat v (4 * r + 1) = 4 * r + 2 := by
          unfold sigmaResFlat; dsimp only; rw [hd, hm, hb]; rfl
        rw [hs1, hs2]; omega
      · have hs1 : sigmaResFlat v p = 4 * r + 0 := by
          unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
        have hd : (4 * r + 0) / 4 = r := by omega
        have hm : (4 * r + 0) % 4 = 0 := by omega
        have hs2 : sigmaResFlat v (4 * r + 0) = 4 * r + 3 := by
          unfold sigmaResFlat; dsimp only; rw [hd, hm, hb]; rfl
        rw [hs1, hs2]; omega

  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl [x]
    | cons y tl ih =>
        unfold insertSortedNat
        split_ifs with hle
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y tl)

  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl []
    | cons x tl ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList tl)).trans (ih.cons x)

  have h_model_count : ∀ (m a : ℕ),
      List.count a ((List.range m).flatMap (fun k => [k + 1, k + 1])) =
        if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
    intro m a
    induction m with
    | zero =>
        simp
        omega
    | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.count_append, ih]
        have htail : List.flatMap (fun k => [k + 1, k + 1]) [m] = [m + 1, m + 1] := rfl
        rw [htail, List.count_cons, List.count_cons, List.count_nil]
        by_cases ha : a = m + 1
        · subst ha
          have h2 : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
          simp [h2]
        · have hcond : (1 ≤ a ∧ a ≤ m + 1) ↔ (1 ≤ a ∧ a ≤ m) := by omega
          simp [beq_iff_eq, Ne.symm ha, hcond]

  have h_list_eq_range_getD : ∀ xs : List ℕ,
      xs = (List.range xs.length).map (fun q => xs.getD q 0) := by
    intro xs
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      exact (h_getD_lt xs 0 i hi1).symm

  have h_count_map_filter : ∀ (qs : List ℕ) (g : ℕ → ℕ) (lbl : ℕ),
      List.count lbl (qs.map g) = (qs.filter (fun q => g q == lbl)).length := by
    intro qs g lbl
    induction qs with
    | nil => rfl
    | cons q tl ih =>
        rw [List.map_cons, List.count_cons, List.filter_cons, ih]
        cases (g q == lbl) <;> simp

  have hc467_mate :
      (∀ p : ℕ, 4 * n ≤ p → sigmaArcFlat D p = p) ∧
      (∀ a ∈ diagramAllArcsFlat D, a ∈ Set.Icc 1 (2 * n)) ∧
      (∀ p : ℕ, p < 4 * n → sigmaArcFlat D p < 4 * n) ∧
      (∀ p q : ℕ, p < 4 * n → q < 4 * n →
        (q = sigmaArcFlat D p ↔
          q ≠ p ∧ (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0)) := by
    by_cases hn0 : n = 0
    · have h4n : 4 * D.length = 0 := by change 4 * n = 0; omega
      have h_id : ∀ p : ℕ, sigmaArcFlat D p = p := by
        intro p
        unfold sigmaArcFlat
        rw [h4n]
        rfl
      refine ⟨fun p _ => h_id p, ?_, ?_, ?_⟩
      · intro a ha
        cases h_arcs : diagramAllArcsFlat D with
        | nil => rw [h_arcs] at ha; cases ha
        | cons hd tl =>
            have hlen : (diagramAllArcsFlat D).length = 0 := by rw [hc1, hn0]
            rw [h_arcs] at hlen
            simp at hlen
      · intro p hp; omega
      · intro p q hp _; omega
    · have hwf : IsWellFormedDiagram D := by
        rcases hM_diag with ⟨h0, _⟩ | ⟨hwf, _⟩
        · exact False.elim (hn0 h0)
        · exact hwf
      have h_sort_eq : sortNatList (diagramAllArcsFlat D) =
          (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) := by
        unfold IsWellFormedDiagram isWellFormedDiagramBool at hwf
        rw [Bool.and_eq_true, beq_iff_eq] at hwf
        exact hwf.2
      have h_arcs_count : ∀ a : ℕ,
          List.count a (diagramAllArcsFlat D) = if 1 ≤ a ∧ a ≤ 2 * n then 2 else 0 := by
        intro a
        rw [← (h_sort_perm (diagramAllArcsFlat D)).count_eq a, h_sort_eq, h_model_count]
      have hc6_loc : ∀ a ∈ diagramAllArcsFlat D, a ∈ Set.Icc 1 (2 * n) := by
        intro a ha
        have hpos : 0 < List.count a (diagramAllArcsFlat D) := List.count_pos_iff.mpr ha
        rw [h_arcs_count a] at hpos
        split_ifs at hpos with h_in
        · exact Set.mem_Icc.mpr h_in
        · omega
      have h_getD_bounds : ∀ q < 4 * n,
          1 ≤ (diagramAllArcsFlat D).getD q 0 ∧ (diagramAllArcsFlat D).getD q 0 ≤ 2 * n := by
        intro q hq
        have hq_len : q < (diagramAllArcsFlat D).length := by rw [hc1]; exact hq
        rw [h_getD_lt _ 0 q hq_len]
        exact Set.mem_Icc.mp (hc6_loc _ (List.getElem_mem hq_len))
      have hc4_loc : ∀ p : ℕ, 4 * n ≤ p → sigmaArcFlat D p = p := by
        intro p hp
        have hp_len : (diagramAllArcsFlat D).length ≤ p := by rw [hc1]; exact hp
        have hp0 : (diagramAllArcsFlat D).getD p 0 = 0 := h_getD_ge _ 0 p hp_len
        have hnone : (List.range (4 * D.length)).find? (fun q =>
            (q != p) && ((diagramAllArcsFlat D).getD q 0 == (diagramAllArcsFlat D).getD p 0)) =
            none := by
          rw [List.find?_eq_none]
          intro q hq htrue
          have hq_lt : q < 4 * n := List.mem_range.mp hq
          have hq_ge1 : 1 ≤ (diagramAllArcsFlat D).getD q 0 := (h_getD_bounds q hq_lt).1
          rw [Bool.and_eq_true, beq_iff_eq, hp0] at htrue
          omega
        unfold sigmaArcFlat
        dsimp only
        rw [hnone]
      have h_mate : ∀ p < 4 * n,
          sigmaArcFlat D p < 4 * n ∧
          ∀ q < 4 * n,
            (q = sigmaArcFlat D p ↔
              q ≠ p ∧ (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0) := by
        intro p hp
        let arcs := diagramAllArcsFlat D
        let lbl := arcs.getD p 0
        have hlbl_bds : 1 ≤ lbl ∧ lbl ≤ 2 * n := h_getD_bounds p hp
        have hlbl_cnt : List.count lbl arcs = 2 := by
          rw [h_arcs_count lbl]
          simp only [hlbl_bds, and_self, ite_true]
        let qs := (List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)
        have hqs_nodup : qs.Nodup := List.Nodup.filter _ List.nodup_range
        have hqs_len : qs.length = 2 := by
          have harcs_map : arcs = (List.range (4 * n)).map (fun q => arcs.getD q 0) := by
            have h := h_list_eq_range_getD arcs
            rw [hc1] at h
            exact h
          have hcnt_eq : List.count lbl arcs = qs.length := by
            conv_lhs => rw [harcs_map]
            exact h_count_map_filter (List.range (4 * n)) (fun q => arcs.getD q 0) lbl
          omega
        have hqs_mem : ∀ q : ℕ, q ∈ qs ↔ q < 4 * n ∧ arcs.getD q 0 = lbl := by
          intro q
          simp [qs, beq_iff_eq]
        rcases hqs_eq : qs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
        · simp [hqs_eq] at hqs_len
        · simp [hqs_eq] at hqs_len
        · rw [hqs_eq] at hqs_nodup hqs_mem
          have hab : a ≠ b := by
            rw [List.nodup_cons] at hqs_nodup
            intro heq
            exact hqs_nodup.1 (by simp [heq])
          have hp_mem : p ∈ [a, b] := (hqs_mem p).mpr ⟨hp, rfl⟩
          have hp_ab : p = a ∨ p = b := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
            exact hp_mem
          let q₀ : ℕ := if p = a then b else a
          have hq₀_props : q₀ < 4 * n ∧ q₀ ≠ p ∧ arcs.getD q₀ 0 = lbl ∧
              ∀ q < 4 * n, (q ≠ p ∧ arcs.getD q 0 = lbl) ↔ q = q₀ := by
            rcases hp_ab with rfl | rfl
            · have hq₀_def : q₀ = b := by simp [q₀]
              rw [hq₀_def]
              have hb_props : b < 4 * n ∧ arcs.getD b 0 = lbl :=
                (hqs_mem b).mp (by simp)
              refine ⟨hb_props.1, hab.symm, hb_props.2, ?_⟩
              intro q hq
              constructor
              · rintro ⟨hq_ne, hq_lbl⟩
                have hq_in : q ∈ [p, b] := (hqs_mem q).mpr ⟨hq, hq_lbl⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
                rcases hq_in with rfl | rfl
                · exact False.elim (hq_ne rfl)
                · rfl
              · rintro rfl
                exact ⟨hab.symm, hb_props.2⟩
            · have hq₀_def : q₀ = a := by simp [q₀, hab.symm]
              rw [hq₀_def]
              have ha_props : a < 4 * n ∧ arcs.getD a 0 = lbl :=
                (hqs_mem a).mp (by simp)
              refine ⟨ha_props.1, hab, ha_props.2, ?_⟩
              intro q hq
              constructor
              · rintro ⟨hq_ne, hq_lbl⟩
                have hq_in : q ∈ [a, p] := (hqs_mem q).mpr ⟨hq, hq_lbl⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
                rcases hq_in with rfl | rfl
                · rfl
                · exact False.elim (hq_ne rfl)
              · rintro rfl
                exact ⟨hab, ha_props.2⟩
          rcases hopt : (List.range (4 * D.length)).find?
              (fun q => (q != p) && (arcs.getD q 0 == lbl)) with _ | z
          · exfalso
            have hnone := List.find?_eq_none.mp hopt q₀ (List.mem_range.mpr hq₀_props.1)
            apply hnone
            rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
            exact ⟨hq₀_props.2.1, hq₀_props.2.2.1⟩
          · have hz_lt : z < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
            have hz_pred := List.find?_some hopt
            rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hz_pred
            have hz_eq : z = q₀ := (hq₀_props.2.2.2 z hz_lt).mp hz_pred
            have hsig_eq : sigmaArcFlat D p = q₀ := by
              unfold sigmaArcFlat
              dsimp only
              change (match (List.range (4 * D.length)).find?
                (fun q => (q != p) && (arcs.getD q 0 == lbl)) with
                | some q => q | none => p) = q₀
              rw [hopt, hz_eq]
            rw [hsig_eq]
            refine ⟨hq₀_props.1, ?_⟩
            intro q hq
            exact (hq₀_props.2.2.2 q hq).symm
        · simp [hqs_eq] at hqs_len
      exact ⟨hc4_loc, hc6_loc, fun p hp => (h_mate p hp).1, fun p q hp hq => (h_mate p hp).2 q hq⟩

  have hc4 : ∀ p : ℕ, 4 * n ≤ p → sigmaArcFlat D p = p := hc467_mate.1
  have hc6 : ∀ a ∈ diagramAllArcsFlat D, a ∈ Set.Icc 1 (2 * n) := hc467_mate.2.1
  have h_sig_lt : ∀ p : ℕ, p < 4 * n → sigmaArcFlat D p < 4 * n := hc467_mate.2.2.1
  have hc7 : ∀ p q : ℕ, p < 4 * n → q < 4 * n →
      (q = sigmaArcFlat D p ↔
        q ≠ p ∧ (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0) :=
    hc467_mate.2.2.2

  have hc2 : ∀ p : ℕ, sigmaArcFlat D (sigmaArcFlat D p) = p := by
    intro p
    by_cases hp : p < 4 * n
    · let q₀ := sigmaArcFlat D p
      have hq₀ : q₀ < 4 * n := h_sig_lt p hp
      have hpq₀ : q₀ ≠ p ∧ (diagramAllArcsFlat D).getD q₀ 0 = (diagramAllArcsFlat D).getD p 0 :=
        (hc7 p q₀ hp hq₀).mp rfl
      exact ((hc7 q₀ p hq₀ hp).mpr ⟨hpq₀.1.symm, hpq₀.2.symm⟩).symm
    · have hp_ge : 4 * n ≤ p := by omega
      rw [hc4 p hp_ge, hc4 p hp_ge]

  have hc3 : ∀ p : ℕ, p < 4 * n ↔ sigmaArcFlat D p < 4 * n := by
    intro p
    by_cases hp : p < 4 * n
    · exact ⟨fun _ => h_sig_lt p hp, fun _ => hp⟩
    · have hp_ge : 4 * n ≤ p := by omega
      rw [hc4 p hp_ge]

  
  
  
  have h_dedup_mem : ∀ (xs : List ℕ) (y : ℕ), y ∈ dedupNat xs ↔ y ∈ xs := by
    intro xs y
    induction xs with
    | nil => simp [dedupNat]
    | cons x tl ih =>
        unfold dedupNat
        dsimp only
        split_ifs with hc
        · have hx : x ∈ dedupNat tl := List.contains_iff_mem.mp hc
          rw [List.mem_cons]
          constructor
          · intro hy; exact Or.inr (ih.mp hy)
          · rintro (rfl | hy)
            · exact hx
            · exact ih.mpr hy
        · simp only [List.mem_cons, ih]

  let F_step : List Bool → Finset ℕ → Finset ℕ := fun v A =>
    A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat v)

  have h_step_finset : ∀ (v : List Bool) (L : List ℕ),
      (leeStepPortFlat D v L).toFinset = F_step v L.toFinset := by
    intro v L
    ext y
    simp only [leeStepPortFlat, List.mem_toFinset, h_dedup_mem, List.mem_append, List.mem_map,
      F_step, Finset.mem_union, Finset.mem_image]

  have h_iter_finset : ∀ (v : List Bool) (p k : ℕ),
      (((leeStepPortFlat D v)^[k]) [p]).toFinset = ((F_step v)^[k]) {p} := by
    intro v p k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h_step_finset, ih]

  have hc8 : ∀ (v : List Bool) (p : ℕ), p < 4 * n → ∀ q : ℕ,
      (circleOfFlat D v p).contains q = true ↔
        q < 4 * n ∧ Relation.ReflTransGen (PortStepRel D v) p q := by
    intro v p hp q
    let A : ℕ → Finset ℕ := fun k => ((F_step v)^[k]) {p}
    have hA_succ : ∀ k : ℕ, A (k + 1) = F_step v (A k) := fun k =>
      Function.iterate_succ_apply' (F_step v) k {p}
    have h_sound : ∀ (k y : ℕ), y ∈ A k →
        y < 4 * n ∧ Relation.ReflTransGen (PortStepRel D v) p y := by
      intro k
      induction k with
      | zero =>
          intro y hy
          have hy_eq : y = p := Finset.mem_singleton.mp hy
          subst hy_eq
          exact ⟨hp, .refl⟩
      | succ k ih =>
          intro y hy
          rw [hA_succ k] at hy
          simp only [F_step, Finset.mem_union, Finset.mem_image] at hy
          rcases hy with (hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
          · exact ih y hy
          · obtain ⟨hx_lt, hx_rt⟩ := ih x hx
            exact ⟨(hc3 x).mp hx_lt, hx_rt.tail (Or.inl rfl)⟩
          · obtain ⟨hx_lt, hx_rt⟩ := ih x hx
            exact ⟨(hc5 v x).2.mp hx_lt, hx_rt.tail (Or.inr rfl)⟩
    have h_sub : ∀ k : ℕ, A k ⊆ A (k + 1) := by
      intro k x hx
      rw [hA_succ k]
      simp only [F_step, Finset.mem_union]
      exact Or.inl (Or.inl hx)
    have hp_in : ∀ k : ℕ, p ∈ A k := by
      intro k
      induction k with
      | zero => exact Finset.mem_singleton_self p
      | succ k ih => exact h_sub k ih
    have h_fix_shift : ∀ (j d : ℕ), A (j + 1) = A j → A (j + d) = A j := by
      intro j d hfix
      induction d with
      | zero => rfl
      | succ d ih =>
          have hstep : j + (d + 1) = (j + d) + 1 := by omega
          rw [hstep, hA_succ (j + d), ih, ← hA_succ j, hfix]
    have h_stab : F_step v (A (4 * n)) = A (4 * n) := by
      rw [← hA_succ (4 * n)]
      by_contra h_ne
      have h_all_ne : ∀ j ≤ 4 * n, A (j + 1) ≠ A j := by
        intro j hj h_eq
        have h4n_eq : A (4 * n) = A j := by
          have h := h_fix_shift j (4 * n - j) h_eq
          have hsum : j + (4 * n - j) = 4 * n := by omega
          rw [hsum] at h
          exact h
        have h4n1_eq : A (4 * n + 1) = A (4 * n) := by
          rw [hA_succ (4 * n), h4n_eq, ← hA_succ j, h_eq]
        exact h_ne h4n1_eq
      have h_card_lb : ∀ k ≤ 4 * n, k + 1 ≤ (A k).card := by
        intro k
        induction k with
        | zero =>
            intro _
            change 1 ≤ ({p} : Finset ℕ).card
            simp
        | succ k ih =>
            intro hk1
            have hk : k ≤ 4 * n := by omega
            have hssub : A k ⊂ A (k + 1) :=
              Finset.ssubset_iff_subset_ne.mpr ⟨h_sub k, (h_all_ne k hk).symm⟩
            have hlt : (A k).card < (A (k + 1)).card := Finset.card_lt_card hssub
            have hprev := ih hk
            omega
      have h_lb : 4 * n + 1 ≤ (A (4 * n)).card := h_card_lb (4 * n) (le_refl _)
      have h_sub_range : A (4 * n) ⊆ Finset.range (4 * n) := by
        intro y hy
        exact Finset.mem_range.mpr (h_sound (4 * n) y hy).1
      have h_ub : (A (4 * n)).card ≤ 4 * n := by
        have h := Finset.card_le_card h_sub_range
        rw [Finset.card_range] at h
        exact h
      omega
    have h_complete : ∀ z : ℕ,
        Relation.ReflTransGen (PortStepRel D v) p z → z ∈ A (4 * n) := by
      intro z hrt
      induction hrt with
      | refl => exact hp_in (4 * n)
      | tail _ hstep ih =>
          rw [← h_stab]
          simp only [F_step, Finset.mem_union, Finset.mem_image]
          rcases hstep with rfl | rfl
          · exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
          · exact Or.inr ⟨_, ih, rfl⟩
    have h_mem_iff : q ∈ A (4 * n) ↔ (circleOfFlat D v p).contains q = true := by
      rw [List.contains_iff_mem, ← List.mem_toFinset]
      unfold circleOfFlat
      change q ∈ ((F_step v)^[4 * n]) {p} ↔ q ∈ (((leeStepPortFlat D v)^[4 * n]) [p]).toFinset
      rw [h_iter_finset v p (4 * n)]
    rw [← h_mem_iff]
    exact ⟨h_sound (4 * n) q, fun ⟨_, hrt⟩ => h_complete q hrt⟩

  have h_step_symm : ∀ (v : List Bool) (x y : ℕ),
      PortStepRel D v x y → PortStepRel D v y x := by
    intro v x y hxy
    rcases hxy with rfl | rfl
    · exact Or.inl (hc2 x).symm
    · exact Or.inr (hc5 v x).1.symm

  have h_rt_symm : ∀ (v : List Bool) (a b : ℕ),
      Relation.ReflTransGen (PortStepRel D v) a b →
        Relation.ReflTransGen (PortStepRel D v) b a := by
    intro v a b hrt
    induction hrt with
    | refl => exact .refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (h_step_symm v _ _ hstep) ih

  have hc9 : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
      sameCircleFlat D v p q = sameCircleFlat D v q p := by
    intro v p q hp hq
    apply Bool.eq_iff_iff.mpr
    unfold sameCircleFlat
    rw [hc8 v p hp q, hc8 v q hq p]
    exact ⟨fun ⟨_, h⟩ => ⟨hp, h_rt_symm v p q h⟩, fun ⟨_, h⟩ => ⟨hq, h_rt_symm v q p h⟩⟩

  have hc10 : ∀ (v : List Bool) (p q r : ℕ), p < 4 * n → q < 4 * n → r < 4 * n →
      sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
      sameCircleFlat D v p r = true := by
    intro v p q r hp hq _ hpq hqr
    unfold sameCircleFlat at hpq hqr ⊢
    rw [hc8 v p hp q] at hpq
    rw [hc8 v q hq r] at hqr
    rw [hc8 v p hp r]
    exact ⟨hqr.1, hpq.2.trans hqr.2⟩

  have hc11 : ∀ v : List Bool,
      (circleRepsFlat D v).Nodup ∧
      (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
      (∀ p < 4 * n, ∃! r : ℕ, r ∈ circleRepsFlat D v ∧ sameCircleFlat D v p r = true) := by
    intro v
    have h_reps_nodup : (circleRepsFlat D v).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have h_reps_lt : ∀ r ∈ circleRepsFlat D v, r < 4 * n := by
      intro r hr
      unfold circleRepsFlat at hr
      exact List.mem_range.mp (List.mem_filter.mp hr).1
    have h_same_fn_eq : ∀ p x : ℕ, p < 4 * n → x < 4 * n → sameCircleFlat D v p x = true →
        (fun q => sameCircleFlat D v x q) = (fun q => sameCircleFlat D v p q) := by
      intro p x hp hx hpx
      funext q
      apply Bool.eq_iff_iff.mpr
      by_cases hq : q < 4 * n
      · constructor
        · intro hxq
          exact hc10 v p x q hp hx hq hpx hxq
        · intro hpq
          have hxp : sameCircleFlat D v x p = true := by rw [hc9 v x p hx hp]; exact hpx
          exact hc10 v x p q hx hp hq hxp hpq
      · constructor
        · intro hxq
          unfold sameCircleFlat at hxq
          exact False.elim (hq ((hc8 v x hx q).mp hxq).1)
        · intro hpq
          unfold sameCircleFlat at hpq
          exact False.elim (hq ((hc8 v p hp q).mp hpq).1)
    refine ⟨h_reps_nodup, h_reps_lt, ?_⟩
    intro p hp
    have hpp : sameCircleFlat D v p p = true := by
      unfold sameCircleFlat
      exact (hc8 v p hp p).mpr ⟨hp, .refl⟩
    rcases hfind : (List.range (4 * D.length)).find? (fun q => sameCircleFlat D v p q) with _ | r₀
    · exfalso
      exact List.find?_eq_none.mp hfind p (List.mem_range.mpr hp) hpp
    · have hr₀_lt : r₀ < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hpr₀ : sameCircleFlat D v p r₀ = true := List.find?_some hfind
      have hr₀_mem : r₀ ∈ circleRepsFlat D v := by
        unfold circleRepsFlat
        rw [List.mem_filter, List.mem_range, beq_iff_eq]
        refine ⟨hr₀_lt, ?_⟩
        rw [h_same_fn_eq p r₀ hp hr₀_lt hpr₀]
        exact hfind
      refine ExistsUnique.intro r₀ ⟨hr₀_mem, hpr₀⟩ ?_
      rintro r' ⟨hr'_mem, hpr'⟩
      unfold circleRepsFlat at hr'_mem
      rw [List.mem_filter, List.mem_range, beq_iff_eq] at hr'_mem
      rcases hr'_mem with ⟨hr'_lt, hr'_find⟩
      rw [h_same_fn_eq p r' hp hr'_lt hpr', hfind] at hr'_find
      injection hr'_find with heq
      exact heq.symm

  
  
  
  have hc12 : ∀ (v f : List Bool), isValidLeeGen D (v, f) = true →
      ∀ p q : ℕ, p < 4 * n → q < 4 * n →
        sameCircleFlat D v p q = true → f.getD p false = f.getD q false := by
    intro v f hval p q hp _ hpq
    unfold isValidLeeGen at hval
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hval
    have h_step_f : ∀ x < 4 * n,
        f.getD (sigmaArcFlat D x) false = f.getD x false ∧
        f.getD (sigmaResFlat v x) false = f.getD x false := hval.2
    unfold sameCircleFlat at hpq
    have hrt : Relation.ReflTransGen (PortStepRel D v) p q := ((hc8 v p hp q).mp hpq).2
    have h_ind : ∀ z : ℕ, Relation.ReflTransGen (PortStepRel D v) p z →
        z < 4 * n ∧ f.getD p false = f.getD z false := by
      intro z hz
      induction hz with
      | refl => exact ⟨hp, rfl⟩
      | tail _ hstep ih =>
          obtain ⟨hx_lt, h_eq⟩ := ih
          rcases hstep with rfl | rfl
          · exact ⟨(hc3 _).mp hx_lt, h_eq.trans (h_step_f _ hx_lt).1.symm⟩
          · exact ⟨(hc5 v _).2.mp hx_lt, h_eq.trans (h_step_f _ hx_lt).2.symm⟩
    exact (h_ind q hrt).2

  have hc13 : ∀ k : ℕ,
      (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
    intro k
    induction k with
    | zero =>
        refine ⟨List.nodup_singleton [], ?_⟩
        intro bs
        simp [allBoolLists]
    | succ k ih =>
        unfold allBoolLists
        dsimp only
        refine ⟨?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨ih.1.map (fun a b h => by injection h),
            ih.1.map (fun a b h => by injection h), ?_⟩
          intro x hx y hy hxy
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
          cases hxy
        · intro bs
          cases bs with
          | nil => simp
          | cons b tl =>
              cases b <;> simp [ih.2]

  have h_bool_ext : ∀ f₁ f₂ : List Bool,
      f₁.length = 4 * n → f₂.length = 4 * n →
      (∀ p < 4 * n, f₁.getD p false = f₂.getD p false) → f₁ = f₂ := by
    intro f₁ f₂ hl₁ hl₂ hpt
    apply List.ext_getElem (hl₁.trans hl₂.symm)
    intro i hi₁ hi₂
    have hi_n : i < 4 * n := by omega
    rw [← h_getD_lt f₁ false i hi₁, ← h_getD_lt f₂ false i hi₂]
    exact hpt i hi_n

  have h_set_len : ∀ (C : List ℕ) (b : Bool) (f : List Bool),
      (setCircleLabelFlat n C b f).length = 4 * n := by
    intro C b f
    simp [setCircleLabelFlat]

  have h_set_getD : ∀ (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ),
      p < 4 * n →
      (setCircleLabelFlat n C b f).getD p false =
        if C.contains p then b else f.getD p false := by
    intro C b f p hp
    unfold setCircleLabelFlat
    exact h_getD_range_map (4 * n) (fun q => if C.contains q then b else f.getD q false) false p hp

  have h_rep_getD : ∀ p < 4 * n, (List.replicate (4 * n) false).getD p false = false := by
    intro p hp
    have hlen : p < (List.replicate (4 * n) false).length := by simp [hp]
    rw [h_getD_lt _ false p hlen]
    simp

  have h_circle_labelings : ∀ v : List Bool,
      (allCircleLabelingsFlat D v).Nodup ∧
      ∀ f : List Bool, f ∈ allCircleLabelingsFlat D v ↔
        f.length = 4 * n ∧
        (∀ r ∈ circleRepsFlat D v, ∀ p < 4 * n,
          sameCircleFlat D v r p = true → f.getD p false = f.getD r false) := by
    intro v
    let stepFn : ℕ → List (List Bool) → List (List Bool) := fun rep acc =>
      let c := circleOfFlat D v rep
      acc.map (fun f => setCircleLabelFlat n c false f) ++
      acc.map (fun f => setCircleLabelFlat n c true f)
    have h_fold : ∀ rs : List ℕ,
        rs.Nodup →
        (∀ r ∈ rs, r < 4 * n) →
        (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, ∀ x < 4 * n,
          sameCircleFlat D v r₁ x = true → sameCircleFlat D v r₂ x = true → r₁ = r₂) →
        (rs.foldr stepFn [List.replicate (4 * n) false]).Nodup ∧
        ∀ f : List Bool, f ∈ rs.foldr stepFn [List.replicate (4 * n) false] ↔
          f.length = 4 * n ∧
          (∀ r ∈ rs, ∀ p < 4 * n,
            sameCircleFlat D v r p = true → f.getD p false = f.getD r false) ∧
          (∀ p < 4 * n,
            (∀ r ∈ rs, sameCircleFlat D v r p = false) → f.getD p false = false) := by
      intro rs
      induction rs with
      | nil =>
          intro _ _ _
          refine ⟨List.nodup_singleton _, ?_⟩
          intro f
          simp only [List.foldr_nil, List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
            implies_true, true_and]
          constructor
          · rintro rfl
            exact ⟨by simp, fun p hp _ => h_rep_getD p hp⟩
          · rintro ⟨hlen, hzero⟩
            apply h_bool_ext f (List.replicate (4 * n) false) hlen (by simp)
            intro p hp
            rw [hzero p hp trivial, h_rep_getD p hp]
      | cons rep tl ih =>
          intro hrs_nodup hrs_lt hrs_disj
          rw [List.nodup_cons] at hrs_nodup
          rcases hrs_nodup with ⟨hrep_not_tl, htl_nodup⟩
          have hrep_lt : rep < 4 * n := hrs_lt rep (by simp)
          have htl_lt : ∀ r ∈ tl, r < 4 * n := fun r hr => hrs_lt r (by simp [hr])
          have htl_disj : ∀ r₁ ∈ tl, ∀ r₂ ∈ tl, ∀ x < 4 * n,
              sameCircleFlat D v r₁ x = true → sameCircleFlat D v r₂ x = true → r₁ = r₂ :=
            fun r₁ hr₁ r₂ hr₂ x hx h1 h2 =>
              hrs_disj r₁ (by simp [hr₁]) r₂ (by simp [hr₂]) x hx h1 h2
          obtain ⟨h_acc_nodup, h_acc_mem⟩ := ih htl_nodup htl_lt htl_disj
          let acc := tl.foldr stepFn [List.replicate (4 * n) false]
          let c := circleOfFlat D v rep
          have hrep_self : sameCircleFlat D v rep rep = true := by
            unfold sameCircleFlat
            exact (hc8 v rep hrep_lt rep).mpr ⟨hrep_lt, .refl⟩
          have hc_eq : ∀ q : ℕ, c.contains q = sameCircleFlat D v rep q := fun _ => rfl
          have h_disj_tl : ∀ r ∈ tl, ∀ x < 4 * n,
              sameCircleFlat D v r x = true → sameCircleFlat D v rep x = false := by
            intro r hr x hx hrx
            by_cases hrepx : sameCircleFlat D v rep x = true
            · exfalso
              have heq := hrs_disj rep (by simp) r (by simp [hr]) x hx hrepx hrx
              subst heq
              exact hrep_not_tl hr
            · exact Bool.eq_false_iff.mpr hrepx
          have h_disj_rep : ∀ x < 4 * n,
              sameCircleFlat D v rep x = true → ∀ r ∈ tl, sameCircleFlat D v r x = false := by
            intro x hx hrepx r hr
            by_cases hrx : sameCircleFlat D v r x = true
            · exfalso
              have heq := hrs_disj rep (by simp) r (by simp [hr]) x hx hrepx hrx
              subst heq
              exact hrep_not_tl hr
            · exact Bool.eq_false_iff.mpr hrx
          have h_inj_b : ∀ b : Bool,
              ∀ f₁ ∈ acc, ∀ f₂ ∈ acc,
                setCircleLabelFlat n c b f₁ = setCircleLabelFlat n c b f₂ → f₁ = f₂ := by
            intro b f₁ hf₁ f₂ hf₂ heq
            have hf₁_p := (h_acc_mem f₁).mp hf₁
            have hf₂_p := (h_acc_mem f₂).mp hf₂
            apply h_bool_ext f₁ f₂ hf₁_p.1 hf₂_p.1
            intro p hp
            cases hcp : sameCircleFlat D v rep p
            · have h_at_p : (setCircleLabelFlat n c b f₁).getD p false =
                  (setCircleLabelFlat n c b f₂).getD p false := by rw [heq]
              rw [h_set_getD c b f₁ p hp, h_set_getD c b f₂ p hp, hc_eq p, hcp] at h_at_p
              simpa using h_at_p
            · have h1 := hf₁_p.2.2 p hp (h_disj_rep p hp hcp)
              have h2 := hf₂_p.2.2 p hp (h_disj_rep p hp hcp)
              rw [h1, h2]
          refine ⟨?_, ?_⟩
          · change (stepFn rep acc).Nodup
            dsimp only [stepFn]
            rw [List.nodup_append]
            refine ⟨h_acc_nodup.map_on (h_inj_b false), h_acc_nodup.map_on (h_inj_b true), ?_⟩
            intro g₁ hg₁ g₂ hg₂ hg_eq
            rcases List.mem_map.mp hg₁ with ⟨f₁, _, rfl⟩
            rcases List.mem_map.mp hg₂ with ⟨f₂, _, rfl⟩
            have h_at_rep : (setCircleLabelFlat n c false f₁).getD rep false =
                (setCircleLabelFlat n c true f₂).getD rep false := by rw [hg_eq]
            rw [h_set_getD c false f₁ rep hrep_lt, h_set_getD c true f₂ rep hrep_lt,
              hc_eq rep, hrep_self] at h_at_rep
            cases h_at_rep
          · intro f
            change f ∈ stepFn rep acc ↔ _
            constructor
            · intro hf_in
              dsimp only [stepFn] at hf_in
              have hex : ∃ (b : Bool) (f₀ : List Bool),
                  f₀ ∈ acc ∧ f = setCircleLabelFlat n c b f₀ := by
                rcases List.mem_append.mp hf_in with hL | hR
                · rcases List.mem_map.mp hL with ⟨f₀, hf₀, rfl⟩
                  exact ⟨false, f₀, hf₀, rfl⟩
                · rcases List.mem_map.mp hR with ⟨f₀, hf₀, rfl⟩
                  exact ⟨true, f₀, hf₀, rfl⟩
              rcases hex with ⟨b, f₀, hf₀, rfl⟩
              have hf₀_p := (h_acc_mem f₀).mp hf₀
              refine ⟨h_set_len c b f₀, ?_, ?_⟩
              · intro r hr p hp hrp
                rw [List.mem_cons] at hr
                rcases hr with rfl | hr_tl
                · rw [h_set_getD c b f₀ p hp, h_set_getD c b f₀ r hrep_lt,
                    hc_eq p, hc_eq r, hrp, hrep_self]
                  rfl
                · have hr_lt : r < 4 * n := htl_lt r hr_tl
                  have hrr : sameCircleFlat D v r r = true := by
                    unfold sameCircleFlat
                    exact (hc8 v r hr_lt r).mpr ⟨hr_lt, .refl⟩
                  have hcp_f : sameCircleFlat D v rep p = false := h_disj_tl r hr_tl p hp hrp
                  have hcr_f : sameCircleFlat D v rep r = false := h_disj_tl r hr_tl r hr_lt hrr
                  rw [h_set_getD c b f₀ p hp, h_set_getD c b f₀ r hr_lt,
                    hc_eq p, hc_eq r, hcp_f, hcr_f]
                  simpa using hf₀_p.2.1 r hr_tl p hp hrp
              · intro p hp h_out
                have hcp_f : sameCircleFlat D v rep p = false := h_out rep (by simp)
                have htl_out : ∀ r ∈ tl, sameCircleFlat D v r p = false :=
                  fun r hr => h_out r (by simp [hr])
                rw [h_set_getD c b f₀ p hp, hc_eq p, hcp_f]
                simpa using hf₀_p.2.2 p hp htl_out
            · rintro ⟨hf_len, hf_const, hf_out⟩
              let b := f.getD rep false
              let f₀ := setCircleLabelFlat n c false f
              have hf₀_in : f₀ ∈ acc := by
                rw [h_acc_mem]
                refine ⟨h_set_len c false f, ?_, ?_⟩
                · intro r hr_tl p hp hrp
                  have hr_lt : r < 4 * n := htl_lt r hr_tl
                  have hrr : sameCircleFlat D v r r = true := by
                    unfold sameCircleFlat
                    exact (hc8 v r hr_lt r).mpr ⟨hr_lt, .refl⟩
                  have hcp_f : sameCircleFlat D v rep p = false := h_disj_tl r hr_tl p hp hrp
                  have hcr_f : sameCircleFlat D v rep r = false := h_disj_tl r hr_tl r hr_lt hrr
                  rw [h_set_getD c false f p hp, h_set_getD c false f r hr_lt,
                    hc_eq p, hc_eq r, hcp_f, hcr_f]
                  simpa using hf_const r (by simp [hr_tl]) p hp hrp
                · intro p hp htl_out
                  rw [h_set_getD c false f p hp, hc_eq p]
                  cases hcp : sameCircleFlat D v rep p
                  · simp only [Bool.false_eq_true, ite_false]
                    apply hf_out p hp
                    intro r hr
                    rw [List.mem_cons] at hr
                    rcases hr with rfl | hr_tl
                    · exact hcp
                    · exact htl_out r hr_tl
                  · simp
              have hf_recon : setCircleLabelFlat n c b f₀ = f := by
                apply h_bool_ext _ _ (h_set_len c b f₀) hf_len
                intro p hp
                rw [h_set_getD c b f₀ p hp, hc_eq p]
                cases hcp : sameCircleFlat D v rep p
                · simp only [Bool.false_eq_true, ite_false]
                  rw [h_set_getD c false f p hp, hc_eq p, hcp]
                  simp
                · simp only [ite_true]
                  exact (hf_const rep (by simp) p hp hcp).symm
              dsimp only [stepFn]
              rw [List.mem_append]
              cases hb : b
              · left
                rw [List.mem_map]
                refine ⟨f₀, hf₀_in, ?_⟩
                rw [← hb]
                exact hf_recon
              · right
                rw [List.mem_map]
                refine ⟨f₀, hf₀_in, ?_⟩
                rw [← hb]
                exact hf_recon
    obtain ⟨hreps_nodup, hreps_lt, hreps_uniq⟩ := hc11 v
    have hreps_disj : ∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, ∀ x < 4 * n,
        sameCircleFlat D v r₁ x = true → sameCircleFlat D v r₂ x = true → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ x hx h1 h2
      have hr₁_lt : r₁ < 4 * n := hreps_lt r₁ hr₁
      have hr₂_lt : r₂ < 4 * n := hreps_lt r₂ hr₂
      have hx1 : sameCircleFlat D v x r₁ = true := by rw [hc9 v x r₁ hx hr₁_lt]; exact h1
      have hx2 : sameCircleFlat D v x r₂ = true := by rw [hc9 v x r₂ hx hr₂_lt]; exact h2
      obtain ⟨r₀, _, hr₀_u⟩ := hreps_uniq x hx
      have e1 : r₁ = r₀ := hr₀_u r₁ ⟨hr₁, hx1⟩
      have e2 : r₂ = r₀ := hr₀_u r₂ ⟨hr₂, hx2⟩
      exact e1.trans e2.symm
    obtain ⟨h_cl_nodup, h_cl_iff⟩ := h_fold (circleRepsFlat D v) hreps_nodup hreps_lt hreps_disj
    refine ⟨h_cl_nodup, ?_⟩
    intro f
    unfold allCircleLabelingsFlat
    change f ∈ (circleRepsFlat D v).foldr stepFn [List.replicate (4 * n) false] ↔ _
    rw [h_cl_iff f]
    refine ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, ?_⟩⟩
    intro p hp h_none
    obtain ⟨r₀, ⟨hr₀_mem, hpr₀⟩, _⟩ := hreps_uniq p hp
    have hr₀_lt : r₀ < 4 * n := hreps_lt r₀ hr₀_mem
    have hr₀p : sameCircleFlat D v r₀ p = true := by rw [hc9 v r₀ p hr₀_lt hp]; exact hpr₀
    have hfalse := h_none r₀ hr₀_mem
    rw [hr₀p] at hfalse
    cases hfalse

  have h_flatMap_nodup : ∀ {α β : Type} (xs : List α) (G : α → List β),
      xs.Nodup →
      (∀ x ∈ xs, (G x).Nodup) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → ∀ y, y ∈ G x₁ → y ∈ G x₂ → False) →
      (xs.flatMap G).Nodup := by
    intro α β xs G
    induction xs with
    | nil =>
        intro _ _ _
        simp
    | cons x tl ih =>
        intro h_nd h_G h_disj
        rw [List.nodup_cons] at h_nd
        rcases h_nd with ⟨hx_not_tl, htl_nd⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨h_G x (by simp),
          ih htl_nd (fun z hz => h_G z (by simp [hz]))
            (fun z₁ hz₁ z₂ hz₂ hne y hy₁ hy₂ =>
              h_disj z₁ (by simp [hz₁]) z₂ (by simp [hz₂]) hne y hy₁ hy₂),
          ?_⟩
        intro y hy₁ y' hy₂ hy_eq
        subst hy_eq
        rcases List.mem_flatMap.mp hy₂ with ⟨x₂, hx₂_tl, hy_x₂⟩
        have hne : x ≠ x₂ := by
          intro heq
          subst heq
          exact hx_not_tl hx₂_tl
        exact h_disj x (by simp) x₂ (by simp [hx₂_tl]) hne y hy₁ hy_x₂

  have hc14 : (allValidLeeGens D).Nodup ∧
      ∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true := by
    refine ⟨?_, ?_⟩
    · unfold allValidLeeGens
      apply h_flatMap_nodup (allBoolLists D.length)
        (fun v => (allCircleLabelingsFlat D v).map (fun f => (v, f)))
      · exact (hc13 D.length).1
      · intro v _
        exact (h_circle_labelings v).1.map (fun f₁ f₂ h => by injection h)
      · intro v₁ _ v₂ _ hne y hy₁ hy₂
        rcases List.mem_map.mp hy₁ with ⟨f₁, _, rfl⟩
        rcases List.mem_map.mp hy₂ with ⟨f₂, _, heq⟩
        injection heq with hv_eq _
        exact hne hv_eq.symm
    · intro g
      rcases g with ⟨v, f⟩
      unfold allValidLeeGens
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨v', hv'_mem, hpair⟩
        rcases List.mem_map.mp hpair with ⟨f', hf'_mem, heq⟩
        injection heq with hv_eq hf_eq
        subst hv_eq hf_eq
        have hv_len : v'.length = n := ((hc13 D.length).2 v').mp hv'_mem
        obtain ⟨hf_len, hf_const⟩ := ((h_circle_labelings v').2 f').mp hf'_mem
        unfold isValidLeeGen
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨hv_len, hf_len⟩, ?_⟩
        intro p hp
        obtain ⟨_, hreps_lt, hreps_uniq⟩ := hc11 v'
        obtain ⟨r₀, ⟨hr₀_mem, hpr₀⟩, _⟩ := hreps_uniq p hp
        have hr₀_lt : r₀ < 4 * n := hreps_lt r₀ hr₀_mem
        have hr₀p : sameCircleFlat D v' r₀ p = true := by
          rw [hc9 v' r₀ p hr₀_lt hp]; exact hpr₀
        have hp_arc_lt : sigmaArcFlat D p < 4 * n := (hc3 p).mp hp
        have hp_res_lt : sigmaResFlat v' p < 4 * n := (hc5 v' p).2.mp hp
        have hp_arc_same : sameCircleFlat D v' p (sigmaArcFlat D p) = true := by
          unfold sameCircleFlat
          exact (hc8 v' p hp _).mpr ⟨hp_arc_lt, Relation.ReflTransGen.single (Or.inl rfl)⟩
        have hp_res_same : sameCircleFlat D v' p (sigmaResFlat v' p) = true := by
          unfold sameCircleFlat
          exact (hc8 v' p hp _).mpr ⟨hp_res_lt, Relation.ReflTransGen.single (Or.inr rfl)⟩
        have hr₀_arc : sameCircleFlat D v' r₀ (sigmaArcFlat D p) = true :=
          hc10 v' r₀ p (sigmaArcFlat D p) hr₀_lt hp hp_arc_lt hr₀p hp_arc_same
        have hr₀_res : sameCircleFlat D v' r₀ (sigmaResFlat v' p) = true :=
          hc10 v' r₀ p (sigmaResFlat v' p) hr₀_lt hp hp_res_lt hr₀p hp_res_same
        have eq_p := hf_const r₀ hr₀_mem p hp hr₀p
        have eq_arc := hf_const r₀ hr₀_mem (sigmaArcFlat D p) hp_arc_lt hr₀_arc
        have eq_res := hf_const r₀ hr₀_mem (sigmaResFlat v' p) hp_res_lt hr₀_res
        exact ⟨eq_arc.trans eq_p.symm, eq_res.trans eq_p.symm⟩
      · intro hval
        have hval' := hval
        unfold isValidLeeGen at hval'
        simp only [Bool.and_eq_true, beq_iff_eq] at hval'
        have hv_mem : v ∈ allBoolLists D.length := ((hc13 D.length).2 v).mpr hval'.1.1
        have hf_mem : f ∈ allCircleLabelingsFlat D v := by
          rw [(h_circle_labelings v).2]
          refine ⟨hval'.1.2, ?_⟩
          intro r hr p hp hrp
          have hr_lt : r < 4 * n := (hc11 v).2.1 r hr
          exact (hc12 v f hval r p hr_lt hp hrp).symm
        refine ⟨v, hv_mem, List.mem_map.mpr ⟨f, hf_mem, rfl⟩⟩

  have hc15 : (allValidLinkLeeGens M).Nodup ∧
      ∀ g : LinkLeeGen, g ∈ allValidLinkLeeGens M ↔
        isValidLeeGen D (g.1, g.2.1) = true ∧ g.2.2.length = M.numFree := by
    refine ⟨?_, ?_⟩
    · unfold allValidLinkLeeGens
      apply h_flatMap_nodup (allValidLeeGens D)
        (fun g₀ => (allBoolLists M.numFree).map (fun ff => (g₀.1, g₀.2, ff)))
      · exact hc14.1
      · intro g₀ _
        exact (hc13 M.numFree).1.map (fun ff₁ ff₂ h => by
          injection h with _ h₂
          injection h₂ with _ hff)
      · intro g₁ _ g₂ _ hne y hy₁ hy₂
        rcases List.mem_map.mp hy₁ with ⟨ff₁, _, rfl⟩
        rcases List.mem_map.mp hy₂ with ⟨ff₂, _, heq⟩
        apply hne
        rcases g₁ with ⟨v₁, fp₁⟩
        rcases g₂ with ⟨v₂, fp₂⟩
        injection heq with hv hrest
        injection hrest with hfp _
        subst hv hfp
        rfl
    · intro g
      rcases g with ⟨v, fp, ff⟩
      unfold allValidLinkLeeGens
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨⟨v', fp'⟩, hg₀_mem, hmap⟩
        rcases List.mem_map.mp hmap with ⟨ff', hff'_mem, heq⟩
        injection heq with hv hrest
        injection hrest with hfp hff
        subst hv hfp hff
        exact ⟨(hc14.2 (v', fp')).mp hg₀_mem, ((hc13 M.numFree).2 ff').mp hff'_mem⟩
      · rintro ⟨hval, hlen⟩
        refine ⟨(v, fp), (hc14.2 (v, fp)).mpr hval,
          List.mem_map.mpr ⟨ff, ((hc13 M.numFree).2 ff).mpr hlen, rfl⟩⟩

  
  
  
  have h_refPortIn_eq : ∀ (r j p : ℕ) (hr : r < D.length),
      p / 4 = r → p % 4 = j →
      refPortIn D p = match j with
        | 0 => true
        | 1 => !crossingIsPos (D[r]'hr)
        | 2 => false
        | _ => crossingIsPos (D[r]'hr) := by
    intro r j p hr hdiv hmod
    unfold refPortIn
    dsimp only
    subst hdiv hmod
    simp only [hr, ↓reduceDIte]
    rfl

  have hc16 : ∀ (rootPos : Bool) (σ : List Bool),
      IsValidLinkOri M (permissibleOri M rootPos σ) := by
    intro rootPos σ
    let signs := rootPos :: σ
    let o := permissibleOri M rootPos σ
    have ho1_getD : ∀ p < 4 * n,
        o.1.getD p false =
          (refPortIn D p == signs.getD (M.portSurfComp.getD p 0) false) := by
      intro p hp
      exact h_getD_range_map (4 * n)
        (fun q => refPortIn D q == signs.getD (M.portSurfComp.getD q 0) false) false p hp
    refine ⟨by simp [permissibleOri], by simp [permissibleOri], ?_, ?_⟩
    · intro p hp
      change p < 4 * n at hp
      have hn_ne : n ≠ 0 := by omega
      have href_arc : refPortIn D (sigmaArcFlat D p) = !refPortIn D p := by
        rcases hM_diag with ⟨h0, _⟩ | ⟨_, href⟩
        · exact False.elim (hn_ne h0)
        · exact href p hp
      have hq : sigmaArcFlat D p < 4 * n := (hc3 p).mp hp
      rw [ho1_getD (sigmaArcFlat D p) hq, ho1_getD p hp, href_arc, hPSC_arc p hp]
      exact h_not_beq_eq (refPortIn D p) (signs.getD (M.portSurfComp.getD p 0) false)
    · intro r hr j hj
      change r < n at hr
      have hp₁ : 4 * r + j < 4 * n := by omega
      have hp₂ : 4 * r + (j + 2) % 4 < 4 * n := by omega
      have href_opp : refPortIn D (4 * r + (j + 2) % 4) = !refPortIn D (4 * r + j) := by
        rw [h_refPortIn_eq r ((j + 2) % 4) (4 * r + (j + 2) % 4) hr (by omega) (by omega),
          h_refPortIn_eq r j (4 * r + j) hr (by omega) (by omega)]
        have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj_cases with rfl | rfl | rfl | rfl <;>
          cases crossingIsPos (D[r]'hr) <;> rfl
      rw [ho1_getD (4 * r + (j + 2) % 4) hp₂, ho1_getD (4 * r + j) hp₁,
        href_opp, hPSC_opp r hr j hj]
      exact h_not_beq_eq (refPortIn D (4 * r + j))
        (signs.getD (M.portSurfComp.getD (4 * r + j) 0) false)

  have hc17 : ∀ o : List Bool × List Bool, IsValidLinkOri M o →
      ∀ p q : ℕ, p < 4 * n → q < 4 * n →
        sameCircleFlat D (oriRes M o) p q = true → portRightCol M o p = portRightCol M o q := by
    intro o ho p q hp _ hpq
    rcases ho with ⟨ho1_len, ho2_len, ho_arc, ho_opp⟩
    let cb : ℕ → Bool := fun x => M.cornerColor.getD x false
    have hcb_pred : ∀ r < n, ∀ j < 4, cb (4 * r + (j + 3) % 4) = !cb (4 * r + j) := by
      intro r hr j hj
      let j₃ := (j + 3) % 4
      have hj₃ : j₃ < 4 := Nat.mod_lt _ (by decide)
      have hj₃_succ : (j₃ + 1) % 4 = j := by omega
      have hstep := hCB1 r hr j₃ hj₃
      change cb (4 * r + (j₃ + 1) % 4) = !cb (4 * r + j₃) at hstep
      rw [hj₃_succ] at hstep
      change cb (4 * r + j₃) = !cb (4 * r + j)
      rw [hstep, Bool.not_not]
    have hcb_arc : ∀ x < 4 * n, cb (sigmaArcFlat D x) = !cb x := by
      intro x hx
      let r := x / 4
      let j := x % 4
      have hr : r < n := by omega
      have hj : j < 4 := Nat.mod_lt x (by decide)
      have hx_eq : 4 * r + j = x := by omega
      rw [← hx_eq]
      change M.cornerColor.getD (sigmaArcFlat D (4 * r + j)) false = !cb (4 * r + j)
      rw [hCB2 r hr j hj]
      exact hcb_pred r hr j hj
    have hcb_res : ∀ (w : List Bool) (x : ℕ), x < 4 * n → cb (sigmaResFlat w x) = !cb x := by
      intro w x hx
      let r := x / 4
      let j := x % 4
      have hr_eq : x / 4 = r := rfl
      have hj_eq : x % 4 = j := rfl
      have hr : r < n := by omega
      have hj : j < 4 := Nat.mod_lt x (by decide)
      have hx_eq : 4 * r + j = x := by omega
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      cases hb : w.getD r false
      · rcases hj_cases with hj_v | hj_v | hj_v | hj_v
        · have hs : sigmaResFlat w x = 4 * r + (0 + 1) % 4 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj_v]; rfl
          rw [hs, ← hx_eq, hj_v]; exact hCB1 r hr 0 (by decide)
        · have hs : sigmaResFlat w x = 4 * r + (1 + 3) % 4 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj_v]; rfl
          rw [hs, ← hx_eq, hj_v]; exact hcb_pred r hr 1 (by decide)
        · have hs : sigmaResFlat w x = 4 * r + (2 + 1) % 4 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj_v]; rfl
          rw [hs, ← hx_eq, hj_v]; exact hCB1 r hr 2 (by decide)
        · have hs : sigmaResFlat w x = 4 * r + (3 + 3) % 4 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj_v]; rfl
          rw [hs, ← hx_eq, hj_v]; exact hcb_pred r hr 3 (by decide)
      · rcases hj_cases with hj_v | hj_v | hj_v | hj_v
        · have hs : sigmaResFlat w x = 4 * r + (0 + 3) % 4 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj_v]; rfl
          rw [hs, ← hx_eq, hj_v]; exact hcb_pred r hr 0 (by decide)
        · have hs : sigmaResFlat w x = 4 * r + (1 + 1) % 4 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj_v]; rfl
          rw [hs, ← hx_eq, hj_v]; exact hCB1 r hr 1 (by decide)
        · have hs : sigmaResFlat w x = 4 * r + (2 + 3) % 4 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj_v]; rfl
          rw [hs, ← hx_eq, hj_v]; exact hcb_pred r hr 2 (by decide)
        · have hs : sigmaResFlat w x = 4 * r + (3 + 1) % 4 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj_v]; rfl
          rw [hs, ← hx_eq, hj_v]; exact hCB1 r hr 3 (by decide)
    have hprc_eq : ∀ x < 4 * n, portRightCol M o x = (o.1.getD x false == cb x) := by
      intro x hx
      let r := x / 4
      let j := x % 4
      have hr : r < n := by omega
      have hj : j < 4 := Nat.mod_lt x (by decide)
      have hx_eq : 4 * r + j = x := by omega
      unfold portRightCol
      change (if o.1.getD x false then cb x else cb (4 * r + (j + 3) % 4)) =
        (o.1.getD x false == cb x)
      rw [hcb_pred r hr j hj, hx_eq, h_ite_eq_beq]
    let v_o := oriRes M o
    have ho_res_flip : ∀ x < 4 * n, o.1.getD (sigmaResFlat v_o x) false = !o.1.getD x false := by
      intro x hx
      let r := x / 4
      let j := x % 4
      have hr_eq : x / 4 = r := rfl
      have hj_eq : x % 4 = j := rfl
      have hr : r < n := by omega
      have hj : j < 4 := Nat.mod_lt x (by decide)
      have hx_eq : 4 * r + j = x := by omega
      have hv_r : v_o.getD r false = (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) :=
        h_getD_range_map n (fun k => o.1.getD (4 * k) false == o.1.getD (4 * k + 1) false)
          false r hr
      have ho2 : o.1.getD (4 * r + 2) false = !o.1.getD (4 * r) false := by
        simpa using ho_opp r hr 0 (by decide)
      have ho3 : o.1.getD (4 * r + 3) false = !o.1.getD (4 * r + 1) false := by
        simpa using ho_opp r hr 1 (by decide)
      have h4r0 : 4 * r + 0 = 4 * r := by omega
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj_cases with hj_v | hj_v | hj_v | hj_v
      · unfold sigmaResFlat; dsimp only
        rw [hr_eq, hj_eq, hv_r, ← hx_eq, hj_v, h4r0]
        cases h0 : o.1.getD (4 * r) false <;> cases h1 : o.1.getD (4 * r + 1) false
        · change o.1.getD (4 * r + 3) false = !false; rw [ho3, h1]
        · change o.1.getD (4 * r + 1) false = !false; rw [h1]; rfl
        · change o.1.getD (4 * r + 1) false = !true; rw [h1]; rfl
        · change o.1.getD (4 * r + 3) false = !true; rw [ho3, h1]
      · unfold sigmaResFlat; dsimp only
        rw [hr_eq, hj_eq, hv_r, ← hx_eq, hj_v]
        cases h0 : o.1.getD (4 * r) false <;> cases h1 : o.1.getD (4 * r + 1) false
        · change o.1.getD (4 * r + 2) false = !false; rw [ho2, h0]
        · change o.1.getD (4 * r + 0) false = !true; rw [h4r0, h0]; rfl
        · change o.1.getD (4 * r + 0) false = !false; rw [h4r0, h0]; rfl
        · change o.1.getD (4 * r + 2) false = !true; rw [ho2, h0]
      · unfold sigmaResFlat; dsimp only
        rw [hr_eq, hj_eq, hv_r, ← hx_eq, hj_v]
        cases h0 : o.1.getD (4 * r) false <;> cases h1 : o.1.getD (4 * r + 1) false
        · rw [ho2, h0]; change o.1.getD (4 * r + 1) false = !(!false); rw [h1]; rfl
        · rw [ho2, h0]; change o.1.getD (4 * r + 3) false = !(!false); rw [ho3, h1]; rfl
        · rw [ho2, h0]; change o.1.getD (4 * r + 3) false = !(!true); rw [ho3, h1]; rfl
        · rw [ho2, h0]; change o.1.getD (4 * r + 1) false = !(!true); rw [h1]; rfl
      · unfold sigmaResFlat; dsimp only
        rw [hr_eq, hj_eq, hv_r, ← hx_eq, hj_v]
        cases h0 : o.1.getD (4 * r) false <;> cases h1 : o.1.getD (4 * r + 1) false
        · rw [ho3, h1]; change o.1.getD (4 * r + 0) false = !(!false); rw [h4r0, h0]; rfl
        · rw [ho3, h1]; change o.1.getD (4 * r + 2) false = !(!true); rw [ho2, h0]; rfl
        · rw [ho3, h1]; change o.1.getD (4 * r + 2) false = !(!false); rw [ho2, h0]; rfl
        · rw [ho3, h1]; change o.1.getD (4 * r + 0) false = !(!true); rw [h4r0, h0]; rfl
    have h_step_prc : ∀ x < 4 * n,
        portRightCol M o (sigmaArcFlat D x) = portRightCol M o x ∧
        portRightCol M o (sigmaResFlat v_o x) = portRightCol M o x := by
      intro x hx
      have hx_arc : sigmaArcFlat D x < 4 * n := (hc3 x).mp hx
      have hx_res : sigmaResFlat v_o x < 4 * n := (hc5 v_o x).2.mp hx
      constructor
      · rw [hprc_eq (sigmaArcFlat D x) hx_arc, hprc_eq x hx, ho_arc x hx, hcb_arc x hx,
          h_not_beq_not]
      · rw [hprc_eq (sigmaResFlat v_o x) hx_res, hprc_eq x hx, ho_res_flip x hx,
          hcb_res v_o x hx, h_not_beq_not]
    unfold sameCircleFlat at hpq
    have hrt : Relation.ReflTransGen (PortStepRel D v_o) p q := ((hc8 v_o p hp q).mp hpq).2
    have h_ind : ∀ z : ℕ, Relation.ReflTransGen (PortStepRel D v_o) p z →
        z < 4 * n ∧ portRightCol M o p = portRightCol M o z := by
      intro z hz
      induction hz with
      | refl => exact ⟨hp, rfl⟩
      | tail _ hstep ih =>
          obtain ⟨hx_lt, h_eq⟩ := ih
          rcases hstep with rfl | rfl
          · exact ⟨(hc3 _).mp hx_lt, h_eq.trans (h_step_prc _ hx_lt).1.symm⟩
          · exact ⟨(hc5 v_o _).2.mp hx_lt, h_eq.trans (h_step_prc _ hx_lt).2.symm⟩
    exact (h_ind q hrt).2

  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11,
    hc12, hc13, hc14, hc15, hc16, hc17⟩


theorem relabel_free_and_surf_step_propagation (L L' : CheckerboardLink)
    (hL : IsValidCheckerboardLink L)
    (hL' : IsValidCheckerboardLink L')
    (hCombL : LinkDiagramCombinatorics L)
    (hCombL' : LinkDiagramCombinatorics L')
    (hSubMove :
      (∃ π : ℕ → ℕ,
        Set.BijOn π (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) ∧
        L' = { L with crossings := relabelCrossingArcs π L.crossings }) ∨
      (∃ u : ℕ, u + 1 < L.numFree ∧
        L' = { L with
          freeRightColor := swapListAdj L.freeRightColor u
          freeSurfComp := swapListAdj L.freeSurfComp u }) ∨
      (∃ α : ℕ, 1 ≤ α ∧ α + 1 ≤ L.numSecondComps ∧
        L' = { L with
          portSurfComp := L.portSurfComp.map (swapSecondCompIdx α)
          freeSurfComp := L.freeSurfComp.map (swapSecondCompIdx α) })) :
    HasStepLeePropagation L L' 0 :=
by
  have h_chain_zero : ∀ (M : CheckerboardLink) (i : ℤ), IsLinkLeeChain M i 0 := by
    intro M i g hg
    exact False.elim (hg rfl)
  have h_diff_zero : ∀ M : CheckerboardLink, linkLeeDiff M 0 = 0 := by
    intro M
    funext g'
    simp only [linkLeeDiff, Pi.zero_apply, zero_mul]
    split_ifs with h
    · induction (allValidLinkLeeGens M) with
      | nil => rfl
      | cons _ _ _ => simp
    · rfl
  have h_map_range_getD : ∀ {α : Type} (m k : ℕ) (f : ℕ → α) (d : α),
      k < m → ((List.range m).map f).getD k d = f k := by
    intro α m k f d hk
    rw [List.getD_eq_getElem?_getD]
    have hlen : k < ((List.range m).map f).length := by simpa using hk
    rw [List.getElem?_eq_getElem hlen]
    simp
  have h_invol_perm : ∀ {α : Type} (l : List α) (φ : α → α),
      l.Nodup → Function.Involutive φ → (∀ x, φ x ∈ l ↔ x ∈ l) →
      (l.map φ).Perm l := by
    intro α l φ hnd hinv hmem
    rw [List.perm_ext_iff_of_nodup (hnd.map hinv.injective) hnd]
    intro a
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
    · intro ha
      exact ⟨φ a, (hmem a).mpr ha, hinv a⟩
  have h_sw_len : ∀ {α : Type} (xs : List α) (i : ℕ),
      (swapListAdj xs i).length = xs.length := by
    intro α xs i
    unfold swapListAdj
    split_ifs <;> simp
  have h_sw_zero : ∀ {α : Type} (x y : α) (tl : List α),
      swapListAdj (x :: y :: tl) 0 = y :: x :: tl := by
    intro α x y tl
    unfold swapListAdj
    split_ifs with hlt
    · rfl
    · simp at hlt
  have h_sw_succ : ∀ {α : Type} (x : α) (tl : List α) (i : ℕ),
      swapListAdj (x :: tl) (i + 1) = x :: swapListAdj tl i := by
    intro α x tl i
    unfold swapListAdj
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; simp at h1; omega
    · exfalso; simp at h1; omega
    · rfl
  have h_sw_invol : ∀ {α : Type} (xs : List α) (i : ℕ),
      swapListAdj (swapListAdj xs i) i = xs := by
    intro α xs i
    induction i generalizing xs with
    | zero =>
        rcases xs with _ | ⟨x, _ | ⟨y, tl⟩⟩
        · rfl
        · rfl
        · rw [h_sw_zero, h_sw_zero]
    | succ i ih =>
        rcases xs with _ | ⟨x, tl⟩
        · rfl
        · rw [h_sw_succ, h_sw_succ, ih tl]
  have h_sw_perm : ∀ {α : Type} (xs : List α) (i : ℕ),
      (swapListAdj xs i).Perm xs := by
    intro α xs i
    induction i generalizing xs with
    | zero =>
        rcases xs with _ | ⟨x, _ | ⟨y, tl⟩⟩
        · exact List.Perm.refl _
        · exact List.Perm.refl _
        · rw [h_sw_zero]
          exact List.Perm.swap x y tl
    | succ i ih =>
        rcases xs with _ | ⟨x, tl⟩
        · exact List.Perm.refl _
        · rw [h_sw_succ]
          exact List.Perm.cons x (ih tl)
  let swapNatAdj : ℕ → ℕ → ℕ := fun i k =>
    if k = i then i + 1 else if k = i + 1 then i else k
  have h_swna_invol : ∀ i k : ℕ, swapNatAdj i (swapNatAdj i k) = k := by
    intro i k
    dsimp only [swapNatAdj]
    split_ifs <;> omega
  have h_sw_getD : ∀ {α : Type} (xs : List α) (d : α) (i k : ℕ),
      i + 1 < xs.length →
      (swapListAdj xs i).getD k d = xs.getD (swapNatAdj i k) d := by
    intro α xs d i k hi
    have h_def : swapListAdj xs i =
        (xs.set i (xs[i + 1]'hi)).set (i + 1) (xs[i]'(by omega)) := by
      unfold swapListAdj
      split_ifs
      rfl
    rw [h_def]
    dsimp only [swapNatAdj]
    have hi0 : i < xs.length := by omega
    by_cases hk0 : k = i
    · rw [if_pos hk0, hk0]
      simp [List.getD_eq_getElem?_getD, hi, hi0]
    · by_cases hk1 : k = i + 1
      · rw [if_neg hk0, if_pos hk1, hk1]
        simp [List.getD_eq_getElem?_getD, hi, hi0]
      · rw [if_neg hk0, if_neg hk1]
        have hne1 : i + 1 ≠ k := fun h => hk1 h.symm
        have hne0 : i ≠ k := fun h => hk0 h.symm
        simp [List.getD_eq_getElem?_getD, hne0, hne1]

  rcases hSubMove with ⟨π, _hBij, hEq⟩ | ⟨u, hu, hEq⟩ | ⟨α, hα1, hα2, hEq⟩
  · 
    subst hEq
    obtain ⟨h_arcs_len, _, h_lt_sig, h_ge_sig, _, _, h_uniq_sig, _⟩ := hCombL
    obtain ⟨_, _, _, h_ge_sig', _, _, h_uniq_sig', _⟩ := hCombL'
    let D := L.crossings
    let D' := relabelCrossingArcs π D
    have h_len : D'.length = D.length := by
      simp [D', relabelCrossingArcs]
    have h_pos_gen : ∀ xs : PlanarDiagram,
        numPosCrossings (relabelCrossingArcs π xs) = numPosCrossings xs := by
      intro xs
      unfold relabelCrossingArcs numPosCrossings crossingIsPos
      induction xs with
      | nil => rfl
      | cons c cs ih =>
          rcases c with ⟨a1, a2, a3, a4, sgn⟩
          cases sgn <;> simp [ih]
    have h_neg_gen : ∀ xs : PlanarDiagram,
        numNegCrossings (relabelCrossingArcs π xs) = numNegCrossings xs := by
      intro xs
      unfold relabelCrossingArcs numNegCrossings crossingIsPos
      induction xs with
      | nil => rfl
      | cons c cs ih =>
          rcases c with ⟨a1, a2, a3, a4, sgn⟩
          cases sgn <;> simp [ih]
    have h_arcs_gen : ∀ xs : PlanarDiagram,
        diagramAllArcsFlat (relabelCrossingArcs π xs) = (diagramAllArcsFlat xs).map π := by
      intro xs
      unfold relabelCrossingArcs diagramAllArcsFlat
      induction xs with
      | nil => rfl
      | cons c cs ih =>
          simp [ih]
    have h_pos : numPosCrossings D' = numPosCrossings D := h_pos_gen D
    have h_neg : numNegCrossings D' = numNegCrossings D := h_neg_gen D
    have h_ref : refPortIn D' = refPortIn D := by
      funext p
      unfold refPortIn
      have h_ispos :
          (if h : p / 4 < D'.length then crossingIsPos (D'[p / 4]'h) else true) =
          (if h : p / 4 < D.length then crossingIsPos (D[p / 4]'h) else true) := by
        by_cases hp : p / 4 < D.length
        · simp [hp, D', relabelCrossingArcs, crossingIsPos]
        · have hp' : ¬ (p / 4 < D'.length) := by simpa [h_len] using hp
          simp [hp, hp']
      dsimp only
      rw [h_ispos]
    have h_getD_arcs : ∀ k < 4 * D.length,
        (diagramAllArcsFlat D').getD k 0 = π ((diagramAllArcsFlat D).getD k 0) := by
      intro k hk
      dsimp only [D']
      rw [h_arcs_gen D]
      have hk_len : k < (diagramAllArcsFlat D).length := by
        dsimp only [D] at hk ⊢
        omega
      have hk_map : k < ((diagramAllArcsFlat D).map π).length := by simpa using hk_len
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk_map, List.getElem?_eq_getElem hk_len]
      simp
    have h_sig : sigmaArcFlat D' = sigmaArcFlat D := by
      funext p
      by_cases hp : p < 4 * D.length
      · set q := sigmaArcFlat D p
        have hq : q < 4 * D.length := (h_lt_sig p).mp hp
        have ⟨hne, hlbl⟩ := (h_uniq_sig p q hp hq).mp rfl
        have hp' : p < 4 * D'.length := by simpa [h_len] using hp
        have hq' : q < 4 * D'.length := by simpa [h_len] using hq
        have hlbl' : (diagramAllArcsFlat D').getD q 0 = (diagramAllArcsFlat D').getD p 0 := by
          rw [h_getD_arcs q hq, h_getD_arcs p hp, hlbl]
        exact ((h_uniq_sig' p q hp' hq').mpr ⟨hne, hlbl'⟩).symm
      · have hge : 4 * D.length ≤ p := by omega
        have hge' : 4 * D'.length ≤ p := by simpa [h_len] using hge
        rw [h_ge_sig' p hge', h_ge_sig p hge]
    have h_step : leeStepPortFlat D' = leeStepPortFlat D := by
      funext v xs
      unfold leeStepPortFlat
      rw [h_sig]
    have h_circ : circleOfFlat D' = circleOfFlat D := by
      funext v p
      unfold circleOfFlat
      rw [h_step, h_len]
    have h_same : sameCircleFlat D' = sameCircleFlat D := by
      funext v p q
      unfold sameCircleFlat
      rw [h_circ]
    have h_valid : isValidLeeGen D' = isValidLeeGen D := by
      funext g
      unfold isValidLeeGen
      rw [h_len, h_sig]
    have h_reps : circleRepsFlat D' = circleRepsFlat D := by
      funext v
      unfold circleRepsFlat
      rw [h_len, h_same]
    have h_hom : leeHomGrading D' = leeHomGrading D := by
      funext v
      unfold leeHomGrading
      rw [h_neg]
    have h_pgr : leePGrading D' = leePGrading D := by
      funext g
      unfold leePGrading
      rw [h_reps]
    have h_edge : leeEdgeCoeffInt D' = leeEdgeCoeffInt D := by
      funext g g' r
      unfold leeEdgeCoeffInt
      rw [h_len, h_same, h_circ]
    have h_dcoeff : leeDiffCoeffInt D' = leeDiffCoeffInt D := by
      funext g g'
      unfold leeDiffCoeffInt
      rw [h_valid, h_len, h_edge]
    have h_lbls : allCircleLabelingsFlat D' = allCircleLabelingsFlat D := by
      funext v
      unfold allCircleLabelingsFlat
      rw [h_len, h_reps, h_circ]
    have h_gensD : allValidLeeGens D' = allValidLeeGens D := by
      unfold allValidLeeGens
      rw [h_len, h_lbls]
    let M' : CheckerboardLink := { L with crossings := D' }
    have h_lgens : allValidLinkLeeGens M' = allValidLinkLeeGens L := by
      unfold allValidLinkLeeGens
      dsimp only [M']
      rw [h_gensD]
    have h_lhom : linkLeeHomGrading M' = linkLeeHomGrading L := by
      funext v
      unfold linkLeeHomGrading
      dsimp only [M']
      rw [h_hom]
    have h_lpgr : linkLeePGrading M' = linkLeePGrading L := by
      funext g
      unfold linkLeePGrading
      dsimp only [M']
      rw [h_pgr]
    have h_lqgr : linkLeeQuantumGrading M' = linkLeeQuantumGrading L := by
      funext g
      unfold linkLeeQuantumGrading
      dsimp only [M']
      rw [h_lpgr, h_lhom, h_pos, h_neg]
    have h_ldcoeff : linkLeeDiffCoeffInt M' = linkLeeDiffCoeffInt L := by
      funext g g'
      unfold linkLeeDiffCoeffInt
      dsimp only [M']
      rw [h_dcoeff]
    have h_ldiff : linkLeeDiff M' = linkLeeDiff L := by
      funext z g'
      unfold linkLeeDiff
      rw [h_lgens, h_ldcoeff]
    have h_lchain : IsLinkLeeChain M' = IsLinkLeeChain L := by
      funext i z
      unfold IsLinkLeeChain
      rw [h_lgens, h_lhom]
    have h_orires : oriRes M' = oriRes L := by
      funext o
      unfold oriRes
      dsimp only [M']
      rw [h_len]
    have h_cocyc : canonicalCocycle M' = canonicalCocycle L := by
      funext o g
      unfold canonicalCocycle
      dsimp only [M', portRightCol, freeRightCol]
      rw [h_lgens, h_orires, h_reps]
      rfl
    have h_permori : permissibleOri M' = permissibleOri L := by
      funext rootPos σ
      unfold permissibleOri
      dsimp only [M']
      rw [h_len, h_ref]
    refine ⟨fun z => z, ?_, ?_, ?_, ?_, ?_⟩
    · intro g₁ g₂ a b; rfl
    · intro i z hz
      change IsLinkLeeChain M' i z
      rw [h_lchain]
      exact hz
    · intro z
      change linkLeeDiff M' z = linkLeeDiff L z
      rw [h_ldiff]
    · intro q₀ z _ hq g' hg'
      change q₀ + 0 ≤ linkLeeQuantumGrading M' g'
      rw [add_zero, h_lqgr]
      exact hq g' hg'
    · intro rootPos coeffs hcoeffs
      refine ⟨coeffs, 0, hcoeffs, h_chain_zero M' (-1), ?_⟩
      change ((allBoolLists L.numSecondComps).map (fun σ =>
          coeffs σ • canonicalCocycle L (permissibleOri L rootPos σ))).sum =
        ((allBoolLists M'.numSecondComps).map (fun σ' =>
          coeffs σ' • canonicalCocycle M' (permissibleOri M' rootPos σ'))).sum +
          linkLeeDiff M' 0
      rw [h_diff_zero M', add_zero, h_cocyc, h_permori]

  · 
    subst hEq
    obtain ⟨_, _, h_frc_len, _, h_fsc_len, _⟩ := hL
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨h_gens_nd, h_gens_mem⟩, _⟩ := hCombL
    let M' : CheckerboardLink := { L with
      freeRightColor := swapListAdj L.freeRightColor u
      freeSurfComp := swapListAdj L.freeSurfComp u }
    let swapFreeGen : LinkLeeGen → LinkLeeGen :=
      fun g => (g.1, g.2.1, swapListAdj g.2.2 u)
    let Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) :=
      fun z => inGenList (allValidLinkLeeGens L) (fun g' => z (swapFreeGen g'))
    have h_sfg_invol : Function.Involutive swapFreeGen := by
      rintro ⟨v, fp, ff⟩
      dsimp only [swapFreeGen]
      rw [h_sw_invol]
    have h_sfg_mem : ∀ g : LinkLeeGen,
        swapFreeGen g ∈ allValidLinkLeeGens L ↔ g ∈ allValidLinkLeeGens L := by
      intro g
      rw [h_gens_mem, h_gens_mem]
      dsimp only [swapFreeGen]
      rw [h_sw_len]
    have h_sfg_cont : ∀ g : LinkLeeGen,
        (allValidLinkLeeGens L).contains (swapFreeGen g) =
          (allValidLinkLeeGens L).contains g := by
      intro g
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      exact h_sfg_mem g
    have h_perm_gens : ((allValidLinkLeeGens L).map swapFreeGen).Perm (allValidLinkLeeGens L) :=
      h_invol_perm (allValidLinkLeeGens L) swapFreeGen h_gens_nd h_sfg_invol h_sfg_mem
    have hΦ_lin : ∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ,
        Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂ := by
      intro g₁ g₂ a b
      funext g'
      simp only [Φ, inGenList, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    refine ⟨Φ, hΦ_lin, ?_, ?_, ?_, ?_⟩
    · intro i z hz g' hne
      change (allValidLinkLeeGens L).contains g' = true ∧ linkLeeHomGrading L g'.1 = i
      dsimp only [Φ, inGenList] at hne
      by_cases hc : (allValidLinkLeeGens L).contains g' = true
      · rw [if_pos hc] at hne
        have ⟨_, hgr⟩ := hz (swapFreeGen g') hne
        exact ⟨hc, hgr⟩
      · have hcf : (allValidLinkLeeGens L).contains g' = false := Bool.eq_false_iff.mpr hc
        rw [hcf] at hne
        exact False.elim (hne rfl)
    · intro z
      change linkLeeDiff L (Φ z) = Φ (linkLeeDiff L z)
      funext g'
      by_cases hc : (allValidLinkLeeGens L).contains g' = true
      · have hc_sw : (allValidLinkLeeGens L).contains (swapFreeGen g') = true := by
          rw [h_sfg_cont]; exact hc
        dsimp only [Φ, inGenList, linkLeeDiff]
        rw [if_pos hc, if_pos hc, if_pos hc_sw]
        have h_p := h_perm_gens.map (fun h => z h * (linkLeeDiffCoeffInt L h (swapFreeGen g') : ℚ))
        rw [← h_p.sum_eq, List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro g hg_mem
        have hg_c : (allValidLinkLeeGens L).contains g = true :=
          List.contains_iff_mem.mpr hg_mem
        dsimp only [Function.comp]
        rw [if_pos hg_c]
        have h_beq : (swapListAdj g.2.2 u == swapListAdj g'.2.2 u) = (g.2.2 == g'.2.2) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          constructor
          · intro h_eq
            have h' := congrArg (fun xs => swapListAdj xs u) h_eq
            simpa [h_sw_invol] using h'
          · intro h_eq
            rw [h_eq]
        unfold linkLeeDiffCoeffInt
        dsimp only [swapFreeGen]
        rw [h_beq]
      · have hcf : (allValidLinkLeeGens L).contains g' = false := Bool.eq_false_iff.mpr hc
        dsimp only [Φ, inGenList, linkLeeDiff]
        rw [hcf]
        simp
    · intro q₀ z _ hq g' hne
      change q₀ + 0 ≤ linkLeeQuantumGrading L g'
      dsimp only [Φ, inGenList] at hne
      by_cases hc : (allValidLinkLeeGens L).contains g' = true
      · rw [if_pos hc] at hne
        have hq_sw := hq (swapFreeGen g') hne
        have h_p := (h_sw_perm g'.2.2 u).map (fun b : Bool => if b then (1 : ℤ) else -1)
        have hq_eq : linkLeeQuantumGrading L (swapFreeGen g') = linkLeeQuantumGrading L g' := by
          unfold linkLeeQuantumGrading linkLeePGrading
          dsimp only [swapFreeGen]
          rw [h_p.sum_eq]
        omega
      · have hcf : (allValidLinkLeeGens L).contains g' = false := Bool.eq_false_iff.mpr hc
        rw [hcf] at hne
        exact False.elim (hne rfl)
    · intro rootPos coeffs hcoeffs
      have h_cocyc_step : ∀ σ : List Bool,
          Φ (canonicalCocycle L (permissibleOri L rootPos σ)) =
            canonicalCocycle M' (permissibleOri M' rootPos σ) := by
        intro σ
        let o := permissibleOri L rootPos σ
        let o' := permissibleOri M' rootPos σ
        change Φ (canonicalCocycle L o) = canonicalCocycle M' o'
        funext g'
        by_cases hc : (allValidLinkLeeGens L).contains g' = true
        · have hc_sw : (allValidLinkLeeGens L).contains (swapFreeGen g') = true := by
            rw [h_sfg_cont]; exact hc
          have ⟨_, h_ff_len⟩ := (h_gens_mem g').mp (List.contains_iff_mem.mp hc)
          dsimp only [Φ, inGenList]
          rw [if_pos hc]
          change canonicalCocycle L o (swapFreeGen g') = canonicalCocycle M' o' g'
          have hc_M' : (allValidLinkLeeGens M').contains g' = true := hc
          have h_ores : oriRes M' o' = oriRes L o := rfl
          have h_prc : portRightCol M' o' = portRightCol L o := rfl
          unfold canonicalCocycle
          rw [hc_sw, hc_M', h_ores, h_prc]
          dsimp only [swapFreeGen, Bool.true_and, M']
          split_ifs with hv
          · congr 1
            let τ := swapNatAdj u
            have hτ_inv : Function.Involutive τ := h_swna_invol u
            have hτ_mem : ∀ k : ℕ, τ k ∈ List.range L.numFree ↔ k ∈ List.range L.numFree := by
              intro k
              simp only [List.mem_range, τ, swapNatAdj]
              split_ifs <;> omega
            have h_perm_rng : ((List.range L.numFree).map τ).Perm (List.range L.numFree) :=
              h_invol_perm (List.range L.numFree) τ List.nodup_range hτ_inv hτ_mem
            have h_p := h_perm_rng.map (fun k =>
              if (!freeRightCol L o k) && (swapListAdj g'.2.2 u).getD k false then (-1 : ℚ) else 1)
            rw [← h_p.prod_eq, List.map_map]
            apply congrArg List.prod
            apply List.map_congr_left
            intro k hk_mem
            have hk : k < L.numFree := List.mem_range.mp hk_mem
            have hτk : τ k < L.numFree := List.mem_range.mp ((hτ_mem k).mpr hk_mem)
            dsimp only [Function.comp]
            have h_ff_k : (swapListAdj g'.2.2 u).getD (τ k) false = g'.2.2.getD k false := by
              have hu_ff : u + 1 < g'.2.2.length := by omega
              rw [h_sw_getD g'.2.2 false u (τ k) hu_ff]
              dsimp only [τ]
              rw [h_swna_invol u k]
            have h_frc_k : freeRightCol L o (τ k) =
                freeRightCol { L with
                  freeRightColor := swapListAdj L.freeRightColor u
                  freeSurfComp := swapListAdj L.freeSurfComp u } o' k := by
              unfold freeRightCol
              dsimp only [o, o', permissibleOri, M']
              have hu_frc : u + 1 < L.freeRightColor.length := by omega
              have hu_fsc : u + 1 < L.freeSurfComp.length := by omega
              rw [h_map_range_getD L.numFree (τ k) _ false hτk,
                h_map_range_getD L.numFree k _ false hk,
                h_sw_getD L.freeRightColor false u k hu_frc,
                h_sw_getD L.freeSurfComp 0 u k hu_fsc]
            rw [h_ff_k, h_frc_k]
          · rfl
        · have hcf : (allValidLinkLeeGens L).contains g' = false := Bool.eq_false_iff.mpr hc
          have hcf_M' : (allValidLinkLeeGens M').contains g' = false := hcf
          dsimp only [Φ, inGenList]
          rw [hcf]
          unfold canonicalCocycle
          rw [hcf_M']
          simp
      have hΦ_zero : Φ 0 = 0 := by simpa using hΦ_lin 0 0 0 0
      have hΦ_add : ∀ x y : LinkLeeGen → ℚ, Φ (x + y) = Φ x + Φ y := by
        intro x y; simpa using hΦ_lin x y 1 1
      have hΦ_smul : ∀ (c : ℚ) (x : LinkLeeGen → ℚ), Φ (c • x) = c • Φ x := by
        intro c x; simpa using hΦ_lin x 0 c 0
      have hΦ_sum : ∀ xs : List (List Bool),
          Φ ((xs.map (fun σ => coeffs σ • canonicalCocycle L (permissibleOri L rootPos σ))).sum) =
            (xs.map (fun σ => coeffs σ • canonicalCocycle M' (permissibleOri M' rootPos σ))).sum := by
        intro xs
        induction xs with
        | nil => simp [hΦ_zero]
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, hΦ_add, hΦ_smul, h_cocyc_step hd, ih]
      refine ⟨coeffs, 0, hcoeffs, h_chain_zero M' (-1), ?_⟩
      change Φ (((allBoolLists L.numSecondComps).map (fun σ =>
          coeffs σ • canonicalCocycle L (permissibleOri L rootPos σ))).sum) =
        ((allBoolLists M'.numSecondComps).map (fun σ' =>
          coeffs σ' • canonicalCocycle M' (permissibleOri M' rootPos σ'))).sum +
          linkLeeDiff M' 0
      rw [h_diff_zero M', add_zero]
      exact hΦ_sum (allBoolLists L.numSecondComps)

  · 
    subst hEq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_bool, _⟩ := hCombL
    let M' : CheckerboardLink := { L with
      portSurfComp := L.portSurfComp.map (swapSecondCompIdx α)
      freeSurfComp := L.freeSurfComp.map (swapSecondCompIdx α) }
    refine ⟨fun z => z, ?_, ?_, ?_, ?_, ?_⟩
    · intro g₁ g₂ a b; rfl
    · intro i z hz; exact hz
    · intro z; rfl
    · intro q₀ z _ hq g' hg'
      change q₀ + 0 ≤ linkLeeQuantumGrading L g'
      simpa using hq g' hg'
    · intro rootPos coeffs hcoeffs
      let q := L.numSecondComps
      let φ : List Bool → List Bool := fun bs => swapListAdj bs (α - 1)
      have hφ_inv : Function.Involutive φ := fun bs => h_sw_invol bs (α - 1)
      have hφ_len : ∀ bs : List Bool, (φ bs).length = bs.length := fun bs => h_sw_len bs (α - 1)
      let coeffs' : List Bool → ℚ := fun σ' => coeffs (φ σ')
      have hcoeffs' : ∀ σ' : List Bool, σ'.length = M'.numSecondComps → coeffs' σ' ≠ 0 := by
        intro σ' hσ'
        apply hcoeffs (φ σ')
        rw [hφ_len]
        exact hσ'
      have h_sw2_zero : swapSecondCompIdx α 0 = 0 := by
        unfold swapSecondCompIdx
        have h1 : (0 == α) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h2 : (0 == α + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [h1, h2]
      have h_map_sw2 : ∀ (xs : List ℕ) (k : ℕ),
          (xs.map (swapSecondCompIdx α)).getD k 0 = swapSecondCompIdx α (xs.getD k 0) := by
        intro xs k
        conv_lhs => rw [← h_sw2_zero]
        exact List.getD_map _ _ _
      have h_cons_getD_succ : ∀ (x : Bool) (ys : List Bool) (m : ℕ),
          (x :: ys).getD (m + 1) false = ys.getD m false := by
        intro x ys m
        simp [List.getD_eq_getElem?_getD]
      have h_signs_eq : ∀ σ' : List Bool, σ'.length = q → ∀ β : ℕ,
          (rootPos :: σ').getD (swapSecondCompIdx α β) false =
            (rootPos :: φ σ').getD β false := by
        intro σ' hσ' β
        cases β with
        | zero =>
            rw [h_sw2_zero]
            rfl
        | succ m =>
            have h_idx : (α - 1) + 1 < σ'.length := by omega
            rw [h_cons_getD_succ, h_sw_getD σ' false (α - 1) m h_idx]
            dsimp only [swapNatAdj]
            by_cases hm1 : m + 1 = α
            · have hm_eq : m = α - 1 := by omega
              have hb1 : (m + 1 == α) = true := beq_iff_eq.mpr hm1
              have h_val : swapSecondCompIdx α (m + 1) = α + 1 := by
                simp [swapSecondCompIdx, hb1]
              rw [h_val, h_cons_getD_succ, if_pos hm_eq]
              have hα_sub : α - 1 + 1 = α := by omega
              rw [hα_sub]
            · have hb1 : (m + 1 == α) = false := beq_eq_false_iff_ne.mpr hm1
              have hm_ne1 : m ≠ α - 1 := by omega
              by_cases hm2 : m + 1 = α + 1
              · have hm_eq2 : m = α - 1 + 1 := by omega
                have hb2 : (m + 1 == α + 1) = true := beq_iff_eq.mpr hm2
                have h_val : swapSecondCompIdx α (m + 1) = (α - 1) + 1 := by
                  have hα_sub : α = (α - 1) + 1 := by omega
                  simp [swapSecondCompIdx, hb1, hb2, ← hα_sub]
                rw [h_val, h_cons_getD_succ, if_neg hm_ne1, if_pos hm_eq2]
              · have hb2 : (m + 1 == α + 1) = false := beq_eq_false_iff_ne.mpr hm2
                have hm_ne2 : m ≠ α - 1 + 1 := by omega
                have h_val : swapSecondCompIdx α (m + 1) = m + 1 := by
                  simp [swapSecondCompIdx, hb1, hb2]
                rw [h_val, h_cons_getD_succ, if_neg hm_ne1, if_neg hm_ne2]
      have h_ori_swap : ∀ σ' : List Bool, σ'.length = q →
          permissibleOri M' rootPos σ' = permissibleOri L rootPos (φ σ') := by
        intro σ' hσ'
        unfold permissibleOri
        dsimp only [M']
        congr 1
        · apply List.map_congr_left
          intro p _
          rw [h_map_sw2 L.portSurfComp p, h_signs_eq σ' hσ' (L.portSurfComp.getD p 0)]
        · apply List.map_congr_left
          intro k _
          rw [h_map_sw2 L.freeSurfComp k, h_signs_eq σ' hσ' (L.freeSurfComp.getD k 0)]
      have ⟨h_bq_nd, h_bq_mem⟩ := h_bool q
      have hφ_mem : ∀ bs : List Bool, φ bs ∈ allBoolLists q ↔ bs ∈ allBoolLists q := by
        intro bs
        rw [h_bq_mem, h_bq_mem, hφ_len]
      have h_perm_bool : ((allBoolLists q).map φ).Perm (allBoolLists q) :=
        h_invol_perm (allBoolLists q) φ h_bq_nd hφ_inv hφ_mem
      refine ⟨coeffs', 0, hcoeffs', h_chain_zero M' (-1), ?_⟩
      change ((allBoolLists q).map (fun σ =>
          coeffs σ • canonicalCocycle L (permissibleOri L rootPos σ))).sum =
        ((allBoolLists q).map (fun σ' =>
          coeffs' σ' • canonicalCocycle M' (permissibleOri M' rootPos σ'))).sum +
          linkLeeDiff M' 0
      rw [h_diff_zero M', add_zero]
      have h_p := h_perm_bool.map
        (fun σ => coeffs σ • canonicalCocycle L (permissibleOri L rootPos σ))
      rw [← h_p.sum_eq, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro σ' hσ'_mem
      have hσ'_len : σ'.length = q := (h_bq_mem σ').mp hσ'_mem
      dsimp only [Function.comp, coeffs']
      rw [h_ori_swap σ' hσ'_len]
      rfl


theorem swap_crossings_step_propagation (L L' : CheckerboardLink) (r : ℕ)
    (hL : IsValidCheckerboardLink L)
    (hL' : IsValidCheckerboardLink L')
    (hCombL : LinkDiagramCombinatorics L)
    (hCombL' : LinkDiagramCombinatorics L')
    (hr : r + 1 < L.crossings.length)
    (hEq : L' = { L with
      crossings := swapListAdj L.crossings r
      cornerColor := swapPortBlock4 L.cornerColor r false
      portSurfComp := swapPortBlock4 L.portSurfComp r 0 }) :
    HasStepLeePropagation L L' 0 :=
by
  have h_getD_lt : ∀ {α : Type} (xs : List α) (k : ℕ) (d : α) (hk : k < xs.length),
      xs.getD k d = xs[k]'hk := by
    intro α xs k d hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  have h_getD_ge : ∀ {α : Type} (xs : List α) (k : ℕ) (d : α),
      xs.length ≤ k → xs.getD k d = d := by
    intro α xs k d hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    rfl

  let σ : ℕ → ℕ := fun k => if k = r then r + 1 else if k = r + 1 then r else k
  let τ : ℕ → ℕ := fun p => 4 * σ (p / 4) + p % 4

  have hσ_inv : ∀ k : ℕ, σ (σ k) = k := by
    intro k; dsimp only [σ]; split_ifs <;> omega
  have hσ_lt : ∀ {m : ℕ}, r + 1 < m → ∀ k : ℕ, (σ k < m ↔ k < m) := by
    intro m hm k; dsimp only [σ]; split_ifs <;> omega
  have hτ_div : ∀ p : ℕ, τ p / 4 = σ (p / 4) := by
    intro p; dsimp only [τ]; omega
  have hτ_mod : ∀ p : ℕ, τ p % 4 = p % 4 := by
    intro p; dsimp only [τ]; omega
  have hτ_inv : ∀ p : ℕ, τ (τ p) = p := by
    intro p
    calc τ (τ p) = 4 * σ (τ p / 4) + τ p % 4 := rfl
      _ = 4 * σ (σ (p / 4)) + p % 4 := by rw [hτ_div, hτ_mod]
      _ = 4 * (p / 4) + p % 4 := by rw [hσ_inv]
      _ = p := by omega
  have hτ_lt : ∀ {m : ℕ}, r + 1 < m → ∀ p : ℕ, (τ p < 4 * m ↔ p < 4 * m) := by
    intro m hm p
    have h := hσ_lt hm (p / 4)
    dsimp only [τ]
    omega
  have hτ_block : ∀ (k j : ℕ), j < 4 → τ (4 * k + j) = 4 * σ k + j := by
    intro k j hj
    dsimp only [τ]
    have h1 : (4 * k + j) / 4 = k := by omega
    have h2 : (4 * k + j) % 4 = j := by omega
    rw [h1, h2]

  have h_swapAdj_len : ∀ {α : Type} (xs : List α) (i : ℕ),
      (swapListAdj xs i).length = xs.length := by
    intro α xs i
    unfold swapListAdj
    split_ifs <;> simp only [List.length_set]

  have h_swapAdj_getD : ∀ {α : Type} (xs : List α), r + 1 < xs.length →
      ∀ (k : ℕ) (d : α), (swapListAdj xs r).getD k d = xs.getD (σ k) d := by
    intro α xs hxs k d
    by_cases hk : k < xs.length
    · have hk_sw : k < (swapListAdj xs r).length := by rw [h_swapAdj_len]; exact hk
      have hσk : σ k < xs.length := (hσ_lt hxs k).mpr hk
      rw [h_getD_lt _ k d hk_sw, h_getD_lt _ (σ k) d hσk]
      unfold swapListAdj
      simp only [dif_pos hxs, List.getElem_set]
      dsimp only [σ]
      by_cases hkr : k = r
      · subst k
        have hne : r + 1 ≠ r := by omega
        simp [hne]
      · by_cases hkr1 : k = r + 1
        · subst k
          have hne : r + 1 ≠ r := by omega
          simp [hne]
        · have hne1 : r + 1 ≠ k := by omega
          have hne0 : r ≠ k := by omega
          simp [hkr, hkr1, hne1, hne0]
    · have hk_ge : (swapListAdj xs r).length ≤ k := by rw [h_swapAdj_len]; omega
      have hσk_eq : σ k = k := by dsimp only [σ]; split_ifs <;> omega
      rw [hσk_eq, h_getD_ge _ k d hk_ge, h_getD_ge _ k d (by omega)]

  have h_swapAdj_inv : ∀ {α : Type} (xs : List α),
      swapListAdj (swapListAdj xs r) r = xs := by
    intro α xs
    by_cases hxs : r + 1 < xs.length
    · have hxs' : r + 1 < (swapListAdj xs r).length := by rw [h_swapAdj_len]; exact hxs
      have hlen2 : (swapListAdj (swapListAdj xs r) r).length = xs.length := by
        rw [h_swapAdj_len, h_swapAdj_len]
      apply List.ext_getElem hlen2
      intro k hk1 hk2
      let d : α := xs[0]'(by omega)
      rw [← h_getD_lt _ k d hk1, ← h_getD_lt xs k d hk2]
      rw [h_swapAdj_getD _ hxs' k d, h_swapAdj_getD xs hxs (σ k) d, hσ_inv]
    · have h1 : swapListAdj xs r = xs := by unfold swapListAdj; rw [dif_neg hxs]
      rw [h1, h1]

  have h_swapAdj_perm : ∀ {α : Type} (i : ℕ) (xs : List α),
      (swapListAdj xs i).Perm xs := by
    intro α i
    induction i with
    | zero =>
        intro xs
        rcases xs with _ | ⟨x, _ | ⟨y, tl⟩⟩
        · simp [swapListAdj]
        · simp [swapListAdj]
        · unfold swapListAdj
          have h0 : 0 + 1 < (x :: y :: tl).length := by simp
          rw [dif_pos h0]
          exact List.Perm.swap x y tl
    | succ i ih =>
        intro xs
        rcases xs with _ | ⟨x, tl⟩
        · simp [swapListAdj]
        · have h_cons : swapListAdj (x :: tl) (i + 1) = x :: swapListAdj tl i := by
            unfold swapListAdj
            by_cases h : i + 1 < tl.length
            · have h' : (i + 1) + 1 < (x :: tl).length := by simp [List.length_cons]; omega
              rw [dif_pos h', dif_pos h]
              simp only [List.getElem_cons_succ, List.set_cons_succ]
            · have h' : ¬ ((i + 1) + 1 < (x :: tl).length) := by simp [List.length_cons]; omega
              rw [dif_neg h', dif_neg h]
          rw [h_cons]
          exact List.Perm.cons x (ih tl)

  have h_swapAdj_set : ∀ (v : List Bool) (k : ℕ) (b : Bool),
      r + 1 < v.length → k < v.length →
      (swapListAdj v r).set (σ k) b = swapListAdj (v.set k b) r := by
    intro v k b hv hk
    have hv_set : r + 1 < (v.set k b).length := by rw [List.length_set]; exact hv
    have hlen_eq : ((swapListAdj v r).set (σ k) b).length = (swapListAdj (v.set k b) r).length := by
      rw [List.length_set, h_swapAdj_len, h_swapAdj_len, List.length_set]
    apply List.ext_getElem hlen_eq
    intro i hi1 hi2
    have hi_v : i < v.length := by rw [List.length_set, h_swapAdj_len] at hi1; exact hi1
    have hσi_v : σ i < v.length := (hσ_lt hv i).mpr hi_v
    rw [List.getElem_set]
    rw [← h_getD_lt (swapListAdj (v.set k b) r) i false hi2, h_swapAdj_getD (v.set k b) hv_set i false]
    have hσi_set : σ i < (v.set k b).length := by rw [List.length_set]; exact hσi_v
    rw [h_getD_lt (v.set k b) (σ i) false hσi_set, List.getElem_set]
    by_cases heq : σ k = i
    · have heq' : k = σ i := by rw [← heq, hσ_inv]
      rw [if_pos heq, if_pos heq']
    · have hne' : k ≠ σ i := by
        intro h
        apply heq
        rw [h, hσ_inv]
      rw [if_neg heq, if_neg hne']
      rw [← h_getD_lt (swapListAdj v r) i false (by rw [h_swapAdj_len]; exact hi_v)]
      rw [h_swapAdj_getD v hv i false, h_getD_lt v (σ i) false hσi_v]

  have h_swapPort_len : ∀ {α : Type} (ys : List α) (d : α),
      (swapPortBlock4 ys r d).length = ys.length := by
    intro α ys d
    simp only [swapPortBlock4, List.length_map, List.length_range]

  have h_swapPort_getD : ∀ {α : Type} (ys : List α) (d : α) {m : ℕ},
      r + 1 < m → ys.length = 4 * m →
      ∀ p : ℕ, (swapPortBlock4 ys r d).getD p d = ys.getD (τ p) d := by
    intro α ys d m hm hlen p
    by_cases hp : p < 4 * m
    · have hp_sw : p < (swapPortBlock4 ys r d).length := by rw [h_swapPort_len, hlen]; exact hp
      rw [h_getD_lt _ p d hp_sw]
      simp only [swapPortBlock4, List.getElem_map, List.getElem_range]
      dsimp only [τ, σ]
      by_cases hpr : p / 4 = r
      · simp [hpr]
      · by_cases hpr1 : p / 4 = r + 1
        · simp [hpr, hpr1]
        · have hb1 : (p / 4 == r) = false := beq_false_of_ne hpr
          have hb2 : (p / 4 == r + 1) = false := beq_false_of_ne hpr1
          rw [hb1, hb2]
          simp only [Bool.false_eq_true, ↓reduceIte, hpr, hpr1]
          have hdiv : 4 * (p / 4) + p % 4 = p := by omega
          rw [hdiv]
    · have hp_ge : (swapPortBlock4 ys r d).length ≤ p := by rw [h_swapPort_len, hlen]; omega
      have hτp_ge : ys.length ≤ τ p := by
        have hnot : ¬ (τ p < 4 * m) := mt (hτ_lt hm p).mp hp
        omega
      rw [h_getD_ge _ p d hp_ge, h_getD_ge _ (τ p) d hτp_ge]

  have h_swapPort_inv : ∀ {α : Type} (ys : List α) (d : α) {m : ℕ},
      r + 1 < m → ys.length = 4 * m →
      swapPortBlock4 (swapPortBlock4 ys r d) r d = ys := by
    intro α ys d m hm hlen
    have hlen1 : (swapPortBlock4 ys r d).length = 4 * m := by rw [h_swapPort_len, hlen]
    have hlen2 : (swapPortBlock4 (swapPortBlock4 ys r d) r d).length = ys.length := by
      rw [h_swapPort_len, h_swapPort_len]
    apply List.ext_getElem hlen2
    intro p hp1 hp2
    rw [← h_getD_lt _ p d hp1, ← h_getD_lt ys p d hp2]
    rw [h_swapPort_getD _ d hm hlen1 p, h_swapPort_getD ys d hm hlen (τ p), hτ_inv]

  have h_arcs_len : ∀ cs : PlanarDiagram, (diagramAllArcsFlat cs).length = 4 * cs.length := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c tl ih =>
        change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl).length =
          4 * (c :: tl).length
        rw [List.length_append, ih]
        simp only [List.length_cons, List.length_nil]
        omega

  have h_arcs_elem : ∀ (cs : PlanarDiagram) (p : ℕ), p < 4 * cs.length →
      (diagramAllArcsFlat cs).getD p 0 =
        (let c := cs.getD (p / 4) (0, 0, 0, 0, true)
         [c.1, c.2.1, c.2.2.1, c.2.2.2.1].getD (p % 4) 0) := by
    intro cs
    induction cs with
    | nil =>
        intro p hp
        simp at hp
    | cons c tl ih =>
        intro p hp
        have hp_len : p < ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl).length := by
          rw [List.length_append, h_arcs_len]
          simp only [List.length_cons, List.length_nil] at hp ⊢
          omega
        change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl).getD p 0 = _
        rw [h_getD_lt _ p 0 hp_len]
        by_cases hp4 : p < 4
        · have hdiv0 : p / 4 = 0 := by omega
          have hmod0 : p % 4 = p := by omega
          have hlen4 : p < ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] : List ℕ).length := hp4
          rw [List.getElem_append_left hlen4, hdiv0, hmod0, ← h_getD_lt _ p 0 hlen4]
          rfl
        · let q := p - 4
          have hq_lt : q < 4 * tl.length := by simp only [List.length_cons] at hp; omega
          have hge4 : ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] : List ℕ).length ≤ p := by simp; omega
          rw [List.getElem_append_right hge4]
          have hq_len : q < (diagramAllArcsFlat tl).length := by rw [h_arcs_len]; exact hq_lt
          change (diagramAllArcsFlat tl)[q]'hq_len = _
          rw [← h_getD_lt (diagramAllArcsFlat tl) q 0 hq_len, ih q hq_lt]
          have hdiv_succ : p / 4 = q / 4 + 1 := by omega
          have hmod_eq : p % 4 = q % 4 := by omega
          have hgetD_cons : (c :: tl).getD (q / 4 + 1) (0, 0, 0, 0, true) =
              tl.getD (q / 4) (0, 0, 0, 0, true) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [hdiv_succ, hmod_eq, hgetD_cons]

  let sgnInt : List Bool → ℤ := fun v =>
    if v.getD r false && v.getD (r + 1) false then -1 else 1
  let sgnRat : List Bool → ℚ := fun v => (sgnInt v : ℚ)

  have hsgnInt_sq : ∀ v : List Bool, sgnInt v * sgnInt v = 1 := by
    intro v; dsimp only [sgnInt]; split_ifs <;> rfl
  have hsgnRat_sq : ∀ v : List Bool, sgnRat v * sgnRat v = 1 := by
    intro v; dsimp only [sgnRat]; exact_mod_cast hsgnInt_sq v
  have hsgnRat_ne : ∀ v : List Bool, sgnRat v ≠ 0 := by
    intro v; dsimp only [sgnRat, sgnInt]; split_ifs <;> norm_num
  have hsgnInt_swap : ∀ v : List Bool, r + 1 < v.length → sgnInt (swapListAdj v r) = sgnInt v := by
    intro v hv
    dsimp only [sgnInt]
    rw [h_swapAdj_getD v hv r false, h_swapAdj_getD v hv (r + 1) false]
    have h1 : σ r = r + 1 := by dsimp only [σ]; simp
    have h2 : σ (r + 1) = r := by
      dsimp only [σ]
      have hne : r + 1 ≠ r := by omega
      simp [hne]
    rw [h1, h2, Bool.and_comm]
  have hsgnRat_swap : ∀ v : List Bool, r + 1 < v.length → sgnRat (swapListAdj v r) = sgnRat v := by
    intro v hv
    dsimp only [sgnRat]
    rw [hsgnInt_swap v hv]

  have h_koszul_succ : ∀ (xs : List Bool) (m : ℕ), m < xs.length →
      koszulSignInt xs (m + 1) = (if xs.getD m false then -1 else 1) * koszulSignInt xs m := by
    intro xs m hm
    unfold koszulSignInt
    have htake : xs.take (m + 1) = xs.take m ++ [xs.getD m false] := by
      rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
      rfl
    rw [htake, List.filter_append]
    cases hb : xs.getD m false
    · simp
    · have hfilt : ([true] : List Bool).filter (fun b => b) = [true] := rfl
      rw [hfilt, List.length_append, List.length_singleton]
      set cnt := ((xs.take m).filter (fun b => b)).length
      by_cases hpar : cnt % 2 = 0
      · have hpar1 : (cnt + 1) % 2 ≠ 0 := by omega
        simp [hpar, hpar1]
      · have hpar1 : (cnt + 1) % 2 = 0 := by omega
        simp [hpar, hpar1]

  have h_koszul_edge : ∀ (v : List Bool) (k : ℕ),
      r + 1 < v.length → k < v.length → v.getD k false = false →
      koszulSignInt (swapListAdj v r) (σ k) =
        sgnInt v * sgnInt (v.set k true) * koszulSignInt v k := by
    intro v k hv hk hk_false
    have h_take_le : ∀ m ≤ r, (swapListAdj v r).take m = v.take m := by
      intro m hm
      have hm_v : m ≤ v.length := by omega
      have hm_sw : m ≤ (swapListAdj v r).length := by rw [h_swapAdj_len]; exact hm_v
      apply List.ext_getElem (by rw [List.length_take_of_le hm_sw, List.length_take_of_le hm_v])
      intro i hi1 hi2
      rw [List.getElem_take, List.getElem_take]
      have hi_m : i < m := by rw [List.length_take_of_le hm_v] at hi2; exact hi2
      have hi_v : i < v.length := by omega
      have hi_sw : i < (swapListAdj v r).length := by rw [h_swapAdj_len]; exact hi_v
      rw [← h_getD_lt _ i false hi_sw, ← h_getD_lt v i false hi_v, h_swapAdj_getD v hv i false]
      have hσi : σ i = i := by dsimp only [σ]; split_ifs <;> omega
      rw [hσi]
    have h_set_getD_ne : ∀ (j : ℕ), j < v.length → k ≠ j →
        (v.set k true).getD j false = v.getD j false := by
      intro j hj hkj
      have hj_s : j < (v.set k true).length := by rw [List.length_set]; exact hj
      rw [h_getD_lt _ j false hj_s, h_getD_lt v j false hj, List.getElem_set, if_neg hkj]
    have h_set_getD_eq : (v.set k true).getD k false = true := by
      have hk_s : k < (v.set k true).length := by rw [List.length_set]; exact hk
      rw [h_getD_lt _ k false hk_s, List.getElem_set, if_pos rfl]
    by_cases hkr_lt : k < r
    · have hσk : σ k = k := by dsimp only [σ]; split_ifs <;> omega
      have hsgn_eq : sgnInt (v.set k true) = sgnInt v := by
        dsimp only [sgnInt]
        rw [h_set_getD_ne r (by omega) (by omega), h_set_getD_ne (r + 1) hv (by omega)]
      rw [hσk, hsgn_eq, hsgnInt_sq, one_mul]
      unfold koszulSignInt
      rw [h_take_le k (by omega)]
    · by_cases hkr_eq : k = r
      · subst k
        have hσr : σ r = r + 1 := by dsimp only [σ]; simp
        have hr_sw : r < (swapListAdj v r).length := by rw [h_swapAdj_len]; omega
        rw [hσr, h_koszul_succ (swapListAdj v r) r hr_sw]
        have hk_eq : koszulSignInt (swapListAdj v r) r = koszulSignInt v r := by
          unfold koszulSignInt; rw [h_take_le r (le_refl r)]
        rw [hk_eq, h_swapAdj_getD v hv r false]
        have hs1 : sgnInt v = 1 := by dsimp only [sgnInt]; rw [hk_false]; simp
        have hs2 : sgnInt (v.set r true) = if v.getD (r + 1) false then -1 else 1 := by
          dsimp only [sgnInt]
          rw [h_set_getD_eq, h_set_getD_ne (r + 1) hv (by omega)]
          simp
        rw [hσr, hs1, hs2, one_mul]
      · by_cases hkr1_eq : k = r + 1
        · subst k
          have hσr1 : σ (r + 1) = r := by
            dsimp only [σ]
            have hne : r + 1 ≠ r := by omega
            simp [hne]
          rw [hσr1]
          have hk_eq : koszulSignInt (swapListAdj v r) r = koszulSignInt v r := by
            unfold koszulSignInt; rw [h_take_le r (le_refl r)]
          rw [hk_eq, h_koszul_succ v r (by omega)]
          have hs1 : sgnInt v = 1 := by dsimp only [sgnInt]; rw [hk_false]; simp
          have hs2 : sgnInt (v.set (r + 1) true) = if v.getD r false then -1 else 1 := by
            dsimp only [sgnInt]
            rw [h_set_getD_ne r (by omega) (by omega), h_set_getD_eq]
            simp
          rw [hs1, hs2, one_mul]
          cases v.getD r false <;> simp
        · have hkr_gt : r + 1 < k := by omega
          have hσk : σ k = k := by dsimp only [σ]; split_ifs <;> omega
          have hsgn_eq : sgnInt (v.set k true) = sgnInt v := by
            dsimp only [sgnInt]
            rw [h_set_getD_ne r (by omega) (by omega), h_set_getD_ne (r + 1) hv (by omega)]
          rw [hσk, hsgn_eq, hsgnInt_sq, one_mul]
          have htake_sw : (swapListAdj v r).take k = swapListAdj (v.take k) r := by
            have hk_le : k ≤ v.length := by omega
            have hk_le_sw : k ≤ (swapListAdj v r).length := by rw [h_swapAdj_len]; exact hk_le
            have hvt_len : (v.take k).length = k := List.length_take_of_le hk_le
            have hr_vt : r + 1 < (v.take k).length := by rw [hvt_len]; exact hkr_gt
            apply List.ext_getElem
              (by rw [List.length_take_of_le hk_le_sw, h_swapAdj_len, hvt_len])
            intro i hi1 hi2
            have hi_k : i < k := by rw [List.length_take_of_le hk_le_sw] at hi1; exact hi1
            have hσi_k : σ i < k := (hσ_lt hkr_gt i).mpr hi_k
            rw [List.getElem_take]
            rw [← h_getD_lt (swapListAdj v r) i false (by rw [h_swapAdj_len]; omega)]
            rw [← h_getD_lt (swapListAdj (v.take k) r) i false hi2]
            rw [h_swapAdj_getD v hv i false, h_swapAdj_getD (v.take k) hr_vt i false]
            rw [h_getD_lt v (σ i) false (by omega),
                h_getD_lt (v.take k) (σ i) false (by rw [hvt_len]; exact hσi_k),
                List.getElem_take]
          have hperm_take : ((swapListAdj v r).take k).Perm (v.take k) := by
            rw [htake_sw]
            exact h_swapAdj_perm r (v.take k)
          unfold koszulSignInt
          rw [(hperm_take.filter (fun b => b)).length_eq]

  let D := L.crossings
  let D' := L'.crossings
  let n := D.length
  have hr_n : r + 1 < n := hr
  have hD'_eq : D' = swapListAdj D r := by change L'.crossings = _; rw [hEq]
  have hD'_len : D'.length = n := by rw [hD'_eq, h_swapAdj_len]
  have hCb'_eq : L'.cornerColor = swapPortBlock4 L.cornerColor r false := by rw [hEq]
  have hPsc'_eq : L'.portSurfComp = swapPortBlock4 L.portSurfComp r 0 := by rw [hEq]
  have hNf'_eq : L'.numFree = L.numFree := by rw [hEq]
  have hFrc'_eq : L'.freeRightColor = L.freeRightColor := by rw [hEq]
  have hNsc'_eq : L'.numSecondComps = L.numSecondComps := by rw [hEq]
  have hFsc'_eq : L'.freeSurfComp = L.freeSurfComp := by rw [hEq]

  rcases hL with ⟨_, hCbLenL, _, hPscLenL, _⟩
  rcases hCombL with ⟨_, _, hArcLtL, hArcGeL, _, _, hArcCharL, hCircMemL, hSameSymL,
    hSameTransL, hRepsL, hLabelConstL, _, _, ⟨hGensNodupL, hGensMemL⟩,
    hPermValidL, hRightColConstL⟩
  rcases hCombL' with ⟨_, _, hArcLtL', hArcGeL', _, _, hArcCharL', hCircMemL', hSameSymL',
    hSameTransL', hRepsL', _, _, _, ⟨hGensNodupL', hGensMemL'⟩, _, _⟩
  change ∀ p : ℕ, p < 4 * D.length ↔ sigmaArcFlat D p < 4 * D.length at hArcLtL
  change ∀ p : ℕ, 4 * D.length ≤ p → sigmaArcFlat D p = p at hArcGeL
  change ∀ p : ℕ, p < 4 * D'.length ↔ sigmaArcFlat D' p < 4 * D'.length at hArcLtL'
  change ∀ p : ℕ, 4 * D'.length ≤ p → sigmaArcFlat D' p = p at hArcGeL'

  have h_arcs_equiv : ∀ p < 4 * n,
      (diagramAllArcsFlat D').getD p 0 = (diagramAllArcsFlat D).getD (τ p) 0 := by
    intro p hp
    have hp' : p < 4 * D'.length := by rw [hD'_len]; exact hp
    have hτp : τ p < 4 * D.length := (hτ_lt hr_n p).mpr hp
    rw [h_arcs_elem D' p hp', h_arcs_elem D (τ p) hτp, hD'_eq]
    rw [h_swapAdj_getD D hr_n (p / 4) (0, 0, 0, 0, true), hτ_div p, hτ_mod p]

  have h_sigmaArc_equiv : ∀ p : ℕ, sigmaArcFlat D' p = τ (sigmaArcFlat D (τ p)) := by
    intro p
    by_cases hp : p < 4 * n
    · have hp' : p < 4 * D'.length := by rw [hD'_len]; exact hp
      have hτp : τ p < 4 * n := (hτ_lt hr_n p).mpr hp
      let q₀ := sigmaArcFlat D (τ p)
      have hq₀_lt : q₀ < 4 * n := (hArcLtL (τ p)).mp hτp
      obtain ⟨hq₀_ne, hq₀_arc⟩ := (hArcCharL (τ p) q₀ hτp hq₀_lt).mp rfl
      let q' := τ q₀
      have hq'_lt : q' < 4 * n := (hτ_lt hr_n q₀).mpr hq₀_lt
      have hq'_lt' : q' < 4 * D'.length := by rw [hD'_len]; exact hq'_lt
      have hq'_ne : q' ≠ p := by
        intro heq
        apply hq₀_ne
        calc q₀ = τ (τ q₀) := (hτ_inv q₀).symm
          _ = τ p := congrArg τ heq
      have hq'_arc : (diagramAllArcsFlat D').getD q' 0 = (diagramAllArcsFlat D').getD p 0 := by
        rw [h_arcs_equiv q' hq'_lt, h_arcs_equiv p hp, hτ_inv, hq₀_arc]
      exact ((hArcCharL' p q' hp' hq'_lt').mpr ⟨hq'_ne, hq'_arc⟩).symm
    · have hp_ge' : 4 * D'.length ≤ p := by rw [hD'_len]; omega
      have hτp_ge : 4 * D.length ≤ τ p := by
        have hnot : ¬ (τ p < 4 * n) := mt (hτ_lt hr_n p).mp hp
        omega
      rw [hArcGeL' p hp_ge', hArcGeL (τ p) hτp_ge, hτ_inv]

  have h_sigmaRes_equiv : ∀ (v : List Bool), r + 1 < v.length →
      ∀ p : ℕ, sigmaResFlat (swapListAdj v r) p = τ (sigmaResFlat v (τ p)) := by
    intro v hv p
    unfold sigmaResFlat
    dsimp only
    rw [h_swapAdj_getD v hv (p / 4) false, hτ_div p, hτ_mod p]
    let j' : ℕ :=
      if v.getD (σ (p / 4)) false then
        match p % 4 with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
      else
        match p % 4 with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
    have hj' : j' < 4 := by
      dsimp only [j']
      rcases p % 4 with _ | _ | _ | _ <;> split_ifs <;> simp
    change 4 * (p / 4) + j' = τ (4 * σ (p / 4) + j')
    rw [hτ_block (σ (p / 4)) j' hj', hσ_inv]

  have h_step_fwd : ∀ (v : List Bool), r + 1 < v.length →
      ∀ x y : ℕ, PortStepRel D' (swapListAdj v r) x y → PortStepRel D v (τ x) (τ y) := by
    intro v hv x y hst
    rcases hst with h1 | h2
    · left
      rw [h1, h_sigmaArc_equiv x, hτ_inv]
    · right
      rw [h2, h_sigmaRes_equiv v hv x, hτ_inv]

  have h_step_bwd : ∀ (v : List Bool), r + 1 < v.length →
      ∀ x y : ℕ, PortStepRel D v x y → PortStepRel D' (swapListAdj v r) (τ x) (τ y) := by
    intro v hv x y hst
    rcases hst with h1 | h2
    · left
      rw [h1, h_sigmaArc_equiv (τ x), hτ_inv]
    · right
      rw [h2, h_sigmaRes_equiv v hv (τ x), hτ_inv]

  have h_rtg_fwd : ∀ (v : List Bool), r + 1 < v.length →
      ∀ a b : ℕ, Relation.ReflTransGen (PortStepRel D' (swapListAdj v r)) a b →
        Relation.ReflTransGen (PortStepRel D v) (τ a) (τ b) := by
    intro v hv a b hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih => exact Relation.ReflTransGen.head (h_step_fwd v hv _ _ hstep) ih

  have h_rtg_bwd : ∀ (v : List Bool), r + 1 < v.length →
      ∀ a b : ℕ, Relation.ReflTransGen (PortStepRel D v) a b →
        Relation.ReflTransGen (PortStepRel D' (swapListAdj v r)) (τ a) (τ b) := by
    intro v hv a b hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih => exact Relation.ReflTransGen.head (h_step_bwd v hv _ _ hstep) ih

  have h_circle_equiv : ∀ (v : List Bool), r + 1 < v.length →
      ∀ p < 4 * n, ∀ q : ℕ,
        (circleOfFlat D' (swapListAdj v r) p).contains q =
          (circleOfFlat D v (τ p)).contains (τ q) := by
    intro v hv p hp q
    have hp' : p < 4 * D'.length := by rw [hD'_len]; exact hp
    have hτp : τ p < 4 * n := (hτ_lt hr_n p).mpr hp
    apply Bool.eq_iff_iff.mpr
    rw [hCircMemL' (swapListAdj v r) p hp' q, hCircMemL v (τ p) hτp (τ q), hD'_len]
    constructor
    · rintro ⟨hq, hrt⟩
      exact ⟨(hτ_lt hr_n q).mpr hq, h_rtg_fwd v hv p q hrt⟩
    · rintro ⟨hτq, hrt⟩
      refine ⟨(hτ_lt hr_n q).mp hτq, ?_⟩
      have hrt' := h_rtg_bwd v hv (τ p) (τ q) hrt
      rwa [hτ_inv, hτ_inv] at hrt'

  have h_sameCircle_equiv : ∀ (v : List Bool), r + 1 < v.length →
      ∀ p < 4 * n, ∀ q : ℕ,
        sameCircleFlat D' (swapListAdj v r) p q = sameCircleFlat D v (τ p) (τ q) :=
    h_circle_equiv

  have h_reps_perm : ∀ (v : List Bool), r + 1 < v.length →
      ∃ ρ : ℕ → ℕ,
        ((circleRepsFlat D' (swapListAdj v r)).map ρ).Perm (circleRepsFlat D v) ∧
        ∀ p' ∈ circleRepsFlat D' (swapListAdj v r),
          p' < 4 * n ∧ ρ p' < 4 * n ∧ sameCircleFlat D v (τ p') (ρ p') = true := by
    intro v hv
    let v' := swapListAdj v r
    obtain ⟨hNodupL, hLtL, hExUniqL⟩ := hRepsL v
    obtain ⟨hNodupL', hLtL', hExUniqL'⟩ := hRepsL' v'
    let ρ : ℕ → ℕ := fun p' =>
      if hp' : p' < 4 * n then
        Classical.choose (hExUniqL (τ p') ((hτ_lt hr_n p').mpr hp')).exists
      else 0
    have hρ_spec : ∀ p' : ℕ, p' < 4 * n →
        ρ p' ∈ circleRepsFlat D v ∧ sameCircleFlat D v (τ p') (ρ p') = true := by
      intro p' hp'
      dsimp only [ρ]
      rw [dif_pos hp']
      exact Classical.choose_spec (hExUniqL (τ p') ((hτ_lt hr_n p').mpr hp')).exists
    refine ⟨ρ, ?_, ?_⟩
    · have hMapNodup : ((circleRepsFlat D' v').map ρ).Nodup := by
        apply hNodupL'.map_on
        intro p₁ hp₁ p₂ hp₂ heq
        have hp₁_lt : p₁ < 4 * n := by rw [← hD'_len]; exact hLtL' p₁ hp₁
        have hp₂_lt : p₂ < 4 * n := by rw [← hD'_len]; exact hLtL' p₂ hp₂
        have ⟨hρ₁_mem, hρ₁_same⟩ := hρ_spec p₁ hp₁_lt
        have ⟨_, hρ₂_same⟩ := hρ_spec p₂ hp₂_lt
        rw [← heq] at hρ₂_same
        have hq_lt : ρ p₁ < 4 * n := hLtL (ρ p₁) hρ₁_mem
        have hτ₁_lt : τ p₁ < 4 * n := (hτ_lt hr_n p₁).mpr hp₁_lt
        have hτ₂_lt : τ p₂ < 4 * n := (hτ_lt hr_n p₂).mpr hp₂_lt
        have hsym : sameCircleFlat D v (ρ p₁) (τ p₂) = true := by
          rw [hSameSymL v (ρ p₁) (τ p₂) hq_lt hτ₂_lt]
          exact hρ₂_same
        have htr : sameCircleFlat D v (τ p₁) (τ p₂) = true :=
          hSameTransL v (τ p₁) (ρ p₁) (τ p₂) hτ₁_lt hq_lt hτ₂_lt hρ₁_same hsym
        have hsame' : sameCircleFlat D' v' p₁ p₂ = true := by
          rw [h_sameCircle_equiv v hv p₁ hp₁_lt p₂]
          exact htr
        have hp₁_lt' : p₁ < 4 * D'.length := by rw [hD'_len]; exact hp₁_lt
        have hrefl' : sameCircleFlat D' v' p₁ p₁ = true :=
          (hCircMemL' v' p₁ hp₁_lt' p₁).mpr ⟨hp₁_lt', Relation.ReflTransGen.refl⟩
        obtain ⟨_, _, huniq'⟩ := hExUniqL' p₁ hp₁_lt'
        exact (huniq' p₁ ⟨hp₁, hrefl'⟩).trans (huniq' p₂ ⟨hp₂, hsame'⟩).symm
      rw [List.perm_ext_iff_of_nodup hMapNodup hNodupL]
      intro q
      constructor
      · intro hq
        rcases List.mem_map.mp hq with ⟨p', hp', rfl⟩
        have hp'_lt : p' < 4 * n := by rw [← hD'_len]; exact hLtL' p' hp'
        exact (hρ_spec p' hp'_lt).1
      · intro hq
        have hq_lt : q < 4 * n := hLtL q hq
        have hτq_lt' : τ q < 4 * D'.length := by rw [hD'_len]; exact (hτ_lt hr_n q).mpr hq_lt
        obtain ⟨p', ⟨hp'_mem, hsame'⟩, _⟩ := hExUniqL' (τ q) hτq_lt'
        have hp'_lt : p' < 4 * n := by rw [← hD'_len]; exact hLtL' p' hp'_mem
        have hτq_lt : τ q < 4 * n := (hτ_lt hr_n q).mpr hq_lt
        have hsameD : sameCircleFlat D v q (τ p') = true := by
          have h := h_sameCircle_equiv v hv (τ q) hτq_lt p'
          rw [hτ_inv] at h
          rw [← h]
          exact hsame'
        have hsameD_sym : sameCircleFlat D v (τ p') q = true := by
          rw [hSameSymL v (τ p') q ((hτ_lt hr_n p').mpr hp'_lt) hq_lt]
          exact hsameD
        obtain ⟨_, _, huniqL⟩ := hExUniqL (τ p') ((hτ_lt hr_n p').mpr hp'_lt)
        have hρ_eq : ρ p' = q :=
          (huniqL (ρ p') (hρ_spec p' hp'_lt)).trans (huniqL q ⟨hq, hsameD_sym⟩).symm
        exact List.mem_map.mpr ⟨p', hp'_mem, hρ_eq⟩
    · intro p' hp'
      have hp'_lt : p' < 4 * n := by rw [← hD'_len]; exact hLtL' p' hp'
      have ⟨hmem, hsame⟩ := hρ_spec p' hp'_lt
      exact ⟨hp'_lt, hLtL (ρ p') hmem, hsame⟩

  have h_validLee_equiv : ∀ (v' fp' : List Bool),
      isValidLeeGen D' (v', fp') = isValidLeeGen D (swapListAdj v' r, swapPortBlock4 fp' r false) := by
    intro v' fp'
    unfold isValidLeeGen
    dsimp only
    rw [hD'_len, h_swapAdj_len, h_swapPort_len]
    change (v'.length == n && fp'.length == 4 * n &&
        (List.range (4 * n)).all (fun p =>
          fp'.getD (sigmaArcFlat D' p) false == fp'.getD p false &&
            fp'.getD (sigmaResFlat v' p) false == fp'.getD p false)) =
      (v'.length == n && fp'.length == 4 * n &&
        (List.range (4 * n)).all (fun p =>
          (swapPortBlock4 fp' r false).getD (sigmaArcFlat D p) false ==
            (swapPortBlock4 fp' r false).getD p false &&
          (swapPortBlock4 fp' r false).getD (sigmaResFlat (swapListAdj v' r) p) false ==
            (swapPortBlock4 fp' r false).getD p false))
    by_cases hv : v'.length = n
    · by_cases hfp : fp'.length = 4 * n
      · simp only [hv, hfp, beq_self_eq_true, Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        rw [List.all_eq_true, List.all_eq_true]
        have hr_v' : r + 1 < v'.length := by rw [hv]; exact hr_n
        have hr_v : r + 1 < (swapListAdj v' r).length := by rw [h_swapAdj_len, hv]; exact hr_n
        constructor
        · intro hall q hq
          have hq_lt : q < 4 * n := List.mem_range.mp hq
          have hτq_mem : τ q ∈ List.range (4 * n) := List.mem_range.mpr ((hτ_lt hr_n q).mpr hq_lt)
          have h_at := hall (τ q) hτq_mem
          have harc : τ (sigmaArcFlat D q) = sigmaArcFlat D' (τ q) := by
            rw [h_sigmaArc_equiv (τ q), hτ_inv]
          have hres : τ (sigmaResFlat (swapListAdj v' r) q) = sigmaResFlat v' (τ q) := by
            have h1 := h_sigmaRes_equiv (swapListAdj v' r) hr_v (τ q)
            rw [h_swapAdj_inv, hτ_inv] at h1
            exact h1.symm
          rw [h_swapPort_getD fp' false hr_n hfp (sigmaArcFlat D q),
              h_swapPort_getD fp' false hr_n hfp q,
              h_swapPort_getD fp' false hr_n hfp (sigmaResFlat (swapListAdj v' r) q),
              harc, hres]
          exact h_at
        · intro hall p hp
          have hp_lt : p < 4 * n := List.mem_range.mp hp
          have hτp_mem : τ p ∈ List.range (4 * n) := List.mem_range.mpr ((hτ_lt hr_n p).mpr hp_lt)
          have h_at := hall (τ p) hτp_mem
          have harc : τ (sigmaArcFlat D (τ p)) = sigmaArcFlat D' p := (h_sigmaArc_equiv p).symm
          have hres : τ (sigmaResFlat (swapListAdj v' r) (τ p)) = sigmaResFlat v' p := by
            have h1 := h_sigmaRes_equiv (swapListAdj v' r) hr_v p
            rw [h_swapAdj_inv] at h1
            exact h1.symm
          rw [h_swapPort_getD fp' false hr_n hfp (sigmaArcFlat D (τ p)),
              h_swapPort_getD fp' false hr_n hfp (τ p),
              h_swapPort_getD fp' false hr_n hfp (sigmaResFlat (swapListAdj v' r) (τ p)),
              harc, hres, hτ_inv] at h_at
          exact h_at
      · have hb : (fp'.length == 4 * n) = false := beq_false_of_ne hfp
        rw [hb]
        simp only [Bool.and_false, Bool.false_and]
    · have hb : (v'.length == n) = false := beq_false_of_ne hv
      rw [hb]
      simp only [Bool.false_and]

  have h_validLee_lens : ∀ (C : PlanarDiagram) (v f : List Bool),
      isValidLeeGen C (v, f) = true → v.length = C.length ∧ f.length = 4 * C.length := by
    intro C v f hval
    unfold isValidLeeGen at hval
    simp only [Bool.and_eq_true, beq_iff_eq] at hval
    exact ⟨hval.1.1, hval.1.2⟩

  let swapGen : LinkLeeGen → LinkLeeGen := fun g =>
    (swapListAdj g.1 r, swapPortBlock4 g.2.1 r false, g.2.2)

  have h_gen_mem_equiv : ∀ g' : LinkLeeGen,
      g' ∈ allValidLinkLeeGens L' ↔ swapGen g' ∈ allValidLinkLeeGens L := by
    intro g'
    rw [hGensMemL' g', hGensMemL (swapGen g'), hNf'_eq]
    dsimp only [swapGen]
    rw [← h_validLee_equiv g'.1 g'.2.1]

  have h_swapGen_inv_of_lens : ∀ g : LinkLeeGen,
      g.1.length = n → g.2.1.length = 4 * n → swapGen (swapGen g) = g := by
    intro g hv hfp
    rcases g with ⟨v, fp, ff⟩
    dsimp only [swapGen] at hv hfp ⊢
    rw [h_swapAdj_inv v, h_swapPort_inv fp false hr_n hfp]

  have h_swapGen_inv_L : ∀ g ∈ allValidLinkLeeGens L, swapGen (swapGen g) = g := by
    intro g hg
    obtain ⟨hv, hfp⟩ := h_validLee_lens D g.1 g.2.1 ((hGensMemL g).mp hg).1
    exact h_swapGen_inv_of_lens g hv hfp

  have h_swapGen_inv_L' : ∀ g' ∈ allValidLinkLeeGens L', swapGen (swapGen g') = g' := by
    intro g' hg'
    obtain ⟨hv, hfp⟩ := h_validLee_lens D' g'.1 g'.2.1 ((hGensMemL' g').mp hg').1
    rw [hD'_len] at hv hfp
    exact h_swapGen_inv_of_lens g' hv hfp

  have h_gen_mem_equiv_symm : ∀ g : LinkLeeGen,
      g ∈ allValidLinkLeeGens L ↔ swapGen g ∈ allValidLinkLeeGens L' := by
    intro g
    rw [h_gen_mem_equiv (swapGen g)]
    constructor
    · intro hg
      rwa [h_swapGen_inv_L g hg]
    · intro hsw
      obtain ⟨hv, hfp⟩ := h_validLee_lens D (swapGen (swapGen g)).1 (swapGen (swapGen g)).2.1
        ((hGensMemL (swapGen (swapGen g))).mp hsw).1
      dsimp only [swapGen] at hv hfp
      rw [h_swapAdj_len, h_swapAdj_len] at hv
      rw [h_swapPort_len, h_swapPort_len] at hfp
      rwa [h_swapGen_inv_of_lens g hv hfp] at hsw

  have h_gens_perm : ((allValidLinkLeeGens L).map swapGen).Perm (allValidLinkLeeGens L') := by
    have hMapNodup : ((allValidLinkLeeGens L).map swapGen).Nodup := by
      apply hGensNodupL.map_on
      intro g₁ hg₁ g₂ hg₂ heq
      calc g₁ = swapGen (swapGen g₁) := (h_swapGen_inv_L g₁ hg₁).symm
        _ = swapGen (swapGen g₂) := congrArg swapGen heq
        _ = g₂ := h_swapGen_inv_L g₂ hg₂
    rw [List.perm_ext_iff_of_nodup hMapNodup hGensNodupL']
    intro g'
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨g, hg, rfl⟩
      exact (h_gen_mem_equiv_symm g).mp hg
    · intro hg'
      exact List.mem_map.mpr ⟨swapGen g', (h_gen_mem_equiv g').mp hg', h_swapGen_inv_L' g' hg'⟩

  have hD_perm : D'.Perm D := by
    rw [hD'_eq]
    exact h_swapAdj_perm r D
  have h_numPos_eq : numPosCrossings D' = numPosCrossings D :=
    (hD_perm.filter crossingIsPos).length_eq
  have h_numNeg_eq : numNegCrossings D' = numNegCrossings D :=
    (hD_perm.filter (fun c => !crossingIsPos c)).length_eq

  have h_gradings_eq : ∀ g' ∈ allValidLinkLeeGens L',
      linkLeeHomGrading L' g'.1 = linkLeeHomGrading L (swapGen g').1 ∧
      linkLeeQuantumGrading L' g' = linkLeeQuantumGrading L (swapGen g') := by
    intro g' hg'
    let g := swapGen g'
    have hg : g ∈ allValidLinkLeeGens L := (h_gen_mem_equiv g').mp hg'
    have hg_val : isValidLeeGen D (g.1, g.2.1) = true := ((hGensMemL g).mp hg).1
    obtain ⟨hg1_len, _⟩ := h_validLee_lens D g.1 g.2.1 hg_val
    obtain ⟨_, hg'2_len⟩ := h_validLee_lens D' g'.1 g'.2.1 ((hGensMemL' g').mp hg').1
    rw [hD'_len] at hg'2_len
    have h_hom : linkLeeHomGrading L' g'.1 = linkLeeHomGrading L g.1 := by
      unfold linkLeeHomGrading leeHomGrading
      change (((g'.1.filter (fun b => b)).length : ℤ) - (numNegCrossings D' : ℤ)) =
        ((((swapListAdj g'.1 r).filter (fun b => b)).length : ℤ) - (numNegCrossings D : ℤ))
      rw [((h_swapAdj_perm r g'.1).filter (fun b => b)).length_eq, h_numNeg_eq]
    refine ⟨h_hom, ?_⟩
    have hg'1_eq : swapListAdj g.1 r = g'.1 := by
      dsimp only [g, swapGen]
      exact h_swapAdj_inv g'.1
    obtain ⟨ρ, hρ_perm, hρ_spec⟩ := h_reps_perm g.1 (by rw [hg1_len]; exact hr_n)
    rw [hg'1_eq] at hρ_perm hρ_spec
    have h_pgr : leePGrading D' (g'.1, g'.2.1) = leePGrading D (g.1, g.2.1) := by
      unfold leePGrading
      dsimp only
      rw [← (hρ_perm.map (fun q => if g.2.1.getD q false then (1 : ℤ) else -1)).sum_eq,
          List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p' hp'
      obtain ⟨hp'_lt, hρ_lt, hsame⟩ := hρ_spec p' hp'
      have hτp'_lt : τ p' < 4 * n := (hτ_lt hr_n p').mpr hp'_lt
      have hconst := hLabelConstL g.1 g.2.1 hg_val (τ p') (ρ p') hτp'_lt hρ_lt hsame
      have hblk : g.2.1.getD (τ p') false = g'.2.1.getD p' false := by
        dsimp only [g, swapGen]
        rw [h_swapPort_getD g'.2.1 false hr_n hg'2_len (τ p'), hτ_inv]
      simp only [Function.comp_apply, ← hconst, hblk]
    unfold linkLeeQuantumGrading linkLeePGrading
    change (leePGrading D' (g'.1, g'.2.1) + (g'.2.2.map (fun b => if b then (1 : ℤ) else -1)).sum) +
        linkLeeHomGrading L' g'.1 + (numPosCrossings D' : ℤ) - (numNegCrossings D' : ℤ) =
      (leePGrading D (g.1, g.2.1) + (g.2.2.map (fun b => if b then (1 : ℤ) else -1)).sum) +
        linkLeeHomGrading L g.1 + (numPosCrossings D : ℤ) - (numNegCrossings D : ℤ)
    have hg22 : g.2.2 = g'.2.2 := rfl
    rw [h_pgr, h_hom, h_numPos_eq, h_numNeg_eq, hg22]

  have h_setCircle_len : ∀ (C : List ℕ) (b : Bool) (f : List Bool),
      (setCircleLabelFlat n C b f).length = 4 * n := by
    intro C b f
    simp only [setCircleLabelFlat, List.length_map, List.length_range]

  have h_setCircle_equiv : ∀ (C C' : List ℕ) (b : Bool) (f : List Bool),
      f.length = 4 * n →
      (∀ p < 4 * n, C'.contains p = C.contains (τ p)) →
      setCircleLabelFlat n C' b (swapPortBlock4 f r false) =
        swapPortBlock4 (setCircleLabelFlat n C b f) r false := by
    intro C C' b f hf hC
    have hlen_rhs : (swapPortBlock4 (setCircleLabelFlat n C b f) r false).length = 4 * n := by
      rw [h_swapPort_len, h_setCircle_len]
    apply List.ext_getElem (by rw [h_setCircle_len, hlen_rhs])
    intro p hp1 hp2
    have hp_lt : p < 4 * n := by rw [h_setCircle_len] at hp1; exact hp1
    have hτp_lt : τ p < 4 * n := (hτ_lt hr_n p).mpr hp_lt
    rw [← h_getD_lt _ p false hp2,
        h_swapPort_getD (setCircleLabelFlat n C b f) false hr_n (h_setCircle_len C b f) p,
        h_getD_lt (setCircleLabelFlat n C b f) (τ p) false (by rw [h_setCircle_len]; exact hτp_lt)]
    simp only [setCircleLabelFlat, List.getElem_map, List.getElem_range]
    rw [hC p hp_lt, h_swapPort_getD f false hr_n hf p]

  have h_edge_equiv : ∀ (v fp w fq : List Bool) (k : ℕ),
      v.length = n → fp.length = 4 * n → w.length = n → fq.length = 4 * n → k < n →
      leeEdgeCoeffInt D' (swapListAdj v r, swapPortBlock4 fp r false)
        (swapListAdj w r, swapPortBlock4 fq r false) (σ k) =
      sgnInt v * sgnInt w * leeEdgeCoeffInt D (v, fp) (w, fq) k := by
    intro v fp w fq k hv hfp hw hfq hk
    let v' := swapListAdj v r
    let fp' := swapPortBlock4 fp r false
    let w' := swapListAdj w r
    let fq' := swapPortBlock4 fq r false
    have hv_r : r + 1 < v.length := by rw [hv]; exact hr_n
    unfold leeEdgeCoeffInt
    dsimp only
    rw [hD'_len]
    change (if v'.getD (σ k) false then 0 else _) = _
    have hvk : v'.getD (σ k) false = v.getD k false := by
      dsimp only [v']
      rw [h_swapAdj_getD v hv_r (σ k) false, hσ_inv]
    rw [hvk]
    by_cases hvk_val : v.getD k false = true
    · rw [hvk_val]; simp
    · have hk_false : v.getD k false = false := Bool.eq_false_iff.mpr hvk_val
      rw [hk_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h_ind : ∀ (fout : List Bool), fout.length = 4 * n →
          (if (w', fq') == (swapListAdj (v.set k true) r, swapPortBlock4 fout r false) then
            koszulSignInt v' (σ k) else 0) =
          sgnInt v * sgnInt w *
            (if (w, fq) == (v.set k true, fout) then koszulSignInt v k else 0) := by
        intro fout hfout
        have hbeq : ((w', fq') == (swapListAdj (v.set k true) r, swapPortBlock4 fout r false)) =
            ((w, fq) == (v.set k true, fout)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, Prod.mk.injEq]
          constructor
          · rintro ⟨hw_eq, hfq_eq⟩
            refine ⟨?_, ?_⟩
            · calc w = swapListAdj w' r := (h_swapAdj_inv w).symm
                _ = swapListAdj (swapListAdj (v.set k true) r) r := congrArg (fun x => swapListAdj x r) hw_eq
                _ = v.set k true := h_swapAdj_inv (v.set k true)
            · calc fq = swapPortBlock4 fq' r false := (h_swapPort_inv fq false hr_n hfq).symm
                _ = swapPortBlock4 (swapPortBlock4 fout r false) r false :=
                    congrArg (fun x => swapPortBlock4 x r false) hfq_eq
                _ = fout := h_swapPort_inv fout false hr_n hfout
          · rintro ⟨rfl, rfl⟩
            exact ⟨rfl, rfl⟩
        rw [hbeq]
        by_cases heq : (w, fq) = (v.set k true, fout)
        · have hw_eq : w = v.set k true := (Prod.mk.inj heq).1
          simp only [heq, beq_self_eq_true, ↓reduceIte]
          rw [hw_eq]
          exact h_koszul_edge v k hv_r (by rw [hv]; exact hk) hk_false
        · have hb_ne : ((w, fq) == (v.set k true, fout)) = false := beq_false_of_ne heq
          rw [hb_ne]
          simp
      have hv_set_eq : v'.set (σ k) true = swapListAdj (v.set k true) r :=
        h_swapAdj_set v k true hv_r (by rw [hv]; exact hk)
      have hτ0 : τ (4 * σ k) = 4 * k := by
        have h := hτ_block (σ k) 0 (by decide)
        rw [hσ_inv] at h; simpa using h
      have hτ1 : τ (4 * σ k + 1) = 4 * k + 1 := by
        have h := hτ_block (σ k) 1 (by decide)
        rw [hσ_inv] at h; exact h
      have hτ2 : τ (4 * σ k + 2) = 4 * k + 2 := by
        have h := hτ_block (σ k) 2 (by decide)
        rw [hσ_inv] at h; exact h
      have hσk_lt : σ k < n := (hσ_lt hr_n k).mpr hk
      have hb0_eq : fp'.getD (4 * σ k) false = fp.getD (4 * k) false := by
        dsimp only [fp']
        rw [h_swapPort_getD fp false hr_n hfp (4 * σ k), hτ0]
      have hb2_eq : fp'.getD (4 * σ k + 2) false = fp.getD (4 * k + 2) false := by
        dsimp only [fp']
        rw [h_swapPort_getD fp false hr_n hfp (4 * σ k + 2), hτ2]
      have hsame_eq : sameCircleFlat D' v' (4 * σ k) (4 * σ k + 2) =
          sameCircleFlat D v (4 * k) (4 * k + 2) := by
        dsimp only [v']
        rw [h_sameCircle_equiv v hv_r (4 * σ k) (by omega) (4 * σ k + 2), hτ0, hτ2]
      have hv_set_r : r + 1 < (v.set k true).length := by rw [List.length_set]; exact hv_r
      have hc0_eq : ∀ p < 4 * n,
          (circleOfFlat D' (v'.set (σ k) true) (4 * σ k)).contains p =
            (circleOfFlat D (v.set k true) (4 * k)).contains (τ p) := by
        intro p hp
        rw [hv_set_eq, h_circle_equiv (v.set k true) hv_set_r (4 * σ k) (by omega) p, hτ0]
      have hc1_eq : ∀ p < 4 * n,
          (circleOfFlat D' (v'.set (σ k) true) (4 * σ k + 1)).contains p =
            (circleOfFlat D (v.set k true) (4 * k + 1)).contains (τ p) := by
        intro p hp
        rw [hv_set_eq, h_circle_equiv (v.set k true) hv_set_r (4 * σ k + 1) (by omega) p, hτ1]
      rw [hb0_eq, hb2_eq, hsame_eq]
      by_cases hmer : (!sameCircleFlat D v (4 * k) (4 * k + 2)) = true
      · rw [hmer]
        simp only [↓reduceIte]
        have hfout_eq : setCircleLabelFlat n (circleOfFlat D' (v'.set (σ k) true) (4 * σ k))
            (fp.getD (4 * k) false == fp.getD (4 * k + 2) false) fp' =
            swapPortBlock4 (setCircleLabelFlat D.length (circleOfFlat D (v.set k true) (4 * k))
              (fp.getD (4 * k) false == fp.getD (4 * k + 2) false) fp) r false :=
          h_setCircle_equiv _ _ _ fp hfp hc0_eq
        rw [hfout_eq, hv_set_eq]
        exact h_ind _ (h_setCircle_len _ _ _)
      · have hmer_f : (!sameCircleFlat D v (4 * k) (4 * k + 2)) = false := Bool.eq_false_iff.mpr hmer
        rw [hmer_f]
        simp only [Bool.false_eq_true, ↓reduceIte]
        let c1' := circleOfFlat D' (v'.set (σ k) true) (4 * σ k)
        let c2' := circleOfFlat D' (v'.set (σ k) true) (4 * σ k + 1)
        let c1 := circleOfFlat D (v.set k true) (4 * k)
        let c2 := circleOfFlat D (v.set k true) (4 * k + 1)
        have hsplit_out : ∀ b1 b2 : Bool,
            setCircleLabelFlat n c1' b1 (setCircleLabelFlat n c2' b2 fp') =
              swapPortBlock4 (setCircleLabelFlat D.length c1 b1 (setCircleLabelFlat D.length c2 b2 fp))
                r false := by
          intro b1 b2
          rw [h_setCircle_equiv c2 c2' b2 fp hfp hc1_eq]
          exact h_setCircle_equiv c1 c1' b1 _ (h_setCircle_len c2 b2 fp) hc0_eq
        cases fp.getD (4 * k) false
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (if (w', fq') == (v'.set (σ k) true, setCircleLabelFlat n c1' false (setCircleLabelFlat n c2' false fp'))
              then koszulSignInt v' (σ k) else 0) +
            (if (w', fq') == (v'.set (σ k) true, setCircleLabelFlat n c1' true (setCircleLabelFlat n c2' true fp'))
              then koszulSignInt v' (σ k) else 0) = _
          rw [hsplit_out false false, hsplit_out true true, hv_set_eq,
              h_ind _ (h_setCircle_len _ _ _), h_ind _ (h_setCircle_len _ _ _), ← mul_add]
        · simp only [↓reduceIte]
          change (if (w', fq') == (v'.set (σ k) true, setCircleLabelFlat n c1' true (setCircleLabelFlat n c2' false fp'))
              then koszulSignInt v' (σ k) else 0) +
            (if (w', fq') == (v'.set (σ k) true, setCircleLabelFlat n c1' false (setCircleLabelFlat n c2' true fp'))
              then koszulSignInt v' (σ k) else 0) = _
          rw [hsplit_out true false, hsplit_out false true, hv_set_eq,
              h_ind _ (h_setCircle_len _ _ _), h_ind _ (h_setCircle_len _ _ _), ← mul_add]

  have h_range_perm : ((List.range n).map σ).Perm (List.range n) := by
    have hnodup : ((List.range n).map σ).Nodup := by
      apply List.nodup_range.map_on
      intro x _ y _ heq
      calc x = σ (σ x) := (hσ_inv x).symm
        _ = σ (σ y) := congrArg σ heq
        _ = y := hσ_inv y
    rw [List.perm_ext_iff_of_nodup hnodup List.nodup_range]
    intro m
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (hσ_lt hr_n k).mpr hk
    · intro hm
      exact ⟨σ m, (hσ_lt hr_n m).mpr hm, hσ_inv m⟩

  have h_diffCoeff_equiv : ∀ g ∈ allValidLinkLeeGens L, ∀ h' ∈ allValidLinkLeeGens L',
      linkLeeDiffCoeffInt L' (swapGen g) h' =
        sgnInt g.1 * sgnInt h'.1 * linkLeeDiffCoeffInt L g (swapGen h') := by
    intro g hg h' hh'
    let g' := swapGen g
    let h := swapGen h'
    have hg' : g' ∈ allValidLinkLeeGens L' := (h_gen_mem_equiv_symm g).mp hg
    have hh : h ∈ allValidLinkLeeGens L := (h_gen_mem_equiv h').mp hh'
    have hg_val : isValidLeeGen D (g.1, g.2.1) = true := ((hGensMemL g).mp hg).1
    have hg'_val : isValidLeeGen D' (g'.1, g'.2.1) = true := ((hGensMemL' g').mp hg').1
    obtain ⟨hg1_len, hg2_len⟩ := h_validLee_lens D g.1 g.2.1 hg_val
    obtain ⟨hh1_len, hh2_len⟩ := h_validLee_lens D h.1 h.2.1 (((hGensMemL h).mp hh).1)
    have hh'_eq : swapGen h = h' := h_swapGen_inv_L' h' hh'
    have hh'1_eq : h'.1 = swapListAdj h.1 r := by rw [← hh'_eq]
    have hh'2_eq : h'.2.1 = swapPortBlock4 h.2.1 r false := by rw [← hh'_eq]
    have hsgn_h : sgnInt h'.1 = sgnInt h.1 := by
      rw [hh'1_eq, hsgnInt_swap h.1 (by rw [hh1_len]; exact hr_n)]
    unfold linkLeeDiffCoeffInt
    have hg22 : g'.2.2 = g.2.2 := rfl
    have hh22 : h.2.2 = h'.2.2 := rfl
    rw [hg22, hh22]
    split_ifs with hff
    · unfold leeDiffCoeffInt
      change (if isValidLeeGen D' (g'.1, g'.2.1) then
          ((List.range D'.length).map (fun k' => leeEdgeCoeffInt D' (g'.1, g'.2.1) (h'.1, h'.2.1) k')).sum
        else 0) =
        sgnInt g.1 * sgnInt h'.1 *
          (if isValidLeeGen D (g.1, g.2.1) then
            ((List.range D.length).map (fun k => leeEdgeCoeffInt D (g.1, g.2.1) (h.1, h.2.1) k)).sum
          else 0)
      rw [hg'_val, hg_val, hD'_len]
      simp only [↓reduceIte]
      rw [← (h_range_perm.map (fun k' => leeEdgeCoeffInt D' (g'.1, g'.2.1) (h'.1, h'.2.1) k')).sum_eq,
          List.map_map]
      have hmap_eq : List.map
          ((fun k' => leeEdgeCoeffInt D' (g'.1, g'.2.1) (h'.1, h'.2.1) k') ∘ σ)
          (List.range n) =
          List.map (fun k => (sgnInt g.1 * sgnInt h'.1) * leeEdgeCoeffInt D (g.1, g.2.1) (h.1, h.2.1) k)
          (List.range n) := by
        apply List.map_congr_left
        intro k hk
        dsimp only [Function.comp_apply]
        rw [hsgn_h, hh'1_eq, hh'2_eq]
        exact h_edge_equiv g.1 g.2.1 h.1 h.2.1 k hg1_len hg2_len hh1_len hh2_len
          (List.mem_range.mp hk)
      dsimp only [n] at hmap_eq ⊢
      rw [hmap_eq, List.sum_map_mul_left]
    · simp

  let Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun z =>
    inGenList (allValidLinkLeeGens L') (fun g' => sgnRat g'.1 * z (swapGen g'))

  have hΦ_lin : ∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ,
      Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂ := by
    intro g₁ g₂ a b
    funext g'
    simp only [Φ, inGenList, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

  have hΦ_chain : ∀ i : ℤ, ∀ z : LinkLeeGen → ℚ,
      IsLinkLeeChain L i z → IsLinkLeeChain L' i (Φ z) := by
    intro i z hz g' hne
    dsimp only [Φ, inGenList] at hne
    by_cases hcont : (allValidLinkLeeGens L').contains g' = true
    · rw [hcont] at hne
      simp only [↓reduceIte] at hne
      have hz_ne : z (swapGen g') ≠ 0 := right_ne_zero_of_mul hne
      have hg'_mem : g' ∈ allValidLinkLeeGens L' := List.contains_iff_mem.mp hcont
      refine ⟨hcont, ?_⟩
      rw [(h_gradings_eq g' hg'_mem).1]
      exact (hz (swapGen g') hz_ne).2
    · have hf : (allValidLinkLeeGens L').contains g' = false := Bool.eq_false_iff.mpr hcont
      rw [hf] at hne
      simp only [Bool.false_eq_true, ↓reduceIte] at hne
      exact False.elim (hne rfl)

  have hΦ_diff : ∀ z : LinkLeeGen → ℚ, linkLeeDiff L' (Φ z) = Φ (linkLeeDiff L z) := by
    intro z
    funext h'
    unfold linkLeeDiff
    dsimp only [Φ, inGenList]
    by_cases hcont' : (allValidLinkLeeGens L').contains h' = true
    · rw [hcont']
      simp only [↓reduceIte]
      have hh'_mem : h' ∈ allValidLinkLeeGens L' := List.contains_iff_mem.mp hcont'
      have hh_mem : swapGen h' ∈ allValidLinkLeeGens L := (h_gen_mem_equiv h').mp hh'_mem
      have hcont : (allValidLinkLeeGens L).contains (swapGen h') = true :=
        List.contains_iff_mem.mpr hh_mem
      rw [hcont]
      simp only [↓reduceIte]
      rw [← (h_gens_perm.map (fun g' =>
          (if (allValidLinkLeeGens L').contains g' then sgnRat g'.1 * z (swapGen g') else 0) *
            (linkLeeDiffCoeffInt L' g' h' : ℚ))).sum_eq, List.map_map]
      have hmap : List.map
          ((fun g' =>
              (if (allValidLinkLeeGens L').contains g' then sgnRat g'.1 * z (swapGen g') else 0) *
                (linkLeeDiffCoeffInt L' g' h' : ℚ)) ∘ swapGen)
          (allValidLinkLeeGens L) =
          List.map (fun g => sgnRat h'.1 * (z g * (linkLeeDiffCoeffInt L g (swapGen h') : ℚ)))
          (allValidLinkLeeGens L) := by
        apply List.map_congr_left
        intro g hg
        dsimp only [Function.comp_apply]
        have hg'_mem : swapGen g ∈ allValidLinkLeeGens L' := (h_gen_mem_equiv_symm g).mp hg
        have hg'_cont : (allValidLinkLeeGens L').contains (swapGen g) = true :=
          List.contains_iff_mem.mpr hg'_mem
        obtain ⟨hg1_len, _⟩ := h_validLee_lens D g.1 g.2.1 ((hGensMemL g).mp hg).1
        rw [hg'_cont, h_swapGen_inv_L g hg, h_diffCoeff_equiv g hg h' hh'_mem]
        simp only [↓reduceIte]
        have hsgn_g : sgnRat (swapGen g).1 = sgnRat g.1 :=
          hsgnRat_swap g.1 (by rw [hg1_len]; exact hr_n)
        rw [hsgn_g]
        push_cast
        change (sgnRat g.1 * z g) * (sgnRat g.1 * sgnRat h'.1 * (linkLeeDiffCoeffInt L g (swapGen h') : ℚ)) = _
        calc (sgnRat g.1 * z g) * (sgnRat g.1 * sgnRat h'.1 * (linkLeeDiffCoeffInt L g (swapGen h') : ℚ))
            = (sgnRat g.1 * sgnRat g.1) * (sgnRat h'.1 * (z g * (linkLeeDiffCoeffInt L g (swapGen h') : ℚ))) := by ring
          _ = sgnRat h'.1 * (z g * (linkLeeDiffCoeffInt L g (swapGen h') : ℚ)) := by
              rw [hsgnRat_sq, one_mul]
      rw [hmap, List.sum_map_mul_left]
    · have hf : (allValidLinkLeeGens L').contains h' = false := Bool.eq_false_iff.mpr hcont'
      rw [hf]
      simp

  have hΦ_q : ∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
      IsLinkLeeChain L 0 z →
      (∀ g : LinkLeeGen, z g ≠ 0 → q₀ ≤ linkLeeQuantumGrading L g) →
      ∀ g' : LinkLeeGen, Φ z g' ≠ 0 → q₀ + 0 ≤ linkLeeQuantumGrading L' g' := by
    intro q₀ z _ hq g' hne
    dsimp only [Φ, inGenList] at hne
    by_cases hcont' : (allValidLinkLeeGens L').contains g' = true
    · rw [hcont'] at hne
      simp only [↓reduceIte] at hne
      have hz_ne : z (swapGen g') ≠ 0 := right_ne_zero_of_mul hne
      have hg'_mem : g' ∈ allValidLinkLeeGens L' := List.contains_iff_mem.mp hcont'
      have hq_le := hq (swapGen g') hz_ne
      have hq_eq := (h_gradings_eq g' hg'_mem).2
      omega
    · have hf : (allValidLinkLeeGens L').contains g' = false := Bool.eq_false_iff.mpr hcont'
      rw [hf] at hne
      simp only [Bool.false_eq_true, ↓reduceIte] at hne
      exact False.elim (hne rfl)

  have h_refPortIn_equiv : ∀ p < 4 * n, refPortIn D' p = refPortIn D (τ p) := by
    intro p hp
    unfold refPortIn
    dsimp only
    have hp_div : p / 4 < D'.length := by rw [hD'_len]; omega
    have hτp_div : τ p / 4 < D.length := by rw [hτ_div]; exact (hσ_lt hr_n (p / 4)).mpr (by omega)
    rw [dif_pos hp_div, dif_pos hτp_div, hτ_mod]
    have hcr_eq : D'[p / 4]'hp_div = D[τ p / 4]'hτp_div := by
      rw [← h_getD_lt D' (p / 4) (0, 0, 0, 0, true) hp_div,
          ← h_getD_lt D (τ p / 4) (0, 0, 0, 0, true) hτp_div,
          hD'_eq, h_swapAdj_getD D hr_n (p / 4) (0, 0, 0, 0, true), hτ_div]
    rw [hcr_eq]

  have hΦ_cocycle : ∀ (rootPos : Bool) (bs : List Bool),
      Φ (canonicalCocycle L (permissibleOri L rootPos bs)) =
        sgnRat (oriRes L' (permissibleOri L' rootPos bs)) •
          canonicalCocycle L' (permissibleOri L' rootPos bs) := by
    intro rootPos bs
    let o := permissibleOri L rootPos bs
    let o' := permissibleOri L' rootPos bs
    have ho1_len : o.1.length = 4 * n := by
      simp only [o, permissibleOri, List.length_map, List.length_range]
      rfl
    have ho'1_len : o'.1.length = 4 * n := by
      simp only [o', permissibleOri, List.length_map, List.length_range]
      exact congrArg (4 * ·) hD'_len
    have ho'1_eq : o'.1 = swapPortBlock4 o.1 r false := by
      apply List.ext_getElem (by rw [ho'1_len, h_swapPort_len, ho1_len])
      intro p hp1 hp2
      have hp_lt : p < 4 * n := by rw [ho'1_len] at hp1; exact hp1
      have hτp_lt : τ p < 4 * n := (hτ_lt hr_n p).mpr hp_lt
      rw [← h_getD_lt _ p false hp2, h_swapPort_getD o.1 false hr_n ho1_len p,
          h_getD_lt o.1 (τ p) false (by rw [ho1_len]; exact hτp_lt)]
      have hp_L' : p < ((List.range (4 * L'.crossings.length)).map (fun q =>
          refPortIn L'.crossings q == (rootPos :: bs).getD (L'.portSurfComp.getD q 0) false)).length := hp1
      have hτp_L : τ p < ((List.range (4 * L.crossings.length)).map (fun q =>
          refPortIn L.crossings q == (rootPos :: bs).getD (L.portSurfComp.getD q 0) false)).length := by
        rw [List.length_map, List.length_range]; exact hτp_lt
      change ((List.range (4 * L'.crossings.length)).map (fun q =>
          refPortIn L'.crossings q == (rootPos :: bs).getD (L'.portSurfComp.getD q 0) false))[p]'hp_L' =
        ((List.range (4 * L.crossings.length)).map (fun q =>
          refPortIn L.crossings q == (rootPos :: bs).getD (L.portSurfComp.getD q 0) false))[τ p]'hτp_L
      rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
      dsimp only [D, D'] at h_refPortIn_equiv
      rw [h_refPortIn_equiv p hp_lt, hPsc'_eq, h_swapPort_getD L.portSurfComp 0 hr_n hPscLenL p]
    have ho'2_eq : o'.2 = o.2 := by
      dsimp only [o, o', permissibleOri]
      rw [hNf'_eq, hFsc'_eq]
    have horiRes_len : (oriRes L o).length = n := by
      simp only [oriRes, List.length_map, List.length_range]
      rfl
    have horiRes'_len : (oriRes L' o').length = n := by
      simp only [oriRes, List.length_map, List.length_range]
      exact hD'_len
    have horiRes_eq : oriRes L' o' = swapListAdj (oriRes L o) r := by
      apply List.ext_getElem (by rw [horiRes'_len, h_swapAdj_len, horiRes_len])
      intro k hk1 hk2
      have hk_lt : k < n := by rw [horiRes'_len] at hk1; exact hk1
      have hσk_lt : σ k < n := (hσ_lt hr_n k).mpr hk_lt
      rw [← h_getD_lt _ k false hk2,
          h_swapAdj_getD (oriRes L o) (by rw [horiRes_len]; exact hr_n) k false,
          h_getD_lt (oriRes L o) (σ k) false (by rw [horiRes_len]; exact hσk_lt)]
      simp only [oriRes, List.getElem_map, List.getElem_range]
      rw [ho'1_eq, h_swapPort_getD o.1 false hr_n ho1_len (4 * k),
          h_swapPort_getD o.1 false hr_n ho1_len (4 * k + 1)]
      have ht0 : τ (4 * k) = 4 * σ k := by simpa using hτ_block k 0 (by decide)
      have ht1 : τ (4 * k + 1) = 4 * σ k + 1 := hτ_block k 1 (by decide)
      rw [ht0, ht1]
    have h_prc_equiv : ∀ p : ℕ, portRightCol L' o' p = portRightCol L o (τ p) := by
      intro p
      unfold portRightCol
      rw [ho'1_eq, h_swapPort_getD o.1 false hr_n ho1_len p, hCb'_eq,
          h_swapPort_getD L.cornerColor false hr_n hCbLenL p,
          h_swapPort_getD L.cornerColor false hr_n hCbLenL (4 * (p / 4) + (p % 4 + 3) % 4)]
      have hj_lt : (p % 4 + 3) % 4 < 4 := by omega
      rw [hτ_block (p / 4) ((p % 4 + 3) % 4) hj_lt, hτ_div p, hτ_mod p]
    have h_frc_equiv : ∀ u : ℕ, freeRightCol L' o' u = freeRightCol L o u := by
      intro u
      unfold freeRightCol
      rw [ho'2_eq, hFrc'_eq]
    funext g'
    dsimp only [Φ, inGenList, Pi.smul_apply, smul_eq_mul]
    unfold canonicalCocycle
    by_cases hcont' : (allValidLinkLeeGens L').contains g' = true
    · rw [hcont']
      simp only [↓reduceIte, Bool.true_and]
      have hg'_mem : g' ∈ allValidLinkLeeGens L' := List.contains_iff_mem.mp hcont'
      let g := swapGen g'
      have hg_mem : g ∈ allValidLinkLeeGens L := (h_gen_mem_equiv g').mp hg'_mem
      have hcont : (allValidLinkLeeGens L).contains g = true := List.contains_iff_mem.mpr hg_mem
      change sgnRat g'.1 * (if (allValidLinkLeeGens L).contains g && (g.1 == oriRes L o) then _ else 0) = _
      rw [hcont, Bool.true_and]
      have hbeq_res : (g.1 == oriRes L o) = (g'.1 == oriRes L' o') := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro h1
          rw [horiRes_eq, ← h1]
          exact (h_swapAdj_inv g'.1).symm
        · intro h1
          dsimp only [g, swapGen]
          rw [h1, horiRes_eq, h_swapAdj_inv]
      rw [hbeq_res]
      by_cases hres : g'.1 = oriRes L' o'
      · simp only [hres, beq_self_eq_true, ↓reduceIte]
        have hg1_ori : g.1 = oriRes L o := by
          dsimp only [g, swapGen]
          rw [hres, horiRes_eq, h_swapAdj_inv]
        have hg_val : isValidLeeGen D (g.1, g.2.1) = true := ((hGensMemL g).mp hg_mem).1
        obtain ⟨hg1_len, _⟩ := h_validLee_lens D g.1 g.2.1 hg_val
        obtain ⟨_, hg'2_len⟩ := h_validLee_lens D' g'.1 g'.2.1 ((hGensMemL' g').mp hg'_mem).1
        rw [hD'_len] at hg'2_len
        obtain ⟨ρ, hρ_perm, hρ_spec⟩ := h_reps_perm g.1 (by rw [hg1_len]; exact hr_n)
        have hg'1_eq : swapListAdj g.1 r = g'.1 := h_swapAdj_inv g'.1
        rw [hg'1_eq, hres] at hρ_perm hρ_spec
        have hpProd_eq : ((circleRepsFlat L.crossings g.1).map (fun p =>
            if (!portRightCol L o p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod =
            ((circleRepsFlat L'.crossings (oriRes L' o')).map (fun p' =>
              if (!portRightCol L' o' p') && g'.2.1.getD p' false then (-1 : ℚ) else 1)).prod := by
          dsimp only [D, D'] at hρ_perm
          rw [← (hρ_perm.map (fun p =>
              if (!portRightCol L o p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod_eq,
              List.map_map]
          apply congrArg List.prod
          apply List.map_congr_left
          intro p' hp'
          obtain ⟨hp'_lt, hρ_lt, hsame⟩ := hρ_spec p' hp'
          have hτp'_lt : τ p' < 4 * n := (hτ_lt hr_n p').mpr hp'_lt
          have hsame_ori : sameCircleFlat D (oriRes L o) (τ p') (ρ p') = true := by
            rwa [← hg1_ori]
          have hcol : portRightCol L o (ρ p') = portRightCol L' o' p' := by
            rw [h_prc_equiv p']
            exact (hRightColConstL o (hPermValidL rootPos bs) (τ p') (ρ p')
              hτp'_lt hρ_lt hsame_ori).symm
          have hlbl : g.2.1.getD (ρ p') false = g'.2.1.getD p' false := by
            rw [← hLabelConstL g.1 g.2.1 hg_val (τ p') (ρ p') hτp'_lt hρ_lt hsame]
            dsimp only [g, swapGen]
            rw [h_swapPort_getD g'.2.1 false hr_n hg'2_len (τ p'), hτ_inv]
          simp only [Function.comp_apply, hcol, hlbl]
        have hfProd_eq : ((List.range L.numFree).map (fun u =>
            if (!freeRightCol L o u) && g.2.2.getD u false then (-1 : ℚ) else 1)).prod =
            ((List.range L'.numFree).map (fun u =>
              if (!freeRightCol L' o' u) && g'.2.2.getD u false then (-1 : ℚ) else 1)).prod := by
          rw [hNf'_eq]
          apply congrArg List.prod
          apply List.map_congr_left
          intro u _
          have hg22 : g.2.2 = g'.2.2 := rfl
          rw [h_frc_equiv u, hg22]
        rw [hpProd_eq, hfProd_eq]
        dsimp only [o']
        simp only [beq_self_eq_true, ↓reduceIte]
      · have hne : (g'.1 == oriRes L' o') = false := beq_false_of_ne hres
        rw [hne]
        simp
    · have hf : (allValidLinkLeeGens L').contains g' = false := Bool.eq_false_iff.mpr hcont'
      rw [hf]
      simp

  have hΦ_perm : ∀ (rootPos : Bool) (coeffs : List Bool → ℚ),
      (∀ σ' : List Bool, σ'.length = L.numSecondComps → coeffs σ' ≠ 0) →
      ∃ (coeffs' : List Bool → ℚ) (w : LinkLeeGen → ℚ),
        (∀ σ' : List Bool, σ'.length = L'.numSecondComps → coeffs' σ' ≠ 0) ∧
        IsLinkLeeChain L' (-1) w ∧
        Φ (((allBoolLists L.numSecondComps).map (fun bs =>
          coeffs bs • canonicalCocycle L (permissibleOri L rootPos bs))).sum) =
        ((allBoolLists L'.numSecondComps).map (fun bs =>
          coeffs' bs • canonicalCocycle L' (permissibleOri L' rootPos bs))).sum +
          linkLeeDiff L' w := by
    intro rootPos coeffs hcoeffs
    let coeffs' : List Bool → ℚ := fun bs =>
      sgnRat (oriRes L' (permissibleOri L' rootPos bs)) * coeffs bs
    have hΦ_zero : Φ 0 = 0 := by
      funext g'
      simp [Φ, inGenList]
    have hΦ_add : ∀ u v : LinkLeeGen → ℚ, Φ (u + v) = Φ u + Φ v := by
      intro u v
      simpa using hΦ_lin u v 1 1
    have hΦ_smul : ∀ (a : ℚ) (u : LinkLeeGen → ℚ), Φ (a • u) = a • Φ u := by
      intro a u
      simpa [hΦ_zero] using hΦ_lin u 0 a 0
    have hΦ_sum : ∀ xs : List (LinkLeeGen → ℚ), Φ xs.sum = (xs.map Φ).sum := by
      intro xs
      induction xs with
      | nil => exact hΦ_zero
      | cons hd tl ih => rw [List.sum_cons, hΦ_add, ih, List.map_cons, List.sum_cons]
    have h_diff_zero : linkLeeDiff L' 0 = 0 := by
      funext g'
      simp only [linkLeeDiff, Pi.zero_apply, zero_mul]
      split_ifs
      · simp
      · rfl
    refine ⟨coeffs', 0, ?_, ?_, ?_⟩
    · intro bs hbs
      rw [hNsc'_eq] at hbs
      exact mul_ne_zero (hsgnRat_ne _) (hcoeffs bs hbs)
    · intro g hg
      exact False.elim (hg rfl)
    · rw [h_diff_zero, add_zero, hNsc'_eq, hΦ_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro bs _
      dsimp only [Function.comp_apply, coeffs']
      rw [hΦ_smul, hΦ_cocycle rootPos bs, smul_smul, mul_comm]

  exact ⟨Φ, hΦ_lin, hΦ_chain, hΦ_diff, hΦ_q, hΦ_perm⟩

