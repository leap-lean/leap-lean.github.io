import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part80
import Submission.ConwayDiagram.SharedPL.Part81

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem bicollar_active_edge_skew_wall_sep : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length))
      (slopes : Fin V_2d.length → ℝ × ℝ)
      (t₁ t₂ : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)
      (a b c₁ c₂ : Fin V_2d.length),
      V_2d.Nodup →
      a.val < b.val →
      c₁ ≠ a → c₁ ≠ b → c₂ ≠ a → c₂ ≠ b → c₁ ≠ c₂ →
      ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) = {a, b, c₁} →
      ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin V_2d.length)) = {a, b, c₂} →
      det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt) (V_2d[c₁.val]'c₁.isLt - V_2d[a.val]'a.isLt) *
        det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt) (V_2d[c₂.val]'c₂.isLt - V_2d[a.val]'a.isLt) < 0 →
      a ∈ M_act →
      b ∈ M_act →
      ∃ δ_pair : ℝ, 0 < δ_pair ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_pair,
        ∀ z_mid : Fin V_2d.length → ℝ,
          (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
          (∀ i ∉ M_act, z_mid i = c_min) →
          let pos := bicEval c_min V_2d M_act slopes δ z_mid
          ∀ q₁ ∈ bicollarCombTets V_2d M_act [t₁],
          ∀ q₂ ∈ bicollarCombTets V_2d M_act [t₂],
            HasRelaxedTetSep pos q₁ q₂ :=
by
  intro c_min V_2d M_act slopes t₁ t₂ a b c₁ c₂ hNodup hab_lt
    hc₁a hc₁b hc₂a hc₂b hc₁₂ hS₁ hS₂ hDetNeg ha_act hb_act
  let n := V_2d.length
  let p2d : Fin n → ℝ × ℝ := fun j => V_2d[j.val]'j.isLt
  let IsActiveEdgeLayerTet : Fin n → Bool →
      (Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)) → Prop :=
    fun c isHi q =>
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      let d_a := bicIdx M_act a ℓ_lo
      let d_b := bicIdx M_act b ℓ_lo
      let u_b := bicIdx M_act b ℓ_hi
      let u_a := bicIdx M_act a ℓ_hi
      let d_c := bicIdx M_act c ℓ_lo
      let u_c := bicIdx M_act c ℓ_hi
      tetFinset q ⊆ {d_a, d_b, u_b, u_a, d_c, u_c} ∧
      (d_c ∈ tetFinset q ∨ u_c ∈ tetFinset q) ∧
      (tetFinset q ∩ {d_a, d_b, u_b, u_a} ⊆ {d_a, d_b, u_b} ∨
       tetFinset q ∩ {d_a, d_b, u_b, u_a} ⊆ {d_a, u_b, u_a})
  let absSum2 : ℝ × ℝ → ℝ := fun u => |u.1| + |u.2|
  let dot2 : ℝ × ℝ → ℝ × ℝ → ℝ := fun u v => u.1 * v.1 + u.2 * v.2
  let normSq2 : ℝ × ℝ → ℝ := fun u => u.1 ^ 2 + u.2 ^ 2

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have hAbsSum2_nn : ∀ u : ℝ × ℝ, 0 ≤ absSum2 u :=
    fun u => add_nonneg (abs_nonneg u.1) (abs_nonneg u.2)
  have hAbsSum2_add : ∀ u v : ℝ × ℝ, absSum2 (u + v) ≤ absSum2 u + absSum2 v := by
    intro u v
    change |u.1 + v.1| + |u.2 + v.2| ≤ (|u.1| + |u.2|) + (|v.1| + |v.2|)
    have h1 := abs_add_le u.1 v.1
    have h2 := abs_add_le u.2 v.2
    linarith
  have hAbsSum2_sub : ∀ u v : ℝ × ℝ, absSum2 (u - v) ≤ absSum2 u + absSum2 v := by
    intro u v
    change |u.1 - v.1| + |u.2 - v.2| ≤ (|u.1| + |u.2|) + (|v.1| + |v.2|)
    have h1 := abs_sub u.1 v.1
    have h2 := abs_sub u.2 v.2
    linarith
  have hAbsSum2_smul : ∀ (r : ℝ) (u : ℝ × ℝ), absSum2 (r • u) = |r| * absSum2 u := by
    intro r u
    change |r * u.1| + |r * u.2| = |r| * (|u.1| + |u.2|)
    rw [abs_mul, abs_mul]
    ring
  have hNormSq2_lb : ∀ u : ℝ × ℝ, (1 / 2 : ℝ) * (absSum2 u) ^ 2 ≤ normSq2 u := by
    intro u
    dsimp only [absSum2, normSq2]
    have h1 : |u.1| ^ 2 = u.1 ^ 2 := sq_abs u.1
    have h2 : |u.2| ^ 2 = u.2 ^ 2 := sq_abs u.2
    have h3 : 0 ≤ (|u.1| - |u.2|) ^ 2 := sq_nonneg _
    nlinarith
  have hDot2_abs : ∀ u v : ℝ × ℝ, |dot2 u v| ≤ absSum2 u * absSum2 v := by
    intro u v
    dsimp only [dot2, absSum2]
    calc |u.1 * v.1 + u.2 * v.2|
        ≤ |u.1 * v.1| + |u.2 * v.2| := abs_add_le _ _
      _ = |u.1| * |v.1| + |u.2| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ (|u.1| + |u.2|) * (|v.1| + |v.2|) := by
          have h1 := abs_nonneg u.1; have h2 := abs_nonneg u.2
          have h3 := abs_nonneg v.1; have h4 := abs_nonneg v.2
          nlinarith
  have hDet2D_abs : ∀ u v : ℝ × ℝ, |det2D u v| ≤ absSum2 u * absSum2 v := by
    intro u v
    dsimp only [det2D, absSum2]
    calc |u.1 * v.2 - u.2 * v.1|
        ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
      _ = |u.1| * |v.2| + |u.2| * |v.1| := by rw [abs_mul, abs_mul]
      _ ≤ (|u.1| + |u.2|) * (|v.1| + |v.2|) := by
          have h1 := abs_nonneg u.1; have h2 := abs_nonneg u.2
          have h3 := abs_nonneg v.1; have h4 := abs_nonneg v.2
          nlinarith
  have hDet2D_pert : ∀ u v η₁ η₂ : ℝ × ℝ,
      |det2D (u + η₁) (v + η₂) - det2D u v| ≤
        absSum2 u * absSum2 η₂ + absSum2 η₁ * absSum2 (v + η₂) := by
    intro u v η₁ η₂
    have hEq : det2D (u + η₁) (v + η₂) - det2D u v =
        det2D u η₂ + det2D η₁ (v + η₂) := by
      dsimp only [det2D]
      change (u.1 + η₁.1) * (v.2 + η₂.2) - (u.2 + η₁.2) * (v.1 + η₂.1) -
          (u.1 * v.2 - u.2 * v.1) =
        (u.1 * η₂.2 - u.2 * η₂.1) + (η₁.1 * (v.2 + η₂.2) - η₁.2 * (v.1 + η₂.1))
      ring
    rw [hEq]
    exact le_trans (abs_add_le _ _)
      (add_le_add (hDet2D_abs u η₂) (hDet2D_abs η₁ (v + η₂)))

  have hBicDiv : ∀ (j : Fin n) (ℓ : Fin 3), (bicIdx M_act j ℓ).val / 3 = j.val := by
    intro j ℓ
    by_cases hj : j ∈ M_act <;> simp only [bicIdx, hj, ↓reduceIte] <;> omega
  have hBicNe_idx : ∀ {i j : Fin n} (ℓ₁ ℓ₂ : Fin 3), i ≠ j →
      bicIdx M_act i ℓ₁ ≠ bicIdx M_act j ℓ₂ := by
    intro i j ℓ₁ ℓ₂ hij hEq
    have h := congrArg (fun v : Fin (3 * n) => v.val / 3) hEq
    rw [hBicDiv, hBicDiv] at h
    exact hij (Fin.ext h)
  have hBicNe_lvl : ∀ {i : Fin n} {ℓ₁ ℓ₂ : Fin 3}, i ∈ M_act → ℓ₁ ≠ ℓ₂ →
      bicIdx M_act i ℓ₁ ≠ bicIdx M_act i ℓ₂ := by
    intro i ℓ₁ ℓ₂ hi hℓ hEq
    simp only [bicIdx, hi, ↓reduceIte, Fin.ext_iff] at hEq
    exact hℓ (Fin.ext (by omega))
  have hab_ne : a ≠ b := fun h => Nat.ne_of_lt hab_lt (congrArg Fin.val h)

  have hPosEval : ∀ (δ : ℝ) (z_mid : Fin n → ℝ),
      (∀ i ∉ M_act, z_mid i = c_min) →
      let effSlope : Fin n → ℝ × ℝ := fun j => if j ∈ M_act then slopes j else (0, 0)
      let effZ : Fin n → Fin 3 → ℝ := fun j ℓ =>
        if j ∈ M_act then
          if ℓ.val = 0 then c_min - 2 * δ
          else if ℓ.val = 1 then z_mid j
          else c_min + 2 * δ
        else c_min
      ∀ (j : Fin n) (ℓ : Fin 3),
        bicEval c_min V_2d M_act slopes δ z_mid (bicIdx M_act j ℓ) =
          BraidClosure.mkR3 ((p2d j).1 + (effZ j ℓ - c_min) * (effSlope j).1)
                            ((p2d j).2 + (effZ j ℓ - c_min) * (effSlope j).2)
                            (effZ j ℓ) := by
    intro δ z_mid hz_inact effSlope effZ j ℓ
    have hFin : (⟨(bicIdx M_act j ℓ).val / 3, by omega⟩ : Fin V_2d.length) = j :=
      Fin.ext (hBicDiv j ℓ)
    by_cases hj : j ∈ M_act
    · have hMod : (bicIdx M_act j ℓ).val % 3 = ℓ.val := by
        simp only [bicIdx, hj, ↓reduceIte]; omega
      dsimp only [bicEval]
      rw [hFin, hMod]
      dsimp only [effZ, effSlope, liftPtAtZ, p2d]
      simp only [hj, ↓reduceIte]
      by_cases h0 : ℓ.val = 0
      · simp only [h0, ↓reduceIte]
      · by_cases h1 : ℓ.val = 1
        · simp only [h1, ↓reduceIte]; norm_num
        · simp only [h0, h1, ↓reduceIte]
    · dsimp only [bicEval]
      rw [hFin]
      dsimp only [effZ, effSlope, liftPtAtZ, embedXYAtZ, p2d]
      simp only [hj, ↓reduceIte, sub_self, zero_mul, add_zero]

  have hL₁_pos : 0 < absSum2 (p2d b - p2d a) := by
    by_contra hle
    dsimp only [absSum2] at hle
    simp only [Prod.fst_sub, Prod.snd_sub] at hle
    have h1 : 0 ≤ |(p2d b).1 - (p2d a).1| := abs_nonneg _
    have h2 : 0 ≤ |(p2d b).2 - (p2d a).2| := abs_nonneg _
    have hz1 : (p2d b).1 - (p2d a).1 = 0 := abs_eq_zero.mp (by linarith)
    have hz2 : (p2d b).2 - (p2d a).2 = 0 := abs_eq_zero.mp (by linarith)
    have hpEq : V_2d[b.val]'b.isLt = V_2d[a.val]'a.isLt :=
      Prod.ext (by dsimp only [p2d] at hz1; linarith) (by dsimp only [p2d] at hz2; linarith)
    exact hab_ne (Fin.ext ((hNodup.getElem_inj_iff.mp hpEq).symm))

  
  
  
  have hSortedEq : ∀ {L₁ L₂ : List (Fin n)},
      L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x : Fin n, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ hMem
      cases L₂ with
      | nil => rfl
      | cons y ys =>
        exfalso
        exact List.not_mem_nil ((hMem y).mpr List.mem_cons_self)
    | cons x xs ih =>
      intro L₂ hP₁ hP₂ hMem
      cases L₂ with
      | nil =>
        exfalso
        exact List.not_mem_nil ((hMem x).mp List.mem_cons_self)
      | cons y ys =>
        obtain ⟨hx_lt, hP₁_xs⟩ := List.pairwise_cons.mp hP₁
        obtain ⟨hy_lt, hP₂_ys⟩ := List.pairwise_cons.mp hP₂
        have hxy : x = y := by
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · exfalso
            rcases List.mem_cons.mp ((hMem x).mp List.mem_cons_self) with rfl | hx_ys
            · exact lt_irrefl _ hlt
            · exact lt_asymm hlt (hy_lt x hx_ys)
          · rfl
          · exfalso
            rcases List.mem_cons.mp ((hMem y).mpr List.mem_cons_self) with rfl | hy_xs
            · exact lt_irrefl _ hgt
            · exact lt_asymm hgt (hx_lt y hy_xs)
        subst hxy
        congr 1
        refine ih hP₁_xs hP₂_ys (fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
        · have hzx : z ≠ x := ne_of_gt (hx_lt z hz)
          rcases List.mem_cons.mp ((hMem z).mp (List.mem_cons_of_mem x hz)) with rfl | hz_ys
          · exact absurd rfl hzx
          · exact hz_ys
        · have hzx : z ≠ x := ne_of_gt (hy_lt z hz)
          rcases List.mem_cons.mp ((hMem z).mpr (List.mem_cons_of_mem x hz)) with rfl | hz_xs
          · exact absurd rfl hzx
          · exact hz_xs

  have hPillar1 : ∀ (t : Fin n × Fin n × Fin n) (c : Fin n),
      c ≠ a → c ≠ b →
      ({t.1, t.2.1, t.2.2} : Finset (Fin n)) = {a, b, c} →
      ∀ q ∈ bicollarCombTets V_2d M_act [t],
        ∃ isHi : Bool, IsActiveEdgeLayerTet c isHi q := by
    intro t c hca hcb hSt q hq
    have hInT : ∀ i : Fin n,
        (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ↔ (i = a ∨ i = b ∨ i = c) := by
      intro i
      have h := Finset.ext_iff.mp hSt i
      simpa only [Finset.mem_insert, Finset.mem_singleton] using h
    let inT : Fin n → Bool := fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2)
    let act := (List.finRange n).filter (fun i => inT i && decide (i ∈ M_act))
    let pinch := (List.finRange n).filter (fun i => inT i && decide (i ∉ M_act))
    have hActSort : act.Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n).filter _
    have hPinchSort : pinch.Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n).filter _
    have hMemAct : ∀ x : Fin n, x ∈ act ↔ (x = a ∨ x = b ∨ x = c) ∧ x ∈ M_act := by
      intro x
      simp only [act, inT, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, hInT]
    have hMemPinch : ∀ x : Fin n, x ∈ pinch ↔ (x = a ∨ x = b ∨ x = c) ∧ x ∉ M_act := by
      intro x
      simp only [pinch, inT, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, hInT]
    have hSwapTet : ∀ (cond : Bool) (r : Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)),
        tetFinset (if cond then r else (r.1, r.2.1, r.2.2.2, r.2.2.1)) = tetFinset r := by
      intro cond r
      cases cond
      · ext v; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · rfl
    have hExclUa : ∀ {U : Finset (Fin (3 * n))} {da db ub ua : Fin (3 * n)},
        ua ∉ U → U ∩ {da, db, ub, ua} ⊆ {da, db, ub} := by
      intro U da db ub ua hNot x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨hxU, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hxU hNot
    have hExclDb : ∀ {U : Finset (Fin (3 * n))} {da db ub ua : Fin (3 * n)},
        db ∉ U → U ∩ {da, db, ub, ua} ⊆ {da, ub, ua} := by
      intro U da db ub ua hNot x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨hxU, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd hxU hNot
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    dsimp only [bicollarCombTets] at hq
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
    change q ∈ ([false, true] : List Bool).flatMap (fun isHi =>
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      let d := fun i => bicIdx M_act i ℓ_lo
      let u := fun i => bicIdx M_act i ℓ_hi
      let P := fun p => bicIdx M_act p ⟨1, by decide⟩
      match act, pinch with
      | [i₀, i₁, i₂], [] =>
          let D₂ := det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
                          (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt)
          let raw := [(d i₀, d i₁, d i₂, u i₂),
                      (d i₀, d i₁, u i₂, u i₁),
                      (d i₀, u i₁, u i₂, u i₀)]
          raw.map fun q =>
            if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      | [i₀, i₁], [p₀] =>
          let D₂ := det2D (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₁.val]'i₁.isLt - V_2d[p₀.val]'p₀.isLt)
          let raw := [(P p₀, d i₀, d i₁, u i₁),
                      (P p₀, d i₀, u i₁, u i₀)]
          raw.map fun q =>
            if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      | [i₀], [p₀, p₁] =>
          let D₂ := det2D (V_2d[p₁.val]'p₁.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
          let q := (P p₀, P p₁, d i₀, u i₀)
          [if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)]
      | _, _ => []) at hq
    rw [List.mem_flatMap] at hq
    rcases hq with ⟨isHi, _, hq_hi⟩
    refine ⟨isHi, ?_⟩
    let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
    have hℓ_ne : ℓ_lo ≠ ℓ_hi := by cases isHi <;> decide
    have hab_fin : a < b := Fin.lt_def.mpr hab_lt
    by_cases hc_act : c ∈ M_act
    · have hPinchEq : pinch = [] := by
        refine hSortedEq hPinchSort List.Pairwise.nil (fun x => ?_)
        rw [hMemPinch]
        simp only [List.not_mem_nil, iff_false, not_and, not_not]
        rintro (rfl | rfl | rfl)
        · exact ha_act
        · exact hb_act
        · exact hc_act
      have hca_val : c.val ≠ a.val := fun h => hca (Fin.ext h)
      have hcb_val : c.val ≠ b.val := fun h => hcb (Fin.ext h)
      rcases lt_or_gt_of_ne hca_val with hca_lt | hac_lt
      · have hca_fin : c < a := Fin.lt_def.mpr hca_lt
        have hcb_fin : c < b := lt_trans hca_fin hab_fin
        have hCabSort : ([c, a, b] : List (Fin n)).Pairwise (· < ·) := by
          simp [hca_fin, hcb_fin, hab_fin]
        have hActEq : act = [c, a, b] := by
          refine hSortedEq hActSort hCabSort (fun x => ?_)
          rw [hMemAct]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun h => by rcases h.1 with rfl | rfl | rfl <;> tauto,
                 fun h => by rcases h with rfl | rfl | rfl <;>
                   exact ⟨by tauto, by assumption⟩⟩
        rw [hActEq, hPinchEq] at hq_hi
        simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq_hi
        rcases hq_hi with ⟨r, rfl | rfl | rfl, rfl⟩
        · dsimp only [IsActiveEdgeLayerTet]
          rw [hSwapTet]
          refine ⟨?_, Or.inl (by simp [tetFinset]), Or.inl (hExclUa ?_)⟩
          · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl | rfl <;> tauto
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hBicNe_idx _ _ hca.symm,
              hBicNe_lvl ha_act hℓ_ne.symm,
              hBicNe_idx _ _ hab_ne,
              hBicNe_idx _ _ hab_ne⟩
        · dsimp only [IsActiveEdgeLayerTet]
          rw [hSwapTet]
          refine ⟨?_, Or.inl (by simp [tetFinset]), Or.inr (hExclDb ?_)⟩
          · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl | rfl <;> tauto
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hBicNe_idx _ _ hcb.symm,
              hBicNe_idx _ _ hab_ne.symm,
              hBicNe_lvl hb_act hℓ_ne,
              hBicNe_idx _ _ hab_ne.symm⟩
        · dsimp only [IsActiveEdgeLayerTet]
          rw [hSwapTet]
          refine ⟨?_, Or.inl (by simp [tetFinset]), Or.inr (hExclDb ?_)⟩
          · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl | rfl <;> tauto
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hBicNe_idx _ _ hcb.symm,
              hBicNe_idx _ _ hab_ne.symm,
              hBicNe_lvl hb_act hℓ_ne,
              hBicNe_idx _ _ hcb.symm⟩
      · have hac_fin : a < c := Fin.lt_def.mpr hac_lt
        rcases lt_or_gt_of_ne hcb_val with hcb_lt | hbc_lt
        · have hcb_fin : c < b := Fin.lt_def.mpr hcb_lt
          have hAcbSort : ([a, c, b] : List (Fin n)).Pairwise (· < ·) := by
            simp [hac_fin, hab_fin, hcb_fin]
          have hActEq : act = [a, c, b] := by
            refine hSortedEq hActSort hAcbSort (fun x => ?_)
            rw [hMemAct]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => by rcases h.1 with rfl | rfl | rfl <;> tauto,
                   fun h => by rcases h with rfl | rfl | rfl <;>
                     exact ⟨by tauto, by assumption⟩⟩
          rw [hActEq, hPinchEq] at hq_hi
          simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq_hi
          rcases hq_hi with ⟨r, rfl | rfl | rfl, rfl⟩
          · dsimp only [IsActiveEdgeLayerTet]
            rw [hSwapTet]
            refine ⟨?_, Or.inl (by simp [tetFinset]), Or.inl (hExclUa ?_)⟩
            · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with rfl | rfl | rfl | rfl <;> tauto
            · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hBicNe_lvl ha_act hℓ_ne.symm,
                hBicNe_idx _ _ hca.symm,
                hBicNe_idx _ _ hab_ne,
                hBicNe_idx _ _ hab_ne⟩
          · dsimp only [IsActiveEdgeLayerTet]
            rw [hSwapTet]
            refine ⟨?_, Or.inl (by simp [tetFinset]), Or.inl (hExclUa ?_)⟩
            · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with rfl | rfl | rfl | rfl <;> tauto
            · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hBicNe_lvl ha_act hℓ_ne.symm,
                hBicNe_idx _ _ hca.symm,
                hBicNe_idx _ _ hab_ne,
                hBicNe_idx _ _ hca.symm⟩
          · dsimp only [IsActiveEdgeLayerTet]
            rw [hSwapTet]
            refine ⟨?_, Or.inr (by simp [tetFinset]), Or.inr (hExclDb ?_)⟩
            · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with rfl | rfl | rfl | rfl <;> tauto
            · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hBicNe_idx _ _ hab_ne.symm,
                hBicNe_idx _ _ hcb.symm,
                hBicNe_lvl hb_act hℓ_ne,
                hBicNe_idx _ _ hab_ne.symm⟩
        · have hbc_fin : b < c := Fin.lt_def.mpr hbc_lt
          have hAbcSort : ([a, b, c] : List (Fin n)).Pairwise (· < ·) := by
            simp [hab_fin, hac_fin, hbc_fin]
          have hActEq : act = [a, b, c] := by
            refine hSortedEq hActSort hAbcSort (fun x => ?_)
            rw [hMemAct]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => by rcases h.1 with rfl | rfl | rfl <;> tauto,
                   fun h => by rcases h with rfl | rfl | rfl <;>
                     exact ⟨by tauto, by assumption⟩⟩
          rw [hActEq, hPinchEq] at hq_hi
          simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq_hi
          rcases hq_hi with ⟨r, rfl | rfl | rfl, rfl⟩
          · dsimp only [IsActiveEdgeLayerTet]
            rw [hSwapTet]
            refine ⟨?_, Or.inl (by simp [tetFinset]), Or.inl (hExclUa ?_)⟩
            · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with rfl | rfl | rfl | rfl <;> tauto
            · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hBicNe_lvl ha_act hℓ_ne.symm,
                hBicNe_idx _ _ hab_ne,
                hBicNe_idx _ _ hca.symm,
                hBicNe_idx _ _ hca.symm⟩
          · dsimp only [IsActiveEdgeLayerTet]
            rw [hSwapTet]
            refine ⟨?_, Or.inr (by simp [tetFinset]), Or.inl (hExclUa ?_)⟩
            · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with rfl | rfl | rfl | rfl <;> tauto
            · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hBicNe_lvl ha_act hℓ_ne.symm,
                hBicNe_idx _ _ hab_ne,
                hBicNe_idx _ _ hca.symm,
                hBicNe_idx _ _ hab_ne⟩
          · dsimp only [IsActiveEdgeLayerTet]
            rw [hSwapTet]
            refine ⟨?_, Or.inr (by simp [tetFinset]), Or.inr (hExclDb ?_)⟩
            · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with rfl | rfl | rfl | rfl <;> tauto
            · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hBicNe_idx _ _ hab_ne.symm,
                hBicNe_lvl hb_act hℓ_ne,
                hBicNe_idx _ _ hcb.symm,
                hBicNe_idx _ _ hab_ne.symm⟩
    · have hAbSort : ([a, b] : List (Fin n)).Pairwise (· < ·) := by simp [hab_fin]
      have hActEq : act = [a, b] := by
        refine hSortedEq hActSort hAbSort (fun x => ?_)
        rw [hMemAct]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by
          rcases h.1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd h.2 hc_act,
          fun h => by rcases h with rfl | rfl <;> exact ⟨by tauto, by assumption⟩⟩
      have hPinchEq : pinch = [c] := by
        refine hSortedEq hPinchSort (List.pairwise_singleton _ c) (fun x => ?_)
        rw [hMemPinch]
        simp only [List.mem_singleton]
        exact ⟨fun h => by
          rcases h.1 with rfl | rfl | rfl
          · exact absurd ha_act h.2
          · exact absurd hb_act h.2
          · rfl,
          fun h => by subst h; exact ⟨Or.inr (Or.inr rfl), hc_act⟩⟩
      have hPcAll : ∀ ℓ₁ ℓ₂ : Fin 3, bicIdx M_act c ℓ₁ = bicIdx M_act c ℓ₂ := by
        intro ℓ₁ ℓ₂
        simp only [bicIdx, hc_act, ↓reduceIte]
      rw [hActEq, hPinchEq] at hq_hi
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq_hi
      rcases hq_hi with ⟨r, rfl | rfl, rfl⟩
      · dsimp only [IsActiveEdgeLayerTet]
        rw [hSwapTet]
        refine ⟨?_, Or.inl (by simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hPcAll _ _)), Or.inl (hExclUa ?_)⟩
        · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPcAll _ _)))))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hBicNe_idx _ _ hca.symm,
            hBicNe_lvl ha_act hℓ_ne.symm,
            hBicNe_idx _ _ hab_ne,
            hBicNe_idx _ _ hab_ne⟩
      · dsimp only [IsActiveEdgeLayerTet]
        rw [hSwapTet]
        refine ⟨?_, Or.inl (by simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hPcAll _ _)), Or.inr (hExclDb ?_)⟩
        · intro v hv; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPcAll _ _)))))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hBicNe_idx _ _ hcb.symm,
            hBicNe_idx _ _ hab_ne.symm,
            hBicNe_lvl hb_act hℓ_ne,
            hBicNe_idx _ _ hab_ne.symm⟩

  
  
  
  have hPillar2 : ∀ {N : ℕ} (q : Fin N → ℝ × ℝ) (d_a d_b u_b u_a : Fin N)
      (W_pos W_neg : Finset (Fin N)),
      0 < det2D (q d_b - q d_a) (q u_b - q d_a) →
      0 < det2D (q u_b - q d_a) (q u_a - q d_a) →
      (W_pos ⊆ {d_a, d_b, u_b} ∨ W_pos ⊆ {d_a, u_b, u_a}) →
      (W_neg ⊆ {d_a, d_b, u_b} ∨ W_neg ⊆ {d_a, u_b, u_a}) →
      ∃ L₂ : ℝ × ℝ → ℝ,
        (∀ (x y : ℝ × ℝ) (α β : ℝ), α + β = 1 → L₂ (α • x + β • y) = α * L₂ x + β * L₂ y) ∧
        (∀ v ∈ W_pos ∩ W_neg, L₂ (q v) = 0) ∧
        (∀ v ∈ W_pos \ W_neg, 0 < L₂ (q v)) ∧
        (∀ v ∈ W_neg \ W_pos, L₂ (q v) < 0) := by
    intro N q d_a d_b u_b u_a W_pos W_neg hD1 hD2 hWp hWn
    let valOf : Fin N → ℝ := fun w =>
      if w ∈ W_pos ∩ W_neg then 0 else if w ∈ W_pos then 1 else -1
    have hValSpec : ∀ w : Fin N,
        (w ∈ W_pos ∩ W_neg → valOf w = 0) ∧
        (w ∈ W_pos \ W_neg → 0 < valOf w) ∧
        (w ∈ W_neg \ W_pos → valOf w < 0) := by
      intro w
      refine ⟨fun hw => by dsimp only [valOf]; simp only [hw, ↓reduceIte],
              fun hw => ?_,
              fun hw => ?_⟩
      · have hw_p : w ∈ W_pos := (Finset.mem_sdiff.mp hw).1
        have hw_n : w ∉ W_neg := (Finset.mem_sdiff.mp hw).2
        have hw_ni : w ∉ W_pos ∩ W_neg := fun hi => hw_n (Finset.mem_inter.mp hi).2
        dsimp only [valOf]; simp only [hw_ni, hw_p, ↓reduceIte]; norm_num
      · have hw_n : w ∈ W_neg := (Finset.mem_sdiff.mp hw).1
        have hw_np : w ∉ W_pos := (Finset.mem_sdiff.mp hw).2
        have hw_ni : w ∉ W_pos ∩ W_neg := fun hi => hw_np (Finset.mem_inter.mp hi).1
        dsimp only [valOf]; simp only [hw_ni, hw_np, ↓reduceIte]; norm_num
    have hSameTri : ∀ (w₀ w₁ w₂ : Fin N),
        0 < det2D (q w₁ - q w₀) (q w₂ - q w₀) →
        W_pos ⊆ {w₀, w₁, w₂} →
        W_neg ⊆ {w₀, w₁, w₂} →
        ∃ L₂ : ℝ × ℝ → ℝ,
          (∀ (x y : ℝ × ℝ) (α β : ℝ), α + β = 1 → L₂ (α • x + β • y) = α * L₂ x + β * L₂ y) ∧
          (∀ v ∈ W_pos ∩ W_neg, L₂ (q v) = 0) ∧
          (∀ v ∈ W_pos \ W_neg, 0 < L₂ (q v)) ∧
          (∀ v ∈ W_neg \ W_pos, L₂ (q v) < 0) := by
      intro w₀ w₁ w₂ hD hSubP hSubN
      let D_tri := det2D (q w₁ - q w₀) (q w₂ - q w₀)
      have hD_ne : D_tri ≠ 0 := ne_of_gt hD
      let b₁ : ℝ × ℝ → ℝ := fun x => det2D (x - q w₀) (q w₂ - q w₀) / D_tri
      let b₂ : ℝ × ℝ → ℝ := fun x => det2D (q w₁ - q w₀) (x - q w₀) / D_tri
      let L₂ : ℝ × ℝ → ℝ := fun x =>
        valOf w₀ * (1 - b₁ x - b₂ x) + valOf w₁ * b₁ x + valOf w₂ * b₂ x
      have hEval0 : L₂ (q w₀) = valOf w₀ := by
        dsimp only [L₂, b₁, b₂, det2D]
        simp [sub_self]
      have hEval1 : L₂ (q w₁) = valOf w₁ := by
        have hb1 : b₁ (q w₁) = 1 := div_self hD_ne
        have hb2 : b₂ (q w₁) = 0 := by
          dsimp only [b₂, det2D]
          have h0 : (q w₁ - q w₀).1 * (q w₁ - q w₀).2 - (q w₁ - q w₀).2 * (q w₁ - q w₀).1 = 0 := by ring
          rw [h0, zero_div]
        dsimp only [L₂]; rw [hb1, hb2]; ring
      have hEval2 : L₂ (q w₂) = valOf w₂ := by
        have hb1 : b₁ (q w₂) = 0 := by
          dsimp only [b₁, det2D]
          have h0 : (q w₂ - q w₀).1 * (q w₂ - q w₀).2 - (q w₂ - q w₀).2 * (q w₂ - q w₀).1 = 0 := by ring
          rw [h0, zero_div]
        have hb2 : b₂ (q w₂) = 1 := div_self hD_ne
        dsimp only [L₂]; rw [hb1, hb2]; ring
      have hEvalOn : ∀ v : Fin N, v ∈ ({w₀, w₁, w₂} : Finset (Fin N)) → L₂ (q v) = valOf v := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hEq | hEq | hEq <;> rw [hEq]
        · exact hEval0
        · exact hEval1
        · exact hEval2
      refine ⟨L₂, ?_, ?_, ?_, ?_⟩
      · intro x y α β hαβ
        have hα : α = 1 - β := by linarith
        subst hα
        dsimp only [L₂, b₁, b₂, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      · intro v hv
        rw [hEvalOn v (hSubP (Finset.mem_inter.mp hv).1)]
        exact (hValSpec v).1 hv
      · intro v hv
        rw [hEvalOn v (hSubP (Finset.mem_sdiff.mp hv).1)]
        exact (hValSpec v).2.1 hv
      · intro v hv
        rw [hEvalOn v (hSubN (Finset.mem_sdiff.mp hv).1)]
        exact (hValSpec v).2.2 hv
    have hdb_ne_ua : d_b ≠ u_a := by
      intro hEq
      have hqEq : q d_b = q u_a := congrArg q hEq
      have hFlip : det2D (q u_b - q d_a) (q u_a - q d_a) =
          - det2D (q d_b - q d_a) (q u_b - q d_a) := by
        rw [hqEq]; dsimp only [det2D]; ring
      linarith
    have hNsq_diag : 0 < normSq2 (q u_b - q d_a) := by
      by_contra hle
      have hnn1 : 0 ≤ (q u_b - q d_a).1 ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ (q u_b - q d_a).2 ^ 2 := sq_nonneg _
      have he1 : (q u_b - q d_a).1 = 0 := by dsimp only [normSq2] at hle; nlinarith
      have he2 : (q u_b - q d_a).2 = 0 := by dsimp only [normSq2] at hle; nlinarith
      have h0 : det2D (q d_b - q d_a) (q u_b - q d_a) = 0 := by
        dsimp only [det2D]; rw [he1, he2]; ring
      linarith
    let e_diag := q u_b - q d_a
    let E_diag : ℝ × ℝ → ℝ := fun x => det2D e_diag (x - q d_a)
    have hE_da : E_diag (q d_a) = 0 := by dsimp only [E_diag, det2D]; simp [sub_self]
    have hE_ub : E_diag (q u_b) = 0 := by dsimp only [E_diag, e_diag, det2D]; ring
    have hE_db : E_diag (q d_b) = - det2D (q d_b - q d_a) (q u_b - q d_a) := by
      dsimp only [E_diag, e_diag, det2D]; ring
    have hE_ua : E_diag (q u_a) = det2D (q u_b - q d_a) (q u_a - q d_a) := rfl
    let m_E : ℝ := min (det2D (q d_b - q d_a) (q u_b - q d_a))
                       (det2D (q u_b - q d_a) (q u_a - q d_a))
    have hm_E_pos : 0 < m_E := lt_min hD1 hD2
    have hOppTri : ∀ (u_p u_n : Fin N) (σ_E : ℝ),
        u_p ≠ u_n →
        u_p ≠ d_a → u_p ≠ u_b →
        W_pos ⊆ {d_a, u_b, u_p} →
        W_neg ⊆ {d_a, u_b, u_n} →
        m_E ≤ σ_E * E_diag (q u_p) →
        σ_E * E_diag (q u_n) ≤ -m_E →
        ∃ L₂ : ℝ × ℝ → ℝ,
          (∀ (x y : ℝ × ℝ) (α β : ℝ), α + β = 1 → L₂ (α • x + β • y) = α * L₂ x + β * L₂ y) ∧
          (∀ v ∈ W_pos ∩ W_neg, L₂ (q v) = 0) ∧
          (∀ v ∈ W_pos \ W_neg, 0 < L₂ (q v)) ∧
          (∀ v ∈ W_neg \ W_pos, L₂ (q v) < 0) := by
      intro u_p u_n σ_E hup_un hup_da hup_ub hSubP hSubN hEp hEn
      let g_diag : ℝ × ℝ → ℝ := fun x =>
        valOf d_a + (valOf u_b - valOf d_a) * (dot2 e_diag (x - q d_a) / normSq2 e_diag)
      have hg_da : g_diag (q d_a) = valOf d_a := by
        dsimp only [g_diag, dot2]; simp [sub_self]
      have hg_ub : g_diag (q u_b) = valOf u_b := by
        dsimp only [g_diag]
        have hdot : dot2 e_diag (q u_b - q d_a) = normSq2 e_diag := by
          dsimp only [dot2, normSq2, e_diag]; ring
        rw [hdot, div_self (ne_of_gt hNsq_diag)]
        ring
      let B_g : ℝ := 1 + |g_diag (q d_a)| + |g_diag (q u_b)| + |g_diag (q u_p)| + |g_diag (q u_n)|
      have hBg_pos : 0 < B_g := by dsimp only [B_g]; positivity
      let μ : ℝ := m_E / (2 * B_g)
      have hμ_pos : 0 < μ := div_pos hm_E_pos (by linarith)
      have hμ_bound : ∀ w : Fin N, |g_diag (q w)| ≤ B_g → |μ * g_diag (q w)| ≤ m_E / 2 := by
        intro w hw
        rw [abs_mul, abs_of_pos hμ_pos]
        dsimp only [μ]
        rw [div_mul_eq_mul_div, (div_le_iff₀ (by linarith : 0 < 2 * B_g))]
        nlinarith
      have hup_le_Bg : |g_diag (q u_p)| ≤ B_g := by
        have h1 := abs_nonneg (g_diag (q d_a))
        have h2 := abs_nonneg (g_diag (q u_b))
        have h3 := abs_nonneg (g_diag (q u_n))
        dsimp only [B_g]; linarith
      have hun_le_Bg : |g_diag (q u_n)| ≤ B_g := by
        have h1 := abs_nonneg (g_diag (q d_a))
        have h2 := abs_nonneg (g_diag (q u_b))
        have h3 := abs_nonneg (g_diag (q u_p))
        dsimp only [B_g]; linarith
      let L₂ : ℝ × ℝ → ℝ := fun x => σ_E * E_diag x + μ * g_diag x
      refine ⟨L₂, ?_, ?_, ?_, ?_⟩
      · intro x y α β hαβ
        have hα : α = 1 - β := by linarith
        subst hα
        dsimp only [L₂, E_diag, g_diag, det2D, dot2]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      · intro v hv
        have hvP := hSubP (Finset.mem_inter.mp hv).1
        have hvN := hSubN (Finset.mem_inter.mp hv).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvP hvN
        rcases hvP with hEq | hEq | hEq
        · rw [hEq] at hv ⊢
          dsimp only [L₂]; rw [hE_da, hg_da, (hValSpec d_a).1 hv]; ring
        · rw [hEq] at hv ⊢
          dsimp only [L₂]; rw [hE_ub, hg_ub, (hValSpec u_b).1 hv]; ring
        · exfalso
          rw [hEq] at hvN
          rcases hvN with h | h | h
          · exact hup_da h
          · exact hup_ub h
          · exact hup_un h
      · intro v hv
        have hvP := hSubP (Finset.mem_sdiff.mp hv).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvP
        rcases hvP with hEq | hEq | hEq
        · rw [hEq] at hv ⊢
          have hv0 : 0 < valOf d_a := (hValSpec d_a).2.1 hv
          dsimp only [L₂]; rw [hE_da, hg_da, mul_zero, zero_add]
          exact mul_pos hμ_pos hv0
        · rw [hEq] at hv ⊢
          have hv0 : 0 < valOf u_b := (hValSpec u_b).2.1 hv
          dsimp only [L₂]; rw [hE_ub, hg_ub, mul_zero, zero_add]
          exact mul_pos hμ_pos hv0
        · rw [hEq]
          have hb := (abs_le.mp (hμ_bound u_p hup_le_Bg)).1
          dsimp only [L₂]; linarith
      · intro v hv
        have hvN := hSubN (Finset.mem_sdiff.mp hv).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
        rcases hvN with hEq | hEq | hEq
        · rw [hEq] at hv ⊢
          have hv0 : valOf d_a < 0 := (hValSpec d_a).2.2 hv
          dsimp only [L₂]; rw [hE_da, hg_da, mul_zero, zero_add]
          exact mul_neg_of_pos_of_neg hμ_pos hv0
        · rw [hEq] at hv ⊢
          have hv0 : valOf u_b < 0 := (hValSpec u_b).2.2 hv
          dsimp only [L₂]; rw [hE_ub, hg_ub, mul_zero, zero_add]
          exact mul_neg_of_pos_of_neg hμ_pos hv0
        · rw [hEq]
          have hb := (abs_le.mp (hμ_bound u_n hun_le_Bg)).2
          dsimp only [L₂]; linarith
    have hdb_da : d_b ≠ d_a := by
      intro h; rw [h, sub_self] at hD1; dsimp only [det2D] at hD1; norm_num at hD1
    have hdb_ub : d_b ≠ u_b := by
      intro h; rw [h] at hD1; dsimp only [det2D] at hD1; linarith
    have hua_da : u_a ≠ d_a := by
      intro h; rw [h, sub_self] at hD2; dsimp only [det2D] at hD2; norm_num at hD2
    have hua_ub : u_a ≠ u_b := by
      intro h; rw [h] at hD2; dsimp only [det2D] at hD2; linarith
    have hPerm1 : ({d_a, d_b, u_b} : Finset (Fin N)) = {d_a, u_b, d_b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rcases hWp with h1 | h2 <;> rcases hWn with h3 | h4
    · exact hSameTri d_a d_b u_b hD1 h1 h3
    · refine hOppTri d_b u_a (-1) hdb_ne_ua hdb_da hdb_ub (hPerm1 ▸ h1) h4 ?_ ?_
      · rw [hE_db]
        have hm := min_le_left (det2D (q d_b - q d_a) (q u_b - q d_a)) (det2D (q u_b - q d_a) (q u_a - q d_a))
        dsimp only [m_E]; linarith
      · rw [hE_ua]
        have hm := min_le_right (det2D (q d_b - q d_a) (q u_b - q d_a)) (det2D (q u_b - q d_a) (q u_a - q d_a))
        dsimp only [m_E]; linarith
    · refine hOppTri u_a d_b 1 hdb_ne_ua.symm hua_da hua_ub h2 (hPerm1 ▸ h3) ?_ ?_
      · rw [hE_ua]
        have hm := min_le_right (det2D (q d_b - q d_a) (q u_b - q d_a)) (det2D (q u_b - q d_a) (q u_a - q d_a))
        dsimp only [m_E]; linarith
      · rw [hE_db]
        have hm := min_le_left (det2D (q d_b - q d_a) (q u_b - q d_a)) (det2D (q u_b - q d_a) (q u_a - q d_a))
        dsimp only [m_E]; linarith
    · exact hSameTri d_a u_b u_a hD2 h2 h4

  
  
  
  have hPillar3 : ∀ (c_lo c_hi : Fin n),
      c_lo ≠ a → c_lo ≠ b → c_hi ≠ a → c_hi ≠ b → c_lo ≠ c_hi →
      det2D (p2d b - p2d a) (p2d c_lo - p2d a) *
        det2D (p2d b - p2d a) (p2d c_hi - p2d a) < 0 →
      ∃ δ_opp : ℝ, 0 < δ_opp ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_opp,
        ∀ z_mid : Fin n → ℝ,
          (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
          (∀ i ∉ M_act, z_mid i = c_min) →
          let pos := bicEval c_min V_2d M_act slopes δ z_mid
          ∀ (q_lo q_hi : Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)),
            IsActiveEdgeLayerTet c_lo false q_lo →
            IsActiveEdgeLayerTet c_hi true q_hi →
            HasRelaxedTetSep pos q_lo q_hi := by
    intro c_lo c_hi hcl_a hcl_b hch_a hch_b hcl_ch hDetProd
    let L₁ : ℝ := absSum2 (p2d b - p2d a)
    let D_lo : ℝ := det2D (p2d b - p2d a) (p2d c_lo - p2d a)
    let D_hi : ℝ := det2D (p2d b - p2d a) (p2d c_hi - p2d a)
    have hDlo_ne : D_lo ≠ 0 := fun h0 => by dsimp only [D_lo] at h0; rw [h0, zero_mul] at hDetProd; exact lt_irrefl 0 hDetProd
    have hDhi_ne : D_hi ≠ 0 := fun h0 => by dsimp only [D_hi] at h0; rw [h0, mul_zero] at hDetProd; exact lt_irrefl 0 hDetProd
    let D_pair : ℝ := min |D_lo| |D_hi|
    have hDpair_pos : 0 < D_pair := lt_min (abs_pos.mpr hDlo_ne) (abs_pos.mpr hDhi_ne)
    let R_pair : ℝ := max (absSum2 (p2d c_lo - p2d a)) (max (absSum2 (p2d c_hi - p2d a)) L₁) + 1
    have hR_ge_clo : absSum2 (p2d c_lo - p2d a) + 1 ≤ R_pair := by
      dsimp only [R_pair]; linarith [le_max_left (absSum2 (p2d c_lo - p2d a)) (max (absSum2 (p2d c_hi - p2d a)) L₁)]
    have hR_ge_chi : absSum2 (p2d c_hi - p2d a) + 1 ≤ R_pair := by
      have h1 := le_max_right (absSum2 (p2d c_lo - p2d a)) (max (absSum2 (p2d c_hi - p2d a)) L₁)
      have h2 := le_max_left (absSum2 (p2d c_hi - p2d a)) L₁
      dsimp only [R_pair]; linarith
    have hL₁_le_R : L₁ ≤ R_pair := by
      have h1 := le_max_right (absSum2 (p2d c_lo - p2d a)) (max (absSum2 (p2d c_hi - p2d a)) L₁)
      have h2 := le_max_right (absSum2 (p2d c_hi - p2d a)) L₁
      dsimp only [R_pair]; linarith
    have hRpair_pos : 0 < R_pair := lt_of_lt_of_le hL₁_pos hL₁_le_R
    let S_pair : ℝ :=
      max (absSum2 (slopes a)) (max (absSum2 (slopes b)) (max (absSum2 (slopes c_lo)) (absSum2 (slopes c_hi)))) + 1
    have hSpair_pos : 0 < S_pair := by
      have h0 := hAbsSum2_nn (slopes a)
      have h1 := le_max_left (absSum2 (slopes a)) (max (absSum2 (slopes b)) (max (absSum2 (slopes c_lo)) (absSum2 (slopes c_hi))))
      dsimp only [S_pair]; linarith
    have hSlope_le : ∀ j : Fin n, (j = a ∨ j = b ∨ j = c_lo ∨ j = c_hi) → absSum2 (slopes j) ≤ S_pair := by
      intro j hj
      have h1 := le_max_left (absSum2 (slopes a)) (max (absSum2 (slopes b)) (max (absSum2 (slopes c_lo)) (absSum2 (slopes c_hi))))
      have h2 := le_max_right (absSum2 (slopes a)) (max (absSum2 (slopes b)) (max (absSum2 (slopes c_lo)) (absSum2 (slopes c_hi))))
      have h3 := le_max_left (absSum2 (slopes b)) (max (absSum2 (slopes c_lo)) (absSum2 (slopes c_hi)))
      have h4 := le_max_right (absSum2 (slopes b)) (max (absSum2 (slopes c_lo)) (absSum2 (slopes c_hi)))
      have h5 := le_max_left (absSum2 (slopes c_lo)) (absSum2 (slopes c_hi))
      have h6 := le_max_right (absSum2 (slopes c_lo)) (absSum2 (slopes c_hi))
      rcases hj with rfl | rfl | rfl | rfl <;> (dsimp only [S_pair]; linarith)
    let C₀ : ℝ := (2 / D_pair) * (4 + 8 * R_pair / L₁)
    have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    have hC₀_cancel : C₀ * (D_pair / 2) = 4 + 8 * R_pair / L₁ := by
      dsimp only [C₀]; field_simp [ne_of_gt hDpair_pos]
    let K_wall : ℝ := 24 * S_pair / L₁ + (9 / 2 : ℝ) * C₀ * L₁ * S_pair
    have hKwall_pos : 0 < K_wall := by dsimp only [K_wall]; positivity
    let δ_opp : ℝ :=
      min (L₁ / (4 * S_pair))
        (min (1 / (3 * S_pair))
          (min (D_pair / (10 * S_pair * R_pair)) (1 / (2 * K_wall))))
    have hδ_opp_pos : 0 < δ_opp := by
      dsimp only [δ_opp]
      exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    refine ⟨δ_opp, hδ_opp_pos, ?_⟩
    intro δ hδ z_mid hz_act hz_inact pos q_lo q_hi hTetLo hTetHi
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt1 : δ < L₁ / (4 * S_pair) := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_lt2 : δ < 1 / (3 * S_pair) :=
      lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_lt3 : δ < D_pair / (10 * S_pair * R_pair) :=
      lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hδ_lt4 : δ < 1 / (2 * K_wall) :=
      lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hBnd1 : 4 * δ * S_pair < L₁ := by
      have h := (lt_div_iff₀ (by positivity : 0 < 4 * S_pair)).mp hδ_lt1
      linarith
    have hBnd2 : 3 * δ * S_pair < 1 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 3 * S_pair)).mp hδ_lt2
      linarith
    have hBnd3 : 5 * δ * S_pair * R_pair < D_pair / 2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 10 * S_pair * R_pair)).mp hδ_lt3
      linarith
    have hBnd4 : K_wall * δ ^ 2 < δ / 2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * K_wall)).mp hδ_lt4
      have h1 : K_wall * δ < 1 / 2 := by linarith
      have hm := mul_lt_mul_of_pos_right h1 hδ_pos
      have hsq : K_wall * δ * δ = K_wall * δ ^ 2 := by ring
      linarith

    let effSlope : Fin n → ℝ × ℝ := fun j => if j ∈ M_act then slopes j else (0, 0)
    let effZ : Fin n → Fin 3 → ℝ := fun j ℓ =>
      if j ∈ M_act then
        if ℓ.val = 0 then c_min - 2 * δ
        else if ℓ.val = 1 then z_mid j
        else c_min + 2 * δ
      else c_min
    have hPosEq := hPosEval δ z_mid hz_inact
    have hEffSlope_le : ∀ j : Fin n, (j = a ∨ j = b ∨ j = c_lo ∨ j = c_hi) →
        absSum2 (effSlope j) ≤ S_pair := by
      intro j hj
      dsimp only [effSlope]
      by_cases hjm : j ∈ M_act
      · simp only [hjm, ↓reduceIte]; exact hSlope_le j hj
      · simp only [hjm, ↓reduceIte]; dsimp only [absSum2]; norm_num; linarith
    have hEffZ_le2 : ∀ (j : Fin n) (ℓ : Fin 3), |effZ j ℓ - c_min| ≤ 2 * δ := by
      intro j ℓ
      dsimp only [effZ]
      by_cases hj : j ∈ M_act
      · simp only [hj, ↓reduceIte]
        have hzm := hz_act j hj
        split_ifs
        · rw [show c_min - 2 * δ - c_min = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith)]
        · exact abs_le.mpr ⟨by linarith [hzm.1], by linarith [hzm.2]⟩
        · rw [show c_min + 2 * δ - c_min = 2 * δ by ring, abs_of_pos (by linarith)]
      · simp only [hj, ↓reduceIte, sub_self, abs_zero]; linarith
    have hEffZ_le1 : ∀ j : Fin n, |effZ j ⟨1, by decide⟩ - c_min| ≤ δ := by
      intro j
      dsimp only [effZ]
      by_cases hj : j ∈ M_act
      · simp only [hj, ↓reduceIte]
        norm_num
        have hzm := hz_act j hj
        exact abs_le.mpr ⟨by linarith [hzm.1], by linarith [hzm.2]⟩
      · simp only [hj, ↓reduceIte, sub_self, abs_zero]; linarith
    have hPosZ : ∀ (j : Fin n) (ℓ : Fin 3), (pos (bicIdx M_act j ℓ)) 2 = effZ j ℓ := by
      intro j ℓ
      dsimp only [pos]; rw [hPosEq j ℓ]; rfl
    have hProjDiff : ∀ (j : Fin n) (ℓ : Fin 3),
        projXY (pos (bicIdx M_act j ℓ)) - p2d j = (effZ j ℓ - c_min) • effSlope j := by
      intro j ℓ
      dsimp only [pos, projXY]; rw [hPosEq j ℓ]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, hMk0, hMk1] <;> ring

    let ℓ0 : Fin 3 := ⟨0, by decide⟩
    let ℓ1 : Fin 3 := ⟨1, by decide⟩
    let ℓ2 : Fin 3 := ⟨2, by decide⟩
    let va1 := bicIdx M_act a ℓ1
    let vb1 := bicIdx M_act b ℓ1
    let pa1 := pos va1
    let pb1 := pos vb1
    let emid : R3 := pb1 - pa1
    let emid2 : ℝ × ℝ := projXY emid

    have hemid_z : |emid 2| ≤ 2 * δ := by
      have h : emid 2 = (effZ b ℓ1 - c_min) - (effZ a ℓ1 - c_min) := by
        change pb1 2 - pa1 2 = _
        rw [hPosZ b ℓ1, hPosZ a ℓ1]; ring
      rw [h]
      exact le_trans (abs_sub _ _) (by linarith [hEffZ_le1 b, hEffZ_le1 a])
    have hemid2_err : absSum2 (emid2 - (p2d b - p2d a)) ≤ 2 * δ * S_pair := by
      have hEq : emid2 - (p2d b - p2d a) =
          (projXY pb1 - p2d b) - (projXY pa1 - p2d a) := by
        dsimp only [emid2, emid, projXY]
        ext <;> simp [PiLp.sub_apply] <;> ring
      rw [hEq]
      have hb_d : absSum2 (projXY pb1 - p2d b) ≤ δ * S_pair := by
        rw [hProjDiff b ℓ1, hAbsSum2_smul]
        exact mul_le_mul (hEffZ_le1 b) (hEffSlope_le b (Or.inr (Or.inl rfl))) (hAbsSum2_nn _) (by linarith)
      have ha_d : absSum2 (projXY pa1 - p2d a) ≤ δ * S_pair := by
        rw [hProjDiff a ℓ1, hAbsSum2_smul]
        exact mul_le_mul (hEffZ_le1 a) (hEffSlope_le a (Or.inl rfl)) (hAbsSum2_nn _) (by linarith)
      linarith [hAbsSum2_sub (projXY pb1 - p2d b) (projXY pa1 - p2d a)]
    have hemid2_lb : L₁ / 2 < absSum2 emid2 := by
      have hEq : p2d b - p2d a = emid2 - (emid2 - (p2d b - p2d a)) := by ext <;> simp
      have htri : L₁ ≤ absSum2 emid2 + absSum2 (emid2 - (p2d b - p2d a)) := by
        dsimp only [L₁]
        conv_lhs => rw [hEq]
        exact hAbsSum2_sub emid2 (emid2 - (p2d b - p2d a))
      linarith
    have hemid2_ub : absSum2 emid2 < (3 / 2 : ℝ) * L₁ := by
      have hEq : emid2 = (p2d b - p2d a) + (emid2 - (p2d b - p2d a)) := by ext <;> simp
      have htri : absSum2 emid2 ≤ L₁ + absSum2 (emid2 - (p2d b - p2d a)) := by
        conv_lhs => rw [hEq]
        exact hAbsSum2_add _ _
      linarith
    have hemid2_pos : 0 < absSum2 emid2 := by linarith
    have hNsq_emid_lb : (1 / 4 : ℝ) * L₁ * absSum2 emid2 ≤ normSq2 emid2 := by
      have h1 := hNormSq2_lb emid2
      have hm := mul_le_mul_of_nonneg_right (le_of_lt hemid2_lb) (le_of_lt hemid2_pos)
      have hsq : L₁ / 2 * absSum2 emid2 = (1 / 2 : ℝ) * L₁ * absSum2 emid2 := by ring
      have hsq2 : absSum2 emid2 * absSum2 emid2 = (absSum2 emid2) ^ 2 := (sq _).symm
      linarith
    have hL₁_pos' : 0 < L₁ := hL₁_pos
    have hNsq_emid_pos : 0 < normSq2 emid2 :=
      lt_of_lt_of_le (by positivity : 0 < (1 / 4 : ℝ) * L₁ * absSum2 emid2) hNsq_emid_lb
    have hL₁_ne : L₁ ≠ 0 := ne_of_gt hL₁_pos
    have hTilt_bound : ∀ w : ℝ × ℝ,
        |(emid 2 / normSq2 emid2) * dot2 emid2 w| ≤ (8 * δ / L₁) * absSum2 w := by
      intro w
      rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_of_pos hNsq_emid_pos,
          (div_le_iff₀ hNsq_emid_pos)]
      have hd := hDot2_abs emid2 w
      have hw_nn := hAbsSum2_nn w
      have h1 : |emid 2| * |dot2 emid2 w| ≤ 2 * δ * (absSum2 emid2 * absSum2 w) :=
        mul_le_mul hemid_z hd (abs_nonneg _) (by linarith)
      have h2 : 2 * δ * (absSum2 emid2 * absSum2 w) =
          (8 * δ / L₁ * absSum2 w) * ((1 / 4 : ℝ) * L₁ * absSum2 emid2) := by
        field_simp [hL₁_ne]; ring
      have h3 : (8 * δ / L₁ * absSum2 w) * ((1 / 4 : ℝ) * L₁ * absSum2 emid2) ≤
          (8 * δ / L₁ * absSum2 w) * normSq2 emid2 :=
        mul_le_mul_of_nonneg_left hNsq_emid_lb (by positivity)
      linarith

    let σ_lo : ℝ := if 0 < D_lo then 1 else -1
    have hσ_abs : |σ_lo| = 1 := by
      dsimp only [σ_lo]; split_ifs <;> simp
    have hσ_Dlo : D_pair ≤ σ_lo * D_lo := by
      have hm : D_pair ≤ |D_lo| := min_le_left |D_lo| |D_hi|
      dsimp only [σ_lo]
      split_ifs with hpos
      · rw [abs_of_pos hpos] at hm; linarith
      · have hneg : D_lo < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDlo_ne
        rw [abs_of_neg hneg] at hm; linarith
    have hσ_Dhi : σ_lo * D_hi ≤ -D_pair := by
      have hm : D_pair ≤ |D_hi| := min_le_right |D_lo| |D_hi|
      have hProd' : D_lo * D_hi < 0 := hDetProd
      dsimp only [σ_lo]
      split_ifs with hpos
      · rcases mul_neg_iff.mp hProd' with ⟨_, hneg⟩ | ⟨hneg1, _⟩
        · rw [abs_of_neg hneg] at hm; linarith
        · linarith
      · have hneg_lo : D_lo < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDlo_ne
        rcases mul_neg_iff.mp hProd' with ⟨hp1, _⟩ | ⟨_, hpos_hi⟩
        · linarith
        · rw [abs_of_pos hpos_hi] at hm; linarith

    let Φ_perp : R3 → ℝ := fun x => σ_lo * det2D emid2 (projXY x - projXY pa1)
    let Φ_z : R3 → ℝ := fun x =>
      (x 2 - pa1 2) - (emid 2 / normSq2 emid2) * dot2 emid2 (projXY x - projXY pa1)
    let Ψ₀ : R3 → ℝ := fun x => -Φ_z x + C₀ * δ * Φ_perp x

    have hΨ₀_aff : ∀ (x y : R3) (α β : ℝ), α + β = 1 → Ψ₀ (α • x + β • y) = α * Ψ₀ x + β * Ψ₀ y := by
      intro x y α β hαβ
      have hα : α = 1 - β := by linarith
      subst hα
      dsimp only [Ψ₀, Φ_z, Φ_perp, det2D, dot2, projXY]
      simp only [Prod.fst_sub, Prod.snd_sub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hΨ₀_diff : ∀ x y : R3,
        Ψ₀ x - Ψ₀ y = -(x 2 - y 2) +
          (emid 2 / normSq2 emid2) * dot2 emid2 (projXY x - projXY y) +
          C₀ * δ * σ_lo * det2D emid2 (projXY x - projXY y) := by
      intro x y
      dsimp only [Ψ₀, Φ_z, Φ_perp, det2D, dot2, projXY]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have hΨ₀_va1 : Ψ₀ pa1 = 0 := by
      dsimp only [Ψ₀, Φ_z, Φ_perp, det2D, dot2]
      simp [sub_self]
    have hΨ₀_vb1 : Ψ₀ pb1 = 0 := by
      have hw : projXY pb1 - projXY pa1 = emid2 := rfl
      have hdet : det2D emid2 emid2 = 0 := by dsimp only [det2D]; ring
      have hdot : dot2 emid2 emid2 = normSq2 emid2 := by dsimp only [dot2, normSq2]; ring
      have hz : pb1 2 - pa1 2 = emid 2 := rfl
      dsimp only [Ψ₀, Φ_z, Φ_perp]
      rw [hw, hdet, hdot, hz, div_mul_cancel₀ _ (ne_of_gt hNsq_emid_pos)]
      ring

    have hΨ₀_pillar : ∀ (c_k : Fin n) (ℓ : Fin 3),
        (c_k = c_lo ∨ c_k = c_hi) →
        |Φ_z (pos (bicIdx M_act c_k ℓ))| ≤ (3 + 8 * R_pair / L₁) * δ ∧
        |Φ_perp (pos (bicIdx M_act c_k ℓ)) - σ_lo * det2D (p2d b - p2d a) (p2d c_k - p2d a)| ≤
          D_pair / 2 := by
      intro c_k ℓ hck
      let v := bicIdx M_act c_k ℓ
      let w := projXY (pos v) - projXY pa1
      let η_w := (projXY (pos v) - p2d c_k) - (projXY pa1 - p2d a)
      have hw_eq : w = (p2d c_k - p2d a) + η_w := by
        dsimp only [w, η_w]; ext <;> simp <;> ring
      have hck_mem : c_k = a ∨ c_k = b ∨ c_k = c_lo ∨ c_k = c_hi := by
        rcases hck with rfl | rfl <;> tauto
      have hηw_le : absSum2 η_w ≤ 3 * δ * S_pair := by
        have h1 : absSum2 (projXY (pos v) - p2d c_k) ≤ 2 * δ * S_pair := by
          dsimp only [v]; rw [hProjDiff c_k ℓ, hAbsSum2_smul]
          exact mul_le_mul (hEffZ_le2 c_k ℓ) (hEffSlope_le c_k hck_mem) (hAbsSum2_nn _) (by linarith)
        have h2 : absSum2 (projXY pa1 - p2d a) ≤ δ * S_pair := by
          dsimp only [pa1, va1]; rw [hProjDiff a ℓ1, hAbsSum2_smul]
          exact mul_le_mul (hEffZ_le1 a) (hEffSlope_le a (Or.inl rfl)) (hAbsSum2_nn _) (by linarith)
        dsimp only [η_w]
        linarith [hAbsSum2_sub (projXY (pos v) - p2d c_k) (projXY pa1 - p2d a)]
      have hw_le : absSum2 w ≤ R_pair := by
        have htri : absSum2 w ≤ absSum2 (p2d c_k - p2d a) + absSum2 η_w := by
          rw [hw_eq]; exact hAbsSum2_add _ _
        rcases hck with rfl | rfl <;> linarith
      have hz_diff : |(pos v) 2 - pa1 2| ≤ 3 * δ := by
        have hEq : (pos v) 2 - pa1 2 = (effZ c_k ℓ - c_min) - (effZ a ℓ1 - c_min) := by
          dsimp only [v, pa1, va1]; rw [hPosZ c_k ℓ, hPosZ a ℓ1]; ring
        rw [hEq]
        linarith [abs_sub (effZ c_k ℓ - c_min) (effZ a ℓ1 - c_min), hEffZ_le2 c_k ℓ, hEffZ_le1 a]
      refine ⟨?_, ?_⟩
      · have htilt := le_trans (hTilt_bound w)
          (mul_le_mul_of_nonneg_left hw_le (by positivity : 0 ≤ 8 * δ / L₁))
        have htri : |Φ_z (pos v)| ≤ |(pos v) 2 - pa1 2| + |(emid 2 / normSq2 emid2) * dot2 emid2 w| :=
          abs_sub _ _
        have halg : 3 * δ + 8 * δ / L₁ * R_pair = (3 + 8 * R_pair / L₁) * δ := by ring
        linarith
      · let η_e := emid2 - (p2d b - p2d a)
        have he_eq : emid2 = (p2d b - p2d a) + η_e := by dsimp only [η_e]; ext <;> simp
        have hpert := hDet2D_pert (p2d b - p2d a) (p2d c_k - p2d a) η_e η_w
        rw [← he_eq, ← hw_eq] at hpert
        have hFactor : Φ_perp (pos v) - σ_lo * det2D (p2d b - p2d a) (p2d c_k - p2d a) =
            σ_lo * (det2D emid2 w - det2D (p2d b - p2d a) (p2d c_k - p2d a)) := by
          dsimp only [Φ_perp, w]; ring
        rw [hFactor, abs_mul, hσ_abs, one_mul]
        have h1 : absSum2 (p2d b - p2d a) * absSum2 η_w ≤ R_pair * (3 * δ * S_pair) :=
          mul_le_mul hL₁_le_R hηw_le (hAbsSum2_nn _) (le_of_lt hRpair_pos)
        have h2 : absSum2 η_e * absSum2 w ≤ (2 * δ * S_pair) * R_pair :=
          mul_le_mul hemid2_err hw_le (hAbsSum2_nn _) (by positivity)
        linarith

    have hΨ₀_clo : ∀ ℓ : Fin 3, δ / 2 ≤ Ψ₀ (pos (bicIdx M_act c_lo ℓ)) := by
      intro ℓ
      obtain ⟨h1, h2⟩ := hΨ₀_pillar c_lo ℓ (Or.inl rfl)
      have hperp : D_pair / 2 ≤ Φ_perp (pos (bicIdx M_act c_lo ℓ)) := by
        have hlo := (abs_le.mp h2).1
        dsimp only [D_lo] at hσ_Dlo
        linarith
      have hmul : (4 + 8 * R_pair / L₁) * δ ≤ C₀ * δ * Φ_perp (pos (bicIdx M_act c_lo ℓ)) := by
        have hm := mul_le_mul_of_nonneg_left hperp (by positivity : 0 ≤ C₀ * δ)
        have heq : C₀ * δ * (D_pair / 2) = (4 + 8 * R_pair / L₁) * δ := by
          linear_combination δ * hC₀_cancel
        linarith
      have hz_hi := (abs_le.mp h1).2
      dsimp only [Ψ₀]
      linarith

    have hΨ₀_chi : ∀ ℓ : Fin 3, Ψ₀ (pos (bicIdx M_act c_hi ℓ)) ≤ -(δ / 2) := by
      intro ℓ
      obtain ⟨h1, h2⟩ := hΨ₀_pillar c_hi ℓ (Or.inr rfl)
      have hperp : Φ_perp (pos (bicIdx M_act c_hi ℓ)) ≤ -(D_pair / 2) := by
        have hhi := (abs_le.mp h2).2
        dsimp only [D_hi] at hσ_Dhi
        linarith
      have hmul : C₀ * δ * Φ_perp (pos (bicIdx M_act c_hi ℓ)) ≤ -((4 + 8 * R_pair / L₁) * δ) := by
        have hm := mul_le_mul_of_nonneg_left hperp (by positivity : 0 ≤ C₀ * δ)
        have heq : C₀ * δ * (-(D_pair / 2)) = -((4 + 8 * R_pair / L₁) * δ) := by
          linear_combination -δ * hC₀_cancel
        linarith
      have hz_lo := (abs_le.mp h1).1
      dsimp only [Ψ₀]
      linarith

    have hΨ₀_wall0 : ∀ k : Fin n, (k = a ∨ k = b) → δ / 2 ≤ Ψ₀ (pos (bicIdx M_act k ℓ0)) := by
      intro k hk
      have hk_act : k ∈ M_act := by rcases hk with rfl | rfl <;> assumption
      have hk_mid0 : Ψ₀ (pos (bicIdx M_act k ℓ1)) = 0 := by
        rcases hk with rfl | rfl
        · exact hΨ₀_va1
        · exact hΨ₀_vb1
      let vk0 := bicIdx M_act k ℓ0
      let vk1 := bicIdx M_act k ℓ1
      let dw := projXY (pos vk0) - projXY (pos vk1)
      have hz_k : (pos vk0) 2 - (pos vk1) 2 = (c_min - 2 * δ) - z_mid k := by
        dsimp only [vk0, vk1]; rw [hPosZ k ℓ0, hPosZ k ℓ1]
        dsimp only [effZ, ℓ0, ℓ1]; simp only [hk_act, ↓reduceIte]; rfl
      have hzm := hz_act k hk_act
      have hz_neg : -((pos vk0) 2 - (pos vk1) 2) > δ := by rw [hz_k]; linarith [hzm.1]
      have hdw_eq : dw = ((c_min - 2 * δ) - z_mid k) • slopes k := by
        have hEq : dw = (projXY (pos vk0) - p2d k) - (projXY (pos vk1) - p2d k) := by
          dsimp only [dw]; ext <;> simp
        rw [hEq, hProjDiff k ℓ0, hProjDiff k ℓ1]
        dsimp only [effZ, effSlope, ℓ0, ℓ1]
        simp only [hk_act, ↓reduceIte]
        ext <;> simp <;> ring
      have hdw_le : absSum2 dw ≤ 3 * δ * S_pair := by
        rw [hdw_eq, hAbsSum2_smul]
        have h1 : |(c_min - 2 * δ) - z_mid k| ≤ 3 * δ :=
          abs_le.mpr ⟨by linarith [hzm.2], by linarith [hzm.1]⟩
        have h2 : absSum2 (slopes k) ≤ S_pair :=
          hSlope_le k (by rcases hk with h | h <;> simp [h])
        exact mul_le_mul h1 h2 (hAbsSum2_nn _) (by linarith)
      have herr1 : |(emid 2 / normSq2 emid2) * dot2 emid2 dw| ≤ (24 * S_pair / L₁) * δ ^ 2 := by
        have ht := le_trans (hTilt_bound dw)
          (mul_le_mul_of_nonneg_left hdw_le (by positivity : 0 ≤ 8 * δ / L₁))
        have heq : (8 * δ / L₁) * (3 * δ * S_pair) = (24 * S_pair / L₁) * δ ^ 2 := by ring
        linarith
      have herr2 : |C₀ * δ * σ_lo * det2D emid2 dw| ≤ ((9 / 2 : ℝ) * C₀ * L₁ * S_pair) * δ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (mul_pos hC₀_pos hδ_pos), hσ_abs, mul_one]
        have hd := le_trans (hDet2D_abs emid2 dw)
          (mul_le_mul (le_of_lt hemid2_ub) hdw_le (hAbsSum2_nn _) (by positivity))
        have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C₀ * δ)
        have heq : C₀ * δ * ((3 / 2 : ℝ) * L₁ * (3 * δ * S_pair)) =
            ((9 / 2 : ℝ) * C₀ * L₁ * S_pair) * δ ^ 2 := by ring
        linarith
      have hdiff := hΨ₀_diff (pos vk0) (pos vk1)
      rw [hk_mid0, sub_zero] at hdiff
      have hlo1 := (abs_le.mp herr1).1
      have hlo2 := (abs_le.mp herr2).1
      dsimp only [K_wall] at hBnd4
      linarith

    have hΨ₀_wall2 : ∀ k : Fin n, (k = a ∨ k = b) → Ψ₀ (pos (bicIdx M_act k ℓ2)) ≤ -(δ / 2) := by
      intro k hk
      have hk_act : k ∈ M_act := by rcases hk with rfl | rfl <;> assumption
      have hk_mid0 : Ψ₀ (pos (bicIdx M_act k ℓ1)) = 0 := by
        rcases hk with rfl | rfl
        · exact hΨ₀_va1
        · exact hΨ₀_vb1
      let vk2 := bicIdx M_act k ℓ2
      let vk1 := bicIdx M_act k ℓ1
      let dw := projXY (pos vk2) - projXY (pos vk1)
      have hz_k : (pos vk2) 2 - (pos vk1) 2 = (c_min + 2 * δ) - z_mid k := by
        dsimp only [vk2, vk1]; rw [hPosZ k ℓ2, hPosZ k ℓ1]
        dsimp only [effZ, ℓ2, ℓ1]; simp only [hk_act, ↓reduceIte]
        norm_num
      have hzm := hz_act k hk_act
      have hz_pos : -((pos vk2) 2 - (pos vk1) 2) < -δ := by rw [hz_k]; linarith [hzm.2]
      have hdw_eq : dw = ((c_min + 2 * δ) - z_mid k) • slopes k := by
        have hEq : dw = (projXY (pos vk2) - p2d k) - (projXY (pos vk1) - p2d k) := by
          dsimp only [dw]; ext <;> simp
        rw [hEq, hProjDiff k ℓ2, hProjDiff k ℓ1]
        dsimp only [effZ, effSlope, ℓ2, ℓ1]
        simp only [hk_act, ↓reduceIte]
        norm_num
        ext <;> simp <;> ring
      have hdw_le : absSum2 dw ≤ 3 * δ * S_pair := by
        rw [hdw_eq, hAbsSum2_smul]
        have h1 : |(c_min + 2 * δ) - z_mid k| ≤ 3 * δ :=
          abs_le.mpr ⟨by linarith [hzm.2], by linarith [hzm.1]⟩
        have h2 : absSum2 (slopes k) ≤ S_pair :=
          hSlope_le k (by rcases hk with h | h <;> simp [h])
        exact mul_le_mul h1 h2 (hAbsSum2_nn _) (by linarith)
      have herr1 : |(emid 2 / normSq2 emid2) * dot2 emid2 dw| ≤ (24 * S_pair / L₁) * δ ^ 2 := by
        have ht := le_trans (hTilt_bound dw)
          (mul_le_mul_of_nonneg_left hdw_le (by positivity : 0 ≤ 8 * δ / L₁))
        have heq : (8 * δ / L₁) * (3 * δ * S_pair) = (24 * S_pair / L₁) * δ ^ 2 := by ring
        linarith
      have herr2 : |C₀ * δ * σ_lo * det2D emid2 dw| ≤ ((9 / 2 : ℝ) * C₀ * L₁ * S_pair) * δ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (mul_pos hC₀_pos hδ_pos), hσ_abs, mul_one]
        have hd := le_trans (hDet2D_abs emid2 dw)
          (mul_le_mul (le_of_lt hemid2_ub) hdw_le (hAbsSum2_nn _) (by positivity))
        have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C₀ * δ)
        have heq : C₀ * δ * ((3 / 2 : ℝ) * L₁ * (3 * δ * S_pair)) =
            ((9 / 2 : ℝ) * C₀ * L₁ * S_pair) * δ ^ 2 := by ring
        linarith
      have hdiff := hΨ₀_diff (pos vk2) (pos vk1)
      rw [hk_mid0, sub_zero] at hdiff
      have hhi1 := (abs_le.mp herr1).2
      have hhi2 := (abs_le.mp herr2).2
      dsimp only [K_wall] at hBnd4
      linarith

    let U_lo := tetFinset q_lo
    let U_hi := tetFinset q_hi
    let S := U_lo ∩ U_hi
    have hUlo_cases : ∀ v ∈ U_lo, v = va1 ∨ v = vb1 ∨ δ / 2 ≤ Ψ₀ (pos v) := by
      intro v hv
      have hSub := hTetLo.1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hSub
      rcases hSub with hEq | hEq | hEq | hEq | hEq | hEq
      · right; right; rw [hEq]; exact hΨ₀_wall0 a (Or.inl rfl)
      · right; right; rw [hEq]; exact hΨ₀_wall0 b (Or.inr rfl)
      · right; left; exact hEq
      · left; exact hEq
      · right; right; rw [hEq]; exact hΨ₀_clo ℓ0
      · right; right; rw [hEq]; exact hΨ₀_clo ℓ1
    have hUhi_cases : ∀ w ∈ U_hi, w = va1 ∨ w = vb1 ∨ Ψ₀ (pos w) ≤ -(δ / 2) := by
      intro w hw
      have hSub := hTetHi.1 hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hSub
      rcases hSub with hEq | hEq | hEq | hEq | hEq | hEq
      · left; exact hEq
      · right; left; exact hEq
      · right; right; rw [hEq]; exact hΨ₀_wall2 b (Or.inr rfl)
      · right; right; rw [hEq]; exact hΨ₀_wall2 a (Or.inl rfl)
      · right; right; rw [hEq]; exact hΨ₀_chi ℓ1
      · right; right; rw [hEq]; exact hΨ₀_chi ℓ2
    have hUhi_nonpos : ∀ w ∈ U_hi, Ψ₀ (pos w) ≤ 0 := by
      intro w hw
      rcases hUhi_cases w hw with hEq | hEq | hle
      · rw [hEq, hΨ₀_va1]
      · rw [hEq, hΨ₀_vb1]
      · linarith
    have hS_sub : ∀ v ∈ S, v = va1 ∨ v = vb1 := by
      intro v hv
      have hv_lo := (Finset.mem_inter.mp hv).1
      have hv_hi := (Finset.mem_inter.mp hv).2
      rcases hUlo_cases v hv_lo with hEq | hEq | hge
      · exact Or.inl hEq
      · exact Or.inr hEq
      · exfalso; linarith [hUhi_nonpos v hv_hi]
    have hDiffNe : (U_lo \ U_hi).Nonempty := by
      rcases hTetLo.2.1 with hdc | huc
      · refine ⟨bicIdx M_act c_lo ℓ0, Finset.mem_sdiff.mpr ⟨hdc, fun hhi => ?_⟩⟩
        linarith [hΨ₀_clo ℓ0, hUhi_nonpos _ hhi]
      · refine ⟨bicIdx M_act c_lo ℓ1, Finset.mem_sdiff.mpr ⟨huc, fun hhi => ?_⟩⟩
        linarith [hΨ₀_clo ℓ1, hUhi_nonpos _ hhi]

    let νOf : Fin (3 * n) → ℝ := fun w =>
      if w ∈ S then 0 else if w ∈ U_lo then 1 else -1
    let ξ : R3 → ℝ := fun x =>
      νOf va1 + (νOf vb1 - νOf va1) * (dot2 emid2 (projXY x - projXY pa1) / normSq2 emid2)
    have hξ_va1 : ξ pa1 = νOf va1 := by
      dsimp only [ξ, dot2]; simp [sub_self]
    have hξ_vb1 : ξ pb1 = νOf vb1 := by
      dsimp only [ξ]
      have hdot : dot2 emid2 (projXY pb1 - projXY pa1) = normSq2 emid2 := by
        dsimp only [dot2, normSq2, emid2, emid, projXY]
        simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply]; ring
      rw [hdot, div_self (ne_of_gt hNsq_emid_pos)]; ring
    let B_ξ : ℝ := 1 + ∑ u ∈ U_lo ∪ U_hi, |ξ (pos u)|
    have hSum_nn : 0 ≤ ∑ u ∈ U_lo ∪ U_hi, |ξ (pos u)| :=
      Finset.sum_nonneg (fun u _ => abs_nonneg _)
    have hBξ_pos : 0 < B_ξ := by dsimp only [B_ξ]; linarith
    let κ : ℝ := δ / (4 * B_ξ)
    have hκ_pos : 0 < κ := div_pos hδ_pos (by linarith)
    have hκ_bound : ∀ u ∈ U_lo ∪ U_hi, |κ * ξ (pos u)| ≤ δ / 4 := by
      intro u hu
      have hle : |ξ (pos u)| ≤ B_ξ := by
        have hs := Finset.single_le_sum (fun x _ => abs_nonneg (ξ (pos x))) hu
        dsimp only [B_ξ]; linarith
      rw [abs_mul, abs_of_pos hκ_pos]
      dsimp only [κ]
      rw [div_mul_eq_mul_div, (div_le_iff₀ (by linarith : 0 < 4 * B_ξ))]
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)
      linarith
    let φ : R3 → ℝ := fun x => Ψ₀ x + κ * ξ x
    refine ⟨U_lo, U_hi, φ, Or.inl ⟨rfl, rfl⟩, ?_, hDiffNe, ?_, ?_, ?_⟩
    · intro x y α β hαβ
      rw [show φ (α • x + β • y) = Ψ₀ (α • x + β • y) + κ * ξ (α • x + β • y) from rfl,
          hΨ₀_aff x y α β hαβ]
      have hα : α = 1 - β := by linarith
      subst hα
      dsimp only [φ, ξ, dot2, projXY]
      simp only [Prod.fst_sub, Prod.snd_sub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro v hv
      have hvS : v ∈ S := hv
      rcases hS_sub v hvS with hEq | hEq
      · rw [hEq] at hvS ⊢
        change Ψ₀ pa1 + κ * ξ pa1 = 0
        rw [hΨ₀_va1, hξ_va1]
        dsimp only [νOf]; simp only [hvS, ↓reduceIte]; ring
      · rw [hEq] at hvS ⊢
        change Ψ₀ pb1 + κ * ξ pb1 = 0
        rw [hΨ₀_vb1, hξ_vb1]
        dsimp only [νOf]; simp only [hvS, ↓reduceIte]; ring
    · intro v hv
      have hv_lo : v ∈ U_lo := (Finset.mem_sdiff.mp hv).1
      have hv_nhi : v ∉ U_hi := (Finset.mem_sdiff.mp hv).2
      have hv_ns : v ∉ S := fun hs => hv_nhi (Finset.mem_inter.mp hs).2
      rcases hUlo_cases v hv_lo with hEq | hEq | hge
      · rw [hEq] at hv_lo hv_ns ⊢
        change 0 < Ψ₀ pa1 + κ * ξ pa1
        rw [hΨ₀_va1, hξ_va1]
        dsimp only [νOf]; simp only [hv_ns, hv_lo, ↓reduceIte]; linarith
      · rw [hEq] at hv_lo hv_ns ⊢
        change 0 < Ψ₀ pb1 + κ * ξ pb1
        rw [hΨ₀_vb1, hξ_vb1]
        dsimp only [νOf]; simp only [hv_ns, hv_lo, ↓reduceIte]; linarith
      · have hb := (abs_le.mp (hκ_bound v (Finset.mem_union_left _ hv_lo))).1
        dsimp only [φ]; linarith
    · intro v hv
      by_cases hvs : v ∈ S
      · rcases hS_sub v hvs with hEq | hEq
        · rw [hEq] at hvs ⊢
          change Ψ₀ pa1 + κ * ξ pa1 ≤ 0
          rw [hΨ₀_va1, hξ_va1]
          dsimp only [νOf]; simp only [hvs, ↓reduceIte]; linarith
        · rw [hEq] at hvs ⊢
          change Ψ₀ pb1 + κ * ξ pb1 ≤ 0
          rw [hΨ₀_vb1, hξ_vb1]
          dsimp only [νOf]; simp only [hvs, ↓reduceIte]; linarith
      · have hv_nlo : v ∉ U_lo := fun hlo => hvs (Finset.mem_inter.mpr ⟨hlo, hv⟩)
        rcases hUhi_cases v hv with hEq | hEq | hle
        · rw [hEq] at hvs hv_nlo ⊢
          change Ψ₀ pa1 + κ * ξ pa1 ≤ 0
          rw [hΨ₀_va1, hξ_va1]
          dsimp only [νOf]; simp only [hvs, hv_nlo, ↓reduceIte]; linarith
        · rw [hEq] at hvs hv_nlo ⊢
          change Ψ₀ pb1 + κ * ξ pb1 ≤ 0
          rw [hΨ₀_vb1, hξ_vb1]
          dsimp only [νOf]; simp only [hvs, hv_nlo, ↓reduceIte]; linarith
        · have hb := (abs_le.mp (hκ_bound v (Finset.mem_union_right _ hv))).2
          dsimp only [φ]; linarith

  
  
  
  have hPillar4 : ∃ δ_same : ℝ, 0 < δ_same ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_same,
      ∀ z_mid : Fin n → ℝ,
        (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
        (∀ i ∉ M_act, z_mid i = c_min) →
        let pos := bicEval c_min V_2d M_act slopes δ z_mid
        ∀ (isHi : Bool),
          let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
          let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
          let d_a := bicIdx M_act a ℓ_lo
          let d_b := bicIdx M_act b ℓ_lo
          let u_b := bicIdx M_act b ℓ_hi
          let u_a := bicIdx M_act a ℓ_hi
          let W_set : Finset (Fin (3 * n)) := {d_a, d_b, u_b, u_a}
          (∃ projWall : R3 → ℝ × ℝ,
            (∀ (x y : R3) (α β : ℝ), α + β = 1 → projWall (α • x + β • y) = α • projWall x + β • projWall y) ∧
            0 < det2D (projWall (pos d_b) - projWall (pos d_a)) (projWall (pos u_b) - projWall (pos d_a)) ∧
            0 < det2D (projWall (pos u_b) - projWall (pos d_a)) (projWall (pos u_a) - projWall (pos d_a))) ∧
          (∀ (q₁ q₂ : Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)),
            IsActiveEdgeLayerTet c₁ isHi q₁ →
            IsActiveEdgeLayerTet c₂ isHi q₂ →
            ∃ (U_pos U_neg : Finset (Fin (3 * n))) (φ_base : R3 → ℝ) (m_gap : ℝ),
              ((U_pos = tetFinset q₁ ∧ U_neg = tetFinset q₂) ∨
               (U_pos = tetFinset q₂ ∧ U_neg = tetFinset q₁)) ∧
              0 < m_gap ∧
              (∀ (x y : R3) (α β : ℝ), α + β = 1 → φ_base (α • x + β • y) = α * φ_base x + β * φ_base y) ∧
              (U_pos \ U_neg).Nonempty ∧
              U_pos ∩ U_neg = (U_pos ∩ W_set) ∩ (U_neg ∩ W_set) ∧
              (U_pos ∩ W_set ⊆ {d_a, d_b, u_b} ∨ U_pos ∩ W_set ⊆ {d_a, u_b, u_a}) ∧
              (U_neg ∩ W_set ⊆ {d_a, d_b, u_b} ∨ U_neg ∩ W_set ⊆ {d_a, u_b, u_a}) ∧
              (∀ v ∈ U_pos ∩ W_set, φ_base (pos v) = 0) ∧
              (∀ v ∈ U_pos \ (U_pos ∩ W_set), m_gap ≤ φ_base (pos v)) ∧
              (∀ v ∈ U_neg ∩ W_set, φ_base (pos v) ≤ 0) ∧
              (∀ v ∈ U_neg \ (U_neg ∩ W_set), φ_base (pos v) ≤ -m_gap)) := by
    let v_ab : ℝ × ℝ := p2d b - p2d a
    let L₁ : ℝ := absSum2 v_ab
    let D₂₁ : ℝ := det2D v_ab (p2d c₁ - p2d a)
    let D₂₂ : ℝ := det2D v_ab (p2d c₂ - p2d a)
    have hD21_ne : D₂₁ ≠ 0 := fun h0 => by dsimp only [D₂₁, v_ab, p2d] at h0; rw [h0, zero_mul] at hDetNeg; exact lt_irrefl 0 hDetNeg
    have hD22_ne : D₂₂ ≠ 0 := fun h0 => by dsimp only [D₂₂, v_ab, p2d] at h0; rw [h0, mul_zero] at hDetNeg; exact lt_irrefl 0 hDetNeg
    let D_pair : ℝ := min |D₂₁| |D₂₂|
    have hDpair_pos : 0 < D_pair := lt_min (abs_pos.mpr hD21_ne) (abs_pos.mpr hD22_ne)
    let R_pair : ℝ := max (absSum2 (p2d c₁ - p2d a)) (max (absSum2 (p2d c₂ - p2d a)) L₁) + 1
    have hR_ge_c1 : absSum2 (p2d c₁ - p2d a) + 1 ≤ R_pair := by
      dsimp only [R_pair]; linarith [le_max_left (absSum2 (p2d c₁ - p2d a)) (max (absSum2 (p2d c₂ - p2d a)) L₁)]
    have hR_ge_c2 : absSum2 (p2d c₂ - p2d a) + 1 ≤ R_pair := by
      have h1 := le_max_right (absSum2 (p2d c₁ - p2d a)) (max (absSum2 (p2d c₂ - p2d a)) L₁)
      have h2 := le_max_left (absSum2 (p2d c₂ - p2d a)) L₁
      dsimp only [R_pair]; linarith
    have hL₁_le_R : L₁ ≤ R_pair := by
      have h1 := le_max_right (absSum2 (p2d c₁ - p2d a)) (max (absSum2 (p2d c₂ - p2d a)) L₁)
      have h2 := le_max_right (absSum2 (p2d c₂ - p2d a)) L₁
      dsimp only [R_pair]; linarith
    have hRpair_pos : 0 < R_pair := lt_of_lt_of_le hL₁_pos hL₁_le_R
    let S_pair : ℝ :=
      max (absSum2 (slopes a)) (max (absSum2 (slopes b)) (max (absSum2 (slopes c₁)) (absSum2 (slopes c₂)))) + 1
    have hSpair_pos : 0 < S_pair := by
      have h0 := hAbsSum2_nn (slopes a)
      have h1 := le_max_left (absSum2 (slopes a)) (max (absSum2 (slopes b)) (max (absSum2 (slopes c₁)) (absSum2 (slopes c₂))))
      dsimp only [S_pair]; linarith
    have hSlope_le : ∀ j : Fin n, (j = a ∨ j = b ∨ j = c₁ ∨ j = c₂) → absSum2 (slopes j) ≤ S_pair := by
      intro j hj
      have h1 := le_max_left (absSum2 (slopes a)) (max (absSum2 (slopes b)) (max (absSum2 (slopes c₁)) (absSum2 (slopes c₂))))
      have h2 := le_max_right (absSum2 (slopes a)) (max (absSum2 (slopes b)) (max (absSum2 (slopes c₁)) (absSum2 (slopes c₂))))
      have h3 := le_max_left (absSum2 (slopes b)) (max (absSum2 (slopes c₁)) (absSum2 (slopes c₂)))
      have h4 := le_max_right (absSum2 (slopes b)) (max (absSum2 (slopes c₁)) (absSum2 (slopes c₂)))
      have h5 := le_max_left (absSum2 (slopes c₁)) (absSum2 (slopes c₂))
      have h6 := le_max_right (absSum2 (slopes c₁)) (absSum2 (slopes c₂))
      rcases hj with rfl | rfl | rfl | rfl <;> (dsimp only [S_pair]; linarith)
    let δ_same : ℝ :=
      min (1 / (8 * S_pair))
        (min (D_pair / (32 * S_pair * R_pair)) (L₁ / (96 * S_pair)))
    have hδ_same_pos : 0 < δ_same := by
      dsimp only [δ_same, L₁, v_ab]
      exact lt_min (by positivity) (lt_min (by positivity) (div_pos hL₁_pos (by positivity)))
    refine ⟨δ_same, hδ_same_pos, ?_⟩
    intro δ hδ z_mid hz_act hz_inact pos isHi ℓ_lo ℓ_hi d_a d_b u_b u_a W_set
    have hδ_pos : 0 < δ := hδ.1
    have hδ_s1 : δ < 1 / (8 * S_pair) := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_s2 : δ < D_pair / (32 * S_pair * R_pair) :=
      lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_s3 : δ < L₁ / (96 * S_pair) :=
      lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hSBnd1 : 8 * δ * S_pair < 1 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 8 * S_pair)).mp hδ_s1
      linarith
    have hSBnd2 : 16 * δ * S_pair * R_pair < D_pair / 2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 32 * S_pair * R_pair)).mp hδ_s2
      linarith
    have hSBnd3 : 96 * δ * S_pair < L₁ := by
      have h := (lt_div_iff₀ (by positivity : 0 < 96 * S_pair)).mp hδ_s3
      linarith

    let effSlope : Fin n → ℝ × ℝ := fun j => if j ∈ M_act then slopes j else (0, 0)
    let effZ : Fin n → Fin 3 → ℝ := fun j ℓ =>
      if j ∈ M_act then
        if ℓ.val = 0 then c_min - 2 * δ
        else if ℓ.val = 1 then z_mid j
        else c_min + 2 * δ
      else c_min
    have hPosEq := hPosEval δ z_mid hz_inact
    have hEffSlope_le : ∀ j : Fin n, (j = a ∨ j = b ∨ j = c₁ ∨ j = c₂) →
        absSum2 (effSlope j) ≤ S_pair := by
      intro j hj
      dsimp only [effSlope]
      by_cases hjm : j ∈ M_act
      · simp only [hjm, ↓reduceIte]; exact hSlope_le j hj
      · simp only [hjm, ↓reduceIte]; dsimp only [absSum2]; norm_num; linarith
    have hEffZ_le2 : ∀ (j : Fin n) (ℓ : Fin 3), |effZ j ℓ - c_min| ≤ 2 * δ := by
      intro j ℓ
      dsimp only [effZ]
      by_cases hj : j ∈ M_act
      · simp only [hj, ↓reduceIte]
        have hzm := hz_act j hj
        split_ifs
        · rw [show c_min - 2 * δ - c_min = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith)]
        · exact abs_le.mpr ⟨by linarith [hzm.1], by linarith [hzm.2]⟩
        · rw [show c_min + 2 * δ - c_min = 2 * δ by ring, abs_of_pos (by linarith)]
      · simp only [hj, ↓reduceIte, sub_self, abs_zero]; linarith
    have hPosZ : ∀ (j : Fin n) (ℓ : Fin 3), (pos (bicIdx M_act j ℓ)) 2 = effZ j ℓ := by
      intro j ℓ; dsimp only [pos]; rw [hPosEq j ℓ]; rfl
    have hProjDiff : ∀ (j : Fin n) (ℓ : Fin 3),
        projXY (pos (bicIdx M_act j ℓ)) - p2d j = (effZ j ℓ - c_min) • effSlope j := by
      intro j ℓ
      dsimp only [pos, projXY]; rw [hPosEq j ℓ]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, hMk0, hMk1] <;> ring

    have hStepAct : ∀ j : Fin n, j ∈ M_act →
        let dz := effZ j ℓ_hi - effZ j ℓ_lo
        δ < dz ∧ dz < 3 * δ ∧
        pos (bicIdx M_act j ℓ_hi) - pos (bicIdx M_act j ℓ_lo) =
          dz • BraidClosure.mkR3 (slopes j).1 (slopes j).2 1 := by
      intro j hj dz
      have hzm := hz_act j hj
      have hdz_bounds : δ < dz ∧ dz < 3 * δ := by
        dsimp only [dz, effZ, ℓ_lo, ℓ_hi]
        cases isHi
        · simp only [Bool.false_eq_true, ↓reduceIte, hj]
          norm_num
          exact ⟨by linarith [hzm.1], by linarith [hzm.2]⟩
        · simp only [↓reduceIte, hj]
          norm_num
          exact ⟨by linarith [hzm.2], by linarith [hzm.1]⟩
      refine ⟨hdz_bounds.1, hdz_bounds.2, ?_⟩
      have hSlopeJ : effSlope j = slopes j := by
        dsimp only [effSlope]; simp only [hj, ↓reduceIte]
      dsimp only [pos]
      rw [hPosEq j ℓ_hi, hPosEq j ℓ_lo]
      change BraidClosure.mkR3 ((p2d j).1 + (effZ j ℓ_hi - c_min) * (effSlope j).1)
               ((p2d j).2 + (effZ j ℓ_hi - c_min) * (effSlope j).2) (effZ j ℓ_hi) -
             BraidClosure.mkR3 ((p2d j).1 + (effZ j ℓ_lo - c_min) * (effSlope j).1)
               ((p2d j).2 + (effZ j ℓ_lo - c_min) * (effSlope j).2) (effZ j ℓ_lo) =
             dz • BraidClosure.mkR3 (slopes j).1 (slopes j).2 1
      rw [hSlopeJ]
      ext k
      fin_cases k <;>
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3] <;>
        norm_num <;>
        dsimp only [dz] <;>
        ring

    let p_da := pos d_a
    let p_db := pos d_b
    let p_ub := pos u_b
    let p_ua := pos u_a
    have hNsq_ab_lb : (1 / 2 : ℝ) * L₁ ^ 2 ≤ normSq2 v_ab := hNormSq2_lb v_ab
    have hL₁_pos' : 0 < L₁ := hL₁_pos
    have hNsq_ab_pos : 0 < normSq2 v_ab :=
      lt_of_lt_of_le (by positivity : 0 < (1 / 2 : ℝ) * L₁ ^ 2) hNsq_ab_lb

    
    let projWall : R3 → ℝ × ℝ := fun x =>
      (dot2 v_ab (projXY x - projXY p_da) / normSq2 v_ab, (x 2 - p_da 2) / (2 * δ))
    have hProjW_aff : ∀ (x y : R3) (α β : ℝ), α + β = 1 →
        projWall (α • x + β • y) = α • projWall x + β • projWall y := by
      intro x y α β hαβ
      have hα : α = 1 - β := by linarith
      subst hα
      dsimp only [projWall, dot2, projXY]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hProjW_da : projWall p_da = (0, 0) := by
      dsimp only [projWall, dot2]; simp [sub_self]
    have hProjW_sub_da : ∀ u : ℝ × ℝ, u - projWall p_da = u := by
      intro u; rw [hProjW_da]; ext <;> simp

    have hDotDiv_near1 : ∀ w : ℝ × ℝ, absSum2 (w - v_ab) ≤ 4 * δ * S_pair →
        (11 / 12 : ℝ) < dot2 v_ab w / normSq2 v_ab := by
      intro w hw
      have hEq : dot2 v_ab w / normSq2 v_ab - 1 = dot2 v_ab (w - v_ab) / normSq2 v_ab := by
        have hdot : dot2 v_ab v_ab = normSq2 v_ab := by dsimp only [dot2, normSq2]; ring
        rw [div_sub_one (ne_of_gt hNsq_ab_pos), ← hdot]
        congr 1; dsimp only [dot2]; change v_ab.1 * w.1 + v_ab.2 * w.2 - (v_ab.1 * v_ab.1 + v_ab.2 * v_ab.2) =
          v_ab.1 * (w.1 - v_ab.1) + v_ab.2 * (w.2 - v_ab.2); ring
      have hAbs : |dot2 v_ab (w - v_ab) / normSq2 v_ab| < 1 / 12 := by
        rw [abs_div, abs_of_pos hNsq_ab_pos, (div_lt_iff₀ hNsq_ab_pos)]
        have hd : |dot2 v_ab (w - v_ab)| ≤ L₁ * (4 * δ * S_pair) :=
          le_trans (hDot2_abs v_ab (w - v_ab))
            (mul_le_mul_of_nonneg_left hw (le_of_lt hL₁_pos'))
        have hlt1 : L₁ * (96 * δ * S_pair) < L₁ * L₁ :=
          mul_lt_mul_of_pos_left hSBnd3 hL₁_pos'
        have hsq : L₁ * L₁ = L₁ ^ 2 := (sq L₁).symm
        linarith
      have hlo := (abs_lt.mp hAbs).1
      linarith
    have hDotDiv_small : ∀ w : ℝ × ℝ, absSum2 w ≤ 3 * δ * S_pair →
        |dot2 v_ab w / normSq2 v_ab| < 1 / 16 := by
      intro w hw
      rw [abs_div, abs_of_pos hNsq_ab_pos, (div_lt_iff₀ hNsq_ab_pos)]
      have hd : |dot2 v_ab w| ≤ L₁ * (3 * δ * S_pair) :=
        le_trans (hDot2_abs v_ab w)
          (mul_le_mul_of_nonneg_left hw (le_of_lt hL₁_pos'))
      have hlt1 : L₁ * (96 * δ * S_pair) < L₁ * L₁ :=
        mul_lt_mul_of_pos_left hSBnd3 hL₁_pos'
      have hsq : L₁ * L₁ = L₁ ^ 2 := (sq L₁).symm
      linarith

    have hq_db_x : (11 / 12 : ℝ) < (projWall p_db).1 := by
      apply hDotDiv_near1
      have hEq : (projXY p_db - projXY p_da) - v_ab =
          (projXY p_db - p2d b) - (projXY p_da - p2d a) := by
        dsimp only [v_ab]; ext <;> simp <;> ring
      rw [hEq]
      have h1 : absSum2 (projXY p_db - p2d b) ≤ 2 * δ * S_pair := by
        dsimp only [p_db, d_b]; rw [hProjDiff b ℓ_lo, hAbsSum2_smul]
        exact mul_le_mul (hEffZ_le2 b ℓ_lo) (hEffSlope_le b (Or.inr (Or.inl rfl))) (hAbsSum2_nn _) (by linarith)
      have h2 : absSum2 (projXY p_da - p2d a) ≤ 2 * δ * S_pair := by
        dsimp only [p_da, d_a]; rw [hProjDiff a ℓ_lo, hAbsSum2_smul]
        exact mul_le_mul (hEffZ_le2 a ℓ_lo) (hEffSlope_le a (Or.inl rfl)) (hAbsSum2_nn _) (by linarith)
      linarith [hAbsSum2_sub (projXY p_db - p2d b) (projXY p_da - p2d a)]
    have hq_db_y : |(projWall p_db).2| ≤ 1 := by
      dsimp only [projWall]
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * δ), (div_le_iff₀ (by linarith : 0 < 2 * δ))]
      have hz_diff : |p_db 2 - p_da 2| ≤ 2 * δ := by
        dsimp only [p_db, p_da, d_b, d_a]
        rw [hPosZ b ℓ_lo, hPosZ a ℓ_lo]
        dsimp only [effZ, ℓ_lo]
        cases isHi
        · simp only [Bool.false_eq_true, ↓reduceIte, hb_act, ha_act, sub_self, abs_zero]; linarith
        · simp only [↓reduceIte, hb_act, ha_act]
          norm_num
          have hza := hz_act a ha_act
          have hzb := hz_act b hb_act
          exact abs_le.mpr ⟨by linarith [hza.2, hzb.1], by linarith [hza.1, hzb.2]⟩
      linarith
    obtain ⟨hdzb_lo, hdzb_hi, hStep_b⟩ := hStepAct b hb_act
    obtain ⟨hdza_lo, hdza_hi, hStep_a⟩ := hStepAct a ha_act
    have hq_ub_db_y : (1 / 2 : ℝ) < (projWall p_ub - projWall p_db).2 := by
      change (1 / 2 : ℝ) < (p_ub 2 - p_da 2) / (2 * δ) - (p_db 2 - p_da 2) / (2 * δ)
      have hEq : (p_ub 2 - p_da 2) / (2 * δ) - (p_db 2 - p_da 2) / (2 * δ) =
          (effZ b ℓ_hi - effZ b ℓ_lo) / (2 * δ) := by
        dsimp only [p_ub, p_db, u_b, d_b]
        rw [hPosZ b ℓ_hi, hPosZ b ℓ_lo]; ring
      rw [hEq, (lt_div_iff₀ (by linarith : 0 < 2 * δ))]
      linarith
    have hq_ub_db_x : |(projWall p_ub - projWall p_db).1| < 1 / 16 := by
      have hEq : (projWall p_ub - projWall p_db).1 =
          dot2 v_ab (projXY p_ub - projXY p_db) / normSq2 v_ab := by
        change dot2 v_ab (projXY p_ub - projXY p_da) / normSq2 v_ab -
          dot2 v_ab (projXY p_db - projXY p_da) / normSq2 v_ab = _
        dsimp only [dot2, projXY]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      rw [hEq]
      apply hDotDiv_small
      have hproj_b : projXY p_ub - projXY p_db = (effZ b ℓ_hi - effZ b ℓ_lo) • slopes b := by
        have hp : p_ub - p_db = (effZ b ℓ_hi - effZ b ℓ_lo) • BraidClosure.mkR3 (slopes b).1 (slopes b).2 1 := hStep_b
        have h0 := congrArg (fun v : R3 => v 0) hp
        have h1 := congrArg (fun v : R3 => v 1) hp
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1] at h0 h1
        ext
        · exact h0
        · exact h1
      rw [hproj_b, hAbsSum2_smul, abs_of_pos (lt_trans hδ_pos hdzb_lo)]
      exact mul_le_mul (le_of_lt hdzb_hi) (hSlope_le b (Or.inr (Or.inl rfl))) (hAbsSum2_nn _) (by linarith)

    have hDetQuad1 : 0 < det2D (projWall p_db - projWall p_da) (projWall p_ub - projWall p_da) := by
      rw [hProjW_sub_da, hProjW_sub_da]
      have hCol : det2D (projWall p_db) (projWall p_ub) =
          (projWall p_db).1 * (projWall p_ub - projWall p_db).2 -
          (projWall p_db).2 * (projWall p_ub - projWall p_db).1 := by
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      rw [hCol]
      have hprod1 : (11 / 24 : ℝ) < (projWall p_db).1 * (projWall p_ub - projWall p_db).2 := by
        calc (11 / 24 : ℝ) = (11 / 12) * (1 / 2) := by norm_num
          _ < (projWall p_db).1 * (projWall p_ub - projWall p_db).2 :=
              mul_lt_mul'' hq_db_x hq_ub_db_y (by norm_num) (by norm_num)
      have hprod2 : |(projWall p_db).2 * (projWall p_ub - projWall p_db).1| ≤ 1 / 16 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul hq_db_y (le_of_lt hq_ub_db_x) (abs_nonneg _) zero_le_one) (by norm_num)
      linarith [(abs_le.mp hprod2).2]

    have hq_ub_x : (11 / 12 : ℝ) < (projWall p_ub).1 := by
      apply hDotDiv_near1
      have hEq : (projXY p_ub - projXY p_da) - v_ab =
          (projXY p_ub - p2d b) - (projXY p_da - p2d a) := by
        dsimp only [v_ab]; ext <;> simp <;> ring
      rw [hEq]
      have h1 : absSum2 (projXY p_ub - p2d b) ≤ 2 * δ * S_pair := by
        dsimp only [p_ub, u_b]; rw [hProjDiff b ℓ_hi, hAbsSum2_smul]
        exact mul_le_mul (hEffZ_le2 b ℓ_hi) (hEffSlope_le b (Or.inr (Or.inl rfl))) (hAbsSum2_nn _) (by linarith)
      have h2 : absSum2 (projXY p_da - p2d a) ≤ 2 * δ * S_pair := by
        dsimp only [p_da, d_a]; rw [hProjDiff a ℓ_lo, hAbsSum2_smul]
        exact mul_le_mul (hEffZ_le2 a ℓ_lo) (hEffSlope_le a (Or.inl rfl)) (hAbsSum2_nn _) (by linarith)
      linarith [hAbsSum2_sub (projXY p_ub - p2d b) (projXY p_da - p2d a)]
    have hq_ub_y : |(projWall p_ub).2| ≤ 3 / 2 := by
      dsimp only [projWall]
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * δ), (div_le_iff₀ (by linarith : 0 < 2 * δ))]
      have hz_diff : |p_ub 2 - p_da 2| ≤ 3 * δ := by
        dsimp only [p_ub, p_da, u_b, d_a]
        rw [hPosZ b ℓ_hi, hPosZ a ℓ_lo]
        dsimp only [effZ, ℓ_hi, ℓ_lo]
        cases isHi
        · simp only [Bool.false_eq_true, ↓reduceIte, hb_act, ha_act]
          norm_num
          have hzb := hz_act b hb_act
          exact abs_le.mpr ⟨by linarith [hzb.1], by linarith [hzb.2]⟩
        · simp only [↓reduceIte, hb_act, ha_act]
          norm_num
          have hza := hz_act a ha_act
          exact abs_le.mpr ⟨by linarith [hza.2], by linarith [hza.1]⟩
      linarith
    have hq_ua_y : (1 / 2 : ℝ) < (projWall p_ua).2 := by
      dsimp only [projWall, p_ua, p_da, u_a, d_a]
      rw [hPosZ a ℓ_hi, hPosZ a ℓ_lo, (lt_div_iff₀ (by linarith : 0 < 2 * δ))]
      linarith
    have hq_ua_x : |(projWall p_ua).1| < 1 / 16 := by
      dsimp only [projWall]
      apply hDotDiv_small
      have hproj_a : projXY p_ua - projXY p_da = (effZ a ℓ_hi - effZ a ℓ_lo) • slopes a := by
        have hp : p_ua - p_da = (effZ a ℓ_hi - effZ a ℓ_lo) • BraidClosure.mkR3 (slopes a).1 (slopes a).2 1 := hStep_a
        have h0 := congrArg (fun v : R3 => v 0) hp
        have h1 := congrArg (fun v : R3 => v 1) hp
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1] at h0 h1
        ext
        · exact h0
        · exact h1
      rw [hproj_a, hAbsSum2_smul, abs_of_pos (lt_trans hδ_pos hdza_lo)]
      exact mul_le_mul (le_of_lt hdza_hi) (hSlope_le a (Or.inl rfl)) (hAbsSum2_nn _) (by linarith)

    have hDetQuad2 : 0 < det2D (projWall p_ub - projWall p_da) (projWall p_ua - projWall p_da) := by
      rw [hProjW_sub_da, hProjW_sub_da]
      dsimp only [det2D]
      have hprod1 : (11 / 24 : ℝ) < (projWall p_ub).1 * (projWall p_ua).2 := by
        calc (11 / 24 : ℝ) = (11 / 12) * (1 / 2) := by norm_num
          _ < (projWall p_ub).1 * (projWall p_ua).2 :=
              mul_lt_mul'' hq_ub_x hq_ua_y (by norm_num) (by norm_num)
      have hprod2 : |(projWall p_ub).2 * (projWall p_ua).1| ≤ 3 / 32 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul hq_ub_y (le_of_lt hq_ua_x) (abs_nonneg _) (by norm_num)) (by norm_num)
      linarith [(abs_le.mp hprod2).2]

    
    refine ⟨⟨projWall, hProjW_aff, hDetQuad1, hDetQuad2⟩, ?_⟩
    intro q₁ q₂ hTet1 hTet2
    let σ_wall : ℝ := if 0 < D₂₁ then -1 else 1
    have hσw_abs : |σ_wall| = 1 := by dsimp only [σ_wall]; split_ifs <;> simp
    have hNegσ_D1 : D_pair ≤ (-σ_wall) * D₂₁ := by
      have hm : D_pair ≤ |D₂₁| := min_le_left |D₂₁| |D₂₂|
      dsimp only [σ_wall]
      split_ifs with hpos
      · rw [abs_of_pos hpos] at hm; linarith
      · have hneg : D₂₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD21_ne
        rw [abs_of_neg hneg] at hm; linarith
    have hNegσ_D2 : (-σ_wall) * D₂₂ ≤ -D_pair := by
      have hm : D_pair ≤ |D₂₂| := min_le_right |D₂₁| |D₂₂|
      have hProd' : D₂₁ * D₂₂ < 0 := hDetNeg
      dsimp only [σ_wall]
      split_ifs with hpos
      · rcases mul_neg_iff.mp hProd' with ⟨_, hneg⟩ | ⟨hneg1, _⟩
        · rw [abs_of_neg hneg] at hm; linarith
        · linarith
      · have hneg1 : D₂₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD21_ne
        rcases mul_neg_iff.mp hProd' with ⟨hp1, _⟩ | ⟨_, hpos2⟩
        · linarith
        · rw [abs_of_pos hpos2] at hm; linarith

    let φ_H1 : R3 → ℝ := fun x => σ_wall * det3Vec (p_db - p_da) (p_ub - p_da) (x - p_da)
    let φ_H2 : R3 → ℝ := fun x => σ_wall * det3Vec (p_ub - p_da) (p_ua - p_da) (x - p_da)
    let m_gap : ℝ := δ * D_pair / 2
    have hmgap_pos : 0 < m_gap := by dsimp only [m_gap]; positivity

    have hH1_aff : ∀ (x y : R3) (α β : ℝ), α + β = 1 → φ_H1 (α • x + β • y) = α * φ_H1 x + β * φ_H1 y := by
      intro x y α β hαβ
      have hα : α = 1 - β := by linarith
      subst hα
      dsimp only [φ_H1, det3Vec]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hH2_aff : ∀ (x y : R3) (α β : ℝ), α + β = 1 → φ_H2 (α • x + β • y) = α * φ_H2 x + β * φ_H2 y := by
      intro x y α β hαβ
      have hα : α = 1 - β := by linarith
      subst hα
      dsimp only [φ_H2, det3Vec]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    let shear2D : (ℝ × ℝ) → R3 → ℝ × ℝ := fun s y => (y 0 - y 2 * s.1, y 1 - y 2 * s.2)
    have hShearId_dir : ∀ (u w : R3) (s : ℝ × ℝ) (dz : ℝ),
        det3Vec u (dz • BraidClosure.mkR3 s.1 s.2 1) w =
          -dz * det2D (shear2D s u) (shear2D s w) := by
      intro u w s dz
      dsimp only [det3Vec, det2D, shear2D]
      simp only [PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]
      ring
    have hShearId_sum : ∀ (u w : R3) (s : ℝ × ℝ) (dz : ℝ),
        det3Vec u (u + dz • BraidClosure.mkR3 s.1 s.2 1) w =
          -dz * det2D (shear2D s u) (shear2D s w) := by
      intro u w s dz
      dsimp only [det3Vec, det2D, shear2D]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]
      ring
    have hShearErr : ∀ (s : ℝ × ℝ), absSum2 s ≤ S_pair →
        ∀ (j : Fin n) (ℓ : Fin 3), (j = a ∨ j = b ∨ j = c₁ ∨ j = c₂) →
          absSum2 (shear2D s (pos (bicIdx M_act j ℓ) - p_da) - (p2d j - p2d a)) ≤ 8 * δ * S_pair := by
      intro s hs j ℓ hj
      let vj := bicIdx M_act j ℓ
      have hEq : shear2D s (pos vj - p_da) - (p2d j - p2d a) =
          ((projXY (pos vj) - p2d j) - (projXY p_da - p2d a)) -
          ((pos vj - p_da) 2) • s := by
        dsimp only [shear2D, projXY]
        ext <;> simp [PiLp.sub_apply] <;> ring
      rw [hEq]
      have h1 : absSum2 (projXY (pos vj) - p2d j) ≤ 2 * δ * S_pair := by
        dsimp only [vj]; rw [hProjDiff j ℓ, hAbsSum2_smul]
        exact mul_le_mul (hEffZ_le2 j ℓ) (hEffSlope_le j hj) (hAbsSum2_nn _) (by linarith)
      have h2 : absSum2 (projXY p_da - p2d a) ≤ 2 * δ * S_pair := by
        dsimp only [p_da, d_a]; rw [hProjDiff a ℓ_lo, hAbsSum2_smul]
        exact mul_le_mul (hEffZ_le2 a ℓ_lo) (hEffSlope_le a (Or.inl rfl)) (hAbsSum2_nn _) (by linarith)
      have h3 : |(pos vj - p_da) 2| ≤ 4 * δ := by
        have hz : (pos vj - p_da) 2 = (effZ j ℓ - c_min) - (effZ a ℓ_lo - c_min) := by
          change (pos vj) 2 - p_da 2 = _
          dsimp only [vj, p_da, d_a]; rw [hPosZ j ℓ, hPosZ a ℓ_lo]; ring
        rw [hz]
        linarith [abs_sub (effZ j ℓ - c_min) (effZ a ℓ_lo - c_min), hEffZ_le2 j ℓ, hEffZ_le2 a ℓ_lo]
      have h4 : absSum2 (((pos vj - p_da) 2) • s) ≤ 4 * δ * S_pair := by
        rw [hAbsSum2_smul]
        exact mul_le_mul h3 hs (hAbsSum2_nn _) (by linarith)
      have hsub1 := hAbsSum2_sub ((projXY (pos vj) - p2d j) - (projXY p_da - p2d a)) (((pos vj - p_da) 2) • s)
      have hsub2 := hAbsSum2_sub (projXY (pos vj) - p2d j) (projXY p_da - p2d a)
      linarith

    have hShearedDetPert : ∀ (s : ℝ × ℝ), absSum2 s ≤ S_pair →
        ∀ (ℓ_b ℓ_c : Fin 3) (c_k : Fin n), (c_k = c₁ ∨ c_k = c₂) →
          |det2D (shear2D s (pos (bicIdx M_act b ℓ_b) - p_da))
                 (shear2D s (pos (bicIdx M_act c_k ℓ_c) - p_da)) -
            det2D v_ab (p2d c_k - p2d a)| ≤ D_pair / 2 := by
      intro s hs ℓ_b ℓ_c c_k hck
      let u_s := shear2D s (pos (bicIdx M_act b ℓ_b) - p_da)
      let w_s := shear2D s (pos (bicIdx M_act c_k ℓ_c) - p_da)
      let η₁ := u_s - v_ab
      let η₂ := w_s - (p2d c_k - p2d a)
      have hu_eq : u_s = v_ab + η₁ := by dsimp only [η₁]; ext <;> simp
      have hw_eq : w_s = (p2d c_k - p2d a) + η₂ := by dsimp only [η₂]; ext <;> simp
      have hck_mem : c_k = a ∨ c_k = b ∨ c_k = c₁ ∨ c_k = c₂ := by
        rcases hck with rfl | rfl <;> tauto
      have hη₁ : absSum2 η₁ ≤ 8 * δ * S_pair :=
        hShearErr s hs b ℓ_b (Or.inr (Or.inl rfl))
      have hη₂ : absSum2 η₂ ≤ 8 * δ * S_pair :=
        hShearErr s hs c_k ℓ_c hck_mem
      have hw_le : absSum2 w_s ≤ R_pair := by
        have htri : absSum2 w_s ≤ absSum2 (p2d c_k - p2d a) + absSum2 η₂ := by
          rw [hw_eq]; exact hAbsSum2_add _ _
        rcases hck with rfl | rfl <;> linarith
      have hpert := hDet2D_pert v_ab (p2d c_k - p2d a) η₁ η₂
      rw [← hu_eq, ← hw_eq] at hpert
      have h1 : absSum2 v_ab * absSum2 η₂ ≤ R_pair * (8 * δ * S_pair) :=
        mul_le_mul hL₁_le_R hη₂ (hAbsSum2_nn _) (le_of_lt hRpair_pos)
      have h2 : absSum2 η₁ * absSum2 w_s ≤ (8 * δ * S_pair) * R_pair :=
        mul_le_mul hη₁ hw_le (hAbsSum2_nn _) (by positivity)
      linarith

    have hH1_form : ∀ x : R3,
        φ_H1 x = (effZ b ℓ_hi - effZ b ℓ_lo) *
          ((-σ_wall) * det2D (shear2D (slopes b) (p_db - p_da)) (shear2D (slopes b) (x - p_da))) := by
      intro x
      have hub_eq : p_ub - p_da = (p_db - p_da) +
          (effZ b ℓ_hi - effZ b ℓ_lo) • BraidClosure.mkR3 (slopes b).1 (slopes b).2 1 := by
        calc p_ub - p_da = (p_db - p_da) + (p_ub - p_db) := by abel
          _ = _ := by rw [hStep_b]
      dsimp only [φ_H1]
      rw [hub_eq, hShearId_sum]
      ring
    have hH2_form : ∀ x : R3,
        φ_H2 x = (effZ a ℓ_hi - effZ a ℓ_lo) *
          ((-σ_wall) * det2D (shear2D (slopes a) (p_ub - p_da)) (shear2D (slopes a) (x - p_da))) := by
      intro x
      dsimp only [φ_H2]
      rw [show p_ua - p_da = (effZ a ℓ_hi - effZ a ℓ_lo) • BraidClosure.mkR3 (slopes a).1 (slopes a).2 1 from hStep_a,
          hShearId_dir]
      ring

    have hPillarSign_c1 : ∀ ℓ : Fin 3,
        m_gap ≤ φ_H1 (pos (bicIdx M_act c₁ ℓ)) ∧ m_gap ≤ φ_H2 (pos (bicIdx M_act c₁ ℓ)) := by
      intro ℓ
      let vc := bicIdx M_act c₁ ℓ
      have hp1 := hShearedDetPert (slopes b) (hSlope_le b (Or.inr (Or.inl rfl))) ℓ_lo ℓ c₁ (Or.inl rfl)
      have hp2 := hShearedDetPert (slopes a) (hSlope_le a (Or.inl rfl)) ℓ_hi ℓ c₁ (Or.inl rfl)
      have hd1 : D_pair / 2 ≤ (-σ_wall) * det2D (shear2D (slopes b) (p_db - p_da)) (shear2D (slopes b) (pos vc - p_da)) := by
        have hEq : (-σ_wall) * det2D (shear2D (slopes b) (p_db - p_da)) (shear2D (slopes b) (pos vc - p_da)) - (-σ_wall) * D₂₁ =
            (-σ_wall) * (det2D (shear2D (slopes b) (p_db - p_da)) (shear2D (slopes b) (pos vc - p_da)) - D₂₁) := by ring
        have habs : |(-σ_wall) * (det2D (shear2D (slopes b) (p_db - p_da)) (shear2D (slopes b) (pos vc - p_da)) - D₂₁)| ≤ D_pair / 2 := by
          rw [abs_mul, abs_neg, hσw_abs, one_mul]; exact hp1
        linarith [(abs_le.mp habs).1]
      have hd2 : D_pair / 2 ≤ (-σ_wall) * det2D (shear2D (slopes a) (p_ub - p_da)) (shear2D (slopes a) (pos vc - p_da)) := by
        have hEq : (-σ_wall) * det2D (shear2D (slopes a) (p_ub - p_da)) (shear2D (slopes a) (pos vc - p_da)) - (-σ_wall) * D₂₁ =
            (-σ_wall) * (det2D (shear2D (slopes a) (p_ub - p_da)) (shear2D (slopes a) (pos vc - p_da)) - D₂₁) := by ring
        have habs : |(-σ_wall) * (det2D (shear2D (slopes a) (p_ub - p_da)) (shear2D (slopes a) (pos vc - p_da)) - D₂₁)| ≤ D_pair / 2 := by
          rw [abs_mul, abs_neg, hσw_abs, one_mul]; exact hp2
        linarith [(abs_le.mp habs).1]
      refine ⟨?_, ?_⟩
      · rw [hH1_form]
        have hm := mul_le_mul (le_of_lt hdzb_lo) hd1 (by positivity) (le_of_lt (lt_trans hδ_pos hdzb_lo))
        dsimp only [m_gap]; linarith
      · rw [hH2_form]
        have hm := mul_le_mul (le_of_lt hdza_lo) hd2 (by positivity) (le_of_lt (lt_trans hδ_pos hdza_lo))
        dsimp only [m_gap]; linarith

    have hPillarSign_c2 : ∀ ℓ : Fin 3,
        φ_H1 (pos (bicIdx M_act c₂ ℓ)) ≤ -m_gap ∧ φ_H2 (pos (bicIdx M_act c₂ ℓ)) ≤ -m_gap := by
      intro ℓ
      let vc := bicIdx M_act c₂ ℓ
      have hp1 := hShearedDetPert (slopes b) (hSlope_le b (Or.inr (Or.inl rfl))) ℓ_lo ℓ c₂ (Or.inr rfl)
      have hp2 := hShearedDetPert (slopes a) (hSlope_le a (Or.inl rfl)) ℓ_hi ℓ c₂ (Or.inr rfl)
      have hd1 : D_pair / 2 ≤ -((-σ_wall) * det2D (shear2D (slopes b) (p_db - p_da)) (shear2D (slopes b) (pos vc - p_da))) := by
        have habs : |(-σ_wall) * (det2D (shear2D (slopes b) (p_db - p_da)) (shear2D (slopes b) (pos vc - p_da)) - D₂₂)| ≤ D_pair / 2 := by
          rw [abs_mul, abs_neg, hσw_abs, one_mul]; exact hp1
        have hhi := (abs_le.mp habs).2
        linarith
      have hd2 : D_pair / 2 ≤ -((-σ_wall) * det2D (shear2D (slopes a) (p_ub - p_da)) (shear2D (slopes a) (pos vc - p_da))) := by
        have habs : |(-σ_wall) * (det2D (shear2D (slopes a) (p_ub - p_da)) (shear2D (slopes a) (pos vc - p_da)) - D₂₂)| ≤ D_pair / 2 := by
          rw [abs_mul, abs_neg, hσw_abs, one_mul]; exact hp2
        have hhi := (abs_le.mp habs).2
        linarith
      refine ⟨?_, ?_⟩
      · rw [hH1_form]
        have hm := mul_le_mul (le_of_lt hdzb_lo) hd1 (by positivity) (le_of_lt (lt_trans hδ_pos hdzb_lo))
        dsimp only [m_gap]; linarith
      · rw [hH2_form]
        have hm := mul_le_mul (le_of_lt hdza_lo) hd2 (by positivity) (le_of_lt (lt_trans hδ_pos hdza_lo))
        dsimp only [m_gap]; linarith

    
    have hH1_da : φ_H1 p_da = 0 := by dsimp only [φ_H1, det3Vec]; simp [sub_self]
    have hH1_db : φ_H1 p_db = 0 := by dsimp only [φ_H1, det3Vec]; ring
    have hH1_ub : φ_H1 p_ub = 0 := by dsimp only [φ_H1, det3Vec]; ring
    have hH2_da : φ_H2 p_da = 0 := by dsimp only [φ_H2, det3Vec]; simp [sub_self]
    have hH2_ub : φ_H2 p_ub = 0 := by dsimp only [φ_H2, det3Vec]; ring
    have hH2_ua : φ_H2 p_ua = 0 := by dsimp only [φ_H2, det3Vec]; ring
    let B_bend : ℝ := φ_H1 p_ua
    have hBendEq : φ_H2 p_db = B_bend := by
      dsimp only [φ_H2, B_bend, φ_H1, det3Vec]; ring

    
    let U₁ := tetFinset q₁
    let U₂ := tetFinset q₂
    let dc₁ := bicIdx M_act c₁ ℓ_lo
    let uc₁ := bicIdx M_act c₁ ℓ_hi
    let dc₂ := bicIdx M_act c₂ ℓ_lo
    let uc₂ := bicIdx M_act c₂ ℓ_hi
    have hc1_not_W : ∀ ℓ : Fin 3, bicIdx M_act c₁ ℓ ∉ W_set := by
      intro ℓ hmem
      simp only [W_set, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact hBicNe_idx _ _ hc₁a h
      · exact hBicNe_idx _ _ hc₁b h
      · exact hBicNe_idx _ _ hc₁b h
      · exact hBicNe_idx _ _ hc₁a h
    have hc2_not_W : ∀ ℓ : Fin 3, bicIdx M_act c₂ ℓ ∉ W_set := by
      intro ℓ hmem
      simp only [W_set, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact hBicNe_idx _ _ hc₂a h
      · exact hBicNe_idx _ _ hc₂b h
      · exact hBicNe_idx _ _ hc₂b h
      · exact hBicNe_idx _ _ hc₂a h
    have hc1_not_U2 : ∀ ℓ : Fin 3, bicIdx M_act c₁ ℓ ∉ U₂ := by
      intro ℓ hmem
      have hSub := hTet2.1 hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hSub
      rcases hSub with h | h | h | h | h | h
      · exact hBicNe_idx _ _ hc₁a h
      · exact hBicNe_idx _ _ hc₁b h
      · exact hBicNe_idx _ _ hc₁b h
      · exact hBicNe_idx _ _ hc₁a h
      · exact hBicNe_idx _ _ hc₁₂ h
      · exact hBicNe_idx _ _ hc₁₂ h
    have hc2_not_U1 : ∀ ℓ : Fin 3, bicIdx M_act c₂ ℓ ∉ U₁ := by
      intro ℓ hmem
      have hSub := hTet1.1 hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hSub
      rcases hSub with h | h | h | h | h | h
      · exact hBicNe_idx _ _ hc₂a h
      · exact hBicNe_idx _ _ hc₂b h
      · exact hBicNe_idx _ _ hc₂b h
      · exact hBicNe_idx _ _ hc₂a h
      · exact hBicNe_idx _ _ hc₁₂.symm h
      · exact hBicNe_idx _ _ hc₁₂.symm h
    have hDiff12_ne : (U₁ \ U₂).Nonempty := by
      rcases hTet1.2.1 with h | h
      · exact ⟨dc₁, Finset.mem_sdiff.mpr ⟨h, hc1_not_U2 ℓ_lo⟩⟩
      · exact ⟨uc₁, Finset.mem_sdiff.mpr ⟨h, hc1_not_U2 ℓ_hi⟩⟩
    have hDiff21_ne : (U₂ \ U₁).Nonempty := by
      rcases hTet2.2.1 with h | h
      · exact ⟨dc₂, Finset.mem_sdiff.mpr ⟨h, hc2_not_U1 ℓ_lo⟩⟩
      · exact ⟨uc₂, Finset.mem_sdiff.mpr ⟨h, hc2_not_U1 ℓ_hi⟩⟩
    have hU1_out : ∀ v ∈ U₁ \ (U₁ ∩ W_set), v = dc₁ ∨ v = uc₁ := by
      intro v hv
      have hv1 : v ∈ U₁ := (Finset.mem_sdiff.mp hv).1
      have hnw : v ∉ W_set := fun hw => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨hv1, hw⟩)
      have hSub := hTet1.1 hv1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hSub
      rcases hSub with h | h | h | h | h | h
      · exfalso; refine hnw ?_; rw [h]; simp only [W_set, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl
      · exfalso; refine hnw ?_; rw [h]; simp only [W_set, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)
      · exfalso; refine hnw ?_; rw [h]; simp only [W_set, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; refine hnw ?_; rw [h]; simp only [W_set, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl h
      · exact Or.inr h
    have hU2_out : ∀ v ∈ U₂ \ (U₂ ∩ W_set), v = dc₂ ∨ v = uc₂ := by
      intro v hv
      have hv2 : v ∈ U₂ := (Finset.mem_sdiff.mp hv).1
      have hnw : v ∉ W_set := fun hw => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨hv2, hw⟩)
      have hSub := hTet2.1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hSub
      rcases hSub with h | h | h | h | h | h
      · exfalso; refine hnw ?_; rw [h]; simp only [W_set, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl
      · exfalso; refine hnw ?_; rw [h]; simp only [W_set, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)
      · exfalso; refine hnw ?_; rw [h]; simp only [W_set, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; refine hnw ?_; rw [h]; simp only [W_set, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl h
      · exact Or.inr h
    have hInterEq12 : U₁ ∩ U₂ = (U₁ ∩ W_set) ∩ (U₂ ∩ W_set) := by
      ext v
      simp only [Finset.mem_inter]
      refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩, fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩⟩ <;>
      · by_contra hnw
        rcases hU1_out v (Finset.mem_sdiff.mpr ⟨h1, fun hi => hnw (Finset.mem_inter.mp hi).2⟩) with hEq | hEq
        · rw [hEq] at h2; exact hc1_not_U2 ℓ_lo h2
        · rw [hEq] at h2; exact hc1_not_U2 ℓ_hi h2
    have hInterEq21 : U₂ ∩ U₁ = (U₂ ∩ W_set) ∩ (U₁ ∩ W_set) := by
      rw [Finset.inter_comm U₂ U₁, Finset.inter_comm (U₂ ∩ W_set) (U₁ ∩ W_set)]
      exact hInterEq12

    
    rcases le_or_gt B_bend 0 with hBendLe | hBendGt
    · rcases hTet1.2.2 with hSub1_d1 | hSub1_d2
      · refine ⟨U₁, U₂, φ_H1, m_gap, Or.inl ⟨rfl, rfl⟩, hmgap_pos, hH1_aff, hDiff12_ne,
          hInterEq12, Or.inl hSub1_d1, hTet2.2.2, ?_, ?_, ?_, ?_⟩
        · intro v hv
          have hd := hSub1_d1 hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hEq | hEq | hEq <;> rw [hEq]
          · exact hH1_da
          · exact hH1_db
          · exact hH1_ub
        · intro v hv
          rcases hU1_out v hv with hEq | hEq <;> rw [hEq]
          · exact (hPillarSign_c1 ℓ_lo).1
          · exact (hPillarSign_c1 ℓ_hi).1
        · intro v hv
          have hw : v ∈ W_set := (Finset.mem_inter.mp hv).2
          simp only [W_set, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hEq | hEq | hEq | hEq <;> rw [hEq]
          · rw [hH1_da]
          · rw [hH1_db]
          · rw [hH1_ub]
          · exact hBendLe
        · intro v hv
          rcases hU2_out v hv with hEq | hEq <;> rw [hEq]
          · exact (hPillarSign_c2 ℓ_lo).1
          · exact (hPillarSign_c2 ℓ_hi).1
      · refine ⟨U₁, U₂, φ_H2, m_gap, Or.inl ⟨rfl, rfl⟩, hmgap_pos, hH2_aff, hDiff12_ne,
          hInterEq12, Or.inr hSub1_d2, hTet2.2.2, ?_, ?_, ?_, ?_⟩
        · intro v hv
          have hd := hSub1_d2 hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hEq | hEq | hEq <;> rw [hEq]
          · exact hH2_da
          · exact hH2_ub
          · exact hH2_ua
        · intro v hv
          rcases hU1_out v hv with hEq | hEq <;> rw [hEq]
          · exact (hPillarSign_c1 ℓ_lo).2
          · exact (hPillarSign_c1 ℓ_hi).2
        · intro v hv
          have hw : v ∈ W_set := (Finset.mem_inter.mp hv).2
          simp only [W_set, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hEq | hEq | hEq | hEq <;> rw [hEq]
          · rw [hH2_da]
          · rw [show pos d_b = p_db from rfl, hBendEq]; exact hBendLe
          · rw [hH2_ub]
          · rw [hH2_ua]
        · intro v hv
          rcases hU2_out v hv with hEq | hEq <;> rw [hEq]
          · exact (hPillarSign_c2 ℓ_lo).2
          · exact (hPillarSign_c2 ℓ_hi).2
    · rcases hTet2.2.2 with hSub2_d1 | hSub2_d2
      · refine ⟨U₂, U₁, fun x => -φ_H1 x, m_gap, Or.inr ⟨rfl, rfl⟩, hmgap_pos,
          (fun x y α β hαβ => by dsimp only; rw [hH1_aff x y α β hαβ]; ring),
          hDiff21_ne, hInterEq21, Or.inl hSub2_d1, hTet1.2.2, ?_, ?_, ?_, ?_⟩
        · intro v hv
          have hd := hSub2_d1 hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hEq | hEq | hEq <;> rw [hEq]
          · dsimp only; rw [hH1_da, neg_zero]
          · dsimp only; rw [hH1_db, neg_zero]
          · dsimp only; rw [hH1_ub, neg_zero]
        · intro v hv
          rcases hU2_out v hv with hEq | hEq <;> rw [hEq]
          · dsimp only; linarith [(hPillarSign_c2 ℓ_lo).1]
          · dsimp only; linarith [(hPillarSign_c2 ℓ_hi).1]
        · intro v hv
          have hw : v ∈ W_set := (Finset.mem_inter.mp hv).2
          simp only [W_set, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hEq | hEq | hEq | hEq <;> rw [hEq]
          · dsimp only; rw [hH1_da]; norm_num
          · dsimp only; rw [hH1_db]; norm_num
          · dsimp only; rw [hH1_ub]; norm_num
          · dsimp only; change -B_bend ≤ 0; linarith
        · intro v hv
          rcases hU1_out v hv with hEq | hEq <;> rw [hEq]
          · dsimp only; linarith [(hPillarSign_c1 ℓ_lo).1]
          · dsimp only; linarith [(hPillarSign_c1 ℓ_hi).1]
      · refine ⟨U₂, U₁, fun x => -φ_H2 x, m_gap, Or.inr ⟨rfl, rfl⟩, hmgap_pos,
          (fun x y α β hαβ => by dsimp only; rw [hH2_aff x y α β hαβ]; ring),
          hDiff21_ne, hInterEq21, Or.inr hSub2_d2, hTet1.2.2, ?_, ?_, ?_, ?_⟩
        · intro v hv
          have hd := hSub2_d2 hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hEq | hEq | hEq <;> rw [hEq]
          · dsimp only; rw [hH2_da, neg_zero]
          · dsimp only; rw [hH2_ub, neg_zero]
          · dsimp only; rw [hH2_ua, neg_zero]
        · intro v hv
          rcases hU2_out v hv with hEq | hEq <;> rw [hEq]
          · dsimp only; linarith [(hPillarSign_c2 ℓ_lo).2]
          · dsimp only; linarith [(hPillarSign_c2 ℓ_hi).2]
        · intro v hv
          have hw : v ∈ W_set := (Finset.mem_inter.mp hv).2
          simp only [W_set, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hEq | hEq | hEq | hEq <;> rw [hEq]
          · dsimp only; rw [hH2_da]; norm_num
          · dsimp only; rw [show pos d_b = p_db from rfl, hBendEq]; linarith
          · dsimp only; rw [hH2_ub]; norm_num
          · dsimp only; rw [hH2_ua]; norm_num
        · intro v hv
          rcases hU1_out v hv with hEq | hEq <;> rw [hEq]
          · dsimp only; linarith [(hPillarSign_c1 ℓ_lo).2]
          · dsimp only; linarith [(hPillarSign_c1 ℓ_hi).2]

  
  
  
  have hDetNeg_symm :
      det2D (p2d b - p2d a) (p2d c₂ - p2d a) *
        det2D (p2d b - p2d a) (p2d c₁ - p2d a) < 0 := by
    rw [mul_comm]
    exact hDetNeg
  obtain ⟨δ_opp12, hδ_opp12_pos, hOpp12⟩ :=
    hPillar3 c₁ c₂ hc₁a hc₁b hc₂a hc₂b hc₁₂ hDetNeg
  obtain ⟨δ_opp21, hδ_opp21_pos, hOpp21⟩ :=
    hPillar3 c₂ c₁ hc₂a hc₂b hc₁a hc₁b hc₁₂.symm hDetNeg_symm
  obtain ⟨δ_same, hδ_same_pos, hSameAt⟩ := hPillar4
  let δ_pair : ℝ := min δ_same (min δ_opp12 δ_opp21)
  refine ⟨δ_pair, lt_min hδ_same_pos (lt_min hδ_opp12_pos hδ_opp21_pos), ?_⟩
  intro δ hδ z_mid hz_act hz_inact pos q₁ hq₁ q₂ hq₂
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt_same : δ < δ_same := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ_lt_12 : δ < δ_opp12 :=
    lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_lt_21 : δ < δ_opp21 :=
    lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_right _ _))

  obtain ⟨isHi₁, hTet₁⟩ := hPillar1 t₁ c₁ hc₁a hc₁b hS₁ q₁ hq₁
  obtain ⟨isHi₂, hTet₂⟩ := hPillar1 t₂ c₂ hc₂a hc₂b hS₂ q₂ hq₂

  have hSameWeave : ∀ (isHi : Bool),
      IsActiveEdgeLayerTet c₁ isHi q₁ →
      IsActiveEdgeLayerTet c₂ isHi q₂ →
      HasRelaxedTetSep pos q₁ q₂ := by
    intro isHi hT₁ hT₂
    let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
    let d_a := bicIdx M_act a ℓ_lo
    let d_b := bicIdx M_act b ℓ_lo
    let u_b := bicIdx M_act b ℓ_hi
    let u_a := bicIdx M_act a ℓ_hi
    let W_set : Finset (Fin (3 * n)) := {d_a, d_b, u_b, u_a}
    obtain ⟨⟨projWall, hProjW_aff, hDQ1, hDQ2⟩, hBaseGen⟩ :=
      hSameAt δ ⟨hδ_pos, hδ_lt_same⟩ z_mid hz_act hz_inact isHi
    obtain ⟨U_pos, U_neg, φ_base, m_gap, hSwap, hmgap_pos, hφb_aff, hDiffNe,
        hInterEq, hWp_sub, hWn_sub, hBase0, hBasePos, hBaseNegW, hBaseNegOut⟩ :=
      hBaseGen q₁ q₂ hT₁ hT₂
    let W_pos := U_pos ∩ W_set
    let W_neg := U_neg ∩ W_set
    obtain ⟨L₂, hL₂_aff, hL₂_0, hL₂_pos, hL₂_neg⟩ :=
      hPillar2 (fun v => projWall (pos v)) d_a d_b u_b u_a W_pos W_neg hDQ1 hDQ2 hWp_sub hWn_sub
    let B_L : ℝ := 1 + ∑ u ∈ U_pos ∪ U_neg, |L₂ (projWall (pos u))|
    have hSumL_nn : 0 ≤ ∑ u ∈ U_pos ∪ U_neg, |L₂ (projWall (pos u))| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hBL_pos : 0 < B_L := by dsimp only [B_L]; linarith
    let κ : ℝ := m_gap / (2 * B_L)
    have hκ_pos : 0 < κ := div_pos hmgap_pos (by linarith)
    have hκL_bound : ∀ u ∈ U_pos ∪ U_neg, |κ * L₂ (projWall (pos u))| ≤ m_gap / 2 := by
      intro u hu
      have hle : |L₂ (projWall (pos u))| ≤ B_L := by
        have hs := Finset.single_le_sum (fun x _ => abs_nonneg (L₂ (projWall (pos x)))) hu
        dsimp only [B_L]; linarith
      rw [abs_mul, abs_of_pos hκ_pos]
      dsimp only [κ]
      rw [div_mul_eq_mul_div, (div_le_iff₀ (by linarith : 0 < 2 * B_L))]
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hmgap_pos)
      linarith
    let φ : R3 → ℝ := fun x => φ_base x + κ * L₂ (projWall x)
    refine ⟨U_pos, U_neg, φ, hSwap, ?_, hDiffNe, ?_, ?_, ?_⟩
    · intro x y α β hαβ
      dsimp only [φ]
      rw [hφb_aff x y α β hαβ, hProjW_aff x y α β hαβ, hL₂_aff (projWall x) (projWall y) α β hαβ]
      ring
    · intro v hv
      have hvW : v ∈ W_pos ∩ W_neg := by rwa [← hInterEq]
      dsimp only [φ]
      rw [hBase0 v (Finset.mem_inter.mp hvW).1, hL₂_0 v hvW]
      ring
    · intro v hv
      have hv_pos : v ∈ U_pos := (Finset.mem_sdiff.mp hv).1
      have hv_nneg : v ∉ U_neg := (Finset.mem_sdiff.mp hv).2
      by_cases hvw : v ∈ W_set
      · have hv_wp : v ∈ W_pos := Finset.mem_inter.mpr ⟨hv_pos, hvw⟩
        have hv_nwn : v ∉ W_neg := fun hwn => hv_nneg (Finset.mem_inter.mp hwn).1
        have hlp : 0 < L₂ (projWall (pos v)) := hL₂_pos v (Finset.mem_sdiff.mpr ⟨hv_wp, hv_nwn⟩)
        dsimp only [φ]
        rw [hBase0 v hv_wp, zero_add]
        exact mul_pos hκ_pos hlp
      · have hv_out : v ∈ U_pos \ W_pos :=
          Finset.mem_sdiff.mpr ⟨hv_pos, fun hwp => hvw (Finset.mem_inter.mp hwp).2⟩
        have hb := (abs_le.mp (hκL_bound v (Finset.mem_union_left _ hv_pos))).1
        have hbp := hBasePos v hv_out
        dsimp only [φ]
        linarith
    · intro v hv
      by_cases hvw : v ∈ W_set
      · have hv_wn : v ∈ W_neg := Finset.mem_inter.mpr ⟨hv, hvw⟩
        by_cases hvp : v ∈ U_pos
        · have hvW : v ∈ W_pos ∩ W_neg :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvp, hvw⟩, hv_wn⟩
          dsimp only [φ]
          rw [hBase0 v (Finset.mem_inter.mp hvW).1, hL₂_0 v hvW]
          linarith
        · have hv_nwp : v ∉ W_pos := fun hwp => hvp (Finset.mem_inter.mp hwp).1
          have hln : L₂ (projWall (pos v)) < 0 := hL₂_neg v (Finset.mem_sdiff.mpr ⟨hv_wn, hv_nwp⟩)
          have hbn := hBaseNegW v hv_wn
          have hmul : κ * L₂ (projWall (pos v)) < 0 := mul_neg_of_pos_of_neg hκ_pos hln
          dsimp only [φ]
          linarith
      · have hv_out : v ∈ U_neg \ W_neg :=
          Finset.mem_sdiff.mpr ⟨hv, fun hwn => hvw (Finset.mem_inter.mp hwn).2⟩
        have hb := (abs_le.mp (hκL_bound v (Finset.mem_union_right _ hv))).2
        have hbn := hBaseNegOut v hv_out
        dsimp only [φ]
        linarith

  cases isHi₁ <;> cases isHi₂
  · exact hSameWeave false hTet₁ hTet₂
  · exact hOpp12 δ ⟨hδ_pos, hδ_lt_12⟩ z_mid hz_act hz_inact q₁ q₂ hTet₁ hTet₂
  · obtain ⟨U_pos, U_neg, φ, hSwap, hRest⟩ :=
      hOpp21 δ ⟨hδ_pos, hδ_lt_21⟩ z_mid hz_act hz_inact q₂ q₁ hTet₂ hTet₁
    exact ⟨U_pos, U_neg, φ, hSwap.symm, hRest⟩
  · exact hSameWeave true hTet₁ hTet₂


theorem pinched_bicollar_tet_det_and_conformity : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length))
      (slopes : Fin V_2d.length → ℝ × ℝ)
      (all_tris : List (Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)),
      V_2d.Nodup →
      IsConforming2DTriList (all_tris.map (eval2DTri V_2d)) →
      (∀ t ∈ all_tris, t.1 ∈ M_act ∨ t.2.1 ∈ M_act ∨ t.2.2 ∈ M_act) →
      (∀ f : Fin V_2d.length × Fin V_2d.length, f.1 ≠ f.2 →
        (∃! t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length,
          t ∈ all_tris ∧
          (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
          (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2)) →
        f.1 ∉ M_act ∧ f.2 ∉ M_act) →
      let tets := bicollarCombTets V_2d M_act all_tris
      tets ≠ [] ∧
      (∀ f : Finset (Fin (3 * V_2d.length)), f.card = 3 →
        (∃! q : Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length),
          q ∈ tets ∧ f ⊆ tetFinset q) →
        ∀ v ∈ f, (⟨v.val / 3, by omega⟩ : Fin V_2d.length) ∉ M_act ∨ v.val % 3 = 0 ∨ v.val % 3 = 2) ∧
      (∀ t ∈ all_tris, ∃ q ∈ tets,
        ({bicIdx M_act t.1 ⟨1, by decide⟩,
          bicIdx M_act t.2.1 ⟨1, by decide⟩,
          bicIdx M_act t.2.2 ⟨1, by decide⟩} : Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q) ∧
      (∀ (isHi : Bool) (a b : Fin V_2d.length), a ≠ b →
        (∃ s ∈ all_tris,
          (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) ∧
          (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2)) →
        let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
        let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
        (a ∈ M_act → b ∈ M_act →
          let i₀ := if a.val < b.val then a else b
          let i₁ := if a.val < b.val then b else a
          (∃ q₁ ∈ tets,
            ({bicIdx M_act i₀ ℓ_lo, bicIdx M_act i₁ ℓ_lo, bicIdx M_act i₁ ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q₁) ∧
          (∃ q₂ ∈ tets,
            ({bicIdx M_act i₀ ℓ_lo, bicIdx M_act i₁ ℓ_hi, bicIdx M_act i₀ ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q₂)) ∧
        (a ∉ M_act → b ∈ M_act →
          ∃ q ∈ tets,
            ({bicIdx M_act a ⟨1, by decide⟩, bicIdx M_act b ℓ_lo, bicIdx M_act b ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q)) ∧
      ∃ δ_conf : ℝ, 0 < δ_conf ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_conf,
        ∀ z_mid : Fin V_2d.length → ℝ,
          (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
          (∀ i ∉ M_act, z_mid i = c_min) →
          let pos := bicEval c_min V_2d M_act slopes δ z_mid
          (∀ q ∈ tets, 0 < tetDet (evalCombTet pos q)) ∧
          (∀ i j : Fin tets.length, i ≠ j →
            Disjoint (interior (polyCellSet (tetCell (evalCombTet pos (tets[i.val]'i.isLt)))))
                     (interior (polyCellSet (tetCell (evalCombTet pos (tets[j.val]'j.isLt)))))) ∧
          (∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
            convexHull ℝ (pos '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos '' ↑(tetFinset q₂)) =
              convexHull ℝ (pos '' ↑(tetFinset q₁ ∩ tetFinset q₂))) ∧
          (∀ q ∈ tets, ∃ s ∈ all_tris,
            convexHull ℝ (pos '' ↑(tetFinset q)) ⊆ prismHullAt c_min V_2d M_act slopes δ s) :=
by
  intro c_min V_2d M_act slopes all_tris hNodup hConf2D hAllAct hBdryPinch
  let tets := bicollarCombTets V_2d M_act all_tris
  have hSepBridge : ∀ {N : ℕ} (pos : Fin N → R3)
      (q₁ q₂ : Fin N × Fin N × Fin N × Fin N),
      HasRelaxedTetSep pos q₁ q₂ →
      (convexHull ℝ (pos '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos '' ↑(tetFinset q₂)) =
        convexHull ℝ (pos '' ↑(tetFinset q₁ ∩ tetFinset q₂))) ∧
      Disjoint (interior (convexHull ℝ (pos '' ↑(tetFinset q₁))))
               (interior (convexHull ℝ (pos '' ↑(tetFinset q₂)))) := by
    intro N pos q₁ q₂ hSep
    rcases hSep with ⟨U_pos, U_neg, φ, hSwap, hAff, hDiffNe, hZero, hPos, hNeg⟩
    let S : Finset (Fin N) := U_pos ∩ U_neg
    let H_le : Set R3 := {z | φ z ≤ 0}
    let H_0 : Set R3 := {z | 0 ≤ φ z ∧ (φ z = 0 → z ∈ convexHull ℝ (pos '' ↑S))}
    have hConvLe : Convex ℝ H_le := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change φ (a • z₁ + b • z₂) ≤ 0
      rw [hAff z₁ z₂ a b hab]
      have h1 : a * φ z₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hz₁
      have h2 : b * φ z₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hz₂
      linarith
    have hSubNeg : pos '' ↑U_neg ⊆ H_le := by
      rintro _ ⟨v, hv, rfl⟩
      exact hNeg v hv
    have hHullNeg : convexHull ℝ (pos '' ↑U_neg) ⊆ H_le :=
      convexHull_min hSubNeg hConvLe
    have hConv0 : Convex ℝ H_0 := by
      rintro z₁ ⟨hz₁_nn, hz₁_imp⟩ z₂ ⟨hz₂_nn, hz₂_imp⟩ a b ha hb hab
      have hφ_comb : φ (a • z₁ + b • z₂) = a * φ z₁ + b * φ z₂ := hAff z₁ z₂ a b hab
      have hnn : 0 ≤ φ (a • z₁ + b • z₂) := by
        rw [hφ_comb]
        exact add_nonneg (mul_nonneg ha hz₁_nn) (mul_nonneg hb hz₂_nn)
      refine ⟨hnn, ?_⟩
      intro h0
      rw [hφ_comb] at h0
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp only [zero_smul, one_smul, zero_add]
        exact hz₂_imp (by linarith)
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1
          simp only [zero_smul, one_smul, add_zero]
          exact hz₁_imp (by linarith)
        · have h1_nn : 0 ≤ a * φ z₁ := mul_nonneg (le_of_lt ha_pos) hz₁_nn
          have h2_nn : 0 ≤ b * φ z₂ := mul_nonneg (le_of_lt hb_pos) hz₂_nn
          have h1_zero : a * φ z₁ = 0 := by linarith
          have h2_zero : b * φ z₂ = 0 := by linarith
          have hz₁_0 : φ z₁ = 0 := (mul_eq_zero.mp h1_zero).resolve_left (ne_of_gt ha_pos)
          have hz₂_0 : φ z₂ = 0 := (mul_eq_zero.mp h2_zero).resolve_left (ne_of_gt hb_pos)
          exact (convex_convexHull ℝ (pos '' ↑S)) (hz₁_imp hz₁_0) (hz₂_imp hz₂_0) ha hb hab
    have hSubPos : pos '' ↑U_pos ⊆ H_0 := by
      rintro _ ⟨v, hv, rfl⟩
      by_cases hv_neg : v ∈ U_neg
      · have hv_S : v ∈ S := Finset.mem_inter.mpr ⟨hv, hv_neg⟩
        have h0 : φ (pos v) = 0 := hZero v hv_S
        exact ⟨le_of_eq h0.symm, fun _ => subset_convexHull ℝ _ (Set.mem_image_of_mem pos hv_S)⟩
      · have hv_diff : v ∈ U_pos \ U_neg := Finset.mem_sdiff.mpr ⟨hv, hv_neg⟩
        have hp : 0 < φ (pos v) := hPos v hv_diff
        exact ⟨le_of_lt hp, fun h0 => absurd h0 (ne_of_gt hp)⟩
    have hHullPos : convexHull ℝ (pos '' ↑U_pos) ⊆ H_0 :=
      convexHull_min hSubPos hConv0
    have hInterUN : convexHull ℝ (pos '' ↑U_pos) ∩ convexHull ℝ (pos '' ↑U_neg) =
        convexHull ℝ (pos '' ↑S) := by
      apply Set.Subset.antisymm
      · rintro z ⟨hz_pos, hz_neg⟩
        have h0_pos := hHullPos hz_pos
        have h0_neg : φ z ≤ 0 := hHullNeg hz_neg
        exact h0_pos.2 (le_antisymm h0_neg h0_pos.1)
      · intro z hz
        exact ⟨convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hz,
               convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)) hz⟩
    have hDisjUN : Disjoint (interior (convexHull ℝ (pos '' ↑U_pos)))
        (interior (convexHull ℝ (pos '' ↑U_neg))) := by
      rw [Set.disjoint_left]
      intro x hx_pos hx_neg
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_pos)
      obtain ⟨u₀, hu₀⟩ := hDiffNe
      have hφ_u₀ : 0 < φ (pos u₀) := hPos u₀ hu₀
      let D : ℝ := ‖x - pos u₀‖ + 1
      have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg (x - pos u₀)]
      let τ : ℝ := ε / (2 * D)
      have hτ_pos : 0 < τ := div_pos hε_pos (by linarith)
      let y : R3 := x + τ • (x - pos u₀)
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : y - x = τ • (x - pos u₀) := by dsimp only [y]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)]
        have hlt : ‖x - pos u₀‖ < 2 * D := by dsimp only [D]; linarith [norm_nonneg (x - pos u₀)]
        calc τ * ‖x - pos u₀‖
            = (ε / (2 * D)) * ‖x - pos u₀‖ := rfl
          _ < (ε / (2 * D)) * (2 * D) :=
              mul_lt_mul_of_pos_left hlt (div_pos hε_pos (by linarith))
          _ = ε := div_mul_cancel₀ ε (by linarith)
      have hφ_y : 0 ≤ φ y := (hHullPos (hBall hy_ball)).1
      have h1τ_pos : 0 < 1 + τ := by linarith
      have h1τ_ne : 1 + τ ≠ 0 := ne_of_gt h1τ_pos
      let a : ℝ := 1 / (1 + τ)
      let b : ℝ := τ / (1 + τ)
      have ha_pos : 0 < a := div_pos one_pos h1τ_pos
      have hb_pos : 0 < b := div_pos hτ_pos h1τ_pos
      have hab : a + b = 1 := by
        dsimp only [a, b]
        rw [← add_div, div_self h1τ_ne]
      have hx_comb : a • y + b • pos u₀ = x := by
        dsimp only [y]
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [a, b]
        field_simp [h1τ_ne]
        ring
      have hφ_x_pos : 0 < φ x := by
        rw [← hx_comb, hAff y (pos u₀) a b hab]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt ha_pos) hφ_y)
          (mul_pos hb_pos hφ_u₀)
      have hφ_x_le : φ x ≤ 0 := hHullNeg (interior_subset hx_neg)
      linarith
    rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hInterUN, hDisjUN⟩
    · refine ⟨?_, hDisjUN.symm⟩
      rw [Set.inter_comm, hInterUN]
      dsimp only [S]
      rw [Finset.inter_comm]
  obtain ⟨hTetsNe, hMapNodup, hMemTri, hPair2D, hBdrySlot, hMidCap, hWallFaces⟩ :=
    bicollar_comb_faces_bdry_and_nodup V_2d M_act all_tris hNodup hConf2D hAllAct hBdryPinch
  have hExTri : ∀ r : Fin all_tris.length,
      let t := all_tris[r.val]'r.isLt
      ∃ δ_t : ℝ, 0 < δ_t ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_t,
        ∀ z_mid : Fin V_2d.length → ℝ,
          (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
          (∀ i ∉ M_act, z_mid i = c_min) →
          let pos := bicEval c_min V_2d M_act slopes δ z_mid
          let tri_tets := bicollarCombTets V_2d M_act [t]
          (∀ q ∈ tri_tets, 0 < tetDet (evalCombTet pos q)) ∧
          (∀ q ∈ tri_tets,
            convexHull ℝ (pos '' ↑(tetFinset q)) ⊆ prismHullAt c_min V_2d M_act slopes δ t) ∧
          (∀ q₁ ∈ tri_tets, ∀ q₂ ∈ tri_tets,
            tetFinset q₁ ≠ tetFinset q₂ → HasRelaxedTetSep pos q₁ q₂) := by
    intro r
    let t := all_tris[r.val]'r.isLt
    have ht_mem : t ∈ all_tris := List.getElem_mem r.isLt
    have htr_mem : eval2DTri V_2d t ∈ all_tris.map (eval2DTri V_2d) :=
      List.mem_map_of_mem ht_mem
    exact bicollar_single_tri_det_prism_and_intra_sep c_min V_2d M_act slopes t
      (hConf2D.2.1 _ htr_mem) (hAllAct t ht_mem)
  have hExPair : ∀ r₁ r₂ : Fin all_tris.length,
      ∃ δ_p : ℝ, 0 < δ_p ∧
        (r₁ ≠ r₂ → ∀ δ ∈ Set.Ioo (0 : ℝ) δ_p,
          ∀ z_mid : Fin V_2d.length → ℝ,
            (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
            (∀ i ∉ M_act, z_mid i = c_min) →
            let pos := bicEval c_min V_2d M_act slopes δ z_mid
            ∀ q₁ ∈ bicollarCombTets V_2d M_act [all_tris[r₁.val]'r₁.isLt],
            ∀ q₂ ∈ bicollarCombTets V_2d M_act [all_tris[r₂.val]'r₂.isLt],
              HasRelaxedTetSep pos q₁ q₂) := by
    intro r₁ r₂
    by_cases hne : r₁ = r₂
    · exact ⟨1, one_pos, fun h => absurd hne h⟩
    · let t₁ := all_tris[r₁.val]'r₁.isLt
      let t₂ := all_tris[r₂.val]'r₂.isLt
      have ht₁_mem : t₁ ∈ all_tris := List.getElem_mem r₁.isLt
      have ht₂_mem : t₂ ∈ all_tris := List.getElem_mem r₂.isLt
      have htr₁_mem : eval2DTri V_2d t₁ ∈ all_tris.map (eval2DTri V_2d) :=
        List.mem_map_of_mem ht₁_mem
      have htr₂_mem : eval2DTri V_2d t₂ ∈ all_tris.map (eval2DTri V_2d) :=
        List.mem_map_of_mem ht₂_mem
      rcases hPair2D r₁ r₂ hne with hCard1 | ⟨a, b, c₁, c₂, hab_lt, hc₁a, hc₁b, hc₂a, hc₂b, hc₁₂, hS₁, hS₂, hDetNeg⟩
      · obtain ⟨δ_p, hδ_p_pos, hSep⟩ :=
          bicollar_disjoint_and_vertex_sep c_min V_2d M_act slopes t₁ t₂ hNodup
            (hConf2D.2.1 _ htr₁_mem) (hConf2D.2.1 _ htr₂_mem)
            (hConf2D.2.2.2 _ htr₁_mem _ htr₂_mem)
            (hAllAct t₁ ht₁_mem) (hAllAct t₂ ht₂_mem) hCard1
        exact ⟨δ_p, hδ_p_pos, fun _ => hSep⟩
      · by_cases hab_act : a ∈ M_act ∧ b ∈ M_act
        · obtain ⟨δ_p, hδ_p_pos, hSep⟩ :=
            bicollar_active_edge_skew_wall_sep c_min V_2d M_act slopes t₁ t₂ a b c₁ c₂
              hNodup hab_lt hc₁a hc₁b hc₂a hc₂b hc₁₂ hS₁ hS₂ hDetNeg hab_act.1 hab_act.2
          exact ⟨δ_p, hδ_p_pos, fun _ => hSep⟩
        · obtain ⟨δ_p, hδ_p_pos, hSep⟩ :=
            bicollar_pinched_edge_sep c_min V_2d M_act slopes t₁ t₂ a b c₁ c₂
              hNodup hab_lt hc₁a hc₁b hc₂a hc₂b hc₁₂ hS₁ hS₂ hDetNeg
              (hAllAct t₁ ht₁_mem) (hAllAct t₂ ht₂_mem) hab_act
          exact ⟨δ_p, hδ_p_pos, fun _ => hSep⟩
  let δ₁ : Fin all_tris.length → ℝ := fun r => Classical.choose (hExTri r)
  have hδ₁_spec := fun r => Classical.choose_spec (hExTri r)
  let δ₂ : Fin all_tris.length → Fin all_tris.length → ℝ :=
    fun r₁ r₂ => Classical.choose (hExPair r₁ r₂)
  have hδ₂_spec := fun r₁ r₂ => Classical.choose_spec (hExPair r₁ r₂)
  let L_δ : List ℝ :=
    (List.finRange all_tris.length).map δ₁ ++
    (List.finRange all_tris.length).flatMap (fun r₁ =>
      (List.finRange all_tris.length).map (fun r₂ => δ₂ r₁ r₂))
  have hFoldPos : ∀ L : List ℝ, (∀ x ∈ L, 0 < x) → 0 < L.foldr min 1 := by
    intro L
    induction L with
    | nil => intro _; exact one_pos
    | cons x xs ih =>
      intro hpos
      exact lt_min (hpos x List.mem_cons_self)
        (ih (fun y hy => hpos y (List.mem_cons_of_mem x hy)))
  have hFoldLe : ∀ (L : List ℝ) (x : ℝ), x ∈ L → L.foldr min 1 ≤ x := by
    intro L
    induction L with
    | nil => intro _ hx; cases hx
    | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih x hmem)
  let δ_conf : ℝ := L_δ.foldr min 1
  have hδ_conf_pos : 0 < δ_conf := by
    apply hFoldPos
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · rcases List.mem_map.mp hx₁ with ⟨r, _, rfl⟩
      exact (hδ₁_spec r).1
    · rcases List.mem_flatMap.mp hx₂ with ⟨r₁, _, hx₂'⟩
      rcases List.mem_map.mp hx₂' with ⟨r₂, _, rfl⟩
      exact (hδ₂_spec r₁ r₂).1
  have hδ_le₁ : ∀ r : Fin all_tris.length, δ_conf ≤ δ₁ r := by
    intro r
    apply hFoldLe
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r))
  have hδ_le₂ : ∀ r₁ r₂ : Fin all_tris.length, δ_conf ≤ δ₂ r₁ r₂ := by
    intro r₁ r₂
    apply hFoldLe
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r₁, List.mem_finRange r₁, List.mem_map_of_mem (List.mem_finRange r₂)⟩)
  refine ⟨hTetsNe, hBdrySlot, hMidCap, hWallFaces, δ_conf, hδ_conf_pos, ?_⟩
  intro δ hδ z_mid hz_act hz_inact
  let pos := bicEval c_min V_2d M_act slopes δ z_mid
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt : δ < δ_conf := hδ.2
  have hDetAll : ∀ q ∈ tets, 0 < tetDet (evalCombTet pos q) := by
    intro q hq
    obtain ⟨r, hq_r⟩ := hMemTri q hq
    have hδ_r : δ ∈ Set.Ioo (0 : ℝ) (δ₁ r) := ⟨hδ_pos, lt_of_lt_of_le hδ_lt (hδ_le₁ r)⟩
    exact ((hδ₁_spec r).2 δ hδ_r z_mid hz_act hz_inact).1 q hq_r
  have hPrismAll : ∀ q ∈ tets, ∃ s ∈ all_tris,
      convexHull ℝ (pos '' ↑(tetFinset q)) ⊆ prismHullAt c_min V_2d M_act slopes δ s := by
    intro q hq
    obtain ⟨r, hq_r⟩ := hMemTri q hq
    have hδ_r : δ ∈ Set.Ioo (0 : ℝ) (δ₁ r) := ⟨hδ_pos, lt_of_lt_of_le hδ_lt (hδ_le₁ r)⟩
    exact ⟨all_tris[r.val]'r.isLt, List.getElem_mem r.isLt,
      ((hδ₁_spec r).2 δ hδ_r z_mid hz_act hz_inact).2.1 q hq_r⟩
  have hSepAll : ∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
      tetFinset q₁ ≠ tetFinset q₂ → HasRelaxedTetSep pos q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂ hNeFin
    obtain ⟨r₁, hq₁_r⟩ := hMemTri q₁ hq₁
    obtain ⟨r₂, hq₂_r⟩ := hMemTri q₂ hq₂
    by_cases hr : r₁ = r₂
    · subst hr
      have hδ_r : δ ∈ Set.Ioo (0 : ℝ) (δ₁ r₁) := ⟨hδ_pos, lt_of_lt_of_le hδ_lt (hδ_le₁ r₁)⟩
      exact ((hδ₁_spec r₁).2 δ hδ_r z_mid hz_act hz_inact).2.2 q₁ hq₁_r q₂ hq₂_r hNeFin
    · have hδ_r : δ ∈ Set.Ioo (0 : ℝ) (δ₂ r₁ r₂) :=
        ⟨hδ_pos, lt_of_lt_of_le hδ_lt (hδ_le₂ r₁ r₂)⟩
      exact (hδ₂_spec r₁ r₂).2 hr δ hδ_r z_mid hz_act hz_inact q₁ hq₁_r q₂ hq₂_r
  have hTetCellHull : ∀ q ∈ tets,
      polyCellSet (tetCell (evalCombTet pos q)) = convexHull ℝ (pos '' ↑(tetFinset q)) := by
    intro q hq
    have hDet := hDetAll q hq
    have hEq1 := (static_box_kf_and_cone_tet_partition.1
      (evalCombTet pos q) (evalCombTet pos q) hDet hDet).1
    have hSetEq : pos '' ↑(tetFinset q) =
        ({(evalCombTet pos q).1, (evalCombTet pos q).2.1,
          (evalCombTet pos q).2.2.1, (evalCombTet pos q).2.2.2} : Set R3) := by
      dsimp only [tetFinset, evalCombTet]
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rw [hEq1, hSetEq]
  refine ⟨hDetAll, ?_, ?_, hPrismAll⟩
  · intro i j hij
    let q₁ := tets[i.val]'i.isLt
    let q₂ := tets[j.val]'j.isLt
    have hq₁ : q₁ ∈ tets := List.getElem_mem i.isLt
    have hq₂ : q₂ ∈ tets := List.getElem_mem j.isLt
    have hNeFin : tetFinset q₁ ≠ tetFinset q₂ := by
      intro hEqFin
      have hi_map : i.val < (tets.map tetFinset).length := by rw [List.length_map]; exact i.isLt
      have hj_map : j.val < (tets.map tetFinset).length := by rw [List.length_map]; exact j.isLt
      have hGetEq : (tets.map tetFinset)[i.val]'hi_map = (tets.map tetFinset)[j.val]'hj_map := by
        rw [List.getElem_map, List.getElem_map]
        exact hEqFin
      exact hij (Fin.ext ((hMapNodup.getElem_inj_iff).mp hGetEq))
    rw [hTetCellHull q₁ hq₁, hTetCellHull q₂ hq₂]
    exact (hSepBridge pos q₁ q₂ (hSepAll q₁ hq₁ q₂ hq₂ hNeFin)).2
  · intro q₁ hq₁ q₂ hq₂
    by_cases hEqFin : tetFinset q₁ = tetFinset q₂
    · rw [hEqFin, Set.inter_self, Finset.inter_self]
    · exact (hSepBridge pos q₁ q₂ (hSepAll q₁ hq₁ q₂ hq₂ hEqFin)).1


theorem pinched_bicollar_avoid_and_wing_clearance : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length))
      (slopes : Fin V_2d.length → ℝ × ℝ)
      (all_tris : List (Fin V_2d.length × Fin V_2d.length × Fin V_2d.length))
      (K_avoid : List (R3 × R3 × R3)),
      V_2d.Nodup →
      IsConforming2DTriList (all_tris.map (eval2DTri V_2d)) →
      (∀ t ∈ K_avoid, ∀ x ∈ surfTriHull t, ∀ s ∈ all_tris,
        x ∈ embedXYAtZ c_min '' triHull2D (eval2DTri V_2d s) →
        ∃ i : Fin V_2d.length,
          (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧
          i ∉ M_act ∧
          x = embedXYAtZ c_min (V_2d[i.val]'i.isLt) ∧
          x ∈ surfTriVerts t ∧
          ((∀ u ∈ surfTriVerts t, u ≠ x → c_min < u 2) ∨
           (∀ u ∈ surfTriVerts t, u ≠ x → u 2 < c_min) ∨
           (∃ w_seg : R3,
             surfTriHull t ∩ {y : R3 | y 2 = c_min} = segment ℝ x w_seg ∧
             w_seg ≠ x ∧
             segment ℝ x w_seg ∩
               (⋃ r ∈ all_tris, embedXYAtZ c_min '' triHull2D (eval2DTri V_2d r)) = {x}))) →
      ∃ δ_clear : ℝ, 0 < δ_clear ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_clear,
        let L := liftPtAtZ c_min V_2d M_act slopes
        let P_env := ⋃ s ∈ all_tris, prismHullAt c_min V_2d M_act slopes δ s
        (∀ t ∈ K_avoid, ∀ x ∈ surfTriHull t,
          x ∉ P_env ∨
          ∃ i : Fin V_2d.length, ∃ s ∈ all_tris,
            (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧ i ∉ M_act ∧ x = L i c_min) ∧
        (∀ a b : Fin V_2d.length, a ∉ M_act → b ∈ M_act →
          (∃ s ∈ all_tris,
            (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) ∧
            (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2)) →
          (∀ z_hi : ℝ, c_min + 2 * δ ≤ z_hi →
            ∀ x ∈ convexHull ℝ ({L a c_min, L b (c_min + 2 * δ), L b z_hi} : Set R3),
              x ∉ P_env ∨ x ∈ segment ℝ (L a c_min) (L b (c_min + 2 * δ))) ∧
          (∀ z_lo : ℝ, z_lo ≤ c_min - 2 * δ →
            ∀ x ∈ convexHull ℝ ({L a c_min, L b z_lo, L b (c_min - 2 * δ)} : Set R3),
              x ∉ P_env ∨ x ∈ segment ℝ (L a c_min) (L b (c_min - 2 * δ)))) :=
by
  classical
  
  have hR3SumCoord : ∀ {α : Type} (S : Finset α) (f : α → R3) (idx : Fin 3),
      (∑ m ∈ S, f m) idx = ∑ m ∈ S, (f m) idx := by
    intro α S f idx
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

  have hProdSumFst : ∀ {α : Type} (S : Finset α) (f : α → ℝ × ℝ),
      (∑ m ∈ S, f m).1 = ∑ m ∈ S, (f m).1 := by
    intro α S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

  have hProdSumSnd : ∀ {α : Type} (S : Finset α) (f : α → ℝ × ℝ),
      (∑ m ∈ S, f m).2 = ∑ m ∈ S, (f m).2 := by
    intro α S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

  have hProjAdd : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y; ext <;> rfl
  have hProjSub : ∀ x y : R3, projXY (x - y) = projXY x - projXY y := by
    intro x y; ext <;> rfl
  have hProjSmul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x; ext <;> rfl
  have hProjZero : projXY (0 : R3) = 0 := by ext <;> rfl
  have hProjSum : ∀ {α : Type} (S : Finset α) (f : α → R3),
      projXY (∑ m ∈ S, f m) = ∑ m ∈ S, projXY (f m) := by
    intro α S f
    induction S using Finset.induction_on with
    | empty => ext <;> simp [projXY]
    | @insert a S ha ih => rw [Finset.sum_insert ha, hProjAdd, ih, Finset.sum_insert ha]

  have hEmbed0 : ∀ (z : ℝ) (p : ℝ × ℝ), (embedXYAtZ z p) 0 = p.1 := fun _ _ => rfl
  have hEmbed1 : ∀ (z : ℝ) (p : ℝ × ℝ), (embedXYAtZ z p) 1 = p.2 := fun _ _ => rfl
  have hEmbed2 : ∀ (z : ℝ) (p : ℝ × ℝ), (embedXYAtZ z p) 2 = z := fun _ _ => rfl
  have hProjEmbed : ∀ (z : ℝ) (p : ℝ × ℝ), projXY (embedXYAtZ z p) = p := by
    intro z p; ext <;> rfl

  have hContEmbed : ∀ z : ℝ, Continuous (embedXYAtZ z) := by
    intro z
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  have hFinHull : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {m : ℕ} (g : Fin m → E)
      {y : E}, y ∈ convexHull ℝ (Set.range g) →
      ∃ w : Fin m → ℝ, (∀ k : Fin m, 0 ≤ w k) ∧ (∑ k : Fin m, w k = 1) ∧
        y = ∑ k : Fin m, w k • g k := by
    intro E _ _ m g y hy
    let B : Set E := {z : E | ∃ w : Fin m → ℝ, (∀ k : Fin m, 0 ≤ w k) ∧
      (∑ k : Fin m, w k = 1) ∧ z = ∑ k : Fin m, w k • g k}
    have hSub : Set.range g ⊆ B := by
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k 1, fun j => ?_, ?_, ?_⟩
      · by_cases hjk : j = k <;> simp [hjk]
      · simp
      · simp [Pi.single_apply]
    have hConv : Convex ℝ B := by
      rintro z₁ ⟨w₁, hw₁, hs₁, rfl⟩ z₂ ⟨w₂, hw₂, hs₂, rfl⟩ α β hα hβ hαβ
      refine ⟨fun k => α * w₁ k + β * w₂ k,
        fun k => add_nonneg (mul_nonneg hα (hw₁ k)) (mul_nonneg hβ (hw₂ k)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂, mul_one, hαβ]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hSub hConv hy

  have hHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v₀ v₁ v₂ : E)
      {y : E}, y ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) →
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        y = w₀ • v₀ + w₁ • v₁ + w₂ • v₂ := by
    intro E _ _ v₀ v₁ v₂ y hy
    have hSub : ({v₀, v₁, v₂} : Set E) ⊆ Set.range ![v₀, v₁, v₂] := by
      rintro _ (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    obtain ⟨w, hw, hsum, rfl⟩ := hFinHull ![v₀, v₁, v₂] (convexHull_mono hSub hy)
    rw [Fin.sum_univ_three] at hsum ⊢
    exact ⟨w 0, w 1, w 2, hw 0, hw 1, hw 2, hsum, by abel⟩

  have hMemHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v₀ v₁ v₂ : E)
      (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • v₀ + w₁ • v₁ + w₂ • v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) := by
    intro E _ _ v₀ v₁ v₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    have hmem := (convex_convexHull ℝ ({v₀, v₁, v₂} : Set E)).sum_mem
      (t := (Finset.univ : Finset (Fin 3))) (w := ![w₀, w₁, w₂]) (z := ![v₀, v₁, v₂])
      (fun k _ => by fin_cases k <;> assumption)
      (by rw [Fin.sum_univ_three]; exact hsum)
      (fun k _ => subset_convexHull ℝ _ (by fin_cases k <;> simp))
    rw [Fin.sum_univ_three] at hmem
    simpa [add_assoc] using hmem

  have hCompSeg : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [ContinuousAdd E] [ContinuousSMul ℝ E] (u w : E), IsCompact (segment ℝ u w) := by
    intro E _ _ _ _ _ u w
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have hCompTri : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [ContinuousAdd E] [ContinuousSMul ℝ E] (v₀ v₁ v₂ : E),
      IsCompact (convexHull ℝ ({v₀, v₁, v₂} : Set E)) := by
    intro E _ _ _ _ _ v₀ v₁ v₂
    let f : ℝ × ℝ → E := fun p =>
      (1 - p.1) • v₀ + (p.1 * (1 - p.2)) • v₁ + (p.1 * p.2) • v₂
    have hContF : Continuous f :=
      (((continuous_const.sub continuous_fst).smul continuous_const).add
        ((continuous_fst.mul (continuous_const.sub continuous_snd)).smul continuous_const)).add
        ((continuous_fst.mul continuous_snd).smul continuous_const)
    have hEqImg : convexHull ℝ ({v₀, v₁, v₂} : Set E) =
        f '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      apply Set.Subset.antisymm
      · intro y hy
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ := hHull3 v₀ v₁ v₂ hy
        by_cases ht0 : w₁ + w₂ = 0
        · have hw₁0 : w₁ = 0 := by linarith
          have hw₂0 : w₂ = 0 := by linarith
          have hw₀1 : w₀ = 1 := by linarith
          refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
          dsimp only [f]
          rw [hw₀1, hw₁0, hw₂0]; simp
        · have ht_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm ht0)
          let t_p : ℝ := w₁ + w₂
          let s_p : ℝ := w₂ / t_p
          have ht_le1 : t_p ≤ 1 := by dsimp only [t_p]; linarith
          have hs_nn : 0 ≤ s_p := div_nonneg hw₂ (le_of_lt ht_pos)
          have hs_le1 : s_p ≤ 1 := by
            dsimp only [s_p, t_p]; rw [div_le_one ht_pos]; linarith
          refine ⟨(t_p, s_p), ⟨⟨le_of_lt ht_pos, ht_le1⟩, ⟨hs_nn, hs_le1⟩⟩, ?_⟩
          dsimp only [f]
          have hc0 : 1 - t_p = w₀ := by dsimp only [t_p]; linarith
          have hc1 : t_p * (1 - s_p) = w₁ := by
            dsimp only [t_p, s_p]; field_simp [ht0]; ring
          have hc2 : t_p * s_p = w₂ := by
            dsimp only [t_p, s_p]; field_simp [ht0]
          rw [hc0, hc1, hc2]
      · rintro _ ⟨⟨t_p, s_p⟩, ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩, rfl⟩
        exact hMemHull3 v₀ v₁ v₂ (1 - t_p) (t_p * (1 - s_p)) (t_p * s_p)
          (by linarith) (mul_nonneg ht0 (by linarith)) (mul_nonneg ht0 hs0) (by ring)
    rw [hEqImg]
    exact (isCompact_Icc.prod isCompact_Icc).image hContF

  have hPermDet : ∀ (u₁ u₂ u₃ q₁ q₂ q₃ : ℝ × ℝ),
      0 < det2D (u₂ - u₁) (u₃ - u₁) →
      q₁ ∈ ({u₁, u₂, u₃} : Set (ℝ × ℝ)) →
      q₂ ∈ ({u₁, u₂, u₃} : Set (ℝ × ℝ)) →
      q₃ ∈ ({u₁, u₂, u₃} : Set (ℝ × ℝ)) →
      q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      |det2D (q₂ - q₁) (q₃ - q₁)| = det2D (u₂ - u₁) (u₃ - u₁) := by
    intro u₁ u₂ u₃ q₁ q₂ q₃ hdet hq₁ hq₂ hq₃ h12 h13 h23
    have hProd : (((q₂.1 - q₁.1) * (q₃.2 - q₁.2) - (q₂.2 - q₁.2) * (q₃.1 - q₁.1)) -
          ((u₂.1 - u₁.1) * (u₃.2 - u₁.2) - (u₂.2 - u₁.2) * (u₃.1 - u₁.1))) *
        (((q₂.1 - q₁.1) * (q₃.2 - q₁.2) - (q₂.2 - q₁.2) * (q₃.1 - q₁.1)) +
          ((u₂.1 - u₁.1) * (u₃.2 - u₁.2) - (u₂.2 - u₁.2) * (u₃.1 - u₁.1))) = 0 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq₁ hq₂ hq₃
      rcases hq₁ with rfl | rfl | rfl <;>
        rcases hq₂ with rfl | rfl | rfl <;>
        rcases hq₃ with rfl | rfl | rfl <;>
        first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23 | ring
    have hProd' : (det2D (q₂ - q₁) (q₃ - q₁) - det2D (u₂ - u₁) (u₃ - u₁)) *
        (det2D (q₂ - q₁) (q₃ - q₁) + det2D (u₂ - u₁) (u₃ - u₁)) = 0 := hProd
    rcases mul_eq_zero.mp hProd' with hSub | hAdd
    · rw [sub_eq_zero.mp hSub, abs_of_pos hdet]
    · have hNeg : det2D (q₂ - q₁) (q₃ - q₁) = -det2D (u₂ - u₁) (u₃ - u₁) := by linarith
      rw [hNeg, abs_neg, abs_of_pos hdet]

  have hTri2DVertsNe : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2 := by
    intro T hdet
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at hdet; dsimp [det2D] at hdet; linarith
    · rw [h] at hdet; dsimp [det2D] at hdet; linarith
    · rw [h] at hdet
      have hz : det2D (T.2.2 - T.1) (T.2.2 - T.1) = 0 := by dsimp [det2D]; ring
      linarith

  have hZeroNotSeg : ∀ (v₁ v₂ : ℝ × ℝ), det2D v₁ v₂ ≠ 0 → (0, 0) ∉ segment ℝ v₁ v₂ := by
    intro v₁ v₂ hdet hmem
    rw [segment_eq_image₂] at hmem
    rcases hmem with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hcomb⟩
    dsimp only at hαβ hcomb
    have hc1 : α * v₁.1 + β * v₂.1 = 0 := congrArg Prod.fst hcomb
    have hc2 : α * v₁.2 + β * v₂.2 = 0 := congrArg Prod.snd hcomb
    have hβdet : β * det2D v₁ v₂ = 0 := by
      dsimp [det2D]
      linear_combination v₁.1 * hc2 - v₁.2 * hc1
    have hβ0 : β = 0 := (mul_eq_zero.mp hβdet).resolve_right hdet
    have hα1 : α = 1 := by linarith
    have hv1_1 : v₁.1 = 0 := by rw [hα1, hβ0] at hc1; linarith
    have hv1_2 : v₁.2 = 0 := by rw [hα1, hβ0] at hc2; linarith
    apply hdet
    dsimp [det2D]
    rw [hv1_1, hv1_2]
    ring

  have hListPosMin : ∀ {α : Type} (L : List α) (P : α → ℝ → Prop),
      (∀ u ∈ L, ∃ d : ℝ, 0 < d ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) d, P u δ) →
      ∃ d : ℝ, 0 < d ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) d, ∀ u ∈ L, P u δ := by
    intro α L P hEach
    induction L with
    | nil =>
      exact ⟨1, zero_lt_one, fun _ _ u hu => False.elim (List.not_mem_nil hu)⟩
    | cons u₀ us ih =>
      obtain ⟨d₀, hd₀, hP₀⟩ := hEach u₀ List.mem_cons_self
      obtain ⟨d₁, hd₁, hP₁⟩ := ih (fun u hu => hEach u (List.mem_cons_of_mem u₀ hu))
      refine ⟨min d₀ d₁, lt_min hd₀ hd₁, ?_⟩
      intro δ hδ u hu
      rcases List.mem_cons.mp hu with rfl | hus
      · exact hP₀ δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
      · exact hP₁ δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩ u hus

  
  have hSegRay : ∀ (u w d : ℝ × ℝ),
      (∀ v ∈ segment ℝ u w, ∀ r : ℝ, 0 ≤ r → v ≠ r • d) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ segment ℝ u w, ∀ r : ℝ, 0 ≤ r → ε ≤ ‖v - r • d‖ := by
    intro u w d hDisj
    have hCompS : IsCompact (segment ℝ u w) := hCompSeg u w
    have hNeSeg : (segment ℝ u w).Nonempty := ⟨u, left_mem_segment ℝ u w⟩
    have hSegNormBound : ∀ v ∈ segment ℝ u w, ‖v‖ ≤ max ‖u‖ ‖w‖ := by
      intro v hv
      rw [segment_eq_image₂] at hv
      rcases hv with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, rfl⟩
      dsimp only at hα hβ hαβ ⊢
      calc ‖α • u + β • w‖
          ≤ ‖α • u‖ + ‖β • w‖ := norm_add_le _ _
        _ = α * ‖u‖ + β * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * max ‖u‖ ‖w‖ + β * max ‖u‖ ‖w‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)
        _ = (α + β) * max ‖u‖ ‖w‖ := by ring
        _ = max ‖u‖ ‖w‖ := by rw [hαβ, one_mul]
    by_cases hd0 : d = (0, 0)
    · subst hd0
      obtain ⟨v₀, hv₀_mem, hMin⟩ :=
        hCompS.exists_isMinOn hNeSeg continuous_norm.continuousOn
      have hMin' : ∀ v ∈ segment ℝ u w, ‖v₀‖ ≤ ‖v‖ := isMinOn_iff.mp hMin
      have hv₀_ne : v₀ ≠ 0 := by
        have h := hDisj v₀ hv₀_mem 0 le_rfl
        simpa using h
      refine ⟨‖v₀‖, norm_pos_iff.mpr hv₀_ne, ?_⟩
      intro v hv r _
      have hr0 : r • ((0 : ℝ), (0 : ℝ)) = 0 := by ext <;> simp
      rw [hr0, sub_zero]
      exact hMin' v hv
    · have hd_ne : d ≠ 0 := hd0
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      have hd_ne_num : ‖d‖ ≠ 0 := ne_of_gt hd_pos
      let M : ℝ := max ‖u‖ ‖w‖ + 1
      have hM_ge1 : 1 ≤ M := by
        dsimp only [M]
        linarith [norm_nonneg u, le_max_left ‖u‖ ‖w‖]
      have hM_pos : 0 < M := by linarith
      let q_top : ℝ × ℝ := (M / ‖d‖) • d
      let I_d : Set (ℝ × ℝ) := segment ℝ 0 q_top
      have hCompId : IsCompact I_d := hCompSeg 0 q_top
      have hNeId : I_d.Nonempty := ⟨0, left_mem_segment ℝ 0 q_top⟩
      have hContDiff : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖p.1 - p.2‖)
          (segment ℝ u w ×ˢ I_d) :=
        (continuous_fst.sub continuous_snd).norm.continuousOn
      obtain ⟨⟨v₀, q₀⟩, ⟨hv₀_mem, hq₀_mem⟩, hMin⟩ :=
        (hCompS.prod hCompId).exists_isMinOn (hNeSeg.prod hNeId) hContDiff
      have hMin' : ∀ p ∈ segment ℝ u w ×ˢ I_d, ‖v₀ - q₀‖ ≤ ‖p.1 - p.2‖ :=
        isMinOn_iff.mp hMin
      have hvq_ne : v₀ ≠ q₀ := by
        dsimp only [I_d] at hq₀_mem
        rw [segment_eq_image'] at hq₀_mem
        rcases hq₀_mem with ⟨θ, ⟨hθ0, _⟩, rfl⟩
        dsimp only [q_top]
        rw [zero_add, sub_zero, smul_smul]
        exact hDisj v₀ hv₀_mem (θ * (M / ‖d‖))
          (mul_nonneg hθ0 (div_nonneg (le_of_lt hM_pos) (le_of_lt hd_pos)))
      let ε₀ : ℝ := ‖v₀ - q₀‖
      have hε₀_pos : 0 < ε₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hvq_ne)
      refine ⟨min ε₀ 1, lt_min hε₀_pos zero_lt_one, ?_⟩
      intro v hv r hr0
      by_cases hr_le : r ≤ M / ‖d‖
      · let θ : ℝ := r * ‖d‖ / M
        have hθ0 : 0 ≤ θ :=
          div_nonneg (mul_nonneg hr0 (le_of_lt hd_pos)) (le_of_lt hM_pos)
        have hθ1 : θ ≤ 1 := by
          dsimp only [θ]
          rw [div_le_one hM_pos]
          have h := mul_le_mul_of_nonneg_right hr_le (le_of_lt hd_pos)
          rwa [div_mul_cancel₀ _ hd_ne_num] at h
        have hrd_mem : r • d ∈ I_d := by
          dsimp only [I_d, q_top]
          rw [segment_eq_image']
          refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
          dsimp only
          rw [zero_add, sub_zero, smul_smul]
          congr 1
          dsimp only [θ]
          field_simp [hd_ne_num, ne_of_gt hM_pos]
        exact le_trans (min_le_left _ _) (hMin' (v, r • d) ⟨hv, hrd_mem⟩)
      · have hr_gt : M / ‖d‖ < r := lt_of_not_ge hr_le
        have hrd_norm : M < ‖r • d‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr0]
          have h := mul_lt_mul_of_pos_right hr_gt hd_pos
          rwa [div_mul_cancel₀ _ hd_ne_num] at h
        have hv_norm : ‖v‖ ≤ M - 1 := by
          dsimp only [M]
          linarith [hSegNormBound v hv]
        have htri : ‖r • d‖ - ‖v‖ ≤ ‖v - r • d‖ := by
          rw [norm_sub_rev]
          exact norm_sub_norm_le (r • d) v
        have h1 : 1 ≤ ‖v - r • d‖ := by linarith
        exact le_trans (min_le_right _ _) h1

  
  have hSingleKAvoid : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length)) (slopes : Fin V_2d.length → ℝ × ℝ)
      (s : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)
      (t : R3 × R3 × R3),
      0 < det2D ((eval2DTri V_2d s).2.1 - (eval2DTri V_2d s).1)
                ((eval2DTri V_2d s).2.2 - (eval2DTri V_2d s).1) →
      (∀ x ∈ surfTriHull t, x ∈ embedXYAtZ c_min '' triHull2D (eval2DTri V_2d s) →
        ∃ i : Fin V_2d.length,
          (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧
          i ∉ M_act ∧
          x = embedXYAtZ c_min (V_2d[i.val]'i.isLt) ∧
          x ∈ surfTriVerts t ∧
          ((∀ u ∈ surfTriVerts t, u ≠ x → c_min < u 2) ∨
           (∀ u ∈ surfTriVerts t, u ≠ x → u 2 < c_min) ∨
           (∃ w_seg : R3,
             surfTriHull t ∩ {y : R3 | y 2 = c_min} = segment ℝ x w_seg ∧
             w_seg ≠ x ∧
             segment ℝ x w_seg ∩ (embedXYAtZ c_min '' triHull2D (eval2DTri V_2d s)) = {x}))) →
      ∃ δ_ts : ℝ, 0 < δ_ts ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_ts,
        ∀ x ∈ surfTriHull t,
          x ∉ prismHullAt c_min V_2d M_act slopes δ s ∨
          ∃ i : Fin V_2d.length,
            (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧ i ∉ M_act ∧
            x = liftPtAtZ c_min V_2d M_act slopes i c_min := by
    intro c_min V_2d M_act slopes s t hDetS hLocalAvoid
    let T_s := eval2DTri V_2d s
    let E_s : Set R3 := embedXYAtZ c_min '' triHull2D T_s
    let L := liftPtAtZ c_min V_2d M_act slopes
    by_cases hInter : (surfTriHull t ∩ E_s).Nonempty
    · 
      rcases hInter with ⟨x₀, hx₀_t, hx₀_s⟩
      obtain ⟨i₀, hi₀_s, hi₀_inact, hx₀_eq, hx₀_vert, hCases⟩ :=
        hLocalAvoid x₀ hx₀_t hx₀_s
      let p₀ : ℝ × ℝ := V_2d[i₀.val]'i₀.isLt
      have hx₀_L : ∀ z : ℝ, L i₀ z = x₀ := by
        intro z
        dsimp only [L, liftPtAtZ]
        rw [ite_eq_right hi₀_inact]
        exact hx₀_eq.symm
      have hx₀_z : x₀ 2 = c_min := by rw [hx₀_eq]; rfl
      have hx₀_xy : projXY x₀ = p₀ := by rw [hx₀_eq]; exact hProjEmbed c_min p₀

      
      obtain ⟨a, b, hab_s, hDetAB⟩ : ∃ a b : Fin V_2d.length,
          ({s.1, s.2.1, s.2.2} : Set (Fin V_2d.length)) ⊆ {i₀, a, b} ∧
          a ∈ ({s.1, s.2.1, s.2.2} : Set (Fin V_2d.length)) ∧
          b ∈ ({s.1, s.2.1, s.2.2} : Set (Fin V_2d.length)) ∧
          0 < det2D (V_2d[a.val]'a.isLt - p₀) (V_2d[b.val]'b.isLt - p₀) := by
        rcases hi₀_s with rfl | rfl | rfl
        · refine ⟨s.2.1, s.2.2, ?_, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hDetS⟩
          rintro _ (rfl | rfl | rfl) <;> simp
        · refine ⟨s.2.2, s.1, ?_, Or.inr (Or.inr rfl), Or.inl rfl, ?_⟩
          · rintro _ (rfl | rfl | rfl) <;> simp
          · have hEq : det2D (V_2d[s.2.2.val]'s.2.2.isLt - p₀) (V_2d[s.1.val]'s.1.isLt - p₀) =
                det2D (T_s.2.1 - T_s.1) (T_s.2.2 - T_s.1) := by
              dsimp only [T_s, eval2DTri, p₀, det2D]
              simp only [Prod.fst_sub, Prod.snd_sub]; ring
            linarith
        · refine ⟨s.1, s.2.1, ?_, Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩
          · rintro _ (rfl | rfl | rfl) <;> simp
          · have hEq : det2D (V_2d[s.1.val]'s.1.isLt - p₀) (V_2d[s.2.1.val]'s.2.1.isLt - p₀) =
                det2D (T_s.2.1 - T_s.1) (T_s.2.2 - T_s.1) := by
              dsimp only [T_s, eval2DTri, p₀, det2D]
              simp only [Prod.fst_sub, Prod.snd_sub]; ring
            linarith
      rcases hDetAB with ⟨ha_mem, hb_mem, hDetAB_pos⟩
      let p_a : ℝ × ℝ := V_2d[a.val]'a.isLt
      let p_b : ℝ × ℝ := V_2d[b.val]'b.isLt
      have hp₀_memT : p₀ ∈ ({T_s.1, T_s.2.1, T_s.2.2} : Set (ℝ × ℝ)) := by
        rcases hi₀_s with rfl | rfl | rfl <;> simp [T_s, eval2DTri, p₀]
      have hpa_memT : p_a ∈ ({T_s.1, T_s.2.1, T_s.2.2} : Set (ℝ × ℝ)) := by
        rcases ha_mem with rfl | rfl | rfl <;> simp [T_s, eval2DTri, p_a]
      have hpb_memT : p_b ∈ ({T_s.1, T_s.2.1, T_s.2.2} : Set (ℝ × ℝ)) := by
        rcases hb_mem with rfl | rfl | rfl <;> simp [T_s, eval2DTri, p_b]
      have hZeroNotSigma : (0, 0) ∉ segment ℝ (p_a - p₀) (p_b - p₀) :=
        hZeroNotSeg (p_a - p₀) (p_b - p₀) (ne_of_gt hDetAB_pos)

      
      obtain ⟨u₁, u₂, hu₁_vert, hu₂_vert, hVertsSub⟩ : ∃ u₁ u₂ : R3,
          u₁ ∈ surfTriVerts t ∧ u₂ ∈ surfTriVerts t ∧
          surfTriVerts t ⊆ ({x₀, u₁, u₂} : Set R3) := by
        rcases hx₀_vert with rfl | rfl | rfl
        · refine ⟨t.2.1, t.2.2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp
        · refine ⟨t.1, t.2.2, Or.inl rfl, Or.inr (Or.inr rfl), ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp
        · refine ⟨t.1, t.2.1, Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp

      let h₁ : ℝ := u₁ 2 - c_min
      let h₂ : ℝ := u₂ 2 - c_min
      let c₁ : ℝ := if h₁ = 0 then 0 else ‖projXY (u₁ - x₀)‖ / |h₁|
      let c₂ : ℝ := if h₂ = 0 then 0 else ‖projXY (u₂ - x₀)‖ / |h₂|
      let C_t : ℝ := max c₁ c₂
      have hc₁_nn : 0 ≤ c₁ := by dsimp only [c₁]; split_ifs <;> positivity
      have hCt_nn : 0 ≤ C_t := le_trans hc₁_nn (le_max_left _ _)
      have hBound_u₁ : h₁ ≠ 0 → ‖projXY (u₁ - x₀)‖ ≤ C_t * |h₁| := by
        intro hh₁
        have hpos : 0 < |h₁| := abs_pos.mpr hh₁
        have heq : ‖projXY (u₁ - x₀)‖ = c₁ * |h₁| := by
          simp only [c₁, hh₁, ↓reduceIte, div_mul_cancel₀ _ (ne_of_gt hpos)]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (le_of_lt hpos)
      have hBound_u₂ : h₂ ≠ 0 → ‖projXY (u₂ - x₀)‖ ≤ C_t * |h₂| := by
        intro hh₂
        have hpos : 0 < |h₂| := abs_pos.mpr hh₂
        have heq : ‖projXY (u₂ - x₀)‖ = c₂ * |h₂| := by
          simp only [c₂, hh₂, ↓reduceIte, div_mul_cancel₀ _ (ne_of_gt hpos)]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (le_of_lt hpos)

      
      have hConicalPkg : ∃ d_w : ℝ × ℝ,
          (∀ v ∈ segment ℝ (p_a - p₀) (p_b - p₀), ∀ r : ℝ, 0 ≤ r → v ≠ r • d_w) ∧
          (∀ y ∈ surfTriHull t, ∃ μ : ℝ, 0 ≤ μ ∧
            ‖projXY (y - x₀) - μ • d_w‖ ≤ C_t * |y 2 - c_min|) := by
        rcases hCases with hAbove | hBelow | ⟨w_seg, hSliceEq, hw_ne, hSegInter⟩
        · 
          refine ⟨(0, 0), ?_, ?_⟩
          · intro v hv r _ hEq
            have hr0 : r • ((0 : ℝ), (0 : ℝ)) = (0, 0) := by ext <;> simp
            rw [hr0] at hEq
            exact hZeroNotSigma (hEq ▸ hv)
          · intro y hy
            obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, rfl⟩ :=
              hHull3 x₀ u₁ u₂ (convexHull_mono hVertsSub hy)
            refine ⟨0, le_rfl, ?_⟩
            have hdiff : (α₀ • x₀ + α₁ • u₁ + α₂ • u₂) - x₀ =
                α₁ • (u₁ - x₀) + α₂ • (u₂ - x₀) := by
              have hα₀' : α₀ = 1 - α₁ - α₂ := by linarith
              rw [hα₀']; module
            have hh₁_ge : 0 ≤ h₁ ∧ ‖projXY (u₁ - x₀)‖ ≤ C_t * h₁ := by
              by_cases hu1 : u₁ = x₀
              · dsimp only [h₁]
                rw [hu1, sub_self, hProjZero, norm_zero, hx₀_z, sub_self, mul_zero]
                exact ⟨le_rfl, le_rfl⟩
              · have hgt : 0 < h₁ := sub_pos.mpr (hAbove u₁ hu₁_vert hu1)
                exact ⟨le_of_lt hgt, by simpa [abs_of_pos hgt] using hBound_u₁ (ne_of_gt hgt)⟩
            have hh₂_ge : 0 ≤ h₂ ∧ ‖projXY (u₂ - x₀)‖ ≤ C_t * h₂ := by
              by_cases hu2 : u₂ = x₀
              · dsimp only [h₂]
                rw [hu2, sub_self, hProjZero, norm_zero, hx₀_z, sub_self, mul_zero]
                exact ⟨le_rfl, le_rfl⟩
              · have hgt : 0 < h₂ := sub_pos.mpr (hAbove u₂ hu₂_vert hu2)
                exact ⟨le_of_lt hgt, by simpa [abs_of_pos hgt] using hBound_u₂ (ne_of_gt hgt)⟩
            have hz_comb : (α₀ • x₀ + α₁ • u₁ + α₂ • u₂) 2 - c_min = α₁ * h₁ + α₂ * h₂ := by
              have hα₀' : α₀ = 1 - α₁ - α₂ := by linarith
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀_z, h₁, h₂, hα₀']
              ring
            have hz_nn : 0 ≤ α₁ * h₁ + α₂ * h₂ :=
              add_nonneg (mul_nonneg hα₁ hh₁_ge.1) (mul_nonneg hα₂ hh₂_ge.1)
            rw [zero_smul, sub_zero, hdiff, hProjAdd, hProjSmul, hProjSmul, hz_comb,
                abs_of_nonneg hz_nn]
            calc ‖α₁ • projXY (u₁ - x₀) + α₂ • projXY (u₂ - x₀)‖
                ≤ ‖α₁ • projXY (u₁ - x₀)‖ + ‖α₂ • projXY (u₂ - x₀)‖ := norm_add_le _ _
              _ = α₁ * ‖projXY (u₁ - x₀)‖ + α₂ * ‖projXY (u₂ - x₀)‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg hα₁, Real.norm_of_nonneg hα₂]
              _ ≤ α₁ * (C_t * h₁) + α₂ * (C_t * h₂) :=
                  add_le_add (mul_le_mul_of_nonneg_left hh₁_ge.2 hα₁)
                    (mul_le_mul_of_nonneg_left hh₂_ge.2 hα₂)
              _ = C_t * (α₁ * h₁ + α₂ * h₂) := by ring
        · 
          refine ⟨(0, 0), ?_, ?_⟩
          · intro v hv r _ hEq
            have hr0 : r • ((0 : ℝ), (0 : ℝ)) = (0, 0) := by ext <;> simp
            rw [hr0] at hEq
            exact hZeroNotSigma (hEq ▸ hv)
          · intro y hy
            obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, rfl⟩ :=
              hHull3 x₀ u₁ u₂ (convexHull_mono hVertsSub hy)
            refine ⟨0, le_rfl, ?_⟩
            have hdiff : (α₀ • x₀ + α₁ • u₁ + α₂ • u₂) - x₀ =
                α₁ • (u₁ - x₀) + α₂ • (u₂ - x₀) := by
              have hα₀' : α₀ = 1 - α₁ - α₂ := by linarith
              rw [hα₀']; module
            have hh₁_le : 0 ≤ -h₁ ∧ ‖projXY (u₁ - x₀)‖ ≤ C_t * (-h₁) := by
              by_cases hu1 : u₁ = x₀
              · dsimp only [h₁]
                rw [hu1, sub_self, hProjZero, norm_zero, hx₀_z, sub_self, neg_zero, mul_zero]
                exact ⟨le_rfl, le_rfl⟩
              · have hlt : h₁ < 0 := sub_neg.mpr (hBelow u₁ hu₁_vert hu1)
                exact ⟨by linarith, by simpa [abs_of_neg hlt] using hBound_u₁ (ne_of_lt hlt)⟩
            have hh₂_le : 0 ≤ -h₂ ∧ ‖projXY (u₂ - x₀)‖ ≤ C_t * (-h₂) := by
              by_cases hu2 : u₂ = x₀
              · dsimp only [h₂]
                rw [hu2, sub_self, hProjZero, norm_zero, hx₀_z, sub_self, neg_zero, mul_zero]
                exact ⟨le_rfl, le_rfl⟩
              · have hlt : h₂ < 0 := sub_neg.mpr (hBelow u₂ hu₂_vert hu2)
                exact ⟨by linarith, by simpa [abs_of_neg hlt] using hBound_u₂ (ne_of_lt hlt)⟩
            have hz_comb : (α₀ • x₀ + α₁ • u₁ + α₂ • u₂) 2 - c_min = -(α₁ * (-h₁) + α₂ * (-h₂)) := by
              have hα₀' : α₀ = 1 - α₁ - α₂ := by linarith
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀_z, h₁, h₂, hα₀']
              ring
            have hz_nn : 0 ≤ α₁ * (-h₁) + α₂ * (-h₂) :=
              add_nonneg (mul_nonneg hα₁ hh₁_le.1) (mul_nonneg hα₂ hh₂_le.1)
            rw [zero_smul, sub_zero, hdiff, hProjAdd, hProjSmul, hProjSmul, hz_comb,
                abs_neg, abs_of_nonneg hz_nn]
            calc ‖α₁ • projXY (u₁ - x₀) + α₂ • projXY (u₂ - x₀)‖
                ≤ ‖α₁ • projXY (u₁ - x₀)‖ + ‖α₂ • projXY (u₂ - x₀)‖ := norm_add_le _ _
              _ = α₁ * ‖projXY (u₁ - x₀)‖ + α₂ * ‖projXY (u₂ - x₀)‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg hα₁, Real.norm_of_nonneg hα₂]
              _ ≤ α₁ * (C_t * (-h₁)) + α₂ * (C_t * (-h₂)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hh₁_le.2 hα₁)
                    (mul_le_mul_of_nonneg_left hh₂_le.2 hα₂)
              _ = C_t * (α₁ * (-h₁) + α₂ * (-h₂)) := by ring
        · 
          let d_w : ℝ × ℝ := projXY (w_seg - x₀)
          have hw_mem_slice : w_seg ∈ surfTriHull t ∩ {y : R3 | y 2 = c_min} := by
            rw [hSliceEq]
            exact right_mem_segment ℝ x₀ w_seg
          have hw_z : w_seg 2 = c_min := hw_mem_slice.2
          refine ⟨d_w, ?_, ?_⟩
          · 
            intro v hv r hr0 hEq
            rcases eq_or_lt_of_le hr0 with rfl | hr_pos
            · rw [zero_smul] at hEq
              rw [hEq] at hv
              exact hZeroNotSigma hv
            · let σ : ℝ := min 1 (1 / r)
              let τ : ℝ := min r 1
              have hσ_pos : 0 < σ := lt_min zero_lt_one (one_div_pos.mpr hr_pos)
              have hσ_le1 : σ ≤ 1 := min_le_left _ _
              have hτ_pos : 0 < τ := lt_min hr_pos zero_lt_one
              have hτ_le1 : τ ≤ 1 := min_le_right _ _
              have hστ : σ * r = τ := by
                dsimp only [σ, τ]
                by_cases hr1 : r ≤ 1
                · have h1r : 1 ≤ 1 / r := (one_le_div hr_pos).mpr hr1
                  rw [min_eq_left h1r, min_eq_left hr1, one_mul]
                · have hr1' : 1 < r := lt_of_not_ge hr1
                  have h1r : 1 / r ≤ 1 := div_le_one_of_le₀ (le_of_lt hr1') (le_of_lt hr_pos)
                  rw [min_eq_right h1r, min_eq_right (le_of_lt hr1'),
                      one_div_mul_cancel (ne_of_gt hr_pos)]
              have hpv_mem : p₀ + v ∈ triHull2D T_s := by
                rw [segment_eq_image₂] at hv
                rcases hv with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, rfl⟩
                dsimp only at hα hβ hαβ ⊢
                have hcomb : p₀ + (α • (p_a - p₀) + β • (p_b - p₀)) = α • p_a + β • p_b := by
                  have hα' : α = 1 - β := by linarith
                  rw [hα']; module
                rw [hcomb]
                refine (convex_convexHull ℝ _).segment_subset
                  (subset_convexHull ℝ _ hpa_memT) (subset_convexHull ℝ _ hpb_memT) ?_
                rw [segment_eq_image₂]
                exact ⟨(α, β), ⟨hα, hβ, hαβ⟩, rfl⟩
              let p_star : ℝ × ℝ := (1 - σ) • p₀ + σ • (p₀ + v)
              have hp_star_mem : p_star ∈ triHull2D T_s := by
                refine (convex_convexHull ℝ _).segment_subset
                  (subset_convexHull ℝ _ hp₀_memT) hpv_mem ?_
                rw [segment_eq_image]
                exact ⟨σ, ⟨le_of_lt hσ_pos, hσ_le1⟩, rfl⟩
              have hp_star_eq : p_star = p₀ + τ • d_w := by
                dsimp only [p_star]
                rw [hEq, ← hστ]
                module
              let z_star : R3 := (1 - τ) • x₀ + τ • w_seg
              have hz_star_seg : z_star ∈ segment ℝ x₀ w_seg := by
                rw [segment_eq_image]
                exact ⟨τ, ⟨le_of_lt hτ_pos, hτ_le1⟩, rfl⟩
              have hz_star_embed : z_star = embedXYAtZ c_min p_star := by
                rw [hp_star_eq]
                ext idx
                fin_cases idx
                · change (1 - τ) * x₀ 0 + τ * w_seg 0 = p₀.1 + τ * (w_seg 0 - x₀ 0)
                  have hx0_0 : x₀ 0 = p₀.1 := congrArg Prod.fst hx₀_xy
                  rw [hx0_0]; ring
                · change (1 - τ) * x₀ 1 + τ * w_seg 1 = p₀.2 + τ * (w_seg 1 - x₀ 1)
                  have hx0_1 : x₀ 1 = p₀.2 := congrArg Prod.snd hx₀_xy
                  rw [hx0_1]; ring
                · change (1 - τ) * x₀ 2 + τ * w_seg 2 = c_min
                  rw [hx₀_z, hw_z]; ring
              have hz_star_Es : z_star ∈ E_s := by
                rw [hz_star_embed]
                exact Set.mem_image_of_mem _ hp_star_mem
              have hz_eq_x0 : z_star = x₀ := by
                have hmem : z_star ∈ segment ℝ x₀ w_seg ∩ E_s := ⟨hz_star_seg, hz_star_Es⟩
                rwa [hSegInter, Set.mem_singleton_iff] at hmem
              have hτ_zero : τ • (w_seg - x₀) = 0 := by
                calc τ • (w_seg - x₀) = z_star - x₀ := by dsimp only [z_star]; module
                  _ = 0 := sub_eq_zero.mpr hz_eq_x0
              exact hw_ne (sub_eq_zero.mp ((smul_eq_zero.mp hτ_zero).resolve_left (ne_of_gt hτ_pos)))
          · 
            have hNoSameSign : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ¬ (0 < σ * h₁ ∧ 0 < σ * h₂) := by
              rintro σ - ⟨hg₁, hg₂⟩
              obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, hw_comb⟩ :=
                hHull3 x₀ u₁ u₂ (convexHull_mono hVertsSub hw_mem_slice.1)
              have hw_z_comb : w_seg 2 - c_min = β₁ * h₁ + β₂ * h₂ := by
                have hβ₀' : β₀ = 1 - β₁ - β₂ := by linarith
                rw [hw_comb]
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀_z, h₁, h₂, hβ₀']
                ring
              have hsum0 : β₁ * (σ * h₁) + β₂ * (σ * h₂) = 0 := by
                have h0 : w_seg 2 - c_min = 0 := by linarith [hw_z]
                linear_combination σ * (hw_z_comb.symm.trans h0)
              have hβ₁_0 : β₁ = 0 := by nlinarith
              have hβ₂_0 : β₂ = 0 := by nlinarith
              have hβ₀_1 : β₀ = 1 := by linarith
              apply hw_ne
              rw [hw_comb, hβ₀_1, hβ₁_0, hβ₂_0]
              simp
            
            have hSignedRay : ∀ (u_a u_b : R3) (α_a α_b σ : ℝ),
                u_a ∈ surfTriVerts t → u_b ∈ surfTriVerts t →
                (u_b 2 - c_min ≠ 0 → ‖projXY (u_b - x₀)‖ ≤ C_t * |u_b 2 - c_min|) →
                (σ = 1 ∨ σ = -1) →
                0 ≤ α_a → 0 ≤ α_b →
                σ * (u_a 2 - c_min) ≤ 0 →
                0 < σ * (u_b 2 - c_min) →
                0 < α_a * (σ * (u_a 2 - c_min)) + α_b * (σ * (u_b 2 - c_min)) →
                ∀ y : R3, y - x₀ = α_a • (u_a - x₀) + α_b • (u_b - x₀) →
                ∃ μ : ℝ, 0 ≤ μ ∧ ‖projXY (y - x₀) - μ • d_w‖ ≤ C_t * |y 2 - c_min| := by
              intro u_a u_b α_a α_b σ hua hub hBoundB hσ hαa hαb hga hgb hgy y hy_diff
              let g_a : ℝ := σ * (u_a 2 - c_min)
              let g_b : ℝ := σ * (u_b 2 - c_min)
              let g_y : ℝ := α_a * g_a + α_b * g_b
              have hgba_pos : 0 < g_b - g_a := by dsimp only [g_a, g_b]; linarith
              have hgba_ne : g_b - g_a ≠ 0 := ne_of_gt hgba_pos
              have hgb_pos : 0 < g_b := hgb
              have hgb_ne : g_b ≠ 0 := ne_of_gt hgb_pos
              have hgy_pos : 0 < g_y := hgy
              have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
              have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
              let w_qa : ℝ := g_b / (g_b - g_a)
              let w_qb : ℝ := (-g_a) / (g_b - g_a)
              have hwqa_nn : 0 ≤ w_qa := div_nonneg (le_of_lt hgb_pos) (le_of_lt hgba_pos)
              have hwqb_nn : 0 ≤ w_qb := div_nonneg (by dsimp only [g_a]; linarith) (le_of_lt hgba_pos)
              have hwq_sum : w_qa + w_qb = 1 := by
                dsimp only [w_qa, w_qb]; field_simp [hgba_ne]; ring
              let q₀ : R3 := w_qa • u_a + w_qb • u_b
              have hq₀_hull : q₀ ∈ surfTriHull t := by
                refine (convex_convexHull ℝ _).segment_subset
                  (subset_convexHull ℝ _ hua) (subset_convexHull ℝ _ hub) ?_
                rw [segment_eq_image₂]
                exact ⟨(w_qa, w_qb), ⟨hwqa_nn, hwqb_nn, hwq_sum⟩, rfl⟩
              have hq₀_z : q₀ 2 = c_min := by
                have hcomb_g : w_qa * g_a + w_qb * g_b = 0 := by
                  dsimp only [w_qa, w_qb]; field_simp [hgba_ne]; ring
                have hq0_2 : q₀ 2 = w_qa * u_a 2 + w_qb * u_b 2 := by
                  dsimp only [q₀]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                have hqz_comb : σ * (q₀ 2 - c_min) = w_qa * g_a + w_qb * g_b := by
                  calc σ * (q₀ 2 - c_min)
                      = σ * (w_qa * u_a 2 + w_qb * u_b 2 - (w_qa + w_qb) * c_min) := by
                          rw [hq0_2, hwq_sum, one_mul]
                    _ = w_qa * g_a + w_qb * g_b := by dsimp only [g_a, g_b]; ring
                rw [hcomb_g] at hqz_comb
                linarith [(mul_eq_zero.mp hqz_comb).resolve_left hσ_ne]
              have hq₀_seg : q₀ ∈ segment ℝ x₀ w_seg := by
                rw [← hSliceEq]
                exact ⟨hq₀_hull, hq₀_z⟩
              rw [segment_eq_image'] at hq₀_seg
              rcases hq₀_seg with ⟨θ₀, ⟨hθ₀_nn, _⟩, hq₀_eq⟩
              dsimp only at hq₀_eq
              have hq₀_diff : q₀ - x₀ = θ₀ • (w_seg - x₀) := by
                rw [← hq₀_eq]; abel
              let r_q : ℝ := α_a * ((g_b - g_a) / g_b)
              have hrq_nn : 0 ≤ r_q :=
                mul_nonneg hαa (div_nonneg (le_of_lt hgba_pos) (le_of_lt hgb_pos))
              let μ : ℝ := r_q * θ₀
              have hμ_nn : 0 ≤ μ := mul_nonneg hrq_nn hθ₀_nn
              have hVecId : (y - x₀) - μ • (w_seg - x₀) = (g_y / g_b) • (u_b - x₀) := by
                have hq₀_sub : q₀ - x₀ = w_qa • (u_a - x₀) + w_qb • (u_b - x₀) := by
                  dsimp only [q₀]
                  have hwqa' : w_qa = 1 - w_qb := by linarith
                  rw [hwqa']; module
                have hc_a : r_q * w_qa = α_a := by
                  dsimp only [r_q, w_qa]; field_simp [hgb_ne, hgba_ne]
                have hc_b : r_q * w_qb + g_y / g_b = α_b := by
                  dsimp only [r_q, w_qb, g_y]; field_simp [hgb_ne, hgba_ne]; ring
                calc (y - x₀) - μ • (w_seg - x₀)
                    = (α_a • (u_a - x₀) + α_b • (u_b - x₀)) - r_q • (θ₀ • (w_seg - x₀)) := by
                        rw [hy_diff]; dsimp only [μ]; rw [mul_smul]
                  _ = (α_a • (u_a - x₀) + α_b • (u_b - x₀)) - r_q • (w_qa • (u_a - x₀) + w_qb • (u_b - x₀)) := by
                        rw [← hq₀_diff, hq₀_sub]
                  _ = (α_a - r_q * w_qa) • (u_a - x₀) + (α_b - r_q * w_qb) • (u_b - x₀) := by module
                  _ = (g_y / g_b) • (u_b - x₀) := by
                        rw [hc_a, sub_self, zero_smul, zero_add, show α_b - r_q * w_qb = g_y / g_b by linarith [hc_b]]
              have hy_z_eq : σ * (y 2 - c_min) = g_y := by
                have hz2 : (y - x₀) 2 = α_a * (u_a 2 - x₀ 2) + α_b * (u_b 2 - x₀ 2) := by
                  rw [hy_diff]
                  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                simp only [PiLp.sub_apply, hx₀_z] at hz2
                dsimp only [g_y, g_a, g_b]
                linear_combination σ * hz2
              have hgy_abs : g_y = |y 2 - c_min| := by
                calc g_y = |g_y| := (abs_of_pos hgy_pos).symm
                  _ = |σ * (y 2 - c_min)| := by rw [hy_z_eq]
                  _ = |σ| * |y 2 - c_min| := abs_mul _ _
                  _ = |y 2 - c_min| := by rw [hσ_abs, one_mul]
              have hgb_abs : g_b = |u_b 2 - c_min| := by
                calc g_b = |g_b| := (abs_of_pos hgb_pos).symm
                  _ = |σ * (u_b 2 - c_min)| := rfl
                  _ = |σ| * |u_b 2 - c_min| := abs_mul _ _
                  _ = |u_b 2 - c_min| := by rw [hσ_abs, one_mul]
              have hub_ne : u_b 2 - c_min ≠ 0 := fun h0 => by
                dsimp only [g_b] at hgb_pos; rw [h0, mul_zero] at hgb_pos; linarith
              refine ⟨μ, hμ_nn, ?_⟩
              have hproj_eq : projXY (y - x₀) - μ • d_w = (g_y / g_b) • projXY (u_b - x₀) := by
                dsimp only [d_w]
                rw [← hProjSmul, ← hProjSub, hVecId, hProjSmul]
              rw [hproj_eq, norm_smul,
                  Real.norm_of_nonneg (div_nonneg (le_of_lt hgy_pos) (le_of_lt hgb_pos)),
                  hgy_abs, hgb_abs]
              have hpos_ub : 0 < |u_b 2 - c_min| := abs_pos.mpr hub_ne
              calc (|y 2 - c_min| / |u_b 2 - c_min|) * ‖projXY (u_b - x₀)‖
                  ≤ (|y 2 - c_min| / |u_b 2 - c_min|) * (C_t * |u_b 2 - c_min|) :=
                    mul_le_mul_of_nonneg_left (hBoundB hub_ne) (div_nonneg (abs_nonneg _) (le_of_lt hpos_ub))
                _ = C_t * |y 2 - c_min| := by field_simp [ne_of_gt hpos_ub]

            intro y hy
            obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hy_eq⟩ :=
              hHull3 x₀ u₁ u₂ (convexHull_mono hVertsSub hy)
            have hy_diff : y - x₀ = α₁ • (u₁ - x₀) + α₂ • (u₂ - x₀) := by
              have hα₀' : α₀ = 1 - α₁ - α₂ := by linarith
              rw [hy_eq, hα₀']; module
            have hy_z : y 2 - c_min = α₁ * h₁ + α₂ * h₂ := by
              have h : (y - x₀) 2 = α₁ * (u₁ 2 - x₀ 2) + α₂ * (u₂ 2 - x₀ 2) := by
                rw [hy_diff]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              simpa [PiLp.sub_apply, hx₀_z, h₁, h₂] using h
            rcases lt_trichotomy (y 2 - c_min) 0 with hz_neg | hz_zero | hz_pos
            · 
              have hgy : 0 < α₁ * ((-1 : ℝ) * h₁) + α₂ * ((-1 : ℝ) * h₂) := by linarith [hy_z]
              have hno := hNoSameSign (-1) (Or.inr rfl)
              by_cases hg₂ : 0 < (-1 : ℝ) * h₂
              · have hg₁ : (-1 : ℝ) * h₁ ≤ 0 := le_of_not_gt fun hg₁ => hno ⟨hg₁, hg₂⟩
                exact hSignedRay u₁ u₂ α₁ α₂ (-1) hu₁_vert hu₂_vert hBound_u₂
                  (Or.inr rfl) hα₁ hα₂ hg₁ hg₂ hgy y hy_diff
              · have hg₂_le : (-1 : ℝ) * h₂ ≤ 0 := le_of_not_gt hg₂
                have hg₁ : 0 < (-1 : ℝ) * h₁ := by
                  by_contra hg₁_not
                  have hg₁_le : (-1 : ℝ) * h₁ ≤ 0 := le_of_not_gt hg₁_not
                  nlinarith
                exact hSignedRay u₂ u₁ α₂ α₁ (-1) hu₂_vert hu₁_vert hBound_u₁
                  (Or.inr rfl) hα₂ hα₁ hg₂_le hg₁ (by linarith) y
                  (by rw [hy_diff, add_comm])
            · 
              have hy_seg : y ∈ segment ℝ x₀ w_seg := by
                rw [← hSliceEq]
                exact ⟨hy, show y 2 = c_min by linarith⟩
              rw [segment_eq_image'] at hy_seg
              rcases hy_seg with ⟨μ, ⟨hμ_nn, _⟩, hy_seg_eq⟩
              dsimp only at hy_seg_eq
              refine ⟨μ, hμ_nn, ?_⟩
              have hsub : y - x₀ = μ • (w_seg - x₀) := by
                rw [← hy_seg_eq]; abel
              rw [hsub, hProjSmul, sub_self, norm_zero, hz_zero, abs_zero, mul_zero]
            · 
              have hgy : 0 < α₁ * ((1 : ℝ) * h₁) + α₂ * ((1 : ℝ) * h₂) := by linarith [hy_z]
              have hno := hNoSameSign 1 (Or.inl rfl)
              by_cases hg₂ : 0 < (1 : ℝ) * h₂
              · have hg₁ : (1 : ℝ) * h₁ ≤ 0 := le_of_not_gt fun hg₁ => hno ⟨hg₁, hg₂⟩
                exact hSignedRay u₁ u₂ α₁ α₂ 1 hu₁_vert hu₂_vert hBound_u₂
                  (Or.inl rfl) hα₁ hα₂ hg₁ hg₂ hgy y hy_diff
              · have hg₂_le : (1 : ℝ) * h₂ ≤ 0 := le_of_not_gt hg₂
                have hg₁ : 0 < (1 : ℝ) * h₁ := by
                  by_contra hg₁_not
                  have hg₁_le : (1 : ℝ) * h₁ ≤ 0 := le_of_not_gt hg₁_not
                  nlinarith
                exact hSignedRay u₂ u₁ α₂ α₁ 1 hu₂_vert hu₁_vert hBound_u₁
                  (Or.inl rfl) hα₂ hα₁ hg₂_le hg₁ (by linarith) y
                  (by rw [hy_diff, add_comm])

      obtain ⟨d_w, hDisjRay, hLipRay⟩ := hConicalPkg
      obtain ⟨ε_ray, hε_pos, hSepRay⟩ := hSegRay (p_a - p₀) (p_b - p₀) d_w hDisjRay
      let S_max : ℝ := max ‖slopes a‖ ‖slopes b‖
      have hSmax_nn : 0 ≤ S_max := le_trans (norm_nonneg _) (le_max_left _ _)
      let δ_ts : ℝ := ε_ray / (2 * (S_max + C_t + 1))
      have hDen_pos : 0 < 2 * (S_max + C_t + 1) := by linarith
      have hδ_ts_pos : 0 < δ_ts := div_pos hε_pos hDen_pos
      refine ⟨δ_ts, hδ_ts_pos, ?_⟩
      intro δ hδ y hy_t
      by_cases hy_p : y ∈ prismHullAt c_min V_2d M_act slopes δ s
      · 
        have hδ_pos : 0 < δ := hδ.1
        let g5 : Fin 5 → R3 :=
          ![x₀, L a (c_min - 2 * δ), L a (c_min + 2 * δ),
                L b (c_min - 2 * δ), L b (c_min + 2 * δ)]
        have hSub5 : ({L s.1 (c_min - 2 * δ), L s.1 (c_min + 2 * δ),
                       L s.2.1 (c_min - 2 * δ), L s.2.1 (c_min + 2 * δ),
                       L s.2.2 (c_min - 2 * δ), L s.2.2 (c_min + 2 * δ)} : Set R3) ⊆
            Set.range g5 := by
          have hVertIn5 : ∀ j ∈ ({s.1, s.2.1, s.2.2} : Set (Fin V_2d.length)),
              L j (c_min - 2 * δ) ∈ Set.range g5 ∧ L j (c_min + 2 * δ) ∈ Set.range g5 := by
            intro j hj
            rcases hab_s hj with rfl | rfl | rfl
            · exact ⟨⟨0, (hx₀_L _).symm⟩, ⟨0, (hx₀_L _).symm⟩⟩
            · exact ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩
            · exact ⟨⟨3, rfl⟩, ⟨4, rfl⟩⟩
          rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact (hVertIn5 s.1 (Or.inl rfl)).1
          · exact (hVertIn5 s.1 (Or.inl rfl)).2
          · exact (hVertIn5 s.2.1 (Or.inr (Or.inl rfl))).1
          · exact (hVertIn5 s.2.1 (Or.inr (Or.inl rfl))).2
          · exact (hVertIn5 s.2.2 (Or.inr (Or.inr rfl))).1
          · exact (hVertIn5 s.2.2 (Or.inr (Or.inr rfl))).2
        obtain ⟨β, hβ_nn, hβ_sum, hy_sum⟩ := hFinHull g5 (convexHull_mono hSub5 hy_p)
        let W_a : ℝ := β 1 + β 2
        let W_b : ℝ := β 3 + β 4
        let W : ℝ := W_a + W_b
        have hWa_nn : 0 ≤ W_a := add_nonneg (hβ_nn 1) (hβ_nn 2)
        have hWb_nn : 0 ≤ W_b := add_nonneg (hβ_nn 3) (hβ_nn 4)
        have hW_nn : 0 ≤ W := add_nonneg hWa_nn hWb_nn
        have hβ5_sum : β 0 + β 1 + β 2 + β 3 + β 4 = 1 := by
          simpa [Fin.sum_univ_five, add_assoc] using hβ_sum
        have hy_expand : y = β 0 • x₀ + β 1 • L a (c_min - 2 * δ) +
            β 2 • L a (c_min + 2 * δ) + β 3 • L b (c_min - 2 * δ) +
            β 4 • L b (c_min + 2 * δ) := by
          rw [hy_sum, Fin.sum_univ_five]
          dsimp only [g5]
          simp [add_assoc]
        rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
        · 
          right
          refine ⟨i₀, hi₀_s, hi₀_inact, ?_⟩
          have h1 : β 1 = 0 := by linarith [hβ_nn 1, hβ_nn 2, hβ_nn 3, hβ_nn 4]
          have h2 : β 2 = 0 := by linarith [hβ_nn 1, hβ_nn 2, hβ_nn 3, hβ_nn 4]
          have h3 : β 3 = 0 := by linarith [hβ_nn 1, hβ_nn 2, hβ_nn 3, hβ_nn 4]
          have h4 : β 4 = 0 := by linarith [hβ_nn 1, hβ_nn 2, hβ_nn 3, hβ_nn 4]
          have h0 : β 0 = 1 := by linarith
          rw [hy_expand, h0, h1, h2, h3, h4, ← hx₀_L c_min]
          simp [L]
        · 
          exfalso
          have hW_ne : W ≠ 0 := ne_of_gt hW_pos
          have hy_sub : y - x₀ =
              β 1 • (L a (c_min - 2 * δ) - x₀) +
              β 2 • (L a (c_min + 2 * δ) - x₀) +
              β 3 • (L b (c_min - 2 * δ) - x₀) +
              β 4 • (L b (c_min + 2 * δ) - x₀) := by
            have h0 : β 0 = 1 - β 1 - β 2 - β 3 - β 4 := by linarith
            rw [hy_expand, h0]; module
          have hPillarStep : ∀ (j : Fin V_2d.length) (ε_z : ℝ),
              |ε_z| = 2 * δ → ‖slopes j‖ ≤ S_max →
              |(L j (c_min + ε_z) - x₀) 2| ≤ 2 * δ ∧
              ‖projXY (L j (c_min + ε_z) - x₀) - (V_2d[j.val]'j.isLt - p₀)‖ ≤ 2 * δ * S_max := by
            intro j ε_z hε_abs hsl_le
            by_cases hj : j ∈ M_act
            · have hz2 : (L j (c_min + ε_z) - x₀) 2 = ε_z := by
                simp only [L, liftPtAtZ, hj, ↓reduceIte]
                change (c_min + ε_z) - x₀ 2 = ε_z
                rw [hx₀_z]; ring
              have hxy : projXY (L j (c_min + ε_z) - x₀) - (V_2d[j.val]'j.isLt - p₀) =
                  ε_z • slopes j := by
                rw [hProjSub, hx₀_xy]
                simp only [L, liftPtAtZ, hj, ↓reduceIte]
                ext
                · change ((V_2d[j.val]'j.isLt).1 + ((c_min + ε_z) - c_min) * (slopes j).1 - p₀.1) -
                      ((V_2d[j.val]'j.isLt).1 - p₀.1) = ε_z * (slopes j).1
                  ring
                · change ((V_2d[j.val]'j.isLt).2 + ((c_min + ε_z) - c_min) * (slopes j).2 - p₀.2) -
                      ((V_2d[j.val]'j.isLt).2 - p₀.2) = ε_z * (slopes j).2
                  ring
              refine ⟨by rw [hz2, hε_abs], ?_⟩
              rw [hxy, norm_smul, Real.norm_eq_abs, hε_abs]
              exact mul_le_mul_of_nonneg_left hsl_le (by linarith)
            · have hz2 : (L j (c_min + ε_z) - x₀) 2 = 0 := by
                simp only [L, liftPtAtZ, hj, ↓reduceIte]
                change c_min - x₀ 2 = 0
                rw [hx₀_z, sub_self]
              have hxy : projXY (L j (c_min + ε_z) - x₀) - (V_2d[j.val]'j.isLt - p₀) = 0 := by
                rw [hProjSub, hx₀_xy]
                simp only [L, liftPtAtZ, hj, ↓reduceIte, hProjEmbed, sub_self]
              exact ⟨by rw [hz2, abs_zero]; linarith,
                     by rw [hxy, norm_zero]; positivity⟩
          have habs_m : |-2 * δ| = 2 * δ := by rw [neg_mul, abs_neg, abs_of_pos (by linarith)]
          have habs_p : |2 * δ| = 2 * δ := abs_of_pos (by linarith)
          have h1 := hPillarStep a (-2 * δ) habs_m (le_max_left _ _)
          have h2 := hPillarStep a (2 * δ) habs_p (le_max_left _ _)
          have h3 := hPillarStep b (-2 * δ) habs_m (le_max_right _ _)
          have h4 := hPillarStep b (2 * δ) habs_p (le_max_right _ _)
          have heq_m : c_min - 2 * δ = c_min + (-2 * δ) := by ring
          rw [← heq_m] at h1 h3
          have hz_bound : |y 2 - c_min| ≤ 2 * δ * W := by
            have hz_eq : y 2 - c_min =
                β 1 * (L a (c_min - 2 * δ) - x₀) 2 +
                β 2 * (L a (c_min + 2 * δ) - x₀) 2 +
                β 3 * (L b (c_min - 2 * δ) - x₀) 2 +
                β 4 * (L b (c_min + 2 * δ) - x₀) 2 := by
              have h := congrArg (fun q : R3 => q 2) hy_sub
              simpa [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀_z,
                add_assoc] using h
            have h1b := abs_le.mp h1.1
            have h2b := abs_le.mp h2.1
            have h3b := abs_le.mp h3.1
            have h4b := abs_le.mp h4.1
            rw [hz_eq, abs_le]
            dsimp only [W, W_a, W_b]
            exact ⟨by nlinarith [hβ_nn 1, hβ_nn 2, hβ_nn 3, hβ_nn 4],
                   by nlinarith [hβ_nn 1, hβ_nn 2, hβ_nn 3, hβ_nn 4]⟩
          let v : ℝ × ℝ := (W_a / W) • (p_a - p₀) + (W_b / W) • (p_b - p₀)
          have hv_seg : v ∈ segment ℝ (p_a - p₀) (p_b - p₀) := by
            rw [segment_eq_image₂]
            refine ⟨(W_a / W, W_b / W),
              ⟨div_nonneg hWa_nn (le_of_lt hW_pos), div_nonneg hWb_nn (le_of_lt hW_pos), ?_⟩, rfl⟩
            rw [← add_div, show W_a + W_b = W from rfl, div_self hW_ne]
          let η₁ : ℝ × ℝ := projXY (L a (c_min - 2 * δ) - x₀) - (p_a - p₀)
          let η₂ : ℝ × ℝ := projXY (L a (c_min + 2 * δ) - x₀) - (p_a - p₀)
          let η₃ : ℝ × ℝ := projXY (L b (c_min - 2 * δ) - x₀) - (p_b - p₀)
          let η₄ : ℝ × ℝ := projXY (L b (c_min + 2 * δ) - x₀) - (p_b - p₀)
          have hxy_decomp : v - W⁻¹ • projXY (y - x₀) =
              -((β 1 / W) • η₁ + (β 2 / W) • η₂ + (β 3 / W) • η₃ + (β 4 / W) • η₄) := by
            have hp_eq : projXY (y - x₀) =
                W_a • (p_a - p₀) + W_b • (p_b - p₀) +
                (β 1 • η₁ + β 2 • η₂ + β 3 • η₃ + β 4 • η₄) := by
              rw [hy_sub]
              simp only [hProjAdd, hProjSmul, η₁, η₂, η₃, η₄, W_a, W_b]
              module
            rw [hp_eq]
            dsimp only [v]
            simp only [div_eq_inv_mul, mul_comm W⁻¹]
            ext <;> simp [W_a, W_b] <;> field_simp [hW_ne] <;> ring
          have hη_bound : ‖v - W⁻¹ • projXY (y - x₀)‖ ≤ 2 * δ * S_max := by
            rw [hxy_decomp, norm_neg]
            have hb1 : 0 ≤ β 1 / W := div_nonneg (hβ_nn 1) (le_of_lt hW_pos)
            have hb2 : 0 ≤ β 2 / W := div_nonneg (hβ_nn 2) (le_of_lt hW_pos)
            have hb3 : 0 ≤ β 3 / W := div_nonneg (hβ_nn 3) (le_of_lt hW_pos)
            have hb4 : 0 ≤ β 4 / W := div_nonneg (hβ_nn 4) (le_of_lt hW_pos)
            have htri4 : ‖(β 1 / W) • η₁ + (β 2 / W) • η₂ + (β 3 / W) • η₃ + (β 4 / W) • η₄‖ ≤
                (β 1 / W) * ‖η₁‖ + (β 2 / W) * ‖η₂‖ + (β 3 / W) * ‖η₃‖ + (β 4 / W) * ‖η₄‖ := by
              calc ‖(β 1 / W) • η₁ + (β 2 / W) • η₂ + (β 3 / W) • η₃ + (β 4 / W) • η₄‖
                  ≤ ‖(β 1 / W) • η₁ + (β 2 / W) • η₂ + (β 3 / W) • η₃‖ + ‖(β 4 / W) • η₄‖ :=
                    norm_add_le _ _
                _ ≤ (‖(β 1 / W) • η₁ + (β 2 / W) • η₂‖ + ‖(β 3 / W) • η₃‖) + ‖(β 4 / W) • η₄‖ :=
                    add_le_add (norm_add_le _ _) le_rfl
                _ ≤ ((‖(β 1 / W) • η₁‖ + ‖(β 2 / W) • η₂‖) + ‖(β 3 / W) • η₃‖) + ‖(β 4 / W) • η₄‖ :=
                    add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
                _ = (β 1 / W) * ‖η₁‖ + (β 2 / W) * ‖η₂‖ + (β 3 / W) * ‖η₃‖ + (β 4 / W) * ‖η₄‖ := by
                    simp only [norm_smul, Real.norm_of_nonneg hb1, Real.norm_of_nonneg hb2,
                      Real.norm_of_nonneg hb3, Real.norm_of_nonneg hb4]
            have hw_eq : β 1 + β 2 + β 3 + β 4 = W := by dsimp only [W, W_a, W_b]; ring
            have hw_div1 : β 1 / W + β 2 / W + β 3 / W + β 4 / W = 1 := by
              rw [← add_div, ← add_div, ← add_div, hw_eq, div_self hW_ne]
            have hη1_le : ‖η₁‖ ≤ 2 * δ * S_max := h1.2
            have hη2_le : ‖η₂‖ ≤ 2 * δ * S_max := h2.2
            have hη3_le : ‖η₃‖ ≤ 2 * δ * S_max := h3.2
            have hη4_le : ‖η₄‖ ≤ 2 * δ * S_max := h4.2
            have hle_sum : (β 1 / W) * ‖η₁‖ + (β 2 / W) * ‖η₂‖ + (β 3 / W) * ‖η₃‖ + (β 4 / W) * ‖η₄‖ ≤
                2 * δ * S_max := by
              calc (β 1 / W) * ‖η₁‖ + (β 2 / W) * ‖η₂‖ + (β 3 / W) * ‖η₃‖ + (β 4 / W) * ‖η₄‖
                  ≤ (β 1 / W) * (2 * δ * S_max) + (β 2 / W) * (2 * δ * S_max) +
                    (β 3 / W) * (2 * δ * S_max) + (β 4 / W) * (2 * δ * S_max) :=
                    add_le_add (add_le_add (add_le_add
                      (mul_le_mul_of_nonneg_left hη1_le hb1)
                      (mul_le_mul_of_nonneg_left hη2_le hb2))
                      (mul_le_mul_of_nonneg_left hη3_le hb3))
                      (mul_le_mul_of_nonneg_left hη4_le hb4)
                _ = (β 1 / W + β 2 / W + β 3 / W + β 4 / W) * (2 * δ * S_max) := by ring
                _ = 2 * δ * S_max := by rw [hw_div1, one_mul]
            exact le_trans htri4 hle_sum
          obtain ⟨μ, hμ_nn, hLip_y⟩ := hLipRay y hy_t
          have hScaledLip : ‖W⁻¹ • projXY (y - x₀) - (μ / W) • d_w‖ ≤ 2 * δ * C_t := by
            have hEq : W⁻¹ • projXY (y - x₀) - (μ / W) • d_w =
                W⁻¹ • (projXY (y - x₀) - μ • d_w) := by
              rw [smul_sub, smul_smul, div_eq_inv_mul]
            rw [hEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hW_pos))]
            calc W⁻¹ * ‖projXY (y - x₀) - μ • d_w‖
                ≤ W⁻¹ * (C_t * |y 2 - c_min|) :=
                  mul_le_mul_of_nonneg_left hLip_y (inv_nonneg.mpr (le_of_lt hW_pos))
              _ ≤ W⁻¹ * (C_t * (2 * δ * W)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hz_bound hCt_nn)
                    (inv_nonneg.mpr (le_of_lt hW_pos))
              _ = 2 * δ * C_t := by field_simp [hW_ne]
          have hTotal : ‖v - (μ / W) • d_w‖ ≤ 2 * δ * (S_max + C_t) := by
            calc ‖v - (μ / W) • d_w‖
                = ‖(v - W⁻¹ • projXY (y - x₀)) + (W⁻¹ • projXY (y - x₀) - (μ / W) • d_w)‖ := by
                    congr 1; abel
              _ ≤ ‖v - W⁻¹ • projXY (y - x₀)‖ + ‖W⁻¹ • projXY (y - x₀) - (μ / W) • d_w‖ :=
                  norm_add_le _ _
              _ ≤ 2 * δ * S_max + 2 * δ * C_t := add_le_add hη_bound hScaledLip
              _ = 2 * δ * (S_max + C_t) := by ring
          have hStrict : 2 * δ * (S_max + C_t) < ε_ray := by
            have h1' : 2 * δ * (S_max + C_t) < 2 * δ * (S_max + C_t + 1) := by nlinarith
            have h2' : 2 * δ * (S_max + C_t + 1) < 2 * δ_ts * (S_max + C_t + 1) :=
              mul_lt_mul_of_pos_right (by linarith [hδ.2]) (by linarith)
            have h3' : 2 * δ_ts * (S_max + C_t + 1) = ε_ray := by
              dsimp only [δ_ts]; field_simp [ne_of_gt hDen_pos]
            linarith
          have hLower := hSepRay v hv_seg (μ / W) (div_nonneg hμ_nn (le_of_lt hW_pos))
          linarith
      · exact Or.inl hy_p
    · 
      have hCompT : IsCompact (surfTriHull t) := hCompTri t.1 t.2.1 t.2.2
      have hNeT : (surfTriHull t).Nonempty :=
        ⟨t.1, subset_convexHull ℝ _ (Or.inl rfl)⟩
      have hCompEs : IsCompact E_s :=
        (hCompTri T_s.1 T_s.2.1 T_s.2.2).image (hContEmbed c_min)
      have hNeEs : E_s.Nonempty :=
        ⟨embedXYAtZ c_min T_s.1, Set.mem_image_of_mem _ (subset_convexHull ℝ _ (Or.inl rfl))⟩
      obtain ⟨⟨x_star, z_star⟩, ⟨hx_star, hz_star⟩, hMin⟩ :=
        (hCompT.prod hCompEs).exists_isMinOn (hNeT.prod hNeEs)
          (continuous_fst.sub continuous_snd).norm.continuousOn
      have hMin' : ∀ p ∈ surfTriHull t ×ˢ E_s, ‖x_star - z_star‖ ≤ ‖p.1 - p.2‖ :=
        isMinOn_iff.mp hMin
      have hxz_ne : x_star ≠ z_star := fun hEq =>
        hInter ⟨x_star, hx_star, hEq ▸ hz_star⟩
      let d₀ : ℝ := ‖x_star - z_star‖
      have hd₀_pos : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz_ne)
      let S₁ : ℝ :=
        (|(slopes s.1).1| + |(slopes s.1).2| + 1) +
        (|(slopes s.2.1).1| + |(slopes s.2.1).2| + 1) +
        (|(slopes s.2.2).1| + |(slopes s.2.2).2| + 1)
      have hS₁_pos : 1 ≤ S₁ := by
        dsimp only [S₁]
        linarith [abs_nonneg (slopes s.1).1, abs_nonneg (slopes s.1).2,
                  abs_nonneg (slopes s.2.1).1, abs_nonneg (slopes s.2.1).2,
                  abs_nonneg (slopes s.2.2).1, abs_nonneg (slopes s.2.2).2]
      let δ_ts : ℝ := d₀ / (4 * S₁)
      have hδ_ts_pos : 0 < δ_ts := div_pos hd₀_pos (by linarith)
      refine ⟨δ_ts, hδ_ts_pos, ?_⟩
      intro δ hδ x hx_t
      left
      intro hx_p
      have hδ_pos : 0 < δ := hδ.1
      let g6 : Fin 6 → R3 :=
        ![L s.1 (c_min - 2 * δ), L s.1 (c_min + 2 * δ),
          L s.2.1 (c_min - 2 * δ), L s.2.1 (c_min + 2 * δ),
          L s.2.2 (c_min - 2 * δ), L s.2.2 (c_min + 2 * δ)]
      have hSub6 : ({L s.1 (c_min - 2 * δ), L s.1 (c_min + 2 * δ),
                     L s.2.1 (c_min - 2 * δ), L s.2.1 (c_min + 2 * δ),
                     L s.2.2 (c_min - 2 * δ), L s.2.2 (c_min + 2 * δ)} : Set R3) ⊆
          Set.range g6 := by
        rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      obtain ⟨w, hw_nn, hw_sum, hx_sum⟩ := hFinHull g6 (convexHull_mono hSub6 hx_p)
      let g6_0 : Fin 6 → R3 :=
        ![embedXYAtZ c_min T_s.1, embedXYAtZ c_min T_s.1,
          embedXYAtZ c_min T_s.2.1, embedXYAtZ c_min T_s.2.1,
          embedXYAtZ c_min T_s.2.2, embedXYAtZ c_min T_s.2.2]
      let p_base : ℝ × ℝ :=
        (w 0 + w 1) • T_s.1 + (w 2 + w 3) • T_s.2.1 + (w 4 + w 5) • T_s.2.2
      have hw6 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 := by
        have h := hw_sum
        simp only [Fin.sum_univ_six] at h
        linarith
      have hp_base_mem : p_base ∈ triHull2D T_s :=
        hMemHull3 T_s.1 T_s.2.1 T_s.2.2 (w 0 + w 1) (w 2 + w 3) (w 4 + w 5)
          (add_nonneg (hw_nn 0) (hw_nn 1))
          (add_nonneg (hw_nn 2) (hw_nn 3))
          (add_nonneg (hw_nn 4) (hw_nn 5))
          (by linarith)
      let z : R3 := embedXYAtZ c_min p_base
      have hz_Es : z ∈ E_s := Set.mem_image_of_mem _ hp_base_mem
      have hz_sum : z = ∑ k : Fin 6, w k • g6_0 k := by
        have hg6_0_exp : ∑ k : Fin 6, w k • g6_0 k =
            w 0 • embedXYAtZ c_min T_s.1 + w 1 • embedXYAtZ c_min T_s.1 +
            w 2 • embedXYAtZ c_min T_s.2.1 + w 3 • embedXYAtZ c_min T_s.2.1 +
            w 4 • embedXYAtZ c_min T_s.2.2 + w 5 • embedXYAtZ c_min T_s.2.2 := by
          rw [Fin.sum_univ_six]; rfl
        rw [hg6_0_exp]
        ext idx
        fin_cases idx
        · change p_base.1 =
            w 0 * T_s.1.1 + w 1 * T_s.1.1 + w 2 * T_s.2.1.1 + w 3 * T_s.2.1.1 +
              w 4 * T_s.2.2.1 + w 5 * T_s.2.2.1
          dsimp only [p_base]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · change p_base.2 =
            w 0 * T_s.1.2 + w 1 * T_s.1.2 + w 2 * T_s.2.1.2 + w 3 * T_s.2.1.2 +
              w 4 * T_s.2.2.2 + w 5 * T_s.2.2.2
          dsimp only [p_base]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        · change c_min =
            w 0 * c_min + w 1 * c_min + w 2 * c_min + w 3 * c_min + w 4 * c_min + w 5 * c_min
          linear_combination -c_min * hw6
      have hVertDiff : ∀ (j : Fin V_2d.length) (ε_z : ℝ),
          |ε_z| = 2 * δ →
          (|(slopes j).1| + |(slopes j).2| + 1) ≤ S₁ →
          ‖L j (c_min + ε_z) - embedXYAtZ c_min (V_2d[j.val]'j.isLt)‖ ≤ 2 * δ * S₁ := by
        intro j ε_z hε_abs hsl_le
        by_cases hj : j ∈ M_act
        · let d_v : R3 := L j (c_min + ε_z) - embedXYAtZ c_min (V_2d[j.val]'j.isLt)
          have hd0 : |d_v 0| = 2 * δ * |(slopes j).1| := by
            simp only [d_v, L, liftPtAtZ, hj, ↓reduceIte]
            change |((V_2d[j.val]'j.isLt).1 + ((c_min + ε_z) - c_min) * (slopes j).1) -
              (V_2d[j.val]'j.isLt).1| = 2 * δ * |(slopes j).1|
            have h : ((V_2d[j.val]'j.isLt).1 + ((c_min + ε_z) - c_min) * (slopes j).1) -
                (V_2d[j.val]'j.isLt).1 = ε_z * (slopes j).1 := by ring
            rw [h, abs_mul, hε_abs]
          have hd1 : |d_v 1| = 2 * δ * |(slopes j).2| := by
            simp only [d_v, L, liftPtAtZ, hj, ↓reduceIte]
            change |((V_2d[j.val]'j.isLt).2 + ((c_min + ε_z) - c_min) * (slopes j).2) -
              (V_2d[j.val]'j.isLt).2| = 2 * δ * |(slopes j).2|
            have h : ((V_2d[j.val]'j.isLt).2 + ((c_min + ε_z) - c_min) * (slopes j).2) -
                (V_2d[j.val]'j.isLt).2 = ε_z * (slopes j).2 := by ring
            rw [h, abs_mul, hε_abs]
          have hd2 : |d_v 2| = 2 * δ := by
            simp only [d_v, L, liftPtAtZ, hj, ↓reduceIte]
            change |(c_min + ε_z) - c_min| = 2 * δ
            have h : (c_min + ε_z) - c_min = ε_z := by ring
            rw [h, hε_abs]
          have hsq : ‖d_v‖ ^ 2 = |d_v 0| ^ 2 + |d_v 1| ^ 2 + |d_v 2| ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, add_assoc]
          have hsum_le : |d_v 0| + |d_v 1| + |d_v 2| ≤ 2 * δ * S₁ := by
            rw [hd0, hd1, hd2]
            nlinarith
          have hnn : 0 ≤ ‖d_v‖ := norm_nonneg d_v
          have ha0 : 0 ≤ |d_v 0| := abs_nonneg _
          have ha1 : 0 ≤ |d_v 1| := abs_nonneg _
          have ha2 : 0 ≤ |d_v 2| := abs_nonneg _
          nlinarith
        · simp only [L, liftPtAtZ, hj, ↓reduceIte, sub_self, norm_zero]
          positivity
      have hEach6 : ∀ k : Fin 6, ‖g6 k - g6_0 k‖ ≤ 2 * δ * S₁ := by
        intro k
        have heq_m : c_min - 2 * δ = c_min + (-2 * δ) := by ring
        have habs_m : |-2 * δ| = 2 * δ := by rw [neg_mul, abs_neg, abs_of_pos (by linarith)]
        have habs_p : |2 * δ| = 2 * δ := abs_of_pos (by linarith)
        have hl1 : |(slopes s.1).1| + |(slopes s.1).2| + 1 ≤ S₁ := by
          dsimp only [S₁]; linarith [abs_nonneg (slopes s.2.1).1, abs_nonneg (slopes s.2.1).2,
                                     abs_nonneg (slopes s.2.2).1, abs_nonneg (slopes s.2.2).2]
        have hl2 : |(slopes s.2.1).1| + |(slopes s.2.1).2| + 1 ≤ S₁ := by
          dsimp only [S₁]; linarith [abs_nonneg (slopes s.1).1, abs_nonneg (slopes s.1).2,
                                     abs_nonneg (slopes s.2.2).1, abs_nonneg (slopes s.2.2).2]
        have hl3 : |(slopes s.2.2).1| + |(slopes s.2.2).2| + 1 ≤ S₁ := by
          dsimp only [S₁]; linarith [abs_nonneg (slopes s.1).1, abs_nonneg (slopes s.1).2,
                                     abs_nonneg (slopes s.2.1).1, abs_nonneg (slopes s.2.1).2]
        fin_cases k
        · dsimp [g6, g6_0, T_s, eval2DTri]; rw [heq_m]; exact hVertDiff s.1 (-2 * δ) habs_m hl1
        · dsimp [g6, g6_0, T_s, eval2DTri]; exact hVertDiff s.1 (2 * δ) habs_p hl1
        · dsimp [g6, g6_0, T_s, eval2DTri]; rw [heq_m]; exact hVertDiff s.2.1 (-2 * δ) habs_m hl2
        · dsimp [g6, g6_0, T_s, eval2DTri]; exact hVertDiff s.2.1 (2 * δ) habs_p hl2
        · dsimp [g6, g6_0, T_s, eval2DTri]; rw [heq_m]; exact hVertDiff s.2.2 (-2 * δ) habs_m hl3
        · dsimp [g6, g6_0, T_s, eval2DTri]; exact hVertDiff s.2.2 (2 * δ) habs_p hl3
      have hx_sub_z : ‖x - z‖ ≤ 2 * δ * S₁ := by
        have hdiff_sum : x - z = ∑ k : Fin 6, w k • (g6 k - g6_0 k) := by
          rw [hx_sum, hz_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => (smul_sub (w k) (g6 k) (g6_0 k)).symm
        rw [hdiff_sum]
        calc ‖∑ k : Fin 6, w k • (g6 k - g6_0 k)‖
            ≤ ∑ k : Fin 6, ‖w k • (g6 k - g6_0 k)‖ := norm_sum_le _ _
          _ = ∑ k : Fin 6, w k * ‖g6 k - g6_0 k‖ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (hw_nn k)]
          _ ≤ ∑ k : Fin 6, w k * (2 * δ * S₁) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hEach6 k) (hw_nn k)
          _ = (∑ k : Fin 6, w k) * (2 * δ * S₁) := (Finset.sum_mul _ _ _).symm
          _ = 2 * δ * S₁ := by rw [hw_sum, one_mul]
      have hlt_d0 : 2 * δ * S₁ < d₀ := by
        have h1' : 2 * δ * S₁ < 2 * δ_ts * S₁ :=
          mul_lt_mul_of_pos_right (by linarith [hδ.2]) (by linarith)
        have h2' : 2 * δ_ts * S₁ = d₀ / 2 := by
          dsimp only [δ_ts]; field_simp [show S₁ ≠ 0 by linarith]; ring
        linarith
      have hge_d0 : d₀ ≤ ‖x - z‖ := hMin' (x, z) ⟨hx_t, hz_Es⟩
      linarith

  
  have hSingleUpperWing : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length)) (slopes : Fin V_2d.length → ℝ × ℝ)
      (a b : Fin V_2d.length)
      (s s' : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length),
      V_2d.Nodup →
      a ∉ M_act → b ∈ M_act →
      (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) →
      (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2) →
      0 < det2D ((eval2DTri V_2d s).2.1 - (eval2DTri V_2d s).1)
                ((eval2DTri V_2d s).2.2 - (eval2DTri V_2d s).1) →
      0 < det2D ((eval2DTri V_2d s').2.1 - (eval2DTri V_2d s').1)
                ((eval2DTri V_2d s').2.2 - (eval2DTri V_2d s').1) →
      triHull2D (eval2DTri V_2d s) ∩ triHull2D (eval2DTri V_2d s') =
        convexHull ℝ
          (({(eval2DTri V_2d s).1, (eval2DTri V_2d s).2.1, (eval2DTri V_2d s).2.2} : Set (ℝ × ℝ)) ∩
           {(eval2DTri V_2d s').1, (eval2DTri V_2d s').2.1, (eval2DTri V_2d s').2.2}) →
      ∃ δ_w : ℝ, 0 < δ_w ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_w,
        ∀ z_hi : ℝ, c_min + 2 * δ ≤ z_hi →
          ∀ x ∈ convexHull ℝ ({liftPtAtZ c_min V_2d M_act slopes a c_min,
                               liftPtAtZ c_min V_2d M_act slopes b (c_min + 2 * δ),
                               liftPtAtZ c_min V_2d M_act slopes b z_hi} : Set R3),
            x ∉ prismHullAt c_min V_2d M_act slopes δ s' ∨
            x ∈ segment ℝ (liftPtAtZ c_min V_2d M_act slopes a c_min)
                          (liftPtAtZ c_min V_2d M_act slopes b (c_min + 2 * δ)) := by
    intro c_min V_2d M_act slopes a b s s' hNodup ha_inact hb_act ha_s hb_s hDetS hDetS' hConfInter
    let L := liftPtAtZ c_min V_2d M_act slopes
    let T := eval2DTri V_2d s
    let T' := eval2DTri V_2d s'
    let pt2d : Fin V_2d.length → ℝ × ℝ := fun i => V_2d[i.val]'i.isLt
    have hpt_inj : Function.Injective pt2d := fun i j hij =>
      Fin.ext ((hNodup.getElem_inj_iff).mp hij)
    have hab_ne : a ≠ b := fun hEq => ha_inact (hEq ▸ hb_act)
    have hpab_ne : pt2d a ≠ pt2d b := fun hEq => hab_ne (hpt_inj hEq)

    
    obtain ⟨hT12, hT13, hT23⟩ := hTri2DVertsNe T hDetS
    obtain ⟨hT'12, hT'13, hT'23⟩ := hTri2DVertsNe T' hDetS'
    have hs12 : s.1 ≠ s.2.1 := fun h => hT12 (congrArg pt2d h)
    have hs13 : s.1 ≠ s.2.2 := fun h => hT13 (congrArg pt2d h)
    have hs23 : s.2.1 ≠ s.2.2 := fun h => hT23 (congrArg pt2d h)
    have hs'12 : s'.1 ≠ s'.2.1 := fun h => hT'12 (congrArg pt2d h)
    have hs'13 : s'.1 ≠ s'.2.2 := fun h => hT'13 (congrArg pt2d h)
    have hs'23 : s'.2.1 ≠ s'.2.2 := fun h => hT'23 (congrArg pt2d h)

    obtain ⟨e, he_s, he_ne_a, he_ne_b, hVertsT_sub⟩ : ∃ e : Fin V_2d.length,
        (e = s.1 ∨ e = s.2.1 ∨ e = s.2.2) ∧ e ≠ a ∧ e ≠ b ∧
        ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ {pt2d a, pt2d b, pt2d e} := by
      rcases ha_s with rfl | rfl | rfl <;> rcases hb_s with h1 | h2 | h3
      · exact absurd h1.symm hab_ne
      · subst h2
        refine ⟨s.2.2, Or.inr (Or.inr rfl), hs13.symm, hs23.symm, ?_⟩
        rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
      · subst h3
        refine ⟨s.2.1, Or.inr (Or.inl rfl), hs12.symm, hs23, ?_⟩
        rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
      · subst h1
        refine ⟨s.2.2, Or.inr (Or.inr rfl), hs23.symm, hs13.symm, ?_⟩
        rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
      · exact absurd h2.symm hab_ne
      · subst h3
        refine ⟨s.1, Or.inl rfl, hs12, hs13, ?_⟩
        rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
      · subst h1
        refine ⟨s.2.1, Or.inr (Or.inl rfl), hs23, hs12.symm, ?_⟩
        rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
      · subst h2
        refine ⟨s.1, Or.inl rfl, hs13, hs12, ?_⟩
        rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
      · exact absurd h3.symm hab_ne

    have hpa_memT : pt2d a ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
      rcases ha_s with rfl | rfl | rfl <;> simp [T, eval2DTri, pt2d]
    have hpb_memT : pt2d b ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
      rcases hb_s with rfl | rfl | rfl <;> simp [T, eval2DTri, pt2d]
    have hpe_memT : pt2d e ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
      rcases he_s with rfl | rfl | rfl <;> simp [T, eval2DTri, pt2d]

    
    let shearB : R3 → ℝ × ℝ := fun y =>
      (y 0 - (y 2 - c_min) * (slopes b).1, y 1 - (y 2 - c_min) * (slopes b).2)
    have hShear_comb2 : ∀ (y₁ y₂ : R3) (α β : ℝ), α + β = 1 →
        shearB (α • y₁ + β • y₂) = α • shearB y₁ + β • shearB y₂ := by
      intro y₁ y₂ α β hαβ
      have hα : α = 1 - β := by linarith
      ext <;> simp [shearB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hα] <;> ring
    have hShear_sum : ∀ {m : ℕ} (w : Fin m → ℝ) (g : Fin m → R3),
        (∑ k : Fin m, w k = 1) → shearB (∑ k : Fin m, w k • g k) = ∑ k : Fin m, w k • shearB (g k) := by
      intro m w g hsum
      ext
      · rw [hProdSumFst]
        dsimp only [shearB]
        rw [hR3SumCoord, hR3SumCoord]
        simp only [PiLp.smul_apply, smul_eq_mul, Prod.smul_fst]
        have h1 : (∑ k : Fin m, w k * (g k) 2) - c_min =
            ∑ k : Fin m, w k * ((g k) 2 - c_min) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        rw [h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      · rw [hProdSumSnd]
        dsimp only [shearB]
        rw [hR3SumCoord, hR3SumCoord]
        simp only [PiLp.smul_apply, smul_eq_mul, Prod.smul_snd]
        have h1 : (∑ k : Fin m, w k * (g k) 2) - c_min =
            ∑ k : Fin m, w k * ((g k) 2 - c_min) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        rw [h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring

    have hShear_inact : ∀ (j : Fin V_2d.length) (z : ℝ), j ∉ M_act → shearB (L j z) = pt2d j := by
      intro j z hj
      dsimp only [L, liftPtAtZ, shearB]
      rw [ite_eq_right hj]
      ext <;> simp [embedXYAtZ, BraidClosure.mkR3, pt2d]
    have hShear_b : ∀ z : ℝ, shearB (L b z) = pt2d b := by
      intro z
      dsimp only [L, liftPtAtZ, shearB]
      rw [ite_eq_left hb_act]
      ext <;> simp [BraidClosure.mkR3, pt2d]

    let S_max : ℝ :=
      max ‖slopes b‖ (max ‖slopes s'.1‖ (max ‖slopes s'.2.1‖ ‖slopes s'.2.2‖)) + 1
    have hSmax_pos : 1 ≤ S_max := by
      dsimp only [S_max]; linarith [norm_nonneg (slopes b), le_max_left ‖slopes b‖
        (max ‖slopes s'.1‖ (max ‖slopes s'.2.1‖ ‖slopes s'.2.2‖))]

    have hShear_err : ∀ (δ : ℝ), 0 < δ →
        ∀ j ∈ ({s'.1, s'.2.1, s'.2.2} : Set (Fin V_2d.length)),
        ∀ ε_z : ℝ, |ε_z| = 2 * δ →
        ‖shearB (L j (c_min + ε_z)) - pt2d j‖ ≤ 4 * δ * S_max := by
      intro δ hδ j hj ε_z hε
      have hsl_j : ‖slopes j‖ ≤ S_max := by
        have h0 : max ‖slopes s'.1‖ (max ‖slopes s'.2.1‖ ‖slopes s'.2.2‖) ≤ S_max - 1 := by
          dsimp only [S_max]; exact le_trans (le_max_right _ _) (by linarith)
        rcases hj with rfl | rfl | rfl
        · linarith [le_max_left ‖slopes s'.1‖ (max ‖slopes s'.2.1‖ ‖slopes s'.2.2‖)]
        · linarith [le_max_right ‖slopes s'.1‖ (max ‖slopes s'.2.1‖ ‖slopes s'.2.2‖),
                    le_max_left ‖slopes s'.2.1‖ ‖slopes s'.2.2‖]
        · linarith [le_max_right ‖slopes s'.1‖ (max ‖slopes s'.2.1‖ ‖slopes s'.2.2‖),
                    le_max_right ‖slopes s'.2.1‖ ‖slopes s'.2.2‖]
      have hsl_b : ‖slopes b‖ ≤ S_max := by
        dsimp only [S_max]
        linarith [le_max_left ‖slopes b‖ (max ‖slopes s'.1‖ (max ‖slopes s'.2.1‖ ‖slopes s'.2.2‖))]
      by_cases hj_act : j ∈ M_act
      · have hdiff : shearB (L j (c_min + ε_z)) - pt2d j = ε_z • (slopes j - slopes b) := by
          dsimp only [L, liftPtAtZ, shearB, pt2d]
          rw [ite_eq_left hj_act]
          ext <;> simp [BraidClosure.mkR3] <;> ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, hε]
        have htri : ‖slopes j - slopes b‖ ≤ 2 * S_max :=
          le_trans (norm_sub_le _ _) (by linarith)
        nlinarith
      · rw [hShear_inact j _ hj_act, sub_self, norm_zero]
        positivity

    
    have hWingReduce : ∀ (δ_w : ℝ), 0 < δ_w →
        (∀ δ ∈ Set.Ioo (0 : ℝ) δ_w, ∀ (μ z_star : ℝ) (x : R3),
          0 < μ → μ < 1 → c_min + 2 * δ < z_star →
          x = (1 - μ) • L a c_min + μ • L b z_star →
          shearB x = (1 - μ) • pt2d a + μ • pt2d b →
          x 2 = c_min + μ * (z_star - c_min) →
          x ∈ prismHullAt c_min V_2d M_act slopes δ s' → False) →
        ∃ δ_out : ℝ, 0 < δ_out ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_out,
          ∀ z_hi : ℝ, c_min + 2 * δ ≤ z_hi →
            ∀ x ∈ convexHull ℝ ({L a c_min, L b (c_min + 2 * δ), L b z_hi} : Set R3),
              x ∉ prismHullAt c_min V_2d M_act slopes δ s' ∨
              x ∈ segment ℝ (L a c_min) (L b (c_min + 2 * δ)) := by
      intro δ_w hδ_w hCore
      refine ⟨δ_w, hδ_w, ?_⟩
      intro δ hδ z_hi hzhi x hx_wing
      have hδ_pos : 0 < δ := hδ.1
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩ := hHull3 _ _ _ hx_wing
      let μ : ℝ := w₁ + w₂
      have hμ_nn : 0 ≤ μ := add_nonneg hw₁ hw₂
      have hμ_le1 : μ ≤ 1 := by dsimp only [μ]; linarith
      rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
      · right
        have hw₁0 : w₁ = 0 := by dsimp only [μ] at hμ0; linarith
        have hw₂0 : w₂ = 0 := by dsimp only [μ] at hμ0; linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simpa using left_mem_segment ℝ (L a c_min) (L b (c_min + 2 * δ))
      · have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
        let z_star : ℝ := (w₁ * (c_min + 2 * δ) + w₂ * z_hi) / μ
        have hz_star_ge : c_min + 2 * δ ≤ z_star := by
          dsimp only [z_star]
          rw [le_div_iff₀ hμ_pos]
          have h : w₂ * (c_min + 2 * δ) ≤ w₂ * z_hi :=
            mul_le_mul_of_nonneg_left hzhi hw₂
          dsimp only [μ]; linarith
        have hx_coll : w₀ • L a c_min + w₁ • L b (c_min + 2 * δ) + w₂ • L b z_hi =
            (1 - μ) • L a c_min + μ • L b z_star := by
          have hw₀' : w₀ = 1 - μ := by dsimp only [μ]; linarith
          have hz_mul : μ * z_star = w₁ * (c_min + 2 * δ) + w₂ * z_hi :=
            mul_div_cancel₀ _ hμ_ne
          have hLb_lin : w₁ • L b (c_min + 2 * δ) + w₂ • L b z_hi = μ • L b z_star := by
            simp only [L, liftPtAtZ, hb_act, ↓reduceIte]
            ext idx
            fin_cases idx
            · change w₁ * ((pt2d b).1 + ((c_min + 2 * δ) - c_min) * (slopes b).1) +
                w₂ * ((pt2d b).1 + (z_hi - c_min) * (slopes b).1) =
                μ * ((pt2d b).1 + (z_star - c_min) * (slopes b).1)
              calc w₁ * ((pt2d b).1 + ((c_min + 2 * δ) - c_min) * (slopes b).1) +
                    w₂ * ((pt2d b).1 + (z_hi - c_min) * (slopes b).1)
                  = (w₁ + w₂) * ((pt2d b).1 - c_min * (slopes b).1) +
                    (w₁ * (c_min + 2 * δ) + w₂ * z_hi) * (slopes b).1 := by ring
                _ = μ * ((pt2d b).1 - c_min * (slopes b).1) +
                    (μ * z_star) * (slopes b).1 := by rw [← hz_mul]
                _ = μ * ((pt2d b).1 + (z_star - c_min) * (slopes b).1) := by ring
            · change w₁ * ((pt2d b).2 + ((c_min + 2 * δ) - c_min) * (slopes b).2) +
                w₂ * ((pt2d b).2 + (z_hi - c_min) * (slopes b).2) =
                μ * ((pt2d b).2 + (z_star - c_min) * (slopes b).2)
              calc w₁ * ((pt2d b).2 + ((c_min + 2 * δ) - c_min) * (slopes b).2) +
                    w₂ * ((pt2d b).2 + (z_hi - c_min) * (slopes b).2)
                  = (w₁ + w₂) * ((pt2d b).2 - c_min * (slopes b).2) +
                    (w₁ * (c_min + 2 * δ) + w₂ * z_hi) * (slopes b).2 := by ring
                _ = μ * ((pt2d b).2 - c_min * (slopes b).2) +
                    (μ * z_star) * (slopes b).2 := by rw [← hz_mul]
                _ = μ * ((pt2d b).2 + (z_star - c_min) * (slopes b).2) := by ring
            · change w₁ * (c_min + 2 * δ) + w₂ * z_hi = μ * z_star
              exact hz_mul.symm
          rw [add_assoc, hLb_lin, hw₀']
        rcases eq_or_lt_of_le hz_star_ge with hz_eq | hz_gt
        · right
          rw [hx_coll, ← hz_eq, segment_eq_image]
          exact ⟨μ, ⟨hμ_nn, hμ_le1⟩, rfl⟩
        · left
          intro hx_p
          let x_pt : R3 := (1 - μ) • L a c_min + μ • L b z_star
          have hx_pt_p : x_pt ∈ prismHullAt c_min V_2d M_act slopes δ s' := by
            dsimp only [x_pt]; rwa [← hx_coll]
          have hx_z2 : x_pt 2 = c_min + μ * (z_star - c_min) := by
            simp only [x_pt, L, liftPtAtZ, ha_inact, hb_act, ↓reduceIte]
            change (1 - μ) * c_min + μ * z_star = c_min + μ * (z_star - c_min)
            ring
          have hx_z2_le : x_pt 2 ≤ c_min + 2 * δ := by
            let H_hi : Set R3 := {y : R3 | y 2 ≤ c_min + 2 * δ}
            have hConvHi : Convex ℝ H_hi := by
              intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
              change α * y₁ 2 + β * y₂ 2 ≤ c_min + 2 * δ
              calc α * y₁ 2 + β * y₂ 2
                  ≤ α * (c_min + 2 * δ) + β * (c_min + 2 * δ) :=
                    add_le_add (mul_le_mul_of_nonneg_left hy₁ hα)
                      (mul_le_mul_of_nonneg_left hy₂ hβ)
                _ = (α + β) * (c_min + 2 * δ) := by ring
                _ = c_min + 2 * δ := by rw [hαβ, one_mul]
            have hVertHi : ∀ (j : Fin V_2d.length) (z : ℝ),
                z ≤ c_min + 2 * δ → L j z ∈ H_hi := by
              intro j z hz
              change (L j z) 2 ≤ c_min + 2 * δ
              dsimp only [L, liftPtAtZ]
              split_ifs
              · exact hz
              · change c_min ≤ c_min + 2 * δ; linarith
            have hSubHi : ({L s'.1 (c_min - 2 * δ), L s'.1 (c_min + 2 * δ),
                            L s'.2.1 (c_min - 2 * δ), L s'.2.1 (c_min + 2 * δ),
                            L s'.2.2 (c_min - 2 * δ), L s'.2.2 (c_min + 2 * δ)} : Set R3) ⊆
                H_hi := by
              rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
                exact hVertHi _ _ (by linarith)
            exact convexHull_min hSubHi hConvHi hx_pt_p
          have hμ_lt1 : μ < 1 := by
            rcases lt_or_eq_of_le hμ_le1 with hlt | hμ1
            · exact hlt
            · rw [hμ1, one_mul] at hx_z2
              linarith [hx_z2, hx_z2_le, hz_gt]
          have hShear_x : shearB x_pt = (1 - μ) • pt2d a + μ • pt2d b := by
            dsimp only [x_pt]
            rw [hShear_comb2 _ _ _ _ (by ring), hShear_inact a c_min ha_inact, hShear_b z_star]
          exact hCore δ hδ μ z_star x_pt hμ_pos hμ_lt1 hz_gt rfl hShear_x hx_z2 hx_pt_p

    
    have hOneShared : ∀ (u₀ u₁ : Fin V_2d.length),
        u₀ ≠ u₁ →
        (u₀ = s.1 ∨ u₀ = s.2.1 ∨ u₀ = s.2.2) →
        (u₁ = s.1 ∨ u₁ = s.2.1 ∨ u₁ = s.2.2) →
        (u₀ = s'.1 ∨ u₀ = s'.2.1 ∨ u₀ = s'.2.2) →
        ¬ (u₁ = s'.1 ∨ u₁ = s'.2.1 ∨ u₁ = s'.2.2) →
        (∀ z : ℝ, shearB (L u₀ z) = pt2d u₀) →
        ∃ δ_1 : ℝ, 0 < δ_1 ∧
          ∀ δ ∈ Set.Ioo (0 : ℝ) δ_1, ∀ (τ : ℝ) (x : R3),
            0 < τ → τ < 1 →
            shearB x = (1 - τ) • pt2d u₀ + τ • pt2d u₁ →
            x ∈ prismHullAt c_min V_2d M_act slopes δ s' → False := by
      intro u₀ u₁ hu01_ne hu0_s hu1_s hu0_s' hu1_not_s' hShear_u0
      
      obtain ⟨c, d, hcd_sub, hc_s', hd_s', hDetCD⟩ : ∃ c d : Fin V_2d.length,
          ({s'.1, s'.2.1, s'.2.2} : Set (Fin V_2d.length)) ⊆ {u₀, c, d} ∧
          (c = s'.1 ∨ c = s'.2.1 ∨ c = s'.2.2) ∧
          (d = s'.1 ∨ d = s'.2.1 ∨ d = s'.2.2) ∧
          0 < det2D (pt2d c - pt2d u₀) (pt2d d - pt2d u₀) := by
        rcases hu0_s' with rfl | rfl | rfl
        · refine ⟨s'.2.1, s'.2.2, ?_, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hDetS'⟩
          rintro _ (rfl | rfl | rfl) <;> simp
        · refine ⟨s'.2.2, s'.1, ?_, Or.inr (Or.inr rfl), Or.inl rfl, ?_⟩
          · rintro _ (rfl | rfl | rfl) <;> simp
          · have hEq : det2D (pt2d s'.2.2 - pt2d s'.2.1) (pt2d s'.1 - pt2d s'.2.1) =
                det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) := by
              dsimp only [T', eval2DTri, pt2d, det2D]
              simp only [Prod.fst_sub, Prod.snd_sub]; ring
            linarith
        · refine ⟨s'.1, s'.2.1, ?_, Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩
          · rintro _ (rfl | rfl | rfl) <;> simp
          · have hEq : det2D (pt2d s'.1 - pt2d s'.2.2) (pt2d s'.2.1 - pt2d s'.2.2) =
                det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) := by
              dsimp only [T', eval2DTri, pt2d, det2D]
              simp only [Prod.fst_sub, Prod.snd_sub]; ring
            linarith
      
      obtain ⟨e_s, hes_s, hes_ne0, hes_ne1, hSubS_u⟩ : ∃ e_s : Fin V_2d.length,
          (e_s = s.1 ∨ e_s = s.2.1 ∨ e_s = s.2.2) ∧ e_s ≠ u₀ ∧ e_s ≠ u₁ ∧
          ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ {pt2d u₀, pt2d u₁, pt2d e_s} := by
        rcases hu0_s with rfl | rfl | rfl <;> rcases hu1_s with h1 | h2 | h3
        · exact absurd h1.symm hu01_ne
        · subst h2; refine ⟨s.2.2, Or.inr (Or.inr rfl), hs13.symm, hs23.symm, ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
        · subst h3; refine ⟨s.2.1, Or.inr (Or.inl rfl), hs12.symm, hs23, ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
        · subst h1; refine ⟨s.2.2, Or.inr (Or.inr rfl), hs23.symm, hs13.symm, ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
        · exact absurd h2.symm hu01_ne
        · subst h3; refine ⟨s.1, Or.inl rfl, hs12, hs13, ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
        · subst h1; refine ⟨s.2.1, Or.inr (Or.inl rfl), hs23, hs12.symm, ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
        · subst h2; refine ⟨s.1, Or.inl rfl, hs13, hs12, ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [T, eval2DTri, pt2d]
        · exact absurd h3.symm hu01_ne

      have hpu0_T : pt2d u₀ ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
        rcases hu0_s with rfl | rfl | rfl <;> simp [T, eval2DTri, pt2d]
      have hpu1_T : pt2d u₁ ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
        rcases hu1_s with rfl | rfl | rfl <;> simp [T, eval2DTri, pt2d]
      have hpes_T : pt2d e_s ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
        rcases hes_s with rfl | rfl | rfl <;> simp [T, eval2DTri, pt2d]
      have hpu0_T' : pt2d u₀ ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ)) := by
        rcases hu0_s' with rfl | rfl | rfl <;> simp [T', eval2DTri, pt2d]
      have hpc_T' : pt2d c ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ)) := by
        rcases hc_s' with rfl | rfl | rfl <;> simp [T', eval2DTri, pt2d]
      have hpd_T' : pt2d d ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ)) := by
        rcases hd_s' with rfl | rfl | rfl <;> simp [T', eval2DTri, pt2d]

      have hDetU_ne : det2D (pt2d u₁ - pt2d u₀) (pt2d e_s - pt2d u₀) ≠ 0 := by
        have habs := hPermDet T.1 T.2.1 T.2.2 (pt2d u₀) (pt2d u₁) (pt2d e_s) hDetS
          hpu0_T hpu1_T hpes_T
          (fun h => hu01_ne (hpt_inj h))
          (fun h => hes_ne0.symm (hpt_inj h))
          (fun h => hes_ne1.symm (hpt_inj h))
        intro hz
        rw [hz, abs_zero] at habs
        linarith

      have hDisjRayU : ∀ v ∈ segment ℝ (pt2d c - pt2d u₀) (pt2d d - pt2d u₀),
          ∀ r : ℝ, 0 ≤ r → v ≠ r • (pt2d u₁ - pt2d u₀) := by
        intro v hv r hr0 hEq
        rcases eq_or_lt_of_le hr0 with rfl | hr_pos
        · rw [zero_smul] at hEq
          rw [hEq] at hv
          exact hZeroNotSeg _ _ (ne_of_gt hDetCD) hv
        · let σ : ℝ := min 1 (1 / r)
          let η : ℝ := min r 1
          have hσ_pos : 0 < σ := lt_min zero_lt_one (one_div_pos.mpr hr_pos)
          have hσ_le1 : σ ≤ 1 := min_le_left _ _
          have hη_pos : 0 < η := lt_min hr_pos zero_lt_one
          have hη_le1 : η ≤ 1 := min_le_right _ _
          have hση : σ * r = η := by
            dsimp only [σ, η]
            by_cases hr1 : r ≤ 1
            · rw [min_eq_left ((one_le_div hr_pos).mpr hr1), min_eq_left hr1, one_mul]
            · have hr1' : 1 < r := lt_of_not_ge hr1
              rw [min_eq_right (div_le_one_of_le₀ (le_of_lt hr1') (le_of_lt hr_pos)),
                  min_eq_right (le_of_lt hr1'), one_div_mul_cancel (ne_of_gt hr_pos)]
          let q_star : ℝ × ℝ := (1 - η) • pt2d u₀ + η • pt2d u₁
          have hq_in_T : q_star ∈ triHull2D T := by
            refine (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ hpu0_T) (subset_convexHull ℝ _ hpu1_T) ?_
            rw [segment_eq_image]
            exact ⟨η, ⟨le_of_lt hη_pos, hη_le1⟩, rfl⟩
          have hpv_in_T' : pt2d u₀ + v ∈ triHull2D T' := by
            rw [segment_eq_image₂] at hv
            rcases hv with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, rfl⟩
            dsimp only at hα hβ hαβ ⊢
            have hcomb : pt2d u₀ + (α • (pt2d c - pt2d u₀) + β • (pt2d d - pt2d u₀)) =
                α • pt2d c + β • pt2d d := by
              have hα' : α = 1 - β := by linarith
              rw [hα']; module
            rw [hcomb]
            refine (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ hpc_T') (subset_convexHull ℝ _ hpd_T') ?_
            rw [segment_eq_image₂]
            exact ⟨(α, β), ⟨hα, hβ, hαβ⟩, rfl⟩
          have hq_eq_σ : q_star = (1 - σ) • pt2d u₀ + σ • (pt2d u₀ + v) := by
            dsimp only [q_star]
            rw [hEq, ← hση]; module
          have hq_in_T' : q_star ∈ triHull2D T' := by
            rw [hq_eq_σ]
            refine (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ hpu0_T') hpv_in_T' ?_
            rw [segment_eq_image]
            exact ⟨σ, ⟨le_of_lt hσ_pos, hσ_le1⟩, rfl⟩
          have hq_inter : q_star ∈ convexHull ℝ
              (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T'.1, T'.2.1, T'.2.2}) := by
            rw [← hConfInter]
            exact ⟨hq_in_T, hq_in_T'⟩
          have hInterSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T'.1, T'.2.1, T'.2.2} ⊆
              {pt2d u₀, pt2d e_s} := by
            rintro p ⟨hpT, hpT'⟩
            rcases hSubS_u hpT with rfl | rfl | rfl
            · exact Or.inl rfl
            · exfalso
              apply hu1_not_s'
              rcases hpT' with h1 | h2 | h3
              · exact Or.inl (hpt_inj h1)
              · exact Or.inr (Or.inl (hpt_inj h2))
              · exact Or.inr (Or.inr (hpt_inj h3))
            · exact Or.inr rfl
          have hq_seg : q_star ∈ segment ℝ (pt2d u₀) (pt2d e_s) := by
            rw [← convexHull_pair]
            exact convexHull_mono hInterSub hq_inter
          rw [segment_eq_image'] at hq_seg
          rcases hq_seg with ⟨θ, _, hq_θ⟩
          dsimp only at hq_θ
          have hpar : η • (pt2d u₁ - pt2d u₀) = θ • (pt2d e_s - pt2d u₀) := by
            have h1 : q_star - pt2d u₀ = η • (pt2d u₁ - pt2d u₀) := by
              dsimp only [q_star]; module
            have h2 : q_star - pt2d u₀ = θ • (pt2d e_s - pt2d u₀) := by
              rw [← hq_θ]; abel
            exact h1.symm.trans h2
          have hp1 : η * ((pt2d u₁).1 - (pt2d u₀).1) = θ * ((pt2d e_s).1 - (pt2d u₀).1) := by
            simpa only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul] using congrArg Prod.fst hpar
          have hp2 : η * ((pt2d u₁).2 - (pt2d u₀).2) = θ * ((pt2d e_s).2 - (pt2d u₀).2) := by
            simpa only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul] using congrArg Prod.snd hpar
          have hη_det : η * det2D (pt2d u₁ - pt2d u₀) (pt2d e_s - pt2d u₀) = 0 := by
            dsimp [det2D]
            linear_combination ((pt2d e_s).2 - (pt2d u₀).2) * hp1 - ((pt2d e_s).1 - (pt2d u₀).1) * hp2
          exact hDetU_ne ((mul_eq_zero.mp hη_det).resolve_left (ne_of_gt hη_pos))

      obtain ⟨ε_u, hεu_pos, hSepU⟩ :=
        hSegRay (pt2d c - pt2d u₀) (pt2d d - pt2d u₀) (pt2d u₁ - pt2d u₀) hDisjRayU
      let δ_1 : ℝ := ε_u / (8 * S_max)
      have hδ1_pos : 0 < δ_1 := div_pos hεu_pos (by linarith)
      refine ⟨δ_1, hδ1_pos, ?_⟩
      intro δ hδ τ x hτ_pos _ hShear_x hx_p
      have hδ_pos : 0 < δ := hδ.1
      let g6 : Fin 6 → R3 :=
        ![L u₀ (c_min - 2 * δ), L u₀ (c_min + 2 * δ),
          L c (c_min - 2 * δ), L c (c_min + 2 * δ),
          L d (c_min - 2 * δ), L d (c_min + 2 * δ)]
      have hSub6 : ({L s'.1 (c_min - 2 * δ), L s'.1 (c_min + 2 * δ),
                     L s'.2.1 (c_min - 2 * δ), L s'.2.1 (c_min + 2 * δ),
                     L s'.2.2 (c_min - 2 * δ), L s'.2.2 (c_min + 2 * δ)} : Set R3) ⊆
          Set.range g6 := by
        have hV : ∀ j ∈ ({s'.1, s'.2.1, s'.2.2} : Set (Fin V_2d.length)),
            L j (c_min - 2 * δ) ∈ Set.range g6 ∧ L j (c_min + 2 * δ) ∈ Set.range g6 := by
          intro j hj
          rcases hcd_sub hj with rfl | rfl | rfl
          · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
          · exact ⟨⟨2, rfl⟩, ⟨3, rfl⟩⟩
          · exact ⟨⟨4, rfl⟩, ⟨5, rfl⟩⟩
        rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact (hV s'.1 (Or.inl rfl)).1
        · exact (hV s'.1 (Or.inl rfl)).2
        · exact (hV s'.2.1 (Or.inr (Or.inl rfl))).1
        · exact (hV s'.2.1 (Or.inr (Or.inl rfl))).2
        · exact (hV s'.2.2 (Or.inr (Or.inr rfl))).1
        · exact (hV s'.2.2 (Or.inr (Or.inr rfl))).2
      obtain ⟨β, hβ_nn, hβ_sum, hx_sum⟩ := hFinHull g6 (convexHull_mono hSub6 hx_p)
      have hShear_sum_x : shearB x = (β 0 + β 1) • pt2d u₀ +
          β 2 • shearB (L c (c_min - 2 * δ)) + β 3 • shearB (L c (c_min + 2 * δ)) +
          β 4 • shearB (L d (c_min - 2 * δ)) + β 5 • shearB (L d (c_min + 2 * δ)) := by
        have hg6_exp : ∑ k : Fin 6, β k • shearB (g6 k) =
            β 0 • shearB (L u₀ (c_min - 2 * δ)) + β 1 • shearB (L u₀ (c_min + 2 * δ)) +
            β 2 • shearB (L c (c_min - 2 * δ)) + β 3 • shearB (L c (c_min + 2 * δ)) +
            β 4 • shearB (L d (c_min - 2 * δ)) + β 5 • shearB (L d (c_min + 2 * δ)) := by
          rw [Fin.sum_univ_six]; rfl
        rw [hx_sum, hShear_sum β g6 hβ_sum, hg6_exp, hShear_u0, hShear_u0]
        module
      have hβ6_sum : (β 0 + β 1) + β 2 + β 3 + β 4 + β 5 = 1 := by
        have h := hβ_sum; simp only [Fin.sum_univ_six] at h; linarith
      let W_c : ℝ := β 2 + β 3
      let W_d : ℝ := β 4 + β 5
      let W : ℝ := W_c + W_d
      have hWc_nn : 0 ≤ W_c := add_nonneg (hβ_nn 2) (hβ_nn 3)
      have hWd_nn : 0 ≤ W_d := add_nonneg (hβ_nn 4) (hβ_nn 5)
      have hW_nn : 0 ≤ W := add_nonneg hWc_nn hWd_nn
      rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
      · have h2 : β 2 = 0 := by linarith [hβ_nn 2, hβ_nn 3, hβ_nn 4, hβ_nn 5]
        have h3 : β 3 = 0 := by linarith [hβ_nn 2, hβ_nn 3, hβ_nn 4, hβ_nn 5]
        have h4 : β 4 = 0 := by linarith [hβ_nn 2, hβ_nn 3, hβ_nn 4, hβ_nn 5]
        have h5 : β 5 = 0 := by linarith [hβ_nn 2, hβ_nn 3, hβ_nn 4, hβ_nn 5]
        have h01 : β 0 + β 1 = 1 := by linarith
        rw [h2, h3, h4, h5, h01] at hShear_sum_x
        simp only [one_smul, zero_smul, add_zero] at hShear_sum_x
        have hτ0 : τ • (pt2d u₁ - pt2d u₀) = 0 := by
          calc τ • (pt2d u₁ - pt2d u₀)
              = ((1 - τ) • pt2d u₀ + τ • pt2d u₁) - pt2d u₀ := by module
            _ = shearB x - pt2d u₀ := by rw [hShear_x]
            _ = 0 := by rw [hShear_sum_x, sub_self]
        exact hu01_ne (hpt_inj (sub_eq_zero.mp
          ((smul_eq_zero.mp hτ0).resolve_left (ne_of_gt hτ_pos))).symm)
      · have hW_ne : W ≠ 0 := ne_of_gt hW_pos
        let v : ℝ × ℝ := (W_c / W) • (pt2d c - pt2d u₀) + (W_d / W) • (pt2d d - pt2d u₀)
        have hv_seg : v ∈ segment ℝ (pt2d c - pt2d u₀) (pt2d d - pt2d u₀) := by
          rw [segment_eq_image₂]
          refine ⟨(W_c / W, W_d / W),
            ⟨div_nonneg hWc_nn (le_of_lt hW_pos), div_nonneg hWd_nn (le_of_lt hW_pos), ?_⟩, rfl⟩
          rw [← add_div, show W_c + W_d = W from rfl, div_self hW_ne]
        let η₂ : ℝ × ℝ := shearB (L c (c_min - 2 * δ)) - pt2d c
        let η₃ : ℝ × ℝ := shearB (L c (c_min + 2 * δ)) - pt2d c
        let η₄ : ℝ × ℝ := shearB (L d (c_min - 2 * δ)) - pt2d d
        let η₅ : ℝ × ℝ := shearB (L d (c_min + 2 * δ)) - pt2d d
        have heq_m : c_min - 2 * δ = c_min + (-2 * δ) := by ring
        have habs_m : |-2 * δ| = 2 * δ := by rw [neg_mul, abs_neg, abs_of_pos (by linarith)]
        have habs_p : |2 * δ| = 2 * δ := abs_of_pos (by linarith)
        have hη2 : ‖η₂‖ ≤ 4 * δ * S_max := by
          dsimp only [η₂]; rw [heq_m]; exact hShear_err δ hδ_pos c hc_s' (-2 * δ) habs_m
        have hη3 : ‖η₃‖ ≤ 4 * δ * S_max := hShear_err δ hδ_pos c hc_s' (2 * δ) habs_p
        have hη4 : ‖η₄‖ ≤ 4 * δ * S_max := by
          dsimp only [η₄]; rw [heq_m]; exact hShear_err δ hδ_pos d hd_s' (-2 * δ) habs_m
        have hη5 : ‖η₅‖ ≤ 4 * δ * S_max := hShear_err δ hδ_pos d hd_s' (2 * δ) habs_p
        have hv_diff : v - (τ / W) • (pt2d u₁ - pt2d u₀) =
            -((β 2 / W) • η₂ + (β 3 / W) • η₃ + (β 4 / W) • η₄ + (β 5 / W) • η₅) := by
          have hsub_u0 : τ • (pt2d u₁ - pt2d u₀) =
              W_c • (pt2d c - pt2d u₀) + W_d • (pt2d d - pt2d u₀) +
              (β 2 • η₂ + β 3 • η₃ + β 4 • η₄ + β 5 • η₅) := by
            have h01' : β 0 + β 1 = 1 - β 2 - β 3 - β 4 - β 5 := by linarith
            calc τ • (pt2d u₁ - pt2d u₀)
                = shearB x - pt2d u₀ := by rw [hShear_x]; module
              _ = W_c • (pt2d c - pt2d u₀) + W_d • (pt2d d - pt2d u₀) +
                    (β 2 • η₂ + β 3 • η₃ + β 4 • η₄ + β 5 • η₅) := by
                  rw [hShear_sum_x, h01']
                  dsimp only [W_c, W_d, η₂, η₃, η₄, η₅]
                  module
          have h1 := congrArg Prod.fst hsub_u0
          have h2 := congrArg Prod.snd hsub_u0
          ext
          · dsimp only [v] at *
            simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul] at h1 ⊢
            field_simp [hW_ne]
            linarith
          · dsimp only [v] at *
            simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul] at h2 ⊢
            field_simp [hW_ne]
            linarith
        have hbound_v : ‖v - (τ / W) • (pt2d u₁ - pt2d u₀)‖ ≤ 4 * δ * S_max := by
          rw [hv_diff, norm_neg]
          have hb2 : 0 ≤ β 2 / W := div_nonneg (hβ_nn 2) (le_of_lt hW_pos)
          have hb3 : 0 ≤ β 3 / W := div_nonneg (hβ_nn 3) (le_of_lt hW_pos)
          have hb4 : 0 ≤ β 4 / W := div_nonneg (hβ_nn 4) (le_of_lt hW_pos)
          have hb5 : 0 ≤ β 5 / W := div_nonneg (hβ_nn 5) (le_of_lt hW_pos)
          have htri4 : ‖(β 2 / W) • η₂ + (β 3 / W) • η₃ + (β 4 / W) • η₄ + (β 5 / W) • η₅‖ ≤
              (β 2 / W) * ‖η₂‖ + (β 3 / W) * ‖η₃‖ + (β 4 / W) * ‖η₄‖ + (β 5 / W) * ‖η₅‖ := by
            calc ‖(β 2 / W) • η₂ + (β 3 / W) • η₃ + (β 4 / W) • η₄ + (β 5 / W) • η₅‖
                ≤ ‖(β 2 / W) • η₂ + (β 3 / W) • η₃ + (β 4 / W) • η₄‖ + ‖(β 5 / W) • η₅‖ :=
                  norm_add_le _ _
              _ ≤ (‖(β 2 / W) • η₂ + (β 3 / W) • η₃‖ + ‖(β 4 / W) • η₄‖) + ‖(β 5 / W) • η₅‖ :=
                  add_le_add (norm_add_le _ _) le_rfl
              _ ≤ ((‖(β 2 / W) • η₂‖ + ‖(β 3 / W) • η₃‖) + ‖(β 4 / W) • η₄‖) + ‖(β 5 / W) • η₅‖ :=
                  add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
              _ = (β 2 / W) * ‖η₂‖ + (β 3 / W) * ‖η₃‖ + (β 4 / W) * ‖η₄‖ + (β 5 / W) * ‖η₅‖ := by
                  simp only [norm_smul, Real.norm_of_nonneg hb2, Real.norm_of_nonneg hb3,
                    Real.norm_of_nonneg hb4, Real.norm_of_nonneg hb5]
          have hw_eq : β 2 + β 3 + β 4 + β 5 = W := by dsimp only [W, W_c, W_d]; ring
          have hw_div1 : β 2 / W + β 3 / W + β 4 / W + β 5 / W = 1 := by
            rw [← add_div, ← add_div, ← add_div, hw_eq, div_self hW_ne]
          have hle_sum : (β 2 / W) * ‖η₂‖ + (β 3 / W) * ‖η₃‖ + (β 4 / W) * ‖η₄‖ + (β 5 / W) * ‖η₅‖ ≤
              4 * δ * S_max := by
            calc (β 2 / W) * ‖η₂‖ + (β 3 / W) * ‖η₃‖ + (β 4 / W) * ‖η₄‖ + (β 5 / W) * ‖η₅‖
                ≤ (β 2 / W) * (4 * δ * S_max) + (β 3 / W) * (4 * δ * S_max) +
                  (β 4 / W) * (4 * δ * S_max) + (β 5 / W) * (4 * δ * S_max) :=
                  add_le_add (add_le_add (add_le_add
                    (mul_le_mul_of_nonneg_left hη2 hb2)
                    (mul_le_mul_of_nonneg_left hη3 hb3))
                    (mul_le_mul_of_nonneg_left hη4 hb4))
                    (mul_le_mul_of_nonneg_left hη5 hb5)
              _ = (β 2 / W + β 3 / W + β 4 / W + β 5 / W) * (4 * δ * S_max) := by ring
              _ = 4 * δ * S_max := by rw [hw_div1, one_mul]
          exact le_trans htri4 hle_sum
        have hlt_ε : 4 * δ * S_max < ε_u := by
          have h1' : 4 * δ * S_max < 4 * δ_1 * S_max :=
            mul_lt_mul_of_pos_right (by linarith [hδ.2]) (by linarith)
          have h2' : 4 * δ_1 * S_max = ε_u / 2 := by
            dsimp only [δ_1]; field_simp [show S_max ≠ 0 by linarith]; ring
          linarith
        have hge_ε := hSepU v hv_seg (τ / W) (div_nonneg (le_of_lt hτ_pos) (le_of_lt hW_pos))
        linarith

    
    by_cases ha_s' : a = s'.1 ∨ a = s'.2.1 ∨ a = s'.2.2
    · by_cases hb_s' : b = s'.1 ∨ b = s'.2.1 ∨ b = s'.2.2
      · 
        obtain ⟨c, hc_s', hc_ne_a, hc_ne_b, hSubS'_abc⟩ : ∃ c : Fin V_2d.length,
            (c = s'.1 ∨ c = s'.2.1 ∨ c = s'.2.2) ∧ c ≠ a ∧ c ≠ b ∧
            ({s'.1, s'.2.1, s'.2.2} : Set (Fin V_2d.length)) ⊆ {a, b, c} := by
          rcases ha_s' with rfl | rfl | rfl <;> rcases hb_s' with h1 | h2 | h3
          · exact absurd h1.symm hab_ne
          · subst h2; refine ⟨s'.2.2, Or.inr (Or.inr rfl), hs'13.symm, hs'23.symm, ?_⟩
            rintro _ (rfl | rfl | rfl) <;> simp
          · subst h3; refine ⟨s'.2.1, Or.inr (Or.inl rfl), hs'12.symm, hs'23, ?_⟩
            rintro _ (rfl | rfl | rfl) <;> simp
          · subst h1; refine ⟨s'.2.2, Or.inr (Or.inr rfl), hs'23.symm, hs'13.symm, ?_⟩
            rintro _ (rfl | rfl | rfl) <;> simp
          · exact absurd h2.symm hab_ne
          · subst h3; refine ⟨s'.1, Or.inl rfl, hs'12, hs'13, ?_⟩
            rintro _ (rfl | rfl | rfl) <;> simp
          · subst h1; refine ⟨s'.2.1, Or.inr (Or.inl rfl), hs'23, hs'12.symm, ?_⟩
            rintro _ (rfl | rfl | rfl) <;> simp
          · subst h2; refine ⟨s'.1, Or.inl rfl, hs'13, hs'12, ?_⟩
            rintro _ (rfl | rfl | rfl) <;> simp
          · exact absurd h3.symm hab_ne
        have hpa_T' : pt2d a ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ)) := by
          rcases ha_s' with rfl | rfl | rfl <;> simp [T', eval2DTri, pt2d]
        have hpb_T' : pt2d b ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ)) := by
          rcases hb_s' with rfl | rfl | rfl <;> simp [T', eval2DTri, pt2d]
        have hpc_T' : pt2d c ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ)) := by
          rcases hc_s' with rfl | rfl | rfl <;> simp [T', eval2DTri, pt2d]
        let ell : (ℝ × ℝ) → ℝ := fun q => det2D (pt2d b - pt2d a) (q - pt2d a)
        have hell_c_abs : |ell (pt2d c)| = det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) :=
          hPermDet T'.1 T'.2.1 T'.2.2 (pt2d a) (pt2d b) (pt2d c) hDetS'
            hpa_T' hpb_T' hpc_T'
            hpab_ne
            (fun h => hc_ne_a.symm (hpt_inj h))
            (fun h => hc_ne_b.symm (hpt_inj h))
        let D' : ℝ := |ell (pt2d c)|
        have hD'_pos : 0 < D' := by dsimp only [D']; linarith
        let L_ba : ℝ := |(pt2d b).1 - (pt2d a).1| + |(pt2d b).2 - (pt2d a).2| + 1
        have hLba_pos : 1 ≤ L_ba := by
          dsimp only [L_ba]; linarith [abs_nonneg ((pt2d b).1 - (pt2d a).1),
                                       abs_nonneg ((pt2d b).2 - (pt2d a).2)]
        let δ_1 : ℝ := D' / (8 * S_max * L_ba)
        have hδ1_pos : 0 < δ_1 := div_pos hD'_pos (by positivity)
        refine hWingReduce δ_1 hδ1_pos ?_
        intro δ hδ μ z_star x hμ_pos _ hz_gt _ hShear_x hx_z2 hx_p
        have hδ_pos : 0 < δ := hδ.1
        let g6 : Fin 6 → R3 :=
          ![L a (c_min - 2 * δ), L a (c_min + 2 * δ),
            L b (c_min - 2 * δ), L b (c_min + 2 * δ),
            L c (c_min - 2 * δ), L c (c_min + 2 * δ)]
        have hSub6 : ({L s'.1 (c_min - 2 * δ), L s'.1 (c_min + 2 * δ),
                       L s'.2.1 (c_min - 2 * δ), L s'.2.1 (c_min + 2 * δ),
                       L s'.2.2 (c_min - 2 * δ), L s'.2.2 (c_min + 2 * δ)} : Set R3) ⊆
            Set.range g6 := by
          have hV : ∀ j ∈ ({s'.1, s'.2.1, s'.2.2} : Set (Fin V_2d.length)),
              L j (c_min - 2 * δ) ∈ Set.range g6 ∧ L j (c_min + 2 * δ) ∈ Set.range g6 := by
            intro j hj
            rcases hSubS'_abc hj with rfl | rfl | rfl
            · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
            · exact ⟨⟨2, rfl⟩, ⟨3, rfl⟩⟩
            · exact ⟨⟨4, rfl⟩, ⟨5, rfl⟩⟩
          rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact (hV s'.1 (Or.inl rfl)).1
          · exact (hV s'.1 (Or.inl rfl)).2
          · exact (hV s'.2.1 (Or.inr (Or.inl rfl))).1
          · exact (hV s'.2.1 (Or.inr (Or.inl rfl))).2
          · exact (hV s'.2.2 (Or.inr (Or.inr rfl))).1
          · exact (hV s'.2.2 (Or.inr (Or.inr rfl))).2
        obtain ⟨β, hβ_nn, hβ_sum, hx_sum⟩ := hFinHull g6 (convexHull_mono hSub6 hx_p)
        have hβ6_sum : β 0 + β 1 + β 2 + β 3 + β 4 + β 5 = 1 := by
          have h := hβ_sum; simp only [Fin.sum_univ_six] at h; linarith
        let q_cm : ℝ × ℝ := shearB (L c (c_min - 2 * δ))
        let q_cp : ℝ × ℝ := shearB (L c (c_min + 2 * δ))
        have hShear_sum_x : shearB x = (β 0 + β 1) • pt2d a + (β 2 + β 3) • pt2d b +
            β 4 • q_cm + β 5 • q_cp := by
          have hg6_exp : ∑ k : Fin 6, β k • shearB (g6 k) =
              β 0 • shearB (L a (c_min - 2 * δ)) + β 1 • shearB (L a (c_min + 2 * δ)) +
              β 2 • shearB (L b (c_min - 2 * δ)) + β 3 • shearB (L b (c_min + 2 * δ)) +
              β 4 • q_cm + β 5 • q_cp := by
            rw [Fin.sum_univ_six]; rfl
          rw [hx_sum, hShear_sum β g6 hβ_sum, hg6_exp,
              hShear_inact a _ ha_inact, hShear_inact a _ ha_inact, hShear_b, hShear_b]
          module
        have hell_diff : ∀ q : ℝ × ℝ, ‖q - pt2d c‖ ≤ 4 * δ * S_max →
            |ell q - ell (pt2d c)| < D' / 2 := by
          intro q hq_err
          have heq : ell q - ell (pt2d c) =
              ((pt2d b).1 - (pt2d a).1) * (q - pt2d c).2 -
              ((pt2d b).2 - (pt2d a).2) * (q - pt2d c).1 := by
            dsimp only [ell, det2D]
            simp only [Prod.fst_sub, Prod.snd_sub]; ring
          have hc1 : |(q - pt2d c).1| ≤ ‖q - pt2d c‖ := by
            rw [Prod.norm_def]; exact le_max_left _ _
          have hc2 : |(q - pt2d c).2| ≤ ‖q - pt2d c‖ := by
            rw [Prod.norm_def]; exact le_max_right _ _
          have hle1 : |ell q - ell (pt2d c)| ≤ L_ba * (4 * δ * S_max) := by
            rw [heq]
            have ht1 : |((pt2d b).1 - (pt2d a).1) * (q - pt2d c).2 -
                ((pt2d b).2 - (pt2d a).2) * (q - pt2d c).1| ≤
                |(pt2d b).1 - (pt2d a).1| * |(q - pt2d c).2| +
                |(pt2d b).2 - (pt2d a).2| * |(q - pt2d c).1| := by
              calc |((pt2d b).1 - (pt2d a).1) * (q - pt2d c).2 -
                      ((pt2d b).2 - (pt2d a).2) * (q - pt2d c).1|
                  ≤ |((pt2d b).1 - (pt2d a).1) * (q - pt2d c).2| +
                      |((pt2d b).2 - (pt2d a).2) * (q - pt2d c).1| := abs_sub _ _
                _ = |(pt2d b).1 - (pt2d a).1| * |(q - pt2d c).2| +
                      |(pt2d b).2 - (pt2d a).2| * |(q - pt2d c).1| := by rw [abs_mul, abs_mul]
            have ht2 : |(pt2d b).1 - (pt2d a).1| * |(q - pt2d c).2| +
                |(pt2d b).2 - (pt2d a).2| * |(q - pt2d c).1| ≤
                (|(pt2d b).1 - (pt2d a).1| + |(pt2d b).2 - (pt2d a).2|) * (4 * δ * S_max) := by
              nlinarith [abs_nonneg ((pt2d b).1 - (pt2d a).1),
                         abs_nonneg ((pt2d b).2 - (pt2d a).2)]
            dsimp only [L_ba]
            nlinarith
          have hlt1 : L_ba * (4 * δ * S_max) < L_ba * (4 * δ_1 * S_max) :=
            mul_lt_mul_of_pos_left (by nlinarith [hδ.2]) (by linarith)
          have heq_half : L_ba * (4 * δ_1 * S_max) = D' / 2 := by
            dsimp only [δ_1]
            field_simp [show S_max ≠ 0 by linarith, show L_ba ≠ 0 by linarith]
            ring
          linarith
        have heq_m : c_min - 2 * δ = c_min + (-2 * δ) := by ring
        have habs_m : |-2 * δ| = 2 * δ := by rw [neg_mul, abs_neg, abs_of_pos (by linarith)]
        have habs_p : |2 * δ| = 2 * δ := abs_of_pos (by linarith)
        have hcm_close := hell_diff q_cm (by
          dsimp only [q_cm]; rw [heq_m]; exact hShear_err δ hδ_pos c hc_s' (-2 * δ) habs_m)
        have hcp_close := hell_diff q_cp (hShear_err δ hδ_pos c hc_s' (2 * δ) habs_p)
        have hell_zero : β 4 * ell q_cm + β 5 * ell q_cp = 0 := by
          have h1 := congrArg ell hShear_sum_x
          rw [hShear_x] at h1
          have hba : β 0 + β 1 = 1 - β 2 - β 3 - β 4 - β 5 := by linarith
          dsimp only [ell, det2D] at h1 ⊢
          generalize q_cm = u_cm at h1 ⊢
          generalize q_cp = u_cp at h1 ⊢
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hba] at h1 ⊢
          linear_combination -h1
        have hβ45_zero : β 4 = 0 ∧ β 5 = 0 := by
          rcases lt_or_gt_of_ne (show ell (pt2d c) ≠ 0 by
              intro hz; dsimp only [D'] at hD'_pos; rw [hz, abs_zero] at hD'_pos; linarith)
            with hneg | hpos
          · have hD_neg : D' = -ell (pt2d c) := abs_of_neg hneg
            have hcm_lt : ell q_cm < -(D' / 2) := by linarith [(abs_lt.mp hcm_close).2]
            have hcp_lt : ell q_cp < -(D' / 2) := by linarith [(abs_lt.mp hcp_close).2]
            exact ⟨by nlinarith [hβ_nn 4, hβ_nn 5], by nlinarith [hβ_nn 4, hβ_nn 5]⟩
          · have hD_pos : D' = ell (pt2d c) := abs_of_pos hpos
            have hcm_gt : D' / 2 < ell q_cm := by linarith [(abs_lt.mp hcm_close).1]
            have hcp_gt : D' / 2 < ell q_cp := by linarith [(abs_lt.mp hcp_close).1]
            exact ⟨by nlinarith [hβ_nn 4, hβ_nn 5], by nlinarith [hβ_nn 4, hβ_nn 5]⟩
        rcases hβ45_zero with ⟨hβ4_0, hβ5_0⟩
        have hβ23_eq_μ : β 2 + β 3 = μ := by
          rw [hβ4_0, hβ5_0, zero_smul, zero_smul, add_zero, add_zero, hShear_x] at hShear_sum_x
          have h01 : β 0 + β 1 = 1 - (β 2 + β 3) := by linarith
          rw [h01] at hShear_sum_x
          have hsub : (μ - (β 2 + β 3)) • (pt2d b - pt2d a) = 0 := by
            calc (μ - (β 2 + β 3)) • (pt2d b - pt2d a)
                = ((1 - μ) • pt2d a + μ • pt2d b) -
                    ((1 - (β 2 + β 3)) • pt2d a + (β 2 + β 3) • pt2d b) := by module
              _ = 0 := sub_eq_zero.mpr hShear_sum_x
          have hne_ba : pt2d b - pt2d a ≠ 0 := sub_ne_zero.mpr hpab_ne.symm
          linarith [(smul_eq_zero.mp hsub).resolve_right hne_ba]
        have hx_z2_prism : x 2 = c_min + 2 * δ * (β 3 - β 2) := by
          have hx_exp : x = β 0 • L a (c_min - 2 * δ) + β 1 • L a (c_min + 2 * δ) +
              β 2 • L b (c_min - 2 * δ) + β 3 • L b (c_min + 2 * δ) +
              β 4 • L c (c_min - 2 * δ) + β 5 • L c (c_min + 2 * δ) := by
            rw [hx_sum, Fin.sum_univ_six]; rfl
          rw [hx_exp, hβ4_0, hβ5_0, zero_smul, zero_smul, add_zero, add_zero]
          simp only [L, liftPtAtZ, ha_inact, hb_act, ↓reduceIte, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]
          change β 0 * c_min + β 1 * c_min + β 2 * (c_min - 2 * δ) +
            β 3 * (c_min + 2 * δ) = c_min + 2 * δ * (β 3 - β 2)
          have h01 : β 0 + β 1 = 1 - (β 2 + β 3) := by linarith
          linear_combination c_min * h01
        have hle_z2 : x 2 ≤ c_min + 2 * δ * μ := by
          rw [hx_z2_prism, ← hβ23_eq_μ]
          nlinarith [hβ_nn 2]
        nlinarith [hx_z2, hz_gt]
      · 
        obtain ⟨δ_1, hδ1_pos, hOne⟩ :=
          hOneShared a b hab_ne ha_s hb_s ha_s' hb_s' (fun z => hShear_inact a z ha_inact)
        refine hWingReduce δ_1 hδ1_pos ?_
        intro δ hδ μ _ x hμ_pos hμ_lt1 _ _ hShear_x _ hx_p
        exact hOne δ hδ μ x hμ_pos hμ_lt1 hShear_x hx_p
    · by_cases hb_s' : b = s'.1 ∨ b = s'.2.1 ∨ b = s'.2.2
      · 
        obtain ⟨δ_1, hδ1_pos, hOne⟩ :=
          hOneShared b a hab_ne.symm hb_s ha_s hb_s' ha_s' hShear_b
        refine hWingReduce δ_1 hδ1_pos ?_
        intro δ hδ μ _ x hμ_pos hμ_lt1 _ _ hShear_x _ hx_p
        have hShear_swap : shearB x = (1 - (1 - μ)) • pt2d b + (1 - μ) • pt2d a := by
          rw [hShear_x]; module
        exact hOne δ hδ (1 - μ) x (by linarith) (by linarith) hShear_swap hx_p
      · 
        have hDisjSegT' : ∀ q ∈ segment ℝ (pt2d a) (pt2d b), q ∉ triHull2D T' := by
          intro q hq_seg hq_T'
          have hq_T : q ∈ triHull2D T :=
            (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ hpa_memT) (subset_convexHull ℝ _ hpb_memT) hq_seg
          have hq_inter : q ∈ convexHull ℝ
              (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T'.1, T'.2.1, T'.2.2}) := by
            rw [← hConfInter]
            exact ⟨hq_T, hq_T'⟩
          have hInterSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T'.1, T'.2.1, T'.2.2} ⊆
              {pt2d e} := by
            rintro p ⟨hpT, hpT'⟩
            rcases hVertsT_sub hpT with rfl | rfl | rfl
            · exfalso; apply ha_s'
              rcases hpT' with h1 | h2 | h3
              · exact Or.inl (hpt_inj h1)
              · exact Or.inr (Or.inl (hpt_inj h2))
              · exact Or.inr (Or.inr (hpt_inj h3))
            · exfalso; apply hb_s'
              rcases hpT' with h1 | h2 | h3
              · exact Or.inl (hpt_inj h1)
              · exact Or.inr (Or.inl (hpt_inj h2))
              · exact Or.inr (Or.inr (hpt_inj h3))
            · exact rfl
          have hq_eq_e : q = pt2d e := by
            have h := convexHull_mono hInterSub hq_inter
            rwa [convexHull_singleton, Set.mem_singleton_iff] at h
          rw [hq_eq_e, segment_eq_image'] at hq_seg
          rcases hq_seg with ⟨θ, _, hpe_eq⟩
          dsimp only at hpe_eq
          have hsub : pt2d e - pt2d a = θ • (pt2d b - pt2d a) := by
            rw [← hpe_eq]; abel
          have hdet0 : det2D (pt2d b - pt2d a) (pt2d e - pt2d a) = 0 := by
            have hp1 := congrArg Prod.fst hsub
            have hp2 := congrArg Prod.snd hsub
            simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp1 hp2
            dsimp [det2D]
            rw [hp1, hp2]
            ring
          have habs := hPermDet T.1 T.2.1 T.2.2 (pt2d a) (pt2d b) (pt2d e) hDetS
            hpa_memT hpb_memT hpe_memT
            hpab_ne
            (fun h => he_ne_a.symm (hpt_inj h))
            (fun h => he_ne_b.symm (hpt_inj h))
          rw [hdet0, abs_zero] at habs
          linarith
        have hCompSegAB : IsCompact (segment ℝ (pt2d a) (pt2d b)) := hCompSeg (pt2d a) (pt2d b)
        have hNeSeg : (segment ℝ (pt2d a) (pt2d b)).Nonempty :=
          ⟨pt2d a, left_mem_segment ℝ _ _⟩
        have hCompT' : IsCompact (triHull2D T') := hCompTri T'.1 T'.2.1 T'.2.2
        have hNeT' : (triHull2D T').Nonempty :=
          ⟨T'.1, subset_convexHull ℝ _ (Or.inl rfl)⟩
        obtain ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hMin⟩ :=
          (hCompSegAB.prod hCompT').exists_isMinOn (hNeSeg.prod hNeT')
            (continuous_fst.sub continuous_snd).norm.continuousOn
        have hMin' : ∀ p ∈ segment ℝ (pt2d a) (pt2d b) ×ˢ triHull2D T',
            ‖q₁ - q₂‖ ≤ ‖p.1 - p.2‖ := isMinOn_iff.mp hMin
        have hq12_ne : q₁ ≠ q₂ := fun hEq => hDisjSegT' q₁ hq₁ (hEq ▸ hq₂)
        let d₄ : ℝ := ‖q₁ - q₂‖
        have hd₄_pos : 0 < d₄ := norm_pos_iff.mpr (sub_ne_zero.mpr hq12_ne)
        let δ_4 : ℝ := d₄ / (8 * S_max)
        have hδ4_pos : 0 < δ_4 := div_pos hd₄_pos (by linarith)
        refine hWingReduce δ_4 hδ4_pos ?_
        intro δ hδ μ _ x hμ_pos hμ_lt1 _ _ hShear_x _ hx_p
        have hδ_pos : 0 < δ := hδ.1
        have hShearx_seg : shearB x ∈ segment ℝ (pt2d a) (pt2d b) := by
          rw [hShear_x, segment_eq_image]
          exact ⟨μ, ⟨le_of_lt hμ_pos, le_of_lt hμ_lt1⟩, rfl⟩
        let g6 : Fin 6 → R3 :=
          ![L s'.1 (c_min - 2 * δ), L s'.1 (c_min + 2 * δ),
            L s'.2.1 (c_min - 2 * δ), L s'.2.1 (c_min + 2 * δ),
            L s'.2.2 (c_min - 2 * δ), L s'.2.2 (c_min + 2 * δ)]
        have hSub6 : ({L s'.1 (c_min - 2 * δ), L s'.1 (c_min + 2 * δ),
                       L s'.2.1 (c_min - 2 * δ), L s'.2.1 (c_min + 2 * δ),
                       L s'.2.2 (c_min - 2 * δ), L s'.2.2 (c_min + 2 * δ)} : Set R3) ⊆
            Set.range g6 := by
          rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
        obtain ⟨w, hw_nn, hw_sum, hx_sum⟩ := hFinHull g6 (convexHull_mono hSub6 hx_p)
        have hw6 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 := by
          have h := hw_sum; simp only [Fin.sum_univ_six] at h; linarith
        let g6_2d : Fin 6 → ℝ × ℝ := ![T'.1, T'.1, T'.2.1, T'.2.1, T'.2.2, T'.2.2]
        let p_base : ℝ × ℝ :=
          (w 0 + w 1) • T'.1 + (w 2 + w 3) • T'.2.1 + (w 4 + w 5) • T'.2.2
        have hp_base_mem : p_base ∈ triHull2D T' :=
          hMemHull3 T'.1 T'.2.1 T'.2.2 (w 0 + w 1) (w 2 + w 3) (w 4 + w 5)
            (add_nonneg (hw_nn 0) (hw_nn 1))
            (add_nonneg (hw_nn 2) (hw_nn 3))
            (add_nonneg (hw_nn 4) (hw_nn 5))
            (by linarith)
        have hp_base_sum : p_base = ∑ k : Fin 6, w k • g6_2d k := by
          have hg6_exp : ∑ k : Fin 6, w k • g6_2d k =
              w 0 • T'.1 + w 1 • T'.1 + w 2 • T'.2.1 + w 3 • T'.2.1 +
              w 4 • T'.2.2 + w 5 • T'.2.2 := by
            rw [Fin.sum_univ_six]; rfl
          rw [hg6_exp]
          dsimp only [p_base]
          module
        have hEach6 : ∀ k : Fin 6, ‖shearB (g6 k) - g6_2d k‖ ≤ 4 * δ * S_max := by
          intro k
          have heq_m : c_min - 2 * δ = c_min + (-2 * δ) := by ring
          have habs_m : |-2 * δ| = 2 * δ := by rw [neg_mul, abs_neg, abs_of_pos (by linarith)]
          have habs_p : |2 * δ| = 2 * δ := abs_of_pos (by linarith)
          fin_cases k
          · dsimp [g6, g6_2d, T', eval2DTri]; rw [heq_m]
            exact hShear_err δ hδ_pos s'.1 (Or.inl rfl) (-2 * δ) habs_m
          · dsimp [g6, g6_2d, T', eval2DTri]
            exact hShear_err δ hδ_pos s'.1 (Or.inl rfl) (2 * δ) habs_p
          · dsimp [g6, g6_2d, T', eval2DTri]; rw [heq_m]
            exact hShear_err δ hδ_pos s'.2.1 (Or.inr (Or.inl rfl)) (-2 * δ) habs_m
          · dsimp [g6, g6_2d, T', eval2DTri]
            exact hShear_err δ hδ_pos s'.2.1 (Or.inr (Or.inl rfl)) (2 * δ) habs_p
          · dsimp [g6, g6_2d, T', eval2DTri]; rw [heq_m]
            exact hShear_err δ hδ_pos s'.2.2 (Or.inr (Or.inr rfl)) (-2 * δ) habs_m
          · dsimp [g6, g6_2d, T', eval2DTri]
            exact hShear_err δ hδ_pos s'.2.2 (Or.inr (Or.inr rfl)) (2 * δ) habs_p
        have hdiff_le : ‖shearB x - p_base‖ ≤ 4 * δ * S_max := by
          have hsub : shearB x - p_base = ∑ k : Fin 6, w k • (shearB (g6 k) - g6_2d k) := by
            rw [hx_sum, hShear_sum w g6 hw_sum, hp_base_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
          rw [hsub]
          calc ‖∑ k : Fin 6, w k • (shearB (g6 k) - g6_2d k)‖
              ≤ ∑ k : Fin 6, ‖w k • (shearB (g6 k) - g6_2d k)‖ := norm_sum_le _ _
            _ = ∑ k : Fin 6, w k * ‖shearB (g6 k) - g6_2d k‖ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [norm_smul, Real.norm_of_nonneg (hw_nn k)]
            _ ≤ ∑ k : Fin 6, w k * (4 * δ * S_max) :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hEach6 k) (hw_nn k)
            _ = (∑ k : Fin 6, w k) * (4 * δ * S_max) := (Finset.sum_mul _ _ _).symm
            _ = 4 * δ * S_max := by rw [hw_sum, one_mul]
        have hlt_d4 : 4 * δ * S_max < d₄ := by
          have h1' : 4 * δ * S_max < 4 * δ_4 * S_max :=
            mul_lt_mul_of_pos_right (by linarith [hδ.2]) (by linarith)
          have h2' : 4 * δ_4 * S_max = d₄ / 2 := by
            dsimp only [δ_4]; field_simp [show S_max ≠ 0 by linarith]; ring
          linarith
        have hge_d4 : d₄ ≤ ‖shearB x - p_base‖ := hMin' (shearB x, p_base) ⟨hShearx_seg, hp_base_mem⟩
        linarith

  
  intro c_min V_2d M_act slopes all_tris K_avoid hNodup hConf2D hKAvoid
  
  have hKAvoid_all : ∃ δ_K : ℝ, 0 < δ_K ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_K,
      ∀ t ∈ K_avoid, ∀ s ∈ all_tris, ∀ x ∈ surfTriHull t,
        x ∉ prismHullAt c_min V_2d M_act slopes δ s ∨
        ∃ i : Fin V_2d.length,
          (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧ i ∉ M_act ∧
          x = liftPtAtZ c_min V_2d M_act slopes i c_min := by
    refine hListPosMin K_avoid
      (fun t δ => ∀ s ∈ all_tris, ∀ x ∈ surfTriHull t,
        x ∉ prismHullAt c_min V_2d M_act slopes δ s ∨
        ∃ i : Fin V_2d.length,
          (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧ i ∉ M_act ∧
          x = liftPtAtZ c_min V_2d M_act slopes i c_min) ?_
    intro t ht
    refine hListPosMin all_tris
      (fun s δ => ∀ x ∈ surfTriHull t,
        x ∉ prismHullAt c_min V_2d M_act slopes δ s ∨
        ∃ i : Fin V_2d.length,
          (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧ i ∉ M_act ∧
          x = liftPtAtZ c_min V_2d M_act slopes i c_min) ?_
    intro s hs
    have hDet_s : 0 < det2D ((eval2DTri V_2d s).2.1 - (eval2DTri V_2d s).1)
                            ((eval2DTri V_2d s).2.2 - (eval2DTri V_2d s).1) :=
      hConf2D.2.1 (eval2DTri V_2d s) (List.mem_map_of_mem hs)
    refine hSingleKAvoid c_min V_2d M_act slopes s t hDet_s ?_
    intro x hxt hxs
    obtain ⟨i, his, hi_inact, hx_eq, hx_vert, hDisj3⟩ := hKAvoid t ht x hxt s hs hxs
    refine ⟨i, his, hi_inact, hx_eq, hx_vert, ?_⟩
    rcases hDisj3 with h1 | h2 | ⟨w_seg, hSlice, hw_ne, hInterAll⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · right; right
      refine ⟨w_seg, hSlice, hw_ne, Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        rw [← hInterAll]
        exact ⟨hz.1, Set.mem_iUnion₂.mpr ⟨s, hs, hz.2⟩⟩
      · intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨left_mem_segment ℝ x w_seg, hxs⟩

  
  have hUpperWingsFor : ∀ (sl : Fin V_2d.length → ℝ × ℝ),
      let L_sl := liftPtAtZ c_min V_2d M_act sl
      ∃ δ_up : ℝ, 0 < δ_up ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_up,
        ∀ a b : Fin V_2d.length, a ∉ M_act → b ∈ M_act →
          (∃ s ∈ all_tris,
            (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) ∧
            (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2)) →
          ∀ z_hi : ℝ, c_min + 2 * δ ≤ z_hi →
            ∀ x ∈ convexHull ℝ ({L_sl a c_min, L_sl b (c_min + 2 * δ), L_sl b z_hi} : Set R3),
              (∀ s' ∈ all_tris, x ∉ prismHullAt c_min V_2d M_act sl δ s') ∨
              x ∈ segment ℝ (L_sl a c_min) (L_sl b (c_min + 2 * δ)) := by
    intro sl L_sl
    let pairs := (List.finRange V_2d.length).flatMap fun a =>
      (List.finRange V_2d.length).flatMap fun b =>
        all_tris.flatMap fun s =>
          all_tris.map fun s' => (a, b, s, s')
    obtain ⟨δ_up, hδ_up_pos, hEachQ⟩ := hListPosMin pairs
      (fun q δ =>
        q.1 ∉ M_act → q.2.1 ∈ M_act →
        (q.1 = q.2.2.1.1 ∨ q.1 = q.2.2.1.2.1 ∨ q.1 = q.2.2.1.2.2) →
        (q.2.1 = q.2.2.1.1 ∨ q.2.1 = q.2.2.1.2.1 ∨ q.2.1 = q.2.2.1.2.2) →
        ∀ z_hi : ℝ, c_min + 2 * δ ≤ z_hi →
          ∀ x ∈ convexHull ℝ ({L_sl q.1 c_min, L_sl q.2.1 (c_min + 2 * δ), L_sl q.2.1 z_hi} : Set R3),
            x ∉ prismHullAt c_min V_2d M_act sl δ q.2.2.2 ∨
            x ∈ segment ℝ (L_sl q.1 c_min) (L_sl q.2.1 (c_min + 2 * δ)))
      (by
        rintro ⟨a, b, s, s'⟩ hmem
        simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hmem
        rcases hmem with ⟨a₀, _, b₀, _, s₀, hs₀, s'₀, hs'₀, rfl, rfl, rfl, rfl⟩
        by_cases hCond : a₀ ∉ M_act ∧ b₀ ∈ M_act ∧
            (a₀ = s₀.1 ∨ a₀ = s₀.2.1 ∨ a₀ = s₀.2.2) ∧
            (b₀ = s₀.1 ∨ b₀ = s₀.2.1 ∨ b₀ = s₀.2.2)
        · rcases hCond with ⟨ha, hb, has, hbs⟩
          have hmem_s : eval2DTri V_2d s₀ ∈ all_tris.map (eval2DTri V_2d) :=
            List.mem_map_of_mem hs₀
          have hmem_s' : eval2DTri V_2d s'₀ ∈ all_tris.map (eval2DTri V_2d) :=
            List.mem_map_of_mem hs'₀
          obtain ⟨δ_w, hδ_w_pos, hAtW⟩ :=
            hSingleUpperWing c_min V_2d M_act sl a₀ b₀ s₀ s'₀ hNodup ha hb has hbs
              (hConf2D.2.1 _ hmem_s) (hConf2D.2.1 _ hmem_s')
              (hConf2D.2.2.2 _ hmem_s _ hmem_s')
          exact ⟨δ_w, hδ_w_pos, fun δ hδ _ _ _ _ => hAtW δ hδ⟩
        · refine ⟨1, zero_lt_one, fun _ _ ha hb has hbs => ?_⟩
          exact False.elim (hCond ⟨ha, hb, has, hbs⟩))
    refine ⟨δ_up, hδ_up_pos, ?_⟩
    intro δ hδ a b ha hb ⟨s, hs, has, hbs⟩ z_hi hzhi x hx
    by_cases hx_seg : x ∈ segment ℝ (L_sl a c_min) (L_sl b (c_min + 2 * δ))
    · exact Or.inr hx_seg
    · left
      intro s' hs'
      have hq_mem : (a, b, s, s') ∈ pairs :=
        List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
            List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨s', hs', rfl⟩⟩⟩⟩
      exact (hEachQ δ hδ (a, b, s, s') hq_mem ha hb has hbs z_hi hzhi x hx).resolve_right hx_seg

  
  let negSlopes : Fin V_2d.length → ℝ × ℝ := fun i => (-(slopes i).1, -(slopes i).2)
  obtain ⟨δ_K, hδ_K_pos, hKAt⟩ := hKAvoid_all
  obtain ⟨δ_hi, hδ_hi_pos, hHiAt⟩ := hUpperWingsFor slopes
  obtain ⟨δ_lo, hδ_lo_pos, hLoAt⟩ := hUpperWingsFor negSlopes

  let ρ_lin : R3 →ₗ[ℝ] R3 := {
    toFun := fun y => BraidClosure.mkR3 (y 0) (y 1) (-(y 2))
    map_add' := fun x y => by ext i; (fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]); ring
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]
  }
  let ρ : R3 →ᵃ[ℝ] R3 :=
    ρ_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 0 (2 * c_min))
  have hρ_eval : ∀ y : R3, ρ y = BraidClosure.mkR3 (y 0) (y 1) (2 * c_min - y 2) := by
    intro y
    ext i
    (fin_cases i <;> simp [ρ, ρ_lin, BraidClosure.mkR3, PiLp.add_apply]); ring
  have hρ_invol : ∀ y : R3, ρ (ρ y) = y := by
    intro y
    rw [hρ_eval, hρ_eval]
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hρ_lift : ∀ (i : Fin V_2d.length) (z : ℝ),
      ρ (liftPtAtZ c_min V_2d M_act slopes i z) =
        liftPtAtZ c_min V_2d M_act negSlopes i (2 * c_min - z) := by
    intro i z
    dsimp only [liftPtAtZ, negSlopes]
    by_cases hi : i ∈ M_act
    · simp only [hi, ↓reduceIte, hρ_eval]
      ext idx
      fin_cases idx <;> simp [BraidClosure.mkR3] <;> ring
    · simp only [hi, ↓reduceIte, hρ_eval, embedXYAtZ]
      ext idx
      (fin_cases idx <;> simp [BraidClosure.mkR3]); ring
  have hρ_prism : ∀ (δ : ℝ) (s' : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length) (x : R3),
      x ∈ prismHullAt c_min V_2d M_act slopes δ s' →
      ρ x ∈ prismHullAt c_min V_2d M_act negSlopes δ s' := by
    intro δ s' x hx
    have himg : ρ x ∈ ρ '' prismHullAt c_min V_2d M_act slopes δ s' :=
      Set.mem_image_of_mem ρ hx
    dsimp only [prismHullAt] at himg ⊢
    rw [ρ.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    have hz_m : 2 * c_min - (c_min - 2 * δ) = c_min + 2 * δ := by ring
    have hz_p : 2 * c_min - (c_min + 2 * δ) = c_min - 2 * δ := by ring
    rintro _ ⟨y, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · rw [hρ_lift, hz_m]; exact Or.inr (Or.inl rfl)
    · rw [hρ_lift, hz_p]; exact Or.inl rfl
    · rw [hρ_lift, hz_m]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hρ_lift, hz_p]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hρ_lift, hz_m]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rw [hρ_lift, hz_p]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

  let δ_clear : ℝ := min δ_K (min δ_hi δ_lo)
  refine ⟨δ_clear, lt_min hδ_K_pos (lt_min hδ_hi_pos hδ_lo_pos), ?_⟩
  intro δ hδ
  dsimp only
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt_K : δ < δ_K := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ_lt_hi : δ < δ_hi := lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_lt_lo : δ < δ_lo := lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · 
    intro t ht x hxt
    by_cases hx_in : x ∈ ⋃ s ∈ all_tris, prismHullAt c_min V_2d M_act slopes δ s
    · rcases Set.mem_iUnion₂.mp hx_in with ⟨s, hs, hxs⟩
      rcases hKAt δ ⟨hδ_pos, hδ_lt_K⟩ t ht s hs x hxt with hx_not | ⟨i, his, hi_inact, hx_eq⟩
      · exact absurd hxs hx_not
      · exact Or.inr ⟨i, s, hs, his, hi_inact, hx_eq⟩
    · exact Or.inl hx_in
  · 
    intro a b ha hb hEdge
    refine ⟨?_, ?_⟩
    · 
      intro z_hi hzhi x hx
      rcases hHiAt δ ⟨hδ_pos, hδ_lt_hi⟩ a b ha hb hEdge z_hi hzhi x hx with hOutAll | hxSeg
      · left
        intro hx_in
        rcases Set.mem_iUnion₂.mp hx_in with ⟨s', hs', hxs'⟩
        exact hOutAll s' hs' hxs'
      · exact Or.inr hxSeg
    · 
      intro z_lo hzlo x hx
      let z_hi' : ℝ := 2 * c_min - z_lo
      have hzhi' : c_min + 2 * δ ≤ z_hi' := by dsimp only [z_hi']; linarith
      have hρx_wing : ρ x ∈ convexHull ℝ
          ({liftPtAtZ c_min V_2d M_act negSlopes a c_min,
            liftPtAtZ c_min V_2d M_act negSlopes b (c_min + 2 * δ),
            liftPtAtZ c_min V_2d M_act negSlopes b z_hi'} : Set R3) := by
        have himg : ρ x ∈ ρ '' convexHull ℝ
            ({liftPtAtZ c_min V_2d M_act slopes a c_min,
              liftPtAtZ c_min V_2d M_act slopes b z_lo,
              liftPtAtZ c_min V_2d M_act slopes b (c_min - 2 * δ)} : Set R3) :=
          Set.mem_image_of_mem ρ hx
        rw [ρ.image_convexHull] at himg
        refine convexHull_mono ?_ himg
        have hz_c : 2 * c_min - c_min = c_min := by ring
        have hz_m : 2 * c_min - (c_min - 2 * δ) = c_min + 2 * δ := by ring
        rintro _ ⟨y, rfl | rfl | rfl, rfl⟩
        · rw [hρ_lift, hz_c]; exact Or.inl rfl
        · rw [hρ_lift]; exact Or.inr (Or.inr rfl)
        · rw [hρ_lift, hz_m]; exact Or.inr (Or.inl rfl)
      rcases hLoAt δ ⟨hδ_pos, hδ_lt_lo⟩ a b ha hb hEdge z_hi' hzhi' (ρ x) hρx_wing with
          hOutNeg | hSegNeg
      · left
        intro hx_in
        rcases Set.mem_iUnion₂.mp hx_in with ⟨s', hs', hxs'⟩
        exact hOutNeg s' hs' (hρ_prism δ s' x hxs')
      · right
        have himg_seg : ρ (ρ x) ∈ ρ '' segment ℝ
            (liftPtAtZ c_min V_2d M_act negSlopes a c_min)
            (liftPtAtZ c_min V_2d M_act negSlopes b (c_min + 2 * δ)) :=
          Set.mem_image_of_mem ρ hSegNeg
        rw [hρ_invol, ← convexHull_pair, ρ.image_convexHull, Set.image_pair, convexHull_pair]
          at himg_seg
        have ha_eq : ρ (liftPtAtZ c_min V_2d M_act negSlopes a c_min) =
            liftPtAtZ c_min V_2d M_act slopes a c_min := by
          have h1 := congrArg ρ (hρ_lift a c_min)
          rw [hρ_invol, show 2 * c_min - c_min = c_min by ring] at h1
          exact h1.symm
        have hb_eq : ρ (liftPtAtZ c_min V_2d M_act negSlopes b (c_min + 2 * δ)) =
            liftPtAtZ c_min V_2d M_act slopes b (c_min - 2 * δ) := by
          have h1 := congrArg ρ (hρ_lift b (c_min - 2 * δ))
          rw [hρ_invol, show 2 * c_min - (c_min - 2 * δ) = c_min + 2 * δ by ring] at h1
          exact h1.symm
        rwa [ha_eq, hb_eq] at himg_seg


theorem pinched_bicollar_tet_slide_global_homeo_in_mesh : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length))
      (slopes : Fin V_2d.length → ℝ × ℝ)
      (ear_sub all_tris : List (Fin V_2d.length × Fin V_2d.length × Fin V_2d.length))
      (K_avoid : List (R3 × R3 × R3)),
      V_2d.Nodup →
      IsConforming2DTriList (all_tris.map (eval2DTri V_2d)) →
      (∀ t ∈ ear_sub, t ∈ all_tris) →
      (∀ t ∈ all_tris, t.1 ∈ M_act ∨ t.2.1 ∈ M_act ∨ t.2.2 ∈ M_act) →
      (∀ f : Fin V_2d.length × Fin V_2d.length, f.1 ≠ f.2 →
        (∃! t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length,
          t ∈ all_tris ∧
          (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
          (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2)) →
        f.1 ∉ M_act ∧ f.2 ∉ M_act) →
      (∀ t ∈ K_avoid, ∀ x ∈ surfTriHull t, ∀ s ∈ all_tris,
        x ∈ embedXYAtZ c_min '' triHull2D (eval2DTri V_2d s) →
        ∃ i : Fin V_2d.length,
          (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧
          i ∉ M_act ∧
          x = embedXYAtZ c_min (V_2d[i.val]'i.isLt) ∧
          x ∈ surfTriVerts t ∧
          ((∀ u ∈ surfTriVerts t, u ≠ x → c_min < u 2) ∨
           (∀ u ∈ surfTriVerts t, u ≠ x → u 2 < c_min) ∨
           (∃ w_seg : R3,
             surfTriHull t ∩ {y : R3 | y 2 = c_min} = segment ℝ x w_seg ∧
             w_seg ≠ x ∧
             segment ℝ x w_seg ∩
               (⋃ r ∈ all_tris, embedXYAtZ c_min '' triHull2D (eval2DTri V_2d r)) = {x}))) →
      ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₂,
        ∀ (z_dep z_elev : Fin V_2d.length → ℝ),
          (∀ i ∈ M_act, z_dep i ∈ Set.Ioo (c_min - δ) c_min ∧ z_elev i ∈ Set.Ioo c_min (c_min + δ)) →
          (∀ i ∉ M_act, z_dep i = c_min ∧ z_elev i = c_min) →
          ∃ Φ₁ Φ₁_inv : R3 → R3,
            let L := liftPtAtZ c_min V_2d M_act slopes
            IsGlobalPLHomeoR3 Φ₁ Φ₁_inv ∧
            (∀ x ∈ surfCarrier K_avoid, Φ₁ x = x) ∧
            (∀ x : R3, 2 * δ ≤ |x 2 - c_min| → Φ₁ x = x) ∧
            (∀ a b : Fin V_2d.length, a ∉ M_act → b ∈ M_act →
              (∃ s ∈ all_tris,
                (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) ∧
                (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2)) →
              (∀ z_hi : ℝ, c_min + 2 * δ ≤ z_hi →
                ∀ x ∈ convexHull ℝ ({L a c_min, L b (c_min + 2 * δ), L b z_hi} : Set R3),
                  Φ₁ x = x) ∧
              (∀ z_lo : ℝ, z_lo ≤ c_min - 2 * δ →
                ∀ x ∈ convexHull ℝ ({L a c_min, L b z_lo, L b (c_min - 2 * δ)} : Set R3),
                  Φ₁ x = x)) ∧
            Φ₁ '' (⋃ t ∈ ear_sub, surfTriHull (L t.1 (z_elev t.1), L t.2.1 (z_elev t.2.1), L t.2.2 (z_elev t.2.2))) =
              (⋃ t ∈ ear_sub, surfTriHull (L t.1 (z_dep t.1), L t.2.1 (z_dep t.2.1), L t.2.2 (z_dep t.2.2))) ∧
            (∀ a b : Fin V_2d.length, a ≠ b →
              (∃ s ∈ all_tris,
                (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) ∧
                (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2)) →
              Φ₁ '' collarWallSet c_min V_2d M_act slopes z_elev (fun _ => c_min + 2 * δ) a b =
                collarWallSet c_min V_2d M_act slopes z_dep (fun _ => c_min + 2 * δ) a b ∧
              Φ₁ '' collarWallSet c_min V_2d M_act slopes (fun _ => c_min - 2 * δ) z_elev a b =
                collarWallSet c_min V_2d M_act slopes (fun _ => c_min - 2 * δ) z_dep a b) :=
by
  intro c_min V_2d M_act slopes ear_sub all_tris K_avoid hNodup hConf2D hEarSub hAllAct hBdryPinch hKAvoid
  obtain ⟨hTetsNe, hBdrySlot, hMidCap, hWallFaces, δ_conf, hδ_conf_pos, hConfAt⟩ :=
    pinched_bicollar_tet_det_and_conformity c_min V_2d M_act slopes all_tris
      hNodup hConf2D hAllAct hBdryPinch
  obtain ⟨δ_clear, hδ_clear_pos, hClearAt⟩ :=
    pinched_bicollar_avoid_and_wing_clearance c_min V_2d M_act slopes all_tris K_avoid
      hNodup hConf2D hKAvoid
  refine ⟨min δ_conf δ_clear, lt_min hδ_conf_pos hδ_clear_pos, ?_⟩
  intro δ hδ z_dep z_elev hz_act hz_inact
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt_conf : δ < δ_conf := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ_lt_clear : δ < δ_clear := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hz_elev_mid : ∀ i ∈ M_act, z_elev i ∈ Set.Ioo (c_min - δ) (c_min + δ) := by
    intro i hi
    exact ⟨by linarith [(hz_act i hi).2.1], (hz_act i hi).2.2⟩
  have hz_elev_inact : ∀ i ∉ M_act, z_elev i = c_min := fun i hi => (hz_inact i hi).2
  have hz_dep_mid : ∀ i ∈ M_act, z_dep i ∈ Set.Ioo (c_min - δ) (c_min + δ) := by
    intro i hi
    exact ⟨(hz_act i hi).1.1, by linarith [(hz_act i hi).1.2]⟩
  have hz_dep_inact : ∀ i ∉ M_act, z_dep i = c_min := fun i hi => (hz_inact i hi).1
  let tets := bicollarCombTets V_2d M_act all_tris
  let pos_dom := bicEval c_min V_2d M_act slopes δ z_elev
  let pos_tgt := bicEval c_min V_2d M_act slopes δ z_dep
  obtain ⟨hDetDom, hDisjDom, hHullDom, hSubPrismDom⟩ :=
    hConfAt δ ⟨hδ_pos, hδ_lt_conf⟩ z_elev hz_elev_mid hz_elev_inact
  obtain ⟨hDetTgt, hDisjTgt, hHullTgt, _⟩ :=
    hConfAt δ ⟨hδ_pos, hδ_lt_conf⟩ z_dep hz_dep_mid hz_dep_inact
  have hBdryFix : ∀ f : Finset (Fin (3 * V_2d.length)), f.card = 3 →
      (∃! q : Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length),
        q ∈ tets ∧ f ⊆ tetFinset q) →
      ∀ v ∈ f, pos_dom v = pos_tgt v := by
    intro f hf3 hUniq v hv
    have hSlot := hBdrySlot f hf3 hUniq v hv
    dsimp only [pos_dom, pos_tgt, bicEval]
    rcases hSlot with hInact | hr0 | hr2
    · simp only [hInact, ↓reduceIte]
    · by_cases hAct : (⟨v.val / 3, by omega⟩ : Fin V_2d.length) ∈ M_act
      · simp only [hAct, hr0, ↓reduceIte]
      · simp only [hAct, ↓reduceIte]
    · by_cases hAct : (⟨v.val / 3, by omega⟩ : Fin V_2d.length) ∈ M_act
      · have hr0 : v.val % 3 ≠ 0 := by omega
        have hr1 : v.val % 3 ≠ 1 := by omega
        simp only [hAct, hr0, hr1, ↓reduceIte]
      · simp only [hAct, ↓reduceIte]
  obtain ⟨Φ₁, Φ₁_inv, hPL, hΦ₁_on, _, hΦ₁_out⟩ :=
    abstract_conforming_tet_bijection_global_pl_homeo
      static_box_kf_and_cone_tet_partition.1
      simple_poly_ball_clearance_and_gp_point.2
      global_pl_comp_arrangement_and_hull_push.2.1
      (3 * V_2d.length) pos_dom pos_tgt tets
      hTetsNe
      (fun q hq => ⟨hDetDom q hq, hDetTgt q hq⟩)
      hDisjDom hDisjTgt hHullDom hHullTgt hBdryFix
  let L := liftPtAtZ c_min V_2d M_act slopes
  let P_env := ⋃ s ∈ all_tris, prismHullAt c_min V_2d M_act slopes δ s
  obtain ⟨hAvoidClear, hWingClear⟩ := hClearAt δ ⟨hδ_pos, hδ_lt_clear⟩
  have hL_inact : ∀ (i : Fin V_2d.length) (z : ℝ), i ∉ M_act → L i z = L i c_min := by
    intro i z hi
    dsimp only [L, liftPtAtZ]
    simp only [hi, ↓reduceIte]
  have hL_z2 : ∀ (i : Fin V_2d.length) (z : ℝ),
      (L i z) 2 = if i ∈ M_act then z else c_min := by
    intro i z
    dsimp only [L, liftPtAtZ, embedXYAtZ]
    split_ifs <;> simp [BraidClosure.mkR3]
  have hBicEval_idx0 : ∀ (z_mid : Fin V_2d.length → ℝ) (i : Fin V_2d.length),
      bicEval c_min V_2d M_act slopes δ z_mid (bicIdx M_act i ⟨0, by decide⟩) =
        L i (c_min - 2 * δ) := by
    intro z_mid i
    by_cases hi : i ∈ M_act
    · have hdiv : (bicIdx M_act i ⟨0, by decide⟩).val / 3 = i.val := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      have hfin : (⟨(bicIdx M_act i ⟨0, by decide⟩).val / 3, by omega⟩ : Fin V_2d.length) = i :=
        Fin.ext hdiv
      have hmod : (bicIdx M_act i ⟨0, by decide⟩).val % 3 = 0 := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      dsimp only [bicEval]
      rw [hfin, hmod]
      simp only [hi, ↓reduceIte]
      rfl
    · have hdiv : (bicIdx M_act i ⟨0, by decide⟩).val / 3 = i.val := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      have hfin : (⟨(bicIdx M_act i ⟨0, by decide⟩).val / 3, by omega⟩ : Fin V_2d.length) = i :=
        Fin.ext hdiv
      dsimp only [bicEval]
      rw [hfin]
      simp only [hi, ↓reduceIte]
      exact (hL_inact i (c_min - 2 * δ) hi).symm
  have hBicEval_idx1 : ∀ (z_mid : Fin V_2d.length → ℝ),
      (∀ j ∉ M_act, z_mid j = c_min) →
      ∀ (i : Fin V_2d.length),
        bicEval c_min V_2d M_act slopes δ z_mid (bicIdx M_act i ⟨1, by decide⟩) =
          L i (z_mid i) := by
    intro z_mid hz_mid i
    by_cases hi : i ∈ M_act
    · have hdiv : (bicIdx M_act i ⟨1, by decide⟩).val / 3 = i.val := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      have hfin : (⟨(bicIdx M_act i ⟨1, by decide⟩).val / 3, by omega⟩ : Fin V_2d.length) = i :=
        Fin.ext hdiv
      have hmod1 : (bicIdx M_act i ⟨1, by decide⟩).val % 3 = 1 := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      dsimp only [bicEval]
      rw [hfin, hmod1]
      simp [hi]
      rfl
    · have hdiv : (bicIdx M_act i ⟨1, by decide⟩).val / 3 = i.val := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      have hfin : (⟨(bicIdx M_act i ⟨1, by decide⟩).val / 3, by omega⟩ : Fin V_2d.length) = i :=
        Fin.ext hdiv
      dsimp only [bicEval]
      rw [hfin, hz_mid i hi]
      simp only [hi, ↓reduceIte]
      rfl
  have hBicEval_idx2 : ∀ (z_mid : Fin V_2d.length → ℝ) (i : Fin V_2d.length),
      bicEval c_min V_2d M_act slopes δ z_mid (bicIdx M_act i ⟨2, by decide⟩) =
        L i (c_min + 2 * δ) := by
    intro z_mid i
    by_cases hi : i ∈ M_act
    · have hdiv : (bicIdx M_act i ⟨2, by decide⟩).val / 3 = i.val := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      have hfin : (⟨(bicIdx M_act i ⟨2, by decide⟩).val / 3, by omega⟩ : Fin V_2d.length) = i :=
        Fin.ext hdiv
      have hmod0 : (bicIdx M_act i ⟨2, by decide⟩).val % 3 ≠ 0 := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      have hmod1 : (bicIdx M_act i ⟨2, by decide⟩).val % 3 ≠ 1 := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      dsimp only [bicEval]
      rw [hfin]
      simp only [hi, hmod0, hmod1, ↓reduceIte]
      rfl
    · have hdiv : (bicIdx M_act i ⟨2, by decide⟩).val / 3 = i.val := by
        simp only [bicIdx, hi, ↓reduceIte]; omega
      have hfin : (⟨(bicIdx M_act i ⟨2, by decide⟩).val / 3, by omega⟩ : Fin V_2d.length) = i :=
        Fin.ext hdiv
      dsimp only [bicEval]
      rw [hfin]
      simp only [hi, ↓reduceIte]
      exact (hL_inact i (c_min + 2 * δ) hi).symm
  have hAffFix_convex : ∀ (A : R3 →ᵃ[ℝ] R3), Convex ℝ {y : R3 | A y = y} := by
    intro A y₁ hy₁ y₂ hy₂ a b _ _ hab
    change A (a • y₁ + b • y₂) = a • y₁ + b • y₂
    have hcomb : a • y₁ + b • y₂ = b • (y₂ -ᵥ y₁) +ᵥ y₁ := by
      have ha : a = 1 - b := by linarith
      rw [ha, vsub_eq_sub, vadd_eq_add, sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb, A.map_vadd, LinearMap.map_smul, A.linear_apply_vsub, hy₁, hy₂]
  have hTetMap_vert : ∀ q ∈ tets, ∀ v ∈ tetFinset q,
      tetAffineMap (evalCombTet pos_dom q) (evalCombTet pos_tgt q) (pos_dom v) = pos_tgt v := by
    intro q hq v hv
    have hV := (static_box_kf_and_cone_tet_partition.1
      (evalCombTet pos_dom q) (evalCombTet pos_tgt q) (hDetDom q hq) (hDetTgt q hq)).2.2.2.1
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hV.1
    · exact hV.2.1
    · exact hV.2.2.1
    · exact hV.2.2.2
  have hEdgeFix : ∀ q ∈ tets, ∀ v₀ ∈ tetFinset q, ∀ v₁ ∈ tetFinset q,
      pos_dom v₀ = pos_tgt v₀ → pos_dom v₁ = pos_tgt v₁ →
      ∀ x ∈ segment ℝ (pos_dom v₀) (pos_dom v₁), Φ₁ x = x := by
    intro q hq v₀ hv₀ v₁ hv₁ hEq0 hEq1 x hx
    rw [← convexHull_pair (pos_dom v₀) (pos_dom v₁)] at hx
    have hSubDom : ({pos_dom v₀, pos_dom v₁} : Set R3) ⊆ pos_dom '' ↑(tetFinset q) := by
      rintro y (rfl | rfl)
      · exact Set.mem_image_of_mem pos_dom hv₀
      · exact Set.mem_image_of_mem pos_dom hv₁
    have hx_tet : x ∈ convexHull ℝ (pos_dom '' ↑(tetFinset q)) :=
      convexHull_mono hSubDom hx
    rw [hΦ₁_on q hq x hx_tet]
    let A := tetAffineMap (evalCombTet pos_dom q) (evalCombTet pos_tgt q)
    have hSubFix : ({pos_dom v₀, pos_dom v₁} : Set R3) ⊆ {y : R3 | A y = y} := by
      rintro y (rfl | rfl)
      · change A (pos_dom v₀) = pos_dom v₀
        rw [hTetMap_vert q hq v₀ hv₀, hEq0]
      · change A (pos_dom v₁) = pos_dom v₁
        rw [hTetMap_vert q hq v₁ hv₁, hEq1]
    exact convexHull_min hSubFix (hAffFix_convex A) hx
  have hFaceImg : ∀ q ∈ tets, ∀ (v₀ v₁ v₂ : Fin (3 * V_2d.length)),
      ({v₀, v₁, v₂} : Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q →
      Φ₁ '' surfTriHull (pos_dom v₀, pos_dom v₁, pos_dom v₂) =
        surfTriHull (pos_tgt v₀, pos_tgt v₁, pos_tgt v₂) := by
    intro q hq v₀ v₁ v₂ hSub
    have hv₀ : v₀ ∈ tetFinset q := hSub (by simp)
    have hv₁ : v₁ ∈ tetFinset q := hSub (by simp)
    have hv₂ : v₂ ∈ tetFinset q := hSub (by simp)
    have hSubDom : ({pos_dom v₀, pos_dom v₁, pos_dom v₂} : Set R3) ⊆ pos_dom '' ↑(tetFinset q) := by
      rintro y (rfl | rfl | rfl)
      · exact Set.mem_image_of_mem pos_dom hv₀
      · exact Set.mem_image_of_mem pos_dom hv₁
      · exact Set.mem_image_of_mem pos_dom hv₂
    have hEqOn : Set.EqOn Φ₁ (tetAffineMap (evalCombTet pos_dom q) (evalCombTet pos_tgt q))
        (surfTriHull (pos_dom v₀, pos_dom v₁, pos_dom v₂)) := by
      intro x hx
      exact hΦ₁_on q hq x (convexHull_mono hSubDom hx)
    rw [hEqOn.image_eq]
    dsimp only [surfTriHull, surfTriVerts]
    rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      hTetMap_vert q hq v₀ hv₀, hTetMap_vert q hq v₁ hv₁, hTetMap_vert q hq v₂ hv₂]
  have hOutPenv : ∀ x : R3, x ∉ P_env → Φ₁ x = x := by
    intro x hxOut
    refine (hΦ₁_out x ?_).1
    intro hxIn
    rcases Set.mem_iUnion₂.mp hxIn with ⟨q, hq, hxq⟩
    obtain ⟨s, hs, hSub⟩ := hSubPrismDom q hq
    exact hxOut (Set.mem_iUnion₂.mpr ⟨s, hs, hSub hxq⟩)
  have hPosDom_z2 : ∀ v : Fin (3 * V_2d.length),
      c_min - 2 * δ ≤ (pos_dom v) 2 ∧
      (pos_dom v) 2 ≤ c_min + 2 * δ ∧
      (((pos_dom v) 2 = c_min + 2 * δ ∨ (pos_dom v) 2 = c_min - 2 * δ) → pos_dom v = pos_tgt v) := by
    intro v
    have hdiv_lt : v.val / 3 < V_2d.length := by omega
    by_cases hi : (⟨v.val / 3, hdiv_lt⟩ : Fin V_2d.length) ∈ M_act
    · by_cases hr0 : v.val % 3 = 0
      · have hdom : pos_dom v = L ⟨v.val / 3, hdiv_lt⟩ (c_min - 2 * δ) := by
          dsimp only [pos_dom, bicEval, L]; simp only [hi, hr0, ↓reduceIte]
        have htgt : pos_tgt v = L ⟨v.val / 3, hdiv_lt⟩ (c_min - 2 * δ) := by
          dsimp only [pos_tgt, bicEval, L]; simp only [hi, hr0, ↓reduceIte]
        have hz : (pos_dom v) 2 = c_min - 2 * δ := by
          rw [hdom, hL_z2]; simp only [hi, ↓reduceIte]
        exact ⟨by linarith, by linarith, fun _ => hdom.trans htgt.symm⟩
      · by_cases hr1 : v.val % 3 = 1
        · have hdom : pos_dom v = L ⟨v.val / 3, hdiv_lt⟩ (z_elev ⟨v.val / 3, hdiv_lt⟩) := by
            dsimp only [pos_dom, bicEval, L]; rw [hr1]; simp [hi]
          have hz : (pos_dom v) 2 = z_elev ⟨v.val / 3, hdiv_lt⟩ := by
            rw [hdom, hL_z2]; simp only [hi, ↓reduceIte]
          have hze := (hz_act ⟨v.val / 3, hdiv_lt⟩ hi).2
          refine ⟨by linarith [hze.1], by linarith [hze.2], ?_⟩
          rintro (hEq | hEq) <;> linarith [hze.1, hze.2]
        · have hdom : pos_dom v = L ⟨v.val / 3, hdiv_lt⟩ (c_min + 2 * δ) := by
            dsimp only [pos_dom, bicEval, L]; simp only [hi, hr0, hr1, ↓reduceIte]
          have htgt : pos_tgt v = L ⟨v.val / 3, hdiv_lt⟩ (c_min + 2 * δ) := by
            dsimp only [pos_tgt, bicEval, L]; simp only [hi, hr0, hr1, ↓reduceIte]
          have hz : (pos_dom v) 2 = c_min + 2 * δ := by
            rw [hdom, hL_z2]; simp only [hi, ↓reduceIte]
          exact ⟨by linarith, by linarith, fun _ => hdom.trans htgt.symm⟩
    · have hdom : pos_dom v = L ⟨v.val / 3, hdiv_lt⟩ c_min := by
        dsimp only [pos_dom, bicEval, L]; simp only [hi, ↓reduceIte]
      have hz : (pos_dom v) 2 = c_min := by
        rw [hdom, hL_z2]; simp only [hi, ↓reduceIte]
      refine ⟨by linarith, by linarith, ?_⟩
      rintro (hEq | hEq) <;> linarith
  have hWallLayer : ∀ (isHi : Bool)
      (z_bot_dom z_top_dom z_bot_tgt z_top_tgt : Fin V_2d.length → ℝ),
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      (∀ i : Fin V_2d.length,
        pos_dom (bicIdx M_act i ℓ_lo) = L i (z_bot_dom i) ∧
        pos_dom (bicIdx M_act i ℓ_hi) = L i (z_top_dom i) ∧
        pos_tgt (bicIdx M_act i ℓ_lo) = L i (z_bot_tgt i) ∧
        pos_tgt (bicIdx M_act i ℓ_hi) = L i (z_top_tgt i)) →
      ∀ a b : Fin V_2d.length, a ≠ b →
        (∃ s ∈ all_tris,
          (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) ∧
          (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2)) →
        Φ₁ '' collarWallSet c_min V_2d M_act slopes z_bot_dom z_top_dom a b =
          collarWallSet c_min V_2d M_act slopes z_bot_tgt z_top_tgt a b := by
    intro isHi z_bot_dom z_top_dom z_bot_tgt z_top_tgt ℓ_lo ℓ_hi hEval a b hab hEdge
    by_cases ha : a ∈ M_act <;> by_cases hb : b ∈ M_act
    · dsimp only [collarWallSet]
      simp only [ha, hb, ↓reduceIte]
      let i₀ := if a.val < b.val then a else b
      let i₁ := if a.val < b.val then b else a
      obtain ⟨⟨q₁, hq₁, hSub₁⟩, ⟨q₂, hq₂, hSub₂⟩⟩ := (hWallFaces isHi a b hab hEdge).1 ha hb
      rw [Set.image_union]
      have h0 := hEval i₀
      have h1 := hEval i₁
      change Φ₁ '' surfTriHull (L i₀ (z_bot_dom i₀), L i₁ (z_bot_dom i₁), L i₁ (z_top_dom i₁)) ∪
          Φ₁ '' surfTriHull (L i₀ (z_bot_dom i₀), L i₁ (z_top_dom i₁), L i₀ (z_top_dom i₀)) =
        surfTriHull (L i₀ (z_bot_tgt i₀), L i₁ (z_bot_tgt i₁), L i₁ (z_top_tgt i₁)) ∪
          surfTriHull (L i₀ (z_bot_tgt i₀), L i₁ (z_top_tgt i₁), L i₀ (z_top_tgt i₀))
      rw [← h0.1, ← h1.1, ← h1.2.1, ← h0.2.1,
        hFaceImg q₁ hq₁ _ _ _ hSub₁, hFaceImg q₂ hq₂ _ _ _ hSub₂,
        h0.2.2.1, h1.2.2.1, h1.2.2.2, h0.2.2.2]
    · dsimp only [collarWallSet]
      simp only [ha, hb, ↓reduceIte]
      rcases hEdge with ⟨s, hs, hsa, hsb⟩
      obtain ⟨q, hq, hSub⟩ := (hWallFaces isHi b a hab.symm ⟨s, hs, hsb, hsa⟩).2 hb ha
      have ha_ev := hEval a
      have hb_dom : pos_dom (bicIdx M_act b ⟨1, by decide⟩) = L b c_min := by
        dsimp only [pos_dom]
        rw [hBicEval_idx1 z_elev hz_elev_inact b, hz_elev_inact b hb]
      have hb_tgt : pos_tgt (bicIdx M_act b ⟨1, by decide⟩) = L b c_min := by
        dsimp only [pos_tgt]
        rw [hBicEval_idx1 z_dep hz_dep_inact b, hz_dep_inact b hb]
      have hf := hFaceImg q hq
        (bicIdx M_act b ⟨1, by decide⟩)
        (bicIdx M_act a ℓ_lo)
        (bicIdx M_act a ℓ_hi) hSub
      rw [hb_dom, ha_ev.1, ha_ev.2.1, hb_tgt, ha_ev.2.2.1, ha_ev.2.2.2] at hf
      exact hf
    · dsimp only [collarWallSet]
      simp only [ha, hb, ↓reduceIte]
      obtain ⟨q, hq, hSub⟩ := (hWallFaces isHi a b hab hEdge).2 ha hb
      have hb_ev := hEval b
      have ha_dom : pos_dom (bicIdx M_act a ⟨1, by decide⟩) = L a c_min := by
        dsimp only [pos_dom]
        rw [hBicEval_idx1 z_elev hz_elev_inact a, hz_elev_inact a ha]
      have ha_tgt : pos_tgt (bicIdx M_act a ⟨1, by decide⟩) = L a c_min := by
        dsimp only [pos_tgt]
        rw [hBicEval_idx1 z_dep hz_dep_inact a, hz_dep_inact a ha]
      have hf := hFaceImg q hq
        (bicIdx M_act a ⟨1, by decide⟩)
        (bicIdx M_act b ℓ_lo)
        (bicIdx M_act b ℓ_hi) hSub
      rw [ha_dom, hb_ev.1, hb_ev.2.1, ha_tgt, hb_ev.2.2.1, hb_ev.2.2.2] at hf
      exact hf
    · dsimp only [collarWallSet]
      simp only [ha, hb, ↓reduceIte, Set.image_empty]
  refine ⟨Φ₁, Φ₁_inv, hPL, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, hxt⟩
    rcases hAvoidClear t ht x hxt with hxOut | ⟨i, s, hs, his, hi_inact, rfl⟩
    · exact hOutPenv x hxOut
    · obtain ⟨q, hq, hSub⟩ := hMidCap s hs
      let v := bicIdx M_act i ⟨1, by decide⟩
      have hv : v ∈ tetFinset q := by
        rcases his with rfl | rfl | rfl
        · exact hSub (by simp [v])
        · exact hSub (by simp [v])
        · exact hSub (by simp [v])
      have hdom : pos_dom v = L i c_min := by
        dsimp only [pos_dom, v]
        rw [hBicEval_idx1 z_elev hz_elev_inact i, hz_elev_inact i hi_inact]
      have htgt : pos_tgt v = L i c_min := by
        dsimp only [pos_tgt, v]
        rw [hBicEval_idx1 z_dep hz_dep_inact i, hz_dep_inact i hi_inact]
      have hmem : pos_dom v ∈ convexHull ℝ (pos_dom '' ↑(tetFinset q)) :=
        subset_convexHull ℝ _ (Set.mem_image_of_mem pos_dom hv)
      change Φ₁ (L i c_min) = L i c_min
      calc Φ₁ (L i c_min)
          = Φ₁ (pos_dom v) := by rw [hdom]
        _ = tetAffineMap (evalCombTet pos_dom q) (evalCombTet pos_tgt q) (pos_dom v) :=
            hΦ₁_on q hq (pos_dom v) hmem
        _ = pos_tgt v := hTetMap_vert q hq v hv
        _ = L i c_min := htgt
  · intro x hxFar
    by_cases hxIn : x ∈ ⋃ q ∈ tets, convexHull ℝ (pos_dom '' ↑(tetFinset q))
    · rcases Set.mem_iUnion₂.mp hxIn with ⟨q, hq, hxq⟩
      rw [hΦ₁_on q hq x hxq]
      let A := tetAffineMap (evalCombTet pos_dom q) (evalCombTet pos_tgt q)
      let Z_top : Set R3 := {y : R3 | y 2 ≤ c_min + 2 * δ ∧ (y 2 = c_min + 2 * δ → A y = y)}
      let Z_bot : Set R3 := {y : R3 | c_min - 2 * δ ≤ y 2 ∧ (y 2 = c_min - 2 * δ → A y = y)}
      have hConvTop : Convex ℝ Z_top := by
        rintro y₁ ⟨hy₁_le, hy₁_imp⟩ y₂ ⟨hy₂_le, hy₂_imp⟩ a b ha hb hab
        have hz_comb : (a • y₁ + b • y₂) 2 = a * y₁ 2 + b * y₂ 2 := by
          simp [PiLp.add_apply, PiLp.smul_apply]
        have hz_le : (a • y₁ + b • y₂) 2 ≤ c_min + 2 * δ := by
          rw [hz_comb]
          calc a * y₁ 2 + b * y₂ 2
              ≤ a * (c_min + 2 * δ) + b * (c_min + 2 * δ) :=
                add_le_add (mul_le_mul_of_nonneg_left hy₁_le ha)
                  (mul_le_mul_of_nonneg_left hy₂_le hb)
            _ = (a + b) * (c_min + 2 * δ) := by ring
            _ = c_min + 2 * δ := by rw [hab, one_mul]
        refine ⟨hz_le, ?_⟩
        intro hz_eq
        rw [hz_comb] at hz_eq
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simp only [zero_smul, one_smul, zero_add]
          exact hy₂_imp (by linarith)
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            simp only [zero_smul, one_smul, add_zero]
            exact hy₁_imp (by linarith)
          · have h1_nn : 0 ≤ a * (c_min + 2 * δ - y₁ 2) :=
              mul_nonneg (le_of_lt ha_pos) (by linarith)
            have h2_nn : 0 ≤ b * (c_min + 2 * δ - y₂ 2) :=
              mul_nonneg (le_of_lt hb_pos) (by linarith)
            have hsum0 : a * (c_min + 2 * δ - y₁ 2) + b * (c_min + 2 * δ - y₂ 2) = 0 := by
              linear_combination (c_min + 2 * δ) * hab - hz_eq
            have h1_zero : a * (c_min + 2 * δ - y₁ 2) = 0 := by linarith
            have h2_zero : b * (c_min + 2 * δ - y₂ 2) = 0 := by linarith
            have hy₁_eq : y₁ 2 = c_min + 2 * δ := by
              linarith [(mul_eq_zero.mp h1_zero).resolve_left (ne_of_gt ha_pos)]
            have hy₂_eq : y₂ 2 = c_min + 2 * δ := by
              linarith [(mul_eq_zero.mp h2_zero).resolve_left (ne_of_gt hb_pos)]
            exact hAffFix_convex A (hy₁_imp hy₁_eq) (hy₂_imp hy₂_eq) ha hb hab
      have hConvBot : Convex ℝ Z_bot := by
        rintro y₁ ⟨hy₁_ge, hy₁_imp⟩ y₂ ⟨hy₂_ge, hy₂_imp⟩ a b ha hb hab
        have hz_comb : (a • y₁ + b • y₂) 2 = a * y₁ 2 + b * y₂ 2 := by
          simp [PiLp.add_apply, PiLp.smul_apply]
        have hz_ge : c_min - 2 * δ ≤ (a • y₁ + b • y₂) 2 := by
          rw [hz_comb]
          calc c_min - 2 * δ
              = (a + b) * (c_min - 2 * δ) := by rw [hab, one_mul]
            _ = a * (c_min - 2 * δ) + b * (c_min - 2 * δ) := by ring
            _ ≤ a * y₁ 2 + b * y₂ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left hy₁_ge ha)
                  (mul_le_mul_of_nonneg_left hy₂_ge hb)
        refine ⟨hz_ge, ?_⟩
        intro hz_eq
        rw [hz_comb] at hz_eq
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simp only [zero_smul, one_smul, zero_add]
          exact hy₂_imp (by linarith)
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            simp only [zero_smul, one_smul, add_zero]
            exact hy₁_imp (by linarith)
          · have h1_nn : 0 ≤ a * (y₁ 2 - (c_min - 2 * δ)) :=
              mul_nonneg (le_of_lt ha_pos) (by linarith)
            have h2_nn : 0 ≤ b * (y₂ 2 - (c_min - 2 * δ)) :=
              mul_nonneg (le_of_lt hb_pos) (by linarith)
            have hsum0 : a * (y₁ 2 - (c_min - 2 * δ)) + b * (y₂ 2 - (c_min - 2 * δ)) = 0 := by
              linear_combination hz_eq - (c_min - 2 * δ) * hab
            have h1_zero : a * (y₁ 2 - (c_min - 2 * δ)) = 0 := by linarith
            have h2_zero : b * (y₂ 2 - (c_min - 2 * δ)) = 0 := by linarith
            have hy₁_eq : y₁ 2 = c_min - 2 * δ := by
              linarith [(mul_eq_zero.mp h1_zero).resolve_left (ne_of_gt ha_pos)]
            have hy₂_eq : y₂ 2 = c_min - 2 * δ := by
              linarith [(mul_eq_zero.mp h2_zero).resolve_left (ne_of_gt hb_pos)]
            exact hAffFix_convex A (hy₁_imp hy₁_eq) (hy₂_imp hy₂_eq) ha hb hab
      have hSubTop : pos_dom '' ↑(tetFinset q) ⊆ Z_top := by
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨(hPosDom_z2 v).2.1, fun hz_eq => ?_⟩
        rw [hTetMap_vert q hq v hv, ((hPosDom_z2 v).2.2 (Or.inl hz_eq)).symm]
      have hSubBot : pos_dom '' ↑(tetFinset q) ⊆ Z_bot := by
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨(hPosDom_z2 v).1, fun hz_eq => ?_⟩
        rw [hTetMap_vert q hq v hv, ((hPosDom_z2 v).2.2 (Or.inr hz_eq)).symm]
      have hxTop : x ∈ Z_top := convexHull_min hSubTop hConvTop hxq
      have hxBot : x ∈ Z_bot := convexHull_min hSubBot hConvBot hxq
      rcases le_abs.mp hxFar with hHi | hLo
      · exact hxTop.2 (by linarith [hxTop.1])
      · exact hxBot.2 (by linarith [hxBot.1])
    · exact (hΦ₁_out x hxIn).1
  · intro a b ha hb hEdge
    have hab : a ≠ b := fun hEq => ha (hEq ▸ hb)
    obtain ⟨hWingHi, hWingLo⟩ := hWingClear a b ha hb hEdge
    refine ⟨?_, ?_⟩
    · intro z_hi hzhi x hx
      rcases hWingHi z_hi hzhi x hx with hxOut | hxSeg
      · exact hOutPenv x hxOut
      · obtain ⟨q, hq, hSub⟩ := (hWallFaces true a b hab hEdge).2 ha hb
        let v₀ := bicIdx M_act a ⟨1, by decide⟩
        let v₁ := bicIdx M_act b ⟨2, by decide⟩
        have hv₀ : v₀ ∈ tetFinset q := hSub (by simp [v₀])
        have hv₁ : v₁ ∈ tetFinset q := hSub (by simp [v₁])
        have hdom0 : pos_dom v₀ = L a c_min := by
          dsimp only [pos_dom, v₀]
          rw [hBicEval_idx1 z_elev hz_elev_inact a, hz_elev_inact a ha]
        have htgt0 : pos_tgt v₀ = L a c_min := by
          dsimp only [pos_tgt, v₀]
          rw [hBicEval_idx1 z_dep hz_dep_inact a, hz_dep_inact a ha]
        have hdom1 : pos_dom v₁ = L b (c_min + 2 * δ) := hBicEval_idx2 z_elev b
        have htgt1 : pos_tgt v₁ = L b (c_min + 2 * δ) := hBicEval_idx2 z_dep b
        change x ∈ segment ℝ (L a c_min) (L b (c_min + 2 * δ)) at hxSeg
        rw [← hdom0, ← hdom1] at hxSeg
        exact hEdgeFix q hq v₀ hv₀ v₁ hv₁ (hdom0.trans htgt0.symm) (hdom1.trans htgt1.symm) x hxSeg
    · intro z_lo hzlo x hx
      rcases hWingLo z_lo hzlo x hx with hxOut | hxSeg
      · exact hOutPenv x hxOut
      · obtain ⟨q, hq, hSub⟩ := (hWallFaces false a b hab hEdge).2 ha hb
        let v₀ := bicIdx M_act a ⟨1, by decide⟩
        let v₁ := bicIdx M_act b ⟨0, by decide⟩
        have hv₀ : v₀ ∈ tetFinset q := hSub (by simp [v₀])
        have hv₁ : v₁ ∈ tetFinset q := hSub (by simp [v₁])
        have hdom0 : pos_dom v₀ = L a c_min := by
          dsimp only [pos_dom, v₀]
          rw [hBicEval_idx1 z_elev hz_elev_inact a, hz_elev_inact a ha]
        have htgt0 : pos_tgt v₀ = L a c_min := by
          dsimp only [pos_tgt, v₀]
          rw [hBicEval_idx1 z_dep hz_dep_inact a, hz_dep_inact a ha]
        have hdom1 : pos_dom v₁ = L b (c_min - 2 * δ) := hBicEval_idx0 z_elev b
        have htgt1 : pos_tgt v₁ = L b (c_min - 2 * δ) := hBicEval_idx0 z_dep b
        change x ∈ segment ℝ (L a c_min) (L b (c_min - 2 * δ)) at hxSeg
        rw [← hdom0, ← hdom1] at hxSeg
        exact hEdgeFix q hq v₀ hv₀ v₁ hv₁ (hdom0.trans htgt0.symm) (hdom1.trans htgt1.symm) x hxSeg
  · have hEarEach : ∀ t ∈ ear_sub,
        Φ₁ '' surfTriHull (L t.1 (z_elev t.1), L t.2.1 (z_elev t.2.1), L t.2.2 (z_elev t.2.2)) =
          surfTriHull (L t.1 (z_dep t.1), L t.2.1 (z_dep t.2.1), L t.2.2 (z_dep t.2.2)) := by
      intro t ht
      obtain ⟨q, hq, hSub⟩ := hMidCap t (hEarSub t ht)
      have hface := hFaceImg q hq
        (bicIdx M_act t.1 ⟨1, by decide⟩)
        (bicIdx M_act t.2.1 ⟨1, by decide⟩)
        (bicIdx M_act t.2.2 ⟨1, by decide⟩) hSub
      dsimp only [pos_dom, pos_tgt] at hface
      rw [hBicEval_idx1 z_elev hz_elev_inact t.1,
        hBicEval_idx1 z_elev hz_elev_inact t.2.1,
        hBicEval_idx1 z_elev hz_elev_inact t.2.2,
        hBicEval_idx1 z_dep hz_dep_inact t.1,
        hBicEval_idx1 z_dep hz_dep_inact t.2.1,
        hBicEval_idx1 z_dep hz_dep_inact t.2.2] at hface
      exact hface
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, hxt⟩
      refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
      rw [← hEarEach t ht]
      exact Set.mem_image_of_mem Φ₁ hxt
    · intro hy
      rcases Set.mem_iUnion₂.mp hy with ⟨t, ht, hyt⟩
      rw [← hEarEach t ht] at hyt
      rcases hyt with ⟨x, hxt, rfl⟩
      exact Set.mem_image_of_mem Φ₁ (Set.mem_iUnion₂.mpr ⟨t, ht, hxt⟩)
  · intro a b hab hEdge
    refine ⟨?_, ?_⟩
    · refine hWallLayer true z_elev (fun _ => c_min + 2 * δ) z_dep (fun _ => c_min + 2 * δ)
        (fun i => ⟨hBicEval_idx1 z_elev hz_elev_inact i,
          hBicEval_idx2 z_elev i,
          hBicEval_idx1 z_dep hz_dep_inact i,
          hBicEval_idx2 z_dep i⟩) a b hab hEdge
    · refine hWallLayer false (fun _ => c_min - 2 * δ) z_elev (fun _ => c_min - 2 * δ) z_dep
        (fun i => ⟨hBicEval_idx0 z_elev i,
          hBicEval_idx1 z_elev hz_elev_inact i,
          hBicEval_idx0 z_dep i,
          hBicEval_idx1 z_dep hz_dep_inact i⟩) a b hab hEdge

