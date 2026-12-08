import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pa1d_interval_ops_and_excursion_search : (∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ),
      a < b → wt3IsValidPABreaks a b γ ts → wt2Is1DPAOn a b γ) ∧
    (∀ (a b c d c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ),
      a ≤ c → c < d → d ≤ b →
      wt3IsValidPABreaks a b γ ts →
      ∃ ts_sub : List ℝ,
        wt3IsValidPABreaks c d γ ts_sub ∧
        (wt3AvoidsGrid γ ts c_v →
          (∀ m : ℤ, (γ c).1 ≠ (m : ℝ) + c_v) →
          (∀ m : ℤ, (γ d).1 ≠ (m : ℝ) + c_v) →
          wt3AvoidsGrid γ ts_sub c_v)) ∧
    (∀ (a c b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts₁ ts₂ : List ℝ),
      a < c → c < b →
      wt3IsValidPABreaks a c γ ts₁ →
      wt3IsValidPABreaks c b γ ts₂ →
      ∃ ts_cat : List ℝ,
        wt3IsValidPABreaks a b γ ts_cat ∧
        (wt3AvoidsGrid γ ts₁ c_v → wt3AvoidsGrid γ ts₂ c_v → wt3AvoidsGrid γ ts_cat c_v) ∧
        wt3CrossCount γ ts_cat c_v = wt3CrossCount γ ts₁ c_v + wt3CrossCount γ ts₂ c_v) ∧
    (∀ (a b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts₁ ts₂ : List ℝ),
      a < b →
      wt3IsValidPABreaks a b γ ts₁ → wt3AvoidsGrid γ ts₁ c_v →
      wt3IsValidPABreaks a b γ ts₂ → wt3AvoidsGrid γ ts₂ c_v →
      wt3CrossCount γ ts₁ c_v = wt3CrossCount γ ts₂ c_v) ∧
    (∀ (a b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ) (m_c : ℤ),
      a < b →
      wt3IsValidPABreaks a b γ ts →
      (∀ t ∈ Set.Icc a b, (γ t).1 ∈ Set.Ioo ((m_c : ℝ) + c_v) ((m_c : ℝ) + 1 + c_v)) →
      wt3AvoidsGrid γ ts c_v ∧ wt3CrossCount γ ts c_v = 0) ∧
    (∀ (c_v : ℝ) (Γ : ℝ → ℝ × ℝ) (ts₀ : List ℝ),
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      wt3IsValidPABreaks 0 1 Γ ts₀ →
      wt3AvoidsGrid Γ ts₀ c_v →
      (∀ a b : ℝ,
        a < b →
        (∀ m : ℤ, (Γ a).1 ≠ (m : ℝ) + c_v) →
        (∀ m : ℤ, (Γ b).1 ≠ (m : ℝ) + c_v) →
        ∃ ts_ab : List ℝ, wt3IsValidPABreaks a b Γ ts_ab ∧ wt3AvoidsGrid Γ ts_ab c_v) ∧
      (∀ (a : ℝ) (ts_a : List ℝ),
        wt3IsValidPABreaks a (a + 1) Γ ts_a →
        wt3AvoidsGrid Γ ts_a c_v →
        wt3CrossCount Γ ts_a c_v = wt3CrossCount Γ ts₀ c_v)) ∧
    (∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ),
      a < b → wt2Is1DPAOn a b γ →
      ∃ (ts : List ℝ) (c_v : ℝ),
        c_v ∈ Set.Ioo (0 : ℝ) 1 ∧
        wt3IsValidPABreaks a b γ ts ∧
        wt3AvoidsGrid γ ts c_v) ∧
    (∀ (I_dom : Set ℝ) (c_v a_in t_in t_out b_out : ℝ) (γ : ℝ → ℝ × ℝ)
        (m₀ : ℤ) (σ_side : ℝ) (ts_act : List ℝ),
      wt3IsExcursion I_dom γ c_v t_in t_out m₀ σ_side →
      a_in < t_in → t_out < b_out →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a_in + α * t_in) = (1 - α) • γ a_in + α • γ t_in) →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * t_out + α * b_out) = (1 - α) • γ t_out + α • γ b_out) →
      -1 < σ_side * ((γ a_in).1 - ((m₀ : ℝ) + c_v)) →
      σ_side * ((γ a_in).1 - ((m₀ : ℝ) + c_v)) < 0 →
      -1 < σ_side * ((γ b_out).1 - ((m₀ : ℝ) + c_v)) →
      σ_side * ((γ b_out).1 - ((m₀ : ℝ) + c_v)) < 0 →
      wt3IsValidPABreaks a_in b_out γ ts_act →
      wt3AvoidsGrid γ ts_act c_v →
      wt3CrossCount γ ts_act c_v = 2) ∧
    (∀ (a b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ),
      a < b →
      c_v ∈ Set.Ioo (0 : ℝ) 1 →
      wt3IsValidPABreaks a b γ ts →
      wt3AvoidsGrid γ ts c_v →
      (γ a).1 = 0 →
      (γ b).1 = 0 →
      (wt3CrossCount γ ts c_v = 0 ∧ ∀ t ∈ Set.Icc a b, (γ t).1 ∈ Set.Ioo (c_v - 1) c_v) ∨
      (2 ≤ wt3CrossCount γ ts c_v ∧
        ∃ (t_prev t_in t_out t_next : ℝ) (m₀ : ℤ) (σ_side : ℝ),
          a ≤ t_prev ∧ t_prev < t_in ∧ t_out < t_next ∧ t_next ≤ b ∧
          wt3IsExcursion (Set.Ioo a b) γ c_v t_in t_out m₀ σ_side ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            γ ((1 - α) * t_prev + α * t_in) = (1 - α) • γ t_prev + α • γ t_in) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            γ ((1 - α) * t_out + α * t_next) = (1 - α) • γ t_out + α • γ t_next) ∧
          σ_side * ((γ t_prev).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          σ_side * ((γ t_next).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          (∀ (t'_in t'_out : ℝ) (m' : ℤ) (σ' : ℝ),
            wt3IsExcursion (Set.Ioo a b) γ c_v t'_in t'_out m' σ' →
            |(γ t_out).2 - (γ t_in).2| ≤ |(γ t'_out).2 - (γ t'_in).2|))) ∧
    (∀ (c_v : ℝ) (Γ : ℝ → ℝ × ℝ) (ts₀ : List ℝ),
      c_v ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      wt3IsValidPABreaks 0 1 Γ ts₀ →
      wt3AvoidsGrid Γ ts₀ c_v →
      (wt3CrossCount Γ ts₀ c_v = 1 ∧
        ∃ (t_star : ℝ) (m_star : ℤ),
          t_star ∈ Set.Ioo (0 : ℝ) 1 ∧
          (Γ t_star).1 = (m_star : ℝ) + c_v ∧
          wt2Is1DPAOn 0 1 (fun u => Γ (t_star + u)) ∧
          ∀ u ∈ Set.Ioo (0 : ℝ) 1, (Γ (t_star + u)).1 ∈ Set.Ioo ((Γ t_star).1) ((Γ t_star).1 + 1)) ∨
      (3 ≤ wt3CrossCount Γ ts₀ c_v ∧
        ∃ (t_prev t_in t_out t_next : ℝ) (m₀ : ℤ) (σ_side : ℝ),
          t_prev < t_in ∧ t_in ∈ Set.Ioo (0 : ℝ) 1 ∧ t_out - t_in < 1 ∧ t_out < t_next ∧
          wt3IsExcursion Set.univ Γ c_v t_in t_out m₀ σ_side ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            Γ ((1 - α) * t_prev + α * t_in) = (1 - α) • Γ t_prev + α • Γ t_in) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            Γ ((1 - α) * t_out + α * t_next) = (1 - α) • Γ t_out + α • Γ t_next) ∧
          σ_side * ((Γ t_prev).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          σ_side * ((Γ t_next).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          (∀ (t'_in t'_out : ℝ) (m' : ℤ) (σ' : ℝ),
            wt3IsExcursion Set.univ Γ c_v t'_in t'_out m' σ' →
            |(Γ t_out).2 - (Γ t_in).2| ≤ |(Γ t'_out).2 - (Γ t'_in).2|))) :=
by
  classical
  have hList_in_Icc : ∀ {u v : ℝ} {L : List ℝ},
      List.Pairwise (· < ·) L → L.head? = some u → L.getLast? = some v →
      ∀ x ∈ L, x ∈ Set.Icc u v := by
    intro u v L hpw hh hl x hx
    cases L with
    | nil => simp at hh
    | cons hd tl =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hd
      have hle_u : u ≤ x := by
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw).1 x hxtl)
      have hpw_le : List.Pairwise (· ≤ ·) (u :: tl) := hpw.imp le_of_lt
      have hle_v : ∀ (w : ℝ) (ys : List ℝ), List.Pairwise (· ≤ ·) (w :: ys) →
          (w :: ys).getLast? = some v → ∀ z ∈ w :: ys, z ≤ v := by
        intro w ys; induction ys generalizing w with
        | nil =>
          intro _ hl' z hz
          simp only [List.getLast?_singleton, Option.some.injEq] at hl'
          rcases List.mem_singleton.mp hz with rfl
          exact le_of_eq hl'
        | cons y ys' ih_ys =>
          intro hpw' hl' z hz
          rw [List.getLast?_cons_cons] at hl'
          rcases List.pairwise_cons.mp hpw' with ⟨hw, hpw_ys⟩
          rcases List.mem_cons.mp hz with rfl | hzys
          · exact le_trans (hw y List.mem_cons_self) (ih_ys y hpw_ys hl' y List.mem_cons_self)
          · exact ih_ys y hpw_ys hl' z hzys
      exact ⟨hle_u, hle_v u tl hpw_le hl x hx⟩

  have hAffSub : ∀ {u v : ℝ} {γ : ℝ → ℝ × ℝ},
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * u + α * v) = (1 - α) • γ u + α • γ v) →
      ∀ {r s : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - β) * ((1 - r) * u + r * v) + β * ((1 - s) * u + s * v)) =
          (1 - β) • γ ((1 - r) * u + r * v) + β • γ ((1 - s) * u + s * v) := by
    intro u v γ hAff r s hr hs β hβ
    let θ : ℝ := (1 - β) * r + β * s
    have hθ0 : 0 ≤ θ := by dsimp [θ]; nlinarith [hr.1, hs.1, hβ.1, hβ.2]
    have hθ1 : θ ≤ 1 := by dsimp [θ]; nlinarith [hr.2, hs.2, hβ.1, hβ.2]
    have h1 : (1 - β) * ((1 - r) * u + r * v) + β * ((1 - s) * u + s * v) =
        (1 - θ) * u + θ * v := by dsimp [θ]; ring
    rw [h1, hAff θ ⟨hθ0, hθ1⟩, hAff r hr, hAff s hs]
    ext <;> dsimp [θ] <;> ring

  have hAffSubPt : ∀ {u v u' v' : ℝ} {γ : ℝ → ℝ × ℝ},
      u < v →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * u + α * v) = (1 - α) • γ u + α • γ v) →
      u ≤ u' → u' ≤ v' → v' ≤ v →
      ∀ β ∈ Set.Icc (0 : ℝ) 1, γ ((1 - β) * u' + β * v') = (1 - β) • γ u' + β • γ v' := by
    intro u v u' v' γ huv hAff hu' hu'v' hv' β hβ
    have hden : 0 < v - u := sub_pos.mpr huv
    let r : ℝ := (u' - u) / (v - u)
    let s : ℝ := (v' - u) / (v - u)
    have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    have hru : (1 - r) * u + r * v = u' := by dsimp [r]; field_simp [hden.ne']; ring
    have hsu : (1 - s) * u + s * v = v' := by dsimp [s]; field_simp [hden.ne']; ring
    simpa [hru, hsu] using hAffSub hAff hr hs β hβ

  let dFloor : (ℝ → ℝ × ℝ) → ℝ → ℝ → ℝ → ℕ := fun γ c_v x y =>
    (Int.floor ((γ y).1 - c_v) - Int.floor ((γ x).1 - c_v)).natAbs

  have hCross_pair : ∀ (γ : ℝ → ℝ × ℝ) (c_v x y : ℝ),
      wt3CrossCount γ [x, y] c_v = dFloor γ c_v x y := by
    intro γ c_v x y
    simp [wt3CrossCount, dFloor]

  have hCross_cons : ∀ (γ : ℝ → ℝ × ℝ) (c_v x y : ℝ) (tl : List ℝ),
      wt3CrossCount γ (x :: y :: tl) c_v = dFloor γ c_v x y + wt3CrossCount γ (y :: tl) c_v := by
    intro γ c_v x y tl
    unfold wt3CrossCount
    have hlen : (x :: y :: tl).length - 1 = ((y :: tl).length - 1) + 1 := by simp
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have hhead : (if hi : 0 + 1 < (x :: y :: tl).length then
        (Int.floor ((γ ((x :: y :: tl)[0 + 1]'hi)).1 - c_v) -
          Int.floor ((γ ((x :: y :: tl)[0]'(Nat.lt_of_succ_lt hi))).1 - c_v)).natAbs
      else 0) = dFloor γ c_v x y := by simp [dFloor]
    rw [hhead]
    congr 2
    apply List.map_congr_left
    intro j _
    dsimp only [Function.comp_apply]
    by_cases hj : j + 1 < (y :: tl).length
    · have hj' : (j + 1) + 1 < (x :: y :: tl).length := by simp at hj ⊢; omega
      simp [hj, hj']
    · have hj' : ¬ ((j + 1) + 1 < (x :: y :: tl).length) := by simp at hj ⊢; omega
      simp [hj, hj']

  have hBreaks_two : ∀ {a b : ℝ} {γ : ℝ → ℝ × ℝ},
      a < b →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a + α * b) = (1 - α) • γ a + α • γ b) →
      wt3IsValidPABreaks a b γ [a, b] := by
    intro a b γ hab hAff
    refine ⟨by simp, by simp [hab], by simp, by simp, fun i hi α hα => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using hAff α hα

  have hBreaks_cases : ∀ {a b : ℝ} {γ : ℝ → ℝ × ℝ} {ts : List ℝ},
      a < b → wt3IsValidPABreaks a b γ ts →
      (ts = [a, b] ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a + α * b) = (1 - α) • γ a + α • γ b) ∨
      (∃ (u : ℝ) (rest : List ℝ),
        rest ≠ [] ∧
        ts = a :: u :: rest ∧
        a < u ∧ u < b ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a + α * u) = (1 - α) • γ a + α • γ u) ∧
        wt3IsValidPABreaks u b γ (u :: rest)) := by
    intro a b γ ts _ ⟨hlen, hpw, hh, hl, haff⟩
    cases ts with
    | nil => simp at hlen
    | cons x tl =>
      cases tl with
      | nil => simp at hlen
      | cons u rest =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst x
        cases rest with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          subst u
          left
          exact ⟨rfl, fun α hα => by simpa using haff 0 (by simp) α hα⟩
        | cons z rest' =>
          right
          have hpw_a := List.pairwise_cons.mp hpw
          have hau : a < u := hpw_a.1 u List.mem_cons_self
          have hpw_u : List.Pairwise (· < ·) (u :: z :: rest') := hpw_a.2
          have huz : u < z := (List.pairwise_cons.mp hpw_u).1 z List.mem_cons_self
          have hzb : z ≤ b := (hList_in_Icc hpw rfl hl z (by simp)).2
          refine ⟨u, z :: rest', by simp, rfl, hau, lt_of_lt_of_le huz hzb,
            fun α hα => by simpa using haff 0 (by simp) α hα, ?_⟩
          refine ⟨by simp, hpw_u, by simp, ?_, fun j hj α hα => ?_⟩
          · simpa [List.getLast?_cons_cons] using hl
          · have hj' : (j + 1) + 1 < (a :: u :: z :: rest').length := by simp at hj ⊢; omega
            simpa using haff (j + 1) hj' α hα

  have hConsSeg : ∀ {a u b c_v : ℝ} {γ : ℝ → ℝ × ℝ} {ts_R : List ℝ},
      a < u → u < b →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a + α * u) = (1 - α) • γ a + α • γ u) →
      wt3IsValidPABreaks u b γ ts_R →
      wt3IsValidPABreaks a b γ (a :: ts_R) ∧
      ((∀ m : ℤ, (γ a).1 ≠ (m : ℝ) + c_v) → wt3AvoidsGrid γ ts_R c_v →
        wt3AvoidsGrid γ (a :: ts_R) c_v) ∧
      wt3CrossCount γ (a :: ts_R) c_v = dFloor γ c_v a u + wt3CrossCount γ ts_R c_v := by
    intro a u b c_v γ ts_R hau _ hAff_au hBr_R
    obtain ⟨hlen_R, hpw_R, hh_R, hl_R, haff_R⟩ := hBr_R
    cases ts_R with
    | nil => simp at hlen_R
    | cons x tl =>
      cases tl with
      | nil => simp at hlen_R
      | cons w tl' =>
        simp only [List.head?_cons, Option.some.injEq] at hh_R
        subst x
        refine ⟨⟨by simp, ?_, by simp, ?_, ?_⟩, ?_, hCross_cons γ c_v a u (w :: tl')⟩
        · rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, hpw_R⟩
          rcases List.mem_cons.mp hz with rfl | hztl
          · exact hau
          · exact lt_trans hau ((List.pairwise_cons.mp hpw_R).1 z hztl)
        · simpa [List.getLast?_cons_cons] using hl_R
        · intro i hi
          dsimp only
          intro α hα
          cases i with
          | zero => simpa using hAff_au α hα
          | succ j =>
            have hj : j + 1 < (u :: w :: tl').length := by simp at hi ⊢; omega
            simpa using haff_R j hj α hα
        · intro ha hAv_R t ht m
          rcases List.mem_cons.mp ht with rfl | htR
          · exact ha m
          · exact hAv_R t htR m

  
  have hContAff : ∀ {u v : ℝ} {γ : ℝ → ℝ × ℝ},
      u < v →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * u + α * v) = (1 - α) • γ u + α • γ v) →
      ContinuousOn γ (Set.Icc u v) := by
    intro u v γ huv hAff
    have hden : 0 < v - u := sub_pos.mpr huv
    let g : ℝ → ℝ × ℝ := fun t =>
      (1 - (t - u) / (v - u)) • γ u + ((t - u) / (v - u)) • γ v
    have hCont_g : Continuous g := by
      dsimp [g]
      have hlin : Continuous (fun t : ℝ => (t - u) / (v - u)) :=
        (continuous_id.sub continuous_const).div_const (v - u)
      exact ((continuous_const.sub hlin).smul continuous_const).add
        (hlin.smul continuous_const)
    refine hCont_g.continuousOn.congr (fun t ht => ?_)
    let α : ℝ := (t - u) / (v - u)
    have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) hden.le, (div_le_one hden).mpr (by linarith [ht.2])⟩
    have heq : (1 - α) * u + α * v = t := by dsimp [α]; field_simp [hden.ne']; ring
    simpa [g, α, heq] using hAff α hα

  have hClause1 : ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ),
      a < b → wt3IsValidPABreaks a b γ ts → wt2Is1DPAOn a b γ := by
    intro a₀ b₀ γ ts₀ hab₀ hBr₀
    have hCont : ∀ n : ℕ, ∀ (a b : ℝ) (ts : List ℝ),
        ts.length = n → a < b → wt3IsValidPABreaks a b γ ts →
        ContinuousOn γ (Set.Icc a b) := by
      intro n
      refine Nat.strong_induction_on n (fun n ih a b ts hlen hab hBr => ?_)
      rcases hBreaks_cases hab hBr with ⟨_, hAff⟩ | ⟨u, rest, _, hts_eq, hau, hub, hAff_au, hBr_R⟩
      · exact hContAff hab hAff
      · have hlt : (u :: rest).length < n := by rw [← hlen, hts_eq]; simp
        have h1 : ContinuousOn γ (Set.Icc a u) := hContAff hau hAff_au
        have h2 : ContinuousOn γ (Set.Icc u b) := ih _ hlt u b (u :: rest) rfl hub hBr_R
        have hunion : Set.Icc a u ∪ Set.Icc u b = Set.Icc a b :=
          Set.Icc_union_Icc_eq_Icc hau.le hub.le
        rw [← hunion]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    exact ⟨hCont ts₀.length a₀ b₀ ts₀ rfl hab₀ hBr₀, ts₀, hBr₀⟩

  
  have hClause2 : ∀ (a b c d c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ),
      a ≤ c → c < d → d ≤ b →
      wt3IsValidPABreaks a b γ ts →
      ∃ ts_sub : List ℝ,
        wt3IsValidPABreaks c d γ ts_sub ∧
        (wt3AvoidsGrid γ ts c_v →
          (∀ m : ℤ, (γ c).1 ≠ (m : ℝ) + c_v) →
          (∀ m : ℤ, (γ d).1 ≠ (m : ℝ) + c_v) →
          wt3AvoidsGrid γ ts_sub c_v) := by
    intro a₀ b₀ c₀ d₀ c_v γ ts₀ hac₀ hcd₀ hdb₀ hBr₀
    have hInd : ∀ n : ℕ, ∀ (a b c d : ℝ) (ts : List ℝ),
        ts.length = n → a ≤ c → c < d → d ≤ b →
        wt3IsValidPABreaks a b γ ts →
        ∃ ts_sub : List ℝ,
          wt3IsValidPABreaks c d γ ts_sub ∧
          (wt3AvoidsGrid γ ts c_v →
            (∀ m : ℤ, (γ c).1 ≠ (m : ℝ) + c_v) →
            (∀ m : ℤ, (γ d).1 ≠ (m : ℝ) + c_v) →
            wt3AvoidsGrid γ ts_sub c_v) := by
      intro n
      refine Nat.strong_induction_on n (fun n ih a b c d ts hlen hac hcd hdb hBr => ?_)
      have hab : a < b := lt_of_le_of_lt hac (lt_of_lt_of_le hcd hdb)
      rcases hBreaks_cases hab hBr with ⟨_, hAff⟩ | ⟨u, rest, _, hts_eq, hau, hub, hAff_au, hBr_R⟩
      · refine ⟨[c, d], hBreaks_two hcd (hAffSubPt hab hAff hac hcd.le hdb), ?_⟩
        intro _ hc hd t ht m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact hc m
        · exact hd m
      · have hlt : (u :: rest).length < n := by rw [← hlen, hts_eq]; simp
        by_cases hdu : d ≤ u
        · refine ⟨[c, d], hBreaks_two hcd (hAffSubPt hau hAff_au hac hcd.le hdu), ?_⟩
          intro _ hc hd t ht m
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hc m
          · exact hd m
        · push_neg at hdu
          by_cases huc : u ≤ c
          · obtain ⟨ts_sub, hBr_sub, hAv_sub⟩ :=
              ih _ hlt u b c d (u :: rest) rfl huc hcd hdb hBr_R
            refine ⟨ts_sub, hBr_sub, fun hAv hc hd => hAv_sub ?_ hc hd⟩
            intro t ht m
            exact hAv t (by rw [hts_eq]; exact List.mem_cons_of_mem a ht) m
          · push_neg at huc
            obtain ⟨ts_R, hBr_subR, hAv_subR⟩ :=
              ih _ hlt u b u d (u :: rest) rfl le_rfl hdu hdb hBr_R
            have hAff_cu := hAffSubPt hau hAff_au hac huc.le le_rfl
            obtain ⟨hBr_cat, hAv_cat, _⟩ := hConsSeg (c_v := c_v) huc hdu hAff_cu hBr_subR
            refine ⟨c :: ts_R, hBr_cat, fun hAv hc hd => hAv_cat hc (hAv_subR ?_ ?_ hd)⟩
            · intro t ht m
              exact hAv t (by rw [hts_eq]; exact List.mem_cons_of_mem a ht) m
            · intro m
              exact hAv u (by rw [hts_eq]; simp) m
    exact hInd ts₀.length a₀ b₀ c₀ d₀ ts₀ rfl hac₀ hcd₀ hdb₀ hBr₀

  
  have hClause3 : ∀ (a c b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts₁ ts₂ : List ℝ),
      a < c → c < b →
      wt3IsValidPABreaks a c γ ts₁ →
      wt3IsValidPABreaks c b γ ts₂ →
      ∃ ts_cat : List ℝ,
        wt3IsValidPABreaks a b γ ts_cat ∧
        (wt3AvoidsGrid γ ts₁ c_v → wt3AvoidsGrid γ ts₂ c_v → wt3AvoidsGrid γ ts_cat c_v) ∧
        wt3CrossCount γ ts_cat c_v = wt3CrossCount γ ts₁ c_v + wt3CrossCount γ ts₂ c_v := by
    intro a₀ c b c_v γ ts₁₀ ts₂ hac₀ hcb hBr₁₀ hBr₂
    have hInd : ∀ n : ℕ, ∀ (a : ℝ) (ts₁ : List ℝ),
        ts₁.length = n → a < c → wt3IsValidPABreaks a c γ ts₁ →
        ∃ ts_cat : List ℝ,
          wt3IsValidPABreaks a b γ ts_cat ∧
          (wt3AvoidsGrid γ ts₁ c_v → wt3AvoidsGrid γ ts₂ c_v → wt3AvoidsGrid γ ts_cat c_v) ∧
          wt3CrossCount γ ts_cat c_v = wt3CrossCount γ ts₁ c_v + wt3CrossCount γ ts₂ c_v := by
      intro n
      refine Nat.strong_induction_on n (fun n ih a ts₁ hlen hac hBr₁ => ?_)
      rcases hBreaks_cases hac hBr₁ with ⟨hts_eq, hAff⟩ | ⟨u, rest, _, hts_eq, hau, huc, hAff_au, hBr_R⟩
      · subst hts_eq
        obtain ⟨hBr_cat, hAv_cat, hCnt_cat⟩ := hConsSeg (c_v := c_v) hac hcb hAff hBr₂
        refine ⟨a :: ts₂, hBr_cat, ?_, ?_⟩
        · intro hAv₁ hAv₂
          exact hAv_cat (fun m => hAv₁ a (by simp) m) hAv₂
        · rw [hCnt_cat, hCross_pair]
      · have hlt : (u :: rest).length < n := by rw [← hlen, hts_eq]; simp
        obtain ⟨ts_cat', hBr_cat', hAv_cat', hCnt_cat'⟩ := ih _ hlt u (u :: rest) rfl huc hBr_R
        obtain ⟨hBr_cat, hAv_cat, hCnt_cat⟩ :=
          hConsSeg (c_v := c_v) hau (lt_trans huc hcb) hAff_au hBr_cat'
        refine ⟨a :: ts_cat', hBr_cat, ?_, ?_⟩
        · intro hAv₁ hAv₂
          refine hAv_cat (fun m => hAv₁ a (by rw [hts_eq]; simp) m) (hAv_cat' ?_ hAv₂)
          intro t ht m
          exact hAv₁ t (by rw [hts_eq]; exact List.mem_cons_of_mem a ht) m
        · rw [hCnt_cat, hCnt_cat', hts_eq, hCross_cons, add_assoc]
    exact hInd ts₁₀.length a₀ ts₁₀ rfl hac₀ hBr₁₀

  
  have hFloor_tel : ∀ (x₀ x₁ : ℝ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      let x_m := (1 - α) * x₀ + α * x₁
      (Int.floor x₁ - Int.floor x₀).natAbs =
        (Int.floor x_m - Int.floor x₀).natAbs + (Int.floor x₁ - Int.floor x_m).natAbs := by
    intro x₀ x₁ α hα x_m
    rcases le_total x₀ x₁ with hle | hge
    · have hm0 : x₀ ≤ x_m := by dsimp [x_m]; nlinarith [hα.1, hα.2]
      have hm1 : x_m ≤ x₁ := by dsimp [x_m]; nlinarith [hα.1, hα.2]
      have hf0 : Int.floor x₀ ≤ Int.floor x_m := Int.floor_mono hm0
      have hf1 : Int.floor x_m ≤ Int.floor x₁ := Int.floor_mono hm1
      omega
    · have hm1 : x₁ ≤ x_m := by dsimp [x_m]; nlinarith [hα.1, hα.2]
      have hm0 : x_m ≤ x₀ := by dsimp [x_m]; nlinarith [hα.1, hα.2]
      have hf1 : Int.floor x₁ ≤ Int.floor x_m := Int.floor_mono hm1
      have hf0 : Int.floor x_m ≤ Int.floor x₀ := Int.floor_mono hm0
      omega

  have hFloor_seg_tel : ∀ {u w v : ℝ} {γ : ℝ → ℝ × ℝ} (c_v : ℝ),
      u < w → w < v →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * u + α * v) = (1 - α) • γ u + α • γ v) →
      dFloor γ c_v u v = dFloor γ c_v u w + dFloor γ c_v w v := by
    intro u w v γ c_v huw hwv hAff
    have hden : 0 < v - u := by linarith
    let α : ℝ := (w - u) / (v - u)
    have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    have hw_eq : (1 - α) * u + α * v = w := by dsimp [α]; field_simp [hden.ne']; ring
    have hγw := hAff α hα
    rw [hw_eq] at hγw
    have hx_w : (γ w).1 - c_v = (1 - α) * ((γ u).1 - c_v) + α * ((γ v).1 - c_v) := by
      rw [hγw]; simp; ring
    dsimp [dFloor]
    rw [hx_w]
    exact hFloor_tel ((γ u).1 - c_v) ((γ v).1 - c_v) α hα

  have hCross_aff : ∀ (c_v : ℝ) (γ : ℝ → ℝ × ℝ) (n : ℕ) (a b : ℝ) (ts : List ℝ),
      ts.length = n → a < b →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a + α * b) = (1 - α) • γ a + α • γ b) →
      wt3IsValidPABreaks a b γ ts →
      wt3CrossCount γ ts c_v = dFloor γ c_v a b := by
    intro c_v γ n
    refine Nat.strong_induction_on n (fun n ih a b ts hlen hab hAff hBr => ?_)
    rcases hBreaks_cases hab hBr with ⟨hts_eq, _⟩ | ⟨u, rest, _, hts_eq, hau, hub, _, hBr_R⟩
    · rw [hts_eq, hCross_pair]
    · have hlt : (u :: rest).length < n := by rw [← hlen, hts_eq]; simp
      have hAff_ub := hAffSubPt hab hAff hau.le hub.le le_rfl
      rw [hts_eq, hCross_cons, ih _ hlt u b (u :: rest) rfl hub hAff_ub hBr_R]
      exact (hFloor_seg_tel c_v hau hub hAff).symm

  have hSplitAt : ∀ (c_v : ℝ) (γ : ℝ → ℝ × ℝ) (n : ℕ) (a w b : ℝ) (ts : List ℝ),
      ts.length = n → a < w → w < b → wt3IsValidPABreaks a b γ ts →
      ∃ ts_L ts_R : List ℝ,
        wt3IsValidPABreaks a w γ ts_L ∧
        wt3IsValidPABreaks w b γ ts_R ∧
        wt3CrossCount γ ts c_v = wt3CrossCount γ ts_L c_v + wt3CrossCount γ ts_R c_v := by
    intro c_v γ n
    refine Nat.strong_induction_on n (fun n ih a w b ts hlen haw hwb hBr => ?_)
    have hab : a < b := lt_trans haw hwb
    rcases hBreaks_cases hab hBr with ⟨hts_eq, hAff⟩ | ⟨u, rest, _, hts_eq, hau, hub, hAff_au, hBr_R⟩
    · subst hts_eq
      refine ⟨[a, w], [w, b],
        hBreaks_two haw (hAffSubPt hab hAff le_rfl haw.le hwb.le),
        hBreaks_two hwb (hAffSubPt hab hAff haw.le hwb.le le_rfl), ?_⟩
      rw [hCross_pair, hCross_pair, hCross_pair]
      exact hFloor_seg_tel c_v haw hwb hAff
    · have hlt : (u :: rest).length < n := by rw [← hlen, hts_eq]; simp
      rcases lt_trichotomy w u with hwu | rfl | huw
      · obtain ⟨hBr_wuR, _, hCnt_wuR⟩ :=
          hConsSeg (c_v := c_v) hwu hub (hAffSubPt hau hAff_au haw.le hwu.le le_rfl) hBr_R
        refine ⟨[a, w], w :: u :: rest,
          hBreaks_two haw (hAffSubPt hau hAff_au le_rfl haw.le hwu.le), hBr_wuR, ?_⟩
        rw [hts_eq, hCross_cons, hCross_pair, hCnt_wuR,
          hFloor_seg_tel c_v haw hwu hAff_au, add_assoc]
      · refine ⟨[a, w], w :: rest, hBreaks_two haw hAff_au, hBr_R, ?_⟩
        rw [hts_eq, hCross_cons, hCross_pair]
      · obtain ⟨ts_L', ts_R', hBr_L', hBr_R', hCnt_split⟩ :=
          ih _ hlt u w b (u :: rest) rfl huw hwb hBr_R
        obtain ⟨hBr_aL, _, hCnt_aL⟩ := hConsSeg (c_v := c_v) hau huw hAff_au hBr_L'
        refine ⟨a :: ts_L', ts_R', hBr_aL, hBr_R', ?_⟩
        rw [hts_eq, hCross_cons, hCnt_split, hCnt_aL, add_assoc]

  have hCross_eq_uncond : ∀ (a b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts₁ ts₂ : List ℝ),
      a < b → wt3IsValidPABreaks a b γ ts₁ → wt3IsValidPABreaks a b γ ts₂ →
      wt3CrossCount γ ts₁ c_v = wt3CrossCount γ ts₂ c_v := by
    intro a₀ b₀ c_v γ ts₁₀ ts₂₀ hab₀ hBr₁₀ hBr₂₀
    have hInd : ∀ n : ℕ, ∀ (a b : ℝ) (ts₁ ts₂ : List ℝ),
        ts₁.length = n → a < b →
        wt3IsValidPABreaks a b γ ts₁ → wt3IsValidPABreaks a b γ ts₂ →
        wt3CrossCount γ ts₁ c_v = wt3CrossCount γ ts₂ c_v := by
      intro n
      refine Nat.strong_induction_on n (fun n ih a b ts₁ ts₂ hlen hab hBr₁ hBr₂ => ?_)
      rcases hBreaks_cases hab hBr₁ with ⟨hts_eq, hAff⟩ | ⟨u, rest, _, hts_eq, hau, hub, hAff_au, hBr_R⟩
      · rw [hts_eq, hCross_pair, (hCross_aff c_v γ ts₂.length a b ts₂ rfl hab hAff hBr₂).symm]
      · have hlt : (u :: rest).length < n := by rw [← hlen, hts_eq]; simp
        obtain ⟨ts₂_L, ts₂_R, hBr₂_L, hBr₂_R, hCnt₂⟩ :=
          hSplitAt c_v γ ts₂.length a u b ts₂ rfl hau hub hBr₂
        rw [hts_eq, hCross_cons, hCnt₂,
          hCross_aff c_v γ ts₂_L.length a u ts₂_L rfl hau hAff_au hBr₂_L,
          ih _ hlt u b (u :: rest) ts₂_R rfl hub hBr_R hBr₂_R]
    exact hInd ts₁₀.length a₀ b₀ ts₁₀ ts₂₀ rfl hab₀ hBr₁₀ hBr₂₀

  have hClause4 : ∀ (a b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts₁ ts₂ : List ℝ),
      a < b →
      wt3IsValidPABreaks a b γ ts₁ → wt3AvoidsGrid γ ts₁ c_v →
      wt3IsValidPABreaks a b γ ts₂ → wt3AvoidsGrid γ ts₂ c_v →
      wt3CrossCount γ ts₁ c_v = wt3CrossCount γ ts₂ c_v :=
    fun a b c_v γ ts₁ ts₂ hab hBr₁ _ hBr₂ _ => hCross_eq_uncond a b c_v γ ts₁ ts₂ hab hBr₁ hBr₂

  
  have hClause5 : ∀ (a b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ) (m_c : ℤ),
      a < b →
      wt3IsValidPABreaks a b γ ts →
      (∀ t ∈ Set.Icc a b, (γ t).1 ∈ Set.Ioo ((m_c : ℝ) + c_v) ((m_c : ℝ) + 1 + c_v)) →
      wt3AvoidsGrid γ ts c_v ∧ wt3CrossCount γ ts c_v = 0 := by
    intro a b c_v γ ts m_c _ hBr hBand
    have hmem_Icc := hList_in_Icc hBr.2.1 hBr.2.2.1 hBr.2.2.2.1
    have hFloor_eq : ∀ t ∈ ts, Int.floor ((γ t).1 - c_v) = m_c := by
      intro t ht
      have hb := hBand t (hmem_Icc t ht)
      rw [Int.floor_eq_iff]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    refine ⟨?_, ?_⟩
    · intro t ht m hEq
      have hb := hBand t (hmem_Icc t ht)
      rw [hEq] at hb
      have h1 : (m_c : ℝ) < (m : ℝ) := by linarith [hb.1]
      have h2 : (m : ℝ) < (m_c : ℝ) + 1 := by linarith [hb.2]
      have hz1 : m_c < m := by exact_mod_cast h1
      have hz2 : m < m_c + 1 := by exact_mod_cast h2
      omega
    · unfold wt3CrossCount
      rw [List.sum_eq_zero_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      split_ifs with hi
      · rw [hFloor_eq _ (List.getElem_mem hi),
            hFloor_eq _ (List.getElem_mem (Nat.lt_of_succ_lt hi)), sub_self]
        rfl
      · rfl

  
  have hPerInt : ∀ {Γ : ℝ → ℝ × ℝ},
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      ∀ (θ : ℝ) (k : ℤ), Γ (θ + (k : ℝ)) = ((Γ θ).1 + (k : ℝ), (Γ θ).2) := by
    intro Γ hPer θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : θ + (((n : ℤ) + 1 : ℤ) : ℝ) = (θ + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hPer, ih]
      ext <;> dsimp <;> push_cast <;> ring
    | pred n ih =>
      let k' : ℤ := -(n : ℤ)
      have hstep := hPer (θ + ((k' - 1 : ℤ) : ℝ))
      have h2 : θ + ((k' - 1 : ℤ) : ℝ) + 1 = θ + (k' : ℝ) := by dsimp [k']; push_cast; ring
      have ih' : Γ (θ + (k' : ℝ)) = ((Γ θ).1 + (k' : ℝ), (Γ θ).2) := ih
      rw [h2, ih'] at hstep
      have hfst := congrArg Prod.fst hstep
      have hsnd := congrArg Prod.snd hstep
      dsimp [k'] at hfst hsnd ⊢
      ext
      · push_cast at hfst ⊢; linarith
      · exact hsnd.symm

  have hShiftInt : ∀ {c_v : ℝ} {Γ : ℝ → ℝ × ℝ},
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      ∀ (k : ℤ) (n : ℕ) (u v : ℝ) (ts : List ℝ),
        ts.length = n → u < v → wt3IsValidPABreaks u v Γ ts →
        ∃ ts_k : List ℝ,
          wt3IsValidPABreaks (u + (k : ℝ)) (v + (k : ℝ)) Γ ts_k ∧
          (wt3AvoidsGrid Γ ts c_v → wt3AvoidsGrid Γ ts_k c_v) ∧
          wt3CrossCount Γ ts_k c_v = wt3CrossCount Γ ts c_v := by
    intro c_v Γ hPer k n
    have hInt := hPerInt hPer
    have hAffShift : ∀ {a b : ℝ},
        (∀ α ∈ Set.Icc (0 : ℝ) 1, Γ ((1 - α) * a + α * b) = (1 - α) • Γ a + α • Γ b) →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          Γ ((1 - α) * (a + (k : ℝ)) + α * (b + (k : ℝ))) =
            (1 - α) • Γ (a + (k : ℝ)) + α • Γ (b + (k : ℝ)) := by
      intro a b hAff α hα
      have heq : (1 - α) * (a + (k : ℝ)) + α * (b + (k : ℝ)) =
          ((1 - α) * a + α * b) + (k : ℝ) := by ring
      rw [heq, hInt, hInt a k, hInt b k, hAff α hα]
      ext <;> simp <;> ring
    have hdFloorShift : ∀ (a b : ℝ),
        dFloor Γ c_v (a + (k : ℝ)) (b + (k : ℝ)) = dFloor Γ c_v a b := by
      intro a b
      dsimp [dFloor]
      have h1 : (Γ (b + (k : ℝ))).1 - c_v = ((Γ b).1 - c_v) + (k : ℝ) := by
        rw [hInt]; dsimp; ring
      have h2 : (Γ (a + (k : ℝ))).1 - c_v = ((Γ a).1 - c_v) + (k : ℝ) := by
        rw [hInt]; dsimp; ring
      rw [h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
      congr 1; omega
    refine Nat.strong_induction_on n (fun n ih u v ts hlen huv hBr => ?_)
    rcases hBreaks_cases huv hBr with ⟨hts_eq, hAff⟩ | ⟨w, rest, _, hts_eq, huw, hwv, hAff_uw, hBr_R⟩
    · subst hts_eq
      refine ⟨[u + (k : ℝ), v + (k : ℝ)],
        hBreaks_two (by linarith) (hAffShift hAff), ?_, ?_⟩
      · intro hAv t ht m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · intro hEq; rw [hInt] at hEq; dsimp at hEq
          exact hAv u (by simp) (m - k) (by push_cast; linarith)
        · intro hEq; rw [hInt] at hEq; dsimp at hEq
          exact hAv v (by simp) (m - k) (by push_cast; linarith)
      · rw [hCross_pair, hCross_pair, hdFloorShift]
    · have hlt : (w :: rest).length < n := by rw [← hlen, hts_eq]; simp
      obtain ⟨ts_Rk, hBr_Rk, hAv_Rk, hCnt_Rk⟩ := ih _ hlt w v (w :: rest) rfl hwv hBr_R
      obtain ⟨hBr_cat, hAv_cat, hCnt_cat⟩ :=
        hConsSeg (c_v := c_v) (by linarith : u + (k : ℝ) < w + (k : ℝ))
          (by linarith : w + (k : ℝ) < v + (k : ℝ)) (hAffShift hAff_uw) hBr_Rk
      refine ⟨(u + (k : ℝ)) :: ts_Rk, hBr_cat, ?_, ?_⟩
      · intro hAv
        refine hAv_cat ?_ (hAv_Rk ?_)
        · intro m hEq; rw [hInt] at hEq; dsimp at hEq
          exact hAv u (by rw [hts_eq]; simp) (m - k) (by push_cast; linarith)
        · intro t ht m
          exact hAv t (by rw [hts_eq]; exact List.mem_cons_of_mem u ht) m
      · rw [hCnt_cat, hCnt_Rk, hts_eq, hCross_cons, hdFloorShift]

  have hClause6 : ∀ (c_v : ℝ) (Γ : ℝ → ℝ × ℝ) (ts₀ : List ℝ),
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      wt3IsValidPABreaks 0 1 Γ ts₀ →
      wt3AvoidsGrid Γ ts₀ c_v →
      (∀ a b : ℝ,
        a < b →
        (∀ m : ℤ, (Γ a).1 ≠ (m : ℝ) + c_v) →
        (∀ m : ℤ, (Γ b).1 ≠ (m : ℝ) + c_v) →
        ∃ ts_ab : List ℝ, wt3IsValidPABreaks a b Γ ts_ab ∧ wt3AvoidsGrid Γ ts_ab c_v) ∧
      (∀ (a : ℝ) (ts_a : List ℝ),
        wt3IsValidPABreaks a (a + 1) Γ ts_a →
        wt3AvoidsGrid Γ ts_a c_v →
        wt3CrossCount Γ ts_a c_v = wt3CrossCount Γ ts₀ c_v) := by
    intro c_v Γ ts₀ hPer hBr₀ hAv₀
    have hShift0 : ∀ k : ℤ, ∃ ts_k : List ℝ,
        wt3IsValidPABreaks (k : ℝ) ((k : ℝ) + 1) Γ ts_k ∧
        wt3AvoidsGrid Γ ts_k c_v ∧
        wt3CrossCount Γ ts_k c_v = wt3CrossCount Γ ts₀ c_v := by
      intro k
      obtain ⟨ts_k, hBr_k, hAv_k, hCnt_k⟩ :=
        hShiftInt (c_v := c_v) hPer k ts₀.length 0 1 ts₀ rfl zero_lt_one hBr₀
      rw [zero_add, add_comm (1 : ℝ) (k : ℝ)] at hBr_k
      exact ⟨ts_k, hBr_k, hAv_k hAv₀, hCnt_k⟩
    have hSpan : ∀ (k₀ : ℤ) (m : ℕ),
        ∃ ts_m : List ℝ,
          wt3IsValidPABreaks (k₀ : ℝ) ((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) Γ ts_m ∧
          wt3AvoidsGrid Γ ts_m c_v := by
      intro k₀ m
      induction m with
      | zero =>
        obtain ⟨ts_k, hBr_k, hAv_k, _⟩ := hShift0 k₀
        simpa using ⟨ts_k, hBr_k, hAv_k⟩
      | succ m ih =>
        obtain ⟨ts_m, hBr_m, hAv_m⟩ := ih
        obtain ⟨ts_next, hBr_next, hAv_next, _⟩ := hShift0 (k₀ + (m + 1 : ℕ))
        have heq1 : (((k₀ + (m + 1 : ℕ) : ℤ) : ℝ)) = (k₀ : ℝ) + ((m + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have heq2 : ((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) + 1 = (k₀ : ℝ) + ((m + 1 + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hBr_next' : wt3IsValidPABreaks ((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ))
            ((k₀ : ℝ) + ((m + 1 + 1 : ℕ) : ℝ)) Γ ts_next := by
          rwa [heq1, heq2] at hBr_next
        obtain ⟨ts_cat, hBr_cat, hAv_cat, _⟩ :=
          hClause3 (k₀ : ℝ) ((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ))
            ((k₀ : ℝ) + ((m + 1 + 1 : ℕ) : ℝ)) c_v Γ ts_m ts_next
            (by push_cast; linarith) (by push_cast; linarith) hBr_m hBr_next'
        exact ⟨ts_cat, hBr_cat, hAv_cat hAv_m hAv_next⟩
    refine ⟨?_, ?_⟩
    · intro a b hab ha hb
      let k₀ : ℤ := Int.floor a
      have hk₀_le : (k₀ : ℝ) ≤ a := Int.floor_le a
      have hb_ceil : b ≤ (Int.ceil b : ℝ) := Int.le_ceil b
      have hdiff_nonneg : 0 ≤ Int.ceil b - k₀ := by
        have : (k₀ : ℝ) < (Int.ceil b : ℝ) := lt_of_le_of_lt hk₀_le (lt_of_lt_of_le hab hb_ceil)
        have hz : k₀ < Int.ceil b := by exact_mod_cast this
        omega
      let m : ℕ := (Int.ceil b - k₀).toNat
      have hm_eq : (m : ℤ) = Int.ceil b - k₀ := Int.toNat_of_nonneg hdiff_nonneg
      have hm_real : (m : ℝ) = (Int.ceil b : ℝ) - (k₀ : ℝ) := by exact_mod_cast hm_eq
      have hb_le : b ≤ (k₀ : ℝ) + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      obtain ⟨ts_m, hBr_m, hAv_m⟩ := hSpan k₀ m
      obtain ⟨ts_ab, hBr_ab, hAv_ab⟩ :=
        hClause2 (k₀ : ℝ) ((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) a b c_v Γ ts_m
          hk₀_le hab hb_le hBr_m
      exact ⟨ts_ab, hBr_ab, hAv_ab hAv_m ha hb⟩
    · intro a ts_a hBr_a _
      let k : ℤ := Int.floor a
      have hk_le : (k : ℝ) ≤ a := Int.floor_le a
      have ha_lt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
      obtain ⟨ts_k, hBr_k, _, hCnt_k⟩ := hShift0 k
      rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
      · rw [← hk_eq] at hBr_a
        exact (hCross_eq_uncond (k : ℝ) ((k : ℝ) + 1) c_v Γ ts_a ts_k
          (by linarith) hBr_a hBr_k).trans hCnt_k
      · obtain ⟨ts_L, hBr_L, _⟩ :=
          hClause2 (k : ℝ) ((k : ℝ) + 1) (k : ℝ) a c_v Γ ts_k le_rfl hk_lt ha_lt.le hBr_k
        obtain ⟨ts_R, hBr_R, _⟩ :=
          hClause2 (k : ℝ) ((k : ℝ) + 1) a ((k : ℝ) + 1) c_v Γ ts_k hk_lt.le ha_lt le_rfl hBr_k
        obtain ⟨ts_LR, hBr_LR, _, hCnt_LR⟩ :=
          hClause3 (k : ℝ) a ((k : ℝ) + 1) c_v Γ ts_L ts_R hk_lt ha_lt hBr_L hBr_R
        have hCnt_k_eq : wt3CrossCount Γ ts_k c_v =
            wt3CrossCount Γ ts_L c_v + wt3CrossCount Γ ts_R c_v :=
          (hCross_eq_uncond (k : ℝ) ((k : ℝ) + 1) c_v Γ ts_k ts_LR
            (by linarith) hBr_k hBr_LR).trans hCnt_LR
        obtain ⟨ts_L1, hBr_L1, _, hCnt_L1⟩ :=
          hShiftInt (c_v := c_v) hPer 1 ts_L.length (k : ℝ) a ts_L rfl hk_lt hBr_L
        simp only [Int.cast_one] at hBr_L1
        obtain ⟨ts_RL1, hBr_RL1, _, hCnt_RL1⟩ :=
          hClause3 a ((k : ℝ) + 1) (a + 1) c_v Γ ts_R ts_L1
            ha_lt (by linarith) hBr_R hBr_L1
        have hCnt_a_eq : wt3CrossCount Γ ts_a c_v =
            wt3CrossCount Γ ts_R c_v + wt3CrossCount Γ ts_L1 c_v :=
          (hCross_eq_uncond a (a + 1) c_v Γ ts_a ts_RL1
            (by linarith) hBr_a hBr_RL1).trans hCnt_RL1
        omega

  
  have hClause7 : ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ),
      a < b → wt2Is1DPAOn a b γ →
      ∃ (ts : List ℝ) (c_v : ℝ),
        c_v ∈ Set.Ioo (0 : ℝ) 1 ∧
        wt3IsValidPABreaks a b γ ts ∧
        wt3AvoidsGrid γ ts c_v := by
    intro a b γ _ ⟨_, ts, hBr⟩
    let M : ℕ := ts.length + 1
    let B : Finset ℝ := ts.toFinset.image (fun t => (γ t).1 - (Int.floor ((γ t).1) : ℝ))
    let f_cand : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
    let C : Finset ℝ := (Finset.range M).image f_cand
    have hden_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hInj : Set.InjOn f_cand (Finset.range M : Set ℕ) := by
      intro k₁ _ k₂ _ hEq
      dsimp [f_cand] at hEq
      have h1 : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) :=
        (div_left_inj' hden_pos.ne').mp hEq
      have h2 : k₁ + 1 = k₂ + 1 := by exact_mod_cast h1
      omega
    have hC_card : C.card = M := by
      dsimp [C]
      rw [Finset.card_image_of_injOn hInj, Finset.card_range]
    have hB_card : B.card < C.card := by
      rw [hC_card]
      have h1 : B.card ≤ ts.toFinset.card := Finset.card_image_le
      have h2 : ts.toFinset.card ≤ ts.length := List.toFinset_card_le ts
      dsimp [M]; omega
    obtain ⟨c_v, hcv_C, hcv_not_B⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_card
    rcases Finset.mem_image.mp hcv_C with ⟨k, hk_mem, rfl⟩
    have hk_lt : k < M := Finset.mem_range.mp hk_mem
    have hcv_0 : 0 < f_cand k := by dsimp [f_cand]; positivity
    have hcv_1 : f_cand k < 1 := by
      dsimp [f_cand]
      rw [div_lt_one hden_pos]
      exact_mod_cast Nat.add_lt_add_right hk_lt 1
    refine ⟨ts, f_cand k, ⟨hcv_0, hcv_1⟩, hBr, ?_⟩
    intro t ht m hEq
    have hfl : Int.floor ((γ t).1) = m := by
      rw [Int.floor_eq_iff, hEq]
      exact ⟨by linarith, by linarith⟩
    have hmem_B : f_cand k ∈ B := by
      refine Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, ?_⟩
      rw [hfl]; linarith
    exact hcv_not_B hmem_B

  
  have hRightCollar : ∀ {γ : ℝ → ℝ × ℝ} (n : ℕ) (u v : ℝ) (L : List ℝ),
      L.length = n → u < v → wt3IsValidPABreaks u v γ L →
      ∃ w₂ ∈ Set.Ico u v,
        ∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * w₂ + α * v) = (1 - α) • γ w₂ + α • γ v := by
    intro γ n
    refine Nat.strong_induction_on n (fun n ih u v L hlen huv hBr => ?_)
    rcases hBreaks_cases huv hBr with ⟨_, hAff⟩ | ⟨z, rest, _, hL_eq, huz, hzv, _, hBr_R⟩
    · exact ⟨u, ⟨le_rfl, huv⟩, hAff⟩
    · have hlt : (z :: rest).length < n := by rw [← hlen, hL_eq]; simp
      obtain ⟨w₂, hw₂, hAff_w₂⟩ := ih _ hlt z v (z :: rest) rfl hzv hBr_R
      exact ⟨w₂, ⟨le_trans huz.le hw₂.1, hw₂.2⟩, hAff_w₂⟩

  have hClause8 : ∀ (I_dom : Set ℝ) (c_v a_in t_in t_out b_out : ℝ) (γ : ℝ → ℝ × ℝ)
      (m₀ : ℤ) (σ_side : ℝ) (ts_act : List ℝ),
      wt3IsExcursion I_dom γ c_v t_in t_out m₀ σ_side →
      a_in < t_in → t_out < b_out →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a_in + α * t_in) = (1 - α) • γ a_in + α • γ t_in) →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * t_out + α * b_out) = (1 - α) • γ t_out + α • γ b_out) →
      -1 < σ_side * ((γ a_in).1 - ((m₀ : ℝ) + c_v)) →
      σ_side * ((γ a_in).1 - ((m₀ : ℝ) + c_v)) < 0 →
      -1 < σ_side * ((γ b_out).1 - ((m₀ : ℝ) + c_v)) →
      σ_side * ((γ b_out).1 - ((m₀ : ℝ) + c_v)) < 0 →
      wt3IsValidPABreaks a_in b_out γ ts_act →
      wt3AvoidsGrid γ ts_act c_v →
      wt3CrossCount γ ts_act c_v = 2 := by
    intro I_dom c_v a_in t_in t_out b_out γ m₀ σ_side ts_act
      ⟨htin_out, _, hσ, htin_x, htout_x, hExc_int⟩
      hain_lt htout_lt hAff_in hAff_out hLo_a hHi_a hLo_b hHi_b hBr_act _
    obtain ⟨ts_io, hBr_io, _⟩ :=
      hClause2 a_in b_out t_in t_out c_v γ ts_act hain_lt.le htin_out htout_lt.le hBr_act
    rcases hBreaks_cases htin_out hBr_io with ⟨_, hAff_io⟩ |
      ⟨w₁, rest, _, _, hw₁_gt, hw₁_lt, hAff_w₁, hBr_w₁⟩
    · exfalso
      let t_mid : ℝ := (1 - (1 / 2 : ℝ)) * t_in + (1 / 2 : ℝ) * t_out
      have ht_mid_in : t_mid ∈ Set.Ioo t_in t_out := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
      have hval := hAff_io (1 / 2) ⟨by norm_num, by norm_num⟩
      have hx_mid : (γ t_mid).1 = (m₀ : ℝ) + c_v := by
        dsimp [t_mid]; rw [hval]; simp [htin_x, htout_x]; ring
      have hpos := (hExc_int t_mid ht_mid_in).1
      rw [hx_mid, sub_self, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · obtain ⟨w₂, hw₂_mem, hAff_w₂⟩ :=
        hRightCollar (w₁ :: rest).length w₁ t_out (w₁ :: rest) rfl hw₁_lt hBr_w₁
      let u₁ : ℝ := (t_in + w₁) / 2
      let u₂ : ℝ := (w₂ + t_out) / 2
      have hu₁_gt : t_in < u₁ := by dsimp [u₁]; linarith
      have hu₁_lt_w₁ : u₁ < w₁ := by dsimp [u₁]; linarith
      have hu₂_gt_w₂ : w₂ < u₂ := by dsimp [u₂]; linarith [hw₂_mem.2]
      have hu₂_lt : u₂ < t_out := by dsimp [u₂]; linarith [hw₂_mem.2]
      have hu₁_lt_u₂ : u₁ < u₂ := by linarith [hw₂_mem.1]
      obtain ⟨ts_mid, hBr_mid, _⟩ :=
        hClause2 a_in b_out u₁ u₂ c_v γ ts_act
          (by linarith) hu₁_lt_u₂ (by linarith) hBr_act
      let m_c : ℤ := if 0 ≤ σ_side then m₀ else m₀ - 1
      have hBand_mid : ∀ t ∈ Set.Icc u₁ u₂,
          (γ t).1 ∈ Set.Ioo ((m_c : ℝ) + c_v) ((m_c : ℝ) + 1 + c_v) := by
        intro t ht
        have hb := hExc_int t ⟨lt_of_lt_of_le hu₁_gt ht.1, lt_of_le_of_lt ht.2 hu₂_lt⟩
        rcases hσ with rfl | rfl
        · simp only [m_c, zero_le_one, ↓reduceIte]
          exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
        · have hneg : ¬ (0 : ℝ) ≤ -1 := by norm_num
          simp only [m_c, hneg, ↓reduceIte, Int.cast_sub, Int.cast_one]
          exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      have hCnt_mid : wt3CrossCount γ ts_mid c_v = 0 :=
        (hClause5 u₁ u₂ c_v γ ts_mid m_c hu₁_lt_u₂ hBr_mid hBand_mid).2
      have hAff_tu₁ := hAffSubPt hw₁_gt hAff_w₁ le_rfl hu₁_gt.le hu₁_lt_w₁.le
      have hAff_u₂t := hAffSubPt hw₂_mem.2 hAff_w₂ hu₂_gt_w₂.le hu₂_lt.le le_rfl
      obtain ⟨ts_45, hBr_45, _, hCnt_45⟩ :=
        hClause3 u₂ t_out b_out c_v γ [u₂, t_out] [t_out, b_out] hu₂_lt htout_lt
          (hBreaks_two hu₂_lt hAff_u₂t) (hBreaks_two htout_lt hAff_out)
      obtain ⟨ts_345, hBr_345, _, hCnt_345⟩ :=
        hClause3 u₁ u₂ b_out c_v γ ts_mid ts_45 hu₁_lt_u₂ (lt_trans hu₂_lt htout_lt)
          hBr_mid hBr_45
      obtain ⟨ts_2345, hBr_2345, _, hCnt_2345⟩ :=
        hClause3 t_in u₁ b_out c_v γ [t_in, u₁] ts_345 hu₁_gt
          (lt_trans hu₁_lt_u₂ (lt_trans hu₂_lt htout_lt))
          (hBreaks_two hu₁_gt hAff_tu₁) hBr_345
      obtain ⟨ts_5, hBr_5, _, hCnt_5⟩ :=
        hClause3 a_in t_in b_out c_v γ [a_in, t_in] ts_2345 hain_lt
          (lt_trans htin_out htout_lt)
          (hBreaks_two hain_lt hAff_in) hBr_2345
      have hEq := hCross_eq_uncond a_in b_out c_v γ ts_act ts_5
        (lt_trans hain_lt (lt_trans htin_out htout_lt)) hBr_act hBr_5
      rw [hEq, hCnt_5, hCnt_2345, hCnt_345, hCnt_45, hCnt_mid,
          hCross_pair, hCross_pair, hCross_pair, hCross_pair]
      have hf_in : Int.floor ((γ t_in).1 - c_v) = m₀ := by
        rw [htin_x, add_sub_cancel_right, Int.floor_intCast]
      have hf_out : Int.floor ((γ t_out).1 - c_v) = m₀ := by
        rw [htout_x, add_sub_cancel_right, Int.floor_intCast]
      have hu₁_band := hBand_mid u₁ ⟨le_rfl, hu₁_lt_u₂.le⟩
      have hu₂_band := hBand_mid u₂ ⟨hu₁_lt_u₂.le, le_rfl⟩
      have hf_u₁ : Int.floor ((γ u₁).1 - c_v) = m_c := by
        rw [Int.floor_eq_iff]; exact ⟨by linarith [hu₁_band.1], by linarith [hu₁_band.2]⟩
      have hf_u₂ : Int.floor ((γ u₂).1 - c_v) = m_c := by
        rw [Int.floor_eq_iff]; exact ⟨by linarith [hu₂_band.1], by linarith [hu₂_band.2]⟩
      rcases hσ with rfl | rfl
      · have hmc : m_c = m₀ := by simp [m_c]
        have hf_a : Int.floor ((γ a_in).1 - c_v) = m₀ - 1 := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
        have hf_b : Int.floor ((γ b_out).1 - c_v) = m₀ - 1 := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
        dsimp [dFloor]
        rw [hf_a, hf_in, hf_u₁, hf_u₂, hf_out, hf_b, hmc]
        omega
      · have hmc : m_c = m₀ - 1 := by
          have hneg : ¬ (0 : ℝ) ≤ -1 := by norm_num
          simp [m_c, hneg]
        have hf_a : Int.floor ((γ a_in).1 - c_v) = m₀ := by
          rw [Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩
        have hf_b : Int.floor ((γ b_out).1 - c_v) = m₀ := by
          rw [Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩
        dsimp [dFloor]
        rw [hf_a, hf_in, hf_u₁, hf_u₂, hf_out, hf_b, hmc]
        omega

  
  let wt4Core : ℝ → ℝ → ℝ → (ℝ → ℝ × ℝ) → ℕ → (ℕ → ℝ) → (ℕ → ℤ) → Prop :=
    fun a b c_v γ N pts fs =>
      pts 0 = a ∧
      pts (N + 1) = b ∧
      (∀ i : ℕ, i ≤ N → pts i < pts (i + 1)) ∧
      fs 0 = Int.floor ((γ a).1 - c_v) ∧
      fs N = Int.floor ((γ b).1 - c_v) ∧
      (∀ r : ℕ, r < N → fs (r + 1) = fs r + 1 ∨ fs (r + 1) = fs r - 1) ∧
      (γ a).1 ∈ Set.Ioo ((fs 0 : ℝ) + c_v) ((fs 0 : ℝ) + 1 + c_v) ∧
      (γ b).1 ∈ Set.Ioo ((fs N : ℝ) + c_v) ((fs N : ℝ) + 1 + c_v) ∧
      (∀ r : ℕ, r ≤ N → ∀ t ∈ Set.Ioo (pts r) (pts (r + 1)),
        (γ t).1 ∈ Set.Ioo ((fs r : ℝ) + c_v) ((fs r : ℝ) + 1 + c_v)) ∧
      (∀ r : ℕ, r < N →
        (γ (pts (r + 1))).1 = ((max (fs r) (fs (r + 1)) : ℤ) : ℝ) + c_v ∧
        ∃ t_L t_R : ℝ,
          a ≤ t_L ∧ t_L < pts (r + 1) ∧ pts (r + 1) < t_R ∧ t_R ≤ b ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            γ ((1 - α) * t_L + α * pts (r + 1)) = (1 - α) • γ t_L + α • γ (pts (r + 1))) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            γ ((1 - α) * pts (r + 1) + α * t_R) = (1 - α) • γ (pts (r + 1)) + α • γ t_R) ∧
          (γ t_L).1 ∈ Set.Ioo ((fs r : ℝ) + c_v) ((fs r : ℝ) + 1 + c_v) ∧
          (γ t_R).1 ∈ Set.Ioo ((fs (r + 1) : ℝ) + c_v) ((fs (r + 1) : ℝ) + 1 + c_v))

  have hStepMono : ∀ {M : ℕ} {f : ℕ → ℝ},
      (∀ i ≤ M, f i < f (i + 1)) →
      ∀ i j : ℕ, i < j → j ≤ M + 1 → f i < f j := by
    intro M f hstep i j hij hj
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | him
      · exact hstep i (by omega)
      · exact lt_trans (ih him (by omega)) (hstep m (by omega))

  have hStepLe : ∀ {M : ℕ} {f : ℕ → ℝ},
      (∀ i ≤ M, f i < f (i + 1)) →
      ∀ i j : ℕ, i ≤ j → j ≤ M + 1 → f i ≤ f j := by
    intro M f hstep i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hStepMono hstep i j hlt hj).le

  
  have hCoreSeg : ∀ {a b c_v : ℝ} {γ : ℝ → ℝ × ℝ},
      a < b →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a + α * b) = (1 - α) • γ a + α • γ b) →
      (∀ m : ℤ, (γ a).1 ≠ (m : ℝ) + c_v) →
      (∀ m : ℤ, (γ b).1 ≠ (m : ℝ) + c_v) →
      ∃ pts fs, wt4Core a b c_v γ (dFloor γ c_v a b) pts fs := by
    intro a b c_v γ hab hAff ha hb
    let x_a : ℝ := (γ a).1 - c_v
    let x_b : ℝ := (γ b).1 - c_v
    let f_a : ℤ := Int.floor x_a
    let f_b : ℤ := Int.floor x_b
    let N : ℕ := (f_b - f_a).natAbs
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hxa_lo : (f_a : ℝ) < x_a :=
      lt_of_le_of_ne (Int.floor_le x_a) (fun h => ha f_a (by dsimp [x_a] at h; linarith))
    have hxa_hi : x_a < (f_a : ℝ) + 1 := Int.lt_floor_add_one x_a
    have hxb_lo : (f_b : ℝ) < x_b :=
      lt_of_le_of_ne (Int.floor_le x_b) (fun h => hb f_b (by dsimp [x_b] at h; linarith))
    have hxb_hi : x_b < (f_b : ℝ) + 1 := Int.lt_floor_add_one x_b
    have hEval_x : ∀ t ∈ Set.Icc a b,
        (γ t).1 - c_v = x_a + ((t - a) / (b - a)) * (x_b - x_a) := by
      intro t ht
      let α : ℝ := (t - a) / (b - a)
      have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1]) hba_pos.le, (div_le_one hba_pos).mpr (by linarith [ht.2])⟩
      have heq : (1 - α) * a + α * b = t := by dsimp [α]; field_simp [hba_pos.ne']; ring
      have hval := hAff α hα
      rw [heq] at hval
      rw [hval]; simp [x_a, x_b, α]; ring
    rcases lt_trichotomy f_a f_b with hlt | hEq | hgt
    · 
      have hN_pos : 1 ≤ N := by dsimp [N]; omega
      have hN_cast : (N : ℤ) = f_b - f_a := by dsimp [N]; omega
      have hN_real : (N : ℝ) = (f_b : ℝ) - (f_a : ℝ) := by exact_mod_cast hN_cast
      have hx_diff : 0 < x_b - x_a := by
        have : (f_a : ℝ) + 1 ≤ (f_b : ℝ) := by exact_mod_cast hlt
        linarith
      let val : ℕ → ℝ := fun i =>
        if i = 0 then x_a else if i ≤ N then ((f_a + (i : ℤ) : ℤ) : ℝ) else x_b
      let pts : ℕ → ℝ := fun i => a + ((val i - x_a) / (x_b - x_a)) * (b - a)
      let fs : ℕ → ℤ := fun r => f_a + (r : ℤ)
      have hval_0 : val 0 = x_a := by simp [val]
      have hval_N1 : val (N + 1) = x_b := by simp [val]
      have hval_step : ∀ i ≤ N, val i < val (i + 1) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          have h1 : 1 ≤ N := hN_pos
          simp only [val, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1]
          push_cast; linarith
        · by_cases hiN : i < N
          · have hi1 : i + 1 ≤ N := hiN
            simp only [val, hi0, ↓reduceIte, hi, Nat.add_eq_zero_iff, one_ne_zero, and_false, hi1]
            push_cast; linarith
          · have hi_eq : i = N := by omega
            subst hi_eq
            have hnle : ¬ (N + 1 ≤ N) := by omega
            simp only [val, hi0, ↓reduceIte, le_rfl, Nat.add_eq_zero_iff, one_ne_zero, and_false, hnle]
            push_cast; linarith [hN_real]
      have hpts_0 : pts 0 = a := by dsimp [pts]; rw [hval_0]; ring
      have hpts_N1 : pts (N + 1) = b := by
        dsimp [pts]; rw [hval_N1]; field_simp [hx_diff.ne']; ring
      have hpts_step : ∀ i ≤ N, pts i < pts (i + 1) := by
        intro i hi
        dsimp [pts]
        have hv := hval_step i hi
        have hdiv : (val i - x_a) / (x_b - x_a) < (val (i + 1) - x_a) / (x_b - x_a) :=
          div_lt_div_of_pos_right (by linarith) hx_diff
        linarith [mul_lt_mul_of_pos_right hdiv hba_pos]
      have hpts_Icc : ∀ i ≤ N + 1, pts i ∈ Set.Icc a b := by
        intro i hi
        refine ⟨?_, ?_⟩
        · rw [← hpts_0]; exact hStepLe hpts_step 0 i (Nat.zero_le i) hi
        · rw [← hpts_N1]; exact hStepLe hpts_step i (N + 1) hi le_rfl
      have hpts_eval : ∀ i ≤ N + 1, (γ (pts i)).1 - c_v = val i := by
        intro i hi
        rw [hEval_x (pts i) (hpts_Icc i hi)]
        dsimp [pts]
        field_simp [hba_pos.ne', hx_diff.ne']; ring
      have hGap_band : ∀ r ≤ N, ∀ t ∈ Set.Ioo (pts r) (pts (r + 1)),
          (γ t).1 ∈ Set.Ioo ((fs r : ℝ) + c_v) ((fs r : ℝ) + 1 + c_v) := by
        intro r hr t ht
        have hr0 := (hpts_Icc r (by omega)).1
        have hr1 := (hpts_Icc (r + 1) (by omega)).2
        have ht_Icc : t ∈ Set.Icc a b := ⟨le_trans hr0 ht.1.le, le_trans ht.2.le hr1⟩
        have hx_t := hEval_x t ht_Icc
        have hx_r := hpts_eval r (by omega)
        rw [hEval_x (pts r) (hpts_Icc r (by omega))] at hx_r
        have hx_r1 := hpts_eval (r + 1) (by omega)
        rw [hEval_x (pts (r + 1)) (hpts_Icc (r + 1) (by omega))] at hx_r1
        have hslope_pos : 0 < (x_b - x_a) / (b - a) := div_pos hx_diff hba_pos
        have hgt_r : val r < (γ t).1 - c_v := by
          have h1 : ((pts r - a) / (b - a)) * (x_b - x_a) < ((t - a) / (b - a)) * (x_b - x_a) :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith [ht.1]) hba_pos) hx_diff
          linarith
        have hlt_r1 : (γ t).1 - c_v < val (r + 1) := by
          have h1 : ((t - a) / (b - a)) * (x_b - x_a) < ((pts (r + 1) - a) / (b - a)) * (x_b - x_a) :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith [ht.2]) hba_pos) hx_diff
          linarith
        have hlo_val : (fs r : ℝ) ≤ val r := by
          by_cases hr_z : r = 0
          · subst hr_z; simp [val, fs]; linarith
          · simp [val, hr_z, hr, fs]
        have hhi_val : val (r + 1) ≤ (fs r : ℝ) + 1 := by
          by_cases hr_N : r < N
          · have hr1_le : r + 1 ≤ N := hr_N
            simp [val, hr1_le, fs]; linarith
          · have hr_eq : r = N := by omega
            subst hr_eq
            have hnle : ¬ (N + 1 ≤ N) := by omega
            simp [val, hnle, fs]; linarith [hN_real]
        exact ⟨by linarith, by linarith⟩
      refine ⟨pts, fs, hpts_0, hpts_N1, hpts_step, ?_, ?_, ?_, ?_, ?_, hGap_band, ?_⟩
      · simp [fs, f_a, x_a]
      · change fs N = f_b; dsimp [fs]; omega
      · intro r _; left; dsimp [fs]; ring
      · simp [fs]; exact ⟨by linarith [hxa_lo], by linarith [hxa_hi]⟩
      · have hfsN : fs N = f_b := by dsimp [fs]; omega
        rw [hfsN]; exact ⟨by linarith [hxb_lo], by linarith [hxb_hi]⟩
      · intro r hr
        have hr1_le : r + 1 ≤ N := hr
        have hx_pt := hpts_eval (r + 1) (by omega)
        have hval_r1 : val (r + 1) = ((max (fs r) (fs (r + 1)) : ℤ) : ℝ) := by
          have hmax : max (fs r) (fs (r + 1)) = f_a + ((r + 1 : ℕ) : ℤ) := by dsimp [fs]; omega
          rw [hmax]
          simp [val, hr1_le]
        refine ⟨by linarith, (pts r + pts (r + 1)) / 2, (pts (r + 1) + pts (r + 2)) / 2, ?_⟩
        have hp_r := hpts_step r hr.le
        have hp_r1 := hpts_step (r + 1) hr1_le
        have ha_le_r := (hpts_Icc r (by omega)).1
        have hr2_le_b := (hpts_Icc (r + 2) (by omega)).2
        refine ⟨by linarith, by linarith, by linarith, by linarith,
          hAffSubPt hab hAff (by linarith) (by linarith) (by linarith),
          hAffSubPt hab hAff (by linarith) (by linarith) (by linarith),
          hGap_band r hr.le _ ⟨by linarith, by linarith⟩,
          hGap_band (r + 1) hr1_le _ ⟨by linarith, by linarith⟩⟩
    · 
      have hN0 : N = 0 := by dsimp [N]; rw [hEq]; simp
      let pts : ℕ → ℝ := fun i => if i = 0 then a else b
      let fs : ℕ → ℤ := fun _ => f_a
      have hd0 : dFloor γ c_v a b = 0 := hN0
      rw [hd0]
      refine ⟨pts, fs, by simp [pts], by simp [pts], ?_, rfl, hEq, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; have : i = 0 := by omega
        subst this; simp [pts, hab]
      · intro r hr; omega
      · dsimp [fs]; exact ⟨by linarith [hxa_lo], by linarith [hxa_hi]⟩
      · dsimp [fs]; rw [hEq]; exact ⟨by linarith [hxb_lo], by linarith [hxb_hi]⟩
      · intro r hr t ht
        have : r = 0 := by omega
        subst this
        simp only [pts, ↓reduceIte, zero_add, one_ne_zero] at ht
        have hx_t := hEval_x t ⟨ht.1.le, ht.2.le⟩
        let α : ℝ := (t - a) / (b - a)
        have hα0 : 0 < α := div_pos (by linarith [ht.1]) hba_pos
        have hα1 : α < 1 := (div_lt_one hba_pos).mpr (by linarith [ht.2])
        have hconv : (γ t).1 - c_v = (1 - α) * x_a + α * x_b := by rw [hx_t]; dsimp [α]; ring
        have hxb_fa_lo : (f_a : ℝ) < x_b := by rw [hEq]; exact hxb_lo
        have hxb_fa_hi : x_b < (f_a : ℝ) + 1 := by rw [hEq]; exact hxb_hi
        dsimp [fs]
        exact ⟨by nlinarith, by nlinarith⟩
      · intro r hr; omega
    · 
      have hN_pos : 1 ≤ N := by dsimp [N]; omega
      have hN_cast : (N : ℤ) = f_a - f_b := by dsimp [N]; omega
      have hN_real : (N : ℝ) = (f_a : ℝ) - (f_b : ℝ) := by exact_mod_cast hN_cast
      have hx_diff : 0 < x_a - x_b := by
        have : (f_b : ℝ) + 1 ≤ (f_a : ℝ) := by exact_mod_cast hgt
        linarith
      let val : ℕ → ℝ := fun i =>
        if i = 0 then x_a else if i ≤ N then ((f_a + 1 - (i : ℤ) : ℤ) : ℝ) else x_b
      let pts : ℕ → ℝ := fun i => a + ((x_a - val i) / (x_a - x_b)) * (b - a)
      let fs : ℕ → ℤ := fun r => f_a - (r : ℤ)
      have hval_0 : val 0 = x_a := by simp [val]
      have hval_N1 : val (N + 1) = x_b := by simp [val]
      have hval_step : ∀ i ≤ N, val (i + 1) < val i := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          have h1 : 1 ≤ N := hN_pos
          simp only [val, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1]
          push_cast; linarith
        · by_cases hiN : i < N
          · have hi1 : i + 1 ≤ N := hiN
            simp only [val, hi0, ↓reduceIte, hi, Nat.add_eq_zero_iff, one_ne_zero, and_false, hi1]
            push_cast; linarith
          · have hi_eq : i = N := by omega
            subst hi_eq
            have hnle : ¬ (N + 1 ≤ N) := by omega
            simp only [val, hi0, ↓reduceIte, le_rfl, Nat.add_eq_zero_iff, one_ne_zero, and_false, hnle]
            push_cast; linarith [hN_real]
      have hpts_0 : pts 0 = a := by dsimp [pts]; rw [hval_0]; ring
      have hpts_N1 : pts (N + 1) = b := by
        dsimp [pts]; rw [hval_N1]; field_simp [hx_diff.ne']; ring
      have hpts_step : ∀ i ≤ N, pts i < pts (i + 1) := by
        intro i hi
        dsimp [pts]
        have hv := hval_step i hi
        have hdiv : (x_a - val i) / (x_a - x_b) < (x_a - val (i + 1)) / (x_a - x_b) :=
          div_lt_div_of_pos_right (by linarith) hx_diff
        linarith [mul_lt_mul_of_pos_right hdiv hba_pos]
      have hpts_Icc : ∀ i ≤ N + 1, pts i ∈ Set.Icc a b := by
        intro i hi
        refine ⟨?_, ?_⟩
        · rw [← hpts_0]; exact hStepLe hpts_step 0 i (Nat.zero_le i) hi
        · rw [← hpts_N1]; exact hStepLe hpts_step i (N + 1) hi le_rfl
      have hpts_eval : ∀ i ≤ N + 1, (γ (pts i)).1 - c_v = val i := by
        intro i hi
        rw [hEval_x (pts i) (hpts_Icc i hi)]
        dsimp [pts]
        field_simp [hba_pos.ne', hx_diff.ne']; ring
      have hGap_band : ∀ r ≤ N, ∀ t ∈ Set.Ioo (pts r) (pts (r + 1)),
          (γ t).1 ∈ Set.Ioo ((fs r : ℝ) + c_v) ((fs r : ℝ) + 1 + c_v) := by
        intro r hr t ht
        have hr0 := (hpts_Icc r (by omega)).1
        have hr1 := (hpts_Icc (r + 1) (by omega)).2
        have ht_Icc : t ∈ Set.Icc a b := ⟨le_trans hr0 ht.1.le, le_trans ht.2.le hr1⟩
        have hx_t := hEval_x t ht_Icc
        have hx_r := hpts_eval r (by omega)
        rw [hEval_x (pts r) (hpts_Icc r (by omega))] at hx_r
        have hx_r1 := hpts_eval (r + 1) (by omega)
        rw [hEval_x (pts (r + 1)) (hpts_Icc (r + 1) (by omega))] at hx_r1
        have hlt_r : (γ t).1 - c_v < val r := by
          have h1 : ((pts r - a) / (b - a)) * (x_a - x_b) < ((t - a) / (b - a)) * (x_a - x_b) :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith [ht.1]) hba_pos) hx_diff
          linarith
        have hgt_r1 : val (r + 1) < (γ t).1 - c_v := by
          have h1 : ((t - a) / (b - a)) * (x_a - x_b) < ((pts (r + 1) - a) / (b - a)) * (x_a - x_b) :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith [ht.2]) hba_pos) hx_diff
          linarith
        have hlo_val : (fs r : ℝ) ≤ val (r + 1) := by
          by_cases hr_N : r < N
          · have hr1_le : r + 1 ≤ N := hr_N
            dsimp [val, fs]; rw [if_pos hr1_le]; push_cast; linarith
          · have hr_eq : r = N := by omega
            subst hr_eq
            have hnle : ¬ (N + 1 ≤ N) := by omega
            dsimp [val, fs]; rw [if_neg hnle]; push_cast; linarith [hN_real]
        have hhi_val : val r ≤ (fs r : ℝ) + 1 := by
          by_cases hr_z : r = 0
          · subst hr_z; simp [val, fs]; linarith
          · dsimp [val, fs]; rw [if_neg hr_z, if_pos hr]; push_cast; linarith
        exact ⟨by linarith, by linarith⟩
      refine ⟨pts, fs, hpts_0, hpts_N1, hpts_step, ?_, ?_, ?_, ?_, ?_, hGap_band, ?_⟩
      · simp [fs, f_a, x_a]
      · change fs N = f_b; dsimp [fs]; omega
      · intro r _; right; dsimp [fs]; ring
      · simp [fs]; exact ⟨by linarith [hxa_lo], by linarith [hxa_hi]⟩
      · have hfsN : fs N = f_b := by dsimp [fs]; omega
        rw [hfsN]; exact ⟨by linarith [hxb_lo], by linarith [hxb_hi]⟩
      · intro r hr
        have hr1_le : r + 1 ≤ N := hr
        have hx_pt := hpts_eval (r + 1) (by omega)
        have hval_r1 : val (r + 1) = ((max (fs r) (fs (r + 1)) : ℤ) : ℝ) := by
          have hmax : max (fs r) (fs (r + 1)) = f_a + 1 - ((r + 1 : ℕ) : ℤ) := by dsimp [fs]; omega
          rw [hmax]
          simp [val, hr1_le]
        refine ⟨by linarith, (pts r + pts (r + 1)) / 2, (pts (r + 1) + pts (r + 2)) / 2, ?_⟩
        have hp_r := hpts_step r hr.le
        have hp_r1 := hpts_step (r + 1) hr1_le
        have ha_le_r := (hpts_Icc r (by omega)).1
        have hr2_le_b := (hpts_Icc (r + 2) (by omega)).2
        refine ⟨by linarith, by linarith, by linarith, by linarith,
          hAffSubPt hab hAff (by linarith) (by linarith) (by linarith),
          hAffSubPt hab hAff (by linarith) (by linarith) (by linarith),
          hGap_band r hr.le _ ⟨by linarith, by linarith⟩,
          hGap_band (r + 1) hr1_le _ ⟨by linarith, by linarith⟩⟩

  
  have hCoreGlue : ∀ {a c b c_v : ℝ} {γ : ℝ → ℝ × ℝ} {N₁ N₂ : ℕ}
      {pts₁ pts₂ : ℕ → ℝ} {fs₁ fs₂ : ℕ → ℤ},
      a < c → c < b →
      wt4Core a c c_v γ N₁ pts₁ fs₁ →
      wt4Core c b c_v γ N₂ pts₂ fs₂ →
      wt4Core a b c_v γ (N₁ + N₂)
        (fun i => if i ≤ N₁ then pts₁ i else pts₂ (i - N₁))
        (fun r => if r ≤ N₁ then fs₁ r else fs₂ (r - N₁)) := by
    intro a c b c_v γ N₁ N₂ pts₁ pts₂ fs₁ fs₂ hac hcb hC₁ hC₂
    obtain ⟨hp1_0, hp1_N, hp1_step, hf1_0, hf1_N, hf1_step, ha_in, hc1_in, hgap1, hcol1⟩ := hC₁
    obtain ⟨hp2_0, hp2_N, hp2_step, hf2_0, hf2_N, hf2_step, hc2_in, hb_in, hgap2, hcol2⟩ := hC₂
    let pts : ℕ → ℝ := fun i => if i ≤ N₁ then pts₁ i else pts₂ (i - N₁)
    let fs : ℕ → ℤ := fun r => if r ≤ N₁ then fs₁ r else fs₂ (r - N₁)
    change wt4Core a b c_v γ (N₁ + N₂) pts fs
    have hf_seam : fs₁ N₁ = fs₂ 0 := hf1_N.trans hf2_0.symm
    have hfs_add : ∀ k : ℕ, fs (N₁ + k) = fs₂ k := by
      intro k
      dsimp [fs]
      by_cases hk0 : k = 0
      · subst hk0; simp [hf_seam]
      · have hnle : ¬ (N₁ + k ≤ N₁) := by omega
        simp [hnle]
    refine ⟨by simp [pts, hp1_0], ?_, ?_, by simp [fs, hf1_0], ?_, ?_,
      by simpa [fs] using ha_in, ?_, ?_, ?_⟩
    · have hnle : ¬ (N₁ + N₂ + 1 ≤ N₁) := by omega
      have hsub : N₁ + N₂ + 1 - N₁ = N₂ + 1 := by omega
      dsimp [pts]; rw [if_neg hnle, hsub, hp2_N]
    · intro i hi
      by_cases hi1 : i < N₁
      · have hi_le : i ≤ N₁ := hi1.le
        have hi1_le : i + 1 ≤ N₁ := hi1
        simp only [pts, hi_le, hi1_le, ↓reduceIte]
        exact hp1_step i hi_le
      · by_cases hi_eq : i = N₁
        · subst i
          have hnle : ¬ (N₁ + 1 ≤ N₁) := by omega
          simp only [pts, le_rfl, hnle, ↓reduceIte, Nat.add_sub_cancel_left]
          calc pts₁ N₁ < pts₁ (N₁ + 1) := hp1_step N₁ le_rfl
            _ = c := hp1_N
            _ = pts₂ 0 := hp2_0.symm
            _ < pts₂ 1 := hp2_step 0 (Nat.zero_le N₂)
        · have hi_gt : N₁ < i := by omega
          have hnle0 : ¬ (i ≤ N₁) := by omega
          have hnle1 : ¬ (i + 1 ≤ N₁) := by omega
          have hsub : i + 1 - N₁ = (i - N₁) + 1 := by omega
          simp only [pts, hnle0, hnle1, ↓reduceIte, hsub]
          exact hp2_step (i - N₁) (by omega)
    · rw [hfs_add N₂, hf2_N]
    · intro r hr
      by_cases hr1 : r < N₁
      · have hr_le : r ≤ N₁ := hr1.le
        have hr1_le : r + 1 ≤ N₁ := hr1
        dsimp [fs]; rw [if_pos hr_le, if_pos hr1_le]
        exact hf1_step r hr1
      · let k : ℕ := r - N₁
        have hr_eq : r = N₁ + k := by omega
        have hr1_eq : r + 1 = N₁ + (k + 1) := by omega
        rw [hr1_eq, hr_eq, hfs_add (k + 1), hfs_add k]
        exact hf2_step k (by omega)
    · rw [hfs_add N₂]; exact hb_in
    · intro r hr t ht
      by_cases hr_lt : r < N₁
      · have hr_le : r ≤ N₁ := hr_lt.le
        have hr1_le : r + 1 ≤ N₁ := hr_lt
        simp only [pts, hr_le, hr1_le, ↓reduceIte] at ht
        simpa [fs, hr_le] using hgap1 r hr_le t ht
      · by_cases hr_eq : r = N₁
        · subst r
          have hnle : ¬ (N₁ + 1 ≤ N₁) := by omega
          simp only [pts, le_rfl, hnle, ↓reduceIte, Nat.add_sub_cancel_left] at ht
          simp only [fs, le_rfl, ↓reduceIte]
          rcases lt_trichotomy t c with htc | rfl | hct
          · exact hgap1 N₁ le_rfl t ⟨ht.1, by rwa [hp1_N]⟩
          · exact hc1_in
          · rw [hf_seam]
            exact hgap2 0 (Nat.zero_le N₂) t ⟨by rwa [hp2_0], ht.2⟩
        · let k : ℕ := r - N₁
          have hk_pos : 0 < k := by omega
          have hr_k : r = N₁ + k := by omega
          have hnle0 : ¬ (r ≤ N₁) := by omega
          have hnle1 : ¬ (r + 1 ≤ N₁) := by omega
          have hsub : r + 1 - N₁ = k + 1 := by omega
          simp only [pts, hnle0, hnle1, ↓reduceIte, hsub] at ht
          rw [hr_k, hfs_add k]
          exact hgap2 k (by omega) t ht
    · intro r hr
      by_cases hr_lt : r < N₁
      · have hr_le : r ≤ N₁ := hr_lt.le
        have hr1_le : r + 1 ≤ N₁ := hr_lt
        obtain ⟨hx_pt, t_L, t_R, ha_L, hL_pt, hpt_R, hR_c, hAffL, hAffR, hInL, hInR⟩ :=
          hcol1 r hr_lt
        simp only [pts, fs, hr_le, hr1_le, ↓reduceIte]
        exact ⟨hx_pt, t_L, t_R, ha_L, hL_pt, hpt_R, le_trans hR_c hcb.le,
          hAffL, hAffR, hInL, hInR⟩
      · let k : ℕ := r - N₁
        have hk_lt : k < N₂ := by omega
        have hr_k : r = N₁ + k := by omega
        have hr1_k : r + 1 = N₁ + (k + 1) := by omega
        have hnle1 : ¬ (r + 1 ≤ N₁) := by omega
        have hsub1 : r + 1 - N₁ = k + 1 := by omega
        obtain ⟨hx_pt, t_L, t_R, hc_L, hL_pt, hpt_R, hR_b, hAffL, hAffR, hInL, hInR⟩ :=
          hcol2 k hk_lt
        have hpts_r1 : pts (r + 1) = pts₂ (k + 1) := by dsimp [pts]; rw [if_neg hnle1, hsub1]
        rw [hpts_r1, hr1_k, hr_k, hfs_add (k + 1), hfs_add k]
        exact ⟨hx_pt, t_L, t_R, le_trans hac.le hc_L, hL_pt, hpt_R, hR_b,
          hAffL, hAffR, hInL, hInR⟩

  
  have hBuildCore : ∀ (a b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ),
      a < b → wt3IsValidPABreaks a b γ ts → wt3AvoidsGrid γ ts c_v →
      ∃ pts fs, wt4Core a b c_v γ (wt3CrossCount γ ts c_v) pts fs := by
    intro a₀ b₀ c_v γ ts₀ hab₀ hBr₀ hAv₀
    have hInd : ∀ n : ℕ, ∀ (a b : ℝ) (ts : List ℝ),
        ts.length = n → a < b → wt3IsValidPABreaks a b γ ts → wt3AvoidsGrid γ ts c_v →
        ∃ pts fs, wt4Core a b c_v γ (wt3CrossCount γ ts c_v) pts fs := by
      intro n
      refine Nat.strong_induction_on n (fun n ih a b ts hlen hab hBr hAv => ?_)
      rcases hBreaks_cases hab hBr with ⟨hts_eq, hAff⟩ | ⟨u, rest, _, hts_eq, hau, hub, hAff_au, hBr_R⟩
      · subst hts_eq
        rw [hCross_pair]
        exact hCoreSeg hab hAff (fun m => hAv a (by simp) m) (fun m => hAv b (by simp) m)
      · have hlt : (u :: rest).length < n := by rw [← hlen, hts_eq]; simp
        obtain ⟨pts₁, fs₁, hC₁⟩ := hCoreSeg (c_v := c_v) hau hAff_au
          (fun m => hAv a (by rw [hts_eq]; simp) m)
          (fun m => hAv u (by rw [hts_eq]; simp) m)
        obtain ⟨pts₂, fs₂, hC₂⟩ := ih _ hlt u b (u :: rest) rfl hub hBr_R
          (fun t ht m => hAv t (by rw [hts_eq]; exact List.mem_cons_of_mem a ht) m)
        rw [hts_eq, hCross_cons]
        exact ⟨fun i => if i ≤ dFloor γ c_v a u then pts₁ i else pts₂ (i - dFloor γ c_v a u),
          fun r => if r ≤ dFloor γ c_v a u then fs₁ r else fs₂ (r - dFloor γ c_v a u),
          hCoreGlue hau hub hC₁ hC₂⟩
    exact hInd ts₀.length a₀ b₀ ts₀ rfl hab₀ hBr₀ hAv₀

  
  have hCoreSound : ∀ {a b c_v : ℝ} {γ : ℝ → ℝ × ℝ} {N : ℕ} {pts : ℕ → ℝ} {fs : ℕ → ℤ},
      wt4Core a b c_v γ N pts fs →
      ∀ r : ℕ, r + 1 < N → fs r = fs (r + 2) →
        let t_in := pts (r + 1)
        let t_out := pts (r + 2)
        let m₀ : ℤ := max (fs r) (fs (r + 1))
        let σ_side : ℝ := if fs r < fs (r + 1) then 1 else -1
        wt3IsExcursion (Set.Ioo a b) γ c_v t_in t_out m₀ σ_side ∧
        ∃ t_prev t_next : ℝ,
          a ≤ t_prev ∧ t_prev < t_in ∧ t_out < t_next ∧ t_next ≤ b ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            γ ((1 - α) * t_prev + α * t_in) = (1 - α) • γ t_prev + α • γ t_in) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            γ ((1 - α) * t_out + α * t_next) = (1 - α) • γ t_out + α • γ t_next) ∧
          σ_side * ((γ t_prev).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          σ_side * ((γ t_next).1 - ((m₀ : ℝ) + c_v)) < 0 := by
    intro a b c_v γ N pts fs hC r hr hturn t_in t_out m₀ σ_side
    obtain ⟨hp_0, hp_N, hp_step, _, _, hf_step, _, _, hgap, hcol⟩ := hC
    have htin_gt_a : a < t_in := by
      rw [← hp_0]; exact hStepMono hp_step 0 (r + 1) (by omega) (by omega)
    have htin_lt_out : t_in < t_out := hp_step (r + 1) (by omega)
    have htout_lt_b : t_out < b := by
      rw [← hp_N]; exact hStepMono hp_step (r + 2) (N + 1) (by omega) le_rfl
    obtain ⟨hx_in, t_L, _, ha_L, hL_in, _, _, hAff_L, _, hIn_L, _⟩ := hcol r (by omega)
    obtain ⟨hx_out, _, t_R, _, _, hout_R, hR_b, _, hAff_R, _, hIn_R⟩ := hcol (r + 1) hr
    have hm₀_eq : max (fs (r + 1)) (fs (r + 2)) = m₀ := by
      dsimp [m₀]; rw [← hturn, max_comm]
    rw [hm₀_eq] at hx_out
    have hstep_r := hf_step r (by omega)
    refine ⟨⟨htin_lt_out, fun t ht => ⟨lt_of_lt_of_le htin_gt_a ht.1, lt_of_le_of_lt ht.2 htout_lt_b⟩,
      ?_, hx_in, hx_out, ?_⟩, t_L, t_R, ha_L, hL_in, hout_R, hR_b, hAff_L, hAff_R, ?_, ?_⟩
    · dsimp [σ_side]; split_ifs <;> [left; right] <;> rfl
    · intro t ht
      have hb := hgap (r + 1) (by omega) t ht
      rcases hstep_r with hup | hdn
      · have hlt_fs : fs r < fs (r + 1) := by omega
        have hm₀_val : m₀ = fs (r + 1) := by dsimp [m₀]; omega
        simp only [σ_side, hlt_fs, ↓reduceIte, one_mul, hm₀_val]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · have hnlt_fs : ¬ fs r < fs (r + 1) := by omega
        have hm₀_val : m₀ = fs r := by dsimp [m₀]; omega
        have hfs1 : (fs (r + 1) : ℝ) = (fs r : ℝ) - 1 := by exact_mod_cast hdn
        simp only [σ_side, hnlt_fs, ↓reduceIte, hm₀_val]
        exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · rcases hstep_r with hup | hdn
      · have hlt_fs : fs r < fs (r + 1) := by omega
        have hm₀_val : (m₀ : ℝ) = (fs r : ℝ) + 1 := by
          have : m₀ = fs r + 1 := by dsimp [m₀]; omega
          exact_mod_cast this
        simp only [σ_side, hlt_fs, ↓reduceIte, one_mul, hm₀_val]
        linarith [hIn_L.2]
      · have hnlt_fs : ¬ fs r < fs (r + 1) := by omega
        have hm₀_val : m₀ = fs r := by dsimp [m₀]; omega
        simp only [σ_side, hnlt_fs, ↓reduceIte, hm₀_val]
        linarith [hIn_L.1]
    · rw [← hturn] at hIn_R
      rcases hstep_r with hup | hdn
      · have hlt_fs : fs r < fs (r + 1) := by omega
        have hm₀_val : (m₀ : ℝ) = (fs r : ℝ) + 1 := by
          have : m₀ = fs r + 1 := by dsimp [m₀]; omega
          exact_mod_cast this
        simp only [σ_side, hlt_fs, ↓reduceIte, one_mul, hm₀_val]
        linarith [hIn_R.2]
      · have hnlt_fs : ¬ fs r < fs (r + 1) := by omega
        have hm₀_val : m₀ = fs r := by dsimp [m₀]; omega
        simp only [σ_side, hnlt_fs, ↓reduceIte, hm₀_val]
        linarith [hIn_R.1]

  have hCoreComplete : ∀ {a b c_v : ℝ} {γ : ℝ → ℝ × ℝ} {N : ℕ} {pts : ℕ → ℝ} {fs : ℕ → ℤ},
      wt4Core a b c_v γ N pts fs →
      ∀ (t'_in t'_out : ℝ) (m' : ℤ) (σ' : ℝ),
        wt3IsExcursion (Set.Ioo a b) γ c_v t'_in t'_out m' σ' →
        ∃ r : ℕ, r + 1 < N ∧ fs r = fs (r + 2) ∧ t'_in = pts (r + 1) ∧ t'_out = pts (r + 2) := by
    intro a b c_v γ N pts fs hC t'_in t'_out m' σ'
      ⟨htin_out, hSub_ab, hσ', htin_x, htout_x, hExc_int⟩
    obtain ⟨hp_0, hp_N, hp_step, _, _, hf_step, ha_in, _, hgap, hcol⟩ := hC
    have hBandNotGrid : ∀ {x : ℝ} {f m : ℤ},
        x ∈ Set.Ioo ((f : ℝ) + c_v) ((f : ℝ) + 1 + c_v) → x = (m : ℝ) + c_v → False := by
      intro x f m hx hEq
      rw [hEq] at hx
      have h1 : (f : ℝ) < (m : ℝ) := by linarith [hx.1]
      have h2 : (m : ℝ) < (f : ℝ) + 1 := by linarith [hx.2]
      have hz1 : f < m := by exact_mod_cast h1
      have hz2 : m < f + 1 := by exact_mod_cast h2
      omega
    have hGridHit : ∀ k : ℕ, k ≤ N → ∀ t : ℝ, a ≤ t → t < pts (k + 1) →
        ∀ m : ℤ, (γ t).1 = (m : ℝ) + c_v → ∃ q < k, t = pts (q + 1) := by
      intro k
      induction k with
      | zero =>
        intro hk t hat ht1 m hEq
        rcases eq_or_lt_of_le hat with rfl | hgt_a
        · exact False.elim (hBandNotGrid ha_in hEq)
        · exact False.elim (hBandNotGrid (hgap 0 hk t ⟨by rwa [hp_0], ht1⟩) hEq)
      | succ k ih =>
        intro hk1 t hat ht2 m hEq
        rcases lt_trichotomy t (pts (k + 1)) with hlt | rfl | hgt
        · obtain ⟨q, hqk, hq_eq⟩ := ih (by omega) t hat hlt m hEq
          exact ⟨q, by omega, hq_eq⟩
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact False.elim (hBandNotGrid (hgap (k + 1) hk1 t ⟨hgt, ht2⟩) hEq)
    have htin_ab : t'_in ∈ Set.Ioo a b := hSub_ab ⟨le_rfl, htin_out.le⟩
    have htout_ab : t'_out ∈ Set.Ioo a b := hSub_ab ⟨htin_out.le, le_rfl⟩
    obtain ⟨r₁, hr₁_lt, hr₁_eq⟩ :=
      hGridHit N le_rfl t'_in htin_ab.1.le (by rw [hp_N]; exact htin_ab.2) m' htin_x
    obtain ⟨r₂, hr₂_lt, hr₂_eq⟩ :=
      hGridHit N le_rfl t'_out htout_ab.1.le (by rw [hp_N]; exact htout_ab.2) m' htout_x
    have hr₁_lt_r₂ : r₁ < r₂ := by
      by_contra hge
      push_neg at hge
      have hle := hStepLe hp_step (r₂ + 1) (r₁ + 1) (by omega) (by omega)
      linarith [htin_out]
    have hr₂_succ : r₂ = r₁ + 1 := by
      by_contra hne
      have hmid_idx : r₁ + 2 < r₂ + 1 := by omega
      have hp_gt : t'_in < pts (r₁ + 2) := by
        rw [hr₁_eq]; exact hp_step (r₁ + 1) (by omega)
      have hp_lt : pts (r₁ + 2) < t'_out := by
        rw [hr₂_eq]; exact hStepMono hp_step (r₁ + 2) (r₂ + 1) hmid_idx (by omega)
      have hmid_x := (hcol (r₁ + 1) (by omega)).1
      let m_mid : ℤ := max (fs (r₁ + 1)) (fs (r₁ + 2))
      have hb_mid := hExc_int (pts (r₁ + 2)) ⟨hp_gt, hp_lt⟩
      rw [hmid_x] at hb_mid
      rcases hσ' with rfl | rfl
      · have h1 : (0 : ℝ) < ((m_mid - m' : ℤ) : ℝ) := by push_cast; linarith [hb_mid.1]
        have h2 : ((m_mid - m' : ℤ) : ℝ) < 1 := by push_cast; linarith [hb_mid.2]
        have hz1 : (0 : ℤ) < m_mid - m' := by exact_mod_cast h1
        have hz2 : m_mid - m' < 1 := by exact_mod_cast h2
        omega
      · have h1 : (0 : ℝ) < ((m' - m_mid : ℤ) : ℝ) := by push_cast; linarith [hb_mid.1]
        have h2 : ((m' - m_mid : ℤ) : ℝ) < 1 := by push_cast; linarith [hb_mid.2]
        have hz1 : (0 : ℤ) < m' - m_mid := by exact_mod_cast h1
        have hz2 : m' - m_mid < 1 := by exact_mod_cast h2
        omega
    subst hr₂_succ
    have hx1 := (hcol r₁ hr₁_lt).1
    rw [← hr₁_eq, htin_x] at hx1
    have hx2 := (hcol (r₁ + 1) hr₂_lt).1
    rw [← hr₂_eq, htout_x] at hx2
    have hm1 : m' = max (fs r₁) (fs (r₁ + 1)) := by
      have : (m' : ℝ) = ((max (fs r₁) (fs (r₁ + 1)) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have hm2 : m' = max (fs (r₁ + 1)) (fs (r₁ + 2)) := by
      have : (m' : ℝ) = ((max (fs (r₁ + 1)) (fs (r₁ + 2)) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have hs1 := hf_step r₁ hr₁_lt
    have hs2 := hf_step (r₁ + 1) hr₂_lt
    change fs (r₁ + 2) = fs (r₁ + 1) + 1 ∨ fs (r₁ + 2) = fs (r₁ + 1) - 1 at hs2
    simp only [max_def] at hm1 hm2
    refine ⟨r₁, hr₂_lt, ?_, hr₁_eq, hr₂_eq⟩
    omega

  
  have hNoTurnLinear : ∀ {K : ℕ} {fs : ℕ → ℤ},
      1 ≤ K →
      (∀ r < K, fs (r + 1) = fs r + 1 ∨ fs (r + 1) = fs r - 1) →
      (∀ r : ℕ, r + 1 < K → fs r ≠ fs (r + 2)) →
      fs K = fs 0 + (K : ℤ) * (fs 1 - fs 0) := by
    intro K fs hK1 hstep hnoturn
    have hInd : ∀ k : ℕ, k ≤ K →
        (k < K → fs (k + 1) - fs k = fs 1 - fs 0) ∧
        fs k = fs 0 + (k : ℤ) * (fs 1 - fs 0) := by
      intro k
      induction k with
      | zero =>
        intro _; exact ⟨fun _ => rfl, by simp⟩
      | succ k ih =>
        intro hk1
        obtain ⟨hdiff_k, hval_k⟩ := ih (by omega)
        have hstep_k := hdiff_k (by omega)
        refine ⟨fun hk_lt => ?_, ?_⟩
        · have hs_a := hstep k (by omega)
          have hs_b := hstep (k + 1) hk_lt
          change fs (k + 2) = fs (k + 1) + 1 ∨ fs (k + 2) = fs (k + 1) - 1 at hs_b
          have hne := hnoturn k hk_lt
          have hsame : fs (k + 2) - fs (k + 1) = fs (k + 1) - fs k := by omega
          exact hsame.trans hstep_k
        · push_cast; linarith
    exact (hInd K le_rfl).2

  
  have hClause9 : ∀ (a b c_v : ℝ) (γ : ℝ → ℝ × ℝ) (ts : List ℝ),
      a < b →
      c_v ∈ Set.Ioo (0 : ℝ) 1 →
      wt3IsValidPABreaks a b γ ts →
      wt3AvoidsGrid γ ts c_v →
      (γ a).1 = 0 →
      (γ b).1 = 0 →
      (wt3CrossCount γ ts c_v = 0 ∧ ∀ t ∈ Set.Icc a b, (γ t).1 ∈ Set.Ioo (c_v - 1) c_v) ∨
      (2 ≤ wt3CrossCount γ ts c_v ∧
        ∃ (t_prev t_in t_out t_next : ℝ) (m₀ : ℤ) (σ_side : ℝ),
          a ≤ t_prev ∧ t_prev < t_in ∧ t_out < t_next ∧ t_next ≤ b ∧
          wt3IsExcursion (Set.Ioo a b) γ c_v t_in t_out m₀ σ_side ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            γ ((1 - α) * t_prev + α * t_in) = (1 - α) • γ t_prev + α • γ t_in) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            γ ((1 - α) * t_out + α * t_next) = (1 - α) • γ t_out + α • γ t_next) ∧
          σ_side * ((γ t_prev).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          σ_side * ((γ t_next).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          (∀ (t'_in t'_out : ℝ) (m' : ℤ) (σ' : ℝ),
            wt3IsExcursion (Set.Ioo a b) γ c_v t'_in t'_out m' σ' →
            |(γ t_out).2 - (γ t_in).2| ≤ |(γ t'_out).2 - (γ t'_in).2|)) := by
    intro a b c_v γ ts hab hcv hBr hAv hγa hγb
    obtain ⟨pts, fs, hCore⟩ := hBuildCore a b c_v γ ts hab hBr hAv
    set N := wt3CrossCount γ ts c_v
    have hfl_neg_cv : Int.floor (-c_v) = -1 := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith [hcv.2], by linarith [hcv.1]⟩
    have hfs0 : fs 0 = -1 := by
      rw [hCore.2.2.2.1, hγa, zero_sub, hfl_neg_cv]
    have hfsN : fs N = -1 := by
      rw [hCore.2.2.2.2.1, hγb, zero_sub, hfl_neg_cv]
    by_cases hN0 : N = 0
    · left
      refine ⟨hN0, fun t ht => ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hgt_a
      · rw [hγa]; exact ⟨by linarith [hcv.2], hcv.1⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt_b
        · rw [hγb]; exact ⟨by linarith [hcv.2], hcv.1⟩
        · have hp0 : pts 0 = a := hCore.1
          have hp1 : pts 1 = b := by
            have h := hCore.2.1; rw [hN0] at h; simpa using h
          have hb := hCore.2.2.2.2.2.2.2.2.1 0 (Nat.zero_le N) t ⟨by rwa [hp0], by rwa [hp1]⟩
          rw [hfs0] at hb; push_cast at hb
          exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · right
      have hN_ge2 : 2 ≤ N := by
        by_contra hlt2
        have hN1 : N = 1 := by omega
        have hs0 := hCore.2.2.2.2.2.1 0 (by omega)
        change fs 1 = fs 0 + 1 ∨ fs 1 = fs 0 - 1 at hs0
        rw [hN1] at hfsN
        omega
      refine ⟨hN_ge2, ?_⟩
      let E_arc : Finset ℕ := (Finset.range (N - 1)).filter (fun r => fs r = fs (r + 2))
      have hNonempty : E_arc.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        have hnoturn : ∀ r : ℕ, r + 1 < N → fs r ≠ fs (r + 2) := by
          intro r hr hEq
          have hmem : r ∈ E_arc :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hEq⟩
          rw [hEmpty] at hmem; exact Finset.notMem_empty r hmem
        have hlin := hNoTurnLinear (by omega : 1 ≤ N) hCore.2.2.2.2.2.1 hnoturn
        have hs0 := hCore.2.2.2.2.2.1 0 (by omega)
        change fs 1 = fs 0 + 1 ∨ fs 1 = fs 0 - 1 at hs0
        rw [hfs0, hfsN] at hlin
        rw [hfs0] at hs0
        rcases hs0 with hup | hdn
        · rw [hup] at hlin; omega
        · rw [hdn] at hlin; omega
      obtain ⟨r_min, hr_mem, hMin⟩ :=
        Finset.exists_min_image E_arc
          (fun r => |(γ (pts (r + 2))).2 - (γ (pts (r + 1))).2|) hNonempty
      rcases Finset.mem_filter.mp hr_mem with ⟨hr_range, hr_turn⟩
      have hr_lt : r_min + 1 < N := by have := Finset.mem_range.mp hr_range; omega
      obtain ⟨hExc, t_prev, t_next, ha_prev, hprev_in, hout_next, hnext_b,
        hAff_prev, hAff_next, hNeg_prev, hNeg_next⟩ :=
        hCoreSound hCore r_min hr_lt hr_turn
      refine ⟨t_prev, pts (r_min + 1), pts (r_min + 2), t_next,
        max (fs r_min) (fs (r_min + 1)),
        if fs r_min < fs (r_min + 1) then 1 else -1,
        ha_prev, hprev_in, hout_next, hnext_b, hExc,
        hAff_prev, hAff_next, hNeg_prev, hNeg_next, ?_⟩
      intro t'_in t'_out m' σ' hExc'
      obtain ⟨r', hr'_lt, hr'_turn, rfl, rfl⟩ :=
        hCoreComplete hCore t'_in t'_out m' σ' hExc'
      exact hMin r' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr'_turn⟩)

  
  have hDomShift01 : ∀ {Γ : ℝ → ℝ × ℝ} (t_star : ℝ) (n : ℕ) (u v : ℝ) (L : List ℝ),
      L.length = n → u < v → wt3IsValidPABreaks u v Γ L →
      ∃ L' : List ℝ, wt3IsValidPABreaks (u - t_star) (v - t_star) (fun s => Γ (t_star + s)) L' := by
    intro Γ t_star n
    refine Nat.strong_induction_on n (fun n ih u v L hlen huv hBr => ?_)
    rcases hBreaks_cases huv hBr with ⟨_, hAff⟩ | ⟨w, rest, _, hL_eq, huw, hwv, hAff_uw, hBr_R⟩
    · refine ⟨[u - t_star, v - t_star], hBreaks_two (by linarith) (fun α hα => ?_)⟩
      have heq : t_star + ((1 - α) * (u - t_star) + α * (v - t_star)) =
          (1 - α) * u + α * v := by ring
      have hu : t_star + (u - t_star) = u := by ring
      have hv : t_star + (v - t_star) = v := by ring
      rw [heq, hu, hv]
      exact hAff α hα
    · have hlt : (w :: rest).length < n := by rw [← hlen, hL_eq]; simp
      obtain ⟨L'_R, hBr'_R⟩ := ih _ hlt w v (w :: rest) rfl hwv hBr_R
      obtain ⟨hBr_cat, _, _⟩ := hConsSeg (c_v := 0)
        (by linarith : u - t_star < w - t_star)
        (by linarith : w - t_star < v - t_star)
        (fun α hα => by
          have heq : t_star + ((1 - α) * (u - t_star) + α * (w - t_star)) =
              (1 - α) * u + α * w := by ring
          have hu : t_star + (u - t_star) = u := by ring
          have hw : t_star + (w - t_star) = w := by ring
          rw [heq, hu, hw]; exact hAff_uw α hα) hBr'_R
      exact ⟨(u - t_star) :: L'_R, hBr_cat⟩

  have hClause10 : ∀ (c_v : ℝ) (Γ : ℝ → ℝ × ℝ) (ts₀ : List ℝ),
      c_v ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      wt3IsValidPABreaks 0 1 Γ ts₀ →
      wt3AvoidsGrid Γ ts₀ c_v →
      (wt3CrossCount Γ ts₀ c_v = 1 ∧
        ∃ (t_star : ℝ) (m_star : ℤ),
          t_star ∈ Set.Ioo (0 : ℝ) 1 ∧
          (Γ t_star).1 = (m_star : ℝ) + c_v ∧
          wt2Is1DPAOn 0 1 (fun u => Γ (t_star + u)) ∧
          ∀ u ∈ Set.Ioo (0 : ℝ) 1, (Γ (t_star + u)).1 ∈ Set.Ioo ((Γ t_star).1) ((Γ t_star).1 + 1)) ∨
      (3 ≤ wt3CrossCount Γ ts₀ c_v ∧
        ∃ (t_prev t_in t_out t_next : ℝ) (m₀ : ℤ) (σ_side : ℝ),
          t_prev < t_in ∧ t_in ∈ Set.Ioo (0 : ℝ) 1 ∧ t_out - t_in < 1 ∧ t_out < t_next ∧
          wt3IsExcursion Set.univ Γ c_v t_in t_out m₀ σ_side ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            Γ ((1 - α) * t_prev + α * t_in) = (1 - α) • Γ t_prev + α • Γ t_in) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            Γ ((1 - α) * t_out + α * t_next) = (1 - α) • Γ t_out + α • Γ t_next) ∧
          σ_side * ((Γ t_prev).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          σ_side * ((Γ t_next).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
          (∀ (t'_in t'_out : ℝ) (m' : ℤ) (σ' : ℝ),
            wt3IsExcursion Set.univ Γ c_v t'_in t'_out m' σ' →
            |(Γ t_out).2 - (Γ t_in).2| ≤ |(Γ t'_out).2 - (Γ t'_in).2|)) := by
    intro c_v Γ ts₀ _ hPer hBr₀ hAv₀
    have hInt := hPerInt hPer
    obtain ⟨pts₀, fs₀, hCore₀⟩ := hBuildCore 0 1 c_v Γ ts₀ zero_lt_one hBr₀ hAv₀
    set N₀ := wt3CrossCount Γ ts₀ c_v
    have hfs₀_end : fs₀ N₀ = fs₀ 0 + 1 := by
      rw [hCore₀.2.2.2.2.1, hCore₀.2.2.2.1]
      have h1 : (Γ 1).1 - c_v = ((Γ 0).1 - c_v) + 1 := by
        have hp := hPer 0; rw [zero_add] at hp; rw [hp]; dsimp; ring
      rw [h1, Int.floor_add_one]
    have hN₀_dich : N₀ = 1 ∨ 3 ≤ N₀ := by
      by_contra hno
      push_neg at hno
      rcases eq_or_ne N₀ 0 with h0 | hn0
      · rw [h0] at hfs₀_end; omega
      · have h2 : N₀ = 2 := by omega
        have hs0 := hCore₀.2.2.2.2.2.1 0 (by omega)
        have hs1 := hCore₀.2.2.2.2.2.1 1 (by omega)
        change fs₀ 1 = fs₀ 0 + 1 ∨ fs₀ 1 = fs₀ 0 - 1 at hs0
        change fs₀ 2 = fs₀ 1 + 1 ∨ fs₀ 2 = fs₀ 1 - 1 at hs1
        rw [h2] at hfs₀_end
        omega
    have hN₀_pos : 1 ≤ N₀ := by rcases hN₀_dich with h1 | h3 <;> omega

    
    let pts_sh : ℕ → ℝ := fun i => pts₀ i + 1
    let fs_sh : ℕ → ℤ := fun r => fs₀ r + 1
    have hCore_sh : wt4Core 1 2 c_v Γ N₀ pts_sh fs_sh := by
      obtain ⟨hp0, hpN, hp_step, hf0, hfN, hf_step, h0_in, h1_in, hgap, hcol⟩ := hCore₀
      refine ⟨by dsimp [pts_sh]; rw [hp0, zero_add],
        by dsimp [pts_sh]; rw [hpN]; norm_num,
        fun i hi => by dsimp [pts_sh]; linarith [hp_step i hi],
        ?_, ?_,
        fun r hr => by
          dsimp [fs_sh]
          rcases hf_step r hr with hup | hdn
          · left; omega
          · right; omega,
        ?_, ?_, ?_, ?_⟩
      · dsimp [fs_sh]
        have h1 : (Γ 1).1 - c_v = ((Γ 0).1 - c_v) + 1 := by
          have hp := hPer 0; rw [zero_add] at hp; rw [hp]; dsimp; ring
        rw [h1, Int.floor_add_one, hf0]
      · dsimp [fs_sh]
        have h2 : (Γ 2).1 - c_v = ((Γ 1).1 - c_v) + 1 := by
          have hp := hPer 1; norm_num at hp; rw [hp]; dsimp; ring
        rw [h2, Int.floor_add_one, hfN]
      · dsimp [fs_sh]; push_cast
        have hp := hPer 0; rw [zero_add] at hp; rw [hp]; dsimp
        exact ⟨by linarith [h0_in.1], by linarith [h0_in.2]⟩
      · dsimp [fs_sh]; push_cast
        have hp := hPer 1; norm_num at hp; rw [hp]; dsimp
        exact ⟨by linarith [h1_in.1], by linarith [h1_in.2]⟩
      · intro r hr t ht
        dsimp [pts_sh] at ht
        dsimp [fs_sh]; push_cast
        have hb := hgap r hr (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hp := hPer (t - 1); rw [sub_add_cancel] at hp; rw [hp]; dsimp
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · intro r hr
        obtain ⟨hx_pt, t_L, t_R, h0_L, hL_pt, hpt_R, hR_1, hAffL, hAffR, hInL, hInR⟩ :=
          hcol r hr
        dsimp [pts_sh, fs_sh]
        have hmax : max (fs₀ r + 1) (fs₀ (r + 1) + 1) = max (fs₀ r) (fs₀ (r + 1)) + 1 := by omega
        refine ⟨?_, t_L + 1, t_R + 1, by linarith, by linarith, by linarith, by linarith,
          ?_, ?_, ?_, ?_⟩
        · rw [hPer, hx_pt, hmax]; dsimp; push_cast; ring
        · intro α hα
          have heq : (1 - α) * (t_L + 1) + α * (pts₀ (r + 1) + 1) =
              ((1 - α) * t_L + α * pts₀ (r + 1)) + 1 := by ring
          rw [heq, hPer, hPer t_L, hPer (pts₀ (r + 1)), hAffL α hα]
          ext <;> simp <;> ring
        · intro α hα
          have heq : (1 - α) * (pts₀ (r + 1) + 1) + α * (t_R + 1) =
              ((1 - α) * pts₀ (r + 1) + α * t_R) + 1 := by ring
          rw [heq, hPer, hPer (pts₀ (r + 1)), hPer t_R, hAffR α hα]
          ext <;> simp <;> ring
        · rw [hPer]; dsimp; push_cast
          exact ⟨by linarith [hInL.1], by linarith [hInL.2]⟩
        · rw [hPer]; dsimp; push_cast
          exact ⟨by linarith [hInR.1], by linarith [hInR.2]⟩

    have hCore₂_raw := hCoreGlue zero_lt_one one_lt_two hCore₀ hCore_sh
    rw [← Nat.two_mul] at hCore₂_raw
    let pts₂ : ℕ → ℝ := fun i => if i ≤ N₀ then pts₀ i else pts_sh (i - N₀)
    let fs₂ : ℕ → ℤ := fun r => if r ≤ N₀ then fs₀ r else fs_sh (r - N₀)
    have hCore₂ : wt4Core 0 2 c_v Γ (2 * N₀) pts₂ fs₂ := hCore₂_raw

    rcases hN₀_dich with hN1 | hN3
    · 
      left
      refine ⟨hN1, ?_⟩
      let t_star : ℝ := pts₀ 1
      let m_star : ℤ := fs₀ 1
      have ht_star_0 : 0 < t_star := by
        dsimp [t_star]; rw [← hCore₀.1]; exact hCore₀.2.2.1 0 (Nat.zero_le N₀)
      have ht_star_1 : t_star < 1 := by
        dsimp [t_star]
        have hp2 : pts₀ 2 = 1 := by
          have h := hCore₀.2.1; rw [hN1] at h; simpa using h
        rw [← hp2]
        exact hCore₀.2.2.1 1 (by omega)
      have hx_star : (Γ t_star).1 = (m_star : ℝ) + c_v := by
        have hx := (hCore₀.2.2.2.2.2.2.2.2.2 0 (by omega)).1
        have hfs1 : fs₀ 1 = fs₀ 0 + 1 := by simpa [hN1] using hfs₀_end
        have hmax : max (fs₀ 0) (fs₀ 1) = m_star := by dsimp [m_star]; omega
        rwa [hmax] at hx
      have hShift1 : ∀ (n : ℕ) (u v : ℝ) (L : List ℝ),
          L.length = n → u < v → wt3IsValidPABreaks u v Γ L →
          ∃ L₁ : List ℝ, wt3IsValidPABreaks (u + 1) (v + 1) Γ L₁ := by
        intro n
        refine Nat.strong_induction_on n (fun n ih u v L hlen huv hBr => ?_)
        rcases hBreaks_cases huv hBr with ⟨_, hAff⟩ | ⟨w, rest, _, hL_eq, huw, hwv, hAff_uw, hBr_R⟩
        · refine ⟨[u + 1, v + 1], hBreaks_two (by linarith) (fun α hα => ?_)⟩
          have heq : (1 - α) * (u + 1) + α * (v + 1) = ((1 - α) * u + α * v) + 1 := by ring
          rw [heq, hPer, hPer u, hPer v, hAff α hα]
          ext <;> simp <;> ring
        · have hlt : (w :: rest).length < n := by rw [← hlen, hL_eq]; simp
          obtain ⟨L₁_R, hBr₁_R⟩ := ih _ hlt w v (w :: rest) rfl hwv hBr_R
          obtain ⟨hBr_cat, _, _⟩ := hConsSeg (c_v := c_v)
            (by linarith : u + 1 < w + 1) (by linarith : w + 1 < v + 1)
            (fun α hα => by
              have heq : (1 - α) * (u + 1) + α * (w + 1) = ((1 - α) * u + α * w) + 1 := by ring
              rw [heq, hPer, hPer u, hPer w, hAff_uw α hα]
              ext <;> simp <;> ring) hBr₁_R
          exact ⟨(u + 1) :: L₁_R, hBr_cat⟩
      obtain ⟨ts_12, hBr_12⟩ := hShift1 ts₀.length 0 1 ts₀ rfl zero_lt_one hBr₀
      rw [zero_add] at hBr_12
      have hBr_12' : wt3IsValidPABreaks 1 2 Γ ts_12 := by convert hBr_12 using 2; norm_num
      obtain ⟨ts_02, hBr_02, _, _⟩ :=
        hClause3 0 1 2 c_v Γ ts₀ ts_12 zero_lt_one one_lt_two hBr₀ hBr_12'
      obtain ⟨ts_sub, hBr_sub, _⟩ :=
        hClause2 0 2 t_star (t_star + 1) c_v Γ ts_02
          ht_star_0.le (by linarith) (by linarith) hBr_02
      obtain ⟨ts_u, hBr_u⟩ :=
        hDomShift01 t_star ts_sub.length t_star (t_star + 1) ts_sub rfl (by linarith) hBr_sub
      have hBr_u' : wt3IsValidPABreaks 0 1 (fun u => Γ (t_star + u)) ts_u := by
        convert hBr_u using 2 <;> ring
      refine ⟨t_star, m_star, ⟨ht_star_0, ht_star_1⟩, hx_star,
        hClause1 0 1 (fun u => Γ (t_star + u)) ts_u zero_lt_one hBr_u', ?_⟩
      intro u hu
      have hp2_1 : pts₂ 1 = t_star := by simp [pts₂, hN1, t_star]
      have hp2_2 : pts₂ 2 = t_star + 1 := by simp [pts₂, pts_sh, hN1, t_star]
      have hfs2_1 : fs₂ 1 = m_star := by simp [fs₂, hN1, m_star]
      have hb := hCore₂.2.2.2.2.2.2.2.2.1 1 (by omega) (t_star + u)
        ⟨by rw [hp2_1]; linarith [hu.1], by rw [hp2_2]; linarith [hu.2]⟩
      rw [hfs2_1] at hb
      rw [hx_star]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · 
      right
      refine ⟨hN3, ?_⟩
      let E_per : Finset ℕ := (Finset.range N₀).filter (fun r => fs₂ r = fs₂ (r + 2))
      have hfs2_0 : fs₂ 0 = fs₀ 0 := by simp [fs₂]
      have hfs2_N₀ : fs₂ N₀ = fs₀ 0 + 1 := by simp [fs₂, hfs₀_end]
      have hNonempty : E_per.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        have hnoturn : ∀ r : ℕ, r + 1 < N₀ → fs₂ r ≠ fs₂ (r + 2) := by
          intro r hr hEq
          have hmem : r ∈ E_per :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hEq⟩
          rw [hEmpty] at hmem; exact Finset.notMem_empty r hmem
        have hstep_sub : ∀ r < N₀, fs₂ (r + 1) = fs₂ r + 1 ∨ fs₂ (r + 1) = fs₂ r - 1 :=
          fun r hr => hCore₂.2.2.2.2.2.1 r (by omega)
        have hlin := hNoTurnLinear (by omega : 1 ≤ N₀) hstep_sub hnoturn
        have hs0 := hstep_sub 0 (by omega)
        change fs₂ 1 = fs₂ 0 + 1 ∨ fs₂ 1 = fs₂ 0 - 1 at hs0
        rw [hfs2_N₀, ← hfs2_0] at hlin
        rcases hs0 with hup | hdn
        · rw [hup] at hlin
          have hsub : fs₂ 0 + 1 - fs₂ 0 = 1 := by ring
          rw [hsub, mul_one] at hlin; omega
        · rw [hdn] at hlin
          have hsub : fs₂ 0 - 1 - fs₂ 0 = -1 := by ring
          rw [hsub, mul_neg_one] at hlin; omega
      obtain ⟨r_min, hr_mem, hMin⟩ :=
        Finset.exists_min_image E_per
          (fun r => |(Γ (pts₂ (r + 2))).2 - (Γ (pts₂ (r + 1))).2|) hNonempty
      rcases Finset.mem_filter.mp hr_mem with ⟨hr_range, hr_turn⟩
      have hr_lt_N₀ : r_min < N₀ := Finset.mem_range.mp hr_range
      have hr_lt_2N₀ : r_min + 1 < 2 * N₀ := by omega
      obtain ⟨hExc_02, t_prev, t_next, _, hprev_in, hout_next, _,
        hAff_prev, hAff_next, hNeg_prev, hNeg_next⟩ :=
        hCoreSound hCore₂ r_min hr_lt_2N₀ hr_turn
      let t_in := pts₂ (r_min + 1)
      let t_out := pts₂ (r_min + 2)
      have htin_eq0 : t_in = pts₀ (r_min + 1) := by
        dsimp [t_in, pts₂]; exact if_pos hr_lt_N₀
      have htin_01 : t_in ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [htin_eq0]
        refine ⟨?_, ?_⟩
        · rw [← hCore₀.1]; exact hStepMono hCore₀.2.2.1 0 (r_min + 1) (by omega) (by omega)
        · rw [← hCore₀.2.1]; exact hStepMono hCore₀.2.2.1 (r_min + 1) (N₀ + 1) (by omega) le_rfl
      have hspan_lt1 : t_out - t_in < 1 := by
        have hlt_idx : r_min + 2 < r_min + 1 + N₀ := by omega
        have hle_top : r_min + 1 + N₀ ≤ 2 * N₀ + 1 := by omega
        have hp_lt := hStepMono hCore₂.2.2.1 (r_min + 2) (r_min + 1 + N₀) hlt_idx hle_top
        have hnle : ¬ (r_min + 1 + N₀ ≤ N₀) := by omega
        have hsub : r_min + 1 + N₀ - N₀ = r_min + 1 := by omega
        have hp_shift : pts₂ (r_min + 1 + N₀) = t_in + 1 := by
          dsimp [pts₂, pts_sh]; rw [if_neg hnle, hsub, htin_eq0]
        dsimp [t_out] at hp_lt ⊢
        linarith
      have hExc_univ : wt3IsExcursion Set.univ Γ c_v t_in t_out
          (max (fs₂ r_min) (fs₂ (r_min + 1)))
          (if fs₂ r_min < fs₂ (r_min + 1) then 1 else -1) := by
        obtain ⟨h1, _, h3, h4, h5, h6⟩ := hExc_02
        exact ⟨h1, Set.subset_univ _, h3, h4, h5, h6⟩
      refine ⟨t_prev, t_in, t_out, t_next,
        max (fs₂ r_min) (fs₂ (r_min + 1)),
        if fs₂ r_min < fs₂ (r_min + 1) then 1 else -1,
        hprev_in, htin_01, hspan_lt1, hout_next, hExc_univ,
        hAff_prev, hAff_next, hNeg_prev, hNeg_next, ?_⟩
      intro t'_in t'_out m' σ' ⟨ht'_lt, _, hσ', ht'_in_x, ht'_out_x, hExc'_int⟩
      have ht'_span : t'_out - t'_in < 1 := by
        by_contra hge1
        push_neg at hge1
        have hp1 := hPer t'_in
        rcases eq_or_lt_of_le (by linarith : t'_in + 1 ≤ t'_out) with heq1 | hlt1
        · have hx : (Γ t'_out).1 = (Γ t'_in).1 + 1 := by rw [← heq1, hp1]
          linarith [ht'_in_x, ht'_out_x]
        · have hb := hExc'_int (t'_in + 1) ⟨by linarith, hlt1⟩
          have hx : (Γ (t'_in + 1)).1 - ((m' : ℝ) + c_v) = 1 := by
            rw [hp1, ht'_in_x]; dsimp; ring
          rw [hx, mul_one] at hb
          rcases hσ' with rfl | rfl <;> linarith [hb.1, hb.2]
      let k : ℤ := Int.floor t'_in
      let s_in : ℝ := t'_in - (k : ℝ)
      let s_out : ℝ := t'_out - (k : ℝ)
      have hs_in_nonneg : 0 ≤ s_in := sub_nonneg.mpr (Int.floor_le t'_in)
      have hs_in_lt1 : s_in < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t'_in)
      have hs_in_ne0 : s_in ≠ 0 := by
        intro hz
        have htk : t'_in = (k : ℝ) := by dsimp [s_in] at hz; linarith
        have h0_mem : (0 : ℝ) ∈ ts₀ := by
          have hh := hBr₀.2.2.1
          cases ts₀ with
          | nil => simp at hh
          | cons hd tl => simp at hh; subst hd; exact List.mem_cons_self
        have h0k := hInt 0 k; rw [zero_add] at h0k
        have hx : (Γ 0).1 + (k : ℝ) = (m' : ℝ) + c_v := by
          rw [htk] at ht'_in_x; rw [h0k] at ht'_in_x; exact ht'_in_x
        exact hAv₀ 0 h0_mem (m' - k) (by push_cast; linarith)
      have hs_in_pos : 0 < s_in := lt_of_le_of_ne hs_in_nonneg hs_in_ne0.symm
      have hs_lt : s_in < s_out := by dsimp [s_in, s_out]; linarith
      have hs_out_lt2 : s_out < 2 := by dsimp [s_in, s_out] at hs_in_lt1 ⊢; linarith
      have hShift_val : ∀ s : ℝ, Γ s = ((Γ (s + (k : ℝ))).1 - (k : ℝ), (Γ (s + (k : ℝ))).2) := by
        intro s
        rw [hInt s k]; ext <;> dsimp <;> ring
      have hExc'_02 : wt3IsExcursion (Set.Ioo 0 2) Γ c_v s_in s_out (m' - k) σ' := by
        refine ⟨hs_lt, fun s hs => ⟨lt_of_lt_of_le hs_in_pos hs.1, lt_of_le_of_lt hs.2 hs_out_lt2⟩,
          hσ', ?_, ?_, ?_⟩
        · have h := hShift_val s_in
          have hk_eq : s_in + (k : ℝ) = t'_in := by dsimp [s_in]; ring
          rw [hk_eq] at h
          have h1 := congrArg Prod.fst h; dsimp at h1
          rw [h1, ht'_in_x]; push_cast; ring
        · have h := hShift_val s_out
          have hk_eq : s_out + (k : ℝ) = t'_out := by dsimp [s_out]; ring
          rw [hk_eq] at h
          have h1 := congrArg Prod.fst h; dsimp at h1
          rw [h1, ht'_out_x]; push_cast; ring
        · intro s hs
          have h := hShift_val s
          have h1 := congrArg Prod.fst h; dsimp at h1
          have hdiff : (Γ s).1 - (((m' - k : ℤ) : ℝ) + c_v) =
              (Γ (s + (k : ℝ))).1 - ((m' : ℝ) + c_v) := by
            rw [h1]; push_cast; ring
          rw [hdiff]
          exact hExc'_int (s + (k : ℝ))
            ⟨by dsimp [s_in] at hs; linarith [hs.1], by dsimp [s_out] at hs; linarith [hs.2]⟩
      obtain ⟨r', hr'_lt_2N, hr'_turn, hs_in_eq, hs_out_eq⟩ :=
        hCoreComplete hCore₂ s_in s_out (m' - k) σ' hExc'_02
      have hp2_N1_gt1 : 1 < pts₂ (N₀ + 1) := by
        have hnle : ¬ (N₀ + 1 ≤ N₀) := by omega
        have hp0_pos : 0 < pts₀ 1 := by
          rw [← hCore₀.1]; exact hCore₀.2.2.1 0 (Nat.zero_le N₀)
        dsimp [pts₂, pts_sh]; rw [if_neg hnle, Nat.add_sub_cancel_left]
        linarith
      have hr'_lt_N₀ : r' < N₀ := by
        by_contra hge
        push_neg at hge
        have hle := hStepLe hCore₂.2.2.1 (N₀ + 1) (r' + 1) (by omega) (by omega)
        linarith [hs_in_lt1, hs_in_eq]
      have hy_in : (Γ s_in).2 = (Γ t'_in).2 := by
        have h := hShift_val s_in
        have hk_eq : s_in + (k : ℝ) = t'_in := by dsimp [s_in]; ring
        rw [hk_eq] at h; simpa using congrArg Prod.snd h
      have hy_out : (Γ s_out).2 = (Γ t'_out).2 := by
        have h := hShift_val s_out
        have hk_eq : s_out + (k : ℝ) = t'_out := by dsimp [s_out]; ring
        rw [hk_eq] at h; simpa using congrArg Prod.snd h
      have hle_min := hMin r' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr'_lt_N₀, hr'_turn⟩)
      rw [← hs_in_eq, ← hs_out_eq, hy_in, hy_out] at hle_min
      exact hle_min

  exact ⟨hClause1, hClause2, hClause3, hClause4, hClause5, hClause6, hClause7, hClause8, hClause9, hClause10⟩


theorem excursion_polygon_winding_and_subexcursion_trap : WindingEngineSpec → MeistersParabolaProp →
    ∀ (t_in t_out x_hi : ℝ) (γ : ℝ → ℝ × ℝ) (ts_A : List ℝ),
      t_in < t_out →
      x_hi ≤ 1 →
      wt3IsValidPABreaks t_in t_out γ ts_A →
      Set.InjOn γ (Set.Icc t_in t_out) →
      (γ t_in).1 = 0 →
      (γ t_out).1 = 0 →
      (γ t_in).2 ≠ (γ t_out).2 →
      (∀ t ∈ Set.Ioo t_in t_out, 0 < (γ t).1 ∧ (γ t).1 < x_hi) →
      let A : List (ℝ × ℝ) := ts_A.map γ
      3 ≤ A.length ∧
      IsSimplePoly2D A ∧
      (∀ h0 : 0 < A.length, ∀ hL : A.length - 1 < A.length,
        A[0]'h0 = γ t_in ∧ A[A.length - 1]'hL = γ t_out) ∧
      (⋃ i : Fin (A.length - 1),
        segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) = γ '' Set.Icc t_in t_out ∧
      IsCompact (jordanDisk2D A) ∧
      IsPreconnected (jordanDisk2D A) ∧
      jordanDisk2D A ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < x_hi} ∧
      jordanDisk2D A ∩ {p : ℝ × ℝ | p.1 = 0} = segment ℝ (γ t_in) (γ t_out) ∧
      (∀ y_lo y_hi : ℝ,
        (∀ t ∈ Set.Icc t_in t_out, (γ t).2 ∈ Set.Ioo y_lo y_hi) →
        jordanDisk2D A ⊆ Set.univ ×ˢ Set.Ioo y_lo y_hi) ∧
      (∀ (s_lo s_hi : ℝ) (σ : ℝ → ℝ × ℝ) (ts_σ : List ℝ),
        s_lo < s_hi →
        wt3IsValidPABreaks s_lo s_hi σ ts_σ →
        (∀ s ∈ ts_σ, (σ s).1 ≠ 0) →
        Disjoint (σ '' Set.Icc s_lo s_hi) (γ '' Set.Icc t_in t_out) →
        σ s_lo ∉ jordanDisk2D A →
        σ s_hi ∉ jordanDisk2D A →
        (∃ s₀ ∈ Set.Icc s_lo s_hi, σ s₀ ∈ jordanDisk2D A) →
        ∃ s₁ s₂ : ℝ,
          s_lo < s₁ ∧ s₁ < s₂ ∧ s₂ < s_hi ∧
          (σ s₁).1 = 0 ∧ (σ s₂).1 = 0 ∧
          (∀ s ∈ Set.Ioo s₁ s₂, 0 < (σ s).1 ∧ (σ s).1 < x_hi) ∧
          |(σ s₂).2 - (σ s₁).2| < |(γ t_out).2 - (γ t_in).2|) ∧
      (|(γ t_out).2 - (γ t_in).2| < 1 →
        (∀ n : ℤ, n ≠ 0 →
          Disjoint ((fun p : ℝ × ℝ => (p.1, p.2 + (n : ℝ))) '' (γ '' Set.Icc t_in t_out))
            (jordanDisk2D A)) →
        ∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
          Disjoint (jordanDisk2D A)
            ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanDisk2D A)) :=
by
  classical
  intro hWind hMeisters t_in t_out x_hi γ ts_A htin_out hx_hi hBr_A hInj_γ hγ_in1 hγ_out1 hy_ne hExc A

  
  
  
  have hPA_gen : ∀ (a b : ℝ) (f : ℝ → ℝ × ℝ) (ts : List ℝ),
      a < b → wt3IsValidPABreaks a b f ts →
      (∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i]'hi < ts[j]'hj) ∧
      (∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i ≤ j → ts[i]'hi ≤ ts[j]'hj) ∧
      (∀ h0 : 0 < ts.length, ts[0]'h0 = a) ∧
      (∀ hL : ts.length - 1 < ts.length, ts[ts.length - 1]'hL = b) ∧
      (∀ (i : ℕ) (hi : i < ts.length), ts[i]'hi ∈ Set.Icc a b) ∧
      (∀ (i : ℕ) (hi : i + 1 < ts.length),
        let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
        let t₁ := ts[i + 1]'hi
        segment ℝ (f t₀) (f t₁) = f '' Set.Icc t₀ t₁ ∧
        (∀ v₀ ∈ Set.Icc t₀ t₁, ∀ v₁ ∈ Set.Icc t₀ t₁, ∀ β ∈ Set.Icc (0 : ℝ) 1,
          f ((1 - β) * v₀ + β * v₁) = (1 - β) • f v₀ + β • f v₁)) ∧
      (⋃ i : Fin (ts.length - 1),
        Set.Icc (ts[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (ts[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) = Set.Icc a b ∧
      ContinuousOn f (Set.Icc a b) := by
    intro a b f ts _ ⟨hlen, hpw, hhead, hlast, haff⟩
    have hlt_idx : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
        i < j → ts[i]'hi < ts[j]'hj :=
      fun i j hi hj hij => List.pairwise_iff_getElem.mp hpw i j hi hj hij
    have hle_idx : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
        i ≤ j → ts[i]'hi ≤ ts[j]'hj := by
      intro i j hi hj hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact le_of_lt (hlt_idx i j hi hj hlt)
      · exact le_rfl
    have h0_eq : ∀ h0 : 0 < ts.length, ts[0]'h0 = a := by
      intro h0
      have hne : ts ≠ [] := List.ne_nil_of_length_pos h0
      rw [List.head?_eq_some_head hne, Option.some.injEq] at hhead
      rw [← List.head_eq_getElem hne]
      exact hhead
    have hL_eq : ∀ hL : ts.length - 1 < ts.length, ts[ts.length - 1]'hL = b := by
      intro hL
      have hne : ts ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
      rw [← List.getLast_eq_getElem hne]
      exact hlast
    have hmem_Icc : ∀ (i : ℕ) (hi : i < ts.length), ts[i]'hi ∈ Set.Icc a b := by
      intro i hi
      have h0 : 0 < ts.length := by omega
      have hL : ts.length - 1 < ts.length := by omega
      refine ⟨?_, ?_⟩
      · rw [← h0_eq h0]
        exact hle_idx 0 i h0 hi (Nat.zero_le i)
      · rw [← hL_eq hL]
        exact hle_idx i (ts.length - 1) hi hL (by omega)
    have hseg_and_sub : ∀ (i : ℕ) (hi : i + 1 < ts.length),
        let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
        let t₁ := ts[i + 1]'hi
        ContinuousOn f (Set.Icc t₀ t₁) ∧
        segment ℝ (f t₀) (f t₁) = f '' Set.Icc t₀ t₁ ∧
        (∀ v₀ ∈ Set.Icc t₀ t₁, ∀ v₁ ∈ Set.Icc t₀ t₁, ∀ β ∈ Set.Icc (0 : ℝ) 1,
          f ((1 - β) * v₀ + β * v₁) = (1 - β) • f v₀ + β • f v₁) := by
      intro i hi
      let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
      let t₁ := ts[i + 1]'hi
      have ht01 : t₀ < t₁ := hlt_idx i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
      have hden : 0 < t₁ - t₀ := sub_pos.mpr ht01
      have hden_ne : t₁ - t₀ ≠ 0 := ne_of_gt hden
      have hform : ∀ t ∈ Set.Icc t₀ t₁,
          f t = ((t₁ - t) / (t₁ - t₀)) • f t₀ + ((t - t₀) / (t₁ - t₀)) • f t₁ := by
        intro t ht
        let α : ℝ := (t - t₀) / (t₁ - t₀)
        have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [ht.1]) (le_of_lt hden),
           (div_le_one hden).mpr (by linarith [ht.2])⟩
        have ht_eq : (1 - α) * t₀ + α * t₁ = t := by
          dsimp [α]; field_simp [hden_ne]; ring
        have h1α : 1 - α = (t₁ - t) / (t₁ - t₀) := by
          dsimp [α]; field_simp [hden_ne]; ring
        have hval := haff i hi α hα
        rw [ht_eq, h1α] at hval
        exact hval
      have hCont_lin : Continuous
          (fun t : ℝ => ((t₁ - t) / (t₁ - t₀)) • f t₀ + ((t - t₀) / (t₁ - t₀)) • f t₁) :=
        (((continuous_const.sub continuous_id).div_const _).smul continuous_const).add
          (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
      have hCont_i : ContinuousOn f (Set.Icc t₀ t₁) :=
        hCont_lin.continuousOn.congr (fun t ht => hform t ht)
      have hSeg_i : segment ℝ (f t₀) (f t₁) = f '' Set.Icc t₀ t₁ := by
        rw [segment_eq_image]
        ext p
        constructor
        · rintro ⟨α, hα, rfl⟩
          refine ⟨(1 - α) * t₀ + α * t₁,
            ⟨by nlinarith [hα.1, hα.2], by nlinarith [hα.1, hα.2]⟩, ?_⟩
          exact haff i hi α hα
        · rintro ⟨t, ht, rfl⟩
          let α : ℝ := (t - t₀) / (t₁ - t₀)
          have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith [ht.1]) (le_of_lt hden),
             (div_le_one hden).mpr (by linarith [ht.2])⟩
          have ht_eq : (1 - α) * t₀ + α * t₁ = t := by
            dsimp [α]; field_simp [hden_ne]; ring
          refine ⟨α, hα, ?_⟩
          change (1 - α) • f (ts[i]'(Nat.lt_of_succ_lt hi)) + α • f (ts[i + 1]'hi) = f t
          rw [← ht_eq]
          exact (haff i hi α hα).symm
      have hSub_i : ∀ v₀ ∈ Set.Icc t₀ t₁, ∀ v₁ ∈ Set.Icc t₀ t₁, ∀ β ∈ Set.Icc (0 : ℝ) 1,
          f ((1 - β) * v₀ + β * v₁) = (1 - β) • f v₀ + β • f v₁ := by
        intro v₀ hv₀ v₁ hv₁ β hβ
        have hvm : (1 - β) * v₀ + β * v₁ ∈ Set.Icc t₀ t₁ :=
          ⟨by nlinarith [hv₀.1, hv₁.1, hβ.1, hβ.2], by nlinarith [hv₀.2, hv₁.2, hβ.1, hβ.2]⟩
        rw [hform _ hvm, hform v₀ hv₀, hform v₁ hv₁]
        ext <;> dsimp <;> field_simp [hden_ne] <;> ring
      exact ⟨hCont_i, hSeg_i, hSub_i⟩
    have hPrefix : ∀ (k : ℕ) (hk : k < ts.length),
        ContinuousOn f (Set.Icc a (ts[k]'hk)) ∧
        (1 ≤ k → ∀ t ∈ Set.Icc a (ts[k]'hk),
          ∃ (j : ℕ) (hj : j < k),
            t ∈ Set.Icc (ts[j]'(Nat.lt_trans hj hk)) (ts[j + 1]'(by omega))) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨?_, fun h1 => by omega⟩
        rw [h0_eq hk, Set.Icc_self]
        exact continuousOn_singleton f a
      | succ m ih =>
        intro hk
        have hm : m < ts.length := Nat.lt_of_succ_lt hk
        obtain ⟨hCont_m, hCov_m⟩ := ih hm
        have ha_le_tm : a ≤ ts[m]'hm := (hmem_Icc m hm).1
        have htm_le_succ : ts[m]'hm ≤ ts[m + 1]'hk := hle_idx m (m + 1) hm hk (Nat.le_succ m)
        have hIcc_split : Set.Icc a (ts[m + 1]'hk) =
            Set.Icc a (ts[m]'hm) ∪ Set.Icc (ts[m]'hm) (ts[m + 1]'hk) := by
          ext t
          simp only [Set.mem_Icc, Set.mem_union]
          constructor
          · rintro ⟨ht1, ht2⟩
            rcases le_total t (ts[m]'hm) with hle | hge
            · exact Or.inl ⟨ht1, hle⟩
            · exact Or.inr ⟨hge, ht2⟩
          · rintro (⟨ht1, ht2⟩ | ⟨ht1, ht2⟩)
            · exact ⟨ht1, le_trans ht2 htm_le_succ⟩
            · exact ⟨le_trans ha_le_tm ht1, ht2⟩
        refine ⟨?_, ?_⟩
        · rw [hIcc_split]
          exact ContinuousOn.union_of_isClosed hCont_m (hseg_and_sub m hk).1 isClosed_Icc isClosed_Icc
        · intro _ t ht
          rw [hIcc_split] at ht
          rcases ht with ht_left | ht_right
          · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
            · rw [h0_eq hm] at ht_left
              refine ⟨0, Nat.zero_lt_one, ⟨by linarith [ht_left.1, h0_eq hm], ?_⟩⟩
              linarith [ht_left.2, h0_eq hm, htm_le_succ]
            · obtain ⟨j, hj, htj⟩ := hCov_m hm_pos t ht_left
              exact ⟨j, Nat.lt_succ_of_lt hj, htj⟩
          · exact ⟨m, Nat.lt_succ_self m, ht_right⟩
    have hL : ts.length - 1 < ts.length := by omega
    obtain ⟨hCont_end, hCov_end⟩ := hPrefix (ts.length - 1) hL
    rw [hL_eq hL] at hCont_end hCov_end
    have hUnion : (⋃ i : Fin (ts.length - 1),
        Set.Icc (ts[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (ts[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) = Set.Icc a b := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨i, ht0, ht1⟩
        have h0_mem := hmem_Icc i.val (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))
        have h1_mem := hmem_Icc (i.val + 1) (Nat.add_lt_of_lt_sub i.isLt)
        exact ⟨le_trans h0_mem.1 ht0, le_trans ht1 h1_mem.2⟩
      · intro ht
        obtain ⟨j, hj, htj⟩ := hCov_end (by omega) t ht
        exact ⟨⟨j, hj⟩, htj⟩
    exact ⟨hlt_idx, hle_idx, h0_eq, hL_eq, hmem_Icc,
      fun i hi => ⟨(hseg_and_sub i hi).2.1, (hseg_and_sub i hi).2.2⟩,
      hUnion, hCont_end⟩

  
  
  
  obtain ⟨hlt_A, hle_A, h0_tsA, hL_tsA, hmem_tsA, hseg_tsA, hUnion_tsA, hCont_γ⟩ :=
    hPA_gen t_in t_out γ ts_A htin_out hBr_A
  have hlen_map : A.length = ts_A.length := List.length_map γ
  have hlen_A2 : 2 ≤ ts_A.length := hBr_A.1

  have hlen_tsA3 : 3 ≤ ts_A.length := by
    by_contra hlt3
    have h2 : ts_A.length = 2 := by omega
    have h01 : 0 + 1 < ts_A.length := by omega
    have h0 : 0 < ts_A.length := by omega
    have h1 : ts_A.length - 1 < ts_A.length := by omega
    have ht0 : ts_A[0]'h0 = t_in := h0_tsA h0
    have ht1 : ts_A[1]'h01 = t_out := by
      have hlast1 := hL_tsA h1
      simpa [h2] using hlast1
    have hmid_aff := hBr_A.2.2.2.2 0 h01 (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [ht0, ht1] at hmid_aff
    have hmid_x := congrArg Prod.fst hmid_aff
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hγ_in1, hγ_out1, mul_zero, add_zero] at hmid_x
    have hmid_mem : (1 - (1 / 2 : ℝ)) * t_in + (1 / 2 : ℝ) * t_out ∈ Set.Ioo t_in t_out :=
      ⟨by linarith, by linarith⟩
    linarith [(hExc _ hmid_mem).1, hmid_x]

  have hConj1 : 3 ≤ A.length := by simpa [hlen_map] using hlen_tsA3

  have hConj3 : ∀ h0 : 0 < A.length, ∀ hL : A.length - 1 < A.length,
      A[0]'h0 = γ t_in ∧ A[A.length - 1]'hL = γ t_out := by
    intro h0 hL
    have h0' : 0 < ts_A.length := by simpa [hlen_map] using h0
    have hL' : ts_A.length - 1 < ts_A.length := by simpa [hlen_map] using hL
    refine ⟨?_, ?_⟩
    · simp only [A, List.getElem_map, h0_tsA h0']
    · simp only [A, List.getElem_map, hlen_map, hL_tsA hL']

  let C_arc : Set (ℝ × ℝ) := γ '' Set.Icc t_in t_out
  let p₀ : ℝ × ℝ := γ t_in
  let p_L : ℝ × ℝ := γ t_out

  have hConj4 : (⋃ i : Fin (A.length - 1),
      segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) = C_arc := by
    have hEach : ∀ i : Fin (A.length - 1),
        segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) =
        γ '' Set.Icc (ts_A[i.val]'(by omega)) (ts_A[i.val + 1]'(by omega)) := by
      intro i
      have hi : i.val + 1 < ts_A.length := by omega
      simpa [A, List.getElem_map] using (hseg_tsA i.val hi).1
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hp⟩
      rw [hEach i] at hp
      rcases hp with ⟨t, ht, rfl⟩
      have h0m := hmem_tsA i.val (by omega)
      have h1m := hmem_tsA (i.val + 1) (by omega)
      exact ⟨t, ⟨le_trans h0m.1 ht.1, le_trans ht.2 h1m.2⟩, rfl⟩
    · intro hp
      rw [show C_arc = γ '' Set.Icc t_in t_out from rfl, ← hUnion_tsA, Set.image_iUnion] at hp
      simp only [Set.mem_iUnion] at hp
      rcases hp with ⟨j, hpj⟩
      have hjA : j.val < A.length - 1 := by simp [hlen_map]
      refine ⟨⟨j.val, hjA⟩, ?_⟩
      rw [hEach ⟨j.val, hjA⟩]
      exact hpj

  have hCloseEdge_eq : ∀ (i : Fin A.length), i.val = A.length - 1 →
      segment ℝ (A[i.val]'i.isLt)
        (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
      segment ℝ p₀ p_L := by
    intro i hi_eq
    have h0 : 0 < A.length := by omega
    have hL : A.length - 1 < A.length := by omega
    have hEnd := hConj3 h0 hL
    have hmod : (i.val + 1) % A.length = 0 := by
      rw [show i.val + 1 = A.length by omega, Nat.mod_self]
    have hv0 : A[i.val]'i.isLt = p_L := by
      have hidx : A[i.val]'i.isLt = A[A.length - 1]'hL := by congr 1
      exact hidx.trans hEnd.2
    have hv1 : A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = p₀ := by
      have hidx : A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          A[0]'h0 := by congr 1
      exact hidx.trans hEnd.1
    rw [hv0, hv1, segment_symm]

  have hPoly_eq : polyEdgeSet2D A = C_arc ∪ segment ℝ p₀ p_L := by
    unfold polyEdgeSet2D
    rw [← hConj4]
    ext p
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hp⟩
      by_cases hi : i.val < A.length - 1
      · left
        refine ⟨⟨i.val, hi⟩, ?_⟩
        have hmod : (i.val + 1) % A.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hmod] using hp
      · right
        have hi_eq : i.val = A.length - 1 := by omega
        rwa [hCloseEdge_eq i hi_eq] at hp
    · rintro (⟨i, hp⟩ | hp)
      · have hiA : i.val < A.length := by omega
        have hmod : (i.val + 1) % A.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨⟨i.val, hiA⟩, ?_⟩
        simpa [hmod] using hp
      · have hL : A.length - 1 < A.length := by omega
        refine ⟨⟨A.length - 1, hL⟩, ?_⟩
        rwa [hCloseEdge_eq ⟨A.length - 1, hL⟩ rfl]

  have hγ_x0_iff : ∀ t ∈ Set.Icc t_in t_out, (γ t).1 = 0 ↔ t = t_in ∨ t = t_out := by
    intro t ht
    constructor
    · intro hx0
      by_cases h1 : t = t_in
      · exact Or.inl h1
      · by_cases h2 : t = t_out
        · exact Or.inr h2
        · exfalso
          have ht_ioo : t ∈ Set.Ioo t_in t_out :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
          linarith [(hExc t ht_ioo).1, hx0]
    · rintro (rfl | rfl)
      · exact hγ_in1
      · exact hγ_out1

  have hWall_fst0 : ∀ p ∈ segment ℝ p₀ p_L, p.1 = 0 := by
    intro p hp
    rw [segment_eq_image] at hp
    rcases hp with ⟨θ, _, rfl⟩
    simp [p₀, p_L, hγ_in1, hγ_out1]

  have hArcSeg_eq : ∀ (i : ℕ) (hi : i + 1 < A.length),
      segment ℝ (A[i]'(Nat.lt_of_succ_lt hi)) (A[i + 1]'hi) =
        γ '' Set.Icc (ts_A[i]'(by omega)) (ts_A[i + 1]'(by omega)) := by
    intro i hi
    have hi' : i + 1 < ts_A.length := by simpa [hlen_map] using hi
    simpa [A, List.getElem_map] using (hseg_tsA i hi').1

  have hConj2 : IsSimplePoly2D A := by
    refine ⟨hConj1, ?_, ?_, ?_⟩
    · 
      intro i hEq
      have hi_ts : i.val < ts_A.length := by simpa [hlen_map] using i.isLt
      have hnext_ts : (i.val + 1) % ts_A.length < ts_A.length :=
        Nat.mod_lt _ (by omega)
      simp only [A, List.getElem_map, List.length_map] at hEq
      have ht_eq : ts_A[i.val]'hi_ts = ts_A[(i.val + 1) % ts_A.length]'hnext_ts :=
        hInj_γ (hmem_tsA i.val hi_ts) (hmem_tsA ((i.val + 1) % ts_A.length) hnext_ts) hEq
      have hidx_eq : i.val = (i.val + 1) % ts_A.length := by
        rcases lt_trichotomy i.val ((i.val + 1) % ts_A.length) with hlt | heq | hgt
        · linarith [hlt_A _ _ hi_ts hnext_ts hlt, ht_eq]
        · exact heq
        · linarith [hlt_A _ _ hnext_ts hi_ts hgt, ht_eq]
      by_cases hi1 : i.val + 1 < ts_A.length
      · rw [Nat.mod_eq_of_lt hi1] at hidx_eq; omega
      · rw [show i.val + 1 = ts_A.length by omega, Nat.mod_self] at hidx_eq; omega
    · 
      intro i p ⟨hp1, hp2⟩
      rw [Set.mem_singleton_iff]
      by_cases hA2 : i.val + 2 < A.length
      · have hm1 : (i.val + 1) % A.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (i.val + 2) % A.length = i.val + 2 := Nat.mod_eq_of_lt hA2
        have hp1' : p ∈ segment ℝ (A[i.val]'(by omega)) (A[i.val + 1]'(by omega)) := by
          simpa [hm1] using hp1
        have hp2' : p ∈ segment ℝ (A[i.val + 1]'(by omega)) (A[i.val + 2]'hA2) := by
          simpa [hm1, hm2] using hp2
        rw [hArcSeg_eq i.val (by omega)] at hp1'
        rw [hArcSeg_eq (i.val + 1) hA2] at hp2'
        rcases hp1' with ⟨s, hs, rfl⟩
        rcases hp2' with ⟨t, ht, hEq⟩
        have hs_in : s ∈ Set.Icc t_in t_out :=
          ⟨le_trans (hmem_tsA i.val (by omega)).1 hs.1,
           le_trans hs.2 (hmem_tsA (i.val + 1) (by omega)).2⟩
        have ht_in : t ∈ Set.Icc t_in t_out :=
          ⟨le_trans (hmem_tsA (i.val + 1) (by omega)).1 ht.1,
           le_trans ht.2 (hmem_tsA (i.val + 2) (by omega)).2⟩
        have hst : s = t := hInj_γ hs_in ht_in hEq.symm
        have hs_eq : s = ts_A[i.val + 1]'(by omega) := le_antisymm hs.2 (hst ▸ ht.1)
        have hm1_ts : (i.val + 1) % ts_A.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp [A, List.getElem_map, List.length_map, hm1_ts, hs_eq]
      · by_cases hA1 : i.val + 1 < A.length
        · 
          have hi_eq : i.val = A.length - 2 := by omega
          have hm1 : (i.val + 1) % A.length = A.length - 1 := by
            rw [show i.val + 1 = A.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (i.val + 2) % A.length = 0 := by
            rw [show i.val + 2 = A.length by omega, Nat.mod_self]
          have hp1' : p ∈ segment ℝ (A[i.val]'(by omega)) (A[i.val + 1]'hA1) := by
            have h11 : i.val + 1 = A.length - 1 := by omega
            simpa [hm1, h11] using hp1
          rw [hArcSeg_eq i.val hA1] at hp1'
          rcases hp1' with ⟨s, hs, rfl⟩
          have h0 : 0 < A.length := by omega
          have hL : A.length - 1 < A.length := by omega
          have hEnd := hConj3 h0 hL
          have hp2' : γ s ∈ segment ℝ p₀ p_L := by
            have hp2_raw : γ s ∈ segment ℝ (A[A.length - 1]'hL) (A[0]'h0) := by
              simpa [hm1, hm2] using hp2
            rw [hEnd.1, hEnd.2, segment_symm] at hp2_raw
            exact hp2_raw
          have hs_in : s ∈ Set.Icc t_in t_out :=
            ⟨le_trans (hmem_tsA i.val (by omega)).1 hs.1,
             le_trans hs.2 (hmem_tsA (i.val + 1) (by omega)).2⟩
          have hs_or := (hγ_x0_iff s hs_in).mp (hWall_fst0 (γ s) hp2')
          have ht_gt : t_in < ts_A[i.val]'(by omega) := by
            rw [← h0_tsA (by omega)]
            exact hlt_A 0 i.val (by omega) (by omega) (by omega)
          have hs_out : s = t_out := hs_or.resolve_left (by linarith [hs.1, ht_gt])
          simp only [hm1, hEnd.2, hs_out]
        · 
          have hi_eq : i.val = A.length - 1 := by omega
          have hm1 : (i.val + 1) % A.length = 0 := by
            rw [show i.val + 1 = A.length by omega, Nat.mod_self]
          have hm2 : (i.val + 2) % A.length = 1 := by
            rw [show i.val + 2 = 1 + A.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have h0 : 0 < A.length := by omega
          have h1 : 0 + 1 < A.length := by omega
          have hL : A.length - 1 < A.length := by omega
          have hEnd := hConj3 h0 hL
          have hp1' : p ∈ segment ℝ p₀ p_L := by
            rwa [hCloseEdge_eq i hi_eq] at hp1
          have hp2' : p ∈ segment ℝ (A[0]'h0) (A[1]'h1) := by simpa [hm1, hm2] using hp2
          rw [hArcSeg_eq 0 h1] at hp2'
          rcases hp2' with ⟨t, ht, rfl⟩
          have ht_in : t ∈ Set.Icc t_in t_out :=
            ⟨le_trans (hmem_tsA 0 (by omega)).1 ht.1,
             le_trans ht.2 (hmem_tsA 1 (by omega)).2⟩
          have ht_or := (hγ_x0_iff t ht_in).mp (hWall_fst0 (γ t) hp1')
          have ht_lt : ts_A[1]'(by omega) < t_out := by
            rw [← hL_tsA (by omega)]
            exact hlt_A 1 (ts_A.length - 1) (by omega) (by omega) (by omega)
          have ht_eq : t = t_in := ht_or.resolve_right (by linarith [ht.2, ht_lt])
          simp only [hm1, hEnd.1, ht_eq]
    · 
      intro i j hij hi1_ne hj1_ne
      rw [Set.disjoint_left]
      intro p hpi hpj
      by_cases hi_arc : i.val + 1 < A.length
      · have hmi : (i.val + 1) % A.length = i.val + 1 := Nat.mod_eq_of_lt hi_arc
        have hpi' : p ∈ segment ℝ (A[i.val]'i.isLt) (A[i.val + 1]'hi_arc) := by
          simpa [hmi] using hpi
        rw [hArcSeg_eq i.val hi_arc] at hpi'
        rcases hpi' with ⟨s, hs, rfl⟩
        have hs_in : s ∈ Set.Icc t_in t_out :=
          ⟨le_trans (hmem_tsA i.val (by omega)).1 hs.1,
           le_trans hs.2 (hmem_tsA (i.val + 1) (by omega)).2⟩
        by_cases hj_arc : j.val + 1 < A.length
        · have hmj : (j.val + 1) % A.length = j.val + 1 := Nat.mod_eq_of_lt hj_arc
          have hpj' : γ s ∈ segment ℝ (A[j.val]'j.isLt) (A[j.val + 1]'hj_arc) := by
            simpa [hmj] using hpj
          rw [hArcSeg_eq j.val hj_arc] at hpj'
          rcases hpj' with ⟨t, ht, hEq⟩
          have ht_in : t ∈ Set.Icc t_in t_out :=
            ⟨le_trans (hmem_tsA j.val (by omega)).1 ht.1,
             le_trans ht.2 (hmem_tsA (j.val + 1) (by omega)).2⟩
          have hst : s = t := hInj_γ hs_in ht_in hEq.symm
          rw [hmi] at hi1_ne
          rw [hmj] at hj1_ne
          have hsep : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega
          rcases hsep with h1 | h2
          · linarith [hlt_A (i.val + 1) j.val (by omega) (by omega) h1, hs.2, ht.1, hst]
          · linarith [hlt_A (j.val + 1) i.val (by omega) (by omega) h2, ht.2, hs.1, hst]
        · have hj_eq : j.val = A.length - 1 := by omega
          have hmj : (j.val + 1) % A.length = 0 := by
            rw [show j.val + 1 = A.length by omega, Nat.mod_self]
          rw [hmj] at hj1_ne
          rw [hmi, hj_eq] at hi1_ne
          have hpj' : γ s ∈ segment ℝ p₀ p_L := by
            rwa [hCloseEdge_eq j hj_eq] at hpj
          have hs0 : (γ s).1 = 0 := hWall_fst0 (γ s) hpj'
          have hlo : t_in < ts_A[i.val]'(by omega) := by
            rw [← h0_tsA (by omega)]
            exact hlt_A 0 i.val (by omega) (by omega) (by omega)
          have hhi : ts_A[i.val + 1]'(by omega) < t_out := by
            rw [← hL_tsA (by omega)]
            exact hlt_A (i.val + 1) (ts_A.length - 1) (by omega) (by omega) (by omega)
          have hs_ioo : s ∈ Set.Ioo t_in t_out :=
            ⟨lt_of_lt_of_le hlo hs.1, lt_of_le_of_lt hs.2 hhi⟩
          linarith [(hExc s hs_ioo).1, hs0]
      · have hi_eq : i.val = A.length - 1 := by omega
        by_cases hj_arc : j.val + 1 < A.length
        · have hmi : (i.val + 1) % A.length = 0 := by
            rw [show i.val + 1 = A.length by omega, Nat.mod_self]
          have hmj : (j.val + 1) % A.length = j.val + 1 := Nat.mod_eq_of_lt hj_arc
          rw [hmi] at hi1_ne
          rw [hmj, hi_eq] at hj1_ne
          have hpj' : p ∈ segment ℝ (A[j.val]'j.isLt) (A[j.val + 1]'hj_arc) := by
            simpa [hmj] using hpj
          rw [hArcSeg_eq j.val hj_arc] at hpj'
          rcases hpj' with ⟨t, ht, rfl⟩
          have hpi' : γ t ∈ segment ℝ p₀ p_L := by
            rwa [hCloseEdge_eq i hi_eq] at hpi
          have ht0 : (γ t).1 = 0 := hWall_fst0 (γ t) hpi'
          have hlo : t_in < ts_A[j.val]'(by omega) := by
            rw [← h0_tsA (by omega)]
            exact hlt_A 0 j.val (by omega) (by omega) (by omega)
          have hhi : ts_A[j.val + 1]'(by omega) < t_out := by
            rw [← hL_tsA (by omega)]
            exact hlt_A (j.val + 1) (ts_A.length - 1) (by omega) (by omega) (by omega)
          have ht_ioo : t ∈ Set.Ioo t_in t_out :=
            ⟨lt_of_lt_of_le hlo ht.1, lt_of_le_of_lt ht.2 hhi⟩
          linarith [(hExc t ht_ioo).1, ht0]
        · omega

  
  
  
  have hPosDisk : ∀ (P : List (ℝ × ℝ))
      (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
      PolyTriangulationData P 1 tris →
      ParabolaHomeoData P tris uTris Φ →
      IsCompact (jordanDisk2D P) ∧ IsPreconnected (jordanDisk2D P) := by
    intro P tris uTris Φ hTri hParab
    obtain ⟨_, _, _, hEdgeSub, hOffEdge, _⟩ := hTri
    obtain ⟨hlen_u, hUnion_u, _, _, hBij, _, hAff_u, _⟩ := hParab
    let D_P : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    have hDiskEq : jordanDisk2D P = D_P := by
      ext x
      constructor
      · rintro (hx_edge | ⟨hx_not, hw_ne⟩)
        · exact hEdgeSub hx_edge
        · obtain ⟨hiff, hor⟩ := hOffEdge x hx_not
          exact hiff.mpr (hor.resolve_left hw_ne)
      · intro hxD
        by_cases hx_edge : x ∈ polyEdgeSet2D P
        · exact Or.inl hx_edge
        · right
          refine ⟨hx_edge, ?_⟩
          rw [(hOffEdge x hx_edge).1.mp hxD]
          decide
    have hCompTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsCompact (triHull2D t) := by
      intro t
      unfold triHull2D
      let a := t.1
      let b := t.2.1
      let c := t.2.2
      let K_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      let φ : ℝ × ℝ → ℝ × ℝ := fun w => (1 - w.1) • a + w.1 • ((1 - w.2) • b + w.2 • c)
      have hCont_φ : Continuous φ :=
        ((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul
            (((continuous_const.sub continuous_snd).smul continuous_const).add
              (continuous_snd.smul continuous_const)))
      have hComp_img : IsCompact (φ '' K_sq) := (isCompact_Icc.prod isCompact_Icc).image hCont_φ
      let S_bary : Set (ℝ × ℝ) :=
        {p | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          p = w₀ • a + w₁ • b + w₂ • c}
      have hImg_eq_bary : φ '' K_sq = S_bary := by
        ext p
        constructor
        · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
          refine ⟨1 - w.1, w.1 * (1 - w.2), w.1 * w.2,
            by linarith [hw1.2], mul_nonneg hw1.1 (by linarith [hw2.2]),
            mul_nonneg hw1.1 hw2.1, by ring, ?_⟩
          dsimp [φ]; module
        · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          by_cases h12 : w₁ + w₂ = 0
          · have hw1_0 : w₁ = 0 := by linarith
            have hw2_0 : w₂ = 0 := by linarith
            have hw0_1 : w₀ = 1 := by linarith
            refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
            dsimp [φ]; rw [hw0_1, hw1_0, hw2_0]; module
          · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
            refine ⟨(w₁ + w₂, w₂ / (w₁ + w₂)),
              ⟨⟨by linarith, by linarith⟩,
               ⟨div_nonneg hw₂ (le_of_lt h12_pos), (div_le_one h12_pos).mpr (by linarith)⟩⟩, ?_⟩
            dsimp [φ]
            have hw0_eq : 1 - (w₁ + w₂) = w₀ := by linarith
            have hw2_mul : (w₁ + w₂) * (w₂ / (w₁ + w₂)) = w₂ := mul_div_cancel₀ w₂ h12
            have hw1_mul : (w₁ + w₂) * (1 - w₂ / (w₁ + w₂)) = w₁ := by
              calc (w₁ + w₂) * (1 - w₂ / (w₁ + w₂))
                  = (w₁ + w₂) - (w₁ + w₂) * (w₂ / (w₁ + w₂)) := by ring
                _ = (w₁ + w₂) - w₂ := by rw [hw2_mul]
                _ = w₁ := by ring
            rw [hw0_eq, smul_add, smul_smul, smul_smul, hw1_mul, hw2_mul, ← add_assoc]
      have hConv_bary : Convex ℝ S_bary := by
        rintro p ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
               q ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hsum', rfl⟩ α β hα hβ hαβ
        refine ⟨α * w₀ + β * v₀, α * w₁ + β * v₁, α * w₂ + β * v₂,
          by nlinarith, by nlinarith, by nlinarith,
          by calc (α * w₀ + β * v₀) + (α * w₁ + β * v₁) + (α * w₂ + β * v₂)
               = α * (w₀ + w₁ + w₂) + β * (v₀ + v₁ + v₂) := by ring
             _ = α * 1 + β * 1 := by rw [hsum, hsum']
             _ = 1 := by linarith, ?_⟩
        module
      have hHull_eq : convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) = φ '' K_sq := by
        apply Set.Subset.antisymm
        · rw [hImg_eq_bary]
          refine convexHull_min ?_ hConv_bary
          rintro x (rfl | rfl | rfl)
          · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by module⟩
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by module⟩
          · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by module⟩
        · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
          have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
            subset_convexHull ℝ _ (by simp)
          have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
            subset_convexHull ℝ _ (by simp)
          have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
            subset_convexHull ℝ _ (by simp)
          have hbc_mem : (1 - w.2) • b + w.2 • c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
            (convex_convexHull ℝ _).segment_subset hb_mem hc_mem
              (by rw [segment_eq_image]; exact ⟨w.2, hw2, rfl⟩)
          exact (convex_convexHull ℝ _).segment_subset ha_mem hbc_mem
            (by rw [segment_eq_image]; exact ⟨w.1, hw1, rfl⟩)
      change IsCompact (convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
      rw [hHull_eq]
      exact hComp_img
    have hListUnion : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        IsCompact (⋃ t ∈ L, triHull2D t) ∧
        ((∀ u ∈ L, ContinuousOn Φ (triHull2D u)) → ContinuousOn Φ (⋃ u ∈ L, triHull2D u)) := by
      intro L
      induction L with
      | nil =>
        refine ⟨by simp, fun _ => by simp⟩
      | cons hd tl ih =>
        have hEqU : (⋃ t ∈ (hd :: tl), triHull2D t) =
            triHull2D hd ∪ (⋃ t ∈ tl, triHull2D t) := by
          ext x; simp
        rw [hEqU]
        refine ⟨(hCompTri hd).union ih.1, fun hAll => ?_⟩
        exact ContinuousOn.union_of_isClosed
          (hAll hd List.mem_cons_self)
          (ih.2 (fun u hu => hAll u (List.mem_cons_of_mem hd hu)))
          (hCompTri hd).isClosed ih.1.isClosed
    have hCont_u : ∀ u ∈ uTris, ContinuousOn Φ (triHull2D u) := by
      intro u hu
      rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
      have hk_t : k < tris.length := hlen_u ▸ hk
      obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hEq_k⟩ := hAff_u ⟨k, hk_t⟩ hk
      have hCont_aff : Continuous (fun p : ℝ × ℝ =>
          (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)) :=
        (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
          continuous_const).prodMk
        (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
          continuous_const)
      exact hCont_aff.continuousOn.congr (fun p hp => hEq_k p hp)
    have hCont_conv : ContinuousOn Φ (convexHull ℝ {p | p ∈ parabolaPoly P.length}) := by
      rw [← hUnion_u]
      exact (hListUnion uTris).2 hCont_u
    have hPreconn_conv : IsPreconnected (convexHull ℝ {p | p ∈ parabolaPoly P.length}) :=
      (convex_convexHull ℝ {p | p ∈ parabolaPoly P.length}).isPreconnected
    rw [hDiskEq]
    refine ⟨(hListUnion tris).1, ?_⟩
    dsimp only [D_P]
    rw [← hBij.image_eq]
    exact hPreconn_conv.image Φ hCont_conv

  have hConj56 : IsCompact (jordanDisk2D A) ∧ IsPreconnected (jordanDisk2D A) := by
    obtain ⟨ε_A, tris_A, hTri_A, hParab_imp⟩ := hMeisters A hConj2
    rcases hTri_A.1 with rfl | hε_neg
    · obtain ⟨uTris_A, Φ_A, hParab_A⟩ := hParab_imp rfl
      exact hPosDisk A tris_A uTris_A Φ_A hTri_A hParab_A
    · 
      let M := A.length
      let A_rev := A.reverse
      have hM3 : 3 ≤ M := hConj1
      have hlen_rev : A_rev.length = M := List.length_reverse
      let τ_nat : ℕ → ℕ := fun k => if k + 1 < M then M - 2 - k else M - 1
      have hτ_lt : ∀ k < M, τ_nat k < M := by
        intro k hk; dsimp [τ_nat]; split_ifs <;> omega
      have hτ_inv : ∀ k < M, τ_nat (τ_nat k) = k := by
        intro k hk; dsimp [τ_nat]; split_ifs <;> omega
      have hτ_succ : ∀ k < M, (τ_nat k + 1) % M = M - 1 - k := by
        intro k hk
        dsimp [τ_nat]
        split_ifs with hk1
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show M - 1 + 1 = M by omega, Nat.mod_self]; omega
      have hτ_rev_succ : ∀ k < M, M - 1 - ((k + 1) % M) = τ_nat k := by
        intro k hk
        dsimp [τ_nat]
        split_ifs with hk1
        · rw [Nat.mod_eq_of_lt hk1]; omega
        · rw [show k + 1 = M by omega, Nat.mod_self]; omega
      have hArev_v0 : ∀ (k : ℕ) (hk : k < A_rev.length),
          A_rev[k]'hk =
            A[(τ_nat k + 1) % M]'(Nat.mod_lt _ (by omega)) := by
        intro k hk
        have hkM : k < M := hlen_rev ▸ hk
        rw [List.getElem_reverse]
        congr 1
        exact (hτ_succ k hkM).symm
      have hArev_v1 : ∀ (k : ℕ) (hk : k < A_rev.length),
          A_rev[(k + 1) % A_rev.length]'(Nat.mod_lt _ (by omega)) =
            A[τ_nat k]'(hτ_lt k (hlen_rev ▸ hk)) := by
        intro k hk
        have hkM : k < M := hlen_rev ▸ hk
        rw [List.getElem_reverse]
        congr 1
        simpa [hlen_rev] using hτ_rev_succ k hkM
      let τ_eqv : Fin A_rev.length ≃ Fin M := {
        toFun := fun k => ⟨τ_nat k.val, hτ_lt k.val (hlen_rev ▸ k.isLt)⟩
        invFun := fun i => ⟨τ_nat i.val, hlen_rev.symm ▸ hτ_lt i.val i.isLt⟩
        left_inv := fun k => Fin.ext (hτ_inv k.val (hlen_rev ▸ k.isLt))
        right_inv := fun i => Fin.ext (hτ_inv i.val i.isLt)
      }
      have hEdge_rev : polyEdgeSet2D A_rev = polyEdgeSet2D A := by
        unfold polyEdgeSet2D
        have hSegEq : ∀ k : Fin A_rev.length,
            segment ℝ (A_rev[k.val]'k.isLt)
              (A_rev[(k.val + 1) % A_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
            segment ℝ (A[(τ_eqv k).val]'(τ_eqv k).isLt)
              (A[((τ_eqv k).val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (τ_eqv k).isLt))) := by
          intro k
          rw [hArev_v0 k.val k.isLt, hArev_v1 k.val k.isLt, segment_symm]
          rfl
        simp_rw [hSegEq]
        exact τ_eqv.surjective.iUnion_comp
          (fun i : Fin M => segment ℝ (A[i.val]'i.isLt)
            (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
      have hwRay_rev : ∀ x : ℝ × ℝ, wRay A_rev x = -wRay A x := by
        intro x
        unfold wRay
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        have hTerm : ∀ k : Fin A_rev.length,
            edgeCrossInt (A_rev[k.val]'k.isLt)
              (A_rev[(k.val + 1) % A_rev.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x =
            -edgeCrossInt (A[(τ_eqv k).val]'(τ_eqv k).isLt)
              (A[((τ_eqv k).val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (τ_eqv k).isLt))) x := by
          intro k
          rw [hArev_v0 k.val k.isLt, hArev_v1 k.val k.isLt, hWind.1]
          rfl
        simp_rw [hTerm, Finset.sum_neg_distrib]
        congr 1
        exact τ_eqv.sum_comp
          (fun i : Fin M => edgeCrossInt (A[i.val]'i.isLt)
            (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x)
      have hDisk_rev : jordanDisk2D A_rev = jordanDisk2D A := by
        unfold jordanDisk2D jordanInt2D
        rw [hEdge_rev]
        ext x
        simp [hwRay_rev x]
      have hSimple_rev : IsSimplePoly2D A_rev := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro k hEq
          rw [hArev_v0 k.val k.isLt, hArev_v1 k.val k.isLt] at hEq
          exact (hConj2.2.1 (τ_eqv k)) hEq.symm
        · intro k p hp
          have hkM : k.val < M := hlen_rev ▸ k.isLt
          let k1 := (k.val + 1) % M
          have hk1 : k1 < M := Nat.mod_lt _ (by omega)
          let i' := τ_nat k1
          have hi' : i' < M := hτ_lt k1 hk1
          have hmod2 : (k.val + 2) % M = (k1 + 1) % M := by
            dsimp [k1]
            by_cases hk_lt : k.val + 1 < M
            · rw [Nat.mod_eq_of_lt hk_lt]
            · rw [show k.val + 1 = M by omega, Nat.mod_self, zero_add,
                show k.val + 2 = 1 + M by omega, Nat.add_mod_right]
          have hv2 : A_rev[(k.val + 2) % A_rev.length]'(Nat.mod_lt _ (by omega)) = A[i']'hi' := by
            rw [List.getElem_reverse]
            congr 1
            simpa [hlen_rev, hmod2, i'] using hτ_rev_succ k1 hk1
          have hv1 : A_rev[(k.val + 1) % A_rev.length]'(Nat.mod_lt _ (by omega)) =
              A[(i' + 1) % M]'(Nat.mod_lt _ (by omega)) := by
            rw [List.getElem_reverse]
            congr 1
            simpa [hlen_rev, k1, i'] using (hτ_succ k1 hk1).symm
          have hv0 : A_rev[k.val]'k.isLt = A[(i' + 2) % M]'(Nat.mod_lt _ (by omega)) := by
            rw [List.getElem_reverse]
            congr 1
            have hidx : (i' + 2) % M = M - 1 - k.val := by
              by_cases h2 : k.val + 2 < M
              · have hk1_eq : k1 = k.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hi'_eq : i' = M - 2 - (k.val + 1) := by
                  dsimp only [i', τ_nat]; split_ifs <;> omega
                rw [hi'_eq, Nat.mod_eq_of_lt (by omega)]; omega
              · by_cases h1 : k.val + 1 < M
                · have hk_eq : k.val = M - 2 := by omega
                  have hk1_eq : k1 = M - 1 := by
                    dsimp [k1]; rw [show k.val + 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                  have hi'_eq : i' = M - 1 := by
                    dsimp only [i', τ_nat]; split_ifs <;> omega
                  rw [hi'_eq, show M - 1 + 2 = 1 + M by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                  omega
                · have hk_eq : k.val = M - 1 := by omega
                  have hk1_eq : k1 = 0 := by
                    dsimp [k1]; rw [show k.val + 1 = M by omega, Nat.mod_self]
                  have hi'_eq : i' = M - 2 := by
                    dsimp only [i', τ_nat]; split_ifs <;> omega
                  rw [hi'_eq, show M - 2 + 2 = M by omega, Nat.mod_self]
                  omega
            simpa [hlen_rev] using hidx.symm
          rw [hv0, hv1, hv2] at hp
          rw [hv1]
          rw [segment_symm ℝ (A[(i' + 2) % M]'(Nat.mod_lt _ (by omega)))
                (A[(i' + 1) % M]'(Nat.mod_lt _ (by omega))),
              segment_symm ℝ (A[(i' + 1) % M]'(Nat.mod_lt _ (by omega))) (A[i']'hi'),
              Set.inter_comm] at hp
          dsimp only [M] at hp ⊢
          exact hConj2.2.2.1 ⟨i', hi'⟩ hp
        · intro k l hkl hk1_ne hl1_ne
          rw [hArev_v0 k.val k.isLt, hArev_v1 k.val k.isLt,
              hArev_v0 l.val l.isLt, hArev_v1 l.val l.isLt,
              segment_symm ℝ (A[(τ_nat k.val + 1) % M]'(Nat.mod_lt _ (by omega))) _,
              segment_symm ℝ (A[(τ_nat l.val + 1) % M]'(Nat.mod_lt _ (by omega))) _]
          dsimp only [M]
          apply hConj2.2.2.2 (τ_eqv k) (τ_eqv l)
          · intro hEq
            have hk_eq := congrArg τ_eqv.symm (Fin.ext hEq)
            simp only [Equiv.symm_apply_apply] at hk_eq
            exact hkl (congrArg Fin.val hk_eq)
          · intro hEq
            have h1 : (τ_nat k.val + 1) % M = τ_nat l.val := hEq
            rw [hτ_succ k.val (hlen_rev ▸ k.isLt), ← hτ_rev_succ l.val (hlen_rev ▸ l.isLt)] at h1
            have hmod_lt : (l.val + 1) % M < M := Nat.mod_lt _ (by omega)
            have hkM : k.val < M := hlen_rev ▸ k.isLt
            have hkl' : (l.val + 1) % M = k.val := by omega
            exact hl1_ne (by simpa [hlen_rev] using hkl')
          · intro hEq
            have h1 : (τ_nat l.val + 1) % M = τ_nat k.val := hEq
            rw [hτ_succ l.val (hlen_rev ▸ l.isLt), ← hτ_rev_succ k.val (hlen_rev ▸ k.isLt)] at h1
            have hmod_lt : (k.val + 1) % M < M := Nat.mod_lt _ (by omega)
            have hlM : l.val < M := hlen_rev ▸ l.isLt
            have hlk' : (k.val + 1) % M = l.val := by omega
            exact hk1_ne (by simpa [hlen_rev] using hlk')
      
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 A hConj2 ⟨0, by omega⟩
      obtain ⟨hx_pos_out, hx_neg_out, hDiff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
      let x_pos := ((1 / 2 : ℝ) • (A[0]'(by omega)) + (1 / 2 : ℝ) • (A[(0 + 1) % M]'(Nat.mod_lt _ (by omega)))) +
        (δ₀ / 2) • (-((A[(0 + 1) % M]'(Nat.mod_lt _ (by omega))).2 - (A[0]'(by omega)).2),
          (A[(0 + 1) % M]'(Nat.mod_lt _ (by omega))).1 - (A[0]'(by omega)).1)
      let x_neg := ((1 / 2 : ℝ) • (A[0]'(by omega)) + (1 / 2 : ℝ) • (A[(0 + 1) % M]'(Nat.mod_lt _ (by omega)))) -
        (δ₀ / 2) • (-((A[(0 + 1) % M]'(Nat.mod_lt _ (by omega))).2 - (A[0]'(by omega)).2),
          (A[(0 + 1) % M]'(Nat.mod_lt _ (by omega))).1 - (A[0]'(by omega)).1)
      have hw_pos_or := (hTri_A.2.2.2.2.1 x_pos hx_pos_out).2
      have hw_neg_or := (hTri_A.2.2.2.2.1 x_neg hx_neg_out).2
      rw [hε_neg] at hw_pos_or hw_neg_or
      have hw_neg_val : wRay A x_neg = -1 := by
        change wRay A x_pos - wRay A x_neg = 1 at hDiff
        omega
      have hx_neg_out_rev : x_neg ∉ polyEdgeSet2D A_rev := by rwa [hEdge_rev]
      have hw_rev_val : wRay A_rev x_neg = 1 := by rw [hwRay_rev, hw_neg_val]; ring
      obtain ⟨ε_rev, tris_rev, hTri_rev, hParab_rev_imp⟩ := hMeisters A_rev hSimple_rev
      have hε_rev_or := (hTri_rev.2.2.2.2.1 x_neg hx_neg_out_rev).2
      rw [hw_rev_val] at hε_rev_or
      have hε_rev1 : ε_rev = 1 := by omega
      obtain ⟨uTris_rev, Φ_rev, hParab_rev⟩ := hParab_rev_imp hε_rev1
      rw [← hDisk_rev]
      rw [hε_rev1] at hTri_rev
      exact hPosDisk A_rev tris_rev uTris_rev Φ_rev hTri_rev hParab_rev

  
  
  
  have hIcc_ne : (Set.Icc t_in t_out).Nonempty := ⟨t_in, le_rfl, le_of_lt htin_out⟩
  obtain ⟨t_xmax, ht_xmax_mem, hMax_x⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne (continuous_fst.comp_continuousOn hCont_γ)
  obtain ⟨t_ymin, ht_ymin_mem, hMin_y⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne (continuous_snd.comp_continuousOn hCont_γ)
  obtain ⟨t_ymax, ht_ymax_mem, hMax_y⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne (continuous_snd.comp_continuousOn hCont_γ)
  let x_max : ℝ := (γ t_xmax).1
  let y_min : ℝ := (γ t_ymin).2
  let y_max : ℝ := (γ t_ymax).2
  have hx_le_max : ∀ t ∈ Set.Icc t_in t_out, (γ t).1 ≤ x_max := isMaxOn_iff.mp hMax_x
  have hy_ge_min : ∀ t ∈ Set.Icc t_in t_out, y_min ≤ (γ t).2 := isMinOn_iff.mp hMin_y
  have hy_le_max : ∀ t ∈ Set.Icc t_in t_out, (γ t).2 ≤ y_max := isMaxOn_iff.mp hMax_y

  have hx_nonneg : ∀ t ∈ Set.Icc t_in t_out, 0 ≤ (γ t).1 := by
    intro t ht
    by_cases h1 : t = t_in
    · rw [h1, hγ_in1]
    · by_cases h2 : t = t_out
      · rw [h2, hγ_out1]
      · exact le_of_lt (hExc t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩).1

  have hx_max_pos_lt : 0 < x_max ∧ x_max < x_hi := by
    let t_mid := (t_in + t_out) / 2
    have hmid_ioo : t_mid ∈ Set.Ioo t_in t_out := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
    have hmid_pos : 0 < (γ t_mid).1 := (hExc t_mid hmid_ioo).1
    have hpos : 0 < x_max :=
      lt_of_lt_of_le hmid_pos (hx_le_max t_mid ⟨le_of_lt hmid_ioo.1, le_of_lt hmid_ioo.2⟩)
    have hne_in : t_xmax ≠ t_in := by
      intro hEq; dsimp [x_max] at hpos; rw [hEq, hγ_in1] at hpos; linarith
    have hne_out : t_xmax ≠ t_out := by
      intro hEq; dsimp [x_max] at hpos; rw [hEq, hγ_out1] at hpos; linarith
    have hxmax_ioo : t_xmax ∈ Set.Ioo t_in t_out :=
      ⟨lt_of_le_of_ne ht_xmax_mem.1 (Ne.symm hne_in), lt_of_le_of_ne ht_xmax_mem.2 hne_out⟩
    exact ⟨hpos, (hExc t_xmax hxmax_ioo).2⟩

  let B₀ : Set (ℝ × ℝ) := Set.Icc 0 x_max ×ˢ Set.Icc y_min y_max
  have hArc_sub_B0 : C_arc ⊆ B₀ := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨hx_nonneg t ht, hx_le_max t ht⟩, ⟨hy_ge_min t ht, hy_le_max t ht⟩⟩
  have hp0_arc : p₀ ∈ C_arc := ⟨t_in, ⟨le_rfl, le_of_lt htin_out⟩, rfl⟩
  have hpL_arc : p_L ∈ C_arc := ⟨t_out, ⟨le_of_lt htin_out, le_rfl⟩, rfl⟩
  have hWall_sub_B0 : segment ℝ p₀ p_L ⊆ B₀ :=
    ((convex_Icc 0 x_max).prod (convex_Icc y_min y_max)).segment_subset
      (hArc_sub_B0 hp0_arc) (hArc_sub_B0 hpL_arc)
  have hEdge_sub_B0 : polyEdgeSet2D A ⊆ B₀ := by
    rw [hPoly_eq]; exact Set.union_subset hArc_sub_B0 hWall_sub_B0

  have hVert_in_B0 : ∀ i : Fin A.length, A[i.val]'i.isLt ∈ B₀ := by
    intro i
    have hi_ts : i.val < ts_A.length := by simpa [hlen_map] using i.isLt
    simp only [A, List.getElem_map]
    exact hArc_sub_B0 ⟨ts_A[i.val]'hi_ts, hmem_tsA i.val hi_ts, rfl⟩

  have hwRay_above : ∀ p : ℝ × ℝ, y_max < p.2 → wRay A p = 0 := by
    intro p hp
    unfold wRay
    rw [← Fin.sum_univ_def]
    apply Finset.sum_eq_zero
    intro i _
    have ha := (hVert_in_B0 i).2.2
    have hb := (hVert_in_B0 ⟨(i.val + 1) % A.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).2.2
    dsimp only [edgeCrossInt]
    split_ifs with h1 h2 h3
    · linarith [h1.2]
    · rfl
    · linarith [h3.2]
    · rfl
    · rfl

  have hwRay_below : ∀ p : ℝ × ℝ, p.2 < y_min → wRay A p = 0 := by
    intro p hp
    unfold wRay
    rw [← Fin.sum_univ_def]
    apply Finset.sum_eq_zero
    intro i _
    have ha := (hVert_in_B0 i).2.1
    have hb := (hVert_in_B0 ⟨(i.val + 1) % A.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).2.1
    dsimp only [edgeCrossInt]
    split_ifs with h1 h2 h3
    · linarith [h1.1]
    · rfl
    · linarith [h3.1]
    · rfl
    · rfl

  have hwRay_left : ∀ p : ℝ × ℝ, p.1 < 0 → wRay A p = 0 := by
    intro p hp
    let H_left : Set (ℝ × ℝ) := {q | q.1 < 0}
    have hConv : Convex ℝ H_left := by
      intro x hx y hy a b ha hb hab
      change a * x.1 + b * y.1 < 0
      have h1 : a * x.1 + b * y.1 ≤ a * x.1 + b * 0 := by nlinarith [hy.out]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hy
      · nlinarith [hx.out, hy.out]
    have hDisj : Disjoint H_left (polyEdgeSet2D A) := by
      rw [Set.disjoint_left]
      intro q hq hqE
      linarith [hq.out, (hEdge_sub_B0 hqE).1.1]
    have hRef : ((-1 : ℝ), y_max + 1) ∈ H_left := by change (-1 : ℝ) < 0; norm_num
    rw [hWind.2.2.1 A hConj1 H_left hConv.isPreconnected hDisj p hp ((-1 : ℝ), y_max + 1) hRef]
    exact hwRay_above ((-1 : ℝ), y_max + 1) (by dsimp; linarith)

  have hwRay_right : ∀ p : ℝ × ℝ, x_max < p.1 → wRay A p = 0 := by
    intro p hp
    let H_right : Set (ℝ × ℝ) := {q | x_max < q.1}
    have hConv : Convex ℝ H_right := by
      intro x hx y hy a b ha hb hab
      change x_max < a * x.1 + b * y.1
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hy
      · calc x_max = (a + b) * x_max := by rw [hab, one_mul]
          _ = a * x_max + b * x_max := by ring
          _ < a * x.1 + b * y.1 := by nlinarith [hx.out, hy.out]
    have hDisj : Disjoint H_right (polyEdgeSet2D A) := by
      rw [Set.disjoint_left]
      intro q hq hqE
      linarith [hq.out, (hEdge_sub_B0 hqE).1.2]
    have hRef : (x_max + 1, y_max + 1) ∈ H_right := by change x_max < x_max + 1; linarith
    rw [hWind.2.2.1 A hConj1 H_right hConv.isPreconnected hDisj p hp (x_max + 1, y_max + 1) hRef]
    exact hwRay_above (x_max + 1, y_max + 1) (by dsimp; linarith)

  have hDisk_sub_B0 : jordanDisk2D A ⊆ B₀ := by
    intro p hp
    rcases hp with hpE | ⟨_, hw_ne⟩
    · exact hEdge_sub_B0 hpE
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · by_contra h; exact hw_ne (hwRay_left p (lt_of_not_ge h))
      · by_contra h; exact hw_ne (hwRay_right p (lt_of_not_ge h))
      · by_contra h; exact hw_ne (hwRay_below p (lt_of_not_ge h))
      · by_contra h; exact hw_ne (hwRay_above p (lt_of_not_ge h))

  have hConj7 : jordanDisk2D A ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < x_hi} := by
    intro p hp
    have hpB := hDisk_sub_B0 hp
    exact ⟨hpB.1.1, lt_of_le_of_lt hpB.1.2 hx_max_pos_lt.2⟩

  have hConj9 : ∀ y_lo y_hi : ℝ,
      (∀ t ∈ Set.Icc t_in t_out, (γ t).2 ∈ Set.Ioo y_lo y_hi) →
      jordanDisk2D A ⊆ Set.univ ×ˢ Set.Ioo y_lo y_hi := by
    intro y_lo y_hi hy_in p hp
    have hpB := hDisk_sub_B0 hp
    have hy_lo_lt : y_lo < y_min := (hy_in t_ymin ht_ymin_mem).1
    have hy_max_lt : y_max < y_hi := (hy_in t_ymax ht_ymax_mem).2
    exact ⟨trivial, ⟨lt_of_lt_of_le hy_lo_lt hpB.2.1, lt_of_le_of_lt hpB.2.2 hy_max_lt⟩⟩

  have hConj8 : jordanDisk2D A ∩ {p : ℝ × ℝ | p.1 = 0} = segment ℝ p₀ p_L := by
    ext p
    constructor
    · rintro ⟨hpD, hp1⟩
      by_contra hnot_seg
      have hp_not_arc : p ∉ C_arc := by
        rintro ⟨t, ht, rfl⟩
        rcases (hγ_x0_iff t ht).mp hp1 with rfl | rfl
        · exact hnot_seg (left_mem_segment ℝ p₀ p_L)
        · exact hnot_seg (right_mem_segment ℝ p₀ p_L)
      have hp_not_edge : p ∉ polyEdgeSet2D A := by
        rw [hPoly_eq]; rintro (h1 | h2) <;> contradiction
      have hw_ne : wRay A p ≠ 0 := (hpD.resolve_left hp_not_edge).2
      let S_p : Set (ℝ × ℝ) := segment ℝ (-1, p.2) p
      have hDisj_Sp : Disjoint S_p (polyEdgeSet2D A) := by
        rw [Set.disjoint_left]
        intro q hq hqE
        dsimp only [S_p] at hq
        rw [segment_eq_image] at hq
        rcases hq with ⟨θ, hθ, rfl⟩
        rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
        · simp only [sub_self, zero_smul, zero_add, one_smul] at hqE
          exact hp_not_edge hqE
        · have hq1 : ((1 - θ) • ((-1 : ℝ), p.2) + θ • p).1 < 0 := by
            change (1 - θ) * (-1) + θ * p.1 < 0
            rw [hp1]; linarith
          linarith [hq1, (hEdge_sub_B0 hqE).1.1]
      have hw_eq := hWind.2.2.1 A hConj1 S_p (convex_segment _ _).isPreconnected hDisj_Sp
        p (right_mem_segment ℝ _ _) (-1, p.2) (left_mem_segment ℝ _ _)
      rw [hwRay_left (-1, p.2) (by dsimp; norm_num)] at hw_eq
      exact hw_ne hw_eq
    · intro hp_seg
      exact ⟨Or.inl (by rw [hPoly_eq]; exact Or.inr hp_seg), hWall_fst0 p hp_seg⟩

  
  have hComp_arc : IsCompact C_arc := isCompact_Icc.image_of_continuousOn hCont_γ

  have hCollar : ∀ p_star ∈ openSegment ℝ p₀ p_L,
      ∃ r : ℝ, 0 < r ∧ ∀ q : ℝ × ℝ, 0 < q.1 → dist q p_star < r → q ∈ jordanInt2D A := by
    intro p_star hp_star
    rw [openSegment_eq_image] at hp_star
    rcases hp_star with ⟨θ, hθ, hp_star_eq⟩
    have hp_star1 : p_star.1 = 0 := by
      rw [← hp_star_eq]; simp [p₀, p_L, hγ_in1, hγ_out1]
    have hp_star2 : p_star.2 = (1 - θ) * p₀.2 + θ * p_L.2 := by
      rw [← hp_star_eq]; rfl
    have hp_not_arc : p_star ∉ C_arc := by
      rintro ⟨t, ht, ht_eq⟩
      rcases (hγ_x0_iff t ht).mp (ht_eq ▸ hp_star1) with rfl | rfl
      · have h2 := congrArg Prod.snd ht_eq
        change p₀.2 = p_star.2 at h2
        rw [hp_star2] at h2
        have hdiff : θ * (p_L.2 - p₀.2) = 0 := by linarith
        exact hy_ne.symm (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hθ.1)))
      · have h2 := congrArg Prod.snd ht_eq
        change p_L.2 = p_star.2 at h2
        rw [hp_star2] at h2
        have hdiff : (1 - θ) * (p_L.2 - p₀.2) = 0 := by linarith
        exact hy_ne.symm (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by linarith [hθ.2])))
    obtain ⟨r, hr, hr_ball⟩ :=
      Metric.isOpen_iff.mp hComp_arc.isClosed.isOpen_compl p_star hp_not_arc
    refine ⟨r, hr, ?_⟩
    let y_s := p_star.2
    let q_left : ℝ × ℝ := (-r / 2, y_s)
    let q_right : ℝ × ℝ := (r / 2, y_s)
    have hHorizClear : ∀ x : ℝ, (x, y_s) ∈ C_arc → r ≤ x := by
      intro x hx_arc
      have hx_not_ball : (x, y_s) ∉ Metric.ball p_star r := fun hb => hr_ball hb hx_arc
      rw [Metric.mem_ball, not_lt, Prod.dist_eq, Real.dist_eq, hp_star1, sub_zero] at hx_not_ball
      have hy_dist : dist y_s p_star.2 = 0 := dist_self y_s
      rw [hy_dist, max_eq_left (abs_nonneg x),
          abs_of_nonneg (hArc_sub_B0 hx_arc).1.1] at hx_not_ball
      exact hx_not_ball
    have hArcCrossEq : ∀ (i : Fin A.length), i.val < A.length - 1 →
        edgeCrossInt (A[i.val]'i.isLt)
          (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) q_right =
        edgeCrossInt (A[i.val]'i.isLt)
          (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) q_left := by
      intro i hi
      have hmod : (i.val + 1) % A.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      let u := A[i.val]'i.isLt
      let v := A[i.val + 1]'(by omega)
      have hSeg_arc : segment ℝ u v ⊆ C_arc := by
        rw [← hConj4]
        intro q hq
        exact Set.mem_iUnion.mpr ⟨⟨i.val, hi⟩, hq⟩
      change edgeCrossInt u (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) q_right =
        edgeCrossInt u (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) q_left
      have hv_eq : A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = v := by
        simp [v, hmod]
      rw [hv_eq]
      dsimp only [edgeCrossInt, q_right, q_left]
      by_cases h1 : u.2 ≤ y_s ∧ y_s < v.2
      · simp only [h1, and_self, ↓reduceIte]
        have hden : 0 < v.2 - u.2 := by linarith [h1.1, h1.2]
        let α : ℝ := (y_s - u.2) / (v.2 - u.2)
        have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [h1.1]) (le_of_lt hden),
           (div_le_one hden).mpr (by linarith [h1.2])⟩
        let x_seg : ℝ := (1 - α) * u.1 + α * v.1
        have hp_seg_mem : (x_seg, y_s) ∈ segment ℝ u v := by
          rw [segment_eq_image]
          refine ⟨α, hα, ?_⟩
          ext
          · rfl
          · dsimp [α]; field_simp [ne_of_gt hden]; ring
        have hr_le : r ≤ x_seg := hHorizClear x_seg (hSeg_arc hp_seg_mem)
        have hrel : (x_seg - u.1) * (v.2 - u.2) = (v.1 - u.1) * (y_s - u.2) := by
          dsimp [x_seg, α]; field_simp [ne_of_gt hden]; ring
        have htr : (r / 2 - u.1) * (v.2 - u.2) < (v.1 - u.1) * (y_s - u.2) := by nlinarith
        have htl : (-r / 2 - u.1) * (v.2 - u.2) < (v.1 - u.1) * (y_s - u.2) := by nlinarith
        simp only [htr, htl, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v.2 ≤ y_s ∧ y_s < u.2
        · simp only [h2, and_self, ↓reduceIte]
          have hden : 0 < u.2 - v.2 := by linarith [h2.1, h2.2]
          let α : ℝ := (y_s - v.2) / (u.2 - v.2)
          have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith [h2.1]) (le_of_lt hden),
             (div_le_one hden).mpr (by linarith [h2.2])⟩
          let x_seg : ℝ := (1 - α) * v.1 + α * u.1
          have hp_seg_mem : (x_seg, y_s) ∈ segment ℝ u v := by
            rw [segment_symm, segment_eq_image]
            refine ⟨α, hα, ?_⟩
            ext
            · rfl
            · dsimp [α]; field_simp [ne_of_gt hden]; ring
          have hr_le : r ≤ x_seg := hHorizClear x_seg (hSeg_arc hp_seg_mem)
          have hrel : (x_seg - v.1) * (u.2 - v.2) = (u.1 - v.1) * (y_s - v.2) := by
            dsimp [x_seg, α]; field_simp [ne_of_gt hden]; ring
          have htr : (r / 2 - v.1) * (u.2 - v.2) < (u.1 - v.1) * (y_s - v.2) := by nlinarith
          have htl : (-r / 2 - v.1) * (u.2 - v.2) < (u.1 - v.1) * (y_s - v.2) := by nlinarith
          simp only [htr, htl, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
    have hCloseCrossNe :
        edgeCrossInt p_L p₀ q_right ≠ edgeCrossInt p_L p₀ q_left := by
      dsimp only [edgeCrossInt, q_right, q_left]
      have hp01 : p₀.1 = 0 := hγ_in1
      have hpL1 : p_L.1 = 0 := hγ_out1
      rw [hp01, hpL1]
      rcases lt_or_gt_of_ne hy_ne with hup | hdn
      · have hys_in : p₀.2 < y_s ∧ y_s < p_L.2 :=
          ⟨by rw [show y_s = p_star.2 from rfl, hp_star2]; nlinarith [hθ.1, hθ.2],
           by rw [show y_s = p_star.2 from rfl, hp_star2]; nlinarith [hθ.1, hθ.2]⟩
        have hc1 : ¬ (p_L.2 ≤ y_s ∧ y_s < p₀.2) := fun hc => by linarith [hc.1, hys_in.2]
        have hc2 : p₀.2 ≤ y_s ∧ y_s < p_L.2 := ⟨le_of_lt hys_in.1, hys_in.2⟩
        have htr : ¬ ((r / 2 - 0) * (p_L.2 - p₀.2) < (0 - 0) * (y_s - p₀.2)) := by nlinarith
        have htl : (-r / 2 - 0) * (p_L.2 - p₀.2) < (0 - 0) * (y_s - p₀.2) := by nlinarith
        simp only [hc1, hc2, and_self, htr, htl, ↓reduceIte]
        decide
      · have hys_in : p_L.2 < y_s ∧ y_s < p₀.2 :=
          ⟨by rw [show y_s = p_star.2 from rfl, hp_star2]; nlinarith [hθ.1, hθ.2],
           by rw [show y_s = p_star.2 from rfl, hp_star2]; nlinarith [hθ.1, hθ.2]⟩
        have hc1 : p_L.2 ≤ y_s ∧ y_s < p₀.2 := ⟨le_of_lt hys_in.1, hys_in.2⟩
        have htr : ¬ ((r / 2 - 0) * (p₀.2 - p_L.2) < (0 - 0) * (y_s - p_L.2)) := by nlinarith
        have htl : (-r / 2 - 0) * (p₀.2 - p_L.2) < (0 - 0) * (y_s - p_L.2) := by nlinarith
        simp only [hc1, and_self, htr, htl, ↓reduceIte]
        decide
    have hw_right_ne : wRay A q_right ≠ 0 := by
      have hw_ne_lr : wRay A q_right ≠ wRay A q_left := by
        unfold wRay
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        let i_last : Fin A.length := ⟨A.length - 1, by omega⟩
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i_last),
            ← Finset.sum_erase_add (f := fun i : Fin A.length =>
              edgeCrossInt (A[i.val]'i.isLt)
                (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) q_left)
              _ (Finset.mem_univ i_last)]
        have hSumEq : ∑ i ∈ Finset.univ.erase i_last,
            edgeCrossInt (A[i.val]'i.isLt)
              (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) q_right =
          ∑ i ∈ Finset.univ.erase i_last,
            edgeCrossInt (A[i.val]'i.isLt)
              (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) q_left := by
          apply Finset.sum_congr rfl
          intro i hi_er
          have hi_ne : i.val ≠ A.length - 1 := fun hv =>
            (Finset.mem_erase.mp hi_er).1 (Fin.ext hv)
          exact hArcCrossEq i (by omega)
        have h0 : 0 < A.length := by omega
        have hL : A.length - 1 < A.length := by omega
        have hEnd := hConj3 h0 hL
        have hmod : (i_last.val + 1) % A.length = 0 := by
          dsimp [i_last]; rw [show A.length - 1 + 1 = A.length by omega, Nat.mod_self]
        have hv0_last : A[i_last.val]'i_last.isLt = p_L := hEnd.2
        have hv1_last : A[(i_last.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_last.isLt)) =
            p₀ := by
          have hidx : A[(i_last.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_last.isLt)) =
              A[0]'h0 := by congr 1
          exact hidx.trans hEnd.1
        rw [hSumEq, hv0_last, hv1_last]
        intro hEqAdd
        exact hCloseCrossNe (Int.add_left_cancel hEqAdd)
      rw [hwRay_left q_left (by dsimp [q_left]; linarith)] at hw_ne_lr
      exact hw_ne_lr
    let S_plus : Set (ℝ × ℝ) := Metric.ball p_star r ∩ {q | 0 < q.1}
    have hConv_Sp : Convex ℝ S_plus := by
      refine (convex_ball p_star r).inter ?_
      intro x hx y hy a b ha hb hab
      change 0 < a * x.1 + b * y.1
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hy
      · nlinarith [hx.out, hy.out]
    have hDisj_Sp : Disjoint S_plus (polyEdgeSet2D A) := by
      rw [Set.disjoint_left, hPoly_eq]
      rintro q ⟨hq_ball, hq_pos⟩ (hq_arc | hq_wall)
      · exact hr_ball hq_ball hq_arc
      · linarith [hq_pos.out, hWall_fst0 q hq_wall]
    have hqr_mem : q_right ∈ S_plus := by
      refine ⟨?_, by dsimp [q_right]; linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
      dsimp only [q_right]
      rw [hp_star1, sub_zero, dist_self, max_eq_left (abs_nonneg _), abs_of_pos (by linarith)]
      linarith
    intro q hq_pos hq_dist
    have hq_Sp : q ∈ S_plus := ⟨hq_dist, hq_pos⟩
    refine ⟨Set.disjoint_left.mp hDisj_Sp hq_Sp, ?_⟩
    rw [hWind.2.2.1 A hConj1 S_plus hConv_Sp.isPreconnected hDisj_Sp q hq_Sp q_right hqr_mem]
    exact hw_right_ne

  
  
  
  have hConj10 : ∀ (s_lo s_hi : ℝ) (σ : ℝ → ℝ × ℝ) (ts_σ : List ℝ),
      s_lo < s_hi →
      wt3IsValidPABreaks s_lo s_hi σ ts_σ →
      (∀ s ∈ ts_σ, (σ s).1 ≠ 0) →
      Disjoint (σ '' Set.Icc s_lo s_hi) (γ '' Set.Icc t_in t_out) →
      σ s_lo ∉ jordanDisk2D A →
      σ s_hi ∉ jordanDisk2D A →
      (∃ s₀ ∈ Set.Icc s_lo s_hi, σ s₀ ∈ jordanDisk2D A) →
      ∃ s₁ s₂ : ℝ,
        s_lo < s₁ ∧ s₁ < s₂ ∧ s₂ < s_hi ∧
        (σ s₁).1 = 0 ∧ (σ s₂).1 = 0 ∧
        (∀ s ∈ Set.Ioo s₁ s₂, 0 < (σ s).1 ∧ (σ s).1 < x_hi) ∧
        |(σ s₂).2 - (σ s₁).2| < |(γ t_out).2 - (γ t_in).2| := by
    intro s_lo s_hi σ ts_σ hs_lo_hi hBr_σ hAvoid_σ hDisj_arc hOut_lo hOut_hi ⟨s₀, hs₀_mem, hs₀_D⟩
    obtain ⟨hlt_σ, _, _, _, hmem_tsσ, hseg_tsσ, hUnion_tsσ, hCont_σ⟩ :=
      hPA_gen s_lo s_hi σ ts_σ hs_lo_hi hBr_σ
    have hlen_σ2 : 2 ≤ ts_σ.length := hBr_σ.1
    have hs₀_ioo : s₀ ∈ Set.Ioo s_lo s_hi := by
      refine ⟨lt_of_le_of_ne hs₀_mem.1 ?_, lt_of_le_of_ne hs₀_mem.2 ?_⟩
      · rintro rfl; exact hOut_lo hs₀_D
      · rintro rfl; exact hOut_hi hs₀_D

    
    have hExHit : ∃ s_hit ∈ Set.Ioo s_lo s_hi, σ s_hit ∈ jordanInt2D A := by
      by_cases hs₀_int : σ s₀ ∈ jordanInt2D A
      · exact ⟨s₀, hs₀_ioo, hs₀_int⟩
      · have hs₀_edge : σ s₀ ∈ polyEdgeSet2D A := hs₀_D.resolve_right hs₀_int
        have hs₀_not_arc : σ s₀ ∉ C_arc :=
          Set.disjoint_left.mp hDisj_arc ⟨s₀, hs₀_mem, rfl⟩
        rw [hPoly_eq] at hs₀_edge
        have hs₀_wall : σ s₀ ∈ segment ℝ p₀ p_L := hs₀_edge.resolve_left hs₀_not_arc
        have hs₀_x0 : (σ s₀).1 = 0 := hWall_fst0 (σ s₀) hs₀_wall
        have hs₀_open : σ s₀ ∈ openSegment ℝ p₀ p_L := by
          rw [segment_eq_image] at hs₀_wall
          rcases hs₀_wall with ⟨θ, hθ, hθ_eq⟩
          rw [openSegment_eq_image]
          refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, hθ_eq⟩
          · rintro rfl; simp only [sub_zero, one_smul, zero_smul, add_zero] at hθ_eq
            exact hs₀_not_arc (hθ_eq ▸ hp0_arc)
          · rintro rfl; simp only [sub_self, zero_smul, zero_add, one_smul] at hθ_eq
            exact hs₀_not_arc (hθ_eq ▸ hpL_arc)
        obtain ⟨r, hr, hCollar_r⟩ := hCollar (σ s₀) hs₀_open
        have hs₀_u : s₀ ∈ ⋃ j : Fin (ts_σ.length - 1),
            Set.Icc (ts_σ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
              (ts_σ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) := by
          rwa [hUnion_tsσ]
        rcases Set.mem_iUnion.mp hs₀_u with ⟨j, hs₀_j⟩
        let u₀ := ts_σ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))
        let u₁ := ts_σ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)
        have hj1 : j.val + 1 < ts_σ.length := Nat.add_lt_of_lt_sub j.isLt
        have hu₀_ne : (σ u₀).1 ≠ 0 := hAvoid_σ u₀ (List.getElem_mem _)
        have hu₁_ne : (σ u₁).1 ≠ 0 := hAvoid_σ u₁ (List.getElem_mem _)
        have hNudge : ∀ w ∈ Set.Icc u₀ u₁, 0 < (σ w).1 →
            ∃ s_hit ∈ Set.Ioo s_lo s_hi, σ s_hit ∈ jordanInt2D A := by
          intro w hw_mem hw_pos
          let D_w : ℝ := dist (σ w) (σ s₀)
          have hDw_nonneg : 0 ≤ D_w := dist_nonneg
          have hDen_pos : 0 < 2 * (D_w + 1) := by linarith
          let β : ℝ := min (1 / 2) (r / (2 * (D_w + 1)))
          have hβ_pos : 0 < β := lt_min (by norm_num) (div_pos hr hDen_pos)
          have hβ_lt1 : β < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hβ_pos, le_of_lt hβ_lt1⟩
          let s_hit : ℝ := (1 - β) * s₀ + β * w
          have hw_all : w ∈ Set.Icc s_lo s_hi :=
            ⟨le_trans (hmem_tsσ j.val (Nat.lt_of_succ_lt hj1)).1 hw_mem.1,
             le_trans hw_mem.2 (hmem_tsσ (j.val + 1) hj1).2⟩
          have hs_hit_ioo : s_hit ∈ Set.Ioo s_lo s_hi :=
            ⟨by dsimp [s_hit]; nlinarith [hs₀_ioo.1, hw_all.1],
             by dsimp [s_hit]; nlinarith [hs₀_ioo.2, hw_all.2]⟩
          have hσ_hit : σ s_hit = (1 - β) • σ s₀ + β • σ w :=
            (hseg_tsσ j.val hj1).2 s₀ hs₀_j w hw_mem β hβ_mem
          have hx_pos : 0 < (σ s_hit).1 := by
            rw [hσ_hit]
            change 0 < (1 - β) * (σ s₀).1 + β * (σ w).1
            rw [hs₀_x0]; nlinarith
          have hdist_lt : dist (σ s_hit) (σ s₀) < r := by
            rw [hσ_hit, dist_eq_norm,
                show (1 - β) • σ s₀ + β • σ w - σ s₀ = β • (σ w - σ s₀) by module,
                norm_smul, Real.norm_of_nonneg (le_of_lt hβ_pos), ← dist_eq_norm]
            have hle : β * D_w ≤ (r / (2 * (D_w + 1))) * D_w :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hDw_nonneg
            have hlt : (r / (2 * (D_w + 1))) * D_w < r := by
              rw [show (r / (2 * (D_w + 1))) * D_w = r * (D_w / (2 * (D_w + 1))) by ring]
              exact mul_lt_of_lt_one_right hr ((div_lt_one hDen_pos).mpr (by linarith))
            exact lt_of_le_of_lt hle hlt
          exact ⟨s_hit, hs_hit_ioo, hCollar_r (σ s_hit) hx_pos hdist_lt⟩
        have hPos_or : 0 < (σ u₀).1 ∨ 0 < (σ u₁).1 := by
          by_contra hnone
          push Not at hnone
          have hu₀_neg : (σ u₀).1 < 0 := lt_of_le_of_ne hnone.1 hu₀_ne
          have hu₁_neg : (σ u₁).1 < 0 := lt_of_le_of_ne hnone.2 hu₁_ne
          have hu01 : u₀ < u₁ := hlt_σ j.val (j.val + 1) (Nat.lt_of_succ_lt hj1) hj1 (Nat.lt_succ_self _)
          let α₀ : ℝ := (s₀ - u₀) / (u₁ - u₀)
          have hden : 0 < u₁ - u₀ := sub_pos.mpr hu01
          have hα₀ : α₀ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith [hs₀_j.1]) (le_of_lt hden),
             (div_le_one hden).mpr (by linarith [hs₀_j.2])⟩
          have hs₀_comb : (1 - α₀) * u₀ + α₀ * u₁ = s₀ := by
            dsimp [α₀]; field_simp [ne_of_gt hden]; ring
          have hval := hBr_σ.2.2.2.2 j.val hj1 α₀ hα₀
          rw [hs₀_comb] at hval
          have hx_eq := congrArg Prod.fst hval
          change (σ s₀).1 = (1 - α₀) * (σ u₀).1 + α₀ * (σ u₁).1 at hx_eq
          rcases eq_or_lt_of_le hα₀.1 with hα0_eq | hα0_pos
          · rw [← hα0_eq] at hx_eq
            linarith [hs₀_x0, hu₀_neg, hx_eq]
          · have h1 : (1 - α₀) * (σ u₀).1 ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith [hα₀.2]) (le_of_lt hu₀_neg)
            have h2 : α₀ * (σ u₁).1 < 0 := mul_neg_of_pos_of_neg hα0_pos hu₁_neg
            linarith [hs₀_x0, hx_eq]
        rcases hPos_or with hp0 | hp1
        · exact hNudge u₀ ⟨le_rfl, le_of_lt (hlt_σ _ _ _ hj1 (Nat.lt_succ_self _))⟩ hp0
        · exact hNudge u₁ ⟨le_of_lt (hlt_σ _ _ _ hj1 (Nat.lt_succ_self _)), le_rfl⟩ hp1

    obtain ⟨s_hit, hs_hit_ioo, hs_hit_int⟩ := hExHit
    have hs_hit_x_ne0 : (σ s_hit).1 ≠ 0 := by
      intro hx0
      have hmem_wall : σ s_hit ∈ segment ℝ p₀ p_L := by
        rw [← hConj8]; exact ⟨Or.inr hs_hit_int, hx0⟩
      exact hs_hit_int.1 (by rw [hPoly_eq]; exact Or.inr hmem_wall)

    
    let Z : Finset ℝ := (Finset.univ : Finset (Fin (ts_σ.length - 1))).biUnion (fun j =>
      let u₀ := ts_σ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))
      let u₁ := ts_σ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)
      if (σ u₀).1 * (σ u₁).1 < 0 then
        {let α := -(σ u₀).1 / ((σ u₁).1 - (σ u₀).1)
         (1 - α) * u₀ + α * u₁}
      else ∅)

    have hZ_sound : ∀ z ∈ Z, z ∈ Set.Ioo s_lo s_hi ∧ (σ z).1 = 0 := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨j, _, hjz⟩
      let u₀ := ts_σ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))
      let u₁ := ts_σ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)
      have hj1 : j.val + 1 < ts_σ.length := Nat.add_lt_of_lt_sub j.isLt
      have hu01 : u₀ < u₁ := hlt_σ j.val (j.val + 1) (Nat.lt_of_succ_lt hj1) hj1 (Nat.lt_succ_self _)
      dsimp only at hjz
      split_ifs at hjz with hprod
      · rw [Finset.mem_singleton] at hjz
        let x₀ := (σ u₀).1
        let x₁ := (σ u₁).1
        let α := -x₀ / (x₁ - x₀)
        have hx0_ne : x₀ ≠ 0 := by intro h0; dsimp [x₀] at h0; rw [h0, zero_mul] at hprod; linarith
        have hα_ioo : α ∈ Set.Ioo (0 : ℝ) 1 ∧ x₁ - x₀ ≠ 0 := by
          rcases lt_or_gt_of_ne hx0_ne with hx0_neg | hx0_pos
          · have hx1_pos : 0 < x₁ := by nlinarith
            have hden : 0 < x₁ - x₀ := by linarith
            exact ⟨⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩, ne_of_gt hden⟩
          · have hx1_neg : x₁ < 0 := by nlinarith
            have hden : 0 < x₀ - x₁ := by linarith
            have hα_eq : α = x₀ / (x₀ - x₁) := by
              dsimp [α]
              rw [div_eq_div_iff (by linarith : x₁ - x₀ ≠ 0) (ne_of_gt hden)]
              ring
            refine ⟨?_, by linarith⟩
            rw [hα_eq]
            exact ⟨div_pos hx0_pos hden, (div_lt_one hden).mpr (by linarith)⟩
        have hz_eq : z = (1 - α) * u₀ + α * u₁ := hjz
        rw [hz_eq]
        have hu0_mem := hmem_tsσ j.val (Nat.lt_of_succ_lt hj1)
        have hu1_mem := hmem_tsσ (j.val + 1) hj1
        refine ⟨⟨by nlinarith [hα_ioo.1.1, hα_ioo.1.2, hu0_mem.1],
                 by nlinarith [hα_ioo.1.1, hα_ioo.1.2, hu1_mem.2]⟩, ?_⟩
        have hval := hBr_σ.2.2.2.2 j.val hj1 α ⟨le_of_lt hα_ioo.1.1, le_of_lt hα_ioo.1.2⟩
        have hx_val := congrArg Prod.fst hval
        change (σ ((1 - α) * u₀ + α * u₁)).1 = (1 - α) * x₀ + α * x₁ at hx_val
        rw [hx_val]
        dsimp [α]
        field_simp [hα_ioo.2]
        ring
      · simp at hjz

    have hZ_complete : ∀ s ∈ Set.Icc s_lo s_hi, (σ s).1 = 0 → s ∈ Z := by
      intro s hs hs0
      have hs_u : s ∈ ⋃ j : Fin (ts_σ.length - 1),
          Set.Icc (ts_σ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
            (ts_σ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) := by
        rwa [hUnion_tsσ]
      rcases Set.mem_iUnion.mp hs_u with ⟨j, hs_j⟩
      let u₀ := ts_σ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))
      let u₁ := ts_σ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)
      have hj1 : j.val + 1 < ts_σ.length := Nat.add_lt_of_lt_sub j.isLt
      have hu01 : u₀ < u₁ := hlt_σ j.val (j.val + 1) (Nat.lt_of_succ_lt hj1) hj1 (Nat.lt_succ_self _)
      have hden_u : 0 < u₁ - u₀ := sub_pos.mpr hu01
      let α_s : ℝ := (s - u₀) / (u₁ - u₀)
      have hα_s : α_s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hs_j.1]) (le_of_lt hden_u),
         (div_le_one hden_u).mpr (by linarith [hs_j.2])⟩
      have hs_comb : (1 - α_s) * u₀ + α_s * u₁ = s := by
        dsimp [α_s]; field_simp [ne_of_gt hden_u]; ring
      let x₀ := (σ u₀).1
      let x₁ := (σ u₁).1
      have hx0_ne : x₀ ≠ 0 := hAvoid_σ u₀ (List.getElem_mem _)
      have hx1_ne : x₁ ≠ 0 := hAvoid_σ u₁ (List.getElem_mem _)
      have hval := hBr_σ.2.2.2.2 j.val hj1 α_s hα_s
      rw [hs_comb] at hval
      have hx_lin : (1 - α_s) * x₀ + α_s * x₁ = 0 := by
        have hx_eq := congrArg Prod.fst hval
        change (σ s).1 = (1 - α_s) * x₀ + α_s * x₁ at hx_eq
        linarith
      have hα0 : 0 < α_s := by
        rcases eq_or_lt_of_le hα_s.1 with h0 | hpos
        · exfalso; rw [← h0] at hx_lin; simp [hx0_ne] at hx_lin
        · exact hpos
      have hα1 : α_s < 1 := by
        rcases lt_or_eq_of_le hα_s.2 with hlt | h1
        · exact hlt
        · exfalso; rw [h1] at hx_lin; simp [hx1_ne] at hx_lin
      have hx1_sq : 0 < x₁ ^ 2 := sq_pos_of_ne_zero hx1_ne
      have hprod_eq : (1 - α_s) * (x₀ * x₁) = -α_s * (x₁ ^ 2) := by
        have h1 : (1 - α_s) * x₀ = -α_s * x₁ := by linarith
        calc (1 - α_s) * (x₀ * x₁) = ((1 - α_s) * x₀) * x₁ := by ring
          _ = (-α_s * x₁) * x₁ := by rw [h1]
          _ = -α_s * (x₁ ^ 2) := by ring
      have hprod_neg : x₀ * x₁ < 0 := by nlinarith
      have hx_diff_ne : x₁ - x₀ ≠ 0 := by
        intro hEq
        have hx_eq : x₁ = x₀ := sub_eq_zero.mp hEq
        rw [hx_eq] at hprod_neg
        nlinarith [mul_self_nonneg x₀]
      have hα_eq : α_s = -x₀ / (x₁ - x₀) := by
        rw [eq_div_iff hx_diff_ne]
        linarith
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      dsimp only [Z]
      dsimp only [x₀, x₁, u₀, u₁] at hprod_neg hα_eq hs_comb
      simp only [hprod_neg, ↓reduceIte, Finset.mem_singleton, ← hα_eq, hs_comb]

    have hConstOffZ : ∀ I : Set ℝ, Convex ℝ I → I ⊆ Set.Icc s_lo s_hi →
        (∀ s ∈ I, s ∉ Z) →
        (∀ s ∈ I, σ s ∉ polyEdgeSet2D A) ∧ (∀ a ∈ I, ∀ b ∈ I, wRay A (σ a) = wRay A (σ b)) := by
      intro I hConvI hI_sub hI_noZ
      have hNoEdge : ∀ s ∈ I, σ s ∉ polyEdgeSet2D A := by
        intro s hs hmemE
        rw [hPoly_eq] at hmemE
        rcases hmemE with hmem_arc | hmem_wall
        · exact Set.disjoint_left.mp hDisj_arc ⟨s, hI_sub hs, rfl⟩ hmem_arc
        · exact hI_noZ s hs (hZ_complete s (hI_sub hs) (hWall_fst0 (σ s) hmem_wall))
      refine ⟨hNoEdge, ?_⟩
      intro a ha b hb
      have hDisjI : Disjoint (σ '' I) (polyEdgeSet2D A) := by
        rw [Set.disjoint_left]
        rintro _ ⟨s, hs, rfl⟩ hE
        exact hNoEdge s hs hE
      have hPreI : IsPreconnected (σ '' I) :=
        hConvI.isPreconnected.image σ (hCont_σ.mono hI_sub)
      exact hWind.2.2.1 A hConj1 (σ '' I) hPreI hDisjI
        (σ a) ⟨a, ha, rfl⟩ (σ b) ⟨b, hb, rfl⟩

    
    have hs_hit_notZ : s_hit ∉ Z := fun hz => hs_hit_x_ne0 (hZ_sound s_hit hz).2
    let Z_left : Finset ℝ := Z.filter (· < s_hit)
    let Z_right : Finset ℝ := Z.filter (s_hit < ·)

    have hZ_left_ne : Z_left.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hNoZ_lo : ∀ s ∈ Set.Icc s_lo s_hit, s ∉ Z := by
        intro s hs hz
        have hlt_hit : s < s_hit := lt_of_le_of_ne hs.2 (fun hEq => hs_hit_notZ (hEq ▸ hz))
        have hmem_L : s ∈ Z_left := Finset.mem_filter.mpr ⟨hz, hlt_hit⟩
        rw [hEmpty] at hmem_L
        simp at hmem_L
      obtain ⟨hNoE, hEqW⟩ := hConstOffZ (Set.Icc s_lo s_hit) (convex_Icc _ _)
        (fun s hs => ⟨hs.1, le_trans hs.2 (le_of_lt hs_hit_ioo.2)⟩) hNoZ_lo
      have hw_lo0 : wRay A (σ s_lo) = 0 := by
        by_contra hw_ne
        exact hOut_lo (Or.inr ⟨hNoE s_lo ⟨le_rfl, le_of_lt hs_hit_ioo.1⟩, hw_ne⟩)
      have hw_eq := hEqW s_hit ⟨le_of_lt hs_hit_ioo.1, le_rfl⟩ s_lo ⟨le_rfl, le_of_lt hs_hit_ioo.1⟩
      exact hs_hit_int.2 (hw_eq.trans hw_lo0)

    have hZ_right_ne : Z_right.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hNoZ_hi : ∀ s ∈ Set.Icc s_hit s_hi, s ∉ Z := by
        intro s hs hz
        have hgt_hit : s_hit < s := lt_of_le_of_ne hs.1 (fun hEq => hs_hit_notZ (hEq ▸ hz))
        have hmem_R : s ∈ Z_right := Finset.mem_filter.mpr ⟨hz, hgt_hit⟩
        rw [hEmpty] at hmem_R
        simp at hmem_R
      obtain ⟨hNoE, hEqW⟩ := hConstOffZ (Set.Icc s_hit s_hi) (convex_Icc _ _)
        (fun s hs => ⟨le_trans (le_of_lt hs_hit_ioo.1) hs.1, hs.2⟩) hNoZ_hi
      have hw_hi0 : wRay A (σ s_hi) = 0 := by
        by_contra hw_ne
        exact hOut_hi (Or.inr ⟨hNoE s_hi ⟨le_of_lt hs_hit_ioo.2, le_rfl⟩, hw_ne⟩)
      have hw_eq := hEqW s_hit ⟨le_rfl, le_of_lt hs_hit_ioo.2⟩ s_hi ⟨le_of_lt hs_hit_ioo.2, le_rfl⟩
      exact hs_hit_int.2 (hw_eq.trans hw_hi0)

    let s₁ : ℝ := Z_left.max' hZ_left_ne
    let s₂ : ℝ := Z_right.min' hZ_right_ne
    have hs₁_filt := Finset.mem_filter.mp (Finset.max'_mem Z_left hZ_left_ne)
    have hs₂_filt := Finset.mem_filter.mp (Finset.min'_mem Z_right hZ_right_ne)
    have hs₁_sound := hZ_sound s₁ hs₁_filt.1
    have hs₂_sound := hZ_sound s₂ hs₂_filt.1
    have hs12 : s₁ < s₂ := lt_trans hs₁_filt.2 hs₂_filt.2

    have hNoZ_mid : ∀ s ∈ Set.Ioo s₁ s₂, s ∉ Z := by
      intro s hs hz
      rcases lt_trichotomy s s_hit with hlt | rfl | hgt
      · have hle : s ≤ s₁ := Finset.le_max' Z_left s (Finset.mem_filter.mpr ⟨hz, hlt⟩)
        linarith [hs.1]
      · exact hs_hit_notZ hz
      · have hge : s₂ ≤ s := Finset.min'_le Z_right s (Finset.mem_filter.mpr ⟨hz, hgt⟩)
        linarith [hs.2]

    have hMid_sub : Set.Ioo s₁ s₂ ⊆ Set.Icc s_lo s_hi :=
      fun s hs => ⟨le_of_lt (lt_trans hs₁_sound.1.1 hs.1), le_of_lt (lt_trans hs.2 hs₂_sound.1.2)⟩
    obtain ⟨hNoE_mid, hEqW_mid⟩ := hConstOffZ (Set.Ioo s₁ s₂) (convex_Ioo s₁ s₂) hMid_sub hNoZ_mid

    have hMid_in_D : σ '' Set.Ioo s₁ s₂ ⊆ jordanDisk2D A := by
      rintro _ ⟨s, hs, rfl⟩
      refine Or.inr ⟨hNoE_mid s hs, ?_⟩
      rw [hEqW_mid s hs s_hit ⟨hs₁_filt.2, hs₂_filt.2⟩]
      exact hs_hit_int.2

    have hMid_x_bounds : ∀ s ∈ Set.Ioo s₁ s₂, 0 < (σ s).1 ∧ (σ s).1 < x_hi := by
      intro s hs
      have hD_s := hConj7 (hMid_in_D ⟨s, hs, rfl⟩)
      have hx_ne : (σ s).1 ≠ 0 := fun hx0 => hNoZ_mid s hs (hZ_complete s (hMid_sub hs) hx0)
      exact ⟨lt_of_le_of_ne hD_s.1 (Ne.symm hx_ne), hD_s.2⟩

    
    have hClosed_in_D : σ '' Set.Icc s₁ s₂ ⊆ jordanDisk2D A := by
      have hCont_sub : ContinuousOn σ (closure (Set.Ioo s₁ s₂)) := by
        rw [closure_Ioo (ne_of_lt hs12)]
        exact hCont_σ.mono (fun s hs =>
          ⟨le_trans (le_of_lt hs₁_sound.1.1) hs.1, le_trans hs.2 (le_of_lt hs₂_sound.1.2)⟩)
      calc σ '' Set.Icc s₁ s₂
          = σ '' closure (Set.Ioo s₁ s₂) := by rw [closure_Ioo (ne_of_lt hs12)]
        _ ⊆ closure (σ '' Set.Ioo s₁ s₂) := hCont_sub.image_closure
        _ ⊆ closure (jordanDisk2D A) := closure_mono hMid_in_D
        _ = jordanDisk2D A := hConj56.1.isClosed.closure_eq

    have hs₁_wall : σ s₁ ∈ segment ℝ p₀ p_L := by
      rw [← hConj8]
      exact ⟨hClosed_in_D ⟨s₁, ⟨le_rfl, le_of_lt hs12⟩, rfl⟩, hs₁_sound.2⟩
    have hs₂_wall : σ s₂ ∈ segment ℝ p₀ p_L := by
      rw [← hConj8]
      exact ⟨hClosed_in_D ⟨s₂, ⟨le_of_lt hs12, le_rfl⟩, rfl⟩, hs₂_sound.2⟩

    rw [segment_eq_image] at hs₁_wall hs₂_wall
    rcases hs₁_wall with ⟨α₁, hα₁, hα₁_eq⟩
    rcases hs₂_wall with ⟨α₂, hα₂, hα₂_eq⟩
    have hs₁_mem_all : s₁ ∈ Set.Icc s_lo s_hi :=
      ⟨le_of_lt hs₁_sound.1.1, le_of_lt hs₁_sound.1.2⟩
    have hs₂_mem_all : s₂ ∈ Set.Icc s_lo s_hi :=
      ⟨le_of_lt hs₂_sound.1.1, le_of_lt hs₂_sound.1.2⟩
    have hα₁_ioo : α₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hα₁.1 ?_, lt_of_le_of_ne hα₁.2 ?_⟩
      · rintro rfl; simp only [sub_zero, one_smul, zero_smul, add_zero] at hα₁_eq
        exact Set.disjoint_left.mp hDisj_arc ⟨s₁, hs₁_mem_all, hα₁_eq.symm⟩ hp0_arc
      · rintro rfl; simp only [sub_self, zero_smul, zero_add, one_smul] at hα₁_eq
        exact Set.disjoint_left.mp hDisj_arc ⟨s₁, hs₁_mem_all, hα₁_eq.symm⟩ hpL_arc
    have hα₂_ioo : α₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hα₂.1 ?_, lt_of_le_of_ne hα₂.2 ?_⟩
      · rintro rfl; simp only [sub_zero, one_smul, zero_smul, add_zero] at hα₂_eq
        exact Set.disjoint_left.mp hDisj_arc ⟨s₂, hs₂_mem_all, hα₂_eq.symm⟩ hp0_arc
      · rintro rfl; simp only [sub_self, zero_smul, zero_add, one_smul] at hα₂_eq
        exact Set.disjoint_left.mp hDisj_arc ⟨s₂, hs₂_mem_all, hα₂_eq.symm⟩ hpL_arc

    have hSpan_lt : |(σ s₂).2 - (σ s₁).2| < |(γ t_out).2 - (γ t_in).2| := by
      have hy_diff : (σ s₂).2 - (σ s₁).2 = (α₂ - α₁) * ((γ t_out).2 - (γ t_in).2) := by
        rw [← hα₁_eq, ← hα₂_eq]
        dsimp [p₀, p_L]
        ring
      rw [hy_diff, abs_mul]
      exact mul_lt_of_lt_one_left
        (abs_pos.mpr (sub_ne_zero.mpr hy_ne.symm))
        (abs_lt.mpr ⟨by linarith [hα₁_ioo.2, hα₂_ioo.1], by linarith [hα₁_ioo.1, hα₂_ioo.2]⟩)

    exact ⟨s₁, s₂, hs₁_sound.1.1, hs12, hs₂_sound.1.2, hs₁_sound.2, hs₂_sound.2,
      hMid_x_bounds, hSpan_lt⟩

  
  
  
  have hConj11 : |(γ t_out).2 - (γ t_in).2| < 1 →
      (∀ n : ℤ, n ≠ 0 →
        Disjoint ((fun p : ℝ × ℝ => (p.1, p.2 + (n : ℝ))) '' (γ '' Set.Icc t_in t_out))
          (jordanDisk2D A)) →
      ∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
        Disjoint (jordanDisk2D A)
          ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanDisk2D A) := by
    intro hSpan1 hArcShift k n hkn
    by_cases hk : k ≠ 0
    · rw [Set.disjoint_left]
      rintro q hqD ⟨p, hpD, rfl⟩
      have hp_x := hConj7 hpD
      have hq_x := hConj7 hqD
      dsimp only at hq_x
      have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith [hp_x.1, hp_x.2, hq_x.1, hq_x.2, hx_hi]
      have hk_hi : (k : ℝ) < (1 : ℝ) := by linarith [hp_x.1, hp_x.2, hq_x.1, hq_x.2, hx_hi]
      have hz_lo : (-1 : ℤ) < k := by exact_mod_cast hk_lo
      have hz_hi : k < (1 : ℤ) := by exact_mod_cast hk_hi
      omega
    · push Not at hk
      subst hk
      have hn : n ≠ 0 := hkn.resolve_left (by decide)
      let S_n : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + (n : ℝ))
      have hShiftEq : (fun p : ℝ × ℝ => (p.1 + ((0 : ℤ) : ℝ), p.2 + (n : ℝ))) = S_n := by
        funext p; simp [S_n]
      rw [hShiftEq]
      have hDisj_Sn_arc : Disjoint (S_n '' jordanDisk2D A) C_arc := by
        rw [Set.disjoint_left]
        rintro q ⟨p, hpD, rfl⟩ hq_arc
        have hp_shift : p ∈ (fun r : ℝ × ℝ => (r.1, r.2 + ((-n : ℤ) : ℝ))) '' C_arc := by
          refine ⟨(p.1, p.2 + (n : ℝ)), hq_arc, ?_⟩
          ext <;> simp
        exact Set.disjoint_left.mp (hArcShift (-n) (neg_ne_zero.mpr hn)) hp_shift hpD
      have hDisj_Sn_wall : Disjoint (S_n '' jordanDisk2D A) (segment ℝ p₀ p_L) := by
        rw [Set.disjoint_left]
        rintro q ⟨p, hpD, rfl⟩ hq_seg
        have hp1_0 : p.1 = 0 := hWall_fst0 (S_n p) hq_seg
        have hp_seg : p ∈ segment ℝ p₀ p_L := by
          rw [← hConj8]; exact ⟨hpD, hp1_0⟩
        rw [segment_eq_image] at hp_seg hq_seg
        rcases hp_seg with ⟨α₁, hα₁, hα₁_eq⟩
        rcases hq_seg with ⟨α₂, hα₂, hα₂_eq⟩
        have hn_eq : (n : ℝ) = (α₂ - α₁) * (p_L.2 - p₀.2) := by
          have h1 := congrArg Prod.snd hα₁_eq
          have h2 := congrArg Prod.snd hα₂_eq
          dsimp [S_n] at h1 h2
          linarith
        have hn_abs_lt : |(n : ℝ)| < 1 := by
          rw [hn_eq, abs_mul]
          have hle : |α₂ - α₁| * |p_L.2 - p₀.2| ≤ 1 * |p_L.2 - p₀.2| :=
            mul_le_mul_of_nonneg_right
              (abs_le.mpr ⟨by linarith [hα₁.2, hα₂.1], by linarith [hα₁.1, hα₂.2]⟩)
              (abs_nonneg _)
          rw [one_mul] at hle
          exact lt_of_le_of_lt hle hSpan1
        have hn_abs_ge : (1 : ℝ) ≤ |(n : ℝ)| := by
          rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
          · have hle1 : n ≤ -1 := by omega
            have hle1_r : (n : ℝ) ≤ -1 := by exact_mod_cast hle1
            exact le_abs.mpr (Or.inr (by linarith))
          · have hge1 : 1 ≤ n := by omega
            have hge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge1
            exact le_abs.mpr (Or.inl hge1_r)
        linarith
      have hDisj_Sn_edge : Disjoint (S_n '' jordanDisk2D A) (polyEdgeSet2D A) := by
        rw [hPoly_eq]
        exact hDisj_Sn_arc.union_right hDisj_Sn_wall
      have hCont_Sn : Continuous S_n :=
        continuous_fst.prodMk (continuous_snd.add continuous_const)
      have hPre_Sn : IsPreconnected (S_n '' jordanDisk2D A) :=
        hConj56.2.image S_n hCont_Sn.continuousOn
      have hp0_D : p₀ ∈ jordanDisk2D A :=
        Or.inl (by rw [hPoly_eq]; exact Or.inl hp0_arc)
      have hq0_mem : S_n p₀ ∈ S_n '' jordanDisk2D A := ⟨p₀, hp0_D, rfl⟩
      have hq0_not_edge : S_n p₀ ∉ polyEdgeSet2D A :=
        Set.disjoint_left.mp hDisj_Sn_edge hq0_mem
      have hq0_not_wall : S_n p₀ ∉ segment ℝ p₀ p_L :=
        Set.disjoint_left.mp hDisj_Sn_wall hq0_mem
      have hq0_not_D : S_n p₀ ∉ jordanDisk2D A := by
        intro hq0_D
        have hq0_x0 : (S_n p₀).1 = 0 := hγ_in1
        have hq0_seg : S_n p₀ ∈ segment ℝ p₀ p_L := by
          rw [← hConj8]; exact ⟨hq0_D, hq0_x0⟩
        exact hq0_not_wall hq0_seg
      have hw_q0 : wRay A (S_n p₀) = 0 := by
        by_contra hw_ne
        exact hq0_not_D (Or.inr ⟨hq0_not_edge, hw_ne⟩)
      rw [Set.disjoint_left]
      intro q hqD hq_Sn
      have hq_not_edge : q ∉ polyEdgeSet2D A :=
        Set.disjoint_left.mp hDisj_Sn_edge hq_Sn
      have hw_q : wRay A q = 0 := by
        rw [hWind.2.2.1 A hConj1 (S_n '' jordanDisk2D A) hPre_Sn hDisj_Sn_edge
          q hq_Sn (S_n p₀) hq0_mem]
        exact hw_q0
      exact (hqD.resolve_left hq_not_edge).2 hw_q

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj56.1, hConj56.2,
    hConj7, hConj8, hConj9, hConj10, hConj11⟩


theorem single_excursion_miter_step_and_crossing_drop : wt2LocalMoveToolkit →
    ∀ (c_v t_a0 t_in t_out t_b0 y_lo y_hi σ_side : ℝ) (m₀ : ℤ)
      (γ : ℝ → ℝ × ℝ) (ts_A : List ℝ) (K_forbid : Set (ℝ × ℝ)),
      c_v ∈ Set.Ioo (0 : ℝ) 1 →
      (σ_side = 1 ∨ σ_side = -1) →
      y_lo < y_hi →
      t_a0 < t_in → t_in < t_out → t_out < t_b0 →
      wt3IsValidPABreaks t_in t_out γ ts_A →
      (γ t_in).1 = (m₀ : ℝ) + c_v →
      (γ t_out).1 = (m₀ : ℝ) + c_v →
      (γ t_in).2 ≠ (γ t_out).2 →
      |(γ t_out).2 - (γ t_in).2| < 1 →
      (∀ t ∈ Set.Ioo t_in t_out,
        0 < σ_side * ((γ t).1 - ((m₀ : ℝ) + c_v)) ∧
        σ_side * ((γ t).1 - ((m₀ : ℝ) + c_v)) < 1) →
      (∀ t ∈ Set.Icc t_in t_out, (γ t).2 ∈ Set.Ioo y_lo y_hi) →
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - α) * t_a0 + α * t_in) = (1 - α) • γ t_a0 + α • γ t_in) →
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - α) * t_out + α * t_b0) = (1 - α) • γ t_out + α • γ t_b0) →
      σ_side * ((γ t_a0).1 - ((m₀ : ℝ) + c_v)) < 0 →
      σ_side * ((γ t_b0).1 - ((m₀ : ℝ) + c_v)) < 0 →
      (let Φ_align : ℝ × ℝ → ℝ × ℝ := fun p =>
         if 0 ≤ σ_side then (p.1 - ((m₀ : ℝ) + c_v), p.2)
         else (((m₀ : ℝ) + c_v) - p.1, (y_lo + y_hi) - p.2)
       let A : List (ℝ × ℝ) := ts_A.map (Φ_align ∘ γ)
       3 ≤ A.length →
       IsSimplePoly2D A →
       (⋃ i : Fin (A.length - 1),
         segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
           (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) =
         (Φ_align ∘ γ) '' Set.Icc t_in t_out →
       IsCompact (jordanDisk2D A) →
       jordanDisk2D A ⊆ Set.univ ×ˢ Set.Ioo y_lo y_hi →
       jordanDisk2D A ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1} →
       jordanDisk2D A ∩ {p : ℝ × ℝ | p.1 = 0} =
         segment ℝ (Φ_align (γ t_in)) (Φ_align (γ t_out)) →
       (∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
         Disjoint (jordanDisk2D A)
           ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanDisk2D A)) →
       IsCompact K_forbid →
       Disjoint (jordanDisk2D A) K_forbid →
       ∃ (δ a_in b_out : ℝ) (K_supp : Set (ℝ × ℝ)) (Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ),
         δ ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
         t_a0 < a_in ∧ a_in < t_in ∧ t_out < b_out ∧ b_out < t_b0 ∧
         IsCompact K_supp ∧
         K_supp ⊆ {p : ℝ × ℝ | -2 * δ ≤ p.1 ∧ p.1 ≤ 1 - 3 * δ} ∧
         K_supp ⊆ Set.univ ×ˢ Set.Ioo y_lo y_hi ∧
         Disjoint K_supp K_forbid ∧
         wt2IsZ2PAHomeo Ψ Ψ_inv ∧
         (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ p = p) ∧
         (∀ p : ℝ × ℝ,
           (∀ k n : ℤ, ((Φ_align p).1 - (k : ℝ), (Φ_align p).2 - (n : ℝ)) ∉ K_supp) →
           Ψ p = p) ∧
         Ψ (γ a_in) = γ a_in ∧
         Ψ (γ b_out) = γ b_out ∧
         (∀ t ∈ Set.Ioo t_a0 a_in ∪ Set.Ioo b_out t_b0, (Φ_align (γ t)).1 < -2 * δ) ∧
         (∃ m_c : ℤ, ∀ t ∈ Set.Icc a_in b_out,
           (Ψ (γ t)).1 ∈ Set.Ioo ((m_c : ℝ) + c_v) ((m_c : ℝ) + 1 + c_v))) :=
by
  have hScaleAbs : ∀ {c d r : ℝ}, 0 ≤ c → c ≤ 1 → 0 ≤ r → |d| ≤ r → |c * d| ≤ r := by
    intro c d r hc0 hc1 hr hd
    rw [abs_mul, abs_of_nonneg hc0]
    calc c * |d| ≤ c * r := mul_le_mul_of_nonneg_left hd hc0
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hc1 hr
      _ = r := one_mul r

  have hConvIoo : ∀ {a b u v α : ℝ},
      a < u → u < b → a < v → v < b → α ∈ Set.Icc (0 : ℝ) 1 →
      a < (1 - α) * u + α * v ∧ (1 - α) * u + α * v < b := by
    intro a b u v α hau hub hav hvb ⟨hα0, hα1⟩
    constructor
    · by_cases h0 : α = 0
      · subst h0; linarith only [hau]
      · have hpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
        have h1 : (1 - α) * a ≤ (1 - α) * u :=
          mul_le_mul_of_nonneg_left (le_of_lt hau) (by linarith only [hα1])
        have h2 : α * a < α * v := mul_lt_mul_of_pos_left hav hpos
        linarith only [h1, h2]
    · by_cases h0 : α = 0
      · subst h0; linarith only [hub]
      · have hpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
        have h1 : (1 - α) * u ≤ (1 - α) * b :=
          mul_le_mul_of_nonneg_left (le_of_lt hub) (by linarith only [hα1])
        have h2 : α * v < α * b := mul_lt_mul_of_pos_left hvb hpos
        linarith only [h1, h2]

  have hConvStrict : ∀ {u v α : ℝ}, u < v → α ∈ Set.Ioo (0 : ℝ) 1 →
      u < (1 - α) * u + α * v ∧ (1 - α) * u + α * v < v := by
    intro u v α huv ⟨hα0, hα1⟩
    have h1 : 0 < α * (v - u) := mul_pos hα0 (by linarith only [huv])
    have h2 : 0 < (1 - α) * (v - u) := mul_pos (by linarith only [hα1]) (by linarith only [huv])
    have eq1 : (1 - α) * u + α * v - u = α * (v - u) := by ring
    have eq2 : v - ((1 - α) * u + α * v) = (1 - α) * (v - u) := by ring
    exact ⟨by linarith only [h1, eq1], by linarith only [h2, eq2]⟩

  have hConvIcc01 : ∀ {u v β : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      β ∈ Set.Icc (0 : ℝ) 1 → (1 - β) * u + β * v ∈ Set.Icc (0 : ℝ) 1 := by
    intro u v β ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ ⟨hβ0, hβ1⟩
    have h1β : 0 ≤ 1 - β := by linarith only [hβ1]
    refine ⟨add_nonneg (mul_nonneg h1β hu0) (mul_nonneg hβ0 hv0), ?_⟩
    calc (1 - β) * u + β * v
        ≤ (1 - β) * 1 + β * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu1 h1β) (mul_le_mul_of_nonneg_left hv1 hβ0)
      _ = 1 := by ring

  intro hMoves c_v t_a0 t_in t_out t_b0 y_lo y_hi σ_side m₀ γ ts_A K_forbid
    _hcv hσ_side _hy_lt hta0_lt_in htin_lt_out htout_lt_b0
    hBr_A htin_x htout_x hy_ne hy_span hExc_int _hy_in_strip
    hAff_in hAff_out ha0_neg hb0_neg
    Φ_align A hA_len hA_simple hA_segs hComp_D hD_strip hD_x hD_x0 hD_disj hComp_K hDisj_DK

  
  let Φ_align_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    if 0 ≤ σ_side then (q.1 + ((m₀ : ℝ) + c_v), q.2)
    else (((m₀ : ℝ) + c_v) - q.1, (y_lo + y_hi) - q.2)
  have hLeft_A : ∀ p : ℝ × ℝ, Φ_align_inv (Φ_align p) = p := by
    intro p
    rcases hσ_side with rfl | rfl
    · ext <;> simp [Φ_align, Φ_align_inv]
    · ext <;> simp [Φ_align, Φ_align_inv, show ¬ (0 : ℝ) ≤ -1 by norm_num]
  have hRight_A : ∀ q : ℝ × ℝ, Φ_align (Φ_align_inv q) = q := by
    intro q
    rcases hσ_side with rfl | rfl
    · ext <;> simp [Φ_align, Φ_align_inv]
    · ext <;> simp [Φ_align, Φ_align_inv, show ¬ (0 : ℝ) ≤ -1 by norm_num]
  have hCont_A : Continuous Φ_align := by
    by_cases h : 0 ≤ σ_side <;> simp only [Φ_align, h, ↓reduceIte]
    · exact (continuous_fst.sub continuous_const).prodMk continuous_snd
    · exact (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hCont_Ainv : Continuous Φ_align_inv := by
    by_cases h : 0 ≤ σ_side <;> simp only [Φ_align_inv, h, ↓reduceIte]
    · exact (continuous_fst.add continuous_const).prodMk continuous_snd
    · exact (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hAff_A : ∀ p q : ℝ × ℝ, ∀ α : ℝ,
      Φ_align ((1 - α) • p + α • q) = (1 - α) • Φ_align p + α • Φ_align q := by
    intro p q α
    rcases hσ_side with rfl | rfl
    · ext <;> simp [Φ_align] <;> ring
    · ext <;> simp [Φ_align, show ¬ (0 : ℝ) ≤ -1 by norm_num] <;> ring
  have hAff_Ainv : ∀ p q : ℝ × ℝ, ∀ α : ℝ,
      Φ_align_inv ((1 - α) • p + α • q) = (1 - α) • Φ_align_inv p + α • Φ_align_inv q := by
    intro p q α
    rcases hσ_side with rfl | rfl
    · ext <;> simp [Φ_align_inv] <;> ring
    · ext <;> simp [Φ_align_inv, show ¬ (0 : ℝ) ≤ -1 by norm_num] <;> ring
  have hAlign_fst : ∀ p : ℝ × ℝ, (Φ_align p).1 = σ_side * (p.1 - ((m₀ : ℝ) + c_v)) := by
    intro p
    rcases hσ_side with rfl | rfl
    · simp [Φ_align]
    · simp [Φ_align, show ¬ (0 : ℝ) ≤ -1 by norm_num]
  have hAlign_ydiff : ∀ p q : ℝ × ℝ, |(Φ_align p).2 - (Φ_align q).2| = |p.2 - q.2| := by
    intro p q
    rcases hσ_side with rfl | rfl
    · simp [Φ_align]
    · simp [Φ_align, show ¬ (0 : ℝ) ≤ -1 by norm_num]
      exact abs_sub_comm q.2 p.2
  let k_s : ℤ → ℤ := fun k => if 0 ≤ σ_side then k else -k
  let n_s : ℤ → ℤ := fun n => if 0 ≤ σ_side then n else -n
  have hShift_A : ∀ (p : ℝ × ℝ) (k n : ℤ),
      Φ_align (p.1 + (k : ℝ), p.2 + (n : ℝ)) =
        ((Φ_align p).1 + (k_s k : ℝ), (Φ_align p).2 + (n_s n : ℝ)) := by
    intro p k n
    rcases hσ_side with rfl | rfl
    · ext <;> simp [Φ_align, k_s, n_s] <;> ring
    · ext <;> simp [Φ_align, k_s, n_s, show ¬ (0 : ℝ) ≤ -1 by norm_num] <;> ring
  have hShift_Ainv : ∀ (q : ℝ × ℝ) (k n : ℤ),
      Φ_align_inv (q.1 + (k_s k : ℝ), q.2 + (n_s n : ℝ)) =
        ((Φ_align_inv q).1 + (k : ℝ), (Φ_align_inv q).2 + (n : ℝ)) := by
    intro q k n
    rcases hσ_side with rfl | rfl
    · ext <;> simp [Φ_align_inv, k_s, n_s] <;> ring
    · ext <;> simp [Φ_align_inv, k_s, n_s, show ¬ (0 : ℝ) ≤ -1 by norm_num] <;> ring

  
  let γ_al : ℝ → ℝ × ℝ := Φ_align ∘ γ
  let p₀ : ℝ × ℝ := γ_al t_in
  let p_L : ℝ × ℝ := γ_al t_out
  have hp₀_x : p₀.1 = 0 := by
    dsimp only [p₀, γ_al, Function.comp_apply]; rw [hAlign_fst, htin_x]; ring
  have hpL_x : p_L.1 = 0 := by
    dsimp only [p_L, γ_al, Function.comp_apply]; rw [hAlign_fst, htout_x]; ring
  have hp_yne : p₀.2 ≠ p_L.2 := by
    intro hEq
    have hd := hAlign_ydiff (γ t_in) (γ t_out)
    dsimp only [p₀, p_L, γ_al, Function.comp_apply] at hEq
    rw [hEq, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at hd
    exact hy_ne hd
  have hp_yspan : |p_L.2 - p₀.2| < 1 := by
    dsimp only [p₀, p_L, γ_al, Function.comp_apply]; rw [hAlign_ydiff]; exact hy_span
  have hγ_al_int : ∀ t ∈ Set.Ioo t_in t_out, 0 < (γ_al t).1 ∧ (γ_al t).1 < 1 := by
    intro t ht; dsimp only [γ_al, Function.comp_apply]; rw [hAlign_fst]; exact hExc_int t ht
  have hγ_al_a0_neg : (γ_al t_a0).1 < 0 := by
    dsimp only [γ_al, Function.comp_apply]; rw [hAlign_fst]; exact ha0_neg
  have hγ_al_b0_neg : (γ_al t_b0).1 < 0 := by
    dsimp only [γ_al, Function.comp_apply]; rw [hAlign_fst]; exact hb0_neg
  have hγ_al_aff_in : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      γ_al ((1 - α) * t_a0 + α * t_in) = (1 - α) • γ_al t_a0 + α • γ_al t_in := by
    intro α hα; dsimp only [γ_al, Function.comp_apply]; rw [hAff_in α hα, hAff_A]
  have hγ_al_aff_out : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      γ_al ((1 - α) * t_out + α * t_b0) = (1 - α) • γ_al t_out + α • γ_al t_b0 := by
    intro α hα; dsimp only [γ_al, Function.comp_apply]; rw [hAff_out α hα, hAff_A]

  obtain ⟨x_A, hx_A_lt1, hA_0, hA_last, hA_edge_x⟩ :
      ∃ x_A : ℝ, x_A < 1 ∧
        (∀ h0 : 0 < A.length, A[0]'h0 = p₀) ∧
        (∀ hL : A.length - 1 < A.length, A[A.length - 1]'hL = p_L) ∧
        (∀ (i : ℕ) (hi : i + 1 < A.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
          let q := (1 - α) • (A[i]'(Nat.lt_of_succ_lt hi)) + α • (A[i + 1]'hi)
          ((i = 0 ∧ α = 0) ∨ (i + 1 = A.length - 1 ∧ α = 1)) ∨ (0 < q.1 ∧ q.1 ≤ x_A)) := by
    obtain ⟨_hlen_ts, hpw_ts, hhead_ts, hlast_ts, haff_ts⟩ := hBr_A
    have hlen_eq : A.length = ts_A.length := List.length_map _
    have hts_len3 : 3 ≤ ts_A.length := by omega
    have hts_ne : ts_A ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hts_0 : ts_A[0]'(by omega) = t_in := by
      rw [← List.head_eq_getElem hts_ne]
      exact Option.some.inj ((List.head?_eq_some_head hts_ne).symm.trans hhead_ts)
    have hts_last : ts_A[ts_A.length - 1]'(by omega) = t_out := by
      rw [← List.getLast_eq_getElem hts_ne]
      exact Option.some.inj ((List.getLast?_eq_some_getLast hts_ne).symm.trans hlast_ts)
    have hA0 : ∀ h0 : 0 < A.length, A[0]'h0 = p₀ := by
      intro h0; dsimp only [A, p₀, γ_al]; rw [List.getElem_map, hts_0]
    have hAL : ∀ hL : A.length - 1 < A.length, A[A.length - 1]'hL = p_L := by
      intro hL
      have hEq : A[A.length - 1]'hL =
          (ts_A.map γ_al)[ts_A.length - 1]'(by rw [List.length_map]; omega) := by
        dsimp only [A, γ_al]
        congr 1
        rw [List.length_map]
      rw [hEq, List.getElem_map, hts_last]
    have hpw_get := List.pairwise_iff_getElem.mp hpw_ts
    have hVert_lt1 : ∀ (j : ℕ) (hj : j < ts_A.length), (γ_al (ts_A[j]'hj)).1 < 1 := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; rw [hts_0, hp₀_x]; norm_num
      · by_cases hjL : j = ts_A.length - 1
        · have hEq : ts_A[j]'hj = ts_A[ts_A.length - 1]'(by omega) := by congr 1
          rw [hEq, hts_last, hpL_x]; norm_num
        · have hlt1 : t_in < ts_A[j]'hj := by
            rw [← hts_0]; exact hpw_get 0 j (by omega) hj (by omega)
          have hlt2 : ts_A[j]'hj < t_out := by
            rw [← hts_last]; exact hpw_get j (ts_A.length - 1) hj (by omega) (by omega)
          exact (hγ_al_int _ ⟨hlt1, hlt2⟩).2
    have hFoldMax : ∀ L : List ℝ,
        0 ≤ L.foldr max 0 ∧
        (∀ u ∈ L, u ≤ L.foldr max 0) ∧
        ((∀ u ∈ L, u < 1) → L.foldr max 0 < 1) := by
      intro L
      induction L with
      | nil =>
        refine ⟨le_rfl, fun _ hu => False.elim (List.not_mem_nil hu), fun _ => by norm_num⟩
      | cons x xs ih =>
        refine ⟨le_trans ih.1 (le_max_right x _), ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | huxs
          · exact le_max_left _ _
          · exact le_trans (ih.2.1 u huxs) (le_max_right _ _)
        · intro hall
          exact max_lt (hall x List.mem_cons_self)
            (ih.2.2 (fun u hu => hall u (List.mem_cons_of_mem x hu)))
    let x_A0 : ℝ := (A.map Prod.fst).foldr max 0
    obtain ⟨_, hx_ub, hx_lt1_imp⟩ := hFoldMax (A.map Prod.fst)
    have hx_lt1 : x_A0 < 1 := by
      apply hx_lt1_imp
      intro u hu
      rcases List.mem_map.mp hu with ⟨v, hvA, rfl⟩
      rcases List.mem_map.mp hvA with ⟨t, hts, rfl⟩
      rcases List.mem_iff_getElem.mp hts with ⟨j, hj, rfl⟩
      exact hVert_lt1 j hj
    have hA_le : ∀ (k : ℕ) (hk : k < A.length), (A[k]'hk).1 ≤ x_A0 := by
      intro k hk
      exact hx_ub (A[k]'hk).1 (List.mem_map.mpr ⟨A[k]'hk, List.getElem_mem hk, rfl⟩)
    refine ⟨x_A0, hx_lt1, hA0, hAL, fun i hi α hα => ?_⟩
    intro q
    have hi_ts : i + 1 < ts_A.length := by omega
    have hi0_ts : i < ts_A.length := Nat.lt_of_succ_lt hi_ts
    have hAi : A[i]'(Nat.lt_of_succ_lt hi) = γ_al (ts_A[i]'hi0_ts) := by simp [A, γ_al]
    have hAi1 : A[i + 1]'hi = γ_al (ts_A[i + 1]'hi_ts) := by simp [A, γ_al]
    have hq_ub : q.1 ≤ x_A0 := by
      have h0 := hA_le i (Nat.lt_of_succ_lt hi)
      have h1 := hA_le (i + 1) hi
      change (1 - α) * (A[i]'(Nat.lt_of_succ_lt hi)).1 + α * (A[i + 1]'hi).1 ≤ x_A0
      calc (1 - α) * (A[i]'(Nat.lt_of_succ_lt hi)).1 + α * (A[i + 1]'hi).1
          ≤ (1 - α) * x_A0 + α * x_A0 :=
            add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith only [hα.2]))
              (mul_le_mul_of_nonneg_left h1 hα.1)
        _ = x_A0 := by ring
    let t_m : ℝ := (1 - α) * ts_A[i]'hi0_ts + α * ts_A[i + 1]'hi_ts
    have hq_eq : q = γ_al t_m := by
      dsimp only [q, t_m]
      rw [hAi, hAi1]
      dsimp only [γ_al, Function.comp_apply]
      rw [← hAff_A, ← haff_ts i hi_ts α hα]
    have hti_ge : t_in ≤ ts_A[i]'hi0_ts := by
      by_cases hi0 : i = 0
      · subst hi0; rw [hts_0]
      · rw [← hts_0]; exact le_of_lt (hpw_get 0 i (by omega) hi0_ts (by omega))
    have hti_lt : ts_A[i]'hi0_ts < ts_A[i + 1]'hi_ts :=
      hpw_get i (i + 1) hi0_ts hi_ts (by omega)
    have hti1_le : ts_A[i + 1]'hi_ts ≤ t_out := by
      by_cases hiL : i + 1 = ts_A.length - 1
      · have hEq : ts_A[i + 1]'hi_ts = ts_A[ts_A.length - 1]'(by omega) := by congr 1
        rw [hEq, hts_last]
      · rw [← hts_last]; exact le_of_lt (hpw_get (i + 1) (ts_A.length - 1) hi_ts (by omega) (by omega))
    by_cases hα0 : α = 0
    · by_cases hi0 : i = 0
      · exact Or.inl (Or.inl ⟨hi0, hα0⟩)
      · right
        refine ⟨?_, hq_ub⟩
        have hgt : t_in < ts_A[i]'hi0_ts := by
          rw [← hts_0]; exact hpw_get 0 i (by omega) hi0_ts (by omega)
        have htm_eq : t_m = ts_A[i]'hi0_ts := by dsimp [t_m]; rw [hα0]; ring
        rw [hq_eq, htm_eq]
        exact (hγ_al_int _ ⟨hgt, lt_of_lt_of_le hti_lt hti1_le⟩).1
    · by_cases hα1 : α = 1
      · by_cases hiL : i + 1 = A.length - 1
        · exact Or.inl (Or.inr ⟨hiL, hα1⟩)
        · right
          refine ⟨?_, hq_ub⟩
          have hlt_out : ts_A[i + 1]'hi_ts < t_out := by
            rw [← hts_last]
            exact hpw_get (i + 1) (ts_A.length - 1) hi_ts (by omega) (by omega)
          have htm_eq : t_m = ts_A[i + 1]'hi_ts := by dsimp [t_m]; rw [hα1]; ring
          rw [hq_eq, htm_eq]
          exact (hγ_al_int _ ⟨lt_of_le_of_lt hti_ge hti_lt, hlt_out⟩).1
      · right
        have hα_pos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα0)
        have hα_lt1 : α < 1 := lt_of_le_of_ne hα.2 hα1
        have hmid := hConvStrict hti_lt ⟨hα_pos, hα_lt1⟩
        have htm_in : t_m ∈ Set.Ioo t_in t_out :=
          ⟨lt_of_le_of_lt hti_ge hmid.1, lt_of_lt_of_le hmid.2 hti1_le⟩
        refine ⟨?_, hq_ub⟩
        rw [hq_eq]
        exact (hγ_al_int t_m htm_in).1

  
  let D : Set (ℝ × ℝ) := jordanDisk2D A
  have hSeg_sub_D : segment ℝ p₀ p_L ⊆ D := by
    intro s hs
    have hs' : s ∈ segment ℝ (Φ_align (γ t_in)) (Φ_align (γ t_out)) := hs
    rw [← hD_x0] at hs'
    exact hs'.1

  obtain ⟨x_D, d_forbid, y_min0, y_max0, ε_y, r_tol,
      hx_D_lt1, hD_le_xD, hd_forbid_pos, hd_forbid_sep,
      hy_min0_eq, hy_max0_eq, hy_diff_eq, hy_span_pos, hy_span_lt1',
      hε_y_pos, hε_y_le1, hε_y_le2, hy_lo_lt_box, hy_box_lt_hi,
      hr_tol_pos, hr_tol_le_ε, hr_tol_le_d⟩ :
      ∃ x_D d_forbid y_min0 y_max0 ε_y r_tol : ℝ,
        x_D < 1 ∧ (∀ p ∈ D, p.1 ≤ x_D) ∧
        0 < d_forbid ∧ (∀ p ∈ D, ∀ r ∈ K_forbid, d_forbid ≤ ‖p - r‖) ∧
        y_min0 = min p₀.2 p_L.2 ∧ y_max0 = max p₀.2 p_L.2 ∧
        y_max0 - y_min0 = |p_L.2 - p₀.2| ∧
        0 < y_max0 - y_min0 ∧ y_max0 - y_min0 < 1 ∧
        0 < ε_y ∧ ε_y ≤ (y_max0 - y_min0) / 4 ∧ ε_y ≤ (1 - (y_max0 - y_min0)) / 4 ∧
        y_lo < y_min0 - ε_y ∧ y_max0 + ε_y < y_hi ∧
        0 < r_tol ∧ r_tol ≤ ε_y ∧ r_tol ≤ d_forbid / 2 := by
    have hp₀_D : p₀ ∈ D := hSeg_sub_D (left_mem_segment ℝ p₀ p_L)
    have hpL_D : p_L ∈ D := hSeg_sub_D (right_mem_segment ℝ p₀ p_L)
    have hD_ne : D.Nonempty := ⟨p₀, hp₀_D⟩
    have hp₀_y : p₀.2 ∈ Set.Ioo y_lo y_hi := (hD_strip hp₀_D).2
    have hpL_y : p_L.2 ∈ Set.Ioo y_lo y_hi := (hD_strip hpL_D).2
    obtain ⟨p_max, hp_max_D, hp_max⟩ :=
      hComp_D.exists_isMaxOn hD_ne continuous_fst.continuousOn
    have hEx_d : ∃ d_f : ℝ, 0 < d_f ∧ ∀ p ∈ D, ∀ r ∈ K_forbid, d_f ≤ ‖p - r‖ := by
      by_cases hK_ne : K_forbid.Nonempty
      · obtain ⟨⟨d₀, r₀⟩, ⟨hd₀, hr₀⟩, hmin⟩ :=
          (hComp_D.prod hComp_K).exists_isMinOn (hD_ne.prod hK_ne) continuous_dist.continuousOn
        have hne_dr : d₀ ≠ r₀ := fun hEq => Set.disjoint_left.mp hDisj_DK hd₀ (hEq ▸ hr₀)
        refine ⟨dist d₀ r₀, dist_pos.mpr hne_dr, fun p hp r hr => ?_⟩
        rw [← dist_eq_norm]
        exact isMinOn_iff.mp hmin (p, r) ⟨hp, hr⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
        refine ⟨1, zero_lt_one, fun _ _ _ hr => ?_⟩
        rw [hK_ne] at hr
        exact False.elim hr
    obtain ⟨d_f, hd_f_pos, hd_f_sep⟩ := hEx_d
    let ym0 : ℝ := min p₀.2 p_L.2
    let yM0 : ℝ := max p₀.2 p_L.2
    have hydiff : yM0 - ym0 = |p_L.2 - p₀.2| := by
      dsimp only [ym0, yM0]
      rcases le_total p₀.2 p_L.2 with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (by linarith only [h])]
      · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (by linarith only [h])]; ring
    have hysp_pos : 0 < yM0 - ym0 := by
      rw [hydiff]; exact abs_pos.mpr (sub_ne_zero.mpr hp_yne.symm)
    have hysp_lt1 : yM0 - ym0 < 1 := by rw [hydiff]; exact hp_yspan
    have hylo_m : y_lo < ym0 := lt_min hp₀_y.1 hpL_y.1
    have hyM_hi : yM0 < y_hi := max_lt hp₀_y.2 hpL_y.2
    let ε0 : ℝ :=
      min (min ((yM0 - ym0) / 4) ((1 - (yM0 - ym0)) / 4))
          (min ((ym0 - y_lo) / 2) ((y_hi - yM0) / 2))
    have hε0_pos : 0 < ε0 :=
      lt_min (lt_min (by linarith only [hysp_pos]) (by linarith only [hysp_lt1]))
             (lt_min (by linarith only [hylo_m]) (by linarith only [hyM_hi]))
    have hε1 : ε0 ≤ (yM0 - ym0) / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε2 : ε0 ≤ (1 - (yM0 - ym0)) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε3 : ε0 ≤ (ym0 - y_lo) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε4 : ε0 ≤ (y_hi - yM0) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    let rt0 : ℝ := min ε0 (d_f / 2)
    exact ⟨p_max.1, d_f, ym0, yM0, ε0, rt0,
      (hD_x hp_max_D).2, isMaxOn_iff.mp hp_max, hd_f_pos, hd_f_sep,
      rfl, rfl, hydiff, hysp_pos, hysp_lt1,
      hε0_pos, hε1, hε2,
      by linarith only [hylo_m, hε3], by linarith only [hyM_hi, hε4],
      lt_min hε0_pos (by linarith only [hd_f_pos]), min_le_left _ _, min_le_right _ _⟩

  
  obtain ⟨δ, a_in, b_out,
      hδ_pos, hδ_lt_18, hx_A_lt_1m4δ, hD_lt_1m4δ,
      ha_in_gt, ha_in_lt, hb_out_gt, hb_out_lt,
      hEin_x, hEout_x, hEin_dist, hEout_dist,
      hCollar_outer, hCollar_seg_in, hCollar_seg_out⟩ :
      ∃ δ a_in b_out : ℝ,
        0 < δ ∧ δ < 1 / 8 ∧ x_A < 1 - 4 * δ ∧ (∀ p ∈ D, p.1 < 1 - 4 * δ) ∧
        t_a0 < a_in ∧ a_in < t_in ∧ t_out < b_out ∧ b_out < t_b0 ∧
        (γ_al a_in).1 = -2 * δ ∧ (γ_al b_out).1 = -2 * δ ∧
        ‖γ_al a_in - p₀‖ < r_tol ∧ ‖γ_al b_out - p_L‖ < r_tol ∧
        (∀ t ∈ Set.Ioo t_a0 a_in ∪ Set.Ioo b_out t_b0, (γ_al t).1 < -2 * δ) ∧
        (∀ t ∈ Set.Icc a_in t_in, γ_al t ∈ segment ℝ (γ_al a_in) p₀) ∧
        (∀ t ∈ Set.Icc t_out b_out, γ_al t ∈ segment ℝ p_L (γ_al b_out)) := by
    let x_a0 : ℝ := -(γ_al t_a0).1
    let x_b0 : ℝ := -(γ_al t_b0).1
    have hx_a0_pos : 0 < x_a0 := by dsimp [x_a0]; linarith only [hγ_al_a0_neg]
    have hx_b0_pos : 0 < x_b0 := by dsimp [x_b0]; linarith only [hγ_al_b0_neg]
    have hna0 : 0 ≤ ‖γ_al t_a0 - p₀‖ := norm_nonneg _
    have hnb0 : 0 ≤ ‖γ_al t_b0 - p_L‖ := norm_nonneg _
    have hden_in_pos : 0 < 2 * (‖γ_al t_a0 - p₀‖ + 1) := by linarith only [hna0]
    have hden_out_pos : 0 < 2 * (‖γ_al t_b0 - p_L‖ + 1) := by linarith only [hnb0]
    let δ_col : ℝ :=
      min (min (x_a0 / 4) (x_b0 / 4))
          (min (r_tol * x_a0 / (2 * (‖γ_al t_a0 - p₀‖ + 1)))
               (r_tol * x_b0 / (2 * (‖γ_al t_b0 - p_L‖ + 1))))
    have hδ_col_pos : 0 < δ_col :=
      lt_min (lt_min (by linarith only [hx_a0_pos]) (by linarith only [hx_b0_pos]))
        (lt_min (div_pos (mul_pos hr_tol_pos hx_a0_pos) hden_in_pos)
                (div_pos (mul_pos hr_tol_pos hx_b0_pos) hden_out_pos))
    let δ_geom : ℝ := min (1 / 16) ((1 - x_D) / 8)
    have hδ_geom_pos : 0 < δ_geom := lt_min (by norm_num) (by linarith only [hx_D_lt1])
    let m_all : ℝ := min δ_geom (min δ_col ((1 - x_A) / 8))
    have hm_all_pos : 0 < m_all :=
      lt_min hδ_geom_pos (lt_min hδ_col_pos (by linarith only [hx_A_lt1]))
    let δ0 : ℝ := m_all / 2
    have hδ0_pos : 0 < δ0 := by dsimp [δ0]; linarith only [hm_all_pos]
    have hδ0_lt_geom : δ0 < δ_geom := by
      have hle : m_all ≤ δ_geom := min_le_left _ _
      dsimp [δ0]; linarith only [hm_all_pos, hle]
    have hδ0_lt_col : δ0 < δ_col := by
      have hle : m_all ≤ δ_col := le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp [δ0]; linarith only [hm_all_pos, hle]
    have hδ0_lt_xA : δ0 < (1 - x_A) / 8 := by
      have hle : m_all ≤ (1 - x_A) / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp [δ0]; linarith only [hm_all_pos, hle]
    have hδ0_lt_18 : δ0 < 1 / 8 := by
      have hle : δ_geom ≤ 1 / 16 := min_le_left _ _
      linarith only [hδ0_lt_geom, hle]
    have hD_lt : ∀ p ∈ D, p.1 < 1 - 4 * δ0 := by
      have hle : δ_geom ≤ (1 - x_D) / 8 := min_le_right _ _
      intro p hp
      have hpx := hD_le_xD p hp
      linarith only [hpx, hδ0_lt_geom, hle, hδ0_pos]
    let u_in : ℝ := 2 * δ0 / x_a0
    let u_out : ℝ := 2 * δ0 / x_b0
    have hδ0_lt_xa0 : δ0 < x_a0 / 4 :=
      lt_of_lt_of_le hδ0_lt_col (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ0_lt_xb0 : δ0 < x_b0 / 4 :=
      lt_of_lt_of_le hδ0_lt_col (le_trans (min_le_left _ _) (min_le_right _ _))
    have hu_in_pos : 0 < u_in := div_pos (by linarith only [hδ0_pos]) hx_a0_pos
    have hu_in_lt1 : u_in < 1 := (div_lt_one hx_a0_pos).mpr (by linarith only [hδ0_lt_xa0, hx_a0_pos])
    have hu_out_pos : 0 < u_out := div_pos (by linarith only [hδ0_pos]) hx_b0_pos
    have hu_out_lt1 : u_out < 1 := (div_lt_one hx_b0_pos).mpr (by linarith only [hδ0_lt_xb0, hx_b0_pos])
    let a0_in : ℝ := (1 - (1 - u_in)) * t_a0 + (1 - u_in) * t_in
    let b0_out : ℝ := (1 - u_out) * t_out + u_out * t_b0
    have ha_bounds := hConvStrict (α := 1 - u_in) hta0_lt_in
      ⟨by linarith only [hu_in_lt1], by linarith only [hu_in_pos]⟩
    have hb_bounds := hConvStrict (α := u_out) htout_lt_b0 ⟨hu_out_pos, hu_out_lt1⟩
    have hEin_eq : γ_al a0_in = u_in • γ_al t_a0 + (1 - u_in) • p₀ := by
      have h := hγ_al_aff_in (1 - u_in) ⟨by linarith only [hu_in_lt1], by linarith only [hu_in_pos]⟩
      simpa [a0_in, p₀] using h
    have hEout_eq : γ_al b0_out = (1 - u_out) • p_L + u_out • γ_al t_b0 :=
      hγ_al_aff_out u_out ⟨le_of_lt hu_out_pos, le_of_lt hu_out_lt1⟩
    have hEin_x0 : (γ_al a0_in).1 = -2 * δ0 := by
      rw [hEin_eq]
      change u_in * (γ_al t_a0).1 + (1 - u_in) * p₀.1 = -2 * δ0
      have h1 : (γ_al t_a0).1 = -x_a0 := by dsimp [x_a0]; ring
      rw [h1, hp₀_x]; dsimp [u_in]; field_simp [ne_of_gt hx_a0_pos]; ring
    have hEout_x0 : (γ_al b0_out).1 = -2 * δ0 := by
      rw [hEout_eq]
      change (1 - u_out) * p_L.1 + u_out * (γ_al t_b0).1 = -2 * δ0
      have h1 : (γ_al t_b0).1 = -x_b0 := by dsimp [x_b0]; ring
      rw [hpL_x, h1]; dsimp [u_out]; field_simp [ne_of_gt hx_b0_pos]; ring
    have hEin_d0 : ‖γ_al a0_in - p₀‖ < r_tol := by
      have hdiff : γ_al a0_in - p₀ = u_in • (γ_al t_a0 - p₀) := by
        rw [hEin_eq]; ext <;> simp <;> ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hu_in_pos)]
      have hlt_col : δ0 < r_tol * x_a0 / (2 * (‖γ_al t_a0 - p₀‖ + 1)) :=
        lt_of_lt_of_le hδ0_lt_col (le_trans (min_le_right _ _) (min_le_left _ _))
      have hprod : δ0 * (2 * (‖γ_al t_a0 - p₀‖ + 1)) < r_tol * x_a0 :=
        (lt_div_iff₀ hden_in_pos).mp hlt_col
      have hu_prod : u_in * (‖γ_al t_a0 - p₀‖ + 1) < r_tol := by
        dsimp [u_in]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hx_a0_pos]
        linarith only [hprod]
      have hlt1 : u_in * ‖γ_al t_a0 - p₀‖ < u_in * (‖γ_al t_a0 - p₀‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith only []) hu_in_pos
      exact lt_trans hlt1 hu_prod
    have hEout_d0 : ‖γ_al b0_out - p_L‖ < r_tol := by
      have hdiff : γ_al b0_out - p_L = u_out • (γ_al t_b0 - p_L) := by
        rw [hEout_eq]; ext <;> simp <;> ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hu_out_pos)]
      have hlt_col : δ0 < r_tol * x_b0 / (2 * (‖γ_al t_b0 - p_L‖ + 1)) :=
        lt_of_lt_of_le hδ0_lt_col (le_trans (min_le_right _ _) (min_le_right _ _))
      have hprod : δ0 * (2 * (‖γ_al t_b0 - p_L‖ + 1)) < r_tol * x_b0 :=
        (lt_div_iff₀ hden_out_pos).mp hlt_col
      have hu_prod : u_out * (‖γ_al t_b0 - p_L‖ + 1) < r_tol := by
        dsimp [u_out]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hx_b0_pos]
        linarith only [hprod]
      have hlt1 : u_out * ‖γ_al t_b0 - p_L‖ < u_out * (‖γ_al t_b0 - p_L‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith only []) hu_out_pos
      exact lt_trans hlt1 hu_prod
    refine ⟨δ0, a0_in, b0_out, hδ0_pos, hδ0_lt_18,
      by linarith only [hδ0_lt_xA, hδ0_pos], hD_lt,
      ha_bounds.1, ha_bounds.2, hb_bounds.1, hb_bounds.2,
      hEin_x0, hEout_x0, hEin_d0, hEout_d0, ?_, ?_, ?_⟩
    · rintro t (⟨ht1, ht2⟩ | ⟨ht1, ht2⟩)
      · let α : ℝ := (t - t_a0) / (t_in - t_a0)
        have hden : 0 < t_in - t_a0 := by linarith only [hta0_lt_in]
        have ha_lt_in : a0_in < t_in := ha_bounds.2
        have hα0 : 0 < α := div_pos (by linarith only [ht1]) hden
        have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith only [ht2, ha_lt_in])
        have ht_eq : (1 - α) * t_a0 + α * t_in = t := by
          dsimp [α]; field_simp [ne_of_gt hden]; ring
        have hu_lt : u_in < 1 - α := by
          have h1 : (1 - α) * (t_in - t_a0) = t_in - t := by
            dsimp [α]; field_simp [ne_of_gt hden]; ring
          have h2 : u_in * (t_in - t_a0) = t_in - a0_in := by dsimp [a0_in]; ring
          exact lt_of_mul_lt_mul_right (by linarith only [h1, h2, ht2]) (le_of_lt hden)
        have hval := hγ_al_aff_in α ⟨le_of_lt hα0, le_of_lt hα1⟩
        rw [ht_eq] at hval
        have hx_eq : (γ_al t).1 = -((1 - α) * x_a0) := by
          rw [hval]
          change (1 - α) * (γ_al t_a0).1 + α * p₀.1 = -((1 - α) * x_a0)
          rw [hp₀_x]; dsimp [x_a0]; ring
        have hu_x : u_in * x_a0 = 2 * δ0 := by
          dsimp [u_in]; field_simp [ne_of_gt hx_a0_pos]
        have hmul_lt : 2 * δ0 < (1 - α) * x_a0 := by
          rw [← hu_x]; exact mul_lt_mul_of_pos_right hu_lt hx_a0_pos
        linarith only [hx_eq, hmul_lt]
      · let α : ℝ := (t - t_out) / (t_b0 - t_out)
        have hden : 0 < t_b0 - t_out := by linarith only [htout_lt_b0]
        have hgt_out : t_out < b0_out := hb_bounds.1
        have hα0 : 0 < α := div_pos (by linarith only [ht1, hgt_out]) hden
        have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith only [ht2])
        have ht_eq : (1 - α) * t_out + α * t_b0 = t := by
          dsimp [α]; field_simp [ne_of_gt hden]; ring
        have hu_lt : u_out < α := by
          have h1 : α * (t_b0 - t_out) = t - t_out := by
            dsimp [α]; field_simp [ne_of_gt hden]
          have h2 : u_out * (t_b0 - t_out) = b0_out - t_out := by dsimp [b0_out]; ring
          exact lt_of_mul_lt_mul_right (by linarith only [h1, h2, ht1]) (le_of_lt hden)
        have hval := hγ_al_aff_out α ⟨le_of_lt hα0, le_of_lt hα1⟩
        rw [ht_eq] at hval
        have hx_eq : (γ_al t).1 = -(α * x_b0) := by
          rw [hval]
          change (1 - α) * p_L.1 + α * (γ_al t_b0).1 = -(α * x_b0)
          rw [hpL_x]; dsimp [x_b0]; ring
        have hu_x : u_out * x_b0 = 2 * δ0 := by
          dsimp [u_out]; field_simp [ne_of_gt hx_b0_pos]
        have hmul_lt : 2 * δ0 < α * x_b0 := by
          rw [← hu_x]; exact mul_lt_mul_of_pos_right hu_lt hx_b0_pos
        linarith only [hx_eq, hmul_lt]
    · intro t ht
      have ha_lt_in : a0_in < t_in := ha_bounds.2
      let β : ℝ := (t - a0_in) / (t_in - a0_in)
      have hden : 0 < t_in - a0_in := by linarith only [ha_lt_in]
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith only [ht.1]) (le_of_lt hden),
         (div_le_one hden).mpr (by linarith only [ht.2])⟩
      let θ : ℝ := (1 - β) * (1 - u_in) + β * 1
      have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
        hConvIcc01 ⟨by linarith only [hu_in_lt1], by linarith only [hu_in_pos]⟩
          ⟨zero_le_one, le_rfl⟩ hβ
      have ht_eq : (1 - θ) * t_a0 + θ * t_in = t := by
        have hb_eq : (1 - β) * a0_in + β * t_in = t := by
          dsimp [β]; field_simp [ne_of_gt hden]; ring
        calc (1 - θ) * t_a0 + θ * t_in = (1 - β) * a0_in + β * t_in := by dsimp [θ, a0_in]; ring
          _ = t := hb_eq
      rw [segment_eq_image]
      refine ⟨β, hβ, ?_⟩
      have hval := hγ_al_aff_in θ hθ
      rw [ht_eq] at hval
      rw [hval, hEin_eq]
      ext <;> simp [θ] <;> ring
    · intro t ht
      have hgt_out : t_out < b0_out := hb_bounds.1
      let β : ℝ := (t - t_out) / (b0_out - t_out)
      have hden : 0 < b0_out - t_out := by linarith only [hgt_out]
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith only [ht.1]) (le_of_lt hden),
         (div_le_one hden).mpr (by linarith only [ht.2])⟩
      let θ : ℝ := (1 - β) * 0 + β * u_out
      have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
        hConvIcc01 ⟨le_rfl, zero_le_one⟩ ⟨le_of_lt hu_out_pos, le_of_lt hu_out_lt1⟩ hβ
      have ht_eq : (1 - θ) * t_out + θ * t_b0 = t := by
        have hb_eq : (1 - β) * t_out + β * b0_out = t := by
          dsimp [β]; field_simp [ne_of_gt hden]; ring
        calc (1 - θ) * t_out + θ * t_b0 = (1 - β) * t_out + β * b0_out := by dsimp [θ, b0_out]; ring
          _ = t := hb_eq
      rw [segment_eq_image]
      refine ⟨β, hβ, ?_⟩
      have hval := hγ_al_aff_out θ hθ
      rw [ht_eq] at hval
      rw [hval, hEout_eq]
      ext <;> simp [θ] <;> ring

  
  let E_in : ℝ × ℝ := γ_al a_in
  let E_out : ℝ × ℝ := γ_al b_out
  have hEin_y_diff : |E_in.2 - p₀.2| < ε_y := by
    have hle : |E_in.2 - p₀.2| ≤ ‖E_in - p₀‖ := by
      rw [Prod.norm_def]
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using le_max_right ‖(E_in - p₀).1‖ ‖(E_in - p₀).2‖
    linarith only [hle, hEin_dist, hr_tol_le_ε]
  have hEout_y_diff : |E_out.2 - p_L.2| < ε_y := by
    have hle : |E_out.2 - p_L.2| ≤ ‖E_out - p_L‖ := by
      rw [Prod.norm_def]
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using le_max_right ‖(E_out - p_L).1‖ ‖(E_out - p_L).2‖
    linarith only [hle, hEout_dist, hr_tol_le_ε]
  rcases abs_lt.mp hEin_y_diff with ⟨hEin_y_lo, hEin_y_hi⟩
  rcases abs_lt.mp hEout_y_diff with ⟨hEout_y_lo, hEout_y_hi⟩

  have hE_yspan : |E_out.2 - E_in.2| < 1 := by
    rcases abs_le.mp (le_of_eq hy_diff_eq.symm) with ⟨hd_lo, hd_hi⟩
    exact abs_lt.mpr ⟨by linarith only [hd_lo, hEin_y_hi, hEout_y_lo, hε_y_le2, hy_span_lt1'],
                      by linarith only [hd_hi, hEin_y_lo, hEout_y_hi, hε_y_le2, hy_span_lt1']⟩

  have hE_ord_up : p₀.2 < p_L.2 → E_in.2 < E_out.2 := by
    intro hlt
    have hmin_eq : y_min0 = p₀.2 := hy_min0_eq.trans (min_eq_left (le_of_lt hlt))
    have hmax_eq : y_max0 = p_L.2 := hy_max0_eq.trans (max_eq_right (le_of_lt hlt))
    linarith only [hmin_eq, hmax_eq, hEin_y_hi, hEout_y_lo, hε_y_le1, hlt]

  have hE_ord_dn : p_L.2 < p₀.2 → E_out.2 < E_in.2 := by
    intro hlt
    have hmin_eq : y_min0 = p_L.2 := hy_min0_eq.trans (min_eq_right (le_of_lt hlt))
    have hmax_eq : y_max0 = p₀.2 := hy_max0_eq.trans (max_eq_left (le_of_lt hlt))
    linarith only [hmin_eq, hmax_eq, hEin_y_lo, hEout_y_hi, hε_y_le1, hlt]

  have hSeg_neg_x : ∀ α ∈ Set.Ico (0 : ℝ) 1,
      ((1 - α) • E_in + α • p₀).1 < 0 ∧ ((1 - α) • E_out + α • p_L).1 < 0 := by
    intro α ⟨_, hα1⟩
    have hpos : 0 < (1 - α) * (2 * δ) :=
      mul_pos (by linarith only [hα1]) (by linarith only [hδ_pos])
    constructor
    · change (1 - α) * E_in.1 + α * p₀.1 < 0
      have heq : (1 - α) * E_in.1 + α * p₀.1 = -((1 - α) * (2 * δ)) := by
        rw [hEin_x, hp₀_x]; ring
      linarith only [heq, hpos]
    · change (1 - α) * E_out.1 + α * p_L.1 < 0
      have heq : (1 - α) * E_out.1 + α * p_L.1 = -((1 - α) * (2 * δ)) := by
        rw [hEout_x, hpL_x]; ring
      linarith only [heq, hpos]

  have hSeg_disj : Disjoint (segment ℝ E_in p₀) (segment ℝ p_L E_out) := by
    rw [Set.disjoint_left]
    intro q hq1 hq2
    rw [segment_eq_image] at hq1 hq2
    rcases hq1 with ⟨α₁, hα₁, rfl⟩
    rcases hq2 with ⟨α₂, hα₂, hEq⟩
    have hEq2 : (1 - α₁) * E_in.2 + α₁ * p₀.2 = (1 - α₂) * p_L.2 + α₂ * E_out.2 := by
      simpa using (congrArg Prod.snd hEq).symm
    have h1_abs : |((1 - α₁) * E_in.2 + α₁ * p₀.2) - p₀.2| ≤ ε_y := by
      rw [show ((1 - α₁) * E_in.2 + α₁ * p₀.2) - p₀.2 = (1 - α₁) * (E_in.2 - p₀.2) by ring]
      exact hScaleAbs (by linarith only [hα₁.2]) (by linarith only [hα₁.1])
        (le_of_lt hε_y_pos) (le_of_lt hEin_y_diff)
    have h2_abs : |((1 - α₂) * p_L.2 + α₂ * E_out.2) - p_L.2| ≤ ε_y := by
      rw [show ((1 - α₂) * p_L.2 + α₂ * E_out.2) - p_L.2 = α₂ * (E_out.2 - p_L.2) by ring]
      exact hScaleAbs hα₂.1 hα₂.2 (le_of_lt hε_y_pos) (le_of_lt hEout_y_diff)
    rcases abs_le.mp h1_abs with ⟨hq1_lo, hq1_hi⟩
    rcases abs_le.mp h2_abs with ⟨hq2_lo, hq2_hi⟩
    have habs_le : |p_L.2 - p₀.2| ≤ 2 * ε_y :=
      abs_le.mpr ⟨by linarith only [hEq2, hq1_lo, hq2_hi],
                  by linarith only [hEq2, hq1_hi, hq2_lo]⟩
    rw [← hy_diff_eq] at habs_le
    linarith only [habs_le, hε_y_le1, hy_span_pos]

  let T_left : Set (ℝ × ℝ) := convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ))
  let B_T : Set (ℝ × ℝ) := Set.Icc (-2 * δ) 0 ×ˢ Set.Icc (y_min0 - ε_y) (y_max0 + ε_y)
  have hConv_BT : Convex ℝ B_T :=
    (convex_Icc (-2 * δ) 0).prod (convex_Icc (y_min0 - ε_y) (y_max0 + ε_y))
  have hGen_BT : ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ)) ⊆ B_T := by
    have hp0_ge : y_min0 ≤ p₀.2 := hy_min0_eq ▸ min_le_left _ _
    have hp0_le : p₀.2 ≤ y_max0 := hy_max0_eq ▸ le_max_left _ _
    have hpL_ge : y_min0 ≤ p_L.2 := hy_min0_eq ▸ min_le_right _ _
    have hpL_le : p_L.2 ≤ y_max0 := hy_max0_eq ▸ le_max_right _ _
    rintro q (rfl | rfl | rfl | rfl)
    · exact ⟨⟨by linarith only [hEin_x], by linarith only [hEin_x, hδ_pos]⟩,
             ⟨by linarith only [hp0_ge, hEin_y_lo], by linarith only [hp0_le, hEin_y_hi, hε_y_pos]⟩⟩
    · exact ⟨⟨by linarith only [hp₀_x, hδ_pos], by linarith only [hp₀_x]⟩,
             ⟨by linarith only [hp0_ge, hε_y_pos], by linarith only [hp0_le, hε_y_pos]⟩⟩
    · exact ⟨⟨by linarith only [hpL_x, hδ_pos], by linarith only [hpL_x]⟩,
             ⟨by linarith only [hpL_ge, hε_y_pos], by linarith only [hpL_le, hε_y_pos]⟩⟩
    · exact ⟨⟨by linarith only [hEout_x], by linarith only [hEout_x, hδ_pos]⟩,
             ⟨by linarith only [hpL_ge, hEout_y_lo], by linarith only [hpL_le, hEout_y_hi, hε_y_pos]⟩⟩
  have hT_sub_BT : T_left ⊆ B_T := convexHull_min hGen_BT hConv_BT
  have hSeg_sub_T : segment ℝ p₀ p_L ⊆ T_left :=
    (convex_convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ))).segment_subset
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))

  let U_tube : Set (ℝ × ℝ) := {q : ℝ × ℝ | ∃ s ∈ segment ℝ p₀ p_L, ‖q - s‖ ≤ d_forbid / 2}
  have hConv_Utube : Convex ℝ U_tube := by
    rintro q₁ ⟨s₁, hs₁, hq₁⟩ q₂ ⟨s₂, hs₂, hq₂⟩ a b ha hb hab
    refine ⟨a • s₁ + b • s₂, convex_segment p₀ p_L hs₁ hs₂ ha hb hab, ?_⟩
    have hEq : (a • q₁ + b • q₂) - (a • s₁ + b • s₂) = a • (q₁ - s₁) + b • (q₂ - s₂) := by
      ext <;> simp <;> ring
    rw [hEq]
    calc ‖a • (q₁ - s₁) + b • (q₂ - s₂)‖
        ≤ ‖a • (q₁ - s₁)‖ + ‖b • (q₂ - s₂)‖ := norm_add_le _ _
      _ = a * ‖q₁ - s₁‖ + b * ‖q₂ - s₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (d_forbid / 2) + b * (d_forbid / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
      _ = (a + b) * (d_forbid / 2) := by ring
      _ = d_forbid / 2 := by rw [hab, one_mul]
  have hGen_Utube : ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ)) ⊆ U_tube := by
    rintro q (rfl | rfl | rfl | rfl)
    · exact ⟨p₀, left_mem_segment ℝ p₀ p_L, by linarith only [hEin_dist, hr_tol_le_d]⟩
    · exact ⟨p₀, left_mem_segment ℝ p₀ p_L, by simp; linarith only [hd_forbid_pos]⟩
    · exact ⟨p_L, right_mem_segment ℝ p₀ p_L, by simp; linarith only [hd_forbid_pos]⟩
    · exact ⟨p_L, right_mem_segment ℝ p₀ p_L, by linarith only [hEout_dist, hr_tol_le_d]⟩
  have hT_sub_Utube : T_left ⊆ U_tube := convexHull_min hGen_Utube hConv_Utube

  let K_base : Set (ℝ × ℝ) := D ∪ T_left
  let W_open : Set (ℝ × ℝ) := (Set.univ ×ˢ Set.Ioo y_lo y_hi) \ K_forbid
  have hOpen_W : IsOpen W_open := (isOpen_univ.prod isOpen_Ioo).sdiff hComp_K.isClosed
  have hKbase_sub_W : K_base ⊆ W_open := by
    rintro q (hqD | hqT)
    · exact ⟨hD_strip hqD, fun hqK => Set.disjoint_left.mp hDisj_DK hqD hqK⟩
    · refine ⟨⟨trivial, ?_⟩, fun hqK => ?_⟩
      · have hqB := (hT_sub_BT hqT).2
        exact ⟨by linarith only [hqB.1, hy_lo_lt_box], by linarith only [hqB.2, hy_box_lt_hi]⟩
      · obtain ⟨s, hs_seg, hqs_le⟩ := hT_sub_Utube hqT
        have hs_D : s ∈ D := hSeg_sub_D hs_seg
        have hsep : d_forbid ≤ ‖q - s‖ := by
          rw [norm_sub_rev]
          exact hd_forbid_sep s hs_D q hqK
        linarith only [hqs_le, hsep, hd_forbid_pos]

  have hKbase_disj_Z2 : ∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
      Disjoint K_base ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' K_base) := by
    have hKbase_x : ∀ u ∈ K_base, -2 * δ ≤ u.1 ∧ u.1 ≤ 1 - 4 * δ := by
      rintro u (huD | huT)
      · have hud1 := (hD_x huD).1
        exact ⟨by linarith only [hud1, hδ_pos], le_of_lt (hD_lt_1m4δ u huD)⟩
      · have huB := (hT_sub_BT huT).1
        exact ⟨huB.1, by linarith only [huB.2, hδ_lt_18]⟩
    intro k n hkn
    rw [Set.disjoint_left]
    rintro r hr ⟨q, hq, hr_eq⟩
    have hr1 : r.1 = q.1 + (k : ℝ) := (congrArg Prod.fst hr_eq).symm
    have hr2 : r.2 = q.2 + (n : ℝ) := (congrArg Prod.snd hr_eq).symm
    by_cases hk : k = 0
    · subst hk
      have hn : n ≠ 0 := hkn.resolve_left (not_not.mpr rfl)
      simp only [Int.cast_zero, add_zero] at hr1
      have hBT_no_n : r ∈ B_T → q ∈ B_T → False := by
        intro hrB hqB
        have hr_y := hrB.2
        have hq_y := hqB.2
        have hn_lo : (-1 : ℝ) < (n : ℝ) :=
          by linarith only [hr2, hr_y.1, hq_y.2, hε_y_le2, hy_span_lt1']
        have hn_hi : (n : ℝ) < 1 :=
          by linarith only [hr2, hr_y.2, hq_y.1, hε_y_le2, hy_span_lt1']
        have hnz_lo : (-1 : ℤ) < n := by exact_mod_cast hn_lo
        have hnz_hi : n < 1 := by exact_mod_cast hn_hi
        exact hn (by omega)
      rcases hr with hrD | hrT <;> rcases hq with hqD | hqT
      · exact Set.disjoint_left.mp (hD_disj 0 n (Or.inr hn)) hrD ⟨q, hqD, hr_eq⟩
      · have hr_x0 : r.1 = 0 := le_antisymm (by rw [hr1]; exact (hT_sub_BT hqT).1.2) (hD_x hrD).1
        have hr_seg : r ∈ segment ℝ p₀ p_L := by
          change r ∈ segment ℝ (Φ_align (γ t_in)) (Φ_align (γ t_out))
          rw [← hD_x0]
          exact ⟨hrD, hr_x0⟩
        exact hBT_no_n (hT_sub_BT (hSeg_sub_T hr_seg)) (hT_sub_BT hqT)
      · have hq_x0 : q.1 = 0 := le_antisymm (by rw [← hr1]; exact (hT_sub_BT hrT).1.2) (hD_x hqD).1
        have hq_seg : q ∈ segment ℝ p₀ p_L := by
          change q ∈ segment ℝ (Φ_align (γ t_in)) (Φ_align (γ t_out))
          rw [← hD_x0]
          exact ⟨hqD, hq_x0⟩
        exact hBT_no_n (hT_sub_BT hrT) (hT_sub_BT (hSeg_sub_T hq_seg))
      · exact hBT_no_n (hT_sub_BT hrT) (hT_sub_BT hqT)
    · have hrx := hKbase_x r hr
      have hqx := hKbase_x q hq
      have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith only [hr1, hrx.1, hqx.2, hδ_pos]
      have hk_hi : (k : ℝ) < 1 := by linarith only [hr1, hrx.2, hqx.1, hδ_pos]
      have hkz_lo : (-1 : ℤ) < k := by exact_mod_cast hk_lo
      have hkz_hi : k < 1 := by exact_mod_cast hk_hi
      exact hk (by omega)

  
  obtain ⟨K_supp, Ψ₀, Ψ₀_inv, hComp_Ksupp, hKsupp_W, hKsupp_x, _hKsupp_disj_Z2,
      hHomeo₀, hFix₀, hChain₀⟩ :=
    hMoves.1 A E_in E_out δ W_open hA_len hδ_pos hδ_lt_18 (fun h0 hL => by
      dsimp only
      rw [hA_0 h0, hA_last hL]
      refine ⟨hp₀_x, hpL_x, hp_yne, hp_yspan, hE_yspan, hEin_x, hEout_x,
        hE_ord_up, hE_ord_dn, hA_simple, ?_, hSeg_neg_x, hSeg_disj,
        hKbase_disj_Z2, hOpen_W, hKbase_sub_W⟩
      intro i hi α hα
      rcases hA_edge_x i hi α hα with hEnd | ⟨hq_pos, hq_le⟩
      · exact Or.inl hEnd
      · exact Or.inr ⟨hq_pos, lt_of_le_of_lt hq_le hx_A_lt_1m4δ⟩)

  have hKsupp_y : K_supp ⊆ Set.univ ×ˢ Set.Ioo y_lo y_hi := fun _ hp => (hKsupp_W hp).1
  have hKsupp_disj_forbid : Disjoint K_supp K_forbid :=
    Set.disjoint_left.mpr (fun _ hp hk => (hKsupp_W hp).2 hk)

  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => Φ_align_inv (Ψ₀ (Φ_align p))
  let Ψ_inv : ℝ × ℝ → ℝ × ℝ := fun q => Φ_align_inv (Ψ₀_inv (Φ_align q))

  obtain ⟨⟨hC₀, hC₀_inv, hL₀, hR₀, hEq₀⟩, ⟨H₀, hCH₀, hBijH₀, hEqH₀, hH₀_0, hH₀_1⟩, hPA₀⟩ :=
    hHomeo₀

  have hPA_post_aff : ∀ {u v : ℝ} {σ : ℝ → ℝ × ℝ} (L : ℝ × ℝ → ℝ × ℝ),
      Continuous L →
      (∀ p q : ℝ × ℝ, ∀ α : ℝ, L ((1 - α) • p + α • q) = (1 - α) • L p + α • L q) →
      wt2Is1DPAOn u v σ →
      wt2Is1DPAOn u v (L ∘ σ) := by
    rintro u v σ L hCL hAffL ⟨hCont_σ, ts, hlen, hpw, hh, hl, haff⟩
    refine ⟨hCL.comp_continuousOn hCont_σ, ts, hlen, hpw, hh, hl, fun i hi α hα => ?_⟩
    dsimp only [Function.comp_apply]
    rw [haff i hi α hα, hAffL]

  have hPA_Ψ : wt2IsZ2PAHomeo Ψ Ψ_inv := by
    refine ⟨⟨hCont_Ainv.comp (hC₀.comp hCont_A), hCont_Ainv.comp (hC₀_inv.comp hCont_A),
      fun p => by dsimp only [Ψ, Ψ_inv]; rw [hRight_A, hL₀, hLeft_A],
      fun q => by dsimp only [Ψ, Ψ_inv]; rw [hRight_A, hR₀, hLeft_A],
      fun p k n => by
        dsimp only [Ψ]
        rw [hShift_A, hEq₀ (Φ_align p) (k_s k) (n_s n), hShift_Ainv]⟩,
      ⟨fun tp => Φ_align_inv (H₀ (tp.1, Φ_align tp.2)), ?_, ?_, ?_,
        fun p => by dsimp only; rw [hH₀_0, hLeft_A],
        fun p => by dsimp only [Ψ]; rw [hH₀_1]⟩,
      fun u v σ huv hσ => ?_⟩
    · let step : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun tp => (tp.1, Φ_align tp.2)
      have hCont_step : Continuous step :=
        continuous_fst.prodMk (hCont_A.comp continuous_snd)
      have hMaps_step : Set.MapsTo step (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := fun tp htp => ⟨htp.1, trivial⟩
      exact hCont_Ainv.comp_continuousOn (hCH₀.comp hCont_step.continuousOn hMaps_step)
    · have hBij_A : Function.Bijective Φ_align :=
        ⟨Function.LeftInverse.injective hLeft_A, fun q => ⟨Φ_align_inv q, hRight_A q⟩⟩
      have hBij_Ainv : Function.Bijective Φ_align_inv :=
        ⟨Function.LeftInverse.injective hRight_A, fun p => ⟨Φ_align p, hLeft_A p⟩⟩
      intro t ht
      change Function.Bijective (Φ_align_inv ∘ (fun q : ℝ × ℝ => H₀ (t, q)) ∘ Φ_align)
      exact hBij_Ainv.comp ((hBijH₀ t ht).comp hBij_A)
    · intro t ht p k n
      dsimp only
      rw [hShift_A, hEqH₀ t ht (Φ_align p) (k_s k) (n_s n), hShift_Ainv]
    · change wt2Is1DPAOn u v (Φ_align_inv ∘ (Ψ₀ ∘ (Φ_align ∘ σ)))
      exact hPA_post_aff Φ_align_inv hCont_Ainv hAff_Ainv
        (hPA₀ u v (Φ_align ∘ σ) huv (hPA_post_aff Φ_align hCont_A hAff_A hσ))

  have hΨ_supp_fix : ∀ p : ℝ × ℝ,
      (∀ k n : ℤ, ((Φ_align p).1 - (k : ℝ), (Φ_align p).2 - (n : ℝ)) ∉ K_supp) → Ψ p = p := by
    intro p hp
    dsimp only [Ψ]
    rw [hFix₀ (Φ_align p) hp, hLeft_A]

  have hΨ_strip_fix : ∀ p : ℝ × ℝ,
      (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ p = p := by
    intro p hp_out
    apply hΨ_supp_fix
    intro k n hInK
    have hy_in : (Φ_align p).2 - (n : ℝ) ∈ Set.Ioo y_lo y_hi := (hKsupp_y hInK).2
    rcases hσ_side with rfl | rfl
    · simp only [Φ_align, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte] at hy_in
      exact hp_out n hy_in
    · simp only [Φ_align, show ¬ (0 : ℝ) ≤ -1 by norm_num, ↓reduceIte] at hy_in
      refine hp_out (-n) ?_
      push_cast
      exact ⟨by linarith only [hy_in.2], by linarith only [hy_in.1]⟩

  have h0A : 0 < A.length := by omega
  have hLA : A.length - 1 < A.length := by omega
  obtain ⟨hΨ₀_Ein, hΨ₀_Eout, hΨ₀_chain⟩ := hChain₀ h0A hLA
  rw [hA_0 h0A, hA_last hLA] at hΨ₀_chain

  have hΨ_ain : Ψ (γ a_in) = γ a_in := by
    dsimp only [Ψ]
    change Φ_align_inv (Ψ₀ E_in) = γ a_in
    rw [hΨ₀_Ein]
    exact hLeft_A (γ a_in)

  have hΨ_bout : Ψ (γ b_out) = γ b_out := by
    dsimp only [Ψ]
    change Φ_align_inv (Ψ₀ E_out) = γ b_out
    rw [hΨ₀_Eout]
    exact hLeft_A (γ b_out)

  let m_c : ℤ := if 0 ≤ σ_side then m₀ - 1 else m₀
  have hBand_mc : ∀ t ∈ Set.Icc a_in b_out,
      (Ψ (γ t)).1 ∈ Set.Ioo ((m_c : ℝ) + c_v) ((m_c : ℝ) + 1 + c_v) := by
    let M_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + p₀)
    let M_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + p_L)
    let chainSet : Set (ℝ × ℝ) :=
      segment ℝ E_in p₀ ∪
        (⋃ i : Fin (A.length - 1),
          segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) ∪
        segment ℝ p_L E_out
    have hMin_x : M_in.1 = -δ := by
      change (1 / 2 : ℝ) * (E_in.1 + p₀.1) = -δ
      rw [hEin_x, hp₀_x]; ring
    have hMout_x : M_out.1 = -δ := by
      change (1 / 2 : ℝ) * (E_out.1 + p_L.1) = -δ
      rw [hEout_x, hpL_x]; ring
    have hEin_in_neg : E_in.1 ∈ Set.Ioo (-1 : ℝ) 0 :=
      ⟨by linarith only [hEin_x, hδ_lt_18], by linarith only [hEin_x, hδ_pos]⟩
    have hEout_in_neg : E_out.1 ∈ Set.Ioo (-1 : ℝ) 0 :=
      ⟨by linarith only [hEout_x, hδ_lt_18], by linarith only [hEout_x, hδ_pos]⟩
    have hMin_in_neg : M_in.1 ∈ Set.Ioo (-1 : ℝ) 0 :=
      ⟨by linarith only [hMin_x, hδ_lt_18], by linarith only [hMin_x, hδ_pos]⟩
    have hMout_in_neg : M_out.1 ∈ Set.Ioo (-1 : ℝ) 0 :=
      ⟨by linarith only [hMout_x, hδ_lt_18], by linarith only [hMout_x, hδ_pos]⟩
    have hSeg_in_neg : ∀ {u v q : ℝ × ℝ},
        u.1 ∈ Set.Ioo (-1 : ℝ) 0 → v.1 ∈ Set.Ioo (-1 : ℝ) 0 → q ∈ segment ℝ u v →
        q.1 ∈ Set.Ioo (-1 : ℝ) 0 := by
      intro u v q hu hv hq
      rw [segment_eq_image] at hq
      rcases hq with ⟨α, hα, rfl⟩
      exact hConvIoo hu.1 hu.2 hv.1 hv.2 hα
    intro t ht
    have hγt_chain : γ_al t ∈ chainSet := by
      rcases le_or_gt t t_in with ht_le_in | ht_gt_in
      · exact Or.inl (Or.inl (hCollar_seg_in t ⟨ht.1, ht_le_in⟩))
      · rcases le_or_gt t t_out with ht_le_out | ht_gt_out
        · left; right
          rw [hA_segs]
          exact ⟨t, ⟨le_of_lt ht_gt_in, ht_le_out⟩, rfl⟩
        · exact Or.inr (hCollar_seg_out t ⟨le_of_lt ht_gt_out, ht.2⟩)
    have hq_mem : Ψ₀ (γ_al t) ∈ segment ℝ E_in M_in ∪ segment ℝ M_in M_out ∪ segment ℝ M_out E_out := by
      rw [← hΨ₀_chain]
      exact ⟨γ_al t, hγt_chain, rfl⟩
    have hq_neg : (Ψ₀ (γ_al t)).1 ∈ Set.Ioo (-1 : ℝ) 0 := by
      rcases hq_mem with (h1 | h2) | h3
      · exact hSeg_in_neg hEin_in_neg hMin_in_neg h1
      · exact hSeg_in_neg hMin_in_neg hMout_in_neg h2
      · exact hSeg_in_neg hMout_in_neg hEout_in_neg h3
    dsimp only [Ψ, m_c]
    change (Φ_align_inv (Ψ₀ (γ_al t))).1 ∈ _
    rcases hσ_side with rfl | rfl
    · simp only [Φ_align_inv, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
      push_cast
      exact ⟨by linarith only [hq_neg.1], by linarith only [hq_neg.2]⟩
    · simp only [Φ_align_inv, show ¬ (0 : ℝ) ≤ -1 by norm_num, ↓reduceIte]
      exact ⟨by linarith only [hq_neg.2], by linarith only [hq_neg.1]⟩

  exact ⟨δ, a_in, b_out, K_supp, Ψ, Ψ_inv,
    ⟨hδ_pos, hδ_lt_18⟩, ha_in_gt, ha_in_lt, hb_out_gt, hb_out_lt,
    hComp_Ksupp, hKsupp_x, hKsupp_y, hKsupp_disj_forbid,
    hPA_Ψ, hΨ_strip_fix, hΨ_supp_fix, hΨ_ain, hΨ_bout, hCollar_outer,
    ⟨m_c, hBand_mc⟩⟩


theorem z2_pa_homeo_group_and_base_case_straightening : wt2LocalMoveToolkit →
    (∀ (Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : ℝ × ℝ → ℝ × ℝ),
      wt2IsZ2PAHomeo Ψ₁ Ψ₁_inv →
      wt2IsZ2PAHomeo Ψ₂ Ψ₂_inv →
      wt2IsZ2PAHomeo (Ψ₂ ∘ Ψ₁) (Ψ₁_inv ∘ Ψ₂_inv)) ∧
    (∀ (c_v : ℝ) (β : ℝ → ℝ × ℝ),
      c_v ∈ Set.Ioo (0 : ℝ) 1 →
      wt2Is1DPAOn (1 / 8) (9 / 8) β →
      β (1 / 8) = (0, 1 / 8) →
      β (9 / 8) = (0, 9 / 8) →
      (∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8), (β z).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8)) →
      (∀ z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), ∀ z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
        ∀ k : ℤ, β z₁ = ((β z₂).1 + (k : ℝ), (β z₂).2) → z₁ = z₂ ∧ k = 0) →
      (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), (β z).1 ∈ Set.Ioo (c_v - 1) c_v) →
      ∃ Ψ_v Ψ_v_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_v Ψ_v_inv ∧
        (∀ θ : ℝ, ∀ n : ℤ, Ψ_v (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ))) ∧
        (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), Ψ_v (β z) = (0, z))) ∧
    (∀ (y_lo y_hi y_tgt t_star : ℝ) (Γ : ℝ → ℝ × ℝ),
      y_lo < y_tgt → y_tgt < y_hi → y_hi - y_lo ≤ 1 →
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      Set.InjOn Γ Set.univ →
      wt2Is1DPAOn 0 1 (fun u => Γ (t_star + u)) →
      (∀ θ : ℝ, (Γ θ).2 ∈ Set.Ioo y_lo y_hi) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, (Γ (t_star + u)).1 ∈ Set.Ioo ((Γ t_star).1) ((Γ t_star).1 + 1)) →
      ∃ Ψ_s Ψ_s_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_s Ψ_s_inv ∧
        (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ_s p = p) ∧
        (∀ θ : ℝ, Ψ_s (Γ θ) = (θ, y_tgt))) ∧
    ((∀ β : ℝ → ℝ × ℝ,
        wt2Is1DPAOn (1 / 8) (9 / 8) β →
        β (1 / 8) = (0, 1 / 8) →
        β (9 / 8) = (0, 9 / 8) →
        (∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8), (β z).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8)) →
        (∀ z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), ∀ z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
          ∀ k : ℤ, β z₁ = ((β z₂).1 + (k : ℝ), (β z₂).2) → z₁ = z₂ ∧ k = 0) →
        ∃ Ψ_v Ψ_v_inv : ℝ × ℝ → ℝ × ℝ,
          wt2IsZ2PAHomeo Ψ_v Ψ_v_inv ∧
          (∀ θ : ℝ, ∀ n : ℤ, Ψ_v (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ))) ∧
          (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), Ψ_v (β z) = (0, z))) →
      ∀ (t_star : ℝ) (Γ : ℝ → ℝ × ℝ),
        (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
        (∀ θ₁ θ₂ : ℝ, ∀ k n : ℤ,
          Γ θ₁ = ((Γ θ₂).1 + (k : ℝ), (Γ θ₂).2 + (n : ℝ)) →
          θ₁ = θ₂ + (k : ℝ) ∧ n = 0) →
        wt2Is1DPAOn 0 1 (fun u => Γ (t_star + u)) →
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, (Γ (t_star + u)).1 ∈ Set.Ioo ((Γ t_star).1) ((Γ t_star).1 + 1)) →
        ∃ Ψ_0 Ψ_0_inv : ℝ × ℝ → ℝ × ℝ,
          wt2IsZ2PAHomeo Ψ_0 Ψ_0_inv ∧
          (∀ θ : ℝ, Ψ_0 (Γ θ) = (θ, 1 / 2))) :=
by
  intro hMoves
  have hPA_shift_aff : ∀ (a b c : ℝ) (γ : ℝ → ℝ × ℝ) (L : ℝ × ℝ → ℝ × ℝ),
      wt2Is1DPAOn a b γ →
      Continuous L →
      (∀ p q : ℝ × ℝ, ∀ α : ℝ, L ((1 - α) • p + α • q) = (1 - α) • L p + α • L q) →
      wt2Is1DPAOn (a + c) (b + c) (fun s => L (γ (s - c))) := by
    rintro a b c γ L ⟨hCont, ts, hlen, hpw, hhead, hlast, haff⟩ hCL hAffL
    have hCont_sh : Continuous (fun s : ℝ => s - c) := continuous_id.sub continuous_const
    have hMaps_sh : Set.MapsTo (fun s : ℝ => s - c) (Set.Icc (a + c) (b + c)) (Set.Icc a b) := by
      rintro s ⟨hs1, hs2⟩
      exact ⟨by linarith, by linarith⟩
    refine ⟨hCL.comp_continuousOn (hCont.comp hCont_sh.continuousOn hMaps_sh),
      ts.map (fun t => t + c), ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_map]
      exact hlen
    · rw [List.pairwise_map]
      exact hpw.imp (fun h => by linarith)
    · rw [List.head?_map, hhead]
      rfl
    · rw [List.getLast?_map, hlast]
      rfl
    · intro i hi
      have hi' : i + 1 < ts.length := by simpa only [List.length_map] using hi
      dsimp only
      intro α hα
      simp only [List.getElem_map]
      have harg : (1 - α) * (ts[i]'(Nat.lt_of_succ_lt hi') + c) +
          α * (ts[i + 1]'hi' + c) - c =
          (1 - α) * ts[i]'(Nat.lt_of_succ_lt hi') + α * ts[i + 1]'hi' := by ring
      rw [harg, add_sub_cancel_right, add_sub_cancel_right, haff i hi' α hα,
        hAffL (γ (ts[i]'(Nat.lt_of_succ_lt hi'))) (γ (ts[i + 1]'hi')) α]
  have hPA_post_aff : ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ) (L : ℝ × ℝ → ℝ × ℝ),
      wt2Is1DPAOn a b γ →
      Continuous L →
      (∀ p q : ℝ × ℝ, ∀ α : ℝ, L ((1 - α) • p + α • q) = (1 - α) • L p + α • L q) →
      wt2Is1DPAOn a b (L ∘ γ) := by
    intro a b γ L hPA hCL hAffL
    simpa only [add_zero, sub_zero, Function.comp_def] using
      hPA_shift_aff a b 0 γ L hPA hCL hAffL
  have hPerInt : ∀ (Γ : ℝ → ℝ × ℝ),
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      ∀ (θ : ℝ) (k : ℤ), Γ (θ + (k : ℝ)) = ((Γ θ).1 + (k : ℝ), (Γ θ).2) := by
    intro Γ hPer
    have hNat : ∀ (n : ℕ) (θ : ℝ), Γ (θ + (n : ℝ)) = ((Γ θ).1 + (n : ℝ), (Γ θ).2) := by
      intro n
      induction n with
      | zero =>
          intro θ
          simp
      | succ n ih =>
          intro θ
          have hstep : θ + ((n + 1 : ℕ) : ℝ) = (θ + (n : ℝ)) + 1 := by
            push_cast
            ring
          rw [hstep, hPer (θ + (n : ℝ)), ih θ]
          exact Prod.ext (by dsimp only; push_cast; ring) rfl
    intro θ k
    rcases le_or_gt 0 k with hk0 | hkneg
    · have hk : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      rw [← hk]
      exact hNat k.toNat θ
    · have hk0 : 0 ≤ -k := by omega
      have hk : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      have hback := hNat (-k).toNat (θ + (k : ℝ))
      rw [hk, add_neg_cancel_right] at hback
      ext
      · have h1 := congrArg Prod.fst hback
        dsimp only at h1 ⊢
        linarith
      · have h2 := congrArg Prod.snd hback
        dsimp only at h2 ⊢
        linarith
  have hExtendPer : ∀ (Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ) (t_star y_tgt : ℝ) (Γ : ℝ → ℝ × ℝ),
      wt2IsZ2EquivBij Ψ Ψ_inv →
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, Ψ (Γ (t_star + u)) = (t_star + u, y_tgt)) →
      ∀ θ : ℝ, Ψ (Γ θ) = (θ, y_tgt) := by
    intro Ψ Ψ_inv t_star y_tgt Γ hBij hPer hUnit θ
    let k : ℤ := Int.floor (θ - t_star)
    let u : ℝ := θ - t_star - (k : ℝ)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [u, k]
        linarith [Int.floor_le (θ - t_star)]
      · dsimp only [u, k]
        linarith [Int.lt_floor_add_one (θ - t_star)]
    have hθ_eq : θ = (t_star + u) + (k : ℝ) := by
      dsimp only [u]
      ring
    have hΓ_eq : Γ θ = ((Γ (t_star + u)).1 + (k : ℝ), (Γ (t_star + u)).2 + ((0 : ℤ) : ℝ)) := by
      conv_lhs => rw [hθ_eq]
      rw [hPerInt Γ hPer (t_star + u) k]
      simp
    rw [hΓ_eq, hBij.2.2.2.2 (Γ (t_star + u)) k 0, hUnit u hu]
    ext <;> dsimp only [u] <;> push_cast <;> ring
  have hClause1 : ∀ (Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : ℝ × ℝ → ℝ × ℝ),
      wt2IsZ2PAHomeo Ψ₁ Ψ₁_inv →
      wt2IsZ2PAHomeo Ψ₂ Ψ₂_inv →
      wt2IsZ2PAHomeo (Ψ₂ ∘ Ψ₁) (Ψ₁_inv ∘ Ψ₂_inv) := by
    rintro Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv
      ⟨⟨hC₁, hC₁i, hL₁, hR₁, hEq₁⟩, ⟨H₁, hCont₁, hBij₁, hEqH₁, hH₁0, hH₁1⟩, hPA₁⟩
      ⟨⟨hC₂, hC₂i, hL₂, hR₂, hEq₂⟩, ⟨H₂, hCont₂, hBij₂, hEqH₂, hH₂0, hH₂1⟩, hPA₂⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hC₂.comp hC₁, hC₁i.comp hC₂i, ?_, ?_, ?_⟩
      · intro p
        simp only [Function.comp_apply, hL₂, hL₁]
      · intro q
        simp only [Function.comp_apply, hR₁, hR₂]
      · intro p k n
        simp only [Function.comp_apply, hEq₁, hEq₂]
    · let S_dom : Set (ℝ × (ℝ × ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
      let step : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun tp => (tp.1, H₁ tp)
      have hCont_step : ContinuousOn step S_dom :=
        continuous_fst.continuousOn.prodMk hCont₁
      have hMaps_step : Set.MapsTo step S_dom S_dom :=
        fun tp htp => ⟨htp.1, trivial⟩
      refine ⟨fun tp => H₂ (step tp), hCont₂.comp hCont_step hMaps_step, ?_, ?_, ?_, ?_⟩
      · intro t ht
        exact (hBij₂ t ht).comp (hBij₁ t ht)
      · intro t ht p k n
        dsimp only [step]
        rw [hEqH₁ t ht p k n, hEqH₂ t ht (H₁ (t, p)) k n]
      · intro p
        dsimp only [step]
        rw [hH₁0 p, hH₂0 p]
      · intro p
        dsimp only [step, Function.comp_apply]
        rw [hH₁1 p, hH₂1 (Ψ₁ p)]
    · intro a b γ hab hγ
      exact hPA₂ a b (Ψ₁ ∘ γ) hab (hPA₁ a b γ hab hγ)
  have hHomeo_conj : ∀ (A A_inv : ℝ × ℝ → ℝ × ℝ) (ϕ₁ ϕ₂ : ℤ → ℤ → ℤ),
      Continuous A →
      Continuous A_inv →
      (∀ p : ℝ × ℝ, A_inv (A p) = p) →
      (∀ q : ℝ × ℝ, A (A_inv q) = q) →
      (∀ p q : ℝ × ℝ, ∀ α : ℝ, A ((1 - α) • p + α • q) = (1 - α) • A p + α • A q) →
      (∀ p q : ℝ × ℝ, ∀ α : ℝ, A_inv ((1 - α) • p + α • q) = (1 - α) • A_inv p + α • A_inv q) →
      (∀ (p : ℝ × ℝ) (k n : ℤ),
        A (p.1 + (k : ℝ), p.2 + (n : ℝ)) = ((A p).1 + (ϕ₁ k n : ℝ), (A p).2 + (ϕ₂ k n : ℝ))) →
      (∀ (q : ℝ × ℝ) (k n : ℤ),
        A_inv (q.1 + (ϕ₁ k n : ℝ), q.2 + (ϕ₂ k n : ℝ)) = ((A_inv q).1 + (k : ℝ), (A_inv q).2 + (n : ℝ))) →
      ∀ (Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ),
        wt2IsZ2PAHomeo Ψ Ψ_inv →
        wt2IsZ2PAHomeo (A_inv ∘ Ψ ∘ A) (A_inv ∘ Ψ_inv ∘ A) := by
    rintro A A_inv ϕ₁ ϕ₂ hCA hCAi hLA hRA hAffA hAffAi hShA hShAi Ψ Ψ_inv
      ⟨⟨hCΨ, hCΨi, hLΨ, hRΨ, hEqΨ⟩, ⟨H, hContH, hBijH, hEqH, hH0, hH1⟩, hPAΨ⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hCAi.comp (hCΨ.comp hCA), hCAi.comp (hCΨi.comp hCA), ?_, ?_, ?_⟩
      · intro p
        simp only [Function.comp_apply, hRA, hLΨ, hLA]
      · intro q
        simp only [Function.comp_apply, hRA, hRΨ, hLA]
      · intro p k n
        simp only [Function.comp_apply, hShA, hEqΨ, hShAi]
    · let S_dom : Set (ℝ × (ℝ × ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
      let stepA : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun tp => (tp.1, A tp.2)
      have hCont_stepA : Continuous stepA :=
        continuous_fst.prodMk (hCA.comp continuous_snd)
      have hMaps_stepA : Set.MapsTo stepA S_dom S_dom :=
        fun tp htp => ⟨htp.1, trivial⟩
      have hBijA : Function.Bijective A :=
        ⟨Function.LeftInverse.injective hLA, fun q => ⟨A_inv q, hRA q⟩⟩
      have hBijAi : Function.Bijective A_inv :=
        ⟨Function.LeftInverse.injective hRA, fun p => ⟨A p, hLA p⟩⟩
      refine ⟨fun tp => A_inv (H (stepA tp)),
        hCAi.comp_continuousOn (hContH.comp hCont_stepA.continuousOn hMaps_stepA),
        ?_, ?_, ?_, ?_⟩
      · intro t ht
        exact hBijAi.comp ((hBijH t ht).comp hBijA)
      · intro t ht p k n
        dsimp only [stepA]
        rw [hShA p k n, hEqH t ht (A p) (ϕ₁ k n) (ϕ₂ k n), hShAi (H (t, A p)) k n]
      · intro p
        dsimp only [stepA]
        rw [hH0 (A p), hLA p]
      · intro p
        dsimp only [stepA, Function.comp_apply]
        rw [hH1 (A p)]
    · intro a b γ hab hγ
      exact hPA_post_aff a b (Ψ ∘ (A ∘ γ)) A_inv
        (hPAΨ a b (A ∘ γ) hab (hPA_post_aff a b γ A hγ hCA hAffA)) hCAi hAffAi
  have hHomeo_trans : ∀ (δ_x δ_y : ℝ),
      wt2IsZ2PAHomeo
        (fun p : ℝ × ℝ => (p.1 + δ_x, p.2 + δ_y))
        (fun q : ℝ × ℝ => (q.1 - δ_x, q.2 - δ_y)) := by
    intro δ_x δ_y
    let T_sh : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + δ_x, p.2 + δ_y)
    let T_sh_inv : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - δ_x, q.2 - δ_y)
    have hCT : Continuous T_sh :=
      (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
    have hCTi : Continuous T_sh_inv :=
      (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hCT, hCTi, ?_, ?_, ?_⟩
      · intro p; ext <;> dsimp only [T_sh, T_sh_inv] <;> ring
      · intro q; ext <;> dsimp only [T_sh, T_sh_inv] <;> ring
      · intro p k n; ext <;> dsimp only [T_sh] <;> ring
    · let H_T : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tp => (tp.2.1 + tp.1 * δ_x, tp.2.2 + tp.1 * δ_y)
      have hCont_HT : Continuous H_T :=
        ((continuous_fst.comp continuous_snd).add (continuous_fst.mul continuous_const)).prodMk
          ((continuous_snd.comp continuous_snd).add (continuous_fst.mul continuous_const))
      refine ⟨H_T, hCont_HT.continuousOn, ?_, ?_, ?_, ?_⟩
      · intro t _
        have hLt : Function.LeftInverse
            (fun q : ℝ × ℝ => (q.1 - t * δ_x, q.2 - t * δ_y))
            (fun p : ℝ × ℝ => H_T (t, p)) := by
          intro p; ext <;> dsimp only [H_T] <;> ring
        refine ⟨Function.LeftInverse.injective hLt, fun q => ⟨(q.1 - t * δ_x, q.2 - t * δ_y), ?_⟩⟩
        ext <;> dsimp only [H_T] <;> ring
      · intro t _ p k n; ext <;> dsimp only [H_T] <;> ring
      · intro p; ext <;> dsimp only [H_T] <;> ring
      · intro p; ext <;> dsimp only [H_T] <;> ring
    · intro a b γ _ hγ
      refine hPA_post_aff a b γ T_sh hγ hCT ?_
      intro p q α
      ext <;> simp only [T_sh, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
  have hClause2 : ∀ (c_v : ℝ) (β : ℝ → ℝ × ℝ),
      c_v ∈ Set.Ioo (0 : ℝ) 1 →
      wt2Is1DPAOn (1 / 8) (9 / 8) β →
      β (1 / 8) = (0, 1 / 8) →
      β (9 / 8) = (0, 9 / 8) →
      (∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8), (β z).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8)) →
      (∀ z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), ∀ z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
        ∀ k : ℤ, β z₁ = ((β z₂).1 + (k : ℝ), (β z₂).2) → z₁ = z₂ ∧ k = 0) →
      (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), (β z).1 ∈ Set.Ioo (c_v - 1) c_v) →
      ∃ Ψ_v Ψ_v_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_v Ψ_v_inv ∧
        (∀ θ : ℝ, ∀ n : ℤ, Ψ_v (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ))) ∧
        (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), Ψ_v (β z) = (0, z)) := by
    intro c_v β hc_v hPA_β hb_lo hb_hi hb_in hb_inj hInBand
    let R : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, -p.1)
    let R_inv : ℝ × ℝ → ℝ × ℝ := fun q => (-q.2, q.1)
    have hCR : Continuous R := continuous_snd.prodMk continuous_fst.neg
    have hCRi : Continuous R_inv := continuous_snd.neg.prodMk continuous_fst
    have hLR : ∀ p : ℝ × ℝ, R_inv (R p) = p := fun p => by ext <;> simp [R, R_inv]
    have hRR : ∀ q : ℝ × ℝ, R (R_inv q) = q := fun q => by ext <;> simp [R, R_inv]
    have hAffR : ∀ p q : ℝ × ℝ, ∀ α : ℝ, R ((1 - α) • p + α • q) = (1 - α) • R p + α • R q := by
      intro p q α
      exact Prod.ext
        (by simp only [R, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul])
        (by simp only [R, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    have hAffRi : ∀ p q : ℝ × ℝ, ∀ α : ℝ,
        R_inv ((1 - α) • p + α • q) = (1 - α) • R_inv p + α • R_inv q := by
      intro p q α
      exact Prod.ext
        (by simp only [R_inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (by simp only [R_inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul])
    have hShR : ∀ (p : ℝ × ℝ) (k n : ℤ),
        R (p.1 + (k : ℝ), p.2 + (n : ℝ)) =
          ((R p).1 + (n : ℝ), (R p).2 + ((-k : ℤ) : ℝ)) := by
      intro p k n
      exact Prod.ext rfl (by dsimp only [R]; push_cast; ring)
    have hShRi : ∀ (q : ℝ × ℝ) (k n : ℤ),
        R_inv (q.1 + (n : ℝ), q.2 + ((-k : ℤ) : ℝ)) =
          ((R_inv q).1 + (k : ℝ), (R_inv q).2 + (n : ℝ)) := by
      intro q k n
      exact Prod.ext (by dsimp only [R_inv]; push_cast; ring) rfl
    let γ : ℝ → ℝ × ℝ := fun u => R (β (u + 1 / 8))
    have hPA_γ : wt2Is1DPAOn 0 1 γ := by
      have hraw := hPA_shift_aff (1 / 8) (9 / 8) (-1 / 8) β R hPA_β hCR hAffR
      have ha : (1 / 8 : ℝ) + -1 / 8 = 0 := by norm_num
      have hb : (9 / 8 : ℝ) + -1 / 8 = 1 := by norm_num
      have hf : (fun s : ℝ => R (β (s - -1 / 8))) = γ := by
        funext s; dsimp only [γ]; congr 2; ring
      rwa [ha, hb, hf] at hraw
    have hγ0 : γ 0 = (1 / 8, 0) := by
      dsimp only [γ, R]
      rw [zero_add, hb_lo]
      ext <;> norm_num
    have hγ1 : γ 1 = (1 / 8 + 1, 0) := by
      dsimp only [γ, R]
      have h18 : (1 : ℝ) + 1 / 8 = 9 / 8 := by norm_num
      rw [h18, hb_hi]
      ext <;> norm_num
    have hy_lt_hi : ∀ z ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), (β z).2 < 9 / 8 := by
      rintro z ⟨hz_lo, hz_hi⟩
      rcases lt_or_eq_of_le hz_lo with hz_gt | rfl
      · exact (hb_in z ⟨hz_gt, hz_hi⟩).2
      · rw [hb_lo]; norm_num
    have hInj_γ : Set.InjOn γ (Set.Icc (0 : ℝ) 1) := by
      rintro u₁ ⟨hu₁0, hu₁1⟩ u₂ ⟨hu₂0, hu₂1⟩ hEq
      have hβ_eq : β (u₁ + 1 / 8) = β (u₂ + 1 / 8) := by
        have h := congrArg R_inv hEq
        dsimp only [γ] at h
        rwa [hLR, hLR] at h
      let z₁ : ℝ := u₁ + 1 / 8
      let z₂ : ℝ := u₂ + 1 / 8
      have hz₁_lo : 1 / 8 ≤ z₁ := by dsimp only [z₁]; linarith
      have hz₁_hi : z₁ ≤ 9 / 8 := by dsimp only [z₁]; linarith
      have hz₂_lo : 1 / 8 ≤ z₂ := by dsimp only [z₂]; linarith
      have hz₂_hi : z₂ ≤ 9 / 8 := by dsimp only [z₂]; linarith
      rcases lt_or_eq_of_le hz₁_hi with hz₁_lt | hz₁_eq
      · rcases lt_or_eq_of_le hz₂_hi with hz₂_lt | hz₂_eq
        · have hz_eq := (hb_inj z₁ ⟨hz₁_lo, hz₁_lt⟩ z₂ ⟨hz₂_lo, hz₂_lt⟩ 0 (by
            simpa only [Int.cast_zero, add_zero, Prod.mk.eta] using hβ_eq)).1
          dsimp only [z₁, z₂] at hz_eq
          linarith
        · exfalso
          have hlt := hy_lt_hi z₁ ⟨hz₁_lo, hz₁_lt⟩
          have heq_y : (β z₁).2 = (β z₂).2 := congrArg Prod.snd hβ_eq
          rw [hz₂_eq, hb_hi] at heq_y
          norm_num at heq_y
          linarith
      · rcases lt_or_eq_of_le hz₂_hi with hz₂_lt | hz₂_eq
        · exfalso
          have hlt := hy_lt_hi z₂ ⟨hz₂_lo, hz₂_lt⟩
          have heq_y : (β z₁).2 = (β z₂).2 := congrArg Prod.snd hβ_eq
          rw [hz₁_eq, hb_hi] at heq_y
          norm_num at heq_y
          linarith
        · dsimp only [z₁, z₂] at hz₁_eq hz₂_eq
          linarith
    have hBox_γ : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (γ u).1 ∈ Set.Ioo (1 / 8 : ℝ) (1 / 8 + 1) ∧
        (γ u).2 ∈ Set.Ioo (-c_v) (1 - c_v) := by
      rintro u ⟨hu0, hu1⟩
      have hz_oo : u + 1 / 8 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) := ⟨by linarith, by linarith⟩
      have hz_cc : u + 1 / 8 ∈ Set.Icc (1 / 8 : ℝ) (9 / 8) := ⟨by linarith, by linarith⟩
      have h1 := hb_in (u + 1 / 8) hz_oo
      have h2 := hInBand (u + 1 / 8) hz_cc
      dsimp only [γ, R]
      exact ⟨⟨h1.1, by linarith [h1.2]⟩, ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩
    obtain ⟨Ψ, Ψ_inv, hPA_Ψ, _, hFix_vert, hStr_Ψ⟩ :=
      hMoves.2.1 (1 / 8) (-c_v) (1 - c_v) 0 0 (1 / 8) γ
        (by linarith) (by linarith)
        ⟨by linarith [hc_v.1], by linarith [hc_v.2]⟩
        ⟨by linarith [hc_v.1], by linarith [hc_v.2]⟩
        hPA_γ hγ0 hγ1 hInj_γ hBox_γ
    refine ⟨R_inv ∘ Ψ ∘ R, R_inv ∘ Ψ_inv ∘ R,
      hHomeo_conj R R_inv (fun _ n => n) (fun k _ => -k)
        hCR hCRi hLR hRR hAffR hAffRi hShR hShRi Ψ Ψ_inv hPA_Ψ,
      ?_, ?_⟩
    · intro θ n
      dsimp only [Function.comp_apply, R]
      rw [hFix_vert rfl rfl (1 / 8 + (n : ℝ), -θ) ⟨n, rfl⟩]
      ext <;> simp [R_inv]
    · rintro z ⟨hz_lo, hz_hi⟩
      let u : ℝ := z - 1 / 8
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
      have huz : u + 1 / 8 = z := by dsimp only [u]; ring
      dsimp only [Function.comp_apply]
      rw [← huz]
      change R_inv (Ψ (γ u)) = (0, u + 1 / 8)
      rw [hStr_Ψ u hu]
      ext <;> dsimp only [R_inv] <;> ring
  have hClause3 : ∀ (y_lo y_hi y_tgt t_star : ℝ) (Γ : ℝ → ℝ × ℝ),
      y_lo < y_tgt → y_tgt < y_hi → y_hi - y_lo ≤ 1 →
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      Set.InjOn Γ Set.univ →
      wt2Is1DPAOn 0 1 (fun u => Γ (t_star + u)) →
      (∀ θ : ℝ, (Γ θ).2 ∈ Set.Ioo y_lo y_hi) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, (Γ (t_star + u)).1 ∈ Set.Ioo ((Γ t_star).1) ((Γ t_star).1 + 1)) →
      ∃ Ψ_s Ψ_s_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_s Ψ_s_inv ∧
        (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ_s p = p) ∧
        (∀ θ : ℝ, Ψ_s (Γ θ) = (θ, y_tgt)) := by
    intro y_lo y_hi y_tgt t_star Γ hy_lo hy_hi hy_span hPer hInj hPA_u hy_all hx_in
    let γ : ℝ → ℝ × ℝ := fun u => Γ (t_star + u)
    have hγ0 : γ 0 = ((Γ t_star).1, (Γ t_star).2) := by
      dsimp only [γ]
      rw [add_zero]
    have hγ1 : γ 1 = ((Γ t_star).1 + 1, (Γ t_star).2) := by
      dsimp only [γ]
      exact hPer t_star
    have hInj_γ : Set.InjOn γ (Set.Icc (0 : ℝ) 1) := by
      intro u₁ _ u₂ _ hEq
      have h := hInj trivial trivial hEq
      linarith
    obtain ⟨Ψ_s, Ψ_s_inv, hPA_Ψs, hFix_Ψs, _, hStr_u⟩ :=
      hMoves.2.1 (Γ t_star).1 y_lo y_hi (Γ t_star).2 y_tgt t_star γ
        (by linarith) hy_span (hy_all t_star) ⟨hy_lo, hy_hi⟩
        hPA_u hγ0 hγ1 hInj_γ (fun u hu => ⟨hx_in u hu, hy_all (t_star + u)⟩)
    exact ⟨Ψ_s, Ψ_s_inv, hPA_Ψs, hFix_Ψs,
      hExtendPer Ψ_s Ψ_s_inv t_star y_tgt Γ hPA_Ψs.1 hPer hStr_u⟩
  have hClause4 : (∀ β : ℝ → ℝ × ℝ,
        wt2Is1DPAOn (1 / 8) (9 / 8) β →
        β (1 / 8) = (0, 1 / 8) →
        β (9 / 8) = (0, 9 / 8) →
        (∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8), (β z).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8)) →
        (∀ z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), ∀ z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
          ∀ k : ℤ, β z₁ = ((β z₂).1 + (k : ℝ), (β z₂).2) → z₁ = z₂ ∧ k = 0) →
        ∃ Ψ_v Ψ_v_inv : ℝ × ℝ → ℝ × ℝ,
          wt2IsZ2PAHomeo Ψ_v Ψ_v_inv ∧
          (∀ θ : ℝ, ∀ n : ℤ, Ψ_v (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ))) ∧
          (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), Ψ_v (β z) = (0, z))) →
      ∀ (t_star : ℝ) (Γ : ℝ → ℝ × ℝ),
        (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
        (∀ θ₁ θ₂ : ℝ, ∀ k n : ℤ,
          Γ θ₁ = ((Γ θ₂).1 + (k : ℝ), (Γ θ₂).2 + (n : ℝ)) →
          θ₁ = θ₂ + (k : ℝ) ∧ n = 0) →
        wt2Is1DPAOn 0 1 (fun u => Γ (t_star + u)) →
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, (Γ (t_star + u)).1 ∈ Set.Ioo ((Γ t_star).1) ((Γ t_star).1 + 1)) →
        ∃ Ψ_0 Ψ_0_inv : ℝ × ℝ → ℝ × ℝ,
          wt2IsZ2PAHomeo Ψ_0 Ψ_0_inv ∧
          (∀ θ : ℝ, Ψ_0 (Γ θ) = (θ, 1 / 2)) := by
    intro hVert t_star Γ hPer hModInj hPA_u hIn_u
    let x_star : ℝ := (Γ t_star).1
    let y_star : ℝ := (Γ t_star).2
    let J : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2 + y_star, p.1 - x_star + 1 / 8)
    let J_inv : ℝ × ℝ → ℝ × ℝ := fun q => (q.2 + x_star - 1 / 8, -q.1 + y_star)
    have hCJ : Continuous J :=
      (continuous_snd.neg.add continuous_const).prodMk
        ((continuous_fst.sub continuous_const).add continuous_const)
    have hCJi : Continuous J_inv :=
      ((continuous_snd.add continuous_const).sub continuous_const).prodMk
        (continuous_fst.neg.add continuous_const)
    have hLJ : ∀ p : ℝ × ℝ, J_inv (J p) = p := fun p => by ext <;> dsimp only [J, J_inv] <;> ring
    have hRJ : ∀ q : ℝ × ℝ, J (J_inv q) = q := fun q => by ext <;> dsimp only [J, J_inv] <;> ring
    have hAffJ : ∀ p q : ℝ × ℝ, ∀ α : ℝ, J ((1 - α) • p + α • q) = (1 - α) • J p + α • J q := by
      intro p q α; ext <;> simp [J, smul_eq_mul] <;> ring
    have hAffJi : ∀ p q : ℝ × ℝ, ∀ α : ℝ,
        J_inv ((1 - α) • p + α • q) = (1 - α) • J_inv p + α • J_inv q := by
      intro p q α; ext <;> simp [J_inv, smul_eq_mul] <;> ring
    have hShJ : ∀ (p : ℝ × ℝ) (k n : ℤ),
        J (p.1 + (k : ℝ), p.2 + (n : ℝ)) =
          ((J p).1 + ((-n : ℤ) : ℝ), (J p).2 + (k : ℝ)) := by
      intro p k n; ext <;> simp [J] <;> ring
    have hShJi : ∀ (q : ℝ × ℝ) (k n : ℤ),
        J_inv (q.1 + ((-n : ℤ) : ℝ), q.2 + (k : ℝ)) =
          ((J_inv q).1 + (k : ℝ), (J_inv q).2 + (n : ℝ)) := by
      intro q k n; ext <;> simp [J_inv] <;> ring
    let β : ℝ → ℝ × ℝ := fun z => J (Γ (t_star + (z - 1 / 8)))
    have hPA_β : wt2Is1DPAOn (1 / 8) (9 / 8) β := by
      have hraw := hPA_shift_aff 0 1 (1 / 8) (fun u => Γ (t_star + u)) J hPA_u hCJ hAffJ
      have ha : (0 : ℝ) + 1 / 8 = 1 / 8 := by norm_num
      have hb : (1 : ℝ) + 1 / 8 = 9 / 8 := by norm_num
      rwa [ha, hb] at hraw
    have hb_lo : β (1 / 8) = (0, 1 / 8) := by
      dsimp only [β]
      rw [sub_self, add_zero]
      ext <;> dsimp only [J, x_star, y_star] <;> ring
    have hb_hi : β (9 / 8) = (0, 9 / 8) := by
      dsimp only [β]
      have h98 : (9 / 8 : ℝ) - 1 / 8 = 1 := by norm_num
      rw [h98, hPer t_star]
      ext <;> dsimp only [J, x_star, y_star] <;> ring
    have hb_in : ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8), (β z).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) := by
      rintro z ⟨hz_lo, hz_hi⟩
      have hu : z - 1 / 8 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx := hIn_u (z - 1 / 8) hu
      dsimp only [β, J, x_star]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb_inj : ∀ z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), ∀ z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
        ∀ k : ℤ, β z₁ = ((β z₂).1 + (k : ℝ), (β z₂).2) → z₁ = z₂ ∧ k = 0 := by
      intro z₁ _ z₂ _ k hEq
      let θ₁ : ℝ := t_star + (z₁ - 1 / 8)
      let θ₂ : ℝ := t_star + (z₂ - 1 / 8)
      have h1 : -(Γ θ₁).2 + y_star = (-(Γ θ₂).2 + y_star) + (k : ℝ) := congrArg Prod.fst hEq
      have h2 : (Γ θ₁).1 - x_star + 1 / 8 = (Γ θ₂).1 - x_star + 1 / 8 := congrArg Prod.snd hEq
      have hΓ_eq : Γ θ₁ = ((Γ θ₂).1 + ((0 : ℤ) : ℝ), (Γ θ₂).2 + ((-k : ℤ) : ℝ)) := by
        ext <;> dsimp only <;> push_cast <;> linarith
      obtain ⟨hθ_eq, hnk_zero⟩ := hModInj θ₁ θ₂ 0 (-k) hΓ_eq
      push_cast at hθ_eq
      dsimp only [θ₁, θ₂] at hθ_eq
      exact ⟨by linarith, by omega⟩
    obtain ⟨Ψ_v, Ψ_v_inv, hPA_Ψv, _, hStr_v⟩ := hVert β hPA_β hb_lo hb_hi hb_in hb_inj
    let Φ : ℝ × ℝ → ℝ × ℝ := J_inv ∘ Ψ_v ∘ J
    let Φ_inv : ℝ × ℝ → ℝ × ℝ := J_inv ∘ Ψ_v_inv ∘ J
    have hPA_Φ : wt2IsZ2PAHomeo Φ Φ_inv :=
      hHomeo_conj J J_inv (fun _ n => -n) (fun k _ => k)
        hCJ hCJi hLJ hRJ hAffJ hAffJi hShJ hShJi Ψ_v Ψ_v_inv hPA_Ψv
    let T_sh : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + (t_star - x_star), p.2 + (1 / 2 - y_star))
    let T_sh_inv : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - (t_star - x_star), q.2 - (1 / 2 - y_star))
    have hPA_T : wt2IsZ2PAHomeo T_sh T_sh_inv := hHomeo_trans (t_star - x_star) (1 / 2 - y_star)
    let Ψ_0 : ℝ × ℝ → ℝ × ℝ := T_sh ∘ Φ
    let Ψ_0_inv : ℝ × ℝ → ℝ × ℝ := Φ_inv ∘ T_sh_inv
    have hPA_Ψ0 : wt2IsZ2PAHomeo Ψ_0 Ψ_0_inv := hClause1 Φ Φ_inv T_sh T_sh_inv hPA_Φ hPA_T
    refine ⟨Ψ_0, Ψ_0_inv, hPA_Ψ0, hExtendPer Ψ_0 Ψ_0_inv t_star (1 / 2) Γ hPA_Ψ0.1 hPer ?_⟩
    rintro u ⟨hu0, hu1⟩
    let z : ℝ := u + 1 / 8
    have hz : z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8) := ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
    have hzu : z - 1 / 8 = u := by dsimp only [z]; ring
    dsimp only [Ψ_0, Φ, Function.comp_apply]
    rw [← hzu]
    change T_sh (J_inv (Ψ_v (β z))) = (t_star + (z - 1 / 8), 1 / 2)
    rw [hStr_v z hz]
    ext <;> dsimp only [T_sh, J_inv, z] <;> ring
  exact ⟨hClause1, hClause2, hClause3, hClause4⟩

