import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem nobs_planar_cap_polygons_and_disk_avoidance : ∀ (hWind : WindingEngineSpec) (hMeisters : MeistersParabolaProp)
      (σ_side_sel : Bool) (σ_ori ρ₁ u_lo u_hi ρ₀ c : ℝ)
      (qs ps : List (ℝ × ℝ)) (α_line β_line : ℕ → ℝ)
      (f : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ),
      (σ_ori = 1 ∨ σ_ori = -1) →
      ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      0 < u_lo → u_lo < u_hi → u_hi ≤ ρ₀ / 4 →
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      2 ≤ qs.length → ps.length = qs.length →
      (let σ := nobsSideSign σ_side_sel
       let N := qs.length - 1
       α_line 0 = 0 → β_line 0 = -1 → α_line N = 0 → β_line N = 1 →
       (∀ k : ℕ, k < N → ∀ u ∈ Set.Icc u_lo u_hi,
         α_line k * u + β_line k < α_line (k + 1) * u + β_line (k + 1)) →
       (∀ m : Fin qs.length,
         let qm := qs[m.val]'m.isLt
         let um := σ * (qm.1 + 1 / 2)
         um ∈ Set.Ioo u_lo u_hi ∧ qm.2 = α_line m.val * um + β_line m.val) →
       (∀ p ∈ closedSquare2 1, 0 ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ u_lo → f p < c) →
       (∀ p ∈ closedSquare2 1, u_hi ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 → c < f p) →
       (∀ m : Fin qs.length, f (qs[m.val]'m.isLt) = c) →
       (∀ k : ℕ, k < N → ∃ a_f b_f d_f : ℝ,
         ∀ p ∈ closedSquare2 1,
           u_lo ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ u_hi →
           α_line k * (σ * (p.1 + 1 / 2)) + β_line k ≤ p.2 →
           p.2 ≤ α_line (k + 1) * (σ * (p.1 + 1 / 2)) + β_line (k + 1) →
           f p = a_f * p.1 + b_f * p.2 + d_f) →
       Set.InjOn ψ (polyArcSet2D qs) →
       (∀ k : Fin N, ∀ α ∈ Set.Icc (0 : ℝ) 1,
         let q_pt := (1 - α) • qs.getD k.val (0, 0) + α • qs.getD (k.val + 1) (0, 0)
         let w := (1 - α) • ps.getD k.val (0, 0) + α • ps.getD (k.val + 1) (0, 0)
         ψ q_pt = w ∧ w.1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) ∧ |w.2| ≤ 1 ∧
         (w.2 = -σ_ori ↔ q_pt.2 = -1) ∧ (w.2 = σ_ori ↔ q_pt.2 = 1)) →
       let Pd := nobsCapDomPoly σ_side_sel qs
       let Pt := nobsCapTgtPoly σ_side_sel σ_ori ps
       IsSimplePoly2D Pd ∧
       (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Pd → wRay Pd x = 0 ∨ wRay Pd x = 1) ∧
       IsSimplePoly2D Pt ∧
       (∀ w ∈ jordanDisk2D Pt,
         w.1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) 1 ∧ |w.2| ≤ 1 ∧
         (max (|w.1|) (|w.2|) = 1 ↔
           w ∈ segment ℝ (1, -σ_ori) (1, σ_ori) ∪
               segment ℝ (ps.getD 0 (0, 0)) (1, -σ_ori) ∪
               segment ℝ (ps.getD N (0, 0)) (1, σ_ori))) ∧
       (∀ p : ℝ × ℝ,
         p ∈ jordanDisk2D Pd ↔
           (p ∈ closedSquare2 1 ∧
             (σ * (p.1 + 1 / 2) ≤ 0 ∨
              (0 ≤ σ * (p.1 + 1 / 2) ∧ σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 ∧ f p ≤ c)))) ∧
       (∀ p ∈ jordanDisk2D Pd,
         σ * (p.1 + 1 / 2) ≤ ρ₀ / 4 ∧
         (max (|p.1|) (|p.2|) = 1 ↔
           p ∈ segment ℝ (-σ, -1) (-σ, 1) ∪
               segment ℝ (-σ, -1) (qs.getD 0 (0, 0)) ∪
               segment ℝ (-σ, 1) (qs.getD N (0, 0)))) ∧
       (∀ p ∈ closedSquare2 1,
         0 ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 → f p = c →
         (p ∈ polyArcSet2D qs ∧
          ∃ q_hi ∈ closedSquare2 1,
            0 ≤ σ * (q_hi.1 + 1 / 2) ∧ σ * (q_hi.1 + 1 / 2) ≤ ρ₀ / 2 ∧
            ∀ lam ∈ Set.Ioc (0 : ℝ) 1, c < f ((1 - lam) • p + lam • q_hi))) ∧
       (∀ ps₂ : List (ℝ × ℝ),
         2 ≤ ps₂.length →
         Disjoint (polyArcSet2D ps₂) (polyArcSet2D ps) →
         (ps₂.getD 0 (0, 0)).1 < (ps.getD 0 (0, 0)).1 →
         (∀ j : Fin (ps₂.length - 1), ∀ α ∈ Set.Icc (0 : ℝ) 1,
           let w := (1 - α) • ps₂.getD j.val (0, 0) + α • ps₂.getD (j.val + 1) (0, 0)
           w.1 ≤ 3 / 4 ∧ |w.2| ≤ 1 ∧
           (w.2 = -σ_ori ↔ (j.val = 0 ∧ α = 0)) ∧
           (w.2 = σ_ori ↔ (j.val + 1 = ps₂.length - 1 ∧ α = 1))) →
         Disjoint (polyArcSet2D ps₂) (jordanDisk2D Pt))) :=
by
  have hBoxCap : ∀ (fwd : Bool) (x_wall y_start : ℝ) (as : List (ℝ × ℝ)),
      (x_wall = 1 ∨ x_wall = -1) →
      (y_start = 1 ∨ y_start = -1) →
      2 ≤ as.length →
      (let N := as.length - 1
       let y_end := -y_start
       (∀ k : Fin N, as.getD k.val (0, 0) ≠ as.getD (k.val + 1) (0, 0)) →
       (∀ k : ℕ, k + 2 < as.length →
         segment ℝ (as.getD k (0, 0)) (as.getD (k + 1) (0, 0)) ∩
           segment ℝ (as.getD (k + 1) (0, 0)) (as.getD (k + 2) (0, 0)) ⊆
           {as.getD (k + 1) (0, 0)}) →
       (∀ i j : Fin N,
         i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
         Disjoint (segment ℝ (as.getD i.val (0, 0)) (as.getD (i.val + 1) (0, 0)))
                  (segment ℝ (as.getD j.val (0, 0)) (as.getD (j.val + 1) (0, 0)))) →
       (∀ k : Fin N, ∀ α ∈ Set.Icc (0 : ℝ) 1,
         let w := (1 - α) • as.getD k.val (0, 0) + α • as.getD (k.val + 1) (0, 0)
         |w.1| < 1 ∧ |w.2| ≤ 1 ∧
         (w.2 = y_start ↔ (k.val = 0 ∧ α = 0)) ∧
         (w.2 = y_end ↔ (k.val + 1 = N ∧ α = 1))) →
       let P := if fwd then as ++ [(x_wall, y_end), (x_wall, y_start)]
                else as.reverse ++ [(x_wall, y_start), (x_wall, y_end)]
       IsSimplePoly2D P ∧
       polyEdgeSet2D P =
         polyArcSet2D as ∪ segment ℝ (x_wall, y_start) (x_wall, y_end) ∪
           segment ℝ (as.getD 0 (0, 0)) (x_wall, y_start) ∪
           segment ℝ (as.getD N (0, 0)) (x_wall, y_end) ∧
       (∀ x : ℝ × ℝ, 1 < x.1 → wRay P x = 0) ∧
       ((x_wall = -(nobsSideSign fwd) ∧ y_start = -1 ∧
         ∀ m : Fin as.length, |(as[m.val]'m.isLt).1| < 3 / 4) →
         ((-3 / 4 * nobsSideSign fwd, 0) ∉ polyEdgeSet2D P ∧
          wRay P (-3 / 4 * nobsSideSign fwd, 0) = 1)) ∧
       (x_wall = 1 → ∀ q : ℝ × ℝ, q.1 < 1 → |q.2| < 1 →
         (∀ w ∈ polyArcSet2D as, w.2 = q.2 → w.1 ≤ q.1) → wRay P q ≠ 0)) := by
    have hGetD_eq_getElem : ∀ {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) (d : α),
        l.getD i d = l[i]'hi := by
      intro α l i hi d
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

    have hGetD_app_lt : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α),
        i < l₁.length → (l₁ ++ l₂).getD i d = l₁.getD i d := by
      intro α l₁ l₂ i d hi
      have hi' : i < (l₁ ++ l₂).length := by rw [List.length_append]; omega
      rw [hGetD_eq_getElem _ i hi', hGetD_eq_getElem _ i hi, List.getElem_append_left hi]

    have hGetD_app_ge : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α),
        l₁.length ≤ i → i < l₁.length + l₂.length →
        (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
      intro α l₁ l₂ i d hge hlt
      have hi' : i < (l₁ ++ l₂).length := by rw [List.length_append]; exact hlt
      have hi2 : i - l₁.length < l₂.length := by omega
      rw [hGetD_eq_getElem _ i hi', hGetD_eq_getElem _ _ hi2, List.getElem_append_right hge]

    have hGetD_rev : ∀ {α : Type} (l : List α) (i : ℕ) (d : α),
        i < l.length → l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
      intro α l i d hi
      have hi_rev : i < l.reverse.length := by simpa using hi
      have hi_sub : l.length - 1 - i < l.length := by omega
      rw [hGetD_eq_getElem _ i hi_rev, hGetD_eq_getElem _ _ hi_sub, List.getElem_reverse]

    have hFinRange_val : ∀ M : ℕ, (List.finRange M).map Fin.val = List.range M := by
      intro M
      refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
      simp

    have hArc_iff : ∀ (bs : List (ℝ × ℝ)) (p : ℝ × ℝ),
        p ∈ polyArcSet2D bs ↔
          ∃ k : Fin (bs.length - 1),
            p ∈ segment ℝ (bs.getD k.val (0, 0)) (bs.getD (k.val + 1) (0, 0)) := by
      intro bs p
      unfold polyArcSet2D
      rw [Set.mem_iUnion]
      refine exists_congr (fun k => ?_)
      have hk0 : k.val < bs.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
      have hk1 : k.val + 1 < bs.length := Nat.add_lt_of_lt_sub k.isLt
      rw [hGetD_eq_getElem bs k.val hk0, hGetD_eq_getElem bs (k.val + 1) hk1]

    have hEC_horiz : ∀ a b x : ℝ × ℝ, a.2 = b.2 → edgeCrossInt a b x = 0 := by
      intro a b x hab
      unfold edgeCrossInt
      split_ifs with h1 _ h2 _
      · exfalso; linarith only [hab, h1.1, h1.2]
      · rfl
      · exfalso; linarith only [hab, h2.1, h2.2]
      · rfl
      · rfl

    have hEC_hit_up : ∀ a b x : ℝ × ℝ,
        a.2 ≤ x.2 → x.2 < b.2 →
        (x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2) →
        ∃ w ∈ segment ℝ a b, w.2 = x.2 ∧ x.1 < w.1 := by
      intro a b x ha hb hcross
      have hd : 0 < b.2 - a.2 := by linarith only [ha, hb]
      have hd_ne : b.2 - a.2 ≠ 0 := ne_of_gt hd
      let θ : ℝ := (x.2 - a.2) / (b.2 - a.2)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [ha]) (le_of_lt hd)
      have hθ1 : θ ≤ 1 := (div_le_one hd).mpr (by linarith only [hb])
      let w : ℝ × ℝ := (1 - θ) • a + θ • b
      refine ⟨w, ?_, ?_, ?_⟩
      · rw [segment_eq_image]; exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      · have hmul : θ * (b.2 - a.2) = x.2 - a.2 := div_mul_cancel₀ _ hd_ne
        dsimp only [w]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linarith only [hmul]
      · have hmul : θ * (b.2 - a.2) = x.2 - a.2 := div_mul_cancel₀ _ hd_ne
        have hprod : 0 < (w.1 - x.1) * (b.2 - a.2) := by
          have hlin : (w.1 - x.1) * (b.2 - a.2) =
              (b.1 - a.1) * (θ * (b.2 - a.2)) - (x.1 - a.1) * (b.2 - a.2) := by
            dsimp only [w]
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            ring
          rw [hlin, hmul]
          linarith only [hcross]
        nlinarith only [hprod, hd]

    have hEC_no_hit : ∀ a b x : ℝ × ℝ,
        (∀ w ∈ segment ℝ a b, w.2 = x.2 → w.1 ≤ x.1) → edgeCrossInt a b x = 0 := by
      intro a b x hle
      by_contra hne
      unfold edgeCrossInt at hne
      by_cases h1 : a.2 ≤ x.2 ∧ x.2 < b.2
      · rw [if_pos h1] at hne
        by_cases hc1 : (x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2)
        · obtain ⟨w, hw, hw2, hwx⟩ := hEC_hit_up a b x h1.1 h1.2 hc1
          have := hle w hw hw2
          linarith only [hwx, this]
        · rw [if_neg hc1] at hne; exact hne rfl
      · rw [if_neg h1] at hne
        by_cases h2 : b.2 ≤ x.2 ∧ x.2 < a.2
        · rw [if_pos h2] at hne
          by_cases hc2 : (x.1 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (x.2 - b.2)
          · obtain ⟨w, hw, hw2, hwx⟩ := hEC_hit_up b a x h2.1 h2.2 hc2
            rw [segment_symm ℝ b a] at hw
            have := hle w hw hw2
            linarith only [hwx, this]
          · rw [if_neg hc2] at hne; exact hne rfl
        · rw [if_neg h2] at hne; exact hne rfl

    have hEC_left : ∀ a b x : ℝ × ℝ, a.1 ≤ x.1 → b.1 ≤ x.1 → edgeCrossInt a b x = 0 := by
      intro a b x ha hb
      refine hEC_no_hit a b x (fun w hw _ => ?_)
      rw [segment_eq_image] at hw
      rcases hw with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith only [ha, hb, hα0, hα1]

    have hEC_cobdry : ∀ a b x : ℝ × ℝ, x.1 < a.1 → x.1 < b.1 →
        edgeCrossInt a b x = (if a.2 ≤ x.2 then (1 : ℤ) else 0) -
                             (if b.2 ≤ x.2 then (1 : ℤ) else 0) := by
      intro a b x ha hb
      unfold edgeCrossInt
      by_cases h1 : a.2 ≤ x.2 ∧ x.2 < b.2
      · have hcross : (x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2) := by
          have hid : (b.1 - a.1) * (x.2 - a.2) - (x.1 - a.1) * (b.2 - a.2) =
              (b.1 - x.1) * (x.2 - a.2) + (a.1 - x.1) * (b.2 - x.2) := by ring
          have hpos : 0 < (b.1 - x.1) * (x.2 - a.2) + (a.1 - x.1) * (b.2 - x.2) := by
            nlinarith only [ha, hb, h1.1, h1.2]
          linarith only [hid, hpos]
        have hnb : ¬ (b.2 ≤ x.2) := not_le.mpr h1.2
        rw [if_pos h1, if_pos hcross, if_pos h1.1, if_neg hnb, sub_zero]
      · rw [if_neg h1]
        by_cases h2 : b.2 ≤ x.2 ∧ x.2 < a.2
        · have hcross : (x.1 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (x.2 - b.2) := by
            have hid : (a.1 - b.1) * (x.2 - b.2) - (x.1 - b.1) * (a.2 - b.2) =
                (a.1 - x.1) * (x.2 - b.2) + (b.1 - x.1) * (a.2 - x.2) := by ring
            have hpos : 0 < (a.1 - x.1) * (x.2 - b.2) + (b.1 - x.1) * (a.2 - x.2) := by
              nlinarith only [ha, hb, h2.1, h2.2]
            linarith only [hid, hpos]
          have hna : ¬ (a.2 ≤ x.2) := not_le.mpr h2.2
          rw [if_pos h2, if_pos hcross, if_neg hna, if_pos h2.1, zero_sub]
        · rw [if_neg h2]
          by_cases ha2 : a.2 ≤ x.2 <;> by_cases hb2 : b.2 ≤ x.2
          · rw [if_pos ha2, if_pos hb2, sub_self]
          · exfalso; exact h1 ⟨ha2, not_le.mp hb2⟩
          · exfalso; exact h2 ⟨hb2, not_le.mp ha2⟩
          · rw [if_neg ha2, if_neg hb2, sub_self]

    let IsValidBoxArc : ℝ → List (ℝ × ℝ) → Prop := fun y_st bs =>
      2 ≤ bs.length ∧
      (∀ k : Fin (bs.length - 1), bs.getD k.val (0, 0) ≠ bs.getD (k.val + 1) (0, 0)) ∧
      (∀ k : ℕ, k + 2 < bs.length →
        segment ℝ (bs.getD k (0, 0)) (bs.getD (k + 1) (0, 0)) ∩
          segment ℝ (bs.getD (k + 1) (0, 0)) (bs.getD (k + 2) (0, 0)) ⊆
          {bs.getD (k + 1) (0, 0)}) ∧
      (∀ i j : Fin (bs.length - 1),
        i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
        Disjoint (segment ℝ (bs.getD i.val (0, 0)) (bs.getD (i.val + 1) (0, 0)))
                 (segment ℝ (bs.getD j.val (0, 0)) (bs.getD (j.val + 1) (0, 0)))) ∧
      (∀ k : Fin (bs.length - 1), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let w := (1 - α) • bs.getD k.val (0, 0) + α • bs.getD (k.val + 1) (0, 0)
        |w.1| < 1 ∧ |w.2| ≤ 1 ∧
        (w.2 = y_st ↔ (k.val = 0 ∧ α = 0)) ∧
        (w.2 = -y_st ↔ (k.val + 1 = bs.length - 1 ∧ α = 1)))

    have hRevArc : ∀ (y_st : ℝ) (bs : List (ℝ × ℝ)),
        IsValidBoxArc y_st bs →
        IsValidBoxArc (-y_st) bs.reverse ∧ polyArcSet2D bs.reverse = polyArcSet2D bs := by
      rintro y_st bs ⟨hlen2, hNe, hAdj, hDisj, hSeg⟩
      let M : ℕ := bs.length - 1
      have hM_pos : 1 ≤ M := by dsimp [M]; omega
      have hlen_M1 : bs.length = M + 1 := by dsimp [M]; omega
      have hrev_len : bs.reverse.length = bs.length := List.length_reverse
      have hrev_sub : bs.reverse.length - 1 = M := by rw [hrev_len]
      have hrev_getD : ∀ j : ℕ, j ≤ M →
          bs.reverse.getD j (0, 0) = bs.getD (M - j) (0, 0) := by
        intro j hj
        exact hGetD_rev bs j (0, 0) (by omega)
      have hrev_seg : ∀ k : ℕ, k < M →
          segment ℝ (bs.reverse.getD k (0, 0)) (bs.reverse.getD (k + 1) (0, 0)) =
            segment ℝ (bs.getD (M - 1 - k) (0, 0)) (bs.getD (M - 1 - k + 1) (0, 0)) := by
        intro k hk
        rw [hrev_getD k (by omega), hrev_getD (k + 1) (by omega),
            show M - k = M - 1 - k + 1 by omega,
            show M - (k + 1) = M - 1 - k by omega,
            segment_symm ℝ]
      have hArcEq : polyArcSet2D bs.reverse = polyArcSet2D bs := by
        ext p
        rw [hArc_iff, hArc_iff]
        constructor
        · rintro ⟨k, hk_seg⟩
          have hkM : k.val < M := by have := k.isLt; omega
          rw [hrev_seg k.val hkM] at hk_seg
          exact ⟨⟨M - 1 - k.val, by dsimp [M] at hkM ⊢; omega⟩, hk_seg⟩
        · rintro ⟨k, hk_seg⟩
          have hkM : k.val < M := k.isLt
          have hm : M - 1 - k.val < bs.reverse.length - 1 := by rw [hrev_sub]; omega
          refine ⟨⟨M - 1 - k.val, hm⟩, ?_⟩
          dsimp only
          rw [hrev_seg (M - 1 - k.val) (by omega), show M - 1 - (M - 1 - k.val) = k.val by omega]
          exact hk_seg
      refine ⟨⟨by rw [hrev_len]; exact hlen2, ?_, ?_, ?_, ?_⟩, hArcEq⟩
      · intro k
        have hkM : k.val < M := by have := k.isLt; omega
        rw [hrev_getD k.val (by omega), hrev_getD (k.val + 1) (by omega),
            show M - k.val = (M - 1 - k.val) + 1 by omega,
            show M - (k.val + 1) = M - 1 - k.val by omega]
        exact (hNe ⟨M - 1 - k.val, by dsimp [M] at hkM ⊢; omega⟩).symm
      · intro k hk2
        rw [hrev_len] at hk2
        have hkM : k + 1 < M := by omega
        rw [hrev_seg k (by omega), hrev_seg (k + 1) hkM, hrev_getD (k + 1) (by omega)]
        have hm1 : M - 1 - (k + 1) + 1 = M - 1 - k := by omega
        have hm2 : M - 1 - (k + 1) + 2 = M - 1 - k + 1 := by omega
        have hm3 : M - (k + 1) = M - 1 - (k + 1) + 1 := by omega
        rw [← hm2, ← hm1, hm3, Set.inter_comm]
        exact hAdj (M - 1 - (k + 1)) (by omega)
      · intro i j hij hij1 hji1
        have hiM : i.val < M := by have := i.isLt; omega
        have hjM : j.val < M := by have := j.isLt; omega
        rw [hrev_seg i.val hiM, hrev_seg j.val hjM]
        exact hDisj ⟨M - 1 - i.val, by dsimp [M] at hiM ⊢; omega⟩
                    ⟨M - 1 - j.val, by dsimp [M] at hjM ⊢; omega⟩
                    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      · intro k α hα
        have hkM : k.val < M := by have := k.isLt; omega
        have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hα.2], by linarith only [hα.1]⟩
        have hS := hSeg ⟨M - 1 - k.val, by dsimp [M] at hkM ⊢; omega⟩ (1 - α) h1α
        dsimp only at hS ⊢
        rw [hrev_getD k.val (by omega), hrev_getD (k.val + 1) (by omega),
            show M - k.val = M - 1 - k.val + 1 by omega,
            show M - (k.val + 1) = M - 1 - k.val by omega,
            neg_neg]
        have hw_eq : (1 - α) • bs.getD (M - 1 - k.val + 1) (0, 0) +
            α • bs.getD (M - 1 - k.val) (0, 0) =
            (1 - (1 - α)) • bs.getD (M - 1 - k.val) (0, 0) +
            (1 - α) • bs.getD (M - 1 - k.val + 1) (0, 0) := by
          rw [sub_sub_cancel, add_comm]
        rw [hw_eq]
        refine ⟨hS.1, hS.2.1, ?_, ?_⟩
        · rw [hS.2.2.2]
          constructor
          · rintro ⟨hk_eq, hα_eq⟩
            exact ⟨by dsimp [M] at hk_eq hkM; omega, by linarith only [hα_eq]⟩
          · rintro ⟨hk0, hα0⟩
            exact ⟨by dsimp [M]; omega, by linarith only [hα0]⟩
        · rw [hS.2.2.1]
          constructor
          · rintro ⟨hk_eq, hα_eq⟩
            exact ⟨by omega, by linarith only [hα_eq]⟩
          · rintro ⟨hk1, hα1⟩
            exact ⟨by omega, by linarith only [hα1]⟩

    have hBoxCapFwd : ∀ (x_w y_st : ℝ) (bs : List (ℝ × ℝ)),
        (x_w = 1 ∨ x_w = -1) →
        (y_st = 1 ∨ y_st = -1) →
        IsValidBoxArc y_st bs →
        let M := bs.length - 1
        let P := bs ++ [(x_w, -y_st), (x_w, y_st)]
        IsSimplePoly2D P ∧
        polyEdgeSet2D P =
          polyArcSet2D bs ∪ segment ℝ (x_w, y_st) (x_w, -y_st) ∪
            segment ℝ (bs.getD 0 (0, 0)) (x_w, y_st) ∪
            segment ℝ (bs.getD M (0, 0)) (x_w, -y_st) ∧
        (∀ x : ℝ × ℝ,
          wRay P x =
            ((List.range M).map (fun k =>
              edgeCrossInt (bs.getD k (0, 0)) (bs.getD (k + 1) (0, 0)) x)).sum +
            edgeCrossInt (x_w, -y_st) (x_w, y_st) x) := by
      rintro x_w y_st bs hxw hyst ⟨hlen2, hNe, hAdj, hDisj, hSeg⟩
      let M : ℕ := bs.length - 1
      let y_en : ℝ := -y_st
      let P : List (ℝ × ℝ) := bs ++ [(x_w, y_en), (x_w, y_st)]
      have hM_pos : 1 ≤ M := by dsimp [M]; omega
      have hbs_len : bs.length = M + 1 := by dsimp [M]; omega
      have hP_len : P.length = M + 3 := by dsimp [P]; simp [hbs_len]
      have hmod_P : ∀ n : ℕ, n % P.length = n % (M + 3) := fun n => congrArg (n % ·) hP_len
      have hx_abs : |x_w| = 1 := by rcases hxw with rfl | rfl <;> norm_num
      have hy_abs : |y_st| = 1 := by rcases hyst with rfl | rfl <;> norm_num
      have hy_ne : y_st ≠ y_en := by dsimp [y_en]; rcases hyst with rfl | rfl <;> norm_num

      have hb0 : |(bs.getD 0 (0, 0)).1| < 1 ∧ (bs.getD 0 (0, 0)).2 = y_st := by
        have h0 := hSeg ⟨0, by dsimp [M] at hM_pos ⊢; omega⟩ 0 ⟨le_rfl, zero_le_one⟩
        dsimp only at h0
        simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
        exact ⟨h0.1, h0.2.2.1.mpr (by simp)⟩

      have hbM : |(bs.getD M (0, 0)).1| < 1 ∧ (bs.getD M (0, 0)).2 = y_en := by
        have hM := hSeg ⟨M - 1, by dsimp [M] at hM_pos ⊢; omega⟩ 1 ⟨zero_le_one, le_rfl⟩
        dsimp only at hM
        simp only [sub_self, zero_smul, zero_add, one_smul,
          show M - 1 + 1 = M by omega] at hM
        exact ⟨hM.1, hM.2.2.2.mpr (by dsimp [M]; simp)⟩

      have hP_getD_lt : ∀ i : ℕ, i ≤ M → P.getD i (0, 0) = bs.getD i (0, 0) := by
        intro i hi
        exact hGetD_app_lt bs _ i (0, 0) (by omega)
      have hP_getD_M1 : P.getD (M + 1) (0, 0) = (x_w, y_en) := by
        rw [hGetD_app_ge bs _ (M + 1) (0, 0) (by omega) (by simp [hbs_len])]
        simp [hbs_len]
      have hP_getD_M2 : P.getD (M + 2) (0, 0) = (x_w, y_st) := by
        rw [hGetD_app_ge bs _ (M + 2) (0, 0) (by omega) (by simp [hbs_len])]
        simp [hbs_len, show M + 2 - (M + 1) = 1 by omega]

      let S_fn : ℕ → Set (ℝ × ℝ) := fun i =>
        segment ℝ (P.getD i (0, 0)) (P.getD ((i + 1) % (M + 3)) (0, 0))

      have hS_lt : ∀ k : ℕ, k < M →
          S_fn k = segment ℝ (bs.getD k (0, 0)) (bs.getD (k + 1) (0, 0)) := by
        intro k hk
        dsimp [S_fn]
        rw [Nat.mod_eq_of_lt (by omega), hP_getD_lt k (by omega), hP_getD_lt (k + 1) (by omega)]
      have hS_M : S_fn M = segment ℝ (bs.getD M (0, 0)) (x_w, y_en) := by
        dsimp [S_fn]
        rw [Nat.mod_eq_of_lt (by omega), hP_getD_lt M le_rfl, hP_getD_M1]
      have hS_M1 : S_fn (M + 1) = segment ℝ (x_w, y_en) (x_w, y_st) := by
        dsimp [S_fn]
        rw [Nat.mod_eq_of_lt (by omega), hP_getD_M1, hP_getD_M2]
      have hS_M2 : S_fn (M + 2) = segment ℝ (x_w, y_st) (bs.getD 0 (0, 0)) := by
        dsimp [S_fn]
        rw [show (M + 2 + 1) % (M + 3) = 0 by simp, hP_getD_M2, hP_getD_lt 0 (by omega)]

      have hProp_lt : ∀ k : ℕ, k < M → ∀ p ∈ S_fn k,
          |p.1| < 1 ∧
          (p.2 = y_st → k = 0 ∧ p = bs.getD 0 (0, 0)) ∧
          (p.2 = y_en → k = M - 1 ∧ p = bs.getD M (0, 0)) := by
        intro k hk p hp
        rw [hS_lt k hk, segment_eq_image] at hp
        rcases hp with ⟨α, hα, rfl⟩
        have hS := hSeg ⟨k, by dsimp [M] at hk ⊢; exact hk⟩ α hα
        dsimp only at hS
        refine ⟨hS.1, ?_, ?_⟩
        · intro hy
          obtain ⟨hk0, hα0⟩ := hS.2.2.1.mp hy
          subst hk0; subst hα0
          simp
        · intro hy
          obtain ⟨hk1, hα1⟩ := hS.2.2.2.mp hy
          have hk_eq : k = M - 1 := by dsimp [M] at hk1 ⊢; omega
          subst hα1
          refine ⟨hk_eq, ?_⟩
          dsimp only
          rw [sub_self, zero_smul, zero_add, one_smul, show k + 1 = M by dsimp [M] at hk1 ⊢; omega]

      have hProp_M : ∀ p ∈ S_fn M,
          p.2 = y_en ∧ (|p.1| = 1 → p = (x_w, y_en)) := by
        intro p hp
        rw [hS_M, segment_eq_image] at hp
        rcases hp with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have hp2 : ((1 - α) • bs.getD M (0, 0) + α • (x_w, y_en)).2 = y_en := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hbM.2]; ring
        refine ⟨hp2, ?_⟩
        intro hp1_abs
        have hα_eq1 : α = 1 := by
          by_contra hne1
          have hlt1 : α < 1 := lt_of_le_of_ne hα1 hne1
          have htri : |((1 - α) • bs.getD M (0, 0) + α • (x_w, y_en)).1| < 1 := by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc |(1 - α) * (bs.getD M (0, 0)).1 + α * x_w|
                ≤ |(1 - α) * (bs.getD M (0, 0)).1| + |α * x_w| := abs_add_le _ _
              _ = (1 - α) * |(bs.getD M (0, 0)).1| + α * |x_w| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hα1]), abs_of_nonneg hα0]
              _ < (1 - α) * 1 + α * 1 := by
                  rw [hx_abs]; nlinarith only [hlt1, hbM.1]
              _ = 1 := by ring
          linarith only [hp1_abs, htri]
        subst hα_eq1; simp

      have hProp_M1 : ∀ p ∈ S_fn (M + 1),
          p.1 = x_w ∧ |p.1| = 1 ∧
          (p.2 = y_en → p = (x_w, y_en)) ∧
          (p.2 = y_st → p = (x_w, y_st)) := by
        intro p hp
        rw [hS_M1, segment_eq_image] at hp
        rcases hp with ⟨α, _, rfl⟩
        have hp1 : ((1 - α) • (x_w, y_en) + α • (x_w, y_st)).1 = x_w := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        refine ⟨hp1, by rw [hp1, hx_abs], ?_, ?_⟩
        · intro hy
          ext
          · exact hp1
          · exact hy
        · intro hy
          ext
          · exact hp1
          · exact hy

      have hProp_M2 : ∀ p ∈ S_fn (M + 2),
          p.2 = y_st ∧ (|p.1| = 1 → p = (x_w, y_st)) := by
        intro p hp
        rw [hS_M2, segment_eq_image] at hp
        rcases hp with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have hp2 : ((1 - α) • (x_w, y_st) + α • bs.getD 0 (0, 0)).2 = y_st := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hb0.2]; ring
        refine ⟨hp2, ?_⟩
        intro hp1_abs
        have hα_eq0 : α = 0 := by
          by_contra hne0
          have hgt0 : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hne0)
          have htri : |((1 - α) • (x_w, y_st) + α • bs.getD 0 (0, 0)).1| < 1 := by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc |(1 - α) * x_w + α * (bs.getD 0 (0, 0)).1|
                ≤ |(1 - α) * x_w| + |α * (bs.getD 0 (0, 0)).1| := abs_add_le _ _
              _ = (1 - α) * |x_w| + α * |(bs.getD 0 (0, 0)).1| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hα1]), abs_of_nonneg hα0]
              _ < (1 - α) * 1 + α * 1 := by
                  rw [hx_abs]; nlinarith only [hgt0, hb0.1]
              _ = 1 := by ring
          linarith only [hp1_abs, htri]
        subst hα_eq0; simp

      have hSeg_eq_Sfn : ∀ i : Fin P.length,
          segment ℝ (P[i.val]'i.isLt)
            (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = S_fn i.val := by
        intro i
        dsimp [S_fn]
        rw [← hGetD_eq_getElem P i.val i.isLt (0, 0),
            ← hGetD_eq_getElem P ((i.val + 1) % P.length)
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (0, 0),
            hmod_P]

      have hSimple : IsSimplePoly2D P := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro i
          have hi_lt : i.val < M + 3 := by have := i.isLt; omega
          rw [← hGetD_eq_getElem P i.val i.isLt (0, 0),
              ← hGetD_eq_getElem P ((i.val + 1) % P.length)
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (0, 0),
              hmod_P]
          by_cases hiM : i.val < M
          · rw [Nat.mod_eq_of_lt (by omega), hP_getD_lt i.val (by omega),
                hP_getD_lt (i.val + 1) (by omega)]
            exact hNe ⟨i.val, by dsimp [M] at hiM ⊢; exact hiM⟩
          · have hcases : i.val = M ∨ i.val = M + 1 ∨ i.val = M + 2 := by omega
            rcases hcases with hM0 | hM1 | hM2
            · rw [hM0, Nat.mod_eq_of_lt (by omega), hP_getD_lt M le_rfl, hP_getD_M1]
              intro hEq
              have h1 := congrArg Prod.fst hEq
              have habs : |(bs.getD M (0, 0)).1| = 1 := by dsimp at h1; rw [h1, hx_abs]
              linarith only [hbM.1, habs]
            · rw [hM1, Nat.mod_eq_of_lt (by omega), hP_getD_M1, hP_getD_M2]
              intro hEq
              exact hy_ne (congrArg Prod.snd hEq).symm
            · rw [hM2, show (M + 2 + 1) % (M + 3) = 0 by simp, hP_getD_M2,
                  hP_getD_lt 0 (by omega)]
              intro hEq
              have h1 := congrArg Prod.fst hEq
              have habs : |(bs.getD 0 (0, 0)).1| = 1 := by dsimp at h1; rw [← h1, hx_abs]
              linarith only [hb0.1, habs]
        · intro i p hp
          have hi_lt : i.val < M + 3 := by have := i.isLt; omega
          have hi1_lt : (i.val + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
          have hi2_lt : (i.val + 2) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
          have hp1 : p ∈ S_fn i.val := by rw [← hSeg_eq_Sfn i]; exact hp.1
          have hp2 : p ∈ S_fn ((i.val + 1) % (M + 3)) := by
            have h := hp.2
            rw [← hGetD_eq_getElem P ((i.val + 1) % P.length) hi1_lt (0, 0),
                ← hGetD_eq_getElem P ((i.val + 2) % P.length) hi2_lt (0, 0),
                hmod_P, hmod_P] at h
            dsimp [S_fn]
            rwa [Nat.mod_add_mod]
          rw [Set.mem_singleton_iff, ← hGetD_eq_getElem P ((i.val + 1) % P.length) hi1_lt (0, 0),
              hmod_P]
          by_cases hiM1 : i.val + 1 < M
          · have hm1 : (i.val + 1) % (M + 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm1] at hp2 ⊢
            rw [hP_getD_lt (i.val + 1) (by omega)]
            rw [hS_lt i.val (by omega)] at hp1
            rw [hS_lt (i.val + 1) hiM1] at hp2
            exact hAdj i.val (by omega) ⟨hp1, hp2⟩
          · have hcases : i.val = M - 1 ∨ i.val = M ∨ i.val = M + 1 ∨ i.val = M + 2 := by omega
            rcases hcases with hMm1 | hM0 | hM1 | hM2
            · have hm1 : (i.val + 1) % (M + 3) = M := by
                rw [hMm1, show M - 1 + 1 = M by omega]; exact Nat.mod_eq_of_lt (by omega)
              rw [hm1] at hp2 ⊢
              rw [hP_getD_lt M le_rfl]
              exact ((hProp_lt i.val (by omega) p hp1).2.2 (hProp_M p hp2).1).2
            · have hm1 : (i.val + 1) % (M + 3) = M + 1 := by
                rw [hM0]; exact Nat.mod_eq_of_lt (by omega)
              rw [hm1] at hp2 ⊢
              rw [hP_getD_M1]
              rw [hM0] at hp1
              exact (hProp_M1 p hp2).2.2.1 (hProp_M p hp1).1
            · have hm1 : (i.val + 1) % (M + 3) = M + 2 := by
                rw [hM1]; exact Nat.mod_eq_of_lt (by omega)
              rw [hm1] at hp2 ⊢
              rw [hP_getD_M2]
              rw [hM1] at hp1
              exact (hProp_M1 p hp1).2.2.2 (hProp_M2 p hp2).1
            · have hm1 : (i.val + 1) % (M + 3) = 0 := by rw [hM2]; simp
              rw [hm1] at hp2 ⊢
              rw [hP_getD_lt 0 (by omega)]
              rw [hM2] at hp1
              exact ((hProp_lt 0 (by omega) p hp2).2.1 (hProp_M2 p hp1).1).2
        · intro i j hij hij1 hji1
          rw [hSeg_eq_Sfn i, hSeg_eq_Sfn j, Set.disjoint_left]
          intro p hp_i hp_j
          have hi_lt : i.val < M + 3 := by have := i.isLt; omega
          have hj_lt : j.val < M + 3 := by have := j.isLt; omega
          rw [hmod_P] at hij1 hji1
          have hPairDisj : ∀ a b : ℕ, a < M + 3 → b < M + 3 →
              a ≠ b → (a + 1) % (M + 3) ≠ b → (b + 1) % (M + 3) ≠ a →
              p ∈ S_fn a → p ∈ S_fn b → False := by
            have hBase : ∀ a b : ℕ, a < M + 3 → b < M + 3 → a < b →
                (a + 1) % (M + 3) ≠ b → (b + 1) % (M + 3) ≠ a →
                p ∈ S_fn a → p ∈ S_fn b → False := by
              intro a b ha hb hab hab1 hba1 hpa hpb
              by_cases hbM : b < M
              · have haM : a < M := by omega
                rw [Nat.mod_eq_of_lt (by omega)] at hab1
                rw [hS_lt a haM] at hpa
                rw [hS_lt b hbM] at hpb
                exact Set.disjoint_left.mp
                  (hDisj ⟨a, by dsimp [M] at haM ⊢; exact haM⟩
                         ⟨b, by dsimp [M] at hbM ⊢; exact hbM⟩
                         (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)) hpa hpb
              · have hbcases : b = M ∨ b = M + 1 ∨ b = M + 2 := by omega
                rcases hbcases with rfl | rfl | rfl
                · have haM : a < M := hab
                  rw [Nat.mod_eq_of_lt (by omega)] at hab1
                  have hk_eq := ((hProp_lt a haM p hpa).2.2 (hProp_M p hpb).1).1
                  omega
                · have ha_le : a ≤ M := by omega
                  rcases lt_or_eq_of_le ha_le with haM | rfl
                  · have h1 := (hProp_lt a haM p hpa).1
                    have h2 := (hProp_M1 p hpb).2.1
                    linarith only [h1, h2]
                  · rw [Nat.mod_eq_of_lt (by omega)] at hab1
                    exact hab1 rfl
                · have hm_b : (M + 2 + 1) % (M + 3) = 0 := by simp
                  rw [hm_b] at hba1
                  have ha_cases : a < M ∨ a = M ∨ a = M + 1 := by omega
                  rcases ha_cases with haM | rfl | rfl
                  · have hk0 := ((hProp_lt a haM p hpa).2.1 (hProp_M2 p hpb).1).1
                    exact hba1 hk0.symm
                  · exact hy_ne ((hProp_M2 p hpb).1.symm.trans (hProp_M p hpa).1)
                  · rw [Nat.mod_eq_of_lt (by omega)] at hab1
                    exact hab1 rfl
            intro a b ha hb hab hab1 hba1 hpa hpb
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact hBase a b ha hb hlt hab1 hba1 hpa hpb
            · exact hBase b a hb ha hgt hba1 hab1 hpb hpa
          exact hPairDisj i.val j.val hi_lt hj_lt hij hij1 hji1 hp_i hp_j

      have hEdges : polyEdgeSet2D P =
          polyArcSet2D bs ∪ segment ℝ (x_w, y_st) (x_w, y_en) ∪
            segment ℝ (bs.getD 0 (0, 0)) (x_w, y_st) ∪
            segment ℝ (bs.getD M (0, 0)) (x_w, y_en) := by
        ext p
        simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hp_i⟩
          rw [hSeg_eq_Sfn i] at hp_i
          have hi_lt : i.val < M + 3 := by have := i.isLt; omega
          by_cases hiM : i.val < M
          · left; left; left
            rw [hArc_iff]
            rw [hS_lt i.val hiM] at hp_i
            exact ⟨⟨i.val, by dsimp [M] at hiM ⊢; exact hiM⟩, hp_i⟩
          · have hcases : i.val = M ∨ i.val = M + 1 ∨ i.val = M + 2 := by omega
            rcases hcases with hM0 | hM1 | hM2
            · right; rwa [hM0, hS_M] at hp_i
            · left; left; right
              rw [hM1, hS_M1, segment_symm ℝ] at hp_i; exact hp_i
            · left; right
              rw [hM2, hS_M2, segment_symm ℝ] at hp_i; exact hp_i
        · rintro (((h_arc | h_wall) | h_0) | h_M)
          · rw [hArc_iff] at h_arc
            rcases h_arc with ⟨k, hk_seg⟩
            have hkM : k.val < M := k.isLt
            have hkP : k.val < P.length := by rw [hP_len]; omega
            refine ⟨⟨k.val, hkP⟩, ?_⟩
            rw [hSeg_eq_Sfn ⟨k.val, hkP⟩]; dsimp only; rwa [hS_lt k.val hkM]
          · have hP1 : M + 1 < P.length := by rw [hP_len]; omega
            refine ⟨⟨M + 1, hP1⟩, ?_⟩
            rw [hSeg_eq_Sfn ⟨M + 1, hP1⟩]; dsimp only
            rwa [hS_M1, segment_symm ℝ]
          · have hP2 : M + 2 < P.length := by rw [hP_len]; omega
            refine ⟨⟨M + 2, hP2⟩, ?_⟩
            rw [hSeg_eq_Sfn ⟨M + 2, hP2⟩]; dsimp only
            rwa [hS_M2, segment_symm ℝ]
          · have hP0 : M < P.length := by rw [hP_len]; omega
            refine ⟨⟨M, hP0⟩, ?_⟩
            rw [hSeg_eq_Sfn ⟨M, hP0⟩]; dsimp only
            rwa [hS_M]

      have hRay : ∀ x : ℝ × ℝ,
          wRay P x =
            ((List.range M).map (fun k =>
              edgeCrossInt (bs.getD k (0, 0)) (bs.getD (k + 1) (0, 0)) x)).sum +
            edgeCrossInt (x_w, y_en) (x_w, y_st) x := by
        intro x
        unfold wRay
        let g : ℕ → ℤ := fun k =>
          edgeCrossInt (P.getD k (0, 0)) (P.getD ((k + 1) % (M + 3)) (0, 0)) x
        have hmap_eq : (List.finRange P.length).map (fun i =>
            edgeCrossInt (P[i.val]'i.isLt)
              (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
            (List.range (M + 3)).map g := by
          have hfun : (fun i : Fin P.length =>
              edgeCrossInt (P[i.val]'i.isLt)
                (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
              g ∘ Fin.val := by
            funext i
            dsimp [g]
            rw [← hGetD_eq_getElem P i.val i.isLt (0, 0),
                ← hGetD_eq_getElem P ((i.val + 1) % P.length)
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (0, 0),
                hmod_P]
          rw [hfun, ← List.map_map, hFinRange_val, hP_len]
        rw [hmap_eq]
        have hrng : List.range (M + 3) = List.range M ++ [M, M + 1, M + 2] := by
          rw [show M + 3 = (M + 2) + 1 by omega, List.range_succ,
              show M + 2 = (M + 1) + 1 by omega, List.range_succ,
              List.range_succ, List.append_assoc, List.append_assoc]
          rfl
        rw [hrng, List.map_append, List.sum_append]
        have hprefix : (List.range M).map g =
            (List.range M).map (fun k =>
              edgeCrossInt (bs.getD k (0, 0)) (bs.getD (k + 1) (0, 0)) x) := by
          refine List.map_congr_left (fun k hk => ?_)
          have hkM : k < M := List.mem_range.mp hk
          dsimp [g]
          rw [Nat.mod_eq_of_lt (by omega), hP_getD_lt k (by omega), hP_getD_lt (k + 1) (by omega)]
        have hgM : g M = 0 := by
          dsimp [g]
          rw [Nat.mod_eq_of_lt (by omega), hP_getD_lt M le_rfl, hP_getD_M1]
          exact hEC_horiz _ _ x hbM.2
        have hgM1 : g (M + 1) = edgeCrossInt (x_w, y_en) (x_w, y_st) x := by
          dsimp [g]
          rw [Nat.mod_eq_of_lt (by omega), hP_getD_M1, hP_getD_M2]
        have hgM2 : g (M + 2) = 0 := by
          dsimp [g]
          rw [show (M + 2 + 1) % (M + 3) = 0 by simp, hP_getD_M2, hP_getD_lt 0 (by omega)]
          exact hEC_horiz _ _ x hb0.2.symm
        rw [hprefix]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hgM, hgM1, hgM2]
        omega

      exact ⟨hSimple, hEdges, hRay⟩

    intro fwd x_wall y_start as hxw hyst hlen2 N y_end hNe hAdj hDisj hSeg
    have hValid : IsValidBoxArc y_start as := ⟨hlen2, hNe, hAdj, hDisj, hSeg⟩
    have hM_pos : 1 ≤ N := by dsimp [N]; omega
    have hx_abs : |x_wall| = 1 := by rcases hxw with rfl | rfl <;> norm_num

    have hAll_from_fwd : ∀ (y_st : ℝ) (bs : List (ℝ × ℝ)),
        (y_st = 1 ∨ y_st = -1) →
        IsValidBoxArc y_st bs →
        let M := bs.length - 1
        let Q := bs ++ [(x_wall, -y_st), (x_wall, y_st)]
        IsSimplePoly2D Q ∧
        (∀ x : ℝ × ℝ, 1 < x.1 → wRay Q x = 0) ∧
        (x_wall = 1 → ∀ q : ℝ × ℝ, q.1 < 1 → |q.2| < 1 →
          (∀ w ∈ polyArcSet2D bs, w.2 = q.2 → w.1 ≤ q.1) → wRay Q q ≠ 0) := by
      intro y_st bs hyst' hV
      obtain ⟨hS, _, hR⟩ := hBoxCapFwd x_wall y_st bs hxw hyst' hV
      have hM1 : 1 ≤ bs.length - 1 := by have := hV.1; omega
      have hv_lt1 : ∀ m : ℕ, m ≤ bs.length - 1 → |(bs.getD m (0, 0)).1| < 1 := by
        intro m hm
        by_cases hmlt : m < bs.length - 1
        · have h0 := hV.2.2.2.2 ⟨m, hmlt⟩ 0 ⟨le_rfl, zero_le_one⟩
          dsimp only at h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
          exact h0.1
        · have hm_eq : m = bs.length - 1 := by omega
          have h1 := hV.2.2.2.2 ⟨bs.length - 1 - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩
          dsimp only at h1
          simp only [sub_self, zero_smul, zero_add, one_smul,
            show bs.length - 1 - 1 + 1 = bs.length - 1 by omega] at h1
          rw [hm_eq]; exact h1.1
      refine ⟨hS, ?_, ?_⟩
      · intro x hx1
        rw [hR x]
        have hsum0 : ((List.range (bs.length - 1)).map (fun k =>
            edgeCrossInt (bs.getD k (0, 0)) (bs.getD (k + 1) (0, 0)) x)).sum = 0 := by
          have hall0 : ∀ z ∈ (List.range (bs.length - 1)).map (fun k =>
              edgeCrossInt (bs.getD k (0, 0)) (bs.getD (k + 1) (0, 0)) x), z = 0 := by
            intro z hz
            rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
            have hk' : k < bs.length - 1 := List.mem_range.mp hk
            have hk0 := (abs_lt.mp (hv_lt1 k (by omega))).2
            have hk1 := (abs_lt.mp (hv_lt1 (k + 1) (by omega))).2
            exact hEC_left _ _ x (by linarith only [hk0, hx1]) (by linarith only [hk1, hx1])
          exact List.sum_eq_zero hall0
        have hwall0 : edgeCrossInt (x_wall, -y_st) (x_wall, y_st) x = 0 := by
          have hxw_le : x_wall ≤ 1 := (abs_le.mp (le_of_eq hx_abs)).2
          exact hEC_left _ _ x (by linarith only [hxw_le, hx1]) (by linarith only [hxw_le, hx1])
        rw [hsum0, hwall0, add_zero]
      · intro hxw1 q hq1 hq2 hno_right
        rw [hR q]
        have hsum0 : ((List.range (bs.length - 1)).map (fun k =>
            edgeCrossInt (bs.getD k (0, 0)) (bs.getD (k + 1) (0, 0)) q)).sum = 0 := by
          refine List.sum_eq_zero (fun z hz => ?_)
          rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
          have hk' : k < bs.length - 1 := List.mem_range.mp hk
          refine hEC_no_hit _ _ q (fun w hw hwq => hno_right w ?_ hwq)
          rw [hArc_iff]
          exact ⟨⟨k, hk'⟩, hw⟩
        rw [hsum0, zero_add, hxw1, hEC_cobdry (1, -y_st) (1, y_st) q hq1 hq1]
        rcases abs_lt.mp hq2 with ⟨hq_lo, hq_hi⟩
        rcases hyst' with rfl | rfl
        · have hle : (-1 : ℝ) ≤ q.2 := le_of_lt hq_lo
          have hnot : ¬ ((1 : ℝ) ≤ q.2) := not_le.mpr hq_hi
          simp [hle, hnot]
        · have hle : (-1 : ℝ) ≤ q.2 := le_of_lt hq_lo
          have hnot : ¬ ((1 : ℝ) ≤ q.2) := not_le.mpr hq_hi
          simp [hle, hnot]

    cases hfwd : fwd
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hyst_neg : -y_start = 1 ∨ -y_start = -1 := by
        rcases hyst with rfl | rfl <;> simp
      obtain ⟨hValid_rev, hArc_rev⟩ := hRevArc y_start as hValid
      obtain ⟨_, hEdges_rev, hRay_rev⟩ :=
        hBoxCapFwd x_wall (-y_start) as.reverse hxw hyst_neg hValid_rev
      obtain ⟨hSimple_rev, hExt_rev, hJump_rev⟩ :=
        hAll_from_fwd (-y_start) as.reverse hyst_neg hValid_rev
      dsimp only [y_end] at hSimple_rev hEdges_rev hRay_rev hExt_rev hJump_rev ⊢
      rw [neg_neg] at hSimple_rev hEdges_rev hRay_rev hExt_rev hJump_rev
      have hrev0 : as.reverse.getD 0 (0, 0) = as.getD N (0, 0) := by
        exact hGetD_rev as 0 (0, 0) (by omega)
      have hrevN : as.reverse.getD (as.reverse.length - 1) (0, 0) = as.getD 0 (0, 0) := by
        rw [List.length_reverse, hGetD_rev as (as.length - 1) (0, 0) (by omega), Nat.sub_self]
      have hEdges_clean : polyEdgeSet2D (as.reverse ++ [(x_wall, y_start), (x_wall, -y_start)]) =
          polyArcSet2D as ∪ segment ℝ (x_wall, y_start) (x_wall, -y_start) ∪
            segment ℝ (as.getD 0 (0, 0)) (x_wall, y_start) ∪
            segment ℝ (as.getD N (0, 0)) (x_wall, -y_start) := by
        rw [hEdges_rev, hArc_rev, hrev0, hrevN,
            segment_symm ℝ (x_wall, -y_start) (x_wall, y_start)]
        ext p; simp only [Set.mem_union]; tauto
      refine ⟨hSimple_rev, hEdges_clean, hExt_rev, ?_, ?_⟩
      · rintro ⟨hxw_eq, hyst_eq, hv_34⟩
        have hsign : nobsSideSign false = -1 := rfl
        rw [hsign] at hxw_eq ⊢
        have hxw1 : x_wall = 1 := by linarith only [hxw_eq]
        have hx_pt : (-3 / 4 * (-1 : ℝ), (0 : ℝ)) = (3 / 4, 0) := by ext <;> norm_num
        rw [hx_pt]
        refine ⟨?_, ?_⟩
        · rw [hEdges_clean]
          rintro (((h_arc | h_wall) | h_0) | h_N)
          · rw [hArc_iff] at h_arc
            rcases h_arc with ⟨k, hk_seg⟩
            rw [segment_eq_image] at hk_seg
            rcases hk_seg with ⟨α, ⟨hα0, hα1⟩, hEq⟩
            have hk0 : k.val < as.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
            have hk1 : k.val + 1 < as.length := Nat.add_lt_of_lt_sub k.isLt
            rw [hGetD_eq_getElem as k.val hk0, hGetD_eq_getElem as (k.val + 1) hk1] at hEq
            have h1 := congrArg Prod.fst hEq
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
            have hb_k := (abs_lt.mp (hv_34 ⟨k.val, hk0⟩)).2
            have hb_k1 := (abs_lt.mp (hv_34 ⟨k.val + 1, hk1⟩)).2
            dsimp only at hb_k hb_k1 h1
            rcases eq_or_lt_of_le hα0 with rfl | hα_pos
            · linarith only [h1, hb_k]
            · nlinarith only [h1, hb_k, hb_k1, hα_pos, hα1]
          · rw [segment_eq_image] at h_wall
            rcases h_wall with ⟨α, _, hEq⟩
            have h1 := congrArg Prod.fst hEq
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hxw1] at h1
            linarith only [h1]
          · rw [segment_eq_image] at h_0
            rcases h_0 with ⟨α, _, hEq⟩
            have hb0_2 : (as.getD 0 (0, 0)).2 = y_start := by
              have h0 := hSeg ⟨0, by dsimp [N] at hM_pos ⊢; omega⟩ 0 ⟨le_rfl, zero_le_one⟩
              dsimp only at h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
              exact h0.2.2.1.mpr (by simp)
            have h2 := congrArg Prod.snd hEq
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hb0_2, hyst_eq] at h2
            linarith only [h2]
          · rw [segment_eq_image] at h_N
            rcases h_N with ⟨α, _, hEq⟩
            have hbN_2 : (as.getD N (0, 0)).2 = -y_start := by
              have h1 := hSeg ⟨N - 1, by dsimp [N] at hM_pos ⊢; omega⟩ 1 ⟨zero_le_one, le_rfl⟩
              dsimp only at h1
              simp only [sub_self, zero_smul, zero_add, one_smul,
                show N - 1 + 1 = N by omega] at h1
              exact h1.2.2.2.mpr (by simp)
            have h2 := congrArg Prod.snd hEq
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hbN_2, hyst_eq] at h2
            linarith only [h2]
        · rw [hRay_rev (3 / 4, 0)]
          have hsum0 : ((List.range (as.reverse.length - 1)).map (fun k =>
              edgeCrossInt (as.reverse.getD k (0, 0)) (as.reverse.getD (k + 1) (0, 0))
                (3 / 4, 0))).sum = 0 := by
            refine List.sum_eq_zero (fun z hz => ?_)
            rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
            rw [List.mem_range, List.length_reverse] at hk
            have hk0 : as.length - 1 - k < as.length := by omega
            have hk1 : as.length - 1 - (k + 1) < as.length := by omega
            rw [hGetD_rev as k (0, 0) (by omega), hGetD_rev as (k + 1) (0, 0) (by omega),
                hGetD_eq_getElem as _ hk0, hGetD_eq_getElem as _ hk1]
            have hb_a := (abs_lt.mp (hv_34 ⟨as.length - 1 - k, hk0⟩)).2
            have hb_b := (abs_lt.mp (hv_34 ⟨as.length - 1 - (k + 1), hk1⟩)).2
            dsimp only at hb_a hb_b
            exact hEC_left _ _ (3 / 4, 0) (le_of_lt hb_a) (le_of_lt hb_b)
          rw [hsum0, zero_add, hxw1, hyst_eq, neg_neg,
              hEC_cobdry (1, -1) (1, 1) (3 / 4, 0) (by norm_num) (by norm_num)]
          norm_num
      · intro hxw1 q hq1 hq2 hno_right
        exact hJump_rev hxw1 q hq1 hq2 (by rwa [hArc_rev])
    · dsimp only
      simp only [↓reduceIte]
      obtain ⟨_, hEdges_fwd, hRay_fwd⟩ := hBoxCapFwd x_wall y_start as hxw hyst hValid
      obtain ⟨hSimple_fwd, hExt_fwd, hJump_fwd⟩ := hAll_from_fwd y_start as hyst hValid
      refine ⟨hSimple_fwd, hEdges_fwd, hExt_fwd, ?_, hJump_fwd⟩
      rintro ⟨hxw_eq, hyst_eq, hv_34⟩
      have hsign : nobsSideSign true = 1 := rfl
      rw [hsign] at hxw_eq ⊢
      have hxw_m1 : x_wall = -1 := by linarith only [hxw_eq]
      have hx_pt : (-3 / 4 * (1 : ℝ), (0 : ℝ)) = (-3 / 4, 0) := by ext <;> norm_num
      rw [hx_pt]
      have hb0_2 : (as.getD 0 (0, 0)).2 = -1 := by
        have h0 := hSeg ⟨0, by dsimp [N] at hM_pos ⊢; omega⟩ 0 ⟨le_rfl, zero_le_one⟩
        dsimp only at h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
        rw [← hyst_eq]; exact h0.2.2.1.mpr (by simp)
      have hbN_2 : (as.getD (as.length - 1) (0, 0)).2 = 1 := by
        have h1 := hSeg ⟨N - 1, by dsimp [N] at hM_pos ⊢; omega⟩ 1 ⟨zero_le_one, le_rfl⟩
        dsimp only at h1
        simp only [sub_self, zero_smul, zero_add, one_smul,
          show N - 1 + 1 = N by omega] at h1
        have := h1.2.2.2.mpr (by simp)
        dsimp [y_end] at this; rw [hyst_eq] at this; linarith only [this]
      refine ⟨?_, ?_⟩
      · rw [hEdges_fwd]
        rintro (((h_arc | h_wall) | h_0) | h_N)
        · rw [hArc_iff] at h_arc
          rcases h_arc with ⟨k, hk_seg⟩
          rw [segment_eq_image] at hk_seg
          rcases hk_seg with ⟨α, ⟨hα0, hα1⟩, hEq⟩
          have hk0 : k.val < as.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
          have hk1 : k.val + 1 < as.length := Nat.add_lt_of_lt_sub k.isLt
          rw [hGetD_eq_getElem as k.val hk0, hGetD_eq_getElem as (k.val + 1) hk1] at hEq
          have h1 := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
          have hb_k := (abs_lt.mp (hv_34 ⟨k.val, hk0⟩)).1
          have hb_k1 := (abs_lt.mp (hv_34 ⟨k.val + 1, hk1⟩)).1
          dsimp only at hb_k hb_k1 h1
          rcases eq_or_lt_of_le hα0 with rfl | hα_pos
          · linarith only [h1, hb_k]
          · nlinarith only [h1, hb_k, hb_k1, hα_pos, hα1]
        · rw [segment_eq_image] at h_wall
          rcases h_wall with ⟨α, _, hEq⟩
          have h1 := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hxw_m1] at h1
          linarith only [h1]
        · rw [segment_eq_image] at h_0
          rcases h_0 with ⟨α, _, hEq⟩
          have h2 := congrArg Prod.snd hEq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hb0_2, hyst_eq] at h2
          linarith only [h2]
        · rw [segment_eq_image] at h_N
          rcases h_N with ⟨α, _, hEq⟩
          have h2 := congrArg Prod.snd hEq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hbN_2, hyst_eq] at h2
          linarith only [h2]
      · rw [hRay_fwd (-3 / 4, 0)]
        let ind : ℕ → ℤ := fun m => if (as.getD m (0, 0)).2 ≤ (0 : ℝ) then 1 else 0
        have hmap_tele : (List.range N).map (fun k =>
            edgeCrossInt (as.getD k (0, 0)) (as.getD (k + 1) (0, 0)) (-3 / 4, 0)) =
            (List.range N).map (fun k => ind k - ind (k + 1)) := by
          refine List.map_congr_left (fun k hk => ?_)
          have hkN : k < N := List.mem_range.mp hk
          have hk0 : k < as.length := by dsimp [N] at hkN; omega
          have hk1 : k + 1 < as.length := by dsimp [N] at hkN; omega
          have ha := (abs_lt.mp (hv_34 ⟨k, hk0⟩)).1
          have hb := (abs_lt.mp (hv_34 ⟨k + 1, hk1⟩)).1
          dsimp only at ha hb
          rw [← hGetD_eq_getElem as k hk0 (0, 0)] at ha
          rw [← hGetD_eq_getElem as (k + 1) hk1 (0, 0)] at hb
          exact hEC_cobdry _ _ (-3 / 4, 0) (by dsimp; linarith only [ha]) (by dsimp; linarith only [hb])
        have hwall0 : edgeCrossInt (x_wall, -y_start) (x_wall, y_start) (-3 / 4, 0) = 0 := by
          rw [hxw_m1]
          exact hEC_left _ _ (-3 / 4, 0) (by norm_num) (by norm_num)
        change ((List.range N).map _).sum + _ = 1
        rw [hmap_tele, List.sum_range_sub' N ind, hwall0, add_zero]
        dsimp [ind, N]
        rw [hb0_2, hbN_2]
        norm_num

  have hStack : ∀ (σ_side_sel : Bool) (u_lo u_hi ρ₀ c : ℝ)
      (qs : List (ℝ × ℝ)) (α_line β_line : ℕ → ℝ) (f : ℝ × ℝ → ℝ),
      0 < u_lo → u_lo < u_hi → u_hi ≤ ρ₀ / 4 →
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      2 ≤ qs.length →
      (let σ := nobsSideSign σ_side_sel
       let N := qs.length - 1
       α_line 0 = 0 → β_line 0 = -1 → α_line N = 0 → β_line N = 1 →
       (∀ k : ℕ, k < N → ∀ u ∈ Set.Icc u_lo u_hi,
         α_line k * u + β_line k < α_line (k + 1) * u + β_line (k + 1)) →
       (∀ m : Fin qs.length,
         let qm := qs[m.val]'m.isLt
         let um := σ * (qm.1 + 1 / 2)
         um ∈ Set.Ioo u_lo u_hi ∧ qm.2 = α_line m.val * um + β_line m.val) →
       (∀ p ∈ closedSquare2 1, 0 ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ u_lo → f p < c) →
       (∀ p ∈ closedSquare2 1, u_hi ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 → c < f p) →
       (∀ m : Fin qs.length, f (qs[m.val]'m.isLt) = c) →
       (∀ k : ℕ, k < N → ∃ a_f b_f d_f : ℝ,
         ∀ p ∈ closedSquare2 1,
           u_lo ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ u_hi →
           α_line k * (σ * (p.1 + 1 / 2)) + β_line k ≤ p.2 →
           p.2 ≤ α_line (k + 1) * (σ * (p.1 + 1 / 2)) + β_line (k + 1) →
           f p = a_f * p.1 + b_f * p.2 + d_f) →
       (∀ m : Fin qs.length, |(qs[m.val]'m.isLt).1| < 3 / 4) ∧
       (∀ k : Fin N, qs.getD k.val (0, 0) ≠ qs.getD (k.val + 1) (0, 0)) ∧
       (∀ k : ℕ, k + 2 < qs.length →
         segment ℝ (qs.getD k (0, 0)) (qs.getD (k + 1) (0, 0)) ∩
           segment ℝ (qs.getD (k + 1) (0, 0)) (qs.getD (k + 2) (0, 0)) ⊆
           {qs.getD (k + 1) (0, 0)}) ∧
       (∀ i j : Fin N,
         i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
         Disjoint (segment ℝ (qs.getD i.val (0, 0)) (qs.getD (i.val + 1) (0, 0)))
                  (segment ℝ (qs.getD j.val (0, 0)) (qs.getD (j.val + 1) (0, 0)))) ∧
       (∀ k : Fin N, ∀ α ∈ Set.Icc (0 : ℝ) 1,
         let q_pt := (1 - α) • qs.getD k.val (0, 0) + α • qs.getD (k.val + 1) (0, 0)
         u_lo < σ * (q_pt.1 + 1 / 2) ∧ σ * (q_pt.1 + 1 / 2) < u_hi ∧
         |q_pt.1| < 1 ∧ |q_pt.2| ≤ 1 ∧
         (q_pt.2 = -1 ↔ (k.val = 0 ∧ α = 0)) ∧
         (q_pt.2 = 1 ↔ (k.val + 1 = N ∧ α = 1)) ∧
         f q_pt = c) ∧
       (∀ p ∈ closedSquare2 1,
         0 ≤ σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 → f p = c →
         (p ∈ polyArcSet2D qs ∧
          ∃ q_hi ∈ closedSquare2 1,
            0 ≤ σ * (q_hi.1 + 1 / 2) ∧ σ * (q_hi.1 + 1 / 2) ≤ ρ₀ / 2 ∧
            ∀ lam ∈ Set.Ioc (0 : ℝ) 1, c < f ((1 - lam) • p + lam • q_hi))) ∧
       (∀ p ∈ closedSquare2 1, p.2 = -1 →
         ((σ * (p.1 + 1 / 2) ≤ 0 ∨
           (0 ≤ σ * (p.1 + 1 / 2) ∧ σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 ∧ f p ≤ c)) ↔
          p ∈ segment ℝ (-σ, -1) (qs.getD 0 (0, 0)))) ∧
       (∀ p ∈ closedSquare2 1, p.2 = 1 →
         ((σ * (p.1 + 1 / 2) ≤ 0 ∨
           (0 ≤ σ * (p.1 + 1 / 2) ∧ σ * (p.1 + 1 / 2) ≤ ρ₀ / 2 ∧ f p ≤ c)) ↔
          p ∈ segment ℝ (-σ, 1) (qs.getD N (0, 0)))) ∧
       (∀ p ∈ closedSquare2 1,
         u_lo < σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) < u_hi → f p < c →
         ∃ q_lo ∈ closedSquare2 1,
           σ * (q_lo.1 + 1 / 2) = u_lo ∧ |q_lo.2| < 1 ∧
           ∀ r ∈ segment ℝ p q_lo,
             r ∈ closedSquare2 1 ∧ u_lo ≤ σ * (r.1 + 1 / 2) ∧ σ * (r.1 + 1 / 2) ≤ u_hi ∧ f r < c) ∧
       (∀ p ∈ closedSquare2 1,
         u_lo < σ * (p.1 + 1 / 2) → σ * (p.1 + 1 / 2) < u_hi → c < f p →
         ∃ q_hi ∈ closedSquare2 1,
           σ * (q_hi.1 + 1 / 2) = u_hi ∧
           ∀ r ∈ segment ℝ p q_hi,
             r ∈ closedSquare2 1 ∧ u_lo ≤ σ * (r.1 + 1 / 2) ∧ σ * (r.1 + 1 / 2) ≤ u_hi ∧ c < f r)) := by
    intro σ_side_sel u_lo u_hi ρ₀ c qs α_line β_line f
      hu_lo_pos hu_lo_lt_hi hu_hi_le_ρ04 hρ₀ hqs_len2
      σ N hα0 hβ0 hαN hβN h_ord h_qm h_flo h_fhi h_fqm h_aff

    have hGetD_eq_getElem : ∀ {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) (d : α),
        l.getD i d = l[i]'hi := by
      intro α l i hi d
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

    have hσ_cases : σ = 1 ∨ σ = -1 := by
      cases σ_side_sel <;> simp [σ, nobsSideSign]
    have hσ_sq : σ * σ = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> ring
    have hσ_abs : |σ| = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
    have hσ_ne : σ ≠ 0 := by rcases hσ_cases with h | h <;> linarith only [h]

    have hN_pos : 1 ≤ N := by dsimp [N]; omega
    have hqs_N1 : qs.length = N + 1 := by dsimp [N]; omega

    let u_fn : ℝ × ℝ → ℝ := fun p => σ * (p.1 + 1 / 2)
    let L_fn : ℕ → ℝ → ℝ := fun m u => α_line m * u + β_line m

    have hu_aff : ∀ (α : ℝ) (p q : ℝ × ℝ),
        u_fn ((1 - α) • p + α • q) = (1 - α) * u_fn p + α * u_fn q := by
      intro α p q
      dsimp only [u_fn]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring

    have hp1_from_u : ∀ p : ℝ × ℝ, p.1 = -1 / 2 + σ * u_fn p := by
      intro p
      calc p.1 = -1 / 2 + (σ * σ) * (p.1 + 1 / 2) := by rw [hσ_sq]; ring
        _ = -1 / 2 + σ * u_fn p := by dsimp [u_fn]; ring

    have hx_abs_34 : ∀ u : ℝ, 0 ≤ u → u ≤ ρ₀ / 2 → |-1 / 2 + σ * u| < 3 / 4 := by
      intro u hu0 hurho
      have hρ2 : ρ₀ ≤ 1 / 8 := hρ₀.2
      have hsu : |σ * u| ≤ 1 / 16 := by
        rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg hu0]
        linarith only [hurho, hρ2]
      rcases abs_le.mp hsu with ⟨hlo, hhi⟩
      exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

    have hL_aff : ∀ (m : ℕ) (α u₁ u₂ : ℝ),
        L_fn m ((1 - α) * u₁ + α * u₂) = (1 - α) * L_fn m u₁ + α * L_fn m u₂ := by
      intro m α u₁ u₂; dsimp [L_fn]; ring

    have hL0 : ∀ u : ℝ, L_fn 0 u = -1 := by intro u; dsimp [L_fn]; rw [hα0, hβ0]; ring
    have hLN : ∀ u : ℝ, L_fn N u = 1 := by intro u; dsimp [L_fn]; rw [hαN, hβN]; ring

    have hL_lt : ∀ i j : ℕ, i < j → j ≤ N → ∀ u ∈ Set.Icc u_lo u_hi, L_fn i u < L_fn j u := by
      intro i j hij hjN u hu
      induction j with
      | zero => omega
      | succ m ih =>
        have hm_lt : m < N := by omega
        have hstep := h_ord m hm_lt u hu
        by_cases him : i < m
        · exact lt_trans (ih him (by omega)) hstep
        · have hi_eq : i = m := by omega
          rwa [hi_eq]

    have hL_le : ∀ i j : ℕ, i ≤ j → j ≤ N → ∀ u ∈ Set.Icc u_lo u_hi, L_fn i u ≤ L_fn j u := by
      intro i j hij hjN u hu
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact le_of_lt (hL_lt i j hlt hjN u hu)
      · exact le_rfl

    have hVert_props : ∀ m : ℕ, m ≤ N →
        let qm := qs.getD m (0, 0)
        u_fn qm ∈ Set.Ioo u_lo u_hi ∧
        qm.2 = L_fn m (u_fn qm) ∧
        |qm.1| < 3 / 4 ∧
        qm ∈ closedSquare2 1 ∧
        f qm = c := by
      intro m hm
      have hm_lt : m < qs.length := by omega
      dsimp only
      rw [hGetD_eq_getElem qs m hm_lt]
      obtain ⟨hum, hqm2⟩ := h_qm ⟨m, hm_lt⟩
      change u_fn (qs[m]'hm_lt) ∈ Set.Ioo u_lo u_hi at hum
      have hu_Icc : u_fn (qs[m]'hm_lt) ∈ Set.Icc u_lo u_hi := ⟨le_of_lt hum.1, le_of_lt hum.2⟩
      have hx34 : |(qs[m]'hm_lt).1| < 3 / 4 := by
        rw [hp1_from_u]
        exact hx_abs_34 _ (by linarith only [hu_lo_pos, hum.1])
          (by linarith only [hum.2, hu_hi_le_ρ04, hρ₀.1])
      have hy_lo : -1 ≤ (qs[m]'hm_lt).2 := by
        rw [hqm2]; have := hL_le 0 m (Nat.zero_le m) hm _ hu_Icc
        rwa [hL0] at this
      have hy_hi : (qs[m]'hm_lt).2 ≤ 1 := by
        rw [hqm2]; have := hL_le m N hm le_rfl _ hu_Icc
        rwa [hLN] at this
      exact ⟨hum, hqm2, hx34, ⟨by linarith only [hx34], abs_le.mpr ⟨hy_lo, hy_hi⟩⟩,
             h_fqm ⟨m, hm_lt⟩⟩

    have hVert_34 : ∀ m : Fin qs.length, |(qs[m.val]'m.isLt).1| < 3 / 4 := by
      intro m
      have hm_le : m.val ≤ N := by omega
      have h := (hVert_props m.val hm_le).2.2.1
      rwa [hGetD_eq_getElem qs m.val m.isLt] at h

    have hSeg_ident : ∀ (k : ℕ) (_hk : k < N) (α : ℝ),
        let qk := qs.getD k (0, 0)
        let qk1 := qs.getD (k + 1) (0, 0)
        let q_pt := (1 - α) • qk + α • qk1
        q_pt.2 - L_fn k (u_fn q_pt) = α * (L_fn (k + 1) (u_fn qk1) - L_fn k (u_fn qk1)) ∧
        L_fn (k + 1) (u_fn q_pt) - q_pt.2 = (1 - α) * (L_fn (k + 1) (u_fn qk) - L_fn k (u_fn qk)) := by
      intro k hk α
      have hk0 := (hVert_props k (by omega)).2.1
      have hk1 := (hVert_props (k + 1) (by omega)).2.1
      dsimp only at hk0 hk1 ⊢
      rw [hu_aff, hL_aff, hL_aff]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hk0, hk1]
      constructor <;> ring

    have hSeg_gap_pos : ∀ k : ℕ, k < N →
        0 < L_fn (k + 1) (u_fn (qs.getD (k + 1) (0, 0))) - L_fn k (u_fn (qs.getD (k + 1) (0, 0))) ∧
        0 < L_fn (k + 1) (u_fn (qs.getD k (0, 0))) - L_fn k (u_fn (qs.getD k (0, 0))) := by
      intro k hk
      have hu0 := (hVert_props k (by omega)).1
      have hu1 := (hVert_props (k + 1) (by omega)).1
      have h0 := h_ord k hk _ ⟨le_of_lt hu0.1, le_of_lt hu0.2⟩
      have h1 := h_ord k hk _ ⟨le_of_lt hu1.1, le_of_lt hu1.2⟩
      exact ⟨by dsimp [L_fn]; linarith only [h1], by dsimp [L_fn]; linarith only [h0]⟩

    let Trap : ℕ → Set (ℝ × ℝ) := fun k =>
      {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ u_lo ≤ u_fn p ∧ u_fn p ≤ u_hi ∧
        L_fn k (u_fn p) ≤ p.2 ∧ p.2 ≤ L_fn (k + 1) (u_fn p)}

    have hTrap_conv : ∀ (k : ℕ) (p q : ℝ × ℝ) (θ : ℝ),
        p ∈ Trap k → q ∈ Trap k → θ ∈ Set.Icc (0 : ℝ) 1 →
        (1 - θ) • p + θ • q ∈ Trap k := by
      intro k p q θ ⟨hp_sq, hp_lo, hp_hi, hp_L0, hp_L1⟩ ⟨hq_sq, hq_lo, hq_hi, hq_L0, hq_L1⟩ ⟨hθ0, hθ1⟩
      have h1θ0 : 0 ≤ 1 - θ := by linarith only [hθ1]
      let r := (1 - θ) • p + θ • q
      have hr1 : |r.1| ≤ 1 := by
        dsimp only [r]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc |(1 - θ) * p.1 + θ * q.1|
            ≤ |(1 - θ) * p.1| + |θ * q.1| := abs_add_le _ _
          _ = (1 - θ) * |p.1| + θ * |q.1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
          _ ≤ (1 - θ) * 1 + θ * 1 := by nlinarith only [hp_sq.1, hq_sq.1, hθ0, h1θ0]
          _ = 1 := by ring
      have hr2 : |r.2| ≤ 1 := by
        dsimp only [r]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc |(1 - θ) * p.2 + θ * q.2|
            ≤ |(1 - θ) * p.2| + |θ * q.2| := abs_add_le _ _
          _ = (1 - θ) * |p.2| + θ * |q.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
          _ ≤ (1 - θ) * 1 + θ * 1 := by nlinarith only [hp_sq.2, hq_sq.2, hθ0, h1θ0]
          _ = 1 := by ring
      refine ⟨⟨hr1, hr2⟩, ?_, ?_, ?_, ?_⟩
      · rw [hu_aff]; nlinarith only [hp_lo, hq_lo, hθ0, h1θ0]
      · rw [hu_aff]; nlinarith only [hp_hi, hq_hi, hθ0, h1θ0]
      · rw [hu_aff, hL_aff]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith only [hp_L0, hq_L0, hθ0, h1θ0]
      · rw [hu_aff, hL_aff]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith only [hp_L1, hq_L1, hθ0, h1θ0]

    have hSeg_strip : ∀ (k : Fin N) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        let q_pt := (1 - α) • qs.getD k.val (0, 0) + α • qs.getD (k.val + 1) (0, 0)
        u_lo < u_fn q_pt ∧ u_fn q_pt < u_hi ∧
        |q_pt.1| < 1 ∧ |q_pt.2| ≤ 1 ∧
        q_pt ∈ Trap k.val ∧
        (q_pt.2 = L_fn k.val (u_fn q_pt) ↔ α = 0) ∧
        (q_pt.2 = L_fn (k.val + 1) (u_fn q_pt) ↔ α = 1) ∧
        (q_pt.2 = -1 ↔ (k.val = 0 ∧ α = 0)) ∧
        (q_pt.2 = 1 ↔ (k.val + 1 = N ∧ α = 1)) ∧
        f q_pt = c := by
      intro k α ⟨hα0, hα1⟩
      have hkN : k.val < N := k.isLt
      obtain ⟨hu_k, _, hx_k, hsq_k, hf_k⟩ := hVert_props k.val (by omega)
      obtain ⟨hu_k1, _, hx_k1, hsq_k1, hf_k1⟩ := hVert_props (k.val + 1) (by omega)
      obtain ⟨hid0, hid1⟩ := hSeg_ident k.val hkN α
      obtain ⟨hgap1, hgap0⟩ := hSeg_gap_pos k.val hkN
      let q_pt := (1 - α) • qs.getD k.val (0, 0) + α • qs.getD (k.val + 1) (0, 0)
      have h1α0 : 0 ≤ 1 - α := by linarith only [hα1]
      have hu_lo_q : u_lo < u_fn q_pt := by
        dsimp only [q_pt]; rw [hu_aff]
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hu_k.1
        · nlinarith only [hu_k.1, hu_k1.1, hα_pos, h1α0]
      have hu_hi_q : u_fn q_pt < u_hi := by
        dsimp only [q_pt]; rw [hu_aff]
        rcases eq_or_lt_of_le hα1 with rfl | hα_lt1
        · simp only [sub_self, zero_mul, zero_add, one_mul]; exact hu_k1.2
        · nlinarith only [hu_k.2, hu_k1.2, hα0, hα_lt1]
      have hu_Icc : u_fn q_pt ∈ Set.Icc u_lo u_hi := ⟨le_of_lt hu_lo_q, le_of_lt hu_hi_q⟩
      have hx_lt1 : |q_pt.1| < 1 := by
        have h34 : |q_pt.1| < 3 / 4 := by
          rw [hp1_from_u]
          exact hx_abs_34 _ (by linarith only [hu_lo_pos, hu_lo_q])
            (by linarith only [hu_hi_q, hu_hi_le_ρ04, hρ₀.1])
        linarith only [h34]
      have hL_k_le : L_fn k.val (u_fn q_pt) ≤ q_pt.2 := by
        have : 0 ≤ α * (L_fn (k.val + 1) (u_fn (qs.getD (k.val + 1) (0, 0))) -
            L_fn k.val (u_fn (qs.getD (k.val + 1) (0, 0)))) :=
          mul_nonneg hα0 (le_of_lt hgap1)
        linarith only [hid0, this]
      have hL_k1_ge : q_pt.2 ≤ L_fn (k.val + 1) (u_fn q_pt) := by
        have : 0 ≤ (1 - α) * (L_fn (k.val + 1) (u_fn (qs.getD k.val (0, 0))) -
            L_fn k.val (u_fn (qs.getD k.val (0, 0)))) :=
          mul_nonneg h1α0 (le_of_lt hgap0)
        linarith only [hid1, this]
      have hy_lo : -1 ≤ q_pt.2 := by
        have h0 := hL_le 0 k.val (Nat.zero_le _) (by omega) _ hu_Icc
        rw [hL0] at h0; linarith only [h0, hL_k_le]
      have hy_hi : q_pt.2 ≤ 1 := by
        have h1 := hL_le (k.val + 1) N (by omega) le_rfl _ hu_Icc
        rw [hLN] at h1; linarith only [h1, hL_k1_ge]
      have hy_abs : |q_pt.2| ≤ 1 := abs_le.mpr ⟨hy_lo, hy_hi⟩
      have hq_trap : q_pt ∈ Trap k.val :=
        ⟨⟨le_of_lt hx_lt1, hy_abs⟩, le_of_lt hu_lo_q, le_of_lt hu_hi_q, hL_k_le, hL_k1_ge⟩
      have heq_lo : q_pt.2 = L_fn k.val (u_fn q_pt) ↔ α = 0 := by
        constructor
        · intro hEq
          have hmul0 : α * (L_fn (k.val + 1) (u_fn (qs.getD (k.val + 1) (0, 0))) -
              L_fn k.val (u_fn (qs.getD (k.val + 1) (0, 0)))) = 0 := by linarith only [hid0, hEq]
          exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hgap1)
        · rintro rfl
          linarith only [hid0, mul_zero (L_fn (k.val + 1) (u_fn (qs.getD (k.val + 1) (0, 0))) -
              L_fn k.val (u_fn (qs.getD (k.val + 1) (0, 0))))]
      have heq_hi : q_pt.2 = L_fn (k.val + 1) (u_fn q_pt) ↔ α = 1 := by
        constructor
        · intro hEq
          have hmul0 : (1 - α) * (L_fn (k.val + 1) (u_fn (qs.getD k.val (0, 0))) -
              L_fn k.val (u_fn (qs.getD k.val (0, 0)))) = 0 := by linarith only [hid1, hEq]
          have h1α_eq := (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hgap0)
          linarith only [h1α_eq]
        · rintro rfl
          have : (1 - (1 : ℝ)) * (L_fn (k.val + 1) (u_fn (qs.getD k.val (0, 0))) -
              L_fn k.val (u_fn (qs.getD k.val (0, 0)))) = 0 := by ring
          linarith only [hid1, this]
      have heq_m1 : q_pt.2 = -1 ↔ (k.val = 0 ∧ α = 0) := by
        constructor
        · intro hy
          have hk0 : k.val = 0 := by
            by_contra hkne
            have hpos : 0 < k.val := Nat.pos_of_ne_zero hkne
            have hlt := hL_lt 0 k.val hpos (by omega) _ hu_Icc
            rw [hL0] at hlt
            linarith only [hlt, hL_k_le, hy]
          refine ⟨hk0, heq_lo.mp ?_⟩
          rw [hk0, hL0]; exact hy
        · rintro ⟨hk0, hα0_eq⟩
          have h := heq_lo.mpr hα0_eq
          rwa [hk0, hL0] at h
      have heq_p1 : q_pt.2 = 1 ↔ (k.val + 1 = N ∧ α = 1) := by
        constructor
        · intro hy
          have hkN_eq : k.val + 1 = N := by
            by_contra hkne
            have hlt_N : k.val + 1 < N := by omega
            have hlt := hL_lt (k.val + 1) N hlt_N le_rfl _ hu_Icc
            rw [hLN] at hlt
            linarith only [hlt, hL_k1_ge, hy]
          refine ⟨hkN_eq, heq_hi.mp ?_⟩
          rw [hkN_eq, hLN]; exact hy
        · rintro ⟨hkN_eq, hα1_eq⟩
          have h := heq_hi.mpr hα1_eq
          rwa [hkN_eq, hLN] at h
      have hf_qpt : f q_pt = c := by
        obtain ⟨a_f, b_f, d_f, hAff⟩ := h_aff k.val hkN
        have hqk_T : qs.getD k.val (0, 0) ∈ Trap k.val := by
          obtain ⟨huk, hqk2, _, hsq, _⟩ := hVert_props k.val (by omega)
          have hlt_k := (hSeg_gap_pos k.val hkN).2
          exact ⟨hsq, le_of_lt huk.1, le_of_lt huk.2,
            by linarith only [hqk2], by linarith only [hqk2, hlt_k]⟩
        have hqk1_T : qs.getD (k.val + 1) (0, 0) ∈ Trap k.val := by
          obtain ⟨huk1, hqk12, _, hsq1, _⟩ := hVert_props (k.val + 1) (by omega)
          have hlt_k1 := (hSeg_gap_pos k.val hkN).1
          exact ⟨hsq1, le_of_lt huk1.1, le_of_lt huk1.2,
            by linarith only [hqk12, hlt_k1], by linarith only [hqk12]⟩
        have hf0 := hAff _ hqk_T.1 hqk_T.2.1 hqk_T.2.2.1 hqk_T.2.2.2.1 hqk_T.2.2.2.2
        have hf1 := hAff _ hqk1_T.1 hqk1_T.2.1 hqk1_T.2.2.1 hqk1_T.2.2.2.1 hqk1_T.2.2.2.2
        have hfq := hAff _ hq_trap.1 hq_trap.2.1 hq_trap.2.2.1 hq_trap.2.2.2.1 hq_trap.2.2.2.2
        rw [hf_k] at hf0
        rw [hf_k1] at hf1
        rw [hfq]
        dsimp only [q_pt]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination (1 - α) * hf0.symm + α * hf1.symm
      exact ⟨hu_lo_q, hu_hi_q, hx_lt1, hy_abs, hq_trap, heq_lo, heq_hi, heq_m1, heq_p1, hf_qpt⟩

    have hNe_qs : ∀ k : Fin N, qs.getD k.val (0, 0) ≠ qs.getD (k.val + 1) (0, 0) := by
      intro k hEq
      have h0 := (hSeg_strip k 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.2.2.1
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      have h1 := (hSeg_strip k 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.2.2.1
      simp only [sub_self, zero_smul, zero_add, one_smul, ← hEq] at h1
      have := h0.mp (h1.mpr (by simp))
      norm_num at this

    have hAdj_qs : ∀ k : ℕ, k + 2 < qs.length →
        segment ℝ (qs.getD k (0, 0)) (qs.getD (k + 1) (0, 0)) ∩
          segment ℝ (qs.getD (k + 1) (0, 0)) (qs.getD (k + 2) (0, 0)) ⊆
          {qs.getD (k + 1) (0, 0)} := by
      intro k hk2 p ⟨hp1, hp2⟩
      have hkN : k < N := by dsimp [N]; omega
      have hk1N : k + 1 < N := by dsimp [N]; omega
      rw [segment_eq_image] at hp1 hp2
      rcases hp1 with ⟨α, hα, rfl⟩
      rcases hp2 with ⟨β, hβ, hEq⟩
      have hS1 := hSeg_strip ⟨k, hkN⟩ α hα
      have hS2 := hSeg_strip ⟨k + 1, hk1N⟩ β hβ
      dsimp only at hS1 hS2 hEq
      have hle1 : ((1 - α) • qs.getD k (0, 0) + α • qs.getD (k + 1) (0, 0)).2 ≤
          L_fn (k + 1) (u_fn ((1 - α) • qs.getD k (0, 0) + α • qs.getD (k + 1) (0, 0))) :=
        hS1.2.2.2.2.1.2.2.2.2
      have hle2 : L_fn (k + 1) (u_fn ((1 - β) • qs.getD (k + 1) (0, 0) + β • qs.getD (k + 2) (0, 0))) ≤
          ((1 - β) • qs.getD (k + 1) (0, 0) + β • qs.getD (k + 2) (0, 0)).2 :=
        hS2.2.2.2.2.1.2.2.2.1
      rw [hEq] at hle2
      have hEqL : ((1 - α) • qs.getD k (0, 0) + α • qs.getD (k + 1) (0, 0)).2 =
          L_fn (k + 1) (u_fn ((1 - α) • qs.getD k (0, 0) + α • qs.getD (k + 1) (0, 0))) :=
        le_antisymm hle1 hle2
      have hα1_eq : α = 1 := hS1.2.2.2.2.2.2.1.mp hEqL
      subst hα1_eq
      simp

    have hDisj_qs : ∀ i j : Fin N,
        i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
        Disjoint (segment ℝ (qs.getD i.val (0, 0)) (qs.getD (i.val + 1) (0, 0)))
                 (segment ℝ (qs.getD j.val (0, 0)) (qs.getD (j.val + 1) (0, 0))) := by
      intro i j hij hij1 hji1
      rw [Set.disjoint_left]
      intro p hpi hpj
      rw [segment_eq_image] at hpi hpj
      rcases hpi with ⟨α, hα, rfl⟩
      rcases hpj with ⟨β, hβ, hEq⟩
      have hSi := (hSeg_strip i α hα).2.2.2.2.1
      have hSj := (hSeg_strip j β hβ).2.2.2.2.1
      dsimp only at hSi hSj hEq
      rw [hEq] at hSj
      have hu_Icc : u_fn ((1 - α) • qs.getD i.val (0, 0) + α • qs.getD (i.val + 1) (0, 0)) ∈
          Set.Icc u_lo u_hi := ⟨hSi.2.1, hSi.2.2.1⟩
      by_cases hlt : i.val < j.val
      · have hij2 : i.val + 1 < j.val := by omega
        have hL := hL_lt (i.val + 1) j.val hij2 (by omega) _ hu_Icc
        linarith only [hSi.2.2.2.2, hSj.2.2.2.1, hL]
      · have hji2 : j.val + 1 < i.val := by omega
        have hL := hL_lt (j.val + 1) i.val hji2 (by omega) _ hu_Icc
        linarith only [hSj.2.2.2.2, hSi.2.2.2.1, hL]

    have hMid_pts : ∀ k : ℕ, k < N →
        let q_lo : ℝ × ℝ := (-1 / 2 + σ * u_lo, (L_fn k u_lo + L_fn (k + 1) u_lo) / 2)
        let q_hi : ℝ × ℝ := (-1 / 2 + σ * u_hi, (L_fn k u_hi + L_fn (k + 1) u_hi) / 2)
        u_fn q_lo = u_lo ∧ |q_lo.2| < 1 ∧ q_lo ∈ Trap k ∧ f q_lo < c ∧
        u_fn q_hi = u_hi ∧ |q_hi.2| < 1 ∧ q_hi ∈ Trap k ∧ c < f q_hi := by
      intro k hk
      let q_lo : ℝ × ℝ := (-1 / 2 + σ * u_lo, (L_fn k u_lo + L_fn (k + 1) u_lo) / 2)
      let q_hi : ℝ × ℝ := (-1 / 2 + σ * u_hi, (L_fn k u_hi + L_fn (k + 1) u_hi) / 2)
      have hulo_q : u_fn q_lo = u_lo := by
        dsimp [u_fn, q_lo]; calc σ * (-1 / 2 + σ * u_lo + 1 / 2) = (σ * σ) * u_lo := by ring
          _ = u_lo := by rw [hσ_sq, one_mul]
      have huhi_q : u_fn q_hi = u_hi := by
        dsimp [u_fn, q_hi]; calc σ * (-1 / 2 + σ * u_hi + 1 / 2) = (σ * σ) * u_hi := by ring
          _ = u_hi := by rw [hσ_sq, one_mul]
      have hulo_Icc : u_lo ∈ Set.Icc u_lo u_hi := ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩
      have huhi_Icc : u_hi ∈ Set.Icc u_lo u_hi := ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩
      have hlo_lt := h_ord k hk u_lo hulo_Icc
      have hhi_lt := h_ord k hk u_hi huhi_Icc
      have hlo_0 := hL_le 0 k (Nat.zero_le k) (by omega) u_lo hulo_Icc
      have hlo_N := hL_le (k + 1) N (by omega) le_rfl u_lo hulo_Icc
      have hhi_0 := hL_le 0 k (Nat.zero_le k) (by omega) u_hi huhi_Icc
      have hhi_N := hL_le (k + 1) N (by omega) le_rfl u_hi huhi_Icc
      rw [hL0] at hlo_0 hhi_0
      rw [hLN] at hlo_N hhi_N
      have hqlo_y : |q_lo.2| < 1 := by
        dsimp [q_lo, L_fn] at hlo_lt hlo_0 hlo_N ⊢
        exact abs_lt.mpr ⟨by linarith only [hlo_0, hlo_lt], by linarith only [hlo_N, hlo_lt]⟩
      have hqhi_y : |q_hi.2| < 1 := by
        dsimp [q_hi, L_fn] at hhi_lt hhi_0 hhi_N ⊢
        exact abs_lt.mpr ⟨by linarith only [hhi_0, hhi_lt], by linarith only [hhi_N, hhi_lt]⟩
      have hqlo_x : |q_lo.1| < 3 / 4 :=
        hx_abs_34 u_lo (le_of_lt hu_lo_pos) (by linarith only [hu_lo_lt_hi, hu_hi_le_ρ04, hρ₀.1])
      have hqhi_x : |q_hi.1| < 3 / 4 :=
        hx_abs_34 u_hi (by linarith only [hu_lo_pos, hu_lo_lt_hi])
          (by linarith only [hu_hi_le_ρ04, hρ₀.1])
      have hqlo_sq : q_lo ∈ closedSquare2 1 := ⟨by linarith only [hqlo_x], le_of_lt hqlo_y⟩
      have hqhi_sq : q_hi ∈ closedSquare2 1 := ⟨by linarith only [hqhi_x], le_of_lt hqhi_y⟩
      have hqlo_T : q_lo ∈ Trap k := by
        refine ⟨hqlo_sq, by rw [hulo_q], by rw [hulo_q]; exact le_of_lt hu_lo_lt_hi, ?_, ?_⟩
        · rw [hulo_q]; dsimp [q_lo, L_fn] at hlo_lt ⊢; linarith only [hlo_lt]
        · rw [hulo_q]; dsimp [q_lo, L_fn] at hlo_lt ⊢; linarith only [hlo_lt]
      have hqhi_T : q_hi ∈ Trap k := by
        refine ⟨hqhi_sq, by rw [huhi_q]; exact le_of_lt hu_lo_lt_hi, by rw [huhi_q], ?_, ?_⟩
        · rw [huhi_q]; dsimp [q_hi, L_fn] at hhi_lt ⊢; linarith only [hhi_lt]
        · rw [huhi_q]; dsimp [q_hi, L_fn] at hhi_lt ⊢; linarith only [hhi_lt]
      have hfqlo : f q_lo < c := h_flo q_lo hqlo_sq
        (by change 0 ≤ u_fn q_lo; rw [hulo_q]; exact le_of_lt hu_lo_pos)
        (by change u_fn q_lo ≤ u_lo; rw [hulo_q])
      have hfqhi : c < f q_hi := h_fhi q_hi hqhi_sq
        (by change u_hi ≤ u_fn q_hi; rw [huhi_q])
        (by change u_fn q_hi ≤ ρ₀ / 2; rw [huhi_q]; linarith only [hu_hi_le_ρ04, hρ₀.1])
      exact ⟨hulo_q, hqlo_y, hqlo_T, hfqlo, huhi_q, hqhi_y, hqhi_T, hfqhi⟩

    have hTrap_cover : ∀ p ∈ closedSquare2 1,
        u_lo ≤ u_fn p → u_fn p ≤ u_hi → ∃ k < N, p ∈ Trap k := by
      intro p hp hulo huhi
      have hInd : ∀ m : ℕ, 1 ≤ m → m ≤ N → p.2 ≤ L_fn m (u_fn p) →
          ∃ k < m, L_fn k (u_fn p) ≤ p.2 ∧ p.2 ≤ L_fn (k + 1) (u_fn p) := by
        intro m hm1 hmN hpm
        induction m with
        | zero => omega
        | succ r ih =>
          by_cases hr0 : r = 0
          · subst hr0
            refine ⟨0, by omega, ?_, hpm⟩
            rw [hL0]; exact (abs_le.mp hp.2).1
          · by_cases hle_r : p.2 ≤ L_fn r (u_fn p)
            · obtain ⟨k, hkr, hk_lo, hk_hi⟩ := ih (by omega) (by omega) hle_r
              exact ⟨k, by omega, hk_lo, hk_hi⟩
            · exact ⟨r, by omega, le_of_lt (not_le.mp hle_r), hpm⟩
      have hpN : p.2 ≤ L_fn N (u_fn p) := by rw [hLN]; exact (abs_le.mp hp.2).2
      obtain ⟨k, hkN, hk_lo, hk_hi⟩ := hInd N hN_pos le_rfl hpN
      exact ⟨k, hkN, hp, hulo, huhi, hk_lo, hk_hi⟩

    have hLevel_c : ∀ p ∈ closedSquare2 1,
        0 ≤ u_fn p → u_fn p ≤ ρ₀ / 2 → f p = c →
        (p ∈ polyArcSet2D qs ∧
         ∃ q_hi ∈ closedSquare2 1,
           0 ≤ u_fn q_hi ∧ u_fn q_hi ≤ ρ₀ / 2 ∧
           ∀ lam ∈ Set.Ioc (0 : ℝ) 1, c < f ((1 - lam) • p + lam • q_hi)) := by
      intro p hp hu0 hurho hfp
      have hulo_lt : u_lo < u_fn p := by
        by_contra hle
        have := h_flo p hp hu0 (not_lt.mp hle)
        linarith only [this, hfp]
      have huhi_gt : u_fn p < u_hi := by
        by_contra hge
        have := h_fhi p hp (not_lt.mp hge) hurho
        linarith only [this, hfp]
      obtain ⟨k, hkN, hp_T⟩ := hTrap_cover p hp (le_of_lt hulo_lt) (le_of_lt huhi_gt)
      obtain ⟨a_f, b_f, d_f, hAff⟩ := h_aff k hkN
      have hAff_T : ∀ z ∈ Trap k, f z = a_f * z.1 + b_f * z.2 + d_f :=
        fun z hz => hAff z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2
      let q_lo : ℝ × ℝ := (-1 / 2 + σ * u_lo, (L_fn k u_lo + L_fn (k + 1) u_lo) / 2)
      let q_hi : ℝ × ℝ := (-1 / 2 + σ * u_hi, (L_fn k u_hi + L_fn (k + 1) u_hi) / 2)
      obtain ⟨_, _, hqlo_T, hfqlo, huhi_q, _, hqhi_T, hfqhi⟩ := hMid_pts k hkN
      change f q_lo < c at hfqlo
      change c < f q_hi at hfqhi
      let qk := qs.getD k (0, 0)
      let qk1 := qs.getD (k + 1) (0, 0)
      have hqk_T : qk ∈ Trap k := by
        have h0 := (hSeg_strip ⟨k, hkN⟩ 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.1
        dsimp only at h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at h0; exact h0
      have hqk1_T : qk1 ∈ Trap k := by
        have h1 := (hSeg_strip ⟨k, hkN⟩ 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.1
        dsimp only at h1; simp only [sub_self, zero_smul, zero_add, one_smul] at h1; exact h1
      have hfqk : f qk = c := (hVert_props k (by omega)).2.2.2.2
      have hfqk1 : f qk1 = c := (hVert_props (k + 1) (by omega)).2.2.2.2
      have hg_qk := (hAff_T qk hqk_T).symm.trans hfqk
      have hg_qk1 := (hAff_T qk1 hqk1_T).symm.trans hfqk1
      have hg_p := (hAff_T p hp_T).symm.trans hfp
      have hg_qlo := hAff_T q_lo hqlo_T
      have hab_pos : 0 < a_f ^ 2 + b_f ^ 2 := by
        by_contra hle0
        have ha0 : a_f = 0 := by nlinarith only [hle0, sq_nonneg a_f, sq_nonneg b_f]
        have hb0' : b_f = 0 := by nlinarith only [hle0, sq_nonneg a_f, sq_nonneg b_f]
        rw [ha0, hb0'] at hg_qk hg_qlo
        linarith only [hg_qk, hg_qlo, hfqlo]
      let v : ℝ × ℝ := qk1 - qk
      let w : ℝ × ℝ := p - qk
      have hv_ne : qk ≠ qk1 := hNe_qs ⟨k, hkN⟩
      have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
        by_contra hle0
        have hv1 : v.1 = 0 := by nlinarith only [hle0, sq_nonneg v.1, sq_nonneg v.2]
        have hv2 : v.2 = 0 := by nlinarith only [hle0, sq_nonneg v.1, sq_nonneg v.2]
        apply hv_ne
        ext
        · dsimp [v] at hv1; linarith only [hv1]
        · dsimp [v] at hv2; linarith only [hv2]
      have hv_orth : a_f * v.1 + b_f * v.2 = 0 := by
        dsimp [v]; linarith only [hg_qk, hg_qk1]
      have hw_orth : a_f * w.1 + b_f * w.2 = 0 := by
        dsimp [w]; linarith only [hg_qk, hg_p]
      have hdet0 : v.1 * w.2 - v.2 * w.1 = 0 := by
        have hid : (a_f ^ 2 + b_f ^ 2) * (v.1 * w.2 - v.2 * w.1) =
            (a_f * w.2 - b_f * w.1) * (a_f * v.1 + b_f * v.2) -
            (a_f * v.2 - b_f * v.1) * (a_f * w.1 + b_f * w.2) := by ring
        rw [hv_orth, hw_orth, mul_zero, mul_zero, sub_self] at hid
        exact (mul_eq_zero.mp hid).resolve_left (ne_of_gt hab_pos)
      let θ : ℝ := (v.1 * w.1 + v.2 * w.2) / (v.1 ^ 2 + v.2 ^ 2)
      have hp_comb : p = (1 - θ) • qk + θ • qk1 := by
        have hmul : θ * (v.1 ^ 2 + v.2 ^ 2) = v.1 * w.1 + v.2 * w.2 :=
          div_mul_cancel₀ _ (ne_of_gt hv_pos)
        have hw1 : w.1 = θ * v.1 := by
          have h1 : (w.1 - θ * v.1) * (v.1 ^ 2 + v.2 ^ 2) =
              v.2 * (v.2 * w.1 - v.1 * w.2) - v.1 * (θ * (v.1 ^ 2 + v.2 ^ 2) - (v.1 * w.1 + v.2 * w.2)) := by
            ring
          have hdet0' : v.2 * w.1 - v.1 * w.2 = 0 := by linarith only [hdet0]
          rw [hmul, hdet0', sub_self, mul_zero, mul_zero, sub_zero] at h1
          linarith only [(mul_eq_zero.mp h1).resolve_right (ne_of_gt hv_pos)]
        have hw2 : w.2 = θ * v.2 := by
          have h2 : (w.2 - θ * v.2) * (v.1 ^ 2 + v.2 ^ 2) =
              v.1 * (v.1 * w.2 - v.2 * w.1) - v.2 * (θ * (v.1 ^ 2 + v.2 ^ 2) - (v.1 * w.1 + v.2 * w.2)) := by
            ring
          rw [hmul, hdet0, sub_self, mul_zero, mul_zero, sub_zero] at h2
          linarith only [(mul_eq_zero.mp h2).resolve_right (ne_of_gt hv_pos)]
        ext
        · dsimp [v, w] at hw1; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith only [hw1]
        · dsimp [v, w] at hw2; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith only [hw2]
      obtain ⟨hid0, hid1⟩ := hSeg_ident k hkN θ
      obtain ⟨hgap1, hgap0⟩ := hSeg_gap_pos k hkN
      rw [← hp_comb] at hid0 hid1
      have hθ0 : 0 ≤ θ := by
        have hge0 : 0 ≤ p.2 - L_fn k (u_fn p) := by linarith only [hp_T.2.2.2.1]
        rw [hid0] at hge0
        nlinarith only [hge0, hgap1]
      have hθ1 : θ ≤ 1 := by
        have hge0 : 0 ≤ L_fn (k + 1) (u_fn p) - p.2 := by linarith only [hp_T.2.2.2.2]
        rw [hid1] at hge0
        nlinarith only [hge0, hgap0]
      have hp_arc : p ∈ polyArcSet2D qs := by
        unfold polyArcSet2D
        rw [Set.mem_iUnion]
        have hk0 : k < qs.length := by omega
        have hk1 : k + 1 < qs.length := by omega
        have hk_fin : k < qs.length - 1 := hkN
        refine ⟨⟨k, hk_fin⟩, ?_⟩
        dsimp only
        rw [← hGetD_eq_getElem qs k hk0 (0, 0), ← hGetD_eq_getElem qs (k + 1) hk1 (0, 0),
            segment_eq_image]
        exact ⟨θ, ⟨hθ0, hθ1⟩, hp_comb.symm⟩
      refine ⟨hp_arc, q_hi, hqhi_T.1, ?_, ?_, ?_⟩
      · rw [huhi_q]; linarith only [hu_lo_pos, hu_lo_lt_hi]
      · rw [huhi_q]; linarith only [hu_hi_le_ρ04, hρ₀.1]
      · intro lam ⟨hlam_pos, hlam_le1⟩
        have hr_T : (1 - lam) • p + lam • q_hi ∈ Trap k :=
          hTrap_conv k p q_hi lam hp_T hqhi_T ⟨le_of_lt hlam_pos, hlam_le1⟩
        have hfr := hAff_T _ hr_T
        have hfqhi_eq := hAff_T q_hi hqhi_T
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfr
        have hlin : f ((1 - lam) • p + lam • q_hi) = (1 - lam) * c + lam * f q_hi := by
          linear_combination hfr - (1 - lam) * hg_p.symm - lam * hfqhi_eq
        rw [hlin]
        nlinarith only [hlam_pos, hfqhi]

    have hBdry_y : ∀ (y_b : ℝ) (m_b k_b : ℕ),
        (y_b = -1 ∧ m_b = 0 ∧ k_b = 0 ∨ y_b = 1 ∧ m_b = N ∧ k_b = N - 1) →
        ∀ p ∈ closedSquare2 1, p.2 = y_b →
          ((u_fn p ≤ 0 ∨ (0 ≤ u_fn p ∧ u_fn p ≤ ρ₀ / 2 ∧ f p ≤ c)) ↔
           p ∈ segment ℝ (-σ, y_b) (qs.getD m_b (0, 0))) := by
      intro y_b m_b k_b hcase p hp hpy
      have hk_lt : k_b < N := by
        rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
      have hm_le : m_b ≤ N := by
        rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
      obtain ⟨hum, hqm2, _, hqm_sq, hfqm⟩ := hVert_props m_b hm_le
      have hqm_y : (qs.getD m_b (0, 0)).2 = y_b := by
        rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · rw [hqm2, hL0]
        · rw [hqm2, hLN]
      let pt_at : ℝ → ℝ × ℝ := fun t => (-1 / 2 + σ * t, y_b)
      have hpt_u : ∀ t : ℝ, u_fn (pt_at t) = t := by
        intro t; dsimp [u_fn, pt_at]
        calc σ * (-1 / 2 + σ * t + 1 / 2) = (σ * σ) * t := by ring
          _ = t := by rw [hσ_sq, one_mul]
      have hpt_T : ∀ t ∈ Set.Icc u_lo u_hi, pt_at t ∈ Trap k_b := by
        intro t ht
        have hx34 : |(pt_at t).1| < 3 / 4 :=
          hx_abs_34 t (by linarith only [hu_lo_pos, ht.1])
            (by linarith only [ht.2, hu_hi_le_ρ04, hρ₀.1])
        have hy_abs : |y_b| ≤ 1 := by
          rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num
        refine ⟨⟨by linarith only [hx34], hy_abs⟩, ?_, ?_, ?_, ?_⟩
        · rw [hpt_u]; exact ht.1
        · rw [hpt_u]; exact ht.2
        · rw [hpt_u]
          rcases hcase with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
          · rw [hL0]
          · have := hL_le (N - 1) N (by omega) le_rfl t ht
            rwa [hLN] at this
        · rw [hpt_u]
          rcases hcase with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
          · have := hL_le 0 1 (by omega) (by omega) t ht
            rwa [hL0] at this
          · rw [show N - 1 + 1 = N by omega, hLN]
      obtain ⟨a_f, b_f, d_f, hAff⟩ := h_aff k_b hk_lt
      have hAff_pt : ∀ t ∈ Set.Icc u_lo u_hi,
          f (pt_at t) = (a_f * σ) * t + (a_f * (-1 / 2) + b_f * y_b + d_f) := by
        intro t ht
        have hT := hpt_T t ht
        have hf_eq := hAff (pt_at t) hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2
        dsimp [pt_at] at hf_eq ⊢
        linarith only [hf_eq]
      have hlo_f : f (pt_at u_lo) < c := by
        have hT := hpt_T u_lo ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩
        exact h_flo _ hT.1
          (by change 0 ≤ u_fn (pt_at u_lo); rw [hpt_u]; exact le_of_lt hu_lo_pos)
          (by change u_fn (pt_at u_lo) ≤ u_lo; rw [hpt_u])
      have hhi_f : c < f (pt_at u_hi) := by
        have hT := hpt_T u_hi ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩
        exact h_fhi _ hT.1
          (by change u_hi ≤ u_fn (pt_at u_hi); rw [hpt_u])
          (by change u_fn (pt_at u_hi) ≤ ρ₀ / 2; rw [hpt_u]; linarith only [hu_hi_le_ρ04, hρ₀.1])
      have hslope_pos : 0 < a_f * σ := by
        have h0 := hAff_pt u_lo ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩
        have h1 := hAff_pt u_hi ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩
        have hdiff : (a_f * σ) * (u_hi - u_lo) > 0 := by linarith only [h0, h1, hlo_f, hhi_f]
        nlinarith only [hdiff, hu_lo_lt_hi]
      let u_m := u_fn (qs.getD m_b (0, 0))
      have hqm_pt : pt_at u_m = qs.getD m_b (0, 0) := by
        ext
        · dsimp [pt_at, u_m]; exact (hp1_from_u _).symm
        · dsimp [pt_at]; exact hqm_y.symm
      have hfm : f (pt_at u_m) = c := by rw [hqm_pt]; exact hfqm
      have hp_pt : pt_at (u_fn p) = p := by
        ext
        · dsimp [pt_at]; exact (hp1_from_u p).symm
        · dsimp [pt_at]; exact hpy.symm
      have hSub_iff_um : (u_fn p ≤ 0 ∨ (0 ≤ u_fn p ∧ u_fn p ≤ ρ₀ / 2 ∧ f p ≤ c)) ↔
          u_fn p ≤ u_m := by
        constructor
        · rintro (hle0 | ⟨hu0, hurho, hfle⟩)
          · linarith only [hle0, hu_lo_pos, hum.1]
          · by_contra hgt
            have hgt' : u_m < u_fn p := not_le.mp hgt
            by_cases hhi : u_hi ≤ u_fn p
            · have := h_fhi p hp hhi hurho
              linarith only [this, hfle]
            · have hlt_hi : u_fn p < u_hi := not_le.mp hhi
              have hm_aff := hAff_pt u_m ⟨le_of_lt hum.1, le_of_lt hum.2⟩
              have hp_aff := hAff_pt (u_fn p) ⟨by linarith only [hum.1, hgt'], le_of_lt hlt_hi⟩
              rw [hp_pt] at hp_aff
              rw [hfm] at hm_aff
              have : 0 < (a_f * σ) * (u_fn p - u_m) := mul_pos hslope_pos (by linarith only [hgt'])
              linarith only [hm_aff, hp_aff, this, hfle]
        · intro hle_um
          by_cases hle0 : u_fn p ≤ 0
          · exact Or.inl hle0
          · right
            have hgt0 : 0 < u_fn p := not_le.mp hle0
            have hurho : u_fn p ≤ ρ₀ / 2 := by
              linarith only [hle_um, hum.2, hu_hi_le_ρ04, hρ₀.1]
            refine ⟨le_of_lt hgt0, hurho, ?_⟩
            by_cases hlo : u_fn p ≤ u_lo
            · exact le_of_lt (h_flo p hp (le_of_lt hgt0) hlo)
            · have hgt_lo : u_lo < u_fn p := not_le.mp hlo
              have hm_aff := hAff_pt u_m ⟨le_of_lt hum.1, le_of_lt hum.2⟩
              have hp_aff := hAff_pt (u_fn p) ⟨le_of_lt hgt_lo, by linarith only [hle_um, hum.2]⟩
              rw [hp_pt] at hp_aff
              rw [hfm] at hm_aff
              have : (a_f * σ) * (u_fn p - u_m) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt hslope_pos) (by linarith only [hle_um])
              linarith only [hm_aff, hp_aff, this]
      rw [hSub_iff_um]
      let u_min : ℝ := u_fn (-σ, y_b)
      have humin_val : u_min = -1 + σ / 2 := by
        dsimp [u_min, u_fn]
        calc σ * (-σ + 1 / 2) = -(σ * σ) + σ / 2 := by ring
          _ = -1 + σ / 2 := by rw [hσ_sq]
      have humin_neg : u_min < 0 := by
        rw [humin_val]; rcases hσ_cases with h | h <;> linarith only [h]
      have hdenom_pos : 0 < u_m - u_min := by linarith only [humin_neg, hu_lo_pos, hum.1]
      constructor
      · intro hle_um
        have hge_umin : u_min ≤ u_fn p := by
          rw [humin_val]; dsimp [u_fn]
          have habs : |σ * p.1| ≤ 1 := by rw [abs_mul, hσ_abs, one_mul]; exact hp.1
          have hlo := (abs_le.mp habs).1
          linarith only [hlo]
        let α : ℝ := (u_fn p - u_min) / (u_m - u_min)
        have hα0 : 0 ≤ α := div_nonneg (by linarith only [hge_umin]) (le_of_lt hdenom_pos)
        have hα1 : α ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith only [hle_um])
        rw [segment_eq_image]
        refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
        have hmul : α * (u_m - u_min) = u_fn p - u_min :=
          div_mul_cancel₀ _ (ne_of_gt hdenom_pos)
        have hu_eq : u_fn ((1 - α) • (-σ, y_b) + α • qs.getD m_b (0, 0)) = u_fn p := by
          rw [hu_aff]; dsimp [u_m, u_min] at hmul; linarith only [hmul]
        ext
        · rw [hp1_from_u ((1 - α) • (-σ, y_b) + α • qs.getD m_b (0, 0)), hp1_from_u p, hu_eq]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hqm_y, hpy]; ring
      · intro hseg
        rw [segment_eq_image] at hseg
        rcases hseg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rw [hu_aff]
        nlinarith only [hα0, hα1, hdenom_pos]

    refine ⟨hVert_34, hNe_qs, hAdj_qs, hDisj_qs, ?_, hLevel_c,
      hBdry_y (-1) 0 0 (Or.inl ⟨rfl, rfl, rfl⟩),
      hBdry_y 1 N (N - 1) (Or.inr ⟨rfl, rfl, rfl⟩), ?_, ?_⟩
    · intro k α hα
      obtain ⟨h1, h2, h3, h4, _, _, _, h8, h9, h10⟩ := hSeg_strip k α hα
      exact ⟨h1, h2, h3, h4, h8, h9, h10⟩
    · intro p hp hulo huhi hfp_lt
      obtain ⟨k, hkN, hp_T⟩ := hTrap_cover p hp (le_of_lt hulo) (le_of_lt huhi)
      let q_lo : ℝ × ℝ := (-1 / 2 + σ * u_lo, (L_fn k u_lo + L_fn (k + 1) u_lo) / 2)
      obtain ⟨hulo_q, hqlo_y, hqlo_T, hfqlo, _, _, _, _⟩ := hMid_pts k hkN
      change f q_lo < c at hfqlo
      obtain ⟨a_f, b_f, d_f, hAff⟩ := h_aff k hkN
      refine ⟨q_lo, hqlo_T.1, hulo_q, hqlo_y, ?_⟩
      intro r hr
      rw [segment_eq_image] at hr
      rcases hr with ⟨θ, hθ, rfl⟩
      have hr_T := hTrap_conv k p q_lo θ hp_T hqlo_T hθ
      have hfp_eq := hAff p hp_T.1 hp_T.2.1 hp_T.2.2.1 hp_T.2.2.2.1 hp_T.2.2.2.2
      have hfqlo_eq := hAff q_lo hqlo_T.1 hqlo_T.2.1 hqlo_T.2.2.1 hqlo_T.2.2.2.1 hqlo_T.2.2.2.2
      have hfr_eq := hAff _ hr_T.1 hr_T.2.1 hr_T.2.2.1 hr_T.2.2.2.1 hr_T.2.2.2.2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfr_eq
      have hlin : f ((1 - θ) • p + θ • q_lo) = (1 - θ) * f p + θ * f q_lo := by
        linear_combination hfr_eq - (1 - θ) * hfp_eq - θ * hfqlo_eq
      refine ⟨hr_T.1, hr_T.2.1, hr_T.2.2.1, ?_⟩
      rw [hlin]
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · linarith only [hfp_lt]
      · have hθ1 := hθ.2
        nlinarith only [hθ_pos, hθ1, hfp_lt, hfqlo]
    · intro p hp hulo huhi hfp_gt
      obtain ⟨k, hkN, hp_T⟩ := hTrap_cover p hp (le_of_lt hulo) (le_of_lt huhi)
      let q_hi : ℝ × ℝ := (-1 / 2 + σ * u_hi, (L_fn k u_hi + L_fn (k + 1) u_hi) / 2)
      obtain ⟨_, _, _, _, huhi_q, _, hqhi_T, hfqhi⟩ := hMid_pts k hkN
      change c < f q_hi at hfqhi
      obtain ⟨a_f, b_f, d_f, hAff⟩ := h_aff k hkN
      refine ⟨q_hi, hqhi_T.1, huhi_q, ?_⟩
      intro r hr
      rw [segment_eq_image] at hr
      rcases hr with ⟨θ, hθ, rfl⟩
      have hr_T := hTrap_conv k p q_hi θ hp_T hqhi_T hθ
      have hfp_eq := hAff p hp_T.1 hp_T.2.1 hp_T.2.2.1 hp_T.2.2.2.1 hp_T.2.2.2.2
      have hfqhi_eq := hAff q_hi hqhi_T.1 hqhi_T.2.1 hqhi_T.2.2.1 hqhi_T.2.2.2.1 hqhi_T.2.2.2.2
      have hfr_eq := hAff _ hr_T.1 hr_T.2.1 hr_T.2.2.1 hr_T.2.2.2.1 hr_T.2.2.2.2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfr_eq
      have hlin : f ((1 - θ) • p + θ • q_hi) = (1 - θ) * f p + θ * f q_hi := by
        linear_combination hfr_eq - (1 - θ) * hfp_eq - θ * hfqhi_eq
      refine ⟨hr_T.1, hr_T.2.1, hr_T.2.2.1, ?_⟩
      rw [hlin]
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · linarith only [hfp_gt]
      · have hθ1 := hθ.2
        nlinarith only [hθ_pos, hθ1, hfp_gt, hfqhi]

  intro hWind hMeisters σ_side_sel σ_ori ρ₁ u_lo u_hi ρ₀ c qs ps α_line β_line f ψ
    hσ_ori hρ₁ hu_lo_pos hu_lo_lt_hi hu_hi_le_ρ04 hρ₀ hqs_len2 hps_len
    σ N hα0 hβ0 hαN hβN h_ord h_qm h_flo h_fhi h_fqm h_aff hψ_inj hψ_seg Pd Pt

  have hGetD_eq_getElem : ∀ {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) (d : α),
      l.getD i d = l[i]'hi := by
    intro α l i hi d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

  have hArc_iff : ∀ (bs : List (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ polyArcSet2D bs ↔
        ∃ k : Fin (bs.length - 1),
          p ∈ segment ℝ (bs.getD k.val (0, 0)) (bs.getD (k.val + 1) (0, 0)) := by
    intro bs p
    unfold polyArcSet2D
    rw [Set.mem_iUnion]
    refine exists_congr (fun k => ?_)
    rw [hGetD_eq_getElem bs k.val (Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) (0, 0),
        hGetD_eq_getElem bs (k.val + 1) (Nat.add_lt_of_lt_sub k.isLt) (0, 0)]

  have hSegConst : ∀ (Q : List (ℝ × ℝ)), 3 ≤ Q.length →
      ∀ a b : ℝ × ℝ, Disjoint (segment ℝ a b) (polyEdgeSet2D Q) →
        wRay Q a = wRay Q b := by
    intro Q hQ3 a b hDisj
    exact hWind.2.2.1 Q hQ3 (segment ℝ a b) (convex_segment a b).isPreconnected hDisj
      a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)

  have hσ_cases : σ = 1 ∨ σ = -1 := by
    cases σ_side_sel <;> simp [σ, nobsSideSign]
  have hσ_sq : σ * σ = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> ring
  have hσ_abs : |σ| = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  have hσ_ori_sq : σ_ori * σ_ori = 1 := by rcases hσ_ori with h | h <;> rw [h] <;> ring
  have hσ_ori_abs : |σ_ori| = 1 := by rcases hσ_ori with h | h <;> rw [h] <;> norm_num
  have hσ_ori_ne : σ_ori ≠ -σ_ori := by rcases hσ_ori with h | h <;> rw [h] <;> norm_num
  have hN_pos : 1 ≤ N := by dsimp [N]; omega
  have hqs_N1 : qs.length = N + 1 := by dsimp [N]; omega
  have hps_len2 : 2 ≤ ps.length := by omega
  have hps_sub : ps.length - 1 = N := by dsimp [N]; omega

  obtain ⟨hVert_34, hNe_qs, hAdj_qs, hDisj_qs, hSeg_qs, hLevel_c,
          hBdry_m1, hBdry_p1, hRoute_lo, hRoute_hi⟩ :=
    hStack σ_side_sel u_lo u_hi ρ₀ c qs α_line β_line f
      hu_lo_pos hu_lo_lt_hi hu_hi_le_ρ04 hρ₀ hqs_len2
      hα0 hβ0 hαN hβN h_ord h_qm h_flo h_fhi h_fqm h_aff

  have hnsw_cases : -σ = 1 ∨ -σ = -1 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  have hSeg_qs_box : ∀ k : Fin N, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let w := (1 - α) • qs.getD k.val (0, 0) + α • qs.getD (k.val + 1) (0, 0)
      |w.1| < 1 ∧ |w.2| ≤ 1 ∧
      (w.2 = -1 ↔ (k.val = 0 ∧ α = 0)) ∧
      (w.2 = -(-1 : ℝ) ↔ (k.val + 1 = N ∧ α = 1)) := by
    intro k α hα
    obtain ⟨_, _, hx1, hy1, hm1, hp1, _⟩ := hSeg_qs k α hα
    dsimp only at hx1 hy1 hm1 hp1 ⊢
    rw [neg_neg]
    exact ⟨hx1, hy1, hm1, hp1⟩

  have hPd_form : Pd = if σ_side_sel then qs ++ [(-σ, -(-1 : ℝ)), (-σ, -1)]
                       else qs.reverse ++ [(-σ, -1), (-σ, -(-1 : ℝ))] := by
    cases σ_side_sel <;> { dsimp [Pd, nobsCapDomPoly, σ, nobsSideSign]; norm_num }

  obtain ⟨hSimple_Pd', hEdges_Pd', hExt_Pd', hDomCal_Pd', _⟩ :=
    hBoxCap σ_side_sel (-σ) (-1) qs hnsw_cases (Or.inr rfl) hqs_len2
      hNe_qs hAdj_qs hDisj_qs hSeg_qs_box
  rw [← hPd_form] at hSimple_Pd' hEdges_Pd' hExt_Pd' hDomCal_Pd'
  have hEdges_Pd : polyEdgeSet2D Pd =
      polyArcSet2D qs ∪ segment ℝ (-σ, -1) (-σ, 1) ∪
        segment ℝ (qs.getD 0 (0, 0)) (-σ, -1) ∪
        segment ℝ (qs.getD N (0, 0)) (-σ, 1) := by
    have h := hEdges_Pd'
    rw [neg_neg] at h
    exact h
  obtain ⟨hxstar_not_edge, hxstar_ray⟩ := hDomCal_Pd' ⟨rfl, rfl, hVert_34⟩
  change (-3 / 4 * σ, 0) ∉ polyEdgeSet2D Pd at hxstar_not_edge
  change wRay Pd (-3 / 4 * σ, 0) = 1 at hxstar_ray

  obtain ⟨ε_d, tris_d, hTD_d, _⟩ := hMeisters Pd hSimple_Pd'
  have hε_d : ε_d = 1 := by
    have hcases := (hTD_d.2.2.2.2.1 (-3 / 4 * σ, 0) hxstar_not_edge).2
    rw [hxstar_ray] at hcases
    omega
  have hRay_Pd_01 : ∀ x : ℝ × ℝ, wRay Pd x = 0 ∨ wRay Pd x = 1 :=
    hTD_d.2.2.2.2.2 hε_d

  let u_fn : ℝ × ℝ → ℝ := fun p => σ * (p.1 + 1 / 2)
  let D_sub : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧
      (u_fn p ≤ 0 ∨ (0 ≤ u_fn p ∧ u_fn p ≤ ρ₀ / 2 ∧ f p ≤ c))}

  have hu_aff : ∀ (α : ℝ) (p q : ℝ × ℝ),
      u_fn ((1 - α) • p + α • q) = (1 - α) * u_fn p + α * u_fn q := by
    intro α p q
    dsimp only [u_fn]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring

  have hDsub_uhi : ∀ p ∈ D_sub, u_fn p < u_hi := by
    rintro p ⟨hp_sq, hle0 | ⟨_, hurho, hfle⟩⟩
    · linarith only [hle0, hu_lo_pos, hu_lo_lt_hi]
    · by_contra hge
      have hgt := h_fhi p hp_sq (not_lt.mp hge) hurho
      linarith only [hgt, hfle]

  have hDsub_ne_sig : ∀ p ∈ D_sub, p.1 ≠ σ := by
    intro p hp hEq
    have hlt := hDsub_uhi p hp
    have hu_eq : u_fn p = 1 + σ / 2 := by
      dsimp only [u_fn]; rw [hEq]
      calc σ * (σ + 1 / 2) = σ * σ + σ / 2 := by ring
        _ = 1 + σ / 2 := by rw [hσ_sq]
    have hu_ge : 1 / 2 ≤ u_fn p := by
      rw [hu_eq]; rcases hσ_cases with h | h <;> linarith only [h]
    have hρ2 := hρ₀.2
    linarith only [hu_ge, hlt, hu_hi_le_ρ04, hρ2]

  have hq0_y : (qs.getD 0 (0, 0)).2 = -1 := by
    have h0 := (hSeg_qs ⟨0, hN_pos⟩ 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.1
    dsimp only at h0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
    exact h0.mpr (by simp)

  have hqN_y : (qs.getD N (0, 0)).2 = 1 := by
    have h1 := (hSeg_qs ⟨N - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.2.1
    dsimp only at h1
    simp only [sub_self, zero_smul, zero_add, one_smul,
      show N - 1 + 1 = N by omega] at h1
    exact h1.mpr (by dsimp [N]; simp)

  have hq0_x : |(qs.getD 0 (0, 0)).1| < 1 := by
    have h0 := (hSeg_qs ⟨0, hN_pos⟩ 0 ⟨le_rfl, zero_le_one⟩).2.2.1
    dsimp only at h0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
    exact h0

  have hqN_x : |(qs.getD N (0, 0)).1| < 1 := by
    have h1 := (hSeg_qs ⟨N - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩).2.2.1
    dsimp only at h1
    simp only [sub_self, zero_smul, zero_add, one_smul,
      show N - 1 + 1 = N by omega] at h1
    exact h1

  have hConv_sq1 : ∀ a b : ℝ × ℝ, a ∈ closedSquare2 1 → b ∈ closedSquare2 1 →
      ∀ p ∈ segment ℝ a b, p ∈ closedSquare2 1 := by
    intro a b ha hb p hp
    rw [segment_eq_image] at hp
    rcases hp with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have h1α0 : 0 ≤ 1 - α := by linarith only [hα1]
    constructor
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc |(1 - α) * a.1 + α * b.1|
          ≤ |(1 - α) * a.1| + |α * b.1| := abs_add_le _ _
        _ = (1 - α) * |a.1| + α * |b.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1α0, abs_of_nonneg hα0]
        _ ≤ (1 - α) * 1 + α * 1 := by nlinarith only [ha.1, hb.1, hα0, h1α0]
        _ = 1 := by ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc |(1 - α) * a.2 + α * b.2|
          ≤ |(1 - α) * a.2| + |α * b.2| := abs_add_le _ _
        _ = (1 - α) * |a.2| + α * |b.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1α0, abs_of_nonneg hα0]
        _ ≤ (1 - α) * 1 + α * 1 := by nlinarith only [ha.2, hb.2, hα0, h1α0]
        _ = 1 := by ring

  have hEdges_sub_Dsub : polyEdgeSet2D Pd ⊆ D_sub := by
    intro p hp
    rw [hEdges_Pd] at hp
    rcases hp with (((h_arc | h_wall) | h_0) | h_N)
    · rw [hArc_iff] at h_arc
      rcases h_arc with ⟨k, hk_seg⟩
      rw [segment_eq_image] at hk_seg
      rcases hk_seg with ⟨α, hα, rfl⟩
      have hkN : k.val < N := k.isLt
      obtain ⟨hulo, huhi, hx1, hy1, _, _, hfc⟩ := hSeg_qs ⟨k.val, hkN⟩ α hα
      dsimp only at hulo huhi hx1 hy1 hfc
      exact ⟨⟨le_of_lt hx1, hy1⟩, Or.inr ⟨
        by dsimp only [u_fn, σ] at hulo ⊢; linarith only [hu_lo_pos, hulo],
        by dsimp only [u_fn, σ] at huhi ⊢; linarith only [huhi, hu_hi_le_ρ04, hρ₀.1],
        le_of_eq hfc⟩⟩
    · have ha_sq : (-σ, (-1 : ℝ)) ∈ closedSquare2 1 :=
        ⟨by dsimp; rw [abs_neg, hσ_abs], by norm_num⟩
      have hb_sq : (-σ, (1 : ℝ)) ∈ closedSquare2 1 :=
        ⟨by dsimp; rw [abs_neg, hσ_abs], by norm_num⟩
      have hp_sq := hConv_sq1 _ _ ha_sq hb_sq p h_wall
      rw [segment_eq_image] at h_wall
      rcases h_wall with ⟨α, _, hEq⟩
      have hp1 : p.1 = -σ := by
        have h1 := congrArg Prod.fst hEq
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
        linarith only [h1]
      have hu_le0 : u_fn p ≤ 0 := by
        dsimp only [u_fn]; rw [hp1]
        have : σ * (-σ + 1 / 2) = -(σ * σ) + σ / 2 := by ring
        rw [this, hσ_sq]
        rcases hσ_cases with h | h <;> linarith only [h]
      exact ⟨hp_sq, Or.inl hu_le0⟩
    · rw [segment_symm ℝ] at h_0
      have ha_sq : (-σ, (-1 : ℝ)) ∈ closedSquare2 1 :=
        ⟨by dsimp; rw [abs_neg, hσ_abs], by norm_num⟩
      have hb_sq : qs.getD 0 (0, 0) ∈ closedSquare2 1 :=
        ⟨le_of_lt hq0_x, by rw [hq0_y]; norm_num⟩
      have hp_sq := hConv_sq1 _ _ ha_sq hb_sq p h_0
      have hp2 : p.2 = -1 := by
        rw [segment_eq_image] at h_0
        rcases h_0 with ⟨α, _, rfl⟩
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq0_y]; ring
      exact ⟨hp_sq, (hBdry_m1 p hp_sq hp2).mpr h_0⟩
    · rw [segment_symm ℝ] at h_N
      have ha_sq : (-σ, (1 : ℝ)) ∈ closedSquare2 1 :=
        ⟨by dsimp; rw [abs_neg, hσ_abs], by norm_num⟩
      have hb_sq : qs.getD N (0, 0) ∈ closedSquare2 1 :=
        ⟨le_of_lt hqN_x, by rw [hqN_y]; norm_num⟩
      have hp_sq := hConv_sq1 _ _ ha_sq hb_sq p h_N
      have hp2 : p.2 = 1 := by
        rw [segment_eq_image] at h_N
        rcases h_N with ⟨α, _, rfl⟩
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hqN_y]; ring
      exact ⟨hp_sq, (hBdry_p1 p hp_sq hp2).mpr h_N⟩

  have hPerim_Dsub : ∀ p ∈ D_sub,
      max (|p.1|) (|p.2|) = 1 ↔
        p ∈ segment ℝ (-σ, -1) (-σ, 1) ∪
            segment ℝ (-σ, -1) (qs.getD 0 (0, 0)) ∪
            segment ℝ (-σ, 1) (qs.getD N (0, 0)) := by
    intro p hp
    have hp_sq := hp.1
    constructor
    · intro hmax
      rcases max_choice (|p.1|) (|p.2|) with h1 | h2
      · rw [h1] at hmax
        have hp1_cases : p.1 = 1 ∨ p.1 = -1 := eq_or_eq_neg_of_abs_eq hmax
        have hp1_ns : p.1 = -σ := by
          have hne := hDsub_ne_sig p hp
          rcases hσ_cases with hs | hs <;> rcases hp1_cases with hp1 | hp1
          · exfalso; exact hne (hp1.trans hs.symm)
          · rw [hs, hp1]
          · rw [hs, hp1]; ring
          · exfalso; exact hne (hp1.trans hs.symm)
        left; left
        rw [segment_eq_image]
        rcases abs_le.mp hp_sq.2 with ⟨hy_lo, hy_hi⟩
        refine ⟨(p.2 + 1) / 2, ⟨by linarith only [hy_lo], by linarith only [hy_hi]⟩, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp1_ns]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      · rw [h2] at hmax
        rcases eq_or_eq_neg_of_abs_eq hmax with hp2_pos | hp2_neg
        · right; exact (hBdry_p1 p hp_sq hp2_pos).mp hp.2
        · left; right; exact (hBdry_m1 p hp_sq hp2_neg).mp hp.2
    · rintro ((h_wall | h_0) | h_N)
      · rw [segment_eq_image] at h_wall
        rcases h_wall with ⟨α, _, rfl⟩
        have h1 : |((1 - α) • (-σ, (-1 : ℝ)) + α • (-σ, (1 : ℝ))).1| = 1 := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          have : (1 - α) * -σ + α * -σ = -σ := by ring
          rw [this, abs_neg, hσ_abs]
        exact le_antisymm (max_le hp_sq.1 hp_sq.2) (by dsimp only; rw [h1]; exact le_max_left 1 _)
      · rw [segment_eq_image] at h_0
        rcases h_0 with ⟨α, _, rfl⟩
        have h2 : |((1 - α) • (-σ, (-1 : ℝ)) + α • qs.getD 0 (0, 0)).2| = 1 := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq0_y]
          have : (1 - α) * -1 + α * -1 = (-1 : ℝ) := by ring
          rw [this]; norm_num
        exact le_antisymm (max_le hp_sq.1 hp_sq.2) (by dsimp only; rw [h2]; exact le_max_right _ 1)
      · rw [segment_eq_image] at h_N
        rcases h_N with ⟨α, _, rfl⟩
        have h2 : |((1 - α) • (-σ, (1 : ℝ)) + α • qs.getD N (0, 0)).2| = 1 := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hqN_y]
          have : (1 - α) * 1 + α * 1 = (1 : ℝ) := by ring
          rw [this]; norm_num
        exact le_antisymm (max_le hp_sq.1 hp_sq.2) (by dsimp only; rw [h2]; exact le_max_right _ 1)

  have hExt_sq : ∀ z : ℝ × ℝ, z ∉ closedSquare2 1 → wRay Pd z = 0 := by
    have hDisj_out : ∀ a b : ℝ × ℝ,
        (∀ r ∈ segment ℝ a b, r ∉ closedSquare2 1) →
        Disjoint (segment ℝ a b) (polyEdgeSet2D Pd) := by
      intro a b hout
      rw [Set.disjoint_left]
      intro r hr h_edge
      exact hout r hr (hEdges_sub_Dsub h_edge).1
    have hY_out : ∀ z : ℝ × ℝ, 1 < |z.2| → wRay Pd z = 0 := by
      intro z hz2
      have hdisj : Disjoint (segment ℝ z (2, z.2)) (polyEdgeSet2D Pd) := by
        refine hDisj_out z (2, z.2) (fun r hr hsq => ?_)
        rw [segment_eq_image] at hr
        rcases hr with ⟨α, _, rfl⟩
        have hr2 : ((1 - α) • z + α • (2, z.2)).2 = z.2 := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have hle := hsq.2
        rw [hr2] at hle
        linarith only [hz2, hle]
      rw [hSegConst Pd hSimple_Pd'.1 z (2, z.2) hdisj]
      exact hExt_Pd' (2, z.2) (by norm_num)
    intro z hz_out
    by_cases hz1_gt : 1 < z.1
    · exact hExt_Pd' z hz1_gt
    · by_cases hz1_lt : z.1 < -1
      · have hdisj1 : Disjoint (segment ℝ z (z.1, 2)) (polyEdgeSet2D Pd) := by
          refine hDisj_out z (z.1, 2) (fun r hr hsq => ?_)
          rw [segment_eq_image] at hr
          rcases hr with ⟨α, _, rfl⟩
          have hr1 : ((1 - α) • z + α • (z.1, (2 : ℝ))).1 = z.1 := by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
          have hle := (abs_le.mp hsq.1).1
          rw [hr1] at hle
          linarith only [hz1_lt, hle]
        rw [hSegConst Pd hSimple_Pd'.1 z (z.1, 2) hdisj1]
        exact hY_out (z.1, 2) (by dsimp; norm_num)
      · have hz1_abs : |z.1| ≤ 1 := abs_le.mpr ⟨not_lt.mp hz1_lt, not_lt.mp hz1_gt⟩
        have hz2_gt : 1 < |z.2| := by
          by_contra hle2
          exact hz_out ⟨hz1_abs, not_lt.mp hle2⟩
        exact hY_out z hz2_gt

  have hAvoid_Blo : ∀ r : ℝ × ℝ,
      |r.1| < 1 → |r.2| < 1 → u_fn r ≤ u_lo → r ∉ polyEdgeSet2D Pd := by
    intro r hr1 hr2 hru h_edge
    rw [hEdges_Pd] at h_edge
    rcases h_edge with (((h_arc | h_wall) | h_0) | h_N)
    · rw [hArc_iff] at h_arc
      rcases h_arc with ⟨k, hk_seg⟩
      rw [segment_eq_image] at hk_seg
      rcases hk_seg with ⟨α, hα, hEq⟩
      have hulo := (hSeg_qs ⟨k.val, k.isLt⟩ α hα).1
      dsimp only at hulo hEq
      change u_lo < u_fn _ at hulo
      rw [hEq] at hulo
      linarith only [hru, hulo]
    · rw [segment_eq_image] at h_wall
      rcases h_wall with ⟨α, _, hEq⟩
      have h1 := congrArg Prod.fst hEq
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      have hr1_eq : r.1 = -σ := by linarith only [h1]
      have : |r.1| = 1 := by rw [hr1_eq, abs_neg, hσ_abs]
      linarith only [hr1, this]
    · rw [segment_eq_image] at h_0
      rcases h_0 with ⟨α, _, hEq⟩
      have h2 := congrArg Prod.snd hEq
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq0_y] at h2
      have hr2_eq : r.2 = -1 := by linarith only [h2]
      have : |r.2| = 1 := by rw [hr2_eq]; norm_num
      linarith only [hr2, this]
    · rw [segment_eq_image] at h_N
      rcases h_N with ⟨α, _, hEq⟩
      have h2 := congrArg Prod.snd hEq
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hqN_y] at h2
      have hr2_eq : r.2 = 1 := by linarith only [h2]
      have : |r.2| = 1 := by rw [hr2_eq]; norm_num
      linarith only [hr2, this]

  have hOpenBox_seg : ∀ a b : ℝ × ℝ,
      |a.1| < 1 → |a.2| < 1 → |b.1| < 1 → |b.2| < 1 →
      ∀ r ∈ segment ℝ a b, |r.1| < 1 ∧ |r.2| < 1 := by
    intro a b ha1 ha2 hb1 hb2 r hr
    rw [segment_eq_image] at hr
    rcases hr with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have h1α0 : 0 ≤ 1 - α := by linarith only [hα1]
    constructor
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc |(1 - α) * a.1 + α * b.1|
          ≤ |(1 - α) * a.1| + |α * b.1| := abs_add_le _ _
        _ = (1 - α) * |a.1| + α * |b.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1α0, abs_of_nonneg hα0]
        _ < (1 - α) * 1 + α * 1 := by
            rcases eq_or_lt_of_le hα0 with rfl | hα_pos
            · linarith only [ha1]
            · nlinarith only [ha1, hb1, hα_pos, h1α0]
        _ = 1 := by ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc |(1 - α) * a.2 + α * b.2|
          ≤ |(1 - α) * a.2| + |α * b.2| := abs_add_le _ _
        _ = (1 - α) * |a.2| + α * |b.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1α0, abs_of_nonneg hα0]
        _ < (1 - α) * 1 + α * 1 := by
            rcases eq_or_lt_of_le hα0 with rfl | hα_pos
            · linarith only [ha2]
            · nlinarith only [ha2, hb2, hα_pos, h1α0]
        _ = 1 := by ring

  have hDisk_Pd_eq : ∀ p : ℝ × ℝ, p ∈ jordanDisk2D Pd ↔ p ∈ D_sub := by
    let x_star : ℝ × ℝ := (-3 / 4 * σ, 0)
    have hxstar_1 : |x_star.1| < 1 := by
      dsimp [x_star]; rw [abs_mul, hσ_abs, mul_one]; norm_num
    have hxstar_2 : |x_star.2| < 1 := by dsimp [x_star]; norm_num
    have hxstar_u : u_fn x_star ≤ u_lo := by
      have : u_fn x_star = -3 / 4 + σ / 2 := by
        dsimp [u_fn, x_star]
        calc σ * (-3 / 4 * σ + 1 / 2) = -3 / 4 * (σ * σ) + σ / 2 := by ring
          _ = -3 / 4 + σ / 2 := by rw [hσ_sq]; ring
      rw [this]
      rcases hσ_cases with h | h <;> linarith only [h, hu_lo_pos]

    let z_ext : ℝ × ℝ := (2 * σ, 0)
    have hzext_out : z_ext ∉ closedSquare2 1 := by
      intro hsq
      have h1 := hsq.1
      dsimp [z_ext] at h1
      rw [abs_mul, hσ_abs, mul_one] at h1
      norm_num at h1
    have hzext_ray : wRay Pd z_ext = 0 := hExt_sq z_ext hzext_out
    have hzext_u : u_hi ≤ u_fn z_ext := by
      have : u_fn z_ext = 2 + σ / 2 := by
        dsimp [u_fn, z_ext]
        calc σ * (2 * σ + 1 / 2) = 2 * (σ * σ) + σ / 2 := by ring
          _ = 2 + σ / 2 := by rw [hσ_sq]; ring
      rw [this]
      have hρ2 := hρ₀.2
      rcases hσ_cases with h | h <;> linarith only [h, hu_hi_le_ρ04, hρ2]

    intro p
    constructor
    · intro hp_disk
      by_contra hp_nout
      have hp_not_edge : p ∉ polyEdgeSet2D Pd :=
        fun he => hp_nout (hEdges_sub_Dsub he)
      have hp_ray_ne : wRay Pd p ≠ 0 := by
        rcases hp_disk with he | hint
        · exfalso; exact hp_not_edge he
        · exact hint.2
      apply hp_ray_ne
      by_cases hp_sq : p ∈ closedSquare2 1
      · have hDisj_outD : ∀ a b : ℝ × ℝ,
            (∀ r ∈ segment ℝ a b, r ∉ D_sub) →
            Disjoint (segment ℝ a b) (polyEdgeSet2D Pd) := by
          intro a b hout
          rw [Set.disjoint_left]
          intro r hr he
          exact hout r hr (hEdges_sub_Dsub he)
        by_cases huhi : u_hi ≤ u_fn p
        · have hdisj : Disjoint (segment ℝ p z_ext) (polyEdgeSet2D Pd) := by
            refine hDisj_outD p z_ext (fun r hr hr_D => ?_)
            have hlt := hDsub_uhi r hr_D
            rw [segment_eq_image] at hr
            rcases hr with ⟨α, ⟨hα0, hα1⟩, rfl⟩
            rw [hu_aff] at hlt
            nlinarith only [hlt, huhi, hzext_u, hα0, hα1]
          rw [hSegConst Pd hSimple_Pd'.1 p z_ext hdisj, hzext_ray]
        · have hlt_hi : u_fn p < u_hi := not_le.mp huhi
          have hu_pos : 0 < u_fn p := by
            by_contra hle0
            exact hp_nout ⟨hp_sq, Or.inl (not_lt.mp hle0)⟩
          have hurho : u_fn p ≤ ρ₀ / 2 := by
            linarith only [hlt_hi, hu_hi_le_ρ04, hρ₀.1]
          have hfp_gt : c < f p := by
            by_contra hfle
            exact hp_nout ⟨hp_sq, Or.inr ⟨le_of_lt hu_pos, hurho, not_lt.mp hfle⟩⟩
          have hulo_lt : u_lo < u_fn p := by
            by_contra hle_lo
            have := h_flo p hp_sq (le_of_lt hu_pos) (not_lt.mp hle_lo)
            linarith only [this, hfp_gt]
          obtain ⟨q_hi, hqhi_sq, hqhi_u, hqhi_seg⟩ :=
            hRoute_hi p hp_sq hulo_lt hlt_hi hfp_gt
          change u_fn q_hi = u_hi at hqhi_u
          have hdisj1 : Disjoint (segment ℝ p q_hi) (polyEdgeSet2D Pd) := by
            refine hDisj_outD p q_hi (fun r hr hr_D => ?_)
            obtain ⟨_, hr_lo, _, hfr_gt⟩ := hqhi_seg r hr
            rcases hr_D.2 with hr_le0 | ⟨_, _, hfr_le⟩
            · dsimp [u_fn] at hr_le0; linarith only [hu_lo_pos, hr_lo, hr_le0]
            · linarith only [hfr_gt, hfr_le]
          have hdisj2 : Disjoint (segment ℝ q_hi z_ext) (polyEdgeSet2D Pd) := by
            refine hDisj_outD q_hi z_ext (fun r hr hr_D => ?_)
            have hlt := hDsub_uhi r hr_D
            rw [segment_eq_image] at hr
            rcases hr with ⟨α, ⟨hα0, hα1⟩, rfl⟩
            rw [hu_aff, hqhi_u] at hlt
            nlinarith only [hlt, hzext_u, hα0, hα1]
          rw [hSegConst Pd hSimple_Pd'.1 p q_hi hdisj1,
              hSegConst Pd hSimple_Pd'.1 q_hi z_ext hdisj2,
              hzext_ray]
      · exact hExt_sq p hp_sq
    · intro hp_D
      by_cases hp_edge : p ∈ polyEdgeSet2D Pd
      · exact Or.inl hp_edge
      · right
        refine ⟨hp_edge, ?_⟩
        have hp_sq := hp_D.1
        have hmax_ne : max (|p.1|) (|p.2|) ≠ 1 := by
          intro hmax
          have h3 := (hPerim_Dsub p hp_D).mp hmax
          apply hp_edge
          rw [hEdges_Pd]
          rcases h3 with ((h_w | h_0) | h_N)
          · left; left; right; exact h_w
          · left; right; rwa [segment_symm ℝ]
          · right; rwa [segment_symm ℝ]
        have hp1_lt1 : |p.1| < 1 := by
          rcases eq_or_lt_of_le hp_sq.1 with hEq | hlt
          · exfalso; apply hmax_ne
            exact le_antisymm (max_le hp_sq.1 hp_sq.2) (by rw [← hEq]; exact le_max_left _ _)
          · exact hlt
        have hp2_lt1 : |p.2| < 1 := by
          rcases eq_or_lt_of_le hp_sq.2 with hEq | hlt
          · exfalso; apply hmax_ne
            exact le_antisymm (max_le hp_sq.1 hp_sq.2) (by rw [← hEq]; exact le_max_right _ _)
          · exact hlt
        have huhi_gt : u_fn p < u_hi := hDsub_uhi p hp_D
        by_cases hulo : u_fn p ≤ u_lo
        · have hdisj : Disjoint (segment ℝ p x_star) (polyEdgeSet2D Pd) := by
            rw [Set.disjoint_left]
            intro r hr he
            obtain ⟨hr1, hr2⟩ := hOpenBox_seg p x_star hp1_lt1 hp2_lt1 hxstar_1 hxstar_2 r hr
            have hru : u_fn r ≤ u_lo := by
              rw [segment_eq_image] at hr
              rcases hr with ⟨α, ⟨hα0, hα1⟩, rfl⟩
              rw [hu_aff]
              nlinarith only [hulo, hxstar_u, hα0, hα1]
            exact hAvoid_Blo r hr1 hr2 hru he
          rw [hSegConst Pd hSimple_Pd'.1 p x_star hdisj, hxstar_ray]
          norm_num
        · have hulo_lt : u_lo < u_fn p := not_le.mp hulo
          have hfle : f p ≤ c := by
            rcases hp_D.2 with hle0 | ⟨_, _, hfc⟩
            · exfalso; linarith only [hu_lo_pos, hulo_lt, hle0]
            · exact hfc
          have hfp_lt : f p < c := by
            rcases eq_or_lt_of_le hfle with hEq | hlt
            · exfalso
              have harc := (hLevel_c p hp_sq
                (by dsimp only [u_fn, σ] at hulo_lt ⊢; linarith only [hu_lo_pos, hulo_lt])
                (by dsimp only [u_fn, σ] at huhi_gt ⊢; linarith only [huhi_gt, hu_hi_le_ρ04, hρ₀.1])
                hEq).1
              apply hp_edge
              rw [hEdges_Pd]; left; left; left; exact harc
            · exact hlt
          obtain ⟨q_lo, hqlo_sq, hqlo_u, hqlo_y, hqlo_seg⟩ :=
            hRoute_lo p hp_sq hulo_lt huhi_gt hfp_lt
          change u_fn q_lo = u_lo at hqlo_u
          have hqlo_x : |q_lo.1| < 1 := by
            have hp1_q : q_lo.1 = -1 / 2 + σ * u_lo := by
              calc q_lo.1 = -1 / 2 + (σ * σ) * (q_lo.1 + 1 / 2) := by rw [hσ_sq]; ring
                _ = -1 / 2 + σ * u_fn q_lo := by dsimp [u_fn]; ring
                _ = -1 / 2 + σ * u_lo := by rw [hqlo_u]
            rw [hp1_q]
            have hsu : |σ * u_lo| ≤ 1 / 32 := by
              rw [abs_mul, hσ_abs, one_mul, abs_of_pos hu_lo_pos]
              have hρ2 := hρ₀.2
              linarith only [hu_lo_lt_hi, hu_hi_le_ρ04, hρ2]
            rcases abs_le.mp hsu with ⟨hl, hr⟩
            exact abs_lt.mpr ⟨by linarith only [hl], by linarith only [hr]⟩
          have hdisj1 : Disjoint (segment ℝ p q_lo) (polyEdgeSet2D Pd) := by
            rw [Set.disjoint_left]
            intro r hr he
            obtain ⟨hr1, hr2⟩ := hOpenBox_seg p q_lo hp1_lt1 hp2_lt1 hqlo_x hqlo_y r hr
            obtain ⟨_, _, _, hfr_lt⟩ := hqlo_seg r hr
            rw [hEdges_Pd] at he
            rcases he with (((h_arc | h_wall) | h_0) | h_N)
            · rw [hArc_iff] at h_arc
              rcases h_arc with ⟨k, hk_seg⟩
              rw [segment_eq_image] at hk_seg
              rcases hk_seg with ⟨α, hα, hEq⟩
              have hfc := (hSeg_qs ⟨k.val, k.isLt⟩ α hα).2.2.2.2.2.2
              dsimp only at hfc hEq
              rw [hEq] at hfc
              linarith only [hfr_lt, hfc]
            · rw [segment_eq_image] at h_wall
              rcases h_wall with ⟨α, _, hEq⟩
              have h1 := congrArg Prod.fst hEq
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
              have : |r.1| = 1 := by
                have hr1_eq : r.1 = -σ := by linarith only [h1]
                rw [hr1_eq, abs_neg, hσ_abs]
              linarith only [hr1, this]
            · rw [segment_eq_image] at h_0
              rcases h_0 with ⟨α, _, hEq⟩
              have h2 := congrArg Prod.snd hEq
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq0_y] at h2
              have : |r.2| = 1 := by
                have hr2_eq : r.2 = -1 := by linarith only [h2]
                rw [hr2_eq]; norm_num
              linarith only [hr2, this]
            · rw [segment_eq_image] at h_N
              rcases h_N with ⟨α, _, hEq⟩
              have h2 := congrArg Prod.snd hEq
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hqN_y] at h2
              have : |r.2| = 1 := by
                have hr2_eq : r.2 = 1 := by linarith only [h2]
                rw [hr2_eq]; norm_num
              linarith only [hr2, this]
          have hdisj2 : Disjoint (segment ℝ q_lo x_star) (polyEdgeSet2D Pd) := by
            rw [Set.disjoint_left]
            intro r hr he
            obtain ⟨hr1, hr2⟩ := hOpenBox_seg q_lo x_star hqlo_x hqlo_y hxstar_1 hxstar_2 r hr
            have hru : u_fn r ≤ u_lo := by
              rw [segment_eq_image] at hr
              rcases hr with ⟨α, ⟨hα0, hα1⟩, rfl⟩
              rw [hu_aff, hqlo_u]
              nlinarith only [hxstar_u, hα0, hα1]
            exact hAvoid_Blo r hr1 hr2 hru he
          rw [hSegConst Pd hSimple_Pd'.1 p q_lo hdisj1,
              hSegConst Pd hSimple_Pd'.1 q_lo x_star hdisj2,
              hxstar_ray]
          norm_num

  have hψ_im_seg : ∀ k : Fin N,
      segment ℝ (ps.getD k.val (0, 0)) (ps.getD (k.val + 1) (0, 0)) =
        ψ '' segment ℝ (qs.getD k.val (0, 0)) (qs.getD (k.val + 1) (0, 0)) := by
    intro k
    ext w
    rw [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨(1 - α) • qs.getD k.val (0, 0) + α • qs.getD (k.val + 1) (0, 0),
        by rw [segment_eq_image]; exact ⟨α, hα, rfl⟩,
        (hψ_seg k α hα).1⟩
    · rintro ⟨q_pt, hq_seg, rfl⟩
      rw [segment_eq_image] at hq_seg
      rcases hq_seg with ⟨α, hα, rfl⟩
      exact ⟨α, hα, (hψ_seg k α hα).1.symm⟩

  have hSeg_sub_arc_qs : ∀ k : Fin N,
      segment ℝ (qs.getD k.val (0, 0)) (qs.getD (k.val + 1) (0, 0)) ⊆ polyArcSet2D qs := by
    intro k q hq
    rw [hArc_iff]
    exact ⟨k, hq⟩

  have hψ_vert : ∀ m : ℕ, m ≤ N → ψ (qs.getD m (0, 0)) = ps.getD m (0, 0) := by
    intro m hm
    by_cases hlt : m < N
    · have h0 := (hψ_seg ⟨m, hlt⟩ 0 ⟨le_rfl, zero_le_one⟩).1
      dsimp only at h0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact h0
    · have hm_eq : m = N := by omega
      subst hm_eq
      have h1 := (hψ_seg ⟨N - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩).1
      dsimp only at h1
      simp only [sub_self, zero_smul, zero_add, one_smul,
        show N - 1 + 1 = N by omega] at h1
      exact h1

  have hNe_ps : ∀ k : Fin (ps.length - 1),
      ps.getD k.val (0, 0) ≠ ps.getD (k.val + 1) (0, 0) := by
    intro k hEq
    have hkN : k.val < N := by omega
    rw [← hψ_vert k.val (by omega), ← hψ_vert (k.val + 1) (by omega)] at hEq
    have hq0 : qs.getD k.val (0, 0) ∈ polyArcSet2D qs :=
      hSeg_sub_arc_qs ⟨k.val, hkN⟩ (left_mem_segment ℝ _ _)
    have hq1 : qs.getD (k.val + 1) (0, 0) ∈ polyArcSet2D qs :=
      hSeg_sub_arc_qs ⟨k.val, hkN⟩ (right_mem_segment ℝ _ _)
    exact hNe_qs ⟨k.val, hkN⟩ (hψ_inj hq0 hq1 hEq)

  have hAdj_ps : ∀ k : ℕ, k + 2 < ps.length →
      segment ℝ (ps.getD k (0, 0)) (ps.getD (k + 1) (0, 0)) ∩
        segment ℝ (ps.getD (k + 1) (0, 0)) (ps.getD (k + 2) (0, 0)) ⊆
        {ps.getD (k + 1) (0, 0)} := by
    intro k hk2 w ⟨hw1, hw2⟩
    have hkN : k < N := by omega
    have hk1N : k + 1 < N := by omega
    rw [hψ_im_seg ⟨k, hkN⟩] at hw1
    rw [hψ_im_seg ⟨k + 1, hk1N⟩] at hw2
    rcases hw1 with ⟨q₁, hq1, rfl⟩
    rcases hw2 with ⟨q₂, hq2, hEq⟩
    have hq_eq : q₁ = q₂ := hψ_inj
      (hSeg_sub_arc_qs ⟨k, hkN⟩ hq1)
      (hSeg_sub_arc_qs ⟨k + 1, hk1N⟩ hq2) hEq.symm
    subst hq_eq
    have hq_mid : q₁ = qs.getD (k + 1) (0, 0) :=
      hAdj_qs k (by omega) ⟨hq1, hq2⟩
    rw [Set.mem_singleton_iff, hq_mid, hψ_vert (k + 1) (by omega)]

  have hDisj_ps : ∀ i j : Fin (ps.length - 1),
      i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
      Disjoint (segment ℝ (ps.getD i.val (0, 0)) (ps.getD (i.val + 1) (0, 0)))
               (segment ℝ (ps.getD j.val (0, 0)) (ps.getD (j.val + 1) (0, 0))) := by
    intro i j hij hij1 hji1
    have hiN : i.val < N := by have := i.isLt; omega
    have hjN : j.val < N := by have := j.isLt; omega
    rw [Set.disjoint_left]
    intro w hwi hwj
    rw [hψ_im_seg ⟨i.val, hiN⟩] at hwi
    rw [hψ_im_seg ⟨j.val, hjN⟩] at hwj
    rcases hwi with ⟨q₁, hq1, rfl⟩
    rcases hwj with ⟨q₂, hq2, hEq⟩
    have hq_eq : q₁ = q₂ := hψ_inj
      (hSeg_sub_arc_qs ⟨i.val, hiN⟩ hq1)
      (hSeg_sub_arc_qs ⟨j.val, hjN⟩ hq2) hEq.symm
    subst hq_eq
    exact Set.disjoint_left.mp
      (hDisj_qs ⟨i.val, hiN⟩ ⟨j.val, hjN⟩ hij hij1 hji1) hq1 hq2

  have hSeg_ps_box : ∀ k : Fin (ps.length - 1), ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let w := (1 - α) • ps.getD k.val (0, 0) + α • ps.getD (k.val + 1) (0, 0)
      |w.1| < 1 ∧ |w.2| ≤ 1 ∧
      (w.2 = -σ_ori ↔ (k.val = 0 ∧ α = 0)) ∧
      (w.2 = -(-σ_ori) ↔ (k.val + 1 = ps.length - 1 ∧ α = 1)) := by
    intro k α hα
    have hkN : k.val < N := by have := k.isLt; omega
    obtain ⟨_, hw1_Icc, hw2_abs, hwm, hwp⟩ := hψ_seg ⟨k.val, hkN⟩ α hα
    obtain ⟨_, _, _, _, hqm, hqp, _⟩ := hSeg_qs ⟨k.val, hkN⟩ α hα
    dsimp only at hw1_Icc hw2_abs hwm hwp hqm hqp ⊢
    have hw1_lt1 : |((1 - α) • ps.getD k.val (0, 0) + α • ps.getD (k.val + 1) (0, 0)).1| < 1 := by
      have hρ2 := hρ₁.2
      exact abs_lt.mpr ⟨by linarith only [hw1_Icc.1, hρ2], by linarith only [hw1_Icc.2]⟩
    rw [neg_neg]
    exact ⟨hw1_lt1, hw2_abs, hwm.trans hqm,
      (hwp.trans hqp).trans (and_congr_left' (by omega))⟩

  have hnsori_cases : -σ_ori = 1 ∨ -σ_ori = -1 := by
    rcases hσ_ori with h | h <;> rw [h] <;> norm_num

  have hPt_form : Pt = if σ_side_sel then ps ++ [(1, -(-σ_ori)), (1, -σ_ori)]
                       else ps.reverse ++ [(1, -σ_ori), (1, -(-σ_ori))] := by
    cases σ_side_sel <;> simp [Pt, nobsCapTgtPoly]

  obtain ⟨hSimple_Pt', hEdges_Pt', _, _, hJump_Pt''⟩ :=
    hBoxCap σ_side_sel 1 (-σ_ori) ps (Or.inl rfl) hnsori_cases hps_len2
      hNe_ps hAdj_ps hDisj_ps hSeg_ps_box
  rw [← hPt_form] at hSimple_Pt' hEdges_Pt' hJump_Pt''
  have hEdges_Pt : polyEdgeSet2D Pt =
      polyArcSet2D ps ∪ segment ℝ (1, -σ_ori) (1, σ_ori) ∪
        segment ℝ (ps.getD 0 (0, 0)) (1, -σ_ori) ∪
        segment ℝ (ps.getD N (0, 0)) (1, σ_ori) := by
    have h := hEdges_Pt'
    rw [neg_neg, hps_sub] at h
    exact h
  have hJump_Pt : ∀ q : ℝ × ℝ, q.1 < 1 → |q.2| < 1 →
      (∀ w ∈ polyArcSet2D ps, w.2 = q.2 → w.1 ≤ q.1) → wRay Pt q ≠ 0 :=
    hJump_Pt'' rfl

  let R_tgt : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) 1 ∧ |w.2| ≤ 1}
  have hConv_Rtgt : Convex ℝ R_tgt := by
    rintro a ⟨⟨ha_lo, ha_hi⟩, ha2⟩ b ⟨⟨hb_lo, hb_hi⟩, hb2⟩ u v hu hv huv
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc 1 / 2 - ρ₁ / 2 = (u + v) * (1 / 2 - ρ₁ / 2) := by rw [huv, one_mul]
        _ = u * (1 / 2 - ρ₁ / 2) + v * (1 / 2 - ρ₁ / 2) := add_mul _ _ _
        _ ≤ u * a.1 + v * b.1 :=
            add_le_add (mul_le_mul_of_nonneg_left ha_lo hu) (mul_le_mul_of_nonneg_left hb_lo hv)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith only [ha_hi, hb_hi, hu, hv, huv]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc |u * a.2 + v * b.2|
          ≤ |u * a.2| + |v * b.2| := abs_add_le _ _
        _ = u * |a.2| + v * |b.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * 1 + v * 1 := by nlinarith only [ha2, hb2, hu, hv]
        _ = 1 := by linarith only [huv]

  have hps_vert_Rtgt : ∀ v ∈ ps, v ∈ R_tgt := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨m, hm, rfl⟩
    rw [← hGetD_eq_getElem ps m hm (0, 0)]
    by_cases hlt : m < N
    · obtain ⟨_, hw1, hw2, _, _⟩ := hψ_seg ⟨m, hlt⟩ 0 ⟨le_rfl, zero_le_one⟩
      dsimp only at hw1 hw2
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hw1 hw2
      exact ⟨⟨hw1.1, by linarith only [hw1.2]⟩, hw2⟩
    · have hm_eq : m = N := by omega
      subst hm_eq
      obtain ⟨_, hw1, hw2, _, _⟩ := hψ_seg ⟨N - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩
      dsimp only at hw1 hw2
      simp only [sub_self, zero_smul, zero_add, one_smul,
        show N - 1 + 1 = N by omega] at hw1 hw2
      exact ⟨⟨hw1.1, by linarith only [hw1.2]⟩, hw2⟩

  have hPt_vert_Rtgt : ∀ v ∈ Pt, v ∈ R_tgt := by
    intro v hv
    have hρ_pos := hρ₁.1
    cases σ_side_sel
    · dsimp [Pt, nobsCapTgtPoly] at hv
      rw [List.mem_append, List.mem_reverse] at hv
      rcases hv with hv_ps | hv_wall
      · exact hps_vert_Rtgt v hv_ps
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_wall
        rcases hv_wall with rfl | rfl
        · exact ⟨⟨by dsimp; linarith only [hρ_pos], le_rfl⟩, by dsimp; rw [abs_neg, hσ_ori_abs]⟩
        · exact ⟨⟨by dsimp; linarith only [hρ_pos], le_rfl⟩, by dsimp; rw [hσ_ori_abs]⟩
    · dsimp [Pt, nobsCapTgtPoly] at hv
      rw [List.mem_append] at hv
      rcases hv with hv_ps | hv_wall
      · exact hps_vert_Rtgt v hv_ps
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_wall
        rcases hv_wall with rfl | rfl
        · exact ⟨⟨by dsimp; linarith only [hρ_pos], le_rfl⟩, by dsimp; rw [hσ_ori_abs]⟩
        · exact ⟨⟨by dsimp; linarith only [hρ_pos], le_rfl⟩, by dsimp; rw [abs_neg, hσ_ori_abs]⟩

  obtain ⟨ε_t, tris_t, hTD_t, _⟩ := hMeisters Pt hSimple_Pt'
  have hDisk_Pt_Rtgt : jordanDisk2D Pt ⊆ R_tgt := by
    have hDt_sub : (⋃ t ∈ tris_t, triHull2D t) ⊆ R_tgt := by
      rw [Set.iUnion₂_subset_iff]
      intro t ht
      obtain ⟨hv1, hv2, hv3, _⟩ := hTD_t.2.1 t ht
      refine convexHull_min ?_ hConv_Rtgt
      rintro v (rfl | rfl | rfl)
      · exact hPt_vert_Rtgt t.1 hv1
      · exact hPt_vert_Rtgt t.2.1 hv2
      · exact hPt_vert_Rtgt t.2.2 hv3
    intro w hw
    rcases hw with he | ⟨hne, hray⟩
    · exact hDt_sub (hTD_t.2.2.2.1 he)
    · obtain ⟨hiff, hor⟩ := hTD_t.2.2.2.2.1 w hne
      have hw_eps : wRay Pt w = ε_t := hor.resolve_left hray
      exact hDt_sub (hiff.mpr hw_eps)

  have hp0_props : (ps.getD 0 (0, 0)).1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) ∧
      (ps.getD 0 (0, 0)).2 = -σ_ori := by
    obtain ⟨_, hw1, _, hwm, _⟩ := hψ_seg ⟨0, hN_pos⟩ 0 ⟨le_rfl, zero_le_one⟩
    dsimp only at hw1 hwm
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hw1 hwm
    exact ⟨hw1, hwm.mpr hq0_y⟩

  have hpN_props : (ps.getD N (0, 0)).1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) ∧
      (ps.getD N (0, 0)).2 = σ_ori := by
    obtain ⟨_, hw1, _, _, hwp⟩ := hψ_seg ⟨N - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩
    dsimp only at hw1 hwp
    simp only [sub_self, zero_smul, zero_add, one_smul,
      show N - 1 + 1 = N by omega] at hw1 hwp
    exact ⟨hw1, hwp.mpr hqN_y⟩

  have hArc_ps_bounds : ∀ w ∈ polyArcSet2D ps,
      w.1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) ∧ |w.2| ≤ 1 ∧
      (w.2 = -σ_ori → w = ps.getD 0 (0, 0)) ∧
      (w.2 = σ_ori → w = ps.getD N (0, 0)) := by
    intro w hw
    rw [hArc_iff] at hw
    rcases hw with ⟨k, hk_seg⟩
    have hkN : k.val < N := by have := k.isLt; omega
    rw [segment_eq_image] at hk_seg
    rcases hk_seg with ⟨α, hα, rfl⟩
    obtain ⟨_, hw1, hw2, hwm, hwp⟩ := hψ_seg ⟨k.val, hkN⟩ α hα
    obtain ⟨_, _, _, _, hqm, hqp, _⟩ := hSeg_qs ⟨k.val, hkN⟩ α hα
    dsimp only at hw1 hw2 hwm hwp hqm hqp
    refine ⟨hw1, hw2, ?_, ?_⟩
    · intro hy
      obtain ⟨hk0, hα0⟩ := hqm.mp (hwm.mp hy)
      rw [hk0, hα0]; simp
    · intro hy
      obtain ⟨hk1, hα1⟩ := hqp.mp (hwp.mp hy)
      rw [hα1]; dsimp only
      rw [sub_self, zero_smul, zero_add, one_smul, hk1]

  have hPt_horiz_mem : ∀ (y_c : ℝ) (p_c : ℝ × ℝ),
      ((y_c = -σ_ori ∧ p_c = ps.getD 0 (0, 0)) ∨ (y_c = σ_ori ∧ p_c = ps.getD N (0, 0))) →
      ∀ w ∈ jordanDisk2D Pt, w.2 = y_c → w ∈ segment ℝ p_c (1, y_c) := by
    intro y_c p_c hcase w hw hwy
    have hpc_info : p_c.1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) ∧ p_c.2 = y_c := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp0_props
      · exact hpN_props
    have hw_R := hDisk_Pt_Rtgt hw
    have hpc_le_w1 : p_c.1 ≤ w.1 := by
      by_contra hlt_pc
      have hw1_lt : w.1 < p_c.1 := not_le.mp hlt_pc
      have hAvoid_left : ∀ r : ℝ × ℝ, r.2 = y_c → r.1 < p_c.1 → r ∉ polyEdgeSet2D Pt := by
        intro r hry hr1 he
        rw [hEdges_Pt] at he
        rcases he with (((h_arc | h_wall) | h_0) | h_N)
        · obtain ⟨_, _, hm0, hmN⟩ := hArc_ps_bounds r h_arc
          rcases hcase with ⟨hyc, hpc⟩ | ⟨hyc, hpc⟩
          · have hr_eq := hm0 (hry.trans hyc)
            rw [hr_eq, ← hpc] at hr1; linarith only [hr1]
          · have hr_eq := hmN (hry.trans hyc)
            rw [hr_eq, ← hpc] at hr1; linarith only [hr1]
        · rw [segment_eq_image] at h_wall
          rcases h_wall with ⟨α, _, hEq⟩
          have h1 := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
          have hr1_eq : r.1 = 1 := by linarith only [h1]
          linarith only [hr1, hr1_eq, hpc_info.1.2]
        · rw [segment_eq_image] at h_0
          rcases h_0 with ⟨α, ⟨hα0, hα1⟩, hEq⟩
          rcases hcase with ⟨hyc, hpc⟩ | ⟨hyc, _⟩
          · have h1 := congrArg Prod.fst hEq
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← hpc] at h1
            nlinarith only [h1, hr1, hpc_info.1.2, hα0, hα1]
          · have h2 := congrArg Prod.snd hEq
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp0_props.2] at h2
            have hr2_eq : r.2 = -σ_ori := by linarith only [h2]
            exact hσ_ori_ne (hyc.symm.trans (hry.symm.trans hr2_eq))
        · rw [segment_eq_image] at h_N
          rcases h_N with ⟨α, ⟨hα0, hα1⟩, hEq⟩
          rcases hcase with ⟨hyc, _⟩ | ⟨hyc, hpc⟩
          · have h2 := congrArg Prod.snd hEq
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hpN_props.2] at h2
            have hr2_eq : r.2 = σ_ori := by linarith only [h2]
            exact hσ_ori_ne ((hry.symm.trans hr2_eq).symm.trans hyc)
          · have h1 := congrArg Prod.fst hEq
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← hpc] at h1
            nlinarith only [h1, hr1, hpc_info.1.2, hα0, hα1]
      have hdisj : Disjoint (segment ℝ (-2, y_c) w) (polyEdgeSet2D Pt) := by
        rw [Set.disjoint_left]
        intro r hr he
        rw [segment_eq_image] at hr
        rcases hr with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have hry : ((1 - α) • (-2, y_c) + α • w).2 = y_c := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hwy]; ring
        have hr1 : ((1 - α) • (-2, y_c) + α • w).1 < p_c.1 := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          have hm2_lt : (-2 : ℝ) < p_c.1 := by
            have hρ2 := hρ₁.2
            linarith only [hpc_info.1.1, hρ2]
          rcases eq_or_lt_of_le hα0 with rfl | hα_pos
          · linarith only [hm2_lt]
          · nlinarith only [hm2_lt, hw1_lt, hα_pos, hα1]
        exact hAvoid_left _ hry hr1 he
      have hw_not_edge : w ∉ polyEdgeSet2D Pt := hAvoid_left w hwy hw1_lt
      have hm2_out : ((-2 : ℝ), y_c) ∉ jordanDisk2D Pt := by
        intro hm2_in
        have hm2_R := hDisk_Pt_Rtgt hm2_in
        have h1 := hm2_R.1.1
        have hρ2 := hρ₁.2
        dsimp only at h1
        linarith only [h1, hρ2]
      have hm2_ray0 : wRay Pt (-2, y_c) = 0 := by
        by_contra hne
        exact hm2_out (Or.inr ⟨fun he => hm2_out (Or.inl he), hne⟩)
      have hw_ray0 : wRay Pt w = 0 := by
        rw [← hSegConst Pt hSimple_Pt'.1 (-2, y_c) w hdisj, hm2_ray0]
      rcases hw with he | ⟨_, hne⟩
      · exact hw_not_edge he
      · exact hne hw_ray0
    have hd_pos : 0 < 1 - p_c.1 := by linarith only [hpc_info.1.2]
    let α : ℝ := (w.1 - p_c.1) / (1 - p_c.1)
    have hα0 : 0 ≤ α := div_nonneg (by linarith only [hpc_le_w1]) (le_of_lt hd_pos)
    have hα1 : α ≤ 1 := (div_le_one hd_pos).mpr (by linarith only [hw_R.1.2])
    rw [segment_eq_image]
    refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
    have hmul : α * (1 - p_c.1) = w.1 - p_c.1 := div_mul_cancel₀ _ (ne_of_gt hd_pos)
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith only [hmul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hpc_info.2, hwy]; ring

  have hPt_bounds_perim : ∀ w ∈ jordanDisk2D Pt,
      w.1 ∈ Set.Icc (1 / 2 - ρ₁ / 2) 1 ∧ |w.2| ≤ 1 ∧
      (max (|w.1|) (|w.2|) = 1 ↔
        w ∈ segment ℝ (1, -σ_ori) (1, σ_ori) ∪
            segment ℝ (ps.getD 0 (0, 0)) (1, -σ_ori) ∪
            segment ℝ (ps.getD N (0, 0)) (1, σ_ori)) := by
    intro w hw
    obtain ⟨hw1_Icc, hw2_abs⟩ := hDisk_Pt_Rtgt hw
    have hw1_pos : 0 < w.1 := by have hρ2 := hρ₁.2; linarith only [hw1_Icc.1, hρ2]
    have hw1_abs : |w.1| ≤ 1 := by rw [abs_of_pos hw1_pos]; exact hw1_Icc.2
    refine ⟨hw1_Icc, hw2_abs, ?_⟩
    constructor
    · intro hmax
      rcases max_choice (|w.1|) (|w.2|) with h1 | h2
      · rw [h1, abs_of_pos hw1_pos] at hmax
        left; left
        rw [segment_eq_image]
        have hsw_abs : |σ_ori * w.2| ≤ 1 := by rw [abs_mul, hσ_ori_abs, one_mul]; exact hw2_abs
        rcases abs_le.mp hsw_abs with ⟨hlo, hhi⟩
        refine ⟨(σ_ori * w.2 + 1) / 2, ⟨by linarith only [hlo], by linarith only [hhi]⟩, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hmax]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          calc (1 - (σ_ori * w.2 + 1) / 2) * -σ_ori + (σ_ori * w.2 + 1) / 2 * σ_ori
              = (σ_ori * σ_ori) * w.2 := by ring
            _ = w.2 := by rw [hσ_ori_sq, one_mul]
      · rw [h2] at hmax
        have hw2_cases : w.2 = -σ_ori ∨ w.2 = σ_ori := by
          rcases eq_or_eq_neg_of_abs_eq hmax with hw2 | hw2 <;>
            rcases hσ_ori with hs | hs
          · right; rw [hw2, hs]
          · left; rw [hw2, hs]; ring
          · left; rw [hw2, hs]
          · right; rw [hw2, hs]
        rcases hw2_cases with hwm | hwp
        · left; right
          exact hPt_horiz_mem (-σ_ori) (ps.getD 0 (0, 0)) (Or.inl ⟨rfl, rfl⟩) w hw hwm
        · right
          exact hPt_horiz_mem σ_ori (ps.getD N (0, 0)) (Or.inr ⟨rfl, rfl⟩) w hw hwp
    · rintro ((h_wall | h_0) | h_N)
      · rw [segment_eq_image] at h_wall
        rcases h_wall with ⟨α, _, rfl⟩
        have h1 : |((1 - α) • ((1 : ℝ), -σ_ori) + α • ((1 : ℝ), σ_ori)).1| = 1 := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          have : (1 - α) * 1 + α * 1 = (1 : ℝ) := by ring
          rw [this]; norm_num
        exact le_antisymm (max_le hw1_abs hw2_abs) (by dsimp only; rw [h1]; exact le_max_left 1 _)
      · rw [segment_eq_image] at h_0
        rcases h_0 with ⟨α, _, rfl⟩
        have h2 : |((1 - α) • ps.getD 0 (0, 0) + α • ((1 : ℝ), -σ_ori)).2| = 1 := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp0_props.2]
          have : (1 - α) * -σ_ori + α * -σ_ori = -σ_ori := by ring
          rw [this, abs_neg, hσ_ori_abs]
        exact le_antisymm (max_le hw1_abs hw2_abs) (by dsimp only; rw [h2]; exact le_max_right _ 1)
      · rw [segment_eq_image] at h_N
        rcases h_N with ⟨α, _, rfl⟩
        have h2 : |((1 - α) • ps.getD N (0, 0) + α • ((1 : ℝ), σ_ori)).2| = 1 := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hpN_props.2]
          have : (1 - α) * σ_ori + α * σ_ori = σ_ori := by ring
          rw [this, hσ_ori_abs]
        exact le_antisymm (max_le hw1_abs hw2_abs) (by dsimp only; rw [h2]; exact le_max_right _ 1)

  have hCross_avoid : ∀ ps₂ : List (ℝ × ℝ),
      2 ≤ ps₂.length →
      Disjoint (polyArcSet2D ps₂) (polyArcSet2D ps) →
      (ps₂.getD 0 (0, 0)).1 < (ps.getD 0 (0, 0)).1 →
      (∀ j : Fin (ps₂.length - 1), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let w := (1 - α) • ps₂.getD j.val (0, 0) + α • ps₂.getD (j.val + 1) (0, 0)
        w.1 ≤ 3 / 4 ∧ |w.2| ≤ 1 ∧
        (w.2 = -σ_ori ↔ (j.val = 0 ∧ α = 0)) ∧
        (w.2 = σ_ori ↔ (j.val + 1 = ps₂.length - 1 ∧ α = 1))) →
      Disjoint (polyArcSet2D ps₂) (jordanDisk2D Pt) := by
    intro ps₂ hps2_len hDisj_arcs hp20_lt hSeg_ps2
    let M : ℕ := ps₂.length - 1
    have hM_pos : 1 ≤ M := by dsimp [M]; omega
    let p_start : ℝ × ℝ := ps₂.getD 0 (0, 0)
    let p_prev : ℝ × ℝ := ps₂.getD (M - 1) (0, 0)
    let p_end : ℝ × ℝ := ps₂.getD M (0, 0)

    have hArc2_props : ∀ w ∈ polyArcSet2D ps₂,
        w.1 ≤ 3 / 4 ∧ |w.2| ≤ 1 ∧
        (w.2 = -σ_ori → w = p_start) ∧
        (w.2 = σ_ori → w = p_end) := by
      intro w hw
      rw [hArc_iff] at hw
      rcases hw with ⟨j, hj_seg⟩
      rw [segment_eq_image] at hj_seg
      rcases hj_seg with ⟨α, hα, rfl⟩
      obtain ⟨hw1, hw2, hwm, hwp⟩ := hSeg_ps2 j α hα
      refine ⟨hw1, hw2, ?_, ?_⟩
      · intro hy
        obtain ⟨hj0, hα0⟩ := hwm.mp hy
        rw [hj0, hα0]; simp [p_start]
      · intro hy
        obtain ⟨hj1, hα1⟩ := hwp.mp hy
        rw [hα1]; dsimp only
        rw [sub_self, zero_smul, zero_add, one_smul]
        have hj_eq : j.val + 1 = M := hj1
        rw [hj_eq]

    have hpstart_arc : p_start ∈ polyArcSet2D ps₂ := by
      rw [hArc_iff]
      exact ⟨⟨0, hM_pos⟩, left_mem_segment ℝ _ _⟩
    have hpend_arc : p_end ∈ polyArcSet2D ps₂ := by
      rw [hArc_iff]
      refine ⟨⟨M - 1, by dsimp [M] at hM_pos ⊢; omega⟩, ?_⟩
      dsimp only
      rw [show M - 1 + 1 = M by omega]
      exact right_mem_segment ℝ _ _

    have hpstart_y : p_start.2 = -σ_ori := by
      have h0 := (hSeg_ps2 ⟨0, hM_pos⟩ 0 ⟨le_rfl, zero_le_one⟩).2.2.1
      dsimp only at h0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact h0.mpr (by simp)

    have hpend_y : p_end.2 = σ_ori := by
      have h1 := (hSeg_ps2 ⟨M - 1, by dsimp [M] at hM_pos ⊢; omega⟩ 1 ⟨zero_le_one, le_rfl⟩).2.2.2
      dsimp only at h1
      simp only [sub_self, zero_smul, zero_add, one_smul,
        show M - 1 + 1 = M by omega] at h1
      exact h1.mpr (by dsimp [M]; simp)

    have hpprev_ne_ori : p_prev.2 ≠ σ_ori := by
      intro hEq
      have h0 := (hSeg_ps2 ⟨M - 1, by dsimp [M] at hM_pos ⊢; omega⟩ 0 ⟨le_rfl, zero_le_one⟩).2.2.2
      dsimp only at h0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      have hfalse := (h0.mp hEq).2
      norm_num at hfalse

    have hpprev_props : p_prev.1 ≤ 3 / 4 ∧ |p_prev.2| ≤ 1 := by
      have h0 := hSeg_ps2 ⟨M - 1, by dsimp [M] at hM_pos ⊢; omega⟩ 0 ⟨le_rfl, zero_le_one⟩
      dsimp only at h0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact ⟨h0.1, h0.2.1⟩

    have hpstart_out : p_start ∉ jordanDisk2D Pt := by
      intro hp_in
      have hseg := hPt_horiz_mem (-σ_ori) (ps.getD 0 (0, 0)) (Or.inl ⟨rfl, rfl⟩)
        p_start hp_in hpstart_y
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨α, ⟨hα0, hα1⟩, hEq⟩
      have h1 := congrArg Prod.fst hEq
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      nlinarith only [h1, hp20_lt, hp0_props.1.2, hα0, hα1]

    have hpstart_ray0 : wRay Pt p_start = 0 := by
      by_contra hne
      exact hpstart_out (Or.inr ⟨fun he => hpstart_out (Or.inl he), hne⟩)

    let S_int : Set (ℝ × ℝ) := {w ∈ polyArcSet2D ps₂ | w.2 ≠ σ_ori}
    have hSint_disj : Disjoint S_int (polyEdgeSet2D Pt) := by
      rw [Set.disjoint_left]
      rintro w ⟨hw_arc2, hw_ne⟩ he
      obtain ⟨hw1_34, _, hwm, _⟩ := hArc2_props w hw_arc2
      rw [hEdges_Pt] at he
      rcases he with (((h_arc | h_wall) | h_0) | h_N)
      · exact Set.disjoint_left.mp hDisj_arcs hw_arc2 h_arc
      · rw [segment_eq_image] at h_wall
        rcases h_wall with ⟨α, _, hEq⟩
        have h1 := congrArg Prod.fst hEq
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
        have hw1_eq : w.1 = 1 := by linarith only [h1]
        linarith only [hw1_34, hw1_eq]
      · rw [segment_eq_image] at h_0
        rcases h_0 with ⟨α, ⟨hα0, hα1⟩, hEq⟩
        have h2 := congrArg Prod.snd hEq
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp0_props.2] at h2
        have hw2_eq : w.2 = -σ_ori := by linarith only [h2]
        have hw_eq_st := hwm hw2_eq
        have h1 := congrArg Prod.fst hEq
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hw_eq_st] at h1
        dsimp only [p_start] at h1
        nlinarith only [h1, hp20_lt, hp0_props.1.2, hα0, hα1]
      · rw [segment_eq_image] at h_N
        rcases h_N with ⟨α, _, hEq⟩
        have h2 := congrArg Prod.snd hEq
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hpN_props.2] at h2
        have hw2_eq : w.2 = σ_ori := by linarith only [h2]
        exact hw_ne hw2_eq

    let Pref : ℕ → Set (ℝ × ℝ) := fun m =>
      ⋃ (j : ℕ) (_ : j < m), segment ℝ (ps₂.getD j (0, 0)) (ps₂.getD (j + 1) (0, 0))
    let g_tail : ℝ → ℝ × ℝ := fun α => (1 - α) • p_prev + α • p_end
    let Tail : Set (ℝ × ℝ) := g_tail '' Set.Ico (0 : ℝ) 1

    have hTail_conn : IsPreconnected Tail := by
      have hg_cont : Continuous g_tail := by
        dsimp [g_tail]
        exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact isPreconnected_Ico.image g_tail hg_cont.continuousOn

    have hpprev_Tail : p_prev ∈ Tail := by
      refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
      dsimp [g_tail]; simp

    have hSint_eq : S_int = Pref (M - 1) ∪ Tail := by
      ext w
      constructor
      · rintro ⟨hw_arc2, hw_ne⟩
        rw [hArc_iff] at hw_arc2
        rcases hw_arc2 with ⟨j, hj_seg⟩
        have hjM : j.val < M := j.isLt
        by_cases hj_lt : j.val < M - 1
        · left
          simp only [Pref, Set.mem_iUnion]
          exact ⟨j.val, hj_lt, hj_seg⟩
        · right
          have hj_eq : j.val = M - 1 := by omega
          rw [segment_eq_image] at hj_seg
          rcases hj_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
          have hα_ne1 : α ≠ 1 := by
            intro hα_eq1
            apply hw_ne
            rw [hα_eq1]; dsimp only
            rw [sub_self, zero_smul, zero_add, one_smul, hj_eq,
                show M - 1 + 1 = M by omega]
            exact hpend_y
          refine ⟨α, ⟨hα0, lt_of_le_of_ne hα1 hα_ne1⟩, ?_⟩
          dsimp [g_tail, p_prev, p_end]
          rw [hj_eq, show M - 1 + 1 = M by omega]
      · rintro (h_pref | h_tail)
        · simp only [Pref, Set.mem_iUnion] at h_pref
          rcases h_pref with ⟨j, hj_lt, hj_seg⟩
          have hjM : j < ps₂.length - 1 := by dsimp [M] at hj_lt; omega
          have hw_arc2 : w ∈ polyArcSet2D ps₂ := by
            rw [hArc_iff]; exact ⟨⟨j, hjM⟩, hj_seg⟩
          refine ⟨hw_arc2, ?_⟩
          rw [segment_eq_image] at hj_seg
          rcases hj_seg with ⟨α, hα, rfl⟩
          have hwp := (hSeg_ps2 ⟨j, hjM⟩ α hα).2.2.2
          dsimp only at hwp
          intro hy
          have hj1 := (hwp.mp hy).1
          dsimp [M] at hj_lt; omega
        · rcases h_tail with ⟨α, ⟨hα0, hα_lt1⟩, rfl⟩
          have hjM : M - 1 < ps₂.length - 1 := by dsimp [M] at hM_pos ⊢; omega
          have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, le_of_lt hα_lt1⟩
          have hw_arc2 : g_tail α ∈ polyArcSet2D ps₂ := by
            rw [hArc_iff]
            refine ⟨⟨M - 1, hjM⟩, ?_⟩
            dsimp only
            rw [show M - 1 + 1 = M by omega, segment_eq_image]
            exact ⟨α, hα_Icc, rfl⟩
          refine ⟨hw_arc2, ?_⟩
          have hwp := (hSeg_ps2 ⟨M - 1, hjM⟩ α hα_Icc).2.2.2
          dsimp only at hwp
          rw [show M - 1 + 1 = M by omega] at hwp
          intro hy
          have hα1 := (hwp.mp hy).2
          linarith only [hα_lt1, hα1]

    have hSint_conn : IsPreconnected S_int := by
      rw [hSint_eq]
      by_cases hM1 : M = 1
      · have hPref0 : Pref (M - 1) = ∅ := by
          rw [hM1]; dsimp [Pref]; simp
        rw [hPref0, Set.empty_union]
        exact hTail_conn
      · have hM2 : 1 ≤ M - 1 := by omega
        have hPref_ind : ∀ k : ℕ, 1 ≤ k → k ≤ M - 1 →
            IsPreconnected (Pref k) ∧ ps₂.getD k (0, 0) ∈ Pref k := by
          intro k hk1 hkM
          induction k with
          | zero => omega
          | succ r ih =>
            by_cases hr0 : r = 0
            · subst hr0
              have hP1 : Pref 1 = segment ℝ (ps₂.getD 0 (0, 0)) (ps₂.getD 1 (0, 0)) := by
                ext x; simp [Pref]
              rw [hP1]
              exact ⟨(convex_segment _ _).isPreconnected, right_mem_segment ℝ _ _⟩
            · obtain ⟨hconn_r, hmem_r⟩ := ih (by omega) (by omega)
              have hP_succ : Pref (r + 1) =
                  Pref r ∪ segment ℝ (ps₂.getD r (0, 0)) (ps₂.getD (r + 1) (0, 0)) := by
                ext x
                simp only [Pref, Set.mem_iUnion, Set.mem_union]
                constructor
                · rintro ⟨j, hj, hseg⟩
                  by_cases hjr : j < r
                  · exact Or.inl ⟨j, hjr, hseg⟩
                  · have hjeq : j = r := by omega
                    subst hjeq; exact Or.inr hseg
                · rintro (⟨j, hj, hseg⟩ | hseg)
                  · exact ⟨j, by omega, hseg⟩
                  · exact ⟨r, by omega, hseg⟩
              rw [hP_succ]
              exact ⟨IsPreconnected.union (ps₂.getD r (0, 0)) hmem_r
                (left_mem_segment ℝ _ _) hconn_r (convex_segment _ _).isPreconnected,
                Or.inr (right_mem_segment ℝ _ _)⟩
        obtain ⟨hPref_conn, hPref_mem⟩ := hPref_ind (M - 1) hM2 le_rfl
        exact IsPreconnected.union p_prev hPref_mem hpprev_Tail hPref_conn hTail_conn

    have hpstart_Sint : p_start ∈ S_int :=
      ⟨hpstart_arc, fun hy => hσ_ori_ne (hy.symm.trans hpstart_y)⟩

    have hSint_ray0 : ∀ w ∈ S_int, wRay Pt w = 0 := by
      intro w hw
      rw [hWind.2.2.1 Pt hSimple_Pt'.1 S_int hSint_conn hSint_disj w hw p_start hpstart_Sint]
      exact hpstart_ray0

    rw [Set.disjoint_left]
    intro w_in hw_arc2 hw_disk
    by_cases hw_Sint : w_in ∈ S_int
    · have hne : w_in ∉ polyEdgeSet2D Pt := Set.disjoint_left.mp hSint_disj hw_Sint
      have hr0 : wRay Pt w_in = 0 := hSint_ray0 w_in hw_Sint
      rcases hw_disk with he | ⟨_, hne0⟩
      · exact hne he
      · exact hne0 hr0
    · have hw_ori : w_in.2 = σ_ori := by
        by_contra hne
        exact hw_Sint ⟨hw_arc2, hne⟩
      have hw_eq_end : w_in = p_end := (hArc2_props w_in hw_arc2).2.2.2 hw_ori
      rw [hw_eq_end] at hw_disk
      have hpend_seg : p_end ∈ segment ℝ (ps.getD N (0, 0)) (1, σ_ori) :=
        hPt_horiz_mem σ_ori (ps.getD N (0, 0)) (Or.inr ⟨rfl, rfl⟩) p_end hw_disk hpend_y
      have hpend_ge : (ps.getD N (0, 0)).1 ≤ p_end.1 := by
        rw [segment_eq_image] at hpend_seg
        rcases hpend_seg with ⟨α, ⟨hα0, hα1⟩, hEq⟩
        have h1 := congrArg Prod.fst hEq
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
        nlinarith only [h1, hpN_props.1.2, hα0, hα1]
      have hpN_arc : ps.getD N (0, 0) ∈ polyArcSet2D ps := by
        rw [hArc_iff]
        refine ⟨⟨N - 1, by omega⟩, ?_⟩
        dsimp only
        rw [show N - 1 + 1 = N by omega]
        exact right_mem_segment ℝ _ _
      have hpend_ne_pN : (ps.getD N (0, 0)).1 ≠ p_end.1 := by
        intro hEq1
        have hEq_pt : ps.getD N (0, 0) = p_end := by
          ext
          · exact hEq1
          · rw [hpN_props.2, hpend_y]
        rw [hEq_pt] at hpN_arc
        exact Set.disjoint_left.mp hDisj_arcs hpend_arc hpN_arc
      have hpend_gt : (ps.getD N (0, 0)).1 < p_end.1 := lt_of_le_of_ne hpend_ge hpend_ne_pN
      have hpend_le34 : p_end.1 ≤ 3 / 4 := (hArc2_props p_end hpend_arc).1

      let x_mid : ℝ := ((ps.getD N (0, 0)).1 + p_end.1) / 2
      have hxmid_gt : (ps.getD N (0, 0)).1 < x_mid := by dsimp [x_mid]; linarith only [hpend_gt]
      have hxmid_lt : x_mid < p_end.1 := by dsimp [x_mid]; linarith only [hpend_gt]

      let K_right : Set (ℝ × ℝ) := polyArcSet2D ps ∩ {w : ℝ × ℝ | x_mid ≤ w.1}
      have hArc_ps_comp : IsCompact (polyArcSet2D ps) := by
        unfold polyArcSet2D
        refine isCompact_iUnion (fun i => ?_)
        rw [segment_eq_image]
        exact isCompact_Icc.image
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
      have hK_comp : IsCompact K_right :=
        hArc_ps_comp.inter_right (isClosed_le continuous_const continuous_fst)

      have hExists_ymax : ∃ y_max : ℝ, y_max < 1 ∧
          ∀ w ∈ polyArcSet2D ps, x_mid ≤ w.1 → σ_ori * w.2 ≤ y_max := by
        by_cases hKne : K_right.Nonempty
        · obtain ⟨w_max, hw_max_in, hw_max_ge⟩ :=
            hK_comp.exists_isMaxOn hKne (continuous_const.mul continuous_snd).continuousOn
          refine ⟨σ_ori * w_max.2, ?_, ?_⟩
          · have hw_abs : |σ_ori * w_max.2| ≤ 1 := by
              rw [abs_mul, hσ_ori_abs, one_mul]
              exact (hArc_ps_bounds w_max hw_max_in.1).2.1
            have hw_le1 : σ_ori * w_max.2 ≤ 1 := (abs_le.mp hw_abs).2
            refine lt_of_le_of_ne hw_le1 (fun hEq1 => ?_)
            have hw2_ori : w_max.2 = σ_ori := by
              calc w_max.2 = (σ_ori * σ_ori) * w_max.2 := by rw [hσ_ori_sq, one_mul]
                _ = σ_ori * (σ_ori * w_max.2) := by ring
                _ = σ_ori * 1 := by rw [hEq1]
                _ = σ_ori := mul_one _
            have hw_eq_pN := (hArc_ps_bounds w_max hw_max_in.1).2.2.2 hw2_ori
            have hx_ge : x_mid ≤ w_max.1 := hw_max_in.2
            rw [hw_eq_pN] at hx_ge
            linarith only [hxmid_gt, hx_ge]
          · intro w hw_arc hw_x
            exact hw_max_ge ⟨hw_arc, hw_x⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hKne
          refine ⟨0, zero_lt_one, ?_⟩
          intro w hw_arc hw_x
          have hmem : w ∈ K_right := ⟨hw_arc, hw_x⟩
          rw [hKne] at hmem
          exact False.elim hmem

      obtain ⟨y_max, hy_max_lt1, hy_max_bd⟩ := hExists_ymax
      let y_low : ℝ := max 0 y_max
      have hylow_nonneg : 0 ≤ y_low := le_max_left 0 y_max
      have hylow_ge_ymax : y_max ≤ y_low := le_max_right 0 y_max
      have hylow_lt1 : y_low < 1 := max_lt zero_lt_one hy_max_lt1

      let y_prev : ℝ := σ_ori * p_prev.2
      have hyprev_abs : |y_prev| ≤ 1 := by
        dsimp [y_prev]; rw [abs_mul, hσ_ori_abs, one_mul]; exact hpprev_props.2
      have hyprev_lt1 : y_prev < 1 := by
        refine lt_of_le_of_ne (abs_le.mp hyprev_abs).2 (fun hEq1 => ?_)
        apply hpprev_ne_ori
        calc p_prev.2 = (σ_ori * σ_ori) * p_prev.2 := by rw [hσ_ori_sq, one_mul]
          _ = σ_ori * y_prev := by dsimp [y_prev]; ring
          _ = σ_ori := by rw [hEq1, mul_one]
      have hyprev_ge_m1 : -1 ≤ y_prev := (abs_le.mp hyprev_abs).1

      let D_x : ℝ := 2 * (|p_end.1 - p_prev.1| + 1)
      have hDx_pos : 0 < D_x := by
        dsimp [D_x]; have := abs_nonneg (p_end.1 - p_prev.1); linarith only [this]
      let δ_bd : ℝ := min (1 / 2) (min ((1 - y_low) / 4) ((p_end.1 - x_mid) / D_x))
      have hδbd_pos : 0 < δ_bd := by
        refine lt_min (by norm_num) (lt_min (by linarith only [hylow_lt1]) ?_)
        exact div_pos (by linarith only [hxmid_lt]) hDx_pos
      let δ : ℝ := δ_bd / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [hδbd_pos]
      have hδ_lt_bd : δ < δ_bd := by dsimp [δ]; linarith only [hδbd_pos]
      have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt_bd (min_le_left _ _)
      have hδ_lt_y : δ < (1 - y_low) / 4 :=
        lt_of_lt_of_le hδ_lt_bd (le_trans (min_le_right _ _) (min_le_left _ _))
      have hδ_lt_x : δ < (p_end.1 - x_mid) / D_x :=
        lt_of_lt_of_le hδ_lt_bd (le_trans (min_le_right _ _) (min_le_right _ _))

      let α_q : ℝ := 1 - δ
      let q_del : ℝ × ℝ := g_tail α_q
      have hq_Tail : q_del ∈ Tail :=
        ⟨α_q, ⟨by dsimp [α_q]; linarith only [hδ_lt_half],
               by dsimp [α_q]; linarith only [hδ_pos]⟩, rfl⟩
      have hq_Sint : q_del ∈ S_int := by rw [hSint_eq]; exact Or.inr hq_Tail
      have hq_ray0 : wRay Pt q_del = 0 := hSint_ray0 q_del hq_Sint

      have hq1_val : q_del.1 = p_end.1 - δ * (p_end.1 - p_prev.1) := by
        dsimp only [q_del, g_tail, α_q]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring

      have hq1_lt1 : q_del.1 < 1 := by
        have hcomb : q_del.1 = δ * p_prev.1 + (1 - δ) * p_end.1 := by linarith only [hq1_val]
        rw [hcomb]
        nlinarith only [hpprev_props.1, hpend_le34, hδ_pos, hδ_lt_half]

      have hq1_gt_xmid : x_mid < q_del.1 := by
        have hmul_lt : δ * D_x < p_end.1 - x_mid := (lt_div_iff₀ hDx_pos).mp hδ_lt_x
        have habs_le : p_end.1 - p_prev.1 ≤ |p_end.1 - p_prev.1| := le_abs_self _
        have habs_nn : 0 ≤ |p_end.1 - p_prev.1| := abs_nonneg _
        have hstep : δ * (p_end.1 - p_prev.1) ≤ δ * D_x := by
          dsimp only [D_x]; nlinarith only [hδ_pos, habs_le, habs_nn]
        linarith only [hq1_val, hmul_lt, hstep]

      have hq2_ori : σ_ori * q_del.2 = 1 - δ * (1 - y_prev) := by
        dsimp only [q_del, g_tail, α_q, y_prev]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hpend_y]
        calc σ_ori * ((1 - (1 - δ)) * p_prev.2 + (1 - δ) * σ_ori)
            = δ * (σ_ori * p_prev.2) + (1 - δ) * (σ_ori * σ_ori) := by ring
          _ = 1 - δ * (1 - σ_ori * p_prev.2) := by rw [hσ_ori_sq]; ring

      have hq2_ori_lt1 : σ_ori * q_del.2 < 1 := by
        rw [hq2_ori]; nlinarith only [hδ_pos, hyprev_lt1]

      have hq2_ori_gt_ylow : y_low < σ_ori * q_del.2 := by
        rw [hq2_ori]
        nlinarith only [hδ_pos, hδ_lt_y, hyprev_ge_m1]

      have hq2_abs_lt1 : |q_del.2| < 1 := by
        have hEq_abs : |q_del.2| = |σ_ori * q_del.2| := by
          rw [abs_mul, hσ_ori_abs, one_mul]
        rw [hEq_abs]
        exact abs_lt.mpr ⟨by linarith only [hylow_nonneg, hq2_ori_gt_ylow], hq2_ori_lt1⟩

      have hq_ray_ne0 : wRay Pt q_del ≠ 0 := by
        refine hJump_Pt q_del hq1_lt1 hq2_abs_lt1 (fun w hw_ps hw_y => ?_)
        by_contra hgt
        have hx_ge : x_mid ≤ w.1 := by linarith only [not_le.mp hgt, hq1_gt_xmid]
        have hy_le := hy_max_bd w hw_ps hx_ge
        rw [hw_y] at hy_le
        linarith only [hy_le, hylow_ge_ymax, hq2_ori_gt_ylow]

      exact hq_ray_ne0 hq_ray0

  refine ⟨hSimple_Pd', fun x _ => hRay_Pd_01 x, hSimple_Pt', hPt_bounds_perim,
          hDisk_Pd_eq, ?_, hLevel_c, hCross_avoid⟩
  intro p hp
  have hp_D : p ∈ D_sub := (hDisk_Pd_eq p).mp hp
  have hp_uhi : σ * (p.1 + 1 / 2) < u_hi := hDsub_uhi p hp_D
  exact ⟨by linarith only [hp_uhi, hu_hi_le_ρ04], hPerim_Dsub p hp_D⟩

