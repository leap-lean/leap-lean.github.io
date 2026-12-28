import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem exists_regular_perturbation_in_ball : ∀ (F : List (List R3)) (r : ℝ),
      0 < r →
      (∀ G : List (List R3), InLinkBall F r G → IsEmbeddedPolygonalLink G) →
      ∃ F' : List (List R3), InLinkBall F r F' ∧ IsRegularPolygonalLink F' :=
by
  intro F r hr hBall

  
  have exists_gp2d : ∀ (N : ℕ) (p₀ : Fin N → ℝ × ℝ) (r' : ℝ), 0 < r' →
      ∃ q : Fin N → ℝ × ℝ,
        (∀ u : Fin N, |(q u).1 - (p₀ u).1| < r' ∧ |(q u).2 - (p₀ u).2| < r') ∧
        (∀ u v : Fin N, u ≠ v → q u ≠ q v) ∧
        (∀ u v w : Fin N, u ≠ v → u ≠ w → v ≠ w → det2D (q v - q u) (q w - q u) ≠ 0) ∧
        (∀ u₁ v₁ u₂ v₂ u₃ v₃ : Fin N, List.Nodup [u₁, v₁, u₂, v₂, u₃, v₃] →
          ∀ pt : ℝ × ℝ,
            ¬ (det2D (q v₁ - q u₁) (pt - q u₁) = 0 ∧
               det2D (q v₂ - q u₂) (pt - q u₂) = 0 ∧
               det2D (q v₃ - q u₃) (pt - q u₃) = 0)) := by
    intro N p₀ r' hr'
    have exists_real_avoid : ∀ (a b : ℝ), a < b → ∀ (bad : List ℝ),
        ∃ x ∈ Set.Ioo a b, x ∉ bad := by
      intro a b hab bad
      have hinf : (Set.Ioo a b \ {x : ℝ | x ∈ bad}).Infinite :=
        (Set.Ioo_infinite hab).sdiff (List.finite_toSet bad)
      obtain ⟨x, hx_ioo, hx_nbad⟩ := hinf.nonempty
      exact ⟨x, hx_ioo, hx_nbad⟩
    have exists_2d_avoid : ∀ (p : ℝ × ℝ) (lines : List ((ℝ × ℝ) × ℝ)),
        ∃ z : ℝ × ℝ, |z.1 - p.1| < r' ∧ |z.2 - p.2| < r' ∧
          ∀ l ∈ lines, l.1 ≠ (0, 0) → l.1.1 * z.1 + l.1.2 * z.2 ≠ l.2 := by
      intro p lines
      obtain ⟨x, hx_ioo, hx_nbad⟩ :=
        exists_real_avoid (p.1 - r') (p.1 + r') (by linarith) (lines.map (fun l => l.2 / l.1.1))
      obtain ⟨y, hy_ioo, hy_nbad⟩ :=
        exists_real_avoid (p.2 - r') (p.2 + r') (by linarith)
          (lines.map (fun l => (l.2 - l.1.1 * x) / l.1.2))
      refine ⟨(x, y), ?_, ?_, ?_⟩
      · rw [abs_sub_lt_iff]; exact ⟨by linarith [hx_ioo.2], by linarith [hx_ioo.1]⟩
      · rw [abs_sub_lt_iff]; exact ⟨by linarith [hy_ioo.2], by linarith [hy_ioo.1]⟩
      · intro l hl hnz heq
        dsimp only at heq
        by_cases hb : l.1.2 = 0
        · have ha : l.1.1 ≠ 0 := fun ha0 => hnz (Prod.ext ha0 hb)
          rw [hb, zero_mul, add_zero] at heq
          have hx_eq : x = l.2 / l.1.1 := ((div_eq_iff ha).mpr (by linarith)).symm
          exact hx_nbad (hx_eq ▸ List.mem_map_of_mem hl)
        · have hy_eq : y = (l.2 - l.1.1 * x) / l.1.2 := ((div_eq_iff hb).mpr (by linarith)).symm
          exact hy_nbad (hy_eq ▸ List.mem_map_of_mem hl)
    let dirLine : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
      fun p d => ((-d.2, d.1), -d.2 * p.1 + d.1 * p.2)
    have dirLine_nz : ∀ {p d : ℝ × ℝ}, d ≠ (0, 0) → (dirLine p d).1 ≠ (0, 0) := by
      intro p d hd h0
      apply hd
      dsimp [dirLine] at h0
      exact Prod.ext (by linarith [(Prod.mk.inj h0).2]) (by linarith [(Prod.mk.inj h0).1])
    have dirLine_iff : ∀ (p d z : ℝ × ℝ),
        (dirLine p d).1.1 * z.1 + (dirLine p d).1.2 * z.2 = (dirLine p d).2 ↔
          det2D d (z - p) = 0 := by
      intro p d z
      dsimp [dirLine, det2D]
      constructor <;> intro h <;> linarith
    have det2D_swap_end : ∀ (a b pt : ℝ × ℝ),
        det2D (a - b) (pt - b) = -det2D (b - a) (pt - a) := by
      intro a b pt; dsimp [det2D]; ring
    have col_swap23 : ∀ (a b c : ℝ × ℝ),
        det2D (c - a) (b - a) = -det2D (b - a) (c - a) := by
      intro a b c; dsimp [det2D]; ring
    have col_swap12 : ∀ (a b c : ℝ × ℝ),
        det2D (a - b) (c - b) = -det2D (b - a) (c - a) := by
      intro a b c; dsimp [det2D]; ring
    have par_inter_col : ∀ {p₁ d₁ p₂ d₂ pt : ℝ × ℝ},
        d₂ ≠ (0, 0) →
        det2D d₁ (pt - p₁) = 0 →
        det2D d₂ (pt - p₂) = 0 →
        det2D d₁ d₂ = 0 →
        det2D d₁ (p₂ - p₁) = 0 := by
      intro p₁ d₁ p₂ d₂ pt hd₂ h1 h2 hpar
      by_contra hcol
      apply hd₂
      have hx : d₂.1 * det2D d₁ (p₂ - p₁) =
          d₂.1 * det2D d₁ (pt - p₁) - d₁.1 * det2D d₂ (pt - p₂) -
            (pt.1 - p₂.1) * det2D d₁ d₂ := by
        dsimp [det2D]; ring
      have hy : d₂.2 * det2D d₁ (p₂ - p₁) =
          d₂.2 * det2D d₁ (pt - p₁) - d₁.2 * det2D d₂ (pt - p₂) -
            (pt.2 - p₂.2) * det2D d₁ d₂ := by
        dsimp [det2D]; ring
      rw [h1, h2, hpar] at hx hy
      have hx0 : d₂.1 * det2D d₁ (p₂ - p₁) = 0 := by linarith
      have hy0 : d₂.2 * det2D d₁ (p₂ - p₁) = 0 := by linarith
      exact Prod.ext ((mul_eq_zero.mp hx0).resolve_right hcol)
        ((mul_eq_zero.mp hy0).resolve_right hcol)
    let cramerPt : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ :=
      fun p₁ d₁ p₂ d₂ =>
        let t := det2D (p₂ - p₁) d₂ / det2D d₁ d₂
        (p₁.1 + t * d₁.1, p₁.2 + t * d₁.2)
    have cramerPt_on1 : ∀ (p₁ d₁ p₂ d₂ : ℝ × ℝ),
        det2D d₁ (cramerPt p₁ d₁ p₂ d₂ - p₁) = 0 := by
      intro p₁ d₁ p₂ d₂; dsimp [cramerPt, det2D]; ring
    have cramerPt_unique : ∀ {p₁ d₁ p₂ d₂ pt : ℝ × ℝ},
        det2D d₁ d₂ ≠ 0 →
        det2D d₁ (pt - p₁) = 0 →
        det2D d₂ (pt - p₂) = 0 →
        pt = cramerPt p₁ d₁ p₂ d₂ := by
      intro p₁ d₁ p₂ d₂ pt hΔ h1 h2
      have hx : det2D d₁ d₂ * (pt.1 - p₁.1) =
          d₂.1 * det2D d₁ (pt - p₁) - d₁.1 * det2D d₂ (pt - p₂) +
            d₁.1 * det2D (p₂ - p₁) d₂ := by
        dsimp [det2D]; ring
      have hy : det2D d₁ d₂ * (pt.2 - p₁.2) =
          d₂.2 * det2D d₁ (pt - p₁) - d₁.2 * det2D d₂ (pt - p₂) +
            d₁.2 * det2D (p₂ - p₁) d₂ := by
        dsimp [det2D]; ring
      rw [h1, h2] at hx hy
      apply Prod.ext
      · dsimp [cramerPt]
        have hdiv : det2D (p₂ - p₁) d₂ / det2D d₁ d₂ * d₁.1 = pt.1 - p₁.1 := by
          rw [div_mul_eq_mul_div, div_eq_iff hΔ]; linarith
        linarith
      · dsimp [cramerPt]
        have hdiv : det2D (p₂ - p₁) d₂ / det2D d₁ d₂ * d₁.2 = pt.2 - p₁.2 := by
          rw [div_mul_eq_mul_div, div_eq_iff hΔ]; linarith
        linarith
    have nodup6_swap3 : ∀ {α : Type} {a₁ b₁ a₂ b₂ a₃ b₃ : α},
        List.Nodup [a₁, b₁, a₂, b₂, a₃, b₃] → List.Nodup [a₁, b₁, a₂, b₂, b₃, a₃] := by
      intro α a₁ b₁ a₂ b₂ a₃ b₃ h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at h ⊢
      rcases h with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩,
        ⟨h45, h46⟩, h56⟩
      exact ⟨⟨h12, h13, h14, h16, h15⟩, ⟨h23, h24, h26, h25⟩, ⟨h34, h36, h35⟩,
        ⟨h46, h45⟩, h56.symm⟩
    have nodup6_rot : ∀ {α : Type} {a₁ b₁ a₂ b₂ a₃ b₃ : α},
        List.Nodup [a₁, b₁, a₂, b₂, a₃, b₃] → List.Nodup [a₂, b₂, a₃, b₃, a₁, b₁] := by
      intro α a₁ b₁ a₂ b₂ a₃ b₃ h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at h ⊢
      rcases h with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩,
        ⟨h45, h46⟩, h56⟩
      exact ⟨⟨h34, h35, h36, h13.symm, h23.symm⟩, ⟨h45, h46, h14.symm, h24.symm⟩,
        ⟨h56, h15.symm, h25.symm⟩, ⟨h16.symm, h26.symm⟩, h12⟩
    have nodup6_init : ∀ {α : Type} {a₁ b₁ a₂ b₂ a₃ b₃ : α},
        List.Nodup [a₁, b₁, a₂, b₂, a₃, b₃] →
        a₁ ≠ b₃ ∧ b₁ ≠ b₃ ∧ a₂ ≠ b₃ ∧ b₂ ≠ b₃ ∧ a₃ ≠ b₃ ∧
          List.Nodup [a₁, b₁, a₂, b₂, a₃] := by
      intro α a₁ b₁ a₂ b₂ a₃ b₃ h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at h ⊢
      rcases h with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩,
        ⟨h45, h46⟩, h56⟩
      exact ⟨h16, h26, h36, h46, h56,
        ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
    let p₀_ext : ℕ → ℝ × ℝ := fun m => if hm : m < N then p₀ ⟨m, hm⟩ else (0, 0)
    have h_ind : ∀ m : ℕ, ∃ q : ℕ → ℝ × ℝ,
        (∀ u < m, |(q u).1 - (p₀_ext u).1| < r' ∧ |(q u).2 - (p₀_ext u).2| < r') ∧
        (∀ u < m, ∀ v < m, u ≠ v → q u ≠ q v) ∧
        (∀ u < m, ∀ v < m, ∀ w < m, u ≠ v → u ≠ w → v ≠ w →
          det2D (q v - q u) (q w - q u) ≠ 0) ∧
        (∀ u₁ < m, ∀ v₁ < m, ∀ u₂ < m, ∀ v₂ < m, ∀ u₃ < m, ∀ v₃ < m,
          List.Nodup [u₁, v₁, u₂, v₂, u₃, v₃] →
          ∀ pt : ℝ × ℝ,
            ¬ (det2D (q v₁ - q u₁) (pt - q u₁) = 0 ∧
               det2D (q v₂ - q u₂) (pt - q u₂) = 0 ∧
               det2D (q v₃ - q u₃) (pt - q u₃) = 0)) := by
      intro m
      induction m with
      | zero =>
          refine ⟨fun _ => (0, 0), ?_, ?_, ?_, ?_⟩
          · intro u hu; omega
          · intro u hu; omega
          · intro u hu; omega
          · intro u₁ hu₁; omega
      | succ m ih =>
          obtain ⟨q, hDist, hGP1, hGP2, hGP4⟩ := ih
          let lines₁ : List ((ℝ × ℝ) × ℝ) :=
            (List.range m).map (fun a => (((1 : ℝ), (0 : ℝ)), (q a).1))
          let lines₂ : List ((ℝ × ℝ) × ℝ) :=
            (List.range m).flatMap (fun a =>
              (List.range m).flatMap (fun b =>
                if a = b then [] else [dirLine (q a) (q b - q a)]))
          let lines₃ : List ((ℝ × ℝ) × ℝ) :=
            (List.range m).flatMap (fun u₁ =>
              (List.range m).flatMap (fun v₁ =>
                (List.range m).flatMap (fun u₂ =>
                  (List.range m).flatMap (fun v₂ =>
                    (List.range m).flatMap (fun u₃ =>
                      @ite _ (List.Nodup [u₁, v₁, u₂, v₂, u₃] ∧
                          det2D (q v₁ - q u₁) (q v₂ - q u₂) ≠ 0) (Classical.propDecidable _)
                        [dirLine (q u₃)
                          (cramerPt (q u₁) (q v₁ - q u₁) (q u₂) (q v₂ - q u₂) - q u₃)]
                        [])))))
          obtain ⟨qm, hqm_x, hqm_y, hqm_avoid⟩ :=
            exists_2d_avoid (p₀_ext m) ((lines₁ ++ lines₂) ++ lines₃)
          let q' : ℕ → ℝ × ℝ := fun k => if k = m then qm else q k
          have hq'_lt : ∀ k < m, q' k = q k := fun k hk => if_neg (by omega)
          have hq'_m : q' m = qm := if_pos rfl
          have h_avoid1 : ∀ a < m, qm.1 ≠ (q a).1 := by
            intro a ha heq
            have hmem : (((1 : ℝ), (0 : ℝ)), (q a).1) ∈ (lines₁ ++ lines₂) ++ lines₃ :=
              List.mem_append_left _ (List.mem_append_left _
                (List.mem_map_of_mem (f := fun a => (((1 : ℝ), (0 : ℝ)), (q a).1))
                  (List.mem_range.mpr ha)))
            have hnz : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by
              intro h0; have := (Prod.mk.inj h0).1; norm_num at this
            exact hqm_avoid _ hmem hnz (by dsimp; linarith)
          have h_avoid2 : ∀ a < m, ∀ b < m, a ≠ b → det2D (q b - q a) (qm - q a) ≠ 0 := by
            intro a ha b hb hab hdet
            have hmem2 : dirLine (q a) (q b - q a) ∈ lines₂ := by
              simp only [lines₂, List.mem_flatMap, List.mem_range]
              exact ⟨a, ha, b, hb, by rw [if_neg hab]; simp⟩
            have hmem : dirLine (q a) (q b - q a) ∈ (lines₁ ++ lines₂) ++ lines₃ :=
              List.mem_append_left _ (List.mem_append_right _ hmem2)
            have hd_nz : q b - q a ≠ (0, 0) := by
              intro h0
              apply hGP1 a ha b hb hab
              exact Prod.ext (by linarith [(Prod.mk.inj h0).1]) (by linarith [(Prod.mk.inj h0).2])
            exact hqm_avoid _ hmem (dirLine_nz hd_nz) ((dirLine_iff _ _ _).mpr hdet)
          refine ⟨q', ?_, ?_, ?_, ?_⟩
          · intro u hu
            by_cases hum : u = m
            · rw [hum, hq'_m]; exact ⟨hqm_x, hqm_y⟩
            · rw [hq'_lt u (by omega)]; exact hDist u (by omega)
          · intro u hu v hv huv
            by_cases hum : u = m
            · have hvm : v < m := by omega
              rw [hum, hq'_m, hq'_lt v hvm]
              intro heq
              exact h_avoid1 v hvm (congrArg Prod.fst heq)
            · by_cases hvm : v = m
              · have hum' : u < m := by omega
                rw [hq'_lt u hum', hvm, hq'_m]
                intro heq
                exact h_avoid1 u hum' (congrArg Prod.fst heq.symm)
              · rw [hq'_lt u (by omega), hq'_lt v (by omega)]
                exact hGP1 u (by omega) v (by omega) huv
          · intro u hu v hv w hw huv huw hvw
            by_cases hwm : w = m
            · have hu' : u < m := by omega
              have hv' : v < m := by omega
              rw [hq'_lt u hu', hq'_lt v hv', hwm, hq'_m]
              exact h_avoid2 u hu' v hv' huv
            · by_cases hvm : v = m
              · have hu' : u < m := by omega
                have hw' : w < m := by omega
                rw [hq'_lt u hu', hvm, hq'_m, hq'_lt w hw']
                intro h0
                have h0' : det2D (q w - q u) (qm - q u) = 0 := by
                  have := col_swap23 (q u) qm (q w); linarith
                exact h_avoid2 u hu' w hw' huw h0'
              · by_cases hum : u = m
                · have hv' : v < m := by omega
                  have hw' : w < m := by omega
                  rw [hum, hq'_m, hq'_lt v hv', hq'_lt w hw']
                  intro h0
                  have h0' : det2D (q w - q v) (qm - q v) = 0 := by
                    have h12 := col_swap12 qm (q v) (q w)
                    have h23 := col_swap23 (q v) qm (q w)
                    linarith
                  exact h_avoid2 v hv' w hw' hvw h0'
                · rw [hq'_lt u (by omega), hq'_lt v (by omega), hq'_lt w (by omega)]
                  exact hGP2 u (by omega) v (by omega) w (by omega) huv huw hvw
          · intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ u₃ hu₃ v₃ hv₃ hnd pt
            let OnLine : ℕ → ℕ → Prop := fun a b => det2D (q' b - q' a) (pt - q' a) = 0
            have onLine_symm : ∀ {a b : ℕ}, OnLine a b → OnLine b a := by
              intro a b h
              dsimp [OnLine] at h ⊢
              rw [det2D_swap_end, h, neg_zero]
            have gp4_last : ∀ {a₁ b₁ a₂ b₂ a₃ : ℕ},
                a₁ < m → b₁ < m → a₂ < m → b₂ < m → a₃ < m →
                List.Nodup [a₁, b₁, a₂, b₂, a₃] →
                ¬ (OnLine a₁ b₁ ∧ OnLine a₂ b₂ ∧ OnLine a₃ m) := by
              intro a₁ b₁ a₂ b₂ a₃ ha₁ hb₁ ha₂ hb₂ ha₃ hnd5 ⟨hl1, hl2, hl3⟩
              dsimp [OnLine] at hl1 hl2 hl3
              rw [hq'_lt a₁ ha₁, hq'_lt b₁ hb₁] at hl1
              rw [hq'_lt a₂ ha₂, hq'_lt b₂ hb₂] at hl2
              rw [hq'_lt a₃ ha₃, hq'_m] at hl3
              have hnd5_exp := hnd5
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd5_exp
              rcases hnd5_exp with ⟨⟨hab1, ha1a2, ha1b2, ha1a3⟩, ⟨hb1a2, hb1b2, hb1a3⟩,
                ⟨hab2, ha2a3⟩, hb2a3⟩
              have hd2_nz : q b₂ - q a₂ ≠ (0, 0) := by
                intro h0
                apply hGP1 a₂ ha₂ b₂ hb₂ hab2
                exact Prod.ext (by linarith [(Prod.mk.inj h0).1]) (by linarith [(Prod.mk.inj h0).2])
              have hcol_12 : det2D (q b₁ - q a₁) (q a₂ - q a₁) ≠ 0 :=
                hGP2 a₁ ha₁ b₁ hb₁ a₂ ha₂ hab1 ha1a2 hb1a2
              have hΔ_nz : det2D (q b₁ - q a₁) (q b₂ - q a₂) ≠ 0 :=
                fun hpar => hcol_12 (par_inter_col hd2_nz hl1 hl2 hpar)
              have hpt_eq : pt = cramerPt (q a₁) (q b₁ - q a₁) (q a₂) (q b₂ - q a₂) :=
                cramerPt_unique hΔ_nz hl1 hl2
              let p_cr := cramerPt (q a₁) (q b₁ - q a₁) (q a₂) (q b₂ - q a₂)
              have hpcr_ne : p_cr - q a₃ ≠ (0, 0) := by
                intro h0
                have hpcr_eq : p_cr = q a₃ :=
                  Prod.ext (by linarith [(Prod.mk.inj h0).1]) (by linarith [(Prod.mk.inj h0).2])
                have hon1 : det2D (q b₁ - q a₁) (p_cr - q a₁) = 0 :=
                  cramerPt_on1 (q a₁) (q b₁ - q a₁) (q a₂) (q b₂ - q a₂)
                rw [hpcr_eq] at hon1
                exact hGP2 a₁ ha₁ b₁ hb₁ a₃ ha₃ hab1 ha1a3 hb1a3 hon1
              have hmem3 : dirLine (q a₃) (p_cr - q a₃) ∈ lines₃ := by
                simp only [lines₃, List.mem_flatMap, List.mem_range]
                refine ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, a₃, ha₃, ?_⟩
                rw [@if_pos _ (Classical.propDecidable _) ⟨hnd5, hΔ_nz⟩]
                exact List.mem_singleton.mpr rfl
              have hmem : dirLine (q a₃) (p_cr - q a₃) ∈ (lines₁ ++ lines₂) ++ lines₃ :=
                List.mem_append_right _ hmem3
              have hdet_qm : det2D (p_cr - q a₃) (qm - q a₃) = 0 := by
                change pt = p_cr at hpt_eq
                rw [hpt_eq] at hl3
                dsimp [det2D] at hl3 ⊢
                linarith
              exact hqm_avoid _ hmem (dirLine_nz hpcr_ne) ((dirLine_iff _ _ _).mpr hdet_qm)
            have gp4_at_last : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ},
                a₁ < m + 1 → b₁ < m + 1 → a₂ < m + 1 → b₂ < m + 1 → a₃ < m + 1 →
                b₃ = m →
                List.Nodup [a₁, b₁, a₂, b₂, a₃, b₃] →
                ¬ (OnLine a₁ b₁ ∧ OnLine a₂ b₂ ∧ OnLine a₃ b₃) := by
              intro a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hnd6
              subst hb₃
              obtain ⟨hna₁, hnb₁, hna₂, hnb₂, hna₃, hnd5⟩ := nodup6_init hnd6
              exact gp4_last (by omega) (by omega) (by omega) (by omega) (by omega) hnd5
            have gp4_pair3 : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ},
                a₁ < m + 1 → b₁ < m + 1 → a₂ < m + 1 → b₂ < m + 1 →
                a₃ < m + 1 → b₃ < m + 1 →
                (a₃ = m ∨ b₃ = m) →
                List.Nodup [a₁, b₁, a₂, b₂, a₃, b₃] →
                ¬ (OnLine a₁ b₁ ∧ OnLine a₂ b₂ ∧ OnLine a₃ b₃) := by
              intro a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hm3 hnd6 h3
              rcases hm3 with ha₃m | hb₃m
              · exact gp4_at_last ha₁ hb₁ ha₂ hb₂ hb₃ ha₃m (nodup6_swap3 hnd6)
                  ⟨h3.1, h3.2.1, onLine_symm h3.2.2⟩
              · exact gp4_at_last ha₁ hb₁ ha₂ hb₂ ha₃ hb₃m hnd6 h3
            change ¬ (OnLine u₁ v₁ ∧ OnLine u₂ v₂ ∧ OnLine u₃ v₃)
            intro h3
            by_cases hm3 : u₃ = m ∨ v₃ = m
            · exact gp4_pair3 hu₁ hv₁ hu₂ hv₂ hu₃ hv₃ hm3 hnd h3
            · by_cases hm1 : u₁ = m ∨ v₁ = m
              · exact gp4_pair3 hu₂ hv₂ hu₃ hv₃ hu₁ hv₁ hm1 (nodup6_rot hnd)
                  ⟨h3.2.1, h3.2.2, h3.1⟩
              · by_cases hm2 : u₂ = m ∨ v₂ = m
                · exact gp4_pair3 hu₃ hv₃ hu₁ hv₁ hu₂ hv₂ hm2 (nodup6_rot (nodup6_rot hnd))
                    ⟨h3.2.2, h3.1, h3.2.1⟩
                · push_neg at hm1 hm2 hm3
                  have hu₁' : u₁ < m := by omega
                  have hv₁' : v₁ < m := by omega
                  have hu₂' : u₂ < m := by omega
                  have hv₂' : v₂ < m := by omega
                  have hu₃' : u₃ < m := by omega
                  have hv₃' : v₃ < m := by omega
                  dsimp [OnLine] at h3
                  rw [hq'_lt u₁ hu₁', hq'_lt v₁ hv₁', hq'_lt u₂ hu₂', hq'_lt v₂ hv₂',
                      hq'_lt u₃ hu₃', hq'_lt v₃ hv₃'] at h3
                  exact hGP4 u₁ hu₁' v₁ hv₁' u₂ hu₂' v₂ hv₂' u₃ hu₃' v₃ hv₃' hnd pt h3
    obtain ⟨q_nat, hDist, hGP1, hGP2, hGP4⟩ := h_ind N
    refine ⟨fun u => q_nat u.val, ?_, ?_, ?_, ?_⟩
    · intro u
      have hd := hDist u.val u.isLt
      simpa [p₀_ext, u.isLt] using hd
    · intro u v huv
      exact hGP1 u.val u.isLt v.val v.isLt (fun hv => huv (Fin.ext hv))
    · intro u v w huv huw hvw
      exact hGP2 u.val u.isLt v.val v.isLt w.val w.isLt
        (fun h => huv (Fin.ext h)) (fun h => huw (Fin.ext h)) (fun h => hvw (Fin.ext h))
    · intro u₁ v₁ u₂ v₂ u₃ v₃ hnd pt
      have hnd_val : List.Nodup [u₁.val, v₁.val, u₂.val, v₂.val, u₃.val, v₃.val] := by
        simpa using hnd.map (Fin.val_injective)
      exact hGP4 u₁.val u₁.isLt v₁.val v₁.isLt u₂.val u₂.isLt v₂.val v₂.isLt
        u₃.val u₃.isLt v₃.val v₃.isLt hnd_val pt

  
  have reg_of_gp2d : ∀ (polys : List (List R3)) (N : ℕ)
      (idx : (Σ c : Fin polys.length, Fin (polys[c.val]'c.isLt).length) → Fin N)
      (q : Fin N → ℝ × ℝ),
      IsEmbeddedPolygonalLink polys →
      Function.Injective idx →
      (∀ (c : Fin polys.length) (k : Fin (polys[c.val]'c.isLt).length),
        projXY ((polys[c.val]'c.isLt)[k.val]'k.isLt) = q (idx ⟨c, k⟩)) →
      (∀ u v : Fin N, u ≠ v → q u ≠ q v) →
      (∀ u v w : Fin N, u ≠ v → u ≠ w → v ≠ w → det2D (q v - q u) (q w - q u) ≠ 0) →
      (∀ u₁ v₁ u₂ v₂ u₃ v₃ : Fin N, List.Nodup [u₁, v₁, u₂, v₂, u₃, v₃] →
        ∀ pt : ℝ × ℝ,
          ¬ (det2D (q v₁ - q u₁) (pt - q u₁) = 0 ∧
             det2D (q v₂ - q u₂) (pt - q u₂) = 0 ∧
             det2D (q v₃ - q u₃) (pt - q u₃) = 0)) →
      IsRegularPolygonalLink polys := by
    intro polys N idx q hEmb hIdxInj hProj hGP1 hGP2 hGP4
    have idx_eq_imp : ∀ {c₁ c₂ : Fin polys.length}
        {k₁ : Fin (polys[c₁.val]'c₁.isLt).length}
        {k₂ : Fin (polys[c₂.val]'c₂.isLt).length},
        idx ⟨c₁, k₁⟩ = idx ⟨c₂, k₂⟩ → c₁ = c₂ ∧ k₁.val = k₂.val := by
      intro c₁ c₂ k₁ k₂ heq
      have hpair := congrArg (fun w : (Σ c : Fin polys.length, Fin (polys[c.val]'c.isLt).length) =>
        (w.1.val, w.2.val)) (hIdxInj heq)
      exact ⟨Fin.ext (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
    have idx_ne_of_ne : ∀ {c₁ c₂ : Fin polys.length}
        {k₁ : Fin (polys[c₁.val]'c₁.isLt).length}
        {k₂ : Fin (polys[c₂.val]'c₂.isLt).length},
        (c₁.val, k₁.val) ≠ (c₂.val, k₂.val) → idx ⟨c₁, k₁⟩ ≠ idx ⟨c₂, k₂⟩ := by
      intro c₁ c₂ k₁ k₂ hne heq
      obtain ⟨hc, hk⟩ := idx_eq_imp heq
      exact hne (Prod.ext (congrArg Fin.val hc) hk)
    have mod_succ_ne : ∀ {n : ℕ}, 3 ≤ n → ∀ k < n, (k + 1) % n ≠ k := by
      intro n hn k hk
      by_cases hk1 : k + 1 < n
      · rw [Nat.mod_eq_of_lt hk1]; omega
      · have hkeq : k + 1 = n := by omega
        rw [hkeq, Nat.mod_self]; omega
    have mod_add2_ne : ∀ {n : ℕ}, 3 ≤ n → ∀ k < n, (k + 2) % n ≠ k := by
      intro n hn k hk
      by_cases hk2 : k + 2 < n
      · rw [Nat.mod_eq_of_lt hk2]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : n ≤ k + 2),
            Nat.mod_eq_of_lt (by omega : k + 2 - n < n)]
        omega
    have mod_succ_inj : ∀ {n : ℕ}, 3 ≤ n → ∀ k₁ < n, ∀ k₂ < n,
        (k₁ + 1) % n = (k₂ + 1) % n → k₁ = k₂ := by
      intro n hn k₁ hk₁ k₂ hk₂ heq
      by_cases h1 : k₁ + 1 < n <;> by_cases h2 : k₂ + 1 < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
      · have hk₂_eq : k₂ + 1 = n := by omega
        rw [Nat.mod_eq_of_lt h1, hk₂_eq, Nat.mod_self] at heq; omega
      · have hk₁_eq : k₁ + 1 = n := by omega
        rw [hk₁_eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
      · omega
    have poly_three_le : ∀ c : Fin polys.length, 3 ≤ (polys[c.val]'c.isLt).length :=
      fun c => (hEmb.2.1 _ (List.getElem_mem c.isLt)).1
    have projXY_lin : ∀ (a b : ℝ) (u v : R3),
        projXY (a • u + b • v) = a • projXY u + b • projXY v := by
      intro a b u v; ext <;> simp [projXY]
    have plCurve_proj_Ico : ∀ (c : Fin polys.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((polys[c.val]'c.isLt).length : ℝ) →
        ∃ (k : Fin (polys[c.val]'c.isLt).length) (α : ℝ),
          0 ≤ α ∧ α < 1 ∧ s = (k.val : ℝ) + α ∧
          projXY (plCurve (polys[c.val]'c.isLt) s) =
            (1 - α) • q (idx ⟨c, k⟩) +
              α • q (idx ⟨c, ⟨(k.val + 1) % (polys[c.val]'c.isLt).length,
                Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩⟩) := by
      intro c s hs
      set P := polys[c.val]'c.isLt
      have h3 : 3 ≤ P.length := poly_three_le c
      have hne : P.length ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast (by omega : 0 < P.length)
      have hfl_div : Int.floor (s / (P.length : ℝ)) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨div_nonneg hs.1 hn_pos.le, (div_lt_one hn_pos).mpr hs.2⟩
      have hz0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
      have hzn : Int.floor s < (P.length : ℤ) := Int.floor_lt.mpr hs.2
      set kv : ℕ := (Int.floor s).toNat
      have hkv_z : (kv : ℤ) = Int.floor s := Int.toNat_of_nonneg hz0
      have hkv_lt : kv < P.length := by omega
      have hkv_le : (kv : ℝ) ≤ s := by
        have := Int.floor_le s; exact_mod_cast (hkv_z.symm ▸ this)
      have hs_lt : s < (kv : ℝ) + 1 := by
        have := Int.lt_floor_add_one s; exact_mod_cast (hkv_z.symm ▸ this)
      let k : Fin P.length := ⟨kv, hkv_lt⟩
      let α : ℝ := s - (kv : ℝ)
      refine ⟨k, α, by dsimp [α]; linarith, by dsimp [α]; linarith, by dsimp [k, α]; ring, ?_⟩
      have hcurv : plCurve P s =
          (1 - α) • (P[kv]'hkv_lt) +
            α • (P[(kv + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne))) := by
        unfold plCurve
        rw [dif_neg hne]
        dsimp only
        have hs_sub : s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ) = s := by
          rw [hfl_div]; simp
        simp only [hs_sub]
        have hmod : kv % P.length = kv := Nat.mod_eq_of_lt hkv_lt
        have hv0 : P[kv % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) = P[kv]'hkv_lt := by
          congr 1
        rw [hv0]
      rw [hcurv, projXY_lin, hProj c k,
          hProj c ⟨(k.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩]
    have plCurve_proj_Ioo : ∀ (c : Fin polys.length)
        (k : Fin (polys[c.val]'c.isLt).length) {s : ℝ},
        s ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) →
        projXY (plCurve (polys[c.val]'c.isLt) s) =
          (1 - (s - (k.val : ℝ))) • q (idx ⟨c, k⟩) +
            (s - (k.val : ℝ)) • q (idx ⟨c, ⟨(k.val + 1) % (polys[c.val]'c.isLt).length,
              Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩⟩) := by
      intro c k s hs
      have hk_le : (k.val : ℝ) + 1 ≤ ((polys[c.val]'c.isLt).length : ℝ) := by
        exact_mod_cast k.isLt
      have hs_Ico : s ∈ Set.Ico (0 : ℝ) ((polys[c.val]'c.isLt).length : ℝ) :=
        ⟨le_trans (Nat.cast_nonneg _) hs.1.le, lt_of_lt_of_le hs.2 hk_le⟩
      obtain ⟨k', α, hα0, hα1, hs_eq, hproj⟩ := plCurve_proj_Ico c hs_Ico
      have hk_eq_val : k'.val = k.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (k'.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hlt
          linarith [hs.1]
        · have h1 : (k.val : ℝ) + 1 ≤ (k'.val : ℝ) := by exact_mod_cast hgt
          linarith [hs.2]
      have hk_eq : k' = k := Fin.ext hk_eq_val
      subst hk_eq
      have hα_eq : α = s - (k'.val : ℝ) := by linarith
      subst hα_eq
      exact hproj
    have vert_avoid : ∀ i : Fin polys.length, ∀ k : Fin (polys[i.val]'i.isLt).length,
        ∀ j : Fin polys.length, ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
          projXY ((polys[i.val]'i.isLt)[k.val]'k.isLt) =
            projXY (plCurve (polys[j.val]'j.isLt) s) →
          i = j ∧ s = (k.val : ℝ) := by
      intro i k j s hs hxy
      obtain ⟨k', α, hα0, hα1, hs_eq, hcurv⟩ := plCurve_proj_Ico j hs
      rw [hProj i k, hcurv] at hxy
      let u := idx ⟨i, k⟩
      let k'_next : Fin (polys[j.val]'j.isLt).length :=
        ⟨(k'.val + 1) % (polys[j.val]'j.isLt).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt)⟩
      let v := idx ⟨j, k'⟩
      let w := idx ⟨j, k'_next⟩
      change q u = (1 - α) • q v + α • q w at hxy
      have hvw : v ≠ w := by
        apply idx_ne_of_ne
        intro heq
        exact mod_succ_ne (poly_three_le j) k'.val k'.isLt (Prod.mk.inj heq).2.symm
      have hq_vw : q v ≠ q w := hGP1 v w hvw
      by_cases hαz : α = 0
      · subst hαz
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hxy
        have huv : u = v := by
          by_contra hne
          exact hGP1 u v hne hxy
        obtain ⟨hij, hkk⟩ := idx_eq_imp huv
        exact ⟨hij, by rw [hs_eq, add_zero, hkk]⟩
      · exfalso
        have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
        have h1α_pos : 0 < 1 - α := by linarith
        have hx := congrArg Prod.fst hxy
        have hy := congrArg Prod.snd hxy
        dsimp at hx hy
        have huv : v ≠ u := by
          intro heq
          rw [← heq] at hx hy
          apply hq_vw
          have hdx : α * ((q w).1 - (q v).1) = 0 := by linarith
          have hdy : α * ((q w).2 - (q v).2) = 0 := by linarith
          have hx' := (mul_eq_zero.mp hdx).resolve_left (ne_of_gt hα_pos)
          have hy' := (mul_eq_zero.mp hdy).resolve_left (ne_of_gt hα_pos)
          exact Prod.ext (by linarith) (by linarith)
        have hwu : w ≠ u := by
          intro heq
          rw [← heq] at hx hy
          apply hq_vw
          have hdx : (1 - α) * ((q w).1 - (q v).1) = 0 := by linarith
          have hdy : (1 - α) * ((q w).2 - (q v).2) = 0 := by linarith
          have hx' := (mul_eq_zero.mp hdx).resolve_left (ne_of_gt h1α_pos)
          have hy' := (mul_eq_zero.mp hdy).resolve_left (ne_of_gt h1α_pos)
          exact Prod.ext (by linarith) (by linarith)
        have hdet0 : det2D (q w - q v) (q u - q v) = 0 := by
          dsimp [det2D]
          rw [hx, hy]
          ring
        exact hGP2 v w u hvw huv hwu hdet0
    have no_cross_share : ∀ {a₁ b₁ a₂ b₂ : Fin N} {β₁ β₂ : ℝ},
        0 < β₁ → a₁ ≠ b₁ → a₂ ≠ b₂ → ¬ (a₁ = b₂ ∧ b₁ = a₂) →
        (1 - β₁) • q a₁ + β₁ • q b₁ = (1 - β₂) • q a₂ + β₂ • q b₂ →
        a₁ ≠ b₂ := by
      intro a₁ b₁ a₂ b₂ β₁ β₂ hβ₁ hab₁ hab₂ hnot_both heq ha₁b₂
      have hb₁a₂ : b₁ ≠ a₂ := fun h => hnot_both ⟨ha₁b₂, h⟩
      have ha₁a₂ : a₁ ≠ a₂ := by rw [ha₁b₂]; exact hab₂.symm
      rw [← ha₁b₂] at heq
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      dsimp at hx hy
      have hdx : β₁ * ((q b₁).1 - (q a₁).1) = (1 - β₂) * ((q a₂).1 - (q a₁).1) := by linarith
      have hdy : β₁ * ((q b₁).2 - (q a₁).2) = (1 - β₂) * ((q a₂).2 - (q a₁).2) := by linarith
      have hmul0 : β₁ * det2D (q b₁ - q a₁) (q a₂ - q a₁) = 0 := by
        calc β₁ * det2D (q b₁ - q a₁) (q a₂ - q a₁)
            = (β₁ * ((q b₁).1 - (q a₁).1)) * ((q a₂).2 - (q a₁).2) -
              (β₁ * ((q b₁).2 - (q a₁).2)) * ((q a₂).1 - (q a₁).1) := by dsimp [det2D]; ring
          _ = ((1 - β₂) * ((q a₂).1 - (q a₁).1)) * ((q a₂).2 - (q a₁).2) -
              ((1 - β₂) * ((q a₂).2 - (q a₁).2)) * ((q a₂).1 - (q a₁).1) := by rw [hdx, hdy]
          _ = 0 := by ring
      have hdet0 := (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hβ₁)
      exact hGP2 a₁ b₁ a₂ hab₁ ha₁a₂ hb₁a₂ hdet0
    have interior_nodup4 : ∀ (i₁ i₂ : Fin polys.length)
        (k₁ : Fin (polys[i₁.val]'i₁.isLt).length)
        (k₂ : Fin (polys[i₂.val]'i₂.isLt).length)
        {s₁ s₂ : ℝ},
        s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1) →
        s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1) →
        (i₁.val, s₁) ≠ (i₂.val, s₂) →
        projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
          projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
        let k₁n : Fin (polys[i₁.val]'i₁.isLt).length :=
          ⟨(k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)⟩
        let k₂n : Fin (polys[i₂.val]'i₂.isLt).length :=
          ⟨(k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)⟩
        List.Nodup [idx ⟨i₁, k₁⟩, idx ⟨i₁, k₁n⟩, idx ⟨i₂, k₂⟩, idx ⟨i₂, k₂n⟩] := by
      intro i₁ i₂ k₁ k₂ s₁ s₂ hs₁ hs₂ hne hxy
      dsimp only
      let k₁n : Fin (polys[i₁.val]'i₁.isLt).length :=
        ⟨(k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)⟩
      let k₂n : Fin (polys[i₂.val]'i₂.isLt).length :=
        ⟨(k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)⟩
      let u₁ := idx ⟨i₁, k₁⟩
      let v₁ := idx ⟨i₁, k₁n⟩
      let u₂ := idx ⟨i₂, k₂⟩
      let v₂ := idx ⟨i₂, k₂n⟩
      let α₁ := s₁ - (k₁.val : ℝ)
      let α₂ := s₂ - (k₂.val : ℝ)
      have hα₁_pos : 0 < α₁ := by dsimp [α₁]; linarith [hs₁.1]
      have hα₂_pos : 0 < α₂ := by dsimp [α₂]; linarith [hs₂.1]
      have heq_q : (1 - α₁) • q u₁ + α₁ • q v₁ = (1 - α₂) • q u₂ + α₂ • q v₂ := by
        have h1 := plCurve_proj_Ioo i₁ k₁ hs₁
        have h2 := plCurve_proj_Ioo i₂ k₂ hs₂
        rw [h1, h2] at hxy
        exact hxy
      have hu₁v₁ : u₁ ≠ v₁ := by
        apply idx_ne_of_ne
        intro h; exact mod_succ_ne (poly_three_le i₁) k₁.val k₁.isLt (Prod.mk.inj h).2.symm
      have hu₂v₂ : u₂ ≠ v₂ := by
        apply idx_ne_of_ne
        intro h; exact mod_succ_ne (poly_three_le i₂) k₂.val k₂.isLt (Prod.mk.inj h).2.symm
      have hedge_ne : (i₁.val, k₁.val) ≠ (i₂.val, k₂.val) := by
        intro hedge
        have hi_eq : i₁ = i₂ := Fin.ext (Prod.mk.inj hedge).1
        subst hi_eq
        have hk_eq : k₁ = k₂ := Fin.ext (Prod.mk.inj hedge).2
        subst hk_eq
        have hu_eq : u₁ = u₂ := rfl
        have hv_eq : v₁ = v₂ := rfl
        rw [← hu_eq, ← hv_eq] at heq_q
        have hx := congrArg Prod.fst heq_q
        have hy := congrArg Prod.snd heq_q
        dsimp at hx hy
        have hα_eq : α₁ = α₂ := by
          by_contra hα_ne
          have hsub_ne : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hα_ne
          have hdx : (α₁ - α₂) * ((q v₁).1 - (q u₁).1) = 0 := by linarith
          have hdy : (α₁ - α₂) * ((q v₁).2 - (q u₁).2) = 0 := by linarith
          have hx0 := (mul_eq_zero.mp hdx).resolve_left hsub_ne
          have hy0 := (mul_eq_zero.mp hdy).resolve_left hsub_ne
          exact hGP1 u₁ v₁ hu₁v₁ (Prod.ext (by linarith) (by linarith))
        have hs_eq : s₁ = s₂ := by dsimp [α₁, α₂] at hα_eq; linarith
        exact hne (Prod.ext rfl hs_eq)
      have hu₁u₂ : u₁ ≠ u₂ := idx_ne_of_ne hedge_ne
      have hv₁v₂ : v₁ ≠ v₂ := by
        intro hv
        obtain ⟨hi_eq, hk_mod⟩ := idx_eq_imp hv
        subst hi_eq
        have hk_eq := mod_succ_inj (poly_three_le i₁) k₁.val k₁.isLt k₂.val k₂.isLt hk_mod
        exact hedge_ne (Prod.ext rfl hk_eq)
      have hnot_both : ¬ (u₁ = v₂ ∧ v₁ = u₂) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hi_eq, hk1_eq⟩ := idx_eq_imp h1
        subst hi_eq
        obtain ⟨_, hk2_eq⟩ := idx_eq_imp h2
        dsimp [k₂n] at hk1_eq
        dsimp [k₁n] at hk2_eq
        rw [hk1_eq, Nat.mod_add_mod] at hk2_eq
        exact mod_add2_ne (poly_three_le i₁) k₂.val k₂.isLt hk2_eq
      have hu₁v₂ : u₁ ≠ v₂ :=
        no_cross_share hα₁_pos hu₁v₁ hu₂v₂ hnot_both heq_q
      have hv₁u₂ : v₁ ≠ u₂ := by
        have hnot_both' : ¬ (u₂ = v₁ ∧ v₂ = u₁) := fun ⟨h1, h2⟩ => hnot_both ⟨h2.symm, h1.symm⟩
        exact (no_cross_share hα₂_pos hu₂v₂ hu₁v₁ hnot_both' heq_q.symm).symm
      change List.Nodup [u₁, v₁, u₂, v₂]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
      exact ⟨⟨hu₁v₁, hu₁u₂, hu₁v₂⟩, ⟨hv₁u₂, hv₁v₂⟩, hu₂v₂⟩
    refine ⟨hEmb, ?_, vert_avoid, ?_⟩
    · intro P hP k
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
      let c : Fin polys.length := ⟨m, hm⟩
      let kn : Fin (polys[c.val]'c.isLt).length :=
        ⟨(k.val + 1) % (polys[c.val]'c.isLt).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      rw [hProj c kn, hProj c k]
      apply hGP1
      apply idx_ne_of_ne
      intro heq
      exact mod_succ_ne (poly_three_le c) k.val k.isLt (Prod.mk.inj heq).2
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
      let k₁n : Fin (polys[i₁.val]'i₁.isLt).length :=
        ⟨(k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)⟩
      let k₂n : Fin (polys[i₂.val]'i₂.isLt).length :=
        ⟨(k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)⟩
      let u₁ := idx ⟨i₁, k₁⟩
      let v₁ := idx ⟨i₁, k₁n⟩
      let u₂ := idx ⟨i₂, k₂⟩
      let v₂ := idx ⟨i₂, k₂n⟩
      let α₁ := s₁ - (k₁.val : ℝ)
      let α₂ := s₂ - (k₂.val : ℝ)
      have hα₂_pos : 0 < α₂ := by dsimp [α₂]; linarith [hs₂.1]
      have hnd12 : List.Nodup [u₁, v₁, u₂, v₂] :=
        interior_nodup4 i₁ i₂ k₁ k₂ hs₁ hs₂ hne hxy
      have hnd12_exp := hnd12
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd12_exp
      rcases hnd12_exp with ⟨⟨hu₁v₁, hu₁u₂, hu₁v₂⟩, ⟨hv₁u₂, hv₁v₂⟩, hu₂v₂⟩
      have hproj1 := plCurve_proj_Ioo i₁ k₁ hs₁
      have hproj2 := plCurve_proj_Ioo i₂ k₂ hs₂
      have heq_q : (1 - α₁) • q u₁ + α₁ • q v₁ = (1 - α₂) • q u₂ + α₂ • q v₂ := by
        rw [← hproj1, ← hproj2]; exact hxy
      refine ⟨?_, ?_⟩
      · change (projXY ((polys[i₁.val]'i₁.isLt)[k₁n.val]'k₁n.isLt) -
                  projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt)).1 *
               (projXY ((polys[i₂.val]'i₂.isLt)[k₂n.val]'k₂n.isLt) -
                  projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt)).2 -
               (projXY ((polys[i₁.val]'i₁.isLt)[k₁n.val]'k₁n.isLt) -
                  projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt)).2 *
               (projXY ((polys[i₂.val]'i₂.isLt)[k₂n.val]'k₂n.isLt) -
                  projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt)).1 ≠ 0
        rw [hProj i₁ k₁n, hProj i₁ k₁, hProj i₂ k₂n, hProj i₂ k₂]
        intro hdet_d
        have hx := congrArg Prod.fst heq_q
        have hy := congrArg Prod.snd heq_q
        dsimp at hx hy hdet_d
        have hdux : (q u₂).1 - (q u₁).1 =
            α₁ * ((q v₁).1 - (q u₁).1) - α₂ * ((q v₂).1 - (q u₂).1) := by linarith
        have hduy : (q u₂).2 - (q u₁).2 =
            α₁ * ((q v₁).2 - (q u₁).2) - α₂ * ((q v₂).2 - (q u₂).2) := by linarith
        have hcol : det2D (q v₁ - q u₁) (q u₂ - q u₁) = 0 := by
          dsimp [det2D]
          rw [hdux, hduy]
          linear_combination -α₂ * hdet_d
        exact hGP2 u₁ v₁ u₂ hu₁v₁ hu₁u₂ hv₁u₂ hcol
      · intro i₃ s₃ hs₃ hxy₃
        by_contra hnot
        push_neg at hnot
        rcases hnot with ⟨hne₃₁, hne₃₂⟩
        have hne₁₃ : (i₁.val, s₁) ≠ (i₃.val, s₃) := by
          intro h
          exact hne₃₁ (Fin.ext (Prod.mk.inj h).1).symm (Prod.mk.inj h).2.symm
        have hne₂₃ : (i₂.val, s₂) ≠ (i₃.val, s₃) := by
          intro h
          exact hne₃₂ (Fin.ext (Prod.mk.inj h).1).symm (Prod.mk.inj h).2.symm
        obtain ⟨k₃, α₃, hα₃0, hα₃1, hs₃_eq, hproj3_ico⟩ := plCurve_proj_Ico i₃ hs₃
        have hα₃_nz : α₃ ≠ 0 := by
          intro hα₃z
          subst hα₃z
          rw [add_zero] at hs₃_eq
          have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) ((polys[i₁.val]'i₁.isLt).length : ℝ) :=
            ⟨le_trans (Nat.cast_nonneg _) hs₁.1.le,
             lt_of_lt_of_le hs₁.2 (by exact_mod_cast k₁.isLt)⟩
          have hv_eq : projXY ((polys[i₃.val]'i₃.isLt)[k₃.val]'k₃.isLt) =
              projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) := by
            rw [hProj i₃ k₃, ← hxy₃, hproj3_ico]
            simp
          obtain ⟨_, hs₁_int⟩ := vert_avoid i₃ k₃ i₁ s₁ hs₁_Ico hv_eq
          rw [hs₁_int] at hs₁
          have hlo : k₁.val < k₃.val := by exact_mod_cast hs₁.1
          have hhi : k₃.val < k₁.val + 1 := by exact_mod_cast hs₁.2
          omega
        have hα₃_pos : 0 < α₃ := lt_of_le_of_ne hα₃0 (Ne.symm hα₃_nz)
        have hs₃_Ioo : s₃ ∈ Set.Ioo (k₃.val : ℝ) ((k₃.val : ℝ) + 1) :=
          ⟨by linarith, by linarith⟩
        let k₃n : Fin (polys[i₃.val]'i₃.isLt).length :=
          ⟨(k₃.val + 1) % (polys[i₃.val]'i₃.isLt).length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt k₃.isLt)⟩
        let u₃ := idx ⟨i₃, k₃⟩
        let v₃ := idx ⟨i₃, k₃n⟩
        have hnd13 : List.Nodup [u₁, v₁, u₃, v₃] :=
          interior_nodup4 i₁ i₃ k₁ k₃ hs₁ hs₃_Ioo hne₁₃ hxy₃.symm
        have hnd23 : List.Nodup [u₂, v₂, u₃, v₃] :=
          interior_nodup4 i₂ i₃ k₂ k₃ hs₂ hs₃_Ioo hne₂₃ (hxy.symm.trans hxy₃.symm)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd13 hnd23
        rcases hnd13 with ⟨⟨_, hu₁u₃, hu₁v₃⟩, ⟨hv₁u₃, hv₁v₃⟩, hu₃v₃⟩
        rcases hnd23 with ⟨⟨_, hu₂u₃, hu₂v₃⟩, ⟨hv₂u₃, hv₂v₃⟩, _⟩
        have hnd6 : List.Nodup [u₁, v₁, u₂, v₂, u₃, v₃] := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
          exact ⟨⟨hu₁v₁, hu₁u₂, hu₁v₂, hu₁u₃, hu₁v₃⟩,
                 ⟨hv₁u₂, hv₁v₂, hv₁u₃, hv₁v₃⟩,
                 ⟨hu₂v₂, hu₂u₃, hu₂v₃⟩,
                 ⟨hv₂u₃, hv₂v₃⟩,
                 hu₃v₃⟩
        let pt := projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁)
        have hon1 : det2D (q v₁ - q u₁) (pt - q u₁) = 0 := by
          have hp : pt = (1 - α₁) • q u₁ + α₁ • q v₁ := hproj1
          rw [hp]; dsimp [det2D]; ring
        have hon2 : det2D (q v₂ - q u₂) (pt - q u₂) = 0 := by
          have hp : pt = (1 - α₂) • q u₂ + α₂ • q v₂ := hxy.trans hproj2
          rw [hp]; dsimp [det2D]; ring
        have hon3 : det2D (q v₃ - q u₃) (pt - q u₃) = 0 := by
          have hp : pt = (1 - α₃) • q u₃ + α₃ • q v₃ := hxy₃.symm.trans hproj3_ico
          rw [hp]; dsimp [det2D]; ring
        exact hGP4 u₁ v₁ u₂ v₂ u₃ v₃ hnd6 pt ⟨hon1, hon2, hon3⟩

  
  let VIdx := Σ c : Fin F.length, Fin (F[c.val]'c.isLt).length
  let N := Fintype.card VIdx
  let e : VIdx ≃ Fin N := Fintype.equivFin VIdx
  let p₀ : Fin N → ℝ × ℝ := fun u =>
    let w := e.symm u
    projXY ((F[w.1.val]'w.1.isLt)[w.2.val]'w.2.isLt)
  obtain ⟨q, hDist, hGP1, hGP2, hGP4⟩ := exists_gp2d N p₀ (r / 2) (by linarith)
  let F' : List (List R3) :=
    List.ofFn (fun c : Fin F.length =>
      List.ofFn (fun k : Fin (F[c.val]'c.isLt).length =>
        let xy := q (e ⟨c, k⟩)
        BraidClosure.mkR3 xy.1 xy.2 (((F[c.val]'c.isLt)[k.val]'k.isLt) 2)))
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]
  have getD_zero_eq : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P.getD k 0 = P[k]'hk := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]
  have hF'_len : F'.length = F.length := List.length_ofFn
  have hF'_comp_len : ∀ c : Fin F.length,
      (F'[c.val]'(hF'_len.symm ▸ c.isLt)).length = (F[c.val]'c.isLt).length := by
    intro c
    simp [F']
  have hInBallF' : InLinkBall F r F' := by
    refine ⟨⟨hF'_len, ?_⟩, ?_⟩
    · intro c
      by_cases hc : c < F.length
      · have hc' : c < F'.length := hF'_len.symm ▸ hc
        rw [getD_nil_eq F' c hc', getD_nil_eq F c hc]
        exact hF'_comp_len ⟨c, hc⟩
      · have hcF : F.length ≤ c := Nat.le_of_not_lt hc
        have hcF' : F'.length ≤ c := hF'_len ▸ hcF
        simp [List.getD, List.getElem?_eq_none hcF, List.getElem?_eq_none hcF']
    · intro c hc k hk
      have hc' : c < F'.length := hF'_len.symm ▸ hc
      rw [getD_nil_eq F c hc] at hk
      have hk' : k < (F'[c]'hc').length := by
        rw [hF'_comp_len ⟨c, hc⟩]; exact hk
      rw [getD_nil_eq F' c hc', getD_nil_eq F c hc,
          getD_zero_eq (F'[c]'hc') k hk', getD_zero_eq (F[c]'hc) k hk]
      let w : VIdx := ⟨⟨c, hc⟩, ⟨k, hk⟩⟩
      let u : Fin N := e w
      let v : R3 := (F[c]'hc)[k]'hk
      have hF'_elem : (F'[c]'hc')[k]'hk' =
          BraidClosure.mkR3 (q u).1 (q u).2 (v 2) := by
        simp [F', u, w, v]
      rw [hF'_elem]
      have hp₀_u : p₀ u = (v 0, v 1) := by
        dsimp [p₀, u]
        rw [e.symm_apply_apply]
        rfl
      obtain ⟨hdx_lt, hdy_lt⟩ := hDist u
      rw [hp₀_u] at hdx_lt hdy_lt
      dsimp only at hdx_lt hdy_lt
      have hsq : ‖BraidClosure.mkR3 (q u).1 (q u).2 (v 2) - v‖ ^ 2 < r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have h0 : ‖(BraidClosure.mkR3 (q u).1 (q u).2 (v 2) - v).ofLp 0‖ ^ 2 =
            ((q u).1 - v 0) ^ 2 := by
          simp [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
        have h1 : ‖(BraidClosure.mkR3 (q u).1 (q u).2 (v 2) - v).ofLp 1‖ ^ 2 =
            ((q u).2 - v 1) ^ 2 := by
          simp [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
        have h2 : ‖(BraidClosure.mkR3 (q u).1 (q u).2 (v 2) - v).ofLp 2‖ ^ 2 = 0 := by
          change ‖(if (2 : ℕ) = 0 then (q u).1 else if (2 : ℕ) = 1 then (q u).2 else v 2) -
            v 2‖ ^ 2 = 0
          simp
        rw [h0, h1, h2]
        rw [abs_lt] at hdx_lt hdy_lt
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq
  have hEmbF' : IsEmbeddedPolygonalLink F' := hBall F' hInBallF'
  let idx' : (Σ c' : Fin F'.length, Fin (F'[c'.val]'c'.isLt).length) → Fin N :=
    fun w' =>
      let c : Fin F.length := ⟨w'.1.val, hF'_len ▸ w'.1.isLt⟩
      have hk_len : (F'[w'.1.val]'w'.1.isLt).length = (F[c.val]'c.isLt).length :=
        hF'_comp_len c
      let k : Fin (F[c.val]'c.isLt).length := ⟨w'.2.val, hk_len ▸ w'.2.isLt⟩
      e ⟨c, k⟩
  have hIdx'Inj : Function.Injective idx' := by
    intro w₁ w₂ heq
    have h_pre := e.injective heq
    have hpair := congrArg (fun x : VIdx => (x.1.val, x.2.val)) h_pre
    rcases w₁ with ⟨c₁, k₁⟩
    rcases w₂ with ⟨c₂, k₂⟩
    dsimp at hpair
    have hc : c₁ = c₂ := Fin.ext (Prod.mk.inj hpair).1
    subst hc
    have hk : k₁ = k₂ := Fin.ext (Prod.mk.inj hpair).2
    subst hk
    rfl
  have hProjF' : ∀ (c' : Fin F'.length) (k' : Fin (F'[c'.val]'c'.isLt).length),
      projXY ((F'[c'.val]'c'.isLt)[k'.val]'k'.isLt) = q (idx' ⟨c', k'⟩) := by
    intro c' k'
    have hval : (F'[c'.val]'c'.isLt)[k'.val]'k'.isLt =
        BraidClosure.mkR3 (q (idx' ⟨c', k'⟩)).1 (q (idx' ⟨c', k'⟩)).2
          (((F[c'.val]'(hF'_len ▸ c'.isLt))[k'.val]'(by
            have hcl := hF'_comp_len ⟨c'.val, hF'_len ▸ c'.isLt⟩
            dsimp at hcl
            omega)) 2) := by
      simp [F', idx']
    rw [hval]
    ext <;> simp [projXY, BraidClosure.mkR3]
  have hRegF' : IsRegularPolygonalLink F' :=
    reg_of_gp2d F' N idx' q hEmbF' hIdx'Inj hProjF' hGP1 hGP2 hGP4
  exact ⟨F', hInBallF', hRegF'⟩


theorem exists_regular_tri_apex_in_ball : ∀ (F₁' : List (List R3)) (i' : Fin F₁'.length)
      (L₁' L₂' : List R3) (A' B₀ C' : R3) (δ : ℝ),
      0 < δ →
      IsRegularPolygonalLink F₁' →
      F₁'[i'.val]'i'.isLt = L₁' ++ [A', C'] ++ L₂' →
      (∀ B_star : R3, ‖B_star - B₀‖ < δ →
        IsEmbeddedPolygonalLink (F₁'.set i'.val (L₁' ++ [A', B_star, C'] ++ L₂'))) →
      ∃ B_star : R3,
        ‖B_star - B₀‖ < δ ∧
        det2XY A' B_star C' ≠ 0 ∧
        IsRegularPolygonalLink (F₁'.set i'.val (L₁' ++ [A', B_star, C'] ++ L₂')) :=
by
  intro F₁' i' L₁' L₂' A' B₀ C' δ hδ hReg₁' hP₁'_eq hEmb₂
  rcases hReg₁' with ⟨hEmb₁, hNonVert₁, hVertAvoid₁, hTrans₁⟩
  have h1_F₁' : ∀ P ∈ F₁', 1 ≤ P.length := by
    intro P hP
    have h3 : 3 ≤ P.length := (hEmb₁.2.1 P hP).1
    omega

  
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have vert_fin_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length)
      (k : Fin (L[c]'hc).length),
      (L[c]'hc)[k.val]'k.isLt = (L.getD c []).getD k.val 0 := by
    intro L c hc ⟨kv, hkv⟩
    simp only [getD_nil_eq L c hc, getElem_eq_getD_zero]

  have edge_dir_fin : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length)
      (k : Fin (L[c]'hc).length),
      projXY ((L[c]'hc)[(k.val + 1) % (L[c]'hc).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
        projXY ((L[c]'hc)[k.val]'k.isLt) =
      projXY ((L.getD c []).getD ((k.val + 1) % (L.getD c []).length) 0) -
        projXY ((L.getD c []).getD k.val 0) := by
    intro L c hc ⟨kv, hkv⟩
    simp only [getD_nil_eq L c hc, getElem_eq_getD_zero]

  have projXY_affine : ∀ (u v : R3) (α : ℝ),
      projXY ((1 - α) • u + α • v) = (1 - α) • projXY u + α • projXY v := by
    intro u v α
    unfold projXY
    apply Prod.ext <;> simp [PiLp.add_apply, PiLp.smul_apply]

  have nat_add_frac_inj : ∀ {k₁ k₂ : ℕ} {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      (k₁ : ℝ) + α₁ = (k₂ : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
    intro k₁ k₂ α₁ α₂ h1 h2 heq
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith [h1.2, h2.1]
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith [h2.2, h1.1]
    subst hk_eq
    exact ⟨rfl, by linarith⟩

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    simp only [h, ↓reduceDIte]
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  have plCurve_seg : ∀ (V : List R3), 1 ≤ V.length → ∀ k < V.length, ∀ α ∈ Set.Ico (0 : ℝ) 1,
      plCurve V ((k : ℝ) + α) =
        (1 - α) • V.getD k 0 + α • V.getD ((k + 1) % V.length) 0 := by
    intro V hV k hk α hα
    have hne : V.length ≠ 0 := by omega
    have hk1 : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hk
    have ht : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by have := Nat.cast_nonneg (α := ℝ) k; linarith [hα.1], by linarith [hα.2]⟩
    rw [plCurve_Ico_eq V hne _ ht]
    have hfl : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr ⟨hα.1, hα.2⟩, add_zero]
    have hnat : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfl, Int.toNat_natCast]
    have hsub : (k : ℝ) + α - (((Int.floor ((k : ℝ) + α)).toNat : ℕ) : ℝ) = α := by
      rw [hnat]; ring
    rw [hsub, hnat, Nat.mod_eq_of_lt hk]

  have plCurve_seg_xy : ∀ (V : List R3), 1 ≤ V.length → ∀ k < V.length, ∀ α ∈ Set.Ico (0 : ℝ) 1,
      projXY (plCurve V ((k : ℝ) + α)) =
        (1 - α) • projXY (V.getD k 0) + α • projXY (V.getD ((k + 1) % V.length) 0) := by
    intro V hV k hk α hα
    rw [plCurve_seg V hV k hk α hα, projXY_affine]

  have plCurve_fin_xy : ∀ (L : List (List R3)), (∀ P ∈ L, 1 ≤ P.length) →
      ∀ (c : ℕ) (hc : c < L.length) (k : ℕ) (hk : k < (L.getD c []).length)
        (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
      projXY (plCurve (L[c]'hc) ((k : ℝ) + α)) =
        (1 - α) • projXY ((L.getD c []).getD k 0) +
        α • projXY ((L.getD c []).getD ((k + 1) % (L.getD c []).length) 0) := by
    intro L h1L c hc k hk α hα
    have h1c : 1 ≤ (L.getD c []).length := by
      rw [getD_nil_eq L c hc]; exact h1L _ (List.getElem_mem hc)
    rw [← getD_nil_eq L c hc]
    exact plCurve_seg_xy (L.getD c []) h1c k hk α hα

  have Ico_decomp : ∀ (n : ℕ) {s : ℝ}, s ∈ Set.Ico (0 : ℝ) (n : ℝ) →
      ∃ k < n, ∃ α ∈ Set.Ico (0 : ℝ) 1, s = (k : ℝ) + α := by
    intro n s hs
    have hz0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hzn : Int.floor s < (n : ℤ) := Int.floor_lt.mpr hs.2
    let k : ℕ := (Int.floor s).toNat
    have hk_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz0
    have hk_lt : k < n := by omega
    have hk_le : (k : ℝ) ≤ s := by
      have h := Int.floor_le s
      exact_mod_cast (hk_z.symm ▸ h)
    have hs_lt : s < (k : ℝ) + 1 := by
      have h := Int.lt_floor_add_one s
      exact_mod_cast (hk_z.symm ▸ h)
    exact ⟨k, hk_lt, s - (k : ℝ), ⟨by linarith, by linarith⟩, by ring⟩

  
  have seg_inj_2D : ∀ {p q : ℝ × ℝ}, p ≠ q → ∀ {α₁ α₂ : ℝ},
      (1 - α₁) • p + α₁ • q = (1 - α₂) • p + α₂ • q → α₁ = α₂ := by
    intro p q hpq α₁ α₂ heq
    have h1 : (α₁ - α₂) * (q.1 - p.1) = 0 := by
      have := congrArg Prod.fst heq
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
      linarith
    have h2 : (α₁ - α₂) * (q.2 - p.2) = 0 := by
      have := congrArg Prod.snd heq
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
      linarith
    by_contra hne
    have hsub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
    have hq1 : q.1 = p.1 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact False.elim (hsub h)
      · linarith
    have hq2 : q.2 = p.2 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact False.elim (hsub h)
      · linarith
    exact hpq (Prod.ext hq1.symm hq2.symm)

  have det_zero_of_on_seg : ∀ (p q x : ℝ × ℝ) (α : ℝ),
      x = (1 - α) • p + α • q → det2D (q - p) (x - p) = 0 := by
    intro p q x α hx
    subst hx
    unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have det_zero_of_on_seg_left : ∀ (p q x : ℝ × ℝ) (α : ℝ),
      x = (1 - α) • p + α • q → det2D (x - p) (q - p) = 0 := by
    intro p q x α hx
    subst hx
    unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have det_zero_of_on_seg_right : ∀ (p q x : ℝ × ℝ) (α : ℝ),
      x = (1 - α) • p + α • q → det2D (x - q) (p - q) = 0 := by
    intro p q x α hx
    subst hx
    unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have wedge_disj_2D : ∀ {a b c : ℝ × ℝ}, det2D (c - a) (b - a) ≠ 0 →
      ∀ {α₁ α₂ : ℝ}, α₁ < 1 →
        (1 - α₁) • a + α₁ • b ≠ (1 - α₂) • b + α₂ • c := by
    intro a b c hdet α₁ α₂ hα₁ heq
    have h1 : ((1 - α₁) • a + α₁ • b).1 = ((1 - α₂) • b + α₂ • c).1 := congrArg Prod.fst heq
    have h2 : ((1 - α₁) • a + α₁ • b).2 = ((1 - α₂) • b + α₂ • c).2 := congrArg Prod.snd heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have hid : (1 - α₁) * det2D (c - a) (b - a) =
        (((1 - α₁) * a.1 + α₁ * b.1) - ((1 - α₂) * b.1 + α₂ * c.1)) * (c.2 - b.2) -
        (((1 - α₁) * a.2 + α₁ * b.2) - ((1 - α₂) * b.2 + α₂ * c.2)) * (c.1 - b.1) := by
      unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [h1, h2] at hid
    simp only [sub_self, zero_mul] at hid
    rcases mul_eq_zero.mp hid with h | h
    · linarith
    · exact hdet h

  let cramerPt2D : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ :=
    fun e₁ e₂ =>
      e₁.1 + (det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) / det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1)) • (e₁.2 - e₁.1)

  have cramer_eq_2D : ∀ (p₁ q₁ p₂ q₂ : ℝ × ℝ) (α₁ α₂ : ℝ),
      det2D (q₁ - p₁) (q₂ - p₂) ≠ 0 →
      (1 - α₁) • p₁ + α₁ • q₁ = (1 - α₂) • p₂ + α₂ • q₂ →
      (1 - α₁) • p₁ + α₁ • q₁ = cramerPt2D (p₁, q₁) (p₂, q₂) := by
    intro p₁ q₁ p₂ q₂ α₁ α₂ hΔ heq
    have h1 : ((1 - α₁) • p₁ + α₁ • q₁).1 = ((1 - α₂) • p₂ + α₂ • q₂).1 := congrArg Prod.fst heq
    have h2 : ((1 - α₁) • p₁ + α₁ • q₁).2 = ((1 - α₂) • p₂ + α₂ • q₂).2 := congrArg Prod.snd heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have hnum : det2D (p₂ - p₁) (q₂ - p₂) = α₁ * det2D (q₁ - p₁) (q₂ - p₂) := by
      have hd1 : p₂.1 - p₁.1 = α₁ * (q₁.1 - p₁.1) - α₂ * (q₂.1 - p₂.1) := by linarith
      have hd2 : p₂.2 - p₁.2 = α₁ * (q₁.2 - p₁.2) - α₂ * (q₂.2 - p₂.2) := by linarith
      unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub]
      rw [hd1, hd2]
      ring
    have hdiv : det2D (p₂ - p₁) (q₂ - p₂) / det2D (q₁ - p₁) (q₂ - p₂) = α₁ := by
      rw [hnum, mul_div_cancel_right₀ α₁ hΔ]
    dsimp only [cramerPt2D]
    rw [hdiv]
    apply Prod.ext <;>
      · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring

  
  have exists_r3_apex : ∀ (pts : List (ℝ × ℝ)) (lines : List ((ℝ × ℝ) × (ℝ × ℝ))),
      ∃ B_star : R3,
        ‖B_star - B₀‖ < δ ∧
        (∀ v ∈ pts, projXY B_star ≠ v) ∧
        (∀ l ∈ lines, l.2 ≠ (0, 0) → det2D l.2 (projXY B_star - l.1) ≠ 0) := by
    intro pts lines
    let badX : List ℝ := pts.map Prod.fst ++ lines.map (fun l => l.1.1)
    have hx_lt : B₀ 0 - δ / 2 < B₀ 0 + δ / 2 := by linarith
    have hx_inf : (Set.Ioo (B₀ 0 - δ / 2) (B₀ 0 + δ / 2) \ {x : ℝ | x ∈ badX}).Infinite :=
      (Set.Ioo_infinite hx_lt).sdiff (List.finite_toSet badX)
    obtain ⟨x_star, hx_ioo, hx_not_mem⟩ := hx_inf.nonempty
    let badY : List ℝ := lines.map (fun l => l.1.2 + l.2.2 * (x_star - l.1.1) / l.2.1)
    have hy_lt : B₀ 1 - δ / 2 < B₀ 1 + δ / 2 := by linarith
    have hy_inf : (Set.Ioo (B₀ 1 - δ / 2) (B₀ 1 + δ / 2) \ {y : ℝ | y ∈ badY}).Infinite :=
      (Set.Ioo_infinite hy_lt).sdiff (List.finite_toSet badY)
    obtain ⟨y_star, hy_ioo, hy_not_mem⟩ := hy_inf.nonempty
    let B_star : R3 := BraidClosure.mkR3 x_star y_star (B₀ 2)
    have hB0 : B_star 0 = x_star := by simp [B_star, BraidClosure.mkR3]
    have hB1 : B_star 1 = y_star := by simp [B_star, BraidClosure.mkR3]
    have hB2 : B_star 2 = B₀ 2 := by simp [B_star, BraidClosure.mkR3]
    have hBxy : projXY B_star = (x_star, y_star) := by unfold projXY; rw [hB0, hB1]
    have hnorm_sq : ‖B_star - B₀‖ ^ 2 = (x_star - B₀ 0) ^ 2 + (y_star - B₀ 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hs0 : (B_star - B₀) 0 = x_star - B₀ 0 := by simp [PiLp.sub_apply, hB0]
      have hs1 : (B_star - B₀) 1 = y_star - B₀ 1 := by simp [PiLp.sub_apply, hB1]
      have hs2 : (B_star - B₀) 2 = 0 := by simp [PiLp.sub_apply, hB2]
      rw [hs0, hs1, hs2]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hx_sq : (x_star - B₀ 0) ^ 2 < (δ / 2) ^ 2 := by nlinarith [hx_ioo.1, hx_ioo.2]
    have hy_sq : (y_star - B₀ 1) ^ 2 < (δ / 2) ^ 2 := by nlinarith [hy_ioo.1, hy_ioo.2]
    have h_lt_sq : ‖B_star - B₀‖ ^ 2 < δ ^ 2 := by
      have hd2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      nlinarith [hnorm_sq, hx_sq, hy_sq, hd2]
    have h_norm_lt : ‖B_star - B₀‖ < δ := by
      by_contra hge
      have hge' : δ ≤ ‖B_star - B₀‖ := le_of_not_gt hge
      nlinarith [h_lt_sq, hge', hδ]
    refine ⟨B_star, h_norm_lt, ?_, ?_⟩
    · intro v hv heq
      rw [hBxy] at heq
      have hv1 : v.1 = x_star := (congrArg Prod.fst heq).symm
      apply hx_not_mem
      change x_star ∈ badX
      simp only [badX, List.mem_append, List.mem_map]
      exact Or.inl ⟨v, hv, hv1⟩
    · intro l hl hd hdet
      rw [hBxy] at hdet
      unfold det2D at hdet
      have heq : l.2.1 * (y_star - l.1.2) = l.2.2 * (x_star - l.1.1) := by
        simp only [Prod.fst_sub, Prod.snd_sub] at hdet
        linarith
      by_cases hdx : l.2.1 = 0
      · rw [hdx, zero_mul] at heq
        have hdy : l.2.2 ≠ 0 := by
          intro hdy0
          exact hd (Prod.ext hdx hdy0)
        rcases mul_eq_zero.mp heq.symm with hdy0 | hx0
        · exact hdy hdy0
        · have hxeq : l.1.1 = x_star := by linarith
          apply hx_not_mem
          change x_star ∈ badX
          simp only [badX, List.mem_append, List.mem_map]
          exact Or.inr ⟨l, hl, hxeq⟩
      · have hyeq : l.1.2 + l.2.2 * (x_star - l.1.1) / l.2.1 = y_star := by
          have hdiv : y_star - l.1.2 = l.2.2 * (x_star - l.1.1) / l.2.1 := by
            rw [eq_div_iff hdx]
            linarith
          linarith
        apply hy_not_mem
        change y_star ∈ badY
        simp only [badY, List.mem_map]
        exact ⟨l, hl, hyeq⟩

  
  let m : ℕ := L₁'.length
  let a' : ℝ × ℝ := projXY A'
  let c' : ℝ × ℝ := projXY C'
  let verts2D : List (ℝ × ℝ) := F₁'.flatMap (fun P => P.map projXY)
  let edges2D : List ((ℝ × ℝ) × (ℝ × ℝ)) := linkEdges2D F₁'
  let crossings2D : List (ℝ × ℝ) :=
    edges2D.flatMap (fun e₁ => edges2D.map (fun e₂ => cramerPt2D e₁ e₂))
  let lines : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    [(a', c' - a')] ++
    edges2D.map (fun e => (e.1, e.2 - e.1)) ++
    verts2D.map (fun v => (a', v - a')) ++
    verts2D.map (fun v => (c', v - c')) ++
    edges2D.map (fun e => (a', e.2 - e.1)) ++
    edges2D.map (fun e => (c', e.2 - e.1)) ++
    crossings2D.map (fun x => (a', x - a')) ++
    crossings2D.map (fun x => (c', x - c'))

  obtain ⟨B_star, hB_dist, hAvoidPts, hAvoidLines⟩ := exists_r3_apex verts2D lines
  let b_star : ℝ × ℝ := projXY B_star
  let F₂' : List (List R3) := F₁'.set i'.val (L₁' ++ [A', B_star, C'] ++ L₂')

  have mem_verts2D : ∀ (c : ℕ) (hc : c < F₁'.length) (k : ℕ) (hk : k < (F₁'.getD c []).length),
      projXY ((F₁'.getD c []).getD k 0) ∈ verts2D := by
    intro c hc k hk
    rw [getD_nil_eq F₁' c hc] at hk ⊢
    rw [← getElem_eq_getD_zero (F₁'[c]'hc) k hk]
    simp only [verts2D, List.mem_flatMap, List.mem_map]
    exact ⟨F₁'[c]'hc, List.getElem_mem hc, (F₁'[c]'hc)[k]'hk, List.getElem_mem hk, rfl⟩

  have mem_edges2D : ∀ (c : ℕ) (hc : c < F₁'.length) (k : ℕ) (hk : k < (F₁'.getD c []).length),
      (projXY ((F₁'.getD c []).getD k 0),
       projXY ((F₁'.getD c []).getD ((k + 1) % (F₁'.getD c []).length) 0)) ∈ edges2D := by
    intro c hc k hk
    rw [getD_nil_eq F₁' c hc] at hk ⊢
    simp only [edges2D, linkEdges2D, polyEdges2D, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨F₁'[c]'hc, List.getElem_mem hc, k, hk, rfl⟩

  
  have hlen₂ : F₂'.length = F₁'.length := List.length_set
  have h1_F₂' : ∀ P ∈ F₂', 1 ≤ P.length := by
    intro P hP
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hP
    by_cases hci : c = i'.val
    · have heq : F₂'[c]'hc = L₁' ++ [A', B_star, C'] ++ L₂' := by simp [F₂', hci]
      rw [heq]; simp; omega
    · have hne : i'.val ≠ c := Ne.symm hci
      have heq : F₂'[c]'hc = F₁'[c]'(by omega) := by simp [F₂', hne]
      rw [heq]
      exact h1_F₁' _ (List.getElem_mem _)

  have hBase₁ : m < (F₁'.getD i'.val []).length ∧
      m + 1 < (F₁'.getD i'.val []).length ∧
      (F₁'.getD i'.val []).getD m 0 = A' ∧
      (F₁'.getD i'.val []).getD ((m + 1) % (F₁'.getD i'.val []).length) 0 = C' ∧
      (F₁'.getD i'.val []).getD (m + 1) 0 = C' := by
    rw [getD_nil_eq F₁' i'.val i'.isLt, hP₁'_eq]
    have hlen : (L₁' ++ [A', C'] ++ L₂').length = m + 2 + L₂'.length := by simp [m]; omega
    have hm_lt : m < (L₁' ++ [A', C'] ++ L₂').length := by omega
    have hm1_lt : m + 1 < (L₁' ++ [A', C'] ++ L₂').length := by omega
    have hmod : (m + 1) % (L₁' ++ [A', C'] ++ L₂').length = m + 1 := Nat.mod_eq_of_lt hm1_lt
    have hA : (L₁' ++ [A', C'] ++ L₂').getD m 0 = A' := by
      rw [← getElem_eq_getD_zero _ m hm_lt]
      have hl : m < (L₁' ++ [A', C']).length := by simp [m]
      rw [List.getElem_append_left hl, List.getElem_append_right (le_refl m)]
      simp [m]
    have hC : (L₁' ++ [A', C'] ++ L₂').getD (m + 1) 0 = C' := by
      rw [← getElem_eq_getD_zero _ (m + 1) hm1_lt]
      have hl : m + 1 < (L₁' ++ [A', C']).length := by simp [m]
      rw [List.getElem_append_left hl, List.getElem_append_right (by omega : L₁'.length ≤ m + 1)]
      have hsub : m + 1 - L₁'.length = 1 := by omega
      simp [hsub]
    exact ⟨hm_lt, hm1_lt, hA, hmod.symm ▸ hC, hC⟩

  have hNew₂ : m < (F₂'.getD i'.val []).length ∧
      m + 1 < (F₂'.getD i'.val []).length ∧
      (F₂'.getD i'.val []).getD m 0 = A' ∧
      (F₂'.getD i'.val []).getD ((m + 1) % (F₂'.getD i'.val []).length) 0 = B_star ∧
      (F₂'.getD i'.val []).getD (m + 1) 0 = B_star ∧
      (F₂'.getD i'.val []).getD ((m + 2) % (F₂'.getD i'.val []).length) 0 = C' := by
    have hi₂ : i'.val < F₂'.length := by omega
    have hF₂i : F₂'[i'.val]'hi₂ = L₁' ++ [A', B_star, C'] ++ L₂' := by simp [F₂']
    rw [getD_nil_eq F₂' i'.val hi₂, hF₂i]
    have hlen : (L₁' ++ [A', B_star, C'] ++ L₂').length = m + 3 + L₂'.length := by simp [m]; omega
    have hm_lt : m < (L₁' ++ [A', B_star, C'] ++ L₂').length := by omega
    have hm1_lt : m + 1 < (L₁' ++ [A', B_star, C'] ++ L₂').length := by omega
    have hm2_lt : m + 2 < (L₁' ++ [A', B_star, C'] ++ L₂').length := by omega
    have hmod1 : (m + 1) % (L₁' ++ [A', B_star, C'] ++ L₂').length = m + 1 := Nat.mod_eq_of_lt hm1_lt
    have hmod2 : (m + 2) % (L₁' ++ [A', B_star, C'] ++ L₂').length = m + 2 := Nat.mod_eq_of_lt hm2_lt
    have hA : (L₁' ++ [A', B_star, C'] ++ L₂').getD m 0 = A' := by
      rw [← getElem_eq_getD_zero _ m hm_lt]
      have hl : m < (L₁' ++ [A', B_star, C']).length := by simp [m]
      rw [List.getElem_append_left hl, List.getElem_append_right (le_refl m)]
      simp [m]
    have hB : (L₁' ++ [A', B_star, C'] ++ L₂').getD (m + 1) 0 = B_star := by
      rw [← getElem_eq_getD_zero _ (m + 1) hm1_lt]
      have hl : m + 1 < (L₁' ++ [A', B_star, C']).length := by simp [m]
      rw [List.getElem_append_left hl, List.getElem_append_right (by omega : L₁'.length ≤ m + 1)]
      have hsub : m + 1 - L₁'.length = 1 := by omega
      simp [hsub]
    have hC : (L₁' ++ [A', B_star, C'] ++ L₂').getD (m + 2) 0 = C' := by
      rw [← getElem_eq_getD_zero _ (m + 2) hm2_lt]
      have hl : m + 2 < (L₁' ++ [A', B_star, C']).length := by simp [m]
      rw [List.getElem_append_left hl, List.getElem_append_right (by omega : L₁'.length ≤ m + 2)]
      have hsub : m + 2 - L₁'.length = 2 := by omega
      simp [hsub]
    exact ⟨hm_lt, hm1_lt, hA, hmod1.symm ▸ hB, hB, hmod2.symm ▸ hC⟩

  let shiftIdx : ℕ → ℕ → ℕ := fun c k => if c = i'.val ∧ m < k then k + 1 else k

  have shiftIdx_inj : ∀ c k₁ k₂, shiftIdx c k₁ = shiftIdx c k₂ → k₁ = k₂ := by
    intro c k₁ k₂ h
    dsimp only [shiftIdx] at h
    split_ifs at h <;> omega

  have vert_shift : ∀ c < F₁'.length, ∀ k < (F₁'.getD c []).length,
      shiftIdx c k < (F₂'.getD c []).length ∧
      (F₂'.getD c []).getD (shiftIdx c k) 0 = (F₁'.getD c []).getD k 0 := by
    intro c hc k hk
    have hc₂ : c < F₂'.length := by omega
    by_cases hci : c = i'.val
    · subst hci
      have hF₁i : F₁'.getD i'.val [] = L₁' ++ [A', C'] ++ L₂' := by
        rw [getD_nil_eq F₁' i'.val i'.isLt, hP₁'_eq]
      have hF₂i : F₂'.getD i'.val [] = L₁' ++ [A', B_star, C'] ++ L₂' := by
        rw [getD_nil_eq F₂' i'.val hc₂]; simp [F₂']
      have hlen1 : (L₁' ++ [A', C'] ++ L₂').length = m + 2 + L₂'.length := by simp [m]; omega
      have hlen2 : (L₁' ++ [A', B_star, C'] ++ L₂').length = m + 3 + L₂'.length := by simp [m]; omega
      by_cases hkm : k < m
      · have hs : shiftIdx i'.val k = k := by dsimp [shiftIdx]; split_ifs <;> omega
        rw [hs]
        refine ⟨by rw [hF₂i]; omega, ?_⟩
        rw [hF₂i, hF₁i,
            ← getElem_eq_getD_zero _ k (by omega),
            ← getElem_eq_getD_zero _ k (by rw [← hF₁i]; exact hk)]
        have hl2 : k < (L₁' ++ [A', B_star, C']).length := by simp; omega
        have hl1 : k < (L₁' ++ [A', C']).length := by simp; omega
        have hl0 : k < L₁'.length := hkm
        rw [List.getElem_append_left hl2, List.getElem_append_left hl0,
            List.getElem_append_left hl1, List.getElem_append_left hl0]
      · by_cases hkeq : k = m
        · subst hkeq
          have hs : shiftIdx i'.val m = m := by dsimp [shiftIdx]; split_ifs <;> omega
          rw [hs]
          exact ⟨hNew₂.1, by rw [hNew₂.2.2.1, hBase₁.2.2.1]⟩
        · by_cases hk1 : k = m + 1
          · subst hk1
            have hs : shiftIdx i'.val (m + 1) = m + 2 := by dsimp [shiftIdx]; split_ifs <;> omega
            rw [hs]
            have hm2_lt : m + 2 < (F₂'.getD i'.val []).length := by rw [hF₂i]; omega
            have hmod2 : (m + 2) % (F₂'.getD i'.val []).length = m + 2 := Nat.mod_eq_of_lt hm2_lt
            refine ⟨hm2_lt, ?_⟩
            have hC2 := hNew₂.2.2.2.2.2
            rw [hmod2] at hC2
            rw [hC2, hBase₁.2.2.2.2]
          · have hgt : m + 2 ≤ k := by omega
            have hs : shiftIdx i'.val k = k + 1 := by dsimp [shiftIdx]; split_ifs <;> omega
            rw [hs]
            have hk1_lt : k < m + 2 + L₂'.length := by rw [hF₁i, hlen1] at hk; exact hk
            refine ⟨by rw [hF₂i, hlen2]; omega, ?_⟩
            rw [hF₂i, hF₁i,
                ← getElem_eq_getD_zero _ (k + 1) (by rw [hlen2]; omega),
                ← getElem_eq_getD_zero _ k (by rw [hlen1]; exact hk1_lt)]
            have hr2 : (L₁' ++ [A', B_star, C']).length ≤ k + 1 := by simp; omega
            have hr1 : (L₁' ++ [A', C']).length ≤ k := by simp; omega
            rw [List.getElem_append_right hr2, List.getElem_append_right hr1]
            congr 1
            simp only [List.length_append, List.length_cons, List.length_nil]
            change (k + 1) - (m + 3) = k - (m + 2)
            omega
    · have hs : shiftIdx c k = k := by dsimp [shiftIdx]; simp [hci]
      have hne : i'.val ≠ c := Ne.symm hci
      have hF_eq : F₂'.getD c [] = F₁'.getD c [] := by
        rw [getD_nil_eq F₂' c hc₂, getD_nil_eq F₁' c hc]
        simp [F₂', hne]
      rw [hs, hF_eq]
      exact ⟨hk, rfl⟩

  have vert_cases : ∀ c < F₂'.length, ∀ k₂ < (F₂'.getD c []).length,
      (c = i'.val ∧ k₂ = m + 1 ∧ (F₂'.getD c []).getD k₂ 0 = B_star) ∨
      (∃ k < (F₁'.getD c []).length, k₂ = shiftIdx c k ∧
        (F₂'.getD c []).getD k₂ 0 = (F₁'.getD c []).getD k 0) := by
    intro c hc₂ k₂ hk₂
    have hc₁ : c < F₁'.length := by omega
    by_cases hci : c = i'.val
    · subst hci
      have hlen1 : (F₁'.getD i'.val []).length = m + 2 + L₂'.length := by
        rw [getD_nil_eq F₁' i'.val i'.isLt, hP₁'_eq]; simp [m]; omega
      have hlen2 : (F₂'.getD i'.val []).length = m + 3 + L₂'.length := by
        rw [getD_nil_eq F₂' i'.val hc₂]; simp [F₂', m]; omega
      by_cases hle : k₂ ≤ m
      · right
        have hk : k₂ < (F₁'.getD i'.val []).length := by omega
        have hs : shiftIdx i'.val k₂ = k₂ := by dsimp [shiftIdx]; split_ifs <;> omega
        have hvs := (vert_shift i'.val i'.isLt k₂ hk).2
        rw [hs] at hvs
        exact ⟨k₂, hk, hs.symm, hvs⟩
      · by_cases heq1 : k₂ = m + 1
        · subst heq1
          exact Or.inl ⟨rfl, rfl, hNew₂.2.2.2.2.1⟩
        · right
          have hk : k₂ - 1 < (F₁'.getD i'.val []).length := by omega
          have hs : shiftIdx i'.val (k₂ - 1) = k₂ := by dsimp [shiftIdx]; split_ifs <;> omega
          have hvs := (vert_shift i'.val i'.isLt (k₂ - 1) hk).2
          rw [hs] at hvs
          exact ⟨k₂ - 1, hk, hs.symm, hvs⟩
    · right
      have hne : i'.val ≠ c := Ne.symm hci
      have hF_eq : F₂'.getD c [] = F₁'.getD c [] := by
        rw [getD_nil_eq F₂' c hc₂, getD_nil_eq F₁' c hc₁]; simp [F₂', hne]
      have hk : k₂ < (F₁'.getD c []).length := by rw [← hF_eq]; exact hk₂
      have hs : shiftIdx c k₂ = k₂ := by dsimp [shiftIdx]; simp [hci]
      have hvs := (vert_shift c hc₁ k₂ hk).2
      rw [hs] at hvs
      exact ⟨k₂, hk, hs.symm, hvs⟩

  have edge_cases : ∀ c < F₂'.length, ∀ k₂ < (F₂'.getD c []).length,
      (c = i'.val ∧ k₂ = m) ∨
      (c = i'.val ∧ k₂ = m + 1) ∨
      (∃ k < (F₁'.getD c []).length, (c, k) ≠ (i'.val, m) ∧ k₂ = shiftIdx c k) := by
    intro c hc₂ k₂ hk₂
    have hc₁ : c < F₁'.length := by omega
    by_cases hci : c = i'.val
    · subst hci
      have hlen1 : (F₁'.getD i'.val []).length = m + 2 + L₂'.length := by
        rw [getD_nil_eq F₁' i'.val i'.isLt, hP₁'_eq]; simp [m]; omega
      have hlen2 : (F₂'.getD i'.val []).length = m + 3 + L₂'.length := by
        rw [getD_nil_eq F₂' i'.val hc₂]; simp [F₂', m]; omega
      by_cases hlt : k₂ < m
      · right; right
        have hs : shiftIdx i'.val k₂ = k₂ := by dsimp [shiftIdx]; split_ifs <;> omega
        exact ⟨k₂, by omega, fun h => by have := Prod.mk.inj h; omega, hs.symm⟩
      · by_cases heq0 : k₂ = m
        · exact Or.inl ⟨rfl, heq0⟩
        · by_cases heq1 : k₂ = m + 1
          · exact Or.inr (Or.inl ⟨rfl, heq1⟩)
          · right; right
            have hs : shiftIdx i'.val (k₂ - 1) = k₂ := by dsimp [shiftIdx]; split_ifs <;> omega
            exact ⟨k₂ - 1, by omega, fun h => by have := Prod.mk.inj h; omega, hs.symm⟩
    · right; right
      have hne : i'.val ≠ c := Ne.symm hci
      have hF_eq : F₂'.getD c [] = F₁'.getD c [] := by
        rw [getD_nil_eq F₂' c hc₂, getD_nil_eq F₁' c hc₁]; simp [F₂', hne]
      have hs : shiftIdx c k₂ = k₂ := by dsimp [shiftIdx]; simp [hci]
      exact ⟨k₂, by rw [← hF_eq]; exact hk₂, fun h => hci (Prod.mk.inj h).1, hs.symm⟩

  have kept_edge_spec : ∀ c < F₁'.length, ∀ k < (F₁'.getD c []).length,
      (c, k) ≠ (i'.val, m) →
      let k' := shiftIdx c k
      k' < (F₂'.getD c []).length ∧
      ¬ (c = i'.val ∧ k' = m) ∧
      ¬ (c = i'.val ∧ k' = m + 1) ∧
      (F₂'.getD c []).getD k' 0 = (F₁'.getD c []).getD k 0 ∧
      (F₂'.getD c []).getD ((k' + 1) % (F₂'.getD c []).length) 0 =
        (F₁'.getD c []).getD ((k + 1) % (F₁'.getD c []).length) 0 ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1,
        plCurve (F₂'.getD c []) ((k' : ℝ) + α) = plCurve (F₁'.getD c []) ((k : ℝ) + α)) := by
    intro c hc₁ k hk hne_im k'
    have hc₂ : c < F₂'.length := by omega
    obtain ⟨hk', hstart⟩ := vert_shift c hc₁ k hk
    have hnot_m : ¬ (c = i'.val ∧ k' = m) := by
      rintro ⟨hc_eq, heq⟩
      dsimp [k', shiftIdx] at heq
      split_ifs at heq with h
      · omega
      · exact hne_im (Prod.ext hc_eq heq)
    have hnot_m1 : ¬ (c = i'.val ∧ k' = m + 1) := by
      rintro ⟨hc_eq, heq⟩
      dsimp [k', shiftIdx] at heq
      split_ifs at heq with h
      · exact hne_im (Prod.ext hc_eq (by omega))
      · omega
    have hnext_idx : (k' + 1) % (F₂'.getD c []).length =
        shiftIdx c ((k + 1) % (F₁'.getD c []).length) := by
      by_cases hci : c = i'.val
      · subst hci
        have hk_ne_m : k ≠ m := fun heq => hne_im (Prod.ext rfl heq)
        have hlen1 : (F₁'.getD i'.val []).length = m + 2 + L₂'.length := by
          rw [getD_nil_eq F₁' i'.val i'.isLt, hP₁'_eq]; simp [m]; omega
        have hlen2 : (F₂'.getD i'.val []).length = m + 3 + L₂'.length := by
          rw [getD_nil_eq F₂' i'.val hc₂]; simp [F₂', m]; omega
        rw [hlen1, hlen2]
        by_cases hlt : k < m
        · have hk'eq : k' = k := by dsimp [k', shiftIdx]; split_ifs <;> omega
          rw [hk'eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp [shiftIdx]; split_ifs <;> omega
        · have hgt : m < k := by omega
          have hk'eq : k' = k + 1 := by dsimp [k', shiftIdx]; split_ifs <;> omega
          rw [hk'eq]
          by_cases hk1_lt : k + 1 < m + 2 + L₂'.length
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk1_lt]
            dsimp [shiftIdx]; split_ifs <;> omega
          · have hk1_eq : k + 1 = m + 2 + L₂'.length := by rw [hlen1] at hk; omega
            have hk2_eq : k + 1 + 1 = m + 3 + L₂'.length := by omega
            rw [hk2_eq, hk1_eq, Nat.mod_self, Nat.mod_self]
            dsimp [shiftIdx]; split_ifs <;> omega
      · have hne : i'.val ≠ c := Ne.symm hci
        have hF_eq : F₂'.getD c [] = F₁'.getD c [] := by
          rw [getD_nil_eq F₂' c hc₂, getD_nil_eq F₁' c hc₁]; simp [F₂', hne]
        have hk'eq : k' = k := by dsimp [k', shiftIdx]; simp [hci]
        rw [hk'eq, hF_eq]
        dsimp [shiftIdx]; simp [hci]
    have h1_c₁ : 1 ≤ (F₁'.getD c []).length := by
      rw [getD_nil_eq F₁' c hc₁]; exact h1_F₁' _ (List.getElem_mem hc₁)
    have h1_c₂ : 1 ≤ (F₂'.getD c []).length := by
      rw [getD_nil_eq F₂' c hc₂]; exact h1_F₂' _ (List.getElem_mem hc₂)
    have hmod_lt₁ : (k + 1) % (F₁'.getD c []).length < (F₁'.getD c []).length :=
      Nat.mod_lt _ h1_c₁
    have hend : (F₂'.getD c []).getD ((k' + 1) % (F₂'.getD c []).length) 0 =
        (F₁'.getD c []).getD ((k + 1) % (F₁'.getD c []).length) 0 := by
      rw [hnext_idx]
      exact (vert_shift c hc₁ _ hmod_lt₁).2
    refine ⟨hk', hnot_m, hnot_m1, hstart, hend, ?_⟩
    intro α hα
    rw [plCurve_seg (F₂'.getD c []) h1_c₂ k' hk' α hα,
        plCurve_seg (F₁'.getD c []) h1_c₁ k hk α hα,
        hstart, hend]

  
  have hc'_ne_a' : c' ≠ a' := by
    have hnv := hNonVert₁ (F₁'[i'.val]'i'.isLt) (List.getElem_mem i'.isLt)
      ⟨m, by rw [← getD_nil_eq F₁' i'.val i'.isLt]; exact hBase₁.1⟩
    simpa only [← getD_nil_eq F₁' i'.val i'.isLt, getElem_eq_getD_zero,
      hBase₁.2.2.1, hBase₁.2.2.2.1] using hnv

  have hTri : det2D (c' - a') (b_star - a') ≠ 0 := by
    apply hAvoidLines (a', c' - a')
    · simp [lines]
    · intro h0
      apply hc'_ne_a'
      exact Prod.ext (by have := congrArg Prod.fst h0; simp at this; linarith)
                     (by have := congrArg Prod.snd h0; simp at this; linarith)

  have hDet_ne : det2XY A' B_star C' ≠ 0 := by
    intro h0
    apply hTri
    dsimp [det2XY, det2D, a', b_star, c'] at h0 ⊢
    linarith

  have hb_ne_a : b_star ≠ a' := by
    intro heq
    apply hTri
    rw [heq]; unfold det2D; simp

  have hc_ne_b : c' ≠ b_star := by
    intro heq
    apply hTri
    rw [heq]; unfold det2D; simp [Prod.fst_sub, Prod.snd_sub]; ring

  have hNonVert₁_getD : ∀ c < F₁'.length, ∀ k < (F₁'.getD c []).length,
      projXY ((F₁'.getD c []).getD ((k + 1) % (F₁'.getD c []).length) 0) ≠
        projXY ((F₁'.getD c []).getD k 0) := by
    intro c hc k hk
    have hk' : k < (F₁'[c]'hc).length := by rwa [← getD_nil_eq F₁' c hc]
    have hnv := hNonVert₁ (F₁'[c]'hc) (List.getElem_mem hc) ⟨k, hk'⟩
    simpa only [← getD_nil_eq F₁' c hc, getElem_eq_getD_zero] using hnv

  
  have hNonVert₂_getD : ∀ c < F₂'.length, ∀ k < (F₂'.getD c []).length,
      projXY ((F₂'.getD c []).getD ((k + 1) % (F₂'.getD c []).length) 0) ≠
        projXY ((F₂'.getD c []).getD k 0) := by
    intro c hc₂ k₂ hk₂
    have hc₁ : c < F₁'.length := by omega
    rcases edge_cases c hc₂ k₂ hk₂ with ⟨hc_eq, hk_eq⟩ | ⟨hc_eq, hk_eq⟩ | ⟨k, hk, hne_im, hk_eq⟩
    · rw [hk_eq, hc_eq, hNew₂.2.2.1, hNew₂.2.2.2.1]
      exact hb_ne_a
    · rw [hk_eq, hc_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2]
      exact hc_ne_b
    · obtain ⟨_, _, _, hstart, hend, _⟩ := kept_edge_spec c hc₁ k hk hne_im
      rw [hk_eq, hstart, hend]
      exact hNonVert₁_getD c hc₁ k hk

  have hNonVert₂ : ∀ P ∈ F₂', ∀ k : Fin P.length,
      projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
        projXY (P[k.val]'k.isLt) := by
    intro P hP ⟨k₂, hk₂'⟩
    obtain ⟨c, hc₂, rfl⟩ := List.mem_iff_getElem.mp hP
    have hk₂ : k₂ < (F₂'.getD c []).length := by rw [getD_nil_eq F₂' c hc₂]; exact hk₂'
    simpa only [getD_nil_eq F₂' c hc₂, getElem_eq_getD_zero] using hNonVert₂_getD c hc₂ k₂ hk₂

  
  have hVertAvoid₂ : ∀ i : Fin F₂'.length, ∀ kv : Fin (F₂'[i.val]'i.isLt).length,
      ∀ j : Fin F₂'.length, ∀ s ∈ Set.Ico (0 : ℝ) ((F₂'[j.val]'j.isLt).length : ℝ),
        projXY ((F₂'[i.val]'i.isLt)[kv.val]'kv.isLt) = projXY (plCurve (F₂'[j.val]'j.isLt) s) →
        i = j ∧ s = (kv.val : ℝ) := by
    intro iv kv jv s hs hxy
    have hkv : kv.val < (F₂'.getD iv.val []).length := by rw [getD_nil_eq F₂' iv.val iv.isLt]; exact kv.isLt
    have hs_getD : s ∈ Set.Ico (0 : ℝ) ((F₂'.getD jv.val []).length : ℝ) := by
      rwa [getD_nil_eq F₂' jv.val jv.isLt]
    obtain ⟨ke, hke, α, hα, rfl⟩ := Ico_decomp (F₂'.getD jv.val []).length hs_getD
    have h1_j₂ : 1 ≤ (F₂'.getD jv.val []).length := by
      rw [getD_nil_eq F₂' jv.val jv.isLt]; exact h1_F₂' _ (List.getElem_mem jv.isLt)
    have hxy' : projXY ((F₂'.getD iv.val []).getD kv.val 0) =
        projXY (plCurve (F₂'.getD jv.val []) ((ke : ℝ) + α)) := by
      rw [← vert_fin_eq F₂' iv.val iv.isLt kv, getD_nil_eq F₂' jv.val jv.isLt]
      exact hxy
    rcases vert_cases iv.val iv.isLt kv.val hkv with
      ⟨hiv_eq, hkv_eq, hv_B⟩ | ⟨kv₀, hkv₀, hkv_eq, hv_old⟩
    · 
      rw [hv_B, plCurve_seg_xy _ h1_j₂ ke hke α hα] at hxy'
      rcases edge_cases jv.val jv.isLt ke hke with ⟨hjv_eq, hke_eq⟩ | ⟨hjv_eq, hke_eq⟩ | ⟨ke₀, hke₀, hne_im, hke_eq⟩
      · rw [hjv_eq, hke_eq, hNew₂.2.2.1, hNew₂.2.2.2.1] at hxy'
        have h1eq : (1 - (1 : ℝ)) • a' + (1 : ℝ) • b_star = (1 - α) • a' + α • b_star := by
          simpa using hxy'
        have hα1 := seg_inj_2D hb_ne_a.symm h1eq
        linarith [hα.2]
      · rw [hjv_eq, hke_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2] at hxy'
        have h0eq : (1 - (0 : ℝ)) • b_star + (0 : ℝ) • c' = (1 - α) • b_star + α • c' := by
          simpa using hxy'
        have hα0 := (seg_inj_2D hc_ne_b.symm h0eq).symm
        exact ⟨Fin.ext (hiv_eq.trans hjv_eq.symm), by rw [hke_eq, hkv_eq, hα0, add_zero]⟩
      · have hj₁ : jv.val < F₁'.length := by have := jv.isLt; omega
        obtain ⟨_, _, _, hstart, hend, _⟩ := kept_edge_spec jv.val hj₁ ke₀ hke₀ hne_im
        rw [hke_eq, hstart, hend] at hxy'
        let pe := projXY ((F₁'.getD jv.val []).getD ke₀ 0)
        let qe := projXY ((F₁'.getD jv.val []).getD ((ke₀ + 1) % (F₁'.getD jv.val []).length) 0)
        have hdet0 := det_zero_of_on_seg pe qe b_star α hxy'
        have hmem_e : (pe, qe) ∈ edges2D := mem_edges2D jv.val hj₁ ke₀ hke₀
        have hqe_ne : qe ≠ pe := hNonVert₁_getD jv.val hj₁ ke₀ hke₀
        have hne0 : qe - pe ≠ (0, 0) := fun h0 => hqe_ne (Prod.ext
          (by have := congrArg Prod.fst h0; simp at this; linarith)
          (by have := congrArg Prod.snd h0; simp at this; linarith))
        have hmem_l : (pe, qe - pe) ∈ lines := by
          simp only [lines, List.mem_append, List.mem_cons, List.mem_map]
          left; left; left; left; left; left; right
          exact ⟨(pe, qe), hmem_e, rfl⟩
        exact False.elim (hAvoidLines _ hmem_l hne0 hdet0)
    · 
      have hi₁ : iv.val < F₁'.length := by have := iv.isLt; omega
      let v := projXY ((F₁'.getD iv.val []).getD kv₀ 0)
      have hv_mem : v ∈ verts2D := mem_verts2D iv.val hi₁ kv₀ hkv₀
      rcases edge_cases jv.val jv.isLt ke hke with ⟨hjv_eq, hke_eq⟩ | ⟨hjv_eq, hke_eq⟩ | ⟨ke₀, hke₀, hne_im, hke_eq⟩
      · rw [hv_old, plCurve_seg_xy _ h1_j₂ ke hke α hα,
            hjv_eq, hke_eq, hNew₂.2.2.1, hNew₂.2.2.2.1] at hxy'
        change v = (1 - α) • a' + α • b_star at hxy'
        by_cases hα0 : α = 0
        · subst hα0
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hxy'
          have hpl_m : projXY (plCurve (F₁'[i'.val]'i'.isLt) (m : ℝ)) = a' := by
            have h0 := plCurve_fin_xy F₁' h1_F₁' i'.val i'.isLt m hBase₁.1 0 ⟨le_rfl, zero_lt_one⟩
            rw [add_zero] at h0
            rw [h0, hBase₁.2.2.1]
            simp [a']
          have hkv₀' : kv₀ < (F₁'[iv.val]'hi₁).length := by rwa [← getD_nil_eq F₁' iv.val hi₁]
          have hm_Ico : (m : ℝ) ∈ Set.Ico (0 : ℝ) ((F₁'[i'.val]'i'.isLt).length : ℝ) := by
            rw [← getD_nil_eq F₁' i'.val i'.isLt]
            exact ⟨Nat.cast_nonneg m, Nat.cast_lt.mpr hBase₁.1⟩
          have hxy1 : projXY ((F₁'[iv.val]'hi₁)[kv₀]'hkv₀') =
              projXY (plCurve (F₁'[i'.val]'i'.isLt) (m : ℝ)) := by
            rw [vert_fin_eq F₁' iv.val hi₁ ⟨kv₀, hkv₀'⟩, hpl_m]
            exact hxy'
          obtain ⟨hiv_i', hm_eq⟩ := hVertAvoid₁ ⟨iv.val, hi₁⟩ ⟨kv₀, hkv₀'⟩ i' (m : ℝ) hm_Ico hxy1
          have hiv_val : iv.val = i'.val := congrArg (@Fin.val F₁'.length) hiv_i'
          have hkv₀_m : kv₀ = m := Nat.cast_inj.mp hm_eq.symm
          have hkv_m : kv.val = m := by
            rw [hkv_eq, hiv_val, hkv₀_m]
            dsimp [shiftIdx]; split_ifs <;> omega
          exact ⟨Fin.ext (hiv_val.trans hjv_eq.symm), by rw [hke_eq, hkv_m, add_zero]⟩
        · have hv_ne_a : v ≠ a' := by
            intro hva
            rw [hva] at hxy'
            have h0eq : (1 - (0 : ℝ)) • a' + (0 : ℝ) • b_star = (1 - α) • a' + α • b_star := by
              simpa using hxy'
            exact hα0 (seg_inj_2D hb_ne_a.symm h0eq).symm
          have hdet0 := det_zero_of_on_seg_left a' b_star v α hxy'
          have hne0 : v - a' ≠ (0, 0) := fun h0 => hv_ne_a (Prod.ext
            (by have := congrArg Prod.fst h0; simp at this; linarith)
            (by have := congrArg Prod.snd h0; simp at this; linarith))
          have hmem_l : (a', v - a') ∈ lines := by
            simp only [lines, List.mem_append, List.mem_map]
            left; left; left; left; left; right
            exact ⟨v, hv_mem, rfl⟩
          exact False.elim (hAvoidLines _ hmem_l hne0 hdet0)
      · rw [hv_old, plCurve_seg_xy _ h1_j₂ ke hke α hα,
            hjv_eq, hke_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2] at hxy'
        change v = (1 - α) • b_star + α • c' at hxy'
        have hv_ne_c : v ≠ c' := by
          intro hvc
          rw [hvc] at hxy'
          have h1eq : (1 - (1 : ℝ)) • b_star + (1 : ℝ) • c' = (1 - α) • b_star + α • c' := by
            simpa using hxy'
          have hα1 := (seg_inj_2D hc_ne_b.symm h1eq).symm
          linarith [hα.2]
        have hdet0 := det_zero_of_on_seg_right b_star c' v α hxy'
        have hne0 : v - c' ≠ (0, 0) := fun h0 => hv_ne_c (Prod.ext
          (by have := congrArg Prod.fst h0; simp at this; linarith)
          (by have := congrArg Prod.snd h0; simp at this; linarith))
        have hmem_l : (c', v - c') ∈ lines := by
          simp only [lines, List.mem_append, List.mem_map]
          left; left; left; left; right
          exact ⟨v, hv_mem, rfl⟩
        exact False.elim (hAvoidLines _ hmem_l hne0 hdet0)
      · have hj₁ : jv.val < F₁'.length := by have := jv.isLt; omega
        obtain ⟨_, _, _, _, _, hpl_eq⟩ := kept_edge_spec jv.val hj₁ ke₀ hke₀ hne_im
        rw [hv_old, hke_eq, hpl_eq α hα] at hxy'
        have hkv₀' : kv₀ < (F₁'[iv.val]'hi₁).length := by rwa [← getD_nil_eq F₁' iv.val hi₁]
        have hs₁_Ico : (ke₀ : ℝ) + α ∈ Set.Ico (0 : ℝ) ((F₁'[jv.val]'hj₁).length : ℝ) := by
          rw [← getD_nil_eq F₁' jv.val hj₁]
          have hke₀_r : (ke₀ : ℝ) + 1 ≤ ((F₁'.getD jv.val []).length : ℝ) := by exact_mod_cast hke₀
          exact ⟨by have := Nat.cast_nonneg (α := ℝ) ke₀; linarith [hα.1], by linarith [hα.2]⟩
        have hxy1 : projXY ((F₁'[iv.val]'hi₁)[kv₀]'hkv₀') =
            projXY (plCurve (F₁'[jv.val]'hj₁) ((ke₀ : ℝ) + α)) := by
          rw [vert_fin_eq F₁' iv.val hi₁ ⟨kv₀, hkv₀'⟩, ← getD_nil_eq F₁' jv.val hj₁]
          exact hxy'
        obtain ⟨hij₁, hs_eq⟩ := hVertAvoid₁ ⟨iv.val, hi₁⟩ ⟨kv₀, hkv₀'⟩ ⟨jv.val, hj₁⟩ ((ke₀ : ℝ) + α) hs₁_Ico hxy1
        have hij_val : iv.val = jv.val := congrArg (@Fin.val F₁'.length) hij₁
        have hs_eq' : (ke₀ : ℝ) + α = (kv₀ : ℝ) + 0 := by
          have h := hs_eq; dsimp at h; linarith
        obtain ⟨hke_kv₀, hα0⟩ := nat_add_frac_inj hα ⟨le_rfl, zero_lt_one⟩ hs_eq'
        exact ⟨Fin.ext hij_val, by rw [hke_eq, hkv_eq, hij_val, hke_kv₀, hα0, add_zero]⟩

  
  have kept_pair_spec : ∀ (c₁ c₂ : ℕ) (hc₁ : c₁ < F₁'.length) (hc₂ : c₂ < F₁'.length)
      (k₁₀ k₂₀ : ℕ) (hk₁₀ : k₁₀ < (F₁'.getD c₁ []).length) (hk₂₀ : k₂₀ < (F₁'.getD c₂ []).length)
      (hne₁ : (c₁, k₁₀) ≠ (i'.val, m)) (hne₂ : (c₂, k₂₀) ≠ (i'.val, m))
      (β₁ β₂ : ℝ) (hβ₁ : β₁ ∈ Set.Ioo (0 : ℝ) 1) (hβ₂ : β₂ ∈ Set.Ioo (0 : ℝ) 1),
      (c₁, (k₁₀ : ℝ) + β₁) ≠ (c₂, (k₂₀ : ℝ) + β₂) →
      projXY (plCurve (F₁'.getD c₁ []) ((k₁₀ : ℝ) + β₁)) =
        projXY (plCurve (F₁'.getD c₂ []) ((k₂₀ : ℝ) + β₂)) →
      let p₁ := projXY ((F₁'.getD c₁ []).getD k₁₀ 0)
      let q₁ := projXY ((F₁'.getD c₁ []).getD ((k₁₀ + 1) % (F₁'.getD c₁ []).length) 0)
      let p₂ := projXY ((F₁'.getD c₂ []).getD k₂₀ 0)
      let q₂ := projXY ((F₁'.getD c₂ []).getD ((k₂₀ + 1) % (F₁'.getD c₂ []).length) 0)
      let pt := projXY (plCurve (F₁'.getD c₁ []) ((k₁₀ : ℝ) + β₁))
      (q₁ - p₁).1 * (q₂ - p₂).2 - (q₁ - p₁).2 * (q₂ - p₂).1 ≠ 0 ∧
      (∀ α₃ : ℝ, pt ≠ (1 - α₃) • a' + α₃ • b_star) ∧
      (∀ α₃ : ℝ, pt ≠ (1 - α₃) • b_star + α₃ • c') ∧
      (∀ (i₃ : Fin F₂'.length) (s₃ : ℝ),
        s₃ ∈ Set.Ico (0 : ℝ) ((F₂'[i₃.val]'i₃.isLt).length : ℝ) →
        projXY (plCurve (F₂'[i₃.val]'i₃.isLt) s₃) = pt →
        (i₃.val = c₁ ∧ s₃ = ((shiftIdx c₁ k₁₀ : ℕ) : ℝ) + β₁) ∨
        (i₃.val = c₂ ∧ s₃ = ((shiftIdx c₂ k₂₀ : ℕ) : ℝ) + β₂)) := by
    intro c₁ c₂ hc₁ hc₂ k₁₀ k₂₀ hk₁₀ hk₂₀ hne₁ hne₂ β₁ β₂ hβ₁ hβ₂ hne_s hxy_k p₁ q₁ p₂ q₂ pt
    have hk₁₀' : k₁₀ < (F₁'[c₁]'hc₁).length := by rwa [← getD_nil_eq F₁' c₁ hc₁]
    have hk₂₀' : k₂₀ < (F₁'[c₂]'hc₂).length := by rwa [← getD_nil_eq F₁' c₂ hc₂]
    have hs₁_Ioo : (k₁₀ : ℝ) + β₁ ∈ Set.Ioo (k₁₀ : ℝ) ((k₁₀ : ℝ) + 1) :=
      ⟨by linarith [hβ₁.1], by linarith [hβ₁.2]⟩
    have hs₂_Ioo : (k₂₀ : ℝ) + β₂ ∈ Set.Ioo (k₂₀ : ℝ) ((k₂₀ : ℝ) + 1) :=
      ⟨by linarith [hβ₂.1], by linarith [hβ₂.2]⟩
    have hxy_fin : projXY (plCurve (F₁'[c₁]'hc₁) ((k₁₀ : ℝ) + β₁)) =
        projXY (plCurve (F₁'[c₂]'hc₂) ((k₂₀ : ℝ) + β₂)) := by
      simpa only [getD_nil_eq F₁' c₁ hc₁, getD_nil_eq F₁' c₂ hc₂] using hxy_k
    obtain ⟨hdet12, huniq₁⟩ := hTrans₁ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁₀, hk₁₀'⟩ ⟨k₂₀, hk₂₀'⟩
      ((k₁₀ : ℝ) + β₁) hs₁_Ioo ((k₂₀ : ℝ) + β₂) hs₂_Ioo hne_s hxy_fin
    have hdet12' : (q₁ - p₁).1 * (q₂ - p₂).2 - (q₁ - p₁).2 * (q₂ - p₂).1 ≠ 0 := by
      simpa only [p₁, q₁, p₂, q₂, getD_nil_eq F₁' c₁ hc₁, getD_nil_eq F₁' c₂ hc₂,
        getElem_eq_getD_zero] using hdet12
    have h1_c₁ : 1 ≤ (F₁'.getD c₁ []).length := by
      rw [getD_nil_eq F₁' c₁ hc₁]; exact h1_F₁' _ (List.getElem_mem hc₁)
    have h1_c₂ : 1 ≤ (F₁'.getD c₂ []).length := by
      rw [getD_nil_eq F₁' c₂ hc₂]; exact h1_F₁' _ (List.getElem_mem hc₂)
    have hpt1 : pt = (1 - β₁) • p₁ + β₁ • q₁ :=
      plCurve_seg_xy (F₁'.getD c₁ []) h1_c₁ k₁₀ hk₁₀ β₁ ⟨hβ₁.1.le, hβ₁.2⟩
    have hpt2 : pt = (1 - β₂) • p₂ + β₂ • q₂ := by
      dsimp [pt]; rw [hxy_k]
      exact plCurve_seg_xy (F₁'.getD c₂ []) h1_c₂ k₂₀ hk₂₀ β₂ ⟨hβ₂.1.le, hβ₂.2⟩
    let x_cr := cramerPt2D (p₁, q₁) (p₂, q₂)
    have hpt_xcr : pt = x_cr := by
      rw [hpt1]
      exact cramer_eq_2D p₁ q₁ p₂ q₂ β₁ β₂ hdet12' (hpt1.symm.trans hpt2)
    have hxcr_mem : x_cr ∈ crossings2D := by
      simp only [crossings2D, List.mem_flatMap, List.mem_map]
      exact ⟨(p₁, q₁), mem_edges2D c₁ hc₁ k₁₀ hk₁₀, (p₂, q₂), mem_edges2D c₂ hc₂ k₂₀ hk₂₀, rfl⟩
    have hs₁_Ico₁ : (k₁₀ : ℝ) + β₁ ∈ Set.Ico (0 : ℝ) ((F₁'[c₁]'hc₁).length : ℝ) := by
      have hk1 : (k₁₀ : ℝ) + 1 ≤ ((F₁'[c₁]'hc₁).length : ℝ) := by exact_mod_cast hk₁₀'
      exact ⟨by have := Nat.cast_nonneg (α := ℝ) k₁₀; linarith [hβ₁.1], by linarith [hβ₁.2]⟩
    have hpt_ne_a : x_cr ≠ a' := by
      intro heq
      have hm' : m < (F₁'[i'.val]'i'.isLt).length := by
        rw [← getD_nil_eq F₁' i'.val i'.isLt]; exact hBase₁.1
      have hva : projXY ((F₁'[i'.val]'i'.isLt)[m]'hm') =
          projXY (plCurve (F₁'[c₁]'hc₁) ((k₁₀ : ℝ) + β₁)) := by
        rw [vert_fin_eq F₁' i'.val i'.isLt ⟨m, hm'⟩, hBase₁.2.2.1, ← getD_nil_eq F₁' c₁ hc₁]
        exact (hpt_xcr.trans heq).symm
      obtain ⟨_, hs_eq⟩ := hVertAvoid₁ i' ⟨m, hm'⟩ ⟨c₁, hc₁⟩ ((k₁₀ : ℝ) + β₁) hs₁_Ico₁ hva
      have hs_eq' : (k₁₀ : ℝ) + β₁ = (m : ℝ) + 0 := by have h := hs_eq; dsimp at h; linarith
      obtain ⟨_, hβ0⟩ := nat_add_frac_inj ⟨hβ₁.1.le, hβ₁.2⟩ ⟨le_rfl, zero_lt_one⟩ hs_eq'
      linarith [hβ₁.1]
    have hpt_ne_c : x_cr ≠ c' := by
      intro heq
      have hm1' : m + 1 < (F₁'[i'.val]'i'.isLt).length := by
        rw [← getD_nil_eq F₁' i'.val i'.isLt]; exact hBase₁.2.1
      have hvc : projXY ((F₁'[i'.val]'i'.isLt)[m + 1]'hm1') =
          projXY (plCurve (F₁'[c₁]'hc₁) ((k₁₀ : ℝ) + β₁)) := by
        rw [vert_fin_eq F₁' i'.val i'.isLt ⟨m + 1, hm1'⟩, hBase₁.2.2.2.2, ← getD_nil_eq F₁' c₁ hc₁]
        exact (hpt_xcr.trans heq).symm
      obtain ⟨_, hs_eq⟩ := hVertAvoid₁ i' ⟨m + 1, hm1'⟩ ⟨c₁, hc₁⟩ ((k₁₀ : ℝ) + β₁) hs₁_Ico₁ hvc
      have hs_eq' : (k₁₀ : ℝ) + β₁ = ((m + 1 : ℕ) : ℝ) + 0 := by
        have h := hs_eq; dsimp at h; rw [h, add_zero]
      obtain ⟨_, hβ0⟩ := nat_add_frac_inj ⟨hβ₁.1.le, hβ₁.2⟩ ⟨le_rfl, zero_lt_one⟩ hs_eq'
      linarith [hβ₁.1]
    have hnot_ab : ∀ α₃ : ℝ, pt ≠ (1 - α₃) • a' + α₃ • b_star := by
      intro α₃ heq
      rw [hpt_xcr] at heq
      have hdet0 := det_zero_of_on_seg_left a' b_star x_cr α₃ heq
      have hne0 : x_cr - a' ≠ (0, 0) := fun h0 => hpt_ne_a (Prod.ext
        (by have := congrArg Prod.fst h0; simp at this; linarith)
        (by have := congrArg Prod.snd h0; simp at this; linarith))
      have hmem_l : (a', x_cr - a') ∈ lines := by
        simp only [lines, List.mem_append, List.mem_map]
        left; right
        exact ⟨x_cr, hxcr_mem, rfl⟩
      exact hAvoidLines _ hmem_l hne0 hdet0
    have hnot_bc : ∀ α₃ : ℝ, pt ≠ (1 - α₃) • b_star + α₃ • c' := by
      intro α₃ heq
      rw [hpt_xcr] at heq
      have hdet0 := det_zero_of_on_seg_right b_star c' x_cr α₃ heq
      have hne0 : x_cr - c' ≠ (0, 0) := fun h0 => hpt_ne_c (Prod.ext
        (by have := congrArg Prod.fst h0; simp at this; linarith)
        (by have := congrArg Prod.snd h0; simp at this; linarith))
      have hmem_l : (c', x_cr - c') ∈ lines := by
        simp only [lines, List.mem_append, List.mem_map]
        right
        exact ⟨x_cr, hxcr_mem, rfl⟩
      exact hAvoidLines _ hmem_l hne0 hdet0
    refine ⟨hdet12', hnot_ab, hnot_bc, ?_⟩
    intro i₃ s₃ hs₃ hxy₃
    have hs₃_getD : s₃ ∈ Set.Ico (0 : ℝ) ((F₂'.getD i₃.val []).length : ℝ) := by
      rwa [getD_nil_eq F₂' i₃.val i₃.isLt]
    obtain ⟨k₃, hk₃, α₃, hα₃, rfl⟩ := Ico_decomp (F₂'.getD i₃.val []).length hs₃_getD
    have hc₁₂ : c₁ < F₂'.length := by omega
    obtain ⟨hk₁', _, _, _, _, hpl₁_eq⟩ := kept_edge_spec c₁ hc₁ k₁₀ hk₁₀ hne₁
    have hα₃_ne0 : α₃ ≠ 0 := by
      intro h0
      subst h0
      have hk₃' : k₃ < (F₂'[i₃.val]'i₃.isLt).length := by rwa [← getD_nil_eq F₂' i₃.val i₃.isLt]
      have hpl_k₃ : projXY (plCurve (F₂'[i₃.val]'i₃.isLt) ((k₃ : ℝ) + 0)) =
          projXY ((F₂'[i₃.val]'i₃.isLt)[k₃]'hk₃') := by
        rw [plCurve_fin_xy F₂' h1_F₂' i₃.val i₃.isLt k₃ hk₃ 0 ⟨le_rfl, zero_lt_one⟩,
            vert_fin_eq F₂' i₃.val i₃.isLt ⟨k₃, hk₃'⟩]
        simp
      have hs₁₂_Ico : ((shiftIdx c₁ k₁₀ : ℕ) : ℝ) + β₁ ∈
          Set.Ico (0 : ℝ) ((F₂'[c₁]'hc₁₂).length : ℝ) := by
        rw [← getD_nil_eq F₂' c₁ hc₁₂]
        have hk1 : ((shiftIdx c₁ k₁₀ : ℕ) : ℝ) + 1 ≤ ((F₂'.getD c₁ []).length : ℝ) := by
          exact_mod_cast hk₁'
        exact ⟨by have := Nat.cast_nonneg (α := ℝ) (shiftIdx c₁ k₁₀); linarith [hβ₁.1],
               by linarith [hβ₁.2]⟩
      have hxy_v : projXY ((F₂'[i₃.val]'i₃.isLt)[k₃]'hk₃') =
          projXY (plCurve (F₂'[c₁]'hc₁₂) (((shiftIdx c₁ k₁₀ : ℕ) : ℝ) + β₁)) := by
        rw [← hpl_k₃, hxy₃, ← getD_nil_eq F₂' c₁ hc₁₂, hpl₁_eq β₁ ⟨hβ₁.1.le, hβ₁.2⟩]
      obtain ⟨_, hs_eq⟩ := hVertAvoid₂ i₃ ⟨k₃, hk₃'⟩ ⟨c₁, hc₁₂⟩ _ hs₁₂_Ico hxy_v
      have hs_eq' : ((shiftIdx c₁ k₁₀ : ℕ) : ℝ) + β₁ = (k₃ : ℝ) + 0 := by
        have h := hs_eq; dsimp at h; rw [h, add_zero]
      obtain ⟨_, hβ0⟩ := nat_add_frac_inj ⟨hβ₁.1.le, hβ₁.2⟩ ⟨le_rfl, zero_lt_one⟩ hs_eq'
      linarith [hβ₁.1]
    rcases edge_cases i₃.val i₃.isLt k₃ hk₃ with ⟨hi₃_eq, hk₃_eq⟩ | ⟨hi₃_eq, hk₃_eq⟩ | ⟨k₃₀, hk₃₀, hne₃, hk₃_eq⟩
    · exfalso
      rw [plCurve_fin_xy F₂' h1_F₂' i₃.val i₃.isLt k₃ hk₃ α₃ hα₃,
          hi₃_eq, hk₃_eq, hNew₂.2.2.1, hNew₂.2.2.2.1] at hxy₃
      exact hnot_ab α₃ hxy₃.symm
    · exfalso
      rw [plCurve_fin_xy F₂' h1_F₂' i₃.val i₃.isLt k₃ hk₃ α₃ hα₃,
          hi₃_eq, hk₃_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2] at hxy₃
      exact hnot_bc α₃ hxy₃.symm
    · have hi₃₁ : i₃.val < F₁'.length := by have := i₃.isLt; omega
      obtain ⟨_, _, _, _, _, hpl₃_eq⟩ := kept_edge_spec i₃.val hi₃₁ k₃₀ hk₃₀ hne₃
      rw [← getD_nil_eq F₂' i₃.val i₃.isLt, hk₃_eq, hpl₃_eq α₃ hα₃] at hxy₃
      have hs₃₁_Ico : (k₃₀ : ℝ) + α₃ ∈ Set.Ico (0 : ℝ) ((F₁'[i₃.val]'hi₃₁).length : ℝ) := by
        rw [← getD_nil_eq F₁' i₃.val hi₃₁]
        have hk1 : (k₃₀ : ℝ) + 1 ≤ ((F₁'.getD i₃.val []).length : ℝ) := by exact_mod_cast hk₃₀
        exact ⟨by have := Nat.cast_nonneg (α := ℝ) k₃₀; linarith [hα₃.1], by linarith [hα₃.2]⟩
      have hxy₃_fin : projXY (plCurve (F₁'[i₃.val]'hi₃₁) ((k₃₀ : ℝ) + α₃)) =
          projXY (plCurve (F₁'[c₁]'hc₁) ((k₁₀ : ℝ) + β₁)) := by
        dsimp [pt] at hxy₃
        simpa only [getD_nil_eq F₁' i₃.val hi₃₁, getD_nil_eq F₁' c₁ hc₁] using hxy₃
      rcases huniq₁ ⟨i₃.val, hi₃₁⟩ ((k₃₀ : ℝ) + α₃) hs₃₁_Ico hxy₃_fin with
        ⟨hi_eq, hs_eq⟩ | ⟨hi_eq, hs_eq⟩
      · left
        have hi_val : i₃.val = c₁ := congrArg (@Fin.val F₁'.length) hi_eq
        obtain ⟨hk_eq, hα_eq⟩ := nat_add_frac_inj hα₃ ⟨hβ₁.1.le, hβ₁.2⟩ hs_eq
        exact ⟨hi_val, by rw [hk₃_eq, hi_val, hk_eq, hα_eq]⟩
      · right
        have hi_val : i₃.val = c₂ := congrArg (@Fin.val F₁'.length) hi_eq
        obtain ⟨hk_eq, hα_eq⟩ := nat_add_frac_inj hα₃ ⟨hβ₂.1.le, hβ₂.2⟩ hs_eq
        exact ⟨hi_val, by rw [hk₃_eq, hi_val, hk_eq, hα_eq]⟩

  
  have new_kept_spec : ∀ (iN iK : Fin F₂'.length)
      (kN : Fin (F₂'[iN.val]'iN.isLt).length) (kK : Fin (F₂'[iK.val]'iK.isLt).length)
      (sN : ℝ) (hsN : sN ∈ Set.Ioo (kN.val : ℝ) ((kN.val : ℝ) + 1))
      (sK : ℝ) (hsK : sK ∈ Set.Ioo (kK.val : ℝ) ((kK.val : ℝ) + 1))
      (kK₀ : ℕ) (hkK₀ : kK₀ < (F₁'.getD iK.val []).length)
      (hneK : (iK.val, kK₀) ≠ (i'.val, m))
      (hkK_eq : kK.val = shiftIdx iK.val kK₀),
      ((iN.val = i'.val ∧ kN.val = m) ∨ (iN.val = i'.val ∧ kN.val = m + 1)) →
      projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) =
        projXY (plCurve (F₂'[iK.val]'iK.isLt) sK) →
      let PN := F₂'[iN.val]'iN.isLt
      let PK := F₂'[iK.val]'iK.isLt
      let dN := projXY (PN[(kN.val + 1) % PN.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kN.isLt))) -
                projXY (PN[kN.val]'kN.isLt)
      let dK := projXY (PK[(kK.val + 1) % PK.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kK.isLt))) -
                projXY (PK[kK.val]'kK.isLt)
      dN.1 * dK.2 - dN.2 * dK.1 ≠ 0 ∧
      dK.1 * dN.2 - dK.2 * dN.1 ≠ 0 ∧
      (∀ i₃ : Fin F₂'.length, ∀ s₃ ∈ Set.Ico (0 : ℝ) ((F₂'[i₃.val]'i₃.isLt).length : ℝ),
        projXY (plCurve (F₂'[i₃.val]'i₃.isLt) s₃) =
          projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) →
        (i₃ = iN ∧ s₃ = sN) ∨ (i₃ = iK ∧ s₃ = sK)) := by
    intro iN iK kN kK sN hsN sK hsK kK₀ hkK₀ hneK hkK_eq hNewN hxyNK PN PK dN dK
    have hiK₁ : iK.val < F₁'.length := by have := iK.isLt; omega
    obtain ⟨_, _, _, hstartK, hendK, hplK_eq⟩ := kept_edge_spec iK.val hiK₁ kK₀ hkK₀ hneK
    let pK := projXY ((F₁'.getD iK.val []).getD kK₀ 0)
    let qK := projXY ((F₁'.getD iK.val []).getD ((kK₀ + 1) % (F₁'.getD iK.val []).length) 0)
    have hdK_eq : dK = qK - pK := by
      change projXY ((F₂'[iK.val]'iK.isLt)[(kK.val + 1) % (F₂'[iK.val]'iK.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kK.isLt))) -
        projXY ((F₂'[iK.val]'iK.isLt)[kK.val]'kK.isLt) = qK - pK
      rw [edge_dir_fin F₂' iK.val iK.isLt kK, hkK_eq, hstartK, hendK]
    have hmem_eK : (pK, qK) ∈ edges2D := mem_edges2D iK.val hiK₁ kK₀ hkK₀
    have hqK_ne : qK ≠ pK := hNonVert₁_getD iK.val hiK₁ kK₀ hkK₀
    have hdK_ne0 : qK - pK ≠ (0, 0) := fun h0 => hqK_ne (Prod.ext
      (by have := congrArg Prod.fst h0; simp at this; linarith)
      (by have := congrArg Prod.snd h0; simp at this; linarith))
    have hpar_a : det2D (qK - pK) (b_star - a') ≠ 0 := by
      apply hAvoidLines (a', qK - pK) _ hdK_ne0
      simp only [lines, List.mem_append, List.mem_map]
      left; left; left; right
      exact ⟨(pK, qK), hmem_eK, rfl⟩
    have hpar_c : det2D (qK - pK) (b_star - c') ≠ 0 := by
      apply hAvoidLines (c', qK - pK) _ hdK_ne0
      simp only [lines, List.mem_append, List.mem_map]
      left; left; right
      exact ⟨(pK, qK), hmem_eK, rfl⟩
    have htrans_both : dN.1 * dK.2 - dN.2 * dK.1 ≠ 0 ∧ dK.1 * dN.2 - dK.2 * dN.1 ≠ 0 := by
      rw [hdK_eq]
      rcases hNewN with ⟨hiN_eq, hkN_eq⟩ | ⟨hiN_eq, hkN_eq⟩
      · have hdN_eq : dN = b_star - a' := by
          change projXY ((F₂'[iN.val]'iN.isLt)[(kN.val + 1) % (F₂'[iN.val]'iN.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kN.isLt))) -
            projXY ((F₂'[iN.val]'iN.isLt)[kN.val]'kN.isLt) = b_star - a'
          rw [edge_dir_fin F₂' iN.val iN.isLt kN, hkN_eq, hiN_eq, hNew₂.2.2.1, hNew₂.2.2.2.1]
        rw [hdN_eq]
        constructor
        · intro h0; apply hpar_a; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub] at h0 ⊢; linarith
        · exact hpar_a
      · have hdN_eq : dN = c' - b_star := by
          change projXY ((F₂'[iN.val]'iN.isLt)[(kN.val + 1) % (F₂'[iN.val]'iN.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kN.isLt))) -
            projXY ((F₂'[iN.val]'iN.isLt)[kN.val]'kN.isLt) = c' - b_star
          rw [edge_dir_fin F₂' iN.val iN.isLt kN, hkN_eq, hiN_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2]
        rw [hdN_eq]
        constructor
        · intro h0; apply hpar_c; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub] at h0 ⊢; linarith
        · intro h0; apply hpar_c; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub] at h0 ⊢; linarith
    refine ⟨htrans_both.1, htrans_both.2, ?_⟩
    intro i₃ s₃ hs₃ hxy₃
    let αN := sN - (kN.val : ℝ)
    have hαN : αN ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [αN]; linarith [hsN.1], by dsimp [αN]; linarith [hsN.2]⟩
    have hsN_eq : sN = (kN.val : ℝ) + αN := by dsimp [αN]; ring
    let αK := sK - (kK.val : ℝ)
    have hαK : αK ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [αK]; linarith [hsK.1], by dsimp [αK]; linarith [hsK.2]⟩
    have hsK_eq : sK = (kK.val : ℝ) + αK := by dsimp [αK]; ring
    have hs₃_getD : s₃ ∈ Set.Ico (0 : ℝ) ((F₂'.getD i₃.val []).length : ℝ) := by
      rwa [getD_nil_eq F₂' i₃.val i₃.isLt]
    obtain ⟨k₃, hk₃, α₃, hα₃, rfl⟩ := Ico_decomp (F₂'.getD i₃.val []).length hs₃_getD
    have hkN_getD : kN.val < (F₂'.getD iN.val []).length := by
      rw [getD_nil_eq F₂' iN.val iN.isLt]; exact kN.isLt
    have hsN_Ico : sN ∈ Set.Ico (0 : ℝ) ((F₂'[iN.val]'iN.isLt).length : ℝ) := by
      have hk1 : (kN.val : ℝ) + 1 ≤ ((F₂'[iN.val]'iN.isLt).length : ℝ) := by exact_mod_cast kN.isLt
      exact ⟨by have := Nat.cast_nonneg (α := ℝ) kN.val; linarith [hsN.1], by linarith [hsN.2]⟩
    have hα₃_pos : 0 < α₃ := by
      rcases eq_or_lt_of_le hα₃.1 with h0 | hpos
      · exfalso
        subst h0
        have hk₃' : k₃ < (F₂'[i₃.val]'i₃.isLt).length := by rwa [← getD_nil_eq F₂' i₃.val i₃.isLt]
        have hpl_k₃ : projXY (plCurve (F₂'[i₃.val]'i₃.isLt) ((k₃ : ℝ) + 0)) =
            projXY ((F₂'[i₃.val]'i₃.isLt)[k₃]'hk₃') := by
          rw [plCurve_fin_xy F₂' h1_F₂' i₃.val i₃.isLt k₃ hk₃ 0 ⟨le_rfl, zero_lt_one⟩,
              vert_fin_eq F₂' i₃.val i₃.isLt ⟨k₃, hk₃'⟩]
          simp
        rw [hpl_k₃] at hxy₃
        obtain ⟨_, hs_eq⟩ := hVertAvoid₂ i₃ ⟨k₃, hk₃'⟩ iN sN hsN_Ico hxy₃
        have hs_eq' : (kN.val : ℝ) + αN = (k₃ : ℝ) + 0 := by
          rw [← hsN_eq, hs_eq, add_zero]
        obtain ⟨_, hαN0⟩ := nat_add_frac_inj ⟨hαN.1.le, hαN.2⟩ ⟨le_rfl, zero_lt_one⟩ hs_eq'
        linarith [hαN.1]
      · exact hpos
    rcases edge_cases i₃.val i₃.isLt k₃ hk₃ with ⟨hi₃_eq, hk₃_eq⟩ | ⟨hi₃_eq, hk₃_eq⟩ | ⟨k₃₀, hk₃₀, hne₃, hk₃_eq⟩
    · 
      have hpl₃ : projXY (plCurve (F₂'[i₃.val]'i₃.isLt) ((k₃ : ℝ) + α₃)) =
          (1 - α₃) • a' + α₃ • b_star := by
        rw [plCurve_fin_xy F₂' h1_F₂' i₃.val i₃.isLt k₃ hk₃ α₃ hα₃,
            hk₃_eq, hi₃_eq, hNew₂.2.2.1, hNew₂.2.2.2.1]
      rcases hNewN with ⟨hiN_eq, hkN_eq⟩ | ⟨hiN_eq, hkN_eq⟩
      · left
        have hplN : projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) =
            (1 - αN) • a' + αN • b_star := by
          rw [hsN_eq, plCurve_fin_xy F₂' h1_F₂' iN.val iN.isLt kN.val hkN_getD αN ⟨hαN.1.le, hαN.2⟩,
              hkN_eq, hiN_eq, hNew₂.2.2.1, hNew₂.2.2.2.1]
        rw [hpl₃, hplN] at hxy₃
        have hα_eq := seg_inj_2D hb_ne_a.symm hxy₃
        exact ⟨Fin.ext (hi₃_eq.trans hiN_eq.symm), by rw [hsN_eq, hk₃_eq, hkN_eq, hα_eq]⟩
      · exfalso
        have hplN : projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) =
            (1 - αN) • b_star + αN • c' := by
          rw [hsN_eq, plCurve_fin_xy F₂' h1_F₂' iN.val iN.isLt kN.val hkN_getD αN ⟨hαN.1.le, hαN.2⟩,
              hkN_eq, hiN_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2]
        rw [hpl₃, hplN] at hxy₃
        exact wedge_disj_2D hTri hα₃.2 hxy₃
    · 
      have hpl₃ : projXY (plCurve (F₂'[i₃.val]'i₃.isLt) ((k₃ : ℝ) + α₃)) =
          (1 - α₃) • b_star + α₃ • c' := by
        rw [plCurve_fin_xy F₂' h1_F₂' i₃.val i₃.isLt k₃ hk₃ α₃ hα₃,
            hk₃_eq, hi₃_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2]
      rcases hNewN with ⟨hiN_eq, hkN_eq⟩ | ⟨hiN_eq, hkN_eq⟩
      · exfalso
        have hplN : projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) =
            (1 - αN) • a' + αN • b_star := by
          rw [hsN_eq, plCurve_fin_xy F₂' h1_F₂' iN.val iN.isLt kN.val hkN_getD αN ⟨hαN.1.le, hαN.2⟩,
              hkN_eq, hiN_eq, hNew₂.2.2.1, hNew₂.2.2.2.1]
        rw [hpl₃, hplN] at hxy₃
        exact wedge_disj_2D hTri hαN.2 hxy₃.symm
      · left
        have hplN : projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) =
            (1 - αN) • b_star + αN • c' := by
          rw [hsN_eq, plCurve_fin_xy F₂' h1_F₂' iN.val iN.isLt kN.val hkN_getD αN ⟨hαN.1.le, hαN.2⟩,
              hkN_eq, hiN_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2]
        rw [hpl₃, hplN] at hxy₃
        have hα_eq := seg_inj_2D hc_ne_b.symm hxy₃
        exact ⟨Fin.ext (hi₃_eq.trans hiN_eq.symm), by rw [hsN_eq, hk₃_eq, hkN_eq, hα_eq]⟩
    · 
      right
      have hi₃₁ : i₃.val < F₁'.length := by have := i₃.isLt; omega
      obtain ⟨_, _, _, _, _, hpl₃_eq⟩ := kept_edge_spec i₃.val hi₃₁ k₃₀ hk₃₀ hne₃
      by_cases hsame : (iK.val, (kK₀ : ℝ) + αK) = (i₃.val, (k₃₀ : ℝ) + α₃)
      · have hi_eq : iK.val = i₃.val := (Prod.mk.inj hsame).1
        obtain ⟨hk₀_eq, hα_eq⟩ := nat_add_frac_inj ⟨hαK.1.le, hαK.2⟩ hα₃ (Prod.mk.inj hsame).2
        exact ⟨Fin.ext hi_eq.symm,
          by rw [hsK_eq, hk₃_eq, hkK_eq, hi_eq, hk₀_eq, hα_eq]⟩
      · exfalso
        have hxy_k_pair : projXY (plCurve (F₁'.getD iK.val []) ((kK₀ : ℝ) + αK)) =
            projXY (plCurve (F₁'.getD i₃.val []) ((k₃₀ : ℝ) + α₃)) := by
          rw [← hplK_eq αK ⟨hαK.1.le, hαK.2⟩, ← hpl₃_eq α₃ hα₃,
              getD_nil_eq F₂' iK.val iK.isLt, getD_nil_eq F₂' i₃.val i₃.isLt,
              ← hkK_eq, ← hsK_eq, ← hxyNK, ← hk₃_eq, hxy₃]
        obtain ⟨_, hnot_ab, hnot_bc, _⟩ := kept_pair_spec iK.val i₃.val hiK₁ hi₃₁ kK₀ k₃₀ hkK₀ hk₃₀
          hneK hne₃ αK α₃ hαK ⟨hα₃_pos, hα₃.2⟩ hsame hxy_k_pair
        have hpt_eq : projXY (plCurve (F₁'.getD iK.val []) ((kK₀ : ℝ) + αK)) =
            projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) := by
          rw [← hplK_eq αK ⟨hαK.1.le, hαK.2⟩, getD_nil_eq F₂' iK.val iK.isLt,
              ← hkK_eq, ← hsK_eq, ← hxyNK]
        rcases hNewN with ⟨hiN_eq, hkN_eq⟩ | ⟨hiN_eq, hkN_eq⟩
        · have hplN : projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) =
              (1 - αN) • a' + αN • b_star := by
            rw [hsN_eq, plCurve_fin_xy F₂' h1_F₂' iN.val iN.isLt kN.val hkN_getD αN ⟨hαN.1.le, hαN.2⟩,
                hkN_eq, hiN_eq, hNew₂.2.2.1, hNew₂.2.2.2.1]
          exact hnot_ab αN (hpt_eq.trans hplN)
        · have hplN : projXY (plCurve (F₂'[iN.val]'iN.isLt) sN) =
              (1 - αN) • b_star + αN • c' := by
            rw [hsN_eq, plCurve_fin_xy F₂' h1_F₂' iN.val iN.isLt kN.val hkN_getD αN ⟨hαN.1.le, hαN.2⟩,
                hkN_eq, hiN_eq, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2]
          exact hnot_bc αN (hpt_eq.trans hplN)

  
  have hReg₂ : IsRegularPolygonalLink F₂' := by
    refine ⟨hEmb₂ B_star hB_dist, hNonVert₂, hVertAvoid₂, ?_⟩
    intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne_s hxy12
    have hk₁_getD : k₁.val < (F₂'.getD i₁.val []).length := by
      rw [getD_nil_eq F₂' i₁.val i₁.isLt]; exact k₁.isLt
    have hk₂_getD : k₂.val < (F₂'.getD i₂.val []).length := by
      rw [getD_nil_eq F₂' i₂.val i₂.isLt]; exact k₂.isLt
    let α₁ := s₁ - (k₁.val : ℝ)
    have hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α₁]; linarith [hs₁.1], by dsimp [α₁]; linarith [hs₁.2]⟩
    have hs₁_eq : s₁ = (k₁.val : ℝ) + α₁ := by dsimp [α₁]; ring
    let α₂ := s₂ - (k₂.val : ℝ)
    have hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α₂]; linarith [hs₂.1], by dsimp [α₂]; linarith [hs₂.2]⟩
    have hs₂_eq : s₂ = (k₂.val : ℝ) + α₂ := by dsimp [α₂]; ring

    have hne_edge : (i₁.val, k₁.val) ≠ (i₂.val, k₂.val) := by
      intro heq
      have hi_eq : i₁ = i₂ := Fin.ext (Prod.mk.inj heq).1
      subst hi_eq
      have hk_eq : k₁ = k₂ := Fin.ext (Prod.mk.inj heq).2
      subst hk_eq
      have hnv' := hNonVert₂_getD i₁.val i₁.isLt k₁.val hk₁_getD
      have hxy' := hxy12
      rw [hs₁_eq, hs₂_eq,
          plCurve_fin_xy F₂' h1_F₂' i₁.val i₁.isLt k₁.val hk₁_getD α₁ ⟨hα₁.1.le, hα₁.2⟩,
          plCurve_fin_xy F₂' h1_F₂' i₁.val i₁.isLt k₁.val hk₁_getD α₂ ⟨hα₂.1.le, hα₂.2⟩] at hxy'
      have hα_eq := seg_inj_2D hnv'.symm hxy'
      exact hne_s (Prod.ext rfl (by rw [hs₁_eq, hs₂_eq, hα_eq]))

    rcases edge_cases i₁.val i₁.isLt k₁.val hk₁_getD with
      hN1_m | hN1_m1 | ⟨k₁₀, hk₁₀, hne₁, hk₁_eq⟩
    · 
      rcases edge_cases i₂.val i₂.isLt k₂.val hk₂_getD with
        hN2_m | hN2_m1 | ⟨k₂₀, hk₂₀, hne₂, hk₂_eq⟩
      · exfalso; exact hne_edge (Prod.ext (hN1_m.1.trans hN2_m.1.symm) (hN1_m.2.trans hN2_m.2.symm))
      · exfalso
        have hxy' := hxy12
        rw [hs₁_eq, hs₂_eq,
            plCurve_fin_xy F₂' h1_F₂' i₁.val i₁.isLt k₁.val hk₁_getD α₁ ⟨hα₁.1.le, hα₁.2⟩,
            plCurve_fin_xy F₂' h1_F₂' i₂.val i₂.isLt k₂.val hk₂_getD α₂ ⟨hα₂.1.le, hα₂.2⟩,
            hN1_m.2, hN1_m.1, hN2_m1.2, hN2_m1.1,
            hNew₂.2.2.1, hNew₂.2.2.2.1, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2] at hxy'
        exact wedge_disj_2D hTri hα₁.2 hxy'
      · obtain ⟨hd12, _, h3⟩ := new_kept_spec i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ k₂₀ hk₂₀ hne₂ hk₂_eq (Or.inl hN1_m) hxy12
        exact ⟨hd12, h3⟩
    · 
      rcases edge_cases i₂.val i₂.isLt k₂.val hk₂_getD with
        hN2_m | hN2_m1 | ⟨k₂₀, hk₂₀, hne₂, hk₂_eq⟩
      · exfalso
        have hxy' := hxy12
        rw [hs₁_eq, hs₂_eq,
            plCurve_fin_xy F₂' h1_F₂' i₁.val i₁.isLt k₁.val hk₁_getD α₁ ⟨hα₁.1.le, hα₁.2⟩,
            plCurve_fin_xy F₂' h1_F₂' i₂.val i₂.isLt k₂.val hk₂_getD α₂ ⟨hα₂.1.le, hα₂.2⟩,
            hN1_m1.2, hN1_m1.1, hN2_m.2, hN2_m.1,
            hNew₂.2.2.1, hNew₂.2.2.2.1, hNew₂.2.2.2.2.1, hNew₂.2.2.2.2.2] at hxy'
        exact wedge_disj_2D hTri hα₂.2 hxy'.symm
      · exfalso; exact hne_edge (Prod.ext (hN1_m1.1.trans hN2_m1.1.symm) (hN1_m1.2.trans hN2_m1.2.symm))
      · obtain ⟨hd12, _, h3⟩ := new_kept_spec i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ k₂₀ hk₂₀ hne₂ hk₂_eq (Or.inr hN1_m1) hxy12
        exact ⟨hd12, h3⟩
    · 
      rcases edge_cases i₂.val i₂.isLt k₂.val hk₂_getD with
        hN2_m | hN2_m1 | ⟨k₂₀, hk₂₀, hne₂, hk₂_eq⟩
      · obtain ⟨_, hd12, h3⟩ := new_kept_spec i₂ i₁ k₂ k₁ s₂ hs₂ s₁ hs₁ k₁₀ hk₁₀ hne₁ hk₁_eq (Or.inl hN2_m) hxy12.symm
        refine ⟨hd12, ?_⟩
        intro i₃ s₃ hs₃ hxy₃
        rcases h3 i₃ s₃ hs₃ (hxy₃.trans hxy12) with h | h
        · exact Or.inr h
        · exact Or.inl h
      · obtain ⟨_, hd12, h3⟩ := new_kept_spec i₂ i₁ k₂ k₁ s₂ hs₂ s₁ hs₁ k₁₀ hk₁₀ hne₁ hk₁_eq (Or.inr hN2_m1) hxy12.symm
        refine ⟨hd12, ?_⟩
        intro i₃ s₃ hs₃ hxy₃
        rcases h3 i₃ s₃ hs₃ (hxy₃.trans hxy12) with h | h
        · exact Or.inr h
        · exact Or.inl h
      · 
        have hi₁₁ : i₁.val < F₁'.length := by have := i₁.isLt; omega
        have hi₂₁ : i₂.val < F₁'.length := by have := i₂.isLt; omega
        obtain ⟨_, _, _, hstart₁, hend₁, hpl₁_eq⟩ := kept_edge_spec i₁.val hi₁₁ k₁₀ hk₁₀ hne₁
        obtain ⟨_, _, _, hstart₂, hend₂, hpl₂_eq⟩ := kept_edge_spec i₂.val hi₂₁ k₂₀ hk₂₀ hne₂
        have hne_s₁ : (i₁.val, (k₁₀ : ℝ) + α₁) ≠ (i₂.val, (k₂₀ : ℝ) + α₂) := by
          intro heq
          have hi_val : i₁.val = i₂.val := (Prod.mk.inj heq).1
          obtain ⟨hk₀_eq, hα_eq⟩ := nat_add_frac_inj ⟨hα₁.1.le, hα₁.2⟩ ⟨hα₂.1.le, hα₂.2⟩ (Prod.mk.inj heq).2
          exact hne_s (Prod.ext hi_val (by rw [hs₁_eq, hs₂_eq, hk₁_eq, hk₂_eq, hi_val, hk₀_eq, hα_eq]))
        have hxy_k : projXY (plCurve (F₁'.getD i₁.val []) ((k₁₀ : ℝ) + α₁)) =
            projXY (plCurve (F₁'.getD i₂.val []) ((k₂₀ : ℝ) + α₂)) := by
          rw [← hpl₁_eq α₁ ⟨hα₁.1.le, hα₁.2⟩, ← hpl₂_eq α₂ ⟨hα₂.1.le, hα₂.2⟩,
              getD_nil_eq F₂' i₁.val i₁.isLt, getD_nil_eq F₂' i₂.val i₂.isLt,
              ← hk₁_eq, ← hs₁_eq, ← hk₂_eq, ← hs₂_eq]
          exact hxy12
        obtain ⟨hdet12, _, _, huniq⟩ := kept_pair_spec i₁.val i₂.val hi₁₁ hi₂₁ k₁₀ k₂₀ hk₁₀ hk₂₀
          hne₁ hne₂ α₁ α₂ hα₁ hα₂ hne_s₁ hxy_k
        refine ⟨?_, ?_⟩
        · rw [edge_dir_fin F₂' i₁.val i₁.isLt k₁, edge_dir_fin F₂' i₂.val i₂.isLt k₂,
              hk₁_eq, hk₂_eq, hstart₁, hend₁, hstart₂, hend₂]
          exact hdet12
        · intro i₃ s₃ hs₃ hxy₃
          have hxy₃' : projXY (plCurve (F₂'[i₃.val]'i₃.isLt) s₃) =
              projXY (plCurve (F₁'.getD i₁.val []) ((k₁₀ : ℝ) + α₁)) := by
            rw [← hpl₁_eq α₁ ⟨hα₁.1.le, hα₁.2⟩, getD_nil_eq F₂' i₁.val i₁.isLt,
                ← hk₁_eq, ← hs₁_eq]
            exact hxy₃
          rcases huniq i₃ s₃ hs₃ hxy₃' with ⟨hi_val, hs₃_eq⟩ | ⟨hi_val, hs₃_eq⟩
          · exact Or.inl ⟨Fin.ext hi_val, by rw [hs₃_eq, ← hk₁_eq, ← hs₁_eq]⟩
          · exact Or.inr ⟨Fin.ext hi_val, by rw [hs₃_eq, ← hk₂_eq, ← hs₂_eq]⟩

  exact ⟨B_star, hB_dist, hDet_ne, hReg₂⟩


theorem embedded_clearance_and_regular_perturbation : (∀ F : List (List R3), IsEmbeddedPolygonalLink F →
      ∃ ρ : ℝ, 0 < ρ ∧
        (∀ G : List (List R3), InLinkBall F ρ G → IsEmbeddedPolygonalLink G) ∧
        (∀ δ : ℝ, 0 < δ → ∃ F' : List (List R3), InLinkBall F δ F' ∧ IsRegularPolygonalLink F')) ∧
    (∀ (F₁ F₂ : List (List R3)) (hlen : F₁.length = F₂.length) (i : Fin F₁.length) (r_max : ℝ),
      0 < r_max →
      IsEmbeddedPolygonalLink F₁ →
      IsEmbeddedPolygonalLink F₂ →
      (∀ j : Fin F₁.length, j ≠ i → F₁[j.val]'j.isLt = F₂[j.val]'(hlen ▸ j.isLt)) →
      LinkCompTriangleExpand F₁ i (F₁[i.val]'i.isLt) (F₂[i.val]'(hlen ▸ i.isLt)) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r_max ∧
        ∀ F₁' : List (List R3), InLinkBall F₁ δ F₁' → IsRegularPolygonalLink F₁' →
          ∃ F₂' : List (List R3), InLinkBall F₂ δ F₂' ∧ RegularTriangleExpand F₁' F₂') :=
by
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have inLinkBall_mono : ∀ {F G : List (List R3)} {r₁ r₂ : ℝ},
      r₁ ≤ r₂ → InLinkBall F r₁ G → InLinkBall F r₂ G := by
    intro F G r₁ r₂ hle ⟨hShape, hDist⟩
    exact ⟨hShape, fun c hc k hk => lt_of_lt_of_le (hDist c hc k hk) hle⟩

  have ⟨hImgEq, hSimpleIff⟩ := pl_simple_and_edge_union_equiv

  have emb_to_seg : ∀ {L : List (List R3)}, IsEmbeddedPolygonalLink L →
      1 ≤ L.length ∧
      (∀ P ∈ L, SegmentSimple P) ∧
      (∀ a b : Fin L.length, a ≠ b →
        Disjoint (plEdgeUnion (L[a.val]'a.isLt)) (plEdgeUnion (L[b.val]'b.isLt))) := by
    intro L ⟨h1, hSimp, hDisj⟩
    refine ⟨h1, fun P hP => (hSimpleIff P).mp (hSimp P hP), ?_⟩
    intro a b hab
    have h3a : 3 ≤ (L[a.val]'a.isLt).length := (hSimp _ (List.getElem_mem a.isLt)).1
    have h3b : 3 ≤ (L[b.val]'b.isLt).length := (hSimp _ (List.getElem_mem b.isLt)).1
    rw [← hImgEq _ h3a, ← hImgEq _ h3b]
    exact hDisj a b hab

  have seg_to_emb : ∀ {L : List (List R3)},
      1 ≤ L.length →
      (∀ P ∈ L, SegmentSimple P) →
      (∀ a b : Fin L.length, a ≠ b →
        Disjoint (plEdgeUnion (L[a.val]'a.isLt)) (plEdgeUnion (L[b.val]'b.isLt))) →
      IsEmbeddedPolygonalLink L := by
    intro L h1 hSeg hDisj
    refine ⟨h1, fun P hP => (hSimpleIff P).mpr (hSeg P hP), ?_⟩
    intro a b hab
    have h3a : 3 ≤ (L[a.val]'a.isLt).length := (hSeg _ (List.getElem_mem a.isLt)).1
    have h3b : 3 ≤ (L[b.val]'b.isLt).length := (hSeg _ (List.getElem_mem b.isLt)).1
    rw [hImgEq _ h3a, hImgEq _ h3b]
    exact hDisj a b hab

  have part1 : ∀ F : List (List R3), IsEmbeddedPolygonalLink F →
      ∃ ρ : ℝ, 0 < ρ ∧
        (∀ G : List (List R3), InLinkBall F ρ G → IsEmbeddedPolygonalLink G) ∧
        (∀ δ : ℝ, 0 < δ → ∃ F' : List (List R3), InLinkBall F δ F' ∧ IsRegularPolygonalLink F') := by
    intro F hEmb
    obtain ⟨h1F, hSegF, hDisjF⟩ := emb_to_seg hEmb
    obtain ⟨ρ, hρ_pos, hρ_seg⟩ := segment_link_ball_clearance F hSegF hDisjF
    have hBallF : ∀ G : List (List R3), InLinkBall F ρ G → IsEmbeddedPolygonalLink G := by
      intro G hBG
      have hGF_len : G.length = F.length := hBG.1.1
      obtain ⟨hSegG, hDisjG⟩ := hρ_seg G hBG
      exact seg_to_emb (by omega : 1 ≤ G.length) hSegG hDisjG
    refine ⟨ρ, hρ_pos, hBallF, ?_⟩
    intro δ hδ
    let r := min δ ρ
    have hr_pos : 0 < r := lt_min hδ hρ_pos
    have hBall_r : ∀ G : List (List R3), InLinkBall F r G → IsEmbeddedPolygonalLink G :=
      fun G hBG => hBallF G (inLinkBall_mono (min_le_right δ ρ) hBG)
    obtain ⟨F', hBF'_r, hRegF'⟩ := exists_regular_perturbation_in_ball F r hr_pos hBall_r
    exact ⟨F', inLinkBall_mono (min_le_left δ ρ) hBF'_r, hRegF'⟩

  refine ⟨part1, ?_⟩
  intro F₁ F₂ hlen i r_max hr_max hEmb₁ hEmb₂ hOther hTri
  rcases hTri with ⟨L₁, A, B, C, L₂, hP₁_eq, hP₂_eq, hInt_img, hDisj_img⟩
  obtain ⟨ρ₂, hρ₂_pos, hBall₂, _⟩ := part1 F₂ hEmb₂
  obtain ⟨_, hSeg₁, _⟩ := emb_to_seg hEmb₁
  obtain ⟨_, hSeg₂, _⟩ := emb_to_seg hEmb₂
  have hSegP₂ : SegmentSimple (L₁ ++ [A, B, C] ++ L₂) := by
    rw [← hP₂_eq]
    exact hSeg₂ _ (List.getElem_mem (hlen ▸ i.isLt))
  have h3P₁ : 3 ≤ (F₁[i.val]'i.isLt).length := (hSeg₁ _ (List.getElem_mem i.isLt)).1
  have hInt_edge : plEdgeUnion (F₁[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) =
      segment ℝ A C := by
    rwa [← hImgEq _ h3P₁]
  have hDisj_edge : ∀ j : Fin F₁.length, j ≠ i →
      Disjoint (plEdgeUnion (F₁[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3)) := by
    intro j hj
    have h3j : 3 ≤ (F₁[j.val]'j.isLt).length := (hSeg₁ _ (List.getElem_mem j.isLt)).1
    rw [← hImgEq _ h3j]
    exact hDisj_img j hj
  obtain ⟨δ₀, hδ₀_pos, hTriClear⟩ :=
    tri_expand_3d_ball_clearance F₁ i L₁ A B C L₂ hP₁_eq hSeg₁ hSegP₂ hInt_edge hDisj_edge
  let δ := min r_max (min ρ₂ δ₀)
  have hδ_pos : 0 < δ := lt_min hr_max (lt_min hρ₂_pos hδ₀_pos)
  have hδ_le_rmax : δ ≤ r_max := min_le_left _ _
  have hδ_le_ρ₂ : δ ≤ ρ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_δ₀ : δ ≤ δ₀ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_le_rmax, ?_⟩
  intro F₁' hBF₁' hReg₁'
  have hlen₁' : F₁'.length = F₁.length := hBF₁'.1.1
  let i' : Fin F₁'.length := ⟨i.val, by omega⟩
  let P₁' : List R3 := F₁'[i'.val]'i'.isLt
  let m : ℕ := L₁.length
  have hP₁_len : (F₁[i.val]'i.isLt).length = m + 2 + L₂.length := by
    rw [hP₁_eq]
    simp [m]
    omega
  have hF₁'i_len : (F₁'[i'.val]'i'.isLt).length = m + 2 + L₂.length := by
    have hcl := hBF₁'.1.2 i.val
    rw [getD_nil_eq F₁' i.val i'.isLt, getD_nil_eq F₁ i.val i.isLt] at hcl
    dsimp [i']
    omega
  have hP₁'_len : P₁'.length = m + 2 + L₂.length := hF₁'i_len
  let L₁' : List R3 := P₁'.take m
  let A' : R3 := P₁'[m]'(by omega)
  let C' : R3 := P₁'[m + 1]'(by omega)
  let L₂' : List R3 := P₁'.drop (m + 2)
  have hL₁'_len : L₁'.length = m := by
    simp [L₁', hP₁'_len]
    omega
  have hL₂'_len : L₂'.length = L₂.length := by
    simp [L₂', hP₁'_len]
  have hP₁'_eq : F₁'[i'.val]'i'.isLt = L₁' ++ [A', C'] ++ L₂' := by
    change P₁' = L₁' ++ [A', C'] ++ L₂'
    apply List.ext_getElem
    · simp [hL₁'_len, hL₂'_len, hP₁'_len]
      omega
    · intro k hk₁ hk₂
      by_cases hkm : k < m
      · have hk_left1 : k < (L₁' ++ [A', C']).length := by simp [hL₁'_len]; omega
        have hk_left0 : k < L₁'.length := by omega
        rw [List.getElem_append_left hk_left1, List.getElem_append_left hk_left0]
        simp [L₁']
      · by_cases hkm0 : k = m
        · subst hkm0
          have hm_left1 : m < (L₁' ++ [A', C']).length := by simp [hL₁'_len]
          rw [List.getElem_append_left hm_left1,
              List.getElem_append_right (by omega : L₁'.length ≤ m)]
          simp [hL₁'_len, A']
        · by_cases hkm1 : k = m + 1
          · subst hkm1
            have hm1_left1 : m + 1 < (L₁' ++ [A', C']).length := by simp [hL₁'_len]
            rw [List.getElem_append_left hm1_left1,
                List.getElem_append_right (by omega : L₁'.length ≤ m + 1)]
            have hsub1 : m + 1 - L₁'.length = 1 := by omega
            simp [hsub1, C']
          · have hk_ge : (L₁' ++ [A', C']).length ≤ k := by simp [hL₁'_len]; omega
            rw [List.getElem_append_right hk_ge]
            have hlen_pre : (L₁' ++ [A', C']).length = m + 2 := by simp [hL₁'_len]
            simp only [hlen_pre, L₂', List.getElem_drop]
            congr 1
            omega
  have hInBall₂ : ∀ B_star : R3, ‖B_star - B‖ < δ →
      InLinkBall F₂ δ (F₁'.set i'.val (L₁' ++ [A', B_star, C'] ++ L₂')) := by
    intro B_star hB_dist
    let F₂_cand := F₁'.set i'.val (L₁' ++ [A', B_star, C'] ++ L₂')
    have hF₂_cand_len : F₂_cand.length = F₂.length := by
      simp [F₂_cand, hlen₁', hlen]
    refine ⟨⟨hF₂_cand_len, ?_⟩, ?_⟩
    · intro c
      by_cases hc : c < F₂.length
      · have hc₁ : c < F₁.length := by omega
        have hc₁' : c < F₁'.length := by omega
        have hc₂' : c < F₂_cand.length := by omega
        rw [getD_nil_eq F₂_cand c hc₂', getD_nil_eq F₂ c hc]
        by_cases hci : c = i.val
        · have hset_eq : F₂_cand[c]'hc₂' = L₁' ++ [A', B_star, C'] ++ L₂' := by
            simp [F₂_cand, i', hci]
          have hF₂c_eq : F₂[c]'hc = L₁ ++ [A, B, C] ++ L₂ := by
            simpa [hci] using hP₂_eq
          rw [hset_eq, hF₂c_eq]
          simp [hL₁'_len, hL₂'_len, m]
        · have hne : i'.val ≠ c := fun heq => hci heq.symm
          have hset_eq : F₂_cand[c]'hc₂' = F₁'[c]'hc₁' := by
            simp [F₂_cand, hne]
          have hj_ne : (⟨c, hc₁⟩ : Fin F₁.length) ≠ i := fun heq => hci (congrArg Fin.val heq)
          have hOther_c : F₁[c]'hc₁ = F₂[c]'hc := hOther ⟨c, hc₁⟩ hj_ne
          rw [hset_eq, ← hOther_c, ← getD_nil_eq F₁' c hc₁', ← getD_nil_eq F₁ c hc₁]
          exact hBF₁'.1.2 c
      · have hc₂' : F₂_cand.length ≤ c := by omega
        have hc₂ : F₂.length ≤ c := by omega
        have h1 : F₂_cand.getD c [] = [] := by
          unfold List.getD; rw [List.getElem?_eq_none hc₂']; rfl
        have h2 : F₂.getD c [] = [] := by
          unfold List.getD; rw [List.getElem?_eq_none hc₂]; rfl
        rw [h1, h2]
    · intro c hc k hk
      have hc₁ : c < F₁.length := by omega
      have hc₁' : c < F₁'.length := by omega
      have hc₂' : c < F₂_cand.length := by omega
      rw [getD_nil_eq F₂_cand c hc₂', getD_nil_eq F₂ c hc]
      rw [getD_nil_eq F₂ c hc] at hk
      by_cases hci : c = i.val
      · have hset_eq : F₂_cand[c]'hc₂' = L₁' ++ [A', B_star, C'] ++ L₂' := by
          simp [F₂_cand, i', hci]
        have hF₂c_eq : F₂[c]'hc = L₁ ++ [A, B, C] ++ L₂ := by
          simpa [hci] using hP₂_eq
        rw [hset_eq, hF₂c_eq]
        rw [hF₂c_eq] at hk
        have hk_bound : k < m + 3 + L₂.length := by
          simp at hk
          omega
        have hk_cand : k < (L₁' ++ [A', B_star, C'] ++ L₂').length := by
          simp [hL₁'_len, hL₂'_len]; omega
        have hk_orig : k < (L₁ ++ [A, B, C] ++ L₂).length := hk
        rw [← getElem_eq_getD_zero _ k hk_cand, ← getElem_eq_getD_zero _ k hk_orig]
        have hd_at : ∀ (idx : ℕ) (hidx : idx < m + 2 + L₂.length),
            ‖P₁'[idx]'(by omega) - (L₁ ++ [A, C] ++ L₂)[idx]'(by simp; omega)‖ < δ := by
          intro idx hidx
          have hd := hBF₁'.2 i.val i.isLt idx (by rw [getD_nil_eq F₁ i.val i.isLt]; omega)
          rw [getD_nil_eq F₁' i.val i'.isLt, getD_nil_eq F₁ i.val i.isLt] at hd
          change ‖P₁'.getD idx 0 - (F₁[i.val]'i.isLt).getD idx 0‖ < δ at hd
          rw [hP₁_eq, ← getElem_eq_getD_zero P₁' idx (by omega),
              ← getElem_eq_getD_zero (L₁ ++ [A, C] ++ L₂) idx (by simp; omega)] at hd
          exact hd
        by_cases hkm : k < m
        · have hl1 : k < (L₁' ++ [A', B_star, C']).length := by simp [hL₁'_len]; omega
          have hl0 : k < L₁'.length := by omega
          have hr1 : k < (L₁ ++ [A, B, C]).length := by simp; omega
          have hr0 : k < L₁.length := hkm
          rw [List.getElem_append_left hl1, List.getElem_append_left hl0,
              List.getElem_append_left hr1, List.getElem_append_left hr0]
          have hL₁'_k : L₁'[k]'hl0 = P₁'[k]'(by omega) := by simp [L₁']
          have hL₁_k : L₁[k]'hr0 = (L₁ ++ [A, C] ++ L₂)[k]'(by simp; omega) := by
            have hk_AC : k < (L₁ ++ [A, C]).length := by simp; omega
            rw [List.getElem_append_left hk_AC, List.getElem_append_left hr0]
          rw [hL₁'_k, hL₁_k]
          exact hd_at k (by omega)
        · by_cases hkm0 : k = m
          · subst hkm0
            have hl1 : m < (L₁' ++ [A', B_star, C']).length := by simp [hL₁'_len]
            have hr1 : m < (L₁ ++ [A, B, C]).length := by simp [m]
            rw [List.getElem_append_left hl1,
                List.getElem_append_right (by omega : L₁'.length ≤ m),
                List.getElem_append_left hr1,
                List.getElem_append_right (by omega : L₁.length ≤ m)]
            have hsub_l : m - L₁'.length = 0 := by omega
            have hsub_r : m - L₁.length = 0 := by omega
            simp only [hsub_l, hsub_r, List.getElem_cons_zero]
            have hA_eq : A = (L₁ ++ [A, C] ++ L₂)[m]'(by simp [m]) := by
              have hm_AC : m < (L₁ ++ [A, C]).length := by simp [m]
              rw [List.getElem_append_left hm_AC,
                  List.getElem_append_right (by omega : L₁.length ≤ m)]
              simp [hsub_r]
            rw [hA_eq]
            exact hd_at m (by omega)
          · by_cases hkm1 : k = m + 1
            · subst hkm1
              have hl1 : m + 1 < (L₁' ++ [A', B_star, C']).length := by simp [hL₁'_len]
              have hr1 : m + 1 < (L₁ ++ [A, B, C]).length := by simp [m]
              rw [List.getElem_append_left hl1,
                  List.getElem_append_right (by omega : L₁'.length ≤ m + 1),
                  List.getElem_append_left hr1,
                  List.getElem_append_right (by omega : L₁.length ≤ m + 1)]
              have hsub_l : m + 1 - L₁'.length = 1 := by omega
              have hsub_r : m + 1 - L₁.length = 1 := by omega
              simp only [hsub_l, hsub_r, List.getElem_cons_succ, List.getElem_cons_zero]
              exact hB_dist
            · by_cases hkm2 : k = m + 2
              · subst hkm2
                have hl1 : m + 2 < (L₁' ++ [A', B_star, C']).length := by simp [hL₁'_len]
                have hr1 : m + 2 < (L₁ ++ [A, B, C]).length := by simp [m]
                rw [List.getElem_append_left hl1,
                    List.getElem_append_right (by omega : L₁'.length ≤ m + 2),
                    List.getElem_append_left hr1,
                    List.getElem_append_right (by omega : L₁.length ≤ m + 2)]
                have hsub_l : m + 2 - L₁'.length = 2 := by omega
                have hsub_r : m + 2 - L₁.length = 2 := by omega
                simp only [hsub_l, hsub_r, List.getElem_cons_succ, List.getElem_cons_zero]
                have hC_eq : C = (L₁ ++ [A, C] ++ L₂)[m + 1]'(by simp [m]) := by
                  have hm1_AC : m + 1 < (L₁ ++ [A, C]).length := by simp [m]
                  have hsub1 : m + 1 - L₁.length = 1 := by omega
                  rw [List.getElem_append_left hm1_AC,
                      List.getElem_append_right (by omega : L₁.length ≤ m + 1)]
                  simp [hsub1]
                rw [hC_eq]
                exact hd_at (m + 1) (by omega)
              · have hl_ge : (L₁' ++ [A', B_star, C']).length ≤ k := by simp [hL₁'_len]; omega
                have hr_ge : (L₁ ++ [A, B, C]).length ≤ k := by simp; omega
                rw [List.getElem_append_right hl_ge, List.getElem_append_right hr_ge]
                have hpre_l : (L₁' ++ [A', B_star, C']).length = m + 3 := by simp [hL₁'_len]
                have hpre_r : (L₁ ++ [A, B, C]).length = m + 3 := by simp [m]
                have hk_ge3 : m + 3 ≤ k := by omega
                have hL₂'_idx : L₂'[k - (L₁' ++ [A', B_star, C']).length]'(by omega) =
                    P₁'[k - 1]'(by omega) := by
                  simp only [L₂', List.getElem_drop, hpre_l]
                  congr 1
                  omega
                have hL₂_idx : L₂[k - (L₁ ++ [A, B, C]).length]'(by omega) =
                    (L₁ ++ [A, C] ++ L₂)[k - 1]'(by simp; omega) := by
                  have hge_AC : (L₁ ++ [A, C]).length ≤ k - 1 := by simp; omega
                  rw [List.getElem_append_right hge_AC]
                  congr 1
                  simp
                  omega
                rw [hL₂'_idx, hL₂_idx]
                exact hd_at (k - 1) (by omega)
      · have hne : i'.val ≠ c := fun heq => hci heq.symm
        have hset_eq : F₂_cand[c]'hc₂' = F₁'[c]'hc₁' := by simp [F₂_cand, hne]
        have hj_ne : (⟨c, hc₁⟩ : Fin F₁.length) ≠ i := fun heq => hci (congrArg Fin.val heq)
        have hOther_c : F₂[c]'hc = F₁[c]'hc₁ := (hOther ⟨c, hc₁⟩ hj_ne).symm
        rw [hset_eq, hOther_c, ← getD_nil_eq F₁' c hc₁', ← getD_nil_eq F₁ c hc₁]
        have hk₁ : k < (F₁.getD c []).length := by
          rw [getD_nil_eq F₁ c hc₁, ← hOther_c]
          exact hk
        exact hBF₁'.2 c hc₁ k hk₁
  have hEmb_of_ball : ∀ B_star : R3, ‖B_star - B‖ < δ →
      IsEmbeddedPolygonalLink (F₁'.set i'.val (L₁' ++ [A', B_star, C'] ++ L₂')) :=
    fun B_star hB => hBall₂ _ (inLinkBall_mono hδ_le_ρ₂ (hInBall₂ B_star hB))
  obtain ⟨B_star, hB_star_dist, hDet_ne, hReg₂'⟩ :=
    exists_regular_tri_apex_in_ball F₁' i' L₁' L₂' A' B C' δ hδ_pos hReg₁' hP₁'_eq hEmb_of_ball
  let F₂' := F₁'.set i'.val (L₁' ++ [A', B_star, C'] ++ L₂')
  have hBF₂' : InLinkBall F₂ δ F₂' := hInBall₂ B_star hB_star_dist
  obtain ⟨hInt_edge', hDisj_edge'⟩ :=
    hTriClear F₁' i' L₁' L₂' A' B_star C'
      (inLinkBall_mono hδ_le_δ₀ hBF₁') rfl hL₁'_len hP₁'_eq
      (lt_of_lt_of_le hB_star_dist hδ_le_δ₀)
  have hlen_12' : F₁'.length = F₂'.length := (List.length_set).symm
  refine ⟨F₂', hBF₂', hReg₁', hReg₂', hlen_12', i', ?_, L₁', A', B_star, C', L₂',
    hP₁'_eq, ?_, hDet_ne, ?_, ?_⟩
  · intro j' hj'
    have hne : i'.val ≠ j'.val := fun heq => hj' (Fin.ext heq.symm)
    simp [F₂', hne]
  · simp [F₂', i']
  · have h3i' : 3 ≤ (F₁'[i'.val]'i'.isLt).length :=
      (hReg₁'.1.2.1 _ (List.getElem_mem i'.isLt)).1
    rwa [hImgEq _ h3i']
  · intro j' hj'
    have h3j' : 3 ≤ (F₁'[j'.val]'j'.isLt).length :=
      (hReg₁'.1.2.1 _ (List.getElem_mem j'.isLt)).1
    rw [hImgEq _ h3j']
    exact hDisj_edge' j' hj'


theorem pl_segment_simple_and_tail_tri_embedded : (∀ V : List R3, 3 ≤ V.length →
      plPolyImage V = plEdgeUnion V ∧ (IsSimplePoly V ↔ SegmentSimple V)) ∧
    (∀ (polys : List (List R3)) (i : Fin polys.length) (M : List R3) (A B C : R3),
      IsEmbeddedPolygonalLink polys →
      1 ≤ M.length →
      polys[i.val]'i.isLt = M ++ [A, C] →
      det2XY A B C ≠ 0 →
      plPolyImage (polys[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set i.val (M ++ [A, B, C]))) :=
by
  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have hEquiv : (∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V) ∧
      (∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V) := by
    have plCurve_unit : ∀ (V : List R3) (k : Fin V.length) {α : ℝ},
        α ∈ Set.Ico (0 : ℝ) 1 →
        ((k.val : ℝ) + α) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
        plCurve V ((k.val : ℝ) + α) =
          (1 - α) • V.getD k.val 0 + α • V.getD ((k.val + 1) % V.length) 0 := by
      intro V k α hα
      have hn_pos_nat : 0 < V.length := Nat.zero_lt_of_lt k.isLt
      have hn_ne : V.length ≠ 0 := Nat.ne_of_gt hn_pos_nat
      have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn_pos_nat
      have hk_le : (k.val : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hs_mem : (k.val : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨by linarith [hα.1], by linarith [hα.2]⟩
      refine ⟨hs_mem, ?_⟩
      have hfl0 : Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨div_nonneg hs_mem.1 hn_pos.le, (div_lt_one hn_pos).mpr hs_mem.2⟩
      have hs_eq : ((k.val : ℝ) + α) - (V.length : ℝ) *
          (Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) : ℝ) = (k.val : ℝ) + α := by
        rw [hfl0]; simp
      have hnat : (Int.floor ((k.val : ℝ) + α)).toNat = k.val := by
        rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr hα, add_zero, Int.toNat_natCast]
      unfold plCurve
      simp only [hn_ne, ↓reduceDIte, hs_eq, getElem_eq_getD_zero, hnat,
        Nat.mod_eq_of_lt k.isLt, add_sub_cancel_left]

    have ico_split : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
        ∃ (k : Fin n) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 ∧ s = (k.val : ℝ) + α := by
      intro n _ s hs
      have hz0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
      have hzn : Int.floor s < (n : ℤ) := Int.floor_lt.mpr hs.2
      let kv : ℕ := (Int.floor s).toNat
      have hkv_z : (kv : ℤ) = Int.floor s := Int.toNat_of_nonneg hz0
      have hkv_r : (kv : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hkv_z
      refine ⟨⟨kv, by omega⟩, s - (kv : ℝ), ⟨?_, ?_⟩, by ring⟩
      · linarith [Int.floor_le s]
      · linarith [Int.lt_floor_add_one s]

    have ico_uniq : ∀ {n : ℕ} (k₁ k₂ : Fin n) {α₁ α₂ : ℝ},
        α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
        (k₁.val : ℝ) + α₁ = (k₂.val : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
      intro n k₁ k₂ α₁ α₂ hα₁ hα₂ heq
      have hfl := congrArg Int.floor heq
      rw [Int.floor_natCast_add, Int.floor_natCast_add,
        Int.floor_eq_zero_iff.mpr hα₁, Int.floor_eq_zero_iff.mpr hα₂, add_zero, add_zero] at hfl
      have hk : k₁.val = k₂.val := Int.ofNat.inj hfl
      exact ⟨Fin.ext hk, by rw [hk] at heq; linarith⟩

    let τParam : ∀ (n : ℕ), Fin n → ℝ → ℝ := fun n k α =>
      if α < 1 then (k.val : ℝ) + α else (((k.val + 1) % n : ℕ) : ℝ)

    have τParam_spec : ∀ (V : List R3) (k : Fin V.length) {α : ℝ},
        α ∈ Set.Icc (0 : ℝ) 1 →
        τParam V.length k α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
        plCurve V (τParam V.length k α) =
          (1 - α) • V.getD k.val 0 + α • V.getD ((k.val + 1) % V.length) 0 := by
      intro V k α hα
      dsimp only [τParam]
      split_ifs with hlt
      · exact plCurve_unit V k ⟨hα.1, hlt⟩
      · have hα1 : α = 1 := by linarith [hα.2]
        subst hα1
        let k' : Fin V.length := ⟨(k.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        obtain ⟨hmem, heval⟩ := plCurve_unit V k' (α := 0) ⟨le_rfl, zero_lt_one⟩
        dsimp only [k'] at hmem heval
        rw [add_zero] at hmem heval
        exact ⟨hmem, by rw [heval]; simp⟩

    refine ⟨?_, ?_⟩
    · intro V h3
      have hn_pos : 0 < V.length := by omega
      ext x
      simp only [plPolyImage, plEdgeUnion, Set.mem_image, Set.mem_iUnion, segment_eq_image ℝ,
        getElem_eq_getD_zero]
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨k, α, hα, rfl⟩ := ico_split hn_pos s hs
        exact ⟨k, α, ⟨hα.1, hα.2.le⟩, (plCurve_unit V k hα).2.symm⟩
      · rintro ⟨k, α, hα, rfl⟩
        obtain ⟨hmem, heval⟩ := τParam_spec V k hα
        exact ⟨τParam V.length k α, hmem, heval⟩
    · intro V
      constructor
      · intro ⟨h3, hInj⟩
        have eq_cases : ∀ (u v : Fin V.length) {α β : ℝ},
            α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Icc (0 : ℝ) 1 →
            (1 - α) • V.getD u.val 0 + α • V.getD ((u.val + 1) % V.length) 0 =
              (1 - β) • V.getD v.val 0 + β • V.getD ((v.val + 1) % V.length) 0 →
            (u = v ∧ α = β) ∨
            ((u.val + 1) % V.length = v.val ∧ α = 1 ∧ β = 0) ∨
            (u.val = (v.val + 1) % V.length ∧ α = 0 ∧ β = 1) := by
          intro u v α β hα hβ hpt
          obtain ⟨hmu, heu⟩ := τParam_spec V u hα
          obtain ⟨hmv, hev⟩ := τParam_spec V v hβ
          have hp : τParam V.length u α = τParam V.length v β :=
            hInj _ hmu _ hmv (by rw [heu, hev, hpt])
          dsimp only [τParam] at hp
          by_cases ha : α < 1 <;> by_cases hb : β < 1
          · simp only [ha, hb, ↓reduceIte] at hp
            exact Or.inl (ico_uniq u v ⟨hα.1, ha⟩ ⟨hβ.1, hb⟩ hp)
          · simp only [ha, hb, ↓reduceIte] at hp
            have hb1 : β = 1 := by linarith [hβ.2]
            let v' : Fin V.length := ⟨(v.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩
            have hp' : (u.val : ℝ) + α = (v'.val : ℝ) + 0 := by simpa [v'] using hp
            obtain ⟨huv', ha0⟩ := ico_uniq u v' ⟨hα.1, ha⟩ ⟨le_rfl, zero_lt_one⟩ hp'
            exact Or.inr (Or.inr ⟨congrArg Fin.val huv', ha0, hb1⟩)
          · simp only [ha, hb, ↓reduceIte] at hp
            have ha1 : α = 1 := by linarith [hα.2]
            let u' : Fin V.length := ⟨(u.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩
            have hp' : (u'.val : ℝ) + 0 = (v.val : ℝ) + β := by simpa [u'] using hp
            obtain ⟨hu'v, h0b⟩ := ico_uniq u' v ⟨le_rfl, zero_lt_one⟩ ⟨hβ.1, hb⟩ hp'
            exact Or.inr (Or.inl ⟨congrArg Fin.val hu'v, ha1, h0b.symm⟩)
          · simp only [ha, hb, ↓reduceIte] at hp
            have ha1 : α = 1 := by linarith [hα.2]
            have hb1 : β = 1 := by linarith [hβ.2]
            have hmod : (u.val + 1) % V.length = (v.val + 1) % V.length := Nat.cast_injective hp
            have huv : u = v := by
              by_cases hu1 : u.val + 1 < V.length <;> by_cases hv1 : v.val + 1 < V.length
              · rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hv1] at hmod
                exact Fin.ext (by omega)
              · have hv_eq : v.val + 1 = V.length := by omega
                rw [Nat.mod_eq_of_lt hu1, hv_eq, Nat.mod_self] at hmod
                omega
              · have hu_eq : u.val + 1 = V.length := by omega
                rw [hu_eq, Nat.mod_self, Nat.mod_eq_of_lt hv1] at hmod
                omega
              · exact Fin.ext (by omega)
            exact Or.inl ⟨huv, ha1.trans hb1.symm⟩
        refine ⟨h3, ?_, ?_, ?_⟩
        · intro u heq_v
          simp only [getElem_eq_getD_zero] at heq_v
          have hpt : (1 - (0 : ℝ)) • V.getD u.val 0 + (0 : ℝ) • V.getD ((u.val + 1) % V.length) 0 =
              (1 - (1 / 2 : ℝ)) • V.getD u.val 0 + (1 / 2 : ℝ) • V.getD ((u.val + 1) % V.length) 0 := by
            simp only [← heq_v, sub_smul, one_smul, zero_smul]
            abel
          rcases eq_cases u u ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ hpt with
            ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> linarith
        · intro u x hx
          simp only [getElem_eq_getD_zero, Set.mem_inter_iff, segment_eq_image ℝ, Set.mem_image,
            Set.mem_singleton_iff] at hx ⊢
          rcases hx with ⟨⟨α, hα, rfl⟩, ⟨β, hβ, hβ_eq⟩⟩
          let v : Fin V.length := ⟨(u.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩
          have hv_next : (v.val + 1) % V.length = (u.val + 2) % V.length :=
            Nat.mod_add_mod (u.val + 1) V.length 1
          have hpt : (1 - α) • V.getD u.val 0 + α • V.getD ((u.val + 1) % V.length) 0 =
              (1 - β) • V.getD v.val 0 + β • V.getD ((v.val + 1) % V.length) 0 := by
            dsimp only [v]
            rw [hv_next, hβ_eq]
          rcases eq_cases u v hα hβ hpt with ⟨huv, _⟩ | ⟨_, rfl, _⟩ | ⟨huv2, _, _⟩
          · exfalso
            have hv_eq : (u.val + 1) % V.length = u.val := (congrArg Fin.val huv).symm
            by_cases hlt : u.val + 1 < V.length
            · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
            · have heq1 : u.val + 1 = V.length := by omega
              rw [heq1, Nat.mod_self] at hv_eq; omega
          · simp
          · exfalso
            rw [hv_next] at huv2
            by_cases hlt2 : u.val + 2 < V.length
            · rw [Nat.mod_eq_of_lt hlt2] at huv2; omega
            · by_cases heq2 : u.val + 2 = V.length
              · rw [heq2, Nat.mod_self] at huv2; omega
              · have h2 : u.val + 2 = 1 + V.length := by omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < V.length)] at huv2
                omega
        · intro u v huv huv1 hvu1
          rw [Set.disjoint_left]
          intro x hxu hxv
          simp only [getElem_eq_getD_zero, segment_eq_image ℝ, Set.mem_image] at hxu hxv
          rcases hxu with ⟨α, hα, rfl⟩
          rcases hxv with ⟨β, hβ, hβ_eq⟩
          rcases eq_cases u v hα hβ hβ_eq.symm with ⟨heq, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
          · exact huv (congrArg Fin.val heq)
          · exact huv1 h1
          · exact hvu1 h2.symm
      · intro ⟨h3, hNe, hAdj, hNonAdj⟩
        have hn_pos : 0 < V.length := by omega
        have adj_contra : ∀ (a b : Fin V.length) {γ : ℝ} {x : R3},
            γ ∈ Set.Ico (0 : ℝ) 1 →
            (a.val + 1) % V.length = b.val →
            x = (1 - γ) • V.getD a.val 0 + γ • V.getD ((a.val + 1) % V.length) 0 →
            x ∈ segment ℝ (V[a.val]'a.isLt)
              (V[(a.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))) →
            x ∈ segment ℝ (V[b.val]'b.isLt)
              (V[(b.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt))) →
            False := by
          intro a b γ x hγ hab hx_eq hxa hxb
          have hxb' : x ∈ segment ℝ
              (V[(a.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)))
              (V[(a.val + 2) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))) := by
            simp only [getElem_eq_getD_zero] at hxb ⊢
            have hstep : ((a.val + 1) % V.length + 1) % V.length = (a.val + 2) % V.length :=
              Nat.mod_add_mod (a.val + 1) V.length 1
            rwa [← hab, hstep] at hxb
          have hxv : x = V.getD ((a.val + 1) % V.length) 0 := by
            simpa only [Set.mem_singleton_iff, getElem_eq_getD_zero] using hAdj a ⟨hxa, hxb'⟩
          let pa := V.getD a.val 0
          let pb := V.getD ((a.val + 1) % V.length) 0
          have hp_ne : pa ≠ pb := by simpa only [getElem_eq_getD_zero] using hNe a
          have hsmul : (1 - γ) • (pa - pb) = 0 := by
            have hid : (1 - γ) • (pa - pb) = ((1 - γ) • pa + γ • pb) - pb := by
              simp only [smul_sub, sub_smul, one_smul]; abel
            rw [hid, ← hx_eq, hxv, sub_self]
          rcases smul_eq_zero.mp hsmul with hγ1 | h0
          · linarith [hγ.2]
          · exact hp_ne (sub_eq_zero.mp h0)
        refine ⟨h3, ?_⟩
        intro s hs t ht heq
        obtain ⟨u, α, hα, rfl⟩ := ico_split hn_pos s hs
        obtain ⟨v, β, hβ, rfl⟩ := ico_split hn_pos t ht
        have hxu_eq := (plCurve_unit V u hα).2
        have hxv_eq := heq.trans (plCurve_unit V v hβ).2
        let x := plCurve V ((u.val : ℝ) + α)
        have hxu : x ∈ segment ℝ (V[u.val]'u.isLt)
            (V[(u.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt))) := by
          rw [getElem_eq_getD_zero, getElem_eq_getD_zero, segment_eq_image ℝ]
          exact ⟨α, ⟨hα.1, hα.2.le⟩, hxu_eq.symm⟩
        have hxv : x ∈ segment ℝ (V[v.val]'v.isLt)
            (V[(v.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt))) := by
          rw [getElem_eq_getD_zero, getElem_eq_getD_zero, segment_eq_image ℝ]
          exact ⟨β, ⟨hβ.1, hβ.2.le⟩, hxv_eq.symm⟩
        by_cases huv : u.val = v.val
        · have huv_f : u = v := Fin.ext huv
          subst huv_f
          let pa := V.getD u.val 0
          let pb := V.getD ((u.val + 1) % V.length) 0
          have hp_ne : pa ≠ pb := by simpa only [getElem_eq_getD_zero] using hNe u
          have hsmul : (α - β) • (pb - pa) = 0 := by
            have hid : (α - β) • (pb - pa) = ((1 - α) • pa + α • pb) - ((1 - β) • pa + β • pb) := by
              simp only [smul_sub, sub_smul, one_smul]; abel
            rw [hid, ← hxu_eq, ← hxv_eq, sub_self]
          rcases smul_eq_zero.mp hsmul with hab | h0
          · have : α = β := by linarith
            rw [this]
          · exact False.elim (hp_ne (sub_eq_zero.mp h0).symm)
        · by_cases huv1 : (u.val + 1) % V.length = v.val
          · exact False.elim (adj_contra u v hα huv1 hxu_eq hxu hxv)
          · by_cases hvu1 : (v.val + 1) % V.length = u.val
            · exact False.elim (adj_contra v u hβ hvu1 hxv_eq hxv hxu)
            · exact False.elim (Set.disjoint_left.mp (hNonAdj u v huv huv1 hvu1) hxu hxv)

  refine ⟨fun V hV => ⟨hEquiv.1 V hV, hEquiv.2 V⟩, ?_⟩
  intro polys i M A B C hEmb hM hPi hDet hClr_self hClr_other

  have hDet' : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0 := hDet
  have hAB_ne : A ≠ B := by
    intro h
    apply hDet'
    rw [h]
    ring
  have hBC_ne : B ≠ C := by
    intro h
    apply hDet'
    rw [h]
    ring
  have hAC_ne : A ≠ C := by
    intro h
    apply hDet'
    rw [h]
    ring

  have coord_eq : ∀ {u v p q : R3} {α β : ℝ},
      (1 - α) • u + α • v = (1 - β) • p + β • q →
      ∀ j : Fin 3, (1 - α) * u j + α * v j = (1 - β) * p j + β * q j := by
    intro u v p q α β h j
    have hj := congrArg (fun z : R3 => z j) h
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hj

  have inter_AB_BC : segment ℝ A B ∩ segment ℝ B C ⊆ ({B} : Set R3) := by
    intro x ⟨hxAB, hxBC⟩
    rw [segment_eq_image] at hxAB hxBC
    rcases hxAB with ⟨α, _, hα⟩
    rcases hxBC with ⟨β, _, hβ⟩
    have heq : (1 - α) • A + α • B = (1 - β) • B + β • C := hα.trans hβ.symm
    have h0 := coord_eq heq 0
    have h1 := coord_eq heq 1
    have hmul : (1 - α) * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) = 0 := by
      calc (1 - α) * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0))
          = (((1 - α) * A 0 + α * B 0) - ((1 - β) * B 0 + β * C 0)) * (B 1 - C 1) -
            (((1 - α) * A 1 + α * B 1) - ((1 - β) * B 1 + β * C 1)) * (B 0 - C 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hα1 : α = 1 := by
      have hsub : 1 - α = 0 := (mul_eq_zero.mp hmul).resolve_right hDet'
      linarith
    rw [← hα, hα1]
    simp

  have inter_AC_AB : segment ℝ A C ∩ segment ℝ A B ⊆ ({A} : Set R3) := by
    intro x ⟨hxAC, hxAB⟩
    rw [segment_eq_image] at hxAC hxAB
    rcases hxAC with ⟨α, _, hα⟩
    rcases hxAB with ⟨β, _, hβ⟩
    have heq : (1 - β) • A + β • B = (1 - α) • A + α • C := hβ.trans hα.symm
    have h0 := coord_eq heq 0
    have h1 := coord_eq heq 1
    have hmul : β * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) = 0 := by
      calc β * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0))
          = (((1 - β) * A 0 + β * B 0) - ((1 - α) * A 0 + α * C 0)) * (C 1 - A 1) -
            (((1 - β) * A 1 + β * B 1) - ((1 - α) * A 1 + α * C 1)) * (C 0 - A 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hβ0 : β = 0 := (mul_eq_zero.mp hmul).resolve_right hDet'
    rw [← hβ, hβ0]
    simp

  have inter_AC_BC : segment ℝ A C ∩ segment ℝ B C ⊆ ({C} : Set R3) := by
    intro x ⟨hxAC, hxBC⟩
    rw [segment_eq_image] at hxAC hxBC
    rcases hxAC with ⟨α, _, hα⟩
    rcases hxBC with ⟨β, _, hβ⟩
    have heq : (1 - β) • B + β • C = (1 - α) • A + α • C := hβ.trans hα.symm
    have h0 := coord_eq heq 0
    have h1 := coord_eq heq 1
    have hmul : (1 - β) * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) = 0 := by
      calc (1 - β) * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0))
          = (((1 - β) * B 0 + β * C 0) - ((1 - α) * A 0 + α * C 0)) * (C 1 - A 1) -
            (((1 - β) * B 1 + β * C 1) - ((1 - α) * A 1 + α * C 1)) * (C 0 - A 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hβ1 : β = 1 := by
      have hsub : 1 - β = 0 := (mul_eq_zero.mp hmul).resolve_right hDet'
      linarith
    rw [← hβ, hβ1]
    simp

  have hAB_hull : segment ℝ A B ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
    segment_subset_convexHull (by simp) (by simp)
  have hBC_hull : segment ℝ B C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
    segment_subset_convexHull (by simp) (by simp)

  let edgeSeg : List R3 → ℕ → Set R3 := fun P k =>
    segment ℝ (P.getD k 0) (P.getD ((k + 1) % P.length) 0)

  have plEdgeUnion_eq : ∀ P : List R3,
      plEdgeUnion P = ⋃ u : Fin P.length, edgeSeg P u.val := by
    intro P
    unfold plEdgeUnion
    simp only [getElem_eq_getD_zero, edgeSeg]

  have segSimple_adj : ∀ {P : List R3}, SegmentSimple P → ∀ u : Fin P.length,
      edgeSeg P u.val ∩ edgeSeg P ((u.val + 1) % P.length) ⊆
        {P.getD ((u.val + 1) % P.length) 0} := by
    intro P hSP u
    have h := hSP.2.2.1 u
    simp only [getElem_eq_getD_zero] at h
    have hmod : ((u.val + 1) % P.length + 1) % P.length = (u.val + 2) % P.length := by
      rw [Nat.mod_add_mod]
    dsimp only [edgeSeg]
    rwa [hmod]

  have segSimple_disj : ∀ {P : List R3}, SegmentSimple P → ∀ u v : Fin P.length,
      u.val ≠ v.val →
      (u.val + 1) % P.length ≠ v.val →
      (v.val + 1) % P.length ≠ u.val →
      Disjoint (edgeSeg P u.val) (edgeSeg P v.val) := by
    intro P hSP u v h1 h2 h3
    have h := hSP.2.2.2 u v h1 h2 h3
    simpa only [getElem_eq_getD_zero, edgeSeg] using h

  set m := M.length
  let P₁ : List R3 := M ++ [A, C]
  let P₂ : List R3 := M ++ [A, B, C]
  have hlen₁ : P₁.length = m + 2 := by simp [P₁, m]
  have hlen₂ : P₂.length = m + 3 := by simp [P₂, m]
  let Q : List R3 := M ++ [A]
  have hlenQ : Q.length = m + 1 := by simp [Q, m]
  have hP₁_Q : P₁ = Q ++ [C] := by simp [P₁, Q, List.append_assoc]
  have hP₂_Q : P₂ = Q ++ [B, C] := by simp [P₂, Q, List.append_assoc]

  have getD_P₁_Q : ∀ (k : ℕ) (hk : k ≤ m), P₁.getD k 0 = Q[k]'(by rw [hlenQ]; omega) := by
    intro k hk
    rw [hP₁_Q, ← getElem_eq_getD_zero (Q ++ [C]) k (by simp [hlenQ]; omega),
      List.getElem_append_left (by rw [hlenQ]; omega)]

  have getD_P₂_Q : ∀ (k : ℕ) (hk : k ≤ m), P₂.getD k 0 = Q[k]'(by rw [hlenQ]; omega) := by
    intro k hk
    rw [hP₂_Q, ← getElem_eq_getD_zero (Q ++ [B, C]) k (by simp [hlenQ]; omega),
      List.getElem_append_left (by rw [hlenQ]; omega)]

  have getD_P₂_eq_P₁ : ∀ k ≤ m, P₂.getD k 0 = P₁.getD k 0 := by
    intro k hk
    rw [getD_P₂_Q k hk, getD_P₁_Q k hk]

  have hQm : Q[m]'(by rw [hlenQ]; omega) = A := by
    dsimp only [Q]
    rw [List.getElem_append_right (le_refl m)]
    simp [m]

  have hP₁_m : P₁.getD m 0 = A := (getD_P₁_Q m (le_refl m)).trans hQm
  have hP₂_m : P₂.getD m 0 = A := (getD_P₂_Q m (le_refl m)).trans hQm

  have hP₁_m1 : P₁.getD (m + 1) 0 = C := by
    rw [hP₁_Q, ← getElem_eq_getD_zero (Q ++ [C]) (m + 1) (by simp [hlenQ]),
      List.getElem_append_right (by simp [hlenQ])]
    simp [hlenQ]

  have hP₂_m1 : P₂.getD (m + 1) 0 = B := by
    rw [hP₂_Q, ← getElem_eq_getD_zero (Q ++ [B, C]) (m + 1) (by simp [hlenQ]),
      List.getElem_append_right (by simp [hlenQ])]
    simp [hlenQ]

  have hP₂_m2 : P₂.getD (m + 2) 0 = C := by
    rw [hP₂_Q, ← getElem_eq_getD_zero (Q ++ [B, C]) (m + 2) (by simp [hlenQ]),
      List.getElem_append_right (by simp [hlenQ])]
    have hsub : m + 2 - Q.length = 1 := by omega
    simp [hsub]

  have edge_P₁_m : edgeSeg P₁ m = segment ℝ A C := by
    dsimp only [edgeSeg]
    rw [hlen₁, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hP₁_m, hP₁_m1]

  have edge_P₁_m1 : edgeSeg P₁ (m + 1) = segment ℝ C (P₁.getD 0 0) := by
    dsimp only [edgeSeg]
    have hmod : (m + 1 + 1) % (m + 2) = 0 := Nat.mod_self (m + 2)
    rw [hlen₁, hmod, hP₁_m1]

  have edge_P₂_lt : ∀ k < m, edgeSeg P₂ k = edgeSeg P₁ k := by
    intro k hk
    dsimp only [edgeSeg]
    rw [hlen₂, hlen₁,
      Nat.mod_eq_of_lt (by omega : k + 1 < m + 3),
      Nat.mod_eq_of_lt (by omega : k + 1 < m + 2),
      getD_P₂_eq_P₁ k (by omega), getD_P₂_eq_P₁ (k + 1) (by omega)]

  have edge_P₂_m : edgeSeg P₂ m = segment ℝ A B := by
    dsimp only [edgeSeg]
    rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hP₂_m, hP₂_m1]

  have edge_P₂_m1 : edgeSeg P₂ (m + 1) = segment ℝ B C := by
    dsimp only [edgeSeg]
    rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hP₂_m1, hP₂_m2]

  have edge_P₂_m2 : edgeSeg P₂ (m + 2) = edgeSeg P₁ (m + 1) := by
    have hmod : (m + 2 + 1) % (m + 3) = 0 := Nat.mod_self (m + 3)
    change segment ℝ (P₂.getD (m + 2) 0) (P₂.getD ((m + 2 + 1) % P₂.length) 0) =
      edgeSeg P₁ (m + 1)
    rw [hlen₂, hmod, hP₂_m2, getD_P₂_eq_P₁ 0 (by omega), ← edge_P₁_m1]

  let φ : ℕ → ℕ := fun k => if k < m then k else m + 1

  have hφ_lt : ∀ k, (k < m ∨ k = m + 2) → φ k < P₁.length := by
    intro k hk
    dsimp only [φ]
    split_ifs <;> omega

  have hφ_ne_m : ∀ k, φ k ≠ m := by
    intro k
    dsimp only [φ]
    split_ifs <;> omega

  have edge_P₂_old : ∀ k, (k < m ∨ k = m + 2) → edgeSeg P₂ k = edgeSeg P₁ (φ k) := by
    intro k hk
    rcases hk with hlt | rfl
    · have hφk : φ k = k := by simp [φ, hlt]
      rw [hφk]
      exact edge_P₂_lt k hlt
    · have hφm2 : φ (m + 2) = m + 1 := by dsimp only [φ]; split_ifs <;> omega
      rw [hφm2]
      exact edge_P₂_m2

  have hP₁_mem : P₁ ∈ polys := by
    have hmem := List.getElem_mem i.isLt
    rwa [hPi] at hmem
  have hSimp₁ : IsSimplePoly P₁ := hEmb.2.1 P₁ hP₁_mem
  have hSeg₁ : SegmentSimple P₁ := (hEquiv.2 P₁).mp hSimp₁
  have hImg₁ : plPolyImage P₁ = plEdgeUnion P₁ :=
    hEquiv.1 P₁ (by omega)
  have hClr : plPolyImage P₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
    simpa only [hPi] using hClr_self

  have edge_P₁_sub_img : ∀ k (hk : k < P₁.length), edgeSeg P₁ k ⊆ plPolyImage P₁ := by
    intro k hk
    rw [hImg₁, plEdgeUnion_eq]
    exact Set.subset_iUnion (fun u : Fin P₁.length => edgeSeg P₁ u.val) ⟨k, hk⟩

  have old_inter_AB : ∀ k, (k < m ∨ k = m + 2) →
      edgeSeg P₂ k ∩ segment ℝ A B ⊆ ({A} : Set R3) := by
    intro k hk x ⟨hxk, hxAB⟩
    rw [edge_P₂_old k hk] at hxk
    have hxImg : x ∈ plPolyImage P₁ := edge_P₁_sub_img (φ k) (hφ_lt k hk) hxk
    have hxHull : x ∈ convexHull ℝ ({A, B, C} : Set R3) := hAB_hull hxAB
    have hxAC : x ∈ segment ℝ A C := by
      rw [← hClr]
      exact ⟨hxImg, hxHull⟩
    exact inter_AC_AB ⟨hxAC, hxAB⟩

  have old_inter_BC : ∀ k, (k < m ∨ k = m + 2) →
      edgeSeg P₂ k ∩ segment ℝ B C ⊆ ({C} : Set R3) := by
    intro k hk x ⟨hxk, hxBC⟩
    rw [edge_P₂_old k hk] at hxk
    have hxImg : x ∈ plPolyImage P₁ := edge_P₁_sub_img (φ k) (hφ_lt k hk) hxk
    have hxHull : x ∈ convexHull ℝ ({A, B, C} : Set R3) := hBC_hull hxBC
    have hxAC : x ∈ segment ℝ A C := by
      rw [← hClr]
      exact ⟨hxImg, hxHull⟩
    exact inter_AC_BC ⟨hxAC, hxBC⟩

  have disj_old_AB : ∀ k, (k < m - 1 ∨ k = m + 2) →
      Disjoint (edgeSeg P₂ k) (segment ℝ A B) := by
    intro k hk
    rw [Set.disjoint_left]
    intro x hxk hxAB
    have hk_old : k < m ∨ k = m + 2 := by omega
    have hxA : x = A := old_inter_AB k hk_old ⟨hxk, hxAB⟩
    rw [hxA, edge_P₂_old k hk_old] at hxk
    have hA_m : A ∈ edgeSeg P₁ m := by
      rw [edge_P₁_m]
      exact left_mem_segment ℝ A C
    rcases hk with hlt | rfl
    · have hφk : φ k = k := by dsimp only [φ]; split_ifs <;> omega
      rw [hφk] at hxk
      have hdisj := segSimple_disj hSeg₁ ⟨k, by omega⟩ ⟨m, by omega⟩
        (by dsimp only; omega)
        (by dsimp only; rw [hlen₁, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2)]; omega)
        (by dsimp only; rw [hlen₁, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]; omega)
      exact Set.disjoint_left.mp hdisj hxk hA_m
    · have hφm2 : φ (m + 2) = m + 1 := by dsimp only [φ]; split_ifs <;> omega
      rw [hφm2] at hxk
      have hadj := segSimple_adj hSeg₁ ⟨m, by omega⟩
      dsimp only at hadj
      rw [hlen₁, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hP₁_m1] at hadj
      have hAC : A = C := hadj ⟨hA_m, hxk⟩
      exact hAC_ne hAC

  have disj_old_BC : ∀ k < m, Disjoint (edgeSeg P₂ k) (segment ℝ B C) := by
    intro k hk
    rw [Set.disjoint_left]
    intro x hxk hxBC
    have hxC : x = C := old_inter_BC k (Or.inl hk) ⟨hxk, hxBC⟩
    rw [hxC, edge_P₂_lt k hk] at hxk
    have hC_m : C ∈ edgeSeg P₁ m := by
      rw [edge_P₁_m]
      exact right_mem_segment ℝ A C
    by_cases hlt : k < m - 1
    · have hdisj := segSimple_disj hSeg₁ ⟨k, by omega⟩ ⟨m, by omega⟩
        (by dsimp only; omega)
        (by dsimp only; rw [hlen₁, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2)]; omega)
        (by dsimp only; rw [hlen₁, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]; omega)
      exact Set.disjoint_left.mp hdisj hxk hC_m
    · have hkeq : k = m - 1 := by omega
      subst hkeq
      have hadj := segSimple_adj hSeg₁ ⟨m - 1, by omega⟩
      dsimp only at hadj
      have hsub1 : m - 1 + 1 = m := by omega
      rw [hlen₁, hsub1, Nat.mod_eq_of_lt (by omega : m < m + 2), hP₁_m] at hadj
      have hCA : C = A := hadj ⟨hxk, hC_m⟩
      exact hAC_ne hCA.symm

  have old_not_adj : ∀ a b, (a < m ∨ a = m + 2) → (b < m ∨ b = m + 2) →
      (a + 1) % P₂.length ≠ b → (φ a + 1) % P₁.length ≠ φ b := by
    intro a b ha hb hab
    rw [hlen₂] at hab
    rw [hlen₁]
    rcases ha with hal | rfl
    · have hφa : φ a = a := by simp [φ, hal]
      rw [hφa, Nat.mod_eq_of_lt (by omega : a + 1 < m + 2)]
      by_cases hal1 : a < m - 1
      · rw [Nat.mod_eq_of_lt (by omega : a + 1 < m + 3)] at hab
        dsimp only [φ]
        split_ifs <;> omega
      · have haeq : a = m - 1 := by omega
        have h1 : a + 1 = m := by omega
        rw [h1]
        exact (hφ_ne_m b).symm
    · have hφa : φ (m + 2) = m + 1 := by dsimp only [φ]; split_ifs <;> omega
      rw [hφa, Nat.mod_self (m + 2)]
      have hmod2 : (m + 2 + 1) % (m + 3) = 0 := Nat.mod_self (m + 3)
      rw [hmod2] at hab
      dsimp only [φ]
      split_ifs <;> omega

  have hSeg₂ : SegmentSimple P₂ := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rintro ⟨ku, hku⟩
      simp only [getElem_eq_getD_zero]
      have hu_lt : ku < m + 3 := hlen₂ ▸ hku
      by_cases hu_m : ku < m
      · rw [hlen₂, Nat.mod_eq_of_lt (by omega : ku + 1 < m + 3),
          getD_P₂_eq_P₁ ku (by omega), getD_P₂_eq_P₁ (ku + 1) (by omega)]
        have h := hSeg₁.2.1 ⟨ku, by omega⟩
        simp only [getElem_eq_getD_zero] at h
        rwa [hlen₁, Nat.mod_eq_of_lt (by omega : ku + 1 < m + 2)] at h
      · have hcases : ku = m ∨ ku = m + 1 ∨ ku = m + 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hP₂_m, hP₂_m1]
          exact hAB_ne
        · rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hP₂_m1, hP₂_m2]
          exact hBC_ne
        · have hmod : (m + 2 + 1) % (m + 3) = 0 := Nat.mod_self (m + 3)
          rw [hlen₂, hmod, hP₂_m2, getD_P₂_eq_P₁ 0 (by omega), ← hP₁_m1]
          have h := hSeg₁.2.1 ⟨m + 1, by omega⟩
          simp only [getElem_eq_getD_zero] at h
          have hmod1 : (m + 1 + 1) % (m + 2) = 0 := Nat.mod_self (m + 2)
          rwa [hlen₁, hmod1] at h
    · rintro ⟨ku, hku⟩
      simp only [getElem_eq_getD_zero]
      have hmod_step : ((ku + 1) % P₂.length + 1) % P₂.length = (ku + 2) % P₂.length := by
        rw [Nat.mod_add_mod]
      change edgeSeg P₂ ku ∩ segment ℝ (P₂.getD ((ku + 1) % P₂.length) 0)
          (P₂.getD ((ku + 2) % P₂.length) 0) ⊆ {P₂.getD ((ku + 1) % P₂.length) 0}
      rw [← hmod_step]
      change edgeSeg P₂ ku ∩ edgeSeg P₂ ((ku + 1) % P₂.length) ⊆
        {P₂.getD ((ku + 1) % P₂.length) 0}
      have hu_lt : ku < m + 3 := hlen₂ ▸ hku
      by_cases hu_m1 : ku < m - 1
      · rw [hlen₂, Nat.mod_eq_of_lt (by omega : ku + 1 < m + 3),
          edge_P₂_lt ku (by omega), edge_P₂_lt (ku + 1) (by omega),
          getD_P₂_eq_P₁ (ku + 1) (by omega)]
        have hadj := segSimple_adj hSeg₁ ⟨ku, by omega⟩
        dsimp only at hadj
        rwa [hlen₁, Nat.mod_eq_of_lt (by omega : ku + 1 < m + 2)] at hadj
      · have hcases : ku = m - 1 ∨ ku = m ∨ ku = m + 1 ∨ ku = m + 2 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · have hsub1 : m - 1 + 1 = m := by omega
          rw [hlen₂, hsub1, Nat.mod_eq_of_lt (by omega : m < m + 3), edge_P₂_m, hP₂_m]
          exact old_inter_AB (m - 1) (Or.inl (by omega))
        · rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3),
            edge_P₂_m, edge_P₂_m1, hP₂_m1]
          exact inter_AB_BC
        · rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3),
            edge_P₂_m1, hP₂_m2]
          intro x ⟨hxBC, hxm2⟩
          exact old_inter_BC (m + 2) (Or.inr rfl) ⟨hxm2, hxBC⟩
        · have hmod0 : (m + 2 + 1) % (m + 3) = 0 := Nat.mod_self (m + 3)
          rw [hlen₂, hmod0, edge_P₂_m2, edge_P₂_lt 0 (by omega),
            getD_P₂_eq_P₁ 0 (by omega)]
          have hadj := segSimple_adj hSeg₁ ⟨m + 1, by omega⟩
          dsimp only at hadj
          have hmod1 : (m + 1 + 1) % (m + 2) = 0 := Nat.mod_self (m + 2)
          rwa [hlen₁, hmod1] at hadj
    · rintro ⟨ku, hku⟩ ⟨kv, hkv⟩ hne hadj1 hadj2
      dsimp only at hne hadj1 hadj2
      simp only [getElem_eq_getD_zero]
      change Disjoint (edgeSeg P₂ ku) (edgeSeg P₂ kv)
      have hu_lt : ku < m + 3 := hlen₂ ▸ hku
      have hv_lt : kv < m + 3 := hlen₂ ▸ hkv
      have hu_split : (ku < m ∨ ku = m + 2) ∨ ku = m ∨ ku = m + 1 := by omega
      have hv_split : (kv < m ∨ kv = m + 2) ∨ kv = m ∨ kv = m + 1 := by omega
      rcases hu_split with hu_old | rfl | rfl
      · rcases hv_split with hv_old | rfl | rfl
        · rw [edge_P₂_old ku hu_old, edge_P₂_old kv hv_old]
          apply segSimple_disj hSeg₁ ⟨φ ku, hφ_lt ku hu_old⟩ ⟨φ kv, hφ_lt kv hv_old⟩
          · dsimp only [φ]
            split_ifs <;> omega
          · exact old_not_adj ku kv hu_old hv_old hadj1
          · exact old_not_adj kv ku hv_old hu_old hadj2
        · rw [edge_P₂_m]
          have hu_not_m1 : ku ≠ m - 1 := by
            intro heq
            apply hadj1
            have hsub1 : m - 1 + 1 = m := by omega
            rw [heq, hlen₂, hsub1, Nat.mod_eq_of_lt (by omega : m < m + 3)]
          exact disj_old_AB ku (by omega)
        · rw [edge_P₂_m1]
          have hu_not_m2 : ku ≠ m + 2 := by
            intro heq
            apply hadj2
            rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), heq]
          exact disj_old_BC ku (by omega)
      · rcases hv_split with hv_old | rfl | rfl
        · rw [edge_P₂_m]
          have hv_not_m1 : kv ≠ m - 1 := by
            intro heq
            apply hadj2
            have hsub1 : m - 1 + 1 = m := by omega
            rw [heq, hlen₂, hsub1, Nat.mod_eq_of_lt (by omega : m < m + 3)]
          exact (disj_old_AB kv (by omega)).symm
        · exfalso; omega
        · exfalso
          apply hadj1
          rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)]
      · rcases hv_split with hv_old | rfl | rfl
        · rw [edge_P₂_m1]
          have hv_not_m2 : kv ≠ m + 2 := by
            intro heq
            apply hadj1
            rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), heq]
          exact (disj_old_BC kv (by omega)).symm
        · exfalso
          apply hadj2
          rw [hlen₂, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)]
        · exfalso; omega

  have hSimp₂ : IsSimplePoly P₂ := (hEquiv.2 P₂).mpr hSeg₂
  have hImg₂ : plPolyImage P₂ = plEdgeUnion P₂ :=
    hEquiv.1 P₂ (by omega)

  have hSub₂ : plPolyImage P₂ ⊆ plPolyImage P₁ ∪ convexHull ℝ ({A, B, C} : Set R3) := by
    rw [hImg₂, plEdgeUnion_eq]
    apply Set.iUnion_subset
    rintro ⟨ku, hku⟩
    dsimp only
    have hu_lt : ku < m + 3 := hlen₂ ▸ hku
    have hu_split : (ku < m ∨ ku = m + 2) ∨ ku = m ∨ ku = m + 1 := by omega
    rcases hu_split with hu_old | rfl | rfl
    · rw [edge_P₂_old ku hu_old]
      exact (edge_P₁_sub_img (φ ku) (hφ_lt ku hu_old)).trans Set.subset_union_left
    · rw [edge_P₂_m]
      exact hAB_hull.trans Set.subset_union_right
    · rw [edge_P₂_m1]
      exact hBC_hull.trans Set.subset_union_right

  have hDisj_P₂ : ∀ j : Fin polys.length, j ≠ i →
      Disjoint (plPolyImage P₂) (plPolyImage (polys[j.val]'j.isLt)) := by
    intro j hj
    have h1 : Disjoint (plPolyImage P₁) (plPolyImage (polys[j.val]'j.isLt)) := by
      simpa only [hPi] using hEmb.2.2 i j hj.symm
    have h2 : Disjoint (convexHull ℝ ({A, B, C} : Set R3)) (plPolyImage (polys[j.val]'j.isLt)) :=
      (hClr_other j hj).symm
    exact Disjoint.mono_left hSub₂ (Disjoint.union_left h1 h2)

  refine ⟨by rw [List.length_set]; exact hEmb.1, ?_, ?_⟩
  · intro P hP
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hP
    by_cases hci : c = i.val
    · subst hci
      simpa [P₂] using hSimp₂
    · have hne : i.val ≠ c := Ne.symm hci
      have hc_lt : c < polys.length := by simpa only [List.length_set] using hc
      have hget : (polys.set i.val (M ++ [A, B, C]))[c]'hc = polys[c]'hc_lt :=
        List.getElem_set_of_ne hne (M ++ [A, B, C]) hc
      rw [hget]
      exact hEmb.2.1 _ (List.getElem_mem _)
  · intro j₁ j₂ hjne
    have hj₁_lt : j₁.val < polys.length := by simpa only [List.length_set] using j₁.isLt
    have hj₂_lt : j₂.val < polys.length := by simpa only [List.length_set] using j₂.isLt
    by_cases h1 : j₁.val = i.val
    · have hne2 : i.val ≠ j₂.val := fun heq => hjne (Fin.ext (h1.trans heq))
      have hg₁ : (polys.set i.val (M ++ [A, B, C]))[j₁.val]'j₁.isLt = P₂ := by simp [P₂, h1]
      have hg₂ : (polys.set i.val (M ++ [A, B, C]))[j₂.val]'j₂.isLt = polys[j₂.val]'hj₂_lt :=
        List.getElem_set_of_ne hne2 (M ++ [A, B, C]) j₂.isLt
      rw [hg₁, hg₂]
      exact hDisj_P₂ ⟨j₂.val, hj₂_lt⟩ (fun heq => hne2 (congrArg Fin.val heq).symm)
    · by_cases h2 : j₂.val = i.val
      · have hne1 : i.val ≠ j₁.val := Ne.symm h1
        have hg₁ : (polys.set i.val (M ++ [A, B, C]))[j₁.val]'j₁.isLt = polys[j₁.val]'hj₁_lt :=
          List.getElem_set_of_ne hne1 (M ++ [A, B, C]) j₁.isLt
        have hg₂ : (polys.set i.val (M ++ [A, B, C]))[j₂.val]'j₂.isLt = P₂ := by simp [P₂, h2]
        rw [hg₁, hg₂]
        exact (hDisj_P₂ ⟨j₁.val, hj₁_lt⟩ (fun heq => hne1 (congrArg Fin.val heq).symm)).symm
      · have hne1 : i.val ≠ j₁.val := Ne.symm h1
        have hne2 : i.val ≠ j₂.val := Ne.symm h2
        have hg₁ : (polys.set i.val (M ++ [A, B, C]))[j₁.val]'j₁.isLt = polys[j₁.val]'hj₁_lt :=
          List.getElem_set_of_ne hne1 (M ++ [A, B, C]) j₁.isLt
        have hg₂ : (polys.set i.val (M ++ [A, B, C]))[j₂.val]'j₂.isLt = polys[j₂.val]'hj₂_lt :=
          List.getElem_set_of_ne hne2 (M ++ [A, B, C]) j₂.isLt
        rw [hg₁, hg₂]
        exact hEmb.2.2 ⟨j₁.val, hj₁_lt⟩ ⟨j₂.val, hj₂_lt⟩
          (fun heq => hjne (Fin.ext (Fin.mk.inj heq)))


theorem gp_point_picker_and_foliated_tri_clearance : (∀ (v₀ : R3) (r : ℝ), 0 < r →
      ∀ (lines2D : List ((ℝ × ℝ) × ℝ)) (planes3D : List (R3 × ℝ)),
        (∀ l ∈ lines2D, l.1 ≠ (0, 0)) →
        (∀ H ∈ planes3D, H.1 ≠ 0) →
        ∃ v : R3,
          ‖v - v₀‖ < r ∧
          (∀ l ∈ lines2D, dot2D l.1 (projXY v) ≠ l.2) ∧
          (∀ H ∈ planes3D, inner ℝ H.1 v ≠ H.2)) ∧
    ((∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V ∧ (IsSimplePoly V → SegmentSimple V)) →
      ∀ (F G : List (List R3)) (r : ℝ), 0 < r →
        (∀ L : List (List R3), InLinkBall F r L → IsEmbeddedPolygonalLink L) →
        InLinkBall F r G →
        ∀ (i : Fin G.length) (R : List R3) (U V₁ W : R3),
          G[i.val]'i.isLt = R ++ [U, V₁, W] →
          ∃ planes3D : List (R3 × ℝ),
            (∀ H ∈ planes3D, H.1 ≠ 0) ∧
            ∀ V_star : R3,
              ‖V_star - (F.getD i.val []).getD (R.length + 1) 0‖ < r →
              (∀ H ∈ planes3D, inner ℝ H.1 V_star ≠ H.2) →
              InLinkBall F r (G.set i.val (R ++ [U, V_star, W])) ∧
              plPolyImage (G[i.val]'i.isLt) ∩ convexHull ℝ ({V₁, V_star, W} : Set R3) =
                segment ℝ V₁ W ∧
              (∀ j : Fin G.length, j ≠ i →
                Disjoint (plPolyImage (G[j.val]'j.isLt)) (convexHull ℝ ({V₁, V_star, W} : Set R3))) ∧
              plPolyImage (R ++ [U, V_star, W]) ∩ convexHull ℝ ({U, V₁, V_star} : Set R3) =
                segment ℝ U V_star ∧
              (∀ j : Fin G.length, j ≠ i →
                Disjoint (plPolyImage (G[j.val]'j.isLt)) (convexHull ℝ ({U, V₁, V_star} : Set R3)))) :=
by
  have mkR3_0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have mkR3_1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have mkR3_2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have r3_eq_zero : ∀ u : R3, u 0 = 0 → u 1 = 0 → u 2 = 0 → u = 0 := by
    intro u h0 h1 h2
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have inner_r3_eq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  constructor
  · 
    intro v₀ r hr lines2D planes3D hLines hPlanes
    let ρ : ℝ := r / 4
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    let Lx : List ℝ :=
      lines2D.map (fun l => l.2 / l.1.1) ++ planes3D.map (fun H => H.2 / H.1 0)
    have hx_ex : (Set.Ioo (v₀ 0 - ρ) (v₀ 0 + ρ) \ {t | t ∈ Lx}).Nonempty :=
      ((Set.Ioo_infinite (by linarith)).sdiff Lx.finite_toSet).nonempty
    rcases hx_ex with ⟨x, hx_Ioo, hx_not⟩
    let Ly : List ℝ :=
      lines2D.map (fun l => (l.2 - l.1.1 * x) / l.1.2) ++
        planes3D.map (fun H => (H.2 - H.1 0 * x) / H.1 1)
    have hy_ex : (Set.Ioo (v₀ 1 - ρ) (v₀ 1 + ρ) \ {t | t ∈ Ly}).Nonempty :=
      ((Set.Ioo_infinite (by linarith)).sdiff Ly.finite_toSet).nonempty
    rcases hy_ex with ⟨y, hy_Ioo, hy_not⟩
    let Lz : List ℝ :=
      planes3D.map (fun H => (H.2 - H.1 0 * x - H.1 1 * y) / H.1 2)
    have hz_ex : (Set.Ioo (v₀ 2 - ρ) (v₀ 2 + ρ) \ {t | t ∈ Lz}).Nonempty :=
      ((Set.Ioo_infinite (by linarith)).sdiff Lz.finite_toSet).nonempty
    rcases hz_ex with ⟨z, hz_Ioo, hz_not⟩
    let v : R3 := BraidClosure.mkR3 x y z
    have hv0 : v 0 = x := mkR3_0 x y z
    have hv1 : v 1 = y := mkR3_1 x y z
    have hv2 : v 2 = z := mkR3_2 x y z
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hv0, hv1, hv2]
      rw [Real.sqrt_lt' hr]
      rcases hx_Ioo with ⟨hx1, hx2⟩
      rcases hy_Ioo with ⟨hy1, hy2⟩
      rcases hz_Ioo with ⟨hz1, hz2⟩
      have sx : (x - v₀ 0) ^ 2 < ρ ^ 2 := by nlinarith
      have sy : (y - v₀ 1) ^ 2 < ρ ^ 2 := by nlinarith
      have sz : (z - v₀ 2) ^ 2 < ρ ^ 2 := by nlinarith
      have hρ_eq : ρ = r / 4 := rfl
      nlinarith
    · intro l hl heq
      unfold dot2D projXY at heq
      rw [hv0, hv1] at heq
      by_cases hl2 : l.1.2 = 0
      · have hl1 : l.1.1 ≠ 0 := by
          intro h1
          apply hLines l hl
          exact Prod.ext h1 hl2
        have hx_eq : x = l.2 / l.1.1 := by
          rw [eq_div_iff hl1]
          rw [hl2] at heq
          linarith
        apply hx_not
        show x ∈ Lx
        exact List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, hx_eq.symm⟩)
      · have hy_eq : y = (l.2 - l.1.1 * x) / l.1.2 := by
          rw [eq_div_iff hl2]
          linarith
        apply hy_not
        show y ∈ Ly
        exact List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, hy_eq.symm⟩)
    · intro H hH heq
      rw [inner_r3_eq, hv0, hv1, hv2] at heq
      by_cases h2 : H.1 2 = 0
      · by_cases h1 : H.1 1 = 0
        · have h0 : H.1 0 ≠ 0 := by
            intro h0
            exact hPlanes H hH (r3_eq_zero H.1 h0 h1 h2)
          have hx_eq : x = H.2 / H.1 0 := by
            rw [eq_div_iff h0]
            rw [h1, h2] at heq
            linarith
          apply hx_not
          show x ∈ Lx
          exact List.mem_append_right _ (List.mem_map.mpr ⟨H, hH, hx_eq.symm⟩)
        · have hy_eq : y = (H.2 - H.1 0 * x) / H.1 1 := by
            rw [eq_div_iff h1]
            rw [h2] at heq
            linarith
          apply hy_not
          show y ∈ Ly
          exact List.mem_append_right _ (List.mem_map.mpr ⟨H, hH, hy_eq.symm⟩)
      · have hz_eq : z = (H.2 - H.1 0 * x - H.1 1 * y) / H.1 2 := by
          rw [eq_div_iff h2]
          linarith
        apply hz_not
        show z ∈ Lz
        exact List.mem_map.mpr ⟨H, hH, hz_eq.symm⟩

  · 
    have ortho_normal : ∀ u v : R3, v ≠ 0 →
        ∃ N : R3, N ≠ 0 ∧ inner ℝ N u = 0 ∧ inner ℝ N v = 0 := by
      intro u v hv
      by_cases hc : crossR3 u v = 0
      · have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by
          have h := congrArg (fun w : R3 => w 0) hc
          simpa [crossR3, mkR3_0] using h
        have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by
          have h := congrArg (fun w : R3 => w 2) hc
          simpa [crossR3, mkR3_2] using h
        by_cases hv01 : v 0 = 0 ∧ v 1 = 0
        · rcases hv01 with ⟨hv0, hv1⟩
          have hv2 : v 2 ≠ 0 := by
            intro hv2
            exact hv (r3_eq_zero v hv0 hv1 hv2)
          let N : R3 := BraidClosure.mkR3 0 (-v 2) (v 1)
          refine ⟨N, ?_, ?_, ?_⟩
          · intro hN
            have hN1 : -v 2 = 0 := by
              have h := congrArg (fun w : R3 => w 1) hN
              simpa [N, mkR3_1] using h
            exact hv2 (by linarith)
          · rw [inner_r3_eq]
            simp only [N, mkR3_0, mkR3_1, mkR3_2]
            linarith
          · rw [inner_r3_eq]
            simp only [N, mkR3_0, mkR3_1, mkR3_2]
            ring
        · let N : R3 := BraidClosure.mkR3 (-v 1) (v 0) 0
          refine ⟨N, ?_, ?_, ?_⟩
          · intro hN
            have hN0 : -v 1 = 0 := by
              have h := congrArg (fun w : R3 => w 0) hN
              simpa [N, mkR3_0] using h
            have hN1 : v 0 = 0 := by
              have h := congrArg (fun w : R3 => w 1) hN
              simpa [N, mkR3_1] using h
            exact hv01 ⟨hN1, by linarith⟩
          · rw [inner_r3_eq]
            simp only [N, mkR3_0, mkR3_1, mkR3_2]
            linarith
          · rw [inner_r3_eq]
            simp only [N, mkR3_0, mkR3_1, mkR3_2]
            ring
      · refine ⟨crossR3 u v, hc, ?_, ?_⟩
        · rw [inner_r3_eq]
          simp only [crossR3, mkR3_0, mkR3_1, mkR3_2]
          ring
        · rw [inner_r3_eq]
          simp only [crossR3, mkR3_0, mkR3_1, mkR3_2]
          ring

    have tri_foliate : ∀ A B C x : R3,
        x ∈ convexHull ℝ ({A, B, C} : Set R3) →
        ∃ y ∈ segment ℝ B C, x ∈ segment ℝ A y := by
      intro A B C x hx
      rw [convexHull_insert (Set.insert_nonempty B {C}), convexHull_pair] at hx
      rcases mem_convexJoin.mp hx with ⟨a, ha, y, hy, hxy⟩
      rw [Set.mem_singleton_iff.mp ha] at hxy
      exact ⟨y, hy, hxy⟩

    have seg_sub_base : ∀ {X Y Base : R3} {a b : ℝ}, a + b = 1 →
        (a • X + b • Y) - Base = a • (X - Base) + b • (Y - Base) := by
      intro X Y Base a b hab
      calc (a • X + b • Y) - Base
        _ = (a • X + b • Y) - (a + b) • Base := by rw [hab, one_smul]
        _ = a • (X - Base) + b • (Y - Base) := by rw [add_smul, smul_sub, smul_sub]; abel

    have adj_corner_tri_inter : ∀ P Q R₀ S N : R3,
        segment ℝ P Q ∩ segment ℝ Q R₀ ⊆ {Q} →
        inner ℝ N (P - Q) = 0 →
        inner ℝ N (R₀ - Q) = 0 →
        inner ℝ N S ≠ inner ℝ N Q →
        segment ℝ P Q ∩ convexHull ℝ ({Q, R₀, S} : Set R3) = {Q} := by
      intro P Q R₀ S N hCor hNP hNR hNS
      apply Set.Subset.antisymm
      · rintro x ⟨hxPQ, hxHull⟩
        have hxPQ_orig := hxPQ
        rcases hxPQ with ⟨a, b, ha, hb, hab, rfl⟩
        have hxN0 : inner ℝ N ((a • P + b • Q) - Q) = 0 := by
          rw [seg_sub_base hab, sub_self, smul_zero, add_zero, inner_smul_right, hNP, mul_zero]
        obtain ⟨y, hyRS, hxy⟩ := tri_foliate Q R₀ S (a • P + b • Q) hxHull
        rcases hyRS with ⟨c, d, hc, hd, hcd, rfl⟩
        rcases hxy with ⟨p, q, hp, hq, hpq, hxy_eq⟩
        have hyN : inner ℝ N ((c • R₀ + d • S) - Q) = d * (inner ℝ N S - inner ℝ N Q) := by
          rw [seg_sub_base hcd, inner_add_right, inner_smul_right, inner_smul_right,
              hNR, mul_zero, zero_add, inner_sub_right]
        have hxN1 : inner ℝ N ((p • Q + q • (c • R₀ + d • S)) - Q) =
            (q * d) * (inner ℝ N S - inner ℝ N Q) := by
          rw [seg_sub_base hpq, sub_self, smul_zero, zero_add, inner_smul_right, hyN, mul_assoc]
        rw [hxy_eq] at hxN1
        rw [hxN0] at hxN1
        have hgap : inner ℝ N S - inner ℝ N Q ≠ 0 := sub_ne_zero.mpr hNS
        have hqd : q * d = 0 := (mul_eq_zero.mp hxN1.symm).resolve_right hgap
        rcases mul_eq_zero.mp hqd with hq0 | hd0
        · have hp1 : p = 1 := by linarith
          rw [← hxy_eq, hp1, hq0, one_smul, zero_smul, add_zero]
          exact rfl
        · have hc1 : c = 1 := by linarith
          have hxQR : a • P + b • Q ∈ segment ℝ Q R₀ := by
            rw [← hxy_eq, hc1, hd0, one_smul, zero_smul, add_zero]
            exact ⟨p, q, hp, hq, hpq, rfl⟩
          exact hCor ⟨hxPQ_orig, hxQR⟩
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨right_mem_segment ℝ P Q, subset_convexHull ℝ _ (by simp)⟩

    have cross_pivot_tri_inter : ∀ P Q R₀ S N : R3,
        R₀ ∉ segment ℝ P Q →
        inner ℝ N (P - Q) = 0 →
        inner ℝ N (R₀ - Q) = 0 →
        inner ℝ N S ≠ inner ℝ N Q →
        segment ℝ S R₀ ∩ convexHull ℝ ({P, Q, S} : Set R3) = {S} := by
      intro P Q R₀ S N hNot hNP hNR hNS
      apply Set.Subset.antisymm
      · rintro x ⟨hxSR, hxHull⟩
        have hSet : ({P, Q, S} : Set R3) = {S, P, Q} := by
          ext w; simp [or_comm, or_left_comm]
        rw [hSet] at hxHull
        obtain ⟨z, hzPQ, hxz⟩ := tri_foliate S P Q x hxHull
        have hzPQ_orig := hzPQ
        rcases hzPQ with ⟨c, d, hc, hd, hcd, hzeq⟩
        have hzN : inner ℝ N (z - Q) = 0 := by
          rw [← hzeq, seg_sub_base hcd, sub_self, smul_zero, add_zero,
              inner_smul_right, hNP, mul_zero]
        rcases hxSR with ⟨a, b, ha, hb, hab, rfl⟩
        rcases hxz with ⟨p, q, hp, hq, hpq, hxz_eq⟩
        have hxN_a : inner ℝ N ((a • S + b • R₀) - Q) = a * (inner ℝ N S - inner ℝ N Q) := by
          rw [seg_sub_base hab, inner_add_right, inner_smul_right, inner_smul_right,
              hNR, mul_zero, add_zero, inner_sub_right]
        have hxN_p : inner ℝ N ((p • S + q • z) - Q) = p * (inner ℝ N S - inner ℝ N Q) := by
          rw [seg_sub_base hpq, inner_add_right, inner_smul_right, inner_smul_right,
              hzN, mul_zero, add_zero, inner_sub_right]
        rw [hxz_eq] at hxN_p
        have hgap : inner ℝ N S - inner ℝ N Q ≠ 0 := sub_ne_zero.mpr hNS
        have hap : a = p := mul_right_cancel₀ hgap (hxN_a.symm.trans hxN_p)
        have hbq : b = q := by linarith
        have hsub0 : b • (R₀ - z) = 0 := by
          rw [smul_sub, sub_eq_zero]
          have h1 : a • S + b • R₀ = a • S + b • z := by
            simpa [hap, hbq] using hxz_eq.symm
          exact add_left_cancel h1
        rcases smul_eq_zero.mp hsub0 with hb0 | hRz0
        · have ha1 : a = 1 := by linarith
          rw [ha1, hb0, one_smul, zero_smul, add_zero]
          exact rfl
        · exfalso
          apply hNot
          rw [sub_eq_zero.mp hRz0]
          exact hzPQ_orig
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨left_mem_segment ℝ S R₀, subset_convexHull ℝ _ (by simp)⟩

    have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
        L.getD c [] = L[c]'hc := by
      intro L c hc
      simp [List.getD, List.getElem?_eq_getElem hc]

    have getElem_eq_getD_zero : ∀ (Q : List R3) (k : ℕ) (hk : k < Q.length),
        Q[k]'hk = Q.getD k 0 := by
      intro Q k hk
      simp [List.getD, List.getElem?_eq_getElem hk]

    intro hSegChar F G r hr hBall hG i R U V₁ W hGi
    let m : ℕ := R.length
    let n : ℕ := m + 3
    let P : R3 → List R3 := fun y => R ++ [U, y, W]
    have hP_len : ∀ y : R3, (P y).length = n := by
      intro y; simp [P, n, m]
    have hP_get_lt : ∀ (y : R3) {k : ℕ} (hk : k < m),
        (P y)[k]'(by rw [hP_len]; omega) = R[k]'hk := by
      intro y k hk
      exact List.getElem_append_left hk
    have hP_get_m : ∀ y : R3, (P y)[m]'(by rw [hP_len]; omega) = U := by
      intro y
      dsimp only [P]
      rw [List.getElem_append_right (le_refl R.length)]
      simp
    have hP_get_m1 : ∀ y : R3, (P y)[m + 1]'(by rw [hP_len]; omega) = y := by
      intro y
      dsimp only [P]
      rw [List.getElem_append_right (by dsimp [m]; omega)]
      have hsub : m + 1 - R.length = 1 := by dsimp [m]; omega
      simp [hsub]
    have hP_get_m2 : ∀ y : R3, (P y)[m + 2]'(by rw [hP_len]; omega) = W := by
      intro y
      dsimp only [P]
      rw [List.getElem_append_right (by dsimp [m]; omega)]
      have hsub : m + 2 - R.length = 2 := by dsimp [m]; omega
      simp [hsub]
    have hP_get_ne : ∀ (y₁ y₂ : R3) {k : ℕ} (hk : k < n), k ≠ m + 1 →
        (P y₁)[k]'(by rw [hP_len]; exact hk) = (P y₂)[k]'(by rw [hP_len]; exact hk) := by
      intro y₁ y₂ k hk hne
      by_cases hlt : k < m
      · rw [hP_get_lt y₁ hlt, hP_get_lt y₂ hlt]
      · by_cases hkm : k = m
        · subst hkm; rw [hP_get_m, hP_get_m]
        · have hkm2 : k = m + 2 := by omega
          subst hkm2; rw [hP_get_m2, hP_get_m2]

    let k_prev : ℕ := if m = 0 then 2 else m - 1
    have hk_prev_lt : k_prev < n := by
      dsimp [k_prev, n]; split_ifs <;> omega
    have hk_prev_ne_m1 : k_prev ≠ m + 1 := by
      dsimp [k_prev]; split_ifs <;> omega
    have hk_prev_mod1 : (k_prev + 1) % n = m := by
      dsimp [k_prev, n]
      split_ifs with hm0
      · rw [hm0]
      · rw [show m - 1 + 1 = m by omega]
        exact Nat.mod_eq_of_lt (by omega)
    have hk_prev_mod2 : (k_prev + 2) % n = m + 1 := by
      dsimp [k_prev, n]
      split_ifs with hm0
      · rw [hm0]
      · rw [show m - 1 + 2 = m + 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)

    let Z : R3 := (P V₁)[0]'(by rw [hP_len]; omega)
    let Y : R3 := (P V₁)[k_prev]'(by rw [hP_len]; exact hk_prev_lt)
    have hP_get_0 : ∀ y : R3, (P y)[0]'(by rw [hP_len]; omega) = Z := by
      intro y
      exact hP_get_ne y V₁ (by omega) (by omega)
    have hP_get_prev : ∀ y : R3, (P y)[k_prev]'(by rw [hP_len]; exact hk_prev_lt) = Y := by
      intro y
      exact hP_get_ne y V₁ hk_prev_lt hk_prev_ne_m1

    let edgeSeg : ∀ (Q : List R3), Fin Q.length → Set R3 := fun Q k =>
      segment ℝ (Q[k.val]'k.isLt)
        (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))

    have hedge_m : ∀ (y : R3) (hk : m < (P y).length),
        edgeSeg (P y) ⟨m, hk⟩ = segment ℝ U y := by
      intro y hk
      dsimp [edgeSeg]
      have hmod : (m + 1) % (P y).length = m + 1 := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod, hP_get_m, hP_get_m1]

    have hedge_m1 : ∀ (y : R3) (hk : m + 1 < (P y).length),
        edgeSeg (P y) ⟨m + 1, hk⟩ = segment ℝ y W := by
      intro y hk
      dsimp [edgeSeg]
      have hmod : (m + 1 + 1) % (P y).length = m + 2 := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod, hP_get_m1, hP_get_m2]

    have hedge_m2 : ∀ (y : R3) (hk : m + 2 < (P y).length),
        edgeSeg (P y) ⟨m + 2, hk⟩ = segment ℝ Z W := by
      intro y hk
      dsimp [edgeSeg]
      have hmod : (m + 2 + 1) % (P y).length = 0 := by
        rw [hP_len]
        have heq : m + 2 + 1 = n := by omega
        rw [heq]
        exact Nat.mod_self n
      simp only [hmod, hP_get_m2, hP_get_0]
      exact segment_symm ℝ W Z

    have hedge_prev : ∀ (y : R3) (hk : k_prev < (P y).length),
        edgeSeg (P y) ⟨k_prev, hk⟩ = segment ℝ Y U := by
      intro y hk
      dsimp [edgeSeg]
      have hmod : (k_prev + 1) % (P y).length = m := by
        rw [hP_len]; exact hk_prev_mod1
      simp only [hmod, hP_get_prev, hP_get_m]

    have hedge_inv : ∀ (y₁ y₂ : R3) {k : ℕ} (hk₁ : k < (P y₁).length) (hk₂ : k < (P y₂).length),
        k ≠ m → k ≠ m + 1 →
        edgeSeg (P y₁) ⟨k, hk₁⟩ = edgeSeg (P y₂) ⟨k, hk₂⟩ := by
      intro y₁ y₂ k hk₁ hk₂ hkm hkm1
      dsimp [edgeSeg]
      have hkn : k < n := by rwa [hP_len] at hk₁
      have hnext_lt : (k + 1) % n < n := Nat.mod_lt _ (by omega)
      have hnext_ne : (k + 1) % n ≠ m + 1 := by
        by_cases hlt : k < m
        · rw [Nat.mod_eq_of_lt (by omega : k + 1 < n)]
          omega
        · have hkm2 : k = m + 2 := by omega
          rw [hkm2, show m + 2 + 1 = n by omega, Nat.mod_self]
          omega
      have hv1 : (P y₁)[k]'hk₁ = (P y₂)[k]'hk₂ := hP_get_ne y₁ y₂ hkn hkm1
      have hv2 : (P y₁)[(k + 1) % (P y₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)) =
          (P y₂)[(k + 1) % (P y₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂)) := by
        have h1 : (P y₁)[(k + 1) % (P y₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)) =
            (P y₁)[(k + 1) % n]'(by rw [hP_len]; exact hnext_lt) := by
          congr 1; rw [hP_len]
        have h2 : (P y₂)[(k + 1) % (P y₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂)) =
            (P y₂)[(k + 1) % n]'(by rw [hP_len]; exact hnext_lt) := by
          congr 1; rw [hP_len]
        rw [h1, h2]
        exact hP_get_ne y₁ y₂ hnext_lt hnext_ne
      rw [hv1, hv2]

    
    have hEmb_G : IsEmbeddedPolygonalLink G := hBall G hG
    have hSimple_PG : IsSimplePoly (P V₁) := by
      have hmem : G[i.val]'i.isLt ∈ G := List.getElem_mem i.isLt
      rw [hGi] at hmem
      exact hEmb_G.2.1 (P V₁) hmem
    obtain ⟨hImg_PG, hImp_PG⟩ := hSegChar (P V₁) (by rw [hP_len]; omega)
    have hSeg_PG : SegmentSimple (P V₁) := hImp_PG hSimple_PG
    rcases hSeg_PG with ⟨_, hPG_ne, hPG_adj, _⟩

    have hUV₁ : U ≠ V₁ := by
      have h := hPG_ne ⟨m, by rw [hP_len]; omega⟩
      have hmod : (m + 1) % (P V₁).length = m + 1 := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      simpa only [hmod, hP_get_m, hP_get_m1] using h

    have hV₁W : V₁ ≠ W := by
      have h := hPG_ne ⟨m + 1, by rw [hP_len]; omega⟩
      have hmod : (m + 1 + 1) % (P V₁).length = m + 2 := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      simpa only [hmod, hP_get_m1, hP_get_m2] using h

    have hCor_V₁ : segment ℝ U V₁ ∩ segment ℝ V₁ W ⊆ {V₁} := by
      have h := hPG_adj ⟨m, by rw [hP_len]; omega⟩
      have hmod1 : (m + 1) % (P V₁).length = m + 1 := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (m + 2) % (P V₁).length = m + 2 := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      simpa only [hmod1, hmod2, hP_get_m, hP_get_m1, hP_get_m2] using h

    have hW_not_UV₁ : W ∉ segment ℝ U V₁ := by
      intro hmem
      have hW_eq : W = V₁ := hCor_V₁ ⟨hmem, right_mem_segment ℝ V₁ W⟩
      exact hV₁W hW_eq.symm

    have hCor_W : segment ℝ Z W ∩ segment ℝ W V₁ ⊆ {W} := by
      have h := hPG_adj ⟨m + 1, by rw [hP_len]; omega⟩
      have hmod1 : (m + 1 + 1) % (P V₁).length = m + 2 := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (m + 1 + 2) % (P V₁).length = 0 := by
        rw [hP_len, show m + 1 + 2 = n by omega]
        exact Nat.mod_self n
      have h' : segment ℝ V₁ W ∩ segment ℝ W Z ⊆ {W} := by
        simpa only [hmod1, hmod2, hP_get_m1, hP_get_m2, hP_get_0] using h
      rw [segment_symm ℝ Z W, segment_symm ℝ W V₁, Set.inter_comm]
      exact h'

    have hCor_U : segment ℝ Y U ∩ segment ℝ U V₁ ⊆ {U} := by
      have h := hPG_adj ⟨k_prev, by rw [hP_len]; exact hk_prev_lt⟩
      have hmod1 : (k_prev + 1) % (P V₁).length = m := by
        rw [hP_len]; exact hk_prev_mod1
      have hmod2 : (k_prev + 2) % (P V₁).length = m + 1 := by
        rw [hP_len]; exact hk_prev_mod2
      simpa only [hmod1, hmod2, hP_get_prev, hP_get_m, hP_get_m1] using h

    obtain ⟨N_ZW, hN_ZW_nz, hN_ZW_Z, hN_ZW_V₁⟩ :=
      ortho_normal (Z - W) (V₁ - W) (sub_ne_zero.mpr hV₁W)
    obtain ⟨N_UW, hN_UW_nz, hN_UW_U, hN_UW_W⟩ :=
      ortho_normal (U - V₁) (W - V₁) (sub_ne_zero.mpr hV₁W.symm)
    obtain ⟨N_YU, hN_YU_nz, hN_YU_Y, hN_YU_V₁⟩ :=
      ortho_normal (Y - U) (V₁ - U) (sub_ne_zero.mpr hUV₁.symm)

    let planes3D : List (R3 × ℝ) :=
      [(N_ZW, inner ℝ N_ZW W), (N_UW, inner ℝ N_UW V₁), (N_YU, inner ℝ N_YU U)]
    refine ⟨planes3D, ?_, ?_⟩
    · intro H hH
      simp only [planes3D, List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl | rfl
      · exact hN_ZW_nz
      · exact hN_UW_nz
      · exact hN_YU_nz
    · intro V_star hV_ball hV_avoid
      have hAv_ZW : inner ℝ N_ZW V_star ≠ inner ℝ N_ZW W :=
        hV_avoid (N_ZW, inner ℝ N_ZW W) (by simp [planes3D])
      have hAv_UW : inner ℝ N_UW V_star ≠ inner ℝ N_UW V₁ :=
        hV_avoid (N_UW, inner ℝ N_UW V₁) (by simp [planes3D])
      have hAv_YU : inner ℝ N_YU V_star ≠ inner ℝ N_YU U :=
        hV_avoid (N_YU, inner ℝ N_YU U) (by simp [planes3D])

      
      rcases hG with ⟨⟨hlen_GF, hclen_GF⟩, hdist_GF⟩
      let F₀ : R3 := (F.getD i.val []).getD (m + 1) 0
      have hi_F : i.val < F.length := hlen_GF ▸ i.isLt
      have hGi_getD : G.getD i.val [] = P V₁ := by
        rw [getD_nil_eq G i.val i.isLt]
        exact hGi
      have hFi_len : (F.getD i.val []).length = n := by
        rw [← hclen_GF i.val, hGi_getD, hP_len]
      have hV₁_ball : ‖V₁ - F₀‖ < r := by
        have hd := hdist_GF i.val hi_F (m + 1) (by rw [hFi_len]; omega)
        have hV₁_getD : (G.getD i.val []).getD (m + 1) 0 = V₁ := by
          rw [hGi_getD, ← getElem_eq_getD_zero (P V₁) (m + 1) (by rw [hP_len]; omega)]
          exact hP_get_m1 V₁
        rwa [hV₁_getD] at hd

      have hMy_ball : ∀ y ∈ segment ℝ V₁ V_star,
          InLinkBall F r (G.set i.val (P y)) := by
        intro y hy
        have hy_mem_ball : y ∈ Metric.ball F₀ r := by
          apply (convex_ball F₀ r).segment_subset
          · rw [Metric.mem_ball, dist_eq_norm]; exact hV₁_ball
          · rw [Metric.mem_ball, dist_eq_norm]; exact hV_ball
          · exact hy
        have hy_norm : ‖y - F₀‖ < r := by
          rwa [Metric.mem_ball, dist_eq_norm] at hy_mem_ball
        let M := G.set i.val (P y)
        have hM_len : M.length = G.length := List.length_set
        refine ⟨⟨hM_len.trans hlen_GF, ?_⟩, ?_⟩
        · intro c
          by_cases hc : c < G.length
          · rw [getD_nil_eq M c (by omega), ← hclen_GF c, getD_nil_eq G c hc]
            by_cases hci : c = i.val
            · subst hci
              simp [M, hGi, P]
            · have hne : i.val ≠ c := Ne.symm hci
              simp only [M, List.getElem_set_ne hne]
          · have hcM : M.length ≤ c := by omega
            have hcG : G.length ≤ c := by omega
            have hMc : M.getD c [] = [] := by
              unfold List.getD; rw [List.getElem?_eq_none hcM]; rfl
            have hGc : G.getD c [] = [] := by
              unfold List.getD; rw [List.getElem?_eq_none hcG]; rfl
            rw [hMc, ← hclen_GF c, hGc]
        · intro c hcF k hkF
          have hcG : c < G.length := hlen_GF.symm ▸ hcF
          have hcM : c < M.length := by omega
          by_cases hci : c = i.val
          · subst hci
            have hM_c : M.getD i.val [] = P y := by
              rw [getD_nil_eq M i.val hcM]
              simp [M]
            rw [hM_c]
            have hkn : k < n := by rwa [hFi_len] at hkF
            by_cases hkm1 : k = m + 1
            · subst hkm1
              rw [← getElem_eq_getD_zero (P y) (m + 1) (by rw [hP_len]; omega), hP_get_m1]
              exact hy_norm
            · rw [← getElem_eq_getD_zero (P y) k (by rw [hP_len]; exact hkn),
                  hP_get_ne y V₁ hkn hkm1,
                  getElem_eq_getD_zero (P V₁) k (by rw [hP_len]; exact hkn),
                  ← hGi_getD]
              exact hdist_GF i.val hcF k hkF
          · have hne : i.val ≠ c := Ne.symm hci
            have hM_c : M.getD c [] = G.getD c [] := by
              rw [getD_nil_eq M c hcM, getD_nil_eq G c hcG]
              simp [M, hne]
            rw [hM_c]
            exact hdist_GF c hcF k hkF

      have hPy_props : ∀ y ∈ segment ℝ V₁ V_star,
          plPolyImage (P y) = plEdgeUnion (P y) ∧
          SegmentSimple (P y) ∧
          (∀ j : Fin G.length, j ≠ i →
            Disjoint (plPolyImage (G[j.val]'j.isLt)) (plEdgeUnion (P y))) := by
        intro y hy
        let M := G.set i.val (P y)
        have hEmb_M : IsEmbeddedPolygonalLink M := hBall M (hMy_ball y hy)
        have hiM : i.val < M.length := by simp [M, i.isLt]
        have hMi : M[i.val]'hiM = P y := by simp [M]
        have hSimple_Py : IsSimplePoly (P y) := by
          have hmem : M[i.val]'hiM ∈ M := List.getElem_mem hiM
          rw [hMi] at hmem
          exact hEmb_M.2.1 (P y) hmem
        obtain ⟨hImg_y, hImp_y⟩ := hSegChar (P y) (by rw [hP_len]; omega)
        refine ⟨hImg_y, hImp_y hSimple_Py, ?_⟩
        intro j hj
        have hjM : j.val < M.length := by simp [M, j.isLt]
        have hne_val : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        have hMj : M[j.val]'hjM = G[j.val]'j.isLt := by simp [M, hne_val]
        have hne_fin : (⟨j.val, hjM⟩ : Fin M.length) ≠ ⟨i.val, hiM⟩ := by
          intro heq
          exact hne_val (congrArg Fin.val heq).symm
        have hDisj := hEmb_M.2.2 ⟨j.val, hjM⟩ ⟨i.val, hiM⟩ hne_fin
        simpa only [hMj, hMi, hImg_y] using hDisj

      have hSub_Uy : ∀ y : R3, segment ℝ U y ⊆ plEdgeUnion (P y) := by
        intro y x hx
        rw [plEdgeUnion, Set.mem_iUnion]
        have hm_lt : m < (P y).length := by rw [hP_len]; omega
        refine ⟨⟨m, hm_lt⟩, ?_⟩
        change x ∈ edgeSeg (P y) ⟨m, hm_lt⟩
        rwa [hedge_m y hm_lt]

      have hSub_yW : ∀ y : R3, segment ℝ y W ⊆ plEdgeUnion (P y) := by
        intro y x hx
        rw [plEdgeUnion, Set.mem_iUnion]
        have hm1_lt : m + 1 < (P y).length := by rw [hP_len]; omega
        refine ⟨⟨m + 1, hm1_lt⟩, ?_⟩
        change x ∈ edgeSeg (P y) ⟨m + 1, hm1_lt⟩
        rwa [hedge_m1 y hm1_lt]

      have hTri1_perm : ({V₁, V_star, W} : Set R3) = {W, V₁, V_star} := by
        ext x; simp [or_comm, or_left_comm]
      have hTri1_perm2 : ({V₁, V_star, W} : Set R3) = {V₁, W, V_star} := by
        ext x; simp [or_comm]

      refine ⟨hMy_ball V_star (right_mem_segment ℝ V₁ V_star), ?_, ?_, ?_, ?_⟩
      · 
        rw [hGi, hImg_PG]
        apply Set.Subset.antisymm
        · rintro x ⟨hxEdge, hxHull⟩
          rw [plEdgeUnion, Set.mem_iUnion] at hxEdge
          rcases hxEdge with ⟨⟨kv, hkv⟩, hxk⟩
          change x ∈ edgeSeg (P V₁) ⟨kv, hkv⟩ at hxk
          have hkn : kv < n := by
            have h := hkv
            rwa [hP_len] at h
          by_cases hkm : kv = m
          · subst hkm
            rw [hedge_m V₁] at hxk
            rw [hTri1_perm2] at hxHull
            have h1 := adj_corner_tri_inter U V₁ W V_star N_UW hCor_V₁ hN_UW_U hN_UW_W hAv_UW
            have hx_eq : x = V₁ := by
              have hmem : x ∈ ({V₁} : Set R3) := h1 ▸ ⟨hxk, hxHull⟩
              exact hmem
            rw [hx_eq]
            exact left_mem_segment ℝ V₁ W
          · by_cases hkm1 : kv = m + 1
            · subst hkm1
              rw [hedge_m1 V₁] at hxk
              exact hxk
            · by_cases hkm2 : kv = m + 2
              · subst hkm2
                rw [hedge_m2 V₁] at hxk
                rw [hTri1_perm] at hxHull
                have h1 := adj_corner_tri_inter Z W V₁ V_star N_ZW hCor_W hN_ZW_Z hN_ZW_V₁ hAv_ZW
                have hx_eq : x = W := by
                  have hmem : x ∈ ({W} : Set R3) := h1 ▸ ⟨hxk, hxHull⟩
                  exact hmem
                rw [hx_eq]
                exact right_mem_segment ℝ V₁ W
              · exfalso
                have hk_lt_m : kv < m := by omega
                rw [hTri1_perm] at hxHull
                obtain ⟨y, hy, hxy⟩ := tri_foliate W V₁ V_star x hxHull
                rw [segment_symm ℝ W y] at hxy
                have hSeg_y := (hPy_props y hy).2.1
                rcases hSeg_y with ⟨_, _, _, hDisj_y⟩
                have hk_y : kv < (P y).length := by rw [hP_len]; omega
                have hm1_y : m + 1 < (P y).length := by rw [hP_len]; omega
                have hxk_y : x ∈ edgeSeg (P y) ⟨kv, hk_y⟩ := by
                  rwa [← hedge_inv V₁ y hkv hk_y hkm hkm1]
                have hxy_edge : x ∈ edgeSeg (P y) ⟨m + 1, hm1_y⟩ := by
                  rwa [hedge_m1 y hm1_y]
                have hne1 : kv ≠ m + 1 := hkm1
                have hne2 : (kv + 1) % (P y).length ≠ m + 1 := by
                  rw [hP_len, Nat.mod_eq_of_lt (by omega : kv + 1 < n)]
                  omega
                have hne3 : (m + 1 + 1) % (P y).length ≠ kv := by
                  rw [hP_len, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < n)]
                  omega
                have hD := hDisj_y ⟨kv, hk_y⟩ ⟨m + 1, hm1_y⟩ hne1 hne2 hne3
                exact Set.disjoint_left.mp hD hxk_y hxy_edge
        · intro x hx
          refine ⟨hSub_yW V₁ hx, ?_⟩
          exact (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) hx

      · 
        intro j hj
        rw [Set.disjoint_left]
        intro x hxGj hxHull
        rw [hTri1_perm] at hxHull
        obtain ⟨y, hy, hxy⟩ := tri_foliate W V₁ V_star x hxHull
        rw [segment_symm ℝ W y] at hxy
        have hDisj_other := (hPy_props y hy).2.2 j hj
        exact Set.disjoint_left.mp hDisj_other hxGj (hSub_yW y hxy)

      · 
        have hImg_PVstar := (hPy_props V_star (right_mem_segment ℝ V₁ V_star)).1
        change plPolyImage (P V_star) ∩ convexHull ℝ ({U, V₁, V_star} : Set R3) = segment ℝ U V_star
        rw [hImg_PVstar]
        apply Set.Subset.antisymm
        · rintro x ⟨hxEdge, hxHull⟩
          rw [plEdgeUnion, Set.mem_iUnion] at hxEdge
          rcases hxEdge with ⟨⟨kv, hkv⟩, hxk⟩
          change x ∈ edgeSeg (P V_star) ⟨kv, hkv⟩ at hxk
          have hkn : kv < n := by
            have h := hkv
            rwa [hP_len] at h
          by_cases hkm : kv = m
          · subst hkm
            rw [hedge_m V_star] at hxk
            exact hxk
          · by_cases hkm1 : kv = m + 1
            · subst hkm1
              rw [hedge_m1 V_star] at hxk
              have h1 := cross_pivot_tri_inter U V₁ W V_star N_UW hW_not_UV₁ hN_UW_U hN_UW_W hAv_UW
              have hx_eq : x = V_star := by
                have hmem : x ∈ ({V_star} : Set R3) := h1 ▸ ⟨hxk, hxHull⟩
                exact hmem
              rw [hx_eq]
              exact right_mem_segment ℝ U V_star
            · by_cases hkprev : kv = k_prev
              · subst hkprev
                rw [hedge_prev V_star] at hxk
                have h1 := adj_corner_tri_inter Y U V₁ V_star N_YU hCor_U hN_YU_Y hN_YU_V₁ hAv_YU
                have hx_eq : x = U := by
                  have hmem : x ∈ ({U} : Set R3) := h1 ▸ ⟨hxk, hxHull⟩
                  exact hmem
                rw [hx_eq]
                exact left_mem_segment ℝ U V_star
              · exfalso
                have hm_pos : 1 ≤ m := by
                  by_contra hm0
                  have hm_z : m = 0 := by omega
                  have hk2 : k_prev = 2 := by simp [k_prev, hm_z]
                  omega
                have hk_ne_m_sub1 : kv ≠ m - 1 := by
                  intro heq
                  apply hkprev
                  simp [k_prev, show m ≠ 0 by omega, heq]
                obtain ⟨y, hy, hxy⟩ := tri_foliate U V₁ V_star x hxHull
                have hSeg_y := (hPy_props y hy).2.1
                rcases hSeg_y with ⟨_, _, _, hDisj_y⟩
                have hk_y : kv < (P y).length := by rw [hP_len]; exact hkn
                have hm_y : m < (P y).length := by rw [hP_len]; omega
                have hxk_y : x ∈ edgeSeg (P y) ⟨kv, hk_y⟩ := by
                  rwa [← hedge_inv V_star y hkv hk_y hkm hkm1]
                have hxy_edge : x ∈ edgeSeg (P y) ⟨m, hm_y⟩ := by
                  rwa [hedge_m y hm_y]
                have hne1 : kv ≠ m := hkm
                have hne2 : (kv + 1) % (P y).length ≠ m := by
                  rw [hP_len]
                  by_cases hk_m2 : kv = m + 2
                  · rw [hk_m2, show m + 2 + 1 = n by omega, Nat.mod_self]
                    omega
                  · rw [Nat.mod_eq_of_lt (by omega : kv + 1 < n)]
                    omega
                have hne3 : (m + 1) % (P y).length ≠ kv := by
                  rw [hP_len, Nat.mod_eq_of_lt (by omega : m + 1 < n)]
                  exact Ne.symm hkm1
                have hD := hDisj_y ⟨kv, hk_y⟩ ⟨m, hm_y⟩ hne1 hne2 hne3
                exact Set.disjoint_left.mp hD hxk_y hxy_edge
        · intro x hx
          refine ⟨hSub_Uy V_star hx, ?_⟩
          exact (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) hx

      · 
        intro j hj
        rw [Set.disjoint_left]
        intro x hxGj hxHull
        obtain ⟨y, hy, hxy⟩ := tri_foliate U V₁ V_star x hxHull
        have hDisj_other := (hPy_props y hy).2.2 j hj
        exact Set.disjoint_left.mp hDisj_other hxGj (hSub_Uy y hxy)


theorem tail_insert_and_replace_regularity_lines : ∀ (G : List (List R3)),
      IsRegularPolygonalLink G →
      ∀ (i : Fin G.length) (R : List R3) (U V₁ W : R3),
        G[i.val]'i.isLt = R ++ [U, V₁, W] →
        ∃ lines2D : List ((ℝ × ℝ) × ℝ),
          (∀ l ∈ lines2D, l.1 ≠ (0, 0)) ∧
          ∀ V_star : R3,
            (∀ l ∈ lines2D, dot2D l.1 (projXY V_star) ≠ l.2) →
            det2XY V₁ V_star W ≠ 0 ∧
            det2XY U V₁ V_star ≠ 0 ∧
            (IsEmbeddedPolygonalLink (G.set i.val (R ++ [U, V₁, V_star, W])) →
              IsRegularPolygonalLink (G.set i.val (R ++ [U, V₁, V_star, W]))) ∧
            (IsEmbeddedPolygonalLink (G.set i.val (R ++ [U, V_star, W])) →
              IsRegularPolygonalLink (G.set i.val (R ++ [U, V_star, W]))) :=
by
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have getD_append_left : ∀ (A B : List R3) (k : ℕ), k < A.length →
      (A ++ B).getD k 0 = A.getD k 0 := by
    intro A B k hk
    have hk' : k < (A ++ B).length := by simp; omega
    rw [← getElem_eq_getD_zero _ _ hk', ← getElem_eq_getD_zero _ _ hk,
        List.getElem_append_left hk]

  have getD_append_right : ∀ (A B : List R3) (k : ℕ),
      A.length ≤ k → k < A.length + B.length →
      (A ++ B).getD k 0 = B.getD (k - A.length) 0 := by
    intro A B k hle hk
    have hk' : k < (A ++ B).length := by simpa using hk
    have hkB : k - A.length < B.length := by omega
    rw [← getElem_eq_getD_zero _ _ hk', ← getElem_eq_getD_zero _ _ hkB,
        List.getElem_append_right hle]

  have getD_set_self : ∀ (L : List (List R3)) (idx : ℕ) (hidx : idx < L.length) (P : List R3),
      (L.set idx P).getD idx [] = P := by
    intro L idx hidx P
    have hidx' : idx < (L.set idx P).length := by simp [hidx]
    rw [getD_nil_eq _ _ hidx']
    simp

  have getD_set_ne : ∀ (L : List (List R3)) (idx c : ℕ) (hc : c < L.length) (P : List R3),
      c ≠ idx → (L.set idx P).getD c [] = L.getD c [] := by
    intro L idx c hc P hne
    have hc' : c < (L.set idx P).length := by simp [hc]
    rw [getD_nil_eq _ _ hc', getD_nil_eq _ _ hc]
    have hne' : idx ≠ c := Ne.symm hne
    simp [hne']

  have projXY_affine : ∀ (a b : ℝ) (p q : R3),
      projXY (a • p + b • q) = a • projXY p + b • projXY q := by
    intro a b p q
    ext <;> simp [projXY, PiLp.add_apply, PiLp.smul_apply]

  have plCurve_seg : ∀ (V : List R3), 1 ≤ V.length → ∀ k < V.length,
      ∀ α ∈ Set.Ico (0 : ℝ) 1,
      plCurve V ((k : ℝ) + α) =
        (1 - α) • V.getD k 0 + α • V.getD ((k + 1) % V.length) 0 := by
    intro V hV k hk α ⟨hα0, hα1⟩
    have hne : V.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := by exact_mod_cast (show 0 < V.length by omega)
    have hk1_le : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast (show k + 1 ≤ V.length by omega)
    have ht0 : 0 ≤ (k : ℝ) + α := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have htn : (k : ℝ) + α < (V.length : ℝ) := by linarith
    have hfl_div : Int.floor (((k : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht0 hn_pos.le, (div_lt_one hn_pos).mpr htn⟩
    have hfl_α : Int.floor α = 0 := Int.floor_eq_zero_iff.mpr ⟨hα0, hα1⟩
    have hfl_k : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_natCast_add k α, hfl_α, add_zero]
    unfold plCurve
    rw [dif_neg hne]
    dsimp only
    simp only [getElem_eq_getD_zero]
    have hs_eq : (k : ℝ) + α - (V.length : ℝ) *
        (Int.floor (((k : ℝ) + α) / (V.length : ℝ)) : ℝ) = (k : ℝ) + α := by
      rw [hfl_div]
      simp
    rw [hs_eq, hfl_k, Int.toNat_natCast, Nat.mod_eq_of_lt hk]
    have hsub : (k : ℝ) + α - (k : ℝ) = α := by ring
    rw [hsub]

  have plCurve_nat : ∀ (V : List R3), 1 ≤ V.length → ∀ k < V.length,
      plCurve V (k : ℝ) = V.getD k 0 := by
    intro V hV k hk
    simpa using plCurve_seg V hV k hk 0 ⟨le_rfl, zero_lt_one⟩

  have projXY_plCurve_seg : ∀ (V : List R3), 1 ≤ V.length → ∀ k < V.length,
      ∀ α ∈ Set.Ico (0 : ℝ) 1,
      projXY (plCurve V ((k : ℝ) + α)) =
        (1 - α) • projXY (V.getD k 0) + α • projXY (V.getD ((k + 1) % V.length) 0) := by
    intro V hV k hk α hα
    rw [plCurve_seg V hV k hk α hα, projXY_affine]

  have Ico_decomp : ∀ {n : ℕ}, 1 ≤ n → ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
      ∃ k < n, ∃ α ∈ Set.Ico (0 : ℝ) 1, s = (k : ℝ) + α := by
    intro n _ s ⟨hs0, hsn⟩
    have hz0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
    have hzn : Int.floor s < (n : ℤ) := Int.floor_lt.mpr hsn
    let k : ℕ := (Int.floor s).toNat
    have hk_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz0
    have hk_lt : k < n := by omega
    have hk_le : (k : ℝ) ≤ s := by
      have := Int.floor_le s
      exact_mod_cast (hk_z.symm ▸ this)
    have hs_lt : s < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one s
      exact_mod_cast (hk_z.symm ▸ this)
    exact ⟨k, hk_lt, s - (k : ℝ), ⟨by linarith, by linarith⟩, by ring⟩

  have nat_add_frac_inj : ∀ {m₁ m₂ : ℕ} {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      (m₁ : ℝ) + α₁ = (m₂ : ℝ) + α₂ → m₁ = m₂ ∧ α₁ = α₂ := by
    intro m₁ m₂ α₁ α₂ ⟨hα₁0, hα₁1⟩ ⟨hα₂0, hα₂1⟩ heq
    have hm : m₁ = m₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (show m₁ + 1 ≤ m₂ by omega)
        linarith
      · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (show m₂ + 1 ≤ m₁ by omega)
        linarith
    subst hm
    exact ⟨rfl, by linarith⟩

  have seg_inj : ∀ {p q : ℝ × ℝ} {α₁ α₂ : ℝ},
      q ≠ p → (1 - α₁) • p + α₁ • q = (1 - α₂) • p + α₂ • q → α₁ = α₂ := by
    intro p q α₁ α₂ hpq heq
    have h1 : (1 - α₁) * p.1 + α₁ * q.1 = (1 - α₂) * p.1 + α₂ * q.1 := by
      simpa using congrArg Prod.fst heq
    have h2 : (1 - α₁) * p.2 + α₁ * q.2 = (1 - α₂) * p.2 + α₂ * q.2 := by
      simpa using congrArg Prod.snd heq
    by_contra hne
    have hsub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
    have hq1 : (α₁ - α₂) * (q.1 - p.1) = 0 := by linarith
    have hq2 : (α₁ - α₂) * (q.2 - p.2) = 0 := by linarith
    have hp1 : q.1 = p.1 := sub_eq_zero.mp ((mul_eq_zero.mp hq1).resolve_left hsub)
    have hp2 : q.2 = p.2 := sub_eq_zero.mp ((mul_eq_zero.mp hq2).resolve_left hsub)
    exact hpq (Prod.ext hp1 hp2)

  
  have lines2d_for_anchors_and_cramer_crossings :
      ∀ (verts : List (ℝ × ℝ)) (edges : List ((ℝ × ℝ) × (ℝ × ℝ))) (anchors : List (ℝ × ℝ)),
        (∀ e ∈ edges, e.2 ≠ e.1) →
        ∃ lines2D : List ((ℝ × ℝ) × ℝ),
          (∀ l ∈ lines2D, l.1 ≠ (0, 0)) ∧
          ∀ v_star : ℝ × ℝ,
            (∀ l ∈ lines2D, dot2D l.1 v_star ≠ l.2) →
            (∀ v ∈ verts, v_star ≠ v) ∧
            (∀ e ∈ edges, det2D (e.2 - e.1) (v_star - e.1) ≠ 0) ∧
            (∀ a ∈ anchors, ∀ v ∈ verts, v ≠ a → det2D (v - a) (v_star - a) ≠ 0) ∧
            (∀ a ∈ anchors, ∀ e₁ ∈ edges, ∀ e₂ ∈ edges,
              det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 →
              ∀ x : ℝ × ℝ,
                (∃ α₁ α₂ : ℝ,
                  x = (1 - α₁) • e₁.1 + α₁ • e₁.2 ∧
                  x = (1 - α₂) • e₂.1 + α₂ • e₂.2) →
                x ≠ a →
                det2D (x - a) (v_star - a) ≠ 0) := by
    intro verts edges anchors hEdges
    let mkLineDir2D : (ℝ × ℝ) → (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) :=
      fun p₀ d => ((-d.2, d.1), -d.2 * p₀.1 + d.1 * p₀.2)
    let guardLineDir2D : (ℝ × ℝ) → (ℝ × ℝ) → List ((ℝ × ℝ) × ℝ) :=
      fun p₀ d => if @decide (d ≠ (0, 0)) (Classical.propDecidable _) then [mkLineDir2D p₀ d] else []
    have guard_nz : ∀ p₀ d l, l ∈ guardLineDir2D p₀ d → l.1 ≠ (0, 0) := by
      intro p₀ d l hl
      by_cases hd : d = (0, 0)
      · simp [guardLineDir2D, hd] at hl
      · simp [guardLineDir2D, hd] at hl
        subst l
        intro h0
        have h1 : -d.2 = 0 := congrArg Prod.fst h0
        have h2 : d.1 = 0 := congrArg Prod.snd h0
        exact hd (Prod.ext h2 (by linarith))
    have guard_avoid : ∀ p₀ d v_star, d ≠ (0, 0) →
        (∀ l ∈ guardLineDir2D p₀ d, dot2D l.1 v_star ≠ l.2) →
        det2D d (v_star - p₀) ≠ 0 := by
      intro p₀ d v_star hd hAv hdet
      have hmem : mkLineDir2D p₀ d ∈ guardLineDir2D p₀ d := by
        simp [guardLineDir2D, hd]
      apply hAv (mkLineDir2D p₀ d) hmem
      unfold det2D at hdet
      simp only [Prod.fst_sub, Prod.snd_sub] at hdet
      unfold dot2D
      dsimp only [mkLineDir2D]
      linarith
    let cramerPt2D : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) :=
      fun e₁ e₂ =>
        e₁.1 + (det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) /
                det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1)) • (e₁.2 - e₁.1)
    let crossings : List (ℝ × ℝ) :=
      edges.flatMap (fun e₁ => edges.map (fun e₂ => cramerPt2D e₁ e₂))
    let f0 : List ((ℝ × ℝ) × ℝ) := verts.map (fun v => ((1, 0), v.1))
    let f1 : List ((ℝ × ℝ) × ℝ) := edges.flatMap (fun e => guardLineDir2D e.1 (e.2 - e.1))
    let f2 : List ((ℝ × ℝ) × ℝ) :=
      anchors.flatMap (fun a => verts.flatMap (fun v => guardLineDir2D a (v - a)))
    let f3 : List ((ℝ × ℝ) × ℝ) :=
      anchors.flatMap (fun a => crossings.flatMap (fun x => guardLineDir2D a (x - a)))
    refine ⟨f0 ++ f1 ++ f2 ++ f3, ?_, ?_⟩
    · intro l hl
      simp only [List.mem_append] at hl
      rcases hl with ((hl0 | hl1) | hl2) | hl3
      · simp only [f0, List.mem_map] at hl0
        rcases hl0 with ⟨v, _, rfl⟩
        intro h0
        have : (1 : ℝ) = 0 := congrArg Prod.fst h0
        norm_num at this
      · simp only [f1, List.mem_flatMap] at hl1
        rcases hl1 with ⟨e, _, hle⟩
        exact guard_nz e.1 (e.2 - e.1) l hle
      · simp only [f2, List.mem_flatMap] at hl2
        rcases hl2 with ⟨a, _, v, _, hlv⟩
        exact guard_nz a (v - a) l hlv
      · simp only [f3, List.mem_flatMap] at hl3
        rcases hl3 with ⟨a, _, x, _, hlx⟩
        exact guard_nz a (x - a) l hlx
    · intro v_star hAv
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv heq
        subst heq
        have hmem : (((1 : ℝ), (0 : ℝ)), v_star.1) ∈ f0 ++ f1 ++ f2 ++ f3 := by
          simp only [List.mem_append, f0, List.mem_map]
          exact Or.inl (Or.inl (Or.inl ⟨v_star, hv, rfl⟩))
        have hne := hAv _ hmem
        unfold dot2D at hne
        simp at hne
      · intro e he
        have hd : e.2 - e.1 ≠ (0, 0) := sub_ne_zero.mpr (hEdges e he)
        apply guard_avoid e.1 (e.2 - e.1) v_star hd
        intro l hl
        apply hAv l
        simp only [List.mem_append, f1, List.mem_flatMap]
        exact Or.inl (Or.inl (Or.inr ⟨e, he, hl⟩))
      · intro a ha v hv hva
        have hd : v - a ≠ (0, 0) := sub_ne_zero.mpr hva
        apply guard_avoid a (v - a) v_star hd
        intro l hl
        apply hAv l
        simp only [List.mem_append, f2, List.mem_flatMap]
        exact Or.inl (Or.inr ⟨a, ha, v, hv, hl⟩)
      · intro a ha e₁ he₁ e₂ he₂ hΔ x ⟨α₁, α₂, hx₁, hx₂⟩ hxa
        have heq1 : (1 - α₁) * e₁.1.1 + α₁ * e₁.2.1 = (1 - α₂) * e₂.1.1 + α₂ * e₂.2.1 := by
          simpa using congrArg Prod.fst (hx₁.symm.trans hx₂)
        have heq2 : (1 - α₁) * e₁.1.2 + α₁ * e₁.2.2 = (1 - α₂) * e₂.1.2 + α₂ * e₂.2.2 := by
          simpa using congrArg Prod.snd (hx₁.symm.trans hx₂)
        have hdiff1 : e₂.1.1 - e₁.1.1 = α₁ * (e₁.2.1 - e₁.1.1) - α₂ * (e₂.2.1 - e₂.1.1) := by
          linarith
        have hdiff2 : e₂.1.2 - e₁.1.2 = α₁ * (e₁.2.2 - e₁.1.2) - α₂ * (e₂.2.2 - e₂.1.2) := by
          linarith
        have hnum : det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) =
            α₁ * det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) := by
          unfold det2D
          simp only [Prod.fst_sub, Prod.snd_sub, hdiff1, hdiff2]
          ring
        have hdiv : det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) /
            det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) = α₁ := by
          rw [hnum, mul_div_cancel_right₀ α₁ hΔ]
        have hcr : cramerPt2D e₁ e₂ = x := by
          dsimp only [cramerPt2D]
          rw [hdiv, hx₁]
          ext <;> simp <;> ring
        have hx_mem : x ∈ crossings := by
          simp only [crossings, List.mem_flatMap, List.mem_map]
          exact ⟨e₁, he₁, e₂, he₂, hcr⟩
        have hd : x - a ≠ (0, 0) := sub_ne_zero.mpr hxa
        apply guard_avoid a (x - a) v_star hd
        intro l hl
        apply hAv l
        simp only [List.mem_append, f3, List.mem_flatMap]
        exact Or.inr ⟨a, ha, x, hx_mem, hl⟩

  
  have regular_link_of_wedge_index_map :
      ∀ (G L' : List (List R3)) (i : Fin G.length) (k_A : ℕ) (idxMap : ℕ → ℕ → ℕ),
        IsRegularPolygonalLink G →
        IsEmbeddedPolygonalLink L' →
        L'.length = G.length →
        k_A + 2 < (L'.getD i.val []).length →
        (∀ c < L'.length, ∀ k < (L'.getD c []).length,
          ¬ (c = i.val ∧ k = k_A + 1) →
          idxMap c k < (G.getD c []).length ∧
          (L'.getD c []).getD k 0 = (G.getD c []).getD (idxMap c k) 0) →
        (∀ c < L'.length, ∀ k₁ < (L'.getD c []).length, ∀ k₂ < (L'.getD c []).length,
          ¬ (c = i.val ∧ k₁ = k_A + 1) →
          ¬ (c = i.val ∧ k₂ = k_A + 1) →
          idxMap c k₁ = idxMap c k₂ → k₁ = k₂) →
        (∀ c < L'.length, ∀ k < (L'.getD c []).length,
          ¬ (c = i.val ∧ k = k_A) →
          ¬ (c = i.val ∧ k = k_A + 1) →
          (L'.getD c []).getD ((k + 1) % (L'.getD c []).length) 0 =
            (G.getD c []).getD ((idxMap c k + 1) % (G.getD c []).length) 0 ∧
          (∀ α ∈ Set.Ico (0 : ℝ) 1,
            plCurve (L'.getD c []) ((k : ℝ) + α) =
              plCurve (G.getD c []) ((idxMap c k : ℝ) + α))) →
        (let a := projXY ((L'.getD i.val []).getD k_A 0)
         let v_star := projXY ((L'.getD i.val []).getD (k_A + 1) 0)
         let c_pt := projXY ((L'.getD i.val []).getD (k_A + 2) 0)
         det2D (c_pt - a) (v_star - a) ≠ 0 ∧
         (∀ c₀ < G.length, ∀ k₀ < (G.getD c₀ []).length,
           v_star ≠ projXY ((G.getD c₀ []).getD k₀ 0)) ∧
         (∀ c₀ < G.length, ∀ k₀ < (G.getD c₀ []).length,
           let P := G.getD c₀ []
           det2D (projXY (P.getD ((k₀ + 1) % P.length) 0) - projXY (P.getD k₀ 0))
                 (v_star - projXY (P.getD k₀ 0)) ≠ 0) ∧
         (∀ c₀ < G.length, ∀ k₀ < (G.getD c₀ []).length,
           let v := projXY ((G.getD c₀ []).getD k₀ 0)
           (v ≠ a → det2D (v - a) (v_star - a) ≠ 0) ∧
           (v ≠ c_pt → det2D (v - c_pt) (v_star - c_pt) ≠ 0)) ∧
         (∀ c₁ < G.length, ∀ k₁ < (G.getD c₁ []).length,
          ∀ c₂ < G.length, ∀ k₂ < (G.getD c₂ []).length,
           let P₁ := G.getD c₁ []
           let P₂ := G.getD c₂ []
           let p₁ := projXY (P₁.getD k₁ 0)
           let q₁ := projXY (P₁.getD ((k₁ + 1) % P₁.length) 0)
           let p₂ := projXY (P₂.getD k₂ 0)
           let q₂ := projXY (P₂.getD ((k₂ + 1) % P₂.length) 0)
           det2D (q₁ - p₁) (q₂ - p₂) ≠ 0 →
           ∀ x : ℝ × ℝ,
             (∃ α₁ α₂ : ℝ,
               x = (1 - α₁) • p₁ + α₁ • q₁ ∧
               x = (1 - α₂) • p₂ + α₂ • q₂) →
             (x ≠ a → det2D (x - a) (v_star - a) ≠ 0) ∧
             (x ≠ c_pt → det2D (x - c_pt) (v_star - c_pt) ≠ 0))) →
        IsRegularPolygonalLink L' := by
    intro G L' i k_A idxMap ⟨hEmbG, hNonVertG, hVertAvoidG, hTransG⟩
      hEmbL hlen hkA hVert hInj hEdge hWedge
    set a : ℝ × ℝ := projXY ((L'.getD i.val []).getD k_A 0)
    set v_star : ℝ × ℝ := projXY ((L'.getD i.val []).getD (k_A + 1) 0)
    set c_pt : ℝ × ℝ := projXY ((L'.getD i.val []).getD (k_A + 2) 0)
    rcases hWedge with ⟨hTri, hAvVert, hAvEdge, hAvFanV, hAvCross⟩

    have h1G : ∀ c < G.length, 1 ≤ (G.getD c []).length := by
      intro c hc
      rw [getD_nil_eq G c hc]
      have h3 := (hEmbG.2.1 (G[c]'hc) (List.getElem_mem hc)).1
      omega

    have h1L : ∀ c < L'.length, 1 ≤ (L'.getD c []).length := by
      intro c hc
      rw [getD_nil_eq L' c hc]
      have h3 := (hEmbL.2.1 (L'[c]'hc) (List.getElem_mem hc)).1
      omega

    have nonVertG_getD : ∀ c < G.length, ∀ k < (G.getD c []).length,
        projXY ((G.getD c []).getD ((k + 1) % (G.getD c []).length) 0) ≠
          projXY ((G.getD c []).getD k 0) := by
      intro c hc k hk
      have hk' : k < (G[c]'hc).length := by rwa [← getD_nil_eq G c hc]
      have hnv := hNonVertG (G[c]'hc) (List.getElem_mem hc) ⟨k, hk'⟩
      simpa [← getD_nil_eq G c hc, getElem_eq_getD_zero] using hnv

    have vertAvoidG_getD : ∀ c₁ < G.length, ∀ k₁ < (G.getD c₁ []).length,
        ∀ c₂ < G.length, ∀ s ∈ Set.Ico (0 : ℝ) ((G.getD c₂ []).length : ℝ),
        projXY ((G.getD c₁ []).getD k₁ 0) = projXY (plCurve (G.getD c₂ []) s) →
        c₁ = c₂ ∧ s = (k₁ : ℝ) := by
      intro c₁ hc₁ k₁ hk₁ c₂ hc₂ s hs hxy
      have hk₁' : k₁ < (G[c₁]'hc₁).length := by rwa [← getD_nil_eq G c₁ hc₁]
      have hs' : s ∈ Set.Ico (0 : ℝ) ((G[c₂]'hc₂).length : ℝ) := by
        rwa [← getD_nil_eq G c₂ hc₂]
      have hxy' : projXY ((G[c₁]'hc₁)[k₁]'hk₁') = projXY (plCurve (G[c₂]'hc₂) s) := by
        simpa [← getD_nil_eq G c₁ hc₁, ← getD_nil_eq G c₂ hc₂, getElem_eq_getD_zero] using hxy
      obtain ⟨hij, hs_eq⟩ := hVertAvoidG ⟨c₁, hc₁⟩ ⟨k₁, hk₁'⟩ ⟨c₂, hc₂⟩ s hs' hxy'
      exact ⟨congrArg Fin.val hij, hs_eq⟩

    have transG_getD : ∀ c₁ < G.length, ∀ c₂ < G.length,
        ∀ k₁ < (G.getD c₁ []).length, ∀ k₂ < (G.getD c₂ []).length,
        ∀ s₁ ∈ Set.Ioo (k₁ : ℝ) ((k₁ : ℝ) + 1),
        ∀ s₂ ∈ Set.Ioo (k₂ : ℝ) ((k₂ : ℝ) + 1),
        (c₁, s₁) ≠ (c₂, s₂) →
        projXY (plCurve (G.getD c₁ []) s₁) = projXY (plCurve (G.getD c₂ []) s₂) →
        let P₁ := G.getD c₁ []
        let P₂ := G.getD c₂ []
        det2D (projXY (P₁.getD ((k₁ + 1) % P₁.length) 0) - projXY (P₁.getD k₁ 0))
              (projXY (P₂.getD ((k₂ + 1) % P₂.length) 0) - projXY (P₂.getD k₂ 0)) ≠ 0 ∧
        (∀ c₃ < G.length, ∀ s₃ ∈ Set.Ico (0 : ℝ) ((G.getD c₃ []).length : ℝ),
          projXY (plCurve (G.getD c₃ []) s₃) = projXY (plCurve (G.getD c₁ []) s₁) →
          (c₃ = c₁ ∧ s₃ = s₁) ∨ (c₃ = c₂ ∧ s₃ = s₂)) := by
      intro c₁ hc₁ c₂ hc₂ k₁ hk₁ k₂ hk₂ s₁ hs₁ s₂ hs₂ hne hxy
      have hk₁' : k₁ < (G[c₁]'hc₁).length := by rwa [← getD_nil_eq G c₁ hc₁]
      have hk₂' : k₂ < (G[c₂]'hc₂).length := by rwa [← getD_nil_eq G c₂ hc₂]
      have hxy' : projXY (plCurve (G[c₁]'hc₁) s₁) = projXY (plCurve (G[c₂]'hc₂) s₂) := by
        simpa [← getD_nil_eq G c₁ hc₁, ← getD_nil_eq G c₂ hc₂] using hxy
      obtain ⟨hdet, h3⟩ := hTransG ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁, hk₁'⟩ ⟨k₂, hk₂'⟩
        s₁ hs₁ s₂ hs₂ hne hxy'
      refine ⟨?_, ?_⟩
      · unfold det2D
        simpa [← getD_nil_eq G c₁ hc₁, ← getD_nil_eq G c₂ hc₂, getElem_eq_getD_zero] using hdet
      · intro c₃ hc₃ s₃ hs₃ hxy₃
        have hs₃' : s₃ ∈ Set.Ico (0 : ℝ) ((G[c₃]'hc₃).length : ℝ) := by
          rwa [← getD_nil_eq G c₃ hc₃]
        have hxy₃' : projXY (plCurve (G[c₃]'hc₃) s₃) = projXY (plCurve (G[c₁]'hc₁) s₁) := by
          simpa [← getD_nil_eq G c₃ hc₃, ← getD_nil_eq G c₁ hc₁] using hxy₃
        rcases h3 ⟨c₃, hc₃⟩ s₃ hs₃' hxy₃' with ⟨heq, rfl⟩ | ⟨heq, rfl⟩
        · exact Or.inl ⟨congrArg Fin.val heq, rfl⟩
        · exact Or.inr ⟨congrArg Fin.val heq, rfl⟩

    have hi_L : i.val < L'.length := hlen.symm ▸ i.isLt
    have ha_G : idxMap i.val k_A < (G.getD i.val []).length ∧
        a = projXY ((G.getD i.val []).getD (idxMap i.val k_A) 0) := by
      obtain ⟨hlt, heq⟩ := hVert i.val hi_L k_A (by omega) (by omega)
      exact ⟨hlt, congrArg projXY heq⟩
    have hc_G : idxMap i.val (k_A + 2) < (G.getD i.val []).length ∧
        c_pt = projXY ((G.getD i.val []).getD (idxMap i.val (k_A + 2)) 0) := by
      obtain ⟨hlt, heq⟩ := hVert i.val hi_L (k_A + 2) (by omega) (by omega)
      exact ⟨hlt, congrArg projXY heq⟩

    have hv_ne_a : v_star ≠ a := by
      intro heq
      apply hTri
      rw [heq]
      unfold det2D
      simp
    have hc_ne_v : c_pt ≠ v_star := by
      intro heq
      apply hTri
      rw [heq]
      unfold det2D
      ring
    have open_wedge_disj : ∀ {α₁ α₂ : ℝ}, α₁ ≠ 1 →
        (1 - α₁) • a + α₁ • v_star ≠ (1 - α₂) • v_star + α₂ • c_pt := by
      intro α₁ α₂ hα₁ heq
      have h1 : (1 - α₁) * a.1 + α₁ * v_star.1 = (1 - α₂) * v_star.1 + α₂ * c_pt.1 := by
        simpa using congrArg Prod.fst heq
      have h2 : (1 - α₁) * a.2 + α₁ * v_star.2 = (1 - α₂) * v_star.2 + α₂ * c_pt.2 := by
        simpa using congrArg Prod.snd heq
      have hprod : (1 - α₁) * det2D (c_pt - a) (v_star - a) = 0 := by
        unfold det2D
        simp only [Prod.fst_sub, Prod.snd_sub]
        linear_combination
          (c_pt.2 - v_star.2) * h1 - (c_pt.1 - v_star.1) * h2
      exact hTri ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm hα₁)))

    have new1_end : ((L'.getD i.val []).getD ((k_A + 1) % (L'.getD i.val []).length) 0) =
        (L'.getD i.val []).getD (k_A + 1) 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
    have new2_end : ((L'.getD i.val []).getD (((k_A + 1) + 1) % (L'.getD i.val []).length) 0) =
        (L'.getD i.val []).getD (k_A + 2) 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]

    
    have hNonVertL_getD : ∀ c < L'.length, ∀ k < (L'.getD c []).length,
        projXY ((L'.getD c []).getD ((k + 1) % (L'.getD c []).length) 0) ≠
          projXY ((L'.getD c []).getD k 0) := by
      intro c hc k hk
      by_cases h1 : c = i.val ∧ k = k_A
      · rcases h1 with ⟨hc_eq, hk_eq⟩
        subst c; subst k
        rw [new1_end]
        exact hv_ne_a
      · by_cases h2 : c = i.val ∧ k = k_A + 1
        · rcases h2 with ⟨hc_eq, hk_eq⟩
          subst c; subst k
          rw [new2_end]
          exact hc_ne_v
        · obtain ⟨hidx_lt, hv0⟩ := hVert c hc k hk h2
          obtain ⟨hv1, _⟩ := hEdge c hc k hk h1 h2
          rw [hv0, hv1]
          exact nonVertG_getD c (hlen ▸ hc) (idxMap c k) hidx_lt

    
    have hVertAvoidL_getD : ∀ a₀ < L'.length, ∀ kv < (L'.getD a₀ []).length,
        ∀ b₀ < L'.length, ∀ s ∈ Set.Ico (0 : ℝ) ((L'.getD b₀ []).length : ℝ),
        projXY ((L'.getD a₀ []).getD kv 0) = projXY (plCurve (L'.getD b₀ []) s) →
        a₀ = b₀ ∧ s = (kv : ℝ) := by
      intro a₀ ha₀ kv hkv b₀ hb₀ s hs hxy
      obtain ⟨ke, hke, α, hα, rfl⟩ := Ico_decomp (h1L b₀ hb₀) s hs
      by_cases hapex : a₀ = i.val ∧ kv = k_A + 1
      · rcases hapex with ⟨ha_eq, hkv_eq⟩
        subst a₀; subst kv
        change v_star = projXY (plCurve (L'.getD b₀ []) ((ke : ℝ) + α)) at hxy
        by_cases he1 : b₀ = i.val ∧ ke = k_A
        · rcases he1 with ⟨hb_eq, hke_eq⟩
          subst b₀; subst ke
          rw [projXY_plCurve_seg _ (h1L i.val hi_L) k_A hke α hα, new1_end] at hxy
          change v_star = (1 - α) • a + α • v_star at hxy
          have h1eq : (1 - (1 : ℝ)) • a + (1 : ℝ) • v_star = v_star := by simp
          have hα1 : (1 : ℝ) = α := seg_inj hv_ne_a (h1eq.trans hxy)
          linarith [hα.2]
        · by_cases he2 : b₀ = i.val ∧ ke = k_A + 1
          · rcases he2 with ⟨hb_eq, hke_eq⟩
            subst b₀; subst ke
            rw [projXY_plCurve_seg _ (h1L i.val hi_L) (k_A + 1) hke α hα, new2_end] at hxy
            change v_star = (1 - α) • v_star + α • c_pt at hxy
            have h0eq : (1 - (0 : ℝ)) • v_star + (0 : ℝ) • c_pt = v_star := by simp
            have hα0 : (0 : ℝ) = α := seg_inj hc_ne_v (h0eq.trans hxy)
            exact ⟨rfl, by linarith⟩
          · obtain ⟨hkG, hv0⟩ := hVert b₀ hb₀ ke hke he2
            obtain ⟨hv1, _⟩ := hEdge b₀ hb₀ ke hke he1 he2
            rw [projXY_plCurve_seg _ (h1L b₀ hb₀) ke hke α hα, hv0, hv1] at hxy
            set P := G.getD b₀ []
            set p := projXY (P.getD (idxMap b₀ ke) 0)
            set q := projXY (P.getD ((idxMap b₀ ke + 1) % P.length) 0)
            have hdet0 : det2D (q - p) (v_star - p) = 0 := by
              have h1 : v_star.1 = (1 - α) * p.1 + α * q.1 := by
                simpa using congrArg Prod.fst hxy
              have h2 : v_star.2 = (1 - α) * p.2 + α * q.2 := by
                simpa using congrArg Prod.snd hxy
              unfold det2D
              simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
              ring
            exact False.elim (hAvEdge b₀ (hlen ▸ hb₀) (idxMap b₀ ke) hkG hdet0)
      · obtain ⟨hkG_v, hv_eq⟩ := hVert a₀ ha₀ kv hkv hapex
        set u_v := projXY ((G.getD a₀ []).getD (idxMap a₀ kv) 0)
        rw [hv_eq] at hxy
        change u_v = projXY (plCurve (L'.getD b₀ []) ((ke : ℝ) + α)) at hxy
        by_cases he1 : b₀ = i.val ∧ ke = k_A
        · rcases he1 with ⟨hb_eq, hke_eq⟩
          subst b₀; subst ke
          rw [projXY_plCurve_seg _ (h1L i.val hi_L) k_A hke α hα, new1_end] at hxy
          change u_v = (1 - α) • a + α • v_star at hxy
          by_cases hα0 : α = 0
          · subst hα0
            simp only [sub_zero, one_smul, zero_smul, add_zero] at hxy
            have ha_curve : a = projXY (plCurve (G.getD i.val []) (idxMap i.val k_A : ℝ)) := by
              rw [plCurve_nat _ (h1G i.val i.isLt) _ ha_G.1]
              exact ha_G.2
            have ⟨ha₀_eq, hidx_r⟩ := vertAvoidG_getD a₀ (hlen ▸ ha₀) (idxMap a₀ kv) hkG_v
              i.val i.isLt (idxMap i.val k_A : ℝ)
              ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr ha_G.1⟩ (hxy.trans ha_curve)
            subst a₀
            have hidx_eq : idxMap i.val k_A = idxMap i.val kv := Nat.cast_inj.mp hidx_r
            have hkv_eq : k_A = kv :=
              hInj i.val hi_L k_A hke kv hkv (by omega) hapex hidx_eq
            exact ⟨rfl, by simp [hkv_eq]⟩
          · have hu_ne_a : u_v ≠ a := by
              intro hua
              have h0eq : (1 - (0 : ℝ)) • a + (0 : ℝ) • v_star = a := by simp
              have h0α : (0 : ℝ) = α := seg_inj hv_ne_a (h0eq.trans (hua ▸ hxy))
              exact hα0 h0α.symm
            have hdet0 : det2D (u_v - a) (v_star - a) = 0 := by
              have h1 : u_v.1 = (1 - α) * a.1 + α * v_star.1 := by
                simpa using congrArg Prod.fst hxy
              have h2 : u_v.2 = (1 - α) * a.2 + α * v_star.2 := by
                simpa using congrArg Prod.snd hxy
              unfold det2D
              simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
              ring
            exact False.elim ((hAvFanV a₀ (hlen ▸ ha₀) (idxMap a₀ kv) hkG_v).1 hu_ne_a hdet0)
        · by_cases he2 : b₀ = i.val ∧ ke = k_A + 1
          · rcases he2 with ⟨hb_eq, hke_eq⟩
            subst b₀; subst ke
            rw [projXY_plCurve_seg _ (h1L i.val hi_L) (k_A + 1) hke α hα, new2_end] at hxy
            change u_v = (1 - α) • v_star + α • c_pt at hxy
            have hu_ne_c : u_v ≠ c_pt := by
              intro huc
              have h1eq : (1 - (1 : ℝ)) • v_star + (1 : ℝ) • c_pt = c_pt := by simp
              have h1α : (1 : ℝ) = α := seg_inj hc_ne_v (h1eq.trans (huc ▸ hxy))
              linarith [hα.2]
            have hdet0 : det2D (u_v - c_pt) (v_star - c_pt) = 0 := by
              have h1 : u_v.1 = (1 - α) * v_star.1 + α * c_pt.1 := by
                simpa using congrArg Prod.fst hxy
              have h2 : u_v.2 = (1 - α) * v_star.2 + α * c_pt.2 := by
                simpa using congrArg Prod.snd hxy
              unfold det2D
              simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
              ring
            exact False.elim ((hAvFanV a₀ (hlen ▸ ha₀) (idxMap a₀ kv) hkG_v).2 hu_ne_c hdet0)
          · obtain ⟨hkG_e, _⟩ := hVert b₀ hb₀ ke hke he2
            obtain ⟨_, hcurve_eq⟩ := hEdge b₀ hb₀ ke hke he1 he2
            rw [hcurve_eq α hα] at hxy
            have hsG_mem : (idxMap b₀ ke : ℝ) + α ∈ Set.Ico (0 : ℝ) ((G.getD b₀ []).length : ℝ) := by
              have hk1 : (idxMap b₀ ke : ℝ) + 1 ≤ ((G.getD b₀ []).length : ℝ) := by
                exact_mod_cast (show idxMap b₀ ke + 1 ≤ (G.getD b₀ []).length by omega)
              have hk0 : (0 : ℝ) ≤ (idxMap b₀ ke : ℝ) := Nat.cast_nonneg _
              exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
            obtain ⟨hab_eq, hsG_eq⟩ := vertAvoidG_getD a₀ (hlen ▸ ha₀) (idxMap a₀ kv) hkG_v
              b₀ (hlen ▸ hb₀) ((idxMap b₀ ke : ℝ) + α) hsG_mem hxy
            subst b₀
            obtain ⟨hidx_eq, hα0⟩ := nat_add_frac_inj hα ⟨le_rfl, zero_lt_one⟩
              (show (idxMap a₀ ke : ℝ) + α = (idxMap a₀ kv : ℝ) + 0 by linarith)
            have hke_eq : ke = kv := hInj a₀ ha₀ ke hke kv hkv he2 hapex hidx_eq
            exact ⟨rfl, by simp [hke_eq, hα0]⟩

    
    have edge_param_inj_L : ∀ c < L'.length, ∀ k < (L'.getD c []).length,
        ∀ β₁ ∈ Set.Ico (0 : ℝ) 1, ∀ β₂ ∈ Set.Ico (0 : ℝ) 1,
        projXY (plCurve (L'.getD c []) ((k : ℝ) + β₁)) =
          projXY (plCurve (L'.getD c []) ((k : ℝ) + β₂)) → β₁ = β₂ := by
      intro c hc k hk β₁ hβ₁ β₂ hβ₂ heq
      rw [projXY_plCurve_seg _ (h1L c hc) k hk β₁ hβ₁,
          projXY_plCurve_seg _ (h1L c hc) k hk β₂ hβ₂] at heq
      exact seg_inj (hNonVertL_getD c hc k hk) heq

    
    let isNew : ℕ → ℕ → Prop := fun c k => c = i.val ∧ (k = k_A ∨ k = k_A + 1)
    have no_two_new : ∀ c₁ k₁ c₂ k₂ (β₁ β₂ : ℝ),
        β₁ ∈ Set.Ioo (0 : ℝ) 1 → β₂ ∈ Set.Ioo (0 : ℝ) 1 →
        isNew c₁ k₁ → isNew c₂ k₂ → (c₁, k₁) ≠ (c₂, k₂) →
        projXY (plCurve (L'.getD c₁ []) ((k₁ : ℝ) + β₁)) ≠
          projXY (plCurve (L'.getD c₂ []) ((k₂ : ℝ) + β₂)) := by
      intro c₁ k₁ c₂ k₂ β₁ β₂ hβ₁ hβ₂ ⟨hc₁, hk₁⟩ ⟨hc₂, hk₂⟩ hne heq
      subst c₁; subst c₂
      have hβ₁_Ico : β₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ₁.1.le, hβ₁.2⟩
      have hβ₂_Ico : β₂ ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ₂.1.le, hβ₂.2⟩
      rcases hk₁ with hk₁ | hk₁ <;> rcases hk₂ with hk₂ | hk₂
      · subst k₁; subst k₂; exact hne rfl
      · subst k₁; subst k₂
        rw [projXY_plCurve_seg _ (h1L i.val hi_L) k_A (by omega) β₁ hβ₁_Ico, new1_end,
            projXY_plCurve_seg _ (h1L i.val hi_L) (k_A + 1) (by omega) β₂ hβ₂_Ico, new2_end] at heq
        exact open_wedge_disj (ne_of_lt hβ₁.2) heq
      · subst k₁; subst k₂
        rw [projXY_plCurve_seg _ (h1L i.val hi_L) (k_A + 1) (by omega) β₁ hβ₁_Ico, new2_end,
            projXY_plCurve_seg _ (h1L i.val hi_L) k_A (by omega) β₂ hβ₂_Ico, new1_end] at heq
        exact open_wedge_disj (ne_of_lt hβ₂.2) heq.symm
      · subst k₁; subst k₂; exact hne rfl

    
    have kept_pair_prop : ∀ c₁ < L'.length, ∀ k₁ < (L'.getD c₁ []).length,
        ∀ c₂ < L'.length, ∀ k₂ < (L'.getD c₂ []).length,
        ∀ β₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ β₂ ∈ Set.Ioo (0 : ℝ) 1,
        ¬ isNew c₁ k₁ → ¬ isNew c₂ k₂ → (c₁, k₁) ≠ (c₂, k₂) →
        projXY (plCurve (L'.getD c₁ []) ((k₁ : ℝ) + β₁)) =
          projXY (plCurve (L'.getD c₂ []) ((k₂ : ℝ) + β₂)) →
        let P₁ := L'.getD c₁ []
        let P₂ := L'.getD c₂ []
        let x₀ := projXY (plCurve P₁ ((k₁ : ℝ) + β₁))
        det2D (projXY (P₁.getD ((k₁ + 1) % P₁.length) 0) - projXY (P₁.getD k₁ 0))
              (projXY (P₂.getD ((k₂ + 1) % P₂.length) 0) - projXY (P₂.getD k₂ 0)) ≠ 0 ∧
        (∀ γ : ℝ, x₀ ≠ (1 - γ) • a + γ • v_star ∧ x₀ ≠ (1 - γ) • v_star + γ • c_pt) ∧
        (∀ c₃ < L'.length, ∀ k₃ < (L'.getD c₃ []).length, ∀ β₃ ∈ Set.Ioo (0 : ℝ) 1,
          ¬ isNew c₃ k₃ →
          projXY (plCurve (L'.getD c₃ []) ((k₃ : ℝ) + β₃)) = x₀ →
          (c₃ = c₁ ∧ k₃ = k₁ ∧ β₃ = β₁) ∨ (c₃ = c₂ ∧ k₃ = k₂ ∧ β₃ = β₂)) := by
      intro c₁ hc₁ k₁ hk₁ c₂ hc₂ k₂ hk₂ β₁ hβ₁ β₂ hβ₂ hnk₁ hnk₂ hne hxy
      have hnk₁_A : ¬ (c₁ = i.val ∧ k₁ = k_A) := fun ⟨h1, h2⟩ => hnk₁ ⟨h1, Or.inl h2⟩
      have hnk₁_B : ¬ (c₁ = i.val ∧ k₁ = k_A + 1) := fun ⟨h1, h2⟩ => hnk₁ ⟨h1, Or.inr h2⟩
      have hnk₂_A : ¬ (c₂ = i.val ∧ k₂ = k_A) := fun ⟨h1, h2⟩ => hnk₂ ⟨h1, Or.inl h2⟩
      have hnk₂_B : ¬ (c₂ = i.val ∧ k₂ = k_A + 1) := fun ⟨h1, h2⟩ => hnk₂ ⟨h1, Or.inr h2⟩
      obtain ⟨hg₁_lt, hv₁_0⟩ := hVert c₁ hc₁ k₁ hk₁ hnk₁_B
      obtain ⟨hv₁_1, hcur₁⟩ := hEdge c₁ hc₁ k₁ hk₁ hnk₁_A hnk₁_B
      obtain ⟨hg₂_lt, hv₂_0⟩ := hVert c₂ hc₂ k₂ hk₂ hnk₂_B
      obtain ⟨hv₂_1, hcur₂⟩ := hEdge c₂ hc₂ k₂ hk₂ hnk₂_A hnk₂_B
      have hβ₁_Ico : β₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ₁.1.le, hβ₁.2⟩
      have hβ₂_Ico : β₂ ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ₂.1.le, hβ₂.2⟩
      set g₁ := idxMap c₁ k₁
      set g₂ := idxMap c₂ k₂
      have hneG : (c₁, (g₁ : ℝ) + β₁) ≠ (c₂, (g₂ : ℝ) + β₂) := by
        intro heqG
        have hc_eq : c₁ = c₂ := (Prod.mk.inj heqG).1
        subst c₂
        have ⟨hg_eq, _⟩ := nat_add_frac_inj hβ₁_Ico hβ₂_Ico (Prod.mk.inj heqG).2
        have hk_eq : k₁ = k₂ := hInj c₁ hc₁ k₁ hk₁ k₂ hk₂ hnk₁_B hnk₂_B hg_eq
        exact hne (Prod.ext rfl hk_eq)
      have hs₁G : (g₁ : ℝ) + β₁ ∈ Set.Ioo (g₁ : ℝ) ((g₁ : ℝ) + 1) :=
        ⟨by linarith [hβ₁.1], by linarith [hβ₁.2]⟩
      have hs₂G : (g₂ : ℝ) + β₂ ∈ Set.Ioo (g₂ : ℝ) ((g₂ : ℝ) + 1) :=
        ⟨by linarith [hβ₂.1], by linarith [hβ₂.2]⟩
      have hxyG : projXY (plCurve (G.getD c₁ []) ((g₁ : ℝ) + β₁)) =
          projXY (plCurve (G.getD c₂ []) ((g₂ : ℝ) + β₂)) := by
        rw [← hcur₁ β₁ hβ₁_Ico, ← hcur₂ β₂ hβ₂_Ico]
        exact hxy
      obtain ⟨hdetG, h3G⟩ := transG_getD c₁ (hlen ▸ hc₁) c₂ (hlen ▸ hc₂)
        g₁ hg₁_lt g₂ hg₂_lt ((g₁ : ℝ) + β₁) hs₁G ((g₂ : ℝ) + β₂) hs₂G hneG hxyG
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hv₁_0, hv₁_1, hv₂_0, hv₂_1] using hdetG
      · set x₀ := projXY (plCurve (L'.getD c₁ []) ((k₁ : ℝ) + β₁))
        have hx₀_G : x₀ = projXY (plCurve (G.getD c₁ []) ((g₁ : ℝ) + β₁)) := by
          dsimp [x₀]
          rw [hcur₁ β₁ hβ₁_Ico]
        have hs₁G_Ico : (g₁ : ℝ) + β₁ ∈ Set.Ico (0 : ℝ) ((G.getD c₁ []).length : ℝ) := by
          have : (g₁ : ℝ) + 1 ≤ ((G.getD c₁ []).length : ℝ) := by
            exact_mod_cast (show g₁ + 1 ≤ (G.getD c₁ []).length by omega)
          have : (0 : ℝ) ≤ (g₁ : ℝ) := Nat.cast_nonneg _
          exact ⟨by linarith [hβ₁.1], by linarith [hβ₁.2]⟩
        have hx₀_ne_a : x₀ ≠ a := by
          intro hxa
          have ⟨_, hs_eq⟩ := vertAvoidG_getD i.val i.isLt (idxMap i.val k_A) ha_G.1
            c₁ (hlen ▸ hc₁) ((g₁ : ℝ) + β₁) hs₁G_Ico (ha_G.2.symm.trans (hxa.symm.trans hx₀_G))
          obtain ⟨_, hβ0⟩ := nat_add_frac_inj hβ₁_Ico ⟨le_rfl, zero_lt_one⟩
            (show (g₁ : ℝ) + β₁ = (idxMap i.val k_A : ℝ) + 0 by linarith)
          linarith [hβ₁.1]
        have hx₀_ne_c : x₀ ≠ c_pt := by
          intro hxc
          have ⟨_, hs_eq⟩ := vertAvoidG_getD i.val i.isLt (idxMap i.val (k_A + 2)) hc_G.1
            c₁ (hlen ▸ hc₁) ((g₁ : ℝ) + β₁) hs₁G_Ico (hc_G.2.symm.trans (hxc.symm.trans hx₀_G))
          obtain ⟨_, hβ0⟩ := nat_add_frac_inj hβ₁_Ico ⟨le_rfl, zero_lt_one⟩
            (show (g₁ : ℝ) + β₁ = (idxMap i.val (k_A + 2) : ℝ) + 0 by linarith)
          linarith [hβ₁.1]
        have hx₀_seg₁ : x₀ = (1 - β₁) • projXY ((G.getD c₁ []).getD g₁ 0) +
            β₁ • projXY ((G.getD c₁ []).getD ((g₁ + 1) % (G.getD c₁ []).length) 0) := by
          rw [hx₀_G, projXY_plCurve_seg _ (h1G c₁ (hlen ▸ hc₁)) g₁ hg₁_lt β₁ hβ₁_Ico]
        have hx₀_seg₂ : x₀ = (1 - β₂) • projXY ((G.getD c₂ []).getD g₂ 0) +
            β₂ • projXY ((G.getD c₂ []).getD ((g₂ + 1) % (G.getD c₂ []).length) 0) := by
          have hx₀_G₂ : x₀ = projXY (plCurve (G.getD c₂ []) ((g₂ : ℝ) + β₂)) :=
            hx₀_G.trans hxyG
          rw [hx₀_G₂, projXY_plCurve_seg _ (h1G c₂ (hlen ▸ hc₂)) g₂ hg₂_lt β₂ hβ₂_Ico]
        obtain ⟨hfa, hfc⟩ := hAvCross c₁ (hlen ▸ hc₁) g₁ hg₁_lt c₂ (hlen ▸ hc₂) g₂ hg₂_lt
          hdetG x₀ ⟨β₁, β₂, hx₀_seg₁, hx₀_seg₂⟩
        have hdet_a : det2D (x₀ - a) (v_star - a) ≠ 0 := hfa hx₀_ne_a
        have hdet_c : det2D (x₀ - c_pt) (v_star - c_pt) ≠ 0 := hfc hx₀_ne_c
        intro γ
        refine ⟨?_, ?_⟩
        · intro hγ
          apply hdet_a
          have h1 : x₀.1 = (1 - γ) * a.1 + γ * v_star.1 := by simpa using congrArg Prod.fst hγ
          have h2 : x₀.2 = (1 - γ) * a.2 + γ * v_star.2 := by simpa using congrArg Prod.snd hγ
          unfold det2D
          simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
          ring
        · intro hγ
          apply hdet_c
          have h1 : x₀.1 = (1 - γ) * v_star.1 + γ * c_pt.1 := by simpa using congrArg Prod.fst hγ
          have h2 : x₀.2 = (1 - γ) * v_star.2 + γ * c_pt.2 := by simpa using congrArg Prod.snd hγ
          unfold det2D
          simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
          ring
      · intro c₃ hc₃ k₃ hk₃ β₃ hβ₃ hnk₃ hxy₃
        have hnk₃_A : ¬ (c₃ = i.val ∧ k₃ = k_A) := fun ⟨h1, h2⟩ => hnk₃ ⟨h1, Or.inl h2⟩
        have hnk₃_B : ¬ (c₃ = i.val ∧ k₃ = k_A + 1) := fun ⟨h1, h2⟩ => hnk₃ ⟨h1, Or.inr h2⟩
        obtain ⟨hg₃_lt, _⟩ := hVert c₃ hc₃ k₃ hk₃ hnk₃_B
        obtain ⟨_, hcur₃⟩ := hEdge c₃ hc₃ k₃ hk₃ hnk₃_A hnk₃_B
        have hβ₃_Ico : β₃ ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ₃.1.le, hβ₃.2⟩
        set g₃ := idxMap c₃ k₃
        have hs₃G_Ico : (g₃ : ℝ) + β₃ ∈ Set.Ico (0 : ℝ) ((G.getD c₃ []).length : ℝ) := by
          have : (g₃ : ℝ) + 1 ≤ ((G.getD c₃ []).length : ℝ) := by
            exact_mod_cast (show g₃ + 1 ≤ (G.getD c₃ []).length by omega)
          have : (0 : ℝ) ≤ (g₃ : ℝ) := Nat.cast_nonneg _
          exact ⟨by linarith [hβ₃.1], by linarith [hβ₃.2]⟩
        have hxy₃G : projXY (plCurve (G.getD c₃ []) ((g₃ : ℝ) + β₃)) =
            projXY (plCurve (G.getD c₁ []) ((g₁ : ℝ) + β₁)) := by
          rw [← hcur₃ β₃ hβ₃_Ico, ← hcur₁ β₁ hβ₁_Ico]
          exact hxy₃
        rcases h3G c₃ (hlen ▸ hc₃) ((g₃ : ℝ) + β₃) hs₃G_Ico hxy₃G with
          ⟨hc_eq, hs_eq⟩ | ⟨hc_eq, hs_eq⟩
        · subst c₃
          obtain ⟨hg_eq, hβ_eq⟩ := nat_add_frac_inj hβ₃_Ico hβ₁_Ico hs_eq
          exact Or.inl ⟨rfl, hInj c₁ hc₁ k₃ hk₃ k₁ hk₁ hnk₃_B hnk₁_B hg_eq, hβ_eq⟩
        · subst c₃
          obtain ⟨hg_eq, hβ_eq⟩ := nat_add_frac_inj hβ₃_Ico hβ₂_Ico hs_eq
          exact Or.inr ⟨rfl, hInj c₂ hc₂ k₃ hk₃ k₂ hk₂ hnk₃_B hnk₂_B hg_eq, hβ_eq⟩

    
    have new_kept_trans : ∀ c_n < L'.length, ∀ k_n < (L'.getD c_n []).length,
        ∀ c_k < L'.length, ∀ k_k < (L'.getD c_k []).length,
        ∀ β_n ∈ Set.Ioo (0 : ℝ) 1, ∀ β_k ∈ Set.Ioo (0 : ℝ) 1,
        isNew c_n k_n → ¬ isNew c_k k_k →
        projXY (plCurve (L'.getD c_n []) ((k_n : ℝ) + β_n)) =
          projXY (plCurve (L'.getD c_k []) ((k_k : ℝ) + β_k)) →
        let P_n := L'.getD c_n []
        let P_k := L'.getD c_k []
        det2D (projXY (P_k.getD ((k_k + 1) % P_k.length) 0) - projXY (P_k.getD k_k 0))
              (projXY (P_n.getD ((k_n + 1) % P_n.length) 0) - projXY (P_n.getD k_n 0)) ≠ 0 := by
      intro c_n hc_n k_n hk_n c_k hc_k k_k hk_k β_n hβ_n β_k hβ_k
        ⟨hc_n_eq, hkn_cases⟩ hnk_k hxy
      dsimp only
      intro hdet0
      subst c_n
      have hnk_A : ¬ (c_k = i.val ∧ k_k = k_A) := fun ⟨h1, h2⟩ => hnk_k ⟨h1, Or.inl h2⟩
      have hnk_B : ¬ (c_k = i.val ∧ k_k = k_A + 1) := fun ⟨h1, h2⟩ => hnk_k ⟨h1, Or.inr h2⟩
      obtain ⟨hg_lt, hvk_0⟩ := hVert c_k hc_k k_k hk_k hnk_B
      obtain ⟨hvk_1, hcur_k⟩ := hEdge c_k hc_k k_k hk_k hnk_A hnk_B
      have hβn_Ico : β_n ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ_n.1.le, hβ_n.2⟩
      have hβk_Ico : β_k ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ_k.1.le, hβ_k.2⟩
      set P_G := G.getD c_k []
      set g_k := idxMap c_k k_k
      set p := projXY (P_G.getD g_k 0)
      set q := projXY (P_G.getD ((g_k + 1) % P_G.length) 0)
      rw [hcur_k β_k hβk_Ico, projXY_plCurve_seg _ (h1G c_k (hlen ▸ hc_k)) g_k hg_lt β_k hβk_Ico] at hxy
      change projXY (plCurve (L'.getD i.val []) ((k_n : ℝ) + β_n)) = (1 - β_k) • p + β_k • q at hxy
      rw [hvk_0, hvk_1] at hdet0
      apply hAvEdge c_k (hlen ▸ hc_k) g_k hg_lt
      change det2D (q - p) (v_star - p) = 0
      rcases hkn_cases with hkn | hkn
      · subst k_n
        rw [new1_end] at hdet0
        change det2D (q - p) (v_star - a) = 0 at hdet0
        rw [projXY_plCurve_seg _ (h1L i.val hi_L) k_A hk_n β_n hβn_Ico, new1_end] at hxy
        change (1 - β_n) • a + β_n • v_star = (1 - β_k) • p + β_k • q at hxy
        have h1 : (1 - β_n) * a.1 + β_n * v_star.1 = (1 - β_k) * p.1 + β_k * q.1 := by
          simpa using congrArg Prod.fst hxy
        have h2 : (1 - β_n) * a.2 + β_n * v_star.2 = (1 - β_k) * p.2 + β_k * q.2 := by
          simpa using congrArg Prod.snd hxy
        unfold det2D at hdet0 ⊢
        simp only [Prod.fst_sub, Prod.snd_sub] at hdet0 ⊢
        linear_combination (1 - β_n) * hdet0 + (q.1 - p.1) * h2 - (q.2 - p.2) * h1
      · subst k_n
        rw [new2_end] at hdet0
        change det2D (q - p) (c_pt - v_star) = 0 at hdet0
        rw [projXY_plCurve_seg _ (h1L i.val hi_L) (k_A + 1) hk_n β_n hβn_Ico, new2_end] at hxy
        change (1 - β_n) • v_star + β_n • c_pt = (1 - β_k) • p + β_k • q at hxy
        have h1 : (1 - β_n) * v_star.1 + β_n * c_pt.1 = (1 - β_k) * p.1 + β_k * q.1 := by
          simpa using congrArg Prod.fst hxy
        have h2 : (1 - β_n) * v_star.2 + β_n * c_pt.2 = (1 - β_k) * p.2 + β_k * q.2 := by
          simpa using congrArg Prod.snd hxy
        unfold det2D at hdet0 ⊢
        simp only [Prod.fst_sub, Prod.snd_sub] at hdet0 ⊢
        linear_combination -β_n * hdet0 + (q.1 - p.1) * h2 - (q.2 - p.2) * h1

    
    have new_curve_form : ∀ c_n < L'.length, ∀ k_n < (L'.getD c_n []).length,
        ∀ β_n ∈ Set.Ioo (0 : ℝ) 1, isNew c_n k_n →
        let x₀ := projXY (plCurve (L'.getD c_n []) ((k_n : ℝ) + β_n))
        (∃ γ : ℝ, x₀ = (1 - γ) • a + γ • v_star) ∨
        (∃ γ : ℝ, x₀ = (1 - γ) • v_star + γ • c_pt) := by
      intro c_n hc_n k_n hk_n β_n hβ_n ⟨hc_n_eq, hkn_cases⟩
      dsimp only
      subst c_n
      have hβn_Ico : β_n ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ_n.1.le, hβ_n.2⟩
      rcases hkn_cases with hkn | hkn
      · subst k_n
        left
        refine ⟨β_n, ?_⟩
        rw [projXY_plCurve_seg _ (h1L i.val hi_L) k_A hk_n β_n hβn_Ico, new1_end]
      · subst k_n
        right
        refine ⟨β_n, ?_⟩
        rw [projXY_plCurve_seg _ (h1L i.val hi_L) (k_A + 1) hk_n β_n hβn_Ico, new2_end]

    
    refine ⟨hEmbL, ?_, ?_, ?_⟩
    · intro P hP k
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hP
      have hk_lt : k.val < (L'.getD c []).length := by
        rw [getD_nil_eq L' c hc]; exact k.isLt
      simp only [getElem_eq_getD_zero, ← getD_nil_eq L' c hc]
      exact hNonVertL_getD c hc k.val hk_lt
    · intro a₀ kv b₀ s hs hxy
      have hkv_lt : kv.val < (L'.getD a₀.val []).length := by
        rw [getD_nil_eq L' a₀.val a₀.isLt]; exact kv.isLt
      have hs' : s ∈ Set.Ico (0 : ℝ) ((L'.getD b₀.val []).length : ℝ) := by
        rwa [getD_nil_eq L' b₀.val b₀.isLt]
      have hxy' : projXY ((L'.getD a₀.val []).getD kv.val 0) =
          projXY (plCurve (L'.getD b₀.val []) s) := by
        simpa only [getElem_eq_getD_zero, ← getD_nil_eq L' a₀.val a₀.isLt,
                    ← getD_nil_eq L' b₀.val b₀.isLt] using hxy
      obtain ⟨hab, hs_eq⟩ := hVertAvoidL_getD a₀.val a₀.isLt kv.val hkv_lt
        b₀.val b₀.isLt s hs' hxy'
      exact ⟨Fin.ext hab, hs_eq⟩
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
      have hk₁_lt : k₁.val < (L'.getD i₁.val []).length := by
        rw [getD_nil_eq L' i₁.val i₁.isLt]; exact k₁.isLt
      have hk₂_lt : k₂.val < (L'.getD i₂.val []).length := by
        rw [getD_nil_eq L' i₂.val i₂.isLt]; exact k₂.isLt
      set α₁ : ℝ := s₁ - (k₁.val : ℝ)
      set α₂ : ℝ := s₂ - (k₂.val : ℝ)
      have hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      have hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      have hs₁_eq : s₁ = (k₁.val : ℝ) + α₁ := by dsimp [α₁]; ring
      have hs₂_eq : s₂ = (k₂.val : ℝ) + α₂ := by dsimp [α₂]; ring
      have hxy_getD : projXY (plCurve (L'.getD i₁.val []) ((k₁.val : ℝ) + α₁)) =
          projXY (plCurve (L'.getD i₂.val []) ((k₂.val : ℝ) + α₂)) := by
        simpa only [← getD_nil_eq L' i₁.val i₁.isLt, ← getD_nil_eq L' i₂.val i₂.isLt,
                    ← hs₁_eq, ← hs₂_eq] using hxy
      have hedge_ne_12 : (i₁.val, k₁.val) ≠ (i₂.val, k₂.val) := by
        intro heq
        have hi_eq : i₁.val = i₂.val := (Prod.mk.inj heq).1
        have hk_eq : k₁.val = k₂.val := (Prod.mk.inj heq).2
        have hα_eq : α₁ = α₂ := by
          apply edge_param_inj_L i₁.val i₁.isLt k₁.val hk₁_lt
            α₁ ⟨hα₁.1.le, hα₁.2⟩ α₂ ⟨hα₂.1.le, hα₂.2⟩
          simpa only [hi_eq, hk_eq] using hxy_getD
        apply hne
        exact Prod.ext hi_eq (by rw [hs₁_eq, hs₂_eq, hk_eq, hα_eq])
      refine ⟨?_, ?_⟩
      · 
        have hdet_getD :
            let P₁ := L'.getD i₁.val []
            let P₂ := L'.getD i₂.val []
            det2D (projXY (P₁.getD ((k₁.val + 1) % P₁.length) 0) - projXY (P₁.getD k₁.val 0))
                  (projXY (P₂.getD ((k₂.val + 1) % P₂.length) 0) - projXY (P₂.getD k₂.val 0)) ≠ 0 := by
          dsimp only
          by_cases hn₁ : isNew i₁.val k₁.val <;> by_cases hn₂ : isNew i₂.val k₂.val
          · exact False.elim (no_two_new i₁.val k₁.val i₂.val k₂.val α₁ α₂
              hα₁ hα₂ hn₁ hn₂ hedge_ne_12 hxy_getD)
          · have hrev := new_kept_trans i₁.val i₁.isLt k₁.val hk₁_lt
              i₂.val i₂.isLt k₂.val hk₂_lt α₁ hα₁ α₂ hα₂ hn₁ hn₂ hxy_getD
            dsimp only at hrev
            intro h0
            apply hrev
            unfold det2D at h0 ⊢
            linarith
          · exact new_kept_trans i₂.val i₂.isLt k₂.val hk₂_lt
              i₁.val i₁.isLt k₁.val hk₁_lt α₂ hα₂ α₁ hα₁ hn₂ hn₁ hxy_getD.symm
          · exact (kept_pair_prop i₁.val i₁.isLt k₁.val hk₁_lt
              i₂.val i₂.isLt k₂.val hk₂_lt α₁ hα₁ α₂ hα₂ hn₁ hn₂ hedge_ne_12 hxy_getD).1
        dsimp only at hdet_getD
        unfold det2D at hdet_getD
        simpa only [getElem_eq_getD_zero, ← getD_nil_eq L' i₁.val i₁.isLt,
                    ← getD_nil_eq L' i₂.val i₂.isLt] using hdet_getD
      · 
        intro i₃ s₃ hs₃ hxy₃
        by_contra hnot
        push_neg at hnot
        rcases hnot with ⟨hnot1, hnot2⟩
        have hs₃' : s₃ ∈ Set.Ico (0 : ℝ) ((L'.getD i₃.val []).length : ℝ) := by
          simpa [getD_nil_eq L' i₃.val i₃.isLt] using hs₃
        obtain ⟨k₃, hk₃_lt, α₃, hα₃_Ico, hs₃_eq⟩ := Ico_decomp (h1L i₃.val i₃.isLt) s₃ hs₃'
        have hxy_31 : projXY (plCurve (L'.getD i₃.val []) ((k₃ : ℝ) + α₃)) =
            projXY (plCurve (L'.getD i₁.val []) ((k₁.val : ℝ) + α₁)) := by
          simpa [getD_nil_eq L' i₃.val i₃.isLt, getD_nil_eq L' i₁.val i₁.isLt,
                 ← hs₃_eq, ← hs₁_eq] using hxy₃
        have hα₃_nz : α₃ ≠ 0 := by
          intro h0
          rw [h0, add_zero, plCurve_nat _ (h1L i₃.val i₃.isLt) k₃ hk₃_lt] at hxy_31
          have hs₁_Ico : (k₁.val : ℝ) + α₁ ∈ Set.Ico (0 : ℝ) ((L'.getD i₁.val []).length : ℝ) := by
            have : (k₁.val : ℝ) + 1 ≤ ((L'.getD i₁.val []).length : ℝ) := by
              exact_mod_cast (show k₁.val + 1 ≤ (L'.getD i₁.val []).length by omega)
            have : (0 : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_nonneg _
            exact ⟨by linarith [hα₁.1], by linarith [hα₁.2]⟩
          obtain ⟨_, hs_eq⟩ := hVertAvoidL_getD i₃.val i₃.isLt k₃ hk₃_lt
            i₁.val i₁.isLt ((k₁.val : ℝ) + α₁) hs₁_Ico hxy_31
          obtain ⟨_, hα₁0⟩ := nat_add_frac_inj ⟨hα₁.1.le, hα₁.2⟩ ⟨le_rfl, zero_lt_one⟩
            (show (k₁.val : ℝ) + α₁ = (k₃ : ℝ) + 0 by linarith)
          linarith [hα₁.1]
        have hα₃ : α₃ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hα₃_Ico.1 (Ne.symm hα₃_nz), hα₃_Ico.2⟩
        have hxy_32 : projXY (plCurve (L'.getD i₃.val []) ((k₃ : ℝ) + α₃)) =
            projXY (plCurve (L'.getD i₂.val []) ((k₂.val : ℝ) + α₂)) :=
          hxy_31.trans hxy_getD
        have hedge_ne_31 : (i₃.val, k₃) ≠ (i₁.val, k₁.val) := by
          intro heq
          have hi_eq : i₃.val = i₁.val := (Prod.mk.inj heq).1
          have hk_eq : k₃ = k₁.val := (Prod.mk.inj heq).2
          have hα_eq : α₃ = α₁ := by
            apply edge_param_inj_L i₁.val i₁.isLt k₁.val hk₁_lt
              α₃ hα₃_Ico α₁ ⟨hα₁.1.le, hα₁.2⟩
            simpa [hi_eq, hk_eq] using hxy_31
          exact hnot1 (Fin.ext hi_eq) (by rw [hs₃_eq, hs₁_eq, hk_eq, hα_eq])
        have hedge_ne_32 : (i₃.val, k₃) ≠ (i₂.val, k₂.val) := by
          intro heq
          have hi_eq : i₃.val = i₂.val := (Prod.mk.inj heq).1
          have hk_eq : k₃ = k₂.val := (Prod.mk.inj heq).2
          have hα_eq : α₃ = α₂ := by
            apply edge_param_inj_L i₂.val i₂.isLt k₂.val hk₂_lt
              α₃ hα₃_Ico α₂ ⟨hα₂.1.le, hα₂.2⟩
            simpa [hi_eq, hk_eq] using hxy_32
          exact hnot2 (Fin.ext hi_eq) (by rw [hs₃_eq, hs₂_eq, hk_eq, hα_eq])
        by_cases hn₁ : isNew i₁.val k₁.val
        · have hn₂ : ¬ isNew i₂.val k₂.val := fun hn₂ =>
            no_two_new i₁.val k₁.val i₂.val k₂.val α₁ α₂ hα₁ hα₂ hn₁ hn₂ hedge_ne_12 hxy_getD
          have hn₃ : ¬ isNew i₃.val k₃ := fun hn₃ =>
            no_two_new i₃.val k₃ i₁.val k₁.val α₃ α₁ hα₃ hα₁ hn₃ hn₁ hedge_ne_31 hxy_31
          have hno_wedge := (kept_pair_prop i₂.val i₂.isLt k₂.val hk₂_lt
            i₃.val i₃.isLt k₃ hk₃_lt α₂ hα₂ α₃ hα₃ hn₂ hn₃ hedge_ne_32.symm hxy_32.symm).2.1
          rcases new_curve_form i₁.val i₁.isLt k₁.val hk₁_lt α₁ hα₁ hn₁ with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
          · exact (hno_wedge γ).1 (hxy_getD.symm.trans hγ)
          · exact (hno_wedge γ).2 (hxy_getD.symm.trans hγ)
        · by_cases hn₂ : isNew i₂.val k₂.val
          · have hn₃ : ¬ isNew i₃.val k₃ := fun hn₃ =>
              no_two_new i₃.val k₃ i₂.val k₂.val α₃ α₂ hα₃ hα₂ hn₃ hn₂ hedge_ne_32 hxy_32
            have hno_wedge := (kept_pair_prop i₁.val i₁.isLt k₁.val hk₁_lt
              i₃.val i₃.isLt k₃ hk₃_lt α₁ hα₁ α₃ hα₃ hn₁ hn₃ hedge_ne_31.symm hxy_31.symm).2.1
            rcases new_curve_form i₂.val i₂.isLt k₂.val hk₂_lt α₂ hα₂ hn₂ with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
            · exact (hno_wedge γ).1 (hxy_getD.trans hγ)
            · exact (hno_wedge γ).2 (hxy_getD.trans hγ)
          · by_cases hn₃ : isNew i₃.val k₃
            · have hno_wedge := (kept_pair_prop i₁.val i₁.isLt k₁.val hk₁_lt
                i₂.val i₂.isLt k₂.val hk₂_lt α₁ hα₁ α₂ hα₂ hn₁ hn₂ hedge_ne_12 hxy_getD).2.1
              rcases new_curve_form i₃.val i₃.isLt k₃ hk₃_lt α₃ hα₃ hn₃ with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
              · exact (hno_wedge γ).1 (hxy_31.symm.trans hγ)
              · exact (hno_wedge γ).2 (hxy_31.symm.trans hγ)
            · have h3_kept := (kept_pair_prop i₁.val i₁.isLt k₁.val hk₁_lt
                i₂.val i₂.isLt k₂.val hk₂_lt α₁ hα₁ α₂ hα₂ hn₁ hn₂ hedge_ne_12 hxy_getD).2.2
                i₃.val i₃.isLt k₃ hk₃_lt α₃ hα₃ hn₃ hxy_31
              rcases h3_kept with ⟨hi_eq, hk_eq, _⟩ | ⟨hi_eq, hk_eq, _⟩
              · exact hedge_ne_31 (Prod.ext hi_eq hk_eq)
              · exact hedge_ne_32 (Prod.ext hi_eq hk_eq)

  
  intro G hRegG i R U V₁ W hGi
  let verts : List (ℝ × ℝ) :=
    (List.finRange G.length).flatMap (fun c =>
      let P := G.getD c.val []
      (List.finRange P.length).map (fun k => projXY (P.getD k.val 0)))
  let edges : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (List.finRange G.length).flatMap (fun c =>
      let P := G.getD c.val []
      (List.finRange P.length).map (fun k =>
        (projXY (P.getD k.val 0), projXY (P.getD ((k.val + 1) % P.length) 0))))
  let anchors : List (ℝ × ℝ) := [projXY U, projXY V₁, projXY W]

  have mem_verts : ∀ c < G.length, ∀ k < (G.getD c []).length,
      projXY ((G.getD c []).getD k 0) ∈ verts := by
    intro c hc k hk
    simp only [verts, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨c, hc⟩, ⟨k, hk⟩, rfl⟩

  have mem_edges : ∀ c < G.length, ∀ k < (G.getD c []).length,
      let P := G.getD c []
      (projXY (P.getD k 0), projXY (P.getD ((k + 1) % P.length) 0)) ∈ edges := by
    intro c hc k hk
    simp only [edges, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨c, hc⟩, ⟨k, hk⟩, rfl⟩

  have hEdges_ne : ∀ e ∈ edges, e.2 ≠ e.1 := by
    intro e he
    simp only [edges, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with ⟨c, k, rfl⟩
    have hk' : k.val < (G[c.val]'c.isLt).length := by
      rw [← getD_nil_eq G c.val c.isLt]; exact k.isLt
    have hnv := hRegG.2.1 (G[c.val]'c.isLt) (List.getElem_mem c.isLt) ⟨k.val, hk'⟩
    simpa only [getElem_eq_getD_zero, ← getD_nil_eq G c.val c.isLt] using hnv

  obtain ⟨lines2D, hLines_nz, hLines_spec⟩ :=
    lines2d_for_anchors_and_cramer_crossings verts edges anchors hEdges_ne
  refine ⟨lines2D, hLines_nz, ?_⟩

  intro V_star hV_avoid
  obtain ⟨hAvVert_L, hAvEdge_L, hAvFanV_L, hAvCross_L⟩ :=
    hLines_spec (projXY V_star) hV_avoid

  set m : ℕ := R.length
  have hGi_getD : G.getD i.val [] = R ++ [U, V₁, W] := by
    rw [getD_nil_eq G i.val i.isLt, hGi]
  have hGi_len : (G.getD i.val []).length = m + 3 := by
    rw [hGi_getD]
    simp [m]
  have hGi_m0 : (G.getD i.val []).getD m 0 = U := by
    rw [hGi_getD, getD_append_right R [U, V₁, W] m le_rfl (by simp [m]), Nat.sub_self]
    rfl
  have hGi_m1 : (G.getD i.val []).getD (m + 1) 0 = V₁ := by
    rw [hGi_getD, getD_append_right R [U, V₁, W] (m + 1) (by omega) (by simp [m])]
    have : m + 1 - m = 1 := by omega
    rw [this]
    rfl
  have hGi_m2 : (G.getD i.val []).getD (m + 2) 0 = W := by
    rw [hGi_getD, getD_append_right R [U, V₁, W] (m + 2) (by omega) (by simp [m])]
    have : m + 2 - m = 2 := by omega
    rw [this]
    rfl

  
  have gi_vert_inj : ∀ k₁ < m + 3, ∀ k₂ < m + 3,
      projXY ((G.getD i.val []).getD k₁ 0) = projXY ((G.getD i.val []).getD k₂ 0) →
      k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_G : k₁ < (G[i.val]'i.isLt).length := by
      rw [← getD_nil_eq G i.val i.isLt, hGi_len]; exact hk₁
    have hk₂_G : k₂ < (G[i.val]'i.isLt).length := by
      rw [← getD_nil_eq G i.val i.isLt, hGi_len]; exact hk₂
    have hs_mem : (k₂ : ℝ) ∈ Set.Ico (0 : ℝ) ((G[i.val]'i.isLt).length : ℝ) :=
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hk₂_G⟩
    have hcur : plCurve (G[i.val]'i.isLt) (k₂ : ℝ) = (G.getD i.val []).getD k₂ 0 := by
      rw [← getD_nil_eq G i.val i.isLt]
      exact plCurve_nat (G.getD i.val []) (by omega) k₂ (by rw [hGi_len]; exact hk₂)
    have hxy : projXY ((G[i.val]'i.isLt)[k₁]'hk₁_G) =
        projXY (plCurve (G[i.val]'i.isLt) (k₂ : ℝ)) := by
      rw [hcur, getElem_eq_getD_zero, ← getD_nil_eq G i.val i.isLt]
      exact heq
    have ⟨_, hs_eq⟩ := hRegG.2.2.1 i ⟨k₁, hk₁_G⟩ i (k₂ : ℝ) hs_mem hxy
    exact Nat.cast_inj.mp hs_eq.symm

  have hW_ne_V₁ : projXY W ≠ projXY V₁ := by
    intro heq
    have := gi_vert_inj (m + 2) (by omega) (m + 1) (by omega) (by rw [hGi_m2, hGi_m1]; exact heq)
    omega
  have hV₁_ne_U : projXY V₁ ≠ projXY U := by
    intro heq
    have := gi_vert_inj (m + 1) (by omega) m (by omega) (by rw [hGi_m1, hGi_m0]; exact heq)
    omega
  have hW_ne_U : projXY W ≠ projXY U := by
    intro heq
    have := gi_vert_inj (m + 2) (by omega) m (by omega) (by rw [hGi_m2, hGi_m0]; exact heq)
    omega

  have hU_mem_verts : projXY U ∈ verts := by
    rw [← hGi_m0]; exact mem_verts i.val i.isLt m (by omega)
  have hV₁_mem_verts : projXY V₁ ∈ verts := by
    rw [← hGi_m1]; exact mem_verts i.val i.isLt (m + 1) (by omega)
  have hW_mem_verts : projXY W ∈ verts := by
    rw [← hGi_m2]; exact mem_verts i.val i.isLt (m + 2) (by omega)

  have hTri_V₁W : det2D (projXY W - projXY V₁) (projXY V_star - projXY V₁) ≠ 0 :=
    hAvFanV_L (projXY V₁) (by simp [anchors]) (projXY W) hW_mem_verts hW_ne_V₁
  have hTri_UV₁ : det2D (projXY V₁ - projXY U) (projXY V_star - projXY U) ≠ 0 :=
    hAvFanV_L (projXY U) (by simp [anchors]) (projXY V₁) hV₁_mem_verts hV₁_ne_U
  have hTri_UW : det2D (projXY W - projXY U) (projXY V_star - projXY U) ≠ 0 :=
    hAvFanV_L (projXY U) (by simp [anchors]) (projXY W) hW_mem_verts hW_ne_U

  have hDet1 : det2XY V₁ V_star W ≠ 0 := by
    intro h0
    apply hTri_V₁W
    unfold det2XY at h0
    unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub]
    linarith
  have hDet2 : det2XY U V₁ V_star ≠ 0 := by
    intro h0
    apply hTri_UV₁
    unfold det2XY at h0
    unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub]
    linarith

  
  have mk_wedge_avoid : ∀ {a₀ c₀ : ℝ × ℝ},
      a₀ ∈ anchors → c₀ ∈ anchors →
      det2D (c₀ - a₀) (projXY V_star - a₀) ≠ 0 →
      (det2D (c₀ - a₀) (projXY V_star - a₀) ≠ 0 ∧
       (∀ c < G.length, ∀ k < (G.getD c []).length,
         projXY V_star ≠ projXY ((G.getD c []).getD k 0)) ∧
       (∀ c < G.length, ∀ k < (G.getD c []).length,
         let P := G.getD c []
         det2D (projXY (P.getD ((k + 1) % P.length) 0) - projXY (P.getD k 0))
               (projXY V_star - projXY (P.getD k 0)) ≠ 0) ∧
       (∀ c < G.length, ∀ k < (G.getD c []).length,
         let v := projXY ((G.getD c []).getD k 0)
         (v ≠ a₀ → det2D (v - a₀) (projXY V_star - a₀) ≠ 0) ∧
         (v ≠ c₀ → det2D (v - c₀) (projXY V_star - c₀) ≠ 0)) ∧
       (∀ c₁ < G.length, ∀ k₁ < (G.getD c₁ []).length,
        ∀ c₂ < G.length, ∀ k₂ < (G.getD c₂ []).length,
         let P₁ := G.getD c₁ []
         let P₂ := G.getD c₂ []
         let p₁ := projXY (P₁.getD k₁ 0)
         let q₁ := projXY (P₁.getD ((k₁ + 1) % P₁.length) 0)
         let p₂ := projXY (P₂.getD k₂ 0)
         let q₂ := projXY (P₂.getD ((k₂ + 1) % P₂.length) 0)
         det2D (q₁ - p₁) (q₂ - p₂) ≠ 0 →
         ∀ x : ℝ × ℝ,
           (∃ α₁ α₂ : ℝ,
             x = (1 - α₁) • p₁ + α₁ • q₁ ∧
             x = (1 - α₂) • p₂ + α₂ • q₂) →
           (x ≠ a₀ → det2D (x - a₀) (projXY V_star - a₀) ≠ 0) ∧
           (x ≠ c₀ → det2D (x - c₀) (projXY V_star - c₀) ≠ 0))) := by
    intro a₀ c₀ ha₀ hc₀ hTri₀
    refine ⟨hTri₀, ?_, ?_, ?_, ?_⟩
    · intro c hc k hk
      exact hAvVert_L _ (mem_verts c hc k hk)
    · intro c hc k hk
      dsimp only
      exact hAvEdge_L _ (mem_edges c hc k hk)
    · intro c hc k hk
      dsimp only
      exact ⟨hAvFanV_L a₀ ha₀ _ (mem_verts c hc k hk),
             hAvFanV_L c₀ hc₀ _ (mem_verts c hc k hk)⟩
    · intro c₁ hc₁ k₁ hk₁ c₂ hc₂ k₂ hk₂
      dsimp only
      intro hΔ x hx
      exact ⟨hAvCross_L a₀ ha₀ _ (mem_edges c₁ hc₁ k₁ hk₁) _ (mem_edges c₂ hc₂ k₂ hk₂) hΔ x hx,
             hAvCross_L c₀ hc₀ _ (mem_edges c₁ hc₁ k₁ hk₁) _ (mem_edges c₂ hc₂ k₂ hk₂) hΔ x hx⟩

  refine ⟨hDet1, hDet2, ?_, ?_⟩
  · 
    set M₁ := G.set i.val (R ++ [U, V₁, V_star, W])
    intro hEmbM₁
    let idx₁ : ℕ → ℕ → ℕ := fun c k => if c = i.val ∧ m + 2 < k then k - 1 else k
    have hM₁_len : M₁.length = G.length := List.length_set
    have hM₁_i : M₁.getD i.val [] = R ++ [U, V₁, V_star, W] :=
      getD_set_self G i.val i.isLt _
    have hM₁_i_len : (M₁.getD i.val []).length = m + 4 := by
      rw [hM₁_i]; simp [m]
    have hM₁_v1 : (M₁.getD i.val []).getD (m + 1) 0 = V₁ := by
      rw [hM₁_i, getD_append_right R [U, V₁, V_star, W] (m + 1) (by omega) (by simp [m])]
      have : m + 1 - m = 1 := by omega
      rw [this]; rfl
    have hM₁_vs : (M₁.getD i.val []).getD ((m + 1) + 1) 0 = V_star := by
      rw [hM₁_i, getD_append_right R [U, V₁, V_star, W] ((m + 1) + 1) (by omega) (by simp [m])]
      have : (m + 1) + 1 - m = 2 := by omega
      rw [this]; rfl
    have hM₁_w : (M₁.getD i.val []).getD ((m + 1) + 2) 0 = W := by
      rw [hM₁_i, getD_append_right R [U, V₁, V_star, W] ((m + 1) + 2) (by omega) (by simp [m])]
      have : (m + 1) + 2 - m = 3 := by omega
      rw [this]; rfl
    have hVert₁ : ∀ c < M₁.length, ∀ k < (M₁.getD c []).length,
        ¬ (c = i.val ∧ k = (m + 1) + 1) →
        idx₁ c k < (G.getD c []).length ∧
        (M₁.getD c []).getD k 0 = (G.getD c []).getD (idx₁ c k) 0 := by
      intro c hc k hk hnot
      by_cases hci : c = i.val
      · subst hci
        rw [hM₁_i_len] at hk
        have hk_ne : k ≠ m + 2 := fun heq => hnot ⟨rfl, by omega⟩
        rcases (show k < m ∨ k = m ∨ k = m + 1 ∨ k = m + 3 by omega) with
          hk_lt | rfl | rfl | rfl
        · have hidx : idx₁ i.val k = k := by simp [idx₁]; omega
          rw [hidx, hGi_len]
          refine ⟨by omega, ?_⟩
          rw [hM₁_i, hGi_getD, getD_append_left R _ k hk_lt, getD_append_left R _ k hk_lt]
        · have hidx : idx₁ i.val m = m := by simp [idx₁]
          rw [hidx, hGi_len, hGi_m0, hM₁_i,
              getD_append_right R [U, V₁, V_star, W] m le_rfl (by simp [m]), Nat.sub_self]
          exact ⟨by omega, rfl⟩
        · have hidx : idx₁ i.val (m + 1) = m + 1 := by simp [idx₁]
          rw [hidx, hGi_len, hM₁_v1, hGi_m1]
          exact ⟨by omega, rfl⟩
        · have hidx : idx₁ i.val (m + 3) = m + 2 := by simp [idx₁]
          have h3_eq : m + 3 = (m + 1) + 2 := by omega
          rw [hidx, hGi_len, h3_eq, hM₁_w, hGi_m2]
          exact ⟨by omega, rfl⟩
      · have hidx : idx₁ c k = k := by simp [idx₁, hci]
        have hget : M₁.getD c [] = G.getD c [] := getD_set_ne G i.val c (hM₁_len ▸ hc) _ hci
        rw [hidx, ← hget]
        exact ⟨hk, rfl⟩
    have hInj₁ : ∀ c < M₁.length, ∀ k₁ < (M₁.getD c []).length, ∀ k₂ < (M₁.getD c []).length,
        ¬ (c = i.val ∧ k₁ = (m + 1) + 1) →
        ¬ (c = i.val ∧ k₂ = (m + 1) + 1) →
        idx₁ c k₁ = idx₁ c k₂ → k₁ = k₂ := by
      intro c _ k₁ _ k₂ _ hn₁ hn₂ heq
      dsimp only [idx₁] at heq
      split_ifs at heq <;> omega
    have hEdge₁ : ∀ c < M₁.length, ∀ k < (M₁.getD c []).length,
        ¬ (c = i.val ∧ k = m + 1) →
        ¬ (c = i.val ∧ k = (m + 1) + 1) →
        (M₁.getD c []).getD ((k + 1) % (M₁.getD c []).length) 0 =
          (G.getD c []).getD ((idx₁ c k + 1) % (G.getD c []).length) 0 ∧
        (∀ α ∈ Set.Ico (0 : ℝ) 1,
          plCurve (M₁.getD c []) ((k : ℝ) + α) =
            plCurve (G.getD c []) ((idx₁ c k : ℝ) + α)) := by
      intro c hc k hk hnA hnB
      obtain ⟨hidx_lt, hv0⟩ := hVert₁ c hc k hk hnB
      have hend : (M₁.getD c []).getD ((k + 1) % (M₁.getD c []).length) 0 =
          (G.getD c []).getD ((idx₁ c k + 1) % (G.getD c []).length) 0 := by
        by_cases hci : c = i.val
        · subst hci
          have hk4 : k < m + 4 := by rwa [hM₁_i_len] at hk
          rcases (show k ≤ m ∨ k = m + 3 by omega) with hle | rfl
          · have hidx : idx₁ i.val k = k := by simp [idx₁]; omega
            have hidx1 : idx₁ i.val (k + 1) = k + 1 := by simp [idx₁]; omega
            have hm1 : (k + 1) % (M₁.getD i.val []).length = k + 1 := by
              rw [hM₁_i_len]; exact Nat.mod_eq_of_lt (by omega)
            have hm2 : (idx₁ i.val k + 1) % (G.getD i.val []).length = k + 1 := by
              rw [hidx, hGi_len]; exact Nat.mod_eq_of_lt (by omega)
            rw [hm1, hm2]
            simpa only [hidx1] using
              (hVert₁ i.val hc (k + 1) (by rw [hM₁_i_len]; omega) (by omega)).2
          · have hidx : idx₁ i.val (m + 3) = m + 2 := by simp [idx₁]
            have hidx0 : idx₁ i.val 0 = 0 := by simp [idx₁]
            have hm1 : (m + 3 + 1) % (M₁.getD i.val []).length = 0 := by
              rw [hM₁_i_len]; exact Nat.mod_self (m + 4)
            have hm2 : (idx₁ i.val (m + 3) + 1) % (G.getD i.val []).length = 0 := by
              rw [hidx, hGi_len]; exact Nat.mod_self (m + 3)
            rw [hm1, hm2]
            simpa only [hidx0] using
              (hVert₁ i.val hc 0 (by rw [hM₁_i_len]; omega) (by omega)).2
        · have hidx : idx₁ c k = k := by simp [idx₁, hci]
          have hget : M₁.getD c [] = G.getD c [] := getD_set_ne G i.val c (hM₁_len ▸ hc) _ hci
          rw [hidx, hget]
      refine ⟨hend, ?_⟩
      intro α hα
      rw [plCurve_seg (M₁.getD c []) (by omega) k hk α hα,
          plCurve_seg (G.getD c []) (by omega) (idx₁ c k) hidx_lt α hα,
          hv0, hend]
    apply regular_link_of_wedge_index_map G M₁ i (m + 1) idx₁
      hRegG hEmbM₁ hM₁_len (by rw [hM₁_i_len]; omega) hVert₁ hInj₁ hEdge₁
    dsimp only
    rw [hM₁_v1, hM₁_vs, hM₁_w]
    exact mk_wedge_avoid (by simp [anchors]) (by simp [anchors]) hTri_V₁W
  · 
    set M₂ := G.set i.val (R ++ [U, V_star, W])
    intro hEmbM₂
    let idx₂ : ℕ → ℕ → ℕ := fun _ k => k
    have hM₂_len : M₂.length = G.length := List.length_set
    have hM₂_i : M₂.getD i.val [] = R ++ [U, V_star, W] :=
      getD_set_self G i.val i.isLt _
    have hM₂_i_len : (M₂.getD i.val []).length = m + 3 := by
      rw [hM₂_i]; simp [m]
    have hM₂_u : (M₂.getD i.val []).getD m 0 = U := by
      rw [hM₂_i, getD_append_right R [U, V_star, W] m le_rfl (by simp [m]), Nat.sub_self]
      rfl
    have hM₂_vs : (M₂.getD i.val []).getD (m + 1) 0 = V_star := by
      rw [hM₂_i, getD_append_right R [U, V_star, W] (m + 1) (by omega) (by simp [m])]
      have : m + 1 - m = 1 := by omega
      rw [this]; rfl
    have hM₂_w : (M₂.getD i.val []).getD (m + 2) 0 = W := by
      rw [hM₂_i, getD_append_right R [U, V_star, W] (m + 2) (by omega) (by simp [m])]
      have : m + 2 - m = 2 := by omega
      rw [this]; rfl
    have hVert₂ : ∀ c < M₂.length, ∀ k < (M₂.getD c []).length,
        ¬ (c = i.val ∧ k = m + 1) →
        idx₂ c k < (G.getD c []).length ∧
        (M₂.getD c []).getD k 0 = (G.getD c []).getD (idx₂ c k) 0 := by
      intro c hc k hk hnot
      dsimp only [idx₂]
      by_cases hci : c = i.val
      · subst hci
        rw [hM₂_i_len] at hk
        rcases (show k < m ∨ k = m ∨ k = m + 2 by omega) with hk_lt | rfl | rfl
        · rw [hGi_len]
          refine ⟨by omega, ?_⟩
          rw [hM₂_i, hGi_getD, getD_append_left R _ k hk_lt, getD_append_left R _ k hk_lt]
        · rw [hGi_len, hM₂_u, hGi_m0]
          exact ⟨by omega, rfl⟩
        · rw [hGi_len, hM₂_w, hGi_m2]
          exact ⟨by omega, rfl⟩
      · have hget : M₂.getD c [] = G.getD c [] := getD_set_ne G i.val c (hM₂_len ▸ hc) _ hci
        rw [← hget]
        exact ⟨hk, rfl⟩
    have hInj₂ : ∀ c < M₂.length, ∀ k₁ < (M₂.getD c []).length, ∀ k₂ < (M₂.getD c []).length,
        ¬ (c = i.val ∧ k₁ = m + 1) →
        ¬ (c = i.val ∧ k₂ = m + 1) →
        idx₂ c k₁ = idx₂ c k₂ → k₁ = k₂ :=
      fun _ _ _ _ _ _ _ _ h => h
    have hEdge₂ : ∀ c < M₂.length, ∀ k < (M₂.getD c []).length,
        ¬ (c = i.val ∧ k = m) →
        ¬ (c = i.val ∧ k = m + 1) →
        (M₂.getD c []).getD ((k + 1) % (M₂.getD c []).length) 0 =
          (G.getD c []).getD ((idx₂ c k + 1) % (G.getD c []).length) 0 ∧
        (∀ α ∈ Set.Ico (0 : ℝ) 1,
          plCurve (M₂.getD c []) ((k : ℝ) + α) =
            plCurve (G.getD c []) ((idx₂ c k : ℝ) + α)) := by
      intro c hc k hk hnA hnB
      obtain ⟨hidx_lt, hv0⟩ := hVert₂ c hc k hk hnB
      dsimp only [idx₂] at hidx_lt hv0 ⊢
      have hend : (M₂.getD c []).getD ((k + 1) % (M₂.getD c []).length) 0 =
          (G.getD c []).getD ((k + 1) % (G.getD c []).length) 0 := by
        by_cases hci : c = i.val
        · subst hci
          have hk3 : k < m + 3 := by rwa [hM₂_i_len] at hk
          rw [hM₂_i_len, hGi_len]
          rcases (show k < m ∨ k = m + 2 by omega) with hlt | rfl
          · have hm_eq : (k + 1) % (m + 3) = k + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm_eq]
            exact (hVert₂ i.val hc (k + 1) (by rw [hM₂_i_len]; omega) (by omega)).2
          · have hm_eq : (m + 2 + 1) % (m + 3) = 0 := Nat.mod_self (m + 3)
            rw [hm_eq]
            exact (hVert₂ i.val hc 0 (by rw [hM₂_i_len]; omega) (by omega)).2
        · have hget : M₂.getD c [] = G.getD c [] := getD_set_ne G i.val c (hM₂_len ▸ hc) _ hci
          rw [hget]
      refine ⟨hend, ?_⟩
      intro α hα
      rw [plCurve_seg (M₂.getD c []) (by omega) k hk α hα,
          plCurve_seg (G.getD c []) (by omega) k hidx_lt α hα,
          hv0, hend]
    apply regular_link_of_wedge_index_map G M₂ i m idx₂
      hRegG hEmbM₂ hM₂_len (by rw [hM₂_i_len]; omega) hVert₂ hInj₂ hEdge₂
    dsimp only
    rw [hM₂_u, hM₂_vs, hM₂_w]
    exact mk_wedge_avoid (by simp [anchors]) (by simp [anchors]) hTri_UW

